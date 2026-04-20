{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE OverloadedStrings #-}
{- |
Module      : Text.Pandoc.Class.IO.HTTP
Copyright   : Copyright (C) 2025 John MacFarlane
License     : GNU GPL, version 2 or above

Maintainer  : John MacFarlane <jgm@berkeley.edu>
Stability   : alpha
Portability : portable

HTTP fetching functionality for pandoc.
-}
module Text.Pandoc.Class.IO.HTTP
  ( openURL
  ) where

import Network.URI (URI(..), parseURI, uriRegName)
import Data.Text (Text)
import Control.Monad.IO.Class (MonadIO)
import Text.Pandoc.Class.PandocMonad (PandocMonad, extractURIData)
import Text.Pandoc.Error (PandocError (..))
import Text.Pandoc.MIME (MimeType)
import qualified Data.ByteString as B
import qualified Data.Text as T
import Control.Monad.Except (throwError)
#ifdef PANDOC_HTTP_SUPPORT
import Data.ByteString.Lazy (toChunks)
import Control.Monad.IO.Class (liftIO)
import System.Environment (getEnv)
import Data.Default (def)
import Data.Char (isDigit)
import Data.List (isPrefixOf)
import Data.Word (Word8)
import Network.Connection (TLSSettings(..))
import qualified Network.TLS as TLS
import qualified Network.TLS.Extra as TLS
import System.X509 (getSystemCertificateStore)
import Network.HTTP.Client
       (httpLbs, Manager, responseBody, responseHeaders,
        Request(port, host, requestHeaders), parseUrlThrow, newManager,
        HttpException, managerModifyRequest)
import Network.HTTP.Client.Internal (addProxy)
import Network.HTTP.Client.TLS (mkManagerSettings)
import Network.HTTP.Types.Header ( hContentType )
import Network.Socket (withSocketsDo)
import Text.Pandoc.Class.CommonState (CommonState (..))
import Text.Pandoc.Class.PandocMonad ( getsCommonState, modifyCommonState, report )
import qualified Data.CaseInsensitive as CI
import qualified Data.ByteString.Char8 as B8
import System.IO.Error
import Text.Pandoc.Logging (LogMessage (..))
import qualified Control.Exception as E
import qualified Text.Pandoc.UTF8 as UTF8
#endif

#ifdef PANDOC_HTTP_SUPPORT
-- | Parse a dotted-decimal IPv4 address into four octets.
parseIPv4 :: String -> Maybe (Word8, Word8, Word8, Word8)
parseIPv4 s =
  case break (== '.') s of
    (a, '.':rest1) ->
      case break (== '.') rest1 of
        (b, '.':rest2) ->
          case break (== '.') rest2 of
            (c, '.':d)
              | all isDigit a, all isDigit b, all isDigit c, all isDigit d
              , not (null a), not (null b), not (null c), not (null d)
              , let a' = read a :: Int
              , let b' = read b :: Int
              , let c' = read c :: Int
              , let d' = read d :: Int
              , a' <= 255, b' <= 255, c' <= 255, d' <= 255
                -> Just (fromIntegral a', fromIntegral b',
                         fromIntegral c', fromIntegral d')
            _ -> Nothing
        _ -> Nothing
    _ -> Nothing

-- | Check whether a hostname is a private/internal address that should
-- not be accessed when processing untrusted content.
isPrivateHost :: String -> Bool
isPrivateHost hostname =
  let h = map (\c -> if c == '.' then '.' else c) hostname
  in  h == "localhost"
      || ".localhost" `isSuffixOfCI` h
      || case parseIPv4 h of
           Just (10,_,_,_) -> True                    -- 10.0.0.0/8
           Just (172,b,_,_) | b >= 16 && b <= 31
                            -> True                    -- 172.16.0.0/12
           Just (192,168,_,_) -> True                  -- 192.168.0.0/16
           Just (127,_,_,_) -> True                    -- 127.0.0.0/8
           Just (169,254,_,_) -> True                  -- 169.254.0.0/16
           Just (0,_,_,_) -> True                      -- 0.0.0.0/8
           _ -> False
      -- IPv6 loopback and link-local
      || h == "::1" || h == "[::1]"
      || "fe80:" `isPrefixOf` h || "[fe80:" `isPrefixOf` h
      || h == "[::]" || h == "::"
  where
    isSuffixOfCI suffix str =
      let suf = map toLowerASCII suffix
          s'  = map toLowerASCII str
      in  suf `isSuffixOf` s'
    isSuffixOf a b = reverse a `isPrefixOf` reverse b
    toLowerASCII c
      | c >= 'A' && c <= 'Z' = toEnum (fromEnum c + 32)
      | otherwise = c

-- | Validate that a request does not target a private/internal host.
-- This is used as a managerModifyRequest hook to block SSRF on redirects.
validateRequest :: Request -> IO Request
validateRequest req =
  let h = B8.unpack (host req)
  in  if isPrivateHost h
         then E.throwIO $ E.SomeException
                (PandocHttpError (T.pack $ "http://" ++ h)
                   "Request to private/internal address blocked (SSRF protection)")
         else return req

getManager :: (PandocMonad m, MonadIO m) => m Manager
getManager = do
  mbManager <- getsCommonState stManager
  disableCertificateValidation <- getsCommonState stNoCheckCertificate
  case mbManager of
    Just manager -> pure manager
    Nothing -> do
      manager <- liftIO $ do
        certificateStore <- getSystemCertificateStore
        let tlsSettings = TLSSettings $
               (TLS.defaultParamsClient "localhost.localdomain" "80")
                  { TLS.clientSupported = def{ TLS.supportedCiphers =
                                               TLS.ciphersuite_default
                                             , TLS.supportedExtendedMainSecret =
                                                TLS.AllowEMS }
                  , TLS.clientShared = def
                      { TLS.sharedCAStore = certificateStore
                      , TLS.sharedValidationCache =
                          if disableCertificateValidation
                             then TLS.ValidationCache
                                   (\_ _ _ -> return TLS.ValidationCachePass)
                                   (\_ _ _ -> return ())
                             else def
                      }
                  }
        let tlsManagerSettings =
              (mkManagerSettings tlsSettings Nothing)
                { managerModifyRequest = validateRequest }
        newManager tlsManagerSettings
      modifyCommonState $ \st -> st{ stManager = Just manager }
      pure manager
#endif

openURL :: (PandocMonad m, MonadIO m) => Text -> m (B.ByteString, Maybe MimeType)
openURL u
 | Just (URI{ uriScheme = "data:",
              uriPath = upath }) <- parseURI (T.unpack u)
     = pure $ extractURIData upath
#ifdef PANDOC_HTTP_SUPPORT
 | otherwise = do
     -- SSRF protection: block requests to private/internal hosts
     case parseURI (T.unpack u) of
       Just uri
         | Just auth <- uriAuthority uri
         , isPrivateHost (uriRegName auth)
           -> throwError $ PandocHttpError u
                "Request to private/internal address blocked (SSRF protection)"
       _ -> pure ()
     let toReqHeader (n, v) = (CI.mk (UTF8.fromText n), UTF8.fromText v)
     customHeaders <- map toReqHeader <$> getsCommonState stRequestHeaders
     report $ Fetching u
     manager <- getManager
     res <- liftIO $ E.try $ withSocketsDo $ do
       proxy <- tryIOError (getEnv "http_proxy")
       let addProxy' x = case proxy of
                            Left _ -> return x
                            Right pr -> parseUrlThrow pr >>= \r ->
                                return (addProxy (host r) (port r) x)
       req <- parseUrlThrow (T.unpack u) >>= addProxy'
       let req' = req{requestHeaders = customHeaders ++ requestHeaders req}
       resp <- httpLbs req' manager
       return (B.concat $ toChunks $ responseBody resp,
               UTF8.toText `fmap` lookup hContentType (responseHeaders resp))

     case res of
          Right r -> return r
          Left (e :: HttpException)
                  -> throwError $ PandocHttpError u (T.pack (show e))
#else
 | otherwise =
     throwError $ PandocHttpError u "pandoc was compiled without HTTP support"
#endif
