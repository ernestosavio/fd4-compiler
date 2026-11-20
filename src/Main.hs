{-# LANGUAGE RecordWildCards #-}

{-|
Module      : Main
Description : Compilador de FD4.
Copyright   : (c) Mauro Jaskelioff, Guido Martínez, 2020.
License     : GPL-3
Maintainer  : mauro@fceia.unr.edu.ar
Stability   : experimental
-}

module Main where

import Control.Monad.Trans
import Data.Char ( isSpace )
import Control.Monad (filterM, when, Monad, mapM_ )
import Control.Exception ( catch , IOException )
import System.IO ( hPrint, stderr, hPutStrLn )

import System.Exit ( exitWith, ExitCode(ExitFailure) )
import Options.Applicative

import Global
import Errors
import Lang
import Parse ( P, program, runP )
import Elab ( elabDecl )
import Eval ( eval )
import PPrint ( ppDecl )
import MonadFD4
import TypeChecker ( tcDecl )
import CEK ( seek )
import Runtime ( lower, RTm )
import Bytecompile ( Bytecode, bytecompileModule, bcWrite, bcRead, runBC,  )
import C ( ir2C )
import ClosureConvert ( runCC )

-- | Parser de banderas
parseMode :: Parser (Mode,Bool)
parseMode = (,) <$>
      (flag' Typecheck ( long "typecheck" <> short 't' <> help "Chequear tipos e imprimir el término")
      <|> flag' (Cek True) (long "ceks" <> short 'C' <> help "Imprimir estadísticas de la máquina CEK")
      <|> flag' (Cek False) (long "cek" <> short 'c' <> help "Utilizar maquina CEK")
      <|> flag (ByteComp False) (ByteComp True) (long "bytecompile" <> short 'm' <> help "Compilar a la Macchina sin tailcall")
      <|> flag' CC (long "cc" <> short 'P' <> help "Compilando a C")
      <|> flag' RunVM (long "runVM" <> short 'r' <> help "Ejecutar bytecode en la Macchina")
      <|> flag Eval Eval (long "eval" <> short 'e' <> help "Evaluar programa")
      )
   <*> pure False


-- | Parser de opciones general, consiste de un modo y una lista de archivos a procesar
parseArgs :: Parser (Mode,Bool, [FilePath])
parseArgs = (\(a,b) c -> (a,b,c)) <$> parseMode <*> many (argument str (metavar "FILES..."))

main :: IO ()
main = execParser opts >>= go
  where
    opts = info (parseArgs <**> helper)
      ( fullDesc
     <> progDesc "Compilador de FD4"
     <> header "Compilador de FD4 de la materia Compiladores 2026" )

    go :: (Mode,Bool,[FilePath]) -> IO ()
    go (m,opt, files) =
              runOrFail (Conf opt m) $ mapM_ compileFile files

runOrFail :: Conf -> FD4 a -> IO a
runOrFail c m = do
  r <- runFD4 m c
  case r of
    Left err -> do
      liftIO $ hPrint stderr err
      exitWith (ExitFailure 1)
    Right v -> return v


loadFile ::  MonadFD4 m => FilePath -> m [SDecl]
loadFile f = do
    let filename = reverse(dropWhile isSpace (reverse f))
    x <- liftIO $ catch (readFile filename)
               (\e -> do let err = show (e :: IOException)
                         hPutStrLn stderr ("No se pudo abrir el archivo " ++ filename ++ ": " ++ err)
                         return "")
    parseIO filename program x

compileFile ::  MonadFD4 m => FilePath -> m ()
compileFile f = do
    m <- getMode 
    case m of 
      RunVM -> do 
        bc  <- liftIO $ bcRead f
        runBC bc
        stackMax <- getStackMax
        _ <- liftIO $ hPutStrLn stderr ("El tamaño máximo de la pila fue: "
                                        ++ show stackMax)
        return ()

      _ -> do
        decls <- loadFile f
        handleDecls m decls
        s <- get
        let declsTerm = reverse $ glbTerms s
        case m of
          CC -> do
            let irDecls = runCC declsTerm
                cModule = ir2C irDecls
                (fileName, _) = break (== '.') f
            liftIO $ writeFile (fileName ++ ".c") cModule

          ByteComp tc -> do
            liftIO $ hPutStrLn stderr ("Optimización: "
                                        ++ show tc)
            bc <- bytecompileModule tc declsTerm 
            let (fileName, _) = break (== '.') f
            liftIO $ bcWrite bc (fileName ++ ".bc")

          Cek b -> do 
            let rtm = lower declsTerm
            _ <- seek rtm [] []
            when b $ do  
              c <- getTransCont
              kMax <- getKMax
              _ <- liftIO $ hPutStrLn stderr ("La cantidad de transiciones realizadas en la máquina CEk: " 
                                              ++ show c
                                              ++ "\n"
                                              ++ "El tamaño máximo de la continuación es: "
                                              ++ show kMax)
              return ()

          _ -> return ()

handleDecls :: MonadFD4 m => Mode -> [SDecl] -> m ()
handleDecls m = mapM_ (\sd -> typecheckDecl sd >>= handleDecl m)

typecheckDecl :: MonadFD4 m => SDecl -> m (Decl TTerm)
typecheckDecl sd = elabDecl sd >>= tcDecl

handleDecl :: MonadFD4 m => Mode -> Decl TTerm -> m ()
handleDecl Eval td = do 
  ed <- evalDecl td
  addDecl ed
handleDecl Typecheck td = do
  addDecl td
  ppterm <- ppDecl td
  printnFD4 ppterm
handleDecl (Cek _) td = do 
  addDecl td
handleDecl (ByteComp _) td = do 
  addDecl td
handleDecl CC td = do
  addDecl td
handleDecl _ _ = return ()

parseIO ::  MonadFD4 m => String -> P a -> String -> m a
parseIO filename p x = case runP p x filename of
                  Left e  -> throwError (ParseErr e)
                  Right r -> return r

evalDecl :: MonadFD4 m => Decl TTerm -> m (Decl TTerm)
evalDecl (DeclTerm p x ty e) = do
    e' <- eval e
    return (DeclTerm p x ty e')
evalDecl dl = return dl
