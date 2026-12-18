@echo off
setlocal
rem The generator places a copy in build\pss-tyler.
pushd "%~dp0..\.." || exit /b 1
if exist "reference-sm64-wmotr-abc-proof\PSS-Coq\less-than-one-a-press\docs\wall-live.py" goto ready
popd
pushd "%~dp0..\..\..\.." || exit /b 1
:ready
set "fork=reference-sm64-wmotr-abc-proof"
"%fork%\SSL-Coq\less-than-one-a-press\build\wafel-pilot\python\python.exe" -B "%fork%\PSS-Coq\less-than-one-a-press\docs\wall-live.py"
if errorlevel 1 pause
popd
endlocal
