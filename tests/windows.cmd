@rem SPDX-License-Identifier: Apache-2.0
@echo off
setlocal
cd /d "%~dp0.."
set "VS="
for /f "usebackq tokens=*" %%i in (`"%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe" -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath`) do set "VS=%%i"
if not defined VS exit /b 2
call "%VS%\Common7\Tools\VsDevCmd.bat" -arch=x64 -host_arch=x64 || exit /b 1
if /i "%~1"=="all" (
  python verify.py all
) else (
  python verify.py native
)
exit /b %errorlevel%
