$ErrorActionPreference="Stop"
Set-Location $PSScriptRoot
$bin=Join-Path $PSScriptRoot '..\Tools\lean-4.24.0-windows\bin'
if(Test-Path "$bin\lake.exe"){
  $env:Path="$bin;$env:SystemRoot\System32;$env:Path"
  $env:MATHLIB_CACHE_DIR=(Resolve-Path ..\Tools).Path+'\cache'
}
$env:PYTHONIOENCODING='utf-8'
if(!(Test-Path '.lake\packages\mathlib\.lake\build\lib\lean\Mathlib\Analysis\MeanInequalities.olean')){
  lake build proofwidgets:release
  if($LASTEXITCODE){throw "ProofWidgets failed. Retry lake -v build proofwidgets:release"}
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional Mathlib.Analysis.MeanInequalities Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.Analysis.Convex.Deriv Mathlib.Analysis.SpecialFunctions.Pow.Deriv Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination
  if($LASTEXITCODE){throw 'cache failed'}
}
python audit.py
if($LASTEXITCODE){throw 'build or audit failed'}


lake env lean --run Replay.lean
if($LASTEXITCODE){throw 'kernel replay failed'}
