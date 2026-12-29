param(
  [string]$Lean = "lean",
  [string]$Log
)
# Windows PowerShell 5.1 and PowerShell 7. Use a fresh isolated import tree.
$ErrorActionPreference = "Stop"
$oldLeanPath = $env:LEAN_PATH
$root = $PSScriptRoot
$exe = (Get-Command $Lean -CommandType Application -ErrorAction Stop).Source
$logPath = if ($Log) { $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Log) }
$lines = [System.Collections.Generic.List[string]]::new()
$stage = Join-Path $root (".replay-" + [guid]::NewGuid().ToString("N"))
$modules = @(Get-Content -LiteralPath (Join-Path $root "modules.txt") -Encoding UTF8)
$inputs = @($modules | ForEach-Object {
  if ($_ -cnotmatch '^[A-Za-z][A-Za-z0-9_]*$') { throw "Bad module name: $_" }
  "$_.lean"
})
if (($inputs | Sort-Object -Unique).Count -ne $inputs.Count) { throw "Repeated module" }
$actual = @(Get-ChildItem -LiteralPath $root -File -Filter "*.lean" | ForEach-Object { $_.Name })
if (Compare-Object $inputs $actual -CaseSensitive) { throw "Module list does not match the source tree." }
$files = $inputs + @("modules.txt", "replay.ps1", "replay.sh")
$manifest = @(Get-Content -LiteralPath (Join-Path $root "source-sha256.txt") -Encoding UTF8)
if ($manifest.Count -ne $files.Count) { throw "Unexpected source manifest length." }
foreach ($file in $files) {
  $digest = (Get-FileHash -LiteralPath (Join-Path $root $file) -Algorithm SHA256).Hash.ToLowerInvariant()
  if ($manifest -cnotcontains "$digest  $file") { throw "SHA-256 mismatch: $file (check LF endings)." }
}
$version = (& $exe --version) -join " "
if ($LASTEXITCODE -ne 0 -or $version -notmatch '^Lean \(version 4\.19\.0,') {
  throw "Lean 4.19.0 required. Got: $version"
}
$lines.Add($version)
$lines.Add("SHA-256 verified for $($files.Count) inputs.")
$lines.Add("Cold build with a new empty import directory.")
$auditCount = 0
$seen = @{}
$null = New-Item -Path $stage -ItemType Directory
Push-Location -LiteralPath $stage
try {
  $env:LEAN_PATH = $stage
  foreach ($m in $modules) {
    $src = "$m.lean"
    Copy-Item -LiteralPath (Join-Path $root $src) -Destination $stage
    $digest = (Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($manifest -cnotcontains "$digest  $src") { throw "Source changed during build: $src" }
    $source = Get-Content -LiteralPath $src -Encoding UTF8
    if ($source -cmatch '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b') {
      throw "Forbidden proof shortcut or declaration in $src"
    }
    $decls = @($source | ForEach-Object { if ($_ -cmatch '^theorem\s+(\S+)') { $Matches[1] } })
    $expected = @($source | ForEach-Object { if ($_ -cmatch '^#print axioms\s+(\S+)\s*$') { $Matches[1] } })
    if ($decls.Count -eq 0 -or (Compare-Object $decls $expected -CaseSensitive)) {
      throw "Audit list differs from theorem declarations: $src"
    }
    $lines.Add("[$m]")
    $output = @(& $exe -DwarningAsError=true -j2 -o "$m.olean" $src)
    if ($LASTEXITCODE -ne 0) { throw "Compile failed in $src. $($output -join ' ')" }
    if ($output.Count -ne $expected.Count) { throw "Unexpected compiler output: $src $output" }
    foreach ($line in $output) {
      if ($line -cnotmatch "^'RainbowWindow\.([^']+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$") {
        throw "Unexpected axiom or output: $line"
      }
      $name = $Matches[1]
      if ($expected -cnotcontains $name -or $seen.ContainsKey($name)) { throw "Unexpected theorem: $name" }
      $seen[$name] = $true
      $auditCount++
      $lines.Add($line)
    }
  }
  $lines.Add("PASS $($modules.Count) modules, $auditCount audited theorems.")
} finally {
  $env:LEAN_PATH = $oldLeanPath
  Pop-Location
  # Only remove the exact, freshly created directory and known products.
  if ((Split-Path -Parent $stage) -eq $root -and (Split-Path -Leaf $stage) -cmatch '^\.replay-[0-9a-f]{32}$') {
    foreach ($m in $modules) {
      foreach ($suffix in @(".lean", ".olean")) {
        $item = Join-Path $stage ($m + $suffix)
        if (Test-Path -LiteralPath $item -PathType Leaf) { Remove-Item -LiteralPath $item }
      }
    }
    # A dot-prefixed directory is hidden on Unix. Delete only an empty directory.
    if (-not (Get-ChildItem -LiteralPath $stage -Force)) { [IO.Directory]::Delete($stage, $false) }
  }
}
if ($logPath) {
  $lf = [char]10
  [IO.File]::WriteAllText($logPath, ($lines -join $lf) + $lf, [Text.UTF8Encoding]::new($false))
}
$lines
