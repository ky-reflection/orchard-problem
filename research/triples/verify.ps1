[CmdletBinding()]
param(
    [ValidateSet('all','quick','allocations','reverse','lean')]
    [string]$Part = 'all',
    [string]$Distribution = 'Ubuntu',
    [switch]$History
)
$ErrorActionPreference = 'Stop'
$Root = Split-Path -Parent $PSScriptRoot
Push-Location -LiteralPath $Root
try {
    if ($Part -ne 'lean') {
        python -B -u triples/verify.py --part $Part
        if ($LASTEXITCODE -ne 0) { throw 'Python verification failed' }
    }
    if ($Part -in @('all','lean') -or $History) {
        $Options = @()
        if ($History) { $Options += '--history' }
        wsl.exe -d $Distribution --cd $Root -- bash ./triples/verify_lean.sh @Options
        if ($LASTEXITCODE -ne 0) { throw 'Lean verification failed' }
    }
} finally {
    Pop-Location
}
