#!/usr/bin/env bash
# Run from the checkout root. Every generated file goes into test/scratch/.
set -euo pipefail

linear_tool_bin="${1:-test/scratch/lean-4.33.1-linux/bin}"
linear_tool_bin="$(cd -- "$linear_tool_bin" && pwd)"
linear_build="$PWD/test/scratch/i0-linear-build"
mkdir -p "$linear_build/MagicResearch/Linear"
export PATH="$linear_tool_bin:$PATH"
export LEAN_PATH="$linear_build"

lean --version
for linear_module in \
  MagicResearch/Center \
  MagicResearch/Linear/Polynomial \
  MagicResearch/Linear/Gaussian \
  MagicResearch/I0Linear \
  MagicResearch/Linear/Audit
do
  lean -DwarningAsError=true -o "$linear_build/$linear_module.olean" "$linear_module.lean"
done

leanchecker --verbose \
  MagicResearch.Center \
  MagicResearch.Linear.Polynomial \
  MagicResearch.Linear.Gaussian \
  MagicResearch.I0Linear \
  MagicResearch.Linear.Audit
