#!/usr/bin/env bash
# Start from a new Lean module directory. The working tree's .olean files
# are never on the search path. The Lean toolchain itself contains Std.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  "") history=0 ;;
  --history) history=1 ;;
  *) printf 'Usage: bash triples/verify_lean.sh [--history]\n' >&2; exit 2 ;;
esac

build="$(mktemp -d /tmp/orchard-lean.XXXXXXXX)"
trap '[[ "$build" == /tmp/orchard-lean.???????? ]] && rm -rf -- "$build"' EXIT
mkdir -p "$build/triples"
export LEAN_PATH="$build"
if [[ -x "$HOME/.elan/bin/lean" ]]; then
  lean=("$HOME/.elan/bin/lean" +leanprover/lean4:v4.36.0 -j2)
else
  lean=(lean -j2)
fi
if command -v taskset >/dev/null && taskset -c 0-3 true 2>/dev/null; then
  lean=(taskset -c 0-3 "${lean[@]}")
fi
version="$("${lean[@]}" --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.36.0"* ]] || { echo "Expected Lean 4.36.0" >&2; exit 2; }

compile() {
  local name="$1" source="$2"
  shift 2
  printf '\nChecking %s\n' "$source"
  "${lean[@]}" "$@" -o "$build/$name.olean" "$source" | tee "$build/latest"
  if grep -Eq 'sorryAx|Lean\.ofReduce|declaration uses .sorry.|error:' "$build/latest"; then
    printf 'Unexpected declaration in %s\n' "$source" >&2
    exit 1
  fi
  printf 'PASS %s\n' "$source"
}
main=(
  scalar range coverage components determinant flanks all
  chain_data chain_rows chain_boxes 270
  losses uniform near near_proof mesh_data mesh_rows mesh_boxes mixed 267
  weights incidence reserve late reduction sparse ring augment density diagonal branches credit_data credit 264 261
  scale_data scale_cost isolated ranked joint fold peak scale_core scale_checks scale 258 255 252 249 246 243 240 237 234 231 228 225 222 219 216 213 210
  class_price trade support width96 sharp slice_data slice 207
  contacts contact_classes contact_budget contact_width contact_turn
  contact_charge contact_shape contact_test contact_data contact_rows contact_joint
  occupancy tile_data tile 204
  rays hundred hundred_gap blend_data blend_cost blend_check blend_bill 192
  quarter five_data five_cost five_check five_bill five_exclude
  bridge_paths bridge_data bridge_scan bridge_gap 180
  polyfan_sign deep_cut_data deep_cut_scan deep_cut
  fan_data fan_scan fan_pack fan_bill fan_exclude 120
  close_data close_scan close_bill 90
  pencil_graph pencil_rank pencil_shift pencil_bound pencil_grid
  fibre_bound fibre curve_pack curve_data curve_scan curve_bill 80
  overlap segment path_data path_pack path_scan 75
)
for part in "${main[@]}"; do
  options=()
  if [[ "$part" == scale_checks ]]; then options=(-j1); fi
  compile "triples/orchard_$part" "triples/orchard_$part.lean" "${options[@]}"
done
if ((history)); then
  compile orchard_descent orchard_descent.lean
  compile orchard_492 orchard_492.lean
  compile orchard_469 orchard_469.lean
  for part in 384 330 324 318 294 282; do
    compile "triples/orchard_$part" "triples/orchard_$part.lean"
  done
fi
echo "PASS from source. Main files ${#main[@]}. Historical routes $history."
