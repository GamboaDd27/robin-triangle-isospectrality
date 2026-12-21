#!/bin/sh
# Run under lake env from Lean/ after a successful check.sh.
set -eu
test -f SimpleModes.olean
export LEAN_NUM_THREADS=1
export LEAN_PATH=".:${LEAN_PATH:-}"
ulimit -s 65536
stems=$(sed -n 's/^for stem in \(.*\); do$/\1/p' check.sh)
lean -j1 -s 65536 -DwarningAsError=true --run ../ListOmissions.lean $stems
lean -j1 -s 65536 -DwarningAsError=true --run ../ReplayProject.lean $stems
leanchecker -v SimpleModes WeakModes MainResult CartesianEquality TwoTriangles CenterProof HOne PhysicalIntegral Witnesses Rellich
