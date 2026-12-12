import Window
import Lean.Util.CollectAxioms

/-!
Inspect every logical declaration originating in a Window module, including
private helpers and generated definitions. The global scan uses a shared visited
set. The per-theorem lines below cover named theorems in the Window namespace.
The input modules are compiled from source in a fresh directory by verify.py.
-/
open Lean Elab Command

set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut names : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (Name.isPrefixOf `Window modName) then
      let data := env.header.moduleData[i]!
      for info in data.constants do
        let name := info.name
        -- Lean emits unsafe internal compilation artifacts such as _spec_1.
        -- Reject any safe axiom or user-named unsafe declaration. Even compiler
        -- artifacts would fail the independent transitive allowlist if reachable.
        if info.isUnsafe && name.isInternal then continue
        if info.isUnsafe then throwError "Unexpected unsafe declaration: {name}"
        if let .axiomInfo _ := info then
          throwError "Project-local axiom: {name}"
        roots := roots.push name
        if let .thmInfo _ := info then
          if Name.isPrefixOf `Window name && !name.isInternal then
            names := names.push name
  if names.isEmpty then throwError "No local theorems found"
  let action : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in st.axioms do
    unless allowed.contains ax do throwError "Unexpected dependency: {ax}"
  names := names.toList.eraseDups.toArray
  IO.println s!"LOGICAL DECLARATIONS {roots.size}"
  IO.println s!"TRANSITIVE AXIOMS {st.axioms.qsort Name.lt |>.toList}"
  for n in names.qsort Name.lt do
    let ax ← collectAxioms n
    IO.println s!"THEOREM {n} {ax.qsort Name.lt |>.toList}"
  IO.println s!"PASS: {names.size} named theorem declarations. All dependencies allowed."

/- Exact acceptance gates. If any proof or target is removed or weakened,
these closed terms will fail to elaborate against the pinned model. -/
example : Window.Targets.EntireLimit := Window.entire_limit
example : Window.Targets.SmoothLimit := Window.smooth_limit
example : Window.Targets.DerivativeCovariance := Window.derivative_covariance
example : Window.Targets.JointLimit := Window.joint_limit
example : Window.Estimates.OccupancyLimit := Window.occupancy_limit
example : Window.Assembly.LatticeEstimate := Window.Fourier.local_limit
example : Window.Estimates.DiskApproximation := Window.disk_approximation
example : Window.Estimates.BothLocalEstimates := Window.Realization.all_local_estimates
example : Window.Upgrade.PartitionSecondMoments := Window.Observable.partition_second

#check Window.verified_targets
#check Window.theorem_one
#check Window.theorem_two
#check Window.joint_real
#check Window.ranked_point_real
#check Window.joint_observables
#print axioms Window.verified_targets
#print axioms Window.manuscript
#print axioms Window.theorem_one
#print axioms Window.theorem_two
#print axioms Window.joint_real
#print axioms Window.ranked_point_real
#print axioms Window.joint_observables
