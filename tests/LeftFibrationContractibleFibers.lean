import Lean.Util.FoldConsts
import HigherToposTheory

/-!
Witnesses for the first sentence of HTT Remark 2.1.3.5, which deduces Lemma 2.1.3.4
from Proposition 2.1.3.1. Run with
`lake env lean -DwarningAsError=true tests/LeftFibrationContractibleFibers.lean`
after building the Book. The example of the walking coherent isomorphism, whose
contractibility comes from an explicit contraction, is in
`Examples/CartesianMappingFibers.lean`.

* The second proof has the statement of the direct proof of Lemma 2.1.3.4. With
  the converse for trivial Kan fibrations, a left fibration is a trivial Kan
  fibration exactly when its strict vertex fibers are contractible.
* The deduction with Proposition 2.1.3.1 as a hypothesis depends neither on the
  direct proof nor on the shared vertex-fiber criterion behind it. The second proof
  does not depend on the direct proof. It reaches the vertex-fiber criterion only
  through the Book's Proposition 2.1.3.1, whose proof applies it to a cotensor
  comparison. In the source, the proof of Proposition 2.1.3.1 also uses Lemma 2.1.3.4.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory
open LeanFormalizations.Quasicategories
open SSet (Edge yonedaEquiv)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeftFibrationContractibleFibersTests

noncomputable section

/-! ### The statement of Lemma 2.1.3.4 -/

-- The second proof has exactly the statement of the direct proof.
example : type_of% @trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport.{u} =
    type_of% @trivialKanFibrations_of_isLeftFibration_of_contractibleFibers.{u} :=
  rfl

-- The second proof is the deduction applied to Proposition 2.1.3.1.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion p hp
    (fibration_iff_isIso_leftFibrationTransport_map_homMk p hp).2 h

-- With the converse, a left fibration is a trivial Kan fibration exactly when its
-- strict vertex fibers are contractible.
example {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p) :
    trivialKanFibrations p ↔
      ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t)) :=
  ⟨fun h t ↦ hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations h t,
    trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport p hp⟩

/-! ### Dependencies -/

open Lean in
/-- Whether the constant `root` depends on a constant satisfying `hit`, or satisfies it
itself. The search follows constants of the Book and of lean-formalizations only, since
Mathlib and core depend on neither. -/
private def reaches (env : Environment) (root : Name) (hit : Name → Bool) : Bool := Id.run do
  let followed (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | none => true
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      (`HigherToposTheory).isPrefixOf m || (`LeanFormalizations).isPrefixOf m
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    if hit n then return true
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if !visited.contains m && followed m then stack := stack.push m
  return false

open Lean in
/-- Whether the constant `root` depends on `target`. -/
private def dependsOn (env : Environment) (root target : Name) : Bool :=
  reaches env root (· == target)

open Lean Elab Command in
/-- Fail unless `root` depends on `target` exactly when `expected` holds. -/
private def checkDependency (root target : Name) (expected : Bool) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains root && env.contains target do
    throwError "unknown constant {root} or {target}"
  let actual := dependsOn env root target
  unless actual == expected do
    throwError "{root} {if actual then "depends" else "does not depend"} on {target}"

open Lean Elab Command in
/-- Fail if `root` depends on a constant declared in the loaded module `modName`. -/
private def checkNoModuleDependency (root modName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let idx ← match env.getModuleIdx? modName with
    | some idx => pure idx.toNat
    | none => throwError "module {modName} is not loaded"
  unless env.contains root do
    throwError "unknown constant {root}"
  if reaches env root (fun n ↦ (env.getModuleIdxFor? n).map (·.toNat) == some idx) then
    throwError "{root} depends on a constant of {modName}"

-- The vertex-fiber criteria are the shared form of the source proof of Lemma 2.1.3.4.
run_cmd do
  let deduction :=
    ``trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion
  let secondProof := ``trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport
  let directProof := ``trivialKanFibrations_of_isLeftFibration_of_contractibleFibers
  let vertexCriteria := [``rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers,
    ``rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers,
    ``hasLift_positiveBoundary_of_trivial_initialFiber,
    ``exists_initialPrismLift_of_rightFibrations]
  -- The deduction from Proposition 2.1.3.1 uses neither the direct proof nor the
  -- one-sided vertex-fiber criterion.
  checkDependency deduction directProof false
  checkDependency deduction ``trivialKanFibrations_of_isRightFibration_of_contractibleFibers false
  for c in vertexCriteria do
    checkDependency deduction c false
  -- Nor any constant of the shared modules that prove the vertex-fiber criteria.
  for m in [`LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion,
      `LeanFormalizations.Quasicategories.InitialPrismFiberLift,
      `LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint,
      `LeanFormalizations.Quasicategories.FirstOuterHornPrism] do
    checkNoModuleDependency deduction m
  -- Its Kan step is the shared criterion for Kan fibrations.
  checkDependency deduction ``rlp_monomorphisms_of_fibration_of_trivial_vertexFibers true
  -- Nor does it use the proof of Proposition 2.1.3.1.
  checkDependency deduction ``fibration_iff_isIso_leftFibrationTransport_map_homMk false
  checkDependency deduction ``fibration_iff_edgeTransport_homotopyInverse false
  -- The second proof applies Proposition 2.1.3.1 and does not use the direct proof.
  checkDependency secondProof ``fibration_iff_isIso_leftFibrationTransport_map_homMk true
  checkDependency secondProof directProof false
  -- Like the source, the Book's Proposition 2.1.3.1 uses the vertex-fiber criterion.
  checkDependency ``fibration_iff_isIso_leftFibrationTransport_map_homMk
    ``rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers true
  checkDependency directProof ``rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers true

end

end LeftFibrationContractibleFibersTests
