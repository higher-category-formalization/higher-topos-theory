module

public import HigherToposTheory.Chapter7.WielandOuterSieveRightKan
public import HigherToposTheory.Chapter6.AdjunctionCounits

import HigherToposTheory.Chapter5.DiagramSliceAdjunction
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitDiagram

/-! # The counit cone on Wieland sieve factorizations

The outer limit cone restricts along the Grothendieck projection. The
right Kan counit then gives a cone on the original total probe diagram.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization
open IntervalCorrespondence (intervalFace)
open SliceClassification (homEdge)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

set_option quotPrecheck false

local notation "U₁" => SSet.uliftFunctor.{1,0}
local notation "TotalIndex" => (U₁).obj (nerve (Total (orbitInclusion p) R)).op
local notation "OuterIndex" => (U₁).obj (nerve R.arrows.category).op
local notation "SpaceTarget" => spaces.{0}
local notation "restrictOuter" => (MonoidalClosed.pre (orbitOuterIndexMap R)).app SpaceTarget

variable (F : (U₁).obj (nerve (WielandObj p)).op ⟶ SpaceTarget)
variable {E : (ihom ((U₁).obj (nerve (Total (orbitInclusion p) R)).op)).obj SpaceTarget ⟶
    (ihom ((U₁).obj (nerve R.arrows.category).op)).obj SpaceTarget}

local notation "probeDiagram" => orbitFactorizationDiagram R F

/-- The diagram obtained by applying the outer extension to the probe diagram. -/
abbrev orbitOuterExtensionDiagram
    (E : (ihom TotalIndex).obj SpaceTarget ⟶ (ihom OuterIndex).obj SpaceTarget) : OuterIndex ⟶ SpaceTarget :=
  (functionSpaceVertexEquiv OuterIndex SpaceTarget).symm (E.app (op ⦋0⦌) (functionSpaceVertexEquiv TotalIndex SpaceTarget probeDiagram))

local notation "outerDiagram[" extension "]" => orbitOuterExtensionDiagram R F extension

/-- The counit at the total probe diagram, as a homotopy on the original total index. -/
@[no_expose] def orbitOuterCounitHomotopy (ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget))) :
    SSet.Homotopy (orbitOuterIndexMap R ≫ outerDiagram[E]) probeDiagram := by
  let e := homEdge ε (functionSpaceVertexEquiv TotalIndex SpaceTarget probeDiagram)
  have h : (E ≫ restrictOuter).app (op ⦋0⦌) (functionSpaceVertexEquiv TotalIndex SpaceTarget probeDiagram) =
      functionSpaceVertexEquiv TotalIndex SpaceTarget (orbitOuterIndexMap R ≫ outerDiagram[E]) := by
    change (restrictOuter).app (op ⦋0⦌) (E.app (op ⦋0⦌)
        (functionSpaceVertexEquiv TotalIndex SpaceTarget probeDiagram)) = _
    exact (congrArg ((restrictOuter).app (op ⦋0⦌))
      (Equiv.apply_symm_apply (functionSpaceVertexEquiv OuterIndex SpaceTarget) _).symm).trans
      (functionSpaceVertexEquiv_pre (orbitOuterIndexMap R) outerDiagram[E])
  exact PlusDiagonalAux.edgeHomotopy (e.ofEq h rfl)

local notation "counitAtProbes" => orbitOuterCounitHomotopy R F

/-- The base cylinder reads back the original counit component over the total diagram. -/
theorem orbitOuterCounitHomotopy_cylinder
    (ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget))) :
    (counitAtProbes ε).h =
      uncurry (SSet.yonedaEquiv.symm
        (homEdge ε (functionSpaceVertexEquiv TotalIndex SpaceTarget probeDiagram)).edge) :=
  Eq.symm rfl

/-- The total cone and its composition witness over the actual counit
cylinder. The initial end is the pullback of the outer cone. -/
structure OrbitOuterCounitCone (ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget)))
    (q : simplicialLeftCone OuterIndex ⟶ SpaceTarget) where
  cylinder : simplicialLeftCone (TotalIndex ⊗ Δ[1]) ⟶ SpaceTarget
  base : simplicialLeftConeDiagram.app _ ≫ cylinder = (counitAtProbes ε).h
  source : simplicialLeftConeFunctor.map (intervalFace TotalIndex 0) ≫ cylinder =
    simplicialLeftConeFunctor.map (orbitOuterIndexMap R) ≫ q

/-- The target of the composition is a cone on the original total probes. -/
def OrbitOuterCounitCone.target {ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget))}
    {q : simplicialLeftCone OuterIndex ⟶ SpaceTarget} (c : OrbitOuterCounitCone R F ε q) :
    simplicialLeftCone TotalIndex ⟶ SpaceTarget :=
  simplicialLeftConeFunctor.map (intervalFace TotalIndex 1) ≫ c.cylinder

theorem OrbitOuterCounitCone.target_base {ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget))}
    {q : simplicialLeftCone OuterIndex ⟶ SpaceTarget} (c : OrbitOuterCounitCone R F ε q) :
    simplicialLeftConeDiagram.app _ ≫ c.target = probeDiagram := by
  rw [OrbitOuterCounitCone.target, ← Category.assoc, ← simplicialLeftConeDiagram.naturality,
    Functor.id_map, Category.assoc, c.base]
  exact (counitAtProbes ε).h₁

private theorem restrict_cone_point {J K : SSet.{1}} (j : J ⟶ K) :
    simplicialLeftConePoint.app J ≫ simplicialLeftConeFunctor.map j =
      simplicialLeftConePoint.app K := by
  rw [← simplicialLeftConePoint.naturality, Functor.const_obj_map]
  exact Category.id_comp _

theorem OrbitOuterCounitCone.target_point
    {ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget))}
    {q : simplicialLeftCone OuterIndex ⟶ SpaceTarget} (c : OrbitOuterCounitCone R F ε q) :
    simplicialLeftConePoint.app _ ≫ c.target = simplicialLeftConePoint.app _ ≫ q := by
  calc
    _ = simplicialLeftConePoint.app _ ≫ c.cylinder := by
      rw [OrbitOuterCounitCone.target, ← Category.assoc, restrict_cone_point]
    _ = _ := by
      rw [← restrict_cone_point (intervalFace TotalIndex 0), Category.assoc, c.source,
        ← Category.assoc, restrict_cone_point]

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the outer cone and compose it with the actual counit, using a
section of restriction to the initial end of the counit cylinder. -/
theorem exists_orbitOuterCounitCone (ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget)))
    (q : simplicialLeftCone OuterIndex ⟶ SpaceTarget) (hq : simplicialLeftConeDiagram.app _ ≫ q = outerDiagram[E]) :
    Nonempty (OrbitOuterCounitCone R F ε q) := by
  let q₀ := simplicialLeftConeFunctor.map (orbitOuterIndexMap R) ≫ q
  have hq₀ : simplicialLeftConeDiagram.app _ ≫ q₀ = orbitOuterIndexMap R ≫ outerDiagram[E] := by
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Functor.id_map, Category.assoc, hq]
  obtain ⟨s⟩ := DiagramSliceAdjunction.exists_postcomposition (counitAtProbes ε)
  let k := (simplicialOvercategoryHomEquiv _ Δ[0]).symm ⟨q₀, hq₀⟩
  let Q := simplicialOvercategoryHomEquiv (counitAtProbes ε).h Δ[0] (k ≫ s.sectionMap)
  refine ⟨⟨Q.val, Q.property, ?_⟩⟩
  have hk : (k ≫ s.sectionMap) ≫
      simplicialOvercategoryRestrict (intervalFace TotalIndex 0) (counitAtProbes ε).h₀ = k := by
    rw [Category.assoc, s.section_source, Category.comp_id]
  have h := congrArg (fun m ↦ (simplicialOvercategoryHomEquiv _ Δ[0] m).val) hk
  rw [simplicialOvercategoryHomEquiv_restrict] at h
  exact h.trans (congrArg Subtype.val (Equiv.apply_symm_apply
    (simplicialOvercategoryHomEquiv _ Δ[0]) ⟨q₀, hq₀⟩))

/-- The comparison with any supplied limiting cone is an edge in the
original cone slice. Its apex is invertible when the counit cone is limiting. -/
theorem OrbitOuterCounitCone.exists_comparison
    {ε : SSet.Homotopy (E ≫ restrictOuter) (𝟙 ((ihom TotalIndex).obj SpaceTarget))}
    {q : simplicialLeftCone OuterIndex ⟶ SpaceTarget} (c : OrbitOuterCounitCone R F ε q)
    (d : simplicialLeftCone TotalIndex ⟶ SpaceTarget)
    (hd : simplicialLeftConeDiagram.app _ ≫ d = probeDiagram) (hdLim : IsLimitDiagram d) :
    ∃ e : (simplicialOvercategory probeDiagram).Edge
        ((simplicialOvercategoryVertexEquiv probeDiagram).symm ⟨c.target, c.target_base⟩)
        ((simplicialOvercategoryVertexEquiv probeDiagram).symm ⟨d, hd⟩),
      IsLimitDiagram c.target ↔
        IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection probeDiagram))) := by
  obtain ⟨e⟩ := exists_coneEdge c.target d c.target_base hd hdLim
  exact ⟨e, isLimitDiagram_iff_isIso_coneEdge hdLim e⟩

end
end HigherToposTheory.WielandProfiniteSite
