module

import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all Examples.KanEilenbergMacLaneDelooping
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.ConnectiveMorphisms

/-!
# Cohomological dimension of the `∞`-topos of spaces from global sections

The `∞`-topos of spaces has homotopy dimension `0`, so every `n`-connective truncated space has a
point. By the unconditional half of HTT Theorem 7.2.2.29, in the form of Definition 7.2.2.18, the
`∞`-topos of spaces then has cohomological dimension `≤ n` for every `n`. For `n = 0` and degree `1`
this applies to `B(ℤ/2)`, which is not final: the vanishing is not the trivial statement about
final objects.

For `n ≥ 2`, spaces satisfy the hypothesis `GerbeObstructionClasses`: every gerbe has a point, so
the trivial class in the final object is its obstruction class. The equivalence of Theorem 7.2.2.29
then applies to `K(ℤ/2, 2)`, a `2`-gerbe which is not final.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory Opposite SSet
open SimplicialEilenbergMacLane
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_one arrowVertexOfEdge_endpoint_zero)
open HigherToposTheory.HomotopyVsCohomologicalDim (HasTruncatedConnectiveGlobalSections
  HasEilenbergMacLaneCohomologicalDimLE hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.GerbesCohomologicalDimension

noncomputable section

attribute [local instance] LeanFormalizations.Quasicategories.kanComplex_standardPoint

/-- In spaces, every `n`-connective truncated object has a point, for every `n`. -/
theorem hasTruncatedConnectiveGlobalSections_spaces (n : ℕ) :
    HasTruncatedConnectiveGlobalSections spaces.{0} (spaces.ofKan (KanCat.of pt)) n := by
  have := spacesAmbient.quasicategory
  exact hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE isFinal_pt
    (HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_mono (by exact_mod_cast Nat.zero_le n)
      (hasHomotopyDimensionLE_zero_spaces isFinal_pt))

/-- The `∞`-topos of spaces has cohomological dimension `≤ n` (HTT Definition 7.2.2.18) for every
`n`, by the unconditional half of HTT Theorem 7.2.2.29. -/
theorem hasCohomologicalDimensionLE_spaces (n : ℕ) :
    HasCohomologicalDimensionLE spaces.{0} (spaces.ofKan (KanCat.of pt)) n :=
  isInfinityTopos_spaces.hasCohomologicalDimensionLE_of_hasTruncatedConnectiveGlobalSections
    isFinal_pt (hasTruncatedConnectiveGlobalSections_spaces n)

/-- Any two global sections of `B(ℤ/2)` are homotopic: the case `n = 0`, degree `1`. -/
theorem subsingleton_globalSection_xB2 :
    Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶ HomotopyCategory.mk xB2) := by
  have := spacesAmbient.quasicategory
  have hEM := HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory.1
    (HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections
      isInfinityTopos_spaces isFinal_pt (hasTruncatedConnectiveGlobalSections_spaces 0))
  have h := (hEM 1 (by decide) _ isEilenbergMacLaneObject_pointedB2).2
  rwa [pointedB2, arrowVertexOfEdge_endpoint_one] at h

-- `B(ℤ/2)` is not final, but its global sections are unique up to homotopy.
example : ¬ IsFinal spaces.{0} xB2 ∧
    Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶ HomotopyCategory.mk xB2) :=
  ⟨not_isFinal_xB2, subsingleton_globalSection_xB2⟩

/-! ### Gerbe obstruction classes and the converse -/

/-- Spaces satisfy `GerbeObstructionClasses`. A `k`-gerbe has a point because it is connective, and
its class is the unique class in the final object, which is an Eilenberg-MacLane object of every
degree. -/
theorem gerbeObstructionClasses_spaces :
    GerbeObstructionClasses spaces.{0} (spaces.ofKan (KanCat.of pt)) := by
  have := spacesAmbient.quasicategory
  intro k _ x hx
  obtain ⟨hxt, hxc⟩ := hx
  obtain ⟨s⟩ := hasTruncatedConnectiveGlobalSections_spaces k x hxc ⟨k, hxt⟩
  let p := arrowVertexOfEdge (Edge.id (spaces.ofKan (KanCat.of pt)))
  have h₀ : (arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) p = spaces.ofKan (KanCat.of pt) :=
    arrowVertexOfEdge_endpoint_zero _
  have hp : IsEilenbergMacLaneObject (k + 1) p :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).2 ⟨isFinal_pt,
      ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by omega),
      (isNConnectiveObject_iff isFinal_pt (Edge.id _)).2 (isNConnective_of_isIso _ (by rw [HomotopyCategory.homMk_id]; infer_instance) _)⟩
  let e := eqToHom (congrArg HomotopyCategory.mk h₀.symm)
  exact ⟨p, e ≫ homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p),
    hp, fun _ ↦ ⟨e, rfl⟩, fun _ ↦ ⟨homMk s⟩⟩

/-- `K(ℤ/2, 2)` as an object of `spaces`. -/
abbrev xK2 : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of (cocycles (ZMod 2) 2 : SSet.{0}))

private theorem isFinal_point : IsFinal spaces.{0} (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) :=
  (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_spaces_iff (-2) _).2
    ((isHomotopyTruncated_iff_exists_simplex_extension _).2 fun _ _ _ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩))

/-- `K(ℤ/2, 2)` is a `2`-gerbe. -/
theorem isGerbe_two_xK2 : IsGerbe 2 xK2 :=
  ⟨(isTruncatedObject_spaces_iff _ _).2 kZModTwo_isHomotopyTruncated,
    (isNConnectiveObject_iff isFinal_point _).2 kZModTwo_isNConnective⟩

/-- The `2`-cochain on `Δ[3]` which is `1` on the face opposite the vertex `0`. -/
private def faceCochain : (cochains (ZMod 2) 2 : SSet.{0}).obj (op ⦋3⦌) :=
  ⟨fun α ↦ if α = SimplexCategory.δ 0 then 1 else 0, fun α hα ↦ ite_eq_right fun h ↦ hα (by
    subst h; infer_instance)⟩

/-- The sphere `∂Δ[3] ⟶ K(ℤ/2, 2)` with the faces of `faceCochain`. -/
private def sphere : (∂Δ[3] : SSet.{0}) ⟶ (cocycles (ZMod 2) 2 : SSet.{0}) where
  app m := ↾fun s ↦ ⟨(cochains (ZMod 2) 2 : SSet.{0}).map (stdSimplex.objEquiv s.1).op
    faceCochain, by
      change cobdry (fun α ↦ faceCochain.1 (α ≫ stdSimplex.objEquiv s.1)) = 0
      funext β
      rw [cobdry_comp]
      refine isNormalized_cobdry faceCochain.2 (β ≫ stdSimplex.objEquiv s.1) fun _ ↦ ?_
      have hs : ¬ Function.Surjective (stdSimplex.objEquiv s.1).toOrderHom := s.2
      refine hs (Finite.surjective_of_injective (f := fun j ↦
        (stdSimplex.objEquiv s.1).toOrderHom (β.toOrderHom j)) ?_ |>.of_comp)
      exact (SimplexCategory.mono_iff_injective (f := β ≫ stdSimplex.objEquiv s.1)).1 ‹_›⟩

/-- `K(ℤ/2, 2)` is not final: a sphere `∂Δ[3]` in it does not fill. -/
theorem not_isFinal_xK2 : ¬ IsFinal spaces.{0} xK2 := by
  intro h
  have h' := (isTruncatedObject_spaces_iff (-2) _).1 ((isTruncatedObject_neg_two_iff_isFinal _).2 h)
  obtain ⟨b, hb⟩ := (isHomotopyTruncated_iff_exists_simplex_extension _).1 h' 3 (by decide) sphere
  let z : (cocycles (ZMod 2) 2 : SSet.{0}).obj (op ⦋3⦌) := yonedaEquiv b
  have hface (i : Fin 4) : z.1.1 (SimplexCategory.δ i) =
      if SimplexCategory.δ i = SimplexCategory.δ (0 : Fin 4) then 1 else 0 := by
    have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ i) ∈
        (∂Δ[3] : (Δ[3] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := fun hsurj ↦ by
      obtain ⟨j, hj⟩ := hsurj i
      exact Fin.succAbove_ne i j hj
    have h₁ := congrArg (fun f ↦ (f.app (op ⦋2⦌) ⟨_, hmem⟩).1.1 (𝟙 ⦋2⦌)) hb
    have h₂ : b.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (SimplexCategory.δ i)) =
        (cocycles (ZMod 2) 2 : SSet.{0}).map (SimplexCategory.δ i).op z := by
      rw [← yonedaEquiv_symm_app_objEquiv_symm]
      simp [z]
    have h₃ := h₁.symm.trans (congrArg (fun y : (cocycles (ZMod 2) 2 : SSet.{0}).obj (op ⦋2⦌) ↦
      y.1.1 (𝟙 ⦋2⦌)) h₂)
    have h₄ : faceCochain.1 (𝟙 ⦋2⦌ ≫ stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm
        (SimplexCategory.δ i))) = z.1.1 (𝟙 ⦋2⦌ ≫ SimplexCategory.δ i) := h₃
    rw [Equiv.apply_symm_apply, Category.id_comp] at h₄
    exact h₄.symm
  have hz : cobdry z.1.1 (𝟙 ⦋3⦌) = 0 := congrFun z.2 _
  change ∑ i : Fin 4, ((-1 : ℤ) ^ (i : ℕ)) • z.1.1 (SimplexCategory.δ i ≫ 𝟙 ⦋3⦌) = 0 at hz
  simp only [Category.comp_id, hface] at hz
  revert hz
  decide

/-- The converse of HTT Theorem 7.2.2.29 on spaces gives a point of `K(ℤ/2, 2)`, which is not
final. -/
theorem nonempty_globalSection_xK2 :
    Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xK2) :=
  (isInfinityTopos_spaces.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections
    isFinal_pt le_rfl gerbeObstructionClasses_spaces).1 (hasCohomologicalDimensionLE_spaces 2)
      xK2 isGerbe_two_xK2.2 ⟨_, isGerbe_two_xK2.1⟩

-- The converse of HTT Corollary 7.2.2.30 on spaces, with the same hypothesis discharged.
example : HasHomotopyDimensionLE spaces.{0} (spaces.ofKan (KanCat.of pt)) (2 : ℕ) ↔
    HasEilenbergMacLaneCohomologicalDimLE spaces.{0} (spaces.ofKan (KanCat.of pt)) (2 : ℕ) :=
  isInfinityTopos_spaces
    |>.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_of_gerbeObstructionClasses
      isFinal_pt le_rfl ⟨0, hasHomotopyDimensionLE_zero_spaces isFinal_pt⟩
      gerbeObstructionClasses_spaces

example : ¬ IsFinal spaces.{0} xK2 ∧ IsGerbe 2 xK2 ∧
    Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xK2) :=
  ⟨not_isFinal_xK2, isGerbe_two_xK2, nonempty_globalSection_xK2⟩

end

end HigherToposTheory.Examples.GerbesCohomologicalDimension
