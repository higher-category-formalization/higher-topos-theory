module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.TruncationLeftAdjoints
import HigherToposTheory.Chapter5.TruncationEssentialImage
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all Examples.ConnectiveMorphisms
import all Examples.InfinityToposTruncationConnectivity
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Truncation and functors with a right adjoint

Two examples for HTT Corollary 5.5.6.22: precomposition with the truncation functor
`L : C ⟶ τ≤n C` is an equivalence `FunLeft (τ≤n C) D ⟶ FunLeft C D` if `D` is equivalent to an
`(n + 1)`-category.

1. `C` is the ∞-topos of spaces, `n = 0`, and `D = τ≤0 C` is the ∞-category of sets. The identity of
   `D` corresponds to `L` itself, the functor `π₀`. This functor is not constant: it separates the
   point from the set with two elements. It is not an equivalence either: it inverts the map
   `B(ℤ/2) ⟶ pt`.
2. `C = Δ[2]`, `n = -2` and `D = Δ[0]`. Here `C` is not an ∞-topos, and `τ≤(-2) C` consists of the
   final vertex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncationLeftAdjoints

/-! ## Spaces and sets -/

/-- The ∞-category of the `0`-truncated spaces. -/
private abbrev sets : SSet.{1} := (truncatedObjects 0 spaces.{0} : SSet.{1})

/-- The set with elements in `A`, as a `0`-truncated space. -/
private noncomputable def setVertex (A : Type) : sets _⦋0⦌ :=
  ⟨spaces.ofKan (discreteKan A),
    (mem_fullSubcategory_obj_zero _ _).2 (isTruncatedObject_ofKan_discreteKan A)⟩

/-- A left adjoint `L` of the inclusion of the `0`-truncated spaces does not identify two sets which
are not equivalent as spaces. -/
private theorem nonempty_iso_of_iso_map
    {L : spaces.{0} ⟶ sets} (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 spaces.{0}).ι)
    {a b : sets _⦋0⦌} (i : HomotopyCategory.mk (L.app (op ⦋0⦌) a.val) ≅
      HomotopyCategory.mk (L.app (op ⦋0⦌) b.val)) :
    Nonempty (HomotopyCategory.mk a.val ≅ HomotopyCategory.mk b.val) := by
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty 0 spaces.{0})).ordinary
  have := hι.full
  have := hι.faithful
  let c (x : sets _⦋0⦌) : HomotopyCategory.mk (L.app (op ⦋0⦌) x.val) ≅ HomotopyCategory.mk x :=
    (asIso adj.counit).app (HomotopyCategory.mk x)
  exact ⟨(mapHomotopyCategory (truncatedObjects 0 spaces.{0}).ι).mapIso ((c a).symm ≪≫ i ≪≫ c b)⟩

/-- The truncation functor of spaces inverts `B(ℤ/2) ⟶ pt`, which is not an equivalence. -/
private theorem isIso_map_toPt_B2 {L : spaces.{0} ⟶ sets}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 spaces.{0}).ι) :
    IsIso (homMk ((spacesEdge (toPt B2)).map L)) := by
  have hloc : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{0})
      (SSet.yonedaEquiv.symm (spacesEdge (toPt B2)).edge) :=
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num), fun _ hz ↦
        spacesAmbient.isIso_nativePrecomposition (n := 0) _
          ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint) hz⟩
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  change IsIso ((mapHomotopyCategory L).map (homMk (spacesEdge (toPt B2))))
  refine (isIso_iff_coyoneda_map_bijective _).2 fun t ↦ ?_
  induction t using HomotopyCategory.rec with
  | mk t =>
    have h := hloc.bijective_homMk_comp ((mem_fullSubcategory_obj_zero _ _).1 t.property)
    let p := homMk (spacesEdge (toPt B2))
    have hp : (fun s : (mapHomotopyCategory L).obj _ ⟶ HomotopyCategory.mk t ↦
        (mapHomotopyCategory L).map p ≫ s) =
        (adj.homEquiv _ _).symm ∘ (fun s ↦ p ≫ s) ∘ adj.homEquiv _ _ := funext fun s ↦
      ((adj.homEquiv_naturality_left_symm p _).trans
        (congrArg _ (Equiv.symm_apply_apply _ s))).symm
    exact hp ▸ (adj.homEquiv _ _).symm.bijective.comp (h.comp (adj.homEquiv _ _).bijective)

/-- **HTT Corollary 5.5.6.22 for spaces, `n = 0` and `D` the ∞-category of sets.** The truncation
functor `L` separates two objects and inverts a map which is not an equivalence. -/
example : ∃ (L : spaces.{0} ⟶ sets)
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 spaces.{0}).ι),
    SimplicialMap.IsCategoricalEquivalence (truncationLeftAdjointPrecomposition (D := sets) hL) ∧
      IsEmpty (HomotopyCategory.mk (L.app (op ⦋0⦌) (setVertex PUnit).val) ≅
        HomotopyCategory.mk (L.app (op ⦋0⦌) (setVertex Bool).val)) ∧
      IsIso (homMk ((spacesEdge (toPt B2)).map L)) ∧ ¬ IsIso (homMk (spacesEdge (toPt B2))) := by
  obtain ⟨L, hL, h⟩ :=
    spacesTopos.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence (n := 0)
      (by norm_num)
  refine ⟨L, hL, h sets ?_, ⟨fun i ↦ ?_⟩, isIso_map_toPt_B2 hL,
    fun h ↦ not_isIso_basepoint (isIso_of_isIso_toPt basepoint h)⟩
  · refine ((tfae_categoricalEquivalence_isNCategory (C := sets) (n := 0 + 1)
      (by norm_num)).out 2 3).2 fun x y ↦ ?_
    exact IsTruncatedObject.of_fullSubcategory ((mem_fullSubcategory_obj_zero _ _).1 y.property) x
  · obtain ⟨j⟩ := nonempty_iso_of_iso_map hL i
    exact not_isIso_toPt_discBool ((isTruncatedMorphism_neg_two_iff_isIso _).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism
        ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt) _).1
          ((isTruncatedObject_iff_of_iso j _).1
            ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt))))

/-! ## A simplex -/

private abbrev triangle : SSet.{0} := Δ[2]
private abbrev vertex (i : Fin 3) : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem truncated_eq_hFinal :
    truncatedObjectProperty (-2) triangle = hFinal triangle := by
  let : triangle.Quasicategory := quasicategory_stdSimplex 2
  funext c
  exact propext ((isTruncatedObject_neg_two_iff_isFinal _).trans
    (SimplicialMap.isHFinal_iff_isFinal _).symm)

/-- Non-vacuous instantiation of HTT Corollary 5.5.6.22 on `C = Δ[2]`, `D = Δ[0]`,
and `n = -2` (so `D` is an `(n + 1) = (-1)`-category), also witnessing that
`τ≤(-2) Δ[2]` is strictly smaller than `Δ[2]`. -/
example :
    vertex 0 ∉ (truncatedObjects (-2) triangle).obj (op ⦋0⦌) ∧
    ∃ (R : triangle ⟶ (truncatedObjects (-2) triangle : SSet.{0}))
      (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects (-2) triangle).ι),
      let : triangle.Quasicategory := quasicategory_stdSimplex 2
      let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
      SimplicialMap.IsCategoricalEquivalence
        (truncationLeftAdjointPrecomposition (D := (Δ[0] : SSet.{0})) hR) := by
  let : triangle.Quasicategory := quasicategory_stdSimplex 2
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  have hnot0 : vertex 0 ∉ (truncatedObjects (-2) triangle).obj (op ⦋0⦌) := by
    intro h0
    have hf0 : IsFinal triangle (vertex 0) :=
      (isTruncatedObject_neg_two_iff_isFinal (vertex 0)).1
        ((mem_fullSubcategory_obj_zero _ (vertex 0)).1 h0)
    obtain ⟨e, he₁, he₀⟩ := hf0.exists_hom (vertex 2)
    have hs : e 0 = 2 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₁
    have ht : e 1 = 0 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₀
    have hle : (2 : Fin 3) ≤ 0 := by
      rw [← hs, ← ht]
      exact (stdSimplex.objEquiv e).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    exact (by decide : ¬ (2 : Fin 3) ≤ 0) hle
  have h2 : SimplicialMap.IsHFinal (vertex 2) :=
    (SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_stdSimplex_two_two
  have hrefl : IsReflectiveSubcategory (truncatedObjectProperty (-2) triangle) :=
    truncated_eq_hFinal ▸ isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨vertex 2, h2⟩
  obtain ⟨R, hR⟩ := hrefl
  refine ⟨hnot0, R, hR, ?_⟩
  exact truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory
    (n := -2) (le_refl (-2)) hR
    ⟨(Δ[0] : SSet.{0}), 𝟙 (Δ[0] : SSet.{0}), isNCategory_stdSimplex_zero (-2 + 1),
      SimplicialMap.IsCategoricalEquivalence.id _⟩

end HigherToposTheory.Examples.TruncationLeftAdjoints
