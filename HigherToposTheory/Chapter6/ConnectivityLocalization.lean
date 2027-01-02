module

public import HigherToposTheory.Chapter6.SpacesSliceHomotopyGroups
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Left exact transport of the connectivity tests

[HTT Proposition 6.5.1.16(4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=681),
as used in Lemma 6.5.3.10. A limit over `K` in the slice at `z` is a limit
in the base indexed by `K ⋆ Δ[0]`, not in general by `K`. We compare the
actual cones by reassociation, including the restriction to the last vertex.
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A left exact left adjoint preserves the degree-zero connectivity test. -/
theorem IsEffectiveEpimorphism.map_of_leftExact_leftAdjoint {C D : SSet.{u}}
    {F : C ⟶ D} {G : D ⟶ C} (hF : IsLeftExact F) (adj : IsQuasicategoryLeftAdjoint F G)
    {a b : C _⦋0⦌} {f : Edge a b} (hf : IsEffectiveEpimorphism f) :
    IsEffectiveEpimorphism (f.map F) := by
  let := hF.1
  let := hF.2.1
  exact hf.map_of_isLeftExact hF adj.isColimitDiagram_comp

namespace SliceLimit

variable {B C D K T U : SSet.{u}} (z : B ⟶ C)

private def assocIso (A B K : SSet.{u}) :
    simplicialJoin (simplicialJoin A B) K ≅ simplicialJoin A (simplicialJoin B K) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator A B K

/-- Reassociate a cone in `C/z` into a cone in `C`. -/
def flatten (q : simplicialJoin T K ⟶ simplicialOvercategory z) :
    simplicialJoin T (simplicialJoin K B) ⟶ C :=
  (assocIso T K B).inv ≫ (simplicialOvercategoryHomEquiv z _ q).val

/-- A cone is limiting in the slice precisely when its reassociation is limiting. -/
theorem isLimitDiagram_iff (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory z) :
    IsLimitDiagram q ↔ IsLimitDiagram (flatten z q) := by
  have h := isLimitDiagram_overcategory_iff z q
  rw [overcategoryAmbientCone_eq z q] at h
  erw [overcategoryJoinDiagram_eq z q] at h
  exact h

/-- Existence in the slice follows from existence in the base for the
joined diagram, including the chosen structure map to the base point. -/
theorem exists_limit (p : K ⟶ simplicialOvercategory z)
    (h : ∀ d : simplicialJoin K B ⟶ C, ∃ c, IsInfinityLimit d c) :
    ∃ c, IsInfinityLimit p c := by
  let d := (simplicialOvercategoryHomEquiv z _ p).val
  obtain ⟨c, hc⟩ := h d
  let r := (simplicialOvercategoryVertexEquiv d c).val
  have hr : simplicialJoinInr _ _ ≫ r = d := (simplicialOvercategoryVertexEquiv d c).property
  have hlim : IsLimitDiagram r := (isInfinityLimit_iff_isLimitDiagram d c).1 hc
  obtain ⟨q, hq, _, hqLim⟩ := exists_limitDiagram_overcategory z p
    (hr.trans (overcategoryJoinDiagram_eq z p).symm) hlim
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact hqLim

end SliceLimit

/-- Left exact functors preserve finite limits in the actual point slices. -/
theorem IsLeftExact.isLimitDiagram_pointSliceMap {C D K : SSet.{u}} {F : C ⟶ D}
    (hF : IsLeftExact F) (z : C _⦋0⦌) (hK : K.Finite)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶
      simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ pointSliceMap F z) := by
  have hfin : (simplicialJoin K (Δ[0] : SSet.{u})).Finite :=
    ⟨Finite.of_injective _ (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding
      K (Δ[0] : SSet.{u})).injective⟩
  exact isLimitDiagram_comp_pointSliceMap F z hq (fun _ hr ↦ hF.isLimitDiagram_postcomp hfin hr)

/-- Right adjoints preserve truncated objects. The unit comparison uses
right mapping spaces of opposites, so both reversals are needed. -/
theorem IsQuasicategoryLeftAdjoint.isTruncatedObject_right {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint F G) {k : ℤ} {t : D _⦋0⦌}
    (ht : IsTruncatedObject k t) : IsTruncatedObject k (G.app (Opposite.op ⦋0⦌) t) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 adj
  intro x
  let e := η.mappingSpaceComparison x t
  have he : simplicialGeometricWeakEquivalences e :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map e).2 (hη x t)
  have rev {A : SSet.{u}} [A.Quasicategory] (a b : A _⦋0⦌) :=
    (isHomotopyTruncated_rightMappingSpace_op_iff a b k).symm.trans
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso (X := A.op)
          (opObjEquiv.symm b) (opObjEquiv.symm a)).hom) k)
  exact (rev x _).2 ((isHomotopyTruncated_iff_of_geometricWeakEquivalence he k).1
    ((rev _ t).1 (ht (F.app (Opposite.op ⦋0⦌) x))))

namespace ConnectivityLocalization

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H

variable {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}

set_option backward.isDefEq.respectTransparency false in
private theorem natural_edge (η : AdjunctionUnitTransformation F G)
    {x y : C _⦋0⦌} (e : Edge x y) :
    eEdge e ≫ eEdge (η.component y) = eEdge (η.component x) ≫ eEdge ((e.map F).map G) := by
  apply (eHomEquiv H).injective
  rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp,
    ← LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp]
  change homotopyEnrichmentEdge e ≫ eHomWhiskerLeft H (eVertex C x) (eEdge (LocalizationUnit.app (L := F ≫ G) η y)) =
    homotopyEnrichmentEdge (e.map (F ≫ G)) ≫ preHom (eEdge (LocalizationUnit.app (L := F ≫ G) η x)) _
  rw [preHom_naturality, ← Category.assoc, homotopyEnrichmentEdge_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem natural_precompose (η : AdjunctionUnitTransformation F G)
    {x y : C _⦋0⦌} (e : Edge x y) (t : D _⦋0⦌) :
    preHom (eEdge (e.map F)) (eVertex D t) ≫ η.geometricHomMap x t =
      η.geometricHomMap y t ≫ preHom (eEdge e) (eVertex C (G.app (op ⦋0⦌) t)) := by
  let z := eVertex C (G.app (op ⦋0⦌) t)
  have h := congrArg (fun f ↦ preHom f z) (natural_edge η e)
  dsimp only at h
  rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp] at h
  have hmap := preHom_map G (e.map F) t
  change _ ≫ (homotopyHomMap G (x := F.app (op ⦋0⦌) x) (y := t) rfl rfl ≫
    preHom (eEdge (η.component x)) z) =
      (homotopyHomMap G (x := F.app (op ⦋0⦌) y) (y := t) rfl rfl ≫
        preHom (eEdge (η.component y)) z) ≫ preHom (eEdge e) z
  rw [← Category.assoc, hmap, Category.assoc, Category.assoc, h]

/-- Universality into truncated objects transfers across the adjunction
when the image target is truncated (in particular when it is final). -/
theorem map_unit [C.Quasicategory] [D.Quasicategory]
    (adj : IsQuasicategoryLeftAdjoint F G) {k : ℤ} {x y : C _⦋0⦌} (e : Edge x y)
    (he : IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm e.edge))
    (hy : IsTruncatedObject k (F.app (op ⦋0⦌) y)) :
    IsLocalizationMorphism (truncatedObjectProperty k D) (SSet.yonedaEquiv.symm (e.map F).edge) := by
  rw [isLocalizationMorphism_iff_isIso_precompose_edge] at he ⊢
  refine ⟨hy, fun t ht ↦ ?_⟩
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 adj
  have hx : IsIso (η.geometricHomMap x t) := η.isIso_geometricHomMap hη x t
  have hyt : IsIso (η.geometricHomMap y t) := η.isIso_geometricHomMap hη y t
  have hi : IsIso (preHom (eEdge e) (eVertex C (G.app (op ⦋0⦌) t))) :=
    he.2 _ (adj.isTruncatedObject_right (t := t) ht)
  apply (@isIso_comp_right_iff _ _ _ _ _ (preHom (eEdge (e.map F)) (eVertex D t)) (η.geometricHomMap x t) hx).1
  rw [natural_precompose]
  exact IsIso.comp_isIso' hyt hi

private theorem slice_limits
    (hC : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    (z : C _⦋0⦌) : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶
      simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C), ∃ c, IsInfinityLimit p c := by
  intro K hK p
  apply SliceLimit.exists_limit _ p
  exact hC ⟨Finite.of_injective _ (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding
    K (Δ[0] : SSet.{u})).injective⟩

/-- The induced point-slice functor is again a left exact left adjoint. -/
theorem pointSlice (lex : IsLeftExact F) (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    (z : C _⦋0⦌) : IsLeftExact (pointSliceMap F z) ∧
      ∃ R, IsQuasicategoryLeftAdjoint (pointSliceMap F z) R := by
  let := lex.1
  let := lex.2.1
  let c := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let := quasicategory_simplicialOvercategory c
  let := quasicategory_simplicialOvercategory
    (SSet.const (F.app (op ⦋0⦌) z) : (Δ[0] : SSet.{u}) ⟶ D)
  constructor
  · apply (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.mpr (fun K h ↦ slice_limits hC z h)) _).2
    exact fun _ h _ ↦ lex.isLimitDiagram_pointSliceMap z h
  · rw [pointSliceMap_eq]
    have aux {A B B' : SSet.{u}} (l : A ⟶ B) (h : B = B')
        (hl : ∃ r, IsQuasicategoryLeftAdjoint l r) :
        ∃ r, IsQuasicategoryLeftAdjoint (l ≫ eqToHom h) r := by
      subst B'
      simpa using hl
    exact aux _ _ (SliceAdjunction.exists_sliceRightAdjoint adj (hC inferInstance) c)

/-- Transport the cotensor, its evaluation and its relative truncation unit. -/
theorem map_group (lex : IsLeftExact F) (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    {x : C _⦋0⦌} {n : ℕ} (h : HasTrivialHomotopyGroup x n) :
    HasTrivialHomotopyGroup (F.app (op ⦋0⦌) x) n := by
  obtain ⟨q, hconst, hq, a, ev, hev, t, ht, unit, hu⟩ := h
  refine ⟨q ≫ F, by rw [← Category.assoc, hconst, SSet.const_comp],
    lex.isLimitDiagram_postcomp (inferInstanceAs (∂Δ[n + 1] : SSet.{u}).Finite) hq, _, ev.map F, ?_, ?_⟩
  · rw [← Category.assoc, ← hev, SSet.yonedaEquiv_symm_comp]
    rfl
  obtain ⟨hQ, R, hR⟩ := pointSlice lex adj hC x
  let := hQ.1
  let := hQ.2.1
  have ht' := (isTruncatedObject_neg_two_iff_isFinal _).2
    (hQ.isFinal_image ((isTruncatedObject_neg_two_iff_isFinal _).1 ht))
  refine ⟨_, ht', ?_⟩
  rw [← pointSliceMap_overcategoryVertex]
  exact ⟨unit.map (pointSliceMap F x), map_unit hR unit hu (ht'.mono (by decide))⟩

end ConnectivityLocalization

/-- HTT Proposition 6.5.1.16(4), for any left exact left adjoint with a
finitely complete source. No existence of truncation functors is needed. -/
theorem IsNConnective.map_of_leftExact_leftAdjoint {C D : SSet.{u}}
    {F : C ⟶ D} {G : D ⟶ C} (lex : IsLeftExact F) (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    {n : WithBot (WithTop ℕ)} {a b : C _⦋0⦌} {f : Edge a b} (hf : IsNConnective n f) :
    IsNConnective n (f.map F) := by
  cases n with
  | bot => trivial
  | coe n =>
    obtain ⟨h₀, h⟩ := hf
    refine ⟨h₀.map_of_leftExact_leftAdjoint lex adj, fun k hk ↦ ?_⟩
    obtain ⟨hQ, R, hR⟩ := ConnectivityLocalization.pointSlice lex adj hC b
    rw [← pointSliceMap_overcategoryVertex]
    exact ConnectivityLocalization.map_group hQ hR
      (ConnectivityLocalization.slice_limits hC b) (h k hk)

end

end HigherToposTheory
