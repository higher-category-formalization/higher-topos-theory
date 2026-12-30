module

public import HigherToposTheory.Chapter6.SpacesSliceHomotopyGroups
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
open LeanFormalizations.Quasicategories (boundaryLastVertex)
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

private abbrev change {T U : SSet.{u}} (i : T ⟶ U) (K : SSet.{u}) :=
  simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)

private theorem inr_change {T U : SSet.{u}} (i : T ⟶ U) (K : SSet.{u}) :
    simplicialJoinInr T K ≫ change i K = simplicialJoinInr U K :=
  (simplicialJoinInr_naturality i (𝟙 K)).trans (Category.id_comp _)

private abbrev last (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n+1] : SSet.{u}) :=
  SSet.const (boundaryLastVertex n)

private theorem limit_iff_fill {C K : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram q ↔ ∀ n (f : simplicialJoin (∂Δ[n+1] : SSet.{u}) K ⟶ C),
      change (last n) K ≫ f = q → ∃ g, change (boundary (n+1)).ι K ≫ g = f := by
  let p := simplicialJoinInr Δ[0] K ≫ q
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hv : (simplicialOvercategoryHomEquiv p _ (SSet.yonedaEquiv.symm v)).val = q := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have hlast (n : ℕ) (a : (∂Δ[n+1] : SSet.{u}) ⟶ simplicialOvercategory p) :
      a.app (op ⦋0⦌) (boundaryLastVertex n) = v ↔
        change (last n) K ≫ (simplicialOvercategoryHomEquiv p _ a).val = q := by
    rw [← simplicialOvercategoryHomEquiv_naturality, ← hv]
    unfold last
    rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp]
    exact ⟨fun h ↦ by rw [h], fun h ↦ SSet.yonedaEquiv.symm.injective
      ((simplicialOvercategoryHomEquiv p _).injective (Subtype.ext h))⟩
  change LeanFormalizations.Quasicategories.IsFinal _ v ↔ _
  constructor
  · intro h n f hf
    have hp : simplicialJoinInr _ K ≫ f = p := by
      unfold p
      rw [← hf, ← Category.assoc, inr_change]
    let a := (simplicialOvercategoryHomEquiv p _).symm ⟨f, hp⟩
    have ha : (simplicialOvercategoryHomEquiv p _ a).val = f :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv p _).apply_symm_apply _)
    obtain ⟨b, hb⟩ := h n a ((hlast n a).2 (by rw [ha, hf]))
    exact ⟨(simplicialOvercategoryHomEquiv p _ b).val, by
      rw [← simplicialOvercategoryHomEquiv_naturality, hb, ha]⟩
  · intro h n a ha
    obtain ⟨g, hg⟩ := h n _ ((hlast n a).1 ha)
    have hp : simplicialJoinInr _ K ≫ g = p := by
      rw [← inr_change (boundary (n+1)).ι K, Category.assoc, hg]
      exact (simplicialOvercategoryHomEquiv p _ a).property
    refine ⟨(simplicialOvercategoryHomEquiv p _).symm ⟨g, hp⟩, ?_⟩
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hg

variable {B C D K T U : SSet.{u}} (z : B ⟶ C)

private def assocIso (A B K : SSet.{u}) :
    simplicialJoin (simplicialJoin A B) K ≅ simplicialJoin A (simplicialJoin B K) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator A B K

/-- Reassociate a cone in `C/z` into a cone in `C`. -/
def flatten (q : simplicialJoin T K ⟶ simplicialOvercategory z) :
    simplicialJoin T (simplicialJoin K B) ⟶ C :=
  (assocIso T K B).inv ≫ (simplicialOvercategoryHomEquiv z _ q).val

private theorem flatten_injective :
    Function.Injective (flatten (K := K) (T := T) z) := by
  intro f g h
  unfold flatten at h
  exact (simplicialOvercategoryHomEquiv z _).injective
    (Subtype.ext ((cancel_epi (assocIso T K B).inv).1 h))

private theorem natural (i : T ⟶ U) (q : simplicialJoin U K ⟶ simplicialOvercategory z) :
    flatten z (change i K ≫ q) = change i (simplicialJoin K B) ≫ flatten z q := by
  have e : change (change i K) B ≫ (assocIso U K B).hom =
      (assocIso T K B).hom ≫ change i (simplicialJoin K B) := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality i (𝟙 K) (𝟙 B)
    rw [← prod_id, CategoryTheory.Functor.map_id] at h
    exact h
  apply (cancel_epi (assocIso T K B).hom).1
  rw [flatten, Iso.hom_inv_id_assoc, simplicialOvercategoryHomEquiv_naturality,
    ← Category.assoc, ← e, Category.assoc, flatten, Iso.hom_inv_id_assoc]

private theorem right (T K B : SSet.{u}) :
    simplicialJoinInr (simplicialJoin T K) B ≫ (assocIso T K B).hom =
      simplicialJoinInr K B ≫ simplicialJoinInr T (simplicialJoin K B) := by
  have e : change (simplicialJoinInr T K) B ≫ (assocIso T K B).hom =
      simplicialJoinInr T (simplicialJoin K B) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator T K B
  rw [← e, ← Category.assoc, inr_change]

private theorem flatten_right (q : simplicialJoin T K ⟶ simplicialOvercategory z) :
    simplicialJoinInr K B ≫ simplicialJoinInr T (simplicialJoin K B) ≫ flatten z q = z := by
  rw [← Category.assoc, ← right, Category.assoc, flatten, Iso.hom_inv_id_assoc]
  exact (simplicialOvercategoryHomEquiv z _ q).property

private theorem unflatten (i : T ⟶ U) (q : simplicialJoin T K ⟶ simplicialOvercategory z)
    (g : simplicialJoin U (simplicialJoin K B) ⟶ C)
    (h : change i (simplicialJoin K B) ≫ g = flatten z q) :
    ∃ a : simplicialJoin U K ⟶ simplicialOvercategory z,
      change i K ≫ a = q ∧ flatten z a = g := by
  let d := (assocIso U K B).hom ≫ g
  have hd : simplicialJoinInr _ B ≫ d = z := by
    unfold d
    rw [← Category.assoc, right, Category.assoc, ← inr_change i, Category.assoc, h,
      flatten_right]
  let a := (simplicialOvercategoryHomEquiv z _).symm ⟨d, hd⟩
  have ha : flatten z a = g := by
    unfold flatten a
    rw [Equiv.apply_symm_apply]
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨a, flatten_injective z ?_, ha⟩
  rw [natural, ha, h]

/-- A cone is limiting in the slice precisely when its reassociation is limiting. -/
theorem isLimitDiagram_iff (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory z) :
    IsLimitDiagram q ↔ IsLimitDiagram (flatten z q) := by
  rw [limit_iff_fill, limit_iff_fill]
  constructor
  · intro h n f hf
    obtain ⟨a, ha, e⟩ := unflatten z (last n) q f hf
    obtain ⟨b, hb⟩ := h n a ha
    exact ⟨flatten z b, by rw [← natural, hb, e]⟩
  · intro h n a ha
    obtain ⟨g, hg⟩ := h n (flatten z a) (by rw [← natural, ha])
    obtain ⟨b, hb, _⟩ := unflatten z _ a g hg
    exact ⟨b, hb⟩

/-- Existence in the slice follows from existence in the base for the
joined diagram, including the chosen structure map to the base point. -/
theorem exists_limit (p : K ⟶ simplicialOvercategory z)
    (h : ∀ d : simplicialJoin K B ⟶ C, ∃ c, IsInfinityLimit d c) :
    ∃ c, IsInfinityLimit p c := by
  let d := (simplicialOvercategoryHomEquiv z _ p).val
  obtain ⟨c, hc⟩ := h d
  let g := (simplicialOvercategoryVertexEquiv d c).val
  have hg : simplicialJoinInr _ _ ≫ g = d := (simplicialOvercategoryVertexEquiv d c).property
  let a := (assocIso (Δ[0] : SSet.{u}) K B).hom ≫ g
  have ha : simplicialJoinInr _ B ≫ a = z := by
    unfold a
    rw [← Category.assoc, right, Category.assoc, hg]
    exact (simplicialOvercategoryHomEquiv z _ p).property
  let q := (simplicialOvercategoryHomEquiv z _).symm ⟨a, ha⟩
  have hq : (simplicialOvercategoryHomEquiv z _ q).val = a :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv z _).apply_symm_apply _)
  have hp : simplicialJoinInr _ _ ≫ q = p := by
    apply (simplicialOvercategoryHomEquiv z _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hq]
    unfold a
    have hi : simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] K ×ₘ 𝟙 B) ≫
        (assocIso Δ[0] K B).hom = simplicialJoinInr Δ[0] (simplicialJoin K B) :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator _ _ _
    rw [← Category.assoc, hi]
    exact hg
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hp⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  change IsLimitDiagram q
  rw [isLimitDiagram_iff, flatten, hq]
  unfold a
  rw [Iso.inv_hom_id_assoc]
  exact (isInfinityLimit_iff_isLimitDiagram d c).1 hc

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
  rw [SliceLimit.isLimitDiagram_iff] at hq ⊢
  have h := hF.isLimitDiagram_postcomp hfin hq
  unfold SliceLimit.flatten pointSliceMap
  rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Category.assoc]
  exact h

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
