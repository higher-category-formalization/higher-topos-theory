module

public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import all HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Mapping spaces in slices of spaces (HTT Corollary 6.5.1.14 in `S`)

[HTT Proposition 6.5.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678),
[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679).
The localization test of an edge of the coherent nerve of a Kan-enriched simplicial
category, read off from the precomposition maps of mapping spaces.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift toUnit)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open HigherToposTheory HigherToposTheory.CovariantMappingSimplexMixedHoms
open scoped Simplicial

universe u
noncomputable section
namespace HigherToposTheory.SpacesSliceMapping

local notation "ℌ" => realizedHom coherentRealization coherentRealizationVerticesIso
local notation "ρ" => realizedHomMap coherentRealization coherentRealizationVerticesIso
local notation "v" => vertex coherentRealization coherentRealizationVerticesIso

variable {K : SmallSimplicialCategory.{u}}

theorem yonedaEquiv_eq_counit {n : SimplexCategory}
    (e : (SSet.stdSimplex.obj n : SSet.{u}) ⟶ simplicialNerveFunctor.obj K) :
    SSet.yonedaEquiv e = (coherentRealizationStdSimplexIso.app n).inv ≫
      coherentRealization.map e ≫ coherentRealizationAdjunction.counit.app K := by
  have h := coherentRealizationAdjunction_generator (coherentRealizationAdjunction.counit.app K) e
  rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h
  exact h


local notation "ε" => coherentRealizationAdjunction.counit.app K

set_option backward.isDefEq.respectTransparency false in
theorem realizedEdge_counit (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj K) {b c : K}
    (hb : (ε).obj (v (edgeVertex e 0)) = b) (hc : (ε).obj (v (edgeVertex e 1)) = c)
    (hb' : (SSet.yonedaEquiv e).obj coherentIntervalSource = b)
    (hc' : (SSet.yonedaEquiv e).obj coherentIntervalTarget = c) :
    realizedEdge e ≫ homMap (ε) hb hc =
      coherentIntervalPathIso.hom ≫ homMap (SSet.yonedaEquiv e) hb' hc' := by
  rw [realizedEdge, intervalPoint, coherentIntervalPathIso_hom, Category.assoc, Category.assoc]
  congr 1
  rw [realizedHomMap, ← Category.assoc, homMap_comp rfl _ _ _ _
      ((congrArg (coherentRealization.map e).obj (interval_realizedVertex_inv 0)).trans
        (vertex_map _ _ e _))
      ((congrArg (coherentRealization.map e).obj (interval_realizedVertex_inv 1)).trans
        (vertex_map _ _ e _))]
  exact homMap_comp (H := SSet.yonedaEquiv e)
    (by rw [yonedaEquiv_eq_counit e, ← Category.assoc]; rfl) _ _ _ _ hb' hc'


theorem isIso_geometricMap_iff {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toSimplicialGeometricHomotopyCategory.map f) ↔ simplicialGeometricWeakEquivalences f := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  let L₁ := toSimplicialGeometricHomotopyCategory.{u}
  let L₂ := toKanHomotopyCategory.{u}
  exact (isIso_iff_of_reflects_iso (L₁.map f)
    (Localization.uniq L₁ L₂ simplicialGeometricWeakEquivalences).functor).symm.trans
    (NatIso.isIso_map_iff (Localization.compUniqFunctor L₁ L₂ simplicialGeometricWeakEquivalences) f)

theorem coherentNerveEdgeOfPoint_counit {b c : K} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (hb : (ε).obj (v (edgeVertex (coherentNerveEdgeOfPoint u).val 0)) = b)
    (hc : (ε).obj (v (edgeVertex (coherentNerveEdgeOfPoint u).val 1)) = c) :
    realizedEdge (coherentNerveEdgeOfPoint u).val ≫ homMap (ε) hb hc = u := by
  have h := coherentNerveEdgeEquiv_apply (coherentNerveEdgeOfPoint u)
  have h' : coherentNerveEdgeEquiv b c (coherentNerveEdgeOfPoint u) = SSet.unitHomEquiv _ u := by
    rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  rw [realizedEdge_counit _ hb hc ((coherentNerveEdge_source _).symm.trans
    (coherentNerveEdgeOfPoint u).property.1) ((coherentNerveEdge_target _).symm.trans
    (coherentNerveEdgeOfPoint u).property.2)]
  exact ((SSet.unitHomEquiv _).injective (h'.symm.trans h)).symm


theorem homMap_precomp {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) {x y z : A}
    {x' y' z' : B} (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z')
    (w : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    (lift (toUnit _ ≫ w) (𝟙 _) ≫ eComp SSet.{u} x y z) ≫ homMap F hx hz =
      homMap F hy hz ≫ lift (toUnit _ ≫ w ≫ homMap F hx hy) (𝟙 _) ≫
        eComp SSet.{u} x' y' z' := by
  subst hx hy hz
  simp only [homMap, eqToHom_refl, Category.comp_id, Category.assoc]
  rw [EnrichedFunctor.map_comp]
  simp only [CartesianMonoidalCategory.lift_map_assoc, CartesianMonoidalCategory.comp_lift_assoc,
    Category.comp_id, CartesianMonoidalCategory.comp_toUnit_assoc, Category.assoc,
    Category.id_comp]


local instance twoOutOfThree :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

theorem weakEquivalence_homMap_iff {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B) {x y : A}
    {x' y' : B} (hx : F.obj x = x') (hy : F.obj y = y') :
    simplicialGeometricWeakEquivalences (homMap F hx hy) ↔
      simplicialGeometricWeakEquivalences (F.map x y) := by
  subst hx hy
  simp only [homMap, eqToHom_refl, Category.comp_id]

theorem edgePrecomp_counit (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj K)
    (z : (simplicialNerveFunctor.obj K) _⦋0⦌) {b c d : K}
    (hb : (ε).obj (v (edgeVertex e 0)) = b) (hc : (ε).obj (v (edgeVertex e 1)) = c)
    (hd : (ε).obj (v z) = d) :
    edgePrecomp e z ≫ homMap (ε) hb hd = homMap (ε) hc hd ≫
      lift (toUnit _ ≫ realizedEdge e ≫ homMap (ε) hb hc) (𝟙 _) ≫ eComp SSet.{u} b c d := by
  rw [edgePrecomp_eq]
  exact homMap_precomp (ε) hb hc hd (realizedEdge e)

variable [hK : ∀ a b : K, (a ⟶[SSet.{u}] b).KanComplex]

theorem weakEquivalence_edgePrecomp_iff (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj K)
    (z : (simplicialNerveFunctor.obj K) _⦋0⦌) {b c d : K}
    (hb : (ε).obj (v (edgeVertex e 0)) = b) (hc : (ε).obj (v (edgeVertex e 1)) = c)
    (hd : (ε).obj (v z) = d) :
    simplicialGeometricWeakEquivalences (edgePrecomp e z) ↔
      simplicialGeometricWeakEquivalences
        (lift (toUnit _ ≫ realizedEdge e ≫ homMap (ε) hb hc) (𝟙 _) ≫ eComp SSet.{u} b c d) := by
  have w₁ : simplicialGeometricWeakEquivalences (homMap (ε) hb hd) :=
    (weakEquivalence_homMap_iff _ _ _).2 (coherentNerveCounit_geometricWeakEquivalence_vertex K _ _)
  have w₂ : simplicialGeometricWeakEquivalences (homMap (ε) hc hd) :=
    (weakEquivalence_homMap_iff _ _ _).2 (coherentNerveCounit_geometricWeakEquivalence_vertex K _ _)
  have hsq := edgePrecomp_counit e z hb hc hd
  constructor
  · intro h
    have h' : simplicialGeometricWeakEquivalences (homMap (ε) hc hd ≫
        lift (toUnit _ ≫ realizedEdge e ≫ homMap (ε) hb hc) (𝟙 _) ≫ eComp SSet.{u} b c d) := by
      rw [← hsq]; exact MorphismProperty.comp_mem _ _ _ h w₁
    exact MorphismProperty.of_precomp _ _ _ w₂ h'
  · intro h
    have h' : simplicialGeometricWeakEquivalences (edgePrecomp e z ≫ homMap (ε) hb hd) := by
      rw [hsq]; exact MorphismProperty.comp_mem _ _ _ w₂ h
    exact MorphismProperty.of_postcomp _ _ _ w₁ h'

omit hK in
theorem edgeVertex_coherentNerveEdgeOfPoint {b c : K} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    edgeVertex (coherentNerveEdgeOfPoint u).val 0 = (coherentNerveVertexEquiv K).symm b ∧
      edgeVertex (coherentNerveEdgeOfPoint u).val 1 = (coherentNerveVertexEquiv K).symm c := by
  have h₁ := (coherentNerveEdgeOfPoint u).property.1
  have h₂ := (coherentNerveEdgeOfPoint u).property.2
  rw [SSet.yonedaEquiv_comp] at h₁ h₂
  have e₁ : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) =
      intervalVertex.{u} 0 := by
    apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
  have e₀ : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) =
      intervalVertex.{u} 1 := by
    apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
  rw [e₁] at h₁
  rw [e₀] at h₂
  exact ⟨(Equiv.eq_symm_apply _).2 h₁, (Equiv.eq_symm_apply _).2 h₂⟩

/-- An edge of the coherent nerve of a Kan-enriched simplicial category, given by a
point `u` of `Map(b, c)`, is a localization morphism for `P` iff `c` is in `P` and
precomposition with `u` is a weak equivalence `Map(c, z) → Map(b, z)` for each `z` in `P`. -/
public theorem isLocalizationMorphism_coherentNerveEdgeOfPoint_iff
    (P : ObjectProperty (simplicialNerveFunctor.obj K).HomotopyCategory)
    {b c : K} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    IsLocalizationMorphism P (coherentNerveEdgeOfPoint u).val ↔
      P (HomotopyCategory.mk ((coherentNerveVertexEquiv K).symm c)) ∧
      ∀ z : K, P (HomotopyCategory.mk ((coherentNerveVertexEquiv K).symm z)) →
        simplicialGeometricWeakEquivalences (lift (toUnit _ ≫ u) (𝟙 _) ≫ eComp SSet.{u} b c z) := by
  let : (simplicialNerveFunctor.obj K).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} K) _ _ hK
  obtain ⟨h₀, h₁⟩ := edgeVertex_coherentNerveEdgeOfPoint u
  have hv : ∀ x, (ε).obj (v x) = coherentNerveVertexEquiv K x :=
    fun x ↦ (coherentNerveVertexEquiv_apply x).symm
  have hb : (ε).obj (v (edgeVertex (coherentNerveEdgeOfPoint u).val 0)) = b := by
    rw [hv, h₀, Equiv.apply_symm_apply]
  have hc : (ε).obj (v (edgeVertex (coherentNerveEdgeOfPoint u).val 1)) = c := by
    rw [hv, h₁, Equiv.apply_symm_apply]
  have key : ∀ z : (simplicialNerveFunctor.obj K) _⦋0⦌,
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentEdge (coherentNerveEdgeOfPoint u).val))
        (ForgetEnrichment.of SimplicialGeometricHomotopyCategory
          (SimplicialMap.homotopyEnrichmentVertex _ z))) ↔
      simplicialGeometricWeakEquivalences
        (lift (toUnit _ ≫ u) (𝟙 _) ≫ eComp SSet.{u} b c (coherentNerveVertexEquiv K z)) := by
    intro z
    rw [← map_edgePrecomp_eq_eHomWhiskerRight]
    refine (isIso_geometricMap_iff _).trans ?_
    rw [weakEquivalence_edgePrecomp_iff _ z hb hc (hv z), coherentNerveEdgeOfPoint_counit]
  rw [isLocalizationMorphism_iff]
  refine and_congr (by rw [show (coherentNerveEdgeOfPoint u).val.app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 1) = (coherentNerveVertexEquiv K).symm c from h₁]) ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
  · have := (key ((coherentNerveVertexEquiv K).symm z)).1 (h _ hz)
    rwa [Equiv.apply_symm_apply] at this
  · rw [key]
    exact h _ (by rwa [Equiv.symm_apply_apply])

end HigherToposTheory.SpacesSliceMapping
