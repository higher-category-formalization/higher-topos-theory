module

public import HigherToposTheory.Chapter6.Hypercoverings
public import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
public import HigherToposTheory.Chapter6.FiniteSemisimplexMatching
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

import HigherToposTheory.Chapter7.InfinityToposConnectivityAmbient

/-!
# Constant hypercoverings

[HTT Lemma 6.5.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=694), April 9, 2017,
printed p. 676. Let `X` be an ∞-topos and `U` an `∞`-connective object of `X`. Then the constant
simplicial object at `U` is a hypercovering.

## Main results

- `Hypercovering.exists_finite_weakEquivalence_rightCommaLink`: the outgoing comma shape used by
  the `(n - 1)`-coskeleton at `[n]` receives a weak homotopy equivalence from a finite simplicial
  set.
- `Hypercovering.exists_isLimitDiagram_const`: for a constant simplicial object at `U`, the target
  of `Uₙ ⟶ (coskₙ₋₁ U•)ₙ` is the cone point of a limit cone over a finite diagram constant at `U`.
- `IsInfinityTopos.isHypercovering_const`: HTT Lemma 6.5.3.5, for the hypercoverings of
  `HigherToposTheory.IsHypercovering`.

## Proof

We do not pass through the hypercompletion (Lemma 6.5.3.4) as the printed proof does. The pointwise
limit cone of the coskeleton has a diagram constant at `U`. By Lemma 6.5.3.8 and finiteness of the
injective truncated slice, its indexing simplicial set receives a weak homotopy equivalence from a
finite simplicial set, along which a limit cone of a constant diagram restricts to a limit cone.
Finite limits of `∞`-connective objects are `∞`-connective, so the unit map is a morphism between
`∞`-connective objects, hence `∞`-connective and in particular an effective epimorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

namespace Hypercovering

open SimplicialCoskeleton SemiSimplexCoskeletal

private def pullbackIsoOfIsos {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SSet.{u}}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : eX.hom ≫ f₂ = f₁ ≫ eZ.hom) (hg : eY.hom ≫ g₂ = g₁ ≫ eZ.hom) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.lift (pullback.fst f₁ g₁ ≫ eX.hom) (pullback.snd f₁ g₁ ≫ eY.hom) (by
    rw [Category.assoc, hf, Category.assoc, hg, ← Category.assoc, pullback.condition,
      Category.assoc])
  inv := pullback.lift (pullback.fst f₂ g₂ ≫ eX.inv) (pullback.snd f₂ g₂ ≫ eY.inv) (by
    have hf' : eX.inv ≫ f₁ = f₂ ≫ eZ.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hg' : eY.inv ≫ g₁ = g₂ ≫ eZ.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, hf', Category.assoc, hg', ← Category.assoc, pullback.condition,
      Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private def underIsoOfIso {S X Y : SSet.{u}} {σ : S ⟶ X} {τ : S ⟶ Y}
    (e : X ≅ Y) (h : σ ≫ e.hom = τ) :
    simplicialUndercategory σ ≅ simplicialUndercategory τ where
  hom := simplicialUndercategoryChange σ (𝟙 S) e.hom (by rw [Category.id_comp, h])
  inv := simplicialUndercategoryChange τ (𝟙 S) e.inv
    (by rw [Category.id_comp, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv σ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange σ _ _ _),
      simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.id_comp]
    have hId : simplicialJoinBifunctor.map (𝟙 S ×ₘ 𝟙 (simplicialUndercategory σ)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id simplicialJoinBifunctor (S, simplicialUndercategory σ)
    rw [hId, Category.id_comp]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv τ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange τ _ _ _),
      simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.id_comp]
    have hId : simplicialJoinBifunctor.map (𝟙 S ×ₘ 𝟙 (simplicialUndercategory τ)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id simplicialJoinBifunctor (S, simplicialUndercategory τ)
    rw [hId, Category.id_comp]

/-- The raised truncated simplex category is the full subcategory of degree at most `m`. -/
private def truncFunctor (m : ℕ) :
    AsSmall.{u} (SimplexCategory.Truncated m) ⥤ (degreeAtMost.{u} (m : WithBot ℕ)).FullSubcategory :=
  ObjectProperty.lift _ (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion m))
    (fun a ↦ WithBot.coe_le_coe.2 (AsSmall.down.obj a).property)

private def truncInv (m : ℕ) :
    (degreeAtMost.{u} (m : WithBot ℕ)).FullSubcategory ⥤ AsSmall.{u} (SimplexCategory.Truncated m) :=
  (show _ ⥤ ObjectProperty.FullSubcategory fun a : SimplexCategory ↦ a.len ≤ m from
    ObjectProperty.lift _ ((degreeAtMost _).ι ⋙ AsSmall.down)
      (fun a ↦ WithBot.coe_le_coe.1 a.property)) ⋙ AsSmall.up

private def truncNerveIso (m : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated m)) ≅
      nerve (degreeAtMost.{u} (m : WithBot ℕ)).FullSubcategory where
  hom := nerveMap (truncFunctor m)
  inv := nerveMap (truncInv m)
  hom_inv_id := rfl
  inv_hom_id := rfl

private def truncIndexIso (m : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated m))ᵒᵖ ≅ truncatedIndex.{u} (m : WithBot ℕ) :=
  nerveOpIso _ ≪≫ opFunctor.mapIso (truncNerveIso m) ≪≫ truncatedIndexIso _

private theorem truncIndexIso_inclusion (m : ℕ) :
    (truncIndexIso m).hom ≫ inclusion.{u} (m : WithBot ℕ) =
      nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion m)).op ≫
        (nerveOpIso _).hom := by
  rw [nerveMap_op_comp_nerveOpIso_hom]
  simp only [truncIndexIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    truncatedIndexIso_inclusion]
  rfl

private theorem const_comp_nerveOpIso (n : ℕ) :
    SSet.const (nerveVertex (ambientObject.{u} (⦋n⦌ : SimplexCategory))) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom =
      SSet.yonedaEquiv.symm (CechTruncation.degreeVertex.{u} n) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.const_comp, SSet.yonedaEquiv_const]
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv (CechTruncation.degreeVertex.{u} n)).symm

/-- The outgoing comma shape at `[n]` of the truncation at `m` is the simplicial right comma. -/
private def rightCommaIso (m n : ℕ) :
    simplicialRightComma.{u} (SimplexCategory.Truncated.inclusion m) ⦋n⦌ ≅
      PointwiseKanExtension.rightCommaLink (diagramDegreeAtMost.{u} (m : WithBot ℕ))
        (CechTruncation.degreeVertex.{u} n) :=
  pullbackSymmetry _ _ ≪≫
    pullbackIsoOfIsos (underIsoOfIso (nerveOpIso _) (const_comp_nerveOpIso n))
      (truncIndexIso m) (nerveOpIso _)
      (by dsimp only [underIsoOfIso]; rw [simplicialUndercategoryChange_projection])
      (truncIndexIso_inclusion m)

private theorem weakEquivalence_nerveMap_op {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (hF : simplicialGeometricWeakEquivalences (nerveMap F)) :
    simplicialGeometricWeakEquivalences (nerveMap F.op) := by
  have h : nerveMap F.op =
      (nerveOpIso A).hom ≫ opFunctor.map (nerveMap F) ≫ (nerveOpIso B).inv := by
    rw [← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hF)
      (MorphismProperty.of_isIso _ _))

private instance finite_initial : (⊥_ SSet.{u}).Finite :=
  SSet.finite_of_mono (initial.to (Δ[0] : SSet.{u}))

/-- **The matching shape is weakly equivalent to a finite simplicial set.** The outgoing comma
shape of the truncation at `k` over `[n]`, used by the coskeleton, receives a weak homotopy
equivalence from a finite simplicial set: the empty one for `k = ⊥`, and the raised opposite
nerve of the injective truncated slice otherwise (HTT Lemma 6.5.3.8). -/
theorem exists_finite_weakEquivalence_rightCommaLink (k : WithBot ℕ) (n : ℕ) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (g : K ⟶ PointwiseKanExtension.rightCommaLink
      (diagramDegreeAtMost.{u} k) (CechTruncation.degreeVertex.{u} n)),
      simplicialGeometricWeakEquivalences g := by
  induction k using WithBot.recBotCoe with
  | bot =>
    have hL : IsEmpty ((PointwiseKanExtension.rightCommaLink (diagramDegreeAtMost.{u} ⊥)
        (CechTruncation.degreeVertex.{u} n)) _⦋0⦌) := ⟨fun v ↦ by
      let w := (pullback.snd _ _ : PointwiseKanExtension.rightCommaLink
        (diagramDegreeAtMost.{u} ⊥) (CechTruncation.degreeVertex.{u} n) ⟶ _).app _ v
      have h := (mem_fullSubcategory_obj_zero _ _).1 w.2
      rw [show w.1 = SSet.opObjEquiv.symm (SSet.opObjEquiv w.1) from
        (Equiv.symm_apply_apply _ _).symm] at h
      unfold diagramDegreeAtMost at h
      rw [PointwiseKanExtension.oppositeObjectProperty_mk] at h
      change (_ : WithBot ℕ) ≤ ⊥ at h
      exact WithBot.not_coe_le_bot _ h⟩
    obtain ⟨hI⟩ := nonempty_isInitial_iff_isEmpty.2 hL
    exact ⟨⊥_ SSet.{u}, inferInstance, (initialIsInitial.uniqueUpToIso hI).hom,
      MorphismProperty.of_isIso _ _⟩
  | coe m =>
    refine ⟨nerve (AsSmall.{u} (SemiSlice m n))ᵒᵖ, finite_nerve_raisedSemiSlice_op m n,
      nerveMap (raisedFunctor.{u} (sliceComparison m n)).op ≫
        nerveMap (toStructuredArrow.{u} (SimplexCategory.Truncated.inclusion m) ⦋n⦌) ≫
        (nerveStructuredArrowIso _ _).hom ≫ (rightCommaIso m n).hom, ?_⟩
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ (weakEquivalence_nerveMap_op _
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_nerveMap_raisedSliceComparison m n))) ?_
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _)
      (MorphismProperty.of_isIso _ _)

/-- The vertex `[n]` of `N(Δ)ᵒᵖ`, in the two forms used by the coskeleton and by `evalAtDegree`. -/
theorem simplexVertex_eq_degreeVertex (n : ℕ) :
    simplexVertex.{u} n = CechTruncation.degreeVertex.{u} n := by
  apply SSet.opObjEquiv.injective
  unfold simplexVertex
  erw [Equiv.apply_symm_apply]
  exact (ComposableArrows.ext₀ (nerveOpIso_hom_app_obj _ _ 0)).symm

/-- The degree-`n` value of the coskeleton of a simplicial object is the value at `[n]` of the
right extension of its truncation. -/
theorem evalAtDegree_coskeleton {X : SSet.{u}} (n : ℕ) (R : RightExtension (coskeletonPrevDegree n) X)
    (U : SimplicialObjectIn X) :
    (evalAtDegree X n).app (op ⦋0⦌)
        ((restriction (coskeletonPrevDegree n) X ≫ R.extension).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ X U)) =
      (R.diagram (inclusion _ ≫ U)).app (op ⦋0⦌) (CechTruncation.degreeVertex.{u} n) := by
  have hv : (restriction (coskeletonPrevDegree n) X ≫ R.extension).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ X U) =
      functionSpaceVertexEquiv _ X (R.diagram (inclusion _ ≫ U)) := by
    change _ = functionSpaceVertexEquiv _ X ((functionSpaceVertexEquiv _ X).symm _)
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  rw [hv, evalAtDegree, evalAtVertex_functionSpaceVertexEquiv, simplexVertex_eq_degreeVertex]

/-- **The matching object of a constant simplicial object.** If `U` is an object of an ∞-topos,
the value at `[n]` of the coskeleton of the constant simplicial object at `U` is the cone point of a
limit cone over a finite diagram which is constant at `U`. -/
theorem exists_isLimitDiagram_const {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (R : RightExtension (coskeletonPrevDegree n) X) (U : X _⦋0⦌) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (q : simplicialLeftCone K ⟶ X), IsLimitDiagram q ∧
      simplicialLeftConeDiagram.app K ≫ q = SSet.const U ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex K) =
        (R.diagram (inclusion _ ≫ (SSet.const U : SimplicialObjectIn X))).app (op ⦋0⦌)
          (CechTruncation.degreeVertex.{u} n) := by
  let F : truncatedIndex.{u} (coskeletonPrevDegree n) ⟶ X := inclusion _ ≫ SSet.const U
  let G := R.diagram F
  let P := diagramDegreeAtMost.{u} (coskeletonPrevDegree n)
  let x := CechTruncation.degreeVertex.{u} n
  let q := PointwiseKanExtension.inducedRightCommaCone P G x
  have hlim : IsLimitDiagram q := R.pointwise _ x
  have hq : simplicialJoinInr _ _ ≫ q = SSet.const U := by
    change simplicialJoinInr _ _ ≫ PointwiseKanExtension.coLinkEvaluation _ _ ≫ G = _
    rw [PointwiseKanExtension.coLinkEvaluation_inr_assoc]
    change _ ≫ inclusion _ ≫ R.diagram F = _
    rw [R.inclusion_diagram F]
    change _ ≫ inclusion _ ≫ SSet.const U = _
    rw [SSet.comp_const, SSet.comp_const]
  obtain ⟨K, hK, g, hg⟩ := exists_finite_weakEquivalence_rightCommaLink (coskeletonPrevDegree n) n
  refine ⟨K, hK, _, hlim.precomp_of_weakEquivalence hq g hg, ?_, ?_⟩
  · change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map _ ≫ q = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq]
    rfl
  · change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ g) ≫ PointwiseKanExtension.coLinkEvaluation _ _ ≫ G) = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      PointwiseKanExtension.coLinkEvaluation_inl_assoc, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]

end Hypercovering

private theorem const_app_zero {Y X : SSet.{u}} (U : X _⦋0⦌) (y : Y _⦋0⦌) :
    (SSet.const U : Y ⟶ X).app (op ⦋0⦌) y = U := by
  rw [SSet.const_app, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  simp

open Hypercovering in
/-- **HTT Lemma 6.5.3.5.** Let `X` be an ∞-topos and `U` an `∞`-connective object of `X`. Then
the constant simplicial object at `U` is a hypercovering. In each degree `n` the target of the unit
map `U ⟶ (coskₙ₋₁ U)ₙ` is a finite limit of copies of `U` (HTT Lemma 6.5.3.8), hence
`∞`-connective, and every morphism between `∞`-connective objects is an effective epimorphism. -/
theorem IsInfinityTopos.isHypercovering_const_anyUniverse {X : SSet.{max (u + 1) v}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, v} X) {U : X _⦋0⦌} (hU : IsNConnectiveObject ⊤ U) :
    IsHypercovering (SSet.const U : SimplicialObjectIn X) := by
  rw [isHypercovering_iff_forall_rightExtension hX.admitsCountableLimits]
  intro n R η _
  obtain ⟨K, hK, q, hlim, hbase, happ⟩ := exists_isLimitDiagram_const n R U
  have hC := hX.connectivityAmbient_anyUniverse
  refine (isNConnective_zero_iff _).1
    ((hC.isNConnective_top_of_isNConnectiveObject _ ?_ ?_).mono le_top)
  · rw [evalAtDegree, evalAtVertex_functionSpaceVertexEquiv, const_app_zero]
    exact hU
  · rw [evalAtDegree_coskeleton, ← happ]
    refine hC.isStableUnderFiniteLimits_infinityConnectiveObjects q hlim fun k ↦ ?_
    rw [hbase, const_app_zero]
    exact hU

/-- A constant ∞-connective object is a hypercovering in the minimal ambient universe. -/
theorem IsInfinityTopos.isHypercovering_const {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌} (hU : IsNConnectiveObject ⊤ U) :
    IsHypercovering (SSet.const U : SimplicialObjectIn X) :=
  hX.isHypercovering_const_anyUniverse hU

end

end HigherToposTheory
