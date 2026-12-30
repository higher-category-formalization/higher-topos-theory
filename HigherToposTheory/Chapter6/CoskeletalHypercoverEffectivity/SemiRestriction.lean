module

public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import all LeanFormalizations.Quasicategories.NerveJoin
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings

/-!
# Restriction into a coskeletal semisimplicial diagram

The ordinary truncation nerve is the full subcomplex on the permitted
semisimplex degrees. The mapping-space criterion for pointwise right Kan
extensions then gives the bijection on homotopy classes used in HTT 6.5.3.9.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The truncated semisimplicial index used in the split map. -/
abbrev SemiPrefix (n : ℕ) : SSet.{u} := nerve (AsSmall.{u} (SemiTruncated n))ᵒᵖ

/-- The actual inclusion of the truncated semisimplicial index. -/
abbrev semiPrefixInclusion (n : ℕ) : SemiPrefix.{u} n ⟶ SemiSimplexIndex.{u} :=
  nerveMap (raisedFunctor.{u} (semiTruncatedInclusion n)).op

private abbrev prefixObjects (n : ℕ) : ObjectProperty (SemiSimplexIndex.{u}).HomotopyCategory :=
  fun a ↦ (AsSmall.down.obj (nerveEquiv (HomotopyCategory.objEquiv a)).unop).len ≤ n

private instance prefixFull (n : ℕ) :
    ((raisedFunctor.{u} (semiTruncatedInclusion n)).op).Full := by
  let e := AsSmall.equiv (C := SemiTruncated n)
  let e' := AsSmall.equiv (C := SemiSimplexCategory)
  let : e.inverse.IsEquivalence := e.isEquivalence_inverse
  let : e'.functor.IsEquivalence := e'.isEquivalence_functor
  let : (semiTruncatedInclusion n).Full := inferInstanceAs (ObjectProperty.ι _).Full
  change (e.inverse ⋙ semiTruncatedInclusion n ⋙ e'.functor).op.Full
  infer_instance

private instance prefixFaithful (n : ℕ) :
    ((raisedFunctor.{u} (semiTruncatedInclusion n)).op).Faithful := by
  let e := AsSmall.equiv (C := SemiTruncated n)
  let e' := AsSmall.equiv (C := SemiSimplexCategory)
  let : e.inverse.IsEquivalence := e.isEquivalence_inverse
  let : e'.functor.IsEquivalence := e'.isEquivalence_functor
  let : (semiTruncatedInclusion n).Faithful := inferInstanceAs (ObjectProperty.ι _).Faithful
  change (e.inverse ⋙ semiTruncatedInclusion n ⋙ e'.functor).op.Faithful
  infer_instance

private theorem prefixRange (n : ℕ) :
    Subcomplex.range (semiPrefixInclusion.{u} n) = fullSubcategory _ (prefixObjects n) := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    exact (AsSmall.down.obj (x.obj 0).unop).property
  · rintro ⟨⟨k⟩⟩ x hx
    let F := (raisedFunctor.{u} (semiTruncatedInclusion n)).op
    change ∃ y : (SemiPrefix.{u} n) _⦋k⦌, (nerveMap F).app (op ⦋k⦌) y = x
    have h (j : Fin (k + 1)) : ∃ a, F.obj a = x.obj j := by
      let t := (x.obj j).unop
      have ht : (AsSmall.down.obj t).len ≤ n :=
        hx (SimplexCategory.const ⦋0⦌ ⦋k⦌ j)
      exact ⟨op (AsSmall.up.obj ⟨AsSmall.down.obj t, ht⟩), rfl⟩
    let : F.Full := prefixFull n
    let : F.Faithful := prefixFaithful n
    exact lift_chain F x h

private def semiPrefixIso (n : ℕ) :
    SemiPrefix.{u} n ≅ (fullSubcategory _ (prefixObjects.{u} n) : SSet.{u}) := by
  let F := (raisedFunctor.{u} (semiTruncatedInclusion n)).op
  let : F.Faithful := prefixFaithful n
  let : Mono (semiPrefixInclusion.{u} n) := nerveMap_mono_of_injective F (by
    intro a b h
    apply Opposite.unop_injective
    apply ULift.ext
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun t ↦ (AsSmall.down.obj t.unop : SemiSimplexCategory)) h)
  exact asIso (Subcomplex.toRange (semiPrefixInclusion n)) ≪≫ Subcomplex.eqToIso (prefixRange n)

@[reassoc]
private theorem semiPrefixIso_ι (n : ℕ) :
    (semiPrefixIso.{u} n).hom ≫ (fullSubcategory _ (prefixObjects.{u} n)).ι =
      semiPrefixInclusion n := by
  unfold semiPrefixIso
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

private def exchangedPullbackIso {A A' B D : SSet.{u}} (i : A ⟶ B) (j : A' ⟶ B)
    (p : D ⟶ B) (e : A ≅ A') (h : e.hom ≫ j = i) : pullback i p ≅ pullback p j where
  hom := pullback.lift (pullback.snd i p) (pullback.fst i p ≫ e.hom) (by
    rw [Category.assoc, h]
    exact pullback.condition.symm)
  inv := pullback.lift (pullback.snd p j ≫ e.inv) (pullback.fst p j) (by
    rw [Category.assoc, ← h, Iso.inv_hom_id_assoc]
    exact pullback.condition.symm)
  hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc]

private def commaIso (n : ℕ) (b : SemiSimplexCategory) :
    simplicialRightComma.{u} (semiTruncatedInclusion n) b ≅
      relativeCoLink (fullSubcategory _ (prefixObjects.{u} n)).ι
        (SSet.const (nerveVertex (ambientObject.{u} b)) : Δ[0] ⟶ SemiSimplexIndex.{u}) :=
  exchangedPullbackIso _ _ _ (semiPrefixIso n) (semiPrefixIso_ι n)

private theorem commaCone_comp (n : ℕ) (b : SemiSimplexCategory) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (commaIso.{u} n b).hom) ≫
      coLinkEvaluation (fullSubcategory _ (prefixObjects.{u} n)).ι
        (SSet.const (nerveVertex (ambientObject.{u} b))) =
      simplicialRightCommaCone (semiTruncatedInclusion n) b := by
  let i := (fullSubcategory _ (prefixObjects.{u} n)).ι
  let σ : (Δ[0] : SSet.{u}) ⟶ SemiSimplexIndex.{u} :=
    SSet.const (nerveVertex (ambientObject.{u} b))
  let p := simplicialUndercategoryProjection σ
  have h : (commaIso.{u} n b).hom ≫ pullback.fst p i =
      pullback.snd (semiPrefixInclusion.{u} n) p := by
    unfold commaIso exchangedPullbackIso
    rw [pullback.lift_fst]
  change _ ≫ coLinkEvaluation i σ = _
  rw [coLinkEvaluation, ← simplicialUndercategoryHomEquiv_naturality, h,
    simplicialRightCommaCone]

private theorem pointwise_of_isSemiCoskeletal {X : SSet.{u}} {U : SemiSimplexIndex.{u} ⟶ X}
    {n : ℕ} (hU : IsSemiCoskeletal n U) : IsPointwiseRightKan (prefixObjects n) U := by
  intro x
  obtain ⟨⟨⟨b⟩⟩, rfl⟩ := nerveVertex_surjective x
  have aux (σ : (Δ[0] : SSet.{u}) ⟶ SemiSimplexIndex.{u})
      (hσ : σ = SSet.const (nerveVertex (ambientObject.{u} b))) :
      IsLimitDiagram (coLinkEvaluation (fullSubcategory _ (prefixObjects.{u} n)).ι σ ≫ U) := by
    subst σ
    apply (isLimitDiagram_precomp_iso_iff (commaIso.{u} n b) _).1
    rw [← Category.assoc, commaCone_comp]
    exact hU b
  exact aux _ (SSet.yonedaEquiv_symm_zero (nerveVertex (ambientObject.{u} b)))

private theorem bijective_map_of_geometric_rightMapping {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (a b : X _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap f a b)) :
    Function.Bijective (fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
      (mapHomotopyCategory f).map g) := by
  rw [GroupoidResolution.geometric_iff_shared_rightMappingSpaceMap] at h
  let k := rightMappingSpaceToCylinderFiber a b
  let l := rightMappingSpaceToCylinderFiber (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b)
  let s := LeanFormalizations.Quasicategories.rightMappingSpaceMap f a b
  let g := cylinderMappingFiberMap f a b
  have bij {A B : SSet.{u}} (m : A ⟶ B) (hm : simplicialGeometricWeakEquivalences m) :
      Function.Bijective (mapπ₀ m) :=
    bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory m
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences m hm)
  have hk := bij k (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b))
  have hl := bij l (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber _ _))
  have hs := (hl.comp (bij s h))
  have he : mapπ₀ l ∘ mapπ₀ s = mapπ₀ g ∘ mapπ₀ k := by
    funext x
    simp only [Function.comp_apply, ← mapπ₀_comp_apply]
    exact congrArg (fun t ↦ mapπ₀ t x) (rightMappingSpaceToCylinderFiber_naturality f a b).symm
  rw [he] at hs
  have hg : Function.Bijective (mapπ₀ g) :=
    (Function.Bijective.of_comp_iff (mapπ₀ g) hk).1 hs
  let E := cylinderMappingFiberComponentsEquiv a b
  let E' := cylinderMappingFiberComponentsEquiv (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b)
  have hh : (fun m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
      (mapHomotopyCategory f).map m) = E' ∘ mapπ₀ g ∘ E.symm := by
    funext m
    rw [Function.comp_apply, Function.comp_apply, cylinderMappingFiberComponentsEquiv_naturality]
    change (mapHomotopyCategory f).map m = (mapHomotopyCategory f).map (E (E.symm m))
    rw [Equiv.apply_symm_apply]
  rw [hh]
  exact E'.bijective.comp (hg.comp E.symm.bijective)

/-- The restriction functor on the original homotopy category of diagrams. -/
abbrev semiRestriction (n : ℕ) (X : SSet.{u}) :=
  mapHomotopyCategory ((pre (semiPrefixInclusion.{u} n)).app X)

/-- Restriction is bijective on homotopy classes of maps into the actual
coskeletal semisimplicial diagram. -/
theorem bijective_semiRestriction_to_coskeletal {X : SSet.{u}} [X.Quasicategory]
    {U : SemiSimplexIndex.{u} ⟶ X} {n : ℕ} (hU : IsSemiCoskeletal n U)
    (F : SemiSimplexIndex.{u} ⟶ X) :
    Function.Bijective (fun g : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ U) ↦ (semiRestriction n X).map g) := by
  let P := prefixObjects.{u} n
  let i := (fullSubcategory _ P).ι
  let e := semiPrefixIso.{u} n
  have h := GroupoidResolution.geometric_rightMappingSpace_pre_of_pointwiseRightKan P F U
    (pointwise_of_isSemiCoskeletal hU)
  have hi : (pre (semiPrefixInclusion.{u} n)).app X = (pre i).app X ≫ (pre e.hom).app X := by
    rw [← NatTrans.comp_app, ← pre_map, semiPrefixIso_ι]
  apply bijective_map_of_geometric_rightMapping
  rw [hi, GroupoidResolution.rightMappingSpaceMap_comp]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ h ?_
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact GroupoidResolution.trivialKanFibrations_rightMappingSpaceMap_of_iso
    (GroupoidResolution.diagramPreIso e X) _ _

/-- Extend the chosen left inverse from the literal degree truncation by the
right Kan property. Faithfulness into `U` detects the identity composite. -/
theorem exists_semiRetraction_of_restriction {X : SSet.{u}} [X.Quasicategory]
    {U D : SemiSimplexIndex.{u} ⟶ X} {n : ℕ} (hU : IsSemiCoskeletal n U)
    (θ : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ U) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ D))
    (r : (semiRestriction n X).obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ D)) ⟶
      (semiRestriction n X).obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ U)))
    (hr : (semiRestriction n X).map θ ≫ r = 𝟙 _) :
    ∃ r' : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ D) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ U), θ ≫ r' = 𝟙 _ := by
  obtain ⟨r', hr'⟩ := (bijective_semiRestriction_to_coskeletal hU D).2 r
  refine ⟨r', (bijective_semiRestriction_to_coskeletal hU U).1 ?_⟩
  change (semiRestriction n X).map r' = r at hr'
  change (semiRestriction n X).map (θ ≫ r') = (semiRestriction n X).map (𝟙 _)
  rw [(semiRestriction n X).map_comp, hr', hr, (semiRestriction n X).map_id]

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
