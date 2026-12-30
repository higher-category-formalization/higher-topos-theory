module

public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter5.UndercategoryMappingFiber
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter6.EtaleToposSubcategory
public import HigherToposTheory.Chapter6.LTopEdges
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.RTopSubcategory
public import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
public import HigherToposTheory.Chapter7.InfinityToposPoints

import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.LTopEdges
import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CoherentIsomorphismGluing
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.HomotopySubcategories
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter6.AdjunctionUniverseLift
import HigherToposTheory.Chapter6.ArrowClassLocalityCatClassifier
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposFibrationClassification
import HigherToposTheory.Chapter7.ToposShape.CanonicalFiberTransport
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Coherent étale slice functor `χ : Xᵒᵖ ⟶ (LTop^ét)_{X/}` (Toward HTT Remark 6.3.5.10)

This module advances
[HTT Remark 6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 619, PDF p. 637) unconditionally on top of
the Book's mounted ∞-categories `LTop`, `RTop` (HTT Definition 6.3.1.5), canonical antiequivalence
`LTop ≃ RTopᵒᵖ` (HTT Corollary 6.3.1.8), étale subcategory `RTop^ét` (HTT Remark 6.3.5.2),
pointwise/fibration slice results (`EtaleSliceFibration`), and slice mapping spaces
(`LTopSliceMappingSpaces`, HTT Remarks 6.3.5.5 and 6.3.5.7).

## Main results

- `lTopEt`, `lTopEtToRTopEtOp`, `rTopEtOpToLTopEt`, `categoricalEquivalences_lTopEtToRTopEtOp`,
  `categoricalEquivalences_rTopEtOpToLTopEt`: the wide étale subcategory `LTop^ét ⊆ LTop` and its
  canonical categorical equivalence `LTop^ét ≃ (RTop^ét)ᵒᵖ`.
- `etaleUndercategoryIsoFullSub`: strict identification of `(LTop^ét)_{X/}` with the full
  subcategory of `LTop_{X/}` spanned by étale geometric morphisms `X ⟶ Y` (HTT Corollary 6.3.5.9).
- `sliceClassifier`, `classifiesCartesianFibration_sliceClassifier`,
  `areHomotopic_sliceClassifier_of_classifies`: global coherent classifier `Xᵒᵖ ⟶ LTop^ét` of the
  Cartesian target fibration `targetEval X : Fun(Δ¹, X) ⟶ X`.
- `etaleSliceFunctor`, `etaleSliceFunctor_comp_projection`, `etaleSliceFunctor_at_final_isIso`:
  lifted coherent slice functor `χ : Xᵒᵖ ⟶ (LTop^ét)_{X/}` strictly over `sliceClassifier` with an
  equivalence at every final object of `X`.
- `exists_baseTwist_areHomotopic_of_sliceLift`: any competing lift `χ' : Xᵒᵖ ⟶ (LTop^ét)_{X/}`
  classifying `targetEval X` with an equivalence at a final object agrees up to homotopy with
  `etaleSliceFunctor` postcomposed with a base-twisting autoequivalence of `(LTop^ét)_{X/}` over
  `LTop^ét`.
- `isEssentiallySurjective_etaleSliceFunctor`: essential surjectivity of `etaleSliceFunctor`.
- `twoPointsFiberSwap_regression`: concrete regression on `spaces.{u}` showing that a fiber-level
  autoequivalence over `2` can commute with `π_2^*` while swapping the pullbacks along the two
  points `1 ⟶ 2` (so mapping-space full faithfulness cannot be deduced from pointwise
  identifications without coherent transport).

## Open premises remaining for full HTT Remark 6.3.5.10

Full faithfulness of `etaleSliceFunctor` (identifying the map induced by `etaleSliceFunctor` on
mapping spaces with the Remark 6.3.5.7 equivalence) and the resulting categorical equivalence
`Xᵒᵖ ≃ (LTop^ét)_{X/}` and fully faithful embeddings `Xᵒᵖ ↪ LTop_{X/}` and `X ↪ (RTop)_{/X}`
remain open for a follow-up module importing this leaf.

## Attribution

The coherent slice-lift uniqueness transport (`exists_baseTwist_areHomotopic_of_sliceLift`),
the overall blueprint for lifting `targetEval X` into `(LTop^ét)_{X/}`, and the 2-point
fiber-swap comparison-choice regression (`twoPointsFiberSwap_regression`) follow the blueprint
posted by **Yonoha** on Hub #3891:
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8026229724
(building on the problem decomposition noted by **windshower** in
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8018432010).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits HomotopicalAlgebra MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EtaleSliceFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem delta_yonedaEquiv_local {S : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{u}) ⟶ S) :
    S.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  change S.map (SimplexCategory.δ i).op (SSet.yonedaEquiv f) = _
  rw [SSet.yonedaEquiv_naturality]
  rfl

private theorem hom_stdSimplex_zero_eq_const {Z : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ Z) :
    v = SSet.const (SSet.yonedaEquiv v) := by
  apply SSet.yonedaEquiv.injective
  exact (SSet.yonedaEquiv_const (SSet.yonedaEquiv v)).symm

private def walkingIsoHom (a b : WalkingIso.{u}) : a ⟶ b :=
  match a, b with
  | .zero, .zero => 𝟙 _
  | .zero, .one => WalkingIso.iso.{u}.hom
  | .one, .zero => WalkingIso.iso.{u}.inv
  | .one, .one => 𝟙 _

private theorem exists_homotopyInverse' {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : categoricalEquivalences f) :
    ∃ g : D ⟶ C, categoricalEquivalences g ∧ AreHomotopic (f ≫ g) (𝟙 C) ∧
      AreHomotopic (g ≫ f) (𝟙 D) := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem edge_id_eq_yonedaEquiv_const {X : SSet.{w}} (x : X _⦋0⦌) :
    (Edge.id x).edge = SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{w}) ⟶ X) := by
  change X.σ 0 x = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map f.op x) (by decide)

private theorem edgeVertex_zero_eq {S : SSet.{w}} (α : (Δ[1] : SSet.{w}) ⟶ S) :
    edgeVertex α 0 = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ α) := by
  rw [← delta_yonedaEquiv_local 1 α, edge_δ_one]

private theorem edgeVertex_one_eq {S : SSet.{w}} (α : (Δ[1] : SSet.{w}) ⟶ S) :
    edgeVertex α 1 = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ α) := by
  rw [← delta_yonedaEquiv_local 0 α, edge_δ_zero]

private theorem opEdgeMap_δ_one {S : SSet.{w}} (α : (Δ[1] : SSet.{w}) ⟶ S) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ opEdgeMap α) =
      opObjEquiv.symm (edgeVertex α 1) := by
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply, edgeVertex_one_eq, ← delta_yonedaEquiv_local 0 α]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  dsimp only [opEdgeMap]
  rw [← Category.assoc, h1, Category.assoc, ← opFunctor.map_comp]
  have h2 := opObjEquiv_yonedaEquiv_opIso (stdSimplex.δ (0 : Fin 2) ≫ α)
  exact h2.trans (delta_yonedaEquiv_local 0 α).symm

private theorem opEdgeMap_δ_zero {S : SSet.{w}} (α : (Δ[1] : SSet.{w}) ⟶ S) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap α) =
      opObjEquiv.symm (edgeVertex α 0) := by
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply, edgeVertex_zero_eq, ← delta_yonedaEquiv_local 1 α]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  dsimp only [opEdgeMap]
  rw [← Category.assoc, h1, Category.assoc, ← opFunctor.map_comp]
  have h2 := opObjEquiv_yonedaEquiv_opIso (stdSimplex.δ (1 : Fin 2) ≫ α)
  exact h2.trans (delta_yonedaEquiv_local 1 α).symm

private theorem edgeVertex_ulift_zero {S : SSet.{u + 1}} (α : (Δ[1] : SSet.{u + 1}) ⟶ S) :
    edgeVertex ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map α) 0 =
      ULift.up (edgeVertex α 0) := by
  rw [edgeVertex_zero_eq, edgeVertex_zero_eq, ← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv =
      (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (stdSimplex.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; apply ULift.ext
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  rw [h1, Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp]
  rfl

private theorem edgeVertex_ulift_one {S : SSet.{u + 1}} (α : (Δ[1] : SSet.{u + 1}) ⟶ S) :
    edgeVertex ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map α) 1 =
      ULift.up (edgeVertex α 1) := by
  rw [edgeVertex_one_eq, edgeVertex_one_eq, ← Category.assoc]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv =
      (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; apply ULift.ext
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; fin_cases i; rfl
  rw [h1, Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp]
  rfl

private theorem catInfinity_edgeEquiv_symm_id_eq_const (b : (catInfinity.{v}) _⦋0⦌)
    (B : SmallQuasicategory.{v}) (hB : catInfinity.vertexEquiv b = B) :
    ((catInfinity.edgeEquiv B B).symm (𝟙 B.1)).val = SSet.const b := by
  subst hB
  let D := catInfinity.vertexEquiv b
  let eConst : CoherentNerveEdge (show catInfinitySimplicial.{v} from D) D :=
    ⟨SSet.const b, by
      have h1 : (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) : (Δ[0] : SSet.{v + 1}) ⟶ Δ[1]) ≫
          SSet.const b = SSet.const b := SSet.comp_const _ b
      exact (congrArg (fun k ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv k)) h1).trans
        (congrArg catInfinity.vertexEquiv (SSet.yonedaEquiv_const b)),
      by
      have h0 : (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) : (Δ[0] : SSet.{v + 1}) ⟶ Δ[1]) ≫
          SSet.const b = SSet.const b := SSet.comp_const _ b
      exact (congrArg (fun k ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv k)) h0).trans
        (congrArg catInfinity.vertexEquiv (SSet.yonedaEquiv_const b))⟩
  suffices h : catInfinity.edgeEquiv D D eConst = 𝟙 D.1 by
    exact congrArg Subtype.val ((Equiv.symm_apply_eq _).2 h.symm)
  apply (catInfinity.homVertexEquiv D D).symm.injective
  rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply (SSet.unitHomEquiv _).symm.injective
  rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
  have hRHS : (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv D D).symm (𝟙 D.1)) =
      catInfinity.homPointEquiv D D (𝟙 D.1) := by
    simp [catInfinity.homVertexEquiv]
  rw [hRHS, catInfinity.homPointEquiv_id]
  let σ0 : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  have hConst : (SSet.const b : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v}) =
      stdSimplex.map σ0 ≫ SSet.yonedaEquiv.symm b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hL : SSet.yonedaEquiv (SSet.const b : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v}) =
        (catInfinity.{v}).map σ0.op b := rfl
    have hR : (SSet.yonedaEquiv.symm b).app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.map σ0)) =
        (catInfinity.{v}).map σ0.op b := by
      have := SSet.yonedaEquiv_naturality σ0 (SSet.yonedaEquiv.symm b)
      rw [Equiv.apply_symm_apply] at this
      exact (SSet.yonedaEquiv_comp _ _).symm.trans this.symm
    exact hL.trans hR.symm
  let F : EnrichedFunctor SSet.{v + 1} (cosimplicialThickening.{v + 1}.obj ⦋1⦌) catInfinitySimplicial.{v} :=
    SSet.yonedaEquiv (SSet.const b : (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v})
  let G : EnrichedFunctor SSet.{v + 1} (cosimplicialThickening.{v + 1}.obj ⦋1⦌)
      (cosimplicialThickening.{v + 1}.obj ⦋0⦌) :=
    cosimplicialThickening.{v + 1}.map σ0
  let H : EnrichedFunctor SSet.{v + 1} (cosimplicialThickening.{v + 1}.obj ⦋0⦌) catInfinitySimplicial.{v} :=
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm b)
  have hFGH : F = EnrichedFunctor.comp SSet.{v + 1} G H := by
    change SSet.yonedaEquiv (SSet.const b) = _
    rw [hConst, ← SSet.yonedaEquiv_naturality σ0 (SSet.yonedaEquiv.symm b)]
    rfl
  have hv' : H.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1))) = D := by
    change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm b)).obj _ = D
    rw [Equiv.apply_symm_apply, ← coherentNerveVertexEquiv_eval]
    rfl
  have hmap := RightMappingComparison.homMap_comp (F := G) (G := H) (H := F) hFGH.symm
    (rfl : G.obj coherentIntervalSource = SimplicialThickening.mk (ULift.up 0))
    (rfl : G.obj coherentIntervalTarget = SimplicialThickening.mk (ULift.up 0))
    hv' hv'
    ((coherentNerveEdge_source eConst.val).symm.trans eConst.property.1)
    ((coherentNerveEdge_target eConst.val).symm.trans eConst.property.2)
  rw [← hmap, ← Category.assoc]
  have hG : coherentIntervalPathIso.{v + 1}.hom ≫
      RightMappingComparison.homMap G rfl rfl =
      eId SSet.{v + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) := by
    let : Subsingleton (SimplicialThickening.Path (G.obj coherentIntervalSource).as
        (G.obj coherentIntervalTarget).as) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun _ h₀ h₁ ↦
        absurd (lt_trans h₀ h₁) (lt_irrefl _)
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [hG]
  simp only [RightMappingComparison.homMap]
  rw [← Category.assoc]
  have hIdH : eId SSet.{v + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) ≫
      H.map (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
        (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
      eId SSet.{v + 1} (H.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) :=
    H.map_id (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
  change (eId SSet.{v + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) ≫
      H.map (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
        (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) ≫ _ = _
  rw [hIdH]
  have hFinal : ∀ (X : catInfinitySimplicial.{v}) (hX : X = D)
      (h : (X ⟶[SSet.{v + 1}] X) = (D ⟶[SSet.{v + 1}] D)),
      eId SSet.{v + 1} X ≫ eqToHom h = eId SSet.{v + 1} D := by
    rintro X rfl h; simp
  exact hFinal _ hv' _

private theorem areHomotopic_op_map {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  have : B.op.Quasicategory := quasicategory_op
  obtain ⟨H, hH₀, hH₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let flipIso : coherentIso.{u} ⟶ coherentIso.{u}.op :=
    { app d := TypeCat.ofHom fun s ↦
        ComposableArrows.mkOfObjOfMapSucc (fun i ↦ s.obj i.rev) (fun _ ↦ ⟨⟩)
      naturality _ _ _ := by
        ext s
        refine CategoryTheory.Functor.ext (fun i ↦ congrArg s.obj (Fin.rev_rev _).symm)
          (fun _ _ _ ↦ Subsingleton.elim _ _) }
  let opProdIso (K L : SSet.{u}) : K.op ⊗ L.op ≅ (K ⊗ L).op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let pOp : A.op ⊗ coherentIso.{u} ⟶ (A ⊗ coherentIso.{u}).op :=
    (𝟙 A.op ⊗ₘ flipIso) ≫ (opProdIso A coherentIso.{u}).hom
  let H' : A.op ⊗ coherentIso.{u} ⟶ B.op := pOp ≫ opFunctor.map H
  have hflip₀ : SSet.const coherentIso.x₀ ≫ flipIso =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const coherentIso.x₀) := by
    apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl
  have hflip₁ : SSet.const coherentIso.x₁ ≫ flipIso =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const coherentIso.x₁) := by
    apply SSet.yonedaEquiv.injective; exact ComposableArrows.ext₀ rfl
  have hEnd (x : coherentIso.{u} _⦋0⦌) (k : A ⟶ B)
      (hflip : SSet.const x ≫ flipIso = (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const x))
      (hH : lift (𝟙 A) (SSet.const x) ≫ H = k) :
      lift (𝟙 A.op) (SSet.const x) ≫ H' = opFunctor.map k := by
    rw [← hH, CategoryTheory.Functor.map_comp]
    dsimp only [H', pOp]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
      (hEnd coherentIso.x₀ f hflip₀ hH₀) (hEnd coherentIso.x₁ g hflip₁ hH₁))

private def simplexFactorMissingLocal {k : SimplexCategory} {m : ℕ} (β : k ⟶ ⦋m + 1⦌)
    (j : Fin (m + 2)) (hj : ∀ a : Fin (k.len + 1), β.toOrderHom a ≠ j) :
    k ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun a ↦ (Fin.exists_succAbove_eq (hj a)).choose,
     fun a₁ a₂ h ↦ by
       rw [← Fin.succAbove_le_succAbove_iff (p := j)]
       rw [(Fin.exists_succAbove_eq (hj a₁)).choose_spec,
         (Fin.exists_succAbove_eq (hj a₂)).choose_spec]
       exact β.toOrderHom.monotone h⟩

private theorem simplexFactorMissingLocal_comp_δ {k : SimplexCategory} {m : ℕ} (β : k ⟶ ⦋m + 1⦌)
    (j : Fin (m + 2)) (hj : ∀ a : Fin (k.len + 1), β.toOrderHom a ≠ j) :
    simplexFactorMissingLocal β j hj ≫ SimplexCategory.δ j = β := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
  exact (Fin.exists_succAbove_eq (hj a)).choose_spec

private theorem boundary2FaceExistsLocal {n : SimplexCategory} (s : (∂Δ[2] : SSet.{w}).obj (op n)) :
    ∃ (i : Fin 3) (α : n ⟶ ⦋1⦌), α ≫ SimplexCategory.δ i = stdSimplex.objEquiv s.1 := by
  obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
  have hj : ∀ a : Fin (n.len + 1), (stdSimplex.objEquiv s.1).toOrderHom a ≠ i :=
    fun a h ↦ hi ⟨a, h⟩
  exact ⟨i, simplexFactorMissingLocal (stdSimplex.objEquiv s.1) i hj,
    simplexFactorMissingLocal_comp_δ _ i hj⟩

private def boundary2DescLocal {X : SSet.{w}} (e0 e1 e2 : (Δ[1] : SSet.{w}) ⟶ X)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e0)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e1)
    (h12 : stdSimplex.δ (0 : Fin 2) ≫ e0 = stdSimplex.δ (0 : Fin 2) ≫ e1) :
    (∂Δ[2] : SSet.{w}) ⟶ X := by
  let face : Fin 3 → ((Δ[1] : SSet.{w}) ⟶ X) := ![e0, e1, e2]
  have hEval0 {n : SimplexCategory} (k : Fin 3) (γ : n ⟶ ⦋1⦌) (hγ : ∀ a, γ.toOrderHom a = 0) :
      (face k).app (op n) (stdSimplex.objEquiv.symm γ) =
        (stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) ≫ face k).app
          (op n) (stdSimplex.objEquiv.symm (𝟙 n)) := by
    have hEq : γ = SimplexCategory.const n ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rw [hγ a]; rfl
    rw [hEq]; rfl
  have hEval1 {n : SimplexCategory} (k : Fin 3) (γ : n ⟶ ⦋1⦌) (hγ : ∀ a, γ.toOrderHom a = 1) :
      (face k).app (op n) (stdSimplex.objEquiv.symm γ) =
        (stdSimplex.map (SimplexCategory.const n ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) ≫ face k).app
          (op n) (stdSimplex.objEquiv.symm (𝟙 n)) := by
    have hEq : γ = SimplexCategory.const n ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; rw [hγ a]; rfl
    rw [hEq]; rfl
  have hFaceMatch : ∀ {n : SimplexCategory} (i j : Fin 3) (α β : n ⟶ ⦋1⦌),
      α ≫ SimplexCategory.δ i = β ≫ SimplexCategory.δ j →
      (face i).app (op n) (stdSimplex.objEquiv.symm α) =
        (face j).app (op n) (stdSimplex.objEquiv.symm β) := by
    intro n i j α β hEq
    by_cases hij : i = j
    · subst hij
      have hαβ : α = β := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
        exact Fin.succAbove_right_injective
          (congrArg (fun f : n ⟶ ⦋2⦌ ↦ f.toOrderHom a) hEq)
      rw [hαβ]
    · have hPt (a : Fin (n.len + 1)) :
          i.succAbove (α.toOrderHom a) = j.succAbove (β.toOrderHom a) :=
        congrArg (fun f : n ⟶ ⦋2⦌ ↦ f.toOrderHom a) hEq
      have hCheck (v w : Fin 2)
          (h : ∀ x y : Fin 2, i.succAbove x = j.succAbove y → x = v ∧ y = w) :
          (∀ a, α.toOrderHom a = v) ∧ (∀ a, β.toOrderHom a = w) :=
        ⟨fun a ↦ (h _ _ (hPt a)).1, fun a ↦ (h _ _ (hPt a)).2⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      · obtain ⟨hα, hβ⟩ := hCheck 1 1 (by decide)
        change (face 0).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 1).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval1 0 α hα, hEval1 1 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e0).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e1).app _ _; rw [h12]
      · obtain ⟨hα, hβ⟩ := hCheck 0 1 (by decide)
        change (face 0).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 2).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval0 0 α hα, hEval1 2 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e0).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e2).app _ _; rw [h01]
      · obtain ⟨hα, hβ⟩ := hCheck 1 1 (by decide)
        change (face 1).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 0).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval1 1 α hα, hEval1 0 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e1).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e0).app _ _; rw [h12]
      · obtain ⟨hα, hβ⟩ := hCheck 0 0 (by decide)
        change (face 1).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 2).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval0 1 α hα, hEval0 2 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e1).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e2).app _ _; rw [h02]
      · obtain ⟨hα, hβ⟩ := hCheck 1 0 (by decide)
        change (face 2).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 0).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval1 2 α hα, hEval0 0 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 0 ≫ e2).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e0).app _ _; rw [h01]
      · obtain ⟨hα, hβ⟩ := hCheck 0 0 (by decide)
        change (face 2).app (op n) (stdSimplex.objEquiv.symm α) =
          (face 1).app (op n) (stdSimplex.objEquiv.symm β)
        rw [hEval0 2 α hα, hEval0 1 β hβ]; change (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e2).app _ _ =
          (stdSimplex.map _ ≫ stdSimplex.δ 1 ≫ e1).app _ _; rw [h02]
  refine
    { app := fun d ↦ TypeCat.ofHom fun s ↦
        (face (boundary2FaceExistsLocal s).choose).app d
          (stdSimplex.objEquiv.symm (boundary2FaceExistsLocal s).choose_spec.choose)
      naturality := fun {d e} f ↦ by
        apply ConcreteCategory.hom_ext; intro s
        let s' := (∂Δ[2] : SSet.{w}).map f s
        change (face (boundary2FaceExistsLocal s').choose).app e
            (stdSimplex.objEquiv.symm (boundary2FaceExistsLocal s').choose_spec.choose) =
          X.map f ((face (boundary2FaceExistsLocal s).choose).app d
            (stdSimplex.objEquiv.symm (boundary2FaceExistsLocal s).choose_spec.choose))
        rw [← NatTrans.naturality_apply (face (boundary2FaceExistsLocal s).choose) f]
        have hMapStd : (Δ[1] : SSet.{w}).map f
            (stdSimplex.objEquiv.symm (boundary2FaceExistsLocal s).choose_spec.choose) =
            stdSimplex.objEquiv.symm (f.unop ≫ (boundary2FaceExistsLocal s).choose_spec.choose) := rfl
        rw [hMapStd]
        apply hFaceMatch (boundary2FaceExistsLocal s').choose (boundary2FaceExistsLocal s).choose
          (boundary2FaceExistsLocal s').choose_spec.choose
          (f.unop ≫ (boundary2FaceExistsLocal s).choose_spec.choose)
        rw [Category.assoc, (boundary2FaceExistsLocal s).choose_spec.choose_spec,
          (boundary2FaceExistsLocal s').choose_spec.choose_spec]
        rfl }

private theorem boundary2DescLocal_ι {X : SSet.{w}} (e0 e1 e2 : (Δ[1] : SSet.{w}) ⟶ X)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e0)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ e2 = stdSimplex.δ (1 : Fin 2) ≫ e1)
    (h12 : stdSimplex.δ (0 : Fin 2) ≫ e0 = stdSimplex.δ (0 : Fin 2) ≫ e1) (k : Fin 3) :
    boundary.ι k ≫ boundary2DescLocal e0 e1 e2 h01 h02 h12 = ![e0, e1, e2] k := by
  apply SSet.yonedaEquiv.injective
  let id1 : (Δ[1] : SSet.{w}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let s : (∂Δ[2] : SSet.{w}) _⦋1⦌ := (boundary.ι k).app (op ⦋1⦌) id1
  have hs : stdSimplex.objEquiv s.1 = SimplexCategory.δ k := by
    change stdSimplex.objEquiv (((boundary.ι k ≫ (boundary 2).ι).app (op ⦋1⦌)) id1) = _
    rw [boundary.ι_ι]; rfl
  have hEq : (boundary2FaceExistsLocal s).choose_spec.choose ≫
      SimplexCategory.δ (boundary2FaceExistsLocal s).choose = SimplexCategory.δ k := by
    rw [(boundary2FaceExistsLocal s).choose_spec.choose_spec, hs]
  change (![e0, e1, e2] (boundary2FaceExistsLocal s).choose).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (boundary2FaceExistsLocal s).choose_spec.choose) =
    (![e0, e1, e2] k).app (op ⦋1⦌) id1
  generalize (boundary2FaceExistsLocal s).choose_spec.choose = α at hEq ⊢
  generalize (boundary2FaceExistsLocal s).choose = i at hEq ⊢
  have hik : i = k := by
    by_contra hne
    have h0 : k.succAbove 0 ≠ i := by
      have h' : k.succAbove 0 = i.succAbove (α.toOrderHom 0) :=
        congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom 0) hEq.symm
      rw [h']; exact Fin.succAbove_ne _ _
    have h1 : k.succAbove 1 ≠ i := by
      have h' : k.succAbove 1 = i.succAbove (α.toOrderHom 1) :=
        congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom 1) hEq.symm
      rw [h']; exact Fin.succAbove_ne _ _
    revert h0 h1 hne; fin_cases i <;> fin_cases k <;> decide
  subst hik
  have hα : α = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a
    exact Fin.succAbove_right_injective (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ f.toOrderHom a) hEq)
  subst hα
  rfl

private theorem areHomotopic_uliftFunctor_map_local {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((SSet.uliftFunctor.{v + 1, v}).map f) ((SSet.uliftFunctor.{v + 1, v}).map g) := by
  let U := SSet.uliftFunctor.{v + 1, v}
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let φ : U.obj coherentIso.{v} ≅ coherentIso.{v + 1} :=
    { hom := (coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm fun w ↦
        WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0))
      inv :=
        { app d := ↾fun s ↦ ULift.up
            (ComposableArrows.mkOfObjOfMapSucc
              (fun i ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (s.obj i)))
              (fun _ ↦ ⟨⟩))
          naturality _ _ _ := by
            ext s
            apply ULift.ext
            refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change WalkingIso.equivBool.symm (WalkingIso.equivBool
          (((coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm
            (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0)))).app d x |>.obj i)) =
          x.down.obj i
        have hnat := ConcreteCategory.congr_hom
          (((coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm
            (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0)))).naturality
            (SimplexCategory.const ⦋0⦌ d.unop i).op) x
        have hpt := congrFun ((coherentIso.homEquivVertices (U.obj coherentIso.{v})).apply_symm_apply
          (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0))))
          ((U.obj coherentIso.{v}).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
        have hobj : (((coherentIso.homEquivVertices (U.obj coherentIso.{v})).symm
            (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0)))).app d x).obj i =
            WalkingIso.equivBool.symm (WalkingIso.equivBool (x.down.obj i)) := by
          have h1 := congrArg (fun a : coherentIso.{v + 1} _⦋0⦌ ↦ a.obj 0) hnat
          exact h1.symm.trans hpt
        rw [hobj, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      inv_hom_id := by
        apply (coherentIso.homEquivVertices coherentIso.{v + 1}).injective
        funext x
        have hpt := congrFun ((coherentIso.homEquivVertices (U.obj coherentIso.{v})).apply_symm_apply
          (fun w ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (w.down.obj 0))))
          (ULift.up (ComposableArrows.mkOfObjOfMapSucc
            (fun i : Fin 1 ↦ WalkingIso.equivBool.symm (WalkingIso.equivBool (x.obj i)))
            (fun _ ↦ ⟨⟩)))
        exact hpt.trans (by
          change WalkingIso.equivBool.{v + 1}.symm (WalkingIso.equivBool.{v}
            (WalkingIso.equivBool.{v}.symm (WalkingIso.equivBool.{v + 1} (x.obj 0)))) = x.obj 0
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]) }
  let H' : U.obj A ⊗ coherentIso.{v + 1} ⟶ U.obj B :=
    (𝟙 (U.obj A) ⊗ₘ φ.inv) ≫ Functor.LaxMonoidal.μ U A coherentIso.{v} ≫ U.map H
  have hUProd := isLimitOfPreserves U (tensorProductIsBinaryProduct A coherentIso.{v})
  have hconst_gen (x : coherentIso.{v} _⦋0⦌) (y : coherentIso.{v + 1} _⦋0⦌)
      (hxy : WalkingIso.equivBool (y.obj 0) = WalkingIso.equivBool (x.obj 0)) :
      lift (𝟙 (U.obj A)) (SSet.const y) ≫ (𝟙 (U.obj A) ⊗ₘ φ.inv) ≫
        Functor.LaxMonoidal.μ U A coherentIso.{v} = U.map (lift (𝟙 A) (SSet.const x)) := by
    refine hUProd.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change _ ≫ U.map (fst A coherentIso.{v}) = _ ≫ U.map (fst A coherentIso.{v})
      rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst, lift_fst_assoc,
        Category.comp_id, ← U.map_comp, lift_fst, U.map_id]
    · change _ ≫ U.map (snd A coherentIso.{v}) = _ ≫ U.map (snd A coherentIso.{v})
      rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd, lift_snd_assoc,
        ← U.map_comp, lift_snd]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply ULift.ext
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      change WalkingIso.equivBool.symm (WalkingIso.equivBool (y.obj 0)) = x.obj 0
      rw [hxy, Equiv.symm_apply_apply]
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
      hconst_gen coherentIso.x₀ coherentIso.x₀ rfl, ← U.map_comp, h₀]
  · rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _),
      hconst_gen coherentIso.x₁ coherentIso.x₁ rfl, ← U.map_comp, h₁]

private theorem exists_catInfinity_twoSimplex_of_areHomotopic
    {C₀ C₁ C₂ : SmallQuasicategory.{v}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hh : AreHomotopic h (f ≫ g)) :
    ∃ σ : (Δ[2] : SSet.{v + 1}) ⟶ catInfinity.{v},
      stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C₀ C₂).symm h).val := by
  let ef := (catInfinity.edgeEquiv C₀ C₁).symm f
  let eg := (catInfinity.edgeEquiv C₁ C₂).symm g
  let eh := (catInfinity.edgeEquiv C₀ C₂).symm h
  have h12 : stdSimplex.δ (0 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eg.val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.injective
    exact ef.property.2.trans eg.property.1.symm
  have h01 : stdSimplex.δ (1 : Fin 2) ≫ ef.val = stdSimplex.δ (1 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.injective
    exact ef.property.1.trans eh.property.1.symm
  have h02 : stdSimplex.δ (0 : Fin 2) ≫ eg.val = stdSimplex.δ (0 : Fin 2) ≫ eh.val := by
    apply SSet.yonedaEquiv.injective; apply catInfinity.vertexEquiv.injective
    exact eg.property.2.trans eh.property.2.symm
  let b := boundary2DescLocal eg.val eh.val ef.val h12 h01 h02
  have hf : boundary.ι 2 ≫ b = ef.val := boundary2DescLocal_ι eg.val eh.val ef.val h12 h01 h02 2
  have hg : boundary.ι 0 ≫ b = eg.val := boundary2DescLocal_ι eg.val eh.val ef.val h12 h01 h02 0
  have hh' : boundary.ι 1 ≫ b = eh.val := boundary2DescLocal_ι eg.val eh.val ef.val h12 h01 h02 1
  let : C₀.1.Quasicategory := C₀.2
  let : C₂.1.Quasicategory := C₂.2
  let : (catInfinity.lift C₂).Quasicategory := (quasicategory_ulift_iff C₂.1).2 C₂.2
  have hLift : AreHomotopic ((SSet.uliftFunctor.{v + 1, v}).map h)
      ((SSet.uliftFunctor.{v + 1, v}).map (f ≫ g)) :=
    areHomotopic_uliftFunctor_map_local hh
  obtain ⟨isoFun⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hLift)
  obtain ⟨eFun, heFun⟩ := exists_edge_of_homotopyCategory_hom isoFun.hom
  have heFunIso : IsIso (homMk eFun) := heFun.symm ▸ inferInstance
  obtain ⟨σ, hσ⟩ := (catInfinity.exists_twoSimplex_iff b hf hg hh').2 ⟨eFun, heFunIso⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · change (boundary.ι 2 ≫ (boundary 2).ι) ≫ σ = ef.val; rw [Category.assoc, hσ, hf]
  · change (boundary.ι 0 ≫ (boundary 2).ι) ≫ σ = eg.val; rw [Category.assoc, hσ, hg]
  · change (boundary.ι 1 ≫ (boundary 2).ι) ≫ σ = eh.val; rw [Category.assoc, hσ, hh']

/-! ### Section 1: The étale subcategory `lTopEt ⊆ LTop` and duality with `rTopEt` -/

section LTopEt

/-- The inverse image functor represented by an edge of `LTop.{u}`. -/
@[expose] def lTopEdgeInverseImage {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.1)).1 ⟶
      (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.1)).1 :=
  catInfinityOneSimplexFunctor e.edge.1

private theorem isEtaleLeftGeometricMorphism_lTopEdgeInverseImage_congr
    {a b a' b' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (k : Edge a b) (k' : Edge a' b') (hk : k.edge = k'.edge) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage k) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage k') := by
  obtain ⟨k, rfl, rfl⟩ := k
  obtain ⟨k', rfl, rfl⟩ := k'
  cases hk
  rfl

/-- The morphisms of `LTop.HomotopyCategory` represented by an étale left-adjoint geometric
morphism. -/
@[expose] def lTopEtaleHom : MorphismProperty (LTop.{u} : SSet.{u + 2}).HomotopyCategory :=
  fun x y f ↦ ∃ e : Edge x.as.as y.as.as,
    homMk e = f ∧ IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e)

private theorem isEtaleLeftGeometricMorphism_eqToHom_iff {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (eqToHom hX ≫ f ≫ eqToHom hY) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} f := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem lTopVertexCarrier_isInfinityTopos (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv v.1).1 :=
  (mem_LTop_vertex_iff v.1).1 v.2

private def lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : LTopStrict.{u} :=
  LTopStrict.of (lTopVertexCarrier_isInfinityTopos v)

private theorem lTopVertex_lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopVertex (lTopStrictOfVertex v) = v := by
  apply Subtype.ext
  apply catInfinity.vertexEquiv.injective
  exact vertexEquiv_lTopVertex (lTopStrictOfVertex v)

private theorem catInfinity_edgeEquiv_cast {A B A' B' : SmallQuasicategory.{u + 1}}
    (hA : A = A') (hB : B = B')
    (c : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
    (c' : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A') B')
    (hc : c.val = c'.val) :
    catInfinity.edgeEquiv A' B' c' =
      eqToHom (congrArg Subtype.val hA.symm) ≫ catInfinity.edgeEquiv A B c ≫
        eqToHom (congrArg Subtype.val hB) := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (catInfinity.edgeEquiv A B) (Subtype.ext hc.symm)

private theorem lTopEdgeInverseImage_eq_lTopEdgeFunctor {X Y : LTopStrict.{u}}
    (e : Edge (lTopVertex X) (lTopVertex Y)) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeFunctor e) := by
  have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.1 = (lTopVertex X).1 :=
    congrArg Subtype.val e.src_eq
  have h0 : (largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.1 = (lTopVertex Y).1 :=
    congrArg Subtype.val e.tgt_eq
  have hX : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.1) = X.val :=
    (congrArg catInfinity.vertexEquiv h1).trans (vertexEquiv_lTopVertex X)
  have hY : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.1) = Y.val :=
    (congrArg catInfinity.vertexEquiv h0).trans (vertexEquiv_lTopVertex Y)
  have heq : lTopEdgeFunctor e =
      eqToHom (congrArg Subtype.val hX.symm) ≫ lTopEdgeInverseImage e ≫
        eqToHom (congrArg Subtype.val hY) :=
    catInfinity_edgeEquiv_cast hX hY _ _ rfl
  rw [heq, isEtaleLeftGeometricMorphism_eqToHom_iff]

/-- The class of an edge of `LTop` is étale iff its inverse image functor is étale. -/
theorem lTopEtaleHom_homMk_iff {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    lTopEtaleHom.{u} (homMk e) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e) := by
  let X := lTopStrictOfVertex v
  let Y := lTopStrictOfVertex w
  have hv : lTopVertex X = v := lTopVertex_lTopStrictOfVertex v
  have hw : lTopVertex Y = w := lTopVertex_lTopStrictOfVertex w
  have key : ∀ {v' w' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
      (hv' : lTopVertex X = v') (hw' : lTopVertex Y = w') (e₀ : Edge v' w'),
      lTopEtaleHom.{u} (homMk e₀) ↔
        IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e₀) := by
    rintro _ _ rfl rfl e₀
    refine ⟨?_, fun h ↦ ⟨e₀, rfl, h⟩⟩
    rintro ⟨e', h, h'⟩
    have := Y.val.2
    rw [lTopEdgeInverseImage_eq_lTopEdgeFunctor] at h' ⊢
    exact (isEtaleLeftGeometricMorphism_iff_of_areHomotopic
      (areHomotopic_lTopEdgeFunctor h)).1 h'
  exact key hv hw e

/-- Étale left-adjoint geometric morphisms contain identities and are closed under composition. -/
instance isMultiplicative_lTopEtaleHom : lTopEtaleHom.{u}.IsMultiplicative where
  id_mem x := by
    induction x using HomotopyCategory.rec with | mk x =>
    let X : LTopStrict.{u} := lTopStrictOfVertex x
    have hx : lTopVertex X = x := lTopVertex_lTopStrictOfVertex x
    have : X.val.1.Quasicategory := X.val.2
    have hid : IsInverseImageFunctor (𝟙 X.val.1) :=
      (isInverseImageFunctor_iff_isLTopMorphism X.property (𝟙 X.val.1)).2 (isLTopMorphism_id X.val.1)
    have hEdge : lTopEdge (X := X) (Y := X) hid = Edge.id (lTopVertex X) := by
      apply Edge.ext
      change lTopNerveIso.{u}.hom.app (op ⦋1⦌) (simplicialNerveEdge (LTopStrict.hom hid)).edge =
        (Edge.id (lTopVertex X)).edge
      rw [LTopStrict.hom_id X hid, simplicialNerveEdge_id]
      exact NatTrans.naturality_apply lTopNerveIso.{u}.hom (SimplexCategory.σ (0 : Fin 1)).op
        (simplicialNerveVertex X)
    have hEt : lTopEtaleHom.{u} (𝟙 (HomotopyCategory.mk (lTopVertex X))) := by
      rw [← HomotopyCategory.homMk_id, ← hEdge, lTopEtaleHom_homMk_iff,
        lTopEdgeInverseImage_eq_lTopEdgeFunctor, lTopEdgeFunctor_lTopEdge]
      exact isEtaleLeftGeometricMorphism_id X.property
    have key : ∀ {x' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}, lTopVertex X = x' →
        lTopEtaleHom.{u} (𝟙 (HomotopyCategory.mk x')) := by
      rintro _ rfl; exact hEt
    exact key hx
  comp_mem {x y z} f g hf hg := by
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    induction z using HomotopyCategory.rec with | mk z =>
    let X := lTopStrictOfVertex x
    let Y := lTopStrictOfVertex y
    let Z := lTopStrictOfVertex z
    have hx : lTopVertex X = x := lTopVertex_lTopStrictOfVertex x
    have hy : lTopVertex Y = y := lTopVertex_lTopStrictOfVertex y
    have hz : lTopVertex Z = z := lTopVertex_lTopStrictOfVertex z
    obtain ⟨a, rfl, ha⟩ := hf
    obtain ⟨b, rfl, hb⟩ := hg
    have key : ∀ {x' y' z' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
        (hx' : lTopVertex X = x') (hy' : lTopVertex Y = y') (hz' : lTopVertex Z = z')
        (a' : Edge x' y') (b' : Edge y' z'),
        IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage a') →
        IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage b') →
        lTopEtaleHom.{u} (homMk a' ≫ homMk b') := by
      rintro _ _ _ rfl rfl rfl a' b' ha' hb'
      rw [lTopEdgeInverseImage_eq_lTopEdgeFunctor] at ha' hb'
      rw [← lTopEdge_lTopEdgeFunctor a', ← lTopEdge_lTopEdgeFunctor b', homMk_lTopEdge_comp,
        lTopEtaleHom_homMk_iff, lTopEdgeInverseImage_eq_lTopEdgeFunctor, lTopEdgeFunctor_lTopEdge]
      exact isEtaleLeftGeometricMorphism_comp ha' hb'
    exact key hx hy hz a b ha hb

/-- Every equivalence of `LTop` is étale. -/
theorem isomorphisms_le_lTopEtaleHom :
    isomorphisms (LTop.{u} : SSet.{u + 2}).HomotopyCategory ≤ lTopEtaleHom.{u} := by
  intro x y f hf
  induction x using HomotopyCategory.rec with | mk x =>
  induction y using HomotopyCategory.rec with | mk y =>
  let X := lTopStrictOfVertex x
  let Y := lTopStrictOfVertex y
  have hx : lTopVertex X = x := lTopVertex_lTopStrictOfVertex x
  have hy : lTopVertex Y = y := lTopVertex_lTopStrictOfVertex y
  have key : ∀ {x' y' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
      (hx' : lTopVertex X = x') (hy' : lTopVertex Y = y')
      (f' : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk y'),
      IsIso f' → lTopEtaleHom.{u} f' := by
    rintro _ _ rfl rfl f' hf'
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f'
    rw [lTopEtaleHom_homMk_iff, lTopEdgeInverseImage_eq_lTopEdgeFunctor]
    have hIsoCat : IsIso (homMk (e.map LTop.{u}.ι)) :=
      inferInstanceAs (IsIso ((mapHomotopyCategory LTop.{u}.ι).map (homMk e)))
    have hCat : categoricalEquivalences (lTopEdgeFunctor e) := by
      have := X.val.2
      have := Y.val.2
      let F := lTopEdgeFunctor e
      have hEq : (e.map LTop.{u}.ι).edge = SSet.yonedaEquiv (catInfinityEdgeOf F) := by
        have hSym : (catInfinity.edgeEquiv X.val Y.val).symm F =
            ⟨SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge,
              coherentEdge_property e⟩ :=
          (catInfinity.edgeEquiv X.val Y.val).symm_apply_apply _
        have hVal : catInfinityEdgeOf F = SSet.yonedaEquiv.symm (e.map LTop.{u}.ι).edge :=
          congrArg Subtype.val hSym
        rw [hVal, Equiv.apply_symm_apply]
      have hIso2 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf F)))) := by
        have htr {a b a' b' : (largeCatInfinity.{u}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
            (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
          obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
          obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
          obtain rfl := Edge.ext hk
          exact hi
        exact htr (e.map LTop.{u}.ι) (Edge.mk' _) hEq hIsoCat
      exact (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 hIso2
    exact isEtaleLeftGeometricMorphism_of_categoricalEquivalences X.property Y.property hCat
  exact key hx hy f hf

/-- **The ∞-category `LTop^ét` of HTT Remark 6.3.5.3 / 6.3.5.10**: the wide subcategory of
`LTop.{u}` whose morphisms are the étale inverse image functors. -/
@[expose] def lTopEt : (LTop.{u} : SSet.{u + 2}).Subcomplex :=
  wideHomotopySubcategory (LTop.{u} : SSet.{u + 2}) lTopEtaleHom.{u}

/-- Every ∞-topos is an object of `lTopEt`. -/
theorem mem_lTopEt_vertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    v ∈ lTopEt.{u}.obj (op ⦋0⦌) :=
  mem_wideHomotopySubcategory_vertex _ _ v

/-- A simplex of `LTop` lies in `lTopEt` iff every 1-simplex face represents an étale left-adjoint
geometric morphism. -/
theorem mem_lTopEt_iff {n : SimplexCategoryᵒᵖ} (σ : (LTop.{u} : SSet.{u + 2}).obj n) :
    σ ∈ lTopEt.{u}.obj n ↔ ∀ α : ⦋1⦌ ⟶ n.unop,
      IsEtaleLeftGeometricMorphism.{u, u + 1}
        (lTopEdgeInverseImage (Edge.mk' ((LTop.{u} : SSet.{u + 2}).map α.op σ))) :=
  (mem_wideHomotopySubcategory_iff_edges _ _ σ).trans
    (forall_congr' fun _ ↦ lTopEtaleHom_homMk_iff _)

/-- An edge of `LTop` lies in `lTopEt` iff its inverse image functor is étale. -/
theorem edge_mem_lTopEt_iff {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e) :=
  (edge_mem_wideHomotopySubcategory_iff _ e).trans (lTopEtaleHom_homMk_iff e)

/-- The inclusion `lTopEt ↪ LTop` is an inner fibration. -/
theorem innerFibration_lTopEt_ι : InnerFibration lTopEt.{u}.ι :=
  innerFibration_homotopySubcategory_ι _ fun _ _ h ↦ WideSubcategory.ext h

/-- `lTopEt` is an ∞-category. -/
instance quasicategory_lTopEt : (lTopEt.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h

/-- Every equivalence of `LTop` lies in `lTopEt`. -/
theorem edge_mem_lTopEt_of_isIso {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w)
    [h : IsIso (homMk e)] : e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) :=
  (edge_mem_lTopEt_iff e).2 ((lTopEtaleHom_homMk_iff e).1 (isomorphisms_le_lTopEtaleHom _ h))

/-- Composites of étale morphisms in `LTop` lie in `lTopEt`. -/
theorem edge_mem_lTopEt_of_compStruct {v w x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e : Edge v w} {f : Edge w x} {g : Edge v x}
    (t : Edge.CompStruct e f g) (he : e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌))
    (hf : f.edge ∈ lTopEt.{u}.obj (op ⦋1⦌)) : g.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
  rw [edge_mem_lTopEt_iff, ← lTopEtaleHom_homMk_iff] at he hf ⊢
  rw [← HomotopyCategory.homMk_comp_homMk t]
  exact lTopEtaleHom.comp_mem _ _ he hf

/-- An edge of `lTopEt` is an equivalence iff it is an equivalence in `LTop`. -/
theorem isIso_homMk_lTopEt_iff {v w : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ IsIso (homMk (e.map lTopEt.{u}.ι)) :=
  isIso_homMk_wideHomotopySubcategory_iff _ isomorphisms_le_lTopEtaleHom e

/-- Two functors into `lTopEt` are homotopic in `lTopEt` as soon as their composites into `LTop`
are homotopic in `LTop` (since `lTopEt` is a wide subcategory containing all equivalences). -/
theorem areHomotopic_of_comp_lTopEt_ι {T : SSet.{u + 2}}
    {f g : T ⟶ (lTopEt.{u} : SSet.{u + 2})}
    (h : AreHomotopic (f ≫ lTopEt.{u}.ι) (g ≫ lTopEt.{u}.ι)) : AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hRange : Subcomplex.range H ≤ lTopEt.{u} := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩
    induction d using SimplexCategory.rec with
    | _ m =>
      rw [mem_lTopEt_iff]
      intro α
      let e : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso.{u + 2} :=
        stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
      have heH : (LTop.{u} : SSet.{u + 2}).map α.op (H.app (op ⦋m⦌) σ) =
          SSet.yonedaEquiv (e ≫ H) := by
        rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        exact (NatTrans.naturality_apply H α.op σ).symm
      let t₁ : (Δ[0] : SSet.{u + 2}) ⟶ T := stdSimplex.δ (0 : Fin 2) ≫ e ≫ fst T _
      let eT : (Δ[1] : SSet.{u + 2}) ⟶ T := e ≫ fst T _
      let eI : (Δ[1] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} := e ≫ snd T _
      let i₀ : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} := stdSimplex.δ (1 : Fin 2) ≫ eI
      let s₀ : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso.{u + 2} :=
        lift eT (SSet.const (SSet.yonedaEquiv i₀))
      let s₁ : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso.{u + 2} :=
        lift (SSet.const (SSet.yonedaEquiv t₁)) eI
      have hIsIso_s₁ : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (s₁ ≫ H)))) := by
        have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv eI))) := by
          have : coherentIso.{u + 2}.KanComplex := coherentIso_kanComplex
          exact (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{u + 2})).all_isIso _
        let m : coherentIso.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2}) :=
          lift (SSet.const (SSet.yonedaEquiv t₁)) (𝟙 _) ≫ H
        have hm : eI ≫ m = s₁ ≫ H := by
          have h1 : eI ≫ lift (SSet.const (SSet.yonedaEquiv t₁)) (𝟙 _) = s₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [s₁, SSet.comp_const]
            · simp [s₁]
          dsimp only [m]
          rw [← Category.assoc, h1]
        have hImg : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv eI)).map m)) :=
          inferInstanceAs (IsIso ((mapHomotopyCategory m).map
            (homMk (Edge.mk' (SSet.yonedaEquiv eI)))))
        have key {a b a' b' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
            (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
          obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
          obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
          obtain rfl := Edge.ext hk
          exact hi
        exact key ((Edge.mk' (SSet.yonedaEquiv eI)).map m) (Edge.mk' (SSet.yonedaEquiv (s₁ ≫ H)))
          (by change m.app (op ⦋1⦌) (SSet.yonedaEquiv eI) = _; rw [← SSet.yonedaEquiv_comp, hm]; rfl)
          hImg
      have hMem_s₀ : SSet.yonedaEquiv (s₀ ≫ H) ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
        have hVert : SSet.yonedaEquiv i₀ = coherentIso.x₀ ∨ SSet.yonedaEquiv i₀ = coherentIso.x₁ := by
          cases hb : WalkingIso.equivBool ((SSet.yonedaEquiv i₀).obj 0) with
          | false =>
            exact Or.inl (ComposableArrows.ext₀ (WalkingIso.equivBool.injective hb))
          | true =>
            exact Or.inr (ComposableArrows.ext₀ (WalkingIso.equivBool.injective hb))
        rcases hVert with hv | hv
        · have hs₀ : s₀ ≫ H = eT ≫ f ≫ lTopEt.{u}.ι := by
            rw [← h₀, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, Category.comp_id, s₀]
            · simp only [Category.assoc, lift_snd, SSet.comp_const, s₀, hv]
          rw [hs₀, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact (SSet.yonedaEquiv (eT ≫ f)).2
        · have hs₀ : s₀ ≫ H = eT ≫ g ≫ lTopEt.{u}.ι := by
            rw [← h₁, ← Category.assoc]
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, Category.comp_id, s₀]
            · simp only [Category.assoc, lift_snd, SSet.comp_const, s₀, hv]
          rw [hs₀, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact (SSet.yonedaEquiv (eT ≫ g)).2
      let σT : (Δ[2] : SSet.{u + 2}) ⟶ T :=
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ eT
      let σI : (Δ[2] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} :=
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ eI
      let τ : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := lift σT σI ≫ H
      have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = s₀ ≫ H := by
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, s₀]
          dsimp only [σT]
          rw [← Category.assoc]
          have : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
        · simp only [Category.assoc, lift_snd, s₀]
          dsimp only [σI]
          rw [← Category.assoc]
          have : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
              stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) := by
            change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ =
              _ ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
            congr 1; decide
          rw [this, Category.assoc]
          change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ i₀ = _
          conv_lhs => rw [hom_stdSimplex_zero_eq_const i₀]
          rw [SSet.comp_const]
      have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = s₁ ≫ H := by
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, s₁]
          dsimp only [σT]
          rw [← Category.assoc]
          have : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) := by
            change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ =
              _ ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
            congr 1; decide
          rw [this, Category.assoc]
          change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ t₁ = _
          conv_lhs => rw [hom_stdSimplex_zero_eq_const t₁]
          rw [SSet.comp_const]
        · simp only [Category.assoc, lift_snd, s₁]
          dsimp only [σI]
          rw [← Category.assoc]
          have : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
      have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = e ≫ H := by
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          dsimp only [σT]
          rw [← Category.assoc]
          have : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
        · simp only [Category.assoc, lift_snd]
          dsimp only [σI]
          rw [← Category.assoc]
          have : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
      let τs := SSet.yonedaEquiv τ
      have hδ₂ : (LTop.{u} : SSet.{u + 2}).δ 2 τs = SSet.yonedaEquiv (s₀ ≫ H) := by
        rw [delta_yonedaEquiv_local, hτ₂]
      have hδ₀ : (LTop.{u} : SSet.{u + 2}).δ 0 τs = SSet.yonedaEquiv (s₁ ≫ H) := by
        rw [delta_yonedaEquiv_local, hτ₀]
      have hδ₁ : (LTop.{u} : SSet.{u + 2}).δ 1 τs = SSet.yonedaEquiv (e ≫ H) := by
        rw [delta_yonedaEquiv_local, hτ₁]
      have hMid : (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (s₁ ≫ H)) =
          (LTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (s₀ ≫ H)) := by
        rw [← hδ₀, ← hδ₂]
        exact (SSet.δ_comp_δ_apply (S := (LTop.{u} : SSet.{u + 2}))
          (i := (0 : Fin 2)) (j := 1) (by decide) τs).symm
      have hSrc : (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (e ≫ H)) =
          (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (s₀ ≫ H)) := by
        rw [← hδ₁, ← hδ₂]
        exact (SSet.δ_comp_δ_apply (S := (LTop.{u} : SSet.{u + 2}))
          (i := (1 : Fin 2)) (j := 1) (by decide) τs).symm
      have hTgt : (LTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (e ≫ H)) =
          (LTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (s₁ ≫ H)) := by
        rw [← hδ₁, ← hδ₀]
        exact SSet.δ_comp_δ_apply (S := (LTop.{u} : SSet.{u + 2}))
          (i := (0 : Fin 2)) (j := 0) (by decide) τs
      let e₀ := Edge.mk' (SSet.yonedaEquiv (s₀ ≫ H))
      let e₁ : Edge _ _ := Edge.mk (SSet.yonedaEquiv (s₁ ≫ H)) hMid rfl
      let e₂ : Edge _ _ := Edge.mk (SSet.yonedaEquiv (e ≫ H)) hSrc hTgt
      have hcomp : Edge.CompStruct e₀ e₁ e₂ := ⟨τs, hδ₂, hδ₀, hδ₁⟩
      have hIso_e₁ : IsIso (homMk e₁) := by
        have key {a b a' b' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
            (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
          obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
          obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
          obtain rfl := Edge.ext hk
          exact hi
        exact key (Edge.mk' (SSet.yonedaEquiv (s₁ ≫ H))) e₁ rfl hIsIso_s₁
      have hMem_e : SSet.yonedaEquiv (e ≫ H) ∈ lTopEt.{u}.obj (op ⦋1⦌) :=
        edge_mem_lTopEt_of_compStruct hcomp hMem_s₀ (edge_mem_lTopEt_of_isIso e₁)
      rw [heH]
      exact (edge_mem_lTopEt_iff (Edge.mk' (SSet.yonedaEquiv (e ≫ H)))).1 hMem_e
  let H' : T ⊗ coherentIso.{u + 2} ⟶ (lTopEt.{u} : SSet.{u + 2}) := Subcomplex.lift H hRange
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · exact (cancel_mono lTopEt.{u}.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι]; exact h₀)
  · exact (cancel_mono lTopEt.{u}.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι]; exact h₁)

/-- Two functors into `rTopEt` are homotopic in `rTopEt` as soon as their composites into `rTop`
are homotopic in `rTop` (since `rTopEt` is a wide subcategory containing all equivalences). -/
theorem areHomotopic_of_comp_rTopEt_ι {T : SSet.{u + 2}}
    {f g : T ⟶ (rTopEt.{u} : SSet.{u + 2})}
    (h : AreHomotopic (f ≫ rTopEt.{u}.ι) (g ≫ rTopEt.{u}.ι)) : AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hRange : Subcomplex.range H ≤ rTopEt.{u} := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩
    induction d using SimplexCategory.rec with
    | _ m =>
      rw [mem_rTopEt_iff]
      intro α
      let e : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso.{u + 2} :=
        stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
      have heH : (rTop.{u} : SSet.{u + 2}).map α.op (H.app (op ⦋m⦌) σ) =
          SSet.yonedaEquiv (e ≫ H) := by
        rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        exact (NatTrans.naturality_apply H α.op σ).symm
      let t₁ : (Δ[0] : SSet.{u + 2}) ⟶ T := stdSimplex.δ (0 : Fin 2) ≫ e ≫ fst T _
      let eT : (Δ[1] : SSet.{u + 2}) ⟶ T := e ≫ fst T _
      let eI : (Δ[1] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} := e ≫ snd T _
      let i₀ : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} := stdSimplex.δ (1 : Fin 2) ≫ eI
      let s₀ : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso.{u + 2} :=
        lift eT (SSet.const (SSet.yonedaEquiv i₀))
      let s₁ : (Δ[1] : SSet.{u + 2}) ⟶ T ⊗ coherentIso.{u + 2} :=
        lift (SSet.const (SSet.yonedaEquiv t₁)) eI
      have hIsIso_s₁ : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (s₁ ≫ H)))) := by
        have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv eI))) := by
          have : coherentIso.{u + 2}.KanComplex := coherentIso_kanComplex
          exact (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{u + 2})).all_isIso _
        let m : coherentIso.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2}) :=
          lift (SSet.const (SSet.yonedaEquiv t₁)) (𝟙 _) ≫ H
        have hm : eI ≫ m = s₁ ≫ H := by
          have h1 : eI ≫ lift (SSet.const (SSet.yonedaEquiv t₁)) (𝟙 _) = s₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [s₁, SSet.comp_const]
            · simp [s₁]
          dsimp only [m]
          rw [← Category.assoc, h1]
        have hImg : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv eI)).map m)) :=
          inferInstanceAs (IsIso ((mapHomotopyCategory m).map
            (homMk (Edge.mk' (SSet.yonedaEquiv eI)))))
        have key {a b a' b' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
            (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
          obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
          obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
          obtain rfl := Edge.ext hk
          exact hi
        exact key ((Edge.mk' (SSet.yonedaEquiv eI)).map m) (Edge.mk' (SSet.yonedaEquiv (s₁ ≫ H)))
          (by change m.app (op ⦋1⦌) (SSet.yonedaEquiv eI) = _; rw [← SSet.yonedaEquiv_comp, hm]; rfl)
          hImg
      have hMem_s₀ : SSet.yonedaEquiv (s₀ ≫ H) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
        have hVert : SSet.yonedaEquiv i₀ = coherentIso.x₀ ∨ SSet.yonedaEquiv i₀ = coherentIso.x₁ := by
          cases hb : WalkingIso.equivBool ((SSet.yonedaEquiv i₀).obj 0) with
          | false => exact Or.inl (ComposableArrows.ext₀ (WalkingIso.equivBool.injective hb))
          | true => exact Or.inr (ComposableArrows.ext₀ (WalkingIso.equivBool.injective hb))
        rcases hVert with hv | hv
        · have hs₀ : s₀ ≫ H = eT ≫ f ≫ rTopEt.{u}.ι := by
            rw [← h₀, ← Category.assoc]; congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, Category.comp_id, s₀]
            · simp only [Category.assoc, lift_snd, SSet.comp_const, s₀, hv]
          rw [hs₀, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact (SSet.yonedaEquiv (eT ≫ f)).2
        · have hs₀ : s₀ ≫ H = eT ≫ g ≫ rTopEt.{u}.ι := by
            rw [← h₁, ← Category.assoc]; congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, lift_fst, Category.comp_id, s₀]
            · simp only [Category.assoc, lift_snd, SSet.comp_const, s₀, hv]
          rw [hs₀, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact (SSet.yonedaEquiv (eT ≫ g)).2
      let σT : (Δ[2] : SSet.{u + 2}) ⟶ T :=
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ eT
      let σI : (Δ[2] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} :=
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ eI
      let τ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := lift σT σI ≫ H
      have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = s₀ ≫ H := by
        rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, s₀]; dsimp only [σT]; rw [← Category.assoc]
          have : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
        · simp only [Category.assoc, lift_snd, s₀]; dsimp only [σI]; rw [← Category.assoc]
          have : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
              stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) := by
            change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ =
              _ ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
            congr 1; decide
          rw [this, Category.assoc]
          change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ i₀ = _
          conv_lhs => rw [hom_stdSimplex_zero_eq_const i₀]
          rw [SSet.comp_const]
      have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = s₁ ≫ H := by
        rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, s₁]; dsimp only [σT]; rw [← Category.assoc]
          have : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) := by
            change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ =
              _ ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
            congr 1; decide
          rw [this, Category.assoc]
          change stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ t₁ = _
          conv_lhs => rw [hom_stdSimplex_zero_eq_const t₁]
          rw [SSet.comp_const]
        · simp only [Category.assoc, lift_snd, s₁]; dsimp only [σI]; rw [← Category.assoc]
          have : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
      have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = e ≫ H := by
        rw [← Category.assoc]; congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]; dsimp only [σT]; rw [← Category.assoc]
          have : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
        · simp only [Category.assoc, lift_snd]; dsimp only [σI]; rw [← Category.assoc]
          have : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
              𝟙 (Δ[1] : SSet.{u + 2}) := by
            change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ _ = _
            rw [← CategoryTheory.Functor.map_comp]
            have h' : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
            rw [h', CategoryTheory.Functor.map_id]
          rw [this, Category.id_comp]
      let τs := SSet.yonedaEquiv τ
      have hδ₂ : (rTop.{u} : SSet.{u + 2}).δ 2 τs = SSet.yonedaEquiv (s₀ ≫ H) := by
        rw [delta_yonedaEquiv_local, hτ₂]
      have hδ₀ : (rTop.{u} : SSet.{u + 2}).δ 0 τs = SSet.yonedaEquiv (s₁ ≫ H) := by
        rw [delta_yonedaEquiv_local, hτ₀]
      have hδ₁ : (rTop.{u} : SSet.{u + 2}).δ 1 τs = SSet.yonedaEquiv (e ≫ H) := by
        rw [delta_yonedaEquiv_local, hτ₁]
      have hMid : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (s₁ ≫ H)) =
          (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (s₀ ≫ H)) := by
        rw [← hδ₀, ← hδ₂]
        exact (SSet.δ_comp_δ_apply (S := (rTop.{u} : SSet.{u + 2}))
          (i := (0 : Fin 2)) (j := 1) (by decide) τs).symm
      have hSrc : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (e ≫ H)) =
          (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (s₀ ≫ H)) := by
        rw [← hδ₁, ← hδ₂]
        exact (SSet.δ_comp_δ_apply (S := (rTop.{u} : SSet.{u + 2}))
          (i := (1 : Fin 2)) (j := 1) (by decide) τs).symm
      have hTgt : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (e ≫ H)) =
          (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (s₁ ≫ H)) := by
        rw [← hδ₁, ← hδ₀]
        exact SSet.δ_comp_δ_apply (S := (rTop.{u} : SSet.{u + 2}))
          (i := (0 : Fin 2)) (j := 0) (by decide) τs
      let e₀ := Edge.mk' (SSet.yonedaEquiv (s₀ ≫ H))
      let e₁ : Edge _ _ := Edge.mk (SSet.yonedaEquiv (s₁ ≫ H)) hMid rfl
      let e₂ : Edge _ _ := Edge.mk (SSet.yonedaEquiv (e ≫ H)) hSrc hTgt
      have hcomp : Edge.CompStruct e₀ e₁ e₂ := ⟨τs, hδ₂, hδ₀, hδ₁⟩
      have hIso_e₁ : IsIso (homMk e₁) := by
        have key {a b a' b' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
            (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
          obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
          obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
          obtain rfl := Edge.ext hk
          exact hi
        exact key (Edge.mk' (SSet.yonedaEquiv (s₁ ≫ H))) e₁ rfl hIsIso_s₁
      have hMem_e : SSet.yonedaEquiv (e ≫ H) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
        edge_mem_rTopEt_of_compStruct hcomp hMem_s₀ (edge_mem_rTopEt_of_isIso e₁)
      rw [heH]
      have hR := (mem_rTopEt_iff (SSet.yonedaEquiv (e ≫ H))).1 hMem_e (𝟙 ⦋1⦌)
      rw [op_id, CategoryTheory.Functor.map_id] at hR
      exact hR
  let H' : T ⊗ coherentIso.{u + 2} ⟶ (rTopEt.{u} : SSet.{u + 2}) := Subcomplex.lift H hRange
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · exact (cancel_mono rTopEt.{u}.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι]; exact h₀)
  · exact (cancel_mono rTopEt.{u}.ι).1 (by rw [Category.assoc, Subcomplex.lift_ι]; exact h₁)

/-! #### Section 1b: Canonical anti-equivalence `lTopEt ≃ rTopEtᵒᵖ` (HTT Corollary 6.3.1.8 + Remark 6.3.5.3) -/

private theorem mem_LTop_two_of_faces (s : (largeCatInfinity.{u}) _⦋2⦌)
    (h2 : (largeCatInfinity.{u}).δ 2 s ∈ LTop.{u}.obj (op ⦋1⦌))
    (h0 : (largeCatInfinity.{u}).δ 0 s ∈ LTop.{u}.obj (op ⦋1⦌))
    (h1 : (largeCatInfinity.{u}).δ 1 s ∈ LTop.{u}.obj (op ⦋1⦌)) :
    s ∈ LTop.{u}.obj (op ⦋2⦌) := by
  have hVert0 : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s ∈ LTop.{u}.obj (op ⦋0⦌) := by
    have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s =
        (largeCatInfinity.{u}).map (SimplexCategory.δ (1 : Fin 2)).op ((largeCatInfinity.{u}).δ 2 s) :=
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ (largeCatInfinity.{u}).map f.op s)
        (show SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide)).trans
        (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]; rfl)
    rw [hEq]; exact LTop.{u}.map (SimplexCategory.δ (1 : Fin 2)).op h2
  have hVert1 : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op s ∈ LTop.{u}.obj (op ⦋0⦌) := by
    have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op s =
        (largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op ((largeCatInfinity.{u}).δ 2 s) :=
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ (largeCatInfinity.{u}).map f.op s)
        (show SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide)).trans
        (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]; rfl)
    rw [hEq]; exact LTop.{u}.map (SimplexCategory.δ (0 : Fin 2)).op h2
  have hVert2 : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op s ∈ LTop.{u}.obj (op ⦋0⦌) := by
    have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op s =
        (largeCatInfinity.{u}).map (SimplexCategory.δ (0 : Fin 2)).op ((largeCatInfinity.{u}).δ 0 s) :=
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ (largeCatInfinity.{u}).map f.op s)
        (show SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide)).trans
        (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]; rfl)
    rw [hEq]; exact LTop.{u}.map (SimplexCategory.δ (0 : Fin 2)).op h0
  refine isVertexEdgeDetermined_LTop s (fun i ↦ ?_) (fun α ↦ ?_)
  · fin_cases i
    · exact hVert0
    · exact hVert1
    · exact hVert2
  · have hCases : α = SimplexCategory.δ 2 ∨ α = SimplexCategory.δ 0 ∨ α = SimplexCategory.δ 1 ∨
        α = SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 ∨ α = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 ∨
        α = SimplexCategory.const ⦋1⦌ ⦋2⦌ 2 := by
      have hle := α.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
      generalize h0 : α.toOrderHom 0 = a at hle
      generalize h1 : α.toOrderHom 1 = b at hle
      fin_cases a <;> fin_cases b
      · right; right; right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · right; right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · exact absurd hle (by decide)
      · right; right; right; right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · exact absurd hle (by decide)
      · exact absurd hle (by decide)
      · right; right; right; right; right; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2
    · exact h0
    · exact h1
    · have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0).op s =
          (largeCatInfinity.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s) :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ (largeCatInfinity.{u}).map f.op s)
          (show SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply])
      rw [hEq]; exact LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hVert0
    · have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 1).op s =
          (largeCatInfinity.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op s) :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ (largeCatInfinity.{u}).map f.op s)
          (show SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply])
      rw [hEq]; exact LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hVert1
    · have hEq : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2).op s =
          (largeCatInfinity.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op s) :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ (largeCatInfinity.{u}).map f.op s)
          (show SimplexCategory.const ⦋1⦌ ⦋2⦌ 2 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply])
      rw [hEq]; exact LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hVert2

private theorem isIso_homMk_LTop_iff {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ IsIso (homMk (e.map LTop.{u}.ι)) := by
  constructor
  · intro h
    exact inferInstanceAs (IsIso ((mapHomotopyCategory LTop.{u}.ι).map (homMk e)))
  · intro h
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (e.map LTop.{u}.ι)).1 h
    have hInvMem : I.inv.edge ∈ LTop.{u}.obj (op ⦋1⦌) := by
      have hCat : categoricalEquivalences (catInfinityOneSimplexFunctor I.inv.edge) := by
        let F := catInfinityOneSimplexFunctor I.inv.edge
        have hEqEdge : I.inv.edge = SSet.yonedaEquiv (catInfinityEdgeOf F) := by
          change I.inv.edge = SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm
            (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex I.inv.edge))).val
          rw [Equiv.symm_apply_apply]; exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
        have hIsoInv : IsIso (homMk I.inv) := (isIso_homMk_iff_nonempty_invStruct I.inv).2
          ⟨⟨e.map LTop.{u}.ι, I.invHomId, I.homInvId⟩⟩
        have key {a b a' b' : (largeCatInfinity.{u}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
            (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
          obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
          obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
          obtain rfl := Edge.ext hk; exact hi
        have : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) I.inv.edge)).1.Quasicategory :=
          (catInfinity.vertexEquiv _).2
        have : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) I.inv.edge)).1.Quasicategory :=
          (catInfinity.vertexEquiv _).2
        exact (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 (key _ _ hEqEdge hIsoInv)
      have hSrc : IsInfinityTopos.{u, u + 1}
          (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) I.inv.edge)).1 := by
        rw [I.inv.src_eq]; exact (mem_LTop_vertex_iff w.1).1 w.2
      have hTgt : IsInfinityTopos.{u, u + 1}
          (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) I.inv.edge)).1 := by
        rw [I.inv.tgt_eq]; exact (mem_LTop_vertex_iff v.1).1 v.2
      have hEt := isEtaleLeftGeometricMorphism_of_categoricalEquivalences hSrc hTgt hCat
      have hInvF : IsInverseImageFunctor (catInfinityOneSimplexFunctor I.inv.edge) :=
        ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage hSrc hTgt _).1 hEt).1
      let eL : Edge (lTopVertex (LTopStrict.of hSrc)) (lTopVertex (LTopStrict.of hTgt)) :=
        lTopEdge hInvF
      have hLTopMem : IsLTopMorphism.{u} (catInfinityOneSimplexFunctor eL.edge.1) :=
        ((mem_LTop_edge_iff eL.edge.1).1 eL.edge.2).2.2
      have hA : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL.edge.1) =
          (LTopStrict.of hSrc).val :=
        (congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL.src_eq)).trans
          (vertexEquiv_lTopVertex (LTopStrict.of hSrc))
      have hB : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL.edge.1) =
          (LTopStrict.of hTgt).val :=
        (congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL.tgt_eq)).trans
          (vertexEquiv_lTopVertex (LTopStrict.of hTgt))
      have hEqF : catInfinityOneSimplexFunctor I.inv.edge =
          eqToHom (congrArg Subtype.val hA.symm) ≫ catInfinityOneSimplexFunctor eL.edge.1 ≫
            eqToHom (congrArg Subtype.val hB) :=
        (lTopEdgeFunctor_lTopEdge hInvF).symm.trans (catInfinity_edgeEquiv_cast hA hB _ _ rfl)
      have hLTopM : IsLTopMorphism.{u} (catInfinityOneSimplexFunctor I.inv.edge) := by
        rw [hEqF]
        have key {A A' B B' : SSet.{u + 1}} (ha : A' = A) (hb : B = B') (f : A ⟶ B)
            (hf : IsLTopMorphism.{u} f) : IsLTopMorphism.{u} (eqToHom ha ≫ f ≫ eqToHom hb) := by
          cases ha; cases hb; simpa using hf
        exact key _ _ _ hLTopMem
      exact (mem_LTop_edge_iff I.inv.edge).2 ⟨hSrc, hTgt, hLTopM⟩
    have hIdMem (z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : (Edge.id z.1).edge ∈ LTop.{u}.obj (op ⦋1⦌) :=
      LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op z.2
    let invE : Edge w v := Edge.mk ⟨I.inv.edge, hInvMem⟩ (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
    have hMemHI : I.homInvId.simplex ∈ LTop.{u}.obj (op ⦋2⦌) :=
      mem_LTop_two_of_faces _ (I.homInvId.d₂ ▸ e.edge.2) (I.homInvId.d₀ ▸ hInvMem) (I.homInvId.d₁ ▸ hIdMem v)
    have hMemIH : I.invHomId.simplex ∈ LTop.{u}.obj (op ⦋2⦌) :=
      mem_LTop_two_of_faces _ (I.invHomId.d₂ ▸ hInvMem) (I.invHomId.d₀ ▸ e.edge.2) (I.invHomId.d₁ ▸ hIdMem w)
    exact (isIso_homMk_iff_nonempty_invStruct e).2 ⟨⟨invE,
      ⟨⟨I.homInvId.simplex, hMemHI⟩, Subtype.ext I.homInvId.d₂, Subtype.ext I.homInvId.d₀, Subtype.ext I.homInvId.d₁⟩,
      ⟨⟨I.invHomId.simplex, hMemIH⟩, Subtype.ext I.invHomId.d₂, Subtype.ext I.invHomId.d₀, Subtype.ext I.invHomId.d₁⟩⟩⟩

private theorem homMk_eq_of_comp_lTopEt_LTop_ι {v w : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌}
    (e₁ e₂ : Edge v w)
    (h : homMk ((e₁.map lTopEt.{u}.ι).map LTop.{u}.ι) = homMk ((e₂.map lTopEt.{u}.ι).map LTop.{u}.ι)) :
    homMk e₁ = homMk e₂ := by
  let e₁L := (e₁.map lTopEt.{u}.ι).map LTop.{u}.ι
  let e₂L := (e₂.map lTopEt.{u}.ι).map LTop.{u}.ι
  have hComp : homMk e₁L ≫ homMk (Edge.id (LTop.{u}.ι.app (op ⦋0⦌) (lTopEt.{u}.ι.app (op ⦋0⦌) w))) =
      homMk e₂L := by
    rw [HomotopyCategory.homMk_id, Category.comp_id]; exact h
  obtain ⟨τ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
  have hIdLTop : (Edge.id w.1.1).edge ∈ LTop.{u}.obj (op ⦋1⦌) :=
    LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op w.1.2
  have hIdEt : (Edge.id w.1).edge ∈ lTopEt.{u}.obj (op ⦋1⦌) :=
    lTopEt.{u}.map (SimplexCategory.σ (0 : Fin 1)).op w.2
  have hMemLTop : τ.simplex ∈ LTop.{u}.obj (op ⦋2⦌) :=
    mem_LTop_two_of_faces τ.simplex
      (by rw [τ.d₂]; exact e₁.edge.1.2)
      (by rw [τ.d₀]; exact hIdLTop)
      (by rw [τ.d₁]; exact e₂.edge.1.2)
  let τL : (LTop.{u} : SSet.{u + 2}) _⦋2⦌ := ⟨τ.simplex, hMemLTop⟩
  have hMemEt : τL ∈ lTopEt.{u}.obj (op ⦋2⦌) := by
    have hδ₂ : (LTop.{u} : SSet.{u + 2}).δ 2 τL = e₁.edge.1 := Subtype.ext τ.d₂
    have hδ₀ : (LTop.{u} : SSet.{u + 2}).δ 0 τL = (Edge.id w.1).edge := Subtype.ext τ.d₀
    have hδ₁ : (LTop.{u} : SSet.{u + 2}).δ 1 τL = e₂.edge.1 := Subtype.ext τ.d₁
    have hV0 : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τL ∈ lTopEt.{u}.obj (op ⦋0⦌) := by
      have hEq : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τL =
          (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (1 : Fin 2)).op ((LTop.{u} : SSet.{u + 2}).δ 2 τL) :=
        (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ (LTop.{u} : SSet.{u + 2}).map f.op τL)
          (show SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]; rfl)
      rw [hEq, hδ₂]; exact lTopEt.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e₁.edge.2
    have hV1 : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τL ∈ lTopEt.{u}.obj (op ⦋0⦌) := by
      have hEq : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τL =
          (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (0 : Fin 2)).op ((LTop.{u} : SSet.{u + 2}).δ 2 τL) :=
        (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ (LTop.{u} : SSet.{u + 2}).map f.op τL)
          (show SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]; rfl)
      rw [hEq, hδ₂]; exact lTopEt.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e₁.edge.2
    have hV2 : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τL ∈ lTopEt.{u}.obj (op ⦋0⦌) := by
      have hEq : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τL =
          (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (0 : Fin 2)).op ((LTop.{u} : SSet.{u + 2}).δ 0 τL) :=
        (congrArg (fun f : ⦋0⦌ ⟶ ⦋2⦌ ↦ (LTop.{u} : SSet.{u + 2}).map f.op τL)
          (show SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]; rfl)
      rw [hEq, hδ₀]; exact lTopEt.{u}.map (SimplexCategory.δ (0 : Fin 2)).op hIdEt
    rw [mem_lTopEt_iff]
    intro α
    have hCases : α = SimplexCategory.δ 2 ∨ α = SimplexCategory.δ 0 ∨ α = SimplexCategory.δ 1 ∨
        α = SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 ∨ α = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 ∨
        α = SimplexCategory.const ⦋1⦌ ⦋2⦌ 2 := by
      have hle := α.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
      generalize h0 : α.toOrderHom 0 = a at hle
      generalize h1 : α.toOrderHom 1 = b at hle
      fin_cases a <;> fin_cases b
      · right; right; right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · right; right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · exact absurd hle (by decide)
      · right; right; right; right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · right; left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
      · exact absurd hle (by decide)
      · exact absurd hle (by decide)
      · right; right; right; right; right; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x; fin_cases x <;> assumption
    have hEtEdge (x : (LTop.{u} : SSet.{u + 2}) _⦋1⦌) (hx : x ∈ lTopEt.{u}.obj (op ⦋1⦌)) :
        IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage (Edge.mk' x)) := by
      have hL := (mem_lTopEt_iff x).1 hx (𝟙 ⦋1⦌)
      rw [op_id, CategoryTheory.Functor.map_id] at hL
      exact hL
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hEtEdge _ (hδ₂.symm ▸ e₁.edge.2)
    · exact hEtEdge _ (hδ₀.symm ▸ hIdEt)
    · exact hEtEdge _ (hδ₁.symm ▸ e₂.edge.2)
    · have hEq : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 0).op τL =
          (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τL) :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ (LTop.{u} : SSet.{u + 2}).map f.op τL)
          (show SimplexCategory.const ⦋1⦌ ⦋2⦌ 0 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply])
      exact hEtEdge _ (hEq ▸ lTopEt.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hV0)
    · have hEq : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 1).op τL =
          (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τL) :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ (LTop.{u} : SSet.{u + 2}).map f.op τL)
          (show SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply])
      exact hEtEdge _ (hEq ▸ lTopEt.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hV1)
    · have hEq : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2).op τL =
          (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.σ (0 : Fin 1)).op
            ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τL) :=
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ (LTop.{u} : SSet.{u + 2}).map f.op τL)
          (show SimplexCategory.const ⦋1⦌ ⦋2⦌ 2 = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 by decide)).trans
          (by simp only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply])
      exact hEtEdge _ (hEq ▸ lTopEt.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hV2)
  let cs : Edge.CompStruct e₁ (Edge.id w) e₂ :=
    ⟨⟨τL, hMemEt⟩, Subtype.ext (Subtype.ext τ.d₂),
      Subtype.ext (Subtype.ext τ.d₀), Subtype.ext (Subtype.ext τ.d₁)⟩
  have hRes := HomotopyCategory.homMk_comp_homMk cs
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at hRes

private theorem isEtaleRightGeometricMorphism_of_areEquivalentFunctors
    {A B C D : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {F : A ⟶ B} {G : C ⟶ D} (hEq : AreEquivalentFunctors F G)
    (hF : IsEtaleRightGeometricMorphism.{u, u + 1} F) :
    IsEtaleRightGeometricMorphism.{u, u + 1} G := by
  obtain ⟨a, b, ha, hb, hsq⟩ := hEq
  obtain ⟨φ, rfl, hφ⟩ := hF
  have hC : IsInfinityTopos.{u, u + 1} C :=
    (isInfinityTopos_iff_of_categoricalEquivalences ha).1 φ.sourceTopos
  have hD : IsInfinityTopos.{u, u + 1} D :=
    (isInfinityTopos_iff_of_categoricalEquivalences hb).1 φ.targetTopos
  obtain ⟨a', ha₁, ha₂⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have ha' : categoricalEquivalences a' :=
    (categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
  have hEtA' : IsEtaleRightGeometricMorphism.{u, u + 1} a' :=
    isEtaleRightGeometricMorphism_of_categoricalEquivalences hC φ.sourceTopos ha'
  have hEtB : IsEtaleRightGeometricMorphism.{u, u + 1} b :=
    isEtaleRightGeometricMorphism_of_categoricalEquivalences φ.targetTopos hD hb
  have hComp : IsEtaleRightGeometricMorphism.{u, u + 1} (a' ≫ φ.pushforward ≫ b) :=
    isEtaleRightGeometricMorphism_comp hEtA' (isEtaleRightGeometricMorphism_comp ⟨φ, rfl, hφ⟩ hEtB)
  have hHom : AreHomotopic (a' ≫ φ.pushforward ≫ b) G := by
    have h1 : AreHomotopic (a' ≫ φ.pushforward ≫ b) (a' ≫ a ≫ G) := hsq.comp_left a'
    have h2 : AreHomotopic ((a' ≫ a) ≫ G) G := by
      simpa only [Category.id_comp] using
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₂).comp_right G
    exact h1.trans (by simpa only [Category.assoc] using h2)
  exact (isEtaleRightGeometricMorphism_iff_of_areHomotopic hHom).1 hComp

private theorem isEtaleLeftGeometricMorphism_of_areEquivalentFunctors
    {A B C D : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {F : A ⟶ B} {G : C ⟶ D} (h : AreEquivalentFunctors F G)
    (hF : IsEtaleLeftGeometricMorphism.{u, u + 1} F) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} G := by
  obtain ⟨φ, hφ_inv, hφ⟩ := hF
  obtain ⟨a, b, ha, hb, hsq⟩ := h
  have hC : IsInfinityTopos.{u, u + 1} C :=
    (isInfinityTopos_iff_of_categoricalEquivalences ha).1 φ.targetTopos
  have hD : IsInfinityTopos.{u, u + 1} D :=
    (isInfinityTopos_iff_of_categoricalEquivalences hb).1 φ.sourceTopos
  obtain ⟨a', ha', -, ha₂⟩ := exists_homotopyInverse' ha
  have hEtA' : IsEtaleLeftGeometricMorphism.{u, u + 1} a' :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hC φ.targetTopos ha'
  have hEtB : IsEtaleLeftGeometricMorphism.{u, u + 1} b :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences φ.sourceTopos hD hb
  have hComp : IsEtaleLeftGeometricMorphism.{u, u + 1} (a' ≫ φ.inverseImage ≫ b) :=
    isEtaleLeftGeometricMorphism_comp hEtA' (isEtaleLeftGeometricMorphism_comp ⟨φ, rfl, hφ⟩ hEtB)
  have hHom : AreHomotopic (a' ≫ φ.inverseImage ≫ b) G := by
    have h1 : AreHomotopic (a' ≫ φ.inverseImage ≫ b) (a' ≫ a ≫ G) := by
      rw [hφ_inv]; exact hsq.comp_left a'
    have h2 : AreHomotopic ((a' ≫ a) ≫ G) G := by
      simpa only [Category.id_comp] using ha₂.comp_right G
    exact h1.trans (by simpa only [Category.assoc] using h2)
  exact (isEtaleLeftGeometricMorphism_iff_of_areHomotopic hHom).1 hComp

theorem range_lTopEtOpToRTop_le_rTopEt :
    Subcomplex.range (opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u}) ≤ rTopEt.{u} := by
  rintro ⟨d⟩ _ ⟨σ, rfl⟩
  induction d using SimplexCategory.rec with
  | _ m =>
    rw [mem_rTopEt_iff]
    intro α
    let eR : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
      stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ ≫ opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u}
    have heR_eq : (rTop.{u} : SSet.{u + 2}).map α.op
        ((opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u}).app (op ⦋m⦌) σ) =
        SSet.yonedaEquiv eR := by
      dsimp only [eR]
      rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    let eOp : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}).op :=
      stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
    let eL : (Δ[1] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}) :=
      opEdgeMap eOp ≫ opFunctorCompOpFunctorIso.hom.app lTopEt.{u}
    have heR_is : eR = opEdgeMap ((eL ≫ lTopEt.{u}.ι) ≫ lTopToRTopOp.{u}) ≫
        opFunctorCompOpFunctorIso.hom.app rTop.{u} := by
      have hinv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          opFunctorCompOpFunctorIso.inv.app Δ[1] := by
        ext ⟨⟨k⟩⟩ y; apply stdSimplex.ext; intro i
        change ((y : (Δ[1] : SSet.{u + 2}) _⦋k⦌) i.rev.rev).rev.rev = y i
        rw [Fin.rev_rev, Fin.rev_rev]
      dsimp only [eR, eL, eOp, opEdgeMap, lTopOpToRTop]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      have h1 : (stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map (stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map (opFunctor.map (stdSimplex.map α)) ≫
          opFunctor.map (opFunctor.map (SSet.yonedaEquiv.symm σ)) =
          (stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ≫
            opFunctorCompOpFunctorIso.inv.app (lTopEt.{u} : SSet.{u + 2}).op := by
        rw [← Category.assoc _ (opFunctor.map (stdSimplex.opIso ⦋1⦌).inv), hinv,
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact (opFunctorCompOpFunctorIso.inv.naturality
          (stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ)).symm
      have hi : opFunctorCompOpFunctorIso.inv.app (lTopEt.{u} : SSet.{u + 2}).op ≫
          opFunctor.map (opFunctorCompOpFunctorIso.hom.app lTopEt.{u}) =
          𝟙 ((lTopEt.{u} : SSet.{u + 2}).op) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      calc
        stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ ≫ opFunctor.map lTopEt.{u}.ι ≫
            opFunctor.map lTopToRTopOp.{u} ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
          = ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ≫
              (opFunctorCompOpFunctorIso.inv.app (lTopEt.{u} : SSet.{u + 2}).op ≫
                opFunctor.map (opFunctorCompOpFunctorIso.hom.app lTopEt.{u}))) ≫
              opFunctor.map lTopEt.{u}.ι ≫ opFunctor.map lTopToRTopOp.{u} ≫
              opFunctorCompOpFunctorIso.hom.app rTop.{u} := by
            rw [hi, Category.comp_id]; simp only [Category.assoc]
        _ = ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ≫
              opFunctorCompOpFunctorIso.inv.app (lTopEt.{u} : SSet.{u + 2}).op) ≫
              opFunctor.map (opFunctorCompOpFunctorIso.hom.app lTopEt.{u}) ≫
              opFunctor.map lTopEt.{u}.ι ≫ opFunctor.map lTopToRTopOp.{u} ≫
              opFunctorCompOpFunctorIso.hom.app rTop.{u} := by
            simp only [Category.assoc]
        _ = _ := by
            rw [← h1]; simp only [Category.assoc]
    obtain ⟨G', hAdj, hEqG⟩ := lTopToRTopOp_edge_isAdjoint (eL ≫ lTopEt.{u}.ι)
    have hF_et : IsEtaleLeftGeometricMorphism.{u, u + 1}
        (catInfinityOneSimplexFunctor (SSet.yonedaEquiv ((eL ≫ lTopEt.{u}.ι) ≫ LTop.{u}.ι))) := by
      have h1 : SSet.yonedaEquiv ((eL ≫ lTopEt.{u}.ι) ≫ LTop.{u}.ι) =
          (SSet.yonedaEquiv (eL ≫ lTopEt.{u}.ι)).1 := by
        rw [SSet.yonedaEquiv_comp]; rfl
      have h2 := (edge_mem_lTopEt_iff (Edge.mk' (SSet.yonedaEquiv (eL ≫ lTopEt.{u}.ι)))).1
        (by rw [SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eL).2)
      have key (s : (largeCatInfinity.{u}) _⦋1⦌) (hs : s = (SSet.yonedaEquiv (eL ≫ lTopEt.{u}.ι)).1) :
          IsEtaleLeftGeometricMorphism.{u, u + 1} (catInfinityOneSimplexFunctor s) := by
        subst hs; exact h2
      exact key _ h1
    obtain ⟨φ, hφ_inv, hφ_et⟩ := hF_et
    have := φ.sourceTopos.quasicategory_ambient
    have := φ.targetTopos.quasicategory_ambient
    have hHomG : AreHomotopic G' φ.pushforward :=
      (hAdj.of_areHomotopic_left (by rw [hφ_inv]; exact .refl _)).areHomotopic_rightAdjoint φ.adjunction
    have hEqG' : AreEquivalentFunctors φ.pushforward
        (edgeFunctor (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))) := by
      rw [heR_is]
      exact (AreEquivalentFunctors.of_areHomotopic hHomG.symm).trans hEqG
    have hG_et : IsEtaleRightGeometricMorphism.{u, u + 1}
        (edgeFunctor (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))) :=
      isEtaleRightGeometricMorphism_of_areEquivalentFunctors hEqG' ⟨φ, rfl, hφ_et⟩
    have hEqEdge : ((rTop.{u} : SSet.{u + 2}).map α.op
        ((opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u}).app (op ⦋m⦌) σ)).1 =
        SSet.yonedaEquiv (eR ≫ rTop.{u}.ι) := by
      rw [heR_eq, SSet.yonedaEquiv_comp]; rfl
    have key (s : (largeCatInfinity.{u}) _⦋1⦌) (hs : s = SSet.yonedaEquiv (eR ≫ rTop.{u}.ι)) :
        IsEtaleRightGeometricMorphism.{u, u + 1} (edgeFunctor s) := by
      subst hs; exact hG_et
    exact key _ hEqEdge

/-- Canonical functor `(lTopEt)ᵒᵖ ⟶ rTopEt` restricting `LTopᵒᵖ ≃ RTop` (HTT Corollary 6.3.1.8
+ Remark 6.3.5.3). -/
@[expose] def lTopEtOpToRTopEt : (lTopEt.{u} : SSet.{u + 2}).op ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u}) range_lTopEtOpToRTop_le_rTopEt

/-- `lTopEtOpToRTopEt` commutes strictly with the inclusions into `LTopᵒᵖ` and `RTop`. -/
theorem lTopEtOpToRTopEt_comp_ι :
    lTopEtOpToRTopEt.{u} ≫ rTopEt.{u}.ι = opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u} :=
  Subcomplex.lift_ι _ _

/-- Canonical functor `lTopEt ⟶ (rTopEt)ᵒᵖ` restricting `LTop ≃ RTopᵒᵖ`. -/
@[expose] def lTopEtToRTopEtOp : (lTopEt.{u} : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}).op :=
  opFunctorCompOpFunctorIso.inv.app lTopEt.{u} ≫ opFunctor.map lTopEtOpToRTopEt.{u}

/-- `lTopEtToRTopEtOp` commutes strictly with the inclusions into `LTop` and `RTopᵒᵖ`. -/
theorem lTopEtToRTopEtOp_comp_ι :
    lTopEtToRTopEtOp.{u} ≫ opFunctor.map rTopEt.{u}.ι = lTopEt.{u}.ι ≫ lTopToRTopOp.{u} := by
  dsimp only [lTopEtToRTopEtOp]
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, lTopEtOpToRTopEt_comp_ι,
    CategoryTheory.Functor.map_comp]
  dsimp only [lTopOpToRTop]
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
  have hnat : opFunctorCompOpFunctorIso.inv.app lTopEt.{u} ≫
      opFunctor.map (opFunctor.map lTopEt.{u}.ι) =
      lTopEt.{u}.ι ≫ opFunctorCompOpFunctorIso.inv.app LTop.{u} :=
    (opFunctorCompOpFunctorIso.inv.naturality lTopEt.{u}.ι).symm
  rw [hnat, Category.assoc, Category.assoc]
  have hnat2 : opFunctorCompOpFunctorIso.inv.app LTop.{u} ≫
      opFunctor.map (opFunctor.map lTopToRTopOp.{u}) =
      lTopToRTopOp.{u} ≫ opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op :=
    (opFunctorCompOpFunctorIso.inv.naturality lTopToRTopOp.{u}).symm
  rw [← Category.assoc (opFunctorCompOpFunctorIso.inv.app LTop.{u}), hnat2, Category.assoc]
  have hi : opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op ≫
      opFunctor.map (opFunctorCompOpFunctorIso.hom.app rTop.{u}) =
      𝟙 ((rTop.{u} : SSet.{u + 2}).op) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [hi, Category.comp_id]

theorem range_rTopEtOpToLTop_le_lTopEt :
    Subcomplex.range (opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u}) ≤ lTopEt.{u} := by
  rintro ⟨d⟩ _ ⟨σ, rfl⟩
  induction d using SimplexCategory.rec with
  | _ m =>
    rw [mem_lTopEt_iff]
    intro α
    let eL : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
      stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ ≫ opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u}
    have heL_eq : (LTop.{u} : SSet.{u + 2}).map α.op
        ((opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u}).app (op ⦋m⦌) σ) =
        SSet.yonedaEquiv eL := by
      dsimp only [eL]
      rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    let eOp : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}).op :=
      stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
    let eR : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
      opEdgeMap eOp ≫ opFunctorCompOpFunctorIso.hom.app rTopEt.{u}
    have heOp : eOp = opEdgeMap eR := by
      have hinv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          opFunctorCompOpFunctorIso.inv.app Δ[1] := by
        ext ⟨⟨k⟩⟩ y; apply stdSimplex.ext; intro i
        change ((y : (Δ[1] : SSet.{u + 2}) _⦋k⦌) i.rev.rev).rev.rev = y i
        rw [Fin.rev_rev, Fin.rev_rev]
      dsimp only [eR, opEdgeMap]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← Category.assoc (stdSimplex.opIso ⦋1⦌).inv, hinv]
      have hnat : opFunctorCompOpFunctorIso.inv.app Δ[1] ≫
          opFunctor.map (opFunctor.map eOp) =
          eOp ≫ opFunctorCompOpFunctorIso.inv.app (rTopEt.{u} : SSet.{u + 2}).op :=
        (opFunctorCompOpFunctorIso.inv.naturality eOp).symm
      rw [← Category.assoc (opFunctorCompOpFunctorIso.inv.app Δ[1]), hnat, Category.assoc]
      have hi : opFunctorCompOpFunctorIso.inv.app (rTopEt.{u} : SSet.{u + 2}).op ≫
          opFunctor.map (opFunctorCompOpFunctorIso.hom.app rTopEt.{u}) =
          𝟙 ((rTopEt.{u} : SSet.{u + 2}).op) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hi, Category.comp_id]
    have hEtR : IsEtaleRightGeometricMorphism.{u, u + 1}
        (edgeFunctor (SSet.yonedaEquiv (eR ≫ rTopEt.{u}.ι)).1) := by
      have hMem : SSet.yonedaEquiv (eR ≫ rTopEt.{u}.ι) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
        rw [SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eR).2
      have hR := (mem_rTopEt_iff (SSet.yonedaEquiv (eR ≫ rTopEt.{u}.ι))).1 hMem (𝟙 ⦋1⦌)
      rw [op_id, CategoryTheory.Functor.map_id] at hR
      exact hR
    obtain ⟨φ, hφ_push, hφ_et⟩ := hEtR
    have heR_eq : eR ≫ rTopEt.{u}.ι = φ.rTopEdge := by
      apply (cancel_mono rTop.{u}.ι).1
      rw [GeometricMorphism.rTopEdge_comp_ι]
      have hEdge : (eR ≫ rTopEt.{u}.ι) ≫ rTop.{u}.ι =
          ((catInfinity.edgeEquiv _ _).symm (edgeFunctor (SSet.yonedaEquiv (eR ≫ rTopEt.{u}.ι)).1)).val := by
        change (eR ≫ rTopEt.{u}.ι) ≫ rTop.{u}.ι =
          ((catInfinity.edgeEquiv _ _).symm
            (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv (eR ≫ rTopEt.{u}.ι)).1))).val
        rw [Equiv.symm_apply_apply]
        change (eR ≫ rTopEt.{u}.ι) ≫ rTop.{u}.ι =
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((eR ≫ rTopEt.{u}.ι) ≫ rTop.{u}.ι))
        exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
      rw [hEdge]
      have key : ∀ {A B : SmallQuasicategory.{u + 1}} (f g : A.1 ⟶ B.1), f = g →
          ((catInfinity.edgeEquiv A B).symm f).val = ((catInfinity.edgeEquiv A B).symm g).val := by
        rintro A B f _ rfl; rfl
      exact key _ _ hφ_push.symm
    have hHomL : AreHomotopic eL φ.lTopEdge := by
      have h1 : eL = opEdgeMap φ.rTopEdge ≫ rTopOpToLTop.{u} := by
        dsimp only [eL]
        change eOp ≫ opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u} = _
        rw [heOp, ← Category.assoc]
        congr 1
        dsimp only [opEdgeMap]
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
        exact congrArg (fun f ↦ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map f) heR_eq
      rw [h1]
      exact rTopOpToLTop_geometricMorphism_edge φ
    have hHomCat : AreHomotopic (eL ≫ LTop.{u}.ι) (catInfinityEdgeOf φ.inverseImage) := by
      have h := hHomL.comp_right LTop.{u}.ι
      rwa [GeometricMorphism.lTopEdge_comp_ι] at h
    have heL_cat : eL ≫ LTop.{u}.ι =
        catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv (eL ≫ LTop.{u}.ι))) := by
      change eL ≫ LTop.{u}.ι = ((catInfinity.edgeEquiv _ _).symm
        (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv (eL ≫ LTop.{u}.ι))))).val
      rw [Equiv.symm_apply_apply]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    have hEqInv : AreEquivalentFunctors φ.inverseImage
        (catInfinityOneSimplexFunctor (SSet.yonedaEquiv (eL ≫ LTop.{u}.ι))) := by
      have hHomCat' : AreHomotopic
          (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv (eL ≫ LTop.{u}.ι))))
          (catInfinityEdgeOf φ.inverseImage) := by
        have key : ∀ {a b : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hab : a = b),
            AreHomotopic a (catInfinityEdgeOf φ.inverseImage) →
            AreHomotopic b (catInfinityEdgeOf φ.inverseImage) := by
          rintro a _ rfl h; exact h
        exact key heL_cat hHomCat
      exact (AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic hHomCat').symm
    have hEtInv : IsEtaleLeftGeometricMorphism.{u, u + 1}
        (catInfinityOneSimplexFunctor (SSet.yonedaEquiv (eL ≫ LTop.{u}.ι))) := by
      have := φ.sourceTopos.quasicategory_ambient
      have := φ.targetTopos.quasicategory_ambient
      exact isEtaleLeftGeometricMorphism_of_areEquivalentFunctors hEqInv ⟨φ, rfl, hφ_et⟩
    have hKey (s : (largeCatInfinity.{u}) _⦋1⦌) (hs : s = SSet.yonedaEquiv (eL ≫ LTop.{u}.ι)) :
        IsEtaleLeftGeometricMorphism.{u, u + 1} (catInfinityOneSimplexFunctor s) := by
      subst hs; exact hEtInv
    exact hKey _ (by rw [heL_eq, SSet.yonedaEquiv_comp]; rfl)

/-- Canonical functor `(rTopEt)ᵒᵖ ⟶ lTopEt` restricting `RTopᵒᵖ ≃ LTop`. -/
@[expose] def rTopEtOpToLTopEt : (rTopEt.{u} : SSet.{u + 2}).op ⟶ (lTopEt.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u}) range_rTopEtOpToLTop_le_lTopEt

/-- `rTopEtOpToLTopEt` commutes strictly with the inclusions into `RTopᵒᵖ` and `LTop`. -/
theorem rTopEtOpToLTopEt_comp_ι :
    rTopEtOpToLTopEt.{u} ≫ lTopEt.{u}.ι = opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u} :=
  Subcomplex.lift_ι _ _

/-- Canonical functor `rTopEt ⟶ (lTopEt)ᵒᵖ` restricting `RTop ≃ LTopᵒᵖ`. -/
@[expose] def rTopEtToLTopEtOp : (rTopEt.{u} : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}).op :=
  opFunctorCompOpFunctorIso.inv.app rTopEt.{u} ≫ opFunctor.map rTopEtOpToLTopEt.{u}

/-- `lTopEtToRTopEtOp ≫ rTopEtOpToLTopEt` is homotopic to the identity on `lTopEt`. -/
theorem areHomotopic_lTopEtToRTopEtOp_comp :
    AreHomotopic (lTopEtToRTopEtOp.{u} ≫ rTopEtOpToLTopEt.{u}) (𝟙 (lTopEt.{u} : SSet.{u + 2})) := by
  apply areHomotopic_of_comp_lTopEt_ι
  rw [Category.assoc, rTopEtOpToLTopEt_comp_ι, ← Category.assoc, lTopEtToRTopEtOp_comp_ι,
    Category.assoc, Category.id_comp]
  simpa only [Category.comp_id] using areHomotopic_lTopToRTopOp_comp.{u}.comp_left lTopEt.{u}.ι

/-- `rTopEtOpToLTopEt ≫ lTopEtToRTopEtOp` is homotopic to the identity on `(rTopEt)ᵒᵖ`. -/
theorem areHomotopic_rTopEtOpToLTopEt_comp :
    AreHomotopic (rTopEtOpToLTopEt.{u} ≫ lTopEtToRTopEtOp.{u})
      (𝟙 (rTopEt.{u} : SSet.{u + 2}).op) := by
  let : (rTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hOp : AreHomotopic (rTopEtToLTopEtOp.{u} ≫ lTopEtOpToRTopEt.{u})
      (𝟙 (rTopEt.{u} : SSet.{u + 2})) := by
    apply areHomotopic_of_comp_rTopEt_ι
    rw [Category.assoc, lTopEtOpToRTopEt_comp_ι, Category.id_comp]
    dsimp only [rTopEtToLTopEtOp, lTopOpToRTop]
    rw [Category.assoc, ← Category.assoc (opFunctor.map rTopEtOpToLTopEt.{u}),
      ← CategoryTheory.Functor.map_comp, rTopEtOpToLTopEt_comp_ι,
      CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hnat : opFunctorCompOpFunctorIso.inv.app rTopEt.{u} ≫
        opFunctor.map (opFunctor.map rTopEt.{u}.ι) =
        rTopEt.{u}.ι ≫ opFunctorCompOpFunctorIso.inv.app rTop.{u} :=
      (opFunctorCompOpFunctorIso.inv.naturality rTopEt.{u}.ι).symm
    rw [← Category.assoc, ← Category.assoc (opFunctorCompOpFunctorIso.inv.app rTopEt.{u}),
      hnat, Category.assoc, Category.assoc]
    have h1 := (areHomotopic_op_map areHomotopic_rTopOpToLTop_comp.{u}).comp_left
      (opFunctorCompOpFunctorIso.inv.app rTop.{u})
    have h2 := h1.comp_right (opFunctorCompOpFunctorIso.hom.app rTop.{u})
    have h2' : AreHomotopic
        (opFunctorCompOpFunctorIso.inv.app rTop.{u} ≫
          opFunctor.map rTopOpToLTop.{u} ≫
          opFunctor.map lTopToRTopOp.{u} ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u})
        (𝟙 (rTop.{u} : SSet.{u + 2})) := by
      have hr : (opFunctorCompOpFunctorIso.inv.app rTop.{u} ≫
          opFunctor.map (𝟙 (rTop.{u} : SSet.{u + 2}).op)) ≫
          opFunctorCompOpFunctorIso.hom.app rTop.{u} = 𝟙 (rTop.{u} : SSet.{u + 2}) := by
        rw [CategoryTheory.Functor.map_id]
        change (opFunctorCompOpFunctorIso.inv.app rTop.{u} ≫ 𝟙 _) ≫ _ = 𝟙 (rTop.{u} : SSet.{u + 2})
        rw [Category.comp_id]
        exact (opFunctorCompOpFunctorIso.app rTop.{u}).inv_hom_id
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc, hr] using h2
    have h3 := h2'.comp_left rTopEt.{u}.ι
    simp only [Category.comp_id, ← Category.assoc] at h3
    exact h3
  have hEq : opFunctor.map (rTopEtToLTopEtOp.{u} ≫ lTopEtOpToRTopEt.{u}) =
      rTopEtOpToLTopEt.{u} ≫ lTopEtToRTopEtOp.{u} := by
    dsimp only [rTopEtToLTopEtOp, lTopEtToRTopEtOp]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hnat : rTopEtOpToLTopEt.{u} ≫ opFunctorCompOpFunctorIso.inv.app lTopEt.{u} =
        opFunctorCompOpFunctorIso.inv.app (rTopEt.{u} : SSet.{u + 2}).op ≫
          opFunctor.map (opFunctor.map rTopEtOpToLTopEt.{u}) :=
      (opFunctorCompOpFunctorIso.inv.naturality rTopEtOpToLTopEt.{u}).symm
    have hinv : opFunctor.map (opFunctorCompOpFunctorIso.inv.app (rTopEt.{u} : SSet.{u + 2})) =
        opFunctorCompOpFunctorIso.inv.app (rTopEt.{u} : SSet.{u + 2}).op := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hinv, ← hnat]
  have hOp' := areHomotopic_op_map hOp
  rw [hEq, CategoryTheory.Functor.map_id] at hOp'
  exact hOp'

/-- **`lTopEt ≃ (rTopEt)ᵒᵖ` is a categorical equivalence** (HTT Corollary 6.3.1.8 + Remark 6.3.5.3). -/
theorem categoricalEquivalences_lTopEtToRTopEtOp :
    categoricalEquivalences lTopEtToRTopEtOp.{u} := by
  let : (rTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨rTopEtOpToLTopEt.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_lTopEtToRTopEtOp_comp,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopEtOpToLTopEt_comp⟩

/-- **`(rTopEt)ᵒᵖ ≃ lTopEt` is a categorical equivalence**. -/
theorem categoricalEquivalences_rTopEtOpToLTopEt :
    categoricalEquivalences rTopEtOpToLTopEt.{u} := by
  let : (rTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨lTopEtToRTopEtOp.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopEtOpToLTopEt_comp,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_lTopEtToRTopEtOp_comp⟩

end LTopEt

/-! ### Section 2: Corollary 6.3.5.9 full-subcategory identification `(lTopEt)_{X/} ≅ FullSub(LTop_{X/}, étale)` -/

section FullSubcategoryIdentification

variable {X : SSet.{u + 1}}

/-- The canonical vertex of `lTopEt.{u}` representing an ∞-topos `X`. -/
@[expose] def etaleVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨lTopVertex (LTopStrict.of hX), mem_lTopEt_vertex _⟩

/-- The edge of `LTop` underlying a vertex of `LTop_{X/}`. -/
@[expose] def underVertexEdge (hX : IsInfinityTopos.{u, u + 1} X)
    (v : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))) _⦋0⦌) :
    (LTop.{u} : SSet.{u + 2}) _⦋1⦌ :=
  SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv _ v).val)

/-- Object property on `LTop_{X/}` selecting the étale geometric morphisms `f^* : X ⟶ Y`. -/
@[expose] def IsEtaleUnderVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    ObjectProperty (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).HomotopyCategory :=
  fun y ↦ underVertexEdge hX (HomotopyCategory.objEquiv y) ∈ lTopEt.{u}.obj (op ⦋1⦌)

/-- The canonical inclusion `(lTopEt)_{X/} ⟶ LTop_{X/}` induced by `lTopEt ↪ LTop`. -/
@[expose] def etaleUndercategoryInclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) ⟶
      simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :=
  simplicialUndercategoryPostcomp
    (SSet.const (etaleVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))
    lTopEt.{u}.ι ≫
    eqToHom (congrArg simplicialUndercategory
      (SSet.const_comp (etaleVertex hX) lTopEt.{u}.ι))

/-- The inclusion `(lTopEt)_{X/} ⟶ LTop_{X/}` is a monomorphism. -/
instance mono_etaleUndercategoryInclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    Mono (etaleUndercategoryInclusion hX) := by
  unfold etaleUndercategoryInclusion
  let pEt : (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}) := SSet.const (etaleVertex hX)
  have hm : Mono (simplicialUndercategoryPostcomp pEt lTopEt.{u}.ι) := ⟨fun {T} a b hab ↦ by
    apply (simplicialUndercategoryHomEquiv pEt T).injective
    apply Subtype.ext
    apply (cancel_mono lTopEt.{u}.ι).1
    rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp, hab]⟩
  exact mono_comp _ _

private def zeroToSuccMap (n : ℕ) (k : Fin (n + 1)) : ⦋1⦌ ⟶ ⦋0 + n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i : Fin 2 ↦
    if i = 0 then ⟨0, by simp⟩ else ⟨k.val + 1, by have := k.isLt; simp; omega⟩, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- **HTT Remark 6.3.5.10 (Corollary 6.3.5.9 full-subcategory identification).**
The canonical functor `(lTopEt)_{X/} ⟶ LTop_{X/}` induced by `lTopEt ↪ LTop` has image equal to
the full subcategory of `LTop_{X/}` spanned by étale geometric morphisms `f^* : X ⟶ Y`. -/
theorem range_etaleUndercategoryInclusion (hX : IsInfinityTopos.{u, u + 1} X) :
    Subcomplex.range (etaleUndercategoryInclusion hX) =
    fullSubcategory (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))) (IsEtaleUnderVertex hX) := by
  let vX := lTopVertex (LTopStrict.of hX)
  let vXEt := etaleVertex hX
  let pEt : (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}) := SSet.const vXEt
  let pL : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := SSet.const vX
  have hp : pEt ≫ lTopEt.{u}.ι = pL := SSet.const_comp vXEt lTopEt.{u}.ι
  have hjoin_post {n : ℕ} (τ : (Δ[n] : SSet.{u + 2}) ⟶ simplicialUndercategory pEt) :
      (simplicialUndercategoryHomEquiv pL Δ[n] (τ ≫ etaleUndercategoryInclusion hX)).val =
        (simplicialUndercategoryHomEquiv pEt Δ[n] τ).val ≫ lTopEt.{u}.ι := by
    dsimp only [etaleUndercategoryInclusion]
    have h1 : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) (hq : pEt ≫ lTopEt.{u}.ι = q),
        (simplicialUndercategoryHomEquiv q Δ[n]
          (τ ≫ simplicialUndercategoryPostcomp pEt lTopEt.{u}.ι ≫
            eqToHom (congrArg simplicialUndercategory hq))).val =
        (simplicialUndercategoryHomEquiv pEt Δ[n] τ).val ≫ lTopEt.{u}.ι := by
      rintro q rfl
      rw [eqToHom_refl, Category.comp_id]
      exact simplicialUndercategoryHomEquiv_postcomp pEt lTopEt.{u}.ι τ
    exact h1 pL hp
  ext ⟨⟨n⟩⟩ σ
  constructor
  · rintro ⟨τ, rfl⟩ v
    change underVertexEdge hX ((simplicialUndercategory pL).map v.op
      ((etaleUndercategoryInclusion hX).app (op ⦋n⦌) τ)) ∈ lTopEt.{u}.obj (op ⦋1⦌)
    let τm : (Δ[n] : SSet.{u + 2}) ⟶ simplicialUndercategory pEt := SSet.yonedaEquiv.symm τ
    have hσv : SSet.yonedaEquiv.symm
        ((simplicialUndercategory pL).map v.op ((etaleUndercategoryInclusion hX).app (op ⦋n⦌) τ)) =
        stdSimplex.map v ≫ τm ≫ etaleUndercategoryInclusion hX := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
    have hEdge : underVertexEdge hX
        ((simplicialUndercategory pL).map v.op ((etaleUndercategoryInclusion hX).app (op ⦋n⦌) τ)) =
        lTopEt.{u}.ι.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryHomEquiv pEt Δ[0] (stdSimplex.map v ≫ τm)).val)) := by
      rw [underVertexEdge, simplicialUndercategoryVertexEquiv_apply_val, hσv,
        ← Category.assoc, hjoin_post, ← Category.assoc, SSet.yonedaEquiv_comp]
    rw [hEdge]
    exact Subtype.property _
  · intro hσ
    let f : (Δ[n] : SSet.{u + 2}) ⟶ simplicialUndercategory pL := SSet.yonedaEquiv.symm σ
    let g := (simplicialUndercategoryHomEquiv pL Δ[n] f).val
    let s : (LTop.{u} : SSet.{u + 2}) _⦋0 + n + 1⦌ :=
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 n).inv ≫ g)
    have hsMem : s ∈ lTopEt.{u}.obj (op ⦋0 + n + 1⦌) := by
      rw [mem_lTopEt_iff]
      intro α
      have h0Edge (k : Fin (n + 1)) :
          (LTop.{u} : SSet.{u + 2}).map (zeroToSuccMap n k).op s ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
        let β : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ k
        have hβ := hσ β
        change underVertexEdge hX ((simplicialUndercategory pL).map β.op σ) ∈
          lTopEt.{u}.obj (op ⦋1⦌) at hβ
        have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) β
        have hId : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) :=
          stdSimplex.{u + 2}.map_id ⦋0⦌
        rw [hId] at hNat
        have hMap : zeroToSuccMap n k = AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β := by
          have hL_std : stdSimplex.{u + 2}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫
              AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β) =
              stdSimplex.{u + 2}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) := by
            rw [CategoryTheory.Functor.map_comp, ← simplicialJoinStdIso_inl (p := 0) (q := 0),
              Category.assoc, ← hNat, ← Category.assoc]
            have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.map β) =
                simplicialJoinInl Δ[0] Δ[n] := by
              rw [simplicialJoinInl_naturality, Category.id_comp]
            rw [hInl, simplicialJoinStdIso_inl]
          have hR_std : stdSimplex.{u + 2}.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫
              AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β) =
              stdSimplex.{u + 2}.map (β ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) := by
            rw [CategoryTheory.Functor.map_comp, ← simplicialJoinStdIso_inr (p := 0) (q := 0),
              Category.assoc, ← hNat, ← Category.assoc, simplicialJoinInr_naturality,
              Category.assoc, simplicialJoinStdIso_inr, CategoryTheory.Functor.map_comp]
          have hL : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫
              AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β =
              AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌ :=
            stdSimplex.fullyFaithful.map_injective hL_std
          have hR : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫
              AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β =
              β ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌ :=
            stdSimplex.fullyFaithful.map_injective hR_std
          ext i
          fin_cases i
          · have h0 := congrArg (fun φ : ⦋0⦌ ⟶ ⦋0 + n + 1⦌ ↦ (φ.toOrderHom 0).val) hL
            have he0 : (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (0 : Fin 2) := by
              apply Fin.ext; exact congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋0⦌ ⦋0⦌ 0)
            have he0' : ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌).toOrderHom 0).val = 0 :=
              congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋0⦌ ⦋n⦌ 0)
            change 0 = ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 0).val
            rw [← he0]
            exact he0'.symm.trans h0.symm
          · have h1 := congrArg (fun φ : ⦋0⦌ ⟶ ⦋0 + n + 1⦌ ↦ (φ.toOrderHom 0).val) hR
            have he1 : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (1 : Fin 2) := by
              apply Fin.ext; exact congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋0⦌ ⦋0⦌ 0)
            have he1' : ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌).toOrderHom k).val = k.val + 1 := by
              have := congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋0⦌ ⦋n⦌ k)
              simpa [Fin.natAdd, Nat.add_comm] using this
            change k.val + 1 = ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 1).val
            rw [← he1]
            exact he1'.symm.trans h1.symm
        have hEq : (LTop.{u} : SSet.{u + 2}).map (zeroToSuccMap n k).op s =
            underVertexEdge hX ((simplicialUndercategory pL).map β.op σ) := by
          rw [hMap, underVertexEdge, simplicialUndercategoryVertexEquiv_apply_val]
          have hσβ : SSet.yonedaEquiv.symm ((simplicialUndercategory pL).map β.op σ) =
              stdSimplex.map β ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          rw [hσβ, simplicialUndercategoryHomEquiv_naturality]
          dsimp only [s, g]
          rw [SSet.yonedaEquiv_naturality]
          congr 1
          have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β) ≫
              (simplicialJoinStdIso 0 n).inv =
              (simplicialJoinStdIso 0 0).inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.map β) := by
            rw [Iso.comp_inv_eq, Category.assoc]
            exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
          rw [← Category.assoc, hNat', Category.assoc]
        rwa [hEq]
      by_cases hi : α.toOrderHom 0 = α.toOrderHom 1
      · have hfac : α = SimplexCategory.σ (0 : Fin 1) ≫
            SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (α.toOrderHom 0) := by
          ext j; fin_cases j
          · rfl
          · exact congrArg Fin.val hi.symm
        have hIso : IsIso (homMk (Edge.mk' ((LTop.{u} : SSet.{u + 2}).map α.op s))) := by
          have hIdEdge : (LTop.{u} : SSet.{u + 2}).map α.op s =
              (Edge.id ((LTop.{u} : SSet.{u + 2}).map
                (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (α.toOrderHom 0)).op s)).edge := by
            rw [hfac, op_comp, Functor.map_comp_apply]; rfl
          have hIsoId : IsIso (homMk (Edge.id ((LTop.{u} : SSet.{u + 2}).map
              (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (α.toOrderHom 0)).op s))) := by
            rw [HomotopyCategory.homMk_id]; infer_instance
          have key {a b a' b' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
              (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
            obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
            obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
            obtain rfl := Edge.ext hk
            exact hi
          exact key _ _ hIdEdge.symm hIsoId
        exact (edge_mem_lTopEt_iff _).1 (edge_mem_lTopEt_of_isIso _)
      · by_cases h0 : (α.toOrderHom 0).val = 0
        · have hne : (α.toOrderHom 1).val ≠ 0 := fun h ↦ hi (Fin.ext (h0.trans h.symm))
          let k : Fin (n + 1) := ⟨(α.toOrderHom 1).val - 1, by
            have hlt := (α.toOrderHom 1).isLt; dsimp at hlt; omega⟩
          have hαEq : α = zeroToSuccMap n k := by
            ext j; fin_cases j
            · exact h0
            · dsimp [zeroToSuccMap, k]; omega
          rw [hαEq]
          exact (edge_mem_lTopEt_iff (Edge.mk' _)).1 (h0Edge k)
        · have hle : (α.toOrderHom 0).val ≤ (α.toOrderHom 1).val :=
            α.toOrderHom.monotone (by decide)
          have h1ne : (α.toOrderHom 1).val ≠ 0 := by omega
          let k₀ : Fin (n + 1) := ⟨(α.toOrderHom 0).val - 1, by
            have hlt := (α.toOrderHom 0).isLt; dsimp at hlt; omega⟩
          let k₁ : Fin (n + 1) := ⟨(α.toOrderHom 1).val - 1, by
            have hlt := (α.toOrderHom 1).isLt; dsimp at hlt; omega⟩
          let γ : ⦋2⦌ ⟶ ⦋0 + n + 1⦌ := SimplexCategory.Hom.mk
            ⟨fun j : Fin 3 ↦ if j = 0 then ⟨0, by simp⟩
                else if j = 1 then α.toOrderHom 0 else α.toOrderHom 1, by
              intro a b hab
              fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
              · exact le_rfl
              · exact Fin.zero_le _
              · exact Fin.zero_le _
              · exact absurd hab (by decide)
              · exact le_rfl
              · exact α.toOrderHom.monotone (by decide)
              · exact absurd hab (by decide)
              · exact absurd hab (by decide)
              · exact le_rfl⟩
          let tri : (LTop.{u} : SSet.{u + 2}) _⦋2⦌ := (LTop.{u} : SSet.{u + 2}).map γ.op s
          have hδ₂ : (LTop.{u} : SSet.{u + 2}).δ 2 tri =
              (LTop.{u} : SSet.{u + 2}).map (zeroToSuccMap n k₀).op s := by
            change (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (2 : Fin 3)).op
              ((LTop.{u} : SSet.{u + 2}).map γ.op s) = _
            rw [← Functor.map_comp_apply, ← op_comp]
            refine congrArg (fun β : ⦋1⦌ ⟶ ⦋0 + n + 1⦌ ↦
              (LTop.{u} : SSet.{u + 2}).map β.op s) ?_
            ext j; fin_cases j
            · rfl
            · change (γ.toOrderHom (Fin.succAbove 2 1)).val = (zeroToSuccMap n k₀).toOrderHom 1
              have hs1 : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by decide
              rw [hs1]; dsimp [γ, zeroToSuccMap, k₀]; omega
          have hδ₁ : (LTop.{u} : SSet.{u + 2}).δ 1 tri =
              (LTop.{u} : SSet.{u + 2}).map (zeroToSuccMap n k₁).op s := by
            change (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (1 : Fin 3)).op
              ((LTop.{u} : SSet.{u + 2}).map γ.op s) = _
            rw [← Functor.map_comp_apply, ← op_comp]
            refine congrArg (fun β : ⦋1⦌ ⟶ ⦋0 + n + 1⦌ ↦
              (LTop.{u} : SSet.{u + 2}).map β.op s) ?_
            ext j; fin_cases j
            · rfl
            · change (γ.toOrderHom (Fin.succAbove 1 1)).val = (zeroToSuccMap n k₁).toOrderHom 1
              have hs1 : Fin.succAbove (1 : Fin 3) (1 : Fin 2) = (2 : Fin 3) := by decide
              rw [hs1]; dsimp [γ, zeroToSuccMap, k₁]; omega
          have hδ₀ : (LTop.{u} : SSet.{u + 2}).δ 0 tri =
              (LTop.{u} : SSet.{u + 2}).map α.op s := by
            change (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (0 : Fin 3)).op
              ((LTop.{u} : SSet.{u + 2}).map γ.op s) = _
            rw [← Functor.map_comp_apply, ← op_comp]
            refine congrArg (fun β : ⦋1⦌ ⟶ ⦋0 + n + 1⦌ ↦
              (LTop.{u} : SSet.{u + 2}).map β.op s) ?_
            ext j; fin_cases j <;> rfl
          let e₂ := Edge.mk' ((LTop.{u} : SSet.{u + 2}).δ 2 tri)
          let e₀ := Edge.mk' ((LTop.{u} : SSet.{u + 2}).δ 0 tri)
          let e₁ := Edge.mk' ((LTop.{u} : SSet.{u + 2}).δ 1 tri)
          have he₂ : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e₂) :=
            (isEtaleLeftGeometricMorphism_lTopEdgeInverseImage_congr
              (Edge.mk' ((LTop.{u} : SSet.{u + 2}).map (zeroToSuccMap n k₀).op s)) e₂ hδ₂.symm).1
              ((edge_mem_lTopEt_iff (Edge.mk' _)).1 (h0Edge k₀))
          have he₁ : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e₁) :=
            (isEtaleLeftGeometricMorphism_lTopEdgeInverseImage_congr
              (Edge.mk' ((LTop.{u} : SSet.{u + 2}).map (zeroToSuccMap n k₁).op s)) e₁ hδ₁.symm).1
              ((edge_mem_lTopEt_iff (Edge.mk' _)).1 (h0Edge k₁))
          let A := lTopStrictOfVertex ((LTop.{u} : SSet.{u + 2}).δ 1 e₂.edge)
          let B := lTopStrictOfVertex ((LTop.{u} : SSet.{u + 2}).δ 0 e₂.edge)
          let C := lTopStrictOfVertex ((LTop.{u} : SSet.{u + 2}).δ 0 e₀.edge)
          have hA : lTopVertex A = (LTop.{u} : SSet.{u + 2}).δ 1 e₂.edge :=
            lTopVertex_lTopStrictOfVertex _
          have hB : lTopVertex B = (LTop.{u} : SSet.{u + 2}).δ 0 e₂.edge :=
            lTopVertex_lTopStrictOfVertex _
          have hC : lTopVertex C = (LTop.{u} : SSet.{u + 2}).δ 0 e₀.edge :=
            lTopVertex_lTopStrictOfVertex _
          have hB' : (LTop.{u} : SSet.{u + 2}).δ 1 e₀.edge = lTopVertex B := by
            rw [hB]
            exact (SSet.δ_comp_δ_apply (S := (LTop.{u} : SSet.{u + 2}))
              (i := (0 : Fin 2)) (j := 1) (by decide) tri).symm
          have hA' : (LTop.{u} : SSet.{u + 2}).δ 1 e₁.edge = lTopVertex A := by
            rw [hA]
            exact (SSet.δ_comp_δ_apply (S := (LTop.{u} : SSet.{u + 2}))
              (i := (1 : Fin 2)) (j := 1) (by decide) tri).symm
          have hC' : (LTop.{u} : SSet.{u + 2}).δ 0 e₁.edge = lTopVertex C := by
            rw [hC]
            exact SSet.δ_comp_δ_apply (S := (LTop.{u} : SSet.{u + 2}))
              (i := (0 : Fin 2)) (j := 0) (by decide) tri
          let e₂' : Edge (lTopVertex A) (lTopVertex B) := Edge.mk e₂.edge hA.symm hB.symm
          let e₀' : Edge (lTopVertex B) (lTopVertex C) := Edge.mk e₀.edge hB' hC.symm
          let e₁' : Edge (lTopVertex A) (lTopVertex C) := Edge.mk e₁.edge hA' hC'
          have hComp' : Edge.CompStruct e₂' e₀' e₁' := ⟨tri, rfl, rfl, rfl⟩
          have hHomEq : homMk (lTopEdge (isInverseImageFunctor_lTopEdgeFunctor e₂')) ≫
              homMk (lTopEdge (isInverseImageFunctor_lTopEdgeFunctor e₀')) =
              homMk (lTopEdge (isInverseImageFunctor_lTopEdgeFunctor e₁')) := by
            rw [lTopEdge_lTopEdgeFunctor, lTopEdge_lTopEdgeFunctor, lTopEdge_lTopEdgeFunctor]
            exact HomotopyCategory.homMk_comp_homMk hComp'
          rw [homMk_lTopEdge_comp] at hHomEq
          have hAreHom : AreHomotopic (lTopEdgeFunctor e₂' ≫ lTopEdgeFunctor e₀')
              (lTopEdgeFunctor e₁') :=
            areHomotopic_of_homMk_lTopEdge_eq hHomEq
          have he₂' : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeFunctor e₂') :=
            (lTopEdgeInverseImage_eq_lTopEdgeFunctor e₂').1 he₂
          have he₁' : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeFunctor e₁') :=
            (lTopEdgeInverseImage_eq_lTopEdgeFunctor e₁').1 he₁
          have hF₀ := isInverseImageFunctor_lTopEdgeFunctor e₀'
          have hEt₂ : IsEtaleInverseImage (lTopEdgeFunctor e₂') :=
            ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage A.property B.property _).1 he₂').2
          have hEt₁ : IsEtaleInverseImage (lTopEdgeFunctor e₁') :=
            ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage A.property C.property _).1 he₁').2
          have : A.val.1.Quasicategory := A.val.2
          have : B.val.1.Quasicategory := B.val.2
          have : C.val.1.Quasicategory := C.val.2
          have hEt₀ : IsEtaleInverseImage (lTopEdgeFunctor e₀') :=
            IsEtaleInverseImage.of_comp C.property B.property A.property hEt₂ hF₀
              (hEt₁.of_areHomotopic hAreHom.symm)
          have he₀' : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeFunctor e₀') :=
            (isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage B.property C.property _).2
              ⟨hF₀, hEt₀⟩
          have he₀ : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage e₀) :=
            (lTopEdgeInverseImage_eq_lTopEdgeFunctor e₀').2 he₀'
          exact (isEtaleLeftGeometricMorphism_lTopEdgeInverseImage_congr e₀
            (Edge.mk' ((LTop.{u} : SSet.{u + 2}).map α.op s)) hδ₀).1 he₀
    have hgRange : Subcomplex.range g ≤ lTopEt.{u} := by
      have hgEq : g = (simplicialJoinStdIso 0 n).hom ≫ SSet.yonedaEquiv.symm s := by
        dsimp only [s]; rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
      rw [hgEq]
      refine (Subfunctor.range_comp_le _ _).trans ?_
      change Subcomplex.range _ ≤ lTopEt.{u}
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
      exact hsMem
    let gEt := Subcomplex.lift g hgRange
    have hgEt : gEt ≫ lTopEt.{u}.ι = g := Subcomplex.lift_ι g hgRange
    let τ : (Δ[n] : SSet.{u + 2}) ⟶ simplicialUndercategory pEt :=
      (simplicialUndercategoryHomEquiv pEt Δ[n]).symm ⟨gEt, (cancel_mono lTopEt.{u}.ι).1 (by
        rw [Category.assoc, hgEt, hp]
        exact (simplicialUndercategoryHomEquiv pL Δ[n] f).property)⟩
    refine ⟨SSet.yonedaEquiv τ, ?_⟩
    have hτf : τ ≫ etaleUndercategoryInclusion hX = f := by
      apply (simplicialUndercategoryHomEquiv pL Δ[n]).injective
      apply Subtype.ext
      rw [hjoin_post, Equiv.apply_symm_apply]
      exact hgEt
    exact (SSet.yonedaEquiv_comp τ (etaleUndercategoryInclusion hX)).symm.trans
      ((congrArg SSet.yonedaEquiv hτf).trans (Equiv.apply_symm_apply _ _))

/-- **Strict isomorphism `(lTopEt)_{X/} ≅ FullSub(LTop_{X/}, étale)`** (HTT Remark 6.3.5.10,
via Corollary 6.3.5.9). -/
@[expose] def etaleUndercategoryIsoFullSub (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) ≅
      (fullSubcategory (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))) (IsEtaleUnderVertex hX) : SSet.{u + 2}) :=
  asIso (Subcomplex.toRange (etaleUndercategoryInclusion hX)) ≪≫
    Subcomplex.eqToIso (range_etaleUndercategoryInclusion hX)

/-- The isomorphism `(lTopEt)_{X/} ≅ FullSub(LTop_{X/}, étale)` commutes strictly with the
inclusions into `LTop_{X/}`. -/
theorem etaleUndercategoryIsoFullSub_hom_ι (hX : IsInfinityTopos.{u, u + 1} X) :
    (etaleUndercategoryIsoFullSub hX).hom ≫ (fullSubcategory _ (IsEtaleUnderVertex hX)).ι =
      etaleUndercategoryInclusion hX := by
  dsimp only [etaleUndercategoryIsoFullSub, Iso.trans_hom, asIso_hom]
  rw [Category.assoc]
  exact Subcomplex.toRange_ι (etaleUndercategoryInclusion hX)

end FullSubcategoryIdentification

/-! ### Section 3: Coherent classifier `χ₀ : Xᵒᵖ ⟶ lTopEt` of `targetEval X : Fun(Δ¹, X) ⟶ X` -/

section CoherentClassifier

variable {X : SSet.{u + 1}}

/-- The universe-lifted base `X` in `SSet.{u + 2}`, matching the universe of `LTop.{u}`. -/
abbrev sliceBase (X : SSet.{u + 1}) : SSet.{u + 2} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj X

/-- The vertex of `(sliceBase X)ᵒᵖ` corresponding to an object `U` of `X`. -/
@[expose] def sliceBaseOpVertex (U : X _⦋0⦌) : (sliceBase X).op _⦋0⦌ :=
  opObjEquiv.symm (ULift.up U)

private theorem categoricalEquivalences_of_ulift_local {P Q : SSet.{u + 1}}
    [P.Quasicategory] [Q.Quasicategory] (f : P ⟶ Q)
    (hf : categoricalEquivalences ((SSet.uliftFunctor.{u + 2, u + 1}).map f)) :
    categoricalEquivalences f := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let : (L.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  let : (L.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
  obtain ⟨g', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse (L.map f)).1 hf
  obtain ⟨g, rfl⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective g'
  refine (categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_of_uliftFunctor_map ?_)
    rw [L.map_comp, L.map_id]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  · refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_of_uliftFunctor_map ?_)
    rw [L.map_comp, L.map_id]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂

private theorem isEtaleLeftGeometricMorphism_of_ulift_areEquivalentFunctors
    {A B C D : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {F : A ⟶ B} {G : C ⟶ D}
    (hEq : AreEquivalentFunctors
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F) ((SSet.uliftFunctor.{u + 2, u + 1}).map G))
    (hF : IsEtaleLeftGeometricMorphism.{u, u + 1} F) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} G := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨a', b', ha', hb', hsq'⟩ := hEq
  obtain ⟨a, rfl⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective a'
  obtain ⟨b, rfl⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective b'
  have ha : categoricalEquivalences a := categoricalEquivalences_of_ulift_local a ha'
  have hb : categoricalEquivalences b := categoricalEquivalences_of_ulift_local b hb'
  have hsq : AreHomotopic (a ≫ G) (F ≫ b) := by
    refine areHomotopic_of_uliftFunctor_map ?_
    rw [L.map_comp, L.map_comp]
    exact hsq'.symm
  exact isEtaleLeftGeometricMorphism_of_areEquivalentFunctors ⟨a, b, ha, hb, hsq.symm⟩ hF

private theorem exists_eq_oppositeOfClassifier_local {S : SSet.{u + 2}}
    (ψ : S ⟶ ambientOppositeCatInfinity.{u + 1}) :
    ∃ χ : S.op ⟶ largeCatInfinity.{u}, oppositeOfClassifier χ = ψ := by
  obtain ⟨χ, hχ⟩ := opEquivalence.functor.map_surjective
    (opFunctorCompOpFunctorIso.hom.app S ≫ ψ ≫ catInfinity.oppositeIso.inv)
  refine ⟨χ, ?_⟩
  unfold oppositeOfClassifier
  have h : opFunctor.map χ = opFunctorCompOpFunctorIso.hom.app S ≫ ψ ≫ catInfinity.oppositeIso.inv := hχ
  rw [h, ← Category.assoc, ← Category.assoc]
  have hinv : opFunctorCompOpFunctorIso.inv.app S ≫ opFunctorCompOpFunctorIso.hom.app S = 𝟙 S :=
    (opFunctorCompOpFunctorIso.app S).inv_hom_id
  rw [hinv, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private instance preservesPullbacks_uliftFunctor :
    PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u + 2, u + 1} := by
  unfold SSet.uliftFunctor
  infer_instance

/-- **Existence of the coherent étale slice classifier `χ₀ : Xᵒᵖ ⟶ lTopEt`**
(HTT Remark 6.3.5.10). -/
theorem exists_sliceClassifier (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ χ₀ : (sliceBase X).op ⟶ (lTopEt.{u} : SSet.{u + 2}),
      ClassifiesCartesianFibration (targetEval X)
        (oppositeOfClassifier (χ₀ ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι)) := by
  have := hX.quasicategory_ambient
  have hp : IsCartesianFibration (targetEval X) := isCartesianFibration_targetEval hX
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hSmall : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X,
      IsEssentiallySmallQuasicategory.{u + 1} (pullback (L.map (targetEval X)) s) := by
    intro s
    let U : X _⦋0⦌ := (SSet.yonedaEquiv s).down
    have hs : s = (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ L.map (SSet.const U) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      apply ULift.ext
      simp [L, SSet.uliftFunctor, SSet.const, U]
    have hPb : IsPullback (L.map (pullback.fst (targetEval X) (SSet.const U)))
        (L.map (pullback.snd (targetEval X) (SSet.const U)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
        (L.map (targetEval X)) s :=
      ((IsPullback.of_hasPullback (targetEval X) (SSet.const U)).map L).of_iso
        (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp) (by rw [hs]; simp)
    have hFibTopos : IsInfinityTopos.{u, u + 1} (pullback (targetEval X) (SSet.const U)) :=
      isInfinityTopos_targetEvalFiber hX U
    let Q : SmallQuasicategory.{u + 1} := ⟨_, hFibTopos.quasicategory_ambient⟩
    exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
      ⟨Q, hPb.isoPullback.hom, .of_isIso _⟩
  obtain ⟨ψ, hψ⟩ := (exists_classifiesLargeCartesianFibration_iff
    (isCartesianFibration_uliftFunctor_map hp)).2 hSmall
  obtain ⟨χCat, rfl⟩ := exists_eq_oppositeOfClassifier_local ψ
  have hEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ (sliceBase X).op) :
      ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        e ≫ χCat = catInfinityEdgeOf F ∧
        IsInfinityTopos.{u, u + 1} C.1 ∧
        IsInfinityTopos.{u, u + 1} D.1 ∧
        IsEtaleLeftGeometricMorphism.{u, u + 1} F := by
    let eOp : (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X :=
      opEdgeMap e ≫ opFunctorCompOpFunctorIso.hom.app (sliceBase X)
    have hopEq : opEdgeMap eOp = e := by
      have hinv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
          opFunctorCompOpFunctorIso.inv.app Δ[1] := by
        ext ⟨⟨m⟩⟩ y
        apply stdSimplex.ext; intro i
        change ((y : (Δ[1] : SSet.{u + 2}) _⦋m⦌) i.rev.rev).rev.rev = (y : (Δ[1] : SSet.{u + 2}) _⦋m⦌) i
        rw [Fin.rev_rev, Fin.rev_rev]
      have hnat : opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{u + 2}) ≫
          opFunctor.map (opFunctor.map e) = e ≫ opFunctorCompOpFunctorIso.inv.app (sliceBase X).op :=
        (opFunctorCompOpFunctorIso.inv.naturality e).symm
      dsimp only [eOp, opEdgeMap]
      rw [Functor.map_comp, ← Category.assoc, Functor.map_comp, ← Category.assoc, hinv, hnat,
        Category.assoc]
      have hi : opFunctorCompOpFunctorIso.inv.app (sliceBase X).op ≫
          opFunctor.map (opFunctorCompOpFunctorIso.hom.app (sliceBase X)) = 𝟙 _ :=
        (opFunctorCompOpFunctorIso.app (sliceBase X).op).inv_hom_id
      rw [hi]
      exact Category.comp_id e
    let α : (Δ[1] : SSet.{u + 1}) ⟶ X :=
      fullyFaithfulSSetULift.{u + 1, u + 2}.preimage ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ≫ eOp)
    have hα : L.map α = (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ≫ eOp :=
      fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage _
    have heOp : eOp = (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map α := by
      rw [hα, Iso.inv_hom_id_assoc]
    have : (pullback (targetEval X) (edgeEndpointPoint α 0)).Quasicategory :=
      (isInfinityTopos_targetEvalFiber hX _).quasicategory_ambient
    have : (pullback (targetEval X) (edgeEndpointPoint α 1)).Quasicategory :=
      (isInfinityTopos_targetEvalFiber hX _).quasicategory_ambient
    obtain ⟨g₀, hg₀⟩ :=
      (IntervalCorrespondence.ofEdge (targetEval X) α).exists_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval X) α) hp)
    obtain ⟨φ, hφ_inv, hφ_et⟩ := exists_etaleGeometricMorphism_arrowPullback hX α hg₀
    have hg₀_et : IsEtaleLeftGeometricMorphism.{u, u + 1} g₀ := ⟨φ, hφ_inv, hφ_et⟩
    have hPbEdge (i : Fin 2) :
        IsPullback (L.map (pullback.fst (targetEval X) (edgeEndpointPoint α i)))
          (L.map (pullback.snd (targetEval X) (edgeEndpointPoint α i)) ≫
            (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
          (L.map (targetEval X)) (edgeEndpointPoint eOp i) := by
      refine ((IsPullback.of_hasPullback (targetEval X) (edgeEndpointPoint α i)).map L).of_iso
        (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp) ?_
      simp only [Iso.refl_hom, Category.comp_id, edgeEndpointPoint, heOp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply ULift.ext
      rfl
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        e ≫ χCat = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hF' : opEdgeMap eOp ≫ χCat = catInfinityEdgeOf F := by rwa [hopEq]
    have : InnerFibration (L.map (targetEval X)) :=
      (isCartesianFibration_uliftFunctor_map hp).innerFibration
    have : (pullback (L.map (targetEval X)) (edgeEndpointPoint eOp 0)).Quasicategory := inferInstance
    have : (pullback (L.map (targetEval X)) (edgeEndpointPoint eOp 1)).Quasicategory := inferInstance
    obtain ⟨g, hg⟩ :=
      (IntervalCorrespondence.ofEdge (L.map (targetEval X)) eOp).exists_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ eOp) hψ.1)
    have hEq_g_F : AreEquivalentFunctors g (L.map F) :=
      hψ.areEquivalentFunctors_edge eOp hg hF'
    have hEq_g0_g : AreEquivalentFunctors (L.map g₀) g := by
      let M₀ := IntervalCorrespondence.ofEdge (targetEval X) α
      let M₁ := IntervalCorrespondence.ofEdge (L.map (targetEval X)) eOp
      obtain ⟨G₀, hG₀⟩ := hg₀
      have hG₁ : M₁.IsAssociatedRight ((hPbEdge 1).isoPullback.inv ≫ L.map g₀ ≫ (hPbEdge 0).isoPullback.hom) := by
        let i₁ := (hPbEdge 1).isoPullback
        let i₀ := (hPbEdge 0).isoPullback
        have hPbTot : IsPullback (L.map (pullback.fst (targetEval X) α))
            (L.map (pullback.snd (targetEval X) α) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom)
            (L.map (targetEval X)) eOp :=
          ((IsPullback.of_hasPullback (targetEval X) α).map L).of_iso
            (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋1⦌) (Iso.refl _)
            (by simp) (by simp) (by simp) (by rw [heOp]; simp)
        let eTot : L.obj (pullback (targetEval X) α) ≅ pullback (L.map (targetEval X)) eOp :=
          hPbTot.isoPullback
        have heTot_fst : eTot.hom ≫ pullback.fst (L.map (targetEval X)) eOp =
            L.map (pullback.fst (targetEval X) α) := hPbTot.isoPullback_hom_fst
        have heTot_snd : eTot.hom ≫ pullback.snd (L.map (targetEval X)) eOp =
            L.map (pullback.snd (targetEval X) α) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom :=
          hPbTot.isoPullback_hom_snd
        have hInc_fst {Y B : SSet.{u + 1}} (q : Y ⟶ B) (β : (Δ[1] : SSet.{u + 1}) ⟶ B) (i : Fin 2) :
            ((SimplicialCorrespondence.edgeEndpointFiberIso q β i).inv ≫
              pullback.fst (pullback.snd q β) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫
              pullback.fst q β = pullback.fst q (edgeEndpointPoint β i) := by
          rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q β i,
            Iso.inv_hom_id_assoc]
        have hInc_fst' {Y B : SSet.{u + 2}} (q : Y ⟶ B) (β : (Δ[1] : SSet.{u + 2}) ⟶ B) (i : Fin 2) :
            ((SimplicialCorrespondence.edgeEndpointFiberIso q β i).inv ≫
              pullback.fst (pullback.snd q β) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫
              pullback.fst q β = pullback.fst q (edgeEndpointPoint β i) := by
          rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q β i,
            Iso.inv_hom_id_assoc]
        have hInc_snd {Y B : SSet.{u + 1}} (q : Y ⟶ B) (β : (Δ[1] : SSet.{u + 1}) ⟶ B) (i : Fin 2) :
            ((SimplicialCorrespondence.edgeEndpointFiberIso q β i).inv ≫
              pullback.fst (pullback.snd q β) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫
              pullback.snd q β = pullback.snd q (edgeEndpointPoint β i) ≫
                SSet.const (stdSimplex.obj₀Equiv.symm i) := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact congrArg (· ≫ _) (by
            have hT := stdSimplex.isTerminalObj₀.hom_ext
              ((SimplicialCorrespondence.edgeEndpointFiberIso q β i).inv ≫
                pullback.snd (pullback.snd q β) (SSet.const (stdSimplex.obj₀Equiv.symm i)))
              (pullback.snd q (edgeEndpointPoint β i))
            exact hT)
        have hInc_snd' {Y B : SSet.{u + 2}} (q : Y ⟶ B) (β : (Δ[1] : SSet.{u + 2}) ⟶ B) (i : Fin 2) :
            ((SimplicialCorrespondence.edgeEndpointFiberIso q β i).inv ≫
              pullback.fst (pullback.snd q β) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫
              pullback.snd q β = pullback.snd q (edgeEndpointPoint β i) ≫
                SSet.const (stdSimplex.obj₀Equiv.symm i) := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        have hSrcInc : L.map M₀.sourceInclusion ≫ eTot.hom = i₀.hom ≫ M₁.sourceInclusion := by
          apply pullback.hom_ext
          · rw [Category.assoc, heTot_fst, ← L.map_comp, Category.assoc]
            change L.map (((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 0).inv ≫
              pullback.fst _ _) ≫ pullback.fst _ _) = i₀.hom ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map (targetEval X)) eOp 0).inv ≫
              pullback.fst _ _) ≫ pullback.fst _ _
            rw [hInc_fst, hInc_fst', (hPbEdge 0).isoPullback_hom_fst]
          · rw [Category.assoc, heTot_snd, ← Category.assoc, ← L.map_comp, Category.assoc]
            change L.map (((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 0).inv ≫
              pullback.fst _ _) ≫ pullback.snd _ _) ≫ _ = i₀.hom ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map (targetEval X)) eOp 0).inv ≫
              pullback.fst _ _) ≫ pullback.snd _ _
            rw [hInc_snd, hInc_snd', L.map_comp, Category.assoc]
            have h0 : L.map (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
                (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom =
                (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom ≫
                  SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
              apply stdSimplex.ext; intro j; rfl
            rw [h0, ← Category.assoc, ← (hPbEdge 0).isoPullback_hom_snd, Category.assoc]
        have hTgtInc : L.map M₀.targetInclusion ≫ eTot.hom = i₁.hom ≫ M₁.targetInclusion := by
          apply pullback.hom_ext
          · rw [Category.assoc, heTot_fst, ← L.map_comp, Category.assoc]
            change L.map (((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 1).inv ≫
              pullback.fst _ _) ≫ pullback.fst _ _) = i₁.hom ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map (targetEval X)) eOp 1).inv ≫
              pullback.fst _ _) ≫ pullback.fst _ _
            rw [hInc_fst, hInc_fst', (hPbEdge 1).isoPullback_hom_fst]
          · rw [Category.assoc, heTot_snd, ← Category.assoc, ← L.map_comp, Category.assoc]
            change L.map (((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 1).inv ≫
              pullback.fst _ _) ≫ pullback.snd _ _) ≫ _ = i₁.hom ≫
              ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map (targetEval X)) eOp 1).inv ≫
              pullback.fst _ _) ≫ pullback.snd _ _
            rw [hInc_snd, hInc_snd', L.map_comp, Category.assoc]
            have h1 : L.map (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
                (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom =
                (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom ≫
                  SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
              apply stdSimplex.ext; intro j; rfl
            rw [h1, ← Category.assoc, ← (hPbEdge 1).isoPullback_hom_snd, Category.assoc]
        let cyl : M₁.Cylinder
            (((i₁.inv ≫ L.map g₀ ≫ i₀.hom) ≫ M₁.sourceInclusion)) M₁.targetInclusion :=
          { hom := (i₁.inv ▷ (Δ[1] : SSet.{u + 2})) ≫
              (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} _).hom ≫
              L.map G₀.hom ≫ eTot.hom
            over := by
              change _ ≫ pullback.snd (L.map (targetEval X)) eOp = snd _ _
              have hG₀over : G₀.hom ≫ pullback.snd (targetEval X) α = snd _ _ := G₀.over
              rw [Category.assoc, Category.assoc, Category.assoc, heTot_snd,
                ← Category.assoc (L.map G₀.hom), ← L.map_comp, hG₀over,
                AdjunctionUniverseLift.uliftIntervalProdIso_snd, whiskerRight_snd]
            atSource := by
              have hι₀ : IntervalCorrespondence.intervalFace _ 0 ≫ (i₁.inv ▷ (Δ[1] : SSet.{u + 2})) =
                  i₁.inv ≫ SSet.ι₀ := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [IntervalCorrespondence.intervalFace, SSet.ι₀]
                · simp [IntervalCorrespondence.intervalFace, SSet.ι₀, SSet.comp_const]
              rw [← Category.assoc, ← Category.assoc, hι₀, Category.assoc i₁.inv,
                AdjunctionUniverseLift.uliftIntervalProdIso_ι₀,
                Category.assoc i₁.inv, ← Category.assoc (L.map SSet.ι₀), ← L.map_comp]
              have hG₀0 : (SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]) ≫ G₀.hom = g₀ ≫ M₀.sourceInclusion := G₀.atSource
              rw [hG₀0, L.map_comp, Category.assoc, Category.assoc, hSrcInc]
              simp only [Category.assoc]
            atTarget := by
              have hι₁ : IntervalCorrespondence.intervalFace _ 1 ≫ (i₁.inv ▷ (Δ[1] : SSet.{u + 2})) =
                  i₁.inv ≫ SSet.ι₁ := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [IntervalCorrespondence.intervalFace, SSet.ι₁]
                · simp [IntervalCorrespondence.intervalFace, SSet.ι₁, SSet.comp_const]
              rw [← Category.assoc, ← Category.assoc, hι₁, Category.assoc i₁.inv,
                AdjunctionUniverseLift.uliftIntervalProdIso_ι₁,
                Category.assoc i₁.inv, ← Category.assoc (L.map SSet.ι₁), ← L.map_comp]
              have hG₀1 : (SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]) ≫ G₀.hom = M₀.targetInclusion := G₀.atTarget
              rw [hG₀1]
              exact (congrArg (i₁.inv ≫ ·) hTgtInc).trans (Iso.inv_hom_id_assoc _ _) }
        refine ⟨cyl, fun y ↦ ?_⟩
        let y₀ : (pullback (targetEval X) (edgeEndpointPoint α 1)) _⦋0⦌ :=
          (i₁.inv.app (op ⦋0⦌) y).down
        have hy : i₁.inv.app (op ⦋0⦌) y = ULift.up y₀ := rfl
        have hEdgeEq : IntervalCorrespondence.intervalEdge y ≫ cyl.hom =
            ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
              L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G₀.hom)) ≫ eTot.hom := by
          have h1 : IntervalCorrespondence.intervalEdge y ≫ (i₁.inv ▷ (Δ[1] : SSet.{u + 2})) =
              IntervalCorrespondence.intervalEdge (ULift.up y₀) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_fst,
                lift_fst_assoc, lift_fst, SSet.const_comp, hy]
            · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_snd,
                lift_snd]
          dsimp only [cyl]
          rw [← Category.assoc, ← Category.assoc, h1,
            AdjunctionUniverseLift.uliftIntervalProdIso_intervalEdge, Category.assoc,
            Category.assoc, L.map_comp, Category.assoc]
        rw [hEdgeEq]
        let edgeL := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          L.map (IntervalCorrespondence.intervalEdge y₀ ≫ G₀.hom)
        have hCartL : IsCartesianEdge
            (L.map (pullback.snd (targetEval X) α) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom)
            edgeL :=
          isCartesianEdge_comp (L.map (pullback.snd (targetEval X) α))
            (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom edgeL
            (AdjunctionUniverseLift.isCartesianEdge_ulift (pullback.snd (targetEval X) α) _ (hG₀ y₀))
            (isCartesianEdge_of_isIso _ _)
        rw [← heTot_snd] at hCartL
        have hPbIso : IsPullback eTot.inv M₁.projection
            (eTot.hom ≫ M₁.projection) (𝟙 (Δ[1] : SSet.{u + 2})) :=
          IsPullback.of_horiz_isIso ⟨by rw [Iso.inv_hom_id_assoc, Category.comp_id]⟩
        exact isCartesianEdge_of_isPullback hPbIso (edgeL ≫ eTot.hom) (by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          exact hCartL)
      have hHom := M₁.areHomotopic_of_isAssociatedRight (isCartesianFibration_of_isPullback
        (IsPullback.of_hasPullback _ eOp) hψ.1) hG₁ hg
      exact (AreEquivalentFunctors.of_iso (hPbEdge 1).isoPullback (hPbEdge 0).isoPullback
        (by simp)).trans (AreEquivalentFunctors.of_areHomotopic hHom)
    have hEq_g0_F : AreEquivalentFunctors (L.map g₀) (L.map F) := hEq_g0_g.trans hEq_g_F
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    obtain ⟨φF, hφF_inv, hφF_et⟩ :=
      isEtaleLeftGeometricMorphism_of_ulift_areEquivalentFunctors hEq_g0_F hg₀_et
    exact ⟨C, D, F, hF, φF.targetTopos, φF.sourceTopos, ⟨φF, hφF_inv, hφF_et⟩⟩
  have hRangeLTop : Subcomplex.range χCat ≤ LTop.{u} := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩
    induction d using SimplexCategory.rec with
    | _ m =>
      refine isVertexEdgeDetermined_LTop _ (fun i ↦ ?_) (fun α ↦ ?_)
      · let e : (Δ[1] : SSet.{u + 2}) ⟶ (sliceBase X).op :=
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) ≫ SSet.yonedaEquiv.symm σ
        obtain ⟨C, _, F, hF, hC, _, _⟩ := hEdge e
        have hVert : (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op
            (χCat.app (op ⦋m⦌) σ) =
            (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (catInfinityEdgeOf F)) := by
          rw [← hF, delta_yonedaEquiv_local, ← Category.assoc]
          have hcomp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m⦌ i) =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) := by
            change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _ = _
            rw [← stdSimplex.map_comp]; rfl
          rw [← Category.assoc, hcomp, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
            Equiv.apply_symm_apply]
          exact (NatTrans.naturality_apply χCat _ σ).symm
        rw [hVert, mem_LTop_vertex_iff]
        have hEv : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
            (SSet.yonedaEquiv (catInfinityEdgeOf F))) = C := by
          rw [delta_yonedaEquiv_local]
          exact (catInfinity.edgeEquiv C _ |>.symm F).property.1
        rwa [hEv]
      · let e : (Δ[1] : SSet.{u + 2}) ⟶ (sliceBase X).op :=
          stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
        obtain ⟨C, D, F, hF, hC, hD, hEt⟩ := hEdge e
        let : D.1.Quasicategory := D.2
        have heq : (largeCatInfinity.{u}).map α.op (χCat.app (op ⦋m⦌) σ) =
            SSet.yonedaEquiv (catInfinityEdgeOf F) := by
          rw [← hF, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          exact (NatTrans.naturality_apply χCat α.op σ).symm
        rw [heq, mem_LTop_catInfinityEdgeOf_iff]
        obtain ⟨φF, rfl, -⟩ := hEt
        have hInv := IsInverseImageFunctor.of_geometricMorphism φF
        have hLTop := (isInverseImageFunctor_iff_isLTopMorphism hC _).1 hInv
        exact ⟨hC, hD, hLTop.1, hLTop.2⟩
  let χLTop : (sliceBase X).op ⟶ (LTop.{u} : SSet.{u + 2}) := Subcomplex.lift χCat hRangeLTop
  have hχLTop : χLTop ≫ LTop.{u}.ι = χCat := Subcomplex.lift_ι χCat hRangeLTop
  have hRangeEt : Subcomplex.range χLTop ≤ lTopEt.{u} := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩
    induction d using SimplexCategory.rec with
    | _ m =>
      rw [mem_lTopEt_iff]
      intro α
      let e : (Δ[1] : SSet.{u + 2}) ⟶ (sliceBase X).op :=
        stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
      obtain ⟨C, D, F, hF, _, _, hEt⟩ := hEdge e
      have heq : ((LTop.{u} : SSet.{u + 2}).map α.op (χLTop.app (op ⦋m⦌) σ)).1 =
          SSet.yonedaEquiv (catInfinityEdgeOf F) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hχLTop (op ⦋1⦌))
          ((sliceBase X).op.map α.op σ)
        change (χLTop.app (op ⦋1⦌) ((sliceBase X).op.map α.op σ)).1 =
          χCat.app (op ⦋1⦌) ((sliceBase X).op.map α.op σ) at h1
        rw [← NatTrans.naturality_apply χLTop α.op σ, h1, ← hF, SSet.yonedaEquiv_comp,
          ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      have hFun : IsEtaleLeftGeometricMorphism.{u, u + 1}
          (lTopEdgeInverseImage (Edge.mk' ((LTop.{u} : SSet.{u + 2}).map α.op
            (χLTop.app (op ⦋m⦌) σ)))) ↔ IsEtaleLeftGeometricMorphism.{u, u + 1} F := by
        have key (s : (largeCatInfinity.{u}) _⦋1⦌) (hs : s = SSet.yonedaEquiv (catInfinityEdgeOf F)) :
            IsEtaleLeftGeometricMorphism.{u, u + 1} (catInfinityOneSimplexFunctor s) ↔
              IsEtaleLeftGeometricMorphism.{u, u + 1} F := by
          subst hs
          have hC' : catInfinity.vertexEquiv
              ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (catInfinityEdgeOf F))) = C := by
            rw [delta_yonedaEquiv_local]
            exact (catInfinity.edgeEquiv C D |>.symm F).property.1
          have hD' : catInfinity.vertexEquiv
              ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv (catInfinityEdgeOf F))) = D := by
            rw [delta_yonedaEquiv_local]
            exact (catInfinity.edgeEquiv C D |>.symm F).property.2
          have hEqF : F = eqToHom (congrArg Subtype.val hC'.symm) ≫
              catInfinityOneSimplexFunctor (SSet.yonedaEquiv (catInfinityEdgeOf F)) ≫
              eqToHom (congrArg Subtype.val hD') := by
            have h2 := catInfinity_edgeEquiv_cast hC' hD'
              ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv (catInfinityEdgeOf F)),
                by
                  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
                  rfl,
                by
                  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
                  rfl⟩
              ((catInfinity.edgeEquiv C D).symm F) (Equiv.symm_apply_apply SSet.yonedaEquiv _)
            rw [Equiv.apply_symm_apply] at h2
            exact h2
          exact (isEtaleLeftGeometricMorphism_eqToHom_iff (congrArg Subtype.val hC'.symm)
            (congrArg Subtype.val hD') _).symm.trans (by rw [← hEqF])
        exact key _ heq
      exact hFun.2 hEt
  let χ₀ : (sliceBase X).op ⟶ (lTopEt.{u} : SSet.{u + 2}) := Subcomplex.lift χLTop hRangeEt
  refine ⟨χ₀, (classifiesCartesianFibration_iff hp).2 ?_⟩
  have hcomp : χ₀ ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι = χCat := by
    rw [← Category.assoc, Subcomplex.lift_ι, hχLTop]
  rwa [hcomp]

/-- **The coherent étale slice classifier `χ₀ : Xᵒᵖ ⟶ lTopEt`** of HTT Remark 6.3.5.10. -/
@[expose] def sliceClassifier (hX : IsInfinityTopos.{u, u + 1} X) :
    (sliceBase X).op ⟶ (lTopEt.{u} : SSet.{u + 2}) :=
  (exists_sliceClassifier hX).choose

/-- `sliceClassifier hX` classifies the target-evaluation Cartesian fibration
`targetEval X : Fun(Δ¹, X) ⟶ X`. -/
theorem classifiesCartesianFibration_sliceClassifier (hX : IsInfinityTopos.{u, u + 1} X) :
    ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier (sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι)) :=
  (exists_sliceClassifier hX).choose_spec

/-- **Uniqueness of the étale slice classifier up to homotopy in `lTopEt`**
(HTT Remark 3.3.2.3 + Remark 6.3.5.10). -/
theorem areHomotopic_sliceClassifier_of_classifies (hX : IsInfinityTopos.{u, u + 1} X)
    {χ₀' : (sliceBase X).op ⟶ (lTopEt.{u} : SSet.{u + 2})}
    (hχ₀' : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier (χ₀' ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι))) :
    AreHomotopic χ₀' (sliceClassifier hX) := by
  have hCat : AreHomotopic (χ₀' ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι)
      (sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι) :=
    (areHomotopic_oppositeOfClassifier_iff).1
      (hχ₀'.areHomotopic (classifiesCartesianFibration_sliceClassifier hX))
  have hLTop : AreHomotopic (χ₀' ≫ lTopEt.{u}.ι) (sliceClassifier hX ≫ lTopEt.{u}.ι) :=
    areHomotopic_of_comp_LTop_ι (by simpa only [Category.assoc] using hCat)
  exact areHomotopic_of_comp_lTopEt_ι hLTop

end CoherentClassifier

/-! ### Section 4: Coherent lift `χ : Xᵒᵖ ⟶ (lTopEt)_{X/}`, cone evaluation, and uniqueness transport -/

section CoherentLift

/-- **Existence of lifts along any left fibration out of a simplicial set with an initial vertex.** -/
theorem exists_leftFibration_lift_of_isInitial {K E B : SSet.{u}}
    {t : K _⦋0⦌} (ht : IsInitial K t) {p : E ⟶ B} (hp : IsLeftFibration p)
    (c : K ⟶ B) (v : E _⦋0⦌) (hv : p.app (op ⦋0⦌) v = c.app (op ⦋0⦌) t) :
    ∃ f : K ⟶ E, f ≫ p = c ∧ f.app (op ⦋0⦌) t = v := by
  have hSq : CommSq (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K) p c := ⟨by
    rw [SSet.const_comp, SSet.const_comp, hv]⟩
  have hL : HasLiftingProperty (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K) p :=
    ht.leftAnodyneExtensions_point p ((isLeftFibration_iff_leftFibrations p).1 hp)
  obtain ⟨l⟩ := (hL.sq_hasLift hSq).exists_lift
  refine ⟨l.l, l.fac_right, ?_⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌))
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  simpa [SSet.const] using h1

/-- **Coherent cone evaluation is a trivial Kan fibration** (Yonoha `#3891#issuecomment-8026229724` (2)):
for any left fibration `p : E ⟶ B` and simplicial set `K` with an initial vertex `t`, the
internal-hom comparison `Fun(K, E) ⟶ Fun(K, B) ×_{Fun(Δ⁰, B)} Fun(Δ⁰, E)` lifts against every
monomorphism (in particular, restricting lifts of `c : K ⟶ B` to `t` is a trivial Kan fibration). -/
theorem rlp_monomorphisms_leftFibration_eval_of_isInitial {K E B : SSet.{u}}
    {t : K _⦋0⦌} (ht : IsInitial K t) {p : E ⟶ B} (hp : IsLeftFibration p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K) p) :
    (monomorphisms SSet.{u}).rlp sq₁₃.π :=
  rlp_monomorphisms_internalHomComparison_of_leftAnodyne ht.leftAnodyneExtensions_point
    ((isLeftFibration_iff_leftFibrations p).1 hp) sq₁₃

/-- **Coherent uniqueness of lifts along a left fibration** (`IsInitial K t`):
two lifts `f₀, f₁ : K ⟶ E` of the same diagram `c : K ⟶ B` along a left fibration `p : E ⟶ B`
whose values at an initial vertex `t` are connected by a `coherentIso` in the fiber over `c(t)`
are homotopic via a coherent cylinder strictly over `c`. -/
theorem exists_coherentCylinder_leftFibration_lifts_of_isInitial {K E B : SSet.{u}}
    {t : K _⦋0⦌} (ht : IsInitial K t) {p : E ⟶ B} (hp : IsLeftFibration p)
    {c : K ⟶ B} {f₀ f₁ : K ⟶ E} (hf₀ : f₀ ≫ p = c) (hf₁ : f₁ ≫ p = c)
    (h : coherentIso.{u} ⟶ E) (hp_h : h ≫ p = SSet.const (c.app (op ⦋0⦌) t))
    (h₀ : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ h =
      SSet.const (f₀.app (op ⦋0⦌) t))
    (h₁ : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ h =
      SSet.const (f₁.app (op ⦋0⦌) t)) :
    ∃ H : K ⊗ coherentIso.{u} ⟶ E,
      H ≫ p = fst K coherentIso.{u} ≫ c ∧
      lift (𝟙 K) (SSet.const coherentIso.x₀) ≫ H = f₀ ∧
      lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ H = f₁ := by
  let i : (Δ[0] : SSet.{u}) ⟶ K := SSet.const t
  let j : ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ⟶ coherentIso.{u} :=
    coprod.desc (SSet.const coherentIso.x₀) (SSet.const coherentIso.x₁)
  have hjMono : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro a b hab
    have hne : coherentIso.x₀.{u} ≠ coherentIso.x₁.{u} := coherentIso_x₀_ne_x₁
    have hSurj := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj d) (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0]))
    obtain ⟨⟨_ | _⟩, a', rfl⟩ := hSurj a
    · obtain ⟨⟨_ | _⟩, b', rfl⟩ := hSurj b
      · change (Δ[0] : SSet.{u}).obj d at a' b'
        congr 1
        induction d using Opposite.rec with
        | op d =>
          induction d using SimplexCategory.rec with
          | _ m =>
            exact stdSimplex.ext a' b' fun i ↦ Fin.ext (by
              have ha := (a' i).isLt; have hb := (b' i).isLt; omega)
      · exfalso
        change (Δ[0] : SSet.{u}).obj d at a' b'
        have hcomp₀ : (coprod.inl ≫ j).app d a' =
            (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d a' := by
          dsimp only [j]; rw [coprod.inl_desc]
        have hcomp₁ : (coprod.inr ≫ j).app d b' =
            (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d b' := by
          dsimp only [j]; rw [coprod.inr_desc]
        have heq : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d a' =
            (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d b' :=
          hcomp₀.symm.trans (hab.trans hcomp₁)
        have h0 := congrArg (fun s : coherentIso.{u}.obj d ↦ s.obj 0) heq
        exact hne (ComposableArrows.ext₀ h0)
    · obtain ⟨⟨_ | _⟩, b', rfl⟩ := hSurj b
      · exfalso
        change (Δ[0] : SSet.{u}).obj d at a' b'
        have hcomp₀ : (coprod.inr ≫ j).app d a' =
            (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d a' := by
          dsimp only [j]; rw [coprod.inr_desc]
        have hcomp₁ : (coprod.inl ≫ j).app d b' =
            (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d b' := by
          dsimp only [j]; rw [coprod.inl_desc]
        have heq : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d a' =
            (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}).app d b' :=
          hcomp₀.symm.trans (hab.trans hcomp₁)
        have h0 := congrArg (fun s : coherentIso.{u}.obj d ↦ s.obj 0) heq
        exact hne (ComposableArrows.ext₀ h0.symm)
      · change (Δ[0] : SSet.{u}).obj d at a' b'
        congr 1
        induction d using Opposite.rec with
        | op d =>
          induction d using SimplexCategory.rec with
          | _ m =>
            exact stdSimplex.ext a' b' fun i ↦ Fin.ext (by
              have ha := (a' i).isLt; have hb := (b' i).isLt; omega)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hAnod : leftAnodyneExtensions sq₁₂.ι := by
    have hFlip := leftAnodyneExtensions_cartesianPushoutProduct (i := j)
      ht.leftAnodyneExtensions_point sq₁₂.flipTensor
    intro X Y q hq
    rw [HasLiftingProperty.iff_of_arrow_iso_left
      (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
        Arrow.isoMk (Iso.refl _) (β_ _ _))]
    exact hFlip q hq
  let cK := Limits.isColimitOfPreserves (tensorLeft K)
    (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0])
  let coconeK : Cocone (pair (Δ[0] : SSet.{u}) Δ[0] ⋙ tensorLeft K) :=
    { pt := E
      ι :=
        { app := fun k ↦ match k with
            | ⟨.left⟩ => fst K Δ[0] ≫ f₀
            | ⟨.right⟩ => fst K Δ[0] ≫ f₁
          naturality := by
            rintro ⟨_ | _⟩ ⟨_ | _⟩ f
            · cases Subsingleton.elim f (𝟙 _); simp
            · rcases f with ⟨⟨h⟩⟩
            · rcases f with ⟨⟨h⟩⟩
            · cases Subsingleton.elim f (𝟙 _); simp } }
  let mRight : K ⊗ ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})) ⟶ E := cK.desc coconeK
  let mLeft : (Δ[0] : SSet.{u}) ⊗ coherentIso.{u} ⟶ E := snd _ _ ≫ h
  have hCompat : (i ▷ ((Δ[0] : SSet.{u}) ⨿ Δ[0])) ≫ mRight =
      ((Δ[0] : SSet.{u}) ◁ j) ≫ mLeft := by
    let c0 := Limits.isColimitOfPreserves (tensorLeft (Δ[0] : SSet.{u}))
      (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0])
    refine c0.hom_ext fun k ↦ ?_
    rcases k with ⟨_ | _⟩
    · change ((Δ[0] : SSet.{u}) ◁ coprod.inl) ≫ (i ▷ _) ≫ mRight =
        ((Δ[0] : SSet.{u}) ◁ coprod.inl) ≫ ((Δ[0] : SSet.{u}) ◁ j) ≫ mLeft
      rw [← Category.assoc, whisker_exchange, Category.assoc]
      have hL : (K ◁ coprod.inl) ≫ mRight = fst K Δ[0] ≫ f₀ := cK.fac coconeK ⟨WalkingPair.left⟩
      rw [hL, whiskerRight_fst_assoc, ← Category.assoc ((Δ[0] : SSet.{u}) ◁ coprod.inl),
        ← whiskerLeft_comp, coprod.inl_desc]
      dsimp only [mLeft, i]
      rw [whiskerLeft_snd_assoc, h₀, SSet.const_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    · change ((Δ[0] : SSet.{u}) ◁ coprod.inr) ≫ (i ▷ _) ≫ mRight =
        ((Δ[0] : SSet.{u}) ◁ coprod.inr) ≫ ((Δ[0] : SSet.{u}) ◁ j) ≫ mLeft
      rw [← Category.assoc, whisker_exchange, Category.assoc]
      have hR : (K ◁ coprod.inr) ≫ mRight = fst K Δ[0] ≫ f₁ := cK.fac coconeK ⟨WalkingPair.right⟩
      rw [hR, whiskerRight_fst_assoc, ← Category.assoc ((Δ[0] : SSet.{u}) ◁ coprod.inr),
        ← whiskerLeft_comp, coprod.inr_desc]
      dsimp only [mLeft, i]
      rw [whiskerLeft_snd_assoc, h₁, SSet.const_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  let m : sq₁₂.pt ⟶ E := sq₁₂.isPushout.desc mRight mLeft hCompat
  have hSq : CommSq m sq₁₂.ι p (fst K coherentIso.{u} ≫ c) := ⟨by
    refine sq₁₂.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, sq₁₂.isPushout.inl_desc, ← Category.assoc, sq₁₂.inl_ι]
      refine cK.hom_ext fun k ↦ ?_
      rcases k with ⟨_ | _⟩
      · have hL : (K ◁ coprod.inl) ≫ mRight = fst K Δ[0] ≫ f₀ := cK.fac coconeK ⟨WalkingPair.left⟩
        change (K ◁ coprod.inl) ≫ mRight ≫ p = (K ◁ coprod.inl) ≫ (K ◁ j) ≫ fst K _ ≫ c
        rw [← Category.assoc, hL, Category.assoc, hf₀, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
      · have hR : (K ◁ coprod.inr) ≫ mRight = fst K Δ[0] ≫ f₁ := cK.fac coconeK ⟨WalkingPair.right⟩
        change (K ◁ coprod.inr) ≫ mRight ≫ p = (K ◁ coprod.inr) ≫ (K ◁ j) ≫ fst K _ ≫ c
        rw [← Category.assoc, hR, Category.assoc, hf₁, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
    · rw [← Category.assoc, sq₁₂.isPushout.inr_desc, ← Category.assoc, sq₁₂.inr_ι]
      dsimp only [mLeft, i]
      rw [Category.assoc, hp_h]
      change snd _ _ ≫ _ = (SSet.const t ▷ coherentIso.{u}) ≫ fst K coherentIso.{u} ≫ c
      rw [whiskerRight_fst_assoc, SSet.const_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl⟩
  obtain ⟨l⟩ := ((hAnod p ((isLeftFibration_iff_leftFibrations p).1 hp)).sq_hasLift hSq).exists_lift
  refine ⟨l.l, l.fac_right, ?_, ?_⟩
  · have h0 : lift (𝟙 K) (SSet.const coherentIso.x₀) =
        lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ coprod.inl) ≫ (K ◁ j) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [j, SSet.comp_const]
    rw [h0, Category.assoc, Category.assoc]
    have hInl : (K ◁ j) = sq₁₂.inl ≫ sq₁₂.ι := sq₁₂.inl_ι.symm
    rw [hInl, Category.assoc, l.fac_left, sq₁₂.isPushout.inl_desc]
    have hL : (K ◁ coprod.inl) ≫ mRight = fst K Δ[0] ≫ f₀ := cK.fac coconeK ⟨WalkingPair.left⟩
    rw [hL, lift_fst_assoc, Category.id_comp]
  · have h1 : lift (𝟙 K) (SSet.const coherentIso.x₁) =
        lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ coprod.inr) ≫ (K ◁ j) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [j, SSet.comp_const]
    rw [h1, Category.assoc, Category.assoc]
    have hInl : (K ◁ j) = sq₁₂.inl ≫ sq₁₂.ι := sq₁₂.inl_ι.symm
    rw [hInl, Category.assoc, l.fac_left, sq₁₂.isPushout.inl_desc]
    have hR : (K ◁ coprod.inr) ≫ mRight = fst K Δ[0] ≫ f₁ := cK.fac coconeK ⟨WalkingPair.right⟩
    rw [hR, lift_fst_assoc, Category.id_comp]

/-- The edge `x ⟶ p(v)` of `C` underlying a vertex `v` of `C_{x/}`. -/
@[expose] def undercategoryVertexEdge {C : SSet.{u}} (x : C _⦋0⦌)
    (v : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    Edge x ((simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv _ v).val))
    (by
      rw [delta_yonedaEquiv_local, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      rw [h1, (simplicialUndercategoryVertexEquiv _ _).property, SSet.yonedaEquiv_const])
    (by
      rw [delta_yonedaEquiv_local, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      rw [h0, simplicialUndercategoryVertexEquiv_apply_val,
        ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

/-- If `K` has an initial vertex `t`, two lifts `f₀, f₁ : K ⟶ C_{x/}` of the same diagram
`c : K ⟶ C` whose edges `x ⟶ c(t)` at `t` agree in `C.HomotopyCategory` are homotopic in `C_{x/}`. -/
theorem areHomotopic_undercategory_lifts_of_isInitial {K C : SSet.{u}} [C.Quasicategory]
    {t : K _⦋0⦌} (ht : IsInitial K t) (x : C _⦋0⦌) {c : K ⟶ C}
    {f₀ f₁ : K ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)}
    (hf₀ : f₀ ≫ simplicialUndercategoryProjection _ = c)
    (hf₁ : f₁ ≫ simplicialUndercategoryProjection _ = c)
    (hEdge : homMk (Edge.mk (undercategoryVertexEdge x (f₀.app (op ⦋0⦌) t)).edge
        (undercategoryVertexEdge x (f₀.app (op ⦋0⦌) t)).src_eq
        ((undercategoryVertexEdge x (f₀.app (op ⦋0⦌) t)).tgt_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌)) t))) =
      homMk (Edge.mk (undercategoryVertexEdge x (f₁.app (op ⦋0⦌) t)).edge
        (undercategoryVertexEdge x (f₁.app (op ⦋0⦌) t)).src_eq
        ((undercategoryVertexEdge x (f₁.app (op ⦋0⦌) t)).tgt_eq.trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ (op ⦋0⦌)) t)))) :
    AreHomotopic f₀ f₁ := by
  let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hp : IsLeftFibration p := isLeftFibration_simplicialUndercategoryProjection _
  let y := c.app (op ⦋0⦌) t
  let F := simplicialUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const y)
  have : F.KanComplex := kanComplex_simplicialUndercategoryFiber _ _
  have hv₀ : p.app (op ⦋0⦌) (f₀.app (op ⦋0⦌) t) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌)) t
  have hv₁ : p.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) t) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf₁ (op ⦋0⦌)) t
  let u₀ : (Δ[0] : SSet.{u}) ⟶ F := pullback.lift (SSet.const (f₀.app (op ⦋0⦌) t)) (𝟙 _)
    (by rw [SSet.const_comp, hv₀, Category.id_comp])
  let u₁ : (Δ[0] : SSet.{u}) ⟶ F := pullback.lift (SSet.const (f₁.app (op ⦋0⦌) t)) (𝟙 _)
    (by rw [SSet.const_comp, hv₁, Category.id_comp])
  let a₀ : Edge x y := Edge.mk (undercategoryVertexEdge x (f₀.app (op ⦋0⦌) t)).edge
    (undercategoryVertexEdge x (f₀.app (op ⦋0⦌) t)).src_eq
    ((undercategoryVertexEdge x (f₀.app (op ⦋0⦌) t)).tgt_eq.trans hv₀)
  let a₁ : Edge x y := Edge.mk (undercategoryVertexEdge x (f₁.app (op ⦋0⦌) t)).edge
    (undercategoryVertexEdge x (f₁.app (op ⦋0⦌) t)).src_eq
    ((undercategoryVertexEdge x (f₁.app (op ⦋0⦌) t)).tgt_eq.trans hv₁)
  have hConn : ∃ k : (Δ[1] : SSet.{u}) ⟶ F,
      stdSimplex.δ (1 : Fin 2) ≫ k = u₀ ∧ stdSimplex.δ (0 : Fin 2) ≫ k = u₁ := by
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ : ∃ σ : C _⦋2⦌,
        C.δ 2 σ = a₀.edge ∧ C.δ 0 σ = (Edge.id y).edge ∧ C.δ 1 σ = a₁.edge := by
      have hcomp : homMk a₀ ≫ homMk (Edge.id y) = homMk a₁ := by
        rw [HomotopyCategory.homMk_id, Category.comp_id]
        exact hEdge
      obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
      exact ⟨c.simplex, c.d₂, c.d₀, c.d₁⟩
    let g : simplicialJoin (Δ[0] : SSet.{u}) Δ[1] ⟶ C :=
      (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm σ
    have hσeq : SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ) = σ :=
      SSet.yonedaEquiv.apply_symm_apply σ
    have hgL : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ g = SSet.const x := by
      dsimp only [g]
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_naturality]
      have hfac : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by decide
      rw [hfac, op_comp, Functor.map_comp_apply]
      erw [hσeq]
      exact (congrArg (C.δ 1) hσ₂).trans a₀.src_eq
    let kUnder : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
      (simplicialUndercategoryHomEquiv _ Δ[1]).symm ⟨g, hgL⟩
    have hkProj : kUnder ≫ p = SSet.const y := by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      dsimp only [g]
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      have hc : (SSet.const y : (Δ[1] : SSet.{u}) ⟶ C) =
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const y := by
        rw [SSet.comp_const]
      rw [hc, ← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
      erw [hσeq]
      have hδ0 : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by decide
      rw [hδ0]
      exact hσ₀
    let k : (Δ[1] : SSet.{u}) ⟶ F :=
      pullback.lift kUnder (stdSimplex.isTerminalObj₀.from _)
        (hkProj.trans (SSet.comp_const _ y).symm)
    refine ⟨k, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        apply (simplicialUndercategoryHomEquiv _ Δ[0]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
        have hNat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
        have hId0 : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.{u}.map_id ⦋0⦌
        rw [hId0] at hNat
        dsimp only [g]
        rw [← Category.assoc]
        change (simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) ≫
          (simplicialJoinStdIso 0 (0 + 1)).hom) ≫ _ = _
        rw [hNat, Category.assoc]
        have hδ : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
            SimplexCategory.δ (2 : Fin 3) := by decide
        rw [hδ]
        have hσ2' : stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.yonedaEquiv.symm σ =
            (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryVertexEquiv _ (f₀.app (op ⦋0⦌) t)).val := by
          apply SSet.yonedaEquiv.injective
          rw [← SSet.yonedaEquiv_naturality, hσeq]
          exact hσ₂
        rw [hσ2', Iso.hom_inv_id_assoc]
        have hSym : (SSet.const (f₀.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u}) ⟶ _) =
            SSet.yonedaEquiv.symm (f₀.app (op ⦋0⦌) t) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
        rw [hSym]
        exact simplicialUndercategoryVertexEquiv_apply_val _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        apply (simplicialUndercategoryHomEquiv _ Δ[0]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
        have hNat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
        have hId0 : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.{u}.map_id ⦋0⦌
        rw [hId0] at hNat
        dsimp only [g]
        rw [← Category.assoc]
        change (simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ≫
          (simplicialJoinStdIso 0 (0 + 1)).hom) ≫ _ = _
        rw [hNat, Category.assoc]
        have hδ : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
            SimplexCategory.δ (1 : Fin 3) := by decide
        rw [hδ]
        have hσ1' : stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ SSet.yonedaEquiv.symm σ =
            (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryVertexEquiv _ (f₁.app (op ⦋0⦌) t)).val := by
          apply SSet.yonedaEquiv.injective
          rw [← SSet.yonedaEquiv_naturality, hσeq]
          exact hσ₁
        rw [hσ1', Iso.hom_inv_id_assoc]
        have hSym : (SSet.const (f₁.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u}) ⟶ _) =
            SSet.yonedaEquiv.symm (f₁.app (op ⦋0⦌) t) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
        rw [hSym]
        exact simplicialUndercategoryVertexEquiv_apply_val _ _
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Since `F` is a Kan complex, an edge `k : Δ[1] ⟶ F` extends directly to `coherentIso.{u} ⟶ F`!
  obtain ⟨k, hk₀, hk₁⟩ := hConn
  let eF : Edge (SSet.yonedaEquiv u₀) (SSet.yonedaEquiv u₁) :=
    Edge.mk (SSet.yonedaEquiv k)
      (by rw [delta_yonedaEquiv_local, hk₀])
      (by rw [delta_yonedaEquiv_local, hk₁])
  have : IsIso (homMk eF) :=
    (homotopyCategory_isGroupoid_of_kanComplex (X := F)).all_isIso _
  obtain ⟨hF, hhF₀, hhF₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
      (asIso (homMk eF))
  let h : coherentIso.{u} ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    hF ≫ pullback.fst p (SSet.const y)
  have hp_h : h ≫ p = SSet.const y := by
    dsimp only [h]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hh₀ : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ h =
      SSet.const (f₀.app (op ⦋0⦌) t) := by
    dsimp only [h]
    rw [← Category.assoc, SSet.const_comp, hhF₀]
    rw [← hom_stdSimplex_zero_eq_const u₀, pullback.lift_fst]
  have hh₁ : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ h =
      SSet.const (f₁.app (op ⦋0⦌) t) := by
    dsimp only [h]
    rw [← Category.assoc, SSet.const_comp, hhF₁]
    rw [← hom_stdSimplex_zero_eq_const u₁, pullback.lift_fst]
  obtain ⟨H, -, hF0, hF1⟩ :=
    exists_coherentCylinder_leftFibration_lifts_of_isInitial ht hp hf₀ hf₁ h hp_h hh₀ hh₁
  have : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H hF0 hF1)

/-! #### Section 4b: Coherent étale slice functor `etaleSliceFunctor`, essential surjectivity, and uniqueness transport -/

variable {X : SSet.{u + 1}}

/-- If `t` is final in `X`, then `sliceBaseOpVertex t` is initial in `(sliceBase X)ᵒᵖ`. -/
theorem isInitial_sliceBaseOpVertex_of_isFinal [X.Quasicategory] {t : X _⦋0⦌}
    (ht : IsFinal X t) : IsInitial (sliceBase X).op (sliceBaseOpVertex t) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have htOp : IsInitial X.op (opObjEquiv.symm t) :=
    LeanFormalizations.Quasicategories.isInitial_op_of_isFinal ht
  have : X.op.Quasicategory := quasicategory_op
  have : (L.obj X.op).Quasicategory := (quasicategory_ulift_iff X.op).2 inferInstance
  have hInitL : IsInitial (L.obj X.op) (ULift.up (opObjEquiv.symm t)) := by
    rw [LeanFormalizations.Quasicategories.isInitial_iff_boundary]
    intro n f hf0
    let uBd : L.obj (∂Δ[n + 1] : SSet.{u + 1}) ≅ (∂Δ[n + 1] : SSet.{u + 2}) :=
      NatIso.ofComponents (fun d ↦
        { hom := TypeCat.ofHom fun x ↦ ⟨(uliftStdIso.{u + 1, u + 2} ⦋n + 1⦌).hom.app d (ULift.up x.down.1),
            by
              rcases d with ⟨d⟩
              induction d using SimplexCategory.rec with | _ m =>
              rw [SSet.mem_boundary_iff_notMem_range]
              exact (SSet.mem_boundary_iff_notMem_range _).1 x.down.2⟩
          inv := TypeCat.ofHom fun x ↦ ULift.up ⟨((uliftStdIso.{u + 1, u + 2} ⦋n + 1⦌).inv.app d x.1).down,
            by
              rcases d with ⟨d⟩
              induction d using SimplexCategory.rec with | _ m =>
              rw [SSet.mem_boundary_iff_notMem_range]
              exact (SSet.mem_boundary_iff_notMem_range _).1 x.2⟩
          hom_inv_id := by ext ⟨⟨x, hx⟩⟩; apply ULift.ext; apply Subtype.ext; rfl
          inv_hom_id := by ext ⟨x, hx⟩; apply Subtype.ext; rfl }) (by
        intro d₁ d₂ α; ext ⟨⟨x, hx⟩⟩; apply Subtype.ext; rfl)
    have huBd_ι : uBd.hom ≫ (boundary (n + 1)).ι =
        L.map (boundary (n + 1)).ι ≫ (uliftStdIso.{u + 1, u + 2} ⦋n + 1⦌).hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨x, hx⟩⟩; rfl
    let f₀ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X.op :=
      fullyFaithfulSSetULift.{u + 1, u + 2}.preimage (uBd.hom ≫ f)
    have hf₀_map : L.map f₀ = uBd.hom ≫ f := fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage _
    have hf₀_0 : f₀.app (op ⦋0⦌) (boundaryFirstVertex n) = opObjEquiv.symm t := by
      have h1 := congrArg (fun φ : L.obj (∂Δ[n + 1] : SSet.{u + 1}) ⟶ L.obj X.op ↦
        (φ.app (op ⦋0⦌) (ULift.up (boundaryFirstVertex n))).down) hf₀_map
      exact h1.trans (congrArg ULift.down hf0)
    obtain ⟨g₀, hg₀⟩ := (LeanFormalizations.Quasicategories.isInitial_iff_boundary.1 htOp) n f₀ hf₀_0
    refine ⟨(uliftStdIso.{u + 1, u + 2} ⦋n + 1⦌).inv ≫ L.map g₀, ?_⟩
    apply (cancel_epi uBd.hom).1
    rw [← Category.assoc, huBd_ι, Category.assoc, Iso.hom_inv_id_assoc, ← L.map_comp, hg₀, hf₀_map]
  let eOp : L.obj X.op ≅ (sliceBase X).op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  exact IsFinal.map_iso hInitL (SSet.opFunctor.mapIso eOp)

private theorem exists_fiber_equivalence_sliceClassifier (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌) :
    ∃ e : (catInfinity.vertexEquiv ((sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι).app
        (op ⦋0⦌) (sliceBaseOpVertex U))).1 ⟶
        fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X),
      categoricalEquivalences e := by
  have hClass := classifiesCartesianFibration_sliceClassifier hX
  let χCat := sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι
  let s : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const U
  let sL : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X := SSet.const (ULift.up U)
  obtain ⟨f, hf⟩ := hClass.classifiesLarge.exists_fiber_equivalence sL
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let v := ambientOppositeVertex (sL ≫ oppositeOfClassifier χCat)
  have hvEq : v = catInfinity.vertexEquiv (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U)) := by
    have h1 : sL ≫ oppositeOfClassifier χCat =
        (SSet.const (opObjEquiv.symm (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U))) :
          (Δ[0] : SSet.{u + 2}) ⟶ (largeCatInfinity.{u}).op) ≫ catInfinity.oppositeIso.hom := by
      dsimp only [oppositeOfClassifier, sL]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change χCat.app (op ⦋0⦌) (SSet.opObjEquiv (SSet.yonedaEquiv
          (SSet.const (ULift.up U) ≫ opFunctorCompOpFunctorIso.inv.app (sliceBase X)))) =
        χCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
      exact congrArg (χCat.app (op ⦋0⦌)) (by rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
    dsimp only [v, ambientOppositeVertex]
    rw [h1, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg Opposite.unop (catInfinity.oppositeIso_vertex (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U)))
  let : v.1.Quasicategory := v.2
  let : (fixedTargetArrowFiber s).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have hPb : IsPullback (L.map (pullback.fst (targetEval X) s))
      (L.map (pullback.snd (targetEval X) s) ≫ (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
      (L.map (targetEval X)) sL :=
    ((IsPullback.of_hasPullback (targetEval X) s).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply ULift.ext; rfl)
  obtain ⟨g, hg⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective (f ≫ hPb.isoPullback.inv)
  have hgCat : categoricalEquivalences g :=
    categoricalEquivalences_of_ulift_local g (by
      rw [hg]
      exact categoricalEquivalences.comp_mem _ _
        (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f |>.1 hf)
        (categoricalEquivalences.of_isIso _))
  exact ⟨eqToHom (congrArg Subtype.val hvEq.symm) ≫ g,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hgCat⟩

/-- **Existence of the coherent étale slice functor `χ : Xᵒᵖ ⟶ (lTopEt)_{X/}`**
(HTT Remark 6.3.5.10). -/
theorem exists_etaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ χ : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})),
      χ ≫ simplicialUndercategoryProjection _ = sliceClassifier hX ∧
      ∀ (t : X _⦋0⦌), IsFinal X t →
        IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
          (χ.app (op ⦋0⦌) (sliceBaseOpVertex t)))) := by
  have := hX.quasicategory_ambient
  obtain ⟨t₀, ht₀⟩ := hX.connectivityAmbient.exists_isFinal
  let t₀' := sliceBaseOpVertex t₀
  have ht₀' : IsInitial (sliceBase X).op t₀' := isInitial_sliceBaseOpVertex_of_isFinal ht₀
  obtain ⟨e₁, he₁⟩ := exists_fiber_equivalence_sliceClassifier hX t₀
  have hcomp := categoricalEquivalences_targetEvalFiber_comparison hX t₀
  have hproj : categoricalEquivalences (simplicialOvercategoryProjection
      (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rw [SSet.rlp_monomorphisms]; exact
        (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t₀).1 ht₀)
  let C_t := catInfinity.vertexEquiv ((sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) t₀')
  have hC_t : IsInfinityTopos.{u, u + 1} C_t.1 :=
    (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ lTopEt.{u}.ι).app (op ⦋0⦌) t₀').2
  have := C_t.2
  have := (isInfinityTopos_targetEvalFiber hX t₀).quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  obtain ⟨e₁', he₁', -, -⟩ := exists_homotopyInverse' he₁
  obtain ⟨hcomp', hhcomp', -, -⟩ := exists_homotopyInverse' hcomp
  obtain ⟨hproj', hhproj', -, -⟩ := exists_homotopyInverse' hproj
  let F_t : X ⟶ C_t.1 := hproj' ≫ overcategoryToFixedTargetArrowFiber _ ≫ e₁'
  have hF_t_cat : categoricalEquivalences F_t :=
    categoricalEquivalences.comp_mem _ _ hhproj'
      (categoricalEquivalences.comp_mem _ _ hcomp he₁')
  have hF_t_et : IsEtaleLeftGeometricMorphism.{u, u + 1} F_t :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hX hC_t hF_t_cat
  have hF_t_inv : IsInverseImageFunctor F_t :=
    ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage hX hC_t F_t).1 hF_t_et).1
  let eLTop : Edge (lTopVertex (LTopStrict.of hX)) (lTopVertex (LTopStrict.of hC_t)) :=
    lTopEdge (X := LTopStrict.of hX) (Y := LTopStrict.of hC_t) hF_t_inv
  have hvEq : lTopVertex (LTopStrict.of hC_t) = ((sliceClassifier hX).app (op ⦋0⦌) t₀').1 := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    exact vertexEquiv_lTopVertex (LTopStrict.of hC_t)
  let eLTop' : Edge (lTopVertex (LTopStrict.of hX)) ((sliceClassifier hX).app (op ⦋0⦌) t₀').1 :=
    Edge.mk eLTop.edge eLTop.src_eq (eLTop.tgt_eq.trans hvEq)
  have heLTop'_mem : eLTop'.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
    rw [edge_mem_lTopEt_iff]
    refine (isEtaleLeftGeometricMorphism_lTopEdgeInverseImage_congr eLTop eLTop' rfl).1 ?_
    rw [lTopEdgeInverseImage_eq_lTopEdgeFunctor, lTopEdgeFunctor_lTopEdge]
    exact hF_t_et
  let eEt : Edge (etaleVertex hX) ((sliceClassifier hX).app (op ⦋0⦌) t₀') :=
    Edge.mk ⟨eLTop'.edge, heLTop'_mem⟩ (Subtype.ext eLTop'.src_eq) (Subtype.ext eLTop'.tgt_eq)
  have heEt_iso : IsIso (homMk eEt) := by
    rw [isIso_homMk_lTopEt_iff]
    have h1 : eEt.map lTopEt.{u}.ι = eLTop' := Edge.ext rfl
    rw [h1]
    have h2 : IsIso (homMk (eLTop'.map LTop.{u}.ι)) := by
      have h3 : (eLTop'.map LTop.{u}.ι).edge =
          SSet.yonedaEquiv (catInfinityEdgeOf (C := (LTopStrict.of hX).val)
            (D := (LTopStrict.of hC_t).val) F_t) := by
        let ce : CoherentNerveEdge (LTopStrict.of hX).val (LTopStrict.of hC_t).val :=
          ⟨SSet.yonedaEquiv.symm (eLTop.map LTop.{u}.ι).edge,
            by
              change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
                SSet.yonedaEquiv.symm (eLTop.map LTop.{u}.ι).edge)) = _
              rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, (eLTop.map LTop.{u}.ι).src_eq]
              exact vertexEquiv_lTopVertex _,
            by
              change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
                SSet.yonedaEquiv.symm (eLTop.map LTop.{u}.ι).edge)) = _
              rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, (eLTop.map LTop.{u}.ι).tgt_eq]
              exact vertexEquiv_lTopVertex _⟩
        have hSym := congrArg Subtype.val ((catInfinity.edgeEquiv (LTopStrict.of hX).val
          (LTopStrict.of hC_t).val).symm_apply_apply ce)
        have hFun : catInfinity.edgeEquiv (LTopStrict.of hX).val (LTopStrict.of hC_t).val ce = F_t :=
          lTopEdgeFunctor_lTopEdge hF_t_inv
        change (eLTop.map LTop.{u}.ι).edge =
          SSet.yonedaEquiv ((catInfinity.edgeEquiv (LTopStrict.of hX).val
            (LTopStrict.of hC_t).val).symm F_t).val
        rw [← hFun, hSym, Equiv.apply_symm_apply]
      have hIsoCat := (isIso_homMk_catInfinity_iff_categoricalEquivalences
        (C := (LTopStrict.of hX).val) (D := (LTopStrict.of hC_t).val) F_t).2 hF_t_cat
      have key {a b a' b' : (largeCatInfinity.{u}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
          (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
        obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
        obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
        obtain rfl := Edge.ext hk
        exact hi
      exact key (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf (C := (LTopStrict.of hX).val)
          (D := (LTopStrict.of hC_t).val) F_t))) (eLTop'.map LTop.{u}.ι) h3.symm hIsoCat
    exact (isIso_homMk_LTop_iff eLTop').2 h2
  -- Build the vertex `v₀` of `(lTopEt)_{vX/}` corresponding to `eEt`:
  let v₀ : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv _).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm eEt.edge, by
        rw [← Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_naturality]
        have h1 : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by decide
        rw [h1]
        have heq : SSet.yonedaEquiv (SSet.yonedaEquiv.symm eEt.edge) = eEt.edge :=
          Equiv.apply_symm_apply _ _
        erw [heq]
        exact eEt.src_eq⟩
  have hv₀_proj : (simplicialUndercategoryProjection _).app (op ⦋0⦌) v₀ =
      (sliceClassifier hX).app (op ⦋0⦌) t₀' := by
    have h1 := (undercategoryVertexEdge (etaleVertex hX) v₀).tgt_eq
    have hEdge : (undercategoryVertexEdge (etaleVertex hX) v₀).edge = eEt.edge := by
      dsimp only [undercategoryVertexEdge, v₀]
      simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]; rfl
    have h2 : (lTopEt.{u} : SSet.{u + 2}).δ 0 eEt.edge =
        (simplicialUndercategoryProjection _).app (op ⦋0⦌) v₀ := by
      rw [← hEdge]; exact h1
    exact h2.symm.trans eEt.tgt_eq
  obtain ⟨χ, hχ_proj, hχ_t₀⟩ := exists_leftFibration_lift_of_isInitial ht₀'
    (isLeftFibration_simplicialUndercategoryProjection _) (sliceClassifier hX) v₀ hv₀_proj
  refine ⟨χ, hχ_proj, fun t ht ↦ ?_⟩
  let t' : (sliceBase X).op _⦋0⦌ := sliceBaseOpVertex t
  have ht' : IsInitial (sliceBase X).op t' :=
    isInitial_sliceBaseOpVertex_of_isFinal ht
  have : (sliceBase X).op.Quasicategory := by
    have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
    exact quasicategory_op
  obtain ⟨e_tt₀, he_tt₀_iso⟩ : ∃ e : Edge t₀' t', IsIso (homMk e) := by
    obtain ⟨hInit0⟩ := ((SimplicialMap.isHInitial_iff_isInitial t₀').2 ht₀').isInitial_homotopyCategory
    obtain ⟨hInit1⟩ := ((SimplicialMap.isHInitial_iff_isInitial t').2 ht').isInitial_homotopyCategory
    let iso := hInit0.uniqueUpToIso hInit1
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
    exact ⟨e, he.symm ▸ inferInstance⟩
  have hIsoBase : IsIso (homMk ((e_tt₀.map (sliceClassifier hX)))) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory (sliceClassifier hX)).map (homMk e_tt₀)))
  -- The image `e_tt₀.map χ` is a 1-simplex of `(lTopEt)_{vX/}`, i.e. a 2-simplex in `lTopEt`
  -- witnessing `edge(χ t₀') ≫ (e_tt₀.map sliceClassifier) = edge(χ t')`!
  let e_u := e_tt₀.map χ
  let τ : (lTopEt.{u} : SSet.{u + 2}) _⦋2⦌ :=
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫
      (simplicialUndercategoryHomEquiv _ Δ[1] (SSet.yonedaEquiv.symm e_u.edge)).val)
  have hδ₂ : (lTopEt.{u} : SSet.{u + 2}).δ 2 τ =
      (undercategoryVertexEdge (etaleVertex hX) (χ.app (op ⦋0⦌) t₀')).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) :=
      stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0] at hNat
    have hδ : stdSimplex.δ (2 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
      congrArg stdSimplex.map (by decide)
    rw [hδ]
    have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [hNat', Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_u.edge =
        SSet.yonedaEquiv.symm (χ.app (op ⦋0⦌) t₀') := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_u.src_eq
    rw [hsrc, ← simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hδ₁ : (lTopEt.{u} : SSet.{u + 2}).δ 1 τ =
      (undercategoryVertexEdge (etaleVertex hX) (χ.app (op ⦋0⦌) (sliceBaseOpVertex t))).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) :=
      stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0] at hNat
    have hδ : stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
      congrArg stdSimplex.map (by decide)
    rw [hδ]
    have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [hNat', Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_u.edge =
        SSet.yonedaEquiv.symm (χ.app (op ⦋0⦌) (sliceBaseOpVertex t)) := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_u.tgt_eq
    rw [htgt, ← simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hδ₀ : (lTopEt.{u} : SSet.{u + 2}).δ 0 τ = (e_tt₀.map (sliceClassifier hX)).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [h0, ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    change ((simplicialUndercategoryProjection _).app (op ⦋1⦌) (χ.app (op ⦋1⦌) e_tt₀.edge)) = _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hχ_proj (op ⦋1⦌)) e_tt₀.edge
  have hp0 : (simplicialUndercategoryProjection _).app (op ⦋0⦌) (χ.app (op ⦋0⦌) t₀') =
      (sliceClassifier hX).app (op ⦋0⦌) t₀' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hχ_proj (op ⦋0⦌)) t₀'
  have hp1 : (simplicialUndercategoryProjection _).app (op ⦋0⦌) (χ.app (op ⦋0⦌) t') =
      (sliceClassifier hX).app (op ⦋0⦌) t' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hχ_proj (op ⦋0⦌)) t'
  let a0 := Edge.mk (undercategoryVertexEdge (etaleVertex hX) (χ.app (op ⦋0⦌) t₀')).edge
    (undercategoryVertexEdge _ _).src_eq ((undercategoryVertexEdge _ _).tgt_eq.trans hp0)
  let a1 := Edge.mk (undercategoryVertexEdge (etaleVertex hX) (χ.app (op ⦋0⦌) t')).edge
    (undercategoryVertexEdge _ _).src_eq ((undercategoryVertexEdge _ _).tgt_eq.trans hp1)
  have hcomp : Edge.CompStruct a0 (e_tt₀.map (sliceClassifier hX)) a1 := ⟨τ, hδ₂, hδ₀, hδ₁⟩
  have ha0_iso : IsIso (homMk a0) := by
    have hEdge0 : a0.edge = eEt.edge := by
      change (undercategoryVertexEdge (etaleVertex hX) (χ.app (op ⦋0⦌) t₀')).edge = eEt.edge
      rw [hχ_t₀]
      dsimp only [undercategoryVertexEdge, v₀]
      simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]; rfl
    have key {a b a' b' : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
        (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
      obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
      obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
      obtain rfl := Edge.ext hk
      exact hi
    exact key eEt a0 hEdge0.symm heEt_iso
  have ha1_iso : IsIso (homMk a1) := by
    rw [← HomotopyCategory.homMk_comp_homMk hcomp]
    infer_instance
  have key {a b a' b' : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
      (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
    obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
    obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
    obtain rfl := Edge.ext hk
    exact hi
  exact key a1 _ rfl ha1_iso

/-- **The coherent étale slice functor `χ : Xᵒᵖ ⟶ (lTopEt)_{X/}` of HTT Remark 6.3.5.10.**
Lifts the étale slice classifier `sliceClassifier hX : Xᵒᵖ ⟶ lTopEt` canonically along the
left fibration `(lTopEt)_{X/} ⟶ lTopEt`, sending every final object `t` of `X` to an equivalence
`X ≃ X_{/t}` and every object `U` of `X` to the slice geometric morphism `π_U^* : X ⟶ X_{/U}`. -/
@[expose] def etaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) :=
  (exists_etaleSliceFunctor hX).choose

/-- `etaleSliceFunctor hX` strictly lifts `sliceClassifier hX` along `(lTopEt)_{X/} ⟶ lTopEt`. -/
theorem etaleSliceFunctor_comp_projection (hX : IsInfinityTopos.{u, u + 1} X) :
    etaleSliceFunctor hX ≫ simplicialUndercategoryProjection _ = sliceClassifier hX :=
  (exists_etaleSliceFunctor hX).choose_spec.1

/-- At every final object `t` of `X`, the structure map `X ⟶ χ₀(t)` of `etaleSliceFunctor hX`
is an equivalence in `lTopEt`. -/
theorem etaleSliceFunctor_at_final_isIso (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌}
    (ht : IsFinal X t) :
    IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      ((etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex t)))) :=
  (exists_etaleSliceFunctor hX).choose_spec.2 t ht

/-- **Autoequivalence of `C_{x/}` induced by an equivalence `b : x ≃ x` in `C`**
(Yonoha `#3891#issuecomment-8026229724` (2)). Precomposes the structure map `x ⟶ y` by `b`
strictly over `C`, via the two trivial Kan fibrations `C_{k/} ⟶ C_{x/}` of a coherent isomorphism
`k : coherentIso ⟶ C` representing `b`. -/
theorem exists_undercategoryAutoequiv_of_isIso {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}
    (b : Edge x x) [hb : IsIso (homMk b)] :
    ∃ (Φ : simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
        simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (hΦ : Φ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _),
      categoricalEquivalences Φ ∧
      ∀ v : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
        homMk (Edge.mk (undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).edge
            (undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).src_eq
            ((undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).tgt_eq.trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) v))) =
          homMk b ≫ homMk (undercategoryVertexEdge x v) := by
  obtain ⟨k, hk₀, hk₁, hkEdge⟩ : ∃ (k : coherentIso.{u} ⟶ C)
      (hk₀ : k.app (op ⦋0⦌) coherentIso.x₀ = x)
      (hk₁ : k.app (op ⦋0⦌) coherentIso.x₁ = x),
      homMk (Edge.mk (k.app (op ⦋1⦌) coherentIso.hom.edge)
        ((coherentIso.hom.map k).src_eq.trans hk₀)
        ((coherentIso.hom.map k).tgt_eq.trans hk₁)) = homMk b := by
    have : coherentIso.{u}.KanComplex := coherentIso_kanComplex
    have hMem : b.edge ∈ (equivalenceCore C).obj (op ⦋1⦌) :=
      (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk b).2 hb
    have : (equivalenceCore C : SSet.{u}).KanComplex := equivalenceCore_kanComplex C
    let bCore : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore C : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨b.edge, hMem⟩
    have hAnod : anodyneExtensions (SSet.yonedaEquiv.symm coherentIso.hom.edge :
        (Δ[1] : SSet.{u}) ⟶ coherentIso.{u}) :=
      anodyneExtensions_coherentIso_forwardEdge
    have hSq : CommSq bCore (SSet.yonedaEquiv.symm coherentIso.hom.edge :
        (Δ[1] : SSet.{u}) ⟶ coherentIso.{u}) (terminal.from _) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    have hFibTerm : fibrations SSet.{u} (terminal.from (equivalenceCore C : SSet.{u})) :=
      (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance
    obtain ⟨l⟩ := ((hAnod (terminal.from _) hFibTerm).sq_hasLift hSq).exists_lift
    let k : coherentIso.{u} ⟶ C := l.l ≫ (equivalenceCore C).ι
    have hk_hom : k.app (op ⦋1⦌) coherentIso.hom.edge = b.edge := by
      have h1 := congrArg SSet.yonedaEquiv (congrArg (· ≫ (equivalenceCore C).ι) l.fac_left)
      rw [Category.assoc] at h1
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ k) =
        SSet.yonedaEquiv (bCore ≫ (equivalenceCore C).ι) at h1
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at h1
      exact h1
    have hk₀ : k.app (op ⦋0⦌) coherentIso.x₀ = x := by
      rw [← (coherentIso.hom.map k).src_eq]
      change C.δ 1 (k.app (op ⦋1⦌) coherentIso.hom.edge) = x
      rw [hk_hom]
      exact b.src_eq
    have hk₁ : k.app (op ⦋0⦌) coherentIso.x₁ = x := by
      rw [← (coherentIso.hom.map k).tgt_eq]
      change C.δ 0 (k.app (op ⦋1⦌) coherentIso.hom.edge) = x
      rw [hk_hom]
      exact b.tgt_eq
    refine ⟨k, hk₀, hk₁, ?_⟩
    exact congrArg homMk (Edge.ext hk_hom)
  -- Now BOTH `const x₀ : Δ[0] ↪ coherentIso` and `const x₁ : Δ[0] ↪ coherentIso` are right anodyne
  -- (since `coherentIso` is a contractible Kan complex, hence every vertex is final)!
  have hRightAnod (v : coherentIso.{u} _⦋0⦌) :
      IsRightAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) := by
    have hvFinal : IsFinal coherentIso.{u} v := by
      have hTerm : Nonempty (IsTerminal (v.obj 0)) :=
        ⟨IsTerminal.ofUniqueHom (fun w ↦ walkingIsoHom w (v.obj 0))
          (fun _ _ ↦ Subsingleton.elim _ _)⟩
      have hv : v = nerveEquiv.symm (v.obj 0) := by
        apply ComposableArrows.ext₀; rfl
      rw [hv]
      exact (isFinal_nerve_iff_nonempty_isTerminal (v.obj 0)).2 hTerm
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).2 hvFinal.rightAnodyneExtensions_point
  have htriv₀ : trivialKanFibrations
      (simplicialUndercategoryChange (r := (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ k)
        k (SSet.const coherentIso.x₀) (𝟙 C) (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict _ (hRightAnod coherentIso.x₀) k
  have htriv₁ : trivialKanFibrations
      (simplicialUndercategoryChange (r := (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ k)
        k (SSet.const coherentIso.x₁) (𝟙 C) (by simp)) :=
    trivialKanFibrations_simplicialUndercategoryRestrict _ (hRightAnod coherentIso.x₁) k
  have hk₀' : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ k = SSet.const x := by
    rw [SSet.const_comp, hk₀]
  have hk₁' : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ k = SSet.const x := by
    rw [SSet.const_comp, hk₁]
  let r₀ : simplicialUndercategory k ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    simplicialUndercategoryChange (r := (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ k)
      k (SSet.const coherentIso.x₀) (𝟙 C) (by simp) ≫
      eqToHom (congrArg simplicialUndercategory hk₀')
  let r₁ : simplicialUndercategory k ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    simplicialUndercategoryChange (r := (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ k)
      k (SSet.const coherentIso.x₁) (𝟙 C) (by simp) ≫
      eqToHom (congrArg simplicialUndercategory hk₁')
  have hr₀_triv : trivialKanFibrations r₀ :=
    trivialKanFibrations.comp_mem _ _ htriv₀ (trivialKanFibrations.of_isIso _)
  have hr₁_triv : trivialKanFibrations r₁ :=
    trivialKanFibrations.comp_mem _ _ htriv₁ (trivialKanFibrations.of_isIso _)
  have hr₀_proj : r₀ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection k := by
    dsimp only [r₀]
    have key : ∀ (q : (Δ[0] : SSet.{u}) ⟶ C) (hq : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ k = q),
        eqToHom (congrArg simplicialUndercategory hq) ≫ simplicialUndercategoryProjection q =
          simplicialUndercategoryProjection _ := by
      rintro q rfl; rw [eqToHom_refl, Category.id_comp]
    rw [Category.assoc, key _ hk₀', simplicialUndercategoryChange_projection, Category.comp_id]
  have hr₁_proj : r₁ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection k := by
    dsimp only [r₁]
    have key : ∀ (q : (Δ[0] : SSet.{u}) ⟶ C) (hq : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ k = q),
        eqToHom (congrArg simplicialUndercategory hq) ≫ simplicialUndercategoryProjection q =
          simplicialUndercategoryProjection _ := by
      rintro q rfl; rw [eqToHom_refl, Category.id_comp]
    rw [Category.assoc, key _ hk₁', simplicialUndercategoryChange_projection, Category.comp_id]
  have hSqSec : CommSq (initial.to (simplicialUndercategory k))
      (initial.to (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) r₁ (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  have hRlp₁ : (monomorphisms SSet.{u}).rlp r₁ := by rw [SSet.rlp_monomorphisms]; exact hr₁_triv
  obtain ⟨ls⟩ := ((hRlp₁ (initial.to _) inferInstance).sq_hasLift hSqSec).exists_lift
  let s₁ := ls.l
  have hs₁ : s₁ ≫ r₁ = 𝟙 _ := ls.fac_right
  let Φ := s₁ ≫ r₀
  have hΦ_proj : Φ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _ := by
    dsimp only [Φ]
    rw [Category.assoc, hr₀_proj, ← hr₁_proj, ← Category.assoc, hs₁, Category.id_comp]
  have hr₀_cat : categoricalEquivalences r₀ :=
    categoricalEquivalence_of_rlp_monomorphisms (by rw [SSet.rlp_monomorphisms]; exact hr₀_triv)
  have hr₁_cat : categoricalEquivalences r₁ :=
    categoricalEquivalence_of_rlp_monomorphisms hRlp₁
  have hs₁_cat : categoricalEquivalences s₁ :=
    categoricalEquivalences.of_postcomp _ r₁ hr₁_cat
      (by rw [hs₁]; exact categoricalEquivalences.id_mem _)
  have hΦ_cat : categoricalEquivalences Φ := categoricalEquivalences.comp_mem _ _ hs₁_cat hr₀_cat
  refine ⟨Φ, hΦ_proj, hΦ_cat, fun v ↦ ?_⟩
  let u : (simplicialUndercategory k) _⦋0⦌ := s₁.app (op ⦋0⦌) v
  let g_k : simplicialJoin coherentIso.{u} (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialUndercategoryVertexEquiv k u).val
  have hChange_val (pt : coherentIso.{u} _⦋0⦌) (hpt : (SSet.const pt : (Δ[0] : SSet.{u}) ⟶ _) ≫ k = SSet.const x)
      (w : (simplicialUndercategory k) _⦋0⦌) :
      (simplicialUndercategoryVertexEquiv (SSet.const x)
        ((simplicialUndercategoryChange (r := (SSet.const pt : (Δ[0] : SSet.{u}) ⟶ _) ≫ k)
          k (SSet.const pt) (𝟙 C) (by simp) ≫
          eqToHom (congrArg simplicialUndercategory hpt)).app (op ⦋0⦌) w)).val =
        simplicialJoinBifunctor.map ((SSet.const pt : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialUndercategoryVertexEquiv k w).val := by
    have key : ∀ (q : (Δ[0] : SSet.{u}) ⟶ C) (hq : (SSet.const pt : (Δ[0] : SSet.{u}) ⟶ _) ≫ k = q),
        (simplicialUndercategoryVertexEquiv q
          ((simplicialUndercategoryChange (r := (SSet.const pt : (Δ[0] : SSet.{u}) ⟶ _) ≫ k)
            k (SSet.const pt) (𝟙 C) (by simp) ≫
            eqToHom (congrArg simplicialUndercategory hq)).app (op ⦋0⦌) w)).val =
          simplicialJoinBifunctor.map ((SSet.const pt : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 Δ[0]) ≫
            (simplicialUndercategoryVertexEquiv k w).val := by
      rintro q rfl
      rw [eqToHom_refl, Category.comp_id, simplicialUndercategoryVertexEquiv_apply_val,
        ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change, Category.comp_id,
        simplicialUndercategoryVertexEquiv_apply_val]
    exact key _ hpt
  have hr₀_u : (simplicialUndercategoryVertexEquiv (SSet.const x) (Φ.app (op ⦋0⦌) v)).val =
      simplicialJoinBifunctor.map ((SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 Δ[0]) ≫ g_k :=
    hChange_val coherentIso.x₀ hk₀' u
  have hr₁_u : (simplicialUndercategoryVertexEquiv (SSet.const x) v).val =
      simplicialJoinBifunctor.map ((SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 Δ[0]) ≫ g_k := by
    have hv : r₁.app (op ⦋0⦌) u = v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ (op ⦋0⦌)) v
    rw [← hv]
    exact hChange_val coherentIso.x₁ hk₁' u
  -- Restrict `g_k : coherentIso ★ Δ[0] ⟶ C` along `forwardEdge : Δ[1] ⟶ coherentIso` to get a 2-simplex!
  let fwd : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let τ : C _⦋2⦌ := SSet.yonedaEquiv ((simplicialJoinStdIso 1 0).inv ≫
    simplicialJoinBifunctor.map (fwd ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ g_k)
  have hδ₂ : C.δ 2 τ = k.app (op ⦋1⦌) coherentIso.hom.edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [h2, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      (simplicialUndercategoryVertexEquiv k u).property, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  have hδ₀ : C.δ 0 τ = (undercategoryVertexEdge x v).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.{u}.map_id ⦋0⦌
    rw [hId0] at hNat
    have h0 : stdSimplex.δ (0 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) :=
      congrArg stdSimplex.map (by decide)
    rw [h0]
    have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) ≫
        (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [hNat', Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp]
    have hprod : (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (fwd ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 (Δ[0] : SSet.{u}) := by
      apply Prod.ext
      · change stdSimplex.δ (0 : Fin 2) ≫ fwd = SSet.const coherentIso.x₁
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
        exact coherentIso.hom.tgt_eq
      · exact Category.id_comp _
    rw [hprod, ← hr₁_u]
    rfl
  have hδ₁ : C.δ 1 τ = (undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.{u}.map_id ⦋0⦌
    rw [hId0] at hNat
    have h1 : stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) :=
      congrArg stdSimplex.map (by decide)
    rw [h1]
    have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) ≫
        (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [hNat', Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp]
    have hprod : (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (fwd ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 (Δ[0] : SSet.{u}) := by
      apply Prod.ext
      · change stdSimplex.δ (1 : Fin 2) ≫ fwd = SSet.const coherentIso.x₀
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
        exact coherentIso.hom.src_eq
      · exact Category.id_comp _
    rw [hprod, ← hr₀_u]
    rfl
  let ek : Edge x x := Edge.mk (k.app (op ⦋1⦌) coherentIso.hom.edge)
    ((coherentIso.hom.map k).src_eq.trans hk₀)
    ((coherentIso.hom.map k).tgt_eq.trans hk₁)
  let evPhi : Edge x ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v) :=
    Edge.mk (undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).edge
      (undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).src_eq
      ((undercategoryVertexEdge x (Φ.app (op ⦋0⦌) v)).tgt_eq.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ_proj (op ⦋0⦌)) v))
  have hComp : Edge.CompStruct ek (undercategoryVertexEdge x v) evPhi := ⟨τ, hδ₂, hδ₀, hδ₁⟩
  rw [← hkEdge]
  exact (HomotopyCategory.homMk_comp_homMk hComp).symm

/-- **Base-twisted uniqueness transport to arbitrary supplied slice lifts**
(Yonoha `#3891#issuecomment-8026229724` (2)).
Let `χ' : (sliceBase X)ᵒᵖ ⟶ (lTopEt)_{X/}` be ANY functor such that:
1. its underlying functor `χ'₀ := χ' ≫ proj` into `lTopEt` classifies `targetEval X : Fun(Δ¹, X) ⟶ X`;
2. at a final object `t` of `X`, the structure map `X ⟶ χ'₀(t)` is an equivalence in `lTopEt`.

Then there exists a base-change autoequivalence `Φ : (lTopEt)_{X/} ⟶ (lTopEt)_{X/}` over `lTopEt`
(induced by precomposing structure maps with an autoequivalence `b : X ≃ X`) such that
`AreHomotopic χ' (etaleSliceFunctor hX ≫ Φ)`.
In particular, full faithfulness, essential surjectivity, and categorical equivalence of `χ'`
follow unconditionally from those of `etaleSliceFunctor hX`. -/
theorem exists_baseTwist_areHomotopic_of_sliceLift (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    ∃ Φ : simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) ⟶
      simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})),
      Φ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _ ∧
      categoricalEquivalences Φ ∧
      AreHomotopic χ' (etaleSliceFunctor hX ≫ Φ) := by
  have := hX.quasicategory_ambient
  let p := simplicialUndercategoryProjection (SSet.const (etaleVertex hX) :
    (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))
  have hp : IsLeftFibration p := isLeftFibration_simplicialUndercategoryProjection _
  have : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  -- Step 1: Classifier uniqueness gives a coherent cylinder `H₀ : (sliceBase X)ᵒᵖ ⊗ coherentIso ⟶ lTopEt`
  -- from `χ' ≫ p` to `sliceClassifier hX`.
  have hHomBase : AreHomotopic (χ' ≫ p) (sliceClassifier hX) :=
    areHomotopic_sliceClassifier_of_classifies hX hClass
  obtain ⟨H₀, hH₀_0, hH₀_1⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomBase)
  -- Step 2: Lift `H₀` along the left fibration `p` starting at `χ'` via left-anodyne
  -- `lift (𝟙 K) (const coherentIso.x₀) : K ⟶ K ⊗ coherentIso`!
  let K := (sliceBase X).op
  let ι₀K : K ⟶ K ⊗ coherentIso.{u + 2} := lift (𝟙 K) (SSet.const coherentIso.x₀)
  have hι₀_anod : leftAnodyneExtensions ι₀K := by
    have hx₀_init : IsInitial coherentIso.{u + 2} coherentIso.x₀ := by
      have hInit : Nonempty (Limits.IsInitial (coherentIso.x₀.{u + 2}.obj 0)) :=
        ⟨Limits.IsInitial.ofUniqueHom (fun w ↦ walkingIsoHom (coherentIso.x₀.{u + 2}.obj 0) w)
          (fun _ _ ↦ Subsingleton.elim _ _)⟩
      have hv : coherentIso.x₀.{u + 2} = nerveEquiv.symm (coherentIso.x₀.{u + 2}.obj 0) := by
        apply ComposableArrows.ext₀; rfl
      rw [hv]
      exact (isInitial_nerve_iff_nonempty_isInitial _).2 hInit
    have hLeft : leftAnodyneExtensions (SSet.const coherentIso.x₀ :
        (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2}) := hx₀_init.leftAnodyneExtensions_point
    have hWhisker : leftAnodyneExtensions (K ◁ (SSet.const coherentIso.x₀ :
        (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2})) := by
      have hRight : leftAnodyneExtensions ((SSet.const coherentIso.x₀ :
          (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2}) ▷ K) := by
        let sq := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SSet)
          (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2})
          (initial.to K) initialIsInitial
        change leftFibrations.llp _
        refine (leftFibrations.llp.arrow_mk_iso_iff ?_).1
          (leftAnodyneExtensions_cartesianPushoutProduct hLeft sq.flipTensor)
        exact Arrow.isoMk (Iso.refl _) (β_ _ _)
      intro A B q hq
      have hIso : Arrow.mk (K ◁ (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2})) ≅
          Arrow.mk ((SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2}) ▷ K) :=
        Arrow.isoMk (β_ K Δ[0]) (β_ K coherentIso.{u + 2}) (by
          apply CartesianMonoidalCategory.hom_ext <;> simp)
      rw [HasLiftingProperty.iff_of_arrow_iso_left hIso]
      exact hRight q hq
    have hEq : ι₀K = lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        (K ◁ (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀K, SSet.comp_const]
    have hIso0 : IsIso (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) := by
      refine ⟨fst K Δ[0], ?_, ?_⟩
      · simp
      · apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    intro A B q hq
    have : HasLiftingProperty (K ◁ (SSet.const coherentIso.x₀ :
        (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2})) q := hWhisker q hq
    infer_instance
  have hSqLift : CommSq χ' ι₀K p H₀ := ⟨hH₀_0.symm⟩
  obtain ⟨lH⟩ := ((hι₀_anod p ((isLeftFibration_iff_leftFibrations p).1 hp)).sq_hasLift hSqLift).exists_lift
  let H := lH.l
  let χ₁ : K ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) :=
    lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ H
  have hHomχ'χ₁ : AreHomotopic χ' χ₁ :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H lH.fac_left rfl)
  have hχ₁_proj : χ₁ ≫ p = sliceClassifier hX := by
    dsimp only [χ₁]; rw [Category.assoc, lH.fac_right, hH₀_1]
  -- Step 3: At `t' = sliceBaseOpVertex t`, BOTH `χ₁(t')` and `etaleSliceFunctor hX (t')` are
  -- equivalences `vX ≃ (sliceClassifier hX)(t')` in `lTopEt`, so they differ by an autoequivalence
  -- `b : vX ≃ vX`!
  let t' := sliceBaseOpVertex t
  have ht' : IsInitial K t' := isInitial_sliceBaseOpVertex_of_isFinal ht
  have hχ₁_iso : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX) (χ₁.app (op ⦋0⦌) t'))) := by
    -- `H` at `t'` gives an equivalence `χ'(t') ≃ χ₁(t')` in `(lTopEt)_{vX/}`, so its image in
    -- `lTopEt` gives a 2-simplex `edge(χ' t') ≫ iso = edge(χ₁ t')`!
    let eH : (Δ[1] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) :=
      lift (SSet.const t') (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H
    have hE_src : (simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))).δ 1 (SSet.yonedaEquiv eH) =
        χ'.app (op ⦋0⦌) t' := by
      rw [delta_yonedaEquiv_local]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ eH = SSet.const (χ'.app (op ⦋0⦌) t') := by
        dsimp only [eH]
        rw [← Category.assoc]
        have hpt : stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const t') (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
            SSet.const t' ≫ ι₀K := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [ι₀K, Category.assoc, lift_fst, SSet.comp_const]; exact (Category.comp_id _).symm
          · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
            exact coherentIso.hom.src_eq
        rw [hpt, Category.assoc, lH.fac_left, SSet.const_comp]
      rw [h1, SSet.yonedaEquiv_const]
    have hE_tgt : (simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))).δ 0 (SSet.yonedaEquiv eH) =
        χ₁.app (op ⦋0⦌) t' := by
      rw [delta_yonedaEquiv_local]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ eH = SSet.const (χ₁.app (op ⦋0⦌) t') := by
        dsimp only [eH, χ₁]
        rw [← Category.assoc]
        have hpt : stdSimplex.δ (0 : Fin 2) ≫
            lift (SSet.const t') (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
            SSet.const t' ≫ lift (𝟙 K) (SSet.const coherentIso.x₁) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, SSet.comp_const]; exact (Category.comp_id _).symm
          · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const]
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
            exact coherentIso.hom.tgt_eq
        rw [hpt, Category.assoc, SSet.const_comp]
      rw [h0, SSet.yonedaEquiv_const]
    have hBaseIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (eH ≫ p)))) := by
      let m : coherentIso.{u + 2} ⟶ (lTopEt.{u} : SSet.{u + 2}) :=
        lift (SSet.const t') (𝟙 coherentIso.{u + 2}) ≫ H₀
      have hm : SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ m = eH ≫ p := by
        dsimp only [m, eH]
        rw [Category.assoc, lH.fac_right, ← Category.assoc]
        congr 1
      have : coherentIso.{u + 2}.KanComplex := coherentIso_kanComplex
      have : IsIso (homMk coherentIso.hom) :=
        (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{u + 2})).all_isIso _
      have hImg : IsIso (homMk (coherentIso.hom.map m)) :=
        inferInstanceAs (IsIso ((mapHomotopyCategory m).map (homMk coherentIso.hom)))
      have key {a b a' b' : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
          (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
        obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
        obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
        obtain rfl := Edge.ext hk
        exact hi
      exact key (coherentIso.hom.map m) (Edge.mk' (SSet.yonedaEquiv (eH ≫ p)))
        (by
          change m.app (op ⦋1⦌) coherentIso.hom.edge = SSet.yonedaEquiv (eH ≫ p)
          rw [← hm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
        hImg
    -- Extract the 2-simplex in `lTopEt` underlying `eH`:
    let τ : (lTopEt.{u} : SSet.{u + 2}) _⦋2⦌ :=
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫
        (simplicialUndercategoryHomEquiv _ Δ[1] eH).val)
    have hδ₂ : (lTopEt.{u} : SSet.{u + 2}).δ 2 τ =
        (undercategoryVertexEdge (etaleVertex hX) (χ'.app (op ⦋0⦌) t')).edge := by
      rw [delta_yonedaEquiv_local, ← Category.assoc]
      have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
      have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) :=
        stdSimplex.{u + 2}.map_id ⦋0⦌
      rw [hId0] at hNat
      have hδ : stdSimplex.δ (2 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
        congrArg stdSimplex.map (by decide)
      rw [hδ]
      have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) ≫
          (simplicialJoinStdIso 0 1).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
      rw [hNat', Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eH = SSet.yonedaEquiv.symm (χ'.app (op ⦋0⦌) t') := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
        exact hE_src
      rw [hsrc, ← simplicialUndercategoryVertexEquiv_apply_val]
      rfl
    have hδ₁ : (lTopEt.{u} : SSet.{u + 2}).δ 1 τ =
        (undercategoryVertexEdge (etaleVertex hX) (χ₁.app (op ⦋0⦌) t')).edge := by
      rw [delta_yonedaEquiv_local, ← Category.assoc]
      have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
      have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) :=
        stdSimplex.{u + 2}.map_id ⦋0⦌
      rw [hId0] at hNat
      have hδ : stdSimplex.δ (1 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
        congrArg stdSimplex.map (by decide)
      rw [hδ]
      have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) ≫
          (simplicialJoinStdIso 0 1).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
      rw [hNat', Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ eH = SSet.yonedaEquiv.symm (χ₁.app (op ⦋0⦌) t') := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
        exact hE_tgt
      rw [htgt, ← simplicialUndercategoryVertexEquiv_apply_val]
      rfl
    have hδ₀ : (lTopEt.{u} : SSet.{u + 2}).δ 0 τ = SSet.yonedaEquiv (eH ≫ p) := by
      rw [delta_yonedaEquiv_local, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by decide)
      rw [h0, ← simplicialUndercategoryProjection_homEquiv]
    have hB_src : (lTopEt.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (eH ≫ p)) =
        p.app (op ⦋0⦌) (χ'.app (op ⦋0⦌) t') := by
      rw [← hδ₀]
      have h0 := SSet.δ_comp_δ_apply (S := (lTopEt.{u} : SSet.{u + 2})) (i := (0 : Fin 2)) (j := 1)
        (by decide) τ
      exact h0.symm.trans (by
        rw [show (Fin.succ 1 : Fin 3) = 2 by decide, hδ₂]; exact (undercategoryVertexEdge _ _).tgt_eq)
    have hB_tgt : (lTopEt.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (eH ≫ p)) =
        p.app (op ⦋0⦌) (χ₁.app (op ⦋0⦌) t') := by
      rw [← hδ₀]
      have h0 := SSet.δ_comp_δ_apply (S := (lTopEt.{u} : SSet.{u + 2})) (i := (0 : Fin 2)) (j := 0)
        (by decide) τ
      exact h0.symm.trans (by
        rw [show (Fin.succ 0 : Fin 3) = 1 by decide, hδ₁]; exact (undercategoryVertexEdge _ _).tgt_eq)
    let eB := Edge.mk (SSet.yonedaEquiv (eH ≫ p)) hB_src hB_tgt
    have : IsIso (homMk eB) := by
      have key {a b a' b' : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
          (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
        obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
        obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
        obtain rfl := Edge.ext hk
        exact hi
      exact key (Edge.mk' (SSet.yonedaEquiv (eH ≫ p))) eB rfl hBaseIso
    have hComp : Edge.CompStruct (undercategoryVertexEdge (etaleVertex hX) (χ'.app (op ⦋0⦌) t'))
        eB (undercategoryVertexEdge (etaleVertex hX) (χ₁.app (op ⦋0⦌) t')) :=
      ⟨τ, hδ₂, hδ₀, hδ₁⟩
    rw [← HomotopyCategory.homMk_comp_homMk hComp]
    infer_instance
  let y := (sliceClassifier hX).app (op ⦋0⦌) t'
  have hp0 : p.app (op ⦋0⦌) ((etaleSliceFunctor hX).app (op ⦋0⦌) t') = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) t'
  have hp1 : p.app (op ⦋0⦌) (χ₁.app (op ⦋0⦌) t') = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hχ₁_proj (op ⦋0⦌)) t'
  let e₀ : Edge (etaleVertex hX) y :=
    Edge.mk (undercategoryVertexEdge (etaleVertex hX) ((etaleSliceFunctor hX).app (op ⦋0⦌) t')).edge
      (undercategoryVertexEdge _ _).src_eq ((undercategoryVertexEdge _ _).tgt_eq.trans hp0)
  let e₁ : Edge (etaleVertex hX) y :=
    Edge.mk (undercategoryVertexEdge (etaleVertex hX) (χ₁.app (op ⦋0⦌) t')).edge
      (undercategoryVertexEdge _ _).src_eq ((undercategoryVertexEdge _ _).tgt_eq.trans hp1)
  have he₀_iso : IsIso (homMk e₀) := by
    have hEt0 := etaleSliceFunctor_at_final_isIso hX ht
    have key {a b a' b' : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
        (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
      obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
      obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
      obtain rfl := Edge.ext hk
      exact hi
    exact key (undercategoryVertexEdge (etaleVertex hX) ((etaleSliceFunctor hX).app (op ⦋0⦌) t'))
      e₀ rfl hEt0
  have he₁_iso : IsIso (homMk e₁) := by
    have key {a b a' b' : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
        (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
      obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
      obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
      obtain rfl := Edge.ext hk
      exact hi
    exact key (undercategoryVertexEdge (etaleVertex hX) (χ₁.app (op ⦋0⦌) t')) e₁ rfl hχ₁_iso
  obtain ⟨b, hbEq⟩ : ∃ b : Edge (etaleVertex hX) (etaleVertex hX),
      homMk b = homMk e₁ ≫ inv (homMk e₀) :=
    exists_edge_of_homotopyCategory_hom (homMk e₁ ≫ inv (homMk e₀))
  have hb_iso : IsIso (homMk b) := by rw [hbEq]; infer_instance
  obtain ⟨Φ, hΦ_proj, hΦ_cat, hΦ_edge⟩ := exists_undercategoryAutoequiv_of_isIso b
  refine ⟨Φ, hΦ_proj, hΦ_cat, hHomχ'χ₁.trans ?_⟩
  have hCompProj : (etaleSliceFunctor hX ≫ Φ) ≫ p = sliceClassifier hX := by
    rw [Category.assoc, hΦ_proj, etaleSliceFunctor_comp_projection hX]
  refine areHomotopic_undercategory_lifts_of_isInitial ht' (etaleVertex hX) hχ₁_proj hCompProj ?_
  have hRHS := hΦ_edge ((etaleSliceFunctor hX).app (op ⦋0⦌) t')
  -- `homMk b ≫ homMk e₀ = homMk e₁`!
  have hb_comp : homMk b ≫ homMk e₀ = homMk e₁ := by
    rw [hbEq, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  -- Cast `hRHS` target from `p((etaleSliceFunctor hX)(t'))` to `y`:
  have hRHS' : homMk (Edge.mk (undercategoryVertexEdge (etaleVertex hX)
      ((etaleSliceFunctor hX ≫ Φ).app (op ⦋0⦌) t')).edge
      (undercategoryVertexEdge _ _).src_eq
      ((undercategoryVertexEdge _ _).tgt_eq.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hCompProj (op ⦋0⦌)) t'))) =
      homMk b ≫ homMk e₀ := by
    have key2 {q₁ q₂ : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (hq : q₁ = q₂)
        (k₁ : Edge (etaleVertex hX) q₁) (k₂ : Edge (etaleVertex hX) q₂) (hk : k₁.edge = k₂.edge)
        (m₁ : Edge (etaleVertex hX) q₁) (m₂ : Edge (etaleVertex hX) q₂) (hm : m₁.edge = m₂.edge)
        (he : homMk k₁ = homMk b ≫ homMk m₁) : homMk k₂ = homMk b ≫ homMk m₂ := by
      subst hq; obtain rfl := Edge.ext hk; obtain rfl := Edge.ext hm; exact he
    exact key2 hp0 _ _ rfl (undercategoryVertexEdge _ _) e₀ rfl hRHS
  exact (hRHS'.trans hb_comp).symm

private theorem ambientOppositeEdgeFunctor_eq_of_catInfinityEdgeOf
    {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    let e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf F) ≫
        catInfinity.oppositeIso.{u + 1}.hom
    ∃ (hSrc : ambientOppositeEdgeSource e' = D) (hTgt : ambientOppositeEdgeTarget e' = C),
      eqToHom (congrArg Subtype.val hTgt.symm) ≫ ambientOppositeEdgeFunctor e' ≫
        eqToHom (congrArg Subtype.val hSrc) = F := by
  intro e'
  let e := catInfinityEdgeOf F
  let n : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) D :=
    (catInfinity.edgeEquiv C D).symm F
  have hY : SSet.yonedaEquiv e' =
      catInfinity.oppositeIso.{u + 1}.hom.app (op ⦋1⦌) (opObjEquiv.symm (SSet.yonedaEquiv e)) := by
    dsimp only [e']
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso e
  let G : NativeCoherentOpposite.O (cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶
      ambientOppositeQuasicategories.{u + 1} := enrichedOppositeFunctor (SSet.yonedaEquiv e)
  have hE' : SSet.yonedaEquiv e' = NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌ ≫ G := by
    rw [hY]; rfl
  have h₀ : (SSet.yonedaEquiv e').obj coherentIntervalSource = op D := by
    rw [hE']; exact congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2)
  have h₁ : (SSet.yonedaEquiv e').obj coherentIntervalTarget = op C := by
    rw [hE']; exact congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1)
  let n' : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C) :=
    ⟨e', (coherentNerveEdge_source e').trans h₀, (coherentNerveEdge_target e').trans h₁⟩
  have hn : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C) n' =
      coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u + 1}) C D n := by
    rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
    congr 1
    have r₀ : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj coherentIntervalSource =
        op coherentIntervalTarget := rfl
    have r₁ : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj coherentIntervalTarget =
        op coherentIntervalSource := rfl
    have hComp := RightMappingComparison.homMap_comp
      (F := NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌) (G := G)
      (H := SSet.yonedaEquiv e') hE'.symm r₀ r₁
      (show G.obj (op coherentIntervalTarget) = op D from
        congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2))
      (show G.obj (op coherentIntervalSource) = op C from
        congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1))
      h₀ h₁
    change _ ≫ RightMappingComparison.homMap (SSet.yonedaEquiv e') _ _ = _
    rw [← hComp, ← Category.assoc]
    have hPath : coherentIntervalPathIso.{u + 2}.hom ≫
        RightMappingComparison.homMap (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌) r₀ r₁ =
        coherentIntervalPathIso.{u + 2}.hom := by
      let : Subsingleton (SimplicialThickening.Path (coherentIntervalSource.{u + 2}).as
          coherentIntervalTarget.as) :=
        SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦
          (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    exact (congrArg (· ≫ _) hPath).trans rfl
  have hSrc : ambientOppositeEdgeSource e' = D :=
    congrArg unop ((congrArg (fun p ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv p)) (edgeEndpointPoint_zero e')).trans n'.property.1)
  have hTgt : ambientOppositeEdgeTarget e' = C :=
    congrArg unop ((congrArg (fun p ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv p)) (edgeEndpointPoint_one e')).trans n'.property.2)
  refine ⟨hSrc, hTgt, ?_⟩
  have hEqF : catInfinity.homVertexEquiv C D
      (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C) n') = F := by
    rw [hn]; exact (catInfinity.edgeEquiv C D).apply_symm_apply F
  rw [← hEqF]
  have aux : ∀ (k : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C))
      (hS : ambientOppositeEdgeSource k.val = D) (hT : ambientOppositeEdgeTarget k.val = C),
      eqToHom (congrArg Subtype.val hT.symm) ≫ ambientOppositeEdgeFunctor k.val ≫
        eqToHom (congrArg Subtype.val hS) =
        catInfinity.homVertexEquiv C D
          (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C) k) := by
    rintro ⟨k, hk0, hk1⟩ hS hT
    dsimp only at hS hT
    subst hS hT
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact aux n' hSrc hTgt

private theorem mem_marked_iff_of_eq {M N : MarkedSSet.{w}} (h : M = N)
    (hObj : M.obj = N.obj) (e : (Δ[1] : SSet.{w}) ⟶ M.obj) :
    e ∈ M.marked ↔ e ≫ eqToHom hObj ∈ N.marked := by
  subst h; simp

private theorem isAssociatedRight_pullback_edge
    {E B E' B' : SSet.{w}} {fW : E ⟶ E'} {pW : E ⟶ B} {qAmb : E' ⟶ B'} {pAmb : B ⟶ B'}
    (hPb : IsPullback fW pW qAmb pAmb) (hqAmb : IsCartesianFibration qAmb)
    (αL : (Δ[1] : SSet.{w}) ⟶ B) {sPt0 sPt1 : (Δ[0] : SSet.{w}) ⟶ B}
    (hePt0 : edgeEndpointPoint αL 0 = sPt0) (hePt1 : edgeEndpointPoint αL 1 = sPt1)
    (heAmbPt0 : edgeEndpointPoint (αL ≫ pAmb) 0 = sPt0 ≫ pAmb)
    (heAmbPt1 : edgeEndpointPoint (αL ≫ pAmb) 1 = sPt1 ≫ pAmb)
    {gAmb : pullback qAmb (edgeEndpointPoint (αL ≫ pAmb) 1) ⟶
      pullback qAmb (edgeEndpointPoint (αL ≫ pAmb) 0)}
    (hgAmb : (IntervalCorrespondence.ofEdge qAmb (αL ≫ pAmb)).IsAssociatedRight gAmb) :
    let wFiber0 : pullback pW sPt0 ≅ pullback qAmb (sPt0 ≫ pAmb) :=
      ((IsPullback.of_hasPullback pW sPt0).paste_horiz hPb).isoPullback
    let wFiber1 : pullback pW sPt1 ≅ pullback qAmb (sPt1 ≫ pAmb) :=
      ((IsPullback.of_hasPullback pW sPt1).paste_horiz hPb).isoPullback
    (IntervalCorrespondence.ofEdge pW αL).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback pW q) hePt1) ≫ wFiber1.hom ≫
        eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt1.symm) ≫ gAmb ≫
        eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ wFiber0.inv ≫
        eqToHom (congrArg (fun q ↦ pullback pW q) hePt0.symm)) := by
  intro wFiber0 wFiber1
  let eAmb := αL ≫ pAmb
  let gW : pullback pW (edgeEndpointPoint αL 1) ⟶ pullback pW (edgeEndpointPoint αL 0) :=
    eqToHom (congrArg (fun q ↦ pullback pW q) hePt1) ≫ wFiber1.hom ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt1.symm) ≫ gAmb ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ wFiber0.inv ≫
      eqToHom (congrArg (fun q ↦ pullback pW q) hePt0.symm)
  obtain ⟨cyl, hcart⟩ := hgAmb
  have hCylOver : cyl.hom ≫ pullback.snd qAmb eAmb = snd _ _ := cyl.over
  have hFaceNat {A C : SSet.{w}} (f : A ⟶ C) (k : Fin 2) :
      IntervalCorrespondence.intervalFace A k ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{w})) =
        f ≫ IntervalCorrespondence.intervalFace C k := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have hEdgeNat {A C : SSet.{w}} (f : A ⟶ C) (x : A _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{w})) =
        IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  let pbW := (IsPullback.of_hasPullback pW αL).paste_horiz hPb
  let iE : pullback pW αL ≅ pullback qAmb eAmb := pbW.isoPullback
  let h1 : pullback pW (edgeEndpointPoint αL 1) ⟶ pullback qAmb (edgeEndpointPoint eAmb 1) :=
    eqToHom (congrArg (fun q ↦ pullback pW q) hePt1) ≫ wFiber1.hom ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt1.symm)
  let H' : pullback pW (edgeEndpointPoint αL 1) ⊗ (Δ[1] : SSet.{w}) ⟶ pullback pW αL :=
    (h1 ⊗ₘ 𝟙 _) ≫ cyl.hom ≫ iE.inv
  have hSndPb : pbW.isoPullback.hom ≫ pullback.snd qAmb eAmb = pullback.snd pW αL :=
    pbW.isoPullback_hom_snd
  have hH'_proj : H' ≫ pullback.snd pW αL = snd _ _ := by
    dsimp only [H']
    rw [Category.assoc, Category.assoc]
    have hi : iE.inv ≫ pullback.snd pW αL = pullback.snd qAmb eAmb := by
      rw [Iso.inv_comp_eq]; exact hSndPb.symm
    rw [hi, hCylOver, tensorHom_snd, Category.comp_id]
  have hSrcH : IntervalCorrespondence.intervalFace _ 0 ≫ H' =
      gW ≫ (SimplicialCorrespondence.edgeEndpointFiberIso pW αL 0).inv ≫
        pullback.fst (pullback.snd pW αL) _ := by
    apply (cancel_mono iE.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc]
    dsimp only [H']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc (IntervalCorrespondence.intervalFace _ 0),
      hFaceNat h1 0, Category.assoc, cyl.atSource]
    apply pullback.hom_ext
    · simp only [Category.assoc, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion, iE]
      have hA : (SimplicialCorrespondence.edgeEndpointFiberIso qAmb eAmb 0).inv ≫
          pullback.fst (pullback.snd qAmb eAmb) _ ≫ pullback.fst qAmb eAmb =
          pullback.fst qAmb (edgeEndpointPoint eAmb 0) := by
        have := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb eAmb 0).inv ≫ ·)
          (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb eAmb 0)
        simpa only [Iso.inv_hom_id_assoc] using this.symm
      have hB : (SimplicialCorrespondence.edgeEndpointFiberIso pW αL 0).inv ≫
          pullback.fst (pullback.snd pW αL) _ ≫ pbW.isoPullback.hom ≫ pullback.fst qAmb eAmb =
          pullback.fst pW (edgeEndpointPoint αL 0) ≫ fW := by
        have hFst : (SimplicialCorrespondence.edgeEndpointFiberIso pW αL 0).inv ≫
            pullback.fst (pullback.snd pW αL) _ ≫ pullback.fst pW αL =
            pullback.fst pW (edgeEndpointPoint αL 0) := by
          have := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso pW αL 0).inv ≫ ·)
            (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst pW αL 0)
          simpa only [Iso.inv_hom_id_assoc] using this.symm
        calc _ = ((SimplicialCorrespondence.edgeEndpointFiberIso pW αL 0).inv ≫
              pullback.fst (pullback.snd pW αL) _ ≫ pullback.fst pW αL) ≫ fW := by
              rw [pbW.isoPullback_hom_fst]; simp only [Category.assoc]
          _ = _ := by rw [hFst]
      rw [hA, hB]
      dsimp only [gW, h1]; simp only [Category.assoc]
      have hInv : wFiber0.inv ≫ eqToHom (congrArg (fun q ↦ pullback pW q) hePt0.symm) ≫
          pullback.fst pW (edgeEndpointPoint αL 0) ≫ fW = pullback.fst qAmb (sPt0 ≫ pAmb) := by
        have h1' : eqToHom (congrArg (fun q ↦ pullback pW q) hePt0.symm) ≫
            pullback.fst pW (edgeEndpointPoint αL 0) = pullback.fst pW sPt0 := by
          have aux : ∀ (q : (Δ[0] : SSet.{w}) ⟶ B) (hq : q = sPt0),
              eqToHom (congrArg (fun r ↦ pullback pW r) hq.symm) ≫ pullback.fst pW q =
                pullback.fst pW sPt0 := by rintro q rfl; simp
          exact aux (edgeEndpointPoint αL 0) hePt0
        rw [← Category.assoc (eqToHom _) (pullback.fst pW _), h1']
        have h2' := ((IsPullback.of_hasPullback pW sPt0).paste_horiz hPb).isoPullback_hom_fst
        have := congrArg (wFiber0.inv ≫ ·) h2'
        simpa only [wFiber0, Iso.inv_hom_id_assoc] using this.symm
      rw [hInv]
      have aux : ∀ (q : (Δ[0] : SSet.{w}) ⟶ B') (hq : q = sPt0 ≫ pAmb),
          eqToHom (congrArg (fun r ↦ pullback qAmb r) hq) ≫ pullback.fst qAmb (sPt0 ≫ pAmb) =
            pullback.fst qAmb q := by rintro q rfl; simp
      rw [aux (edgeEndpointPoint eAmb 0) heAmbPt0]
    · dsimp only [eAmb]
      simp only [Category.assoc, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion, iE]
      rw [show pbW.isoPullback.hom ≫ pullback.snd qAmb (αL ≫ pAmb) = pullback.snd pW αL from hSndPb,
        pullback.condition, pullback.condition]
      simp only [SSet.comp_const]
  have hTgtH : IntervalCorrespondence.intervalFace _ 1 ≫ H' =
      (SimplicialCorrespondence.edgeEndpointFiberIso pW αL 1).inv ≫
        pullback.fst (pullback.snd pW αL) _ := by
    apply (cancel_mono iE.hom).1
    rw [Category.assoc, Category.assoc]
    dsimp only [H']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← Category.assoc (IntervalCorrespondence.intervalFace _ 1),
      hFaceNat h1 1, Category.assoc, cyl.atTarget]
    apply pullback.hom_ext
    · simp only [Category.assoc, IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion, iE]
      have hA : (SimplicialCorrespondence.edgeEndpointFiberIso qAmb eAmb 1).inv ≫
          pullback.fst (pullback.snd qAmb eAmb) _ ≫ pullback.fst qAmb eAmb =
          pullback.fst qAmb (edgeEndpointPoint eAmb 1) := by
        have := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb eAmb 1).inv ≫ ·)
          (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb eAmb 1)
        simpa only [Iso.inv_hom_id_assoc] using this.symm
      have hB : (SimplicialCorrespondence.edgeEndpointFiberIso pW αL 1).inv ≫
          pullback.fst (pullback.snd pW αL) _ ≫ pbW.isoPullback.hom ≫ pullback.fst qAmb eAmb =
          pullback.fst pW (edgeEndpointPoint αL 1) ≫ fW := by
        have hFst : (SimplicialCorrespondence.edgeEndpointFiberIso pW αL 1).inv ≫
            pullback.fst (pullback.snd pW αL) _ ≫ pullback.fst pW αL =
            pullback.fst pW (edgeEndpointPoint αL 1) := by
          have := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso pW αL 1).inv ≫ ·)
            (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst pW αL 1)
          simpa only [Iso.inv_hom_id_assoc] using this.symm
        calc _ = ((SimplicialCorrespondence.edgeEndpointFiberIso pW αL 1).inv ≫
              pullback.fst (pullback.snd pW αL) _ ≫ pullback.fst pW αL) ≫ fW := by
              rw [pbW.isoPullback_hom_fst]; simp only [Category.assoc]
          _ = _ := by rw [hFst]
      rw [hA, hB]
      dsimp only [h1]
      have aux1 : ∀ (q : (Δ[0] : SSet.{w}) ⟶ B') (hq : q = sPt1 ≫ pAmb),
          eqToHom (congrArg (fun r ↦ pullback qAmb r) hq.symm) ≫ pullback.fst qAmb q =
            pullback.fst qAmb (sPt1 ≫ pAmb) := by rintro q rfl; simp
      rw [Category.assoc, Category.assoc, aux1 (edgeEndpointPoint eAmb 1) heAmbPt1]
      have h2' := ((IsPullback.of_hasPullback pW sPt1).paste_horiz hPb).isoPullback_hom_fst
      change eqToHom _ ≫ wFiber1.hom ≫ pullback.fst qAmb (sPt1 ≫ pAmb) = _
      rw [h2', ← Category.assoc]
      have aux2 : ∀ (q : (Δ[0] : SSet.{w}) ⟶ B) (hq : q = sPt1),
          eqToHom (congrArg (fun r ↦ pullback pW r) hq) ≫ pullback.fst pW sPt1 =
            pullback.fst pW q := by rintro q rfl; simp
      rw [aux2 (edgeEndpointPoint αL 1) hePt1]
    · dsimp only [eAmb]
      simp only [Category.assoc, IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion, iE]
      rw [show pbW.isoPullback.hom ≫ pullback.snd qAmb (αL ≫ pAmb) = pullback.snd pW αL from hSndPb,
        pullback.condition, pullback.condition]
      simp only [SSet.comp_const]
  refine ⟨⟨H', hH'_proj, hSrcH, hTgtH⟩, fun x ↦ ?_⟩
  apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback pW αL)
  apply isCartesianEdge_of_isPullback hPb
  have hEdgeEq : ((IntervalCorrespondence.intervalEdge x ≫ H') ≫ pullback.fst pW αL) ≫ fW =
      (IntervalCorrespondence.intervalEdge (h1.app (op ⦋0⦌) x) ≫ cyl.hom) ≫ pullback.fst qAmb eAmb := by
    dsimp only [H', eAmb]
    simp only [Category.assoc]
    have hi : iE.inv ≫ pullback.fst pW αL ≫ fW = pullback.fst qAmb (αL ≫ pAmb) := by
      rw [Iso.inv_comp_eq]; exact pbW.isoPullback_hom_fst.symm
    rw [hi, ← Category.assoc, ← Category.assoc, hEdgeNat h1 x, Category.assoc]
  rw [hEdgeEq]
  exact (hqAmb.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback qAmb eAmb) _).1
    (hcart (h1.app (op ⦋0⦌) x))

/-- Explicit universe-lift product comparison `L(A) ⊗ L(B) ⟶ L(A ⊗ B)`. -/
private def uliftTensorInv (A B : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj A ⊗ (SSet.uliftFunctor.{u + 2, u + 1}).obj B ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (A ⊗ B) where
  app _ := TypeCat.ofHom fun p ↦ ULift.up (p.1.down, p.2.down)
  naturality _ _ _ := rfl

private theorem isAssociatedRight_ulift_targetEval
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {U V : X _⦋0⦌} (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (hα0 : edgeVertex α 0 = U) (hα1 : edgeVertex α 1 = V)
    {g_α : fixedTargetArrowFiber (edgeEndpointPoint α 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint α 0)}
    (hg_α : (arrowPullbackCorrespondence α).IsAssociatedRight g_α)
    (hPbZ : ∀ W : X _⦋0⦌,
      IsPullback ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.fst (targetEval X) (SSet.const W)))
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (pullback.snd (targetEval X) (SSet.const W)) ≫
          (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval X))
        (SSet.const (ULift.up W) : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X))
    (hePt0 : edgeEndpointPoint ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map α) 0 = SSet.const (ULift.up U))
    (hePt1 : edgeEndpointPoint ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map α) 1 = SSet.const (ULift.up V)) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let pZ := L.map (targetEval X)
    let αL := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map α
    (IntervalCorrespondence.ofEdge pZ αL).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback pZ q) hePt1) ≫ (hPbZ V).isoPullback.inv ≫
        L.map (eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫ g_α ≫
          eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0))) ≫
        (hPbZ U).isoPullback.hom ≫ eqToHom (congrArg (fun q ↦ pullback pZ q) hePt0.symm)) := by
  have := hX.quasicategory_ambient
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let pZ := L.map (targetEval X)
  let αL := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map α
  let sPt (W : X _⦋0⦌) : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X := SSet.const (ULift.up W)
  let zFiberIso (W : X _⦋0⦌) : L.obj (fixedTargetArrowFiber (SSet.const W)) ≅ pullback pZ (sPt W) :=
    (hPbZ W).isoPullback
  let gZ : pullback pZ (edgeEndpointPoint αL 1) ⟶ pullback pZ (edgeEndpointPoint αL 0) :=
    eqToHom (congrArg (fun q ↦ pullback pZ q) hePt1) ≫ (zFiberIso V).inv ≫
      L.map (eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫ g_α ≫
        eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0))) ≫
      (zFiberIso U).hom ≫ eqToHom (congrArg (fun q ↦ pullback pZ q) hePt0.symm)
  obtain ⟨cylα, hcartα⟩ := hg_α
  let cylHom : fixedTargetArrowFiber (edgeEndpointPoint α 1) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      pullback (targetEval X) α := cylα.hom
  have hCylαOver : cylHom ≫ pullback.snd (targetEval X) α = snd _ _ := cylα.over
  have pbL : IsPullback (L.map (pullback.fst (targetEval X) α))
      (L.map (pullback.snd (targetEval X) α) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom)
      pZ αL :=
    ((IsPullback.of_hasPullback (targetEval X) α).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp; rfl) (by rw [Iso.refl_hom, Category.comp_id]; dsimp only [αL]; rw [Iso.hom_inv_id_assoc])
  let jE : L.obj (pullback (targetEval X) α) ≅ pullback pZ αL := pbL.isoPullback
  let j1 : pullback pZ (edgeEndpointPoint αL 1) ≅
      L.obj (fixedTargetArrowFiber (edgeEndpointPoint α 1)) :=
    eqToIso (congrArg (fun q ↦ pullback pZ q) hePt1) ≪≫ (zFiberIso V).symm ≪≫
      L.mapIso (eqToIso (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)))
  let j0 : L.obj (fixedTargetArrowFiber (edgeEndpointPoint α 0)) ≅
      pullback pZ (edgeEndpointPoint αL 0) :=
    L.mapIso (eqToIso (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0))) ≪≫ zFiberIso U ≪≫
      eqToIso (congrArg (fun q ↦ pullback pZ q) hePt0.symm)
  have hgZ_eq : gZ = j1.hom ≫ L.map g_α ≫ j0.hom := by
    dsimp only [gZ, j1, j0]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, L.map_comp, Category.assoc]
  let Hα : pullback pZ (edgeEndpointPoint αL 1) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      pullback pZ αL :=
    (j1.hom ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
      uliftTensorInv (fixedTargetArrowFiber (edgeEndpointPoint α 1)) (Δ[1] : SSet.{u + 1}) ≫
      L.map cylHom ≫ jE.hom
  have hHα_proj : Hα ≫ pullback.snd pZ αL = snd _ _ := by
    dsimp only [Hα]
    rw [Category.assoc, Category.assoc, Category.assoc, pbL.isoPullback_hom_snd,
      ← Category.assoc (L.map cylHom), ← L.map_comp, hCylαOver]
    have hSnd : uliftTensorInv (fixedTargetArrowFiber (edgeEndpointPoint α 1)) (Δ[1] : SSet.{u + 1}) ≫
        L.map (snd (fixedTargetArrowFiber (edgeEndpointPoint α 1)) (Δ[1] : SSet.{u + 1})) =
        snd _ _ := rfl
    rw [← Category.assoc _ (L.map _), hSnd, tensorHom_snd_assoc, Iso.inv_hom_id, Category.comp_id]
  have hFace (k : Fin 2) :
      IntervalCorrespondence.intervalFace _ k ≫ (j1.hom ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
        uliftTensorInv (fixedTargetArrowFiber (edgeEndpointPoint α 1)) (Δ[1] : SSet.{u + 1}) =
      j1.hom ≫ L.map (IntervalCorrespondence.intervalFace _ k) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; apply ULift.ext; rfl
  have hSrcα : IntervalCorrespondence.intervalFace _ 0 ≫ Hα =
      gZ ≫ (SimplicialCorrespondence.edgeEndpointFiberIso pZ αL 0).inv ≫
        pullback.fst (pullback.snd pZ αL) _ := by
    dsimp only [Hα]
    rw [← Category.assoc, ← Category.assoc]
    have hF0 := hFace 0
    rw [← Category.assoc] at hF0
    have hSrc0 : IntervalCorrespondence.intervalFace _ 0 ≫ cylHom =
        g_α ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 0).inv ≫
          pullback.fst (pullback.snd (targetEval X) α) _ := cylα.atSource
    rw [hF0, Category.assoc, ← Category.assoc (L.map _), ← L.map_comp, hSrc0,
      hgZ_eq, Category.assoc, Category.assoc]
    congr 1
    rw [L.map_comp, Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pbL.isoPullback_hom_fst, ← L.map_comp]
      have h1 := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 0).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval X) α 0)
      rw [Iso.inv_hom_id_assoc] at h1
      rw [Category.assoc, ← h1]
      have h2 := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso pZ αL 0).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst pZ αL 0)
      rw [Iso.inv_hom_id_assoc] at h2
      simp only [Category.assoc]
      rw [← h2]
      dsimp only [j0]
      simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
      have hEq0 : eqToHom (congrArg (fun q ↦ pullback pZ q) hePt0.symm) ≫
          pullback.fst pZ (edgeEndpointPoint αL 0) = pullback.fst pZ (sPt U) := by
        have aux : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X) (hq : q = sPt U),
            eqToHom (congrArg (fun r ↦ pullback pZ r) hq.symm) ≫ pullback.fst pZ q =
              pullback.fst pZ (sPt U) := by rintro q rfl; simp
        exact aux _ hePt0
      rw [hEq0]
      have hZ0 := (hPbZ U).isoPullback_hom_fst
      change L.map (pullback.fst (targetEval X) _) =
        L.map (eqToHom _) ≫ (zFiberIso U).hom ≫ pullback.fst pZ (sPt U)
      rw [hZ0, ← L.map_comp]
      congr 1
      have hPt0 : edgeEndpointPoint α 0 = SSet.const U := congrArg SSet.const hα0
      have aux : ∀ (q : (Δ[0] : SSet.{u + 1}) ⟶ X) (hq : q = SSet.const U),
          pullback.fst (targetEval X) q =
            eqToHom (congrArg fixedTargetArrowFiber hq) ≫ pullback.fst (targetEval X) (SSet.const U) := by
        rintro q rfl; simp
      exact aux _ hPt0
    · rw [Category.assoc, pbL.isoPullback_hom_snd, ← Category.assoc, ← L.map_comp,
        Category.assoc, pullback.condition, Category.assoc, Category.assoc, pullback.condition]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hTgtα : IntervalCorrespondence.intervalFace _ 1 ≫ Hα =
      (SimplicialCorrespondence.edgeEndpointFiberIso pZ αL 1).inv ≫
        pullback.fst (pullback.snd pZ αL) _ := by
    dsimp only [Hα]
    rw [← Category.assoc, ← Category.assoc]
    have hF1 := hFace 1
    rw [← Category.assoc] at hF1
    have hTgt1 : IntervalCorrespondence.intervalFace _ 1 ≫ cylHom =
        (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 1).inv ≫
          pullback.fst (pullback.snd (targetEval X) α) _ := cylα.atTarget
    rw [hF1, Category.assoc, ← Category.assoc (L.map _), ← L.map_comp, hTgt1]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pbL.isoPullback_hom_fst, ← L.map_comp]
      have h1 := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 1).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval X) α 1)
      rw [Iso.inv_hom_id_assoc] at h1
      rw [Category.assoc, ← h1]
      have h2 := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso pZ αL 1).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst pZ αL 1)
      rw [Iso.inv_hom_id_assoc] at h2
      rw [Category.assoc, ← h2]
      dsimp only [j1]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
      have hZ1 := (hPbZ V).isoPullback_hom_fst
      have hPt1 : edgeEndpointPoint α 1 = SSet.const V := congrArg SSet.const hα1
      rw [← L.map_comp]
      have hA : eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫
          pullback.fst (targetEval X) (edgeEndpointPoint α 1) =
          pullback.fst (targetEval X) (SSet.const V) := by
        have aux : ∀ (q : (Δ[0] : SSet.{u + 1}) ⟶ X) (hq : q = SSet.const V),
            eqToHom (congrArg fixedTargetArrowFiber hq.symm) ≫ pullback.fst (targetEval X) q =
              pullback.fst (targetEval X) (SSet.const V) := by
          rintro q rfl; simp
        exact aux _ hPt1
      rw [hA, ← hZ1, Iso.inv_hom_id_assoc]
      have aux : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X) (hq : q = sPt V),
          eqToHom (congrArg (fun r ↦ pullback pZ r) hq) ≫ pullback.fst pZ (sPt V) =
            pullback.fst pZ q := by rintro q rfl; simp
      exact aux _ hePt1
    · rw [Category.assoc, Category.assoc, pbL.isoPullback_hom_snd, ← Category.assoc (L.map _),
        ← L.map_comp, Category.assoc, pullback.condition, Category.assoc, pullback.condition]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  refine ⟨⟨Hα, hHα_proj, hSrcα, hTgtα⟩, fun x ↦ ?_⟩
  apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback pZ αL)
  change IsCartesianEdge (L.map (targetEval X))
    ((IntervalCorrespondence.intervalEdge x ≫ Hα) ≫ pullback.fst pZ αL)
  rw [Category.assoc]
  dsimp only [Hα]
  rw [Category.assoc, Category.assoc, Category.assoc (L.map cylHom), pbL.isoPullback_hom_fst]
  let x₀ : (fixedTargetArrowFiber (edgeEndpointPoint α 1)) _⦋0⦌ :=
    (j1.hom.app (op ⦋0⦌) x).down
  have hEdge : (IntervalCorrespondence.intervalEdge x ≫
      (j1.hom ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv)) ≫
        uliftTensorInv (fixedTargetArrowFiber (edgeEndpointPoint α 1)) (Δ[1] : SSet.{u + 1}) =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        L.map (IntervalCorrespondence.intervalEdge x₀) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    apply ULift.ext; apply Prod.ext
    · change ((SSet.const x ≫ j1.hom).app d y).down = _
      rw [SSet.const_comp]; rfl
    · rfl
  rw [← Category.assoc, ← Category.assoc, hEdge, Category.assoc,
    ← L.map_comp cylHom, ← L.map_comp (IntervalCorrespondence.intervalEdge x₀)]
  have hC0 : IsCartesianEdge (targetEval X)
      (IntervalCorrespondence.intervalEdge x₀ ≫ cylHom ≫ pullback.fst (targetEval X) α) := by
    rw [← Category.assoc]
    exact ((isCartesianFibration_targetEval hX).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback (targetEval X) α) _).1 (hcartα x₀)
  have hC1 : IsCartesianEdge (L.map (targetEval X))
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        L.map (IntervalCorrespondence.intervalEdge x₀ ≫ cylHom ≫ pullback.fst (targetEval X) α)) :=
    AdjunctionUniverseLift.isCartesianEdge_ulift (targetEval X) _ hC0
  simpa only [Category.assoc] using hC1

private theorem areHomotopic_markedMap_associatedRight
    {S : SSet.{u + 2}} {W Z : MarkedSSetOver S} (m : W ⟶ Z)
    (hW_rlp : MarkedSSet.markedAnodyne.rlp W.hom)
    (hW_cart : IsCartesianFibration W.hom.hom)
    (hZ_cart : IsCartesianFibration Z.hom.hom)
    (hZ_marked : ∀ e, e ∈ Z.left.marked → IsCartesianEdge Z.hom.hom e)
    (αL : (Δ[1] : SSet.{u + 2}) ⟶ S)
    {gW : pullback W.hom.hom (edgeEndpointPoint αL 1) ⟶ pullback W.hom.hom (edgeEndpointPoint αL 0)}
    {gZ : pullback Z.hom.hom (edgeEndpointPoint αL 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint αL 0)}
    (m0 : pullback W.hom.hom (edgeEndpointPoint αL 0) ⟶ pullback Z.hom.hom (edgeEndpointPoint αL 0))
    (m1 : pullback W.hom.hom (edgeEndpointPoint αL 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint αL 1))
    (hm1_cat : categoricalEquivalences m1)
    (hm0_fst : m0 ≫ pullback.fst Z.hom.hom (edgeEndpointPoint αL 0) =
      pullback.fst W.hom.hom (edgeEndpointPoint αL 0) ≫ m.left.hom)
    (hm1_fst : m1 ≫ pullback.fst Z.hom.hom (edgeEndpointPoint αL 1) =
      pullback.fst W.hom.hom (edgeEndpointPoint αL 1) ≫ m.left.hom)
    (hgW : (IntervalCorrespondence.ofEdge W.hom.hom αL).IsAssociatedRight gW)
    (hgZ : (IntervalCorrespondence.ofEdge Z.hom.hom αL).IsAssociatedRight gZ) :
    AreHomotopic (gW ≫ m0) (m1 ≫ gZ) := by
  have hZE : IsCartesianFibration (pullback.snd Z.hom.hom αL) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom αL) hZ_cart
  have hFaceNat {A B : SSet.{u + 2}} (f : A ⟶ B) (k : Fin 2) :
      IntervalCorrespondence.intervalFace A k ≫ (f ⊗ₘ 𝟙 _) =
        f ≫ IntervalCorrespondence.intervalFace B k := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have hEdgeNat {A B : SSet.{u + 2}} (f : A ⟶ B) (x : A _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ (f ⊗ₘ 𝟙 _) =
        IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  obtain ⟨cylW, hcartW⟩ := hgW
  obtain ⟨cylZ, hcartZ⟩ := hgZ
  have hCylWOver : cylW.hom ≫ pullback.snd W.hom.hom αL = snd _ _ := cylW.over
  have hCylZOver : cylZ.hom ≫ pullback.snd Z.hom.hom αL = snd _ _ := cylZ.over
  let mE : pullback W.hom.hom αL ⟶ pullback Z.hom.hom αL :=
    pullback.lift (pullback.fst W.hom.hom αL ≫ m.left.hom) (pullback.snd W.hom.hom αL)
      (by
        rw [Category.assoc]
        have hw : m.left.hom ≫ Z.hom.hom = W.hom.hom := congrArg MarkedSSet.Hom.hom (Over.w m)
        rw [hw, pullback.condition])
  let M : IntervalCorrespondence
      (pullback Z.hom.hom (edgeEndpointPoint αL 0))
      (pullback W.hom.hom (edgeEndpointPoint αL 1)) :=
    { total := pullback Z.hom.hom αL
      projection := pullback.snd Z.hom.hom αL
      source := (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL 0).inv
      target := m1 ≫ (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL 1).inv
      sourceEquivalence := categoricalEquivalences.of_isIso _
      targetEquivalence := categoricalEquivalences.comp_mem _ _ hm1_cat
        (categoricalEquivalences.of_isIso _) }
  have hm_edge_inv (k : Fin 2)
      (mk : pullback W.hom.hom (edgeEndpointPoint αL k) ⟶
        pullback Z.hom.hom (edgeEndpointPoint αL k))
      (hmk : mk ≫ pullback.fst Z.hom.hom (edgeEndpointPoint αL k) =
        pullback.fst W.hom.hom (edgeEndpointPoint αL k) ≫ m.left.hom) :
      (SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL k).inv ≫
          pullback.fst (pullback.snd W.hom.hom αL) _ ≫ mE =
        mk ≫ (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL k).inv ≫
          pullback.fst (pullback.snd Z.hom.hom αL) _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [pullback.lift_fst]
      have h1 : (SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL k).inv ≫
          pullback.fst (pullback.snd W.hom.hom αL) _ ≫ pullback.fst W.hom.hom αL =
          pullback.fst W.hom.hom (edgeEndpointPoint αL k) := by
        have := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL k).inv ≫ ·)
          (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst W.hom.hom αL k)
        simpa only [Iso.inv_hom_id_assoc] using this.symm
      have h2 : (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL k).inv ≫
          pullback.fst (pullback.snd Z.hom.hom αL) _ ≫ pullback.fst Z.hom.hom αL =
          pullback.fst Z.hom.hom (edgeEndpointPoint αL k) := by
        have := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL k).inv ≫ ·)
          (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst Z.hom.hom αL k)
        simpa only [Iso.inv_hom_id_assoc] using this.symm
      calc (SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL k).inv ≫
            pullback.fst (pullback.snd W.hom.hom αL) _ ≫ pullback.fst W.hom.hom αL ≫ m.left.hom
          = ((SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL k).inv ≫
              pullback.fst (pullback.snd W.hom.hom αL) _ ≫ pullback.fst W.hom.hom αL) ≫
              m.left.hom := by simp only [Category.assoc]
        _ = pullback.fst W.hom.hom (edgeEndpointPoint αL k) ≫ m.left.hom := by rw [h1]
        _ = mk ≫ pullback.fst Z.hom.hom (edgeEndpointPoint αL k) := hmk.symm
        _ = mk ≫ (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL k).inv ≫
              pullback.fst (pullback.snd Z.hom.hom αL) _ ≫ pullback.fst Z.hom.hom αL := by rw [h2]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition]
      simp only [SSet.comp_const]
  have hAssoc1 : M.IsAssociatedRight (gW ≫ m0) := by
    refine ⟨⟨cylW.hom ≫ mE, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (cylW.hom ≫ mE) ≫ pullback.snd Z.hom.hom αL = snd _ _
      rw [Category.assoc, pullback.lift_snd, hCylWOver]
    · have hSrcW : IntervalCorrespondence.intervalFace _ 0 ≫ cylW.hom =
          gW ≫ (SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL 0).inv ≫
            pullback.fst (pullback.snd W.hom.hom αL) _ := cylW.atSource
      rw [← Category.assoc, hSrcW]
      simp only [Category.assoc]
      rw [hm_edge_inv 0 m0 hm0_fst]
    · have hTgtW : IntervalCorrespondence.intervalFace _ 1 ≫ cylW.hom =
          (SimplicialCorrespondence.edgeEndpointFiberIso W.hom.hom αL 1).inv ≫
            pullback.fst (pullback.snd W.hom.hom αL) _ := cylW.atTarget
      rw [← Category.assoc, hTgtW]
      simp only [Category.assoc]
      rw [hm_edge_inv 1 m1 hm1_fst]
      exact (Category.assoc _ _ _).symm
    · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback Z.hom.hom αL)
      rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hCW : IsCartesianEdge W.hom.hom
          ((IntervalCorrespondence.intervalEdge x ≫ cylW.hom) ≫ pullback.fst W.hom.hom αL) :=
        (hW_cart.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback W.hom.hom αL) _).1
          (hcartW x)
      have hWm : W.left = MarkedSSet.natural W.hom.hom hW_cart :=
        ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural W.left W.hom.hom).1 hW_rlp).2
      have hMemW : (IntervalCorrespondence.intervalEdge x ≫ cylW.hom) ≫ pullback.fst W.hom.hom αL ∈
          W.left.marked :=
        (mem_marked_iff_of_eq hWm rfl
          ((IntervalCorrespondence.intervalEdge x ≫ cylW.hom) ≫ pullback.fst W.hom.hom αL)).2
          (by rw [eqToHom_refl, Category.comp_id]; exact hCW)
      have hMemZ := m.left.map_mem hMemW
      rw [Category.assoc] at hMemZ
      exact hZ_marked _ hMemZ
  have hAssoc2 : M.IsAssociatedRight (m1 ≫ gZ) := by
    refine ⟨⟨(m1 ⊗ₘ 𝟙 _) ≫ cylZ.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change ((m1 ⊗ₘ 𝟙 _) ≫ cylZ.hom) ≫ pullback.snd Z.hom.hom αL = snd _ _
      rw [Category.assoc, hCylZOver, tensorHom_snd, Category.comp_id]
    · rw [← Category.assoc, hFaceNat m1 0, Category.assoc, cylZ.atSource, Category.assoc]
      simp only [M, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion]
    · rw [← Category.assoc, hFaceNat m1 1, Category.assoc, cylZ.atTarget]
      change m1 ≫ (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL 1).inv ≫
          pullback.fst (pullback.snd Z.hom.hom αL) _ =
        (m1 ≫ (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom αL 1).inv) ≫
          pullback.fst (pullback.snd Z.hom.hom αL) _
      exact (Category.assoc _ _ _).symm
    · rw [← Category.assoc, hEdgeNat m1 x]
      exact hcartZ (m1.app (op ⦋0⦌) x)
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint αL 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
  have : InnerFibration (pullback.snd W.hom.hom (edgeEndpointPoint αL 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback W.hom.hom _) hW_cart).innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom αL) := hZE.innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint αL 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
  have : (pullback Z.hom.hom (edgeEndpointPoint αL 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have : (pullback W.hom.hom (edgeEndpointPoint αL 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd W.hom.hom _)
  have : (pullback Z.hom.hom αL).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have : (pullback Z.hom.hom (edgeEndpointPoint αL 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  exact M.areHomotopic_of_isAssociatedRight hZE hAssoc1 hAssoc2

private theorem exists_dArrow_and_nat (hX : IsInfinityTopos.{u, u + 1} X) :
    let χCat := sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι
    let C_obj (U : X _⦋0⦌) : SmallQuasicategory.{u + 1} :=
      catInfinity.vertexEquiv (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U))
    ∃ dArrow : (U : X _⦋0⦌) → (C_obj U).1 ⟶
        fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X),
      (∀ U, categoricalEquivalences (dArrow U)) ∧
      ∀ {U V : X _⦋0⦌} (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
        (hα0 : edgeVertex α 0 = U) (hα1 : edgeVertex α 1 = V)
        (g_α : fixedTargetArrowFiber (edgeEndpointPoint α 1) ⟶
          fixedTargetArrowFiber (edgeEndpointPoint α 0)),
        (arrowPullbackCorrespondence α).IsAssociatedRight g_α →
        ∀ (hSrc : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
              (SSet.yonedaEquiv (opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
                (SSet.uliftFunctor.{u + 2, u + 1}).map α) ≫ χCat)))).1 = (C_obj V).1)
          (hTgt : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
              (SSet.yonedaEquiv (opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
                (SSet.uliftFunctor.{u + 2, u + 1}).map α) ≫ χCat)))).1 = (C_obj U).1)
          [Quasicategory (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))],
        AreHomotopic
          (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv
              (opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
                (SSet.uliftFunctor.{u + 2, u + 1}).map α) ≫ χCat)) ≫
            eqToHom hTgt ≫ dArrow U)
          (dArrow V ≫ eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫ g_α ≫
            eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0))) := by
  have := hX.quasicategory_ambient
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let S := sliceBase X
  let χCat := sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι
  let p : S ⟶ (largeCatInfinity.{u}).op :=
    (opFunctorCompOpFunctorIso.app S).inv ≫ opFunctor.map χCat
  let hpL : IsCartesianFibration (L.map (targetEval X)) :=
    isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
  let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
  have hClass : BicartesianDualClassification.ClassifiesAsCartesian (targetEval X) p := by
    have h0 := classifiesCartesianFibration_sliceClassifier hX
    unfold BicartesianDualClassification.ClassifiesAsCartesian
    have hEq : p ≫ catInfinity.oppositeIso.hom = oppositeOfClassifier χCat := rfl
    rwa [hEq]
  have hpZ : CartesianFibrationClassifiedBy Z p :=
    (classifiesAsCartesian_iff_cartesianFibrationClassifiedBy (isCartesianFibration_targetEval hX) p).1
      hClass
  let W := cartesianClassifierPullback p
  let m : W ⟶ Z := cartesianClassifierTransport p Z hZ hpZ
  have hm : MarkedSSet.IsCartesianEquivalence m :=
    isCartesianEquivalence_cartesianClassifierTransport p Z hZ hpZ
  have hW_rlp : MarkedSSet.markedAnodyne.rlp W.hom := cartesianClassifierPullback_rlp p
  have hW_cart : IsCartesianFibration W.hom.hom :=
    (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural W.left W.hom.hom).1 hW_rlp |>.1
  let qAmb := ambientUniversalProjection.{u + 1}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u + 1}
  let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.hom
  have hPbW : IsPullback (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
      (MarkedSSet.sharp.map pAmb)).hom W.hom.hom qAmb pAmb :=
    (IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
      (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget
  let sPt (U : X _⦋0⦌) : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const (ULift.up U)
  let C_obj (U : X _⦋0⦌) : SmallQuasicategory.{u + 1} :=
    catInfinity.vertexEquiv (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U))
  have hAmbVertex (U : X _⦋0⦌) :
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (sPt U ≫ pAmb))).unop = C_obj U := by
    have h1 : sPt U ≫ pAmb =
        (SSet.const (opObjEquiv.symm (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U))) :
          (Δ[0] : SSet.{u + 2}) ⟶ (largeCatInfinity.{u}).op) ≫ catInfinity.oppositeIso.hom := by
      dsimp only [pAmb, p, sPt]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change χCat.app (op ⦋0⦌) (SSet.opObjEquiv (SSet.yonedaEquiv
          (SSet.const (ULift.up U) ≫ (opFunctorCompOpFunctorIso.app S).inv))) =
        χCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
      exact congrArg (χCat.app (op ⦋0⦌)) (by rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
    rw [h1, SSet.const_comp, SSet.yonedaEquiv_const]
    exact congrArg Opposite.unop (catInfinity.oppositeIso_vertex (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U)))
  let wFiberToAmb (U : X _⦋0⦌) :
      pullback W.hom.hom (sPt U) ≅ pullback qAmb (sPt U ≫ pAmb) :=
    ((IsPullback.of_hasPullback W.hom.hom (sPt U)).paste_horiz hPbW).isoPullback
  have hPbZ (U : X _⦋0⦌) : IsPullback
      (L.map (pullback.fst (targetEval X) (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)))
      (L.map (pullback.snd (targetEval X) (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫
        (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
      Z.hom.hom (sPt U) :=
    ((IsPullback.of_hasPullback (targetEval X) (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp; rfl) (by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; apply ULift.ext; rfl)
  let zFiberIso (U : X _⦋0⦌) :
      L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≅
        pullback Z.hom.hom (sPt U) := (hPbZ U).isoPullback
  let mFiber (U : X _⦋0⦌) : pullback W.hom.hom (sPt U) ⟶ pullback Z.hom.hom (sPt U) :=
    pullback.lift (pullback.fst W.hom.hom (sPt U) ≫ m.left.hom) (pullback.snd W.hom.hom (sPt U))
      (by
        rw [Category.assoc]
        have hw : m.left.hom ≫ Z.hom.hom = W.hom.hom := congrArg MarkedSSet.Hom.hom (Over.w m)
        rw [hw, pullback.condition])
  have hmFiber_cat (U : X _⦋0⦌) : categoricalEquivalences (mFiber U) := by
    have hW_eq : W.left = MarkedSSet.natural W.hom.hom hW_cart :=
      ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural W.left W.hom.hom).1 hW_rlp).2
    have hW_mem (e : (Δ[1] : SSet.{u + 2}) ⟶ W.left.obj) :
        e ∈ W.left.marked ↔ e ∈ (MarkedSSet.natural W.hom.hom hW_cart).marked := by
      simpa only [eqToHom_refl, Category.comp_id] using mem_marked_iff_of_eq hW_eq rfl e
    let eLeft : MarkedSSet.natural W.hom.hom hW_cart ≅ W.left :=
      { hom := ⟨𝟙 _, fun {e} he ↦ by rw [Category.comp_id, hW_mem]; exact he⟩
        inv := ⟨𝟙 _, fun {e} he ↦ by rw [Category.comp_id, ← hW_mem]; exact he⟩
        hom_inv_id := by ext; simp
        inv_hom_id := by ext; simp }
    let eW : MarkedSSetOver.mk (MarkedSSet.natural W.hom.hom hW_cart) W.hom.hom ≅ W :=
      Over.isoMk eLeft (MarkedSSet.Hom.ext (Category.id_comp _))
    let m' : MarkedSSetOver.mk (MarkedSSet.natural W.hom.hom hW_cart) W.hom.hom ⟶ Z :=
      eW.hom ≫ m
    have hm' : MarkedSSet.IsCartesianEquivalence m' :=
      (MarkedSSet.cartesianEquivalences _).comp_mem _ _
        (MarkedSSet.isCartesianEquivalence_of_isIso eW.hom) hm
    have hAll := ((MarkedSSet.cartesianEquivalence_tfae hW_cart hpL m').out 1 3).1 hm'
    have hFib := hAll (sPt U)
    have hEq : baseChangeMap (r := m'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w m')) (sPt U) =
        mFiber U := by
      apply pullback.hom_ext
      · simp only [baseChangeMap, mFiber, pullback.lift_fst]
        change pullback.fst W.hom.hom (sPt U) ≫ 𝟙 _ ≫ m.left.hom =
          pullback.fst W.hom.hom (sPt U) ≫ m.left.hom
        rw [Category.id_comp]
      · simp only [baseChangeMap, mFiber, pullback.lift_snd]; rfl
    rw [← hEq]
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hFib
  let dArrowL (U : X _⦋0⦌) :
      L.obj (C_obj U).1 ⟶ L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    eqToHom (by rw [← hAmbVertex U]; rfl) ≫
      ambientUniversalFiberComparison.{u + 1} (sPt U ≫ pAmb) ≫
      (wFiberToAmb U).inv ≫ mFiber U ≫ (zFiberIso U).inv
  have hdArrowL_cat (U : X _⦋0⦌) : categoricalEquivalences (dArrowL U) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_ambientUniversalFiberComparison.{u + 1} (sPt U ≫ pAmb))
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ (hmFiber_cat U)
            (categoricalEquivalences.of_isIso _))))
  let dArrow (U : X _⦋0⦌) :
      (C_obj U).1 ⟶ fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    fullyFaithfulSSetULift.{u + 1, u + 2}.preimage (dArrowL U)
  have hdArrow_map (U : X _⦋0⦌) : L.map (dArrow U) = dArrowL U :=
    fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage (dArrowL U)
  have hdArrow_cat (U : X _⦋0⦌) : categoricalEquivalences (dArrow U) := by
    have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
    exact categoricalEquivalences_of_ulift_local (dArrow U) (by rw [hdArrow_map U]; exact hdArrowL_cat U)
  refine ⟨dArrow, hdArrow_cat, ?_⟩
  intro U V α hα0 hα1 g_α hg_α hSrc hTgt _
  let αL : (Δ[1] : SSet.{u + 2}) ⟶ S := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map α
  let e_sc : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opEdgeMap αL ≫ χCat
  have : (C_obj U).1.Quasicategory := (C_obj U).2
  have : (C_obj V).1.Quasicategory := (C_obj V).2
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (fixedTargetArrowFiber (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX V).quasicategory_ambient
  apply areHomotopic_of_uliftFunctor_map
  let eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := αL ≫ pAmb
  have hePt0 : edgeEndpointPoint αL 0 = sPt U := by
    change SSet.const (edgeVertex αL 0) = SSet.const (ULift.up U)
    rw [edgeVertex_ulift_zero, hα0]
  have hePt1 : edgeEndpointPoint αL 1 = sPt V := by
    change SSet.const (edgeVertex αL 1) = SSet.const (ULift.up V)
    rw [edgeVertex_ulift_one, hα1]
  have heAmbPt0 : edgeEndpointPoint eAmb 0 = sPt U ≫ pAmb := by
    change SSet.const (edgeVertex eAmb 0) = _
    rw [edgeVertex_zero_eq, ← hom_stdSimplex_zero_eq_const]
    dsimp only [eAmb]; rw [← Category.assoc]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ αL = edgeEndpointPoint αL 0 := by
      rw [hom_stdSimplex_zero_eq_const (stdSimplex.δ (1 : Fin 2) ≫ αL), ← edgeVertex_zero_eq]
    rw [h0, hePt0]
  have heAmbPt1 : edgeEndpointPoint eAmb 1 = sPt V ≫ pAmb := by
    change SSet.const (edgeVertex eAmb 1) = _
    rw [edgeVertex_one_eq, ← hom_stdSimplex_zero_eq_const]
    dsimp only [eAmb]; rw [← Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ αL = edgeEndpointPoint αL 1 := by
      rw [hom_stdSimplex_zero_eq_const (stdSimplex.δ (0 : Fin 2) ≫ αL), ← edgeVertex_one_eq]
    rw [h1, hePt1]
  have : InnerFibration (pullback.snd qAmb (edgeEndpointPoint eAmb 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb).innerFibration
  have : InnerFibration (pullback.snd qAmb (edgeEndpointPoint eAmb 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb).innerFibration
  have : (pullback qAmb (edgeEndpointPoint eAmb 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  have : (pullback qAmb (edgeEndpointPoint eAmb 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  have hqAmbE : IsCartesianFibration (pullback.snd qAmb eAmb) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb eAmb) hqAmb
  have hWE : IsCartesianFibration (pullback.snd W.hom.hom αL) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback W.hom.hom αL) hW_cart
  have hZE : IsCartesianFibration (pullback.snd Z.hom.hom αL) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom αL) hpL
  obtain ⟨gAmb, hgAmb⟩ := (IntervalCorrespondence.ofEdge qAmb eAmb).exists_isAssociatedRight hqAmbE
  have hAmbCan := ToposShape.ambientUniversalEdgePullback_areHomotopic_canonical.{u + 1} eAmb gAmb hgAmb
  have hFaceNat {A B : SSet.{u + 2}} (f : A ⟶ B) (k : Fin 2) :
      IntervalCorrespondence.intervalFace A k ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
        f ≫ IntervalCorrespondence.intervalFace B k := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have hEdgeNat {A B : SSet.{u + 2}} (f : A ⟶ B) (x : A _⦋0⦌) :
      IntervalCorrespondence.intervalEdge x ≫ (f ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
        IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  let gW : pullback W.hom.hom (edgeEndpointPoint αL 1) ⟶
      pullback W.hom.hom (edgeEndpointPoint αL 0) :=
    eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hePt1) ≫ (wFiberToAmb V).hom ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt1.symm) ≫ gAmb ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ (wFiberToAmb U).inv ≫
      eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hePt0.symm)
  have hgW : (IntervalCorrespondence.ofEdge W.hom.hom αL).IsAssociatedRight gW :=
    isAssociatedRight_pullback_edge hPbW hqAmb αL hePt0 hePt1 heAmbPt0 heAmbPt1 hgAmb
  let gZ_from_W : pullback W.hom.hom (edgeEndpointPoint αL 1) ⟶
      pullback Z.hom.hom (edgeEndpointPoint αL 0) :=
    gW ≫ eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hePt0) ≫ mFiber U ≫
      eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hePt0.symm)
  let gZ_from_gα : pullback Z.hom.hom (edgeEndpointPoint αL 1) ⟶
      pullback Z.hom.hom (edgeEndpointPoint αL 0) :=
    eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hePt1) ≫ (zFiberIso V).inv ≫
      L.map (eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫ g_α ≫
        eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0))) ≫
      (zFiberIso U).hom ≫ eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hePt0.symm)
  have hgZ : (IntervalCorrespondence.ofEdge Z.hom.hom αL).IsAssociatedRight gZ_from_gα :=
    isAssociatedRight_ulift_targetEval hX α hα0 hα1 hg_α hPbZ hePt0 hePt1
  let m1 : pullback W.hom.hom (edgeEndpointPoint αL 1) ⟶
      pullback Z.hom.hom (edgeEndpointPoint αL 1) :=
    eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hePt1) ≫ mFiber V ≫
      eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hePt1.symm)
  let m0 : pullback W.hom.hom (edgeEndpointPoint αL 0) ⟶
      pullback Z.hom.hom (edgeEndpointPoint αL 0) :=
    eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hePt0) ≫ mFiber U ≫
      eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hePt0.symm)
  have hm1_cat : categoricalEquivalences m1 :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (hmFiber_cat V) (categoricalEquivalences.of_isIso _))
  have hm0_fst : m0 ≫ pullback.fst Z.hom.hom (edgeEndpointPoint αL 0) =
      pullback.fst W.hom.hom (edgeEndpointPoint αL 0) ≫ m.left.hom := by
    have key : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ S) (hq : q = sPt U),
        (eqToHom (congrArg (fun r ↦ pullback W.hom.hom r) hq) ≫ mFiber U ≫
          eqToHom (congrArg (fun r ↦ pullback Z.hom.hom r) hq.symm)) ≫
          pullback.fst Z.hom.hom q = pullback.fst W.hom.hom q ≫ m.left.hom := by
      rintro q rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, mFiber, pullback.lift_fst]
    exact key (edgeEndpointPoint αL 0) hePt0
  have hm1_fst : m1 ≫ pullback.fst Z.hom.hom (edgeEndpointPoint αL 1) =
      pullback.fst W.hom.hom (edgeEndpointPoint αL 1) ≫ m.left.hom := by
    have key : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ S) (hq : q = sPt V),
        (eqToHom (congrArg (fun r ↦ pullback W.hom.hom r) hq) ≫ mFiber V ≫
          eqToHom (congrArg (fun r ↦ pullback Z.hom.hom r) hq.symm)) ≫
          pullback.fst Z.hom.hom q = pullback.fst W.hom.hom q ≫ m.left.hom := by
      rintro q rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, mFiber, pullback.lift_fst]
    exact key (edgeEndpointPoint αL 1) hePt1
  have hm_comm : AreHomotopic gZ_from_W (m1 ≫ gZ_from_gα) := by
    have hEq : gZ_from_W = gW ≫ m0 := by dsimp only [gZ_from_W, m0]
    rw [hEq]
    exact areHomotopic_markedMap_associatedRight m hW_rlp hW_cart hpL (fun _ h ↦ h) αL m0 m1 hm1_cat
      hm0_fst hm1_fst hgW hgZ
  have heAmb_eq : eAmb = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc))) ≫
      catInfinity.oppositeIso.{u + 1}.hom := by
    have h1 : catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc)) = e_sc := by
      change ((catInfinity.edgeEquiv _ _).symm (catInfinity.edgeEquiv _ _ _)).val = e_sc
      rw [Equiv.symm_apply_apply]
      exact Equiv.symm_apply_apply SSet.yonedaEquiv e_sc
    rw [h1]
    dsimp only [eAmb, pAmb, p]
    rw [← Category.assoc _ _ catInfinity.oppositeIso.hom,
      ← Category.assoc _ _ catInfinity.oppositeIso.hom]
    congr 1
    rw [← Category.assoc αL, show e_sc = opEdgeMap αL ≫ χCat from rfl,
      SSet.opFunctor.map_comp (f := opEdgeMap αL) (g := χCat), ← Category.assoc]
    congr 1
    have hIso : (opFunctorCompOpFunctorIso.{u + 2}.app (Δ[1] : SSet.{u + 2})).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv := by
      ext ⟨⟨n⟩⟩ x
      let y : (Δ[1] : SSet.{u + 2}) _⦋n⦌ := x
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change (stdSimplex.objEquiv y).toOrderHom i =
        ((stdSimplex.objEquiv y).toOrderHom i.rev.rev).rev.rev
      rw [Fin.rev_rev, Fin.rev_rev]
    calc αL ≫ (opFunctorCompOpFunctorIso.{u + 2}.app S).inv
        = (opFunctorCompOpFunctorIso.{u + 2}.app (Δ[1] : SSet.{u + 2})).inv ≫
            opFunctor.map (opFunctor.map αL) :=
          opFunctorCompOpFunctorIso.{u + 2}.inv.naturality αL
      _ = ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv) ≫
            opFunctor.map (opFunctor.map αL) := by rw [hIso]
      _ = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (opEdgeMap αL) := by
          rw [Category.assoc, ← SSet.opFunctor.map_comp]; rfl
  obtain ⟨hSrcAmb, hTgtAmb, hAmbFun⟩ :=
    ambientOppositeEdgeFunctor_eq_of_catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc))
  have : (L.obj (C_obj V).1).Quasicategory := (quasicategory_ulift_iff _).2 (C_obj V).2
  have : (L.obj (C_obj U).1).Quasicategory := (quasicategory_ulift_iff _).2 (C_obj U).2
  have : (L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (L.obj (fixedTargetArrowFiber (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (isInfinityTopos_targetEvalFiber hX V).quasicategory_ambient
  have : InnerFibration (pullback.snd qAmb (edgeEndpointPoint eAmb 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb).innerFibration
  have : InnerFibration (pullback.snd W.hom.hom (edgeEndpointPoint αL 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback W.hom.hom _) hW_cart).innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint αL 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hpL).innerFibration
  have : (pullback qAmb (edgeEndpointPoint eAmb 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  have : (pullback W.hom.hom (edgeEndpointPoint αL 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd W.hom.hom _)
  have : (pullback Z.hom.hom (edgeEndpointPoint αL 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  let A1 := (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv (edgeEndpointPoint eAmb 1)))).obj
  let A0 := (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv (edgeEndpointPoint eAmb 0)))).obj
  have hA1 : L.obj (C_obj V).1 = A1 := by
    dsimp only [A1]; rw [heAmbPt1, ← hAmbVertex V]; rfl
  have hA0 : L.obj (C_obj U).1 = A0 := by
    dsimp only [A0]; rw [heAmbPt0, ← hAmbVertex U]; rfl
  have hLMapEqToHom : ∀ {Y₁ Y₂ : SSet.{u + 1}} (h : Y₁ = Y₂),
      L.map (eqToHom h) = eqToHom (congrArg L.obj h) := by
    rintro Y₁ Y₂ rfl; simp
  have hFunEq : eqToHom hA1 ≫ L.map (ambientOppositeEdgeFunctor eAmb) ≫ eqToHom hA0.symm =
      L.map (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫
        eqToHom hTgt) := by
    have key : ∀ {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
        (he : e₁ = e₂)
        (h1 : L.obj (C_obj V).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget e₁))).obj)
        (h0 : L.obj (C_obj U).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource e₁))).obj)
        (h1' : L.obj (C_obj V).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget e₂))).obj)
        (h0' : L.obj (C_obj U).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource e₂))).obj),
        eqToHom h1 ≫ L.map (ambientOppositeEdgeFunctor e₁) ≫ eqToHom h0.symm =
          eqToHom h1' ≫ L.map (ambientOppositeEdgeFunctor e₂) ≫ eqToHom h0'.symm := by
      rintro e₁ e₂ rfl h1 h0 h1' h0'; rfl
    have h1' : L.obj (C_obj V).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget
        ((stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc))) ≫
          catInfinity.oppositeIso.{u + 1}.hom)))).obj := by
      rw [← heAmb_eq]; exact hA1
    have h0' : L.obj (C_obj U).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource
        ((stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc))) ≫
          catInfinity.oppositeIso.{u + 1}.hom)))).obj := by
      rw [← heAmb_eq]; exact hA0
    rw [key heAmb_eq hA1 hA0 h1' h0']
    have hMap : eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ L.obj C.1) hTgtAmb.symm) ≫
        L.map (ambientOppositeEdgeFunctor _) ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ L.obj C.1) hSrcAmb) =
        L.map (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc)) := by
      rw [← hLMapEqToHom (congrArg Subtype.val hTgtAmb.symm),
        ← hLMapEqToHom (congrArg Subtype.val hSrcAmb), ← L.map_comp, ← L.map_comp, hAmbFun]
    simp only [L.map_comp]
    rw [hLMapEqToHom hSrc.symm, hLMapEqToHom hTgt, ← hMap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  let r0 : pullback qAmb (edgeEndpointPoint eAmb 0) ⟶
      L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ (wFiberToAmb U).inv ≫
      mFiber U ≫ (zFiberIso U).inv
  have hStep1 : AreHomotopic
      (eqToHom hA1 ≫ ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gAmb ≫ r0)
      (L.map (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫
        eqToHom hTgt ≫ dArrow U)) := by
    have h1 := (hAmbCan.comp_left (eqToHom hA1)).comp_right r0
    have hLHS : eqToHom hA1 ≫ (ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gAmb) ≫ r0 =
        eqToHom hA1 ≫ ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gAmb ≫ r0 := by
      simp only [Category.assoc]
    have hRHS : eqToHom hA1 ≫ (L.map (ambientOppositeEdgeFunctor eAmb) ≫
        ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0)) ≫ r0 =
        L.map (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫
          eqToHom hTgt ≫ dArrow U) := by
      rw [L.map_comp, L.map_comp, L.map_comp, hdArrow_map U]
      have hSplit : eqToHom hA1 ≫ (L.map (ambientOppositeEdgeFunctor eAmb) ≫
          ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0)) ≫ r0 =
          (eqToHom hA1 ≫ L.map (ambientOppositeEdgeFunctor eAmb) ≫ eqToHom hA0.symm) ≫
            (eqToHom hA0 ≫ ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0) ≫ r0) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hSplit, hFunEq]
      simp only [L.map_comp, Category.assoc]
      congr 3
      dsimp only [dArrowL, r0]
      have hAux : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
          (hq : q = sPt U ≫ pAmb)
          (hA0' : L.obj (C_obj U).1 = (ambientMarkedValue (coherentNerveVertexEquiv
            ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv q))).obj),
          eqToHom hA0' ≫ ambientUniversalFiberComparison.{u + 1} q ≫
            eqToHom (congrArg (fun r ↦ pullback qAmb r) hq) ≫ (wFiberToAmb U).inv ≫
            mFiber U ≫ (zFiberIso U).inv =
          eqToHom (by rw [← hAmbVertex U]; rfl) ≫
            ambientUniversalFiberComparison.{u + 1} (sPt U ≫ pAmb) ≫ (wFiberToAmb U).inv ≫
            mFiber U ≫ (zFiberIso U).inv := by
        rintro q rfl hA0'; simp only [eqToHom_refl, Category.id_comp]
      exact hAux (edgeEndpointPoint eAmb 0) heAmbPt0 hA0
    rw [← hLHS, ← hRHS]
    exact h1
  have hStep2 : AreHomotopic
      (eqToHom hA1 ≫ ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gAmb ≫ r0)
      (L.map (dArrow V ≫ eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫
        g_α ≫ eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0)))) := by
    let pre : L.obj (C_obj V).1 ⟶ pullback W.hom.hom (edgeEndpointPoint αL 1) :=
      eqToHom (by rw [← hAmbVertex V]; rfl) ≫
        ambientUniversalFiberComparison.{u + 1} (sPt V ≫ pAmb) ≫ (wFiberToAmb V).inv ≫
        eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hePt1.symm)
    let post : pullback Z.hom.hom (edgeEndpointPoint αL 0) ⟶
        L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
      eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hePt0) ≫ (zFiberIso U).inv
    have hL : pre ≫ gZ_from_W ≫ post =
        eqToHom hA1 ≫ ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gAmb ≫ r0 := by
      have hAux : ∀ (q1 q0 : (Δ[0] : SSet.{u + 2}) ⟶ S)
          (hq1 : q1 = sPt V) (hq0 : q0 = sPt U)
          (e1 e0 : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
          (he1 : e1 = sPt V ≫ pAmb) (he0 : e0 = sPt U ≫ pAmb)
          (hA1' : L.obj (C_obj V).1 = (ambientMarkedValue (coherentNerveVertexEquiv
            ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv e1))).obj)
          (g : pullback qAmb e1 ⟶ pullback qAmb e0),
          (eqToHom (by rw [← hAmbVertex V]; rfl) ≫
            ambientUniversalFiberComparison.{u + 1} (sPt V ≫ pAmb) ≫ (wFiberToAmb V).inv ≫
            eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hq1.symm)) ≫
          ((eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hq1) ≫ (wFiberToAmb V).hom ≫
            eqToHom (congrArg (fun q ↦ pullback qAmb q) he1.symm) ≫ g ≫
            eqToHom (congrArg (fun q ↦ pullback qAmb q) he0) ≫ (wFiberToAmb U).inv ≫
            eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hq0.symm)) ≫
            eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hq0) ≫ mFiber U ≫
            eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hq0.symm)) ≫
          (eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hq0) ≫ (zFiberIso U).inv) =
          eqToHom hA1' ≫ ambientUniversalFiberComparison.{u + 1} e1 ≫ g ≫
            (eqToHom (congrArg (fun q ↦ pullback qAmb q) he0) ≫ (wFiberToAmb U).inv ≫
              mFiber U ≫ (zFiberIso U).inv) := by
        rintro _ _ rfl rfl _ _ rfl rfl hA1' g
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
          Iso.inv_hom_id_assoc]
      exact hAux _ _ hePt1 hePt0 _ _ heAmbPt1 heAmbPt0 hA1 gAmb
    have hR : pre ≫ (m1 ≫ gZ_from_gα) ≫ post =
        L.map (dArrow V ≫ eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫
          g_α ≫ eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0))) := by
      rw [L.map_comp, hdArrow_map V]
      let aV : L.obj (C_obj V).1 ⟶ pullback W.hom.hom (sPt V) :=
        eqToHom (by rw [← hAmbVertex V]; rfl) ≫
          ambientUniversalFiberComparison.{u + 1} (sPt V ≫ pAmb) ≫ (wFiberToAmb V).inv
      let f_mid : L.obj (fixedTargetArrowFiber (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⟶
          L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
        L.map (eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα1.symm)) ≫ g_α ≫
          eqToHom (congrArg fixedTargetArrowFiber (congrArg SSet.const hα0)))
      have hAux : ∀ (q1 q0 : (Δ[0] : SSet.{u + 2}) ⟶ S)
          (hq1 : q1 = sPt V) (hq0 : q0 = sPt U)
          (a : L.obj (C_obj V).1 ⟶ pullback W.hom.hom (sPt V))
          (fm : L.obj (fixedTargetArrowFiber (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⟶
            L.obj (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))),
          (a ≫ eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hq1.symm)) ≫
          ((eqToHom (congrArg (fun q ↦ pullback W.hom.hom q) hq1) ≫ mFiber V ≫
            eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hq1.symm)) ≫
            (eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hq1) ≫ (zFiberIso V).inv ≫
              fm ≫ (zFiberIso U).hom ≫ eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hq0.symm))) ≫
          (eqToHom (congrArg (fun q ↦ pullback Z.hom.hom q) hq0) ≫ (zFiberIso U).inv) =
          (a ≫ mFiber V ≫ (zFiberIso V).inv) ≫ fm := by
        rintro _ _ rfl rfl a fm
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
          Iso.hom_inv_id]
      simpa only [pre, m1, gZ_from_gα, post, dArrowL, aV, f_mid, Category.assoc] using
        hAux _ _ hePt1 hePt0 aV f_mid
    rw [← hL, ← hR]
    exact (hm_comm.comp_left pre).comp_right post
  exact hStep1.symm.trans hStep2

/-- Helper: a single fixed base autoequivalence `b_X : X ≃ X` and per-object equivalences
`d_U : C_U ≃ X_{/U}` intertwining the structure map `e_vU : X ⟶ C_U` of `etaleSliceFunctor hX`
with `b_X ≫ π_U^*` for EVERY object `U` of `X`. -/
private theorem exists_globalSliceIdentification_etaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ b_X : X ⟶ X, categoricalEquivalences b_X ∧
      ∀ U : X _⦋0⦌,
        let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι).app
          (op ⦋0⦌) (sliceBaseOpVertex U))
        let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
        let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map lTopEt.{u}.ι
        have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
          have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
            congrArg Subtype.val eL_U.src_eq
          exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
            (vertexEquiv_lTopVertex (LTopStrict.of hX)))
        have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 = C_U.1 := by
          have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
              (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
          have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
              ((sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
            congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
          exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
        ∃ (d_U : C_U.1 ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (π_U : GeometricMorphism.{u, u + 1}
            (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X),
          categoricalEquivalences d_U ∧
          IsQuasicategoryLeftAdjoint
            (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
            π_U.inverseImage ∧
          AreHomotopic
            (eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU ≫ d_U)
            (b_X ≫ π_U.inverseImage) := by
  have := hX.quasicategory_ambient
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let S := sliceBase X
  let χCat := sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι
  let C_obj (U : X _⦋0⦌) : SmallQuasicategory.{u + 1} :=
    catInfinity.vertexEquiv (χCat.app (op ⦋0⦌) (sliceBaseOpVertex U))
  obtain ⟨dArrow, hdArrow_cat, hdArrow_nat⟩ := exists_dArrow_and_nat hX
  -- Now finish `exists_globalSliceIdentification_etaleSliceFunctor` from `dArrow` + `hdArrow_nat`!
  obtain ⟨t₀, ht₀⟩ := hX.connectivityAmbient.exists_isFinal
  let vT := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex t₀)
  let eL_T := (undercategoryVertexEdge (etaleVertex hX) vT).map lTopEt.{u}.ι
  have hDomT : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_T.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_T.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_T.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodT : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_T.edge.1)).1 = (C_obj t₀).1 := by
    have hpT : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vT =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex t₀) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_T.edge.1 =
        χCat.app (op ⦋0⦌) (sliceBaseOpVertex t₀) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vT).tgt_eq.trans hpT)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  let : (C_obj t₀).1.Quasicategory := (C_obj t₀).2
  let : (fixedTargetArrowFiber (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX t₀).quasicategory_ambient
  let : (simplicialOvercategory (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨uT_inv, huT_inv, hUT1, hUT2⟩ :=
    exists_homotopyInverse' (categoricalEquivalences_targetEvalFiber_comparison hX t₀)
  have hprojT : categoricalEquivalences (simplicialOvercategoryProjection
      (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rw [SSet.rlp_monomorphisms]; exact
        (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t₀).1 ht₀)
  have hFT_cat : categoricalEquivalences (lTopEdgeInverseImage eL_T) := by
    have hIso := etaleSliceFunctor_at_final_isIso hX ht₀
    have hIsoL : IsIso (homMk eL_T) := (isIso_homMk_lTopEt_iff _).1 hIso
    have hIsoCat : IsIso (homMk (eL_T.map LTop.{u}.ι)) := (isIso_homMk_LTop_iff _).1 hIsoL
    let F := lTopEdgeInverseImage eL_T
    have hEqEdge : (eL_T.map LTop.{u}.ι).edge = SSet.yonedaEquiv (catInfinityEdgeOf F) := by
      change eL_T.edge.1 = SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm
        (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex eL_T.edge.1))).val
      rw [Equiv.symm_apply_apply]
      exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have hIso2 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf F)))) := by
      have key {a b a' b' : (largeCatInfinity.{u}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
          (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
        obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
        obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
        obtain rfl := Edge.ext hk
        exact hi
      exact key _ _ hEqEdge hIsoCat
    have : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_T.edge.1)).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    have : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_T.edge.1)).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    exact (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 hIso2
  let b_X : X ⟶ X :=
    eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT ≫ dArrow t₀ ≫ uT_inv ≫
      simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hb_X_cat : categoricalEquivalences b_X :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hFT_cat
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ (hdArrow_cat t₀)
            (categoricalEquivalences.comp_mem _ _ huT_inv hprojT))))
  refine ⟨b_X, hb_X_cat, fun U ↦ ?_⟩
  -- For any `U`, pick `α : U ⟶ t₀` in `X` and chase the 2-simplex `etaleSliceFunctor(op α)`!
  obtain ⟨eα, heα1, heα0⟩ := IsFinal.exists_hom ht₀ U
  let α : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm eα
  have hα0 : edgeVertex α 0 = U := by
    rw [edgeVertex_zero_eq, ← delta_yonedaEquiv_local 1 α, Equiv.apply_symm_apply]; exact heα1
  have hα1 : edgeVertex α 1 = t₀ := by
    rw [edgeVertex_one_eq, ← delta_yonedaEquiv_local 0 α, Equiv.apply_symm_apply]; exact heα0
  have : (fixedTargetArrowFiber (edgeEndpointPoint α 0)).Quasicategory := by
    change (fixedTargetArrowFiber (SSet.const (edgeVertex α 0))).Quasicategory
    rw [hα0]; exact (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (fixedTargetArrowFiber (edgeEndpointPoint α 1)).Quasicategory := by
    change (fixedTargetArrowFiber (SSet.const (edgeVertex α 1))).Quasicategory
    rw [hα1]; exact (isInfinityTopos_targetEvalFiber hX t₀).quasicategory_ambient
  obtain ⟨gArr, hgArr⟩ := (arrowPullbackCorrespondence α).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval X) α)
      (isCartesianFibration_targetEval hX))
  obtain ⟨gSl, hgSl⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hX) α
  obtain ⟨π_U, hπ_U, -⟩ := hX.exists_geometricMorphism_slice U
  obtain ⟨π_t, hπ_t, -⟩ := hX.exists_geometricMorphism_slice t₀
  have : (C_obj U).1.Quasicategory := (C_obj U).2
  have : (fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX U).quasicategory_ambient
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨uU_inv, huU_inv, hUU1, hUU2⟩ :=
    exists_homotopyInverse' (categoricalEquivalences_targetEvalFiber_comparison hX U)
  let d_U : (C_obj U).1 ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    dArrow U ≫ uU_inv
  have hd_U : categoricalEquivalences d_U :=
    categoricalEquivalences.comp_mem _ _ (hdArrow_cat U) huU_inv
  refine ⟨d_U, π_U, hd_U, hπ_U, ?_⟩
  -- Build the 2-simplex `τ` in `largeCatInfinity` from `etaleSliceFunctor hX` on `op α`:
  let αL : (Δ[1] : SSet.{u + 2}) ⟶ S := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map α
  let αOp : (Δ[1] : SSet.{u + 2}) ⟶ S.op := opEdgeMap αL
  have hαOp_src : S.op.δ 1 (SSet.yonedaEquiv αOp) = sliceBaseOpVertex t₀ := by
    rw [delta_yonedaEquiv_local, opEdgeMap_δ_one, edgeVertex_ulift_one, hα1]; rfl
  have hαOp_tgt : S.op.δ 0 (SSet.yonedaEquiv αOp) = sliceBaseOpVertex U := by
    rw [delta_yonedaEquiv_local, opEdgeMap_δ_zero, edgeVertex_ulift_zero, hα0]; rfl
  let e_α : Edge (sliceBaseOpVertex t₀) (sliceBaseOpVertex U) :=
    Edge.mk (SSet.yonedaEquiv αOp) hαOp_src hαOp_tgt
  let e_χ := e_α.map (etaleSliceFunctor hX)
  let τ : (lTopEt.{u} : SSet.{u + 2}) _⦋2⦌ :=
    SSet.yonedaEquiv ((simplicialJoinStdIso 0 1).inv ≫
      (simplicialUndercategoryHomEquiv _ Δ[1] (SSet.yonedaEquiv.symm e_χ.edge)).val)
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map lTopEt.{u}.ι
  have hδ₂ : (lTopEt.{u} : SSet.{u + 2}).δ 2 τ = (undercategoryVertexEdge (etaleVertex hX) vT).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0] at hNat
    have hδ : stdSimplex.δ (2 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
      congrArg stdSimplex.map (by decide)
    rw [hδ]
    have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [hNat', Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_χ.edge =
        SSet.yonedaEquiv.symm vT := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_χ.src_eq
    rw [hsrc, ← simplicialUndercategoryVertexEquiv_apply_val]; rfl
  have hδ₁ : (lTopEt.{u} : SSet.{u + 2}).δ 1 τ = (undercategoryVertexEdge (etaleVertex hX) vU).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0] at hNat
    have hδ : stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
      congrArg stdSimplex.map (by decide)
    rw [hδ]
    have hNat' : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) ≫
        (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [hNat', Category.assoc, ← simplicialUndercategoryHomEquiv_naturality]
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_χ.edge =
        SSet.yonedaEquiv.symm vU := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_χ.tgt_eq
    rw [htgt, ← simplicialUndercategoryVertexEquiv_apply_val]; rfl
  have hδ₀ : (lTopEt.{u} : SSet.{u + 2}).δ 0 τ = (e_α.map (sliceClassifier hX)).edge := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [h0, ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋1⦌)) e_α.edge
  let σCat : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    SSet.yonedaEquiv.symm τ.1.1
  let e_sc : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := αOp ≫ χCat
  have hSrcSC_v : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e_sc) =
      χCat.app (op ⦋0⦌) (sliceBaseOpVertex t₀) := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    change SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ αOp) ≫ χCat) = _
    rw [SSet.yonedaEquiv_comp, opEdgeMap_δ_one, edgeVertex_ulift_one, hα1]; rfl
  have hTgtSC_v : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e_sc) =
      χCat.app (op ⦋0⦌) (sliceBaseOpVertex U) := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    change SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ αOp) ≫ χCat) = _
    rw [SSet.yonedaEquiv_comp, opEdgeMap_δ_zero, edgeVertex_ulift_zero, hα0]; rfl
  have hSrcSC : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv e_sc))).1 = (C_obj t₀).1 := congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hSrcSC_v
  have hTgtSC : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv e_sc))).1 = (C_obj U).1 := congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) hTgtSC_v
  have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_U.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 = (C_obj U).1 := by
    have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
        χCat.app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  have hTri : AreHomotopic
      (eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU)
      ((eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT) ≫
        (eqToHom hSrcSC.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫ eqToHom hTgtSC)) := by
    let C₀ : SmallQuasicategory.{u + 1} := (LTopStrict.of hX).val
    let fT : C₀.1 ⟶ (C_obj t₀).1 := eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT
    let gSC : (C_obj t₀).1 ⟶ (C_obj U).1 :=
      eqToHom hSrcSC.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫ eqToHom hTgtSC
    let hU : C₀.1 ⟶ (C_obj U).1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
    have key : ∀ {A B : SmallQuasicategory.{u + 1}} (e : (largeCatInfinity.{u}) _⦋1⦌)
        (hA : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) = A)
        (hB : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) = B),
        SSet.yonedaEquiv.symm e = ((catInfinity.edgeEquiv A B).symm
          (eqToHom (congrArg Subtype.val hA).symm ≫ catInfinityOneSimplexFunctor e ≫
            eqToHom (congrArg Subtype.val hB))).val := by
      rintro A B e rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, catInfinityOneSimplexFunctor]
      exact (congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply
        (coherentEdgeOfSimplex e))).symm
    have hf2 : stdSimplex.δ (2 : Fin 3) ≫ σCat = ((catInfinity.edgeEquiv C₀ (C_obj t₀)).symm fT).val := by
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ σCat = SSet.yonedaEquiv.symm eL_T.edge.1 := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg (fun z ↦ z.1.1) hδ₂
      rw [h1]
      exact key eL_T.edge.1
        ((congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL_T.src_eq)).trans
          (vertexEquiv_lTopVertex (LTopStrict.of hX)))
        (by
          have hpT : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vT =
              (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex t₀) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
          exact congrArg catInfinity.vertexEquiv (congrArg (fun z ↦ z.1.1)
            ((undercategoryVertexEdge (etaleVertex hX) vT).tgt_eq.trans hpT)))
    have hg0 : stdSimplex.δ (0 : Fin 3) ≫ σCat = ((catInfinity.edgeEquiv (C_obj t₀) (C_obj U)).symm gSC).val := by
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ σCat = e_sc := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
        exact congrArg (fun z ↦ z.1.1) hδ₀
      rw [h1, ← Equiv.symm_apply_apply SSet.yonedaEquiv e_sc]
      exact key (SSet.yonedaEquiv e_sc)
        (congrArg catInfinity.vertexEquiv hSrcSC_v)
        (congrArg catInfinity.vertexEquiv hTgtSC_v)
    have hh1 : stdSimplex.δ (1 : Fin 3) ≫ σCat = ((catInfinity.edgeEquiv C₀ (C_obj U)).symm hU).val := by
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ σCat = SSet.yonedaEquiv.symm eL_U.edge.1 := by
        apply SSet.yonedaEquiv.injective
        rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg (fun z ↦ z.1.1) hδ₁
      rw [h1]
      exact key eL_U.edge.1
        ((congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL_U.src_eq)).trans
          (vertexEquiv_lTopVertex (LTopStrict.of hX)))
        (by
          have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
              (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
          exact congrArg catInfinity.vertexEquiv (congrArg (fun z ↦ z.1.1)
            ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)))
    exact show AreHomotopic hU (fT ≫ gSC) from areHomotopic_catInfinity_twoSimplex σCat hf2 hg0 hh1
  -- Chain `hTri`, `hdArrow_nat`, `areHomotopic_slicePullback_arrowPullback`, and `areHomotopic_slicePullback_toFinal`!
  have hNat := hdArrow_nat α hα0 hα1 gArr hgArr hSrcSC hTgtSC
  have hArrSl := areHomotopic_slicePullback_arrowPullback (isCartesianFibration_targetEval hX) α
    gSl hgSl gArr hgArr
  -- Cast `π_t`, `π_U` to `edgeEndpointPoint α 1`, `edgeEndpointPoint α 0` and apply `areHomotopic_slicePullback_toFinal`!
  have hPt0 : edgeEndpointPoint α 0 = SSet.const U := congrArg SSet.const hα0
  have hPt1 : edgeEndpointPoint α 1 = SSet.const t₀ := congrArg SSet.const hα1
  have hSlToFin : AreHomotopic
      (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ π_U.inverseImage)
      (eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
        eqToHom (congrArg simplicialOvercategory hPt0)) := by
    have h1' : AreHomotopic
        (π_t.inverseImage ≫ eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
          eqToHom (congrArg simplicialOvercategory hPt0))
        π_U.inverseImage := by
      have aux : ∀ (q₁ q₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)
          (hq₁ : q₁ = SSet.const t₀) (hq₀ : q₀ = SSet.const U)
          (g : simplicialOvercategory q₁ ⟶ simplicialOvercategory q₀)
          (hg : ∀ (π₁ : GeometricMorphism.{u, u + 1} (simplicialOvercategory q₁) X)
              (h₁ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection q₁) π₁.inverseImage)
              (π₀ : GeometricMorphism.{u, u + 1} (simplicialOvercategory q₀) X)
              (h₀ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection q₀) π₀.inverseImage),
              AreHomotopic (π₁.inverseImage ≫ g) π₀.inverseImage),
          AreHomotopic (π_t.inverseImage ≫ eqToHom (congrArg simplicialOvercategory hq₁.symm) ≫ g ≫
            eqToHom (congrArg simplicialOvercategory hq₀)) π_U.inverseImage := by
        rintro q₁ q₀ rfl rfl g hg
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hg π_t hπ_t π_U hπ_U
      exact aux (edgeEndpointPoint α 1) (edgeEndpointPoint α 0) hPt1 hPt0 gSl fun π₁ h₁ π₀ h₀ ↦
        (areHomotopic_slicePullback_toFinal hX α (by rw [hα1]; exact ht₀) hgSl π₁ h₁ π₀ h₀).2
    have hProjInv : AreHomotopic
        (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ π_t.inverseImage)
        (𝟙 _) := by
      obtain ⟨s, hs, h1s, h2s⟩ := exists_homotopyInverse' hprojT
      have hEq : AreHomotopic π_t.inverseImage s :=
        hπ_t.areHomotopic_rightAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id h1s h2s)
      exact (hEq.comp_left _).trans h1s
    have h2 := (h1'.comp_left (simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X))).symm
    have h3 : AreHomotopic
        ((simplicialOvercategoryProjection (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ π_t.inverseImage) ≫
          eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
            eqToHom (congrArg simplicialOvercategory hPt0))
        (eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
          eqToHom (congrArg simplicialOvercategory hPt0)) := by
      simpa only [Category.id_comp] using hProjInv.comp_right _
    exact h2.trans (by simpa only [Category.assoc] using h3)
  have hCompSl : AreHomotopic
      (uT_inv ≫ eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
        eqToHom (congrArg simplicialOvercategory hPt0))
      (eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
        eqToHom (congrArg fixedTargetArrowFiber hPt0) ≫ uU_inv) := by
    have hA : AreHomotopic
        (eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
          eqToHom (congrArg simplicialOvercategory hPt0) ≫
            overcategoryToFixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryToFixedTargetArrowFiber (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt0)) := by
      have aux : ∀ (q₁ q₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)
          (hq₁ : q₁ = SSet.const t₀) (hq₀ : q₀ = SSet.const U)
          (gS : simplicialOvercategory q₁ ⟶ simplicialOvercategory q₀)
          (gA : fixedTargetArrowFiber q₁ ⟶ fixedTargetArrowFiber q₀)
          [Quasicategory (fixedTargetArrowFiber q₀)],
          AreHomotopic (gS ≫ overcategoryToFixedTargetArrowFiber q₀)
            (overcategoryToFixedTargetArrowFiber q₁ ≫ gA) →
          AreHomotopic
            (eqToHom (congrArg simplicialOvercategory hq₁.symm) ≫ gS ≫
              eqToHom (congrArg simplicialOvercategory hq₀) ≫
                overcategoryToFixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
            (overcategoryToFixedTargetArrowFiber (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
              eqToHom (congrArg fixedTargetArrowFiber hq₁.symm) ≫ gA ≫
              eqToHom (congrArg fixedTargetArrowFiber hq₀)) := by
        rintro q₁ q₀ rfl rfl gS gA _ h
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
      exact aux (edgeEndpointPoint α 1) (edgeEndpointPoint α 0) hPt1 hPt0 gSl gArr hArrSl
    have hB := (hA.comp_left uT_inv).comp_right uU_inv
    have hL : AreHomotopic
        (uT_inv ≫ eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
          eqToHom (congrArg simplicialOvercategory hPt0))
        (uT_inv ≫ (eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
          eqToHom (congrArg simplicialOvercategory hPt0) ≫
            overcategoryToFixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫ uU_inv) := by
      simpa only [Category.assoc, Category.comp_id] using
        (hUU1.symm.comp_left (uT_inv ≫ eqToHom (congrArg simplicialOvercategory hPt1.symm) ≫ gSl ≫
          eqToHom (congrArg simplicialOvercategory hPt0)))
    have hR : AreHomotopic
        (uT_inv ≫ (overcategoryToFixedTargetArrowFiber (SSet.const t₀ : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt0)) ≫ uU_inv)
        (eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt0) ≫ uU_inv) := by
      simpa only [Category.assoc, Category.id_comp] using
        (hUT2.comp_right (eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt0) ≫ uU_inv))
    exact hL.trans (hB.trans hR)
  -- Put the 4 pieces together!
  have h1 := hTri.comp_right d_U
  have h2 : AreHomotopic
      (((eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT) ≫
        (eqToHom hSrcSC.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫ eqToHom hTgtSC)) ≫
        d_U)
      ((eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT) ≫
        (dArrow t₀ ≫ eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt0) ≫ uU_inv)) := by
    have hNat' := (hNat.comp_right uU_inv).comp_left
      (eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT)
    simpa only [d_U, Category.assoc] using hNat'
  have h3 : AreHomotopic
      ((eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT) ≫
        (dArrow t₀ ≫ eqToHom (congrArg fixedTargetArrowFiber hPt1.symm) ≫ gArr ≫
          eqToHom (congrArg fixedTargetArrowFiber hPt0) ≫ uU_inv))
      (b_X ≫ π_U.inverseImage) := by
    have hA := hCompSl.symm.comp_left (eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT ≫ dArrow t₀)
    have hB := hSlToFin.symm.comp_left (eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT ≫ dArrow t₀ ≫ uT_inv)
    simpa only [b_X, Category.assoc] using hA.trans (by simpa only [Category.assoc] using hB)
  have h1' : AreHomotopic
      (eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU ≫ d_U)
      (((eqToHom hDomT.symm ≫ lTopEdgeInverseImage eL_T ≫ eqToHom hCodT) ≫
        (eqToHom hSrcSC.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_sc) ≫ eqToHom hTgtSC)) ≫
        d_U) := by
    simpa only [Category.assoc] using h1
  exact h1'.trans (h2.trans h3)

/-- **Essential surjectivity of `etaleSliceFunctor hX`** (HTT Remark 6.3.5.10):
every object of `(lTopEt)_{X/}` is isomorphic in `HomotopyCategory` to
`(etaleSliceFunctor hX)(U)` for some object `U` of `X`. -/
theorem isEssentiallySurjective_etaleSliceFunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    ∀ y : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))).HomotopyCategory,
    ∃ U : X _⦋0⦌, Nonempty ((mapHomotopyCategory (etaleSliceFunctor hX)).obj
      (HomotopyCategory.mk (sliceBaseOpVertex U)) ≅ y) := by
  have := hX.quasicategory_ambient
  have : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨b_X, hb_X_cat, hSliceId⟩ := exists_globalSliceIdentification_etaleSliceFunctor hX
  obtain ⟨b_X_inv, hb_X_inv_cat, hb_inv1, hb_inv2⟩ := exists_homotopyInverse' hb_X_cat
  intro y
  induction y using HomotopyCategory.rec with | mk v =>
  let e_v := undercategoryVertexEdge (etaleVertex hX) v
  let eL_v := e_v.map lTopEt.{u}.ι
  have he_v_et : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage eL_v) :=
    (edge_mem_lTopEt_iff eL_v).1 e_v.edge.2
  obtain ⟨φ, hφ_inv, hφ_et⟩ := he_v_et
  have hDom : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_v.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_v.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_v.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  let Y := (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_v.edge.1)).1
  have hY : IsInfinityTopos.{u, u + 1} Y := φ.sourceTopos
  have hY_q : Y.Quasicategory := hY.quasicategory_ambient
  let φ' : GeometricMorphism.{u, u + 1} Y X :=
    { sourceTopos := hY
      targetTopos := hX
      pushforward := φ.pushforward ≫ eqToHom hDom
      inverseImage := eqToHom hDom.symm ≫ φ.inverseImage
      adjunction := by
        have key : ∀ {A : SSet.{u + 1}} [A.Quasicategory] (hA : A = X)
            (f : A ⟶ Y) (g : Y ⟶ A), IsQuasicategoryLeftAdjoint f g →
            IsQuasicategoryLeftAdjoint (eqToHom hA.symm ≫ f) (g ≫ eqToHom hA) := by
          rintro A _ rfl f g hfg; simpa using hfg
        have := φ.targetTopos.quasicategory_ambient
        exact key hDom φ.inverseImage φ.pushforward φ.adjunction
      leftExact := by
        have key : ∀ {A : SSet.{u + 1}} (hA : A = X) (f : A ⟶ Y),
            IsLeftExact f → IsLeftExact (eqToHom hA.symm ≫ f) := by
          rintro A rfl f hf; simpa using hf
        exact key hDom φ.inverseImage φ.leftExact }
  have hφ'_et : φ'.IsEtale := by
    have key : ∀ {A : SSet.{u + 1}} [A.Quasicategory] (hA : A = X)
        (ψ : GeometricMorphism.{u, u + 1} Y A), ψ.IsEtale →
        (GeometricMorphism.mk ψ.sourceTopos hX (ψ.pushforward ≫ eqToHom hA)
          (eqToHom hA.symm ≫ ψ.inverseImage) (by subst hA; simpa using ψ.adjunction)
          (by subst hA; simpa using ψ.leftExact)).IsEtale := by
      rintro A _ rfl ψ hψ
      obtain ⟨U, e, he, hadj⟩ := hψ
      exact ⟨U, e, he, by simpa using hadj⟩
    have := φ.targetTopos.quasicategory_ambient
    exact key hDom φ hφ_et
  -- Twist `φ'` by `b_X_inv : X ≃ X` (which is an étale equivalence) and apply `exists_sliceEquivalence_of_isEtale`!
  have hb_inv_et : IsEtaleLeftGeometricMorphism.{u, u + 1} b_X_inv :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hX hX hb_X_inv_cat
  have hTwisted_et : IsEtaleLeftGeometricMorphism.{u, u + 1} (b_X_inv ≫ φ'.inverseImage) :=
    isEtaleLeftGeometricMorphism_comp hb_inv_et
      ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage hX hY φ'.inverseImage).2
        ⟨.of_geometricMorphism φ', hφ'_et⟩)
  obtain ⟨ψ, hψ_inv, hψ_et⟩ := hTwisted_et
  obtain ⟨U, π_U, eYU, hπ_U, heYU, hCommYU, -⟩ := exists_sliceEquivalence_of_isEtale ψ hψ_et
  refine ⟨U, ?_⟩
  obtain ⟨d_U, π_U', hd_U, hπ_U', hSliceU⟩ := hSliceId U
  have := quasicategory_simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hπEq : AreHomotopic π_U'.inverseImage π_U.inverseImage :=
    hπ_U'.areHomotopic_rightAdjoint hπ_U
  obtain ⟨eYU_inv, heYU_inv, heYU1, heYU2⟩ := exists_homotopyInverse' heYU
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let e_vU := undercategoryVertexEdge (etaleVertex hX) vU
  let eL_U := e_vU.map lTopEt.{u}.ι
  let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex U))
  have hC_U : IsInfinityTopos.{u, u + 1} C_U.1 :=
    (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ lTopEt.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)).2
  have := C_U.2
  have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_U.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 = C_U.1 := by
    have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
        ((sliceClassifier hX ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  -- Build the equivalence `w : C_U ≃ Y` satisfying `e_vU ≫ w ≃ φ'.inverseImage`!
  let w : C_U.1 ⟶ Y := d_U ≫ eYU_inv
  have hw_cat : categoricalEquivalences w :=
    categoricalEquivalences.comp_mem _ _ hd_U heYU_inv
  have hw_comm : AreHomotopic
      (eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU ≫ w)
      φ'.inverseImage := by
    have h1 : AreHomotopic
        (eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU ≫ w)
        (b_X ≫ π_U.inverseImage ≫ eYU_inv) := by
      have hA := (hSliceU.trans (hπEq.comp_left b_X)).comp_right eYU_inv
      simpa only [w, Category.assoc] using hA
    have h2 : AreHomotopic (b_X ≫ π_U.inverseImage ≫ eYU_inv)
        (b_X ≫ (b_X_inv ≫ φ'.inverseImage) ≫ eYU ≫ eYU_inv) := by
      have hB : AreHomotopic π_U.inverseImage ((b_X_inv ≫ φ'.inverseImage) ≫ eYU) := by
        rw [← hψ_inv]; exact hCommYU.symm
      simpa only [Category.assoc] using (hB.comp_right eYU_inv).comp_left b_X
    have h3 : AreHomotopic (b_X ≫ (b_X_inv ≫ φ'.inverseImage) ≫ eYU ≫ eYU_inv)
        ((b_X ≫ b_X_inv) ≫ φ'.inverseImage) := by
      have hC : AreHomotopic (eYU ≫ eYU_inv) (𝟙 Y) := heYU1
      simpa only [Category.assoc, Category.comp_id] using
        (hC.comp_left (b_X ≫ b_X_inv ≫ φ'.inverseImage))
    have h4 : AreHomotopic ((b_X ≫ b_X_inv) ≫ φ'.inverseImage) φ'.inverseImage := by
      simpa only [Category.id_comp] using hb_inv1.comp_right φ'.inverseImage
    exact h1.trans (h2.trans (h3.trans h4))
  -- Realize `w : C_U ≃ Y` as an isomorphism edge `e_w` in `lTopEt`, lift to `(lTopEt)_{vX/}`,
  -- and apply `isIso_homMk_of_isLeftFibration`!
  have hw_et : IsEtaleLeftGeometricMorphism.{u, u + 1} w :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hC_U hY hw_cat
  have hw_inv : IsInverseImageFunctor w :=
    ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage hC_U hY w).1 hw_et).1
  let eL_w0 : Edge (lTopVertex (LTopStrict.of hC_U)) (lTopVertex (LTopStrict.of hY)) :=
    lTopEdge (X := LTopStrict.of hC_U) (Y := LTopStrict.of hY) hw_inv
  have hSrc_w : lTopVertex (LTopStrict.of hC_U) =
      ((simplicialUndercategoryProjection _).app (op ⦋0⦌) vU).1 := by
    apply Subtype.ext; apply catInfinity.vertexEquiv.injective
    have h1 := vertexEquiv_lTopVertex (LTopStrict.of hC_U)
    have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    rw [hpU]
    exact h1
  have hTgt_w : lTopVertex (LTopStrict.of hY) =
      ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v).1 := by
    apply Subtype.ext; apply catInfinity.vertexEquiv.injective
    have h1 := vertexEquiv_lTopVertex (LTopStrict.of hY)
    have h0 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_v.edge.1 =
        ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v).1.1 :=
      congrArg Subtype.val eL_v.tgt_eq
    exact h1.trans (congrArg catInfinity.vertexEquiv h0)
  let eL_w : Edge ((simplicialUndercategoryProjection _).app (op ⦋0⦌) vU).1
      ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v).1 :=
    Edge.mk eL_w0.edge (eL_w0.src_eq.trans hSrc_w) (eL_w0.tgt_eq.trans hTgt_w)
  have heL_w_mem : eL_w.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
    rw [edge_mem_lTopEt_iff]
    refine (isEtaleLeftGeometricMorphism_lTopEdgeInverseImage_congr eL_w0 eL_w rfl).1 ?_
    rw [lTopEdgeInverseImage_eq_lTopEdgeFunctor, lTopEdgeFunctor_lTopEdge]
    exact hw_et
  let e_w : Edge ((simplicialUndercategoryProjection _).app (op ⦋0⦌) vU)
      ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v) :=
    Edge.mk ⟨eL_w.edge, heL_w_mem⟩ (Subtype.ext eL_w.src_eq) (Subtype.ext eL_w.tgt_eq)
  have he_w_iso : IsIso (homMk e_w) := by
    rw [isIso_homMk_lTopEt_iff]
    have h1 : e_w.map lTopEt.{u}.ι = eL_w := Edge.ext rfl
    rw [h1, isIso_homMk_LTop_iff]
    have hEqEdge : (eL_w.map LTop.{u}.ι).edge =
        SSet.yonedaEquiv (catInfinityEdgeOf (C := (LTopStrict.of hC_U).val)
          (D := (LTopStrict.of hY).val) w) := by
      let ce : CoherentNerveEdge (LTopStrict.of hC_U).val (LTopStrict.of hY).val :=
        ⟨SSet.yonedaEquiv.symm (eL_w0.map LTop.{u}.ι).edge,
          by
            change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
              SSet.yonedaEquiv.symm (eL_w0.map LTop.{u}.ι).edge)) = _
            rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, (eL_w0.map LTop.{u}.ι).src_eq]
            exact vertexEquiv_lTopVertex _,
          by
            change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
              SSet.yonedaEquiv.symm (eL_w0.map LTop.{u}.ι).edge)) = _
            rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, (eL_w0.map LTop.{u}.ι).tgt_eq]
            exact vertexEquiv_lTopVertex _⟩
      have hSym := congrArg Subtype.val ((catInfinity.edgeEquiv (LTopStrict.of hC_U).val
        (LTopStrict.of hY).val).symm_apply_apply ce)
      have hFun : catInfinity.edgeEquiv (LTopStrict.of hC_U).val (LTopStrict.of hY).val ce = w :=
        lTopEdgeFunctor_lTopEdge hw_inv
      change (eL_w0.map LTop.{u}.ι).edge =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv (LTopStrict.of hC_U).val
          (LTopStrict.of hY).val).symm w).val
      rw [← hFun, hSym, Equiv.apply_symm_apply]
    have key {a b a' b' : (largeCatInfinity.{u}) _⦋0⦌} (k : Edge a b) (k' : Edge a' b')
        (hk : k.edge = k'.edge) (hi : IsIso (homMk k)) : IsIso (homMk k') := by
      obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
      obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
      obtain rfl := Edge.ext hk
      exact hi
    exact key (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf (C := (LTopStrict.of hC_U).val)
        (D := (LTopStrict.of hY).val) w))) (eL_w.map LTop.{u}.ι) hEqEdge.symm
      ((isIso_homMk_catInfinity_iff_categoricalEquivalences (C := (LTopStrict.of hC_U).val)
        (D := (LTopStrict.of hY).val) w).2 hw_cat)
  -- Show `homMk e_vU ≫ homMk e_w = homMk e_v` in `lTopEt.HomotopyCategory`!
  have hHomEq : homMk e_vU ≫ homMk e_w = homMk e_v := by
    obtain ⟨e_comp, he_comp⟩ := exists_edge_of_homotopyCategory_hom (homMk e_vU ≫ homMk e_w)
    rw [← he_comp]
    apply homMk_eq_of_comp_lTopEt_LTop_ι e_comp e_v
    have hCompMap : homMk ((e_comp.map lTopEt.{u}.ι).map LTop.{u}.ι) =
        homMk (eL_U.map LTop.{u}.ι) ≫ homMk (eL_w.map LTop.{u}.ι) := by
      have h1 := congrArg (mapHomotopyCategory (lTopEt.{u}.ι ≫ LTop.{u}.ι)).map he_comp
      rw [CategoryTheory.Functor.map_comp] at h1
      exact h1
    rw [hCompMap]
    -- Both sides represent homotopic functors in `largeCatInfinity` (`hw_comm`), hence equal in `HomotopyCategory`!
    have hComp : AreHomotopic
        (lTopEdgeInverseImage eL_U ≫ eqToHom hCodU ≫ w)
        (eqToHom (hDomU.trans hDom.symm) ≫ lTopEdgeInverseImage eL_v) := by
      have hA := hw_comm.comp_left (eqToHom hDomU)
      simpa only [φ', hφ_inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hA
    have hFun_w : catInfinityOneSimplexFunctor (eL_w.map LTop.{u}.ι).edge =
        eqToHom (by
          change (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_w0.edge.1)).1 = C_U.1
          exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL_w0.src_eq)).trans
            (vertexEquiv_lTopVertex (LTopStrict.of hC_U)))) ≫ w ≫
        eqToHom (by
          change Y = (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_w0.edge.1)).1
          exact (congrArg Subtype.val ((congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL_w0.tgt_eq)).trans
            (vertexEquiv_lTopVertex (LTopStrict.of hY)))).symm) := by
      have hA : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_w0.edge.1) =
          (LTopStrict.of hC_U).val :=
        (congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL_w0.src_eq)).trans
          (vertexEquiv_lTopVertex (LTopStrict.of hC_U))
      have hB : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_w0.edge.1) =
          (LTopStrict.of hY).val :=
        (congrArg catInfinity.vertexEquiv (congrArg Subtype.val eL_w0.tgt_eq)).trans
          (vertexEquiv_lTopVertex (LTopStrict.of hY))
      have h1 : eqToHom (congrArg Subtype.val hA.symm) ≫
          catInfinityOneSimplexFunctor eL_w0.edge.1 ≫
          eqToHom (congrArg Subtype.val hB) = w :=
        (catInfinity_edgeEquiv_cast hA hB _ _ rfl).symm.trans (lTopEdgeFunctor_lTopEdge hw_inv)
      have key : ∀ {A B : SSet.{u + 1}} (h1 : A = C_U.1) (h2 : B = Y) (f : A ⟶ B),
          (eqToHom h1.symm ≫ f ≫ eqToHom h2 = w) → f = eqToHom h1 ≫ w ≫ eqToHom h2.symm := by
        rintro A B rfl rfl f hf; simpa using hf
      exact key (congrArg Subtype.val hA) (congrArg Subtype.val hB) _ h1
    let c : Edge (LTop.{u}.ι.app (op ⦋0⦌) (lTopEt.{u}.ι.app (op ⦋0⦌) (etaleVertex hX)))
        (LTop.{u}.ι.app (op ⦋0⦌) (lTopEt.{u}.ι.app (op ⦋0⦌) ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v))) :=
      (e_comp.map lTopEt.{u}.ι).map LTop.{u}.ι
    have hCompMap' : homMk (eL_U.map LTop.{u}.ι) ≫ homMk (eL_w.map LTop.{u}.ι) = homMk c :=
      hCompMap.symm
    obtain ⟨hc⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompMap'
    rw [hCompMap']
    have hCompC : AreHomotopic (catInfinityOneSimplexFunctor c.edge)
        (eqToHom (by rw [c.src_eq, (eL_U.map LTop.{u}.ι).src_eq]) ≫
          catInfinityOneSimplexFunctor (eL_U.map LTop.{u}.ι).edge ≫
          eqToHom (by
            change (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (eL_U.map LTop.{u}.ι).edge)).1 =
              (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (eL_w.map LTop.{u}.ι).edge)).1
            rw [(eL_U.map LTop.{u}.ι).tgt_eq, (eL_w.map LTop.{u}.ι).src_eq]; rfl) ≫
          catInfinityOneSimplexFunctor (eL_w.map LTop.{u}.ι).edge ≫
          eqToHom (by
            change (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (eL_w.map LTop.{u}.ι).edge)).1 =
              (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) c.edge)).1
            rw [(eL_w.map LTop.{u}.ι).tgt_eq, c.tgt_eq]; rfl)) := by
      let A := catInfinity.vertexEquiv (etaleVertex hX).1.1
      let B := catInfinity.vertexEquiv ((simplicialUndercategoryProjection _).app (op ⦋0⦌) vU).1.1
      let C' := catInfinity.vertexEquiv ((simplicialUndercategoryProjection _).app (op ⦋0⦌) v).1.1
      have hKey : ∀ {P Q : SmallQuasicategory.{u + 1}} (e : (largeCatInfinity.{u}) _⦋1⦌)
          (hP : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) = P)
          (hQ : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) = Q),
          SSet.yonedaEquiv.symm e = ((catInfinity.edgeEquiv P Q).symm
            (eqToHom (congrArg Subtype.val hP).symm ≫ catInfinityOneSimplexFunctor e ≫
              eqToHom (congrArg Subtype.val hQ))).val := by
        rintro P Q e rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, catInfinityOneSimplexFunctor]
        exact (congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply (coherentEdgeOfSimplex e))).symm
      have hT := areHomotopic_catInfinity_twoSimplex (SSet.yonedaEquiv.symm hc.simplex)
        (by rw [show stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm hc.simplex =
              SSet.yonedaEquiv.symm (eL_U.map LTop.{u}.ι).edge from
              SSet.yonedaEquiv.injective (by rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply, hc.d₂])]
            exact hKey _ (congrArg catInfinity.vertexEquiv (eL_U.map LTop.{u}.ι).src_eq)
              (congrArg catInfinity.vertexEquiv (eL_U.map LTop.{u}.ι).tgt_eq))
        (by rw [show stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm hc.simplex =
              SSet.yonedaEquiv.symm (eL_w.map LTop.{u}.ι).edge from
              SSet.yonedaEquiv.injective (by rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply, hc.d₀])]
            exact hKey _ (congrArg catInfinity.vertexEquiv (eL_w.map LTop.{u}.ι).src_eq)
              (congrArg catInfinity.vertexEquiv (eL_w.map LTop.{u}.ι).tgt_eq))
        (by rw [show stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm hc.simplex =
              SSet.yonedaEquiv.symm c.edge from
              SSet.yonedaEquiv.injective (by rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply, hc.d₁])]
            exact hKey _ (congrArg catInfinity.vertexEquiv c.src_eq)
              (congrArg catInfinity.vertexEquiv c.tgt_eq))
      have hT' := (hT.comp_left (eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) c.src_eq))).comp_right
        (eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) c.tgt_eq.symm))
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hT'
    have hEqC : AreHomotopic (catInfinityOneSimplexFunctor c.edge)
        (eqToHom (by rw [c.src_eq, (eL_v.map LTop.{u}.ι).src_eq]) ≫
          catInfinityOneSimplexFunctor (eL_v.map LTop.{u}.ι).edge ≫
          eqToHom (by rw [c.tgt_eq, (eL_v.map LTop.{u}.ι).tgt_eq])) := by
      have h1 := hCompC
      rw [hFun_w] at h1
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h1 ⊢
      have hComp' := (hComp.comp_left (eqToHom (show
          (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) c.edge)).1 =
            (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (eL_U.map LTop.{u}.ι).edge)).1 from
          congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) (c.src_eq.trans (eL_U.map LTop.{u}.ι).src_eq.symm)))).comp_right
        (eqToHom (show Y = (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) c.edge)).1 from
          congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) ((eL_v.map LTop.{u}.ι).tgt_eq.trans c.tgt_eq.symm)))
      simp only [lTopEdgeInverseImage, Category.assoc, eqToHom_trans_assoc] at hComp'
      exact h1.trans hComp'
    -- Two edges in `catInfinity` with homotopic underlying functors are equal in `catInfinity.HomotopyCategory`!
    have key : ∀ {a b : (largeCatInfinity.{u}) _⦋0⦌} (k₁ k₂ : Edge a b),
        AreHomotopic (catInfinityOneSimplexFunctor k₁.edge)
          (eqToHom (by rw [k₁.src_eq, k₂.src_eq]) ≫ catInfinityOneSimplexFunctor k₂.edge ≫
            eqToHom (by rw [k₁.tgt_eq, k₂.tgt_eq])) → homMk k₁ = homMk k₂ := by
      intro a b k₁ k₂ hK
      let A := catInfinity.vertexEquiv a
      let B := catInfinity.vertexEquiv b
      let f₁ : A.1 ⟶ B.1 :=
        eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k₁.src_eq.symm) ≫
          catInfinityOneSimplexFunctor k₁.edge ≫
          eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k₁.tgt_eq)
      let f₂ : A.1 ⟶ B.1 :=
        eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k₂.src_eq.symm) ≫
          catInfinityOneSimplexFunctor k₂.edge ≫
          eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k₂.tgt_eq)
      have hff : AreHomotopic f₂ (f₁ ≫ 𝟙 B.1) := by
        rw [Category.comp_id]
        have h1 := (hK.comp_left (eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k₁.src_eq.symm))).comp_right
          (eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k₁.tgt_eq))
        simpa only [f₁, f₂, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using h1.symm
      obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := exists_catInfinity_twoSimplex_of_areHomotopic hff
      have hEdgeEq (k : Edge a b) (f : A.1 ⟶ B.1)
          (hf : f = eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k.src_eq.symm) ≫
            catInfinityOneSimplexFunctor k.edge ≫
            eqToHom (congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) k.tgt_eq)) :
          ((catInfinity.edgeEquiv A B).symm f).val = SSet.yonedaEquiv.symm k.edge := by
        rw [hf]
        have aux : ∀ {A' B' : SmallQuasicategory.{u + 1}} (e : (largeCatInfinity.{u}) _⦋1⦌)
            (hA : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e) = A')
            (hB : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e) = B'),
            ((catInfinity.edgeEquiv A' B').symm
              (eqToHom (congrArg Subtype.val hA).symm ≫ catInfinityOneSimplexFunctor e ≫
                eqToHom (congrArg Subtype.val hB))).val = SSet.yonedaEquiv.symm e := by
          rintro A' B' e rfl rfl
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, catInfinityOneSimplexFunctor]
          exact congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply _)
        exact aux k.edge (congrArg catInfinity.vertexEquiv k.src_eq) (congrArg catInfinity.vertexEquiv k.tgt_eq)
      have hIdB : ((catInfinity.edgeEquiv B B).symm (𝟙 B.1)).val = SSet.yonedaEquiv.symm (Edge.id b).edge := by
        rw [catInfinity_edgeEquiv_symm_id_eq_const b B rfl]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact (edge_id_eq_yonedaEquiv_const b).symm
      have hCompStruct : Edge.CompStruct k₁ (Edge.id b) k₂ :=
        Edge.CompStruct.mk (SSet.yonedaEquiv σ)
          (by rw [delta_yonedaEquiv_local, hσ₂, hEdgeEq k₁ f₁ rfl, Equiv.apply_symm_apply])
          (by rw [delta_yonedaEquiv_local, hσ₀, hIdB, Equiv.apply_symm_apply])
          (by rw [delta_yonedaEquiv_local, hσ₁, hEdgeEq k₂ f₂ rfl, Equiv.apply_symm_apply])
      have hRes := HomotopyCategory.homMk_comp_homMk hCompStruct
      rw [HomotopyCategory.homMk_id, Category.comp_id] at hRes
      exact hRes
    exact key c (eL_v.map LTop.{u}.ι) hEqC
  obtain ⟨τ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hHomEq
  -- Lift `τ` to an edge `e_lift : Edge vU v` in `(lTopEt)_{vX/}`!
  let e_lift_map : (Δ[1] : SSet.{u + 2}) ⟶
      simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) :=
    (simplicialUndercategoryHomEquiv _ Δ[1]).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm τ.simplex, by
        rw [← Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        have h1 : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌ =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by decide
        rw [h1, CategoryTheory.Functor.map_comp, Category.assoc]
        change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫
            SSet.yonedaEquiv.symm τ.simplex) = etaleVertex hX
        rw [← delta_yonedaEquiv_local, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply, τ.d₂]
        exact e_vU.src_eq⟩
  have hSrc_lift : (simplicialUndercategory _).δ 1 (SSet.yonedaEquiv e_lift_map) = vU := by
    rw [delta_yonedaEquiv_local]
    apply (simplicialUndercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
    dsimp only [e_lift_map]
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0] at hNat
    change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) at hNat
    rw [← Category.assoc, hNat, Category.assoc]
    have hδ : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) =
        stdSimplex.δ (2 : Fin 3) := congrArg stdSimplex.map (by decide)
    rw [hδ]
    have hEq2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex =
        SSet.yonedaEquiv.symm e_vU.edge := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact τ.d₂
    rw [hEq2]
    change (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv _ vU).val)) = _
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  have hTgt_lift : (simplicialUndercategory _).δ 0 (SSet.yonedaEquiv e_lift_map) = v := by
    rw [delta_yonedaEquiv_local]
    apply (simplicialUndercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
    dsimp only [e_lift_map]
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0] at hNat
    change simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) at hNat
    rw [← Category.assoc, hNat, Category.assoc]
    have hδ : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) =
        stdSimplex.δ (1 : Fin 3) := congrArg stdSimplex.map (by decide)
    rw [hδ]
    have hEq1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex =
        SSet.yonedaEquiv.symm e_v.edge := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact τ.d₁
    rw [hEq1]
    change (simplicialJoinStdIso 0 0).hom ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv _ v).val)) = _
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  let e_lift : Edge vU v := Edge.mk (SSet.yonedaEquiv e_lift_map) hSrc_lift hTgt_lift
  have hProj_lift : e_lift.map (simplicialUndercategoryProjection _) = e_w := by
    apply Edge.ext
    change (simplicialUndercategoryProjection _).app (op ⦋1⦌) (SSet.yonedaEquiv e_lift_map) = e_w.edge
    rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv]
    dsimp only [e_lift_map]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inr]
    have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) = stdSimplex.δ (0 : Fin 3) :=
      congrArg stdSimplex.map (by decide)
    rw [hδ, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
    exact τ.d₀
  have hIsoLift : IsIso (homMk e_lift) :=
    isIso_homMk_of_isLeftFibration (simplicialUndercategoryProjection _)
      (isLeftFibration_simplicialUndercategoryProjection _) e_lift
      (by rw [hProj_lift]; exact he_w_iso)
  exact ⟨asIso (homMk e_lift)⟩

end CoherentLift

/-! ### Section 6: Two-point fiber-swap comparison-choice regression (Yonoha `#3891#issuecomment-8026229724` (3)) -/

section FiberSwapRegression

/-- The discrete 2-point Kan complex `{false, true}` in `KanCat.{u}`. -/
abbrev twoPointsKan : KanCat.{u} :=
  discreteKan (ULift.{u} Bool)

/-- The 2-point object `U = {false, true}` of the ∞-topos `spaces.{u}`. -/
@[expose] def twoPointsSpace : spaces.{u} _⦋0⦌ :=
  spaces.ofKan twoPointsKan.{u}

/-- The 1-point final object `V = *` of `spaces.{u}`. -/
@[expose] def onePointSpacesVertex : spaces.{u} _⦋0⦌ :=
  spaces.ofKan onePointSpace.{u}

/-- The nontrivial involution `σ : {false, true} ≅ {false, true}` swapping the two points. -/
@[expose] def twoPointsSwapIso : twoPointsKan.{u} ≅ twoPointsKan.{u} where
  hom := ObjectProperty.homMk ((SimplicialObject.const (Type u)).map
    (↾fun b : ULift.{u} Bool ↦ ULift.up (!b.down)))
  inv := ObjectProperty.homMk ((SimplicialObject.const (Type u)).map
    (↾fun b : ULift.{u} Bool ↦ ULift.up (!b.down)))
  hom_inv_id := InducedCategory.hom_ext (by
    ext d ⟨b⟩; exact ULift.ext (Bool.not_not b))
  inv_hom_id := InducedCategory.hom_ext (by
    ext d ⟨b⟩; exact ULift.ext (Bool.not_not b))

/-- The point inclusion `a₀ : * ⟶ {false, true}` selecting `false`. -/
@[expose] def twoPointsFalseEdge : Edge onePointSpacesVertex.{u} twoPointsSpace.{u} :=
  spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up false)))

/-- The point inclusion `a₁ : * ⟶ {false, true}` selecting `true`. -/
@[expose] def twoPointsTrueEdge : Edge onePointSpacesVertex.{u} twoPointsSpace.{u} :=
  spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up true)))

theorem edgeEndpointPoint_yoneda_src {S : SSet.{u + 1}} {x y : S _⦋0⦌} (e : Edge x y) :
    edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 0 = SSet.const x := by
  change SSet.const (edgeVertex (SSet.yonedaEquiv.symm e.edge) 0) = SSet.const x
  congr 1
  rw [edgeVertex_zero_eq, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; exact e.src_eq

theorem edgeEndpointPoint_yoneda_tgt {S : SSet.{u + 1}} {x y : S _⦋0⦌} (e : Edge x y) :
    edgeEndpointPoint (SSet.yonedaEquiv.symm e.edge) 1 = SSet.const y := by
  change SSet.const (edgeVertex (SSet.yonedaEquiv.symm e.edge) 1) = SSet.const y
  congr 1
  rw [edgeVertex_one_eq, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; exact e.tgt_eq

private theorem uncurry_overcategoryToFixedTargetArrowFiber_const {C : SSet.{u + 1}}
    {x y : C _⦋0⦌} (e : Edge x y) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      MonoidalClosed.uncurry (SSet.const (overcategoryVertex e) ≫
        overcategoryToFixedTargetArrowFiber (SSet.const y) ≫
        pullback.fst (arrowEndpoint C 1) (SSet.const y)) = SSet.yonedaEquiv.symm e.edge := by
  dsimp only [overcategoryToFixedTargetArrowFiber]
  rw [Category.assoc (fatOvercategoryComparison (SSet.const y)),
    ← Category.assoc (SSet.const (overcategoryVertex e)),
    fatOvercategoryFixedTargetIso_hom_fst, fatOvercategoryHomEquiv_comparison]
  have hv : (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0]
      (SSet.const (overcategoryVertex e))).val =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
    have hC : (SSet.const (overcategoryVertex e) : (Δ[0] : SSet.{u + 1}) ⟶ _) =
        SSet.yonedaEquiv.symm (overcategoryVertex e) :=
      SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
    rw [hC, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact simplicialOvercategoryVertexEquiv_overcategoryVertex e
  rw [hv]
  let u : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      lift (lift (snd (Δ[1] : SSet.{u + 1}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u + 1}) Δ[0]) ≫
      fatJoinCylinder Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom
  suffices hu : u = 𝟙 (Δ[1] : SSet.{u + 1}) by
    simpa only [u, Category.assoc, Category.id_comp] using congrArg (· ≫ SSet.yonedaEquiv.symm e.edge) hu
  have hu0 : stdSimplex.δ (1 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) := by
    have hpt : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        lift (lift (snd (Δ[1] : SSet.{u + 1}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u + 1}) Δ[0]) =
        lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
    calc stdSimplex.δ (1 : Fin 2) ≫ u
        = (stdSimplex.δ (1 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
            lift (lift (snd (Δ[1] : SSet.{u + 1}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
              (fst (Δ[1] : SSet.{u + 1}) Δ[0])) ≫
            fatJoinCylinder Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
            dsimp only [u]; simp only [Category.assoc]
      _ = lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ SSet.ι₀ ≫ fatJoinCylinder Δ[0] Δ[0] ≫
            fatJoinComparison Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
            rw [hpt]; simp only [Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) := by
            rw [ι₀_fatJoinCylinder_assoc, lift_fst_assoc, fatJoinInl_comparison_assoc,
              simplicialJoinStdIso_inl]
            exact congrArg stdSimplex.map (by decide)
  have hu1 : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (0 : Fin 2) := by
    have hpt : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        lift (lift (snd (Δ[1] : SSet.{u + 1}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u + 1}) Δ[0]) =
        lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
    calc stdSimplex.δ (0 : Fin 2) ≫ u
        = (stdSimplex.δ (0 : Fin 2) ≫
            lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
            lift (lift (snd (Δ[1] : SSet.{u + 1}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
              (fst (Δ[1] : SSet.{u + 1}) Δ[0])) ≫
            fatJoinCylinder Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
            dsimp only [u]; simp only [Category.assoc]
      _ = lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ SSet.ι₁ ≫ fatJoinCylinder Δ[0] Δ[0] ≫
            fatJoinComparison Δ[0] Δ[0] ≫ (simplicialJoinStdIso 0 0).hom := by
            rw [hpt]; simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) := by
            rw [ι₁_fatJoinCylinder_assoc, lift_snd_assoc, fatJoinInr_comparison_assoc,
              simplicialJoinStdIso_inr]
            exact congrArg stdSimplex.map (by decide)
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases i
  · have h := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦
      (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0) hu0
    have hL : (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ u))).toOrderHom 0 =
        (stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0 := by
      rw [← delta_yonedaEquiv_local 1 u]; rfl
    exact hL.symm.trans h
  · have h := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦
      (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0) hu1
    have hL : (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u))).toOrderHom 0 =
        (stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 1 := by
      rw [← delta_yonedaEquiv_local 0 u]; rfl
    exact hL.symm.trans h

private theorem isAssociatedRight_slicePullback_transport {S : SSet.{u + 1}} [S.Quasicategory]
    {a b : (Δ[1] : SSet.{u + 1}) ⟶ S} (hab : a = b)
    {g : simplicialOvercategory (edgeEndpointPoint b 1) ⟶
      simplicialOvercategory (edgeEndpointPoint b 0)}
    (hg : (slicePullbackCorrespondence b).IsAssociatedRight g) :
    (slicePullbackCorrespondence a).IsAssociatedRight
      (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hab) ≫ g ≫
        eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hab.symm)) := by
  subst hab; simpa using hg

private theorem twoPointsFiberSwap_z0_nonempty
    {a₀_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})}
    (ha₀ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})) ≫ a₀_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}).symm))) :
    Nonempty (spacesπ₀.obj (HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const onePointSpacesVertex.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌)
        (a₀_pull.app (op ⦋0⦌) (overcategoryVertex twoPointsFalseEdge.{u}))))) := by
  have : spaces.{u}.Quasicategory := (isInfinityTopos_spaces.{u}).quasicategory_ambient
  let p₀ : (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
    overcategoryVertex twoPointsFalseEdge.{u}
  let y₀ := a₀_pull.app (op ⦋0⦌) p₀
  let proj₁ := simplicialOvercategoryProjection (SSet.const onePointSpacesVertex.{u} :
    (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let z₀ : spaces.{u} _⦋0⦌ := proj₁.app (op ⦋0⦌) y₀
  obtain ⟨cyl₀, hcart₀⟩ := ha₀
  let a₀Map : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge
  have ha₀_tgt : edgeEndpointPoint a₀Map 1 = SSet.const twoPointsSpace.{u} :=
    edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u}
  have ha₀_src : edgeEndpointPoint a₀Map 0 = SSet.const onePointSpacesVertex.{u} :=
    edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}
  let p₀' : (simplicialOvercategory (edgeEndpointPoint a₀Map 1)) _⦋0⦌ :=
    (eqToHom (congrArg simplicialOvercategory ha₀_tgt.symm)).app (op ⦋0⦌) p₀
  let e₀Pb : (Δ[1] : SSet.{u + 1}) ⟶ pullback (targetEval spaces.{u}) a₀Map :=
    IntervalCorrespondence.intervalEdge p₀' ≫ cyl₀.hom
  let e₀ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    e₀Pb ≫ pullback.fst (targetEval spaces.{u}) a₀Map
  let minMap : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Δ[1] :=
    { app := fun d ↦ TypeCat.ofHom fun xy ↦
        stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk ⟨fun i ↦
            if stdSimplex.objEquiv xy.1 i = 1 ∧ stdSimplex.objEquiv xy.2 i = 1 then 1 else 0,
           fun i j hij ↦ by
             dsimp only
             split_ifs with h1 h2 h2
             · exact le_rfl
             · exfalso; apply h2
               exact ⟨le_antisymm (Fin.le_last _) (h1.1 ▸ (stdSimplex.objEquiv xy.1).toOrderHom.monotone hij),
                      le_antisymm (Fin.le_last _) (h1.2 ▸ (stdSimplex.objEquiv xy.2).toOrderHom.monotone hij)⟩
             · exact Fin.zero_le _
             · exact le_rfl⟩)
      naturality := fun d₁ d₂ f ↦ by
        ext ⟨x, y⟩; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; rfl }
  let k : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    MonoidalClosed.curry (minMap ≫ a₀Map)
  have hk_proj : k ≫ targetEval spaces.{u} = a₀Map := by
    rw [targetEval, curry_arrowEndpoint]
    have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ minMap = 𝟙 Δ[1] := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro y
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      change (if (1 : Fin 2) = 1 ∧ (stdSimplex.objEquiv y).toOrderHom i = 1 then 1 else 0) =
        (stdSimplex.objEquiv y).toOrderHom i
      generalize hb : (stdSimplex.objEquiv y).toOrderHom i = b
      fin_cases b <;> rfl
    rw [← Category.assoc, h1, Category.id_comp]
  have he₀Pb_snd : e₀Pb ≫ pullback.snd (targetEval spaces.{u}) a₀Map = 𝟙 Δ[1] := by
    dsimp only [e₀Pb]
    have hOver : cyl₀.hom ≫ pullback.snd (targetEval spaces.{u}) a₀Map = snd _ _ := cyl₀.over
    rw [Category.assoc, hOver, IntervalCorrespondence.intervalEdge, lift_snd]
  let kPb : (Δ[1] : SSet.{u + 1}) ⟶ pullback (targetEval spaces.{u}) a₀Map :=
    pullback.lift k (𝟙 Δ[1]) (by rw [hk_proj, Category.id_comp])
  have hk_tgt : stdSimplex.δ (0 : Fin 2) ≫ k = stdSimplex.δ (0 : Fin 2) ≫ e₀ := by
    have h1 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        MonoidalClosed.uncurry (stdSimplex.δ (0 : Fin 2) ≫ k) = a₀Map := by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc]
      have hMin : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (Δ[1] ◁ stdSimplex.δ (0 : Fin 2)) ≫ minMap = 𝟙 Δ[1] := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro y
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        change (if (stdSimplex.objEquiv y).toOrderHom i = 1 ∧ (1 : Fin 2) = 1 then 1 else 0) =
          (stdSimplex.objEquiv y).toOrderHom i
        generalize hb : (stdSimplex.objEquiv y).toOrderHom i = b
        fin_cases b <;> rfl
      calc _ = (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
            (Δ[1] ◁ stdSimplex.δ (0 : Fin 2)) ≫ minMap) ≫ a₀Map := by
            simp only [Category.assoc]
        _ = a₀Map := by rw [hMin, Category.id_comp]
    have h2 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        MonoidalClosed.uncurry (stdSimplex.δ (0 : Fin 2) ≫ e₀) = a₀Map := by
      have hE : stdSimplex.δ (0 : Fin 2) ≫ e₀ =
          SSet.const p₀' ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint a₀Map 1) ≫
            pullback.fst (targetEval spaces.{u}) (edgeEndpointPoint a₀Map 1) := by
        dsimp only [e₀, e₀Pb]
        rw [← Category.assoc, ← Category.assoc]
        have hpt : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀' =
            SSet.const p₀' ≫ IntervalCorrespondence.intervalFace _ 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
          · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.obj₀Equiv.injective; rfl
        have hTgt0 : IntervalCorrespondence.intervalFace _ 1 ≫ cyl₀.hom =
            overcategoryToFixedTargetArrowFiber (edgeEndpointPoint a₀Map 1) ≫
              (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₀Map 1).inv ≫
              pullback.fst (pullback.snd (targetEval spaces.{u}) a₀Map) _ := cyl₀.atTarget
        change (stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀') ≫
            cyl₀.hom ≫ pullback.fst (targetEval spaces.{u}) a₀Map = _
        rw [hpt, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 1), hTgt0]
        simp only [Category.assoc]
        have hIso := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₀Map 1).inv ≫ ·)
          (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval spaces.{u}) a₀Map 1)
        rw [Iso.inv_hom_id_assoc] at hIso
        rw [← hIso]
      rw [hE]
      have key : ∀ (p : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
          (hp : p = SSet.const twoPointsSpace.{u}),
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
            MonoidalClosed.uncurry (SSet.const ((eqToHom (congrArg simplicialOvercategory hp.symm)).app (op ⦋0⦌) p₀) ≫
              overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (targetEval spaces.{u}) p) = a₀Map := by
        rintro p rfl
        simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
        exact uncurry_overcategoryToFixedTargetArrowFiber_const twoPointsFalseEdge.{u}
      exact key (edgeEndpointPoint a₀Map 1) ha₀_tgt
    have hIsoR : IsIso (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1])) :=
      ⟨fst _ _, lift_fst _ _, by apply CartesianMonoidalCategory.hom_ext; simp; exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply MonoidalClosed.uncurry_injective
    exact (cancel_epi (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]))).1
      (h1.trans h2.symm)
  have hPbTgt : stdSimplex.δ (0 : Fin 2) ≫ e₀Pb = stdSimplex.δ (0 : Fin 2) ≫ kPb := by
    apply pullback.hom_ext
    · simp only [Category.assoc, kPb, pullback.lift_fst]; exact hk_tgt.symm
    · simp only [Category.assoc, he₀Pb_snd, kPb, pullback.lift_snd]
  have hPbBase : e₀Pb ≫ pullback.snd (targetEval spaces.{u}) a₀Map =
      kPb ≫ pullback.snd (targetEval spaces.{u}) a₀Map := by
    rw [he₀Pb_snd]; exact (pullback.lift_snd _ _ _).symm
  obtain ⟨σPb, hσ₀Pb, hσ₁Pb, -⟩ :=
    exists_triangle_of_isCartesianEdge (pullback.snd (targetEval spaces.{u}) a₀Map)
      (hcart₀ p₀') hPbTgt hPbBase
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    σPb ≫ pullback.fst (targetEval spaces.{u}) a₀Map
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = e₀ := by
    dsimp only [σ, e₀]; rw [← Category.assoc, hσ₀Pb]
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = k := by
    dsimp only [σ]; rw [← Category.assoc, hσ₁Pb, pullback.lift_fst]
  let edgeToZ₀ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    stdSimplex.δ (2 : Fin 3) ≫ σ ≫ arrowEndpoint spaces.{u} 0
  have hEdgeSrc : spaces.{u}.δ 1 (SSet.yonedaEquiv edgeToZ₀) = onePointSpacesVertex.{u} := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; decide
    rw [h, Category.assoc, ← Category.assoc (stdSimplex.δ (1 : Fin 3)), hσ₁]
    change SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ k) ≫ arrowEndpoint spaces.{u} 0) = _
    rw [Category.assoc, curry_arrowEndpoint]
    have hMin0 : (stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1})) ≫ minMap =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [← Category.assoc, ← Category.assoc, hMin0, ← delta_yonedaEquiv_local 1 a₀Map,
      Equiv.apply_symm_apply]
    exact twoPointsFalseEdge.{u}.src_eq
  have hEdgeTgt : spaces.{u}.δ 0 (SSet.yonedaEquiv edgeToZ₀) = z₀ := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; decide
    rw [h, Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hσ₀]
    have hE0 : stdSimplex.δ (1 : Fin 2) ≫ e₀ =
        SSet.const y₀ ≫ overcategoryToFixedTargetArrowFiber (SSet.const onePointSpacesVertex.{u}) ≫
          pullback.fst (targetEval spaces.{u}) (SSet.const onePointSpacesVertex.{u}) := by
      dsimp only [e₀, e₀Pb]
      rw [← Category.assoc, ← Category.assoc]
      have hpt : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀' =
          SSet.const p₀' ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
      have hSrc0 : IntervalCorrespondence.intervalFace _ 0 ≫ cyl₀.hom =
          (eqToHom (congrArg simplicialOvercategory ha₀_tgt) ≫ a₀_pull ≫
            eqToHom (congrArg simplicialOvercategory ha₀_src.symm)) ≫
          overcategoryToFixedTargetArrowFiber (edgeEndpointPoint a₀Map 0) ≫
            (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₀Map 0).inv ≫
            pullback.fst (pullback.snd (targetEval spaces.{u}) a₀Map) _ := cyl₀.atSource
      change (stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀') ≫
          cyl₀.hom ≫ pullback.fst (targetEval spaces.{u}) a₀Map = _
      rw [hpt, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 0), hSrc0]
      simp only [Category.assoc]
      have hIso := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₀Map 0).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval spaces.{u}) a₀Map 0)
      rw [Iso.inv_hom_id_assoc] at hIso
      rw [← hIso]
      have key : ∀ (p q : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
          (hp : p = SSet.const onePointSpacesVertex.{u})
          (hq : q = SSet.const twoPointsSpace.{u})
          (g : simplicialOvercategory q ⟶ simplicialOvercategory p),
          (SSet.const ((eqToHom (congrArg simplicialOvercategory hq.symm)).app (op ⦋0⦌) p₀) :
              (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory q) ≫ g ≫
            overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (targetEval spaces.{u}) p =
          (SSet.const ((eqToHom (congrArg simplicialOvercategory hq.symm) ≫ g ≫
              eqToHom (congrArg simplicialOvercategory hp)).app (op ⦋0⦌) p₀) :
              (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const onePointSpacesVertex.{u})) ≫
            overcategoryToFixedTargetArrowFiber (SSet.const onePointSpacesVertex.{u}) ≫
            pullback.fst (targetEval spaces.{u}) (SSet.const onePointSpacesVertex.{u}) := by
        rintro p q rfl rfl g
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.id_app, types_id_apply]
        rw [← SSet.const_comp]; rfl
      exact key (edgeEndpointPoint a₀Map 0) (edgeEndpointPoint a₀Map 1) ha₀_src ha₀_tgt _
    rw [← Category.assoc, hE0, Category.assoc, Category.assoc,
      overcategoryToFixedTargetArrowFiber_source, SSet.const_comp, SSet.yonedaEquiv_const]
  let eStarZ₀ : Edge onePointSpacesVertex.{u} z₀ :=
    Edge.mk (SSet.yonedaEquiv edgeToZ₀) hEdgeSrc hEdgeTgt
  exact ⟨spacesπ₀.map (homMk eStarZ₀) (π₀.mk (PUnit.unit : (onePointSpace.{u}.obj) _⦋0⦌))⟩

private theorem twoPointsFiberSwap_z1_empty
    {a₁_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})}
    (ha₁ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})) ≫ a₁_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}).symm))) :
    IsEmpty (spacesπ₀.obj (HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const onePointSpacesVertex.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌)
        (a₁_pull.app (op ⦋0⦌) (overcategoryVertex twoPointsFalseEdge.{u}))))) := by
  have : spaces.{u}.Quasicategory := (isInfinityTopos_spaces.{u}).quasicategory_ambient
  let p₀ : (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
    overcategoryVertex twoPointsFalseEdge.{u}
  let y₁ := a₁_pull.app (op ⦋0⦌) p₀
  let proj₁ := simplicialOvercategoryProjection (SSet.const onePointSpacesVertex.{u} :
    (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let z₁ : spaces.{u} _⦋0⦌ := proj₁.app (op ⦋0⦌) y₁
  obtain ⟨cyl₁, -⟩ := ha₁
  let a₁Map : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge
  have ha₁_tgt : edgeEndpointPoint a₁Map 1 = SSet.const twoPointsSpace.{u} :=
    edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u}
  have ha₁_src : edgeEndpointPoint a₁Map 0 = SSet.const onePointSpacesVertex.{u} :=
    edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}
  let p₀' : (simplicialOvercategory (edgeEndpointPoint a₁Map 1)) _⦋0⦌ :=
    (eqToHom (congrArg simplicialOvercategory ha₁_tgt.symm)).app (op ⦋0⦌) p₀
  let e₁ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    IntervalCorrespondence.intervalEdge p₀' ≫ cyl₁.hom ≫ pullback.fst (targetEval spaces.{u}) a₁Map
  let sq₁ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u} := MonoidalClosed.uncurry e₁
  let d_diag : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ sq₁
  let topE : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ sq₁
  let botE : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ sq₁
  let lftE : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq₁
  let rgtE : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq₁
  have hbot : botE = a₁Map := by
    have h1 : botE = e₁ ≫ targetEval spaces.{u} := by
      have hCur := curry_arrowEndpoint (T := (Δ[1] : SSet.{u + 1})) (X := spaces.{u}) 1 sq₁
      rw [MonoidalClosed.curry_uncurry] at hCur
      exact hCur.symm
    rw [h1]
    dsimp only [e₁]
    rw [Category.assoc, Category.assoc, pullback.condition]
    have hOver : cyl₁.hom ≫ pullback.snd (targetEval spaces.{u}) a₁Map = snd _ _ := cyl₁.over
    rw [← Category.assoc (cyl₁.hom), hOver, ← Category.assoc,
      IntervalCorrespondence.intervalEdge, lift_snd, Category.id_comp]
  have hrgt : rgtE = SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge := by
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ e₁ =
        SSet.const p₀' ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint a₁Map 1) ≫
          pullback.fst (targetEval spaces.{u}) (edgeEndpointPoint a₁Map 1) := by
      dsimp only [e₁]
      rw [← Category.assoc, ← Category.assoc]
      have hpt : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀' =
          SSet.const p₀' ≫ IntervalCorrespondence.intervalFace _ 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
      have hTgt1 : IntervalCorrespondence.intervalFace _ 1 ≫ cyl₁.hom =
          overcategoryToFixedTargetArrowFiber (edgeEndpointPoint a₁Map 1) ≫
            (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₁Map 1).inv ≫
            pullback.fst (pullback.snd (targetEval spaces.{u}) a₁Map) _ := cyl₁.atTarget
      change (stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀') ≫
          cyl₁.hom ≫ pullback.fst (targetEval spaces.{u}) a₁Map = _
      rw [hpt, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 1), hTgt1]
      simp only [Category.assoc]
      have hIso := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₁Map 1).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval spaces.{u}) a₁Map 1)
      rw [Iso.inv_hom_id_assoc] at hIso
      rw [← hIso]
    have h3 : rgtE = lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        MonoidalClosed.uncurry (stdSimplex.δ (0 : Fin 2) ≫ e₁) := by
      dsimp only [rgtE, sq₁]
      rw [MonoidalClosed.uncurry_natural_left (stdSimplex.δ (0 : Fin 2)) e₁, ← Category.assoc]
      congr 1
    rw [h3, h2]
    have key : ∀ (p : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
        (hp : p = SSet.const twoPointsSpace.{u}),
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          MonoidalClosed.uncurry (SSet.const ((eqToHom (congrArg simplicialOvercategory hp.symm)).app (op ⦋0⦌) p₀) ≫
            overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (targetEval spaces.{u}) p) =
          SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge := by
      rintro p rfl
      simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]
      exact uncurry_overcategoryToFixedTargetArrowFiber_const twoPointsFalseEdge.{u}
    exact key (edgeEndpointPoint a₁Map 1) ha₁_tgt
  have hV00 : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sq₁).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = z₁ := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ e₁ =
        SSet.const y₁ ≫ overcategoryToFixedTargetArrowFiber (SSet.const onePointSpacesVertex.{u}) ≫
          pullback.fst (targetEval spaces.{u}) (SSet.const onePointSpacesVertex.{u}) := by
      dsimp only [e₁]
      rw [← Category.assoc, ← Category.assoc]
      have hpt : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀' =
          SSet.const p₀' ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
        · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
      change (stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge p₀') ≫
          cyl₁.hom ≫ pullback.fst (targetEval spaces.{u}) a₁Map = _
      rw [hpt, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 0), cyl₁.atSource]
      simp only [Category.assoc, slicePullbackCorrespondence]
      have hIso := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso (targetEval spaces.{u}) a₁Map 0).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval spaces.{u}) a₁Map 0)
      rw [Iso.inv_hom_id_assoc] at hIso
      rw [← hIso]
      have key : ∀ (p q : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
          (hp : p = SSet.const onePointSpacesVertex.{u})
          (hq : q = SSet.const twoPointsSpace.{u})
          (g : simplicialOvercategory q ⟶ simplicialOvercategory p),
          (SSet.const ((eqToHom (congrArg simplicialOvercategory hq.symm)).app (op ⦋0⦌) p₀) :
              (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory q) ≫ g ≫
            overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (targetEval spaces.{u}) p =
          (SSet.const ((eqToHom (congrArg simplicialOvercategory hq.symm) ≫ g ≫
              eqToHom (congrArg simplicialOvercategory hp)).app (op ⦋0⦌) p₀) :
              (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const onePointSpacesVertex.{u})) ≫
            overcategoryToFixedTargetArrowFiber (SSet.const onePointSpacesVertex.{u}) ≫
            pullback.fst (targetEval spaces.{u}) (SSet.const onePointSpacesVertex.{u}) := by
        rintro p q rfl rfl g
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.id_app, types_id_apply]
        rw [← SSet.const_comp]; rfl
      exact key (edgeEndpointPoint a₁Map 0) (edgeEndpointPoint a₁Map 1) ha₁_src ha₁_tgt _
    have hEval0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sq₁ =
        stdSimplex.δ (1 : Fin 2) ≫ e₁ ≫ arrowEndpoint spaces.{u} 0 := by
      have hCur := curry_arrowEndpoint (T := (Δ[1] : SSet.{u + 1})) (X := spaces.{u}) 0 sq₁
      rw [MonoidalClosed.curry_uncurry] at hCur
      rw [hCur, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, SSet.comp_const]
      · simp [leftCylinderEndpoint]
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hEval0, ← Category.assoc, h0, Category.assoc, Category.assoc,
      overcategoryToFixedTargetArrowFiber_source, ← SSet.const_comp]
    simp [SSet.const_app, proj₁, z₁, y₁,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by decide]
  let lowerT : spaces.{u} _⦋2⦌ := SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ sq₁)
  let upperT : spaces.{u} _⦋2⦌ := SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ sq₁)
  have hPt1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
  have hPt0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; apply stdSimplex.obj₀Equiv.injective; rfl
  have hRgtSrc : spaces.{u}.δ 1 (SSet.yonedaEquiv rgtE) = spaces.{u}.δ 0 (SSet.yonedaEquiv topE) := by
    rw [delta_yonedaEquiv_local, delta_yonedaEquiv_local]; congr 1
    dsimp only [rgtE, topE]; rw [← Category.assoc, ← Category.assoc]; congr 1
    simp only [comp_lift, Category.comp_id, SSet.comp_const, hPt1, hPt0]
  have hRgtTgt : spaces.{u}.δ 0 (SSet.yonedaEquiv rgtE) = twoPointsSpace.{u} := by
    rw [hrgt, Equiv.apply_symm_apply]; exact twoPointsFalseEdge.{u}.tgt_eq
  have hLftSrc : spaces.{u}.δ 1 (SSet.yonedaEquiv lftE) = spaces.{u}.δ 1 (SSet.yonedaEquiv topE) := by
    rw [delta_yonedaEquiv_local, delta_yonedaEquiv_local]; congr 1
    dsimp only [lftE, topE]; rw [← Category.assoc, ← Category.assoc]; congr 1
    simp only [comp_lift, Category.comp_id, SSet.comp_const, hPt1]
  have hBotSrc : spaces.{u}.δ 1 (SSet.yonedaEquiv botE) = spaces.{u}.δ 0 (SSet.yonedaEquiv lftE) := by
    rw [delta_yonedaEquiv_local, delta_yonedaEquiv_local]; congr 1
    dsimp only [botE, lftE]; rw [← Category.assoc, ← Category.assoc]; congr 1
    simp only [comp_lift, Category.comp_id, SSet.comp_const, hPt1, hPt0]
  have hBotTgt : spaces.{u}.δ 0 (SSet.yonedaEquiv botE) = twoPointsSpace.{u} := by
    rw [hbot, Equiv.apply_symm_apply]; exact twoPointsTrueEdge.{u}.tgt_eq
  have hDiagSrc : spaces.{u}.δ 1 (SSet.yonedaEquiv d_diag) = spaces.{u}.δ 1 (SSet.yonedaEquiv topE) := by
    rw [delta_yonedaEquiv_local, delta_yonedaEquiv_local]; congr 1
    dsimp only [d_diag, topE]; rw [← Category.assoc, ← Category.assoc]; congr 1
    simp only [comp_lift, Category.comp_id, SSet.comp_const, hPt1]
  have hDiagTgt : spaces.{u}.δ 0 (SSet.yonedaEquiv d_diag) = twoPointsSpace.{u} := by
    have h1 : spaces.{u}.δ 0 (SSet.yonedaEquiv d_diag) = spaces.{u}.δ 0 (SSet.yonedaEquiv rgtE) := by
      rw [delta_yonedaEquiv_local, delta_yonedaEquiv_local]; congr 1
      dsimp only [d_diag, rgtE]; rw [← Category.assoc, ← Category.assoc]; congr 1
      simp only [comp_lift, Category.comp_id, SSet.comp_const, hPt0]
    exact h1.trans hRgtTgt
  let eTop := Edge.mk' (SSet.yonedaEquiv topE)
  let eRgt := (Edge.mk' (SSet.yonedaEquiv rgtE)).ofEq hRgtSrc hRgtTgt
  let eLft := (Edge.mk' (SSet.yonedaEquiv lftE)).ofEq hLftSrc rfl
  let eBot := (Edge.mk' (SSet.yonedaEquiv botE)).ofEq hBotSrc hBotTgt
  let eDiag := (Edge.mk' (SSet.yonedaEquiv d_diag)).ofEq hDiagSrc hDiagTgt
  have hLow : Edge.CompStruct eTop eRgt eDiag := by
    refine ⟨lowerT, ?_, ?_, ?_⟩
    · change spaces.{u}.δ 2 (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ sq₁)) = SSet.yonedaEquiv topE
      rw [delta_yonedaEquiv_local]; congr 1
      dsimp only [topE]; rw [← Category.assoc]; congr 1; rw [comp_lift]; congr 1
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    · change spaces.{u}.δ 0 (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ sq₁)) = SSet.yonedaEquiv rgtE
      rw [delta_yonedaEquiv_local]; congr 1
      dsimp only [rgtE]; rw [← Category.assoc]; congr 1; rw [comp_lift]; congr 1
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    · change spaces.{u}.δ 1 (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ sq₁)) = SSet.yonedaEquiv d_diag
      rw [delta_yonedaEquiv_local]; congr 1
      dsimp only [d_diag]; rw [← Category.assoc]; congr 1; rw [comp_lift]; congr 1
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  have hUpp : Edge.CompStruct eLft eBot eDiag := by
    refine ⟨upperT, ?_, ?_, ?_⟩
    · change spaces.{u}.δ 2 (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ sq₁)) = SSet.yonedaEquiv lftE
      rw [delta_yonedaEquiv_local]; congr 1
      dsimp only [lftE]; rw [← Category.assoc]; congr 1; rw [comp_lift]; congr 1
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    · change spaces.{u}.δ 0 (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ sq₁)) = SSet.yonedaEquiv botE
      rw [delta_yonedaEquiv_local]; congr 1
      dsimp only [botE]; rw [← Category.assoc]; congr 1; rw [comp_lift]; congr 1
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    · change spaces.{u}.δ 1 (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ sq₁)) = SSet.yonedaEquiv d_diag
      rw [delta_yonedaEquiv_local]; congr 1
      dsimp only [d_diag]; rw [← Category.assoc]; congr 1; rw [comp_lift]; congr 1
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
      · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  refine ⟨fun c ↦ ?_⟩
  have hEqDiag : mapπ₀ (spacesHom eTop ≫ spacesHom eRgt).hom =
      mapπ₀ (spacesHom eLft ≫ spacesHom eBot).hom :=
    (mapπ₀_spacesHom_comp hLow).trans (mapπ₀_spacesHom_comp hUpp).symm
  have hSrcEq : spaces.{u}.δ 1 (SSet.yonedaEquiv topE) = z₁ := by
    rw [delta_yonedaEquiv_local]
    have hT : stdSimplex.δ (1 : Fin 2) ≫ topE =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ sq₁ := by
      dsimp only [topE]; rw [← Category.assoc]; congr 1
      simp only [comp_lift, Category.comp_id, SSet.comp_const, hPt1]
    rw [hT]; exact hV00
  let c' : π₀ (spaces.vertexEquiv (spaces.{u}.δ 1 (SSet.yonedaEquiv topE))).obj :=
    cast (congrArg (fun x ↦ π₀ (spaces.vertexEquiv x).obj) hSrcEq.symm) c
  have hApp := congrFun hEqDiag c'
  have hVal : ∀ {mid : spaces.{u} _⦋0⦌} (b : Bool)
      (e : Edge mid twoPointsSpace.{u})
      (he : e.edge = (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up b)))).edge)
      (g : spaces.vertexEquiv (spaces.{u}.δ 1 (SSet.yonedaEquiv topE)) ⟶ spaces.vertexEquiv mid),
      mapπ₀ (g ≫ spacesHom e).hom c' =
        π₀.mk (ULift.up b : (twoPointsKan.{u}.obj) _⦋0⦌) := by
    intro mid b e he g
    have hMidEq : mid = onePointSpacesVertex.{u} :=
      e.src_eq.symm.trans ((congrArg (spaces.{u}.δ 1) he).trans
        (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up b)))).src_eq)
    have h1 : spacesHom e = eqToHom (congrArg spaces.vertexEquiv hMidEq) ≫
        ObjectProperty.homMk (discreteKanPoint (ULift.up b)) := by
      have h0 := spacesHom_spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up b)))
      have key : ∀ {a : spaces.{u} _⦋0⦌} (ha : a = onePointSpacesVertex.{u})
          (e' : Edge a twoPointsSpace.{u}),
          e'.edge = (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up b)))).edge →
          spacesHom e' = eqToHom (congrArg spaces.vertexEquiv ha) ≫
            ObjectProperty.homMk (discreteKanPoint (ULift.up b)) := by
        rintro a rfl e' he'
        obtain rfl : e' = spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up b))) :=
          Edge.ext he'
        simpa only [eqToHom_refl, Category.id_comp] using h0
      exact key hMidEq e he
    rw [h1]
    generalize c' = c''
    induction c'' with | _ v
    rw [mapπ₀_mk]
    rfl
  have hLVal := hVal false eRgt (by rw [show eRgt.edge = SSet.yonedaEquiv rgtE from rfl, hrgt, Equiv.apply_symm_apply]; rfl) (spacesHom eTop)
  have hRVal := hVal true eBot (by rw [show eBot.edge = SSet.yonedaEquiv botE from rfl, hbot, Equiv.apply_symm_apply]; rfl) (spacesHom eLft)
  rw [hLVal, hRVal] at hApp
  have hConst : ∀ x y : (twoPointsKan.{u}.obj) _⦋0⦌,
      π₀.mk x = π₀.mk y → x = y := by
    intro x y hxy
    let f : π₀ (twoPointsKan.{u}.obj) → ULift.{u} Bool :=
      π₀.lift id (fun _ _ e ↦ by
        have h0 : (twoPointsKan.{u}.obj).δ 0 e.edge = e.edge := rfl
        have h1 : (twoPointsKan.{u}.obj).δ 1 e.edge = e.edge := rfl
        exact e.src_eq.symm.trans (h1.trans (h0.symm.trans e.tgt_eq)))
    exact congrArg f hxy
  have hFalseTrue : ULift.up false = ULift.up true := hConst _ _ hApp
  exact Bool.noConfusion (congrArg ULift.down hFalseTrue)

/-- **Two-point fiber-swap comparison-choice regression**
(Yonoha `#3891#issuecomment-8026229724` (3)).
In `X = spaces.{u}`, with `U = {false, true}`, `V = *`, point selection `a₀ : * ⟶ U` (`false`),
and the swapped point `a₁ = σ ∘ a₀ : * ⟶ U` (`true`), there exists a self-equivalence
`w_U : X_{/U} ⟶ X_{/U}` (fiber swap along `σ`) satisfying:
1. `categoricalEquivalences w_U`;
2. `w_U` preserves the constant-family structure map `π_U^*` (`AreHomotopic (π_U^* ≫ w_U) π_U^*`);
3. conjugating the pullback `a₀^* : X_{/U} ⟶ X_{/V}` by `(w_U, 𝟙)` yields `a₁^*`
   (`AreHomotopic (w_U ≫ a₀^*) a₁^*`), and **NOT** `a₀^*` (`¬ AreHomotopic (w_U ≫ a₀^*) a₀^*`),
   demonstrating that unrelated pointwise endpoint equivalences `w_U, w_V` do not preserve the
   exact mapping-space comparison. -/
theorem twoPointsFiberSwap_regression
    (π_U : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) spaces.{u})
    (hπ_U : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) π_U.inverseImage)
    {a₀_pull a₁_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})}
    (ha₀ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})) ≫ a₀_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}).symm)))
    (ha₁ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})) ≫ a₁_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}).symm))) :
    ∃ w_U : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
      categoricalEquivalences w_U ∧
      AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage ∧
      AreHomotopic (w_U ≫ a₀_pull) a₁_pull ∧
      ¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull := by
  have hS : IsInfinityTopos.{u, u + 1} spaces.{u} := isInfinityTopos_spaces.{u}
  have := hS.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const twoPointsSpace.{u} :
    (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  have := quasicategory_simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
    (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  -- Construct `w_U` as the pullback functor `σ^*` along the swap edge `σ : U ≃ U`!
  let σEdge : Edge twoPointsSpace.{u} twoPointsSpace.{u} := spacesEdgeOfHom twoPointsSwapIso.{u}.hom
  let σMap : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm σEdge.edge
  have hσ_src : edgeEndpointPoint σMap 0 = SSet.const twoPointsSpace.{u} :=
    edgeEndpointPoint_yoneda_src σEdge
  have hσ_tgt : edgeEndpointPoint σMap 1 = SSet.const twoPointsSpace.{u} :=
    edgeEndpointPoint_yoneda_tgt σEdge
  obtain ⟨gσ, hgσ⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hS) σMap
  let w_U := eqToHom (congrArg simplicialOvercategory hσ_tgt.symm) ≫ gσ ≫
    eqToHom (congrArg simplicialOvercategory hσ_src)
  -- Helper: any composable pair `f : A ⟶ B`, `g : B ⟶ C` in `KanCat` yields a 2-simplex in `spaces`.
  have mkSpacesComp : ∀ {A B C : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ C),
      Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g)) := by
    intro A B C f g
    let τ : spaces.{u} _⦋2⦌ :=
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
    refine ⟨τ, ?_, ?_, ?_⟩
    · exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 2 _).symm.trans
        (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f g))
    · exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _).symm.trans
        (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f g))
    · exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 1 _).symm.trans
        (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f g))
  -- Helper: `spacesEdgeOfHom (𝟙 A) = Edge.id (spaces.ofKan A)`.
  have hSpacesId : spacesEdgeOfHom (𝟙 twoPointsKan.{u}) = Edge.id twoPointsSpace.{u} := by
    have h := spacesEdgeOfHom_spacesHom (Edge.id twoPointsSpace.{u})
    have hId : spacesHom (Edge.id twoPointsSpace.{u}) = 𝟙 twoPointsKan.{u} :=
      spacesHom_id twoPointsSpace.{u}
    rwa [hId] at h
  -- 1. `w_U ≫ w_U ≃ 𝟙` (hence `categoricalEquivalences w_U`):
  have hCompSelf : Edge.CompStruct σEdge σEdge (Edge.id twoPointsSpace.{u}) := by
    have h := mkSpacesComp twoPointsSwapIso.{u}.hom twoPointsSwapIso.{u}.hom
    have hInv : twoPointsSwapIso.{u}.hom ≫ twoPointsSwapIso.{u}.hom = 𝟙 twoPointsKan.{u} :=
      twoPointsSwapIso.{u}.hom_inv_id
    rw [hInv, hSpacesId] at h
    exact h
  have hw_sq : AreHomotopic (w_U ≫ w_U) (𝟙 _) := by
    let σ₂ : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm hCompSelf.simplex
    have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ₂ = σMap := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hCompSelf.d₂
    have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ₂ = σMap := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hCompSelf.d₀
    have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ₂ = SSet.const twoPointsSpace.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
      exact hCompSelf.d₁.trans (edge_id_eq_yonedaEquiv_const twoPointsSpace.{u})
    obtain ⟨gId, hgId⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hS)
      (SSet.const twoPointsSpace.{u} : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    have hgId_const : AreHomotopic gId (eqToHom (congrArg simplicialOvercategory (by simp [edgeEndpointPoint]))) :=
      areHomotopic_slicePullback_const hS twoPointsSpace.{u} hgId
    have hc1 : simplicialOvercategory (SSet.const twoPointsSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) =
        simplicialOvercategory (edgeEndpointPoint (SSet.const twoPointsSpace.{u} : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) 1) := by
      simp [edgeEndpointPoint]
    have hc0 : simplicialOvercategory (edgeEndpointPoint (SSet.const twoPointsSpace.{u} : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) 0) =
        simplicialOvercategory (SSet.const twoPointsSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) := by
      simp [edgeEndpointPoint]
    have hδ₁_1 : simplicialOvercategory (SSet.const twoPointsSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) =
        simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ₂) 1) := by
      rw [hδ₁]; exact hc1
    have hδ₁_0 : simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ₂) 0) =
        simplicialOvercategory (SSet.const twoPointsSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) := by
      rw [hδ₁]; exact hc0
    have hTri := areHomotopic_slicePullback_comp hS σ₂
      (isAssociatedRight_slicePullback_transport hδ₂ hgσ)
      (isAssociatedRight_slicePullback_transport hδ₀ hgσ)
      (isAssociatedRight_slicePullback_transport hδ₁ hgId)
      (by rw [hδ₁, hδ₀, hσ_tgt]; simp [edgeEndpointPoint])
      (by rw [hδ₀, hδ₂, hσ_src, hσ_tgt])
      (by rw [hδ₂, hδ₁, hσ_src]; simp [edgeEndpointPoint])
    have h1 : AreHomotopic (eqToHom hc1 ≫ gId ≫ eqToHom hc0) (𝟙 _) := by
      have hA := (hgId_const.comp_left (eqToHom hc1)).comp_right (eqToHom hc0)
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hA
    have hL := (hTri.comp_left (eqToHom hδ₁_1)).comp_right (eqToHom hδ₁_0)
    have hLHS : eqToHom hδ₁_1 ≫
        (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₁) ≫ gId ≫
          eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₁.symm)) ≫
        eqToHom hδ₁_0 = eqToHom hc1 ≫ gId ≫ eqToHom hc0 := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hRHS : eqToHom hδ₁_1 ≫
        (eqToHom (by rw [hδ₁, hδ₀, hσ_tgt]; simp [edgeEndpointPoint]) ≫
          (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₀) ≫ gσ ≫
            eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₀.symm)) ≫
          eqToHom (by rw [hδ₀, hδ₂, hσ_src, hσ_tgt]) ≫
          (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₂) ≫ gσ ≫
            eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₂.symm)) ≫
          eqToHom (by rw [hδ₂, hδ₁, hσ_src]; simp [edgeEndpointPoint])) ≫
        eqToHom hδ₁_0 = w_U ≫ w_U := by
      dsimp only [w_U]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    simp only [Category.assoc] at hL hLHS hRHS
    rw [hLHS, hRHS] at hL
    exact hL.symm.trans h1
  have hw_cat : categoricalEquivalences w_U :=
    (categoricalEquivalences_iff_exists_inverse w_U).2
      ⟨w_U, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hw_sq,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hw_sq⟩
  -- 2. `π_U^* ≫ w_U ≃ π_U^*` by `areHomotopic_slicePullback_comp_sliceInverseImage`:
  have hw_over : AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage := by
    have hKey : ∀ {p₀ p₁ : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}}
        (hp₀ : p₀ = SSet.const twoPointsSpace.{u}) (hp₁ : p₁ = SSet.const twoPointsSpace.{u})
        (g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀)
        (hg : (slicePullbackCorrespondence σMap).IsAssociatedRight
          (eqToHom (congrArg simplicialOvercategory (hσ_tgt.trans hp₁.symm)) ≫ g ≫
            eqToHom (congrArg simplicialOvercategory (hp₀.trans hσ_src.symm)))),
        AreHomotopic (π_U.inverseImage ≫ eqToHom (congrArg simplicialOvercategory hp₁.symm) ≫ g ≫
          eqToHom (congrArg simplicialOvercategory hp₀)) π_U.inverseImage := by
      rintro p₀ p₁ rfl rfl g hg
      have h1 := areHomotopic_slicePullback_comp_sliceInverseImage hS σMap hg
        (hσ_src.symm ▸ π_U) (by cases hσ_src; exact hπ_U)
        (hσ_tgt.symm ▸ π_U) (by cases hσ_tgt; exact hπ_U)
      cases hσ_src; cases hσ_tgt
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h1
    exact hKey hσ_src hσ_tgt gσ (by simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hgσ)
  -- 3. `w_U ≫ a₀_pull ≃ a₁_pull` by `areHomotopic_slicePullback_comp` on `a₀ ≫ σ = a₁`:
  have hCompSwap : Edge.CompStruct twoPointsFalseEdge.{u} σEdge twoPointsTrueEdge.{u} := by
    have h := mkSpacesComp (ObjectProperty.homMk (discreteKanPoint (ULift.up false)))
      twoPointsSwapIso.{u}.hom
    have hEq : (ObjectProperty.homMk (discreteKanPoint (ULift.up false)) :
        onePointSpace.{u} ⟶ twoPointsKan.{u}) ≫ twoPointsSwapIso.{u}.hom =
        ObjectProperty.homMk (discreteKanPoint (ULift.up true)) :=
      InducedCategory.hom_ext (by ext d _; rfl)
    rw [hEq] at h
    exact h
  have hw_swap : AreHomotopic (w_U ≫ a₀_pull) a₁_pull := by
    let a₀Map : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge
    let a₁Map : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge
    let σ_sw : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.yonedaEquiv.symm hCompSwap.simplex
    have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ_sw = a₀Map := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hCompSwap.d₂
    have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ_sw = σMap := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hCompSwap.d₀
    have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ_sw = a₁Map := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hCompSwap.d₁
    have ha₀_src : edgeEndpointPoint a₀Map 0 = SSet.const onePointSpacesVertex.{u} :=
      edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}
    have ha₀_tgt : edgeEndpointPoint a₀Map 1 = SSet.const twoPointsSpace.{u} :=
      edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u}
    have ha₁_src : edgeEndpointPoint a₁Map 0 = SSet.const onePointSpacesVertex.{u} :=
      edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}
    have ha₁_tgt : edgeEndpointPoint a₁Map 1 = SSet.const twoPointsSpace.{u} :=
      edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u}
    have hsw1 : simplicialOvercategory (SSet.const twoPointsSpace.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) =
        simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ_sw) 1) := by
      rw [hδ₁, ha₁_tgt]
    have hsw0 : simplicialOvercategory (edgeEndpointPoint (stdSimplex.δ (1 : Fin 3) ≫ σ_sw) 0) =
        simplicialOvercategory (SSet.const onePointSpacesVertex.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) := by
      rw [hδ₁, ha₁_src]
    have hTri := areHomotopic_slicePullback_comp hS σ_sw
      (isAssociatedRight_slicePullback_transport hδ₂ ha₀)
      (isAssociatedRight_slicePullback_transport hδ₀ hgσ)
      (isAssociatedRight_slicePullback_transport hδ₁ ha₁)
      (by rw [hδ₁, hδ₀, ha₁_tgt, hσ_tgt])
      (by rw [hδ₀, hδ₂, hσ_src, ha₀_tgt])
      (by rw [hδ₂, hδ₁, ha₀_src, ha₁_src])
    have hL := (hTri.comp_left (eqToHom hsw1)).comp_right (eqToHom hsw0)
    have hLHS : eqToHom hsw1 ≫
        (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₁) ≫
          (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})) ≫ a₁_pull ≫
            eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}).symm)) ≫
          eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₁.symm)) ≫
        eqToHom hsw0 = a₁_pull := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have hRHS : eqToHom hsw1 ≫
        (eqToHom (by rw [hδ₁, hδ₀, ha₁_tgt, hσ_tgt]) ≫
          (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₀) ≫ gσ ≫
            eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₀.symm)) ≫
          eqToHom (by rw [hδ₀, hδ₂, hσ_src, ha₀_tgt]) ≫
          (eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 1)) hδ₂) ≫
            (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})) ≫ a₀_pull ≫
              eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}).symm)) ≫
            eqToHom (congrArg (fun x ↦ simplicialOvercategory (edgeEndpointPoint x 0)) hδ₂.symm)) ≫
          eqToHom (by rw [hδ₂, hδ₁, ha₀_src, ha₁_src])) ≫
        eqToHom hsw0 = w_U ≫ a₀_pull := by
      dsimp only [w_U]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    simp only [Category.assoc] at hL hLHS hRHS
    rw [hLHS, hRHS] at hL
    exact hL.symm
  -- 4. `¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull`:
  refine ⟨w_U, hw_cat, hw_over, hw_swap, fun hBad ↦ ?_⟩
  have hEq01 : AreHomotopic a₁_pull a₀_pull := hw_swap.symm.trans hBad
  -- Evaluate on `p₀ := overcategoryVertex twoPointsFalseEdge`:
  let p₀ : (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ :=
    overcategoryVertex twoPointsFalseEdge.{u}
  let y₀ := a₀_pull.app (op ⦋0⦌) p₀
  let y₁ := a₁_pull.app (op ⦋0⦌) p₀
  let proj₁ := simplicialOvercategoryProjection (SSet.const onePointSpacesVertex.{u} :
    (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let z₀ : spaces.{u} _⦋0⦌ := proj₁.app (op ⦋0⦌) y₀
  let z₁ : spaces.{u} _⦋0⦌ := proj₁.app (op ⦋0⦌) y₁
  -- Since `AreHomotopic a₁_pull a₀_pull`, `z₁ ≅ z₀` in `spaces.HomotopyCategory`, hence `spacesπ₀(z₁) ≅ spacesπ₀(z₀)`!
  obtain ⟨isoY⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq a₁_pull a₀_pull).1 hEq01)
  let evP₀ : (ihom (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))).obj
      (simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) ⟶ spaces.{u} :=
    lift (SSet.const p₀) (𝟙 _) ≫ (ihom.ev _).app _ ≫ proj₁
  have hIsoZ : Nonempty (HomotopyCategory.mk z₁ ≅ HomotopyCategory.mk z₀) := by
    let F := mapHomotopyCategory evP₀
    have hEval (f : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
        simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) :
        evP₀.app (op ⦋0⦌) (SSet.unitHomEquiv _ (curry' f)) = proj₁.app (op ⦋0⦌) (f.app (op ⦋0⦌) p₀) := by
      have h1 : curry' f ≫ evP₀ = (SSet.const p₀ : (𝟙_ SSet.{u + 1}) ⟶ _) ≫ f ≫ proj₁ := by
        dsimp only [evP₀]
        rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
        have hL : lift (SSet.const p₀ : (𝟙_ SSet.{u + 1}) ⟶ _) (curry' f) =
            (rightUnitor (𝟙_ SSet.{u + 1})).inv ≫
              ((SSet.const p₀ : (𝟙_ SSet.{u + 1}) ⟶ _) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ curry' f) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        rw [hL, Category.assoc, Category.assoc]
        have hEv : (𝟙 _ ⊗ₘ curry' f) ≫ (ihom.ev _).app _ = (rightUnitor _).hom ≫ f := by
          change (_ ◁ MonoidalClosed.curry ((rightUnitor _).hom ≫ f)) ≫ (ihom.ev _).app _ = _
          exact whiskerLeft_curry_ihom_ev_app _ _ _
        rw [← Category.assoc (𝟙 _ ⊗ₘ curry' f), hEv, Category.assoc (rightUnitor _).hom,
          ← Category.assoc (SSet.const p₀ ⊗ₘ 𝟙 (𝟙_ SSet.{u + 1})),
          show ((SSet.const p₀ : (𝟙_ SSet.{u + 1}) ⟶ _) ⊗ₘ 𝟙 (𝟙_ SSet.{u + 1})) ≫ (rightUnitor _).hom =
            (rightUnitor (𝟙_ SSet.{u + 1})).hom ≫ SSet.const p₀ by simp,
          Category.assoc, Iso.inv_hom_id_assoc]
      have h2 := congrArg (SSet.unitHomEquiv spaces.{u}) h1
      have hp0 : (SSet.const p₀ : (𝟙_ SSet.{u + 1}) ⟶ _).app (op ⦋0⦌) PUnit.unit = p₀ := by
        simp [SSet.const_app, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ by decide]
      simpa [SSet.unitHomEquiv, hp0] using h2
    have h1 : F.obj (HomotopyCategory.mk (SSet.unitHomEquiv _ (curry' a₁_pull))) =
        HomotopyCategory.mk z₁ := congrArg HomotopyCategory.mk (hEval a₁_pull)
    have h0 : F.obj (HomotopyCategory.mk (SSet.unitHomEquiv _ (curry' a₀_pull))) =
        HomotopyCategory.mk z₀ := congrArg HomotopyCategory.mk (hEval a₀_pull)
    exact ⟨eqToIso h1.symm ≪≫ F.mapIso isoY ≪≫ eqToIso h0⟩
  obtain ⟨isoZ⟩ := hIsoZ
  -- (a) `spacesπ₀.obj (mk z₁)` is EMPTY (by `twoPointsFiberSwap_z1_empty`):
  have hz₁_empty : IsEmpty (spacesπ₀.obj (HomotopyCategory.mk z₁)) :=
    twoPointsFiberSwap_z1_empty ha₁
  -- (b) `spacesπ₀.obj (mk z₀)` is NONEMPTY (by `twoPointsFiberSwap_z0_nonempty`):
  have hz₀_nonempty : Nonempty (spacesπ₀.obj (HomotopyCategory.mk z₀)) :=
    twoPointsFiberSwap_z0_nonempty ha₀
  -- Contradiction from `isoZ : HomotopyCategory.mk z₁ ≅ HomotopyCategory.mk z₀`:
  obtain ⟨c⟩ := hz₀_nonempty
  exact hz₁_empty.false ((spacesπ₀.mapIso isoZ).inv c)

end FiberSwapRegression

end

end HigherToposTheory.EtaleSliceFunctor
