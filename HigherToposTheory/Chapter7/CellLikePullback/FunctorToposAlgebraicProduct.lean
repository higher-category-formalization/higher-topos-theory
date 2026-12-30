module

public import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
public import HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion

import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter5.ReflectiveAccessibility
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.BasisSheafEquivalence
import HigherToposTheory.Chapter7.CellLikeToposFibres
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.PresheafRightAdjoints
import all HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Algebraic product decomposition of functor ∞-topoi

Let `C : SSet.{u}` be a small ∞-category admitting finite limits with final object `c₁`, and let
`K = U(Cᵒᵖ) : SSet.{u + 1}` with initial vertex `k₀ = U(c₁ᵒᵖ)`. For any two ∞-topoi `W, Z`
(`IsInfinityTopos.{u, u + 1}`) and any geometric morphism `γW : W ⟶ 𝒮`, precomposition with
`(ihom K).map γW.inverseImage : P(C) ⟶ Fun(K, W)` and `diagonalFunctor K W : W ⟶ Fun(K, W)`
induces a categorical equivalence of ∞-categories of algebraic morphisms:
`functorToposAlgebraicComparison : Fun^*(Fun(K, W), Z) ⟶ Fun^*(P(C), Z) ⊗ Fun^*(W, Z)`
(`categoricalEquivalences_functorToposAlgebraicComparison`).

As an immediate corollary (`exists_essSurj_factorization_through_functorTopos`), every geometric
morphism `q : Y' ⟶ Y` factors through `evalAtInitialGeometricMorphism : Fun(K, Y) ⟶ Y` via a
geometric morphism `r : Y' ⟶ Fun(K, Y)` whose inverse image `r^*` is essentially surjective on
homotopy categories.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet CartesianMonoidalCategory
open HigherToposTheory.FilteredDiagonalBaseChange
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint quasicategory_ulift_iff)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CellLikePullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 0: Elementary homotopy and full-faithfulness helpers -/

private theorem isInitial_ulift_op_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁) :
    LeanFormalizations.Quasicategories.IsInitial
      ((SSet.uliftFunctor.{u + 1, u}).obj C.op) (ULift.up (opObjEquiv.symm c₁)) := by
  rw [isInitial_ulift_iff, isInitial_iff_isFinal_op]
  let eIso : C.op.op ≅ C := SSet.opEquivalence.counitIso.app C
  have htriv :=
    (LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection c₁).1 hc₁
  rw [LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection]
  let p₀ : (Δ[0] : SSet.{u}) ⟶ C.op.op := SSet.const (opObjEquiv.symm (opObjEquiv.symm c₁))
  let p₁ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c₁
  have hIso : Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p₀) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p₁) :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsArrow (Δ[0] : SSet.{u})).mapIso
      (Under.isoMk (f := Under.mk p₀) (g := Under.mk p₁) eIso (by rfl))
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff hIso).2 htriv

private theorem isFullyFaithful_of_categorical {A B : SSet.{u}} {f : A ⟶ B}
    (hf : SSet.categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hf)).1

private theorem areHomotopic_app_iso {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (a : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) a)) := by
  let : (functorSimplicialSet A B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨iso⟩ := h
  let ev := mapHomotopyCategory (evalAtVertex a B)
  have hf : ev.obj (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv A B).symm f)) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) a) :=
    congrArg HomotopyCategory.mk
      ((evalAtVertex_app_eq a ((functorSimplicialSetVertexEquiv A B).symm f)).trans
        (congrArg (fun k : A ⟶ B ↦ k.app (op ⦋0⦌) a) (Equiv.apply_symm_apply _ f)))
  have hg : ev.obj (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv A B).symm g)) =
      HomotopyCategory.mk (g.app (op ⦋0⦌) a) :=
    congrArg HomotopyCategory.mk
      ((evalAtVertex_app_eq a ((functorSimplicialSetVertexEquiv A B).symm g)).trans
        (congrArg (fun k : A ⟶ B ↦ k.app (op ⦋0⦌) a) (Equiv.apply_symm_apply _ g)))
  exact ⟨eqToIso hf.symm ≪≫ ev.mapIso iso ≪≫ eqToIso hg⟩

private theorem isIso_homMk_of_edge_eq {X : SSet.{u}} {x₁ y₁ x₂ y₂ : X _⦋0⦌}
    (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (he : e₁.edge = e₂.edge)
    (h : IsIso (SSet.HomotopyCategory.homMk e₁)) :
    IsIso (SSet.HomotopyCategory.homMk e₂) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (X.δ 1) he).trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (X.δ 0) he).trans e₂.tgt_eq)
  subst hx hy
  have hE : e₁ = e₂ := Edge.ext he
  exact hE ▸ h

private theorem isIso_cylinderEdge_of_isEquivalenceCylinder {A B : SSet.{u}} [B.Quasicategory]
    {H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B}
    (hEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H) (a : A _⦋0⦌) :
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (cylinderEdge H a))) := by
  have hpt := (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
    (Edge.mk' (SSet.yonedaEquiv (curry H)))).1 hEq a
  refine isIso_homMk_of_edge_eq _ _ ?_ hpt
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H)) ≫ evalAtVertex a B =
    SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ H))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]

private theorem areHomotopic_pre_app {A B Z : SSet.{u}} [B.Quasicategory] [Z.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((pre f).app Z) ((pre g).app Z) := by
  let : (functorSimplicialSet A Z).Quasicategory := functorSimplicialSet_quasicategory A Z
  let : (functorSimplicialSet B Z).Quasicategory := functorSimplicialSet_quasicategory B Z
  obtain ⟨H, h₀, h₁, hEq⟩ := exists_equivalenceCylinder_of_homotopic h
  let H' : ((ihom B).obj Z ⊗ (Δ[1] : SSet.{u})) ⟶ (ihom A).obj Z :=
    curry (lift (lift (fst A _) (snd A _ ≫ snd _ _) ≫ H) (snd A _ ≫ fst _ _) ≫
      (ihom.ev B).app Z)
  have hH'₀ : SSet.ι₀ ≫ H' = (pre f).app Z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((pre f).app Z), uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, F⟩
      exact ConcreteCategory.congr_hom (congr_app h₀ d) a
    · simp
  have hH'₁ : SSet.ι₁ ≫ H' = (pre g).app Z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((pre g).app Z), uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, F⟩
      exact ConcreteCategory.congr_hom (congr_app h₁ d) a
    · simp
  refine areHomotopic_of_pointwise_isIso H' hH'₀ hH'₁ fun F ↦ ?_
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  intro a
  have hEdge : ((Edge.mk' (cylinderEdge H a)).map (functorSimplicialSetVertexEquiv B Z F)).edge =
      ((Edge.mk' (cylinderEdge H' F)).map (evalAtVertex a Z)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 _) ≫ H)) ≫
        functorSimplicialSetVertexEquiv B Z F =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const F) (𝟙 _) ≫ H')) ≫ evalAtVertex a Z
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, comp_evalAtVertex]
    dsimp only [H']
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
    have hF := ConcreteCategory.congr_hom
      (congr_app (lift_const_comp_ihom_ev (K := B) (X := Z) F) d)
      (H.app d (((SSet.const a : (Δ[1] : SSet.{u}) ⟶ A).app d t), t))
    exact hF
  have ha : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (cylinderEdge H a))) :=
    isIso_cylinderEdge_of_isEquivalenceCylinder hEq a
  have hmap : IsIso (SSet.HomotopyCategory.homMk
      ((Edge.mk' (cylinderEdge H a)).map (functorSimplicialSetVertexEquiv B Z F))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso (mapHomotopyCategory (functorSimplicialSetVertexEquiv B Z F)) _
  exact isIso_homMk_of_edge_eq _ _ hEdge hmap

private theorem areHomotopic_ihom_map (K : SSet.{u}) {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((ihom K).map f) ((ihom K).map g) := by
  let : ((ihom K).obj B).Quasicategory := functorSimplicialSet_quasicategory K B
  obtain ⟨H, h₀, h₁, hEq⟩ := exists_equivalenceCylinder_of_homotopic h
  let H' : ((ihom K).obj A ⊗ (Δ[1] : SSet.{u})) ⟶ (ihom K).obj B :=
    curry (lift (lift (fst K _) (snd K _ ≫ fst _ _) ≫ (ihom.ev K).app A)
      (snd K _ ≫ snd _ _) ≫ H)
  have hH'₀ : SSet.ι₀ ≫ H' = (ihom K).map f := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom K).map f),
      uncurry_natural_right, uncurry_id_eq_ev, ← Category.assoc]
    have hl : (K ◁ SSet.ι₀) ≫ lift (lift (fst K _) (snd K _ ≫ fst _ _) ≫ (ihom.ev K).app A)
        (snd K _ ≫ snd _ _) = (ihom.ev K).app A ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, F⟩; rfl
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, F⟩; rfl
    rw [hl, Category.assoc, h₀]
  have hH'₁ : SSet.ι₁ ≫ H' = (ihom K).map g := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom K).map g),
      uncurry_natural_right, uncurry_id_eq_ev, ← Category.assoc]
    have hl : (K ◁ SSet.ι₁) ≫ lift (lift (fst K _) (snd K _ ≫ fst _ _) ≫ (ihom.ev K).app A)
        (snd K _ ≫ snd _ _) = (ihom.ev K).app A ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, F⟩; rfl
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨k, F⟩; rfl
    rw [hl, Category.assoc, h₁]
  refine areHomotopic_of_pointwise_isIso H' hH'₀ hH'₁ fun F ↦ ?_
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  intro k
  have hEdge : (Edge.mk' (cylinderEdge H ((evalAtVertex k A).app (op ⦋0⦌) F))).edge =
      ((Edge.mk' (cylinderEdge H' F)).map (evalAtVertex k B)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        (lift (SSet.const ((evalAtVertex k A).app (op ⦋0⦌) F)) (𝟙 _) ≫ H)) =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const F) (𝟙 _) ≫ H')) ≫ evalAtVertex k B
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, comp_evalAtVertex]
    dsimp only [H']
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
      have hl : lift ((lift (SSet.const F) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (SSet.const k) (𝟙 ((ihom K).obj A ⊗ Δ[1]))) ≫ fst K _)
          ((lift (SSet.const F) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (SSet.const k) (𝟙 ((ihom K).obj A ⊗ Δ[1]))) ≫ snd K _ ≫ fst _ _) =
          SSet.const F ≫ lift (SSet.const k) (𝟙 ((ihom K).obj A)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hl, Category.assoc]
      change SSet.const ((evalAtVertex k A).app (op ⦋0⦌) F) =
        SSet.const F ≫ evalAtVertex k A
      exact (SSet.const_comp F (evalAtVertex k A)).symm
    · simp [SSet.comp_const]
  exact isIso_homMk_of_edge_eq _ _ hEdge
    (isIso_cylinderEdge_of_isEquivalenceCylinder hEq ((evalAtVertex k A).app (op ⦋0⦌) F))

private theorem isLeftExact_of_rightAdjoint {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) : IsLeftExact R := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD R).2 fun K _ q hq ↦ ?_
  exact hAdj.isLimitDiagram_comp q hq

private theorem locallySmall_of_isInfinityTopos {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∀ x y : Z _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨C, hCq, -, i, hi_ff⟩ := exists_finiteLimit_presheafEmbedding hZ
  let : C.Quasicategory := hCq
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact fun x y ↦ locallySmall_of_isFullyFaithful hi_ff
    (locallySmall_printedPresheaves C) x y

private theorem isFullyFaithful_tensorHom {A₁ B₁ A₂ B₂ : SSet.{u}}
    [A₁.Quasicategory] [B₁.Quasicategory] [A₂.Quasicategory] [B₂.Quasicategory]
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (hf₁ : SimplicialMap.IsFullyFaithful f₁) (hf₂ : SimplicialMap.IsFullyFaithful f₂) :
    SimplicialMap.IsFullyFaithful (f₁ ⊗ₘ f₂) := by
  let : (A₁ ⊗ A₂).Quasicategory := quasicategory_of_innerFibration (snd A₁ A₂)
  let : (B₁ ⊗ B₂).Quasicategory := quasicategory_of_innerFibration (snd B₁ B₂)
  let S₁ := essentialImageSubcategory f₁
  let S₂ := essentialImageSubcategory f₂
  let P₁₂ : ObjectProperty (B₁ ⊗ B₂).HomotopyCategory := fun x ↦
    essentialImageProperty f₁ ((mapHomotopyCategory (fst B₁ B₂)).obj x) ∧
    essentialImageProperty f₂ ((mapHomotopyCategory (snd B₁ B₂)).obj x)
  let S₁₂ := fullSubcategory (B₁ ⊗ B₂) P₁₂
  let : (S₁ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (S₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (S₁₂ : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : ((S₁ : SSet.{u}) ⊗ (S₂ : SSet.{u})).Quasicategory := quasicategory_of_innerFibration (snd _ _)
  have hRangeProd : Subcomplex.range (S₁.ι ⊗ₘ S₂.ι) ≤ S₁₂ :=
    range_le_fullSubcategory_of_vertices _ _ fun z ↦
      ⟨(mem_fullSubcategory_obj_zero _ _).1 z.1.property,
       (mem_fullSubcategory_obj_zero _ _).1 z.2.property⟩
  let isoProd : ((S₁ : SSet.{u}) ⊗ (S₂ : SSet.{u})) ≅ (S₁₂ : SSet.{u}) :=
    { hom := Subcomplex.lift (S₁.ι ⊗ₘ S₂.ι) hRangeProd
      inv := lift
        (Subcomplex.lift (S₁₂.ι ≫ fst B₁ B₂) (range_le_fullSubcategory_of_vertices _ _ fun z ↦
          ((mem_fullSubcategory_obj_zero _ _).1 z.property).1))
        (Subcomplex.lift (S₁₂.ι ≫ snd B₁ B₂) (range_le_fullSubcategory_of_vertices _ _ fun z ↦
          ((mem_fullSubcategory_obj_zero _ _).1 z.property).2))
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · apply (cancel_mono S₁.ι).1
          simp [Category.assoc, Subcomplex.lift_ι, tensorHom_fst]
        · apply (cancel_mono S₂.ι).1
          simp [Category.assoc, Subcomplex.lift_ι, tensorHom_snd]
      inv_hom_id := by
        apply (cancel_mono S₁₂.ι).1
        apply CartesianMonoidalCategory.hom_ext
        · simp [Category.assoc, Subcomplex.lift_ι]
        · simp [Category.assoc, Subcomplex.lift_ι] }
  have hIsoProd_ι : isoProd.hom ≫ S₁₂.ι = S₁.ι ⊗ₘ S₂.ι :=
    Subcomplex.lift_ι (S₁.ι ⊗ₘ S₂.ι) hRangeProd
  have hfac : f₁ ⊗ₘ f₂ = (toEssentialImage f₁ ⊗ₘ toEssentialImage f₂) ≫ isoProd.hom ≫ S₁₂.ι := by
    rw [hIsoProd_ι, MonoidalCategory.tensorHom_comp_tensorHom, toEssentialImage_ι,
      toEssentialImage_ι]
  rw [hfac]
  let : IsIso isoProd.hom := Iso.isIso_hom isoProd
  have heq : SSet.categoricalEquivalences ((toEssentialImage f₁ ⊗ₘ toEssentialImage f₂) ≫
      isoProd.hom) :=
    categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_toEssentialImage hf₁).tensorHom
        (categoricalEquivalences_toEssentialImage hf₂))
      (categoricalEquivalences.of_isIso isoProd.hom)
  rw [← Category.assoc]
  exact SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_of_categorical heq)
    (isFullyFaithful_fullSubcategory_ι P₁₂)

/-! ### Part 1: Currying isomorphism `Fun(U(Cᵒᵖ), P(E)) ≅ P(C ⊗ E)` -/

/-- Strict isomorphism `U(A ⊗ B) ≅ U(A) ⊗ U(B)` for `SSet.uliftFunctor`. -/
private def uliftProdIso (A B : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (A ⊗ B) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ (SSet.uliftFunctor.{u + 1, u}).obj B :=
  { hom := lift ((SSet.uliftFunctor.{u + 1, u}).map (fst A B))
      ((SSet.uliftFunctor.{u + 1, u}).map (snd A B))
    inv :=
      { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up (p.1.down, p.2.down)
        naturality := fun _ _ _ ↦ rfl }
    hom_inv_id := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      rcases x with ⟨⟨a, b⟩⟩; rfl
    inv_hom_id := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      rcases x with ⟨⟨a⟩, ⟨b⟩⟩; rfl }

/-- Strict isomorphism `(A ⊗ B).op ≅ A.op ⊗ B.op`. -/
private def opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op :=
  { hom := lift (opFunctor.map (fst A B)) (opFunctor.map (snd A B))
    inv :=
      { app := fun _ ↦ TypeCat.ofHom fun p ↦ (p.1, p.2)
        naturality := fun _ _ _ ↦ rfl }
    hom_inv_id := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
    inv_hom_id := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl }

/-- Currying isomorphism `(ihom A).obj ((ihom B).obj X) ≅ (ihom (A ⊗ B)).obj X`. -/
private def ihomCurryingIso (A B X : SSet.{u}) :
    (ihom A).obj ((ihom B).obj X) ≅ (ihom (A ⊗ B)).obj X :=
  { hom := curry (((β_ A B).hom ▷ _) ≫ (α_ B A _).hom ≫
      (B ◁ (ihom.ev A).app ((ihom B).obj X)) ≫ (ihom.ev B).app X)
    inv := curry (curry ((α_ B A _).inv ≫ ((β_ B A).hom ▷ _) ≫
      (ihom.ev (A ⊗ B)).app X))
    hom_inv_id := by
      let f : (ihom A).obj ((ihom B).obj X) ⟶ (ihom (A ⊗ B)).obj X :=
        curry (((β_ A B).hom ▷ (ihom A).obj ((ihom B).obj X)) ≫ (α_ B A _).hom ≫
          (B ◁ (ihom.ev A).app ((ihom B).obj X)) ≫ (ihom.ev B).app X)
      apply uncurry_injective; apply uncurry_injective
      change uncurry (uncurry (f ≫ curry (curry ((α_ B A _).inv ≫ ((β_ B A).hom ▷ _) ≫
        (ihom.ev (A ⊗ B)).app X)))) = uncurry (uncurry (𝟙 _))
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
        uncurry_id_eq_ev, uncurry_eq]
      have h1 : B ◁ A ◁ f ≫ (α_ B A ((ihom (A ⊗ B)).obj X)).inv =
          (α_ B A ((ihom A).obj ((ihom B).obj X))).inv ≫ (B ⊗ A) ◁ f :=
        (associator_inv_naturality_right B A f).symm
      have h2 : (B ⊗ A) ◁ f ≫ (β_ B A).hom ▷ (ihom (A ⊗ B)).obj X =
          (β_ B A).hom ▷ (ihom A).obj ((ihom B).obj X) ≫ (A ⊗ B) ◁ f := by
        rw [whisker_exchange]
      have h3 : (A ⊗ B) ◁ f ≫ (ihom.ev (A ⊗ B)).app X =
          ((β_ A B).hom ▷ (ihom A).obj ((ihom B).obj X)) ≫ (α_ B A _).hom ≫
            (B ◁ (ihom.ev A).app ((ihom B).obj X)) ≫ (ihom.ev B).app X := by
        rw [← uncurry_eq]; exact uncurry_curry _
      calc
        B ◁ A ◁ f ≫ (α_ B A ((ihom (A ⊗ B)).obj X)).inv ≫
            (β_ B A).hom ▷ (ihom (A ⊗ B)).obj X ≫ (ihom.ev (A ⊗ B)).app X
          = (α_ B A ((ihom A).obj ((ihom B).obj X))).inv ≫
              ((B ⊗ A) ◁ f ≫ (β_ B A).hom ▷ (ihom (A ⊗ B)).obj X) ≫
              (ihom.ev (A ⊗ B)).app X := by
            rw [← Category.assoc, h1, Category.assoc, Category.assoc]
        _ = (α_ B A ((ihom A).obj ((ihom B).obj X))).inv ≫
              (β_ B A).hom ▷ (ihom A).obj ((ihom B).obj X) ≫
              ((A ⊗ B) ◁ f ≫ (ihom.ev (A ⊗ B)).app X) := by
            rw [h2, Category.assoc]
        _ = (((α_ B A ((ihom A).obj ((ihom B).obj X))).inv ≫
              ((β_ B A).hom ▷ (ihom A).obj ((ihom B).obj X) ≫
                (β_ A B).hom ▷ (ihom A).obj ((ihom B).obj X))) ≫
              (α_ B A ((ihom A).obj ((ihom B).obj X))).hom) ≫
              (B ◁ (ihom.ev A).app ((ihom B).obj X)) ≫ (ihom.ev B).app X := by
            rw [h3]; simp only [Category.assoc]
        _ = B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X := by
            rw [← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight,
              Category.comp_id, Iso.inv_hom_id, Category.id_comp]
    inv_hom_id := by
      let g : (ihom (A ⊗ B)).obj X ⟶ (ihom A).obj ((ihom B).obj X) :=
        curry (curry ((α_ B A ((ihom (A ⊗ B)).obj X)).inv ≫ ((β_ B A).hom ▷ _) ≫
          (ihom.ev (A ⊗ B)).app X))
      apply uncurry_injective
      change uncurry (g ≫ curry (((β_ A B).hom ▷ _) ≫ (α_ B A _).hom ≫
        (B ◁ (ihom.ev A).app ((ihom B).obj X)) ≫ (ihom.ev B).app X)) = uncurry (𝟙 _)
      rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
      have h1 : (A ⊗ B) ◁ g ≫ (β_ A B).hom ▷ ((ihom A).obj ((ihom B).obj X)) =
          (β_ A B).hom ▷ (ihom (A ⊗ B)).obj X ≫ (B ⊗ A) ◁ g := by
        rw [whisker_exchange]
      have h2 : (B ⊗ A) ◁ g ≫ (α_ B A ((ihom A).obj ((ihom B).obj X))).hom =
          (α_ B A ((ihom (A ⊗ B)).obj X)).hom ≫ B ◁ A ◁ g :=
        (associator_naturality_right B A g).symm
      have h3 : B ◁ A ◁ g ≫ B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X =
          (α_ B A ((ihom (A ⊗ B)).obj X)).inv ≫ ((β_ B A).hom ▷ _) ≫
            (ihom.ev (A ⊗ B)).app X := by
        rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← uncurry_eq]
        change (B ◁ uncurry g) ≫ (ihom.ev B).app X = _
        rw [← uncurry_eq]
        have hg : uncurry g = curry ((α_ B A ((ihom (A ⊗ B)).obj X)).inv ≫ ((β_ B A).hom ▷ _) ≫
            (ihom.ev (A ⊗ B)).app X) := uncurry_curry _
        rw [hg, uncurry_curry]
      calc
        (A ⊗ B) ◁ g ≫ (β_ A B).hom ▷ ((ihom A).obj ((ihom B).obj X)) ≫
            (α_ B A ((ihom A).obj ((ihom B).obj X))).hom ≫
            B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X
          = (β_ A B).hom ▷ (ihom (A ⊗ B)).obj X ≫
              ((B ⊗ A) ◁ g ≫ (α_ B A ((ihom A).obj ((ihom B).obj X))).hom) ≫
              B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X := by
            rw [← Category.assoc, h1, Category.assoc, Category.assoc]
        _ = (β_ A B).hom ▷ (ihom (A ⊗ B)).obj X ≫
              (α_ B A ((ihom (A ⊗ B)).obj X)).hom ≫
              (B ◁ A ◁ g ≫ B ◁ (ihom.ev A).app ((ihom B).obj X) ≫ (ihom.ev B).app X) := by
            rw [h2]; simp only [Category.assoc]
        _ = ((β_ A B).hom ▷ (ihom (A ⊗ B)).obj X ≫
              ((α_ B A ((ihom (A ⊗ B)).obj X)).hom ≫ (α_ B A ((ihom (A ⊗ B)).obj X)).inv) ≫
              (β_ B A).hom ▷ (ihom (A ⊗ B)).obj X) ≫ (ihom.ev (A ⊗ B)).app X := by
            rw [h3]; simp only [Category.assoc]
        _ = (ihom.ev (A ⊗ B)).app X := by
            rw [Iso.hom_inv_id, Category.id_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
              id_whiskerRight, Category.id_comp] }

private def preIso {A B : SSet.{u}} (e : A ≅ B) (X : SSet.{u}) :
    (ihom B).obj X ≅ (ihom A).obj X :=
  { hom := (pre e.hom).app X
    inv := (pre e.inv).app X
    hom_inv_id := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app]
    inv_hom_id := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app] }

/-- Clean currying isomorphism `Fun(U(Cᵒᵖ), P(E)) ≅ P(C ⊗ E)`. -/
private def curryingPresheafIso' (C E : SSet.{u}) :
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj (printedPresheaves E) ≅
      printedPresheaves (C ⊗ E) :=
  ihomCurryingIso ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
      ((SSet.uliftFunctor.{u + 1, u}).obj E.op) spaces.{u} ≪≫
    preIso ((SSet.uliftFunctor.{u + 1, u}).mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op)
      spaces.{u}

/-- Evaluating `Fun(U(Cᵒᵖ), P(E))` at `m₀ = U(e₁ᵒᵖ)` in the second variable corresponds under
`curryingPresheafIso'` to presheaf restriction along `productSliceLeft C e₁ : C ⟶ C ⊗ E`. -/
private theorem curryingPresheafIso'_inv_ihom_evalAtVertex (C E : SSet.{u}) (e₁ : E _⦋0⦌) :
    (curryingPresheafIso' C E).inv ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map
          (evalAtVertex (ULift.up (opObjEquiv.symm e₁) :
            ((SSet.uliftFunctor.{u + 1, u}).obj E.op) _⦋0⦌) spaces.{u}) =
      (pre ((SSet.uliftFunctor.{u + 1, u}).map
        (opFunctor.map (productSliceLeft C e₁)))).app spaces.{u} := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let M := L.obj E.op
  let m₀ : M _⦋0⦌ := ULift.up (opObjEquiv.symm e₁)
  apply uncurry_injective
  rw [uncurry_natural_right, ← Category.id_comp ((pre _).app spaces.{u}), uncurry_pre_app,
    uncurry_id_eq_ev]
  dsimp only [curryingPresheafIso', preIso, ihomCurryingIso, Iso.trans_inv]
  rw [uncurry_natural_left, uncurry_curry, Category.assoc, comp_evalAtVertex, uncurry_curry]
  have hpreEv : ((K ⊗ M) ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
        uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
      (ihom.ev (K ⊗ M)).app spaces.{u} =
      (((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).inv) ▷ _) ≫
        (ihom.ev (L.obj (C ⊗ E).op)).app spaces.{u} := by
    rw [← uncurry_eq, ← Category.id_comp ((pre _).app spaces.{u}), uncurry_pre_app,
      uncurry_id_eq_ev]
  have hcomm : (K ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
        uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
      lift (SSet.const m₀) (𝟙 (K ⊗ (ihom (K ⊗ M)).obj spaces.{u})) ≫
      (α_ M K _).inv ≫ ((β_ M K).hom ▷ _) =
      (L.map (opFunctor.map (productSliceLeft C e₁)) ▷ _) ≫
        ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).hom ▷ _) ≫
        ((K ⊗ M) ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
          uliftProdIso C.op E.op).inv)).app spaces.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨c, F⟩; rfl
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨c, F⟩; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨c, F⟩; rfl
  calc
    K ◁ (pre ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).inv)).app spaces.{u} ≫
        (lift (SSet.const m₀) (𝟙 (K ⊗ (ihom (K ⊗ M)).obj spaces.{u})) ≫
          ((α_ M K _).inv ≫ (β_ M K).hom ▷ _ ≫ (ihom.ev (K ⊗ M)).app spaces.{u}))
      = ((K ◁ (pre ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
          lift (SSet.const m₀) (𝟙 (K ⊗ (ihom (K ⊗ M)).obj spaces.{u})) ≫
          (α_ M K _).inv ≫ ((β_ M K).hom ▷ _)) ≫ (ihom.ev (K ⊗ M)).app spaces.{u} := by
        simp only [Category.assoc]
    _ = (L.map (opFunctor.map (productSliceLeft C e₁)) ▷ _) ≫
          ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).hom ▷ _) ≫
          (((K ⊗ M) ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
            uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
            (ihom.ev (K ⊗ M)).app spaces.{u}) := by
        rw [hcomm]; simp only [Category.assoc]
    _ = _ := by
        rw [hpreEv, ← comp_whiskerRight_assoc (L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).hom,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Evaluating `Fun(U(Cᵒᵖ), P(E))` at `k₀ = U(c₁ᵒᵖ)` in the first variable corresponds under
`curryingPresheafIso'` to presheaf restriction along `productSliceRight c₁ E : E ⟶ C ⊗ E`. -/
private theorem curryingPresheafIso'_inv_evalAtVertex (C E : SSet.{u}) (c₁ : C _⦋0⦌) :
    (curryingPresheafIso' C E).inv ≫
        evalAtVertex (ULift.up (opObjEquiv.symm c₁) :
          ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) (printedPresheaves E) =
      (pre ((SSet.uliftFunctor.{u + 1, u}).map
        (opFunctor.map (productSliceRight c₁ E)))).app spaces.{u} := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let M := L.obj E.op
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  apply uncurry_injective
  rw [← Category.id_comp ((pre _).app spaces.{u}), uncurry_pre_app, uncurry_id_eq_ev]
  dsimp only [curryingPresheafIso', ihomCurryingIso]
  rw [Iso.trans_inv]
  dsimp only [preIso]
  rw [Category.assoc, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
    uncurry_natural_left, uncurry_curry]
  have hpreEv : ((K ⊗ M) ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
        uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
      (ihom.ev (K ⊗ M)).app spaces.{u} =
      (((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).inv) ▷ _) ≫
        (ihom.ev (L.obj (C ⊗ E).op)).app spaces.{u} := by
    rw [← uncurry_eq, ← Category.id_comp ((pre _).app spaces.{u}), uncurry_pre_app,
      uncurry_id_eq_ev]
  have hcomm : (M ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
        uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
      (M ◁ lift (SSet.const k₀) (𝟙 ((ihom (K ⊗ M)).obj spaces.{u}))) ≫
      (α_ M K _).inv ≫ ((β_ M K).hom ▷ _) =
      (L.map (opFunctor.map (productSliceRight c₁ E)) ▷ _) ≫
        ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).hom ▷ _) ≫
        ((K ⊗ M) ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
          uliftProdIso C.op E.op).inv)).app spaces.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨e, F⟩; rfl
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨e, F⟩; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨e, F⟩; rfl
  calc
    M ◁ (pre ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).inv)).app spaces.{u} ≫
        (M ◁ lift (SSet.const k₀) (𝟙 ((ihom (K ⊗ M)).obj spaces.{u})) ≫
          ((α_ M K _).inv ≫ (β_ M K).hom ▷ _ ≫ (ihom.ev (K ⊗ M)).app spaces.{u}))
      = ((M ◁ (pre ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
          (M ◁ lift (SSet.const k₀) (𝟙 ((ihom (K ⊗ M)).obj spaces.{u}))) ≫
          (α_ M K _).inv ≫ ((β_ M K).hom ▷ _)) ≫ (ihom.ev (K ⊗ M)).app spaces.{u} := by
        simp only [Category.assoc]
    _ = (L.map (opFunctor.map (productSliceRight c₁ E)) ▷ _) ≫
          ((L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).hom ▷ _) ≫
          (((K ⊗ M) ◁ (pre ((L.mapIso (opProdIso C E) ≪≫
            uliftProdIso C.op E.op).inv)).app spaces.{u}) ≫
            (ihom.ev (K ⊗ M)).app spaces.{u}) := by
        rw [hcomm]; simp only [Category.assoc]
    _ = _ := by
        rw [hpreEv, ← comp_whiskerRight_assoc (L.mapIso (opProdIso C E) ≪≫ uliftProdIso C.op E.op).hom,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Yoneda compatibility for `(ihom K).map (diagonalFunctor M 𝒮)` on `P(C) ⟶ P(C ⊗ E)`. -/
private theorem areHomotopic_yoneda_ihom_diagonal {C E : SSet.{u}}
    [C.Quasicategory] [E.Quasicategory] (e₁ : E _⦋0⦌) (he₁ : IsFinal E e₁) :
    let L := SSet.uliftFunctor.{u + 1, u}
    AreHomotopic
      (printedYonedaEmbedding C ≫
        (ihom (L.obj C.op)).map (diagonalFunctor (L.obj E.op) spaces.{u}) ≫
        (curryingPresheafIso' C E).hom)
      (L.map (productSliceLeft C e₁) ≫ printedYonedaEmbedding (C ⊗ E)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let M := L.obj E.op
  let : (C ⊗ E).Quasicategory := quasicategory_of_innerFibration (snd C E)
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (C ⊗ E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (printedPresheaves E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : M.Quasicategory := (quasicategory_ulift_iff E.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} M := fun _ ↦ small_of_injective ULift.down_injective
  have hm₀ := isInitial_ulift_op_of_isFinal he₁
  have hadj1 : IsQuasicategoryLeftAdjoint
      ((ihom K).map (diagonalFunctor M spaces.{u}))
      ((ihom K).map (evalAtVertex (ULift.up (opObjEquiv.symm e₁) : M _⦋0⦌) spaces.{u})) :=
    isQuasicategoryLeftAdjoint_ihom_map
      (isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex isInfinityTopos_spaces hm₀) K
  have hadj2 : IsQuasicategoryLeftAdjoint
      ((ihom K).map (diagonalFunctor M spaces.{u}) ≫ (curryingPresheafIso' C E).hom)
      ((curryingPresheafIso' C E).inv ≫
        (ihom K).map (evalAtVertex (ULift.up (opObjEquiv.symm e₁) : M _⦋0⦌) spaces.{u})) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj1
      (isQuasicategoryLeftAdjoint_of_iso (curryingPresheafIso' C E))
  rw [curryingPresheafIso'_inv_ihom_evalAtVertex] at hadj2
  obtain ⟨Pf, hPfAdj, -, hPfYon⟩ := exists_presheafRestriction_leftAdjoint (productSliceLeft C e₁)
  have hHom : AreHomotopic
      ((ihom K).map (diagonalFunctor M spaces.{u}) ≫ (curryingPresheafIso' C E).hom) Pf :=
    hadj2.areHomotopic_leftAdjoint_of_universe hPfAdj
  exact (hHom.comp_left (printedYonedaEmbedding C)).trans hPfYon

/-- Yoneda compatibility for `diagonalFunctor K (P(E))` on `P(E) ⟶ P(C ⊗ E)`. -/
private theorem areHomotopic_yoneda_diagonal {C E : SSet.{u}}
    [C.Quasicategory] [E.Quasicategory] (c₁ : C _⦋0⦌) (hc₁ : IsFinal C c₁) :
    let L := SSet.uliftFunctor.{u + 1, u}
    AreHomotopic
      (printedYonedaEmbedding E ≫
        diagonalFunctor (L.obj C.op) (printedPresheaves E) ≫
        (curryingPresheafIso' C E).hom)
      (L.map (productSliceRight c₁ E) ≫ printedYonedaEmbedding (C ⊗ E)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let M := L.obj E.op
  let : (C ⊗ E).Quasicategory := quasicategory_of_innerFibration (snd C E)
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (C ⊗ E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (printedPresheaves E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{u} M := fun _ ↦ small_of_injective ULift.down_injective
  have hPE : IsInfinityTopos.{u, u + 1} (printedPresheaves E) :=
    isInfinityTopos_functorSimplicialSet_of_small isInfinityTopos_spaces
  have hk₀ := isInitial_ulift_op_of_isFinal hc₁
  have hadj1 : IsQuasicategoryLeftAdjoint
      (diagonalFunctor K (printedPresheaves E))
      (evalAtVertex (ULift.up (opObjEquiv.symm c₁) : K _⦋0⦌) (printedPresheaves E)) :=
    isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex hPE hk₀
  have hadj2 : IsQuasicategoryLeftAdjoint
      (diagonalFunctor K (printedPresheaves E) ≫ (curryingPresheafIso' C E).hom)
      ((curryingPresheafIso' C E).inv ≫
        evalAtVertex (ULift.up (opObjEquiv.symm c₁) : K _⦋0⦌) (printedPresheaves E)) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj1
      (isQuasicategoryLeftAdjoint_of_iso (curryingPresheafIso' C E))
  rw [curryingPresheafIso'_inv_evalAtVertex] at hadj2
  obtain ⟨Pf, hPfAdj, -, hPfYon⟩ := exists_presheafRestriction_leftAdjoint (productSliceRight c₁ E)
  have hHom : AreHomotopic
      (diagonalFunctor K (printedPresheaves E) ≫ (curryingPresheafIso' C E).hom) Pf :=
    hadj2.areHomotopic_leftAdjoint_of_universe hPfAdj
  exact (hHom.comp_left (printedYonedaEmbedding E)).trans hPfYon

/-! ### Part 2: Algebraic precomposition maps and the presheaf case -/

/-- Precomposition of algebraic morphisms along an algebraic morphism `f : A ⟶ B`. -/
def algebraicPrecomp {A B Z : SSet.{u}} (f : A ⟶ B) (hf : IsAlgebraicMorphismMap f) :
    (algebraicMorphisms B Z : SSet.{u}) ⟶ (algebraicMorphisms A Z : SSet.{u}) :=
  Subcomplex.lift ((algebraicMorphisms B Z).ι ≫ (pre f).app Z)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx : IsAlgebraicMorphismMap (algebraicVertexFunctor x) :=
        (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hv : ((pre f).app Z).app (op ⦋0⦌) x.val =
          functionSpaceVertexEquiv A Z (f ≫ algebraicVertexFunctor x) := by
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv B Z) x.val,
          ← functionSpaceVertexEquiv_pre]
        rfl
      change IsAlgebraicMorphismMap
        (functorSimplicialSetVertexEquiv A Z (((pre f).app Z).app (op ⦋0⦌) x.val))
      rw [hv, functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
        Equiv.symm_apply_apply]
      exact hf.comp hx)

@[reassoc (attr := simp)]
theorem algebraicPrecomp_ι {A B Z : SSet.{u}} (f : A ⟶ B) (hf : IsAlgebraicMorphismMap f) :
    algebraicPrecomp (Z := Z) f hf ≫ (algebraicMorphisms A Z).ι =
      (algebraicMorphisms B Z).ι ≫ (pre f).app Z :=
  Subcomplex.lift_ι _ _

private theorem algebraicPrecomp_vertex {A B Z : SSet.{u}} (f : A ⟶ B)
    (hf : IsAlgebraicMorphismMap f) (x : (algebraicMorphisms B Z : SSet.{u}) _⦋0⦌) :
    algebraicVertexFunctor ((algebraicPrecomp (Z := Z) f hf).app (op ⦋0⦌) x) =
      f ≫ algebraicVertexFunctor x := by
  apply (functionSpaceVertexEquiv A Z).injective
  have h := ConcreteCategory.congr_hom (congr_app (algebraicPrecomp_ι (Z := Z) f hf) (op ⦋0⦌)) x
  change ((algebraicPrecomp (Z := Z) f hf).app (op ⦋0⦌) x).val =
    ((pre f).app Z).app (op ⦋0⦌) x.val at h
  rw [algebraicVertexFunctor, functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
    Equiv.apply_symm_apply, h, ← Equiv.apply_symm_apply (functionSpaceVertexEquiv B Z) x.val,
    ← functionSpaceVertexEquiv_pre]
  rfl

private theorem areHomotopic_algebraicPrecomp {A B Z : SSet.{u}}
    [B.Quasicategory] [Z.Quasicategory]
    {f g : A ⟶ B} (hf : IsAlgebraicMorphismMap f) (hg : IsAlgebraicMorphismMap g)
    (h : AreHomotopic f g) :
    AreHomotopic (algebraicPrecomp (Z := Z) f hf) (algebraicPrecomp (Z := Z) g hg) := by
  let : (functorSimplicialSet A Z).Quasicategory := functorSimplicialSet_quasicategory A Z
  let : (algebraicMorphisms A Z : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory A Z
  apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
  rw [algebraicPrecomp_ι, algebraicPrecomp_ι]
  exact (areHomotopic_pre_app (Z := Z) h).comp_left (algebraicMorphisms B Z).ι

/-- For `C : SSet.{u}` with final object `c₁`, `K = U(Cᵒᵖ)`, and `γW : W ⟶ 𝒮`, the algebraic
comparison map `Fun^*(Fun(K, W), Z) ⟶ Fun^*(P(C), Z) ⊗ Fun^*(W, Z)` given by precomposition
with `(ihom K).map γW.inverseImage` and `diagonalFunctor K W`. -/
def functorToposAlgebraicComparison {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {W : SSet.{u + 1}} (γW : GeometricMorphism.{u, u + 1} W spaces.{u})
    (Z : SSet.{u + 1}) :
    (algebraicMorphisms ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj W) Z :
        SSet.{u + 1}) ⟶
      (algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}) ⊗
        (algebraicMorphisms W Z : SSet.{u + 1}) :=
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : W.Quasicategory := γW.sourceTopos.quasicategory
  have hk₀ := isInitial_ulift_op_of_isFinal hc₁
  have h1 : IsAlgebraicMorphismMap ((ihom K).map γW.inverseImage) :=
    ⟨⟨(ihom K).map γW.pushforward, isQuasicategoryLeftAdjoint_ihom_map γW.adjunction K⟩,
      isLeftExact_ihom_map isInfinityTopos_spaces.admitsFiniteColimits_op γW.leftExact⟩
  have h2 : IsAlgebraicMorphismMap (diagonalFunctor K W) :=
    IsAlgebraicMorphismMap.of_geometricMorphism
      (evalAtInitialGeometricMorphism γW.sourceTopos hk₀)
  lift (algebraicPrecomp (Z := Z) ((ihom K).map γW.inverseImage) h1)
    (algebraicPrecomp (Z := Z) (diagonalFunctor K W) h2)

@[reassoc (attr := simp)]
theorem functorToposAlgebraicComparison_fst {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {W : SSet.{u + 1}} (γW : GeometricMorphism.{u, u + 1} W spaces.{u})
    (Z : SSet.{u + 1})
    (h1 : IsAlgebraicMorphismMap ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map γW.inverseImage)) :
    functorToposAlgebraicComparison hc₁ γW Z ≫ fst _ _ =
      algebraicPrecomp (Z := Z)
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map γW.inverseImage) h1 :=
  lift_fst _ _

@[reassoc (attr := simp)]
theorem functorToposAlgebraicComparison_snd {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {W : SSet.{u + 1}} (γW : GeometricMorphism.{u, u + 1} W spaces.{u})
    (Z : SSet.{u + 1})
    (h2 : IsAlgebraicMorphismMap (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) W)) :
    functorToposAlgebraicComparison hc₁ γW Z ≫ snd _ _ =
      algebraicPrecomp (Z := Z)
        (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) W) h2 :=
  lift_snd _ _

/-- Strict equality `leftExactFunctionSpace = leftExactFunctors`. -/
private theorem leftExactFunctionSpace_eq_leftExactFunctors (C D : SSet.{u}) :
    leftExactFunctionSpace C D = leftExactFunctors C D := by
  ext n x
  change (∀ i : ⦋0⦌ ⟶ n.unop,
      IsLeftExact ((functionSpaceVertexEquiv C D).symm (((ihom C).obj D).map i.op x))) ↔
    (∀ i : ⦋0⦌ ⟶ n.unop,
      IsLeftExact (functorSimplicialSetVertexEquiv C D (((ihom C).obj D).map i.op x)))
  refine forall_congr' fun i ↦ ?_
  rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm]

/-- Algebraic Yoneda restriction for `printedPresheaves D` into `leftExactFunctors (U D) Z`. -/
private def printedAlgebraicYonedaRestriction {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (Z : SSet.{u + 1}) :
    (algebraicMorphisms (printedPresheaves D) Z : SSet.{u + 1}) ⟶
      (leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj D) Z : SSet.{u + 1}) :=
  Subcomplex.lift ((algebraicMorphisms (printedPresheaves D) Z).ι ≫
      (pre (printedYonedaEmbedding D)).app Z)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      have hx : IsAlgebraicMorphismMap (algebraicVertexFunctor x) :=
        (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hv : ((pre (printedYonedaEmbedding D)).app Z).app (op ⦋0⦌) x.val =
          functionSpaceVertexEquiv _ Z (printedYonedaEmbedding D ≫ algebraicVertexFunctor x) := by
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ Z) x.val,
          ← functionSpaceVertexEquiv_pre]
        rfl
      change IsLeftExact (functorSimplicialSetVertexEquiv _ Z
        (((pre (printedYonedaEmbedding D)).app Z).app (op ⦋0⦌) x.val))
      rw [hv, functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
        Equiv.symm_apply_apply]
      exact (isLeftExact_printedYonedaEmbedding hD).comp hx.2)

@[reassoc (attr := simp)]
private theorem printedAlgebraicYonedaRestriction_ι {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) (Z : SSet.{u + 1}) :
    printedAlgebraicYonedaRestriction hD Z ≫
        (leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj D) Z).ι =
      (algebraicMorphisms (printedPresheaves D) Z).ι ≫
        (pre (printedYonedaEmbedding D)).app Z :=
  Subcomplex.lift_ι _ _

/-- `printedAlgebraicYonedaRestriction` is a categorical equivalence whenever `D` admits finite
limits and `Z` is an ∞-topos (transport of `categoricalEquivalences_algebraicYonedaRestriction`
across `uliftFunctorSelfIso`). -/
private theorem categoricalEquivalences_printedAlgebraicYonedaRestriction {D : SSet.{u}}
    [D.Quasicategory] (hD : AdmitsFiniteColimits D.op) {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    SSet.categoricalEquivalences (printedAlgebraicYonedaRestriction hD Z) := by
  let : Z.Quasicategory := hZ.quasicategory
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} D).Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let : (PresheafAmbient.ambientLift.{u, u + 1}.obj
      ((SSet.uliftFunctor.{u + 1, u}).obj D)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let eP : PresheafAmbient.presheaves.{u, u + 1} D ≅ printedPresheaves D :=
    uliftFunctorSelfIso.{u + 1} (printedPresheaves D)
  let eD : PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj D :=
    uliftFunctorSelfIso.{u + 1} ((SSet.uliftFunctor.{u + 1, u}).obj D)
  have heP_alg : IsAlgebraicMorphismMap eP.hom :=
    ⟨⟨eP.inv, isQuasicategoryLeftAdjoint_of_iso eP⟩,
      isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eP.hom)⟩
  have heP_inv_alg : IsAlgebraicMorphismMap eP.inv :=
    ⟨⟨eP.hom, isQuasicategoryLeftAdjoint_of_iso eP.symm⟩,
      isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eP.inv)⟩
  let isoAlg : (algebraicMorphisms (printedPresheaves D) Z : SSet.{u + 1}) ≅
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, u + 1} D) Z : SSet.{u + 1}) :=
    { hom := algebraicPrecomp eP.hom heP_alg
      inv := algebraicPrecomp eP.inv heP_inv_alg
      hom_inv_id := by
        apply (cancel_mono (algebraicMorphisms _ Z).ι).1
        rw [Category.assoc, algebraicPrecomp_ι, algebraicPrecomp_ι_assoc, ← NatTrans.comp_app,
          ← MonoidalClosed.pre_map, eP.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      inv_hom_id := by
        apply (cancel_mono (algebraicMorphisms _ Z).ι).1
        rw [Category.assoc, algebraicPrecomp_ι, algebraicPrecomp_ι_assoc, ← NatTrans.comp_app,
          ← MonoidalClosed.pre_map, eP.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  have heD_lex : IsLeftExact eD.inv :=
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eD.inv)
  have heD_hom_lex : IsLeftExact eD.hom :=
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eD.hom)
  let eqSub : (leftExactFunctionSpace
      (PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)) Z :
        SSet.{u + 1}) ≅
      (leftExactFunctors
        (PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)) Z :
        SSet.{u + 1}) :=
    eqToIso (congrArg Subcomplex.toSSet (leftExactFunctionSpace_eq_leftExactFunctors _ Z))
  let isoLex : (leftExactFunctionSpace
      (PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D)) Z :
        SSet.{u + 1}) ≅
      (leftExactFunctors ((SSet.uliftFunctor.{u + 1, u}).obj D) Z : SSet.{u + 1}) :=
    eqSub ≪≫
      { hom := leftExactFunctorsPrecomp Z eD.inv heD_lex
        inv := leftExactFunctorsPrecomp Z eD.hom heD_hom_lex
        hom_inv_id := by
          apply (cancel_mono (leftExactFunctors _ Z).ι).1
          rw [Category.assoc, leftExactFunctorsPrecomp_ι, ← Category.assoc,
            leftExactFunctorsPrecomp_ι, Category.assoc, ← NatTrans.comp_app,
            ← MonoidalClosed.pre_map, eD.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        inv_hom_id := by
          apply (cancel_mono (leftExactFunctors _ Z).ι).1
          rw [Category.assoc, leftExactFunctorsPrecomp_ι, ← Category.assoc,
            leftExactFunctorsPrecomp_ι, Category.assoc, ← NatTrans.comp_app,
            ← MonoidalClosed.pre_map, eD.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app]
          exact (Category.comp_id _).trans (Category.id_comp _).symm }
  have hcomm : printedAlgebraicYonedaRestriction hD Z =
      isoAlg.hom ≫ algebraicYonedaRestriction.{u, u + 1} hD Z ≫ isoLex.hom := by
    apply (cancel_mono (leftExactFunctors _ Z).ι).1
    rw [printedAlgebraicYonedaRestriction_ι]
    have h1 : isoLex.hom ≫ (leftExactFunctors _ Z).ι =
        (leftExactFunctionSpace _ Z).ι ≫ (pre eD.inv).app Z := by
      change (eqSub.hom ≫ leftExactFunctorsPrecomp Z eD.inv heD_lex) ≫ (leftExactFunctors _ Z).ι = _
      rw [Category.assoc, leftExactFunctorsPrecomp_ι]
      have hι : eqSub.hom ≫ (leftExactFunctors _ Z).ι = (leftExactFunctionSpace _ Z).ι := by
        have haux : ∀ {S₁ S₂ : (functorSimplicialSet
            (PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj D))
            Z).Subcomplex} (h : S₁ = S₂),
            (eqToIso (congrArg Subcomplex.toSSet h)).hom ≫ S₂.ι = S₁.ι := by
          rintro S _ rfl; simp
        exact haux (leftExactFunctionSpace_eq_leftExactFunctors _ Z)
      rw [← Category.assoc, hι]
    rw [Category.assoc, Category.assoc, h1, ← Category.assoc (algebraicYonedaRestriction _ Z),
      algebraicYonedaRestriction_ι, Category.assoc, ← Category.assoc isoAlg.hom, algebraicPrecomp_ι,
      Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have hY : eD.inv ≫ PresheafAmbient.yoneda.{u, u + 1} D ≫ eP.hom =
        printedYonedaEmbedding D := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    change (algebraicMorphisms (printedPresheaves D) Z).ι ≫
        (pre (printedYonedaEmbedding D)).app Z =
      (algebraicMorphisms (printedPresheaves D) Z).ι ≫
        (pre (eD.inv ≫ PresheafAmbient.yoneda.{u, u + 1} D ≫ eP.hom)).app Z
    rw [hY]
  let : IsIso isoAlg.hom := Iso.isIso_hom isoAlg
  let : IsIso isoLex.hom := Iso.isIso_hom isoLex
  rw [hcomm]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso isoAlg.hom)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_algebraicYonedaRestriction.{u, u + 1} hD hZ)
      (categoricalEquivalences.of_isIso isoLex.hom))

/-- **Presheaf case of `categoricalEquivalences_functorToposAlgebraicComparison`.** -/
private theorem categoricalEquivalences_functorToposAlgebraicComparison_presheaves
    {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hE : AdmitsFiniteColimits E.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁) {e₁ : E _⦋0⦌} (he₁ : IsFinal E e₁)
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (γPE : GeometricMorphism.{u, u + 1} (printedPresheaves E) spaces.{u}) :
    SSet.categoricalEquivalences (functorToposAlgebraicComparison hc₁ γPE Z) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let M := L.obj E.op
  let C' := L.obj C
  let E' := L.obj E
  let : Z.Quasicategory := hZ.quasicategory
  let : (C ⊗ E).Quasicategory := quasicategory_of_innerFibration (snd C E)
  let : C'.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : E'.Quasicategory := (quasicategory_ulift_iff E).2 inferInstance
  let : (C' ⊗ E').Quasicategory := quasicategory_of_innerFibration (snd C' E')
  let : (L.obj (C ⊗ E)).Quasicategory := (quasicategory_ulift_iff (C ⊗ E)).2 inferInstance
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (C ⊗ E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (printedPresheaves E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : M.Quasicategory := (quasicategory_ulift_iff E.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{u} M := fun _ ↦ small_of_injective ULift.down_injective
  have hC' : AdmitsFiniteColimits C'.op := admitsFiniteColimits_op_ulift hC
  have hE' : AdmitsFiniteColimits E'.op := admitsFiniteColimits_op_ulift hE
  have hCE : AdmitsFiniteColimits (C ⊗ E).op := admitsFiniteColimits_op_prod hC hE
  have hc₁' : IsFinal C' (ULift.up c₁) := (isFinal_ulift_iff (X := C) (x := c₁)).2 hc₁
  have he₁' : IsFinal E' (ULift.up e₁) := (isFinal_ulift_iff (X := E) (x := e₁)).2 he₁
  have hm₀ := isInitial_ulift_op_of_isFinal he₁
  let γ0 : GeometricMorphism.{u, u + 1} (printedPresheaves E) spaces.{u} :=
    evalAtInitialGeometricMorphism isInfinityTopos_spaces hm₀
  have hγ_push : AreHomotopic γPE.pushforward γ0.pushforward :=
    CellLikeToposFibres.areHomotopic_pushforward_spaces γPE γ0
  have hγ_inv : AreHomotopic γPE.inverseImage (diagonalFunctor M spaces.{u}) :=
    γPE.adjunction.areHomotopic_leftAdjoint_of_universe
      (γ0.adjunction.of_areHomotopic_right hγ_push.symm)
  let eCurr := curryingPresheafIso' C E
  have heCurr_alg : IsAlgebraicMorphismMap eCurr.inv :=
    ⟨⟨eCurr.hom, isQuasicategoryLeftAdjoint_of_iso eCurr.symm⟩,
      isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eCurr.inv)⟩
  have heCurr_hom_alg : IsAlgebraicMorphismMap eCurr.hom :=
    ⟨⟨eCurr.inv, isQuasicategoryLeftAdjoint_of_iso eCurr⟩,
      isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eCurr.hom)⟩
  let isoCurrAlg :
      (algebraicMorphisms ((ihom K).obj (printedPresheaves E)) Z : SSet.{u + 1}) ≅
      (algebraicMorphisms (printedPresheaves (C ⊗ E)) Z : SSet.{u + 1}) :=
    { hom := algebraicPrecomp eCurr.inv heCurr_alg
      inv := algebraicPrecomp eCurr.hom heCurr_hom_alg
      hom_inv_id := by
        apply (cancel_mono (algebraicMorphisms _ Z).ι).1
        rw [Category.assoc, algebraicPrecomp_ι, algebraicPrecomp_ι_assoc, ← NatTrans.comp_app,
          ← MonoidalClosed.pre_map, eCurr.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      inv_hom_id := by
        apply (cancel_mono (algebraicMorphisms _ Z).ι).1
        rw [Category.assoc, algebraicPrecomp_ι, algebraicPrecomp_ι_assoc, ← NatTrans.comp_app,
          ← MonoidalClosed.pre_map, eCurr.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app]
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  let eCE := uliftProdIso C E
  have heCE_lex : IsLeftExact eCE.inv :=
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eCE.inv)
  have heCE_hom_lex : IsLeftExact eCE.hom :=
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eCE.hom)
  let isoLexCE : (leftExactFunctors (L.obj (C ⊗ E)) Z : SSet.{u + 1}) ≅
      (leftExactFunctors (C' ⊗ E') Z : SSet.{u + 1}) :=
    { hom := leftExactFunctorsPrecomp Z eCE.inv heCE_lex
      inv := leftExactFunctorsPrecomp Z eCE.hom heCE_hom_lex
      hom_inv_id := by
        apply (cancel_mono (leftExactFunctors _ Z).ι).1
        rw [Category.assoc, leftExactFunctorsPrecomp_ι, ← Category.assoc,
          leftExactFunctorsPrecomp_ι, Category.assoc, ← NatTrans.comp_app,
          ← MonoidalClosed.pre_map, eCE.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      inv_hom_id := by
        apply (cancel_mono (leftExactFunctors _ Z).ι).1
        rw [Category.assoc, leftExactFunctorsPrecomp_ι, ← Category.assoc,
          leftExactFunctorsPrecomp_ι, Category.assoc, ← NatTrans.comp_app,
          ← MonoidalClosed.pre_map, eCE.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app]
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  let : IsIso isoCurrAlg.hom := Iso.isIso_hom isoCurrAlg
  let : IsIso isoLexCE.hom := Iso.isIso_hom isoLexCE
  let : (algebraicMorphisms ((ihom K).obj (printedPresheaves E)) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms (printedPresheaves (C ⊗ E)) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms (printedPresheaves E) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (leftExactFunctors (L.obj (C ⊗ E)) Z : SSet.{u + 1}).Quasicategory :=
    quasicategory_leftExactFunctors _ _
  let : (leftExactFunctors (C' ⊗ E') Z : SSet.{u + 1}).Quasicategory :=
    quasicategory_leftExactFunctors _ _
  let vL := isoCurrAlg.hom ≫ printedAlgebraicYonedaRestriction hCE Z ≫ isoLexCE.hom
  let vR := printedAlgebraicYonedaRestriction hC Z ⊗ₘ printedAlgebraicYonedaRestriction hE Z
  let bBot := productLeftExactRestriction hC' hE' hc₁' he₁' Z
  have hvL : SSet.categoricalEquivalences vL :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso isoCurrAlg.hom)
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_printedAlgebraicYonedaRestriction hCE hZ)
        (categoricalEquivalences.of_isIso isoLexCE.hom))
  have hvR : SSet.categoricalEquivalences vR :=
    (categoricalEquivalences_printedAlgebraicYonedaRestriction hC hZ).tensorHom
      (categoricalEquivalences_printedAlgebraicYonedaRestriction hE hZ)
  have hbBot : SSet.categoricalEquivalences bBot :=
    categoricalEquivalences_productLeftExactRestriction hC' hE' hc₁' he₁' hZ.admitsFiniteColimits_op
  let : (leftExactFunctors C' Z : SSet.{u + 1}).Quasicategory := quasicategory_leftExactFunctors _ _
  let : (leftExactFunctors E' Z : SSet.{u + 1}).Quasicategory := quasicategory_leftExactFunctors _ _
  let : ((leftExactFunctors C' Z : SSet.{u + 1}) ⊗
      (leftExactFunctors E' Z : SSet.{u + 1})).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  let : (functorSimplicialSet C' Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet E' Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFst : AreHomotopic
      ((functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) ≫ fst _ _)
      ((vL ≫ bBot) ≫ fst _ _) := by
    apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    have hLhs : ((functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) ≫ fst _ _) ≫
        (leftExactFunctors C' Z).ι =
        (algebraicMorphisms _ Z).ι ≫
          (pre (printedYonedaEmbedding C ≫ (ihom K).map γPE.inverseImage)).app Z := by
      dsimp only [functorToposAlgebraicComparison, vR]
      rw [Category.assoc, Category.assoc, ← Category.assoc (_ ⊗ₘ _), tensorHom_fst, Category.assoc,
        lift_fst_assoc, printedAlgebraicYonedaRestriction_ι, algebraicPrecomp_ι_assoc,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have hRhs : ((vL ≫ bBot) ≫ fst _ _) ≫ (leftExactFunctors C' Z).ι =
        (algebraicMorphisms _ Z).ι ≫
          (pre (productSliceLeft C' (ULift.up e₁) ≫ eCE.inv ≫
            printedYonedaEmbedding (C ⊗ E) ≫ eCurr.inv)).app Z := by
      dsimp only [vL, bBot, productLeftExactRestriction, isoLexCE, isoCurrAlg]
      rw [Category.assoc, Category.assoc, lift_fst_assoc, leftExactFunctorsPrecomp_ι,
        Category.assoc, Category.assoc,
        ← Category.assoc (leftExactFunctorsPrecomp Z eCE.inv heCE_lex),
        leftExactFunctorsPrecomp_ι, Category.assoc,
        ← Category.assoc (printedAlgebraicYonedaRestriction hCE Z),
        printedAlgebraicYonedaRestriction_ι, Category.assoc,
        ← Category.assoc (algebraicPrecomp eCurr.inv heCurr_alg),
        algebraicPrecomp_ι, Category.assoc,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simp only [Category.assoc]
    rw [hLhs, hRhs]
    refine (areHomotopic_pre_app (Z := Z) ?_).comp_left _
    have h1 : AreHomotopic
        (printedYonedaEmbedding C ≫ (ihom K).map γPE.inverseImage)
        (printedYonedaEmbedding C ≫ (ihom K).map (diagonalFunctor M spaces.{u})) :=
      (areHomotopic_ihom_map K hγ_inv).comp_left _
    have h2 : AreHomotopic
        (printedYonedaEmbedding C ≫ (ihom K).map (diagonalFunctor M spaces.{u}))
        (L.map (productSliceLeft C e₁) ≫ printedYonedaEmbedding (C ⊗ E) ≫ eCurr.inv) := by
      have h := (areHomotopic_yoneda_ihom_diagonal e₁ he₁).comp_right eCurr.inv
      simpa only [Category.assoc, eCurr, Iso.hom_inv_id, Category.comp_id] using h
    have h3 : productSliceLeft C' (ULift.up e₁) ≫ eCE.inv = L.map (productSliceLeft C e₁) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc (productSliceLeft _ _), h3]
    exact h1.trans h2
  have hSnd : AreHomotopic
      ((functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) ≫ snd _ _)
      ((vL ≫ bBot) ≫ snd _ _) := by
    apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    have hLhs : ((functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) ≫ snd _ _) ≫
        (leftExactFunctors E' Z).ι =
        (algebraicMorphisms _ Z).ι ≫
          (pre (printedYonedaEmbedding E ≫ diagonalFunctor K (printedPresheaves E))).app Z := by
      dsimp only [functorToposAlgebraicComparison, vR]
      rw [Category.assoc, Category.assoc, ← Category.assoc (_ ⊗ₘ _), tensorHom_snd, Category.assoc,
        lift_snd_assoc, printedAlgebraicYonedaRestriction_ι, algebraicPrecomp_ι_assoc,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have hRhs : ((vL ≫ bBot) ≫ snd _ _) ≫ (leftExactFunctors E' Z).ι =
        (algebraicMorphisms _ Z).ι ≫
          (pre (productSliceRight (ULift.up c₁) E' ≫ eCE.inv ≫
            printedYonedaEmbedding (C ⊗ E) ≫ eCurr.inv)).app Z := by
      dsimp only [vL, bBot, productLeftExactRestriction, isoLexCE, isoCurrAlg]
      rw [Category.assoc, Category.assoc, lift_snd_assoc, leftExactFunctorsPrecomp_ι,
        Category.assoc, Category.assoc,
        ← Category.assoc (leftExactFunctorsPrecomp Z eCE.inv heCE_lex),
        leftExactFunctorsPrecomp_ι, Category.assoc,
        ← Category.assoc (printedAlgebraicYonedaRestriction hCE Z),
        printedAlgebraicYonedaRestriction_ι, Category.assoc,
        ← Category.assoc (algebraicPrecomp eCurr.inv heCurr_alg),
        algebraicPrecomp_ι, Category.assoc,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simp only [Category.assoc]
    rw [hLhs, hRhs]
    refine (areHomotopic_pre_app (Z := Z) ?_).comp_left _
    have h2 : AreHomotopic
        (printedYonedaEmbedding E ≫ diagonalFunctor K (printedPresheaves E))
        (L.map (productSliceRight c₁ E) ≫ printedYonedaEmbedding (C ⊗ E) ≫ eCurr.inv) := by
      have h := (areHomotopic_yoneda_diagonal c₁ hc₁).comp_right eCurr.inv
      simpa only [Category.assoc, eCurr, Iso.hom_inv_id, Category.comp_id] using h
    have h3 : productSliceRight (ULift.up c₁) E' ≫ eCE.inv = L.map (productSliceRight c₁ E) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc (productSliceRight _ _), h3]
    exact h2
  have hSq : AreHomotopic (functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) (vL ≫ bBot) := by
    have hPair := AreHomotopic.lift hFst hSnd
    have hL : lift ((functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) ≫ fst _ _)
        ((functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) ≫ snd _ _) =
        functorToposAlgebraicComparison hc₁ γPE Z ≫ vR := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hR : lift ((vL ≫ bBot) ≫ fst _ _) ((vL ≫ bBot) ≫ snd _ _) = vL ≫ bBot := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rwa [hL, hR] at hPair
  have hComp : SSet.categoricalEquivalences (functorToposAlgebraicComparison hc₁ γPE Z ≫ vR) :=
    (categoricalEquivalences_iff_of_areHomotopic hSq).2
      (categoricalEquivalences.comp_mem _ _ hvL hbBot)
  exact categoricalEquivalences.of_postcomp _ _ hvR hComp

/-! ### Part 3: Binary product with a fixed object admits a right adjoint in an ∞-topos -/

/-- In an ∞-topos `Z`, the binary product functor `y ↦ y × x` coming from any binary product
family `b` preserves small colimits (by universality of colimits in `Z`), hence admits a right
adjoint `E : Z ⟶ Z`. -/
private theorem exists_rightAdjoint_productWith {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    {b : Z ⊗ Z ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z}
    (hb : IsBinaryProductFamily b) (x : Z _⦋0⦌) :
    ∃ E : Z ⟶ Z,
      IsQuasicategoryLeftAdjoint (lift (𝟙 Z) (SSet.const x) ≫ productApex b) E := by
  let : Z.Quasicategory := hZ.quasicategory
  have hp : IsCartesianFibration (arrowEndpoint Z 1) := hZ.connectivityAmbient.isCartesianFibration
  obtain ⟨t, ht⟩ := hZ.connectivityAmbient.exists_isFinal
  obtain ⟨e, he₀, he₁⟩ := ht.exists_hom x
  let f : (Δ[1] : SSet.{u + 1}) ⟶ Z := SSet.yonedaEquiv.symm e
  have hf₀ : edgeVertex f 0 = x := by
    rw [← edge_δ_one, Equiv.apply_symm_apply, he₀]
  have hf₁ : edgeVertex f 1 = t := by
    rw [← edge_δ_zero, Equiv.apply_symm_apply, he₁]
  have hft : IsFinal Z (edgeVertex f 1) := hf₁ ▸ ht
  have hf₀_pt : edgeEndpointPoint f 0 = SSet.const x := by
    change SSet.const (edgeVertex f 0) = SSet.const x
    rw [hf₀]
  let M := arrowPullbackCorrespondence f
  have hM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint Z 1) f) hp
  let : InnerFibration (arrowEndpoint Z 1) := hp.innerFibration
  let : (fixedTargetArrowFiber (edgeEndpointPoint f 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint Z 1) (edgeEndpointPoint f 0))
  let : (fixedTargetArrowFiber (edgeEndpointPoint f 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint Z 1) (edgeEndpointPoint f 1))
  let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : IsIso M.source := inferInstanceAs
    (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint Z 1) f 0).inv)
  obtain ⟨g, G, hG⟩ := M.exists_isAssociatedRight hM
  let V := fixedTargetArrowFiber (edgeEndpointPoint f 1)
  let H : V ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z :=
    G.hom ≫ pullback.fst (arrowEndpoint Z 1) f
  let S : V ⟶ (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj Z :=
    curry (lift (fst _ _ ≫ snd _ _) (lift (snd _ _) (fst _ _ ≫ fst _ _)) ≫ uncurry H)
  have hS_vert (v : V _⦋0⦌) :
      functorSimplicialSetVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) Z (S.app (op ⦋0⦌) v) =
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
          uncurry (IntervalCorrespondence.intervalEdge v ≫ H) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨t₁, t₂⟩
    rfl
  have hS_lim (v : V _⦋0⦌) :
      IsLimitDiagram (productSpanOfSquare
        (functorSimplicialSetVertexEquiv ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) Z (S.app (op ⦋0⦌) v))) := by
    rw [hS_vert v]
    have hcart : IsCartesianEdge (arrowEndpoint Z 1)
        (IntervalCorrespondence.intervalEdge v ≫ H) := by
      have h1 := (hp.isCartesianEdge_iff_of_isPullback
        (IsPullback.of_hasPullback (arrowEndpoint Z 1) f)
        (IntervalCorrespondence.intervalEdge v ≫ G.hom)).1 (hG v)
      simpa only [H, Category.assoc] using h1
    have hpb0 : IsPullbackSquare (uncurry (IntervalCorrespondence.intervalEdge v ≫ H)) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hcart
    have hpb : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
        uncurry (IntervalCorrespondence.intervalEdge v ≫ H)) :=
      (isPullbackSquare_swap _).2 hpb0
    have hfin11 : IsFinal Z (((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
        uncurry (IntervalCorrespondence.intervalEdge v ≫ H)).app (op ⦋0⦌)
          (squareShapeVertex 1 1)) := by
      have hproj : (IntervalCorrespondence.intervalEdge v ≫ H) ≫ arrowEndpoint Z 1 = f := by
        dsimp only [H]
        rw [Category.assoc, Category.assoc, pullback.condition]
        change IntervalCorrespondence.intervalEdge v ≫ (G.hom ≫ M.projection) ≫ f = f
        rw [G.over, ← Category.assoc]
        have h2 : IntervalCorrespondence.intervalEdge v ≫ snd V (Δ[1] : SSet.{u + 1}) = 𝟙 _ := by
          simp [IntervalCorrespondence.intervalEdge]
        rw [h2, Category.id_comp]
      have hev : ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
          uncurry (IntervalCorrespondence.intervalEdge v ≫ H)).app (op ⦋0⦌)
            (squareShapeVertex 1 1) = edgeVertex f 1 := by
        rw [← hproj]
        rfl
      rw [hev]
      exact hft
    exact (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hfin11).1 hpb
  have hProdSq := areHomotopic_productApex_of_squareFamily hb S hS_lim
  have hSrcFst : M.sourceInclusion ≫ pullback.fst (arrowEndpoint Z 1) f =
      pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 0) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint Z 1) f 0).inv ≫
      pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z 1) f = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hTgtFst : M.targetInclusion ≫ pullback.fst (arrowEndpoint Z 1) f =
      pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint Z 1) f 1).inv ≫
      pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z 1) f = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hEvalS (i j : Fin 2) :
      S ≫ evalAtVertex (squareShapeVertex i j) Z =
        IntervalCorrespondence.intervalFace V i ≫ H ≫ arrowEndpoint Z j := by
    rw [comp_evalAtVertex]
    change lift (SSet.const (squareShapeVertex i j)) (𝟙 V) ≫ uncurry S =
      IntervalCorrespondence.intervalFace V i ≫ (H ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) Z)
    rw [comp_evalAtVertex]
    dsimp only [S]
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have h10 : S ≫ evalAtVertex (squareShapeVertex 1 0) Z =
      pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫ arrowEndpoint Z 0 := by
    rw [hEvalS 1 0]
    dsimp only [H]
    rw [← Category.assoc, ← Category.assoc, G.atTarget, hTgtFst]
  have h00 : S ≫ evalAtVertex (squareShapeVertex 0 0) Z =
      g ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 0) ≫ arrowEndpoint Z 0 := by
    rw [hEvalS 0 0]
    dsimp only [H]
    rw [← Category.assoc, ← Category.assoc, G.atSource, Category.assoc g, hSrcFst, Category.assoc]
  have h01 : S ≫ evalAtVertex (squareShapeVertex 0 1) Z = SSet.const x := by
    rw [hEvalS 0 1]
    dsimp only [H]
    rw [← Category.assoc, ← Category.assoc, G.atSource, Category.assoc g, hSrcFst, Category.assoc,
      pullback.condition, ← Category.assoc]
    have hpt : ∀ (k : V ⟶ (Δ[0] : SSet.{u + 1})), k ≫ edgeEndpointPoint f 0 = SSet.const x :=
      fun k ↦ by rw [hf₀_pt, SSet.comp_const]
    exact hpt _
  rw [h10, h01, h00] at hProdSq
  let u₀ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 0)
  let u₁ := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
  have hu₀ : SSet.categoricalEquivalences u₀ :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
  have hu₁ : SSet.categoricalEquivalences u₁ :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
  obtain ⟨G_sl, hAdj_sl, -⟩ :=
    exists_rightAdjoint_simplicialOvercategoryProjection hp ⟨t, ht⟩ x
  let p₀ := simplicialOvercategoryProjection (edgeEndpointPoint f 0)
  let p₁ := simplicialOvercategoryProjection (edgeEndpointPoint f 1)
  have hp₁ : SSet.categoricalEquivalences p₁ :=
    categoricalEquivalence_of_rlp_monomorphisms (by
      rw [SSet.rlp_monomorphisms]
      exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hft)
  have hu₀_proj : u₀ ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 0) ≫
      arrowEndpoint Z 0 = p₀ := overcategoryToFixedTargetArrowFiber_source _
  have hu₁_proj : u₁ ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫
      arrowEndpoint Z 0 = p₁ := overcategoryToFixedTargetArrowFiber_source _
  have hπ₁ : SSet.categoricalEquivalences
      (pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫ arrowEndpoint Z 0) :=
    categoricalEquivalences.of_precomp u₁ _ hu₁ (hu₁_proj.symm ▸ hp₁)
  obtain ⟨s₁, hs₁_r, hs₁_l⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).1 hπ₁
  have hs₁_hom : AreHomotopic
      (s₁ ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫ arrowEndpoint Z 0)
      (𝟙 Z) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁_l
  have hP_eq : AreHomotopic
      (lift (𝟙 Z) (SSet.const x) ≫ productApex b)
      (s₁ ≫ g ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 0) ≫ arrowEndpoint Z 0) := by
    have h1 : AreHomotopic
        (lift (𝟙 Z) (SSet.const x) ≫ productApex b)
        (lift (s₁ ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫ arrowEndpoint Z 0)
          (SSet.const x) ≫ productApex b) :=
      (AreHomotopic.lift hs₁_hom.symm (AreHomotopic.refl _)).comp_right _
    have h2 : s₁ ≫ lift (pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫
        arrowEndpoint Z 0) (SSet.const x) ≫ productApex b =
        lift (s₁ ≫ pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 1) ≫ arrowEndpoint Z 0)
          (SSet.const x) ≫ productApex b := by
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const]
    exact h1.trans (h2 ▸ hProdSq.comp_left s₁)
  have hPres : PresheafAmbient.PreservesSmallColimits.{u}
      (lift (𝟙 Z) (SSet.const x) ≫ productApex b) := by
    intro K hK q hq
    have hUniv : HasUniversalColimitsOfShape K Z :=
      InfinityToposIsSemitopos.hasSmallUniversalColimits_of_isInfinityTopos hZ K
    have hs₁_eq : SSet.categoricalEquivalences s₁ :=
      (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨_, hs₁_l, hs₁_r⟩
    have hq1 : IsColimitDiagram (q ≫ s₁) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences hs₁_eq q).2 hq
    have hq2 : IsColimitDiagram ((q ≫ s₁) ≫ g) := hUniv.2 f g ⟨G, hG⟩ _ hq1
    obtain ⟨v₀, hv₀_l, hv₀_r⟩ := (SSet.categoricalEquivalences_iff_exists_inverse u₀).1 hu₀
    have hv₀_eq : SSet.categoricalEquivalences v₀ :=
      (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨_, hv₀_r, hv₀_l⟩
    have hv₀_hom : AreHomotopic (v₀ ≫ u₀) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₀_r
    have hp₀_adj : IsQuasicategoryLeftAdjoint p₀
        (G_sl ≫ eqToHom (congrArg simplicialOvercategory hf₀_pt.symm)) := by
      have hp₀_eq : ∀ {pt : (Δ[0] : SSet.{u + 1}) ⟶ Z} (hpt : pt = SSet.const x),
          simplicialOvercategoryProjection pt =
            eqToHom (congrArg simplicialOvercategory hpt) ≫
              simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Z) := by
        rintro _ rfl; simp
      rw [show p₀ = eqToHom (congrArg simplicialOvercategory hf₀_pt) ≫
          simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Z) from
        hp₀_eq hf₀_pt]
      exact isQuasicategoryLeftAdjoint_comp _ _ _ _
        (isQuasicategoryLeftAdjoint_of_iso (eqToIso (congrArg simplicialOvercategory hf₀_pt)))
        hAdj_sl
    have hq3 : IsColimitDiagram ((((q ≫ s₁) ≫ g) ≫ v₀) ≫ p₀) :=
      hp₀_adj.isColimitDiagram_comp _
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences hv₀_eq _).2 hq2)
    have hπ₀_hom : AreHomotopic (v₀ ≫ p₀)
        (pullback.fst (arrowEndpoint Z 1) (edgeEndpointPoint f 0) ≫ arrowEndpoint Z 0) := by
      rw [← hu₀_proj, ← Category.assoc]
      simpa only [Category.id_comp] using hv₀_hom.comp_right _
    have hChain : AreHomotopic (s₁ ≫ g ≫ v₀ ≫ p₀)
        (lift (𝟙 Z) (SSet.const x) ≫ productApex b) :=
      ((hπ₀_hom.comp_left g).comp_left s₁).trans hP_eq.symm
    have hq4 : IsColimitDiagram (q ≫ (s₁ ≫ g ≫ v₀ ≫ p₀)) := by
      simpa only [Category.assoc] using hq3
    exact (isColimitDiagram_iff_of_areHomotopic (hChain.comp_left q)).1 hq4
  exact hZ.exists_rightAdjoint hZ hPres

/-! ### Part 4: Descent from `P(E)` to an arbitrary ∞-topos `W` -/

/-- If `L ⊣ R` with `R` fully faithful and `H ⊣ G` where every vertex `G(z)` lies in the
essential image of `R`, then `R ≫ H` admits a right adjoint `G'` and `L ≫ R ≫ H ~ H`. -/
private theorem descend_leftAdjoint_of_essImage {P A Z : SSet.{u}}
    [P.Quasicategory] [A.Quasicategory] [Z.Quasicategory]
    {L : P ⟶ A} {R : A ⟶ P} (hLR : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R)
    {H : P ⟶ Z} {G : Z ⟶ P} (hHG : IsQuasicategoryLeftAdjoint H G)
    (hEss : ∀ z : Z _⦋0⦌, (mapHomotopyCategory R).essImage (HomotopyCategory.mk (G.app (op ⦋0⦌) z))) :
    (∃ G' : Z ⟶ A, IsQuasicategoryLeftAdjoint (R ≫ H) G') ∧
      AreHomotopic (L ≫ R ≫ H) H := by
  let essSub : P.Subcomplex := fullSubcategory P (fun x ↦ (mapHomotopyCategory R).essImage x)
  let : (essSub : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let e : A ⟶ (essSub : SSet.{u}) :=
    Subcomplex.lift R (range_le_fullSubcategory_of_vertices _ R fun a ↦
      ⟨HomotopyCategory.mk a, ⟨Iso.refl _⟩⟩)
  have he_ι : e ≫ essSub.ι = R := Subcomplex.lift_ι _ _
  have he_ff : SimplicialMap.IsFullyFaithful e :=
    isFullyFaithful_of_comp_right e essSub.ι (he_ι.symm ▸ hR) (isFullyFaithful_fullSubcategory_ι _)
  have he_es : (mapHomotopyCategory e).EssSurj := ⟨fun x ↦ by
    induction x using HomotopyCategory.rec with
    | mk x =>
      obtain ⟨a, ⟨iso⟩⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.property
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (C := P) _).ordinary
      have hmap : (mapHomotopyCategory essSub.ι).obj ((mapHomotopyCategory e).obj a) =
          (mapHomotopyCategory R).obj a := by
        induction a using HomotopyCategory.rec with
        | mk a =>
          change HomotopyCategory.mk ((e ≫ essSub.ι).app (op ⦋0⦌) a) =
            HomotopyCategory.mk (R.app (op ⦋0⦌) a)
          rw [he_ι]
      exact ⟨a, ⟨ff.preimageIso (eqToIso hmap ≪≫ iso)⟩⟩⟩
  have he_eq : SSet.categoricalEquivalences e :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨he_ff, he_es⟩)
  let G₀ : Z ⟶ (essSub : SSet.{u}) :=
    Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ G fun z ↦ hEss z)
  have hG₀ : G₀ ≫ essSub.ι = G := Subcomplex.lift_ι _ _
  have hRestr : IsQuasicategoryLeftAdjoint (essSub.ι ≫ H) G₀ := by
    have hAdj0 : IsQuasicategoryLeftAdjoint H (G₀ ≫ essSub.ι) := hG₀.symm ▸ hHG
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation H (G₀ ≫ essSub.ι)).1
      hAdj0
    have hrange : Subcomplex.range ((essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h) ≤ essSub := by
      apply range_le_fullSubcategory_of_vertices
      rintro ⟨x, t⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · have hEq : (((essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌)
            (x, stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = x.val :=
          ConcreteCategory.congr_hom (congr_app η.h₀ (op ⦋0⦌)) x.val
        change (mapHomotopyCategory R).essImage (HomotopyCategory.mk
          (((essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌)
            (x, stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
        rw [hEq]
        exact (mem_fullSubcategory_obj_zero _ _).1 x.property
      · have hEq : (((essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌)
            (x, stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
            (essSub.ι ≫ H ≫ G₀ ≫ essSub.ι).app (op ⦋0⦌) x :=
          ConcreteCategory.congr_hom (congr_app η.h₁ (op ⦋0⦌)) x.val
        change (mapHomotopyCategory R).essImage (HomotopyCategory.mk
          (((essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌)
            (x, stdSimplex.obj₀Equiv.symm (1 : Fin 2))))
        rw [hEq]
        exact (mem_fullSubcategory_obj_zero _ _).1
          ((G₀.app (op ⦋0⦌) (H.app (op ⦋0⦌) x.val)).property)
    let T := Subcomplex.lift ((essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h) hrange
    have hT : T ≫ essSub.ι = (essSub.ι ▷ (Δ[1] : SSet.{u})) ≫ η.h := Subcomplex.lift_ι _ _
    have h₀ : SSet.ι₀ ≫ T = 𝟙 _ := by
      apply (cancel_mono essSub.ι).1
      rw [Category.assoc, hT, Category.id_comp, ← Category.assoc]
      have hi : SSet.ι₀ ≫ (essSub.ι ▷ (Δ[1] : SSet.{u})) = essSub.ι ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hi, Category.assoc, η.h₀, Category.comp_id]
    have h₁ : SSet.ι₁ ≫ T = (essSub.ι ≫ H) ≫ G₀ := by
      apply (cancel_mono essSub.ι).1
      rw [Category.assoc, hT, ← Category.assoc]
      have hi : SSet.ι₁ ≫ (essSub.ι ▷ (Δ[1] : SSet.{u})) = essSub.ι ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hi, Category.assoc, η.h₁, Category.assoc, Category.assoc]
    let η' : AdjunctionUnitTransformation (essSub.ι ≫ H) G₀ :=
      { h := T, h₀ := h₀, h₁ := h₁
        rel := ((Subcomplex.isInitialBot (X := (essSub : SSet.{u}))).isInitialObj
          (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    refine ⟨η', (AdjunctionUnitTransformation.isUnit_iff_isIso_geometricHomMap η').2 ?_⟩
    intro x y
    have hcomp : (η'.component x).map essSub.ι = η.component (essSub.ι.app (op ⦋0⦌) x) := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η'.component_yoneda, η.component_yoneda,
        Category.assoc, hT, ← Category.assoc]
      congr 1
    have hIsoTgt : IsIso (η.geometricHomMap (essSub.ι.app (op ⦋0⦌) x) y) :=
      η.isIso_geometricHomMap hη (essSub.ι.app (op ⦋0⦌) x) y
    let : IsIso (homotopyHomMap essSub.ι (x := x) (y := G₀.app (op ⦋0⦌) y) rfl rfl) :=
      (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory essSub.ι).1
        (isFullyFaithful_fullSubcategory_ι _) x (G₀.app (op ⦋0⦌) y)
    have hm : η'.geometricHomMap x y ≫
        homotopyHomMap essSub.ι (x := x) (y := G₀.app (op ⦋0⦌) y) rfl rfl =
        η.geometricHomMap (essSub.ι.app (op ⦋0⦌) x) y := by
      rw [AdjunctionUnitTransformation.geometricHomMap_eq,
        AdjunctionUnitTransformation.geometricHomMap_eq]
      change (homotopyHomMap G₀ (x := (essSub.ι ≫ H).app (op ⦋0⦌) x) (y := y) rfl rfl ≫
          eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge (η'.component x))
            (eVertex _ (G₀.app (op ⦋0⦌) y))) ≫
        homotopyHomMap essSub.ι (x := x) (y := G₀.app (op ⦋0⦌) y) rfl rfl = _
      rw [Category.assoc, HigherToposTheory.preHom_map, hcomp, ← Category.assoc]
      exact congrArg (· ≫ _) (homotopyHomMap_comp G₀ essSub.ι (G₀ ≫ essSub.ι)
        rfl rfl rfl rfl rfl rfl rfl)
    have hIsoComp : IsIso (η'.geometricHomMap x y ≫
        homotopyHomMap essSub.ι (x := x) (y := G₀.app (op ⦋0⦌) y) rfl rfl) :=
      hm.symm ▸ hIsoTgt
    exact (isIso_comp_right_iff _ _).1 hIsoComp
  obtain ⟨eInv, he_l, he_r⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he_eq
  have he_l' : AreHomotopic (e ≫ eInv) (𝟙 A) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he_l
  have he_r' : AreHomotopic (eInv ≫ e) (𝟙 (essSub : SSet.{u})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he_r
  have hAdjE : IsQuasicategoryLeftAdjoint e eInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id he_l' he_r'
  have hAdjRH : IsQuasicategoryLeftAdjoint (R ≫ H) (G₀ ≫ eInv) := by
    rw [← he_ι, Category.assoc]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjE hRestr
  refine ⟨⟨G₀ ≫ eInv, hAdjRH⟩, ?_⟩
  have hAdjLRH : IsQuasicategoryLeftAdjoint (L ≫ R ≫ H) ((G₀ ≫ eInv) ≫ R) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hLR hAdjRH
  have hRightHom : AreHomotopic ((G₀ ≫ eInv) ≫ R) G := by
    rw [← he_ι, Category.assoc, ← Category.assoc eInv e]
    have h1 := (he_r'.comp_right essSub.ι).comp_left G₀
    rw [Category.id_comp, hG₀] at h1
    simpa only [Category.assoc] using h1
  exact (hAdjLRH.of_areHomotopic_right hRightHom).areHomotopic_leftAdjoint_of_universe hHG

/-- Any left exact functor `M : C' ⊗ E' ⟶ Z` into a finitely complete ∞-category restricts on
the slice `{c'} × E'` to `(M(c₁, -)) × M(c', e₁)` up to homotopy (from HTT Lemma 7.3.3.5). -/
private theorem productSliceRight_comp_leftExact_decomp
    {C' E' Z : SSet.{u + 1}} [C'.Quasicategory] [E'.Quasicategory] [Z.Quasicategory]
    (hC' : AdmitsFiniteColimits C'.op) (hE' : AdmitsFiniteColimits E'.op)
    {c₁ : C' _⦋0⦌} (hc₁' : IsFinal C' c₁) {e₁ : E' _⦋0⦌} (he₁' : IsFinal E' e₁)
    (hZfin : AdmitsFiniteColimits Z.op)
    {b : Z ⊗ Z ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Z}
    (hb : IsBinaryProductFamily b) (hπ : IsLeftExact (productApex b))
    {MH : C' ⊗ E' ⟶ Z} (hMH_lex : IsLeftExact MH) (c' : C' _⦋0⦌) :
    AreHomotopic (productSliceRight c' E' ≫ MH)
      ((productSliceRight c₁ E' ≫ MH) ≫
        lift (𝟙 Z) (SSet.const ((productSliceLeft C' e₁ ≫ MH).app (op ⦋0⦌) c')) ≫
          productApex b) := by
  let : (C' ⊗ E').Quasicategory := quasicategory_of_innerFibration (snd C' E')
  let : (functorSimplicialSet (C' ⊗ E') Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (leftExactFunctors (C' ⊗ E') Z : SSet.{u + 1}).Quasicategory :=
    quasicategory_leftExactFunctors _ _
  let vMH : (leftExactFunctors (C' ⊗ E') Z : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(functorSimplicialSetVertexEquiv _ Z).symm MH,
      (mem_leftExactFunctors_iff _).2 (by rw [Equiv.apply_symm_apply]; exact hMH_lex)⟩
  have hMH_decomp : AreHomotopic MH
      (lift (snd C' E' ≫ (productSliceRight c₁ E' ≫ MH))
        (fst C' E' ≫ (productSliceLeft C' e₁ ≫ MH)) ≫ productApex b) := by
    have hDecomp := areHomotopic_comp_productLeftExactInverse hC' hE' hc₁' he₁' hZfin hb hπ
    obtain ⟨iso0⟩ := areHomotopic_app_iso (hDecomp.comp_right (leftExactFunctors (C' ⊗ E') Z).ι) vMH
    have hV0 : ((productLeftExactRestriction hC' hE' hc₁' he₁' Z ≫
        productLeftExactInverse hC' hE' hπ) ≫ (leftExactFunctors (C' ⊗ E') Z).ι).app
          (op ⦋0⦌) vMH =
        (functorSimplicialSetVertexEquiv (C' ⊗ E') Z).symm
          (lift (snd C' E' ≫ (productSliceRight c₁ E' ≫ MH))
            (fst C' E' ≫ (productSliceLeft C' e₁ ≫ MH)) ≫ productApex b) := by
      apply (functorSimplicialSetVertexEquiv (C' ⊗ E') Z).injective
      rw [Equiv.apply_symm_apply]
      change functorSimplicialSetVertexEquiv (C' ⊗ E') Z
        ((productFunctorFamily b).app (op ⦋0⦌)
          ((((productLeftExactRestriction hC' hE' hc₁' he₁' Z).app (op ⦋0⦌) vMH).1).val,
           (((productLeftExactRestriction hC' hE' hc₁' he₁' Z).app (op ⦋0⦌) vMH).2).val)) = _
      rw [productFunctorFamily_vertex, productLeftExactRestriction_fst_vertex,
        productLeftExactRestriction_snd_vertex]
      simp only [vMH, Equiv.apply_symm_apply]
    have hV1 : (𝟙 _ ≫ (leftExactFunctors (C' ⊗ E') Z).ι).app (op ⦋0⦌) vMH =
        (functorSimplicialSetVertexEquiv (C' ⊗ E') Z).symm MH := rfl
    rw [hV0, hV1] at iso0
    exact ⟨iso0.symm⟩
  have h1 := hMH_decomp.comp_left (productSliceRight c' E')
  have hEq : productSliceRight c' E' ≫
      lift (snd C' E' ≫ productSliceRight c₁ E' ≫ MH)
        (fst C' E' ≫ productSliceLeft C' e₁ ≫ MH) ≫ productApex b =
      (productSliceRight c₁ E' ≫ MH) ≫
        lift (𝟙 Z) (SSet.const ((productSliceLeft C' e₁ ≫ MH).app (op ⦋0⦌) c')) ≫
          productApex b := by
    rw [← Category.assoc, ← Category.assoc (productSliceRight c₁ E' ≫ MH)]
    refine congrArg (· ≫ productApex b) ?_
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, lift_fst, Category.comp_id, ← Category.assoc (productSliceRight c' E')]
      dsimp only [productSliceRight]
      rw [lift_snd, Category.id_comp]
    · rw [lift_snd, lift_snd, SSet.comp_const, ← Category.assoc (productSliceRight c' E')]
      dsimp only [productSliceRight]
      rw [lift_fst]
      exact SSet.const_comp (X := E') c' (productSliceLeft C' e₁ ≫ MH)
  exact hEq ▸ h1

/-- Pointwise factorization of the explicit right adjoint `GH : Z ⟶ Fun(K, P(E))` through
`RW : W ⟶ P(E)` at every `c : C _⦋0⦌`. -/
private theorem rightAdjoint_evalAtVertex_factors_through_localization
    {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hE : AdmitsFiniteColimits E.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁) {e₁ : E _⦋0⦌} (he₁ : IsFinal E e₁)
    {W Z : SSet.{u + 1}} [Z.Quasicategory] (hZ : IsInfinityTopos.{u, u + 1} Z)
    (iW : GeometricMorphism.{u, u + 1} W (printedPresheaves E))
    {F₂ : W ⟶ Z} {GF₂ : Z ⟶ W} (hAdjF₂ : IsQuasicategoryLeftAdjoint F₂ GF₂)
    {H : (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj (printedPresheaves E) ⟶ Z}
    (hH_lex : IsLeftExact H)
    (hH_snd : AreHomotopic
      (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) (printedPresheaves E) ≫ H)
      (iW.inverseImage ≫ F₂))
    (hZLocal : ∀ x y : Z _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (c : C _⦋0⦌) :
    ∃ a : Z ⟶ W, AreHomotopic
      ((locallySmallYonedaEmbedding Z hZLocal ≫
          (pre (opFunctor.map (printedYonedaEmbedding (C ⊗ E) ≫
            (curryingPresheafIso' C E).inv ≫ H))).app spaces.{u} ≫
          (curryingPresheafIso' C E).inv) ≫
        evalAtVertex (ULift.up (opObjEquiv.symm c) :
          ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) (printedPresheaves E))
      (a ≫ iW.pushforward) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let C' := L.obj C
  let E' := L.obj E
  let : W.Quasicategory := iW.sourceTopos.quasicategory
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory
  let : (C ⊗ E).Quasicategory := quasicategory_of_innerFibration (snd C E)
  let : C'.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : E'.Quasicategory := (quasicategory_ulift_iff E).2 inferInstance
  let : (C' ⊗ E').Quasicategory := quasicategory_of_innerFibration (snd C' E')
  let : (L.obj (C ⊗ E)).Quasicategory := (quasicategory_ulift_iff (C ⊗ E)).2 inferInstance
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (C ⊗ E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (printedPresheaves E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hC' : AdmitsFiniteColimits C'.op := admitsFiniteColimits_op_ulift hC
  have hE' : AdmitsFiniteColimits E'.op := admitsFiniteColimits_op_ulift hE
  have hc₁' : IsFinal C' (ULift.up c₁) := (isFinal_ulift_iff (X := C) (x := c₁)).2 hc₁
  have he₁' : IsFinal E' (ULift.up e₁) := (isFinal_ulift_iff (X := E) (x := e₁)).2 he₁
  let eCurr := curryingPresheafIso' C E
  let eCE := uliftProdIso C E
  let Htilde : printedPresheaves (C ⊗ E) ⟶ Z := eCurr.inv ≫ H
  let hprod := exists_binaryProduct_of_admitsFiniteColimits_op hZ.admitsFiniteColimits_op
  let b := binaryProductFamily hprod
  have hb : IsBinaryProductFamily b := isBinaryProductFamily_binaryProductFamily hprod
  have hπ : IsLeftExact (productApex b) := isLeftExact_productApex hZ.admitsFiniteColimits_op hb
  let c' : C' _⦋0⦌ := ULift.up c
  let MH : C' ⊗ E' ⟶ Z := eCE.inv ≫ printedYonedaEmbedding (C ⊗ E) ≫ Htilde
  let Φc : E' ⟶ Z := productSliceRight c' E' ≫ MH
  have hGH_eval_eq :
      (locallySmallYonedaEmbedding Z hZLocal ≫
          (pre (opFunctor.map (printedYonedaEmbedding (C ⊗ E) ≫ Htilde))).app spaces.{u} ≫
          eCurr.inv) ≫
        evalAtVertex (ULift.up (opObjEquiv.symm c) : K _⦋0⦌) (printedPresheaves E) =
      locallySmallYonedaEmbedding Z hZLocal ≫
        (pre (opFunctor.map Φc)).app spaces.{u} := by
    rw [Category.assoc, Category.assoc, curryingPresheafIso'_inv_evalAtVertex,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have hSlice : L.map (productSliceRight c E) = productSliceRight c' E' ≫ eCE.inv := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y; rfl
    have hOpEq : (L.map (opFunctor.map (productSliceRight c E))) ≫
        opFunctor.map (printedYonedaEmbedding (C ⊗ E) ≫ Htilde) =
        opFunctor.map Φc := by
      have hOpL : L.map (opFunctor.map (productSliceRight c E)) =
          opFunctor.map (L.map (productSliceRight c E)) := rfl
      rw [hOpL, hSlice, ← Functor.map_comp]
      rfl
    rw [hOpEq]
  have hMH_lex : IsLeftExact MH :=
    (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso eCE.inv)).comp
      ((isLeftExact_printedYonedaEmbedding (admitsFiniteColimits_op_prod hC hE)).comp
        ((isLeftExact_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso eCurr.inv)).comp hH_lex))
  let x : Z _⦋0⦌ := (productSliceLeft C' (ULift.up e₁) ≫ MH).app (op ⦋0⦌) c'
  let Px : Z ⟶ Z := lift (𝟙 Z) (SSet.const x) ≫ productApex b
  have hΦc_decomp : AreHomotopic Φc ((productSliceRight (ULift.up c₁) E' ≫ MH) ≫ Px) :=
    productSliceRight_comp_leftExact_decomp hC' hE' hc₁' he₁' hZ.admitsFiniteColimits_op hb hπ
      hMH_lex c'
  have hSliceR : AreHomotopic (productSliceRight (ULift.up c₁) E' ≫ MH)
      (printedYonedaEmbedding E ≫ iW.inverseImage ≫ F₂) := by
    have h1 : productSliceRight (ULift.up c₁) E' ≫ eCE.inv =
        L.map (productSliceRight c₁ E) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y; rfl
    have h2 : AreHomotopic
        (L.map (productSliceRight c₁ E) ≫ printedYonedaEmbedding (C ⊗ E) ≫ Htilde)
        (printedYonedaEmbedding E ≫ diagonalFunctor K (printedPresheaves E) ≫ H) := by
      have haux : ∀ {A B : SSet.{u + 1}} {f₁ f₂ g₁ g₂ : A ⟶ B},
          f₁ = f₂ → g₁ = g₂ → AreHomotopic f₁ g₁ → AreHomotopic f₂ g₂ := by
        rintro _ _ _ _ _ _ rfl rfl h; exact h
      have hy := (areHomotopic_yoneda_diagonal c₁ hc₁).symm.comp_right Htilde
      exact haux (Category.assoc _ _ _) (by
        dsimp only [Htilde, eCurr]
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]) hy
    have h3 : AreHomotopic
        (printedYonedaEmbedding E ≫ diagonalFunctor K (printedPresheaves E) ≫ H)
        (printedYonedaEmbedding E ≫ iW.inverseImage ≫ F₂) :=
      hH_snd.comp_left (printedYonedaEmbedding E)
    have hEqMH : productSliceRight (ULift.up c₁) E' ≫ MH =
        L.map (productSliceRight c₁ E) ≫ printedYonedaEmbedding (C ⊗ E) ≫ Htilde := by
      dsimp only [MH]
      rw [← Category.assoc, h1]
    exact hEqMH.symm ▸ (h2.trans h3)
  have hΦc_hom : AreHomotopic Φc (printedYonedaEmbedding E ≫ (iW.inverseImage ≫ F₂ ≫ Px)) := by
    simpa only [Category.assoc] using hΦc_decomp.trans (hSliceR.comp_right Px)
  obtain ⟨Ex, hAdjPx⟩ := exists_rightAdjoint_productWith hZ hb x
  have hAdjComp : IsQuasicategoryLeftAdjoint (iW.inverseImage ≫ F₂ ≫ Px)
      (Ex ≫ GF₂ ≫ iW.pushforward) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ iW.adjunction
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjF₂ hAdjPx)
  have hPresComp : PresheafUniversalProperty.PreservesSmallColimits (iW.inverseImage ≫ F₂ ≫ Px) :=
    fun {_} _ q hq ↦ hAdjComp.isColimitDiagram_comp q hq
  have hAdjYon := (presheafColimitAdjunction_locallySmallYonedaEmbedding hZLocal
    (iW.inverseImage ≫ F₂ ≫ Px) hPresComp).1
  let : (opFunctor.obj Z).Quasicategory := quasicategory_op
  have hPreEq : AreHomotopic
      (locallySmallYonedaEmbedding Z hZLocal ≫ (pre (opFunctor.map Φc)).app spaces.{u})
      (locallySmallYonedaEmbedding Z hZLocal ≫
        (pre (opFunctor.map (printedYonedaEmbedding E ≫
          (iW.inverseImage ≫ F₂ ≫ Px)))).app spaces.{u}) :=
    (areHomotopic_pre_app (Z := spaces.{u}) hΦc_hom.op).comp_left _
  refine ⟨Ex ≫ GF₂, ?_⟩
  rw [hGH_eval_eq]
  exact hPreEq.trans (hAdjYon.areHomotopic_rightAdjoint hAdjComp)

/-- If every `c`-evaluation of `GH : Z ⟶ Fun(K, P(E))` factors up to homotopy through the fully
faithful localization right adjoint `RW : W ⟶ P(E)`, then every vertex `GH(z)` lies in the
essential image of `(ihom K).map RW`. -/
private theorem mem_essImage_ihom_of_eval_factors {C E : SSet.{u}}
    {W Z : SSet.{u + 1}}
    (iW : GeometricMorphism.{u, u + 1} W (printedPresheaves E))
    (hiW_ff : SimplicialMap.IsFullyFaithful iW.pushforward)
    (GH : Z ⟶ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj (printedPresheaves E))
    (hFac : ∀ c : C _⦋0⦌, ∃ a : Z ⟶ W, AreHomotopic
      (GH ≫ evalAtVertex (ULift.up (opObjEquiv.symm c) :
        ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) (printedPresheaves E))
      (a ≫ iW.pushforward))
    (z : Z _⦋0⦌) :
    (mapHomotopyCategory ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map iW.pushforward)).essImage
      (HomotopyCategory.mk (GH.app (op ⦋0⦌) z)) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : W.Quasicategory := iW.sourceTopos.quasicategory
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (printedPresheaves E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let LW := iW.inverseImage
  let RW := iW.pushforward
  let L' := (ihom K).map LW
  let R' := (ihom K).map RW
  obtain ⟨η₀, hη₀⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation LW RW).1
    iW.adjunction
  have hη₀_iso_on_RW : ∀ w : W _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk (η₀.component (RW.app (op ⦋0⦌) w))) := by
    intro w
    obtain ⟨ffRW⟩ := hiW_ff.ordinary
    let : (mapHomotopyCategory RW).Full := ffRW.full
    let : (mapHomotopyCategory RW).Faithful := ffRW.faithful
    rw [← ordinaryAdjunction_unit_app η₀ hη₀]
    let A := ordinaryAdjunction η₀ hη₀
    have htri := A.right_triangle_components (HomotopyCategory.mk w)
    have hIsoCounit : IsIso ((mapHomotopyCategory RW).map (A.counit.app (HomotopyCategory.mk w))) :=
      Functor.map_isIso _ _
    have hcomp : IsIso (A.unit.app ((mapHomotopyCategory RW).obj (HomotopyCategory.mk w)) ≫
        (mapHomotopyCategory RW).map (A.counit.app (HomotopyCategory.mk w))) := by
      rw [htri]; exact inferInstanceAs (IsIso (𝟙 _))
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      (A.unit.app ((mapHomotopyCategory RW).obj (HomotopyCategory.mk w)))
      ((mapHomotopyCategory RW).map (A.counit.app (HomotopyCategory.mk w)))
      hIsoCounit hcomp
  let fz : K ⟶ printedPresheaves E := functorSimplicialSetVertexEquiv K _ (GH.app (op ⦋0⦌) z)
  let Wcyl : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves E :=
    (fz ▷ (Δ[1] : SSet.{u + 1})) ≫ η₀.h
  have hW₀ : SSet.ι₀ ≫ Wcyl = fz := by
    have hi : SSet.ι₀ ≫ (fz ▷ (Δ[1] : SSet.{u + 1})) = fz ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hi, Category.assoc, η₀.h₀, Category.comp_id]
  have hW₁ : SSet.ι₁ ≫ Wcyl = fz ≫ LW ≫ RW := by
    have hi : SSet.ι₁ ≫ (fz ▷ (Δ[1] : SSet.{u + 1})) = fz ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hi, Category.assoc, η₀.h₁]
  have hHomFz : AreHomotopic fz (fz ≫ LW ≫ RW) := by
    refine areHomotopic_of_pointwise_isIso Wcyl hW₀ hW₁ fun k ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c : C _⦋0⦌, k = ULift.up (opObjEquiv.symm c) :=
      ⟨opObjEquiv k.down, by cases k; simp⟩
    obtain ⟨a, ha⟩ := hFac c
    have hVert : fz.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm c)) =
        (GH ≫ evalAtVertex (ULift.up (opObjEquiv.symm c) : K _⦋0⦌) (printedPresheaves E)).app
          (op ⦋0⦌) z := by
      change (functorSimplicialSetVertexEquiv K _ (GH.app (op ⦋0⦌) z)).app (op ⦋0⦌) _ = _
      rw [← evalAtVertex_app_eq]
      rfl
    obtain ⟨iso⟩ : Nonempty
        (HomotopyCategory.mk (fz.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm c))) ≅
          HomotopyCategory.mk (RW.app (op ⦋0⦌) (a.app (op ⦋0⦌) z))) := by
      rw [hVert]
      exact areHomotopic_app_iso ha z
    have hEdge : (η₀.component (fz.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm c)))).edge =
        (Edge.mk' (cylinderEdge Wcyl (ULift.up (opObjEquiv.symm c)))).edge := by
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm (η₀.component (fz.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm c)))).edge =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv
          (lift (SSet.const (ULift.up (opObjEquiv.symm c) : K _⦋0⦌)) (𝟙 _) ≫ Wcyl))
      rw [Equiv.symm_apply_apply, η₀.component_yoneda, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    refine isIso_homMk_of_edge_eq _ _ hEdge ?_
    rw [← ordinaryAdjunction_unit_app η₀ hη₀]
    let A := ordinaryAdjunction η₀ hη₀
    have hnat := A.unit.naturality iso.hom
    have hIsoTgt : IsIso (A.unit.app (HomotopyCategory.mk (RW.app (op ⦋0⦌) (a.app (op ⦋0⦌) z)))) := by
      rw [ordinaryAdjunction_unit_app η₀ hη₀]
      exact hη₀_iso_on_RW (a.app (op ⦋0⦌) z)
    have hIsoLhs : IsIso ((𝟭 (printedPresheaves E).HomotopyCategory).map iso.hom ≫
        A.unit.app (HomotopyCategory.mk (RW.app (op ⦋0⦌) (a.app (op ⦋0⦌) z)))) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ iso.hom) hIsoTgt
    rw [hnat] at hIsoLhs
    have hIsoMap : IsIso ((mapHomotopyCategory LW ⋙ mapHomotopyCategory RW).map iso.hom) :=
      Functor.map_isIso _ _
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      (A.unit.app _) ((mapHomotopyCategory LW ⋙ mapHomotopyCategory RW).map iso.hom)
      hIsoMap hIsoLhs
  have hEqR' : (functorSimplicialSetVertexEquiv K _).symm (fz ≫ LW ≫ RW) =
      R'.app (op ⦋0⦌) (L'.app (op ⦋0⦌) (GH.app (op ⦋0⦌) z)) := by
    apply (functorSimplicialSetVertexEquiv K _).injective
    rw [Equiv.apply_symm_apply]
    change fz ≫ LW ≫ RW = functorSimplicialSetVertexEquiv K _
      (((ihom K).map RW).app (op ⦋0⦌) (((ihom K).map LW).app (op ⦋0⦌) (GH.app (op ⦋0⦌) z)))
    have hiMap : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (v : ((ihom K).obj A) _⦋0⦌),
        functorSimplicialSetVertexEquiv K B (((ihom K).map f).app (op ⦋0⦌) v) =
          functorSimplicialSetVertexEquiv K A v ≫ f := by
      intro A B f v
      change ((Iso.refl K ⊗ᵢ
          stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit) ≪≫ ρ_ K).inv ≫
          uncurry (SSet.yonedaEquiv.symm (((ihom K).map f).app (op ⦋0⦌) v)) =
        (((Iso.refl K ⊗ᵢ
          stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit) ≪≫ ρ_ K).inv ≫
          uncurry (SSet.yonedaEquiv.symm v)) ≫ f
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, Category.assoc]
    rw [hiMap RW, hiMap LW, Category.assoc]
  rw [AreHomotopic] at hHomFz
  obtain ⟨isoFz⟩ := hHomFz
  rw [hEqR', Equiv.symm_apply_apply] at isoFz
  exact ⟨HomotopyCategory.mk (L'.app (op ⦋0⦌) (GH.app (op ⦋0⦌) z)), ⟨isoFz.symm⟩⟩

/-- **Main theorem of this module:** For any small ∞-category `C` with finite limits and final
object `c₁`, `K = U(Cᵒᵖ)`, any ∞-topoi `W, Z`, and any geometric morphism `γW : W ⟶ 𝒮`,
`functorToposAlgebraicComparison hc₁ γW Z : Fun^*(Fun(K, W), Z) ⟶ Fun^*(P(C), Z) ⊗ Fun^*(W, Z)`
is a categorical equivalence. -/
theorem categoricalEquivalences_functorToposAlgebraicComparison
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {W Z : SSet.{u + 1}} (γW : GeometricMorphism.{u, u + 1} W spaces.{u})
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    SSet.categoricalEquivalences (functorToposAlgebraicComparison hc₁ γW Z) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K := L.obj C.op
  let : W.Quasicategory := γW.sourceTopos.quasicategory
  let : Z.Quasicategory := hZ.quasicategory
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj W).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms ((ihom K).obj W) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms W Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : ((algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}) ⊗
      (algebraicMorphisms W Z : SSet.{u + 1})).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  obtain ⟨E, hEq, hEfin, iW, hiW_ff⟩ := exists_finiteLimit_presheafEmbedding γW.sourceTopos
  let : E.Quasicategory := hEq
  let M := L.obj E.op
  let : (C ⊗ E).Quasicategory := quasicategory_of_innerFibration (snd C E)
  let : M.Quasicategory := (quasicategory_ulift_iff E.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} M := fun _ ↦ small_of_injective ULift.down_injective
  let : (printedPresheaves E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (C ⊗ E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (printedPresheaves E)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms ((ihom K).obj (printedPresheaves E)) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms (printedPresheaves E) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : ((algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}) ⊗
      (algebraicMorphisms (printedPresheaves E) Z : SSet.{u + 1})).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  obtain ⟨e₁, he₁⟩ := exists_isFinal_of_admitsFiniteColimits_op hEfin
  have hm₀ := isInitial_ulift_op_of_isFinal he₁
  let γPE : GeometricMorphism.{u, u + 1} (printedPresheaves E) spaces.{u} :=
    evalAtInitialGeometricMorphism isInfinityTopos_spaces hm₀
  have hΨPE : SSet.categoricalEquivalences (functorToposAlgebraicComparison hc₁ γPE Z) :=
    categoricalEquivalences_functorToposAlgebraicComparison_presheaves hC hEfin hc₁ he₁ hZ γPE
  let LW := iW.inverseImage
  let RW := iW.pushforward
  let L' := (ihom K).map LW
  let R' := (ihom K).map RW
  have hLW_alg : IsAlgebraicMorphismMap LW := IsAlgebraicMorphismMap.of_geometricMorphism iW
  have hL'_alg : IsAlgebraicMorphismMap L' :=
    ⟨⟨R', isQuasicategoryLeftAdjoint_ihom_map iW.adjunction K⟩,
      isLeftExact_ihom_map iW.targetTopos.admitsFiniteColimits_op iW.leftExact⟩
  let vL := algebraicPrecomp (Z := Z) L' hL'_alg
  let vR := 𝟙 (algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}) ⊗ₘ
    algebraicPrecomp (Z := Z) LW hLW_alg
  have hLocL : IsLocalizationFunctor LW := ⟨RW, iW.adjunction, hiW_ff⟩
  have hLocL' : IsLocalizationFunctor L' :=
    ⟨R', isQuasicategoryLeftAdjoint_ihom_map iW.adjunction K, isFullyFaithful_ihom_map hiW_ff⟩
  have hvL_ff : SimplicialMap.IsFullyFaithful vL := by
    let : (functorSimplicialSet ((ihom K).obj W) Z).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : (functorSimplicialSet ((ihom K).obj (printedPresheaves E)) Z).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    apply isFullyFaithful_of_comp_right vL (algebraicMorphisms _ Z).ι
    · rw [algebraicPrecomp_ι]
      exact SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
        (hLocL'.precomposition_isFullyFaithful Z)
    · exact isFullyFaithful_fullSubcategory_ι _
  have hvR_snd_ff : SimplicialMap.IsFullyFaithful (algebraicPrecomp (Z := Z) LW hLW_alg) := by
    let : (functorSimplicialSet W Z).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (functorSimplicialSet (printedPresheaves E) Z).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    apply isFullyFaithful_of_comp_right _ (algebraicMorphisms _ Z).ι
    · rw [algebraicPrecomp_ι]
      exact SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
        (hLocL.precomposition_isFullyFaithful Z)
    · exact isFullyFaithful_fullSubcategory_ι _
  have hvR_ff : SimplicialMap.IsFullyFaithful vR :=
    isFullyFaithful_tensorHom
      (isFullyFaithful_of_categorical (categoricalEquivalences.id_mem _)) hvR_snd_ff
  have hγ_cmp : AreHomotopic (γPE.inverseImage ≫ LW) γW.inverseImage := by
    have hpush : AreHomotopic (RW ≫ γPE.pushforward) γW.pushforward :=
      CellLikeToposFibres.areHomotopic_pushforward_spaces (iW.comp γPE) γW
    exact (isQuasicategoryLeftAdjoint_comp _ _ _ _ γPE.adjunction iW.adjunction).areHomotopic_leftAdjoint_of_universe
      (γW.adjunction.of_areHomotopic_right hpush.symm)
  have hSq_fst : AreHomotopic
      ((functorToposAlgebraicComparison hc₁ γW Z ≫ vR) ≫ fst _ _)
      ((vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) ≫ fst _ _) := by
    have h1 : (functorToposAlgebraicComparison hc₁ γW Z ≫ vR) ≫ fst _ _ =
        algebraicPrecomp ((ihom K).map γW.inverseImage)
          ⟨⟨(ihom K).map γW.pushforward, isQuasicategoryLeftAdjoint_ihom_map γW.adjunction K⟩,
            isLeftExact_ihom_map isInfinityTopos_spaces.admitsFiniteColimits_op γW.leftExact⟩ := by
      dsimp only [functorToposAlgebraicComparison, vR]
      rw [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst]
    have h2 : (vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) ≫ fst _ _ =
        algebraicPrecomp ((ihom K).map (γPE.inverseImage ≫ LW))
          ⟨⟨(ihom K).map (RW ≫ γPE.pushforward),
              isQuasicategoryLeftAdjoint_ihom_map
                (isQuasicategoryLeftAdjoint_comp _ _ _ _ γPE.adjunction iW.adjunction) K⟩,
            isLeftExact_ihom_map isInfinityTopos_spaces.admitsFiniteColimits_op
              (γPE.leftExact.comp iW.leftExact)⟩ := by
      apply (cancel_mono (algebraicMorphisms _ Z).ι).1
      dsimp only [functorToposAlgebraicComparison, vL]
      rw [Category.assoc, Category.assoc, lift_fst_assoc, algebraicPrecomp_ι,
        algebraicPrecomp_ι_assoc, algebraicPrecomp_ι, ← NatTrans.comp_app,
        ← MonoidalClosed.pre_map, Functor.map_comp]
    rw [h1, h2]
    exact (areHomotopic_algebraicPrecomp _ _ (areHomotopic_ihom_map K hγ_cmp)).symm
  have hSq_snd : AreHomotopic
      ((functorToposAlgebraicComparison hc₁ γW Z ≫ vR) ≫ snd _ _)
      ((vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) ≫ snd _ _) := by
    have hk₀ := isInitial_ulift_op_of_isFinal hc₁
    have hAlg1 : IsAlgebraicMorphismMap (LW ≫ diagonalFunctor K W) :=
      hLW_alg.comp (IsAlgebraicMorphismMap.of_geometricMorphism
        (evalAtInitialGeometricMorphism γW.sourceTopos hk₀))
    have hAlg2 : IsAlgebraicMorphismMap (diagonalFunctor K (printedPresheaves E) ≫ L') :=
      (IsAlgebraicMorphismMap.of_geometricMorphism
        (evalAtInitialGeometricMorphism γPE.sourceTopos hk₀)).comp hL'_alg
    have h1 : (functorToposAlgebraicComparison hc₁ γW Z ≫ vR) ≫ snd _ _ =
        algebraicPrecomp (LW ≫ diagonalFunctor K W) hAlg1 := by
      apply (cancel_mono (algebraicMorphisms _ Z).ι).1
      dsimp only [functorToposAlgebraicComparison, vR]
      rw [Category.assoc, Category.assoc, ← Category.assoc (_ ⊗ₘ _), tensorHom_snd, Category.assoc,
        lift_snd_assoc, algebraicPrecomp_ι, algebraicPrecomp_ι_assoc, algebraicPrecomp_ι,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have h2 : (vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) ≫ snd _ _ =
        algebraicPrecomp (diagonalFunctor K (printedPresheaves E) ≫ L') hAlg2 := by
      apply (cancel_mono (algebraicMorphisms _ Z).ι).1
      dsimp only [functorToposAlgebraicComparison, vL]
      rw [Category.assoc, Category.assoc, lift_snd_assoc, algebraicPrecomp_ι,
        algebraicPrecomp_ι_assoc, algebraicPrecomp_ι, ← NatTrans.comp_app,
        ← MonoidalClosed.pre_map]
    have hdiag : LW ≫ diagonalFunctor K W = diagonalFunctor K (printedPresheaves E) ≫ L' :=
      (diagonalFunctor_naturality K LW).symm
    rw [h1, h2]
    exact areHomotopic_algebraicPrecomp hAlg1 hAlg2 (hdiag ▸ AreHomotopic.refl _)
  have hSq : AreHomotopic (functorToposAlgebraicComparison hc₁ γW Z ≫ vR)
      (vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) := by
    have hPair := AreHomotopic.lift hSq_fst hSq_snd
    have hL : lift ((functorToposAlgebraicComparison hc₁ γW Z ≫ vR) ≫ fst _ _)
        ((functorToposAlgebraicComparison hc₁ γW Z ≫ vR) ≫ snd _ _) =
        functorToposAlgebraicComparison hc₁ γW Z ≫ vR := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hR : lift ((vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) ≫ fst _ _)
        ((vL ≫ functorToposAlgebraicComparison hc₁ γPE Z) ≫ snd _ _) =
        vL ≫ functorToposAlgebraicComparison hc₁ γPE Z := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rwa [hL, hR] at hPair
  have hΨW_ff : SimplicialMap.IsFullyFaithful (functorToposAlgebraicComparison hc₁ γW Z) := by
    have hCompFF : SimplicialMap.IsFullyFaithful
        (functorToposAlgebraicComparison hc₁ γW Z ≫ vR) :=
      isFullyFaithful_of_areHomotopic hSq.symm
        (SimplicialMap.IsFullyFaithful.comp hvL_ff (isFullyFaithful_of_categorical hΨPE))
    exact isFullyFaithful_of_comp_right _ vR hCompFF hvR_ff
  have hZLocal := locallySmall_of_isInfinityTopos hZ
  have hΨW_es : (mapHomotopyCategory (functorToposAlgebraicComparison hc₁ γW Z)).EssSurj := ⟨fun pair ↦ by
    induction pair using HomotopyCategory.rec with
    | mk pair =>
      rcases pair with ⟨v₁, v₂⟩
      let F₂ : W ⟶ Z := algebraicVertexFunctor v₂
      have hF₂ : IsAlgebraicMorphismMap F₂ := (mem_fullSubcategory_obj_zero _ _).1 v₂.property
      obtain ⟨GF₂, hAdjF₂⟩ := hF₂.1
      have hΨPE_es : (mapHomotopyCategory (functorToposAlgebraicComparison hc₁ γPE Z)).EssSurj :=
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hΨPE)).2
      obtain ⟨vH, ⟨eH⟩⟩ := hΨPE_es.mem_essImage
        ((mapHomotopyCategory vR).obj (HomotopyCategory.mk (v₁, v₂)))
      induction vH using HomotopyCategory.rec with
      | mk vH =>
        let H : (ihom K).obj (printedPresheaves E) ⟶ Z := algebraicVertexFunctor vH
        have hH : IsAlgebraicMorphismMap H := (mem_fullSubcategory_obj_zero _ _).1 vH.property
        have hH_snd : AreHomotopic (diagonalFunctor K (printedPresheaves E) ≫ H) (LW ≫ F₂) := by
          have hk₀ := isInitial_ulift_op_of_isFinal hc₁
          have hDiagAlg : IsAlgebraicMorphismMap (diagonalFunctor K (printedPresheaves E)) :=
            IsAlgebraicMorphismMap.of_geometricMorphism
              (evalAtInitialGeometricMorphism γPE.sourceTopos hk₀)
          have h1 := (mapHomotopyCategory (snd _ _ ≫ (algebraicMorphisms _ Z).ι)).mapIso eH
          have hLhs : (mapHomotopyCategory (snd _ _ ≫ (algebraicMorphisms _ Z).ι)).obj
              ((mapHomotopyCategory (functorToposAlgebraicComparison hc₁ γPE Z)).obj
                (HomotopyCategory.mk vH)) =
              HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Z).symm
                (diagonalFunctor K (printedPresheaves E) ≫ H)) := by
            change HomotopyCategory.mk
              (((functorToposAlgebraicComparison hc₁ γPE Z).app (op ⦋0⦌) vH).2.val) = _
            have hv := algebraicPrecomp_vertex (diagonalFunctor K (printedPresheaves E)) hDiagAlg vH
            rw [← hv]
            exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm
          have hRhs : (mapHomotopyCategory (snd _ _ ≫ (algebraicMorphisms _ Z).ι)).obj
              ((mapHomotopyCategory vR).obj (HomotopyCategory.mk (v₁, v₂))) =
              HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Z).symm (LW ≫ F₂)) := by
            change HomotopyCategory.mk ((algebraicPrecomp LW hLW_alg).app (op ⦋0⦌) v₂).val = _
            have hv := algebraicPrecomp_vertex LW hLW_alg v₂
            rw [← hv]
            exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm
          exact ⟨eqToIso hLhs.symm ≪≫ h1 ≪≫ eqToIso hRhs⟩
        let eCurr := curryingPresheafIso' C E
        let Htilde : printedPresheaves (C ⊗ E) ⟶ Z := eCurr.inv ≫ H
        have hHtilde_pres : PresheafUniversalProperty.PreservesSmallColimits Htilde := by
          obtain ⟨GH0, hAdjH0⟩ := hH.1
          have hAdjT : IsQuasicategoryLeftAdjoint Htilde (GH0 ≫ eCurr.hom) :=
            isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eCurr.symm)
              hAdjH0
          intro J _ q hq
          exact hAdjT.isColimitDiagram_comp q hq
        let Gtilde : Z ⟶ printedPresheaves (C ⊗ E) :=
          locallySmallYonedaEmbedding Z hZLocal ≫
            (pre (opFunctor.map (printedYonedaEmbedding (C ⊗ E) ≫ Htilde))).app spaces.{u}
        have hAdjTilde : IsQuasicategoryLeftAdjoint Htilde Gtilde :=
          (presheafColimitAdjunction_locallySmallYonedaEmbedding hZLocal Htilde hHtilde_pres).1
        let GH : Z ⟶ (ihom K).obj (printedPresheaves E) := Gtilde ≫ eCurr.inv
        have hAdjH : IsQuasicategoryLeftAdjoint H GH := by
          have h := isQuasicategoryLeftAdjoint_comp _ _ _ _
            (isQuasicategoryLeftAdjoint_of_iso eCurr) hAdjTilde
          simpa only [Htilde, Iso.hom_inv_id_assoc] using h
        have hFac := fun c : C _⦋0⦌ ↦
          rightAdjoint_evalAtVertex_factors_through_localization hC hEfin hc₁ he₁ hZ iW hAdjF₂
            hH.2 hH_snd hZLocal c
        have hGH_ess := fun z : Z _⦋0⦌ ↦ mem_essImage_ihom_of_eval_factors iW hiW_ff GH hFac z
        obtain ⟨⟨G', hAdjH'⟩, hDesc⟩ := descend_leftAdjoint_of_essImage
          (isQuasicategoryLeftAdjoint_ihom_map iW.adjunction K)
          (isFullyFaithful_ihom_map hiW_ff) hAdjH hGH_ess
        have hH'_lex : IsLeftExact (R' ≫ H) :=
          (isLeftExact_ihom_map γW.sourceTopos.admitsFiniteColimits_op
            (isLeftExact_of_rightAdjoint γW.sourceTopos.admitsFiniteColimits_op
              iW.adjunction)).comp hH.2
        have hH'_alg : IsAlgebraicMorphismMap (R' ≫ H) := ⟨⟨G', hAdjH'⟩, hH'_lex⟩
        let vH' : (algebraicMorphisms ((ihom K).obj W) Z : SSet.{u + 1}) _⦋0⦌ :=
          ⟨functionSpaceVertexEquiv _ Z (R' ≫ H),
            (mem_fullSubcategory_obj_zero _ _).2 (by
              change IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv _ Z
                (functionSpaceVertexEquiv _ Z (R' ≫ H)))
              rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
                Equiv.symm_apply_apply]
              exact hH'_alg)⟩
        have hvL_vH' : Nonempty (HomotopyCategory.mk (vL.app (op ⦋0⦌) vH') ≅
            HomotopyCategory.mk vH) := by
          let : (functorSimplicialSet ((ihom K).obj (printedPresheaves E)) Z).Quasicategory :=
            functorSimplicialSet_quasicategory _ _
          have hffAlg : SimplicialMap.IsFullyFaithful
              (algebraicMorphisms ((ihom K).obj (printedPresheaves E)) Z).ι :=
            isFullyFaithful_fullSubcategory_ι _
          obtain ⟨ffAlg⟩ := hffAlg.ordinary
          have h1 : algebraicVertexFunctor (vL.app (op ⦋0⦌) vH') = L' ≫ R' ≫ H := by
            rw [algebraicPrecomp_vertex]
            change L' ≫ functorSimplicialSetVertexEquiv _ Z
              (functionSpaceVertexEquiv _ Z (R' ≫ H)) = _
            rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
              Equiv.symm_apply_apply]
          have h2 : AreHomotopic (algebraicVertexFunctor (vL.app (op ⦋0⦌) vH')) H :=
            h1.symm ▸ hDesc
          obtain ⟨iso⟩ := h2
          have hEq1 : (mapHomotopyCategory
              (algebraicMorphisms ((ihom K).obj (printedPresheaves E)) Z).ι).obj
              (HomotopyCategory.mk (vL.app (op ⦋0⦌) vH')) =
              HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Z).symm
                (algebraicVertexFunctor (vL.app (op ⦋0⦌) vH'))) := by
            change HomotopyCategory.mk (vL.app (op ⦋0⦌) vH').val = _
            exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm
          have hEq2 : (mapHomotopyCategory
              (algebraicMorphisms ((ihom K).obj (printedPresheaves E)) Z).ι).obj
              (HomotopyCategory.mk vH) =
              HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Z).symm H) := by
            change HomotopyCategory.mk vH.val = _
            exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm
          exact ⟨ffAlg.preimageIso (eqToIso hEq1 ≪≫ iso ≪≫ eqToIso hEq2.symm)⟩
        obtain ⟨isoVL⟩ := hvL_vH'
        have hEssStep : ∀ {X₁ Y₁ X₂ Y₂ : SSet.{u + 1}}
            [X₁.Quasicategory] [Y₁.Quasicategory] [X₂.Quasicategory] [Y₂.Quasicategory]
            (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (u : X₁ ⟶ X₂) (v : Y₁ ⟶ Y₂)
            (_ : SimplicialMap.IsFullyFaithful v) (_ : AreHomotopic (f ≫ v) (u ≫ g))
            (x₁ : X₁ _⦋0⦌) (x₂ : X₂ _⦋0⦌) (y₁ : Y₁ _⦋0⦌)
            (_ : HomotopyCategory.mk (u.app (op ⦋0⦌) x₁) ≅ HomotopyCategory.mk x₂)
            (_ : (mapHomotopyCategory g).obj (HomotopyCategory.mk x₂) ≅
              (mapHomotopyCategory v).obj (HomotopyCategory.mk y₁)),
            Nonempty ((mapHomotopyCategory f).obj (HomotopyCategory.mk x₁) ≅
              HomotopyCategory.mk y₁) := by
          intro X₁ Y₁ X₂ Y₂ _ _ _ _ f g u v hv hsq x₁ x₂ y₁ iU iG
          obtain ⟨isoSq⟩ := areHomotopic_app_iso hsq x₁
          obtain ⟨ffV⟩ := hv.ordinary
          have hIso : (mapHomotopyCategory v).obj
              ((mapHomotopyCategory f).obj (HomotopyCategory.mk x₁)) ≅
              (mapHomotopyCategory v).obj (HomotopyCategory.mk y₁) :=
            isoSq ≪≫ (mapHomotopyCategory g).mapIso iU ≪≫ iG
          exact ⟨ffV.preimageIso hIso⟩
        exact ⟨HomotopyCategory.mk vH',
          hEssStep (functorToposAlgebraicComparison hc₁ γW Z)
            (functorToposAlgebraicComparison hc₁ γPE Z) vL vR hvR_ff hSq vH' vH (v₁, v₂)
            isoVL eH⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hΨW_ff, hΨW_es⟩)

/-! ### Part 5: Essentially surjective factorization of any geometric morphism through `Fun(K, Y)` -/

/-- Every geometric morphism `q : Y' ⟶ Y` factors through the initial-vertex evaluation
`evalAtInitialGeometricMorphism : Fun(K, Y) ⟶ Y` (where `K = U(Cᵒᵖ)` for a finite-limit
presheaf presentation of `Y'`) via a geometric morphism `r : Y' ⟶ Fun(K, Y)` whose inverse image
`r.inverseImage` is essentially surjective on homotopy categories. -/
theorem exists_essSurj_factorization_through_functorTopos
    {Y' Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y' Y) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (_ : AdmitsFiniteColimits C.op)
      (c₁ : C _⦋0⦌) (_ : IsFinal C c₁)
      (r : GeometricMorphism.{u, u + 1} Y'
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj Y)),
      (mapHomotopyCategory r.inverseImage).EssSurj ∧
      AreHomotopic (r.pushforward ≫ evalAtVertex (ULift.up (opObjEquiv.symm c₁) :
        ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) Y)
        q.pushforward := by
  let : Y'.Quasicategory := q.sourceTopos.quasicategory
  let : Y.Quasicategory := q.targetTopos.quasicategory
  obtain ⟨C, hCq, hCfin, iY', hiY'_ff⟩ := exists_finiteLimit_presheafEmbedding q.sourceTopos
  let : C.Quasicategory := hCq
  obtain ⟨c₁, hc₁⟩ := exists_isFinal_of_admitsFiniteColimits_op hCfin
  obtain ⟨γY⟩ := exists_geometricMorphism_spaces q.targetTopos
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hΨ := categoricalEquivalences_functorToposAlgebraicComparison hCfin hc₁ γY q.sourceTopos
  have hΨ_es : (mapHomotopyCategory (functorToposAlgebraicComparison hc₁ γY Y')).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hΨ)).2
  let v₁ : (algebraicMorphisms (printedPresheaves C) Y' : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ iY'.inverseImage,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv _ _
          (functionSpaceVertexEquiv _ _ iY'.inverseImage))
        rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
          Equiv.symm_apply_apply]
        exact IsAlgebraicMorphismMap.of_geometricMorphism iY')⟩
  let v₂ : (algebraicMorphisms Y Y' : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ q.inverseImage,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv _ _
          (functionSpaceVertexEquiv _ _ q.inverseImage))
        rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
          Equiv.symm_apply_apply]
        exact IsAlgebraicMorphismMap.of_geometricMorphism q)⟩
  obtain ⟨vr, ⟨er⟩⟩ := hΨ_es.mem_essImage (HomotopyCategory.mk (v₁, v₂))
  induction vr using HomotopyCategory.rec with
  | mk vr =>
    let rL : (ihom K).obj Y ⟶ Y' := algebraicVertexFunctor vr
    have hrL : IsAlgebraicMorphismMap rL := (mem_fullSubcategory_obj_zero _ _).1 vr.property
    obtain ⟨rR, hrAdj⟩ := hrL.1
    let r : GeometricMorphism.{u, u + 1} Y' ((ihom K).obj Y) :=
      { sourceTopos := q.sourceTopos
        targetTopos := isInfinityTopos_functorSimplicialSet q.targetTopos K
        pushforward := rR
        inverseImage := rL
        adjunction := hrAdj
        leftExact := hrL.2 }
    have hk₀ := isInitial_ulift_op_of_isFinal hc₁
    have h1Alg : IsAlgebraicMorphismMap ((ihom K).map γY.inverseImage) :=
      ⟨⟨(ihom K).map γY.pushforward, isQuasicategoryLeftAdjoint_ihom_map γY.adjunction K⟩,
        isLeftExact_ihom_map isInfinityTopos_spaces.admitsFiniteColimits_op γY.leftExact⟩
    have h2Alg : IsAlgebraicMorphismMap (diagonalFunctor K Y) :=
      IsAlgebraicMorphismMap.of_geometricMorphism
        (evalAtInitialGeometricMorphism q.targetTopos hk₀)
    have h1 : AreHomotopic ((ihom K).map γY.inverseImage ≫ rL) iY'.inverseImage := by
      have hm := (mapHomotopyCategory (fst _ _ ≫ (algebraicMorphisms _ Y').ι)).mapIso er
      have hLhs : (mapHomotopyCategory (fst _ _ ≫ (algebraicMorphisms _ Y').ι)).obj
          ((mapHomotopyCategory (functorToposAlgebraicComparison hc₁ γY Y')).obj
            (HomotopyCategory.mk vr)) =
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Y').symm
            ((ihom K).map γY.inverseImage ≫ rL)) := by
        change HomotopyCategory.mk
          (((functorToposAlgebraicComparison hc₁ γY Y').app (op ⦋0⦌) vr).1.val) = _
        have hv := algebraicPrecomp_vertex ((ihom K).map γY.inverseImage) h1Alg vr
        rw [← hv]
        exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm
      have hRhs : (mapHomotopyCategory (fst _ _ ≫ (algebraicMorphisms _ Y').ι)).obj
          (HomotopyCategory.mk (v₁, v₂)) =
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Y').symm iY'.inverseImage) := by
        change HomotopyCategory.mk (functionSpaceVertexEquiv _ Y' iY'.inverseImage) = _
        rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨eqToIso hLhs.symm ≪≫ hm ≪≫ eqToIso hRhs⟩
    have h2 : AreHomotopic (diagonalFunctor K Y ≫ rL) q.inverseImage := by
      have hm := (mapHomotopyCategory (snd _ _ ≫ (algebraicMorphisms _ Y').ι)).mapIso er
      have hLhs : (mapHomotopyCategory (snd _ _ ≫ (algebraicMorphisms _ Y').ι)).obj
          ((mapHomotopyCategory (functorToposAlgebraicComparison hc₁ γY Y')).obj
            (HomotopyCategory.mk vr)) =
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Y').symm
            (diagonalFunctor K Y ≫ rL)) := by
        change HomotopyCategory.mk
          (((functorToposAlgebraicComparison hc₁ γY Y').app (op ⦋0⦌) vr).2.val) = _
        have hv := algebraicPrecomp_vertex (diagonalFunctor K Y) h2Alg vr
        rw [← hv]
        exact congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _).symm
      have hRhs : (mapHomotopyCategory (snd _ _ ≫ (algebraicMorphisms _ Y').ι)).obj
          (HomotopyCategory.mk (v₁, v₂)) =
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ Y').symm q.inverseImage) := by
        change HomotopyCategory.mk (functionSpaceVertexEquiv _ Y' q.inverseImage) = _
        rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨eqToIso hLhs.symm ≪≫ hm ≪≫ eqToIso hRhs⟩
    have hr_es : (mapHomotopyCategory r.inverseImage).EssSurj := ⟨fun y' ↦ by
      induction y' using HomotopyCategory.rec with
      | mk y' =>
        obtain ⟨A⟩ := iY'.adjunction.nonempty_adjunction
        obtain ⟨ff⟩ := hiY'_ff.ordinary
        let : (mapHomotopyCategory iY'.pushforward).Full := ff.full
        let : (mapHomotopyCategory iY'.pushforward).Faithful := ff.faithful
        have hcounit : IsIso (A.counit.app (HomotopyCategory.mk y')) := inferInstance
        let p0 := iY'.pushforward.app (op ⦋0⦌) y'
        obtain ⟨iso1⟩ := areHomotopic_app_iso h1 p0
        exact ⟨HomotopyCategory.mk (((ihom K).map γY.inverseImage).app (op ⦋0⦌) p0),
          ⟨iso1 ≪≫ @asIso _ _ _ _ _ hcounit⟩⟩⟩
    have hAdjEv := isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex q.targetTopos hk₀
    have hAdjComp := isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjEv hrAdj
    have hPush : AreHomotopic (r.pushforward ≫ evalAtVertex (ULift.up (opObjEquiv.symm c₁) :
        K _⦋0⦌) Y) q.pushforward :=
      (hAdjComp.of_areHomotopic_left h2).areHomotopic_rightAdjoint q.adjunction
    exact ⟨C, hCq, hCfin, c₁, hc₁, r, hr_es, hPush⟩

end

end HigherToposTheory.CellLikePullback
