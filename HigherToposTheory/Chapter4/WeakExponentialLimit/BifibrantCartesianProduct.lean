module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentCartesianProduct
public import HigherToposTheory.Chapter4.WeakExponentialLimit.Recognition
public import HigherToposTheory.Chapter5.DerivedQuillenSimplicialModels
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter4.BifibrantNerveSmallFullSubcategories
import Mathlib.AlgebraicTopology.ModelCategory.Transport
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Products
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.BifibrantCollageUniverse

/-!
# Coherent Cartesian products on the bifibrant nerve of a simplicial model category

We construct the coherent binary product `mul₀ : C₀ ⊗ C₀ ⟶ C₀` right adjoint
to the diagonal `lift (𝟙 C₀) (𝟙 C₀)` on `C₀ = modelBifibrantNerve N` for any
locally presentable simplicial model category `N`, and wire it together with
`CoherentCartesianProduct.lean`, `RealizedWeakExponential.lean`, and
`Recognition.lean` for HTT Proposition A.3.6.15.

Main results:
- `ModelWeakExponential.localized_of_rightProper`: in a right-proper model
  category with binary products and pullbacks, `ModelWeakExponential` implies
  `LocalizedWeakExponential` without fibrancy on `Y`.
- `exists_cartesianProduct_modelBifibrantNerve`: for any locally presentable
  simplicial model category `N`, there exists `mul₀ : C₀ ⊗ C₀ ⟶ C₀` with
  `IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀` on
  `C₀ = modelBifibrantNerve N`.
- `isHomotopyLimit_zCone_of_duggerPresentation` (plus fibrant-`Y` and
  right-proper corollaries): reduces the Dugger-presentation step of HTT
  Proposition A.3.6.15 down to Dugger density (`adj`, `HomotopicallySurjective`),
  pointwise right adjoints to `(- × a)` (Adjoint Functor Theorem, HTT 5.5.2.9),
  and `LocalizedWeakExponential`.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory HomotopicalAlgebra
  Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Right-proper model categories: `ModelWeakExponential → LocalizedWeakExponential` -/

section RightProperLocalized

variable {M : Type v} [Category.{w} M] [ModelCategory M]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem fibration_prod_snd (W Y' : M) [IsFibrant W] [HasBinaryProduct W Y'] :
    Fibration (Limits.prod.snd : W ⨯ Y' ⟶ Y') := by
  have hp : IsPullback (Limits.prod.fst : W ⨯ Y' ⟶ W) (Limits.prod.snd : W ⨯ Y' ⟶ Y')
      (terminal.from W) (terminal.from Y') :=
    { w := terminalIsTerminal.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ Limits.prod.lift s.fst s.snd)
        (fun s ↦ Limits.prod.lift_fst s.fst s.snd)
        (fun s ↦ Limits.prod.lift_snd s.fst s.snd)
        (fun s m h₁ h₂ ↦ Limits.prod.hom_ext
          (h₁.trans (Limits.prod.lift_fst s.fst s.snd).symm)
          (h₂.trans (Limits.prod.lift_snd s.fst s.snd).symm))⟩ }
  exact (fibration_iff _).2 ((fibrations M).of_isPullback hp (mem_fibrations (terminal.from W)))

/-- In a right-proper model category with binary products and pullbacks,
`ModelWeakExponential` implies `LocalizedWeakExponential` without any fibrancy
assumption on `Y`. -/
theorem ModelWeakExponential.localized_of_rightProper [IsRightProper M]
    [HasBinaryProducts M] [HasPullbacks M]
    {P Z Y X : M} {p : P ⟶ Z} {q : P ⟶ Y} {e : P ⟶ X}
    (h : ModelWeakExponential p q e) :
    LocalizedWeakExponential p q e := by
  refine h.localized_of_products fun W _ ↦ ?_
  let Y' := FibrantObject.HoCat.resolutionObj Y
  let iY : Y ⟶ Y' := FibrantObject.HoCat.iResolutionObj Y
  let π₂ : W ⨯ Y' ⟶ Y' := Limits.prod.snd
  let _ : Fibration π₂ := fibration_prod_snd W Y'
  let V := pullback π₂ iY
  let fstV : V ⟶ W ⨯ Y' := pullback.fst π₂ iY
  let b : V ⟶ Y := pullback.snd π₂ iY
  let a : V ⟶ W := fstV ≫ Limits.prod.fst
  have hp : IsPullback fstV b π₂ iY := IsPullback.of_hasPullback π₂ iY
  have hwV : WeakEquivalence fstV :=
    (isRightProper_iff M).1 ‹IsRightProper M› hp.flip inferInstance inferInstance
  have hprod : PresentsHomotopyProduct (Limits.prod.fst : W ⨯ Y' ⟶ W) π₂ :=
    fibrantProduct_isHomotopyProduct W Y'
  refine ⟨V, a, b, ?_⟩
  rw [presentsHomotopyProduct_iff] at hprod ⊢
  intro D
  let _ : IsIso ((Q[M]).map fstV) :=
    Localization.inverts (Q[M]) (weakEquivalences M) fstV (mem_weakEquivalences fstV)
  let _ : IsIso ((Q[M]).map iY) :=
    Localization.inverts (Q[M]) (weakEquivalences M) iY (mem_weakEquivalences iY)
  let src : (D ⟶ (Q[M]).obj V) ≃ (D ⟶ (Q[M]).obj (W ⨯ Y')) :=
    (Iso.refl D).homCongr (asIso ((Q[M]).map fstV))
  let tgtEquiv : ((D ⟶ (Q[M]).obj W) × (D ⟶ (Q[M]).obj Y')) ≃
      ((D ⟶ (Q[M]).obj W) × (D ⟶ (Q[M]).obj Y)) :=
    (Equiv.refl _).prodCongr ((Iso.refl D).homCongr (asIso ((Q[M]).map iY)).symm)
  have eq : (fun f : D ⟶ (Q[M]).obj V ↦ (f ≫ (Q[M]).map a, f ≫ (Q[M]).map b)) =
      tgtEquiv ∘ (fun g : D ⟶ (Q[M]).obj (W ⨯ Y') ↦
        (g ≫ (Q[M]).map Limits.prod.fst, g ≫ (Q[M]).map π₂)) ∘ src := by
    funext f
    apply Prod.ext
    · simp [src, tgtEquiv, a, Iso.homCongr_apply]
    · simp only [Function.comp_apply, src, tgtEquiv, Equiv.prodCongr_apply, Equiv.coe_refl,
        Prod.map_snd, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
        Iso.symm_hom, asIso_hom, asIso_inv]
      rw [Category.assoc, Category.assoc, ← (Q[M]).map_comp_assoc,
        show fstV ≫ π₂ = b ≫ iY from pullback.condition,
        (Q[M]).map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [eq]
  exact tgtEquiv.bijective.comp ((hprod D).comp src.bijective)

end RightProperLocalized

/-! ### 2. Conjugating a quasicategory adjunction by isomorphisms -/

section ConjugateAdjunction

private def conjugateQuasicategoryAdjunction {C₀ C₁ D₀ D₁ : SSet.{u}}
    (A : QuasicategoryAdjunction C₁ D₁) (eC : C₀ ≅ C₁) (eD : D₀ ≅ D₁) :
    QuasicategoryAdjunction C₀ D₀ where
  total := A.total
  projection := A.projection
  source := eC.hom ≫ A.source
  target := eD.hom ≫ A.target
  sourceEquivalence :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso eC.hom) A.sourceEquivalence
  targetEquivalence :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso eD.hom) A.targetEquivalence
  sourceQuasicategory := quasicategory_of_iso eC A.sourceQuasicategory
  targetQuasicategory := quasicategory_of_iso eD A.targetQuasicategory
  cartesian := A.cartesian
  cocartesian := A.cocartesian

private theorem isQuasicategoryLeftAdjoint_conjugate {C₀ C₁ D₀ D₁ : SSet.{u}}
    {f₁ : C₁ ⟶ D₁} {g₁ : D₁ ⟶ C₁}
    (A : QuasicategoryAdjunction C₁ D₁)
    (hf : A.IsAssociatedLeft f₁) (hg : A.IsAssociatedRight g₁)
    (eC : C₀ ≅ C₁) (eD : D₀ ≅ D₁) :
    IsQuasicategoryLeftAdjoint (eC.hom ≫ f₁ ≫ eD.inv) (eD.hom ≫ g₁ ≫ eC.inv) := by
  let A₀ := conjugateQuasicategoryAdjunction A eC eD
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨A₀, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine
      { hom := (eC.hom ▷ Δ[1]) ≫ F.hom
        over := by
          change ((eC.hom ▷ Δ[1]) ≫ F.hom) ≫ A.projection = _
          rw [Category.assoc, F.over, CartesianMonoidalCategory.whiskerRight_snd]
        atSource := by
          have h : IntervalCorrespondence.intervalFace C₀ 0 ≫ (eC.hom ▷ Δ[1]) =
              eC.hom ≫ IntervalCorrespondence.intervalFace C₁ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h, Category.assoc, F.atSource]
          change eC.hom ≫ A.source ≫ pullback.fst _ _ = (eC.hom ≫ A.source) ≫ pullback.fst _ _
          rw [Category.assoc]
        atTarget := by
          have h : IntervalCorrespondence.intervalFace C₀ 1 ≫ (eC.hom ▷ Δ[1]) =
              eC.hom ≫ IntervalCorrespondence.intervalFace C₁ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h, Category.assoc, F.atTarget]
          change eC.hom ≫ f₁ ≫ A.target ≫ pullback.fst _ _ =
            (eC.hom ≫ f₁ ≫ eD.inv) ≫ (eD.hom ≫ A.target) ≫ pullback.fst _ _
          simp only [Category.assoc, Iso.inv_hom_id_assoc] }
  · intro x
    rw [← Category.assoc, intervalEdge_map]
    exact hF (eC.hom.app (op ⦋0⦌) x)
  · refine
      { hom := (eD.hom ▷ Δ[1]) ≫ G.hom
        over := by
          change ((eD.hom ▷ Δ[1]) ≫ G.hom) ≫ A.projection = _
          rw [Category.assoc, G.over, CartesianMonoidalCategory.whiskerRight_snd]
        atSource := by
          have h : IntervalCorrespondence.intervalFace D₀ 0 ≫ (eD.hom ▷ Δ[1]) =
              eD.hom ≫ IntervalCorrespondence.intervalFace D₁ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h, Category.assoc, G.atSource]
          change eD.hom ≫ g₁ ≫ A.source ≫ pullback.fst _ _ =
            (eD.hom ≫ g₁ ≫ eC.inv) ≫ (eC.hom ≫ A.source) ≫ pullback.fst _ _
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        atTarget := by
          have h : IntervalCorrespondence.intervalFace D₀ 1 ≫ (eD.hom ▷ Δ[1]) =
              eD.hom ≫ IntervalCorrespondence.intervalFace D₁ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h, Category.assoc, G.atTarget]
          change eD.hom ≫ A.target ≫ pullback.fst _ _ = (eD.hom ≫ A.target) ≫ pullback.fst _ _
          rw [Category.assoc] }
  · intro y
    rw [← Category.assoc, intervalEdge_map]
    exact hG (eD.hom.app (op ⦋0⦌) y)

end ConjugateAdjunction

/-! ### 3. Product simplicial model category `ProdModel N` and diagonal adjunction -/

section BifibrantProduct

/-- Wrapper for the product of a simplicial model category `N` with itself,
avoiding typeclass diamonds with `N × N`. -/
private structure ProdModel (N : Type (u + 1)) where
  fst : N
  snd : N

private structure ProdModel.Hom {N : Type (u + 1)} [Category.{u} N] (x y : ProdModel N) where
  fst : x.fst ⟶ y.fst
  snd : x.snd ⟶ y.snd

private theorem ProdModel.Hom.ext {N : Type (u + 1)} [Category.{u} N] {x y : ProdModel N}
    {f g : ProdModel.Hom x y} (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g := by
  cases f; cases g; congr

private instance prodModelCategory (N : Type (u + 1)) [Category.{u} N] :
    Category.{u} (ProdModel N) where
  Hom := ProdModel.Hom
  id x := ⟨𝟙 x.fst, 𝟙 x.snd⟩
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd⟩
  id_comp _ := ProdModel.Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := ProdModel.Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := ProdModel.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

private instance prodModelEnriched (N : Type (u + 1)) [EnrichedCategory SSet.{u} N] :
    EnrichedCategory SSet.{u} (ProdModel N) where
  Hom x y := (x.fst ⟶[SSet.{u}] y.fst) ⊗ (x.snd ⟶[SSet.{u}] y.snd)
  id x := lift (eId SSet.{u} x.fst) (eId SSet.{u} x.snd)
  comp x y z :=
    lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} x.fst y.fst z.fst)
      ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} x.snd y.snd z.snd)
  id_comp x y := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro p; apply Prod.ext
    · exact congr($(e_id_comp SSet.{u} x.fst y.fst).app n p.1)
    · exact congr($(e_id_comp SSet.{u} x.snd y.snd).app n p.2)
  comp_id x y := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro p; apply Prod.ext
    · exact congr($(e_comp_id SSet.{u} x.fst y.fst).app n p.1)
    · exact congr($(e_comp_id SSet.{u} x.snd y.snd).app n p.2)
  assoc w x y z := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro p; apply Prod.ext
    · exact congr($(e_assoc SSet.{u} w.fst x.fst y.fst z.fst).app n (p.1.1, p.2.1.1, p.2.2.1))
    · exact congr($(e_assoc SSet.{u} w.snd x.snd y.snd z.snd).app n (p.1.2, p.2.1.2, p.2.2.2))

private instance prodModelEnrichedOrdinary (N : Type (u + 1)) [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] :
    EnrichedOrdinaryCategory SSet.{u} (ProdModel N) where
  homEquiv {x y} :=
    { toFun := fun f ↦ lift (eHomEquiv SSet.{u} f.fst) (eHomEquiv SSet.{u} f.snd)
      invFun := fun u ↦ ⟨(eHomEquiv SSet.{u}).symm (u ≫ fst _ _),
        (eHomEquiv SSet.{u}).symm (u ≫ snd _ _)⟩
      left_inv := fun f ↦ by
        apply ProdModel.Hom.ext <;> simp
      right_inv := fun u ↦ by
        apply CartesianMonoidalCategory.hom_ext <;> simp }
  homEquiv_id x := by
    change lift (eHomEquiv SSet.{u} (𝟙 x.fst)) (eHomEquiv SSet.{u} (𝟙 x.snd)) =
      lift (eId SSet.{u} x.fst) (eId SSet.{u} x.snd)
    rw [eHomEquiv_id, eHomEquiv_id]
  homEquiv_comp f g := by
    apply CartesianMonoidalCategory.hom_ext
    · change lift (eHomEquiv SSet.{u} (f.fst ≫ g.fst)) (eHomEquiv SSet.{u} (f.snd ≫ g.snd)) ≫ fst _ _ =
        (λ_ (𝟙_ SSet.{u})).inv ≫
          (lift (eHomEquiv SSet.{u} f.fst) (eHomEquiv SSet.{u} f.snd) ⊗ₘ
            lift (eHomEquiv SSet.{u} g.fst) (eHomEquiv SSet.{u} g.snd)) ≫
          lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
            ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _) ≫ fst _ _
      rw [lift_fst, lift_fst, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        lift_fst, lift_fst, eHomEquiv_comp]
    · change lift (eHomEquiv SSet.{u} (f.fst ≫ g.fst)) (eHomEquiv SSet.{u} (f.snd ≫ g.snd)) ≫ snd _ _ =
        (λ_ (𝟙_ SSet.{u})).inv ≫
          (lift (eHomEquiv SSet.{u} f.fst) (eHomEquiv SSet.{u} f.snd) ⊗ₘ
            lift (eHomEquiv SSet.{u} g.fst) (eHomEquiv SSet.{u} g.snd)) ≫
          lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
            ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _) ≫ snd _ _
      rw [lift_snd, lift_snd, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        lift_snd, lift_snd, eHomEquiv_comp]

@[instance_reducible]
private def prodModelCofibrations (N : Type (u + 1)) [Category.{u} N] [ModelCategory N] :
    CategoryWithCofibrations (ProdModel N) where
  cofibrations := fun _ _ f ↦ cofibrations N f.fst ∧ cofibrations N f.snd

@[instance_reducible]
private def prodModelFibrations (N : Type (u + 1)) [Category.{u} N] [ModelCategory N] :
    CategoryWithFibrations (ProdModel N) where
  fibrations := fun _ _ f ↦ fibrations N f.fst ∧ fibrations N f.snd

@[instance_reducible]
private def prodModelWeakEquivalences (N : Type (u + 1)) [Category.{u} N] [ModelCategory N] :
    CategoryWithWeakEquivalences (ProdModel N) where
  weakEquivalences := fun _ _ f ↦ weakEquivalences N f.fst ∧ weakEquivalences N f.snd

private def prodModelFst (N : Type (u + 1)) [Category.{u} N] : ProdModel N ⥤ N where
  obj x := x.fst
  map f := f.fst

private def prodModelSnd (N : Type (u + 1)) [Category.{u} N] : ProdModel N ⥤ N where
  obj x := x.snd
  map f := f.snd

private theorem prodModel_hasLimitsOfShape (N : Type (u + 1)) [Category.{u} N]
    (J : Type) [Category.{0} J] [HasLimitsOfShape J N] :
    HasLimitsOfShape J (ProdModel N) where
  has_limit F :=
    ⟨⟨{ pt := ⟨limit (F ⋙ prodModelFst N), limit (F ⋙ prodModelSnd N)⟩
        π :=
          { app := fun j ↦ ⟨limit.π (F ⋙ prodModelFst N) j, limit.π (F ⋙ prodModelSnd N) j⟩
            naturality := fun _ _ f ↦ ProdModel.Hom.ext
              ((Category.id_comp _).trans (limit.w (F ⋙ prodModelFst N) f).symm)
              ((Category.id_comp _).trans (limit.w (F ⋙ prodModelSnd N) f).symm) } },
      { lift := fun s ↦
          ⟨limit.lift (F ⋙ prodModelFst N) ((prodModelFst N).mapCone s),
           limit.lift (F ⋙ prodModelSnd N) ((prodModelSnd N).mapCone s)⟩
        fac := fun s j ↦ ProdModel.Hom.ext
          (limit.lift_π ((prodModelFst N).mapCone s) j)
          (limit.lift_π ((prodModelSnd N).mapCone s) j)
        uniq := fun s _ hm ↦ ProdModel.Hom.ext
          (limit.hom_ext fun j ↦ (congrArg ProdModel.Hom.fst (hm j)).trans
            (limit.lift_π ((prodModelFst N).mapCone s) j).symm)
          (limit.hom_ext fun j ↦ (congrArg ProdModel.Hom.snd (hm j)).trans
            (limit.lift_π ((prodModelSnd N).mapCone s) j).symm) }⟩⟩

private theorem prodModel_hasColimitsOfShape (N : Type (u + 1)) [Category.{u} N]
    (J : Type) [Category.{0} J] [HasColimitsOfShape J N] :
    HasColimitsOfShape J (ProdModel N) where
  has_colimit F :=
    ⟨⟨{ pt := ⟨colimit (F ⋙ prodModelFst N), colimit (F ⋙ prodModelSnd N)⟩
        ι :=
          { app := fun j ↦ ⟨colimit.ι (F ⋙ prodModelFst N) j, colimit.ι (F ⋙ prodModelSnd N) j⟩
            naturality := fun _ _ f ↦ ProdModel.Hom.ext
              ((colimit.w (F ⋙ prodModelFst N) f).trans (Category.comp_id _).symm)
              ((colimit.w (F ⋙ prodModelSnd N) f).trans (Category.comp_id _).symm) } },
      { desc := fun s ↦
          ⟨colimit.desc (F ⋙ prodModelFst N) ((prodModelFst N).mapCocone s),
           colimit.desc (F ⋙ prodModelSnd N) ((prodModelSnd N).mapCocone s)⟩
        fac := fun s j ↦ ProdModel.Hom.ext
          (colimit.ι_desc ((prodModelFst N).mapCocone s) j)
          (colimit.ι_desc ((prodModelSnd N).mapCocone s) j)
        uniq := fun s _ hm ↦ ProdModel.Hom.ext
          (colimit.hom_ext fun j ↦ (congrArg ProdModel.Hom.fst (hm j)).trans
            (colimit.ι_desc ((prodModelFst N).mapCocone s) j).symm)
          (colimit.hom_ext fun j ↦ (congrArg ProdModel.Hom.snd (hm j)).trans
            (colimit.ι_desc ((prodModelSnd N).mapCocone s) j).symm) }⟩⟩

private theorem prodModel_lifting {N : Type (u + 1)} [Category.{u} N]
    {A B X Y : ProdModel N} (i : A ⟶ B) (p : X ⟶ Y)
    [HasLiftingProperty i.fst p.fst] [HasLiftingProperty i.snd p.snd] :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    have sq1 : CommSq f.fst i.fst p.fst g.fst := ⟨congrArg ProdModel.Hom.fst sq.w⟩
    have sq2 : CommSq f.snd i.snd p.snd g.snd := ⟨congrArg ProdModel.Hom.snd sq.w⟩
    obtain ⟨l1⟩ := (HasLiftingProperty.sq_hasLift sq1).exists_lift
    obtain ⟨l2⟩ := (HasLiftingProperty.sq_hasLift sq2).exists_lift
    exact CommSq.HasLift.mk' ⟨⟨l1.l, l2.l⟩, ProdModel.Hom.ext l1.fac_left l2.fac_left,
      ProdModel.Hom.ext l1.fac_right l2.fac_right⟩

private instance prodModelCategoryModel (N : Type (u + 1)) [Category.{u} N] [ModelCategory N] :
    ModelCategory (ProdModel N) where
  categoryWithCofibrations := prodModelCofibrations N
  categoryWithFibrations := prodModelFibrations N
  categoryWithWeakEquivalences := prodModelWeakEquivalences N
  cm1a :=
    { out := fun J _ _ ↦ prodModel_hasLimitsOfShape N J }
  cm1b :=
    { out := fun J _ _ ↦ prodModel_hasColimitsOfShape N J }
  cm2 :=
    { comp_mem := fun f g hf hg ↦
        ⟨(weakEquivalences N).comp_mem f.fst g.fst hf.1 hg.1,
         (weakEquivalences N).comp_mem f.snd g.snd hf.2 hg.2⟩
      of_postcomp := fun f g hg hfg ↦
        ⟨(weakEquivalences N).of_postcomp f.fst g.fst hg.1 hfg.1,
         (weakEquivalences N).of_postcomp f.snd g.snd hg.2 hfg.2⟩
      of_precomp := fun f g hf hfg ↦
        ⟨(weakEquivalences N).of_precomp f.fst g.fst hf.1 hfg.1,
         (weakEquivalences N).of_precomp f.snd g.snd hf.2 hfg.2⟩ }
  cm3a :=
    { of_retract := fun {X Y Z W f g} r hg ↦
        ⟨(weakEquivalences N).of_retract
          { i := Arrow.homMk r.i.left.fst r.i.right.fst (congrArg ProdModel.Hom.fst r.i.w)
            r := Arrow.homMk r.r.left.fst r.r.right.fst (congrArg ProdModel.Hom.fst r.r.w)
            retract := Arrow.hom_ext _ _ (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.left.fst) r.retract)
              (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.right.fst) r.retract) } hg.1,
         (weakEquivalences N).of_retract
          { i := Arrow.homMk r.i.left.snd r.i.right.snd (congrArg ProdModel.Hom.snd r.i.w)
            r := Arrow.homMk r.r.left.snd r.r.right.snd (congrArg ProdModel.Hom.snd r.r.w)
            retract := Arrow.hom_ext _ _ (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.left.snd) r.retract)
              (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.right.snd) r.retract) } hg.2⟩ }
  cm3b :=
    { of_retract := fun {X Y Z W f g} r hg ↦
        ⟨(fibrations N).of_retract
          { i := Arrow.homMk r.i.left.fst r.i.right.fst (congrArg ProdModel.Hom.fst r.i.w)
            r := Arrow.homMk r.r.left.fst r.r.right.fst (congrArg ProdModel.Hom.fst r.r.w)
            retract := Arrow.hom_ext _ _ (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.left.fst) r.retract)
              (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.right.fst) r.retract) } hg.1,
         (fibrations N).of_retract
          { i := Arrow.homMk r.i.left.snd r.i.right.snd (congrArg ProdModel.Hom.snd r.i.w)
            r := Arrow.homMk r.r.left.snd r.r.right.snd (congrArg ProdModel.Hom.snd r.r.w)
            retract := Arrow.hom_ext _ _ (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.left.snd) r.retract)
              (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.right.snd) r.retract) } hg.2⟩ }
  cm3c :=
    { of_retract := fun {X Y Z W f g} r hg ↦
        ⟨(cofibrations N).of_retract
          { i := Arrow.homMk r.i.left.fst r.i.right.fst (congrArg ProdModel.Hom.fst r.i.w)
            r := Arrow.homMk r.r.left.fst r.r.right.fst (congrArg ProdModel.Hom.fst r.r.w)
            retract := Arrow.hom_ext _ _ (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.left.fst) r.retract)
              (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.right.fst) r.retract) } hg.1,
         (cofibrations N).of_retract
          { i := Arrow.homMk r.i.left.snd r.i.right.snd (congrArg ProdModel.Hom.snd r.i.w)
            r := Arrow.homMk r.r.left.snd r.r.right.snd (congrArg ProdModel.Hom.snd r.r.w)
            retract := Arrow.hom_ext _ _ (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.left.snd) r.retract)
              (congrArg (fun k : Arrow.mk f ⟶ Arrow.mk f ↦ k.right.snd) r.retract) } hg.2⟩ }
  cm4a := fun i p hi hwi hp ↦ by
    let : Cofibration i.fst := (cofibration_iff _).2 hi.1.1
    let : Cofibration i.snd := (cofibration_iff _).2 hi.1.2
    let : WeakEquivalence i.fst := (weakEquivalence_iff _).2 hwi.1.1
    let : WeakEquivalence i.snd := (weakEquivalence_iff _).2 hwi.1.2
    let : Fibration p.fst := (fibration_iff _).2 hp.1.1
    let : Fibration p.snd := (fibration_iff _).2 hp.1.2
    exact prodModel_lifting i p
  cm4b := fun i p hi hp hwp ↦ by
    let : Cofibration i.fst := (cofibration_iff _).2 hi.1.1
    let : Cofibration i.snd := (cofibration_iff _).2 hi.1.2
    let : Fibration p.fst := (fibration_iff _).2 hp.1.1
    let : Fibration p.snd := (fibration_iff _).2 hp.1.2
    let : WeakEquivalence p.fst := (weakEquivalence_iff _).2 hwp.1.1
    let : WeakEquivalence p.snd := (weakEquivalence_iff _).2 hwp.1.2
    exact prodModel_lifting i p
  cm5a :=
    { nonempty_mapFactorizationData := fun f ↦ by
        obtain ⟨d1⟩ := HasFactorization.nonempty_mapFactorizationData
          (W₁ := trivialCofibrations N) (W₂ := fibrations N) f.fst
        obtain ⟨d2⟩ := HasFactorization.nonempty_mapFactorizationData
          (W₁ := trivialCofibrations N) (W₂ := fibrations N) f.snd
        exact ⟨{ Z := ⟨d1.Z, d2.Z⟩
                 i := ⟨d1.i, d2.i⟩
                 p := ⟨d1.p, d2.p⟩
                 fac := ProdModel.Hom.ext d1.fac d2.fac
                 hi := ⟨⟨d1.hi.1, d2.hi.1⟩, ⟨d1.hi.2, d2.hi.2⟩⟩
                 hp := ⟨d1.hp, d2.hp⟩ }⟩ }
  cm5b :=
    { nonempty_mapFactorizationData := fun f ↦ by
        obtain ⟨d1⟩ := HasFactorization.nonempty_mapFactorizationData
          (W₁ := cofibrations N) (W₂ := trivialFibrations N) f.fst
        obtain ⟨d2⟩ := HasFactorization.nonempty_mapFactorizationData
          (W₁ := cofibrations N) (W₂ := trivialFibrations N) f.snd
        exact ⟨{ Z := ⟨d1.Z, d2.Z⟩
                 i := ⟨d1.i, d2.i⟩
                 p := ⟨d1.p, d2.p⟩
                 fac := ProdModel.Hom.ext d1.fac d2.fac
                 hi := ⟨d1.hi, d2.hi⟩
                 hp := ⟨⟨d1.hp.1, d2.hp.1⟩, ⟨d1.hp.2, d2.hp.2⟩⟩ }⟩ }

/-- Transport a `ModelCategory` structure from an enriched ordinary category `E`
to `ForgetEnrichment SSet.{u} E` along `ForgetEnrichment.equiv SSet.{u}`. -/
@[instance_reducible]
private def forgetModelCategory (E : Type (u + 1)) [Category.{u} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{u} E] : ModelCategory (ForgetEnrichment SSet.{u} E) := by
  let e : ForgetEnrichment SSet.{u} E ≌ E := ForgetEnrichment.equiv SSet.{u}
  letI : CategoryWithCofibrations (ForgetEnrichment SSet.{u} E) :=
    ⟨(cofibrations E).inverseImage e.functor⟩
  letI : CategoryWithFibrations (ForgetEnrichment SSet.{u} E) :=
    ⟨(fibrations E).inverseImage e.functor⟩
  letI : CategoryWithWeakEquivalences (ForgetEnrichment SSet.{u} E) :=
    ⟨(weakEquivalences E).inverseImage e.functor⟩
  exact ModelCategory.transport e rfl rfl rfl

private theorem forgetModel_cofibration_iff {E : Type (u + 1)} [Category.{u} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{u} E] {a b : ForgetEnrichment SSet.{u} E} (f : a ⟶ b) :
    letI := forgetModelCategory E
    Cofibration f ↔ Cofibration ((ForgetEnrichment.equiv SSet.{u} (D := E)).functor.map f) := by
  let := forgetModelCategory E
  rw [cofibration_iff, cofibration_iff]
  rfl

private theorem forgetModel_fibration_iff {E : Type (u + 1)} [Category.{u} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{u} E] {a b : ForgetEnrichment SSet.{u} E} (f : a ⟶ b) :
    letI := forgetModelCategory E
    Fibration f ↔ Fibration ((ForgetEnrichment.equiv SSet.{u} (D := E)).functor.map f) := by
  let := forgetModelCategory E
  rw [fibration_iff, fibration_iff]
  rfl

private theorem forgetModel_weakEquivalence_iff {E : Type (u + 1)} [Category.{u} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{u} E] {a b : ForgetEnrichment SSet.{u} E} (f : a ⟶ b) :
    letI := forgetModelCategory E
    WeakEquivalence f ↔
      WeakEquivalence ((ForgetEnrichment.equiv SSet.{u} (D := E)).functor.map f) := by
  let := forgetModelCategory E
  rw [weakEquivalence_iff, weakEquivalence_iff]
  rfl

private theorem forgetModel_isCofibrant_iff {E : Type (u + 1)} [Category.{u} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{u} E] (x : E) :
    letI := forgetModelCategory E
    IsCofibrant (ForgetEnrichment.of SSet.{u} x) ↔ IsCofibrant x := by
  let := forgetModelCategory E
  let e : ForgetEnrichment SSet.{u} E ≌ E := ForgetEnrichment.equiv SSet.{u}
  have hInit : IsInitial (e.functor.obj (⊥_ (ForgetEnrichment SSet.{u} E))) :=
    initialIsInitial.isInitialObj e.functor _
  rw [isCofibrant_iff, forgetModel_cofibration_iff]
  exact (isCofibrant_iff_of_isInitial (e.functor.map (initial.to (ForgetEnrichment.of SSet.{u} x))) hInit).symm

private theorem forgetModel_isFibrant_iff {E : Type (u + 1)} [Category.{u} E] [ModelCategory E]
    [EnrichedOrdinaryCategory SSet.{u} E] (x : E) :
    letI := forgetModelCategory E
    IsFibrant (ForgetEnrichment.of SSet.{u} x) ↔ IsFibrant x := by
  let := forgetModelCategory E
  let e : ForgetEnrichment SSet.{u} E ≌ E := ForgetEnrichment.equiv SSet.{u}
  have hTerm : IsTerminal (e.functor.obj (⊤_ (ForgetEnrichment SSet.{u} E))) :=
    terminalIsTerminal.isTerminalObj e.functor _
  rw [isFibrant_iff, forgetModel_fibration_iff]
  exact (isFibrant_iff_of_isTerminal (e.functor.map (terminal.from (ForgetEnrichment.of SSet.{u} x))) hTerm).symm

private theorem prodModel_isCofibrant_iff {N : Type (u + 1)} [Category.{u} N] [ModelCategory N]
    (x : ProdModel N) :
    IsCofibrant x ↔ IsCofibrant x.fst ∧ IsCofibrant x.snd := by
  have hInit : IsInitial (⟨⊥_ N, ⊥_ N⟩ : ProdModel N) :=
    IsInitial.ofUniqueHom (fun y ↦ ⟨initial.to y.fst, initial.to y.snd⟩)
      (fun y m ↦ ProdModel.Hom.ext (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _))
  have hEq : hInit.to x = ⟨initial.to x.fst, initial.to x.snd⟩ := hInit.hom_ext _ _
  rw [isCofibrant_iff_of_isInitial (hInit.to x) hInit, hEq, cofibration_iff]
  change (cofibrations N (initial.to x.fst) ∧ cofibrations N (initial.to x.snd)) ↔ _
  rw [← cofibration_iff, ← cofibration_iff, isCofibrant_iff, isCofibrant_iff]

private theorem prodModel_isFibrant_iff {N : Type (u + 1)} [Category.{u} N] [ModelCategory N]
    (x : ProdModel N) :
    IsFibrant x ↔ IsFibrant x.fst ∧ IsFibrant x.snd := by
  have hTerm : IsTerminal (⟨⊤_ N, ⊤_ N⟩ : ProdModel N) :=
    IsTerminal.ofUniqueHom (fun y ↦ ⟨terminal.from y.fst, terminal.from y.snd⟩)
      (fun y m ↦ ProdModel.Hom.ext (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _))
  have hEq : hTerm.from x = ⟨terminal.from x.fst, terminal.from x.snd⟩ := hTerm.hom_ext _ _
  rw [isFibrant_iff_of_isTerminal (hTerm.from x) hTerm, hEq, fibration_iff]
  change (fibrations N (terminal.from x.fst) ∧ fibrations N (terminal.from x.snd)) ↔ _
  rw [← fibration_iff, ← fibration_iff, isFibrant_iff, isFibrant_iff]

private theorem rlp_tensorHom {P : MorphismProperty SSet.{u}} {A B X Y : SSet.{u}}
    {f : A ⟶ B} {g : X ⟶ Y} (hf : P.rlp f) (hg : P.rlp g) :
    P.rlp (f ⊗ₘ g) := by
  intro U V j hj
  have h1 : HasLiftingProperty j f := hf j hj
  have h2 : HasLiftingProperty j g := hg j hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq1 : CommSq (t ≫ fst A X) j f (b ≫ fst B Y) :=
    ⟨by rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, sq.w, Category.assoc]⟩
  have sq2 : CommSq (t ≫ snd A X) j g (b ≫ snd B Y) :=
    ⟨by rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l1⟩ := (HasLiftingProperty.sq_hasLift sq1).exists_lift
  obtain ⟨l2⟩ := (HasLiftingProperty.sq_hasLift sq2).exists_lift
  refine CommSq.HasLift.mk' ⟨lift l1.l l2.l, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, l1.fac_left]
    · rw [Category.assoc, lift_snd, l2.fac_left]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, l1.fac_right]
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, l2.fac_right]

private theorem fibration_tensorHom {A B X Y : SSet.{u}} {f : A ⟶ B} {g : X ⟶ Y}
    [Fibration f] [Fibration g] : Fibration (f ⊗ₘ g) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (rlp_tensorHom ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

/-- Transport `HomAxioms.{u, u + 1} N` from `T : SimplicialTensorCotensor (C := N)` and
`hT : T.IsModelCompatible`. -/
private def homAxiomsOfSimplicialModel {N : Type (u + 1)} [Category.{u} N] [ModelCategory N]
    [EnrichedOrdinaryCategory SSet.{u} N]
    (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible) :
    letI := forgetModelCategory N
    HomAxioms.{u, u + 1} N := by
  letI := forgetModelCategory N
  let e : ForgetEnrichment SSet.{u} N ≌ N := ForgetEnrichment.equiv SSet.{u}
  refine
    { homTerminal := fun a ↦ by
        let tN : IsTerminal (e.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N))) :=
          terminalIsTerminal.isTerminalObj e.functor _
        let iso : (⊤_ N) ≅ e.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)) :=
          terminalIsTerminal.uniqueUpToIso tN
        let hTerm : IsTerminal ((ForgetEnrichment.to SSet.{u} a) ⟶[SSet.{u}] (⊤_ N)) := by
          let eqv (K : SSet.{u}) :
              (K ⟶ ((ForgetEnrichment.to SSet.{u} a) ⟶[SSet.{u}] (⊤_ N))) ≃
                ((T.tensor.obj (ForgetEnrichment.to SSet.{u} a)).obj K ⟶ (⊤_ N)) :=
            (T.tensorHom.adj _).homEquiv K _ |>.symm
          refine IsTerminal.ofUniqueHom (fun K ↦ (eqv K).symm (terminal.from _)) ?_
          intro K f
          apply (eqv K).injective
          rw [Equiv.apply_symm_apply]
          exact terminalIsTerminal.hom_ext _ _
        exact hTerm.ofIso (((eHomFunctor SSet.{u} N).obj (op _)).mapIso iso)
      initialHom := fun b ↦ by
        let iN : IsInitial (e.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) :=
          initialIsInitial.isInitialObj e.functor _
        let iso : e.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N)) ≅ (⊥_ N) :=
          iN.uniqueUpToIso initialIsInitial
        let hInit : IsTerminal ((⊥_ N) ⟶[SSet.{u}] ForgetEnrichment.to SSet.{u} b) := by
          let eqv (K : SSet.{u}) :
              (K ⟶ ((⊥_ N) ⟶[SSet.{u}] ForgetEnrichment.to SSet.{u} b)) ≃
                ((⊥_ N) ⟶ (T.cotensor.obj (op K)).obj (ForgetEnrichment.to SSet.{u} b)) :=
            (T.tensorHom.adj _).homEquiv K _ |>.symm.trans ((T.tensorCotensor.adj K).homEquiv _ _)
          refine IsTerminal.ofUniqueHom (fun K ↦ (eqv K).symm (initial.to _)) ?_
          intro K f
          apply (eqv K).injective
          rw [Equiv.apply_symm_apply]
          exact initialIsInitial.hom_ext _ _
        exact hInit.ofIso (((eHomFunctor SSet.{u} N).flip.obj _).mapIso iso.op)
      gap := fun {A B X Y} i p hi hp ↦ by
        let i₀ := e.functor.map i
        let p₀ := e.functor.map p
        let : Cofibration i₀ := (forgetModel_cofibration_iff i).1 hi
        let : Fibration p₀ := (forgetModel_fibration_iff p).1 hp
        have hgap : Fibration (SimplicialTensorCotensor.mappingComparison.{u, u, u + 1} i₀ p₀) ∧
            ((WeakEquivalence i₀ ∨ WeakEquivalence p₀) →
              (monomorphisms SSet.{u}).rlp
                (SimplicialTensorCotensor.mappingComparison.{u, u, u + 1} i₀ p₀)) := by
          refine ⟨(SSet.modelCategoryQuillen.fibration_iff _).2 ?_, ?_⟩
          · intro K L j hj
            have ho : anodyneExtensions j := by
              rw [anodyneExtensions_eq_llp_rlp]
              exact le_llp_rlp _ _ hj
            have hm : Mono j :=
              ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 ho).1
            have hq := hT.2 i₀ j inferInstance hm (Or.inr ho)
            let : Cofibration (T.pushoutProduct i₀ j) := (HomotopicalAlgebra.cofibration_iff _).2 hq.1
            let : WeakEquivalence (T.pushoutProduct i₀ j) := (weakEquivalence_iff _).2 hq.2
            exact (T.hasLiftingProperty_mappingComparison i₀ j p₀).1 inferInstance
          · intro htriv K L j hj
            let : Mono j := hj
            apply (T.hasLiftingProperty_mappingComparison i₀ j p₀).1
            rcases htriv with hi' | hp'
            · have hq := hT.2 i₀ j inferInstance inferInstance (Or.inl hi')
              let : Cofibration (T.pushoutProduct i₀ j) := (HomotopicalAlgebra.cofibration_iff _).2 hq.1
              let : WeakEquivalence (T.pushoutProduct i₀ j) := (weakEquivalence_iff _).2 hq.2
              infer_instance
            · let := hT.1 i₀ j inferInstance inferInstance
              let := hp'
              infer_instance
        have hwl : ∀ Z : ForgetEnrichment SSet.{u} N,
            eHomWhiskerLeft SSet.{u} Z p =
              eHomWhiskerLeft SSet.{u} (ForgetEnrichment.to SSet.{u} Z) p₀ := fun Z ↦ by
          unfold eHomWhiskerLeft
          have hpEq : ForgetEnrichment.homTo SSet.{u} p = eHomEquiv (C := N) SSet.{u} p₀ :=
            (Equiv.apply_symm_apply (eHomEquiv (C := N) SSet.{u})
              (ForgetEnrichment.homTo SSet.{u} p)).symm
          exact congrArg (fun u ↦ (ρ_ _).inv ≫ (_ ◁ u) ≫ eComp SSet.{u} _ _ _) hpEq
        have hwr : ∀ Z : ForgetEnrichment SSet.{u} N,
            eHomWhiskerRight SSet.{u} i Z =
              eHomWhiskerRight SSet.{u} i₀ (ForgetEnrichment.to SSet.{u} Z) := fun Z ↦ by
          unfold eHomWhiskerRight
          have hiEq : ForgetEnrichment.homTo SSet.{u} i = eHomEquiv (C := N) SSet.{u} i₀ :=
            (Equiv.apply_symm_apply (eHomEquiv (C := N) SSet.{u})
              (ForgetEnrichment.homTo SSet.{u} i)).symm
          exact congrArg (fun u ↦ (λ_ _).inv ≫ (u ▷ _) ≫ eComp SSet.{u} _ _ _) hiEq
        let arrowIso : Arrow.mk (homGap.{u, u + 1} N i p) ≅
            Arrow.mk (SimplicialTensorCotensor.mappingComparison.{u, u, u + 1} i₀ p₀) :=
          Arrow.isoMk (Iso.refl _) (pullback.congrHom (hwl A) (hwr Y)) (by
            rw [Iso.refl_hom, Category.id_comp]
            apply pullback.hom_ext
            · change _ = homGap.{u, u + 1} N i p ≫
                (pullback.congrHom (hwl A) (hwr Y)).hom ≫ pullback.fst _ _
              rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
              dsimp only [Arrow.mk_hom, SimplicialTensorCotensor.mappingComparison,
                Functor.PullbackObjObj.ofHasPullback, homGap]
              rw [pullback.lift_fst, pullback.lift_fst]
              exact (hwr X).symm
            · change _ = homGap.{u, u + 1} N i p ≫
                (pullback.congrHom (hwl A) (hwr Y)).hom ≫ pullback.snd _ _
              rw [pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
              dsimp only [Arrow.mk_hom, SimplicialTensorCotensor.mappingComparison,
                Functor.PullbackObjObj.ofHasPullback, homGap]
              rw [pullback.lift_snd, pullback.lift_snd]
              exact (hwl B).symm)
        refine ⟨(SSet.modelCategoryQuillen.fibration_iff _).2 fun K L j hj ↦
          (HasLiftingProperty.iff_of_arrow_iso_right j arrowIso).2
            ((SSet.modelCategoryQuillen.fibration_iff _).1 hgap.1 j hj), fun hw K L j hj ↦
          (HasLiftingProperty.iff_of_arrow_iso_right j arrowIso).2
            (hgap.2 (hw.elim (fun h ↦ .inl ((forgetModel_weakEquivalence_iff i).1 h))
              (fun h ↦ .inr ((forgetModel_weakEquivalence_iff p).1 h))) j hj)⟩ }

/-- Coordinatewise pullback isomorphism in `SSet.{u}` for morphisms decomposing along products. -/
private def pullbackProdIso {A₁ A₂ B₁ B₂ C₁ C₂ : SSet.{u}}
    {f₁ : A₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₁ : B₁ ⟶ C₁} {g₂ : B₂ ⟶ C₂}
    {f : A₁ ⊗ A₂ ⟶ C₁ ⊗ C₂} {g : B₁ ⊗ B₂ ⟶ C₁ ⊗ C₂}
    (hf₁ : f ≫ fst C₁ C₂ = fst A₁ A₂ ≫ f₁) (hf₂ : f ≫ snd C₁ C₂ = snd A₁ A₂ ≫ f₂)
    (hg₁ : g ≫ fst C₁ C₂ = fst B₁ B₂ ≫ g₁) (hg₂ : g ≫ snd C₁ C₂ = snd B₁ B₂ ≫ g₂) :
    pullback f g ≅ pullback f₁ g₁ ⊗ pullback f₂ g₂ where
  hom := lift
    (pullback.lift (pullback.fst f g ≫ fst A₁ A₂) (pullback.snd f g ≫ fst B₁ B₂) (by
      rw [Category.assoc, ← hf₁, pullback.condition_assoc, hg₁, Category.assoc]))
    (pullback.lift (pullback.fst f g ≫ snd A₁ A₂) (pullback.snd f g ≫ snd B₁ B₂) (by
      rw [Category.assoc, ← hf₂, pullback.condition_assoc, hg₂, Category.assoc]))
  inv := pullback.lift
    (lift (fst _ _ ≫ pullback.fst f₁ g₁) (snd _ _ ≫ pullback.fst f₂ g₂))
    (lift (fst _ _ ≫ pullback.snd f₁ g₁) (snd _ _ ≫ pullback.snd f₂ g₂))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, hf₁, lift_fst_assoc, Category.assoc _ g, hg₁, lift_fst_assoc,
          Category.assoc, Category.assoc, pullback.condition]
      · rw [Category.assoc, hf₂, lift_snd_assoc, Category.assoc _ g, hg₂, lift_snd_assoc,
          Category.assoc, Category.assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst_assoc, pullback.lift_fst]
      · rw [Category.assoc, lift_snd, lift_snd_assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst_assoc, pullback.lift_snd]
      · rw [Category.assoc, lift_snd, lift_snd_assoc, pullback.lift_snd]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, lift_snd]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, lift_snd]

/-- The product simplicial model category `ProdModel N` satisfies `HomAxioms`
coordinatewise from `HomAxioms N`. -/
private def homAxiomsProdModel {N : Type (u + 1)} [Category.{u} N] [ModelCategory N]
    [EnrichedOrdinaryCategory SSet.{u} N]
    (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible) :
    letI := forgetModelCategory (ProdModel N)
    HomAxioms.{u, u + 1} (ProdModel N) := by
  letI := forgetModelCategory N
  letI := forgetModelCategory (ProdModel N)
  let hA := homAxiomsOfSimplicialModel T hT
  let eP : ForgetEnrichment SSet.{u} (ProdModel N) ≌ ProdModel N :=
    ForgetEnrichment.equiv SSet.{u}
  let eN : ForgetEnrichment SSet.{u} N ≌ N := ForgetEnrichment.equiv SSet.{u}
  refine
    { homTerminal := fun a ↦ by
        let a₀ : ProdModel N := ForgetEnrichment.to SSet.{u} a
        let tP : IsTerminal (eP.functor.obj (⊤_ (ForgetEnrichment SSet.{u} (ProdModel N)))) :=
          terminalIsTerminal.isTerminalObj eP.functor _
        let tPair : IsTerminal (⟨eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)),
            eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N))⟩ : ProdModel N) := by
          have hTerm := terminalIsTerminal.isTerminalObj eN.functor (⊤_ (ForgetEnrichment SSet.{u} N))
          exact IsTerminal.ofUniqueHom (fun y ↦ ⟨hTerm.from y.fst, hTerm.from y.snd⟩)
            (fun y m ↦ ProdModel.Hom.ext (hTerm.hom_ext _ _) (hTerm.hom_ext _ _))
        let iso := tPair.uniqueUpToIso tP
        let h1 : IsTerminal (a₀.fst ⟶[SSet.{u}] (eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)))) :=
          hA.homTerminal (ForgetEnrichment.of SSet.{u} a₀.fst)
        let h2 : IsTerminal (a₀.snd ⟶[SSet.{u}] (eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)))) :=
          hA.homTerminal (ForgetEnrichment.of SSet.{u} a₀.snd)
        have hProd : IsTerminal ((a₀.fst ⟶[SSet.{u}] (eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)))) ⊗
            (a₀.snd ⟶[SSet.{u}] (eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N))))) :=
          IsTerminal.ofUniqueHom (fun Z ↦ lift (h1.from Z) (h2.from Z))
            (fun Z m ↦ CartesianMonoidalCategory.hom_ext _ _ (h1.hom_ext _ _) (h2.hom_ext _ _))
        let iso1 : (a₀.fst ⟶[SSet.{u}] (eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)))) ≅
            (a₀.fst ⟶[SSet.{u}] (eP.functor.obj (⊤_ (ForgetEnrichment SSet.{u} (ProdModel N)))).fst) :=
          ((eHomFunctor SSet.{u} N).obj (op a₀.fst)).mapIso
            { hom := iso.hom.fst, inv := iso.inv.fst,
              hom_inv_id := congrArg ProdModel.Hom.fst iso.hom_inv_id,
              inv_hom_id := congrArg ProdModel.Hom.fst iso.inv_hom_id }
        let iso2 : (a₀.snd ⟶[SSet.{u}] (eN.functor.obj (⊤_ (ForgetEnrichment SSet.{u} N)))) ≅
            (a₀.snd ⟶[SSet.{u}] (eP.functor.obj (⊤_ (ForgetEnrichment SSet.{u} (ProdModel N)))).snd) :=
          ((eHomFunctor SSet.{u} N).obj (op a₀.snd)).mapIso
            { hom := iso.hom.snd, inv := iso.inv.snd,
              hom_inv_id := congrArg ProdModel.Hom.snd iso.hom_inv_id,
              inv_hom_id := congrArg ProdModel.Hom.snd iso.inv_hom_id }
        exact hProd.ofIso (iso1 ⊗ᵢ iso2)
      initialHom := fun b ↦ by
        let b₀ : ProdModel N := ForgetEnrichment.to SSet.{u} b
        let iP : IsInitial (eP.functor.obj (⊥_ (ForgetEnrichment SSet.{u} (ProdModel N)))) :=
          initialIsInitial.isInitialObj eP.functor _
        let iPair : IsInitial (⟨eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N)),
            eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))⟩ : ProdModel N) := by
          have hI := initialIsInitial.isInitialObj eN.functor (⊥_ (ForgetEnrichment SSet.{u} N))
          exact IsInitial.ofUniqueHom (fun y ↦ ⟨hI.to y.fst, hI.to y.snd⟩)
            (fun y m ↦ ProdModel.Hom.ext (hI.hom_ext _ _) (hI.hom_ext _ _))
        let iso := iP.uniqueUpToIso iPair
        let h1 : IsTerminal ((eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) ⟶[SSet.{u}] b₀.fst) :=
          hA.initialHom (ForgetEnrichment.of SSet.{u} b₀.fst)
        let h2 : IsTerminal ((eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) ⟶[SSet.{u}] b₀.snd) :=
          hA.initialHom (ForgetEnrichment.of SSet.{u} b₀.snd)
        have hProd : IsTerminal (((eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) ⟶[SSet.{u}] b₀.fst) ⊗
            ((eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) ⟶[SSet.{u}] b₀.snd)) :=
          IsTerminal.ofUniqueHom (fun Z ↦ lift (h1.from Z) (h2.from Z))
            (fun Z m ↦ CartesianMonoidalCategory.hom_ext _ _ (h1.hom_ext _ _) (h2.hom_ext _ _))
        let iso1 : ((eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) ⟶[SSet.{u}] b₀.fst) ≅
            ((eP.functor.obj (⊥_ (ForgetEnrichment SSet.{u} (ProdModel N)))).fst ⟶[SSet.{u}] b₀.fst) :=
          ((eHomFunctor SSet.{u} N).flip.obj b₀.fst).mapIso
            (Iso.op (Iso.mk iso.hom.fst iso.inv.fst
              (congrArg ProdModel.Hom.fst iso.hom_inv_id)
              (congrArg ProdModel.Hom.fst iso.inv_hom_id)))
        let iso2 : ((eN.functor.obj (⊥_ (ForgetEnrichment SSet.{u} N))) ⟶[SSet.{u}] b₀.snd) ≅
            ((eP.functor.obj (⊥_ (ForgetEnrichment SSet.{u} (ProdModel N)))).snd ⟶[SSet.{u}] b₀.snd) :=
          ((eHomFunctor SSet.{u} N).flip.obj b₀.snd).mapIso
            (Iso.op (Iso.mk iso.hom.snd iso.inv.snd
              (congrArg ProdModel.Hom.snd iso.hom_inv_id)
              (congrArg ProdModel.Hom.snd iso.inv_hom_id)))
        exact hProd.ofIso (iso1 ⊗ᵢ iso2)
      gap := fun {A B X Y} i p hi hp ↦ by
        let A₀ : ProdModel N := ForgetEnrichment.to SSet.{u} A
        let B₀ : ProdModel N := ForgetEnrichment.to SSet.{u} B
        let X₀ : ProdModel N := ForgetEnrichment.to SSet.{u} X
        let Y₀ : ProdModel N := ForgetEnrichment.to SSet.{u} Y
        let i₀ : A₀ ⟶ B₀ := eP.functor.map i
        let p₀ : X₀ ⟶ Y₀ := eP.functor.map p
        let i1 : ForgetEnrichment.of SSet.{u} A₀.fst ⟶ ForgetEnrichment.of SSet.{u} B₀.fst :=
          eN.inverse.map i₀.fst
        let i2 : ForgetEnrichment.of SSet.{u} A₀.snd ⟶ ForgetEnrichment.of SSet.{u} B₀.snd :=
          eN.inverse.map i₀.snd
        let p1 : ForgetEnrichment.of SSet.{u} X₀.fst ⟶ ForgetEnrichment.of SSet.{u} Y₀.fst :=
          eN.inverse.map p₀.fst
        let p2 : ForgetEnrichment.of SSet.{u} X₀.snd ⟶ ForgetEnrichment.of SSet.{u} Y₀.snd :=
          eN.inverse.map p₀.snd
        have hi1_map : eN.functor.map i1 = i₀.fst := Equiv.symm_apply_apply (eHomEquiv SSet.{u}) i₀.fst
        have hi2_map : eN.functor.map i2 = i₀.snd := Equiv.symm_apply_apply (eHomEquiv SSet.{u}) i₀.snd
        have hp1_map : eN.functor.map p1 = p₀.fst := Equiv.symm_apply_apply (eHomEquiv SSet.{u}) p₀.fst
        have hp2_map : eN.functor.map p2 = p₀.snd := Equiv.symm_apply_apply (eHomEquiv SSet.{u}) p₀.snd
        let : Cofibration i1 :=
          (forgetModel_cofibration_iff i1).2
            (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map i1 = i₀.fst from hi1_map]
                exact (cofibration_iff _).2 ((cofibration_iff _).1 ((forgetModel_cofibration_iff i).1 hi)).1)
        let : Cofibration i2 :=
          (forgetModel_cofibration_iff i2).2
            (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map i2 = i₀.snd from hi2_map]
                exact (cofibration_iff _).2 ((cofibration_iff _).1 ((forgetModel_cofibration_iff i).1 hi)).2)
        let : Fibration p1 :=
          (forgetModel_fibration_iff p1).2
            (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map p1 = p₀.fst from hp1_map]
                exact (fibration_iff _).2 ((fibration_iff _).1 ((forgetModel_fibration_iff p).1 hp)).1)
        let : Fibration p2 :=
          (forgetModel_fibration_iff p2).2
            (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map p2 = p₀.snd from hp2_map]
                exact (fibration_iff _).2 ((fibration_iff _).1 ((forgetModel_fibration_iff p).1 hp)).2)
        have hg1 := hA.gap i1 p1
        have hg2 := hA.gap i2 p2
        -- Arrow isomorphism `homGap (ProdModel N) i p ≅ homGap N i1 p1 ⊗ₘ homGap N i2 p2`
        let P1 := pullback (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} A₀.fst) p1)
          (eHomWhiskerRight SSet.{u} i1 (ForgetEnrichment.of SSet.{u} Y₀.fst))
        let P2 := pullback (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} A₀.snd) p2)
          (eHomWhiskerRight SSet.{u} i2 (ForgetEnrichment.of SSet.{u} Y₀.snd))
        let PP := pullback (eHomWhiskerLeft SSet.{u} A p) (eHomWhiskerRight SSet.{u} i Y)
        have hp1 : ForgetEnrichment.homTo SSet.{u} p1 = ForgetEnrichment.homTo SSet.{u} p ≫ fst _ _ :=
          Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
        have hp2 : ForgetEnrichment.homTo SSet.{u} p2 = ForgetEnrichment.homTo SSet.{u} p ≫ snd _ _ :=
          Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
        have hi1 : ForgetEnrichment.homTo SSet.{u} i1 = ForgetEnrichment.homTo SSet.{u} i ≫ fst _ _ :=
          Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
        have hi2 : ForgetEnrichment.homTo SSet.{u} i2 = ForgetEnrichment.homTo SSet.{u} i ≫ snd _ _ :=
          Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
        have hwl1 : ∀ Z : ForgetEnrichment SSet.{u} (ProdModel N),
            eHomWhiskerLeft SSet.{u} Z p ≫
                fst ((ForgetEnrichment.to SSet.{u} Z).fst ⟶[SSet.{u}] Y₀.fst)
                  ((ForgetEnrichment.to SSet.{u} Z).snd ⟶[SSet.{u}] Y₀.snd) =
              fst ((ForgetEnrichment.to SSet.{u} Z).fst ⟶[SSet.{u}] X₀.fst)
                  ((ForgetEnrichment.to SSet.{u} Z).snd ⟶[SSet.{u}] X₀.snd) ≫
                eHomWhiskerLeft SSet.{u}
                  (ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} Z).fst) p1 := fun Z ↦ by
          change ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo SSet.{u} p) ≫
              lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
                ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _)) ≫ fst _ _ =
            fst _ _ ≫ (ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo SSet.{u} p1) ≫ eComp SSet.{u} _ _ _
          rw [Category.assoc, Category.assoc, lift_fst, hp1, ← Category.assoc (fst _ _),
            MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
            ← MonoidalCategory.tensorHom_def_assoc,
            show (fst _ _ ⊗ₘ (ForgetEnrichment.homTo SSet.{u} p ≫ fst _ _)) =
                (_ ◁ ForgetEnrichment.homTo SSet.{u} p) ≫ (fst _ _ ⊗ₘ fst _ _) by
              rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
                Category.id_comp],
            Category.assoc]
          rfl
        have hwl2 : ∀ Z : ForgetEnrichment SSet.{u} (ProdModel N),
            eHomWhiskerLeft SSet.{u} Z p ≫
                snd ((ForgetEnrichment.to SSet.{u} Z).fst ⟶[SSet.{u}] Y₀.fst)
                  ((ForgetEnrichment.to SSet.{u} Z).snd ⟶[SSet.{u}] Y₀.snd) =
              snd ((ForgetEnrichment.to SSet.{u} Z).fst ⟶[SSet.{u}] X₀.fst)
                  ((ForgetEnrichment.to SSet.{u} Z).snd ⟶[SSet.{u}] X₀.snd) ≫
                eHomWhiskerLeft SSet.{u}
                  (ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} Z).snd) p2 := fun Z ↦ by
          change ((ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo SSet.{u} p) ≫
              lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
                ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _)) ≫ snd _ _ =
            snd _ _ ≫ (ρ_ _).inv ≫ (_ ◁ ForgetEnrichment.homTo SSet.{u} p2) ≫ eComp SSet.{u} _ _ _
          rw [Category.assoc, Category.assoc, lift_snd, hp2, ← Category.assoc (snd _ _),
            MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
            ← MonoidalCategory.tensorHom_def_assoc,
            show (snd _ _ ⊗ₘ (ForgetEnrichment.homTo SSet.{u} p ≫ snd _ _)) =
                (_ ◁ ForgetEnrichment.homTo SSet.{u} p) ≫ (snd _ _ ⊗ₘ snd _ _) by
              rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
                Category.id_comp],
            Category.assoc]
          rfl
        have hwr1 : ∀ Z : ForgetEnrichment SSet.{u} (ProdModel N),
            eHomWhiskerRight SSet.{u} i Z ≫
                fst (A₀.fst ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).fst)
                  (A₀.snd ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).snd) =
              fst (B₀.fst ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).fst)
                  (B₀.snd ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).snd) ≫
                eHomWhiskerRight SSet.{u} i1
                  (ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} Z).fst) := fun Z ↦ by
          change ((λ_ _).inv ≫ (ForgetEnrichment.homTo SSet.{u} i ▷ _) ≫
              lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
                ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _)) ≫ fst _ _ =
            fst _ _ ≫ (λ_ _).inv ≫ (ForgetEnrichment.homTo SSet.{u} i1 ▷ _) ≫ eComp SSet.{u} _ _ _
          rw [Category.assoc, Category.assoc, lift_fst, hi1, ← Category.assoc (fst _ _),
            MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            ← MonoidalCategory.tensorHom_def'_assoc,
            show ((ForgetEnrichment.homTo SSet.{u} i ≫ fst _ _) ⊗ₘ fst _ _) =
                (ForgetEnrichment.homTo SSet.{u} i ▷ _) ≫ (fst _ _ ⊗ₘ fst _ _) by
              rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
                Category.id_comp],
            Category.assoc]
          rfl
        have hwr2 : ∀ Z : ForgetEnrichment SSet.{u} (ProdModel N),
            eHomWhiskerRight SSet.{u} i Z ≫
                snd (A₀.fst ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).fst)
                  (A₀.snd ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).snd) =
              snd (B₀.fst ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).fst)
                  (B₀.snd ⟶[SSet.{u}] (ForgetEnrichment.to SSet.{u} Z).snd) ≫
                eHomWhiskerRight SSet.{u} i2
                  (ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} Z).snd) := fun Z ↦ by
          change ((λ_ _).inv ≫ (ForgetEnrichment.homTo SSet.{u} i ▷ _) ≫
              lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
                ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _)) ≫ snd _ _ =
            snd _ _ ≫ (λ_ _).inv ≫ (ForgetEnrichment.homTo SSet.{u} i2 ▷ _) ≫ eComp SSet.{u} _ _ _
          rw [Category.assoc, Category.assoc, lift_snd, hi2, ← Category.assoc (snd _ _),
            MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            ← MonoidalCategory.tensorHom_def'_assoc,
            show ((ForgetEnrichment.homTo SSet.{u} i ≫ snd _ _) ⊗ₘ snd _ _) =
                (ForgetEnrichment.homTo SSet.{u} i ▷ _) ≫ (snd _ _ ⊗ₘ snd _ _) by
              rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
                Category.id_comp],
            Category.assoc]
          rfl
        let pbIso : PP ≅ P1 ⊗ P2 := pullbackProdIso (hwl1 A) (hwl2 A) (hwr1 Y) (hwr2 Y)
        let arrowIso : Arrow.mk (homGap.{u, u + 1} (ProdModel N) i p) ≅
            Arrow.mk (homGap.{u, u + 1} N i1 p1 ⊗ₘ homGap.{u, u + 1} N i2 p2) :=
          Arrow.isoMk (Iso.refl _) pbIso (by
            dsimp only [Arrow.mk_hom]
            rw [Iso.refl_hom, Category.id_comp]
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, tensorHom_fst]
              dsimp only [pbIso, pullbackProdIso]
              rw [lift_fst]
              apply pullback.hom_ext
              · rw [Category.assoc (homGap.{u, u + 1} (ProdModel N) i p), pullback.lift_fst,
                  ← Category.assoc]
                unfold homGap
                rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
                exact (hwr1 X).symm
              · rw [Category.assoc (homGap.{u, u + 1} (ProdModel N) i p), pullback.lift_snd,
                  ← Category.assoc]
                unfold homGap
                rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
                exact (hwl1 B).symm
            · rw [Category.assoc, tensorHom_snd]
              dsimp only [pbIso, pullbackProdIso]
              rw [lift_snd]
              apply pullback.hom_ext
              · rw [Category.assoc (homGap.{u, u + 1} (ProdModel N) i p), pullback.lift_fst,
                  ← Category.assoc]
                unfold homGap
                rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
                exact (hwr2 X).symm
              · rw [Category.assoc (homGap.{u, u + 1} (ProdModel N) i p), pullback.lift_snd,
                  ← Category.assoc]
                unfold homGap
                rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
                exact (hwl2 B).symm)
        let : Fibration (homGap.{u, u + 1} N i1 p1) := hg1.1
        let : Fibration (homGap.{u, u + 1} N i2 p2) := hg2.1
        have hFibTensor : Fibration (homGap.{u, u + 1} N i1 p1 ⊗ₘ homGap.{u, u + 1} N i2 p2) :=
          fibration_tensorHom
        refine ⟨(SSet.modelCategoryQuillen.fibration_iff _).2 fun U V j hj ↦
          (HasLiftingProperty.iff_of_arrow_iso_right j arrowIso).2
            ((SSet.modelCategoryQuillen.fibration_iff _).1 hFibTensor j hj), fun hw U V j hj ↦ ?_⟩
        have hw1 : WeakEquivalence i1 ∨ WeakEquivalence p1 :=
          hw.elim (fun h ↦ .inl ((forgetModel_weakEquivalence_iff i1).2
              (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map i1 = i₀.fst from hi1_map]
                  exact (weakEquivalence_iff _).2 ((weakEquivalence_iff _).1 ((forgetModel_weakEquivalence_iff i).1 h)).1)))
            (fun h ↦ .inr ((forgetModel_weakEquivalence_iff p1).2
              (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map p1 = p₀.fst from hp1_map]
                  exact (weakEquivalence_iff _).2 ((weakEquivalence_iff _).1 ((forgetModel_weakEquivalence_iff p).1 h)).1)))
        have hw2 : WeakEquivalence i2 ∨ WeakEquivalence p2 :=
          hw.elim (fun h ↦ .inl ((forgetModel_weakEquivalence_iff i2).2
              (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map i2 = i₀.snd from hi2_map]
                  exact (weakEquivalence_iff _).2 ((weakEquivalence_iff _).1 ((forgetModel_weakEquivalence_iff i).1 h)).2)))
            (fun h ↦ .inr ((forgetModel_weakEquivalence_iff p2).2
              (by rw [show (ForgetEnrichment.equiv SSet.{u} (D := N)).functor.map p2 = p₀.snd from hp2_map]
                  exact (weakEquivalence_iff _).2 ((weakEquivalence_iff _).1 ((forgetModel_weakEquivalence_iff p).1 h)).2)))
        exact (HasLiftingProperty.iff_of_arrow_iso_right j arrowIso).2
          (rlp_tensorHom (hg1.2 hw1) (hg2.2 hw2) j hj) }

/-- The enriched diagonal `N ⟶ ProdModel N`. -/
private def diagEnrichedFunctor (N : Type (u + 1)) [EnrichedCategory SSet.{u} N] :
    EnrichedFunctor SSet.{u} N (ProdModel N) where
  obj x := ⟨x, x⟩
  map _ _ := lift (𝟙 _) (𝟙 _)
  map_id x := by
    apply CartesianMonoidalCategory.hom_ext
    · change (eId SSet.{u} x ≫ lift (𝟙 _) (𝟙 _)) ≫ fst _ _ =
        lift (eId SSet.{u} x) (eId SSet.{u} x) ≫ fst _ _
      simp
    · change (eId SSet.{u} x ≫ lift (𝟙 _) (𝟙 _)) ≫ snd _ _ =
        lift (eId SSet.{u} x) (eId SSet.{u} x) ≫ snd _ _
      simp
  map_comp x y z := by
    apply CartesianMonoidalCategory.hom_ext
    · change (eComp SSet.{u} x y z ≫ lift (𝟙 _) (𝟙 _)) ≫ fst _ _ =
        (lift (𝟙 _) (𝟙 _) ⊗ₘ lift (𝟙 _) (𝟙 _)) ≫
          lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} x y z)
            ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} x y z) ≫ fst _ _
      rw [Category.assoc, lift_fst, Category.comp_id, lift_fst,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        lift_fst, lift_fst, id_tensorHom_id, Category.id_comp]
    · change (eComp SSet.{u} x y z ≫ lift (𝟙 _) (𝟙 _)) ≫ snd _ _ =
        (lift (𝟙 _) (𝟙 _) ⊗ₘ lift (𝟙 _) (𝟙 _)) ≫
          lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} x y z)
            ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} x y z) ≫ snd _ _
      rw [Category.assoc, lift_snd, Category.comp_id, lift_snd,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        lift_snd, lift_snd, id_tensorHom_id, Category.id_comp]

/-- Canonical enriched product-Hom isomorphism
`(c ⟶[V] x ⨯ y) ≅ (c ⟶[V] x) ⊗ (c ⟶[V] y)` coming from the tensor–Hom right adjoint. -/
private def enrichedHomProdIso {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] [HasBinaryProducts N]
    (T : SimplicialTensorCotensor (C := N)) (c : N) (d : ProdModel N) :
    (c ⟶[SSet.{u}] (d.fst ⨯ d.snd)) ≅
      ((c ⟶[SSet.{u}] d.fst) ⊗ (c ⟶[SSet.{u}] d.snd)) := by
  let F := (eHomFunctor SSet.{u} N).obj (op c)
  let : F.IsRightAdjoint := (T.tensorHom.adj c).isRightAdjoint
  let hc : IsLimit (BinaryFan.mk (F.map (Limits.prod.fst : d.fst ⨯ d.snd ⟶ d.fst))
      (F.map (Limits.prod.snd : d.fst ⨯ d.snd ⟶ d.snd))) :=
    mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd d.fst d.snd)
  exact hc.conePointUniqueUpToIso
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct
      (c ⟶[SSet.{u}] d.fst) (c ⟶[SSet.{u}] d.snd))

private theorem enrichedHomProdIso_hom {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] [HasBinaryProducts N]
    (T : SimplicialTensorCotensor (C := N)) (c : N) (d : ProdModel N) :
    (enrichedHomProdIso T c d).hom =
      lift (eHomWhiskerLeft SSet.{u} c (Limits.prod.fst : d.fst ⨯ d.snd ⟶ d.fst))
        (eHomWhiskerLeft SSet.{u} c (Limits.prod.snd : d.fst ⨯ d.snd ⟶ d.snd)) := by
  unfold enrichedHomProdIso
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    exact IsLimit.conePointUniqueUpToIso_hom_comp _
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct
        (c ⟶[SSet.{u}] d.fst) (c ⟶[SSet.{u}] d.snd)) ⟨WalkingPair.left⟩
  · rw [lift_snd]
    exact IsLimit.conePointUniqueUpToIso_hom_comp _
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct
        (c ⟶[SSet.{u}] d.fst) (c ⟶[SSet.{u}] d.snd)) ⟨WalkingPair.right⟩

private theorem eId_eHomWhiskerLeft_eq_eHomWhiskerRight {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] {X Y : N} (f : X ⟶ Y) :
    eId SSet.{u} X ≫ eHomWhiskerLeft SSet.{u} X f =
      eId SSet.{u} Y ≫ eHomWhiskerRight SSet.{u} f Y := by
  have h1 : eId SSet.{u} X ≫ eHomWhiskerLeft SSet.{u} X f = eHomEquiv SSet.{u} f := by
    unfold eHomWhiskerLeft
    have hUnit : (ρ_ (𝟙_ SSet.{u})).inv = (λ_ (𝟙_ SSet.{u})).inv := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc, MonoidalCategory.rightUnitor_inv_naturality, Category.assoc,
      ← MonoidalCategory.tensorHom_def_assoc, ← eHomEquiv_id, hUnit, ← eHomEquiv_comp,
      Category.id_comp]
  have h2 : eId SSet.{u} Y ≫ eHomWhiskerRight SSet.{u} f Y = eHomEquiv SSet.{u} f := by
    unfold eHomWhiskerRight
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      ← MonoidalCategory.tensorHom_def'_assoc, ← eHomEquiv_id, ← eHomEquiv_comp, Category.comp_id]
  exact h1.trans h2.symm

private theorem eHomWhiskerLeft_whiskerRight_eComp {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] {X Y Y' Z : N} (f : Y ⟶ Y') :
    (eHomWhiskerLeft SSet.{u} X f ▷ (Y' ⟶[SSet.{u}] Z)) ≫ eComp SSet.{u} X Y' Z =
      ((X ⟶[SSet.{u}] Y) ◁ eHomWhiskerRight SSet.{u} f Z) ≫ eComp SSet.{u} X Y Z := by
  unfold eHomWhiskerLeft eHomWhiskerRight
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hAssoc : (eComp SSet.{u} X Y Y' ▷ (Y' ⟶[SSet.{u}] Z)) ≫ eComp SSet.{u} X Y' Z =
      (α_ (X ⟶[SSet.{u}] Y) (Y ⟶[SSet.{u}] Y') (Y' ⟶[SSet.{u}] Z)).hom ≫
        ((X ⟶[SSet.{u}] Y) ◁ eComp SSet.{u} Y Y' Z) ≫ eComp SSet.{u} X Y Z := by
    rw [← e_assoc, Iso.hom_inv_id_assoc]
  rw [hAssoc]
  have h1 : (((X ⟶[SSet.{u}] Y) ◁ eHomEquiv SSet.{u} f) ▷ (Y' ⟶[SSet.{u}] Z)) ≫
      (α_ (X ⟶[SSet.{u}] Y) (Y ⟶[SSet.{u}] Y') (Y' ⟶[SSet.{u}] Z)).hom =
      (α_ (X ⟶[SSet.{u}] Y) (𝟙_ SSet.{u}) (Y' ⟶[SSet.{u}] Z)).hom ≫
        ((X ⟶[SSet.{u}] Y) ◁ (eHomEquiv SSet.{u} f ▷ (Y' ⟶[SSet.{u}] Z))) := by
    simp
  rw [← Category.assoc (((X ⟶[SSet.{u}] Y) ◁ eHomEquiv SSet.{u} f) ▷ _), h1, Category.assoc]
  have h2 : ((ρ_ (X ⟶[SSet.{u}] Y)).inv ▷ (Y' ⟶[SSet.{u}] Z)) ≫
      (α_ (X ⟶[SSet.{u}] Y) (𝟙_ SSet.{u}) (Y' ⟶[SSet.{u}] Z)).hom =
      (X ⟶[SSet.{u}] Y) ◁ (λ_ (Y' ⟶[SSet.{u}] Z)).inv := by
    rw [← cancel_mono ((X ⟶[SSet.{u}] Y) ◁ (λ_ (Y' ⟶[SSet.{u}] Z)).hom), Category.assoc,
      MonoidalCategory.triangle, ← MonoidalCategory.comp_whiskerRight,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  rw [← Category.assoc ((ρ_ _).inv ▷ _), h2]

/-- The enriched binary product functor `ProdModel N ⟶ N`. -/
private def prodEnrichedFunctor {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] [HasBinaryProducts N]
    (T : SimplicialTensorCotensor (C := N)) :
    EnrichedFunctor SSet.{u} (ProdModel N) N where
  obj d := d.fst ⨯ d.snd
  map p q :=
    (eHomWhiskerRight SSet.{u} (Limits.prod.fst : p.fst ⨯ p.snd ⟶ p.fst) q.fst ⊗ₘ
      eHomWhiskerRight SSet.{u} (Limits.prod.snd : p.fst ⨯ p.snd ⟶ p.snd) q.snd) ≫
    (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv
  map_id p := by
    rw [← Category.assoc, Iso.comp_inv_eq, enrichedHomProdIso_hom]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc (eId SSet.{u} (p.fst ⨯ p.snd)), lift_fst]
      change lift (eId SSet.{u} p.fst) (eId SSet.{u} p.snd) ≫
          (eHomWhiskerRight SSet.{u} Limits.prod.fst p.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} Limits.prod.snd p.snd) ≫ fst _ _ =
        eId SSet.{u} (p.fst ⨯ p.snd) ≫ eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.fst
      rw [tensorHom_fst, lift_fst_assoc, ← eId_eHomWhiskerLeft_eq_eHomWhiskerRight]
    · rw [Category.assoc (eId SSet.{u} (p.fst ⨯ p.snd)), lift_snd]
      change lift (eId SSet.{u} p.fst) (eId SSet.{u} p.snd) ≫
          (eHomWhiskerRight SSet.{u} Limits.prod.fst p.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} Limits.prod.snd p.snd) ≫ snd _ _ =
        eId SSet.{u} (p.fst ⨯ p.snd) ≫ eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.snd
      rw [tensorHom_snd, lift_snd_assoc, ← eId_eHomWhiskerLeft_eq_eHomWhiskerRight]
  map_comp p q r := by
    rw [← Category.assoc, Iso.comp_inv_eq, enrichedHomProdIso_hom]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc (_ ≫ eComp SSet.{u} _ _ _), lift_fst, Category.assoc]
      have hNat : eComp SSet.{u} (p.fst ⨯ p.snd) (q.fst ⨯ q.snd) (r.fst ⨯ r.snd) ≫
          eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) (Limits.prod.fst : r.fst ⨯ r.snd ⟶ r.fst) =
          (_ ◁ eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) (Limits.prod.fst : r.fst ⨯ r.snd ⟶ r.fst)) ≫
            eComp SSet.{u} (p.fst ⨯ p.snd) (q.fst ⨯ q.snd) r.fst :=
        eComp_eHomWhiskerLeft SSet.{u} _ _ _
      rw [Category.assoc _ (eComp SSet.{u} (p.fst ⨯ p.snd) (q.fst ⨯ q.snd) (r.fst ⨯ r.snd)),
        hNat, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.comp_id, Category.assoc _ (enrichedHomProdIso T (q.fst ⨯ q.snd) r).inv,
        show (enrichedHomProdIso T (q.fst ⨯ q.snd) r).inv ≫
          eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) Limits.prod.fst = fst _ _ by
          rw [← lift_fst (eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) Limits.prod.fst)
            (eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) Limits.prod.snd),
            ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc]]
      rw [show (eHomWhiskerRight SSet.{u} (Limits.prod.fst : q.fst ⨯ q.snd ⟶ q.fst) r.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} (Limits.prod.snd : q.fst ⨯ q.snd ⟶ q.snd) r.snd) ≫ fst _ _ =
          fst _ _ ≫ eHomWhiskerRight SSet.{u} (Limits.prod.fst : q.fst ⨯ q.snd ⟶ q.fst) r.fst from
            tensorHom_fst _ _]
      have hSplit : ((eHomWhiskerRight SSet.{u} (Limits.prod.fst : p.fst ⨯ p.snd ⟶ p.fst) q.fst ⊗ₘ
              eHomWhiskerRight SSet.{u} (Limits.prod.snd : p.fst ⨯ p.snd ⟶ p.snd) q.snd) ≫
            (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv ⊗ₘ
          fst (q.fst ⟶[SSet.{u}] r.fst) (q.snd ⟶[SSet.{u}] r.snd) ≫
            eHomWhiskerRight SSet.{u} (Limits.prod.fst : q.fst ⨯ q.snd ⟶ q.fst) r.fst) =
          ((eHomWhiskerRight SSet.{u} (Limits.prod.fst : p.fst ⨯ p.snd ⟶ p.fst) q.fst ⊗ₘ
              eHomWhiskerRight SSet.{u} (Limits.prod.snd : p.fst ⨯ p.snd ⟶ p.snd) q.snd) ≫
            (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv ⊗ₘ
            fst (q.fst ⟶[SSet.{u}] r.fst) (q.snd ⟶[SSet.{u}] r.snd)) ≫
            (((p.fst ⨯ p.snd) ⟶[SSet.{u}] (q.fst ⨯ q.snd)) ◁
              eHomWhiskerRight SSet.{u} (Limits.prod.fst : q.fst ⨯ q.snd ⟶ q.fst) r.fst) := by
        rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id]
      rw [hSplit, Category.assoc, ← eHomWhiskerLeft_whiskerRight_eComp,
        ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
      have h1 : (eHomWhiskerRight SSet.{u} Limits.prod.fst q.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} Limits.prod.snd q.snd) ≫
          (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv ≫
          eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.fst =
          fst _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.fst q.fst := by
        rw [← lift_fst (eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.fst)
          (eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.snd),
          ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc, tensorHom_fst]
      rw [Category.assoc _ (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv, h1,
        show (fst _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.fst q.fst ⊗ₘ fst _ _) =
            (fst _ _ ⊗ₘ fst _ _) ≫ (eHomWhiskerRight SSet.{u} Limits.prod.fst q.fst ▷ _) by
          rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id],
        Category.assoc, ← eComp_eHomWhiskerRight]
      change lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} p.fst q.fst r.fst)
          ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} p.snd q.snd r.snd) ≫
          (eHomWhiskerRight SSet.{u} Limits.prod.fst r.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} Limits.prod.snd r.snd) ≫ fst _ _ = _
      rw [tensorHom_fst, lift_fst_assoc, Category.assoc]
    · rw [Category.assoc (_ ≫ eComp SSet.{u} _ _ _), lift_snd, Category.assoc]
      have hNat : eComp SSet.{u} (p.fst ⨯ p.snd) (q.fst ⨯ q.snd) (r.fst ⨯ r.snd) ≫
          eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) (Limits.prod.snd : r.fst ⨯ r.snd ⟶ r.snd) =
          (_ ◁ eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) (Limits.prod.snd : r.fst ⨯ r.snd ⟶ r.snd)) ≫
            eComp SSet.{u} (p.fst ⨯ p.snd) (q.fst ⨯ q.snd) r.snd :=
        eComp_eHomWhiskerLeft SSet.{u} _ _ _
      rw [Category.assoc _ (eComp SSet.{u} (p.fst ⨯ p.snd) (q.fst ⨯ q.snd) (r.fst ⨯ r.snd)),
        hNat, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.comp_id, Category.assoc _ (enrichedHomProdIso T (q.fst ⨯ q.snd) r).inv,
        show (enrichedHomProdIso T (q.fst ⨯ q.snd) r).inv ≫
          eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) Limits.prod.snd = snd _ _ by
          rw [← lift_snd (eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) Limits.prod.fst)
            (eHomWhiskerLeft SSet.{u} (q.fst ⨯ q.snd) Limits.prod.snd),
            ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc]]
      rw [show (eHomWhiskerRight SSet.{u} (Limits.prod.fst : q.fst ⨯ q.snd ⟶ q.fst) r.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} (Limits.prod.snd : q.fst ⨯ q.snd ⟶ q.snd) r.snd) ≫ snd _ _ =
          snd _ _ ≫ eHomWhiskerRight SSet.{u} (Limits.prod.snd : q.fst ⨯ q.snd ⟶ q.snd) r.snd from
            tensorHom_snd _ _]
      have hSplit : ((eHomWhiskerRight SSet.{u} (Limits.prod.fst : p.fst ⨯ p.snd ⟶ p.fst) q.fst ⊗ₘ
              eHomWhiskerRight SSet.{u} (Limits.prod.snd : p.fst ⨯ p.snd ⟶ p.snd) q.snd) ≫
            (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv ⊗ₘ
          snd (q.fst ⟶[SSet.{u}] r.fst) (q.snd ⟶[SSet.{u}] r.snd) ≫
            eHomWhiskerRight SSet.{u} (Limits.prod.snd : q.fst ⨯ q.snd ⟶ q.snd) r.snd) =
          ((eHomWhiskerRight SSet.{u} (Limits.prod.fst : p.fst ⨯ p.snd ⟶ p.fst) q.fst ⊗ₘ
              eHomWhiskerRight SSet.{u} (Limits.prod.snd : p.fst ⨯ p.snd ⟶ p.snd) q.snd) ≫
            (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv ⊗ₘ
            snd (q.fst ⟶[SSet.{u}] r.fst) (q.snd ⟶[SSet.{u}] r.snd)) ≫
            (((p.fst ⨯ p.snd) ⟶[SSet.{u}] (q.fst ⨯ q.snd)) ◁
              eHomWhiskerRight SSet.{u} (Limits.prod.snd : q.fst ⨯ q.snd ⟶ q.snd) r.snd) := by
        rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id]
      rw [hSplit, Category.assoc, ← eHomWhiskerLeft_whiskerRight_eComp,
        ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
      have h2 : (eHomWhiskerRight SSet.{u} Limits.prod.fst q.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} Limits.prod.snd q.snd) ≫
          (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv ≫
          eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.snd =
          snd _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.snd q.snd := by
        rw [← lift_snd (eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.fst)
          (eHomWhiskerLeft SSet.{u} (p.fst ⨯ p.snd) Limits.prod.snd),
          ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc, tensorHom_snd]
      rw [Category.assoc _ (enrichedHomProdIso T (p.fst ⨯ p.snd) q).inv, h2,
        show (snd _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.snd q.snd ⊗ₘ snd _ _) =
            (snd _ _ ⊗ₘ snd _ _) ≫ (eHomWhiskerRight SSet.{u} Limits.prod.snd q.snd ▷ _) by
          rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id],
        Category.assoc, ← eComp_eHomWhiskerRight]
      change lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} p.fst q.fst r.fst)
          ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} p.snd q.snd r.snd) ≫
          (eHomWhiskerRight SSet.{u} Limits.prod.fst r.fst ⊗ₘ
            eHomWhiskerRight SSet.{u} Limits.prod.snd r.snd) ≫ snd _ _ = _
      rw [tensorHom_snd, lift_snd_assoc, Category.assoc]

/-- The enriched adjunction `diagEnrichedFunctor N ⊣ prodEnrichedFunctor T`. -/
private def diagProdEnrichedAdjunction {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] [HasBinaryProducts N]
    (T : SimplicialTensorCotensor (C := N)) :
    SplitUniverseQuillen.EnrichedAdjunction (diagEnrichedFunctor N) (prodEnrichedFunctor T) :=
  SplitUniverseQuillen.EnrichedAdjunction.ofHomIso
    (fun c d ↦ enrichedHomProdIso T c d)
    (fun a b d ↦ by
      dsimp only [diagEnrichedFunctor, prodEnrichedFunctor]
      apply CartesianMonoidalCategory.hom_ext
      · change (lift (𝟙 _) (𝟙 _) ⊗ₘ (enrichedHomProdIso T b d).hom) ≫
            lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} a b d.fst)
              ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} a b d.snd) ≫ fst _ _ =
          (eComp SSet.{u} a b (d.fst ⨯ d.snd) ≫ (enrichedHomProdIso T a d).hom) ≫ fst _ _
        rw [lift_fst, Category.assoc (eComp SSet.{u} a b (d.fst ⨯ d.snd)),
          enrichedHomProdIso_hom T a d, lift_fst,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          lift_fst, enrichedHomProdIso_hom T b d, lift_fst,
          MonoidalCategory.id_tensorHom, eComp_eHomWhiskerLeft]
      · change (lift (𝟙 _) (𝟙 _) ⊗ₘ (enrichedHomProdIso T b d).hom) ≫
            lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} a b d.fst)
              ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} a b d.snd) ≫ snd _ _ =
          (eComp SSet.{u} a b (d.fst ⨯ d.snd) ≫ (enrichedHomProdIso T a d).hom) ≫ snd _ _
        rw [lift_snd, Category.assoc (eComp SSet.{u} a b (d.fst ⨯ d.snd)),
          enrichedHomProdIso_hom T a d, lift_snd,
          MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          lift_snd, enrichedHomProdIso_hom T b d, lift_snd,
          MonoidalCategory.id_tensorHom, eComp_eHomWhiskerLeft])
    (fun c a b ↦ by
      dsimp only [diagEnrichedFunctor, prodEnrichedFunctor]
      apply CartesianMonoidalCategory.hom_ext
      · change ((enrichedHomProdIso T c a).hom ▷ _) ≫
            lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} c a.fst b.fst)
              ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} c a.snd b.snd) ≫ fst _ _ =
          (_ ◁ (prodEnrichedFunctor T).map a b) ≫
            (eComp SSet.{u} c (a.fst ⨯ a.snd) (b.fst ⨯ b.snd) ≫ (enrichedHomProdIso T c b).hom) ≫
            fst _ _
        rw [lift_fst, Category.assoc (eComp SSet.{u} c (a.fst ⨯ a.snd) (b.fst ⨯ b.snd)),
          enrichedHomProdIso_hom T c b, lift_fst,
          eComp_eHomWhiskerLeft, ← Category.assoc (_ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
        have h1 : (prodEnrichedFunctor T).map a b ≫
            eHomWhiskerLeft SSet.{u} (a.fst ⨯ a.snd) (Limits.prod.fst : b.fst ⨯ b.snd ⟶ b.fst) =
            fst _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.fst b.fst := by
          dsimp only [prodEnrichedFunctor]
          rw [Category.assoc, ← lift_fst (eHomWhiskerLeft SSet.{u} (a.fst ⨯ a.snd) Limits.prod.fst)
            (eHomWhiskerLeft SSet.{u} (a.fst ⨯ a.snd) Limits.prod.snd),
            ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc, tensorHom_fst]
        rw [h1, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← eHomWhiskerLeft_whiskerRight_eComp,
          ← MonoidalCategory.tensorHom_def'_assoc,
          MonoidalCategory.tensorHom_def_assoc,
          MonoidalCategory.tensorHom_def_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc,
          enrichedHomProdIso_hom T c a, lift_fst]
        rfl
      · change ((enrichedHomProdIso T c a).hom ▷ _) ≫
            lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} c a.fst b.fst)
              ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} c a.snd b.snd) ≫ snd _ _ =
          (_ ◁ (prodEnrichedFunctor T).map a b) ≫
            (eComp SSet.{u} c (a.fst ⨯ a.snd) (b.fst ⨯ b.snd) ≫ (enrichedHomProdIso T c b).hom) ≫
            snd _ _
        rw [lift_snd, Category.assoc (eComp SSet.{u} c (a.fst ⨯ a.snd) (b.fst ⨯ b.snd)),
          enrichedHomProdIso_hom T c b, lift_snd,
          eComp_eHomWhiskerLeft, ← Category.assoc (_ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
        have h2 : (prodEnrichedFunctor T).map a b ≫
            eHomWhiskerLeft SSet.{u} (a.fst ⨯ a.snd) (Limits.prod.snd : b.fst ⨯ b.snd ⟶ b.snd) =
            snd _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.snd b.snd := by
          dsimp only [prodEnrichedFunctor]
          rw [Category.assoc, ← lift_snd (eHomWhiskerLeft SSet.{u} (a.fst ⨯ a.snd) Limits.prod.fst)
            (eHomWhiskerLeft SSet.{u} (a.fst ⨯ a.snd) Limits.prod.snd),
            ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc, tensorHom_snd]
        rw [h2, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← eHomWhiskerLeft_whiskerRight_eComp,
          ← MonoidalCategory.tensorHom_def'_assoc,
          MonoidalCategory.tensorHom_def_assoc,
          MonoidalCategory.tensorHom_def_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc,
          enrichedHomProdIso_hom T c a, lift_snd]
        rfl)

/-- The underlying ordinary adjunction `diagF.forget ⊣ prodG.forget` on
`ForgetEnrichment`, together with `IsQuillenAdjunction`. -/
private def diagProdForgetAdjunction {N : Type (u + 1)} [Category.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N] [HasBinaryProducts N]
    (T : SimplicialTensorCotensor (C := N)) :
    (diagEnrichedFunctor N).forget ⊣ (prodEnrichedFunctor T).forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun c d ↦
        { toFun := fun f ↦
            ForgetEnrichment.homOf (C := N) SSet.{u}
              (ForgetEnrichment.homTo (C := ProdModel N) SSet.{u} f ≫
                (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c)
                  (ForgetEnrichment.to SSet.{u} d)).inv)
          invFun := fun g ↦
            ForgetEnrichment.homOf (C := ProdModel N) SSet.{u}
              (ForgetEnrichment.homTo (C := N) SSet.{u} g ≫
                (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c)
                  (ForgetEnrichment.to SSet.{u} d)).hom)
          left_inv := fun f ↦ by
            dsimp only
            rw [ForgetEnrichment.homTo_homOf (C := N), Category.assoc, Iso.inv_hom_id,
              Category.comp_id, ForgetEnrichment.homOf_homTo (C := ProdModel N)]
          right_inv := fun g ↦ by
            dsimp only
            rw [ForgetEnrichment.homTo_homOf (C := ProdModel N), Category.assoc, Iso.hom_inv_id,
              Category.comp_id, ForgetEnrichment.homOf_homTo (C := N)] }
      homEquiv_naturality_left_symm := fun {c' c d} f g ↦ by
        dsimp only [Equiv.coe_fn_symm_mk]
        rw [← ForgetEnrichment.homOf_homTo (C := ProdModel N) SSet.{u}
          ((diagEnrichedFunctor N).forget.map f ≫ _)]
        congr 1
        rw [ForgetEnrichment.homTo_comp (C := ProdModel N),
          ForgetEnrichment.homTo_comp (C := N),
          ForgetEnrichment.homTo_homOf (C := ProdModel N), Category.assoc]
        symm
        change ((λ_ _).inv ≫ (ForgetEnrichment.homTo (C := N) SSet.{u} f ≫
            (diagEnrichedFunctor N).map (ForgetEnrichment.to SSet.{u} c')
              (ForgetEnrichment.to SSet.{u} c) ⊗ₘ
            ForgetEnrichment.homTo (C := N) SSet.{u} g ≫
              (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c)
                (ForgetEnrichment.to SSet.{u} d)).hom)) ≫ _ = _
        rw [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
        have hS : ((diagEnrichedFunctor N).map (ForgetEnrichment.to SSet.{u} c')
              (ForgetEnrichment.to SSet.{u} c) ⊗ₘ
            (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c)
              (ForgetEnrichment.to SSet.{u} d)).hom) ≫
            eComp SSet.{u} ((diagEnrichedFunctor N).obj (ForgetEnrichment.to SSet.{u} c'))
              ((diagEnrichedFunctor N).obj (ForgetEnrichment.to SSet.{u} c))
              (ForgetEnrichment.to SSet.{u} d) =
            eComp SSet.{u} (ForgetEnrichment.to SSet.{u} c') (ForgetEnrichment.to SSet.{u} c)
              ((prodEnrichedFunctor T).obj (ForgetEnrichment.to SSet.{u} d)) ≫
              (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c')
                (ForgetEnrichment.to SSet.{u} d)).hom := by
          apply CartesianMonoidalCategory.hom_ext
          · change (lift (𝟙 _) (𝟙 _) ⊗ₘ (enrichedHomProdIso T _ _).hom) ≫
                lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
                  ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _) ≫ fst _ _ =
              (eComp SSet.{u} _ _ _ ≫ (enrichedHomProdIso T _ _).hom) ≫ fst _ _
            rw [lift_fst, Category.assoc (eComp SSet.{u} _ _ _),
              enrichedHomProdIso_hom T (ForgetEnrichment.to SSet.{u} c')
                (ForgetEnrichment.to SSet.{u} d), lift_fst,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              lift_fst, enrichedHomProdIso_hom T (ForgetEnrichment.to SSet.{u} c)
                (ForgetEnrichment.to SSet.{u} d), lift_fst,
              MonoidalCategory.id_tensorHom, eComp_eHomWhiskerLeft]
          · change (lift (𝟙 _) (𝟙 _) ⊗ₘ (enrichedHomProdIso T _ _).hom) ≫
                lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} _ _ _)
                  ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} _ _ _) ≫ snd _ _ =
              (eComp SSet.{u} _ _ _ ≫ (enrichedHomProdIso T _ _).hom) ≫ snd _ _
            rw [lift_snd, Category.assoc (eComp SSet.{u} _ _ _),
              enrichedHomProdIso_hom T (ForgetEnrichment.to SSet.{u} c')
                (ForgetEnrichment.to SSet.{u} d), lift_snd,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              lift_snd, enrichedHomProdIso_hom T (ForgetEnrichment.to SSet.{u} c)
                (ForgetEnrichment.to SSet.{u} d), lift_snd,
              MonoidalCategory.id_tensorHom, eComp_eHomWhiskerLeft]
        change (λ_ (𝟙_ SSet.{u})).inv ≫
            (ForgetEnrichment.homTo (C := N) SSet.{u} f ⊗ₘ ForgetEnrichment.homTo (C := N) SSet.{u} g) ≫
              ((diagEnrichedFunctor N).map (ForgetEnrichment.to SSet.{u} c')
                  (ForgetEnrichment.to SSet.{u} c) ⊗ₘ
                (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c)
                  (ForgetEnrichment.to SSet.{u} d)).hom) ≫
              eComp SSet.{u} ((diagEnrichedFunctor N).obj (ForgetEnrichment.to SSet.{u} c'))
                ((diagEnrichedFunctor N).obj (ForgetEnrichment.to SSet.{u} c))
                (ForgetEnrichment.to SSet.{u} d) =
          ((λ_ (𝟙_ SSet.{u})).inv ≫
              (ForgetEnrichment.homTo (C := N) SSet.{u} f ⊗ₘ ForgetEnrichment.homTo (C := N) SSet.{u} g)) ≫
            eComp SSet.{u} (ForgetEnrichment.to SSet.{u} c') (ForgetEnrichment.to SSet.{u} c)
              ((prodEnrichedFunctor T).obj (ForgetEnrichment.to SSet.{u} d)) ≫
              (enrichedHomProdIso T (ForgetEnrichment.to SSet.{u} c')
                (ForgetEnrichment.to SSet.{u} d)).hom
        rw [hS, Category.assoc]
      homEquiv_naturality_right := fun {c d d'} f g ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [← ForgetEnrichment.homOf_homTo (C := N) SSet.{u}
          (_ ≫ (prodEnrichedFunctor T).forget.map g)]
        congr 1
        rw [ForgetEnrichment.homTo_comp (C := ProdModel N),
          ForgetEnrichment.homTo_comp (C := N),
          ForgetEnrichment.homTo_homOf (C := N)]
        let c₀ := ForgetEnrichment.to SSet.{u} c
        let d₀ := ForgetEnrichment.to SSet.{u} d
        let d'₀ := ForgetEnrichment.to SSet.{u} d'
        have hT : ((enrichedHomProdIso T c₀ d₀).hom ▷ (d₀ ⟶[SSet.{u}] d'₀)) ≫
            eComp SSet.{u} ((diagEnrichedFunctor N).obj c₀) d₀ d'₀ =
            ((c₀ ⟶[SSet.{u}] (d₀.fst ⨯ d₀.snd)) ◁ (prodEnrichedFunctor T).map d₀ d'₀) ≫
              eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd) ≫
                (enrichedHomProdIso T c₀ d'₀).hom := by
          apply CartesianMonoidalCategory.hom_ext
          · change ((enrichedHomProdIso T c₀ d₀).hom ▷ _) ≫
                lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} c₀ d₀.fst d'₀.fst)
                  ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} c₀ d₀.snd d'₀.snd) ≫ fst _ _ =
              (_ ◁ (prodEnrichedFunctor T).map d₀ d'₀) ≫
                (eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd) ≫
                  (enrichedHomProdIso T c₀ d'₀).hom) ≫ fst _ _
            rw [lift_fst, Category.assoc (eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd)),
              enrichedHomProdIso_hom T c₀ d'₀, lift_fst,
              eComp_eHomWhiskerLeft, ← Category.assoc (_ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
            have h1 : (prodEnrichedFunctor T).map d₀ d'₀ ≫
                eHomWhiskerLeft SSet.{u} (d₀.fst ⨯ d₀.snd)
                  (Limits.prod.fst : d'₀.fst ⨯ d'₀.snd ⟶ d'₀.fst) =
                fst _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.fst d'₀.fst := by
              dsimp only [prodEnrichedFunctor]
              rw [Category.assoc, ← lift_fst (eHomWhiskerLeft SSet.{u} (d₀.fst ⨯ d₀.snd) Limits.prod.fst)
                (eHomWhiskerLeft SSet.{u} (d₀.fst ⨯ d₀.snd) Limits.prod.snd),
                ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc, tensorHom_fst]
            rw [h1, MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← eHomWhiskerLeft_whiskerRight_eComp,
              ← MonoidalCategory.tensorHom_def'_assoc,
              MonoidalCategory.tensorHom_def_assoc,
              MonoidalCategory.tensorHom_def_assoc,
              ← MonoidalCategory.comp_whiskerRight_assoc,
              enrichedHomProdIso_hom T c₀ d₀, lift_fst]
            rfl
          · change ((enrichedHomProdIso T c₀ d₀).hom ▷ _) ≫
                lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} c₀ d₀.fst d'₀.fst)
                  ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} c₀ d₀.snd d'₀.snd) ≫ snd _ _ =
              (_ ◁ (prodEnrichedFunctor T).map d₀ d'₀) ≫
                (eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd) ≫
                  (enrichedHomProdIso T c₀ d'₀).hom) ≫ snd _ _
            rw [lift_snd, Category.assoc (eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd)),
              enrichedHomProdIso_hom T c₀ d'₀, lift_snd,
              eComp_eHomWhiskerLeft, ← Category.assoc (_ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
            have h2 : (prodEnrichedFunctor T).map d₀ d'₀ ≫
                eHomWhiskerLeft SSet.{u} (d₀.fst ⨯ d₀.snd)
                  (Limits.prod.snd : d'₀.fst ⨯ d'₀.snd ⟶ d'₀.snd) =
                snd _ _ ≫ eHomWhiskerRight SSet.{u} Limits.prod.snd d'₀.snd := by
              dsimp only [prodEnrichedFunctor]
              rw [Category.assoc, ← lift_snd (eHomWhiskerLeft SSet.{u} (d₀.fst ⨯ d₀.snd) Limits.prod.fst)
                (eHomWhiskerLeft SSet.{u} (d₀.fst ⨯ d₀.snd) Limits.prod.snd),
                ← enrichedHomProdIso_hom, Iso.inv_hom_id_assoc, tensorHom_snd]
            rw [h2, MonoidalCategory.whiskerLeft_comp, Category.assoc,
              ← eHomWhiskerLeft_whiskerRight_eComp,
              ← MonoidalCategory.tensorHom_def'_assoc,
              MonoidalCategory.tensorHom_def_assoc,
              MonoidalCategory.tensorHom_def_assoc,
              ← MonoidalCategory.comp_whiskerRight_assoc,
              enrichedHomProdIso_hom T c₀ d₀, lift_snd]
            rfl
        let hf : 𝟙_ SSet.{u} ⟶ (c₀ ⟶[SSet.{u}] d₀.fst) ⊗ (c₀ ⟶[SSet.{u}] d₀.snd) :=
          ForgetEnrichment.homTo (C := ProdModel N) SSet.{u} f
        let hg : 𝟙_ SSet.{u} ⟶ (d₀ ⟶[SSet.{u}] d'₀) :=
          ForgetEnrichment.homTo (C := ProdModel N) SSet.{u} g
        have hInv : (hf ≫ (enrichedHomProdIso T c₀ d₀).inv ⊗ₘ
            hg ≫ (prodEnrichedFunctor T).map d₀ d'₀) ≫
            eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd) ≫
              (enrichedHomProdIso T c₀ d'₀).hom =
            (hf ⊗ₘ hg) ≫
              eComp SSet.{u} ((diagEnrichedFunctor N).obj c₀) d₀ d'₀ := by
          rw [MonoidalCategory.tensorHom_def, Category.assoc,
            MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hT,
            ← Category.assoc _ ((enrichedHomProdIso T c₀ d₀).hom ▷ _),
            ← MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def,
            Category.assoc ((enrichedHomProdIso T c₀ d₀).hom ▷ 𝟙_ SSet.{u}),
            ← Category.assoc _ ((enrichedHomProdIso T c₀ d₀).hom ▷ 𝟙_ SSet.{u}),
            ← MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, ← MonoidalCategory.tensorHom_def_assoc]
        have hInv' : ((λ_ (𝟙_ SSet.{u})).inv ≫ (hf ⊗ₘ hg)) ≫
              eComp SSet.{u} ((diagEnrichedFunctor N).obj c₀) d₀ d'₀ ≫
              (enrichedHomProdIso T c₀ d'₀).inv =
            ((λ_ (𝟙_ SSet.{u})).inv ≫
                (hf ≫ (enrichedHomProdIso T c₀ d₀).inv ⊗ₘ
                  hg ≫ (prodEnrichedFunctor T).map d₀ d'₀)) ≫
              eComp SSet.{u} c₀ (d₀.fst ⨯ d₀.snd) (d'₀.fst ⨯ d'₀.snd) := by
          rw [← cancel_mono (enrichedHomProdIso T c₀ d'₀).hom,
            Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            Category.assoc, Category.assoc, hInv]
        exact hInv' }

private theorem diagProd_isQuillenAdjunction {N : Type (u + 1)} [Category.{u} N] [ModelCategory N]
    [EnrichedOrdinaryCategory SSet.{u} N] [HasBinaryProducts N]
    (T : SimplicialTensorCotensor (C := N)) :
    letI := forgetModelCategory N
    letI := forgetModelCategory (ProdModel N)
    IsQuillenAdjunction (diagProdForgetAdjunction T) := by
  let := forgetModelCategory N
  let := forgetModelCategory (ProdModel N)
  let eN : ForgetEnrichment SSet.{u} N ≌ N := ForgetEnrichment.equiv SSet.{u}
  let eP : ForgetEnrichment SSet.{u} (ProdModel N) ≌ ProdModel N :=
    ForgetEnrichment.equiv SSet.{u}
  have hMap (a b : ForgetEnrichment SSet.{u} N) (f : a ⟶ b) :
      eP.functor.map ((diagEnrichedFunctor N).forget.map f) =
        ⟨eN.functor.map f, eN.functor.map f⟩ := by
    apply ProdModel.Hom.ext
    · change (eHomEquiv SSet.{u}).symm
        ((ForgetEnrichment.homTo SSet.{u} f ≫ lift (𝟙 _) (𝟙 _)) ≫ fst _ _) = _
      simp [eN, ForgetEnrichment.equiv, lift_fst]
    · change (eHomEquiv SSet.{u}).symm
        ((ForgetEnrichment.homTo SSet.{u} f ≫ lift (𝟙 _) (𝟙 _)) ≫ snd _ _) = _
      simp [eN, ForgetEnrichment.equiv, lift_snd]
  refine ⟨fun a b f hf ↦ ?_, fun a b f hf ↦ ?_⟩
  · have hc : cofibrations N (eN.functor.map f) :=
      (cofibration_iff _).1 ((forgetModel_cofibration_iff f).1 ((cofibration_iff _).2 hf))
    rw [← cofibration_iff, forgetModel_cofibration_iff, hMap]
    exact (cofibration_iff _).2 ⟨hc, hc⟩
  · have hc : cofibrations N (eN.functor.map f) :=
      (cofibration_iff _).1 ((forgetModel_cofibration_iff f).1 ((cofibration_iff _).2 hf.1))
    have hw : weakEquivalences N (eN.functor.map f) :=
      (weakEquivalence_iff _).1 ((forgetModel_weakEquivalence_iff f).1 ((weakEquivalence_iff _).2 hf.2))
    refine ⟨?_, ?_⟩
    · rw [← cofibration_iff, forgetModel_cofibration_iff, hMap]
      exact (cofibration_iff _).2 ⟨hc, hc⟩
    · rw [← weakEquivalence_iff, forgetModel_weakEquivalence_iff, hMap]
      exact (weakEquivalence_iff _).2 ⟨hw, hw⟩

/-- For any locally presentable simplicial model category `N`, the coherent
bifibrant nerve `C₀ = modelBifibrantNerve N` admits a binary product
`mul₀ : C₀ ⊗ C₀ ⟶ C₀` right adjoint to the diagonal `lift (𝟙 C₀) (𝟙 C₀)`. -/
theorem exists_cartesianProduct_modelBifibrantNerve
    {N : Type (u + 1)} [Category.{u} N] [ModelCategory N]
    [EnrichedOrdinaryCategory SSet.{u} N] [IsLocallyPresentable.{u} N]
    (hN : IsSimplicialModelCategory.{u} N) :
    ∃ mul₀ : (modelBifibrantNerve.{u,u+1,u} N) ⊗ (modelBifibrantNerve.{u,u+1,u} N) ⟶
        modelBifibrantNerve.{u,u+1,u} N,
      IsQuasicategoryLeftAdjoint (lift (𝟙 _) (𝟙 _)) mul₀ := by
  let := forgetModelCategory N
  let := forgetModelCategory (ProdModel N)
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} (C := N)
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} (C := ProdModel N)
  obtain ⟨T, hT⟩ := hN
  let hC : HomAxioms.{u, u + 1} N := homAxiomsOfSimplicialModel T hT
  let hD : HomAxioms.{u, u + 1} (ProdModel N) := homAxiomsProdModel T hT
  let F := diagEnrichedFunctor N
  let G := prodEnrichedFunctor T
  let adj := diagProdForgetAdjunction T
  let q : IsQuillenAdjunction adj := diagProd_isQuillenAdjunction T
  let A : SplitUniverseQuillen.EnrichedAdjunction F G := diagProdEnrichedAdjunction T
  -- Work on the lifted bifibrant nerves `B₁ = bifibrant (lifted N)` and `B₂ = bifibrant (lifted (ProdModel N))`
  let adjQ := SplitUniverseQuillen.liftedAdjunction q hC hD A
  let B₁ := DerivedQuillenAdjunction.bifibrant (SplitUniverseQuillen.lifted.{u, u + 1} N)
  let B₂ := DerivedQuillenAdjunction.bifibrant (SplitUniverseQuillen.lifted.{u, u + 1} (ProdModel N))
  let Fup := SplitUniverseQuillen.liftFunctor.{u, u + 1} N F
  -- Step 1: obtain a right associated functor `g` of `adjQ` from `ReplacementMaps`
  obtain ⟨_, g, _, J, _, hJ⟩ := DerivedQuillenAdjunction.ReplacementMaps.exists_derivedTransitionCylinders
    (SplitUniverseQuillen.liftQuillen F G q) hC.lift hD.lift
    (r := SplitUniverseQuillen.originalReplacementMaps q) A.lift
  have hgRight : adjQ.IsAssociatedRight g := by
    refine ⟨J, fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (coherentNerveVertexEquiv B₂).symm.surjective y
    rw [hJ]
    exact (SplitUniverseQuillen.originalReplacementMaps q).rightEdge_isCartesian
      (q := SplitUniverseQuillen.liftQuillen F G q) (hC := hC.lift) (hD := hD.lift) A.lift y
  -- Step 2: `F` preserves bifibrant objects strictly, giving `Fbif : B₁ ⟶ B₂`
  have hBifDiag (x : B₁) : DerivedQuillenAdjunction.IsBifibrant
      (SplitUniverseQuillen.lifted.{u, u + 1} (ProdModel N)) (⟨x.val, x.val⟩ : ProdModel N) := by
    let x₀ : N := x.val
    rw [SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := ProdModel N)]
    have hx := (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) x₀).1 x.property
    have hxC : IsCofibrant x₀ := (forgetModel_isCofibrant_iff x₀).1 hx.1
    have hxF : IsFibrant x₀ := (forgetModel_isFibrant_iff x₀).1 hx.2
    exact ⟨(forgetModel_isCofibrant_iff (⟨x₀, x₀⟩ : ProdModel N)).2
        ((prodModel_isCofibrant_iff ⟨x₀, x₀⟩).2 ⟨hxC, hxC⟩),
      (forgetModel_isFibrant_iff (⟨x₀, x₀⟩ : ProdModel N)).2
        ((prodModel_isFibrant_iff ⟨x₀, x₀⟩).2 ⟨hxF, hxF⟩)⟩
  let Fbif : B₁ ⟶ B₂ :=
    { obj := fun x ↦ ⟨⟨x.val, x.val⟩, hBifDiag x⟩
      map := fun x y ↦ Fup.map x.val y.val
      map_id := fun x ↦ Fup.map_id x.val
      map_comp := fun x y z ↦ Fup.map_comp x.val y.val z.val }
  -- Step 3: `simplicialCollage Fbif ≅ DerivedQuillenAdjunction.collage Fup`
  let fCollage : simplicialCollage Fbif ⟶ DerivedQuillenAdjunction.collage Fup :=
    { obj := Sum.elim (fun x ↦ ⟨Sum.inl x.val, x.property⟩) (fun y ↦ ⟨Sum.inr y.val, y.property⟩)
      map := fun a b ↦ match a, b with
        | Sum.inl _, Sum.inl _ => 𝟙 _
        | Sum.inr _, Sum.inr _ => 𝟙 _
        | Sum.inl _, Sum.inr _ => 𝟙 _
        | Sum.inr _, Sum.inl _ => 𝟙 _
      map_id := fun a ↦ by cases a <;> exact Category.comp_id _
      map_comp := fun a b c ↦ by
        cases a <;> cases b <;> cases c <;>
        · simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl }
  let eCollageObj : simplicialCollage Fbif ≃ DerivedQuillenAdjunction.collage Fup :=
    { toFun := Sum.elim (fun x ↦ ⟨Sum.inl x.val, x.property⟩) (fun y ↦ ⟨Sum.inr y.val, y.property⟩)
      invFun := fun z ↦ match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      left_inv := fun a ↦ by cases a <;> rfl
      right_inv := fun z ↦ by rcases z with ⟨x | y, h⟩ <;> rfl }
  let collageIso : simplicialCollage Fbif ≅ DerivedQuillenAdjunction.collage Fup :=
    simplicialIsoOfHomIso fCollage eCollageObj (fun _ ↦ rfl)
      (fun a b ↦ by cases a <;> cases b <;> exact inferInstanceAs (IsIso (𝟙 _)))
  have hCollageOver :
      simplicialNerveFunctor.map collageIso.hom ≫ adjQ.projection =
        (coherentCollageCorrespondence Fbif).projection := by
    change simplicialNerveFunctor.map collageIso.hom ≫
        simplicialNerveFunctor.map (DerivedQuillenAdjunction.projection Fup) ≫ _ =
      simplicialNerveFunctor.map (enrichedCollageProjection Fbif) ≫ _
    rw [← Category.assoc, ← Functor.map_comp]
    congr 2
    refine EnrichedFunctor.ext SSet.{u + 1} (fun a ↦ by cases a <;> rfl) fun a b ↦ ?_
    let (x y : discreteSimplicialInterval.{u + 1}) (n : SimplexCategoryᵒᵖ) :
        Subsingleton ((x ⟶[SSet.{u + 1}] y).obj n) :=
      inferInstanceAs (Subsingleton ((show ULift.{u + 1} (Fin 2) from x) ⟶
        (show ULift.{u + 1} (Fin 2) from y)))
    cases a <;> cases b <;>
    · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
      exact Subsingleton.elim _ _
  have hCollageSrc :
      (coherentCollageCorrespondence Fbif).sourceInclusion ≫
        simplicialNerveFunctor.map collageIso.hom = adjQ.sourceInclusion := by
    rw [coherentCollageCorrespondence_sourceInclusion]
    change simplicialNerveFunctor.map (collageSource Fbif) ≫
        simplicialNerveFunctor.map collageIso.hom =
      (DerivedQuillenAdjunction.correspondence Fup).sourceInclusion
    rw [DerivedQuillenAdjunction.correspondence_sourceInclusion, ← Functor.map_comp]
    congr 1
  have hCollageTgt :
      (coherentCollageCorrespondence Fbif).targetInclusion ≫
        simplicialNerveFunctor.map collageIso.hom = adjQ.targetInclusion := by
    rw [coherentCollageCorrespondence_targetInclusion]
    change simplicialNerveFunctor.map (collageTarget Fbif) ≫
        simplicialNerveFunctor.map collageIso.hom =
      (DerivedQuillenAdjunction.correspondence Fup).targetInclusion
    rw [DerivedQuillenAdjunction.correspondence_targetInclusion, ← Functor.map_comp]
    congr 1
  have hKan1 : ∀ x y : B₁, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun x y ↦ hC.lift.kanComplex (ForgetEnrichment.of SSet.{u + 1} x.val)
      (ForgetEnrichment.of SSet.{u + 1} y.val)
  have hKan2 : ∀ x y : B₂, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun x y ↦ hD.lift.kanComplex (ForgetEnrichment.of SSet.{u + 1} x.val)
      (ForgetEnrichment.of SSet.{u + 1} y.val)
  have hfLeft : adjQ.IsAssociatedLeft (simplicialNerveFunctor.map Fbif) := by
    obtain ⟨K, hK⟩ := coherentCollage_isAssociatedLeft hKan1 hKan2 Fbif
    let tIso := simplicialNerveFunctor.mapIso collageIso
    refine ⟨{
      hom := K.hom ≫ tIso.hom
      over := by
        dsimp only [tIso, Functor.mapIso_hom]
        rw [Category.assoc, hCollageOver, K.over]
      atSource := by
        dsimp only [tIso, Functor.mapIso_hom]
        rw [← Category.assoc, K.atSource, hCollageSrc]
      atTarget := by
        dsimp only [tIso, Functor.mapIso_hom]
        rw [← Category.assoc, K.atTarget, Category.assoc, hCollageTgt] }, ?_⟩
    intro x
    have hcoc := hK x
    -- `tIso.hom` is an iso over `Δ[1]`, so pushing a cocartesian edge along `tIso.hom` preserves cocartesianness
    have hpb' : IsPullback tIso.inv adjQ.projection
        (coherentCollageCorrespondence Fbif).projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by
        dsimp only [tIso, Functor.mapIso_inv]
        rw [Category.comp_id, ← hCollageOver, ← Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp]⟩
    apply HigherToposTheory.isCocartesianEdge_of_isPullback hpb'
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hcoc
  -- Step 4: identify `modelBifibrantNerve N ≅ (N).obj B₁` and `B₁ × B₁ ≅ B₂`
  let eB₁ : modelBifibrantNerve.{u, u + 1, u} N ≅ simplicialNerveFunctor.obj B₁ := by
    let eObj : BifibrantObjectsSimplicial N ≃ B₁ :=
      { toFun := fun x ↦ ⟨x.down.obj,
          (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) x.down.obj).2
            ⟨(forgetModel_isCofibrant_iff x.down.obj).2 x.down.property.1,
             (forgetModel_isFibrant_iff x.down.obj).2 x.down.property.2⟩⟩
        invFun := fun y ↦
          let y₀ : N := y.val
          ULift.up ⟨y₀,
            (forgetModel_isCofibrant_iff y₀).1
              ((SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) y₀).1 y.property).1,
            (forgetModel_isFibrant_iff y₀).1
              ((SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) y₀).1 y.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let fB₁ : SplitUniverseQuillen.lifted.{u, u + 1} (BifibrantObjectsSimplicial N) ⟶ B₁ :=
      { obj := eObj
        map := fun _ _ ↦ 𝟙 _
        map_id := fun _ ↦ Category.comp_id _
        map_comp := fun _ _ _ ↦ by
          simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]; rfl }
    let catIso : SplitUniverseQuillen.lifted.{u, u + 1} (BifibrantObjectsSimplicial N) ≅ B₁ :=
      simplicialIsoOfHomIso fB₁ eObj (fun _ ↦ rfl) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
    exact (modelBifibrantNerveIso N) ≪≫
      (SplitUniverseQuillen.nerveLiftIso.{u, u + 1} (BifibrantObjectsSimplicial N)).symm ≪≫
      simplicialNerveFunctor.mapIso catIso
  let eProdCat : SimplicialCategoryProduct.obj B₁ B₁ ≅ B₂ := by
    let eObj : (B₁ × B₁) ≃ B₂ :=
      { toFun := fun p ↦ ⟨⟨p.1.val, p.2.val⟩, by
          let x₁ : N := p.1.val
          let x₂ : N := p.2.val
          rw [SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := ProdModel N)]
          have h1 := (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) x₁).1 p.1.property
          have h2 := (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) x₂).1 p.2.property
          exact ⟨(forgetModel_isCofibrant_iff (⟨x₁, x₂⟩ : ProdModel N)).2
              ((prodModel_isCofibrant_iff ⟨x₁, x₂⟩).2
                ⟨(forgetModel_isCofibrant_iff x₁).1 h1.1, (forgetModel_isCofibrant_iff x₂).1 h2.1⟩),
            (forgetModel_isFibrant_iff (⟨x₁, x₂⟩ : ProdModel N)).2
              ((prodModel_isFibrant_iff ⟨x₁, x₂⟩).2
                ⟨(forgetModel_isFibrant_iff x₁).1 h1.2, (forgetModel_isFibrant_iff x₂).1 h2.2⟩)⟩⟩
        invFun := fun y ↦
          let y₀ : ProdModel N := y.val
          let hy := (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := ProdModel N) y₀).1 y.property
          let hC := (prodModel_isCofibrant_iff y₀).1 ((forgetModel_isCofibrant_iff y₀).1 hy.1)
          let hF := (prodModel_isFibrant_iff y₀).1 ((forgetModel_isFibrant_iff y₀).1 hy.2)
          (⟨y₀.fst, (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) y₀.fst).2
              ⟨(forgetModel_isCofibrant_iff y₀.fst).2 hC.1, (forgetModel_isFibrant_iff y₀.fst).2 hF.1⟩⟩,
           ⟨y₀.snd, (SplitUniverseQuillen.bifibrant_lift_iff.{u, u + 1} (T := N) y₀.snd).2
              ⟨(forgetModel_isCofibrant_iff y₀.snd).2 hC.2, (forgetModel_isFibrant_iff y₀.snd).2 hF.2⟩⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let L := SSet.uliftFunctor.{u + 1, u}
    let μIso (X Y : SSet.{u}) : (L).obj X ⊗ (L).obj Y ≅ (L).obj (X ⊗ Y) :=
      asIso (Functor.LaxMonoidal.μ L X Y)
    let fProd : SimplicialCategoryProduct.obj B₁ B₁ ⟶ B₂ :=
      { obj := eObj
        map := fun p q ↦
          let p1 : N := p.1.val
          let p2 : N := p.2.val
          let q1 : N := q.1.val
          let q2 : N := q.2.val
          (μIso (p1 ⟶[SSet.{u}] q1) (p2 ⟶[SSet.{u}] q2)).hom
        map_id := fun p ↦ by
          let p1 : N := p.1.val
          let p2 : N := p.2.val
          change lift (Functor.LaxMonoidal.ε L ≫ (L).map (eId SSet.{u} p1))
              (Functor.LaxMonoidal.ε L ≫ (L).map (eId SSet.{u} p2)) ≫
              Functor.LaxMonoidal.μ L _ _ =
            Functor.LaxMonoidal.ε L ≫ (L).map (lift (eId SSet.{u} p1) (eId SSet.{u} p2))
          apply (cancel_mono (Functor.OplaxMonoidal.δ L (p1 ⟶[SSet.{u}] p1) (p2 ⟶[SSet.{u}] p2))).1
          rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst, Category.assoc, Category.assoc, Functor.OplaxMonoidal.δ_fst,
              ← CategoryTheory.Functor.map_comp, lift_fst]
          · rw [lift_snd, Category.assoc, Category.assoc, Functor.OplaxMonoidal.δ_snd,
              ← CategoryTheory.Functor.map_comp, lift_snd]
        map_comp := fun p q r ↦ by
          let p1 : N := p.1.val; let p2 : N := p.2.val
          let q1 : N := q.1.val; let q2 : N := q.2.val
          let r1 : N := r.1.val; let r2 : N := r.2.val
          change lift ((fst _ _ ⊗ₘ fst _ _) ≫ Functor.LaxMonoidal.μ L _ _ ≫
                (L).map (eComp SSet.{u} p1 q1 r1))
              ((snd _ _ ⊗ₘ snd _ _) ≫ Functor.LaxMonoidal.μ L _ _ ≫
                (L).map (eComp SSet.{u} p2 q2 r2)) ≫
              Functor.LaxMonoidal.μ L (p1 ⟶[SSet.{u}] r1) (p2 ⟶[SSet.{u}] r2) =
            (Functor.LaxMonoidal.μ L (p1 ⟶[SSet.{u}] q1) (p2 ⟶[SSet.{u}] q2) ⊗ₘ
              Functor.LaxMonoidal.μ L (q1 ⟶[SSet.{u}] r1) (q2 ⟶[SSet.{u}] r2)) ≫
              Functor.LaxMonoidal.μ L _ _ ≫
              (L).map (lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u} p1 q1 r1)
                ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u} p2 q2 r2))
          have hμfst (X Y : SSet.{u}) :
              Functor.LaxMonoidal.μ L X Y ≫ (L).map (fst X Y) = fst ((L).obj X) ((L).obj Y) := by
            rw [← Functor.OplaxMonoidal.δ_fst L X Y, Functor.Monoidal.μ_δ_assoc]
          have hμsnd (X Y : SSet.{u}) :
              Functor.LaxMonoidal.μ L X Y ≫ (L).map (snd X Y) = snd ((L).obj X) ((L).obj Y) := by
            rw [← Functor.OplaxMonoidal.δ_snd L X Y, Functor.Monoidal.μ_δ_assoc]
          apply (cancel_mono (Functor.OplaxMonoidal.δ L (p1 ⟶[SSet.{u}] r1) (p2 ⟶[SSet.{u}] r2))).1
          rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst, Category.assoc, Category.assoc, Category.assoc,
              Functor.OplaxMonoidal.δ_fst, ← CategoryTheory.Functor.map_comp, lift_fst,
              CategoryTheory.Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              hμfst, hμfst]
          · rw [lift_snd, Category.assoc, Category.assoc, Category.assoc,
              Functor.OplaxMonoidal.δ_snd, ← CategoryTheory.Functor.map_comp, lift_snd,
              CategoryTheory.Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              hμsnd, hμsnd] }
    exact simplicialIsoOfHomIso fProd eObj (fun _ ↦ rfl)
      (fun p q ↦
        let p1 : N := p.1.val
        let p2 : N := p.2.val
        let q1 : N := q.1.val
        let q2 : N := q.2.val
        inferInstanceAs (IsIso (μIso (p1 ⟶[SSet.{u}] q1) (p2 ⟶[SSet.{u}] q2)).hom))
  let e₂ : (modelBifibrantNerve.{u, u + 1, u} N) ⊗ (modelBifibrantNerve.{u, u + 1, u} N) ≅
      simplicialNerveFunctor.obj B₂ :=
    (eB₁ ⊗ᵢ eB₁) ≪≫ coherentNerveProductIso B₁ B₁ ≪≫ simplicialNerveFunctor.mapIso eProdCat
  -- Step 5: check `eB₁.hom ≫ (N).map Fbif ≫ e₂.inv = lift (𝟙 _) (𝟙 _)`
  have hDiagEq : eB₁.hom ≫ simplicialNerveFunctor.map Fbif ≫ e₂.inv = lift (𝟙 _) (𝟙 _) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    dsimp only [e₂, Iso.trans_hom, tensorIso_hom]
    rw [← Category.assoc, ← Category.assoc]
    have hComp : lift (𝟙 (modelBifibrantNerve.{u, u + 1, u} N)) (𝟙 _) ≫ (eB₁.hom ⊗ₘ eB₁.hom) =
        eB₁.hom ≫ lift (𝟙 _) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hComp, Category.assoc, Category.assoc]
    congr 1
    let diagB₁ : B₁ ⟶ SimplicialCategoryProduct.obj B₁ B₁ :=
      { obj := fun x ↦ (x, x)
        map := fun _ _ ↦ lift (𝟙 _) (𝟙 _)
        map_id := fun x ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · change (eId SSet.{u + 1} x ≫ lift (𝟙 _) (𝟙 _)) ≫ fst _ _ =
              lift (eId SSet.{u + 1} x) (eId SSet.{u + 1} x) ≫ fst _ _
            simp
          · change (eId SSet.{u + 1} x ≫ lift (𝟙 _) (𝟙 _)) ≫ snd _ _ =
              lift (eId SSet.{u + 1} x) (eId SSet.{u + 1} x) ≫ snd _ _
            simp
        map_comp := fun x y z ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · change (eComp SSet.{u + 1} x y z ≫ lift (𝟙 _) (𝟙 _)) ≫ fst _ _ =
              (lift (𝟙 _) (𝟙 _) ⊗ₘ lift (𝟙 _) (𝟙 _)) ≫
                lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u + 1} x y z)
                  ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u + 1} x y z) ≫ fst _ _
            rw [Category.assoc, lift_fst, Category.comp_id, lift_fst,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc, lift_fst, lift_fst,
              id_tensorHom_id, Category.id_comp]
          · change (eComp SSet.{u + 1} x y z ≫ lift (𝟙 _) (𝟙 _)) ≫ snd _ _ =
              (lift (𝟙 _) (𝟙 _) ⊗ₘ lift (𝟙 _) (𝟙 _)) ≫
                lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{u + 1} x y z)
                  ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{u + 1} x y z) ≫ snd _ _
            rw [Category.assoc, lift_snd, Category.comp_id, lift_snd,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc, lift_snd, lift_snd,
              id_tensorHom_id, Category.id_comp] }
    have hDiagProd : diagB₁ ≫ eProdCat.hom = Fbif := by
      refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun x y ↦ ?_
      rw [eqToHom_refl, Category.comp_id]
      let x₀ : N := x.val
      let y₀ : N := y.val
      let L := SSet.uliftFunctor.{u + 1, u}
      change lift (𝟙 _) (𝟙 _) ≫
          Functor.LaxMonoidal.μ L (x₀ ⟶[SSet.{u}] y₀) (x₀ ⟶[SSet.{u}] y₀) =
        (L).map (lift (𝟙 _) (𝟙 _))
      apply (cancel_mono (Functor.OplaxMonoidal.δ L (x₀ ⟶[SSet.{u}] y₀)
        (x₀ ⟶[SSet.{u}] y₀))).1
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, Functor.OplaxMonoidal.δ_fst,
          ← CategoryTheory.Functor.map_comp, lift_fst, CategoryTheory.Functor.map_id]
      · rw [lift_snd, Category.assoc, Functor.OplaxMonoidal.δ_snd,
          ← CategoryTheory.Functor.map_comp, lift_snd, CategoryTheory.Functor.map_id]
    have hDiagNerve : lift (𝟙 (simplicialNerveFunctor.obj B₁)) (𝟙 _) ≫
        (coherentNerveProductIso B₁ B₁).hom = simplicialNerveFunctor.map diagB₁ := by
      rw [← Iso.eq_comp_inv]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, ← coherentNerveProductIso_π₁,
          Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp]
        have h1 : diagB₁ ≫ SimplicialCategoryProduct.π₁ B₁ B₁ = 𝟙 B₁ := by
          refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun _ _ ↦ ?_
          rw [eqToHom_refl, Category.comp_id]
          exact lift_fst (𝟙 _) (𝟙 _)
        rw [h1, CategoryTheory.Functor.map_id]
      · rw [lift_snd, Category.assoc, ← coherentNerveProductIso_π₂,
          Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp]
        have h2 : diagB₁ ≫ SimplicialCategoryProduct.π₂ B₁ B₁ = 𝟙 B₁ := by
          refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun _ _ ↦ ?_
          rw [eqToHom_refl, Category.comp_id]
          exact lift_snd (𝟙 _) (𝟙 _)
        rw [h2, CategoryTheory.Functor.map_id]
    rw [← Category.assoc, hDiagNerve, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp,
      hDiagProd]
  refine ⟨e₂.hom ≫ g ≫ eB₁.inv, ?_⟩
  rw [← hDiagEq]
  exact isQuasicategoryLeftAdjoint_conjugate adjQ hfLeft hgRight eB₁ e₂

end BifibrantProduct

/-! ### 4. Dugger presentation assembly for HTT Proposition A.3.6.15 -/

section DuggerAssembly

/-- Combined HTT Proposition A.3.6.15 assembly from a left-proper simplicial
presentation `adj : L₀ ⊣ G₀` (`N ⇄ M`) with `HomotopicallySurjective hI adj`:
discharges the localized Quillen equivalence, `quillenRealization_isLocalization`,
the coherent binary product `mul₀` on `C₀ = modelBifibrantNerve N`,
`CartesianProductInterchange mul₀`, `CartesianMultiplication mul₀`,
`ProductComparison d r mul₀`, pointwise invertibility `hp`, `CartesianAt`,
`DiagonalEquivalences`, and the realized original mate equivalence — leaving
only `LocalizedWeakExponential` and pointwise right adjoints to `(- × a)`
(Adjoint Functor Theorem, HTT 5.5.2.9). -/
theorem isHomotopyLimit_zCone_of_duggerPresentation
    {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
    [Category.{u} N] [ModelCategory N] {L₀ : N ⥤ M} {G₀ : M ⥤ N} {adj : L₀ ⊣ G₀}
    [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N]
    {A : Type u} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    {d : ModelDiagram A M} (H : ModelHypotheses.{u,u+1,u,u} d)
    (q : IsQuillenAdjunction adj)
    {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
    (hN : IsSimplicialModelCategory.{u} N) (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj)
    (hw : ∀ a : A, LocalizedWeakExponential
      (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) (d.eval.app (diagonal a)))
    (hExp : ∀ (m : ModelCategory N), letI := m
      IsSimplicialModelCategory.{u} N →
        let C₀ := modelBifibrantNerve.{u,u+1,u} N
        ∀ (mul₀ : C₀ ⊗ C₀ ⟶ C₀),
          IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀ →
          ∀ a : C₀ _⦋0⦌, ∃ g : C₀ ⟶ C₀,
            IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (SSet.const a) ≫ mul₀) g) :
    IsHomotopyLimit d.zCone := by
  obtain ⟨D, J, _, _, hD, hJ⟩ := H.generators
  obtain ⟨T, hT⟩ := hN
  obtain ⟨m, _, ht, _, _, hI', ⟨R, sR, hR⟩, q', eqv⟩ :=
    exists_simplicialLocalizedQuillenEquivalence q hI hD hJ T hT hP hs
  let := m
  let := sR
  have hN' : IsSimplicialModelCategory.{u} N := ⟨T, ht⟩
  obtain ⟨J', sJ', hJ', hQ, _, _, hColim, hReflect⟩ :=
    H.exists_recognizedQuillenPresentation q' eqv hI' hR hN'
  let := sJ'
  let := hQ
  have hLoc : (realizationFunctor.{u+1,u,u} (quillenRealization hJ' hI' hR G₀)).IsLocalization
      (weakEquivalences M) :=
    quillenRealization_isLocalization q' eqv hJ' hI' hR hN'
  obtain ⟨mul₀, hMul⟩ := exists_cartesianProduct_modelBifibrantNerve hN'
  exact hReflect (isLimitDiagram_realizedZ_of_diagonalAdjunction.{u,u+1,u,u}
    hMul H.product hw (hExp m hN' mul₀ hMul) hColim)

/-- Corollary discharging `LocalizedWeakExponential` automatically from
`H.weakExponential` when each `d.Y.obj a` is fibrant. -/
theorem isHomotopyLimit_zCone_of_duggerPresentation_of_fibrantY
    {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M]
    [Category.{u} N] [ModelCategory N] {L₀ : N ⥤ M} {G₀ : M ⥤ N} {adj : L₀ ⊣ G₀}
    [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N]
    {A : Type u} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    {d : ModelDiagram A M} [∀ a : A, IsFibrant (d.Y.obj a)]
    (H : ModelHypotheses.{u,u+1,u,u} d)
    (q : IsQuillenAdjunction adj)
    {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
    (hN : IsSimplicialModelCategory.{u} N) (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj)
    (hExp : ∀ (m : ModelCategory N), letI := m
      IsSimplicialModelCategory.{u} N →
        let C₀ := modelBifibrantNerve.{u,u+1,u} N
        ∀ (mul₀ : C₀ ⊗ C₀ ⟶ C₀),
          IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀ →
          ∀ a : C₀ _⦋0⦌, ∃ g : C₀ ⟶ C₀,
            IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (SSet.const a) ≫ mul₀) g) :
    IsHomotopyLimit d.zCone :=
  isHomotopyLimit_zCone_of_duggerPresentation H q hI hN hP hs
    (fun a ↦ by
      have : IsFibrant ((second ⋙ d.Y).obj (diagonal a)) := ‹∀ a, IsFibrant (d.Y.obj a)› a
      exact (H.weakExponential a).localized) hExp

/-- Corollary discharging `LocalizedWeakExponential` automatically from
`H.weakExponential` when `M` is right proper (with no fibrancy assumption on `d.Y`). -/
theorem isHomotopyLimit_zCone_of_duggerPresentation_of_rightProper
    {M N : Type (u + 1)} [Category.{u} M] [ModelCategory M] [IsRightProper M]
    [Category.{u} N] [ModelCategory N] {L₀ : N ⥤ M} {G₀ : M ⥤ N} {adj : L₀ ⊣ G₀}
    [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N]
    [EnrichedOrdinaryCategory SSet.{u} N]
    {A : Type u} [PartialOrder A] [OrderTop A]
    [HasColimitsOfShape (BelowTop A) M] [HasLimitsOfShape (BelowTop A)ᵒᵖ M]
    {d : ModelDiagram A M} (H : ModelHypotheses.{u,u+1,u,u} d)
    (q : IsQuillenAdjunction adj)
    {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)
    (hN : IsSimplicialModelCategory.{u} N) (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj)
    (hExp : ∀ (m : ModelCategory N), letI := m
      IsSimplicialModelCategory.{u} N →
        let C₀ := modelBifibrantNerve.{u,u+1,u} N
        ∀ (mul₀ : C₀ ⊗ C₀ ⟶ C₀),
          IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (𝟙 C₀)) mul₀ →
          ∀ a : C₀ _⦋0⦌, ∃ g : C₀ ⟶ C₀,
            IsQuasicategoryLeftAdjoint (lift (𝟙 C₀) (SSet.const a) ≫ mul₀) g) :
    IsHomotopyLimit d.zCone :=
  isHomotopyLimit_zCone_of_duggerPresentation H q hI hN hP hs
    (fun a ↦ (H.weakExponential a).localized_of_rightProper) hExp

end DuggerAssembly

end

end HigherToposTheory.WeakExponentialLimit
