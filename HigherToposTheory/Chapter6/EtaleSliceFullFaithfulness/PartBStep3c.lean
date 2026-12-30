module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3b
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep2d
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 7c-1: Two-adjunction natural isomorphism criterion and homotopy natural isomorphisms -/

section TwoAdjunctionMiracle

set_option maxHeartbeats 600000 in
/-- **Two-adjunction natural isomorphism criterion.**
Given two adjunctions `adj₁ : L₁ ⊣ R₁` (`C₁ ⇄ D₁`) and `adj₂ : L₂ ⊣ R₂` (`C₂ ⇄ D₂`),
two equivalences `E : C₁ ≌ C₂` and `F : D₁ ≌ D₂`, and ANY natural isomorphism
`θ : R₁ ⋙ E.functor ≅ F.functor ⋙ R₂`, the `adj₂`-transpose of
`E.functor.map (adj₁.unit.app x) ≫ θ.hom.app (L₁.obj x)` is AUTOMATICALLY an isomorphism
`L₂.obj (E.functor.obj x) ≅ F.functor.obj (L₁.obj x)`! -/
private theorem isIso_homEquiv_symm_of_two_adjunctions_and_natIso
    {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁] [Category C₂] [Category D₂]
    {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} (adj₁ : L₁ ⊣ R₁)
    {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₂ : L₂ ⊣ R₂)
    (E : C₁ ≌ C₂) (F : D₁ ≌ D₂)
    (θ : R₁ ⋙ E.functor ≅ F.functor ⋙ R₂) (x : C₁) :
    IsIso ((adj₂.homEquiv (E.functor.obj x) (F.functor.obj (L₁.obj x))).symm
      (E.functor.map (adj₁.unit.app x) ≫ θ.hom.app (L₁.obj x))) := by
  let φ : L₂.obj (E.functor.obj x) ⟶ F.functor.obj (L₁.obj x) :=
    (adj₂.homEquiv (E.functor.obj x) (F.functor.obj (L₁.obj x))).symm
      (E.functor.map (adj₁.unit.app x) ≫ θ.hom.app (L₁.obj x))
  have hφ : adj₂.homEquiv _ _ φ = E.functor.map (adj₁.unit.app x) ≫ θ.hom.app (L₁.obj x) :=
    (adj₂.homEquiv _ _).apply_symm_apply _
  let y : D₁ := F.inverse.obj (L₂.obj (E.functor.obj x))
  let mE : E.functor.obj x ⟶ E.functor.obj (R₁.obj y) :=
    adj₂.unit.app (E.functor.obj x) ≫
      R₂.map (F.counitIso.inv.app (L₂.obj (E.functor.obj x))) ≫ θ.inv.app y
  let m : x ⟶ R₁.obj y := E.functor.preimage mE
  have hm : E.functor.map m = mE := E.functor.map_preimage mE
  let g : L₁.obj x ⟶ y := (adj₁.homEquiv x y).symm m
  have hg : adj₁.homEquiv x y g = m := (adj₁.homEquiv x y).apply_symm_apply m
  let ψ : F.functor.obj (L₁.obj x) ⟶ L₂.obj (E.functor.obj x) :=
    F.functor.map g ≫ F.counitIso.hom.app (L₂.obj (E.functor.obj x))
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · apply (adj₂.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, hφ, Adjunction.homEquiv_unit, R₂.map_id]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [Category.comp_id]
    dsimp only [ψ]
    rw [R₂.map_comp, Category.assoc, ← Category.assoc (θ.hom.app (L₁.obj x)),
      show R₂.map (F.functor.map g) = (F.functor ⋙ R₂).map g from rfl,
      ← θ.hom.naturality g, Category.assoc, ← Category.assoc (E.functor.map (adj₁.unit.app x)),
      show (R₁ ⋙ E.functor).map g = E.functor.map (R₁.map g) from rfl,
      ← E.functor.map_comp, ← adj₁.homEquiv_unit x y g, hg, hm]
    dsimp only [mE]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← R₂.map_comp, Iso.inv_hom_id_app]
    dsimp only [Functor.id_obj]
    rw [R₂.map_id]
    exact Category.comp_id _
  · apply F.inverse.map_injective
    apply (cancel_epi (F.unitIso.hom.app (L₁.obj x))).1
    apply (cancel_mono (F.unitIso.inv.app (L₁.obj x))).1
    rw [F.inverse.map_id]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [Category.comp_id, Iso.hom_inv_id_app, F.inverse.map_comp]
    have hψL : F.unitIso.hom.app (L₁.obj x) ≫ F.inverse.map ψ = g := by
      dsimp only [ψ]
      rw [F.inverse.map_comp, ← Category.assoc]
      change (F.unitIso.hom.app (L₁.obj x) ≫ (F.functor ⋙ F.inverse).map g) ≫ _ = g
      rw [← F.unitIso.hom.naturality g, Category.assoc]
      have hRt : F.unitIso.hom.app y ≫ F.inverse.map (F.counitIso.hom.app (L₂.obj (E.functor.obj x))) =
          𝟙 y := F.toAdjunction.right_triangle_components (L₂.obj (E.functor.obj x))
      rw [hRt]
      exact Category.comp_id g
    rw [← Category.assoc, hψL]
    apply (adj₁.homEquiv x (L₁.obj x)).injective
    apply E.functor.map_injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, hg,
      E.functor.map_comp, E.functor.map_comp, hm, Adjunction.homEquiv_unit]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [R₁.map_id, Category.comp_id]
    dsimp only [mE]
    simp only [Category.assoc]
    have hNat1 : θ.inv.app y ≫ E.functor.map (R₁.map (F.inverse.map φ)) =
        R₂.map (F.functor.map (F.inverse.map φ)) ≫ θ.inv.app (F.inverse.obj (F.functor.obj (L₁.obj x))) :=
      (θ.inv.naturality (F.inverse.map φ)).symm
    rw [← Category.assoc (θ.inv.app y), hNat1, Category.assoc,
      ← Category.assoc (R₂.map (F.counitIso.inv.app _)), ← R₂.map_comp]
    have hCounitNat : F.counitIso.inv.app (L₂.obj (E.functor.obj x)) ≫ F.functor.map (F.inverse.map φ) =
        φ ≫ F.counitIso.inv.app (F.functor.obj (L₁.obj x)) :=
      (F.counitIso.inv.naturality φ).symm
    rw [hCounitNat, R₂.map_comp, Category.assoc, ← Category.assoc (adj₂.unit.app _),
      ← adj₂.homEquiv_unit (E.functor.obj x) (F.functor.obj (L₁.obj x)) φ, hφ, Category.assoc]
    let uF : L₁.obj x ⟶ F.inverse.obj (F.functor.obj (L₁.obj x)) := F.unitIso.hom.app (L₁.obj x)
    have hTri : F.counitIso.inv.app (F.functor.obj (L₁.obj x)) = F.functor.map uF := by
      have hT : F.functor.map uF ≫ F.counitIso.hom.app (F.functor.obj (L₁.obj x)) = 𝟙 _ :=
        F.toAdjunction.left_triangle_components (L₁.obj x)
      apply (cancel_mono (F.counitIso.hom.app (F.functor.obj (L₁.obj x)))).1
      rw [Iso.inv_hom_id_app]
      exact hT.symm
    rw [hTri]
    have hNat2 : θ.hom.app (L₁.obj x) ≫ R₂.map (F.functor.map uF) =
        E.functor.map (R₁.map uF) ≫ θ.hom.app (F.inverse.obj (F.functor.obj (L₁.obj x))) :=
      (θ.hom.naturality uF).symm
    have hθCancel : θ.hom.app (F.inverse.obj (F.functor.obj (L₁.obj x))) ≫
        θ.inv.app (F.inverse.obj (F.functor.obj (L₁.obj x))) = 𝟙 _ :=
      Iso.hom_inv_id_app θ (F.inverse.obj (F.functor.obj (L₁.obj x)))
    rw [reassoc_of% hNat2, reassoc_of% hθCancel,
      ← E.functor.map_comp, ← R₁.map_comp]
    have hU : uF ≫ F.unitIso.inv.app (L₁.obj x) = 𝟙 (L₁.obj x) :=
      Iso.hom_inv_id_app F.unitIso (L₁.obj x)
    rw [hU, R₁.map_id, E.functor.map_id]
    exact Category.comp_id _

private theorem isIso_homEquiv_symm_of_comp_isos
    {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {x x' : C} {y y' : D}
    (i₁ : x' ⟶ x) [IsIso i₁] (i₂ : y ⟶ y') [IsIso i₂]
    (g : x ⟶ R.obj y) (hg : IsIso ((adj.homEquiv x y).symm g)) :
    IsIso ((adj.homEquiv x' y').symm (i₁ ≫ g ≫ R.map i₂)) := by
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm]
  have : IsIso (L.map i₁) := L.map_isIso i₁
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this (@IsIso.comp_isIso _ _ _ _ _ _ _ hg inferInstance)

/-- A `SSet.Homotopy` whose pointwise edges are isomorphisms in `HomotopyCategory B` induces a
`NatIso : mapHomotopyCategory f ≅ mapHomotopyCategory g`. -/
private def natIso_of_homotopy {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B}
    (H : SSet.Homotopy f g)
    (hIso : ∀ a : A _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy a))) :
    mapHomotopyCategory f ≅ mapHomotopyCategory g := by
  have : ∀ x : A.HomotopyCategory, IsIso ((homotopyNatTransOfHomotopy H).app x) := by
    intro x
    induction x using HomotopyCategory.rec with | mk a
    exact hIso a
  have : IsIso (homotopyNatTransOfHomotopy H) := NatIso.isIso_of_isIso_app _
  exact asIso (homotopyNatTransOfHomotopy H)

private theorem mapHomotopyCategory_comp_map_local {X Y Z : SSet.{v}} (a : X ⟶ Y) (b : Y ⟶ Z)
    {x y : X _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (a ≫ b)).map φ =
      (mapHomotopyCategory b).map ((mapHomotopyCategory a).map φ) :=
  (Category.comp_id _).symm.trans
    (((IntervalCorrespondence.mapHomotopyCategoryCompIso a b).hom.naturality φ).trans (Category.id_comp _))

set_option maxHeartbeats 1200000 in
/-- Given a morphism of Cartesian fibrations over `Δ[1]` (`Φ_tot : M₁.total ⟶ M₂.total` sending
Cartesian edges of `M₁` to Cartesian edges of `M₂`) and Cartesian cylinders `J₁` (for `g₁`) and
`J₂` (for `g₂`), constructs a natural isomorphism `mapHomotopyCategory (g₁ ≫ Φ₀) ≅ mapHomotopyCategory (Φ₁ ≫ g₂)`
intertwining `J₁.edge y` with `J₂.edge (Φ₁ y)` on every vertex `y`. -/
private theorem exists_cartesian_cylinder_natIso
    {C₁ D₁ C₂ D₂ : SSet.{v}} [C₁.Quasicategory] [D₁.Quasicategory]
    [C₂.Quasicategory] [D₂.Quasicategory]
    (M₁ : IntervalCorrespondence C₁ D₁) (M₂ : IntervalCorrespondence C₂ D₂)
    [InnerFibration M₁.projection] [InnerFibration M₂.projection]
    [M₁.total.Quasicategory] [M₂.total.Quasicategory]
    [IsIso M₁.source] [IsIso M₁.target] [IsIso M₂.source] [IsIso M₂.target]
    (Φ_tot : M₁.total ⟶ M₂.total) (Φ₀ : C₁ ⟶ C₂) (Φ₁ : D₁ ⟶ D₂)
    (hSrc : M₁.sourceInclusion ≫ Φ_tot = Φ₀ ≫ M₂.sourceInclusion)
    (hTgt : M₁.targetInclusion ≫ Φ_tot = Φ₁ ≫ M₂.targetInclusion)
    (hCart : ∀ e : (Δ[1] : SSet.{v}) ⟶ M₁.total,
      IsCartesianEdge M₁.projection e → IsCartesianEdge M₂.projection (e ≫ Φ_tot))
    {g₁ : D₁ ⟶ C₁} (J₁ : M₁.Cylinder (g₁ ≫ M₁.sourceInclusion) M₁.targetInclusion)
    (hJ₁ : ∀ y : D₁ _⦋0⦌, IsCartesianEdge M₁.projection (IntervalCorrespondence.intervalEdge y ≫ J₁.hom))
    {g₂ : D₂ ⟶ C₂} (J₂ : M₂.Cylinder (g₂ ≫ M₂.sourceInclusion) M₂.targetInclusion)
    (hJ₂ : ∀ y : D₂ _⦋0⦌, IsCartesianEdge M₂.projection (IntervalCorrespondence.intervalEdge y ≫ J₂.hom)) :
    ∃ θ : mapHomotopyCategory (g₁ ≫ Φ₀) ≅ mapHomotopyCategory (Φ₁ ≫ g₂),
      ∀ y : D₁ _⦋0⦌,
        (mapHomotopyCategory M₂.sourceInclusion).map (θ.hom.app (HomotopyCategory.mk y)) ≫
          homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y)) =
          homMk (((J₁.edge y).map Φ_tot).ofEq
            (ConcreteCategory.congr_hom (NatTrans.congr_app hSrc (op ⦋0⦌)) (g₁.app (op ⦋0⦌) y))
            (ConcreteCategory.congr_hom (NatTrans.congr_app hTgt (op ⦋0⦌)) y)) := by
  have hRep2 := IntervalCorrespondence.representsRight J₂ hJ₂
  -- Helper: the edge `(J₁.edge y).map Φ_tot` with endpoints cast via `hSrc` and `hTgt`.
  have hSrcApp (y : D₁ _⦋0⦌) :
      Φ_tot.app (op ⦋0⦌) ((g₁ ≫ M₁.sourceInclusion).app (op ⦋0⦌) y) =
        M₂.sourceInclusion.app (op ⦋0⦌) ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hSrc (op ⦋0⦌)) (g₁.app (op ⦋0⦌) y)
  have hTgtApp (y : D₁ _⦋0⦌) :
      Φ_tot.app (op ⦋0⦌) (M₁.targetInclusion.app (op ⦋0⦌) y) =
        M₂.targetInclusion.app (op ⦋0⦌) (Φ₁.app (op ⦋0⦌) y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hTgt (op ⦋0⦌)) y
  let eΦ (y : D₁ _⦋0⦌) :
      Edge (M₂.sourceInclusion.app (op ⦋0⦌) ((g₁ ≫ Φ₀).app (op ⦋0⦌) y))
        (M₂.targetInclusion.app (op ⦋0⦌) (Φ₁.app (op ⦋0⦌) y)) :=
    ((J₁.edge y).map Φ_tot).ofEq (hSrcApp y) (hTgtApp y)
  have heΦ_yon (y : D₁ _⦋0⦌) :
      SSet.yonedaEquiv.symm (eΦ y).edge = (IntervalCorrespondence.intervalEdge y ≫ J₁.hom) ≫ Φ_tot := by
    change SSet.yonedaEquiv.symm ((J₁.edge y).map Φ_tot).edge = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, J₁.yonedaEquiv_symm_edge y]
  have heΦ_cart (y : D₁ _⦋0⦌) : IsCartesianEdge M₂.projection (SSet.yonedaEquiv.symm (eΦ y).edge) := by
    rw [heΦ_yon]; exact hCart _ (hJ₁ y)
  -- Factor `homMk (eΦ y)` through `J₂.edge (Φ₁ y)` using `hRep2`.
  have hBi2 (x : C₂ _⦋0⦌) (y : D₁ _⦋0⦌) :
      Function.Bijective (fun u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk ((Φ₁ ≫ g₂).app (op ⦋0⦌) y) ↦
        (mapHomotopyCategory M₂.sourceInclusion).map u ≫ homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y))) := by
    have h := hRep2 (HomotopyCategory.mk x) (HomotopyCategory.mk (Φ₁.app (op ⦋0⦌) y))
    convert! h using 1
    funext u
    exact congrArg (_ ≫ ·) (IntervalCorrespondence.rightHomotopyTrans_app J₂ (Φ₁.app (op ⦋0⦌) y)).symm
  -- Symmetrically, postcomposition with `homMk (eΦ y)` is also bijective because `eΦ y` is Cartesian!
  have hBi1 (x : C₂ _⦋0⦌) (y : D₁ _⦋0⦌) :
      Function.Bijective (fun u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) ↦
        (mapHomotopyCategory M₂.sourceInclusion).map u ≫ homMk (eΦ y)) := by
    have hIsoBi : Function.Bijective (fun u : HomotopyCategory.mk x ⟶
        HomotopyCategory.mk ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) ↦ (mapHomotopyCategory M₂.source).map u) := by
      let E := Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso M₂.source))
      have : (mapHomotopyCategory M₂.source).IsEquivalence := inferInstanceAs E.functor.IsEquivalence
      exact (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory M₂.source)).map_bijective _ _
    have hB := (bijective_postcomp_cartesianEdge M₂.projection
      (x := M₂.source.app (op ⦋0⦌) ((g₁ ≫ Φ₀).app (op ⦋0⦌) y))
      (y := M₂.target.app (op ⦋0⦌) (Φ₁.app (op ⦋0⦌) y)) (eΦ y) (heΦ_cart y)
      (M₂.source.app (op ⦋0⦌) x)).comp hIsoBi
    convert! hB using 1
    funext u
    exact congrArg (· ≫ homMk (eΦ y))
      (mapHomotopyCategory_comp_map_local M₂.source _ u)
  let θ_hom (y : D₁ _⦋0⦌) :
      HomotopyCategory.mk ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) ⟶ HomotopyCategory.mk ((Φ₁ ≫ g₂).app (op ⦋0⦌) y) :=
    ((hBi2 ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) y).2 (homMk (eΦ y))).choose
  have hθ_hom (y : D₁ _⦋0⦌) :
      (mapHomotopyCategory M₂.sourceInclusion).map (θ_hom y) ≫ homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y)) =
        homMk (eΦ y) :=
    ((hBi2 ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) y).2 (homMk (eΦ y))).choose_spec
  let θ_inv (y : D₁ _⦋0⦌) :
      HomotopyCategory.mk ((Φ₁ ≫ g₂).app (op ⦋0⦌) y) ⟶ HomotopyCategory.mk ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) :=
    ((hBi1 ((Φ₁ ≫ g₂).app (op ⦋0⦌) y) y).2 (homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y)))).choose
  have hθ_inv (y : D₁ _⦋0⦌) :
      (mapHomotopyCategory M₂.sourceInclusion).map (θ_inv y) ≫ homMk (eΦ y) =
        homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y)) :=
    ((hBi1 ((Φ₁ ≫ g₂).app (op ⦋0⦌) y) y).2 (homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y)))).choose_spec
  have hIso (y : D₁ _⦋0⦌) : IsIso (θ_hom y) := by
    refine ⟨⟨θ_inv y, ?_, ?_⟩⟩
    · apply (hBi1 ((g₁ ≫ Φ₀).app (op ⦋0⦌) y) y).1
      dsimp only
      rw [(mapHomotopyCategory M₂.sourceInclusion).map_comp,
        (mapHomotopyCategory M₂.sourceInclusion).map_id, Category.id_comp, Category.assoc,
        hθ_inv, hθ_hom]
    · apply (hBi2 ((Φ₁ ≫ g₂).app (op ⦋0⦌) y) y).1
      dsimp only
      rw [(mapHomotopyCategory M₂.sourceInclusion).map_comp,
        (mapHomotopyCategory M₂.sourceInclusion).map_id, Category.id_comp, Category.assoc,
        hθ_hom, hθ_inv]
  -- Naturality of `θ_hom` via injectivity of `hBi2` + naturality of `J₁.homotopyTrans` and `J₂.homotopyTrans`.
  let θ_iso : mapHomotopyCategory (g₁ ≫ Φ₀) ≅ mapHomotopyCategory (Φ₁ ≫ g₂) := by
    refine NatIso.ofComponents (fun y ↦ by
      induction y using HomotopyCategory.rec with | mk y
      exact @asIso _ _ _ _ (θ_hom y) (hIso y)) ?_
    intro x y u
    induction x using HomotopyCategory.rec with | mk x
    induction y using HomotopyCategory.rec with | mk y
    change (mapHomotopyCategory (g₁ ≫ Φ₀)).map u ≫ θ_hom y =
      θ_hom x ≫ (mapHomotopyCategory (Φ₁ ≫ g₂)).map u
    apply (hBi2 ((g₁ ≫ Φ₀).app (op ⦋0⦌) x) y).1
    dsimp only
    rw [(mapHomotopyCategory M₂.sourceInclusion).map_comp,
      (mapHomotopyCategory M₂.sourceInclusion).map_comp, Category.assoc, hθ_hom y]
    -- On RHS: push `M₂.sourceInclusion.map ((Φ₁ ≫ g₂).map u) ≫ J₂.edge (Φ₁ y)` via `J₂.homotopyTrans`.
    have hNat2 := J₂.homotopyTrans.naturality ((mapHomotopyCategory Φ₁).map u)
    change (mapHomotopyCategory (g₂ ≫ M₂.sourceInclusion)).map ((mapHomotopyCategory Φ₁).map u) ≫
        J₂.homotopyTrans.app (HomotopyCategory.mk (Φ₁.app (op ⦋0⦌) y)) =
      J₂.homotopyTrans.app (HomotopyCategory.mk (Φ₁.app (op ⦋0⦌) x)) ≫
        (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) at hNat2
    rw [J₂.homotopyTrans_app, J₂.homotopyTrans_app] at hNat2
    have hR1 : (mapHomotopyCategory M₂.sourceInclusion).map ((mapHomotopyCategory (Φ₁ ≫ g₂)).map u) =
        (mapHomotopyCategory (g₂ ≫ M₂.sourceInclusion)).map ((mapHomotopyCategory Φ₁).map u) := by
      rw [mapHomotopyCategory_comp_map_local Φ₁ g₂ u,
        mapHomotopyCategory_comp_map_local g₂ M₂.sourceInclusion _]
    have hRHS : (mapHomotopyCategory M₂.sourceInclusion).map (θ_hom x) ≫
        (mapHomotopyCategory M₂.sourceInclusion).map ((mapHomotopyCategory (Φ₁ ≫ g₂)).map u) ≫
          homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y)) =
        homMk (eΦ x) ≫ (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) := by
      calc (mapHomotopyCategory M₂.sourceInclusion).map (θ_hom x) ≫
            (mapHomotopyCategory M₂.sourceInclusion).map ((mapHomotopyCategory (Φ₁ ≫ g₂)).map u) ≫
              homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y))
        _ = (mapHomotopyCategory M₂.sourceInclusion).map (θ_hom x) ≫
            ((mapHomotopyCategory (g₂ ≫ M₂.sourceInclusion)).map ((mapHomotopyCategory Φ₁).map u) ≫
              homMk (J₂.edge (Φ₁.app (op ⦋0⦌) y))) := congrArg (_ ≫ ·) (congrArg (· ≫ _) hR1)
        _ = (mapHomotopyCategory M₂.sourceInclusion).map (θ_hom x) ≫
            (homMk (J₂.edge (Φ₁.app (op ⦋0⦌) x)) ≫
              (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u)) :=
            congrArg (_ ≫ ·) hNat2
        _ = ((mapHomotopyCategory M₂.sourceInclusion).map (θ_hom x) ≫
              homMk (J₂.edge (Φ₁.app (op ⦋0⦌) x))) ≫
              (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) :=
            (Category.assoc _ _ _).symm
        _ = homMk (eΦ x) ≫ (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) :=
            congrArg (· ≫ _) (hθ_hom x)
    rw [Category.assoc, hRHS]
    -- On LHS: push via `J₁.homotopyTrans` and `Φ_tot`.
    have hNat1 := congrArg (mapHomotopyCategory Φ_tot).map (J₁.homotopyTrans.naturality u)
    rw [(mapHomotopyCategory Φ_tot).map_comp, (mapHomotopyCategory Φ_tot).map_comp,
      J₁.homotopyTrans_app, J₁.homotopyTrans_app] at hNat1
    -- Transport `hNat1` across `hSrcApp` / `hTgtApp` (via `Edge.ofEq`).
    have hEqE (z : D₁ _⦋0⦌) :
        homMk (eΦ z) = eqToHom (congrArg HomotopyCategory.mk (hSrcApp z).symm) ≫
          (mapHomotopyCategory Φ_tot).map (homMk (J₁.edge z)) ≫
          eqToHom (congrArg HomotopyCategory.mk (hTgtApp z)) := by
      have key : ∀ {a b a' b' : M₂.total _⦋0⦌} (ha : a = a') (hb : b = b') (k : Edge a b),
          homMk (k.ofEq ha hb) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk k ≫
            eqToHom (congrArg HomotopyCategory.mk hb) := by
        rintro _ _ _ _ rfl rfl k
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      exact key (hSrcApp z) (hTgtApp z) ((J₁.edge z).map Φ_tot)
    have hPushEq {A B : SSet.{v}} [B.Quasicategory] {f₁ f₂ : A ⟶ B} (hf : f₁ = f₂)
        {a b : A _⦋0⦌} (v : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
        (mapHomotopyCategory f₂).map v =
          eqToHom (congrArg (fun k : A ⟶ B ↦ HomotopyCategory.mk (k.app (op ⦋0⦌) a)) hf.symm) ≫
          (mapHomotopyCategory f₁).map v ≫
          eqToHom (congrArg (fun k : A ⟶ B ↦ HomotopyCategory.mk (k.app (op ⦋0⦌) b)) hf) := by
      subst hf; simp
    have hEqSrc : (g₁ ≫ M₁.sourceInclusion) ≫ Φ_tot = (g₁ ≫ Φ₀) ≫ M₂.sourceInclusion := by
      rw [Category.assoc, hSrc, ← Category.assoc]
    have hS1' : (mapHomotopyCategory M₂.sourceInclusion).map ((mapHomotopyCategory (g₁ ≫ Φ₀)).map u) ≫
        eqToHom (congrArg HomotopyCategory.mk (hSrcApp y).symm) =
        eqToHom (congrArg HomotopyCategory.mk (hSrcApp x).symm) ≫
          (mapHomotopyCategory Φ_tot).map ((mapHomotopyCategory (g₁ ≫ M₁.sourceInclusion)).map u) := by
      rw [← mapHomotopyCategory_comp_map_local,
        ← mapHomotopyCategory_comp_map_local, hPushEq hEqSrc u]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hT1' : eqToHom (congrArg HomotopyCategory.mk (hTgtApp x)) ≫
        (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) =
        (mapHomotopyCategory Φ_tot).map ((mapHomotopyCategory M₁.targetInclusion).map u) ≫
          eqToHom (congrArg HomotopyCategory.mk (hTgtApp y)) := by
      rw [← mapHomotopyCategory_comp_map_local,
        ← mapHomotopyCategory_comp_map_local, hPushEq hTgt u]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    calc (mapHomotopyCategory M₂.sourceInclusion).map ((mapHomotopyCategory (g₁ ≫ Φ₀)).map u) ≫ homMk (eΦ y)
      _ = ((mapHomotopyCategory M₂.sourceInclusion).map ((mapHomotopyCategory (g₁ ≫ Φ₀)).map u) ≫
            eqToHom (congrArg HomotopyCategory.mk (hSrcApp y).symm)) ≫
          (mapHomotopyCategory Φ_tot).map (homMk (J₁.edge y)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hTgtApp y)) := by
          rw [hEqE y, Category.assoc]
      _ = eqToHom (congrArg HomotopyCategory.mk (hSrcApp x).symm) ≫
          ((mapHomotopyCategory Φ_tot).map ((mapHomotopyCategory (g₁ ≫ M₁.sourceInclusion)).map u) ≫
            (mapHomotopyCategory Φ_tot).map (homMk (J₁.edge y))) ≫
            eqToHom (congrArg HomotopyCategory.mk (hTgtApp y)) := by
          rw [hS1', Category.assoc, Category.assoc]
      _ = eqToHom (congrArg HomotopyCategory.mk (hSrcApp x).symm) ≫
          (mapHomotopyCategory Φ_tot).map (homMk (J₁.edge x)) ≫
          ((mapHomotopyCategory Φ_tot).map ((mapHomotopyCategory M₁.targetInclusion).map u) ≫
            eqToHom (congrArg HomotopyCategory.mk (hTgtApp y))) := by
          rw [hNat1, Category.assoc]
      _ = (eqToHom (congrArg HomotopyCategory.mk (hSrcApp x).symm) ≫
            (mapHomotopyCategory Φ_tot).map (homMk (J₁.edge x)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hTgtApp x))) ≫
          (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) := by
          rw [← hT1']; simp only [Category.assoc]
      _ = homMk (eΦ x) ≫ (mapHomotopyCategory M₂.targetInclusion).map ((mapHomotopyCategory Φ₁).map u) :=
          congrArg (· ≫ _) (hEqE x).symm
  exact ⟨θ_iso, fun y ↦ hθ_hom y⟩

set_option maxHeartbeats 600000 in
/-- Given a 2-simplex `τ : Δ[2] ⟶ largeCatInfinity`, its 2-cell edge `twoSimplexHomEdge τ`
induces a natural isomorphism `mapHomotopyCategory (L.map f₀₂) ≅ mapHomotopyCategory (L.map f₀₁ ≫ L.map f₁₂)`
whose component at `a : (catInfinity.lift C₀) _⦋0⦌` is the evaluation of `twoSimplexHomEdge τ` at `a`. -/
private theorem exists_natIso_of_twoSimplexHomEdge
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let H : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} :=
      SSet.yonedaEquiv τ
    let C₀ : SmallQuasicategory.{u + 1} := H.obj (thickObj 2 0)
    let C₁ : SmallQuasicategory.{u + 1} := H.obj (thickObj 2 1)
    let C₂ : SmallQuasicategory.{u + 1} := H.obj (thickObj 2 2)
    let f₀₁ : C₀.1 ⟶ C₁.1 := catInfinity.homVertexEquiv C₀ C₁
      ((H.map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌) (thickVert (thickPath (n := 2) 0 1 (by decide))))
    let f₁₂ : C₁.1 ⟶ C₂.1 := catInfinity.homVertexEquiv C₁ C₂
      ((H.map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌) (thickVert (thickPath (n := 2) 1 2 (by decide))))
    let f₀₂ : C₀.1 ⟶ C₂.1 := catInfinity.homVertexEquiv C₀ C₂
      ((H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌) (thickVert (thickPath (n := 2) 0 2 (by decide))))
    ∃ θ : mapHomotopyCategory (L.map f₀₂) ≅ mapHomotopyCategory (L.map f₀₁ ≫ L.map f₁₂),
      ∀ a : (catInfinity.lift C₀) _⦋0⦌,
        ∃ e_a : Edge ((L.map f₀₂).app (op ⦋0⦌) a) ((L.map f₀₁ ≫ L.map f₁₂).app (op ⦋0⦌) a),
          e_a.edge = (catInfinity.homInclusion C₀ C₂ ≫ evalAtVertex a (catInfinity.lift C₂)).app (op ⦋1⦌)
            (twoSimplexHomEdge τ).edge ∧
          θ.hom.app (HomotopyCategory.mk a) = homMk e_a := by
  intro L H C₀ C₁ C₂ f₀₁ f₁₂ f₀₂
  let eHom := twoSimplexHomEdge τ
  let kMap : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (catInfinity.lift C₀)).obj (catInfinity.lift C₂) :=
    SSet.yonedaEquiv.symm eHom.edge ≫ catInfinity.homInclusion C₀ C₂
  let K : catInfinity.lift C₀ ⊗ (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.lift C₂ :=
    MonoidalClosed.uncurry kMap
  have hVertMap (v : (C₀ ⟶[SSet.{u + 2}] C₂) _⦋0⦌) :
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm v ≫ catInfinity.homInclusion C₀ C₂) =
        fst (catInfinity.lift C₀) (Δ[0] : SSet.{u + 2}) ≫
          L.map (catInfinity.homVertexEquiv C₀ C₂ v) := by
    let tUnit : 𝟙_ SSet.{u + 2} ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
    have : IsIso tUnit :=
      ⟨isTerminalTensorUnit.from _, isTerminalTensorUnit.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_uncurry]
    apply (cancel_epi tUnit).1
    have h1 : tUnit ≫ SSet.yonedaEquiv.symm v =
        catInfinity.homPointEquiv C₀ C₂ (catInfinity.homVertexEquiv C₀ C₂ v) := by
      apply (SSet.unitHomEquiv _).injective
      have hL : SSet.unitHomEquiv _ (tUnit ≫ SSet.yonedaEquiv.symm v) = v := by
        change (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (tUnit.app (op ⦋0⦌) PUnit.unit) = v
        have h0 : tUnit.app (op ⦋0⦌) PUnit.unit = stdSimplex.obj₀Equiv.symm 0 := by
          apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        rw [h0, SSet.yonedaEquiv_symm_zero]; exact SSet.yonedaEquiv_const v
      rw [hL]
      exact (Equiv.symm_apply_apply (catInfinity.homVertexEquiv C₀ C₂) v).symm
    rw [← Category.assoc, h1, catInfinity.homPointEquiv_homInclusion]
    apply MonoidalClosed.uncurry_injective
    rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry]
    change MonoidalClosed.uncurry (curry' (L.map _)) =
      (catInfinity.lift C₀ ◁ tUnit) ≫ fst _ _ ≫ L.map _
    rw [← Category.assoc, whiskerLeft_fst]
    dsimp only [curry']; rw [MonoidalClosed.uncurry_curry]; rfl
  have hK0 : SSet.ι₀ ≫ K = L.map f₀₂ := by
    have h0 : SSet.ι₀ (X := catInfinity.lift C₀) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (catInfinity.lift C₀ ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀]; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i; rfl
    dsimp only [K, kMap]
    rw [h0, Category.assoc, ← uncurry_natural_left, ← Category.assoc]
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eHom.edge =
        SSet.yonedaEquiv.symm ((H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath (n := 2) 0 2 (by decide)))) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
      exact eHom.src_eq
    rw [hSrc, hVertMap, ← Category.assoc, lift_fst, Category.id_comp]
  have hCompVert : (H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
      (thickVert (thickPath (n := 2) 0 1 (by decide) ≫ thickPath (n := 2) 1 2 (by decide))) =
      (catInfinity.homVertexEquiv C₀ C₂).symm (f₀₁ ≫ f₁₂) := by
    have hP : SSet.yonedaEquiv.symm (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide) ≫
        thickPath.{u + 2} (n := 2) 1 2 (by decide))) =
        lift (SSet.yonedaEquiv.symm (thickVert (thickPath (n := 2) 0 1 (by decide))))
          (SSet.yonedaEquiv.symm (thickVert (thickPath (n := 2) 1 2 (by decide)))) ≫
        eComp SSet.{u + 2} (thickObj 2 0) (thickObj 2 1) (thickObj 2 2) :=
      (thickeningVertexOfPath_comp (thickPath (n := 2) 0 1 (by decide))
        (thickPath (n := 2) 1 2 (by decide))).symm
    have hLHS : (H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath (n := 2) 0 1 (by decide) ≫ thickPath (n := 2) 1 2 (by decide))) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          (thickVert (thickPath (n := 2) 0 1 (by decide) ≫ thickPath (n := 2) 1 2 (by decide))) ≫
          H.map (thickObj 2 0) (thickObj 2 2)) := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hLHS, hP, Category.assoc, H.map_comp]
    have hCompPt := congrArg (SSet.unitHomEquiv (C₀ ⟶[SSet.{u + 2}] C₂))
      (catInfinity.homPointEquiv_comp f₀₁ f₁₂)
    refine Eq.trans ?_ hCompPt.symm
    change (eComp SSet.{u + 2} C₀ C₁ C₂).app (op ⦋0⦌) _ = (eComp SSet.{u + 2} C₀ C₁ C₂).app (op ⦋0⦌) _
    congr 1; apply Prod.ext
    · exact (Equiv.symm_apply_apply (catInfinity.homVertexEquiv C₀ C₁) _).symm
    · exact (Equiv.symm_apply_apply (catInfinity.homVertexEquiv C₁ C₂) _).symm
  have hK1 : SSet.ι₁ ≫ K = L.map f₀₁ ≫ L.map f₁₂ := by
    have h1 : SSet.ι₁ (X := catInfinity.lift C₀) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (catInfinity.lift C₀ ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁]; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        apply stdSimplex.ext; intro i; rfl
    dsimp only [K, kMap]
    rw [h1, Category.assoc, ← uncurry_natural_left, ← Category.assoc]
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eHom.edge =
        SSet.yonedaEquiv.symm ((H.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath (n := 2) 0 1 (by decide) ≫ thickPath (n := 2) 1 2 (by decide)))) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
      exact eHom.tgt_eq
    rw [hTgt, hCompVert, hVertMap, Equiv.apply_symm_apply, L.map_comp, ← Category.assoc, lift_fst,
      Category.id_comp]
  let H_hom : SSet.Homotopy (L.map f₀₂) (L.map f₀₁ ≫ L.map f₁₂) :=
    { h := K
      h₀ := hK0
      h₁ := hK1
      rel := ((Subcomplex.isInitialBot (X := catInfinity.lift C₀)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _ }
  have hEdgeEq (a : (catInfinity.lift C₀) _⦋0⦌) :
      (Edge.ofSimplicialObjectHomotopy H_hom.toSimplicialObjectHomotopy a).edge =
        (catInfinity.homInclusion C₀ C₂ ≫ evalAtVertex a (catInfinity.lift C₂)).app (op ⦋1⦌) eHom.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda H_hom a, ← SSet.yonedaEquiv_symm_comp,
      comp_evalAtVertex]
    change lift (SSet.const a) (𝟙 _) ≫ uncurry (SSet.yonedaEquiv.symm eHom.edge ≫
      catInfinity.homInclusion C₀ C₂) =
      SSet.yonedaEquiv.symm eHom.edge ≫ lift (SSet.const a) (𝟙 _) ≫
        uncurry (catInfinity.homInclusion C₀ C₂)
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 1
  have hIso (a : (catInfinity.lift C₀) _⦋0⦌) :
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy H_hom.toSimplicialObjectHomotopy a)) := by
    have : (C₀ ⟶[SSet.{u + 2}] C₂).KanComplex := inferInstance
    have hIsoHom : IsIso (homMk eHom) :=
      isIso_homMk_of_edge_eq (Edge.mk' eHom.edge) eHom rfl (isIso_homMk_of_kanComplex eHom.edge)
    have hImg : IsIso (homMk (eHom.map (catInfinity.homInclusion C₀ C₂ ≫ evalAtVertex a (catInfinity.lift C₂)))) :=
      (mapHomotopyCategory (catInfinity.homInclusion C₀ C₂ ≫ evalAtVertex a (catInfinity.lift C₂))).map_isIso (homMk eHom)
    exact isIso_homMk_of_edge_eq
      (eHom.map (catInfinity.homInclusion C₀ C₂ ≫ evalAtVertex a (catInfinity.lift C₂)))
      (Edge.ofSimplicialObjectHomotopy H_hom.toSimplicialObjectHomotopy a) (hEdgeEq a).symm hImg
  refine ⟨natIso_of_homotopy H_hom hIso, fun a ↦ ⟨_, hEdgeEq a, rfl⟩⟩

end TwoAdjunctionMiracle

/-! ### Section 7c-2: Cartesian transport `Φ₀ : P_0_amb ⟶ Z` and `dFib` edge transport -/

section CoefficientPointTransport

/-- Given `p : S ⟶ (largeCatInfinity).op` classifying a marked Cartesian fibration `Z` over `S`,
evaluates `m₀_amb : P_0_amb ⟶ Q_0.left` at the unique vertex of `L Δ[0]` to obtain a marked map
`MarkedSSet.sharp.obj P_0_amb ⟶ Z.left` over `S`. -/
private def coefficientPointEval {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let P_0 := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
    MarkedSSet.sharp.obj P_0 ⟶ Z.left :=
  let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let P_0 := pullback (simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
  let m₀Over : Over.mk (pullback.snd (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb) ⟶
      Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z) :=
    (classifierOverAmbIso p qcPoint.{u}).hom ≫ classifierCoefficientMap p Z hZ hp qcPoint.{u}
  let fam : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj (Over.mk (pullback.snd _ pAmb)))
      (MarkedSSet.flat.obj (catInfinity.lift qcPoint.{u})) ⟶ Z :=
    (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm m₀Over
  let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  let inclPt : MarkedSSet.sharp.obj P_0 ⟶
      MarkedSSet.sharp.obj P_0 ⊗ MarkedSSet.flat.obj (catInfinity.lift qcPoint.{u}) :=
    ⟨lift (𝟙 P_0) (SSet.const pt0),
      fun {e} _ ↦ ⟨trivial, ⟨pt0, by rw [Category.assoc, lift_snd, SSet.comp_const]⟩⟩⟩
  inclPt ≫ fam.left

private theorem coefficientPointEval_over {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    (coefficientPointEval p Z hZ hp).hom ≫ Z.hom.hom =
      pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
        (p ≫ catInfinity.oppositeIso.{u + 1}.hom) := by
  dsimp only [coefficientPointEval]
  let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let m₀Over := (classifierOverAmbIso p qcPoint.{u}).hom ≫ classifierCoefficientMap p Z hZ hp qcPoint.{u}
  let fam := (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) _ Z).symm m₀Over
  have hw : fam.left.hom ≫ Z.hom.hom = fst _ _ ≫ pullback.snd _ pAmb :=
    congrArg MarkedSSet.Hom.hom (Over.w fam)
  change lift (𝟙 _) (SSet.const _) ≫ fam.left.hom ≫ Z.hom.hom = pullback.snd _ pAmb
  rw [hw, ← Category.assoc, lift_fst, Category.id_comp]

/-- On any section `u' : S ⟶ P_0_amb` over `S`, composing with `coefficientPointEval` recovers
the section `s₀` extracted from `s = u' ≫ m₀_amb`. -/
private theorem section_comp_coefficientPointEval {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (u' : S ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hu' : u' ≫ pullback.snd _ _ = 𝟙 S) :
    let m₀_amb := ((classifierOverAmbIso p qcPoint.{u}).hom ≫
      classifierCoefficientMap p Z hZ hp qcPoint.{u}).left
    let s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left :=
      u' ≫ m₀_amb
    have hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S :=
      (Category.assoc _ _ _).trans ((congrArg (u' ≫ ·)
        (Over.w ((classifierOverAmbIso p qcPoint.{u}).hom ≫
          classifierCoefficientMap p Z hZ hp qcPoint.{u}))).trans hu')
    let sFam := (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk (𝟙 S)) Z).symm
      (Over.homMk s hs)
    let pt0 : (catInfinity.lift qcPoint.{u}) _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
    u' ≫ (coefficientPointEval p Z hZ hp).hom = lift (𝟙 S) (SSet.const pt0) ≫ sFam.left.hom := by
  intro m₀_amb s hs sFam pt0
  let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let Q0Amb := (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))))
  let m₀Over : Q0Amb ⟶ Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z) :=
    (classifierOverAmbIso p qcPoint.{u}).hom ≫ classifierCoefficientMap p Z hZ hp qcPoint.{u}
  let uOver : Over.mk (𝟙 S) ⟶ Q0Amb := Over.homMk u' hu'
  have hFac : (Over.homMk s hs : Over.mk (𝟙 S) ⟶ _) = uOver ≫ m₀Over :=
    Over.OverMorphism.ext rfl
  have hPre := coefficientOverHomEquiv_symm_precomp (catInfinity.lift qcPoint.{u}) uOver Z m₀Over
  have hsFamEq : sFam = MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map uOver) (𝟙 _) ≫
      (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) Q0Amb Z).symm m₀Over := by
    dsimp only [sFam]; rw [hFac, hPre]
  rw [hsFamEq]
  dsimp only [coefficientPointEval]
  change u' ≫ lift (𝟙 _) (SSet.const pt0) ≫ _ =
    lift (𝟙 S) (SSet.const pt0) ≫ (u' ⊗ₘ 𝟙 _) ≫ _
  rw [← Category.assoc, ← Category.assoc]
  congr 1

end CoefficientPointTransport

end

end HigherToposTheory.EtaleSliceFullFaithfulness
