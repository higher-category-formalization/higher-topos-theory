module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceYoneda
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter6.ClassifierFiberEquivalences
import HigherToposTheory.Chapter6.ConservativeLimitLegs
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionBijection

/-!
# Section-evaluation equivalence and undercategory mapping bijection for `etaleSliceFunctor`

Given an ∞-topos `Z` in `SSet.{u + 1}`, a final object `t : Z _⦋0⦌`, and edges `f : Z.Edge X t`
and `w : Z.Edge W t`, this module proves:

1. `isEtaleLeftGeometricMorphism_etaleSliceMap`: `etaleSliceMap hZ f` is an étale left geometric
   morphism.
2. `categoricalEquivalences_lTopSectionEvaluation_etaleSlice`: evaluation at the diagonal section
   `etaleSliceDiagSection hZ f` is a categorical equivalence
   `lTopSectionEvaluation (isInverseImageFunctor_etaleSliceMap hZ f) (etaleSliceDiagSection hZ f) (isFinal_etaleSliceFinalObj hZ X) Z'`.
3. `bijective_etaleSliceUnderPoint`: the map sending `homMk g` (`g : Z.Edge W X`, with any
   `hΔ : g.CompStruct f w`) to `π₀.mk (SSet.yonedaEquiv (etaleSliceUnderPoint hZ hΔ))` in
   `π₀ (leftMappingSpace (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)))
     (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ w))))` is **bijective**.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem mapHo_obj_mk_eq {A B : SSet.{v}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (SSet.mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk x) =
      SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x) := rfl

private theorem mapπ₀_eq_of_homotopy_aux {X Y : SSet.{v}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.mapπ₀ f = SSet.mapπ₀ g := by
  funext c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀.sound (homEdge H x)

private theorem bijective_mapπ₀_of_categoricalEquivalences_kan {X Y : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    Function.Bijective (SSet.mapπ₀ f) := by
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1 hf
  refine Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ g, fun c ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    have h := congrFun (mapπ₀_eq_of_homotopy_aux Hfg) (π₀.mk x)
    simpa only [SSet.mapπ₀_mk, NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
      types_id_apply] using h
  · obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    have h := congrFun (mapπ₀_eq_of_homotopy_aux Hgf) (π₀.mk y)
    simpa only [SSet.mapπ₀_mk, NatTrans.comp_app, types_comp_apply, NatTrans.id_app,
      types_id_apply] using h

private theorem exists_homotopyInverse_cat {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    ∃ g : B ⟶ A, SSet.categoricalEquivalences g ∧
      AreHomotopic (f ≫ g) (𝟙 A) ∧ AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  have h1 : AreHomotopic (f ≫ g) (𝟙 A) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h2 : AreHomotopic (g ≫ f) (𝟙 B) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  have hg : SSet.categoricalEquivalences g :=
    SSet.categoricalEquivalences.of_precomp f g hf
      (categoricalEquivalences_of_areHomotopic h1.symm (SSet.categoricalEquivalences.id_mem A))
  exact ⟨g, hg, h1, h2⟩

private theorem isIso_homMk_iff_exists_coherentIso_extension {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : C.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔
      ∃ g : coherentIso.{v} ⟶ C,
        SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g = SSet.yonedaEquiv.symm e.edge := by
  let e' : C.Edge _ _ := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))
  have hEdgeEq : e.edge = e'.edge := (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge).symm
  constructor
  · intro h
    have h' : IsIso (SSet.HomotopyCategory.homMk e') := isIso_homMk_of_edge_eq e e' hEdgeEq h
    exact (nonempty_invStruct_iff_exists_coherentIso_extension (SSet.yonedaEquiv.symm e.edge)).1
      ((isIso_homMk_iff_nonempty_invStruct e').1 h')
  · intro h
    have h' : IsIso (SSet.HomotopyCategory.homMk e') :=
      (isIso_homMk_iff_nonempty_invStruct e').2
        ((nonempty_invStruct_iff_exists_coherentIso_extension (SSet.yonedaEquiv.symm e.edge)).2 h)
    exact isIso_homMk_of_edge_eq e' e hEdgeEq.symm h'

/-! ### Section 1: `etaleSliceMap hZ f` is an étale left geometric morphism -/

/-- For any ∞-topos `Z` and edge `f : Z.Edge X t`, `etaleSliceMap hZ f` is an étale left geometric
morphism (HTT Remark 6.3.5.10 + `classifies_etaleSliceFunctor`). -/
theorem isEtaleLeftGeometricMorphism_etaleSliceMap {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X t : Z _⦋0⦌} (f : Z.Edge X t) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (etaleSliceMap hZ f) := by
  have := hZ.quasicategory_ambient
  let ψ : (SSet.uliftFunctor.{u + 2, u + 1}).obj Z ⟶ catInfinity.{u + 1}.op :=
    (SSet.opFunctorCompOpFunctorIso.inv.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) ≫
      SSet.opFunctor.map (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)
  have hClass : ClassifiesCartesianFibration (targetEval Z) (ψ ≫ catInfinity.oppositeIso.{u + 1}.hom) := by
    have hC := (classifiesCartesianFibration_iff (isCartesianFibration_targetEval hZ)).2
      (classifies_etaleSliceFunctor hZ)
    simpa only [oppositeOfClassifier, ψ, Category.assoc] using hC
  obtain ⟨w, hw, hEdge⟩ := hClass.exists_fiberEquivalences_op
  let e : (Δ[1] : SSet.{u + 1}) ⟶ Z := SSet.yonedaEquiv.symm f.edge
  have hE0 : edgeVertex e 0 = X := by
    dsimp only [edgeVertex, e]
    have h := f.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const] at h
    have hY := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at hY
  have hE1 : edgeVertex e 1 = t := by
    dsimp only [edgeVertex, e]
    have h := f.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const] at h
    have hY := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at hY
  have hF0 := isInfinityTopos_targetEvalFiber hZ (edgeVertex e 0)
  have hF1 := isInfinityTopos_targetEvalFiber hZ (edgeVertex e 1)
  have := hF0.quasicategory_ambient
  have := hF1.quasicategory_ambient
  have hCartM : IsCartesianFibration (IntervalCorrespondence.ofEdge (targetEval Z) e).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Z) e)
      (isCartesianFibration_targetEval hZ)
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge (targetEval Z) e).exists_isAssociatedRight hCartM
  have hgEt : IsEtaleLeftGeometricMorphism.{u, u + 1} g :=
    exists_etaleGeometricMorphism_arrowPullback hZ e hg
  let a : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Edge (ULift.up (edgeVertex e 0))
      (ULift.up (edgeVertex e 1)) :=
    (edgeULiftUp.{u + 2} f).ofEq (congrArg ULift.up hE0.symm) (congrArg ULift.up hE1.symm)
  have ha : a.edge = ULift.up (SSet.yonedaEquiv e) := by
    change ULift.up f.edge = ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge))
    rw [Equiv.apply_symm_apply]
  have hHom := hEdge e g hg a ha
  -- Compare `edgeFunctor (edgeOfOpEdge (a.map ψ))` with `etaleSliceMap hZ f`:
  have hObjEq : ∀ (s : Z _⦋0⦌),
      (catInfinity.vertexEquiv (opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up s)))).1 =
        (etaleSliceObj hZ s).val.1 := fun s ↦ by
    have hV : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up s)) =
        LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ s)) := by
      rw [lTopVertex_etaleSliceObj]; rfl
    rw [hV, vertexEquiv_lTopVertex]
  have hEdgeEq : ∀ {x y : catInfinity.{u + 1} _⦋0⦌}
      (hx : x = LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ t)))
      (hy : y = LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ X)))
      (e₁ : catInfinity.{u + 1}.Edge x y),
      e₁.edge = ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge →
      eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hx).symm ≫
        LeftExactInfinityCategories.edgeFunctor e₁ ≫
        eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hy) =
      eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))) ≫
        etaleSliceMap hZ f ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X))).symm := by
    rintro _ _ rfl rfl e₁ he₁
    have hE : e₁ = (etaleSliceEdge hZ f).map LTop.{u}.ι := SSet.Edge.ext he₁
    subst hE
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    dsimp only [etaleSliceMap, lTopEdgeFunctor, LeftExactInfinityCategories.edgeFunctor]
    have hCast : ∀ {C D : SmallQuasicategory.{u + 1}} (hC : C = (etaleSliceObj hZ t).val)
        (hD : D = (etaleSliceObj hZ X).val)
        (p₁ : _ ∧ _) (p₂ : _ ∧ _),
        catInfinity.edgeEquiv C D ⟨SSet.yonedaEquiv.symm ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge, p₁⟩ =
          eqToHom (congrArg (fun K : SmallQuasicategory.{u + 1} ↦ K.1) hC) ≫
            catInfinity.edgeEquiv (etaleSliceObj hZ t).val (etaleSliceObj hZ X).val
              ⟨SSet.yonedaEquiv.symm ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge, p₂⟩ ≫
            eqToHom (congrArg (fun K : SmallQuasicategory.{u + 1} ↦ K.1) hD).symm := by
      rintro _ _ rfl rfl _ _; simp
    exact hCast (vertexEquiv_lTopVertex (etaleSliceObj hZ t))
      (vertexEquiv_lTopVertex (etaleSliceObj hZ X)) _ _
  -- Deduce `IsEtaleLeftGeometricMorphism (edgeFunctor (edgeOfOpEdge (a.map ψ)))` from `hgEt` + `hHom`,
  -- then transport along the `eqToHom`s!
  have hT0 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv (opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up (edgeVertex e 0))))).1 := by
    rw [hObjEq]; exact (etaleSliceObj hZ _).property
  have hT1 : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv (opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up (edgeVertex e 1))))).1 := by
    rw [hObjEq]; exact (etaleSliceObj hZ _).property
  have := hT0.quasicategory_ambient
  have := hT1.quasicategory_ambient
  obtain ⟨r₁, hr₁, -, hr₁'⟩ := exists_homotopyInverse_cat (hw (edgeVertex e 1))
  have hr₁Et : IsEtaleLeftGeometricMorphism.{u, u + 1} r₁ :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hT1 hF1 hr₁
  have hw₀Et : IsEtaleLeftGeometricMorphism.{u, u + 1} (w (edgeVertex e 0)) :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hF0 hT0 (hw (edgeVertex e 0))
  have hCompEt : IsEtaleLeftGeometricMorphism.{u, u + 1} (r₁ ≫ g ≫ w (edgeVertex e 0)) :=
    isEtaleLeftGeometricMorphism_comp hr₁Et (isEtaleLeftGeometricMorphism_comp hgEt hw₀Et)
  have hEqF : AreHomotopic (r₁ ≫ g ≫ w (edgeVertex e 0))
      (LeftExactInfinityCategories.edgeFunctor (edgeOfOpEdge (a.map ψ))) := by
    have h1 : AreHomotopic (r₁ ≫ g ≫ w (edgeVertex e 0))
        (r₁ ≫ w (edgeVertex e 1) ≫
          LeftExactInfinityCategories.edgeFunctor (edgeOfOpEdge (a.map ψ))) := hHom.comp_left r₁
    have h2 : AreHomotopic
        ((r₁ ≫ w (edgeVertex e 1)) ≫
          LeftExactInfinityCategories.edgeFunctor (edgeOfOpEdge (a.map ψ)))
        (LeftExactInfinityCategories.edgeFunctor (edgeOfOpEdge (a.map ψ))) := by
      simpa only [Category.id_comp] using hr₁'.comp_right _
    exact h1.trans (by simpa only [Category.assoc] using h2)
  have hEtEdge : IsEtaleLeftGeometricMorphism.{u, u + 1}
      (LeftExactInfinityCategories.edgeFunctor (edgeOfOpEdge (a.map ψ))) :=
    (isEtaleLeftGeometricMorphism_iff_of_areHomotopic hEqF).1 hCompEt
  -- Transport `hEtEdge` to `etaleSliceMap hZ f` using `hEdgeEq`!
  have hx : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up (edgeVertex e 1))) =
      LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ t)) := by
    rw [hE1, lTopVertex_etaleSliceObj]; rfl
  have hy : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up (edgeVertex e 0))) =
      LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ X)) := by
    rw [hE0, lTopVertex_etaleSliceObj]; rfl
  have heSimplex : (edgeOfOpEdge (a.map ψ)).edge = ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge := by
    change opObjEquiv (ψ.app (op ⦋1⦌) a.edge) =
      LTop.{u}.ι.app (op ⦋1⦌) (SSet.yonedaEquiv (opLiftedEdgeMap f ≫ etaleSliceFunctor.{u} hZ))
    rw [ha]
    dsimp only [ψ, e]
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hOpL : SSet.yonedaEquiv (opLiftedEdgeMap f) = SSet.opObjEquiv.symm (ULift.up f.edge) := by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [opLiftedEdgeMap, liftSimplex]
      change ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.yonedaEquiv.symm f.edge)).app (op ⦋1⦌)
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv.app (op ⦋1⦌)
          (SSet.opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) = ULift.up f.edge
      have hInv : SSet.opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
        apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [hInv]
      change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge)) = ULift.up f.edge
      rw [Equiv.apply_symm_apply]
    rw [hOpL]
    rfl
  have hEqMain := hEdgeEq hx hy (edgeOfOpEdge (a.map ψ)) heSimplex
  have hT0' : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv
        (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ X)))).1 :=
    (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
      (vertexEquiv_lTopVertex (etaleSliceObj hZ X))) ▸ (etaleSliceObj hZ X).property
  have hT1' : IsInfinityTopos.{u, u + 1}
      (catInfinity.vertexEquiv
        (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ t)))).1 :=
    (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
      (vertexEquiv_lTopVertex (etaleSliceObj hZ t))) ▸ (etaleSliceObj hZ t).property
  have hEtL : IsEtaleLeftGeometricMorphism.{u, u + 1}
      (eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))) ≫
        etaleSliceMap hZ f ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X))).symm) := by
    rw [← hEqMain]
    refine isEtaleLeftGeometricMorphism_comp
      (isEtaleLeftGeometricMorphism_of_categoricalEquivalences hT1' hT1
        (SSet.categoricalEquivalences.of_isIso _))
      (isEtaleLeftGeometricMorphism_comp hEtEdge
        (isEtaleLeftGeometricMorphism_of_categoricalEquivalences hT0 hT0'
          (SSet.categoricalEquivalences.of_isIso _)))
  have hEtFin : IsEtaleLeftGeometricMorphism.{u, u + 1}
      (eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))).symm ≫
        (eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))) ≫
        etaleSliceMap hZ f ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X))).symm) ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X)))) :=
    isEtaleLeftGeometricMorphism_comp
      (isEtaleLeftGeometricMorphism_of_categoricalEquivalences (etaleSliceObj hZ t).property hT1'
        (SSet.categoricalEquivalences.of_isIso _))
      (isEtaleLeftGeometricMorphism_comp hEtL
        (isEtaleLeftGeometricMorphism_of_categoricalEquivalences hT0' (etaleSliceObj hZ X).property
          (SSet.categoricalEquivalences.of_isIso _)))
  have hCancel :
      eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))).symm ≫
        (eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))) ≫
        etaleSliceMap hZ f ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X))).symm) ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X))) =
      etaleSliceMap hZ f := by
    simp
  rwa [hCancel] at hEtFin

/-! ### Section 2: `sectionComparison` and `lTopSectionEvaluation` are categorical equivalences -/

/-- Helper: given an adjunction `π'_! ⊣ π'^*` with unit `η'`, postcomposition with
`sliceUnitSection η'` via `π'^*` is a bijection on homotopy-category Hom sets
`Hom_{Ho(A)}(U', V) ≃ Hom_{Ho(A_{/U'})}(1_{U'}, π'^*(V))`. -/
private theorem bijective_postcomp_sliceUnitSection {A : SSet.{u + 1}} [A.Quasicategory]
    {U' : A _⦋0⦌}
    [(simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)).Quasicategory]
    (π' : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)) A)
    (η' : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π'.inverseImage)
    (hη' : η'.IsUnit) (V : A _⦋0⦌) :
    Function.Bijective (postcompSectionHom π'.inverseImage (sliceUnitSection η') (V := V)) := by
  obtain ⟨d, hd, hda, -⟩ := exists_mappingSpace_equivalence_ofEq η' hη' (sliceOne U')
    (simplicialOvercategoryProjection_overcategoryVertex (SSet.Edge.id U')) V
  have : (cylinderMappingFiber U' V).KanComplex := cylinderMappingFiber_kanComplex U' V
  have : (cylinderMappingFiber (overcategoryVertex (SSet.Edge.id U'))
      (π'.inverseImage.app (op ⦋0⦌) V)).KanComplex := cylinderMappingFiber_kanComplex _ _
  have hdπ₀ : Function.Bijective (SSet.mapπ₀ d) :=
    bijective_mapπ₀_of_categoricalEquivalences_kan hd
  constructor
  · intro h₁ h₂ hEq
    obtain ⟨a₁, rfl⟩ := exists_homMk_eq h₁
    obtain ⟨a₂, rfl⟩ := exists_homMk_eq h₂
    have hD1 := hda a₁
    have hD2 := hda a₂
    rw [postcompSectionHom_homMk, postcompSectionHom_homMk] at hEq
    have hImgEq : SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv _ _
        (d.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv U' V).symm a₁))) =
        SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv _ _
        (d.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv U' V).symm a₂))) :=
      hD1.trans (hEq.trans hD2.symm)
    have hπ₀Eq : SSet.mapπ₀ d (π₀.mk ((cylinderMappingFiberVertexEquiv U' V).symm a₁)) =
        SSet.mapπ₀ d (π₀.mk ((cylinderMappingFiberVertexEquiv U' V).symm a₂)) := by
      have hC := (homMk_eq_iff_cylinderMappingFiber_component_eq _ _).1 hImgEq
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      simpa only [Equiv.symm_apply_apply] using hC
    exact (homMk_eq_iff_cylinderMappingFiber_component_eq a₁ a₂).2 (hdπ₀.1 hπ₀Eq)
  · intro β
    obtain ⟨b, rfl⟩ := exists_homMk_eq β
    obtain ⟨p₀, hp₀⟩ := hdπ₀.2 (π₀.mk ((cylinderMappingFiberVertexEquiv _ _).symm b))
    obtain ⟨x, rfl⟩ := π₀.mk_surjective p₀
    let a := cylinderMappingFiberVertexEquiv U' V x
    refine ⟨SSet.HomotopyCategory.homMk a, ?_⟩
    rw [postcompSectionHom_homMk]
    have hD := (hda a).symm
    have hX : (cylinderMappingFiberVertexEquiv U' V).symm a = x := Equiv.symm_apply_apply _ x
    rw [hX] at hD
    refine hD.trans ?_
    refine (homMk_eq_iff_cylinderMappingFiber_component_eq _ b).2 ?_
    rw [SSet.mapπ₀_mk] at hp₀
    simpa only [Equiv.symm_apply_apply] using hp₀

/-- Helper: Yoneda isomorphism `U' ≅ U_f` in `Ho(A)` when both `(U_f, α_f, p)` and
`(U', sliceUnitSection η', π'^*)` represent the same functor `V ↦ Hom(1, p(V))` across `e : A_X ≃ A_{/U'}`. -/
private theorem exists_iso_of_representable_sections {A A_X : SSet.{u + 1}}
    [A.Quasicategory] [A_X.Quasicategory]
    {p : A ⟶ A_X} {U_f U' : A _⦋0⦌} {o_X : A_X _⦋0⦌}
    (ho_X : IsFinal A_X o_X) (α_f : A_X.Edge o_X (p.app (op ⦋0⦌) U_f))
    (hBijF : ∀ V : A _⦋0⦌, Function.Bijective (postcompSectionHom p α_f (V := V)))
    [(simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)).Quasicategory]
    (π' : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)) A)
    (η' : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π'.inverseImage)
    (hη' : η'.IsUnit)
    (e : A_X ⟶ simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A))
    (he : SSet.categoricalEquivalences e)
    (H : SSet.Homotopy π'.inverseImage (p ≫ e))
    (hH : ∀ V : A _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (homEdge H V))) :
    ∃ (u : A.Edge U' U_f) (s : (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)).Edge
        (overcategoryVertex (SSet.Edge.id U')) (e.app (op ⦋0⦌) o_X)),
      IsIso (SSet.HomotopyCategory.homMk u) ∧
      SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
        SSet.HomotopyCategory.homMk (u.map π'.inverseImage) ≫
        SSet.HomotopyCategory.homMk (homEdge H U_f) =
      SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk (α_f.map e) := by
  have heEq : (SSet.mapHomotopyCategory e).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  have ho_e : IsFinal (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A))
      (e.app (op ⦋0⦌) o_X) :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences he o_X).1 ho_X
  obtain ⟨T₁⟩ := nonempty_isTerminal_of_isFinal (isFinal_overcategoryVertex_id U')
  obtain ⟨T₂⟩ := nonempty_isTerminal_of_isFinal ho_e
  let isoFinal : SSet.HomotopyCategory.mk (overcategoryVertex (SSet.Edge.id U')) ≅
      SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) o_X) :=
    T₁.uniqueUpToIso T₂
  obtain ⟨s, hs⟩ := exists_homMk_eq isoFinal.hom
  -- Naturality of `H` gives for every `h : V₁ ⟶ V₂` in `Ho(A)`:
  -- `(Ho π'^*)(h) ≫ homMk (homEdge H V₂) = homMk (homEdge H V₁) ≫ (Ho e)((Ho p)(h))`.
  have hNatH : ∀ {V₁ V₂ : A _⦋0⦌} (h : SSet.HomotopyCategory.mk V₁ ⟶ SSet.HomotopyCategory.mk V₂),
      (SSet.mapHomotopyCategory π'.inverseImage).map h ≫ SSet.HomotopyCategory.homMk (homEdge H V₂) =
      SSet.HomotopyCategory.homMk (homEdge H V₁) ≫
        (SSet.mapHomotopyCategory e).map ((SSet.mapHomotopyCategory p).map h) := by
    intro V₁ V₂ h
    obtain ⟨m, rfl⟩ := exists_homMk_eq h
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk]
    have hSq := isSquareWithSides_homotopy H m
    exact homMk_comp_eq_of_square hSq.left hSq.top hSq.bottom hSq.right
  -- Define `u : U' ⟶ U_f` as the unique preimage of `homMk s ≫ homMk (α_f.map e) ≫ inv (homMk (homEdge H U_f))`
  -- under `bijective_postcomp_sliceUnitSection π' η' hη' U_f`:
  have hBij' := bijective_postcomp_sliceUnitSection π' η' hη'
  have hIsoU_f := hH U_f
  obtain ⟨uHom, huHom⟩ := (hBij' U_f).2
    (SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk (α_f.map e) ≫
      inv (SSet.HomotopyCategory.homMk (homEdge H U_f)))
  obtain ⟨u, hu⟩ := exists_homMk_eq uHom
  have hComm : SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
      SSet.HomotopyCategory.homMk (u.map π'.inverseImage) ≫
      SSet.HomotopyCategory.homMk (homEdge H U_f) =
      SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk (α_f.map e) := by
    rw [← Category.assoc, ← postcompSectionHom_homMk, hu, huHom, Category.assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  -- Define `v : U_f ⟶ U'` as the unique preimage of
  -- `(Ho e)⁻¹(inv (homMk s) ≫ homMk (sliceUnitSection η') ≫ homMk (homEdge H U'))` under `hBijF U'`:
  have hIsoU' := hH U'
  have hsIso : IsIso (SSet.HomotopyCategory.homMk s) := by rw [hs]; infer_instance
  obtain ⟨β', hβ'⟩ := (SSet.mapHomotopyCategory e).map_surjective
    (eqToHom (mapHo_obj_mk_eq e o_X) ≫ inv (SSet.HomotopyCategory.homMk s) ≫
      SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
      SSet.HomotopyCategory.homMk (homEdge H U') ≫
      eqToHom (mapHo_obj_mk_eq e (p.app (op ⦋0⦌) U')).symm)
  obtain ⟨vHom, hvHom⟩ := (hBijF U').2 β'
  have hβ'simp : (SSet.mapHomotopyCategory e).map β' =
      inv (SSet.HomotopyCategory.homMk s) ≫
        SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
        SSet.HomotopyCategory.homMk (homEdge H U') := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hβ'
  -- Verify `uHom ≫ vHom = 𝟙 U'` (by injectivity of `hBij' U'`):
  have huv : uHom ≫ vHom = 𝟙 (SSet.HomotopyCategory.mk U') := by
    apply (hBij' U').1
    dsimp only [postcompSectionHom] at huHom hvHom ⊢
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    change _ = SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫ 𝟙 _
    rw [Category.comp_id]
    apply (cancel_mono (SSet.HomotopyCategory.homMk (homEdge H U'))).1
    calc
      (SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
          (SSet.mapHomotopyCategory π'.inverseImage).map uHom ≫
            (SSet.mapHomotopyCategory π'.inverseImage).map vHom) ≫
          SSet.HomotopyCategory.homMk (homEdge H U')
        = SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
            (SSet.mapHomotopyCategory π'.inverseImage).map uHom ≫
              ((SSet.mapHomotopyCategory π'.inverseImage).map vHom ≫
                SSet.HomotopyCategory.homMk (homEdge H U')) := by simp only [Category.assoc]
      _ = SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
            (SSet.mapHomotopyCategory π'.inverseImage).map uHom ≫
              (SSet.HomotopyCategory.homMk (homEdge H U_f) ≫
                (SSet.mapHomotopyCategory e).map ((SSet.mapHomotopyCategory p).map vHom)) := by
            rw [hNatH vHom]
      _ = ((SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
              (SSet.mapHomotopyCategory π'.inverseImage).map uHom) ≫
            SSet.HomotopyCategory.homMk (homEdge H U_f)) ≫
            (SSet.mapHomotopyCategory e).map ((SSet.mapHomotopyCategory p).map vHom) := by
            simp only [Category.assoc]
      _ = (SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk (α_f.map e)) ≫
            (SSet.mapHomotopyCategory e).map ((SSet.mapHomotopyCategory p).map vHom) := by
            rw [huHom]; simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      _ = SSet.HomotopyCategory.homMk s ≫ (SSet.mapHomotopyCategory e).map
            (SSet.HomotopyCategory.homMk α_f ≫ (SSet.mapHomotopyCategory p).map vHom) := by
            rw [Category.assoc, ← SSet.mapHomotopyCategory_map_homMk, ← CategoryTheory.Functor.map_comp]
      _ = SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
            SSet.HomotopyCategory.homMk (homEdge H U') := by
            rw [hvHom, hβ'simp, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  -- Verify `vHom ≫ uHom = 𝟙 U_f` (by injectivity of `hBijF U_f` + faithfulness of `Ho e`):
  have hvu : vHom ≫ uHom = 𝟙 (SSet.HomotopyCategory.mk U_f) := by
    apply (hBijF U_f).1
    dsimp only [postcompSectionHom] at huHom hvHom ⊢
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    change _ = SSet.HomotopyCategory.homMk α_f ≫ 𝟙 _
    rw [Category.comp_id]
    apply (SSet.mapHomotopyCategory e).map_injective
    apply (cancel_epi (SSet.HomotopyCategory.homMk s)).1
    calc
      SSet.HomotopyCategory.homMk s ≫ (SSet.mapHomotopyCategory e).map
          (SSet.HomotopyCategory.homMk α_f ≫ (SSet.mapHomotopyCategory p).map vHom ≫
            (SSet.mapHomotopyCategory p).map uHom)
        = (SSet.HomotopyCategory.homMk s ≫ (SSet.mapHomotopyCategory e).map
            (SSet.HomotopyCategory.homMk α_f ≫ (SSet.mapHomotopyCategory p).map vHom)) ≫
            (SSet.mapHomotopyCategory e).map ((SSet.mapHomotopyCategory p).map uHom) := by
            rw [← Category.assoc (SSet.HomotopyCategory.homMk α_f),
              CategoryTheory.Functor.map_comp, Category.assoc]
      _ = SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
            (SSet.HomotopyCategory.homMk (homEdge H U') ≫
              (SSet.mapHomotopyCategory e).map ((SSet.mapHomotopyCategory p).map uHom)) := by
            have hStep : SSet.HomotopyCategory.homMk s ≫
                (SSet.mapHomotopyCategory e).map
                  (SSet.HomotopyCategory.homMk α_f ≫ (SSet.mapHomotopyCategory p).map vHom) =
                SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
                  SSet.HomotopyCategory.homMk (homEdge H U') := by
              rw [hvHom, hβ'simp, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
            rw [hStep, Category.assoc]
      _ = (SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
            (SSet.mapHomotopyCategory π'.inverseImage).map uHom) ≫
            SSet.HomotopyCategory.homMk (homEdge H U_f) := by
            rw [← hNatH uHom, Category.assoc]
      _ = SSet.HomotopyCategory.homMk s ≫ (SSet.mapHomotopyCategory e).map
            (SSet.HomotopyCategory.homMk α_f) := by
            rw [huHom, SSet.mapHomotopyCategory_map_homMk]
            simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨u, s, ?_, hComm⟩
  rw [hu]
  exact ⟨⟨vHom, huv, hvu⟩⟩

private theorem coherentIso_const_categoricalEquivalences (x : SSet.coherentIso.{u + 1} _⦋0⦌) :
    SSet.categoricalEquivalences (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) := by
  let eT := terminalIsoIsTerminal (stdSimplex.isTerminalObj₀.{u + 1})
  have hTerm : SSet.categoricalEquivalences
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1}) := by
    have hEq : terminal.from SSet.coherentIso.{u + 1} ≫ eT.hom =
        stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1} :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalence_of_rlp_monomorphisms SSet.coherentIso.rlp_terminal_from)
      (SSet.categoricalEquivalences.of_isIso _)
  have hComp : SSet.const x ≫ stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1} =
      𝟙 (Δ[0] : SSet.{u + 1}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hId : SSet.categoricalEquivalences (𝟙 (Δ[0] : SSet.{u + 1})) :=
    SSet.categoricalEquivalences.id_mem _
  rw [← hComp] at hId
  exact SSet.categoricalEquivalences.of_postcomp _ _ hTerm hId

private theorem exists_homotopy_pointwise_isIso_of_areHomotopic {K C : SSet.{u + 1}}
    [C.Quasicategory] {f g : K ⟶ C} (h : AreHomotopic f g) :
    ∃ H : SSet.Homotopy f g, ∀ x : K _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk (homEdge H x)) := by
  have := coherentIso_kanComplex.{u + 1}
  obtain ⟨HJ, hJ₀, hJ₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let j : (Δ[1] : SSet.{u + 1}) ⟶ coherentIso.{u + 1} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H : SSet.Homotopy f g :=
    { h := (𝟙 K ⊗ₘ j) ≫ HJ
      h₀ := by
        change SSet.ι₀ ≫ (𝟙 K ⊗ₘ j) ≫ HJ = f
        rw [← Category.assoc]
        have h0 : SSet.ι₀ ≫ (𝟙 K ⊗ₘ j) = lift (𝟙 K) (SSet.const coherentIso.x₀) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · rw [Category.assoc, tensorHom_snd, lift_snd, ← Category.assoc, SSet.ι₀_snd,
              show (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : K ⟶ Δ[1]) =
                  stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2) by
                rw [stdSimplex.δ_one_eq_const, SSet.comp_const],
              Category.assoc, coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
              SSet.comp_const]
        rw [h0, hJ₀]
      h₁ := by
        change SSet.ι₁ ≫ (𝟙 K ⊗ₘ j) ≫ HJ = g
        rw [← Category.assoc]
        have h1 : SSet.ι₁ ≫ (𝟙 K ⊗ₘ j) = lift (𝟙 K) (SSet.const coherentIso.x₁) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · rw [Category.assoc, tensorHom_snd, lift_snd, ← Category.assoc, SSet.ι₁_snd,
              show (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : K ⟶ Δ[1]) =
                  stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (0 : Fin 2) by
                rw [stdSimplex.δ_zero_eq_const, SSet.comp_const],
              Category.assoc, coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
              SSet.comp_const]
        rw [h1, hJ₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _ }
  refine ⟨H, fun x ↦ (isIso_homMk_iff_exists_coherentIso_extension _).2
    ⟨lift (SSet.const x) (𝟙 coherentIso.{u + 1}) ≫ HJ, ?_⟩⟩
  rw [homEdge_yoneda, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem lift_comp_tensorHom {W X Y X' Y' : SSet.{u + 1}}
    (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    lift a b ≫ (f ⊗ₘ g) = lift (a ≫ f) (b ≫ g) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem pre_comp_app_eq {X Y Z W : SSet.{u + 1}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (pre b).app W ≫ (pre a).app W = (pre (a ≫ b)).app W := by
  rw [pre_map]; rfl

private theorem categoricalEquivalences_lift_id_const_coherentIso (F : SSet.{u + 1})
    (x : coherentIso.{u + 1} _⦋0⦌) :
    SSet.categoricalEquivalences (lift (𝟙 F) (SSet.const x : F ⟶ coherentIso.{u + 1})) := by
  have hFst : SSet.categoricalEquivalences (fst F coherentIso.{u + 1}) := by
    refine SSet.categoricalEquivalence_of_rlp_monomorphisms ?_
    intro A B i hi
    have hLift : HasLiftingProperty i (terminal.from coherentIso.{u + 1}) :=
      coherentIso.rlp_terminal_from i hi
    refine ⟨fun {f g} sq ↦ ?_⟩
    have sq' : CommSq (f ≫ snd F coherentIso.{u + 1}) i (terminal.from coherentIso.{u + 1})
        (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    have : sq'.HasLift := hLift.sq_hasLift sq'
    refine ⟨⟨{ l := lift g sq'.lift
               fac_left := by
                 apply CartesianMonoidalCategory.hom_ext
                 · rw [Category.assoc, lift_fst, sq.w]
                 · rw [Category.assoc, lift_snd, sq'.fac_left]
               fac_right := by rw [lift_fst] }⟩⟩
  have hComp : lift (𝟙 F) (SSet.const x : F ⟶ coherentIso.{u + 1}) ≫ fst F coherentIso.{u + 1} =
      𝟙 F := lift_fst _ _
  have hId : SSet.categoricalEquivalences (𝟙 F) := SSet.categoricalEquivalences.id_mem F
  rw [← hComp] at hId
  exact SSet.categoricalEquivalences.of_postcomp _ _ hFst hId

private theorem isIso_homMk_of_prod {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    {p q : (X ⊗ Y) _⦋0⦌} (e : (X ⊗ Y).Edge p q)
    (h1 : IsIso (SSet.HomotopyCategory.homMk (e.map (fst X Y))))
    (h2 : IsIso (SSet.HomotopyCategory.homMk (e.map (snd X Y)))) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have : (X ⊗ Y).Quasicategory := quasicategory_of_innerFibration (snd X Y)
  obtain ⟨g₁, hg₁⟩ := (isIso_homMk_iff_exists_coherentIso_extension (e.map (fst X Y))).1 h1
  obtain ⟨g₂, hg₂⟩ := (isIso_homMk_iff_exists_coherentIso_extension (e.map (snd X Y))).1 h2
  refine (isIso_homMk_iff_exists_coherentIso_extension e).2 ⟨lift g₁ g₂, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hg₁, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  · rw [Category.assoc, lift_snd, hg₂, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]

/-- Helper: builds the diagonal edge `H_diag : F(U') ⟶ G(U_f)` of a homotopy `H : F ⟹ G`
along an edge `u : U' ⟶ U_f` and verifies its homotopy class is `F(u) ≫ H(U_f)`. -/
private theorem exists_homotopy_diag_square {A A' : SSet.{u + 1}} [A'.Quasicategory]
    {F G : A ⟶ A'} (H : SSet.Homotopy F G) {U' U_f : A _⦋0⦌} (u : A.Edge U' U_f)
    {o' o₁ : A' _⦋0⦌} (eL : A'.Edge o' (F.app (op ⦋0⦌) U'))
    (s : A'.Edge o' o₁) (eR : A'.Edge o₁ (G.app (op ⦋0⦌) U_f))
    (hComm :
      SSet.HomotopyCategory.homMk eL ≫
          SSet.HomotopyCategory.homMk (u.map F) ≫ SSet.HomotopyCategory.homMk (homEdge H U_f) =
        SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk eR) :
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A',
      SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm eL.edge ∧
      SSet.ι₁ ≫ σ = SSet.yonedaEquiv.symm eR.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ =
        lift (SSet.yonedaEquiv.symm u.edge) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.h := by
  let Hh : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ A' := H.h
  let H_diag_map : (Δ[1] : SSet.{u + 1}) ⟶ A' :=
    lift (SSet.yonedaEquiv.symm u.edge) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Hh
  have hH_diag_src : stdSimplex.δ (1 : Fin 2) ≫ H_diag_map = SSet.const (F.app (op ⦋0⦌) U') := by
    dsimp only [H_diag_map, Hh]
    have hL : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.yonedaEquiv.symm u.edge) (𝟙 (Δ[1] : SSet.{u + 1})) =
        SSet.const U' ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id,
          u.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₀_snd,
          SSet.comp_const]; exact stdSimplex.δ_one_eq_const
    rw [← Category.assoc, hL, Category.assoc, H.h₀, SSet.const_comp]
  have hH_diag_tgt : stdSimplex.δ (0 : Fin 2) ≫ H_diag_map = SSet.const (G.app (op ⦋0⦌) U_f) := by
    dsimp only [H_diag_map, Hh]
    have hL : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.yonedaEquiv.symm u.edge) (𝟙 (Δ[1] : SSet.{u + 1})) =
        SSet.const U_f ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id,
          u.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₁_snd,
          SSet.comp_const]; exact stdSimplex.δ_zero_eq_const
    rw [← Category.assoc, hL, Category.assoc, H.h₁, SSet.const_comp]
  let H_diag : A'.Edge (F.app (op ⦋0⦌) U') (G.app (op ⦋0⦌) U_f) :=
    SSet.Edge.mk (SSet.yonedaEquiv H_diag_map)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hH_diag_src, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hH_diag_tgt, SSet.yonedaEquiv_const])
  have hH_diag_cls : SSet.HomotopyCategory.homMk H_diag =
      SSet.HomotopyCategory.homMk (u.map F) ≫ SSet.HomotopyCategory.homMk (homEdge H U_f) := by
    have hSq := isSquareWithSides_homotopy H u
    let sqUpper : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
      lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
    let τ : (Δ[2] : SSet.{u + 1}) ⟶ A' :=
      sqUpper ≫ (SSet.yonedaEquiv.symm u.edge ▷ (Δ[1] : SSet.{u + 1})) ≫ Hh
    have hCS : (u.map F).CompStruct (homEdge H U_f) H_diag :=
      { simplex := SSet.yonedaEquiv τ
        d₀ := by
          change A'.δ 0 (SSet.yonedaEquiv τ) = (homEdge H U_f).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          dsimp only [τ, Hh]
          rw [← Category.assoc, ← Category.assoc]
          have h0 : stdSimplex.δ (0 : Fin 3) ≫ sqUpper =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 1})) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, lift_fst]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
            · rw [Category.assoc, lift_snd, lift_snd]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
          rw [h0, Category.assoc, hSq.bottom.symm, Equiv.apply_symm_apply]
        d₁ := by
          change A'.δ 1 (SSet.yonedaEquiv τ) = H_diag.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          dsimp only [τ, Hh]
          rw [← Category.assoc, ← Category.assoc]
          have hDiag : stdSimplex.δ (1 : Fin 3) ≫ sqUpper ≫
              (SSet.yonedaEquiv.symm u.edge ▷ (Δ[1] : SSet.{u + 1})) =
              lift (SSet.yonedaEquiv.symm u.edge) (𝟙 (Δ[1] : SSet.{u + 1})) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [sqUpper, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
              have h11 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
                apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
              rw [← Category.assoc, h11, Category.id_comp]
            · simp only [sqUpper, Category.assoc, whiskerRight_snd, lift_snd]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
          rw [Category.assoc (stdSimplex.δ (1 : Fin 3)), hDiag]; rfl
        d₂ := by
          change A'.δ 2 (SSet.yonedaEquiv τ) = (u.map F).edge
          rw [← stdSimplex.yonedaEquiv_δ_comp]
          dsimp only [τ, Hh]
          rw [← Category.assoc, ← Category.assoc]
          have h2 : stdSimplex.δ (2 : Fin 3) ≫ sqUpper =
              lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, lift_fst]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
            · rw [Category.assoc, lift_snd, lift_snd]
              apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
          rw [h2, Category.assoc, hSq.left.symm, Equiv.apply_symm_apply] }
    exact (SSet.HomotopyCategory.homMk_comp_homMk hCS).symm
  obtain ⟨σ, hσ⟩ := exists_square_of_comp_eq eL s H_diag eR (by
    rw [hH_diag_cls, ← Category.assoc]; exact hComm)
  refine ⟨σ, hσ.left.symm, hσ.right.symm, ?_⟩
  rw [hσ.bottom.symm]
  exact Equiv.symm_apply_apply SSet.yonedaEquiv H_diag_map

/-- Helper: builds the homotopy `HP : f₀ ≃ f₁` inside the `coherentIso` pullback `P` of
`pointedObjectsTarget Z'`, given `H : π'^* ≃ p ≫ e`, `u : U' ≅ U_f` extended to `uJ`, and the
commuting square `hComm` in `Ho(A')`. -/
private theorem areHomotopic_sectionComparison_coherentIso {A A_X Z' : SSet.{u + 1}}
    (hA : IsInfinityTopos.{u, u + 1} A) (hAX : IsInfinityTopos.{u, u + 1} A_X)
    (hZ' : IsInfinityTopos.{u, u + 1} Z')
    {p : A ⟶ A_X} (hp : IsInverseImageFunctor p)
    {U_f U' : A _⦋0⦌} {o_X : A_X _⦋0⦌} (ho_X : IsFinal A_X o_X)
    (α_f : A_X.Edge o_X (p.app (op ⦋0⦌) U_f))
    [(simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)).Quasicategory]
    (π' : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)) A)
    (η' : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π'.inverseImage)
    (e : A_X ⟶ simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A))
    (heInv : IsInverseImageFunctor e)
    (H : SSet.Homotopy π'.inverseImage (p ≫ e))
    (hH : ∀ x : A _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (homEdge H x)))
    (u : A.Edge U' U_f)
    (s : (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)).Edge
      (overcategoryVertex (SSet.Edge.id U')) (e.app (op ⦋0⦌) o_X))
    (hComm :
      SSet.HomotopyCategory.homMk (sliceUnitSection η') ≫
          SSet.HomotopyCategory.homMk (u.map π'.inverseImage) ≫
          SSet.HomotopyCategory.homMk (homEdge H U_f) =
        SSet.HomotopyCategory.homMk s ≫ SSet.HomotopyCategory.homMk (α_f.map e))
    (uJ : coherentIso.{u + 1} ⟶ A)
    (huJ : SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ uJ = SSet.yonedaEquiv.symm u.edge)
    {H_u : (inverseImageFunctors A Z' : SSet.{u + 1}) ⊗ coherentIso.{u + 1} ⟶ Z'}
    (hH_uDef : H_u = (β_ _ coherentIso.{u + 1}).hom ≫
      (uJ ⊗ₘ (inverseImageFunctors A Z').ι) ≫ uncurry (𝟙 ((ihom A).obj Z')))
    (hH_u₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H_u = inverseImageEvaluation U' Z')
    (hH_u₁ : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H_u = inverseImageEvaluation U_f Z') :
    let A' := simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)
    let FA := (inverseImageFunctors A Z' : SSet.{u + 1})
    let P := pullback (pointedObjectsTarget Z') H_u
    let j₀ : sectionPairs U' Z' ⟶ P :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ lift (𝟙 FA) (SSet.const coherentIso.x₀))
        (by rw [Category.assoc, hH_u₀, pullback.condition])
    let j₁ : sectionPairs U_f Z' ⟶ P :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ lift (𝟙 FA) (SSet.const coherentIso.x₁))
        (by rw [Category.assoc, hH_u₁, pullback.condition])
    let ho' : IsFinal A' (overcategoryVertex (SSet.Edge.id U')) :=
      @isFinal_overcategoryVertex_id _ hA.quasicategory_ambient U'
    AreHomotopic
      (sectionComparison (.of_geometricMorphism π') (sliceUnitSection η') ho' Z' ≫ j₀)
      (inverseImageRestriction heInv Z' ≫ sectionComparison hp α_f ho_X Z' ≫ j₁) := by
  have := hA.quasicategory_ambient
  have := hAX.quasicategory_ambient
  have := hZ'.quasicategory_ambient
  let A' := simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)
  have hA' : IsInfinityTopos.{u, u + 1} A' := π'.sourceTopos
  have := hA'.quasicategory_ambient
  let FA := (inverseImageFunctors A Z' : SSet.{u + 1})
  let FA' := (inverseImageFunctors A' Z' : SSet.{u + 1})
  let P := pullback (pointedObjectsTarget Z') H_u
  let incl₀ : FA ⟶ FA ⊗ coherentIso.{u + 1} := lift (𝟙 FA) (SSet.const coherentIso.x₀)
  let incl₁ : FA ⟶ FA ⊗ coherentIso.{u + 1} := lift (𝟙 FA) (SSet.const coherentIso.x₁)
  let j₀ : sectionPairs U' Z' ⟶ P :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ incl₀)
      (by rw [Category.assoc, hH_u₀, pullback.condition])
  let j₁ : sectionPairs U_f Z' ⟶ P :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ incl₁)
      (by rw [Category.assoc, hH_u₁, pullback.condition])
  let ho' : IsFinal A' (overcategoryVertex (SSet.Edge.id U')) := isFinal_overcategoryVertex_id U'
  let f₀ : FA' ⟶ P := sectionComparison (.of_geometricMorphism π') (sliceUnitSection η') ho' Z' ≫ j₀
  let f₁ : FA' ⟶ P := inverseImageRestriction heInv Z' ≫ sectionComparison hp α_f ho_X Z' ≫ j₁
  have hLeftP : IsLeftFibration (pullback.snd (pointedObjectsTarget Z') H_u) := by
    intro n i hi
    have : HasLiftingProperty (horn (n + 1) i).ι (pointedObjectsTarget Z') :=
      isLeftFibration_pointedObjectsTarget hZ'.connectivityAmbient.exists_isFinal n i hi
    exact (IsPullback.of_hasPullback _ _).hasLiftingProperty (horn (n + 1) i).ι
  obtain ⟨σ, hσ0, hσ1, hσBot⟩ :=
    exists_homotopy_diag_square H u (sliceUnitSection η') s (α_f.map e) hComm
  let jA' := (inverseImageFunctors A' Z').ι
  let S : A' ⟶ (ihom FA').obj Z' := swapFamily jA'
  let K : FA' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom A).obj Z' := swapCylinder (H.h ≫ S)
  let L : FA' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z' := swapCylinder (σ ≫ S)
  have hK₀ : SSet.ι₀ ≫ K = (f₀ ≫ pullback.snd _ _ ≫ fst FA coherentIso.{u + 1}) ≫ (inverseImageFunctors A Z').ι := by
    dsimp only [K, f₀, j₀, incl₀, FA]
    simp only [Category.assoc, pullback.lift_snd_assoc, lift_fst_assoc, Category.id_comp]
    rw [← Category.assoc (sectionComparison _ _ _ _), sectionComparison_snd,
      inverseImageRestriction_ι, ι₀_swapCylinder, ← Category.assoc, H.h₀,
      comp_swapFamily, swapFamily_swapFamily]
  have hK₁ : SSet.ι₁ ≫ K = (f₁ ≫ pullback.snd _ _ ≫ fst FA coherentIso.{u + 1}) ≫ (inverseImageFunctors A Z').ι := by
    dsimp only [K, f₁, j₁, incl₁, FA]
    simp only [Category.assoc, pullback.lift_snd_assoc, lift_fst_assoc, Category.id_comp]
    rw [← Category.assoc (sectionComparison _ _ _ _), sectionComparison_snd,
      inverseImageRestriction_ι, ← Category.assoc,
      inverseImageRestriction_ι, Category.assoc, pre_comp_app_eq,
      ι₁_swapCylinder, ← Category.assoc, H.h₁, comp_swapFamily, swapFamily_swapFamily]
  have hL₀ : SSet.ι₀ ≫ L = (f₀ ≫ pullback.fst _ _) ≫ (pointedObjects Z').ι := by
    dsimp only [L, f₀, j₀]
    simp only [Category.assoc, pullback.lift_fst_assoc]
    rw [← Category.assoc (sectionComparison _ _ _ _), sectionComparison_fst,
      inverseImagePointedEvaluation_ι, ι₀_swapCylinder, ← Category.assoc, hσ0,
      comp_swapFamily, swapFamily_swapFamily]
  have hL₁ : SSet.ι₁ ≫ L = (f₁ ≫ pullback.fst _ _) ≫ (pointedObjects Z').ι := by
    dsimp only [L, f₁, j₁]
    simp only [Category.assoc, pullback.lift_fst_assoc]
    rw [← Category.assoc (sectionComparison _ _ _ _), sectionComparison_fst,
      inverseImagePointedEvaluation_ι, ← Category.assoc, inverseImageRestriction_ι,
      Category.assoc, pre_comp_app_eq, ι₁_swapCylinder, ← Category.assoc, hσ1,
      SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      comp_swapFamily, swapFamily_swapFamily]
  have := functorSimplicialSet_quasicategory A Z'
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) Z'
  have := quasicategory_inverseImageFunctors A Z'
  have := quasicategory_inverseImageFunctors A' Z'
  have : (FA ⊗ coherentIso.{u + 1}).Quasicategory :=
    quasicategory_of_innerFibration (snd FA coherentIso.{u + 1})
  have : P.Quasicategory := by
    have : InnerFibration (pullback.snd (pointedObjectsTarget Z') H_u) :=
      ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hLeftP _ i hi⟩
    exact quasicategory_of_innerFibration (pullback.snd (pointedObjectsTarget Z') H_u)
  obtain ⟨K', hK', hK₀', hK₁'⟩ := exists_cylinder_lift (exists_inverseImageFunctors_eq A Z') K _ _ hK₀ hK₁
  obtain ⟨L', hL', hL₀', hL₁'⟩ := exists_cylinder_lift ⟨_, pointedObjects_eq_fullSubcategory Z'⟩ L _ _ hL₀ hL₁
  let M' : FA' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ FA ⊗ coherentIso.{u + 1} :=
    lift K' (snd FA' (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge)
  have hLM' : L' ≫ pointedObjectsTarget Z' = M' ≫ H_u := by
    dsimp only [pointedObjectsTarget, M']
    rw [hH_uDef, ← Category.assoc, hL', ← Category.assoc (lift _ _), lift_braiding_hom,
      ← Category.assoc, lift_comp_tensorHom, Category.assoc (snd _ _), huJ, hK']
    dsimp only [L, K]
    change swapCylinder (σ ≫ S) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Z' = _
    rw [swapCylinder_comp_evaluation]
    have hRhs : lift (snd FA' (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm u.edge)
          (swapCylinder (H.h ≫ S)) ≫ uncurry (𝟙 ((ihom A).obj Z')) =
        uncurry (lift (SSet.yonedaEquiv.symm u.edge) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.h ≫ S) := by
      have hFact : lift (snd FA' (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm u.edge)
            (swapCylinder (H.h ≫ S)) =
          lift (snd FA' (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm u.edge)
            (𝟙 (FA' ⊗ (Δ[1] : SSet.{u + 1}))) ≫
            (A ◁ swapCylinder (H.h ≫ S)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hFact, Category.assoc, ← uncurry_natural_left, Category.comp_id, swapCylinder,
        uncurry_curry, uncurry_natural_left, ← Category.assoc]
      congr 1
    rw [hRhs, ← Category.assoc (lift (SSet.yonedaEquiv.symm u.edge) _), ← hσBot, Category.assoc]
  have hHP₀ : SSet.ι₀ ≫ pullback.lift L' M' hLM' = f₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hL₀']
    · rw [Category.assoc, pullback.lift_snd]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hK₀', ← Category.assoc]
      · rw [Category.assoc, lift_snd]
        have hR : (f₀ ≫ pullback.snd (pointedObjectsTarget Z') H_u) ≫ snd FA coherentIso.{u + 1} =
            SSet.const coherentIso.x₀ := by
          dsimp only [f₀, j₀, incl₀]
          simp only [Category.assoc, pullback.lift_snd_assoc, lift_snd, SSet.comp_const]
        rw [hR]
        have hS : SSet.ι₀ ≫ snd FA' (Δ[1] : SSet.{u + 1}) =
            stdSimplex.isTerminalObj₀.from FA' ≫ stdSimplex.δ (1 : Fin 2) := by
          rw [stdSimplex.δ_one_eq_const, SSet.comp_const]; rfl
        rw [← Category.assoc, hS, Category.assoc, coherentIso.hom.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hHP₁ : SSet.ι₁ ≫ pullback.lift L' M' hLM' = f₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hL₁']
    · rw [Category.assoc, pullback.lift_snd]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hK₁', ← Category.assoc]
      · rw [Category.assoc, lift_snd]
        have hR : (f₁ ≫ pullback.snd (pointedObjectsTarget Z') H_u) ≫ snd FA coherentIso.{u + 1} =
            SSet.const coherentIso.x₁ := by
          dsimp only [f₁, j₁, incl₁]
          simp only [Category.assoc, pullback.lift_snd_assoc, lift_snd, SSet.comp_const]
        rw [hR]
        have hS : SSet.ι₁ ≫ snd FA' (Δ[1] : SSet.{u + 1}) =
            stdSimplex.isTerminalObj₀.from FA' ≫ stdSimplex.δ (0 : Fin 2) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]; rfl
        rw [← Category.assoc, hS, Category.assoc, coherentIso.hom.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let HP : SSet.Homotopy f₀ f₁ :=
    { h := pullback.lift L' M' hLM'
      h₀ := hHP₀
      h₁ := hHP₁
      rel := ((SSet.Subcomplex.isInitialBot (X := FA')).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _ }
  refine areHomotopic_of_homotopy HP fun φ ↦ isIso_homMk_of_isLeftFibration _ hLeftP _ ?_
  refine isIso_homMk_of_prod _ ?_ ?_
  · refine isIso_homMk_of_fullSubcategory_ι (exists_inverseImageFunctors_eq A Z') _ ?_
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
      (P := A) (Q := Z') _).2 fun a ↦ ?_
    let φF : A' ⟶ Z' := (functionSpaceVertexEquiv A' Z').symm φ.val
    have hIsoA := hH a
    have hIsoMap : IsIso (SSet.HomotopyCategory.homMk ((homEdge H a).map φF)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]; infer_instance
    refine isIso_homMk_of_edge_eq ((homEdge H a).map φF) _ ?_ hIsoMap
    apply SSet.yonedaEquiv.symm.injective
    have h₂ : SSet.yonedaEquiv.symm (homEdge HP φ).edge ≫ pullback.snd _ _ ≫
        fst FA coherentIso.{u + 1} ≫ (inverseImageFunctors A Z').ι =
        lift (SSet.const φ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K := by
      rw [homEdge_yoneda, Category.assoc, ← Category.assoc HP.h]
      refine congrArg (_ ≫ ·) ?_
      dsimp only [HP, M']
      rw [pullback.lift_snd, lift_fst_assoc, hK']
    have hR : SSet.yonedaEquiv.symm (((((homEdge HP φ).map (pullback.snd _ _)).map
          (fst FA coherentIso.{u + 1})).map (inverseImageFunctors A Z').ι).map
          (evalAtVertex a Z')).edge =
        (lift (SSet.const φ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K) ≫ evalAtVertex a Z' := by
      rw [← h₂]
      simp only [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
    change SSet.yonedaEquiv.symm ((homEdge H a).map φF).edge =
      SSet.yonedaEquiv.symm (((((homEdge HP φ).map (pullback.snd _ _)).map
        (fst FA coherentIso.{u + 1})).map (inverseImageFunctors A Z').ι).map
        (evalAtVertex a Z')).edge
    rw [hR]
    dsimp only [K]
    rw [swapCylinder_evaluation, Category.assoc (lift (SSet.const a) _),
      Category.assoc H.h, swapFamily_evaluation, ← Category.assoc]
    change SSet.yonedaEquiv.symm ((homEdge H a).map φF).edge =
      (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.h) ≫ φF
    rw [← homEdge_yoneda, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  · have hIsoJ : IsIso (SSet.HomotopyCategory.homMk coherentIso.hom) :=
      (isIso_homMk_iff_exists_coherentIso_extension coherentIso.hom).2
        ⟨𝟙 _, Category.comp_id _⟩
    refine isIso_homMk_of_edge_eq coherentIso.hom _ ?_ hIsoJ
    apply SSet.yonedaEquiv.symm.injective
    simp only [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
    dsimp only [HP, M']
    rw [pullback.lift_snd_assoc, lift_snd, lift_snd_assoc, Category.id_comp]

/-- Helper: transporting `categoricalEquivalences (sectionComparison ...)` across an equivalence
`e : A_X ≃ (A_t)_{/U'}` and an isomorphism `u : U' ≅ U_f` via the `coherentIso` pullback of
`pointedObjectsTarget Z'`. -/
private theorem categoricalEquivalences_sectionComparison_of_equiv_iso {A A_X Z' : SSet.{u + 1}}
    (hA : IsInfinityTopos.{u, u + 1} A) (hAX : IsInfinityTopos.{u, u + 1} A_X)
    (hZ' : IsInfinityTopos.{u, u + 1} Z')
    {p : A ⟶ A_X} (hp : IsInverseImageFunctor p)
    {U_f U' : A _⦋0⦌} {o_X : A_X _⦋0⦌} (ho_X : IsFinal A_X o_X)
    (α_f : A_X.Edge o_X (p.app (op ⦋0⦌) U_f))
    [(simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)).Quasicategory]
    (π' : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)) A)
    (η' : AdjunctionUnitTransformation (simplicialOvercategoryProjection _) π'.inverseImage)
    (hη' : η'.IsUnit)
    (e : A_X ⟶ simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A))
    (he : SSet.categoricalEquivalences e)
    (hInv : AreHomotopic π'.inverseImage (p ≫ e))
    (hBijF : ∀ V : A _⦋0⦌, Function.Bijective (postcompSectionHom p α_f (V := V))) :
    SSet.categoricalEquivalences (sectionComparison hp α_f ho_X Z') := by
  have := hA.quasicategory_ambient
  have := hAX.quasicategory_ambient
  have := hZ'.quasicategory_ambient
  let A' := simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ A)
  have hA' : IsInfinityTopos.{u, u + 1} A' := π'.sourceTopos
  have := hA'.quasicategory_ambient
  have heInv : IsInverseImageFunctor e :=
    (isInverseImageFunctor_iff_isLTopMorphism hAX e).2 (isLTopMorphism_of_categoricalEquivalence he)
  have ho' : IsFinal A' (overcategoryVertex (SSet.Edge.id U')) := isFinal_overcategoryVertex_id U'
  obtain ⟨H, hH⟩ := exists_homotopy_pointwise_isIso_of_areHomotopic hInv
  obtain ⟨u, s, huIso, hComm⟩ := exists_iso_of_representable_sections ho_X α_f hBijF π' η' hη' e he H hH
  obtain ⟨uJ, huJ⟩ := (isIso_homMk_iff_exists_coherentIso_extension u).1 huIso
  have huJ₀ : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ coherentIso.{u + 1}) ≫ uJ =
      SSet.const U' := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
        (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ coherentIso.{u + 1}) := by
      rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rw [← h0, Category.assoc, huJ, u.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have huJ₁ : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ coherentIso.{u + 1}) ≫ uJ =
      SSet.const U_f := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
        (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ coherentIso.{u + 1}) := by
      rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    rw [← h1, Category.assoc, huJ, u.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let FA := (inverseImageFunctors A Z' : SSet.{u + 1})
  have huJ₀FA : (SSet.const coherentIso.x₀ : FA ⟶ coherentIso.{u + 1}) ≫ uJ = SSet.const U' := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from FA) coherentIso.x₀, Category.assoc,
      huJ₀, SSet.comp_const]
  have huJ₁FA : (SSet.const coherentIso.x₁ : FA ⟶ coherentIso.{u + 1}) ≫ uJ = SSet.const U_f := by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from FA) coherentIso.x₁, Category.assoc,
      huJ₁, SSet.comp_const]
  let H_u : FA ⊗ coherentIso.{u + 1} ⟶ Z' :=
    (β_ FA coherentIso.{u + 1}).hom ≫ (uJ ⊗ₘ (inverseImageFunctors A Z').ι) ≫
      uncurry (𝟙 ((ihom A).obj Z'))
  let incl₀ : FA ⟶ FA ⊗ coherentIso.{u + 1} := lift (𝟙 FA) (SSet.const coherentIso.x₀)
  let incl₁ : FA ⟶ FA ⊗ coherentIso.{u + 1} := lift (𝟙 FA) (SSet.const coherentIso.x₁)
  have hH_u₀ : incl₀ ≫ H_u = inverseImageEvaluation U' Z' := by
    dsimp only [incl₀, H_u, inverseImageEvaluation]
    rw [← Category.assoc (lift _ _), lift_braiding_hom, ← Category.assoc,
      lift_comp_tensorHom, Category.id_comp, huJ₀FA]
    change lift (SSet.const U') ((inverseImageFunctors A Z').ι) ≫ uncurry (𝟙 _) = _
    rw [comp_evalAtVertex]
    have hEq : lift (SSet.const U') ((inverseImageFunctors A Z').ι) =
        lift (SSet.const U') (𝟙 FA) ≫ (A ◁ (inverseImageFunctors A Z').ι) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hEq, Category.assoc, ← uncurry_natural_left, Category.comp_id]
  have hH_u₁ : incl₁ ≫ H_u = inverseImageEvaluation U_f Z' := by
    dsimp only [incl₁, H_u, inverseImageEvaluation]
    rw [← Category.assoc (lift _ _), lift_braiding_hom, ← Category.assoc,
      lift_comp_tensorHom, Category.id_comp, huJ₁FA]
    change lift (SSet.const U_f) ((inverseImageFunctors A Z').ι) ≫ uncurry (𝟙 _) = _
    rw [comp_evalAtVertex]
    have hEq : lift (SSet.const U_f) ((inverseImageFunctors A Z').ι) =
        lift (SSet.const U_f) (𝟙 FA) ≫ (A ◁ (inverseImageFunctors A Z').ι) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hEq, Category.assoc, ← uncurry_natural_left, Category.comp_id]
  let P := pullback (pointedObjectsTarget Z') H_u
  have hLeftP : IsLeftFibration (pullback.snd (pointedObjectsTarget Z') H_u) := by
    intro n i hi
    have : HasLiftingProperty (horn (n + 1) i).ι (pointedObjectsTarget Z') :=
      isLeftFibration_pointedObjectsTarget hZ'.connectivityAmbient.exists_isFinal n i hi
    exact (IsPullback.of_hasPullback _ _).hasLiftingProperty (horn (n + 1) i).ι
  let j₀ : sectionPairs U' Z' ⟶ P :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ incl₀)
      (by rw [Category.assoc, hH_u₀, pullback.condition])
  let j₁ : sectionPairs U_f Z' ⟶ P :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ incl₁)
      (by rw [Category.assoc, hH_u₁, pullback.condition])
  have hj₀ : SSet.categoricalEquivalences j₀ := by
    have hPb : IsPullback j₀ (pullback.snd (pointedObjectsTarget Z') (inverseImageEvaluation U' Z'))
        (pullback.snd (pointedObjectsTarget Z') H_u) incl₀ :=
      IsPullback.of_right (by simpa only [j₀, pullback.lift_fst, hH_u₀] using
        IsPullback.of_hasPullback (pointedObjectsTarget Z') (inverseImageEvaluation U' Z'))
        (by rw [pullback.lift_snd]) (IsPullback.of_hasPullback (pointedObjectsTarget Z') H_u)
    rw [← hPb.isoPullback_hom_fst]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (isCategoricalEquivalence_pullback_fst_of_leftFibration hLeftP
        (.of_categoricalEquivalences _
          (categoricalEquivalences_lift_id_const_coherentIso FA coherentIso.x₀))).categoricalEquivalences
  have hj₁ : SSet.categoricalEquivalences j₁ := by
    have hPb : IsPullback j₁ (pullback.snd (pointedObjectsTarget Z') (inverseImageEvaluation U_f Z'))
        (pullback.snd (pointedObjectsTarget Z') H_u) incl₁ :=
      IsPullback.of_right (by simpa only [j₁, pullback.lift_fst, hH_u₁] using
        IsPullback.of_hasPullback (pointedObjectsTarget Z') (inverseImageEvaluation U_f Z'))
        (by rw [pullback.lift_snd]) (IsPullback.of_hasPullback (pointedObjectsTarget Z') H_u)
    rw [← hPb.isoPullback_hom_fst]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (isCategoricalEquivalence_pullback_fst_of_leftFibration hLeftP
        (.of_categoricalEquivalences _
          (categoricalEquivalences_lift_id_const_coherentIso FA coherentIso.x₁))).categoricalEquivalences
  have hf₀ : SSet.categoricalEquivalences
      (sectionComparison (.of_geometricMorphism π') (sliceUnitSection η') ho' Z' ≫ j₀) :=
    SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_sectionComparison_slice hA π' η' hη' _ rfl ho' hZ') hj₀
  have hf₀f₁ := areHomotopic_sectionComparison_coherentIso hA hAX hZ' hp ho_X α_f π' η' e heInv
    H hH u s hComm uJ huJ rfl hH_u₀ hH_u₁
  have := quasicategory_inverseImageFunctors A' Z'
  have : P.Quasicategory := by
    have : InnerFibration (pullback.snd (pointedObjectsTarget Z') H_u) :=
      ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hLeftP _ i hi⟩
    have := quasicategory_inverseImageFunctors A Z'
    have : (FA ⊗ coherentIso.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (snd FA coherentIso.{u + 1})
    exact quasicategory_of_innerFibration (pullback.snd (pointedObjectsTarget Z') H_u)
  have hf₁ : SSet.categoricalEquivalences
      (inverseImageRestriction heInv Z' ≫ sectionComparison hp α_f ho_X Z' ≫ j₁) :=
    categoricalEquivalences_of_areHomotopic hf₀f₁ hf₀
  have hResEq : SSet.categoricalEquivalences (inverseImageRestriction heInv Z') :=
    categoricalEquivalences_inverseImageRestriction hAX hA' he heInv
  have hCompEq : SSet.categoricalEquivalences (sectionComparison hp α_f ho_X Z' ≫ j₁) :=
    SSet.categoricalEquivalences.of_precomp _ _ hResEq hf₁
  exact SSet.categoricalEquivalences.of_postcomp _ _ hj₁ hCompEq

/-- **Section-evaluation equivalence for `etaleSliceFunctor`:** for any ∞-topos `Z`, final object
`t : Z _⦋0⦌`, edge `f : Z.Edge X t`, and `Z' : LTopStrict.{u}`, `lTopSectionEvaluation` at
`etaleSliceDiagSection hZ f` is a categorical equivalence. -/
theorem categoricalEquivalences_lTopSectionEvaluation_etaleSlice {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {X t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (Z' : LTopStrict.{u}) :
    SSet.categoricalEquivalences (lTopSectionEvaluation
      (X := etaleSliceObj hZ t) (A := etaleSliceObj hZ X)
      (isInverseImageFunctor_etaleSliceMap hZ f)
      (etaleSliceDiagSection hZ f) (isFinal_etaleSliceFinalObj hZ X) Z') := by
  have hZ' := Z'.property
  have := hZ'.quasicategory_ambient
  have hAt := (etaleSliceObj hZ t).property
  have hAX := (etaleSliceObj hZ X).property
  have := hAt.quasicategory_ambient
  have := hAX.quasicategory_ambient
  obtain ⟨φ, hφ_eq, hφ_et⟩ := isEtaleLeftGeometricMorphism_etaleSliceMap hZ f
  obtain ⟨U', π', e, hπ', he, hInv, -⟩ := exists_sliceEquivalence_of_isEtale φ hφ_et
  have := π'.sourceTopos.quasicategory_ambient
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ'
  rw [hφ_eq] at hInv
  have hSec : SSet.categoricalEquivalences (sectionComparison
      (isInverseImageFunctor_etaleSliceMap hZ f) (etaleSliceDiagSection hZ f)
      (isFinal_etaleSliceFinalObj hZ X) Z'.val.1) :=
    categoricalEquivalences_sectionComparison_of_equiv_iso hAt hAX hZ'
      (isInverseImageFunctor_etaleSliceMap hZ f) (isFinal_etaleSliceFinalObj hZ X)
      (etaleSliceDiagSection hZ f) π' η' hη' e he hInv.symm
      (bijective_postcomp_etaleSliceDiagSection hZ ht f)
  have := quasicategory_inverseImageFunctors (etaleSliceObj hZ X).val.1 Z'.val.1
  have : (sectionPairs (etaleSliceStraightenedObj hZ f) Z'.val.1).Quasicategory :=
    quasicategory_sectionPairs hZ' (etaleSliceStraightenedObj hZ f)
  have := equivalenceCore_kanComplex (sectionPairs (etaleSliceStraightenedObj hZ f) Z'.val.1)
  have := equivalenceCore_kanComplex (inverseImageFunctors (etaleSliceObj hZ X).val.1 Z'.val.1 : SSet.{u + 1})
  have hcore : SSet.categoricalEquivalences (equivalenceCoreMap (sectionComparison
      (isInverseImageFunctor_etaleSliceMap hZ f) (etaleSliceDiagSection hZ f)
      (isFinal_etaleSliceFinalObj hZ X) Z'.val.1)) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hSec)
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_uliftFunctor_map hcore)

/-! ### Section 3: Undercategory mapping bijection `bijective_etaleSliceUnderPoint` -/

/-- **Undercategory mapping bijection for `etaleSliceFunctor`:** for any ∞-topos `Z`, final object
`t : Z _⦋0⦌`, and edges `f : Z.Edge X t`, `w : Z.Edge W t`, the assignment sending `homMk g`
(`g : Z.Edge W X`, with any `hΔ : g.CompStruct f w`) to
`π₀.mk (SSet.yonedaEquiv (etaleSliceUnderPoint hZ hΔ))` in
`π₀ (leftMappingSpace (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)))
  (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ w))))` is **bijective**. -/
theorem bijective_etaleSliceUnderPoint {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (w : Z.Edge W t) :
    (∀ (g₁ g₂ : Z.Edge W X) (hΔ₁ : g₁.CompStruct f w) (hΔ₂ : g₂.CompStruct f w),
      π₀.mk (SSet.yonedaEquiv (etaleSliceUnderPoint hZ hΔ₁)) =
        π₀.mk (SSet.yonedaEquiv (etaleSliceUnderPoint hZ hΔ₂)) →
      SSet.HomotopyCategory.homMk g₁ = SSet.HomotopyCategory.homMk g₂) ∧
    (∀ c : π₀ (leftMappingSpace
        (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)))
        (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ w)))),
      ∃ (g : Z.Edge W X) (hΔ : g.CompStruct f w),
        π₀.mk (SSet.yonedaEquiv (etaleSliceUnderPoint hZ hΔ)) = c) := by
  have := hZ.quasicategory_ambient
  have hAW := (etaleSliceObj hZ W).property
  have := hAW.quasicategory_ambient
  have := (etaleSliceObj hZ X).property.quasicategory_ambient
  have := (etaleSliceObj hZ t).property.quasicategory_ambient
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have := quasicategory_inverseImageFunctors (etaleSliceObj hZ t).val.1 (etaleSliceObj hZ W).val.1
  have : (sectionPairs (etaleSliceStraightenedObj hZ f) (etaleSliceObj hZ W).val.1).Quasicategory :=
    quasicategory_sectionPairs hAW (etaleSliceStraightenedObj hZ f)
  have hEval := categoricalEquivalences_lTopSectionEvaluation_etaleSlice hZ ht f (etaleSliceObj hZ W)
  obtain ⟨Θ, hΘ, H, -⟩ := exists_equivalence_leftMappingSpace_lTop
    (X := etaleSliceObj hZ t) (A := etaleSliceObj hZ X)
    (isInverseImageFunctor_etaleSliceMap hZ f)
    (etaleSliceDiagSection hZ f) (isFinal_etaleSliceFinalObj hZ X)
    (etaleSliceObj hZ W) hEval
    (isInverseImageFunctor_etaleSliceMap hZ w)
  obtain ⟨d, hd, hdβ, -, -, -⟩ := exists_lTopSectionPairs_fiber
    (X := etaleSliceObj hZ t) (Z := etaleSliceObj hZ W)
    (isInverseImageFunctor_etaleSliceMap hZ w) (etaleSliceStraightenedObj hZ f)
    (isFinal_etaleSliceFinalObj hZ W)
  let M := (SSet.uliftFunctor.{u + 2, u + 1}).obj
    (cylinderMappingFiber (etaleSliceFinalObj hZ W)
      ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f)))
  have : M.KanComplex :=
    (kanComplex_ulift_iff _).2 (cylinderMappingFiber_kanComplex _ _)
  have : (simplicialUndercategory (SSet.const (lTopVertex (etaleSliceObj hZ t)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (leftMappingSpace
      (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ f)))
      (undercategoryVertex (lTopEdge (isInverseImageFunctor_etaleSliceMap hZ w)))).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hdΘ : SSet.categoricalEquivalences (d ≫ Θ) :=
    SSet.categoricalEquivalences.comp_mem _ _ hd hΘ
  have hBijπ₀ : Function.Bijective (SSet.mapπ₀ (d ≫ Θ)) :=
    bijective_mapπ₀_of_categoricalEquivalences_kan hdΘ
  -- Characterize `(d ≫ Θ)(β) = π₀.mk σ` ↔ `σ.MatchesSections h α_f β`:
  have hMatch : ∀ (β : (etaleSliceObj hZ W).val.1.Edge (etaleSliceFinalObj hZ W)
        ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f)))
      (σ : LTopUnderPoint (X := etaleSliceObj hZ t) (A := etaleSliceObj hZ X)
        (Z := etaleSliceObj hZ W) (isInverseImageFunctor_etaleSliceMap hZ f)
        (isInverseImageFunctor_etaleSliceMap hZ w))
      {ψ : (etaleSliceObj hZ X).val.1 ⟶ (etaleSliceObj hZ W).val.1}
      {hψ : IsInverseImageFunctor ψ} (h : σ.HasFunctor hψ),
      SSet.mapπ₀ (d ≫ Θ) (π₀.mk (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β))) =
          π₀.mk (SSet.yonedaEquiv σ) ↔
        σ.MatchesSections h (etaleSliceDiagSection hZ f) β := by
    intro β σ ψ hψ h
    let v : (Δ[0] : SSet.{u + 2}) ⟶ M :=
      SSet.yonedaEquiv.symm (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β))
    have h₁ := H (v ≫ d) σ hψ h
    have h₂ : (v ≫ d) ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (ULift.up
        (equivalenceCoreVertex (sectionPair hAW (isInverseImageFunctor_etaleSliceMap hZ w) β
          (isFinal_etaleSliceFinalObj hZ W)))) := by
      refine (Category.assoc _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
      exact congrArg SSet.yonedaEquiv.symm (hdβ β)
    have h₃ : SSet.yonedaEquiv ((v ≫ d) ≫ Θ) = (d ≫ Θ).app (op ⦋0⦌)
        (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β)) := by
      refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans ?_
      exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
    change π₀.mk ((d ≫ Θ).app (op ⦋0⦌)
      (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β))) = _ ↔ _
    rw [← h₃]
    refine (component_eq_iff _ _).trans (h₁.trans ?_)
    refine (iff_of_eq (congrArg₂ (PathOver _ σ.homotopy) h₂
      (lTopSectionEvaluation_point _ _ _ hψ))).trans ?_
    refine Iff.trans ?_ (exists_edge_sectionPair_iff hAW β
      (isFinal_etaleSliceFinalObj hZ W) ((etaleSliceDiagSection hZ f).map ψ)
      (hψ.isFinal (isFinal_etaleSliceFinalObj hZ X)) (σ.comparison h))
    exact pathOver_core_iff (K := sectionPairs (etaleSliceStraightenedObj hZ f) (etaleSliceObj hZ W).val.1)
      (B := inverseImageFunctors (etaleSliceObj hZ t).val.1 (etaleSliceObj hZ W).val.1)
      (lTopHomIso (etaleSliceObj hZ t) (etaleSliceObj hZ W))
      (isLeftFibration_sectionPairs_snd hAW (etaleSliceStraightenedObj hZ f)) σ.homotopy _ _
  -- Combine `hMatch`, `etaleSliceUnderPoint_matchesSections`, and `bijective_homMk_etaleSliceTriangleSection`!
  obtain ⟨hTriInj, hTriSurj⟩ := bijective_homMk_etaleSliceTriangleSection hZ ht f w
  constructor
  · intro g₁ g₂ hΔ₁ hΔ₂ hEq
    have hM1 := (hMatch (etaleSliceTriangleSection hZ hΔ₁) (etaleSliceUnderPoint hZ hΔ₁)
      (etaleSliceUnderPoint_hasFunctor hZ hΔ₁)).2 (etaleSliceUnderPoint_matchesSections hZ hΔ₁)
    have hM2 := (hMatch (etaleSliceTriangleSection hZ hΔ₂) (etaleSliceUnderPoint hZ hΔ₂)
      (etaleSliceUnderPoint_hasFunctor hZ hΔ₂)).2 (etaleSliceUnderPoint_matchesSections hZ hΔ₂)
    have hπ₀Eq := hBijπ₀.1 (hM1.trans (hEq.trans hM2.symm))
    have hDownEq : π₀.mk ((cylinderMappingFiberVertexEquiv _ _).symm (etaleSliceTriangleSection hZ hΔ₁)) =
        π₀.mk ((cylinderMappingFiberVertexEquiv _ _).symm (etaleSliceTriangleSection hZ hΔ₂)) :=
      component_of_uliftFunctor hπ₀Eq
    exact hTriInj g₁ g₂ hΔ₁ hΔ₂ ((homMk_eq_iff_cylinderMappingFiber_component_eq _ _).2 hDownEq)
  · intro c
    obtain ⟨p₀, hp₀⟩ := hBijπ₀.2 c
    obtain ⟨⟨x⟩, rfl⟩ := π₀.mk_surjective p₀
    let β := cylinderMappingFiberVertexEquiv _ _ x
    obtain ⟨g, hΔ, hgβ⟩ := hTriSurj (SSet.HomotopyCategory.homMk β)
    refine ⟨g, hΔ, ?_⟩
    have hM := (hMatch (etaleSliceTriangleSection hZ hΔ) (etaleSliceUnderPoint hZ hΔ)
      (etaleSliceUnderPoint_hasFunctor hZ hΔ)).2 (etaleSliceUnderPoint_matchesSections hZ hΔ)
    rw [← hM, ← hp₀]
    apply congrArg (SSet.mapπ₀ (d ≫ Θ))
    have hDown := (homMk_eq_iff_cylinderMappingFiber_component_eq _ β).1 hgβ
    have hUp := component_uliftFunctor hDown
    simpa only [β, Equiv.symm_apply_apply] using hUp

end

end HigherToposTheory.EtaleRepresentableUniversal
