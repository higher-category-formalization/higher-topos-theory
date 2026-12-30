module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartA2
import HigherToposTheory.Chapter2.StrongInitiality
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits HomotopicalAlgebra
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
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

/-! ### Section 4c-4: Completing Part A (`sliceOverXOp_edge_isInverseImage`, `eULTopOpIso`, `partA_reduction`) -/

section PartACompletion

/-- Helper: every edge of `sliceBase X` maps under `sliceOverXOp hX ≫ projection` to an edge of
`ambientOppositeCatInfinity` whose opposite in `largeCatInfinity` is `catInfinityEdgeOf f` for an
inverse image functor `f : C_{V₂} ⟶ C_{V₁}`. -/
private theorem sliceOverXOp_edge_isInverseImage {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X) :
    let V₁ : X _⦋0⦌ := (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down
    let V₂ : X _⦋0⦌ := (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).down
    let C₁ := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V₁))
    let C₂ := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V₂))
    ∃ f : C₂.1 ⟶ C₁.1, IsInverseImageFunctor f ∧
      (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map ((e ≫ sliceOverXOp hX ≫ simplicialOvercategoryProjection _) ≫
          catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
        catInfinityEdgeOf (C := C₂) (D := C₁) f := by
  dsimp only
  let V₁ : X _⦋0⦌ := (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down
  let V₂ : X _⦋0⦌ := (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).down
  let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
  let C₁ := catInfinity.vertexEquiv (χCat.app (op ⦋0⦌) (sliceBaseOpVertex V₁))
  let C₂ := catInfinity.vertexEquiv (χCat.app (op ⦋0⦌) (sliceBaseOpVertex V₂))
  let eOp : (Δ[1] : SSet.{u + 2}) ⟶ (sliceBase X).op :=
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map e
  let eCat : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := eOp ≫ χCat
  have hLHS : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map ((e ≫ sliceOverXOp hX ≫ simplicialOvercategoryProjection _) ≫
        catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom = eCat := by
    have hProj : (e ≫ sliceOverXOp hX ≫ simplicialOvercategoryProjection _) ≫
        catInfinity.oppositeIso.{u + 1}.inv =
        e ≫ (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv ≫ SSet.opFunctor.map χCat := by
      calc _ = (e ≫ oppositeOfClassifier χCat) ≫ catInfinity.oppositeIso.{u + 1}.inv :=
              congrArg (fun k ↦ (e ≫ k) ≫ catInfinity.oppositeIso.{u + 1}.inv) (sliceOverXOp_projection hX)
        _ = e ≫ (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv ≫ SSet.opFunctor.map χCat ≫
              catInfinity.oppositeIso.{u + 1}.hom ≫ catInfinity.oppositeIso.{u + 1}.inv := by
              dsimp only [oppositeOfClassifier, χCat]; simp only [Category.assoc]; rfl
        _ = _ := by rw [Iso.hom_inv_id, Category.comp_id]
    refine (congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map k ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom) hProj).trans ?_
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
    have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality χCat
    change (SSet.opFunctor ⋙ SSet.opFunctor).map χCat ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
      (SSet.opFunctorCompOpFunctorIso.app (sliceBase X).op).hom ≫ χCat at hNat
    change _ ≫ SSet.opFunctor.map e ≫ _ ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map χCat ≫ _ = _
    rw [hNat]
    have hInv : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv ≫
        (SSet.opFunctorCompOpFunctorIso.app (sliceBase X).op).hom = 𝟙 (sliceBase X).op := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc (SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv),
      hInv]
    change (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫ (𝟙 _ ≫ χCat) = _
    rw [Category.id_comp, ← Category.assoc]
  have hSrc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv eCat) =
      χCat.app (op ⦋0⦌) (sliceBaseOpVertex V₂) := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hpt : stdSimplex.δ (1 : Fin 2) ≫ eOp = SSet.const (sliceBaseOpVertex V₂) := by
      dsimp only [eOp]
      have hOp : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
          (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← Category.assoc, hOp, Category.assoc, ← SSet.opFunctor.map_comp]
      have hE0 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (ULift.up.{u + 2, u + 1} V₂) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        have h0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [h0, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
      rw [hE0]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hpt, SSet.const_comp, SSet.yonedaEquiv_const]
  have hTgt : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv eCat) =
      χCat.app (op ⦋0⦌) (sliceBaseOpVertex V₁) := by
    rw [delta_yonedaEquiv_local, ← Category.assoc]
    have hpt : stdSimplex.δ (0 : Fin 2) ≫ eOp = SSet.const (sliceBaseOpVertex V₁) := by
      dsimp only [eOp]
      have hOp : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
          (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
        apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← Category.assoc, hOp, Category.assoc, ← SSet.opFunctor.map_comp]
      have hE1 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (ULift.up.{u + 2, u + 1} V₁) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        have h1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [h1, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
      rw [hE1]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hpt, SSet.const_comp, SSet.yonedaEquiv_const]
  have hMem : SSet.yonedaEquiv eCat ∈ LTop.{u}.obj (op ⦋1⦌) := by
    change SSet.yonedaEquiv ((eOp ≫ sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι) ≫ LTop.{u}.ι) ∈ _
    rw [SSet.yonedaEquiv_comp]
    exact ((eOp ≫ sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 _))).2
  obtain ⟨hTop2, _, hLTopM⟩ := (mem_LTop_edge_iff (SSet.yonedaEquiv eCat)).1 hMem
  have hInvRaw : IsInverseImageFunctor (catInfinityOneSimplexFunctor (SSet.yonedaEquiv eCat)) :=
    (isInverseImageFunctor_iff_isLTopMorphism hTop2 _).2 hLTopM
  have hDom : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv eCat))) = C₂ :=
    congrArg catInfinity.vertexEquiv hSrc
  have hCod : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv eCat))) = C₁ :=
    congrArg catInfinity.vertexEquiv hTgt
  let f : C₂.1 ⟶ C₁.1 :=
    eqToHom (congrArg Subtype.val hDom.symm) ≫
      catInfinityOneSimplexFunctor (SSet.yonedaEquiv eCat) ≫
      eqToHom (congrArg Subtype.val hCod)
  have hfInv : IsInverseImageFunctor f := by
    have key : ∀ {A B : SSet.{u + 1}} (hA : A = C₂.1) (hB : B = C₁.1) (g : A ⟶ B),
        IsInverseImageFunctor g → IsInverseImageFunctor (eqToHom hA.symm ≫ g ≫ eqToHom hB) := by
      rintro A B rfl rfl g hg; simpa using hg
    exact key (congrArg Subtype.val hDom) (congrArg Subtype.val hCod) _ hInvRaw
  have hfEdge : catInfinityEdgeOf (C := C₂) (D := C₁) f = eCat := by
    have key : ∀ {A' B' : SmallQuasicategory.{u + 1}} (hA : A' = C₂) (hB : B' = C₁)
        (k : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1}) A' B'),
        catInfinityEdgeOf (C := C₂) (D := C₁)
          (eqToHom (congrArg Subtype.val hA.symm) ≫
            catInfinity.homVertexEquiv A' B' (coherentNerveEdgeEquiv _ _ k) ≫
            eqToHom (congrArg Subtype.val hB)) = k.val := by
      rintro _ _ rfl rfl k
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg Subtype.val ((catInfinity.edgeEquiv C₂ C₁).symm_apply_apply k)
    exact (key hDom hCod ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv eCat),
      by rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = stdSimplex.δ 1 from rfl,
        ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; rfl,
      by rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = stdSimplex.δ 0 from rfl,
        ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; rfl⟩).trans (Equiv.symm_apply_apply SSet.yonedaEquiv eCat)
  exact ⟨f, hfInv, hLHS.trans hfEdge.symm⟩

/-- Helper: transport `simplicialOvercategory` along a postcomposition isomorphism `e : C ≅ D`. -/
private def simplicialOvercategoryPostcompIso {C D : SSet.{v}} (e : C ≅ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) (hy : e.hom.app (op ⦋0⦌) x = y) :
    simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ≅
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D) :=
  let h1 : SSet.const x ≫ e.hom = SSet.const y := by rw [SSet.const_comp, hy]
  let h2 : SSet.const y ≫ e.inv = SSet.const x := by
    rw [← h1, Category.assoc, e.hom_inv_id, Category.comp_id]
  { hom := simplicialOvercategoryPostcomp (SSet.const x) e.hom ≫
      eqToHom (congrArg simplicialOvercategory h1)
    inv := simplicialOvercategoryPostcomp (SSet.const y) e.inv ≫
      eqToHom (congrArg simplicialOvercategory h2)
    hom_inv_id := by
      have key : ∀ {q : (Δ[0] : SSet.{v}) ⟶ D} (hq : SSet.const x ≫ e.hom = q)
          (hq' : q ≫ e.inv = SSet.const x),
          simplicialOvercategoryPostcomp (SSet.const x) e.hom ≫
            eqToHom (congrArg simplicialOvercategory hq) ≫
            simplicialOvercategoryPostcomp q e.inv ≫
            eqToHom (congrArg simplicialOvercategory hq') = 𝟙 _ := by
        rintro _ rfl hq'
        simp only [eqToHom_refl, Category.id_comp]
        apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
        rw [← Category.comp_id (simplicialOvercategoryPostcomp _ e.hom ≫ _)]
        have hEq : ∀ {r : (Δ[0] : SSet.{v}) ⟶ C} (hr : (SSet.const x ≫ e.hom) ≫ e.inv = r),
            (simplicialOvercategoryHomEquiv r _
              (simplicialOvercategoryPostcomp (SSet.const x) e.hom ≫
                simplicialOvercategoryPostcomp (SSet.const x ≫ e.hom) e.inv ≫
                eqToHom (congrArg simplicialOvercategory hr))).val =
            (simplicialOvercategoryHomEquiv (SSet.const x) _ (𝟙 _)).val := by
          rintro _ rfl
          simp only [eqToHom_refl, Category.comp_id]
          rw [simplicialOvercategoryHomEquiv_postcomp,
            ← Category.id_comp (simplicialOvercategoryPostcomp (SSet.const x) e.hom),
            simplicialOvercategoryHomEquiv_postcomp, Category.assoc, e.hom_inv_id, Category.comp_id]
        exact hEq hq'
      simpa only [Category.assoc] using key h1 h2
    inv_hom_id := by
      have key : ∀ {q : (Δ[0] : SSet.{v}) ⟶ C} (hq : SSet.const y ≫ e.inv = q)
          (hq' : q ≫ e.hom = SSet.const y),
          simplicialOvercategoryPostcomp (SSet.const y) e.inv ≫
            eqToHom (congrArg simplicialOvercategory hq) ≫
            simplicialOvercategoryPostcomp q e.hom ≫
            eqToHom (congrArg simplicialOvercategory hq') = 𝟙 _ := by
        rintro _ rfl hq'
        simp only [eqToHom_refl, Category.id_comp]
        apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
        have hEq : ∀ {r : (Δ[0] : SSet.{v}) ⟶ D} (hr : (SSet.const y ≫ e.inv) ≫ e.hom = r),
            (simplicialOvercategoryHomEquiv r _
              (simplicialOvercategoryPostcomp (SSet.const y) e.inv ≫
                simplicialOvercategoryPostcomp (SSet.const y ≫ e.inv) e.hom ≫
                eqToHom (congrArg simplicialOvercategory hr))).val =
            (simplicialOvercategoryHomEquiv (SSet.const y) _ (𝟙 _)).val := by
          rintro _ rfl
          simp only [eqToHom_refl, Category.comp_id]
          rw [simplicialOvercategoryHomEquiv_postcomp,
            ← Category.id_comp (simplicialOvercategoryPostcomp (SSet.const y) e.inv),
            simplicialOvercategoryHomEquiv_postcomp, Category.assoc, e.inv_hom_id, Category.comp_id]
        exact hEq hq'
      simpa only [Category.assoc] using key h2 h1 }

private theorem simplicialOvercategoryPostcompIso_projection {C D : SSet.{v}} (e : C ≅ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) (hy : e.hom.app (op ⦋0⦌) x = y) :
    (simplicialOvercategoryPostcompIso e x y hy).hom ≫
        simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D) =
      simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ≫ e.hom := by
  have key : ∀ {q : (Δ[0] : SSet.{v}) ⟶ D} (hq : SSet.const x ≫ e.hom = q),
      (simplicialOvercategoryPostcomp (SSet.const x) e.hom ≫
        eqToHom (congrArg simplicialOvercategory hq)) ≫ simplicialOvercategoryProjection q =
      simplicialOvercategoryProjection (SSet.const x) ≫ e.hom := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.comp_id]
    exact simplicialOvercategoryPostcomp_projection (SSet.const x) e.hom
  exact key (by rw [SSet.const_comp, hy])

/-- Helper: `simplicialUndercategoryPostcomp` for a monomorphism is a monomorphism. -/
private theorem mono_simplicialUndercategoryPostcomp {K A B : SSet.{v}}
    (p : K ⟶ A) {f : A ⟶ B} [Mono f] :
    Mono (simplicialUndercategoryPostcomp p f) := by
  constructor
  intro T g₁ g₂ h
  apply (simplicialUndercategoryHomEquiv p T).injective
  apply Subtype.ext
  apply (cancel_mono f).1
  have h1 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv (p ≫ f) T k).val) h
  rwa [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_postcomp] at h1

/-- Helper: the cone diagram of `undercategoryIdVertex x` is `SSet.const x`. -/
private theorem simplicialUndercategoryVertexEquiv_idVertex {C : SSet.{v}} (x : C _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)
      (undercategoryIdVertex x)).val = SSet.const x := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  have h1 := simplicialUndercategoryHomEquiv_stdSimplex_right p ⦋0⦌
    (SSet.yonedaEquiv.symm (undercategoryIdVertex x))
  rw [Equiv.apply_symm_apply] at h1
  rw [simplicialUndercategoryVertexEquiv_apply_val]
  change (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm (undercategoryIdVertex x))).val = _
  rw [h1, ← simplicialUndercategoryIsoShared_hom_app_right]
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialUndercategoryIsoShared p).inv_hom_id (op ⦋0⦌))
    (pointUndercategoryIdentity x)
  change ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) (undercategoryIdVertex x)).right = _
  rw [show (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) (undercategoryIdVertex x) =
      pointUndercategoryIdentity x from h2]
  exact congrArg Subtype.val ((joinExtensionsSimplexEquiv p ⦋0⦌).apply_symm_apply ⟨SSet.const x, SSet.comp_const _ _⟩)

/-- Helper: `simplicialUndercategoryPostcomp` preserves `undercategoryIdVertex`. -/
private theorem simplicialUndercategoryPostcomp_idVertex {A B : SSet.{v}}
    (f : A ⟶ B) (x : A _⦋0⦌) (y : B _⦋0⦌) (hy : f.app (op ⦋0⦌) x = y) :
    (simplicialUndercategoryPostcomp (SSet.const x : (Δ[0] : SSet.{v}) ⟶ A) f ≫
      eqToHom (congrArg simplicialUndercategory (by rw [SSet.const_comp, hy]))).app (op ⦋0⦌)
      (undercategoryIdVertex x) = undercategoryIdVertex y := by
  subst hy
  have key : ∀ {q : (Δ[0] : SSet.{v}) ⟶ B} (hq : SSet.const x ≫ f = q)
      (v : (simplicialUndercategory q) _⦋0⦌),
      (simplicialUndercategoryVertexEquiv q v).val =
        (simplicialUndercategoryVertexEquiv (SSet.const x) (undercategoryIdVertex x)).val ≫ f →
      (simplicialUndercategoryPostcomp (SSet.const x) f ≫
        eqToHom (congrArg simplicialUndercategory hq)).app (op ⦋0⦌) (undercategoryIdVertex x) = v := by
    rintro _ rfl v hv
    simp only [eqToHom_refl, Category.comp_id]
    apply (simplicialUndercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryVertexEquiv_apply_val]
    exact hv.symm
  refine key (SSet.const_comp x f) (undercategoryIdVertex (f.app (op ⦋0⦌) x)) ?_
  rw [simplicialUndercategoryVertexEquiv_idVertex, simplicialUndercategoryVertexEquiv_idVertex]
  exact (SSet.const_comp x f).symm

/-- Helper: under `pointUndercategoryOpIso x`, `opObjEquiv.symm (undercategoryIdVertex x)` maps to
the identity overcategory vertex whose `overcategoryVertexEdgeMap` is `SSet.const (opObjEquiv.symm x)`. -/
private theorem pointUndercategoryOpIso_idVertex {C : SSet.{v}} (x : C _⦋0⦌) :
    overcategoryVertexEdgeMap
      ((pointUndercategoryOpIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm (undercategoryIdVertex x))) =
      SSet.const (opObjEquiv.symm x) := by
  dsimp only [overcategoryVertexEdgeMap]
  rw [pointUndercategoryOpIso_vertex x (undercategoryIdVertex x),
    simplicialUndercategoryVertexEquiv_idVertex]
  dsimp only [oppositeCoconeDiagram]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  rfl

/-- Strict identification of `E_U_Cat.op` with `E_P_raw := pullback resX_P (sliceOverXOp hX)` over
`sliceBase X`, together with the exact image of `opObjEquiv.symm e₀_cat`. -/
private def eCatOpIso {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
    let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex U))
    let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
          ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
        congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
      exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
    let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
    let vX := lTopVertex (LTopStrict.of hX)
    let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
    let eCat : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :=
      etaleSliceLTopEmbedding hX ≫
        simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
    let uCat := eCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
    let E_U_Cat := pullback (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat
    let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
    let resX_P : simplicialOvercategory q_P ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
    E_U_Cat.op ≅ pullback resX_P (sliceOverXOp hX) := by
  dsimp only
  let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
  let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex U))
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
  let vX := lTopVertex (LTopStrict.of hX)
  let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
  let eCat : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :=
    etaleSliceLTopEmbedding hX ≫
      simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
      eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
  let uCat := eCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
  let E_U_Cat := pullback (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat
  let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
  let resX_P : simplicialOvercategory q_P ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
  have hvX' : (catInfinity.oppositeIso.{u + 1}.hom).app (op ⦋0⦌) (opObjEquiv.symm vXCat) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc) := by
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex]
    exact congrArg Opposite.op (vertexEquiv_lTopVertex (LTopStrict.of hX))
  let eBase : (simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})).op ≅
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    pointUndercategoryOpIso vXCat ≪≫
      simplicialOvercategoryPostcompIso catInfinity.oppositeIso.{u + 1} (opObjEquiv.symm vXCat)
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) hvX'
  let w_U := (sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} U)
  have hwU : eBase.hom.app (op ⦋0⦌) (opObjEquiv.symm uCat) = w_U := rfl
  have hEdgeEq : overcategoryVertexEdgeMap w_U = q_P := (sliceOverXOp_vertex_edge hX U).2.1
  let eIter : (simplicialUndercategory (SSet.const uCat)).op ≅ simplicialOvercategory q_P :=
    pointUndercategoryOpIso uCat ≪≫
      simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U hwU ≪≫
      iteratedOvercategoryIso w_U ≪≫
      eqToIso (congrArg simplicialOvercategory hEdgeEq)
  have hIterProj : eIter.hom ≫ resX_P =
      SSet.opFunctor.map (simplicialUndercategoryProjection (SSet.const uCat)) ≫ eBase.hom := by
    dsimp only [eIter]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    have hEqRes : eqToHom (congrArg simplicialOvercategory hEdgeEq) ≫ resX_P =
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (δ_zero_overcategoryVertexEdgeMap w_U) := by
      have key : ∀ {q : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
          (hq : overcategoryVertexEdgeMap w_U = q)
          (h0 : stdSimplex.δ (0 : Fin 2) ≫ q = _),
          eqToHom (congrArg simplicialOvercategory hq) ≫
            simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) h0 =
          simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (δ_zero_overcategoryVertexEdgeMap w_U) := by
        rintro _ rfl h0; simp only [eqToHom_refl, Category.id_comp]
      exact key hEdgeEq (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
    rw [hEqRes, iteratedOvercategoryIso_hom_restrict,
      simplicialOvercategoryPostcompIso_projection,
      ← Category.assoc, pointUndercategoryOpIso_hom_projection]
  have hBaseOp : (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv ≫
      SSet.opFunctor.map eCat ≫ eBase.hom = sliceOverXOp hX := by
    dsimp only [sliceOverXOp, eBase, eCat, simplicialOvercategoryPostcompIso]
    simp only [Iso.trans_hom]
    rfl
  have : SSet.opFunctor.{u + 2}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hOpPb : IsPullback
      (SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat))
      (SSet.opFunctor.map (pullback.snd (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat))
      (SSet.opFunctor.map (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)))
      (SSet.opFunctor.map eCat) :=
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat).map SSet.opFunctor
  have hPb : IsPullback
      (SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫ eIter.hom)
      (SSet.opFunctor.map (pullback.snd (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫
        (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).hom)
      resX_P (sliceOverXOp hX) := by
    refine hOpPb.of_iso (Iso.refl _) eIter (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)) eBase
      (Category.id_comp _).symm (Category.id_comp _).symm hIterProj.symm ?_
    rw [← hBaseOp, Iso.hom_inv_id_assoc]
  exact hPb.isoPullback

/-- Helper: restricting `iteratedOvercategoryIso y` along `stdSimplex.δ 1` (the `0`-vertex `proj y`)
coincides with postcomposition by `simplicialOvercategoryProjection (const a)`. -/
private theorem iteratedOvercategoryIso_hom_restrict_δ_one {C : SSet.{v}} {a : C _⦋0⦌}
    (y : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    let b := (simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)).app (op ⦋0⦌) y
    have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ overcategoryVertexEdgeMap y = SSet.const b := by
      dsimp only [overcategoryVertexEdgeMap]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
      rw [h1, simplicialOvercategoryVertexEquiv_apply_val,
        ← Category.id_comp (SSet.yonedaEquiv.symm y), ← simplicialOvercategoryProjection_homEquiv]
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const, Category.id_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    (iteratedOvercategoryIso y).hom ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) hδ₁ =
      simplicialOvercategoryPostcomp (SSet.const y) (simplicialOvercategoryProjection (SSet.const a)) ≫
        eqToHom (congrArg simplicialOvercategory (SSet.const_comp y _)) := by
  dsimp only
  let b := (simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)).app (op ⦋0⦌) y
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ overcategoryVertexEdgeMap y = SSet.const b := by
    dsimp only [overcategoryVertexEdgeMap]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
    rw [h1, simplicialOvercategoryVertexEquiv_apply_val,
      ← Category.id_comp (SSet.yonedaEquiv.symm y), ← simplicialOvercategoryProjection_homEquiv]
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const, Category.id_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let P := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶
    simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C))
  apply (simplicialOvercategoryHomEquiv (SSet.const b) P).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  have hPostVal : ∀ {q : (Δ[0] : SSet.{v}) ⟶ C}
      (hq : SSet.const y ≫ simplicialOvercategoryProjection (SSet.const a) = q),
      (simplicialOvercategoryHomEquiv q P
        (simplicialOvercategoryPostcomp (SSet.const y) (simplicialOvercategoryProjection (SSet.const a)) ≫
          eqToHom (congrArg simplicialOvercategory hq))).val =
      (simplicialOvercategoryHomEquiv (SSet.const y) P (𝟙 P)).val ≫
        simplicialOvercategoryProjection (SSet.const a) := by
    rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
    rw [← Category.id_comp (simplicialOvercategoryPostcomp _ _)]
    exact simplicialOvercategoryHomEquiv_postcomp (SSet.const y) (simplicialOvercategoryProjection (SSet.const a)) (𝟙 P)
  rw [hPostVal (SSet.const_comp y _)]
  have hHom : (simplicialOvercategoryHomEquiv (overcategoryVertexEdgeMap y) P
      (iteratedOvercategoryIso y).hom).val =
      (simplicialJoinBifunctor.map (𝟙 P ×ₘ (simplicialJoinStdIso.{v} 0 0).inv) ≫
        (simplicialJoinAssocIso P (Δ[0] : SSet.{v}) Δ[0]).inv) ≫
        (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin P Δ[0])
          (simplicialOvercategoryHomEquiv (SSet.const y) P (𝟙 P)).val).val := by
    dsimp only [iteratedOvercategoryIso, Equiv.coe_fn_mk]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [hHom, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  have h1 : (𝟙 P ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ (𝟙 P ×ₘ (simplicialJoinStdIso.{v} 0 0).inv) =
      𝟙 P ×ₘ simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
    apply Prod.ext
    · exact Category.id_comp _
    · change stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0]
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
  have hAssoc : simplicialJoinBifunctor.map (𝟙 P ×ₘ simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0]) ≫
      (simplicialJoinAssocIso P (Δ[0] : SSet.{v}) Δ[0]).inv =
      simplicialJoinInl (simplicialJoin P (Δ[0] : SSet.{v})) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact (inl_simplicialJoinAssocIso_hom P (Δ[0] : SSet.{v}) Δ[0]).symm
  rw [h1, hAssoc, simplicialOvercategoryProjection_homEquiv]

private theorem overcategoryVertexEdgeMap_postcomp {A B : SSet.{v}} (f : A ⟶ B)
    (a : A _⦋0⦌) (b : B _⦋0⦌) (hb : f.app (op ⦋0⦌) a = b)
    (z : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ A)) _⦋0⦌) :
    overcategoryVertexEdgeMap
      ((simplicialOvercategoryPostcomp (SSet.const a) f ≫
        eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hb]))).app (op ⦋0⦌) z) =
      overcategoryVertexEdgeMap z ≫ f := by
  subst hb
  have key : ∀ {q : (Δ[0] : SSet.{v}) ⟶ B} (hq : SSet.const a ≫ f = q),
      (simplicialOvercategoryVertexEquiv q
        ((simplicialOvercategoryPostcomp (SSet.const a) f ≫
          eqToHom (congrArg simplicialOvercategory hq)).app (op ⦋0⦌) z)).val =
        (simplicialOvercategoryVertexEquiv (SSet.const a) z).val ≫ f := by
    rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp]
  dsimp only [overcategoryVertexEdgeMap]; rw [key (SSet.const_comp a f), Category.assoc]

private theorem eCatOpIso_hom_snd {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
    let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex U))
    let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
          ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
        congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
      exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
    let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
    let vX := lTopVertex (LTopStrict.of hX)
    let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
    let eCat : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :=
      etaleSliceLTopEmbedding hX ≫
        simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
    let uCat := eCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
    let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
    let resX_P : simplicialOvercategory q_P ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
    (eCatOpIso hX U).hom ≫ pullback.snd resX_P (sliceOverXOp hX) =
      SSet.opFunctor.map (pullback.snd (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫
        (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).hom := by
  unfold eCatOpIso
  exact IsPullback.isoPullback_hom_snd _

set_option maxHeartbeats 1200000 in
/-- Under `eCatOpIso hX U`, the canonical identity vertex `opObjEquiv.symm e₀_cat` maps to a vertex
whose `δ 1`-restriction (`op C_U`) in `ambientOppositeCatInfinity` has functor homotopic to `𝟙 C_U`. -/
private theorem eCatOpIso_hom_idVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌) :
    let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
    let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex U))
    let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
          ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
        congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
      exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
    let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
    let vX := lTopVertex (LTopStrict.of hX)
    let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
    let eCat : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :=
      etaleSliceLTopEmbedding hX ≫
        simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
    let uCat := eCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
    let e₀Cat : (pullback (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uCat))
        (SSet.const (sliceBaseOpVertex U))
        (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
    let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
    let resX_P : simplicialOvercategory q_P ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
    let resC_P : simplicialOvercategory q_P ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) p_U)
    let y₀ := (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm e₀Cat)
    (pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) y₀ = ULift.up.{u + 2, u + 1} U ∧
    overcategoryVertexEdgeMap ((resC_P.app (op ⦋0⦌)) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) y₀)) =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) := by
  dsimp only
  let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
  let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex U))
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
  let vX := lTopVertex (LTopStrict.of hX)
  let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
  let eCat : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :=
    etaleSliceLTopEmbedding hX ≫
      simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
      eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
  let uCat := eCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
  let E_U_Cat := pullback (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat
  let e₀Cat : E_U_Cat _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uCat))
      (SSet.const (sliceBaseOpVertex U))
      (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
  let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
  let resX_P : simplicialOvercategory q_P ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
  let resC_P : simplicialOvercategory q_P ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) p_U)
  let y₀ := (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm e₀Cat)
  have hSndE0 : (pullback.snd (simplicialUndercategoryProjection (SSet.const uCat)) eCat).app (op ⦋0⦌) e₀Cat =
      sliceBaseOpVertex U := by
    dsimp only [e₀Cat]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  have hFstE0 : (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat).app (op ⦋0⦌) e₀Cat =
      undercategoryIdVertex uCat := by
    dsimp only [e₀Cat]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  constructor
  · have hSnd := ConcreteCategory.congr_hom (NatTrans.congr_app (eCatOpIso_hom_snd hX U) (op ⦋0⦌))
      (opObjEquiv.symm e₀Cat)
    refine hSnd.trans ?_
    change (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).hom.app (op ⦋0⦌)
      (opObjEquiv.symm ((pullback.snd _ eCat).app (op ⦋0⦌) e₀Cat)) = _
    rw [hSndE0]; rfl
  · -- Compute `resC_P (fst y₀)` directly from the definition of `eCatOpIso`!
    have hvX' : (catInfinity.oppositeIso.{u + 1}.hom).app (op ⦋0⦌) (opObjEquiv.symm vXCat) =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc) := by
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex]
      exact congrArg Opposite.op (vertexEquiv_lTopVertex (LTopStrict.of hX))
    let eBase := pointUndercategoryOpIso vXCat ≪≫
      simplicialOvercategoryPostcompIso catInfinity.oppositeIso.{u + 1} (opObjEquiv.symm vXCat)
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) hvX'
    let w_U := (sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} U)
    have hFstIso : (eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX) =
        SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫
          (pointUndercategoryOpIso uCat).hom ≫
          (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
          (iteratedOvercategoryIso w_U).hom ≫
          eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1) := by
      unfold eCatOpIso
      exact IsPullback.isoPullback_hom_fst _
    have hFstApp := ConcreteCategory.congr_hom (NatTrans.congr_app hFstIso (op ⦋0⦌)) (opObjEquiv.symm e₀Cat)
    let f0 : E_U_Cat.op ⟶ (simplicialUndercategory (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)).op :=
      SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection
        (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat)
    have hOpFst : f0.app (op ⦋0⦌) (opObjEquiv.symm e₀Cat) = opObjEquiv.symm (undercategoryIdVertex uCat) := by
      change opObjEquiv.symm ((pullback.fst (simplicialUndercategoryProjection
        (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat).app (op ⦋0⦌) e₀Cat) = _
      rw [hFstE0]
    let z₁ := (pointUndercategoryOpIso uCat).hom.app (op ⦋0⦌) (opObjEquiv.symm (undercategoryIdVertex uCat))
    let z₂ := (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom.app (op ⦋0⦌) z₁
    have hz₁_edge : overcategoryVertexEdgeMap z₁ = SSet.const (opObjEquiv.symm uCat) :=
      pointUndercategoryOpIso_idVertex uCat
    have hz₂_edge : overcategoryVertexEdgeMap z₂ = SSet.const w_U :=
      (overcategoryVertexEdgeMap_postcomp eBase.hom (opObjEquiv.symm uCat) w_U rfl z₁).trans
        (by rw [hz₁_edge, SSet.const_comp]; rfl)
    -- Now compute `overcategoryVertexEdgeMap (resC_P (eqToHom ... (iteratedOvercategoryIso w_U z₂)))`
    have hProjWU : (simplicialOvercategoryProjection _).app (op ⦋0⦌) w_U =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U) :=
      (sliceOverXOp_vertex_edge hX U).1
    have hδ₁_wU : stdSimplex.δ (1 : Fin 2) ≫ overcategoryVertexEdgeMap w_U =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) := by
      rw [(sliceOverXOp_vertex_edge hX U).2.1, edgePosetDiagram_δ_one]
    let postP : simplicialOvercategory (SSet.const w_U : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryPostcomp (SSet.const w_U) (simplicialOvercategoryProjection _) ≫
        eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hProjWU]))
    have hKeyRes : (iteratedOvercategoryIso w_U).hom ≫
        eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1) ≫ resC_P = postP := by
      have hKey0 := iteratedOvercategoryIso_hom_restrict_δ_one w_U
      have key : ∀ {q : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
          (hq : overcategoryVertexEdgeMap w_U = q)
          {b : ambientOppositeCatInfinity.{u + 1} _⦋0⦌}
          (hb : (simplicialOvercategoryProjection _).app (op ⦋0⦌) w_U = b)
          (h1 : stdSimplex.δ (1 : Fin 2) ≫ q = SSet.const b),
          (iteratedOvercategoryIso w_U).hom ≫ eqToHom (congrArg simplicialOvercategory hq) ≫
            simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) h1 =
          simplicialOvercategoryPostcomp (SSet.const w_U) (simplicialOvercategoryProjection _) ≫
            eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hb])) := by
        rintro _ rfl _ rfl h1
        simp only [eqToHom_refl, Category.id_comp]
        exact hKey0
      exact key (sliceOverXOp_vertex_edge hX U).2.1 hProjWU (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) p_U)
    have hAppEq : resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) y₀) =
        postP.app (op ⦋0⦌) z₂ := by
      let g0 : (simplicialUndercategory (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)).op ⟶
          simplicialOvercategory (SSet.const (coherentNerveVertex
            (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
        (pointUndercategoryOpIso uCat).hom ≫
          (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫ postP
      have hComp : (eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX) ≫ resC_P = f0 ≫ g0 :=
        calc _ = ((eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX)) ≫ resC_P :=
                (Category.assoc _ _ _).symm
          _ = (f0 ≫ (pointUndercategoryOpIso uCat).hom ≫
                (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
                (iteratedOvercategoryIso w_U).hom ≫
                eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1)) ≫ resC_P :=
                congrArg (· ≫ resC_P) hFstIso
          _ = f0 ≫ (pointUndercategoryOpIso uCat).hom ≫
                (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
                ((iteratedOvercategoryIso w_U).hom ≫
                  eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1) ≫ resC_P) := by
                simp only [Category.assoc]
          _ = f0 ≫ g0 := congrArg (fun k ↦ f0 ≫ _ ≫ _ ≫ k) hKeyRes
      have hStep := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) (opObjEquiv.symm e₀Cat)
      have hL : resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) y₀) =
          ((eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX) ≫ resC_P).app (op ⦋0⦌) (opObjEquiv.symm e₀Cat) := rfl
      have hM : (f0 ≫ g0).app (op ⦋0⦌) (opObjEquiv.symm e₀Cat) =
          g0.app (op ⦋0⦌) (f0.app (op ⦋0⦌) (opObjEquiv.symm e₀Cat)) := rfl
      have hR : g0.app (op ⦋0⦌) (opObjEquiv.symm (undercategoryIdVertex uCat)) = postP.app (op ⦋0⦌) z₂ := rfl
      exact hL.trans (hStep.trans (hM.trans ((congrArg (g0.app (op ⦋0⦌)) hOpFst).trans hR)))
    rw [hAppEq]
    dsimp only [postP]
    rw [overcategoryVertexEdgeMap_postcomp (simplicialOvercategoryProjection _) w_U
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) hProjWU z₂,
      hz₂_edge, SSet.const_comp, hProjWU]

set_option maxHeartbeats 600000 in
/-- Helper: lifting a simplex `σ₁ : Δ[m] ⟶ (largeCatInfinity_{X/})_{uCat/}` into
`(LTop_{X/})_{uL/}` whenever its base simplex `σ₁ ≫ proj` lies in `LTop_{X/}` and each `1 → j+2`
vertex edge lies in `LTop`. -/
private theorem exists_iteratedUndercategory_lift_LTop
    (vX : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (uL : (simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _)) _⦋0⦌)
    {m : ℕ}
    (σ₁ : (Δ[m] : SSet.{u + 2}) ⟶ simplicialUndercategory
      (SSet.const ((simplicialUndercategoryPostcomp (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))).app (op ⦋0⦌) uL) :
        (Δ[0] : SSet.{u + 2}) ⟶ _))
    (σL : (Δ[m] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _))
    (hProj : σ₁ ≫ simplicialUndercategoryProjection _ =
      σL ≫ simplicialUndercategoryPostcomp (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι)))
    (hEdge1 : ∀ j : Fin (m + 1),
      SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv
          (SSet.const ((simplicialUndercategoryPostcomp (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) LTop.{u}.ι ≫
            eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))).app (op ⦋0⦌) uL))
          (σ₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).val ≫
        simplicialUndercategoryProjection (SSet.const (LTop.{u}.ι.app (op ⦋0⦌) vX))) ∈
        LTop.{u}.obj (op ⦋1⦌)) :
    let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
    let postLTop : simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
        simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
      simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
    let uCat := postLTop.app (op ⦋0⦌) uL
    let postU : simplicialUndercategory (SSet.const uL : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
        simplicialUndercategory (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
      simplicialUndercategoryPostcomp (SSet.const uL) postLTop ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp uL postLTop))
    ∃ σ₁_L : (Δ[m] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const uL : (Δ[0] : SSet.{u + 2}) ⟶ _),
      σ₁_L ≫ postU = σ₁ := by
  dsimp only
  let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
  let postLTop : simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
      simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
    simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
      eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
  have : Mono postLTop := by
    dsimp only [postLTop]
    have := mono_simplicialUndercategoryPostcomp (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) (f := LTop.{u}.ι)
    exact mono_comp _ _
  let uCat := postLTop.app (op ⦋0⦌) uL
  let postU : simplicialUndercategory (SSet.const uL : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
      simplicialUndercategory (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
    simplicialUndercategoryPostcomp (SSet.const uL) postLTop ≫
      eqToHom (congrArg simplicialUndercategory (SSet.const_comp uL postLTop))
  have hPostLTop_proj : postLTop ≫ simplicialUndercategoryProjection (SSet.const vXCat) =
      simplicialUndercategoryProjection (SSet.const vX) ≫ LTop.{u}.ι := by
    have key : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
        (hq : SSet.const vX ≫ LTop.{u}.ι = q),
        (simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
          eqToHom (congrArg simplicialUndercategory hq)) ≫ simplicialUndercategoryProjection q =
        simplicialUndercategoryProjection (SSet.const vX) ≫ LTop.{u}.ι := by
      rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
      exact simplicialUndercategoryChange_projection _ _ _ _
    exact key (SSet.const_comp vX LTop.{u}.ι)
  have hPostLTop_val : ∀ (z : (simplicialUndercategory (SSet.const vX)) _⦋0⦌),
      (simplicialUndercategoryVertexEquiv (SSet.const vXCat) (postLTop.app (op ⦋0⦌) z)).val =
      (simplicialUndercategoryVertexEquiv (SSet.const vX) z).val ≫ LTop.{u}.ι := by
    intro z
    have key : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
        (hq : SSet.const vX ≫ LTop.{u}.ι = q),
        (simplicialUndercategoryVertexEquiv q
          ((simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
            eqToHom (congrArg simplicialUndercategory hq)).app (op ⦋0⦌) z)).val =
        (simplicialUndercategoryVertexEquiv (SSet.const vX) z).val ≫ LTop.{u}.ι := by
      rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
      rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_apply_val,
        ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_postcomp]
    exact key (SSet.const_comp vX LTop.{u}.ι)
  let cone₁ : simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[m] ⟶
      simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
    (simplicialUndercategoryHomEquiv (SSet.const uCat) Δ[m] σ₁).val
  let cone₂ : simplicialJoin (Δ[0] : SSet.{u + 2}) (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[m]) ⟶
      largeCatInfinity.{u} :=
    (simplicialUndercategoryHomEquiv (SSet.const vXCat) _ cone₁).val
  let n₁ : ℕ := 0 + m + 1
  let n₂ : ℕ := 0 + n₁ + 1
  let eJoin : simplicialJoin (Δ[0] : SSet.{u + 2}) (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[m]) ≅
      (Δ[n₂] : SSet.{u + 2}) :=
    simplicialJoinBifunctor.mapIso
      (show ((Δ[0] : SSet.{u + 2}), simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[m]) ≅
          ((Δ[0] : SSet.{u + 2}), (Δ[n₁] : SSet.{u + 2})) from
        { hom := 𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (simplicialJoinStdIso.{u + 2} 0 m).hom
          inv := 𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (simplicialJoinStdIso.{u + 2} 0 m).inv
          hom_inv_id := Prod.ext (Category.id_comp _) (Iso.hom_inv_id _)
          inv_hom_id := Prod.ext (Category.id_comp _) (Iso.inv_hom_id _) }) ≪≫
      simplicialJoinStdIso.{u + 2} 0 n₁
  let τ : (Δ[n₂] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := eJoin.inv ≫ cone₂
  have hCone₁_inl : simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[m] ≫ cone₁ = SSet.const uCat :=
    (simplicialUndercategoryHomEquiv (SSet.const uCat) Δ[m] σ₁).property
  have hCone₁_inr : simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[m] ≫ cone₁ = σL ≫ postLTop :=
    (simplicialUndercategoryProjection_homEquiv (SSet.const uCat) σ₁).symm.trans hProj
  have hCone₂_inl : simplicialJoinInl (Δ[0] : SSet.{u + 2}) (simplicialJoin Δ[0] Δ[m]) ≫ cone₂ =
      SSet.const vXCat :=
    (simplicialUndercategoryHomEquiv (SSet.const vXCat) _ cone₁).property
  have hCone₂_inr : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (simplicialJoin Δ[0] Δ[m]) ≫ cone₂ =
      cone₁ ≫ simplicialUndercategoryProjection (SSet.const vXCat) :=
    (simplicialUndercategoryProjection_homEquiv (SSet.const vXCat) cone₁).symm
  -- Arithmetic helpers for `inl'`, `inr'`, `tensorHomOf`:
  have hInlVal : ∀ {a b : ℕ} (i : Fin (a + 1)),
      ((AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌).toOrderHom i).val = i.val := fun i ↦ by
    rw [AugmentedSimplexCategory.inl'_eval]; rfl
  have hInrVal : ∀ {a b : ℕ} (j : Fin (b + 1)),
      ((AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌).toOrderHom j).val = a + 1 + j.val := fun j ↦ by
    rw [AugmentedSimplexCategory.inr'_eval]; rfl
  have hTens0 : ∀ {b : ℕ} (β : ⦋0⦌ ⟶ ⦋b⦌),
      ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 0).val = 0 := by
    intro b β
    have h0' := congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
      (𝟙 (WithInitial.of ⦋0⦌)) (AugmentedSimplexCategory.inclusion.map β))
    change AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫ AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β =
        𝟙 ⦋0⦌ ≫ AugmentedSimplexCategory.inl' ⦋0⦌ ⦋b⦌ at h0'
    rw [Category.id_comp] at h0'
    have h := congrArg (fun f : ⦋0⦌ ⟶ ⦋0 + b + 1⦌ ↦ (f.toOrderHom 0).val) h0'
    have h0 : (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (0 : Fin 2) := by
      apply Fin.ext; exact hInlVal 0
    have hL : ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ ≫ AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 0).val =
        ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 0).val := by
      change ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom
        ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0)).val = _
      rw [h0]
    rw [← hL, h, hInlVal]; rfl
  have hTens1 : ∀ {b : ℕ} (β : ⦋0⦌ ⟶ ⦋b⦌),
      ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 1).val = 1 + (β.toOrderHom 0).val := by
    intro b β
    have h1' := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
      (𝟙 (WithInitial.of ⦋0⦌)) (AugmentedSimplexCategory.inclusion.map β))
    change AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫ AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β =
        β ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋b⦌ at h1'
    have h := congrArg (fun f : ⦋0⦌ ⟶ ⦋0 + b + 1⦌ ↦ (f.toOrderHom 0).val) h1'
    have h1 : (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = (1 : Fin 2) := by
      apply Fin.ext; exact hInrVal 0
    have hL : ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ ≫ AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 0).val =
        ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 1).val := by
      change ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom
        ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0)).val = _
      rw [h1]
    rw [← hL, h]
    change ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋b⦌).toOrderHom (β.toOrderHom 0)).val = _
    rw [hInrVal]
  have hVert0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0) ≫ τ = SSet.const vXCat := by
    dsimp only [τ, eJoin]
    rw [Iso.trans_inv, Functor.mapIso_inv, ← Category.assoc, ← Category.assoc]
    have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0) ≫
        (simplicialJoinStdIso.{u + 2} 0 n₁).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[n₁] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by
        ext i; fin_cases i; exact (hInlVal (0 : Fin 1)).symm)
    rw [h0, simplicialJoinInl_naturality, Category.id_comp, hCone₂_inl]
  have hSubInr : ∀ {k : SimplexCategory} (β : k ⟶ ⦋n₁⦌),
      stdSimplex.map (β ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌) ≫ τ =
        stdSimplex.map β ≫ (simplicialJoinStdIso.{u + 2} 0 m).inv ≫
          cone₁ ≫ simplicialUndercategoryProjection (SSet.const vXCat) := by
    intro k β
    dsimp only [τ, eJoin]
    rw [stdSimplex.map_comp, Iso.trans_inv, Functor.mapIso_inv]
    simp only [Category.assoc]
    rw [← Category.assoc (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌)),
      show stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌) ≫
        (simplicialJoinStdIso.{u + 2} 0 n₁).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[n₁] from by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr],
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, hCone₂_inr]
  have hSubInl0 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌ ≫
        AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌) ≫ τ =
      SSet.const uCat ≫ simplicialUndercategoryProjection (SSet.const vXCat) := by
    rw [hSubInr]
    have h1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌) ≫
        (simplicialJoinStdIso.{u + 2} 0 m).inv = simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[m] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    rw [← Category.assoc, h1, ← Category.assoc, hCone₁_inl]
  have hSubInrM : ∀ {k : SimplexCategory} (γ : k ⟶ ⦋m⦌),
      stdSimplex.map (γ ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌ ≫
        AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌) ≫ τ =
      stdSimplex.map γ ≫ σL ≫ simplicialUndercategoryProjection (SSet.const vX) ≫ LTop.{u}.ι := by
    intro k γ
    rw [← Category.assoc γ, hSubInr, stdSimplex.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌)),
      show stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌) ≫
        (simplicialJoinStdIso.{u + 2} 0 m).inv = simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[m] from by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr],
      ← Category.assoc (simplicialJoinInr _ _), hCone₁_inr, Category.assoc, hPostLTop_proj]
  have hVertMem : ∀ (i : Fin (n₂ + 1)),
      (largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ i).op (SSet.yonedaEquiv τ) ∈
        LTop.{u}.obj (op ⦋0⦌) := by
    intro i
    rw [SSet.yonedaEquiv_naturality]
    by_cases hi0 : i.val = 0
    · have hiEq : SimplexCategory.const ⦋0⦌ ⦋n₂⦌ i = SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0 := by
        ext k; fin_cases k; exact hi0
      rw [hiEq, hVert0, SSet.yonedaEquiv_const]; exact vX.2
    · by_cases hi1 : i.val = 1
      · have hiEq : SimplexCategory.const ⦋0⦌ ⦋n₂⦌ i =
            AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌ ≫
              AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌ := by
          ext k; fin_cases k
          change i.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌).toOrderHom
            ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌).toOrderHom 0)).val
          rw [hInrVal, hInlVal]; exact hi1
        rw [hiEq, hSubInl0]
        have hu : (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ simplicialUndercategoryProjection (SSet.const vXCat) =
            (SSet.const uL : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ simplicialUndercategoryProjection (SSet.const vX) ≫ LTop.{u}.ι := by
          rw [← hPostLTop_proj, ← Category.assoc]
          exact congrArg (· ≫ simplicialUndercategoryProjection (SSet.const vXCat)) (SSet.const_comp uL postLTop).symm
        rw [hu, ← Category.assoc, SSet.yonedaEquiv_comp]
        exact (((SSet.const uL : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ simplicialUndercategoryProjection (SSet.const vX)).app
          (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))).2
      · have hiLt : i.val < n₂ + 1 := i.isLt
        let j : Fin (m + 1) := ⟨i.val - 2, by dsimp only [n₂, n₁] at hiLt; omega⟩
        have hiEq : SimplexCategory.const ⦋0⦌ ⦋n₂⦌ i =
            SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫
              AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌ ≫
              AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌ := by
          ext k; fin_cases k
          change i.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌).toOrderHom
            ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌).toOrderHom j)).val
          rw [hInrVal, hInrVal]; dsimp only [j]; omega
        rw [hiEq, hSubInrM, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
        exact ((stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ σL ≫
          simplicialUndercategoryProjection (SSet.const vX)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))).2
  have hτ_mem : SSet.yonedaEquiv τ ∈ LTop.{u}.obj (op ⦋n₂⦌) := by
    refine isVertexEdgeDetermined_LTop (SSet.yonedaEquiv τ) hVertMem (fun α ↦ ?_)
    let a := α.toOrderHom 0
    let b := α.toOrderHom 1
    have haLt : a.val < n₂ + 1 := a.isLt
    have hbLt : b.val < n₂ + 1 := b.isLt
    have hab : a ≤ b := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    by_cases heq : a = b
    · have hα : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n₂⦌ a := by
        ext k; fin_cases k
        · rfl
        · exact congrArg Fin.val heq.symm
      rw [hα, op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]
      exact LTop.{u}.map (SimplexCategory.σ (0 : Fin 1)).op (hVertMem a)
    · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun h ↦ heq (Fin.ext h))
      rw [SSet.yonedaEquiv_naturality]
      by_cases ha0 : a.val = 0
      · let β : ⦋0⦌ ⟶ ⦋n₁⦌ := SimplexCategory.const ⦋0⦌ ⦋n₁⦌ ⟨b.val - 1, by dsimp only [n₂, n₁] at hbLt ⊢; omega⟩
        have hα : α = AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β := by
          ext k; fin_cases k
          · exact ha0.trans (hTens0 β).symm
          · change b.val = ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β).toOrderHom 1).val
            rw [hTens1 β]; change b.val = 1 + (b.val - 1); omega
        have hEdge0 : stdSimplex.map α ≫ τ =
            (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            (simplicialUndercategoryHomEquiv (SSet.const vXCat) Δ[0]
              (stdSimplex.map β ≫ (simplicialJoinStdIso.{u + 2} 0 m).inv ≫ cone₁)).val := by
          rw [hα]; dsimp only [τ, eJoin]
          rw [Iso.trans_inv, Functor.mapIso_inv, ← Category.assoc, ← Category.assoc]
          have hN := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) β
          have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.map_id ⦋0⦌
          have h1 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) β) ≫
              (simplicialJoinStdIso.{u + 2} 0 n₁).inv =
              (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.map β) := by
            rw [Iso.comp_inv_eq, Category.assoc, ← hId0]
            exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hN.symm
          rw [h1]; simp only [Category.assoc]
          rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.map β)),
            ← CategoryTheory.Functor.map_comp]
          have hProd : (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.map β) ≫
              (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (simplicialJoinStdIso.{u + 2} 0 m).inv) =
              𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.map β ≫ (simplicialJoinStdIso.{u + 2} 0 m).inv) := by
            apply Prod.ext; exact Category.id_comp _; rfl
          rw [hProd]
          exact congrArg ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ ·)
            (simplicialUndercategoryHomEquiv_naturality (SSet.const vXCat)
              (stdSimplex.map β ≫ (simplicialJoinStdIso.{u + 2} 0 m).inv) cone₁).symm
        rw [hEdge0]
        by_cases hb1 : b.val = 1
        · have hβ : β = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌ := by
            ext k; fin_cases k; rw [hInlVal]; change b.val - 1 = 0; omega
          have hConePt : stdSimplex.map β ≫ (simplicialJoinStdIso.{u + 2} 0 m).inv ≫ cone₁ =
              SSet.const uCat := by
            rw [hβ, ← Category.assoc,
              show stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌) ≫
                (simplicialJoinStdIso.{u + 2} 0 m).inv = simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[m] from by
                  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl],
              hCone₁_inl]
          rw [hConePt]
          have hEqV : (simplicialUndercategoryHomEquiv (SSet.const vXCat) Δ[0] (SSet.const uCat)).val =
              (simplicialUndercategoryVertexEquiv (SSet.const vXCat) (postLTop.app (op ⦋0⦌) uL)).val := by
            rw [simplicialUndercategoryVertexEquiv_apply_val]
            exact congrArg (fun f ↦ (simplicialUndercategoryHomEquiv (SSet.const vXCat) Δ[0] f).val)
              (SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]))
          rw [hEqV, hPostLTop_val uL, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const vX) uL).val).app
            (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))).2
        · let j : Fin (m + 1) := ⟨b.val - 2, by dsimp only [n₂, n₁] at hbLt; omega⟩
          have hβ : β = SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫
              AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌ := by
            ext k; fin_cases k
            change b.val - 1 = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌).toOrderHom j).val
            rw [hInrVal]; dsimp only [j]; omega
          let wL : (simplicialUndercategory (SSet.const vX)) _⦋0⦌ :=
            σL.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)
          have hConePt : stdSimplex.map β ≫ (simplicialJoinStdIso.{u + 2} 0 m).inv ≫ cone₁ =
              SSet.const (postLTop.app (op ⦋0⦌) wL) := by
            rw [hβ, stdSimplex.map_comp, Category.assoc,
              ← Category.assoc (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌)),
              show stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌) ≫
                (simplicialJoinStdIso.{u + 2} 0 m).inv = simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[m] from by
                  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr],
              hCone₁_inr, ← Category.assoc]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            have h1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ σL = SSet.const wL := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
            rw [h1, SSet.const_comp, SSet.yonedaEquiv_const]
          rw [hConePt]
          have hEqV : (simplicialUndercategoryHomEquiv (SSet.const vXCat) Δ[0]
              (SSet.const (postLTop.app (op ⦋0⦌) wL))).val =
              (simplicialUndercategoryVertexEquiv (SSet.const vXCat) (postLTop.app (op ⦋0⦌) wL)).val := by
            rw [simplicialUndercategoryVertexEquiv_apply_val]
            exact congrArg (fun f ↦ (simplicialUndercategoryHomEquiv (SSet.const vXCat) Δ[0] f).val)
              (SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]))
          rw [hEqV, hPostLTop_val wL, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            (simplicialUndercategoryVertexEquiv (SSet.const vX) wL).val).app
            (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))).2
      · by_cases ha1 : a.val = 1
        · let j : Fin (m + 1) := ⟨b.val - 2, by dsimp only [n₂, n₁] at hbLt; omega⟩
          have hα : α = AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫
              AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌ := by
            ext k; fin_cases k
            · change a.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌).toOrderHom
                ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).toOrderHom 0)).val
              rw [hInrVal, hTens0]; omega
            · change b.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌).toOrderHom
                ((AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).toOrderHom 1)).val
              rw [hInrVal, hTens1]; change b.val = 0 + 1 + (1 + j.val); dsimp only [j]; omega
          rw [hα, hSubInr]
          have hN := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
          have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.map_id ⦋0⦌
          have h1 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
                (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) ≫
              (simplicialJoinStdIso.{u + 2} 0 m).inv =
              (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ
                  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) := by
            rw [Iso.comp_inv_eq, Category.assoc, ← hId0]
            exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hN.symm
          rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
            ← simplicialUndercategoryHomEquiv_naturality]
          have hPt1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ σ₁ =
              SSet.const (σ₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
          rw [hPt1]
          have hEqV : (simplicialUndercategoryHomEquiv (SSet.const uCat) Δ[0]
              (SSet.const (σ₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))).val =
              (simplicialUndercategoryVertexEquiv (SSet.const uCat)
                (σ₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).val := by
            rw [simplicialUndercategoryVertexEquiv_apply_val]
            exact congrArg (fun f ↦ (simplicialUndercategoryHomEquiv (SSet.const uCat) Δ[0] f).val)
              (SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]))
          rw [hEqV]
          exact hEdge1 j
        · let γ : ⦋1⦌ ⟶ ⦋m⦌ :=
            SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then ⟨a.val - 2, by dsimp only [n₂, n₁] at haLt ⊢; omega⟩
                else ⟨b.val - 2, by dsimp only [n₂, n₁] at hbLt ⊢; omega⟩,
              fun k₁ k₂ hk ↦ by
                fin_cases k₁ <;> fin_cases k₂
                · exact le_rfl
                · change a.val - 2 ≤ b.val - 2; omega
                · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hk)
                · exact le_rfl⟩
          have hα : α = γ ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌ ≫
              AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌ := by
            ext k; fin_cases k
            · change a.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌).toOrderHom
                ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌).toOrderHom ⟨a.val - 2, _⟩)).val
              rw [hInrVal, hInrVal]; dsimp only; omega
            · change b.val = ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n₁⦌).toOrderHom
                ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m⦌).toOrderHom ⟨b.val - 2, _⟩)).val
              rw [hInrVal, hInrVal]; dsimp only; omega
          rw [hα, hSubInrM, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact ((stdSimplex.map γ ≫ σL ≫ simplicialUndercategoryProjection (SSet.const vX)).app
            (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))).2
  have hτ_range : Subcomplex.range τ ≤ LTop.{u} := by
    rintro d _ ⟨s, rfl⟩
    have hs : τ.app d s = (largeCatInfinity.{u}).map (stdSimplex.objEquiv s).op (SSet.yonedaEquiv τ) :=
      congrArg (fun f ↦ f.app d s) (Equiv.symm_apply_apply SSet.yonedaEquiv τ).symm
    rw [hs]
    exact LTop.{u}.map (stdSimplex.objEquiv s).op hτ_mem
  let cone₂_L : simplicialJoin (Δ[0] : SSet.{u + 2}) (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[m]) ⟶
      (LTop.{u} : SSet.{u + 2}) := eJoin.hom ≫ Subcomplex.lift τ hτ_range
  have hCone₂_L_ι : cone₂_L ≫ LTop.{u}.ι = cone₂ := by
    dsimp only [cone₂_L, τ]; rw [Category.assoc, Subcomplex.lift_ι, Iso.hom_inv_id_assoc]
  let cone₁_L : simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[m] ⟶
      simplicialUndercategory (SSet.const vX) :=
    (simplicialUndercategoryHomEquiv (SSet.const vX) _).symm ⟨cone₂_L, by
      apply (cancel_mono LTop.{u}.ι).1
      rw [Category.assoc, hCone₂_L_ι, hCone₂_inl, SSet.const_comp]⟩
  have hCone₁_L_post : cone₁_L ≫ postLTop = cone₁ := by
    apply (simplicialUndercategoryHomEquiv (SSet.const vXCat) _).injective
    apply Subtype.ext
    have hKey : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
        (hq : SSet.const vX ≫ LTop.{u}.ι = q),
        (simplicialUndercategoryHomEquiv q _
          (cone₁_L ≫ simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
            eqToHom (congrArg simplicialUndercategory hq))).val =
        (simplicialUndercategoryHomEquiv (SSet.const vX) _ cone₁_L).val ≫ LTop.{u}.ι := by
      rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
      exact simplicialUndercategoryHomEquiv_postcomp (SSet.const vX) LTop.{u}.ι cone₁_L
    rw [hKey (SSet.const_comp vX LTop.{u}.ι)]
    dsimp only [cone₁_L]; rw [Equiv.apply_symm_apply]
    exact hCone₂_L_ι
  let σ₁_L : (Δ[m] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const uL) :=
    (simplicialUndercategoryHomEquiv (SSet.const uL) Δ[m]).symm ⟨cone₁_L, by
      apply (cancel_mono postLTop).1
      rw [Category.assoc, hCone₁_L_post, hCone₁_inl, SSet.const_comp]⟩
  refine ⟨σ₁_L, ?_⟩
  apply (simplicialUndercategoryHomEquiv (SSet.const uCat) Δ[m]).injective
  apply Subtype.ext
  have hKey : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const vXCat)}
      (hq : SSet.const uL ≫ postLTop = q),
      (simplicialUndercategoryHomEquiv q Δ[m]
        (σ₁_L ≫ simplicialUndercategoryPostcomp (SSet.const uL) postLTop ≫
          eqToHom (congrArg simplicialUndercategory hq))).val =
      (simplicialUndercategoryHomEquiv (SSet.const uL) Δ[m] σ₁_L).val ≫ postLTop := by
    rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
    exact simplicialUndercategoryHomEquiv_postcomp (SSet.const uL) postLTop σ₁_L
  rw [hKey (SSet.const_comp uL postLTop)]
  dsimp only [σ₁_L]; rw [Equiv.apply_symm_apply]
  exact hCone₁_L_post

set_option maxHeartbeats 1600000 in
/-- **Strict identification `E_U_LTop.op ≅ E_U_op`** (the component subcomplex of `E_P_raw` where the
induced functor `C_U ⟶ C_V` is an inverse image functor), compatible with projections to
`sliceBase X`. -/
private theorem exists_eULTopOpIso {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌) :
    let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
    let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex U))
    let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
          ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
        congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
      exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
    let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
    let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX)
    let e₀LTop : E_U_LTop _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
        (SSet.const (sliceBaseOpVertex U))
        (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
    let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
    let resX_P : simplicialOvercategory q_P ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
    let resC_P : simplicialOvercategory q_P ⟶
        simplicialOvercategory (SSet.const (coherentNerveVertex
          (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) p_U)
    let E_P_raw := pullback resX_P (sliceOverXOp hX)
    let P_EP : E_P_raw _⦋0⦌ → Prop := fun x ↦
      let V : X _⦋0⦌ := ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x).down
      let C_V := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
        (op ⦋0⦌) (sliceBaseOpVertex V))
      let yC := resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x)
      ∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
          (op ⦋0⦌) w = yC ∧
        IsInverseImageFunctor (fiberVertexFunctor C_U C_V w)
    ∃ e : E_U_LTop.op ≅ (componentSubcomplex E_P_raw P_EP : SSet.{u + 2}),
      e.hom ≫ (componentSubcomplex E_P_raw P_EP).ι ≫ pullback.snd resX_P (sliceOverXOp hX) =
        SSet.opFunctor.map (pullback.snd _ _) ≫ (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).hom ∧
      (pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (opObjEquiv.symm e₀LTop))) =
        ULift.up.{u + 2, u + 1} U ∧
      overcategoryVertexEdgeMap (resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (opObjEquiv.symm e₀LTop))))) =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) := by
  dsimp only
  let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
  let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex U))
  have hC_U : IsInfinityTopos.{u, u + 1} C_U.1 :=
    (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex U)).2
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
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
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
  let vX := lTopVertex (LTopStrict.of hX)
  let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
  let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX)
  let e₀LTop : E_U_LTop _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
      (SSet.const (sliceBaseOpVertex U))
      (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
  let postLTop : simplicialUndercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
      simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
    simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
      eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))
  have : Mono postLTop := by
    dsimp only [postLTop]
    have := mono_simplicialUndercategoryPostcomp (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ _) (f := LTop.{u}.ι)
    exact mono_comp _ _
  let eCat := etaleSliceLTopEmbedding hX ≫ postLTop
  let uCat := eCat.app (op ⦋0⦌) (sliceBaseOpVertex U)
  have huCat : postLTop.app (op ⦋0⦌) uLTop = uCat := rfl
  let postU : simplicialUndercategory (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _) ⟶
      simplicialUndercategory (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
    simplicialUndercategoryPostcomp (SSet.const uLTop) postLTop ≫
      eqToHom (congrArg simplicialUndercategory (by rw [SSet.const_comp, huCat]))
  have : Mono postU := by
    dsimp only [postU]
    have := mono_simplicialUndercategoryPostcomp (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _) (f := postLTop)
    exact mono_comp _ _
  have hPostU_proj : postU ≫ simplicialUndercategoryProjection (SSet.const uCat) =
      simplicialUndercategoryProjection (SSet.const uLTop) ≫ postLTop := by
    have key : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const vXCat)}
        (hq : SSet.const uLTop ≫ postLTop = q),
        (simplicialUndercategoryPostcomp (SSet.const uLTop) postLTop ≫
          eqToHom (congrArg simplicialUndercategory hq)) ≫ simplicialUndercategoryProjection q =
        simplicialUndercategoryProjection (SSet.const uLTop) ≫ postLTop := by
      rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
      exact simplicialUndercategoryChange_projection _ _ _ _
    exact key (by rw [SSet.const_comp, huCat])
  let E_U_Cat := pullback (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat
  let ι_LTop : E_U_LTop ⟶ E_U_Cat :=
    pullback.lift (pullback.fst _ _ ≫ postU) (pullback.snd _ _)
      (by rw [Category.assoc, hPostU_proj, ← Category.assoc, pullback.condition, Category.assoc])
  have : Mono ι_LTop := by
    constructor; intro T g₁ g₂ h
    apply pullback.hom_ext
    · apply (cancel_mono postU).1
      simpa only [Category.assoc, ι_LTop, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) h
    · simpa only [Category.assoc, ι_LTop, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) h
  let q_P := edgePosetDiagram (A := X_qc) (B := C_U) p_U
  let resX_P : simplicialOvercategory q_P ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) p_U)
  let resC_P : simplicialOvercategory q_P ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) p_U)
  let E_P_raw := pullback resX_P (sliceOverXOp hX)
  let P_EP : E_P_raw _⦋0⦌ → Prop := fun x ↦
    let V : X _⦋0⦌ := ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x).down
    let C_V := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V))
    let yC := resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x)
    ∃ w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
        (op ⦋0⦌) w = yC ∧
      IsInverseImageFunctor (fiberVertexFunctor C_U C_V w)
  let j : E_U_LTop.op ⟶ E_P_raw := SSet.opFunctor.map ι_LTop ≫ (eCatOpIso hX U).hom
  have : SSet.opFunctor.{u + 2}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : Mono j := mono_comp _ _
  -- Key characterization: a simplex `σ : Δ[m] ⟶ E_U_Cat` factors through `ι_LTop : E_U_LTop ⟶ E_U_Cat`
  -- iff at every vertex `i : Fin (m + 1)`, its `b → i` edge `C_U ⟶ C_{V_i}` lies in `LTop`!
  -- Wait: let's prove `Subcomplex.range j = componentSubcomplex E_P_raw P_EP` directly on simplices!
  -- First, for any vertex `x : E_P_raw _⦋0⦌`, identify its `uCat ⟶ C_V` edge in `largeCatInfinity` with `fiberVertexFunctor C_U C_V w`!
  have hEdgeMatch : ∀ (c : E_U_Cat _⦋0⦌),
      let x := (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm c)
      let e_c : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv (SSet.const uCat)
          ((pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat).app (op ⦋0⦌) c)).val ≫
        simplicialUndercategoryProjection (SSet.const vXCat)
      P_EP x ↔ SSet.yonedaEquiv e_c ∈ LTop.{u}.obj (op ⦋1⦌) := by
    intro c
    dsimp only
    let x := (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm c)
    let V : X _⦋0⦌ := ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x).down
    let C_V := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V))
    have hC_V : IsInfinityTopos.{u, u + 1} C_V.1 :=
      (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app
        (op ⦋0⦌) (sliceBaseOpVertex V)).2
    let yC := resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x)
    -- Compute `overcategoryVertexEdgeMap yC` in terms of `e_c`!
    let c₁ := (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat).app (op ⦋0⦌) c
    let e_c : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv (SSet.const uCat) c₁).val ≫
        simplicialUndercategoryProjection (SSet.const vXCat)
    have hyC_proj : (simplicialOvercategoryProjection _).app (op ⦋0⦌) yC =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V) := by
      have h1 : resC_P ≫ simplicialOvercategoryProjection _ = resX_P ≫ simplicialOvercategoryProjection _ := by
        rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryRestrict_projection]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
        ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x)
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ simplicialOvercategoryProjection _) (pullback.condition (f := resX_P) (g := sliceOverXOp hX)))
        (op ⦋0⦌)) x
      refine h2.trans (h3.trans ?_)
      exact (sliceOverXOp_vertex_edge hX V).1
    let w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const yC) (𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, hyC_proj]))
    have hw_fst : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
        (op ⦋0⦌) w = yC := by
      dsimp only [w]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    -- Show `catInfinityEdgeOf (fiberVertexFunctor C_U C_V w) = e_c`!
    have hEdgeEq : catInfinityEdgeOf (C := C_U) (D := C_V) (fiberVertexFunctor C_U C_V w) = e_c := by
      rw [← opIso_edge_eq_catInfinityEdgeOf w]
      -- Compute `overcategoryVertexEdgeMap yC` via `hKeyRes` (from `eCatOpIso_hom_idVertex`)!
      have hvX' : (catInfinity.oppositeIso.{u + 1}.hom).app (op ⦋0⦌) (opObjEquiv.symm vXCat) =
          coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc) := by
        apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
        rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex]
        exact congrArg Opposite.op (vertexEquiv_lTopVertex (LTopStrict.of hX))
      let eBase := pointUndercategoryOpIso vXCat ≪≫
        simplicialOvercategoryPostcompIso catInfinity.oppositeIso.{u + 1} (opObjEquiv.symm vXCat)
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) hvX'
      let w_U := (sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} U)
      have hProjWU : (simplicialOvercategoryProjection _).app (op ⦋0⦌) w_U =
          coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U) :=
        (sliceOverXOp_vertex_edge hX U).1
      have hFstIso : (eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX) =
          SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫
            (pointUndercategoryOpIso uCat).hom ≫
            (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
            (iteratedOvercategoryIso w_U).hom ≫
            eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1) := by
        unfold eCatOpIso
        exact IsPullback.isoPullback_hom_fst _
      have hKeyRes : (iteratedOvercategoryIso w_U).hom ≫
          eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1) ≫ resC_P =
          simplicialOvercategoryPostcomp (SSet.const w_U) (simplicialOvercategoryProjection _) ≫
          eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hProjWU])) := by
        have hKey0 := iteratedOvercategoryIso_hom_restrict_δ_one w_U
        have key : ∀ {q : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
            (hq : overcategoryVertexEdgeMap w_U = q)
            {b : ambientOppositeCatInfinity.{u + 1} _⦋0⦌}
            (hb : (simplicialOvercategoryProjection _).app (op ⦋0⦌) w_U = b)
            (h1 : stdSimplex.δ (1 : Fin 2) ≫ q = SSet.const b),
            (iteratedOvercategoryIso w_U).hom ≫ eqToHom (congrArg simplicialOvercategory hq) ≫
              simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) h1 =
            simplicialOvercategoryPostcomp (SSet.const w_U) (simplicialOvercategoryProjection _) ≫
              eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hb])) := by
          rintro _ rfl _ rfl h1
          simp only [eqToHom_refl, Category.id_comp]
          exact hKey0
        exact key (sliceOverXOp_vertex_edge hX U).2.1 hProjWU (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) p_U)
      have hEdgeW : (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val =
          overcategoryVertexEdgeMap yC := by
        dsimp only [overcategoryVertexEdgeMap]
        congr 1
        rw [simplicialOvercategoryVertexEquiv_apply_val]
        change (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _)).val = _
        rw [SSet.yonedaEquiv_symm_comp, hw_fst]
      rw [hEdgeW]
      have hyC_edge : overcategoryVertexEdgeMap yC =
          overcategoryVertexEdgeMap ((pointUndercategoryOpIso uCat).hom.app (op ⦋0⦌) (opObjEquiv.symm c₁)) ≫
            eBase.hom ≫ simplicialOvercategoryProjection _ := by
        have hY : yC = (simplicialOvercategoryPostcomp (SSet.const w_U) (simplicialOvercategoryProjection _) ≫
            eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hProjWU]))).app (op ⦋0⦌)
            ((simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom.app (op ⦋0⦌)
              ((pointUndercategoryOpIso uCat).hom.app (op ⦋0⦌) (opObjEquiv.symm c₁))) := by
          have hComp : (eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX) ≫ resC_P =
              SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection
                (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫
              (pointUndercategoryOpIso uCat).hom ≫
              (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
              (simplicialOvercategoryPostcomp (SSet.const w_U) (simplicialOvercategoryProjection _) ≫
                eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hProjWU]))) :=
            calc _ = ((eCatOpIso hX U).hom ≫ pullback.fst resX_P (sliceOverXOp hX)) ≫ resC_P :=
                    (Category.assoc _ _ _).symm
              _ = (SSet.opFunctor.map (pullback.fst (simplicialUndercategoryProjection
                    (SSet.const uCat : (Δ[0] : SSet.{u + 2}) ⟶ _)) eCat) ≫
                    (pointUndercategoryOpIso uCat).hom ≫
                    (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
                    (iteratedOvercategoryIso w_U).hom ≫
                    eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1)) ≫ resC_P :=
                    congrArg (· ≫ resC_P) hFstIso
              _ = SSet.opFunctor.map _ ≫ (pointUndercategoryOpIso uCat).hom ≫
                    (simplicialOvercategoryPostcompIso eBase (opObjEquiv.symm uCat) w_U rfl).hom ≫
                    ((iteratedOvercategoryIso w_U).hom ≫
                      eqToHom (congrArg simplicialOvercategory (sliceOverXOp_vertex_edge hX U).2.1) ≫ resC_P) := by
                    simp only [Category.assoc]
              _ = _ := congrArg (fun k ↦ _ ≫ _ ≫ _ ≫ k) hKeyRes
          have hStep := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) (opObjEquiv.symm c)
          simp only [NatTrans.comp_app, types_comp_apply] at hStep
          exact hStep
        rw [hY, overcategoryVertexEdgeMap_postcomp (simplicialOvercategoryProjection _) w_U _ hProjWU]
        dsimp only [simplicialOvercategoryPostcompIso]
        rw [overcategoryVertexEdgeMap_postcomp eBase.hom (opObjEquiv.symm uCat) w_U rfl, Category.assoc]
      have heBase_proj : eBase.hom ≫ simplicialOvercategoryProjection _ =
          SSet.opFunctor.map (simplicialUndercategoryProjection (SSet.const vXCat)) ≫
            catInfinity.oppositeIso.{u + 1}.hom := by
        dsimp only [eBase]
        rw [Iso.trans_hom, Category.assoc, simplicialOvercategoryPostcompIso_projection,
          ← Category.assoc, pointUndercategoryOpIso_hom_projection]
      have hyC_edge' : overcategoryVertexEdgeMap yC =
          overcategoryVertexEdgeMap ((pointUndercategoryOpIso uCat).hom.app (op ⦋0⦌) (opObjEquiv.symm c₁)) ≫
            SSet.opFunctor.map (simplicialUndercategoryProjection (SSet.const vXCat)) ≫
            catInfinity.oppositeIso.{u + 1}.hom :=
        hyC_edge.trans (congrArg (_ ≫ ·) heBase_proj)
      refine (congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map (k ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom) hyC_edge').trans ?_
      dsimp only [overcategoryVertexEdgeMap]
      rw [pointUndercategoryOpIso_vertex uCat c₁, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
      dsimp only [oppositeCoconeDiagram]
      rw [Category.assoc (oppositeUnderJoinSimplexIso _ _).inv, ← SSet.opFunctor.map_comp,
        ← Category.assoc (simplicialJoinStdIso.{u + 2} 0 0).inv,
        ← Category.assoc ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ _),
        SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.opIso.{u + 2} ⦋1⦌).inv]
      have hJoinOp' : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
          SSet.opFunctor.map (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv)) ≫
            (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 2}) ⦋0⦌).inv) =
          (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).inv :=
        (congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map k)
          (Category.assoc _ _ _)).trans joinStdZeroOp_eq.{u + 2}
      have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality
        ((simplicialUndercategoryVertexEquiv (SSet.const uCat) c₁).val ≫
          simplicialUndercategoryProjection (SSet.const vXCat))
      change (SSet.opFunctor ⋙ SSet.opFunctor).map _ ≫
          (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
        (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).hom ≫ _ at hNat
      calc _ = (((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
            SSet.opFunctor.map (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv)) ≫
              (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 2}) ⦋0⦌).inv)) ≫
            (SSet.opFunctor ⋙ SSet.opFunctor).map _) ≫
            (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom :=
            congrArg (· ≫ _) (Category.assoc _ _ _).symm
        _ = ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).inv) ≫
            (SSet.opFunctor ⋙ SSet.opFunctor).map _ ≫
            (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom := by
            rw [hJoinOp', Category.assoc]
        _ = e_c := by
            rw [hNat, Category.assoc, Iso.inv_hom_id_assoc]
            rfl
    -- Now compare `P_EP x` and `SSet.yonedaEquiv e_c ∈ LTop.{u}.obj (op ⦋1⦌)`!
    have hSrcEc : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e_c) =
        (catInfinity.vertexEquiv.symm C_U) := by
      rw [← hEdgeEq, delta_yonedaEquiv_local]
      apply catInfinity.vertexEquiv.injective; rw [Equiv.apply_symm_apply]
      exact ((catInfinity.edgeEquiv C_U C_V).symm (fiberVertexFunctor C_U C_V w)).property.1
    have hTgtEc : (largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e_c) =
        (catInfinity.vertexEquiv.symm C_V) := by
      rw [← hEdgeEq, delta_yonedaEquiv_local]
      apply catInfinity.vertexEquiv.injective; rw [Equiv.apply_symm_apply]
      exact ((catInfinity.edgeEquiv C_U C_V).symm (fiberVertexFunctor C_U C_V w)).property.2
    have hFunEq : ∀ {A B : SSet.{u + 1}} (hA : A = C_U.1) (hB : B = C_V.1) (g : A ⟶ B),
        IsInverseImageFunctor g ↔ IsInverseImageFunctor (eqToHom hA.symm ≫ g ≫ eqToHom hB) := by
      rintro A B rfl rfl g; simp
    have hDomEc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e_c)) = C_U := by
      rw [hSrcEc, Equiv.apply_symm_apply]
    have hCodEc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e_c)) = C_V := by
      rw [hTgtEc, Equiv.apply_symm_apply]
    have hCatFun : fiberVertexFunctor C_U C_V w =
        eqToHom (congrArg Subtype.val hDomEc.symm) ≫
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_c) ≫
        eqToHom (congrArg Subtype.val hCodEc) := by
      have key : ∀ {A' B' : SmallQuasicategory.{u + 1}} (hA : A' = C_U) (hB : B' = C_V)
          (k : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1}) A' B'),
          k.val = catInfinityEdgeOf (C := C_U) (D := C_V) (fiberVertexFunctor C_U C_V w) →
          fiberVertexFunctor C_U C_V w =
            eqToHom (congrArg Subtype.val hA.symm) ≫
              catInfinity.homVertexEquiv A' B' (coherentNerveEdgeEquiv _ _ k) ≫
              eqToHom (congrArg Subtype.val hB) := by
        rintro _ _ rfl rfl k hk
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hk' : k = (catInfinity.edgeEquiv C_U C_V).symm (fiberVertexFunctor C_U C_V w) :=
          Subtype.ext hk
        rw [hk']
        exact ((catInfinity.edgeEquiv C_U C_V).apply_symm_apply _).symm
      exact key hDomEc hCodEc ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv e_c),
        by rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = stdSimplex.δ 1 from rfl,
          ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; rfl,
        by rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = stdSimplex.δ 0 from rfl,
          ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; rfl⟩
        ((Equiv.symm_apply_apply SSet.yonedaEquiv e_c).trans hEdgeEq.symm)
    constructor
    · rintro ⟨w', hw'fst, hw'inv⟩
      have hwEq : w' = w := by
        apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          have hApp (u : (HigherToposTheory.rightMappingSpace
              (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
              (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌) :
              SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫ pullback.fst (simplicialOvercategoryProjection
                (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
                  (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
                (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))) =
              (pullback.fst (simplicialOvercategoryProjection
                (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
                  (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
                (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
                (op ⦋0⦌) u :=
            (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
          exact (hApp w').trans (hw'fst.trans (hw_fst.symm.trans (hApp w).symm))
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hwEq] at hw'inv
      rw [mem_LTop_edge_iff]
      refine ⟨by rw [hDomEc]; exact hC_U, by rw [hCodEc]; exact hC_V, ?_⟩
      have hInv1 : IsInverseImageFunctor (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_c)) :=
        (hFunEq (congrArg Subtype.val hDomEc) (congrArg Subtype.val hCodEc) _).2 (hCatFun ▸ hw'inv)
      exact (isInverseImageFunctor_iff_isLTopMorphism (by rw [hDomEc]; exact hC_U) _).1 hInv1
    · intro hMem
      obtain ⟨hTopSrc, _, hLTopM⟩ := (mem_LTop_edge_iff (SSet.yonedaEquiv e_c)).1 hMem
      have hInv1 : IsInverseImageFunctor (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_c)) :=
        (isInverseImageFunctor_iff_isLTopMorphism hTopSrc _).2 hLTopM
      exact ⟨w, hw_fst, hCatFun.symm ▸ (hFunEq (congrArg Subtype.val hDomEc) (congrArg Subtype.val hCodEc) _).1 hInv1⟩
  -- Prove `Subcomplex.range j = componentSubcomplex E_P_raw P_EP`!
  have hRange : Subcomplex.range j = componentSubcomplex E_P_raw P_EP := by
    apply le_antisymm
    · rw [range_le_componentSubcomplex_iff]
      intro v
      let v0 := opObjEquiv v
      have hv0 : opObjEquiv.symm v0 = v := Equiv.symm_apply_apply _ v
      rw [← hv0]
      change P_EP ((eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm (ι_LTop.app (op ⦋0⦌) v0)))
      refine (hEdgeMatch (ι_LTop.app (op ⦋0⦌) v0)).2 ?_
      -- Show `e_c` for `ι_LTop v0` literally factors through `LTop.{u}.ι`!
      let v1 := (pullback.fst (simplicialUndercategoryProjection (SSet.const uLTop))
        (etaleSliceLTopEmbedding hX)).app (op ⦋0⦌) v0
      have hLift : ι_LTop ≫ pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat =
          pullback.fst (simplicialUndercategoryProjection (SSet.const uLTop)) (etaleSliceLTopEmbedding hX) ≫ postU :=
        pullback.lift_fst _ _ _
      have hFst : (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat).app (op ⦋0⦌)
          (ι_LTop.app (op ⦋0⦌) v0) = postU.app (op ⦋0⦌) v1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hLift (op ⦋0⦌)) v0
      have hValPost : ∀ {A B : SSet.{u + 2}} (f : A ⟶ B) (a : A _⦋0⦌) (b : B _⦋0⦌)
          (hb : f.app (op ⦋0⦌) a = b)
          (z : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u + 2}) ⟶ A)) _⦋0⦌),
          (simplicialUndercategoryVertexEquiv (SSet.const b)
            ((simplicialUndercategoryPostcomp (SSet.const a) f ≫
              eqToHom (congrArg simplicialUndercategory (by rw [SSet.const_comp, hb]))).app (op ⦋0⦌) z)).val =
            (simplicialUndercategoryVertexEquiv (SSet.const a) z).val ≫ f := by
        intro A B f a b hb z; subst hb
        have key : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ B} (hq : SSet.const a ≫ f = q),
            (simplicialUndercategoryVertexEquiv q
              ((simplicialUndercategoryPostcomp (SSet.const a) f ≫
                eqToHom (congrArg simplicialUndercategory hq)).app (op ⦋0⦌) z)).val =
              (simplicialUndercategoryVertexEquiv (SSet.const a) z).val ≫ f := by
          rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
          rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_apply_val,
            ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_postcomp]
        exact key (SSet.const_comp a f)
      have hPostLTop_proj : postLTop ≫ simplicialUndercategoryProjection (SSet.const vXCat) =
          simplicialUndercategoryProjection (SSet.const vX) ≫ LTop.{u}.ι := by
        have key : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hq : SSet.const vX ≫ LTop.{u}.ι = q),
            (simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
              eqToHom (congrArg simplicialUndercategory hq)) ≫ simplicialUndercategoryProjection q =
            simplicialUndercategoryProjection (SSet.const vX) ≫ LTop.{u}.ι := by
          rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]
          exact simplicialUndercategoryChange_projection _ _ _ _
        exact key (SSet.const_comp vX LTop.{u}.ι)
      rw [hFst, hValPost postLTop uLTop uCat huCat v1, Category.assoc, hPostLTop_proj,
        ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv (SSet.const uLTop) v1).val ≫
        simplicialUndercategoryProjection (SSet.const vX)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))).2
    · -- Reverse inclusion: every `m`-simplex `σ` in `componentSubcomplex E_P_raw P_EP` lies in `range j`!
      intro d x hx
      induction d using Opposite.rec with
      | op d =>
        induction d using SimplexCategory.rec with
        | _ m =>
          let σ_op : (Δ[m] : SSet.{u + 2}) ⟶ E_P_raw := SSet.yonedaEquiv.symm x
          let σ_cat_op : (Δ[m] : SSet.{u + 2}) ⟶ E_U_Cat.op := σ_op ≫ (eCatOpIso hX U).inv
          let σ_cat : (Δ[m] : SSet.{u + 2}) ⟶ E_U_Cat :=
            (stdSimplex.opIso.{u + 2} ⦋m⦌).inv ≫ SSet.opFunctor.map σ_cat_op ≫
              (SSet.opFunctorCompOpFunctorIso.app E_U_Cat).hom
          -- Lift `σ_cat ≫ fst : Δ[m] ⟶ (Cat_{X/})_{uCat/}` to `(LTop_{X/})_{uLTop/}` using `isVertexEdgeDetermined_LTop`!
          let σ₁ : (Δ[m] : SSet.{u + 2}) ⟶ simplicialUndercategory (SSet.const uCat) :=
            σ_cat ≫ pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat
          let σ₂ : (Δ[m] : SSet.{u + 2}) ⟶ (sliceBase X).op :=
            σ_cat ≫ pullback.snd (simplicialUndercategoryProjection (SSet.const uCat)) eCat
          have hInvOp : (stdSimplex.opIso.{u + 2} ⦋m⦌).inv ≫
              SSet.opFunctor.map (stdSimplex.opIso.{u + 2} ⦋m⦌).inv =
              (SSet.opFunctorCompOpFunctorIso.app (Δ[m] : SSet.{u + 2})).inv := by
            apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s'
            change stdSimplex.objEquiv.{u + 2}.symm
              (SimplexCategory.rev.map (stdSimplex.objEquiv.{u + 2}
                (stdSimplex.objEquiv.{u + 2}.symm (SimplexCategory.rev.map (stdSimplex.objEquiv.{u + 2} s'))))) = s'
            rw [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map]
            exact Equiv.symm_apply_apply _ _
          have hOpInv : (SSet.opFunctorCompOpFunctorIso.app E_U_Cat.op).inv ≫
              SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app E_U_Cat).hom =
              𝟙 E_U_Cat.op := by
            apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro z'; rfl
          have hOpNat : (SSet.opFunctorCompOpFunctorIso.app (Δ[m] : SSet.{u + 2})).inv ≫
              (SSet.opFunctor ⋙ SSet.opFunctor).map σ_cat_op =
              σ_cat_op ≫ (SSet.opFunctorCompOpFunctorIso.app E_U_Cat.op).inv :=
            (SSet.opFunctorCompOpFunctorIso.inv.naturality σ_cat_op).symm
          have hOpCancel : (stdSimplex.opIso.{u + 2} ⦋m⦌).inv ≫ SSet.opFunctor.map σ_cat ≫
              (eCatOpIso hX U).hom = σ_op := by
            dsimp only [σ_cat]
            rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp]
            simp only [← Category.assoc]
            rw [hInvOp]
            refine (congrArg (fun k ↦ (k ≫ _) ≫ _) hOpNat).trans ?_
            rw [Category.assoc σ_cat_op]
            refine (congrArg (fun k ↦ (σ_cat_op ≫ k) ≫ (eCatOpIso hX U).hom) hOpInv).trans ?_
            rw [Category.comp_id]
            dsimp only [σ_cat_op]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          obtain ⟨σ₁_L, hσ₁_L_post⟩ := exists_iteratedUndercategory_lift_LTop vX uLTop σ₁
            (σ₂ ≫ etaleSliceLTopEmbedding hX)
            (by
              dsimp only [σ₁, σ₂]
              rw [Category.assoc]
              change σ_cat ≫ pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat ≫
                simplicialUndercategoryProjection (SSet.const uCat) = _
              rw [pullback.condition]; dsimp only [eCat]; simp only [Category.assoc]; rfl)
            (fun j ↦ by
              let c : E_U_Cat _⦋0⦌ := σ_cat.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)
              have hcFst : σ₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
                  (pullback.fst (simplicialUndercategoryProjection (SSet.const uCat)) eCat).app (op ⦋0⦌) c := rfl
              change SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
                (simplicialUndercategoryVertexEquiv (SSet.const uCat) (σ₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).val ≫
                simplicialUndercategoryProjection (SSet.const vXCat)) ∈ LTop.{u}.obj (op ⦋1⦌)
              rw [hcFst]
              refine (hEdgeMatch c).1 ?_
              have hVertX : (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm c) =
                  E_P_raw.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev).op x := by
                have hOpJ : (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
                    SSet.opFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) =
                    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev) ≫
                      (stdSimplex.opIso.{u + 2} ⦋m⦌).inv := by
                  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
                  apply stdSimplex.obj₀Equiv.injective
                  exact (Fin.rev_rev j).symm
                have h1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ σ_cat = SSet.const c := by
                  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
                have hOpC : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev) ≫ σ_op =
                    SSet.const ((eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm c)) := by
                  calc stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev) ≫ σ_op
                      = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev) ≫
                          (stdSimplex.opIso.{u + 2} ⦋m⦌).inv ≫ SSet.opFunctor.map σ_cat ≫ (eCatOpIso hX U).hom :=
                          congrArg (_ ≫ ·) hOpCancel.symm
                    _ = (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev) ≫
                          (stdSimplex.opIso.{u + 2} ⦋m⦌).inv) ≫
                          SSet.opFunctor.map σ_cat ≫ (eCatOpIso hX U).hom :=
                          (Category.assoc _ _ _).symm
                    _ = ((stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
                          SSet.opFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j))) ≫
                          SSet.opFunctor.map σ_cat ≫ (eCatOpIso hX U).hom :=
                          congrArg (· ≫ _) hOpJ.symm
                    _ = (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
                          (SSet.opFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) ≫
                          SSet.opFunctor.map σ_cat) ≫ (eCatOpIso hX U).hom :=
                          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
                    _ = (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
                          SSet.opFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) ≫ σ_cat) ≫
                          (eCatOpIso hX U).hom :=
                          congrArg (fun k ↦ _ ≫ k ≫ _) (SSet.opFunctor.map_comp _ _).symm
                    _ = (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
                          SSet.opFunctor.map (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ E_U_Cat) ≫
                          (eCatOpIso hX U).hom := congrArg (fun k ↦ _ ≫ SSet.opFunctor.map k ≫ _) h1
                    _ = ((stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
                          SSet.opFunctor.map (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ E_U_Cat)) ≫
                          (eCatOpIso hX U).hom := (Category.assoc _ _ _).symm
                    _ = SSet.const (opObjEquiv.symm c) ≫ (eCatOpIso hX U).hom :=
                          congrArg (· ≫ (eCatOpIso hX U).hom) (by
                            apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s'; rfl)
                    _ = SSet.const ((eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm c)) :=
                          SSet.const_comp _ _
                have hY : E_P_raw.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev).op (SSet.yonedaEquiv σ_op) =
                    (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm c) :=
                  (SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev) σ_op).trans
                    ((congrArg SSet.yonedaEquiv hOpC).trans (SSet.yonedaEquiv_const _))
                exact hY.symm.trans (congrArg (E_P_raw.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.rev).op)
                  (Equiv.apply_symm_apply SSet.yonedaEquiv x))
              rw [hVertX]
              exact mem_componentSubcomplex_iff.1 hx j.rev)
          have hσ_L_cond : σ₁_L ≫ simplicialUndercategoryProjection (SSet.const uLTop) =
              σ₂ ≫ etaleSliceLTopEmbedding hX := by
            apply (cancel_mono postLTop).1
            rw [Category.assoc, ← hPostU_proj, ← Category.assoc, hσ₁_L_post, Category.assoc]
            dsimp only [σ₁, σ₂, eCat]
            simp only [Category.assoc]
            rw [pullback.condition, Category.assoc]
          let σ_L : (Δ[m] : SSet.{u + 2}) ⟶ E_U_LTop := pullback.lift σ₁_L σ₂ hσ_L_cond
          have hσ_L_ι : σ_L ≫ ι_LTop = σ_cat := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, hσ₁_L_post]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
          let y_op : (Δ[m] : SSet.{u + 2}) ⟶ E_U_LTop.op :=
            (stdSimplex.opIso.{u + 2} ⦋m⦌).inv ≫ SSet.opFunctor.map σ_L
          refine ⟨SSet.yonedaEquiv y_op, ?_⟩
          rw [← SSet.yonedaEquiv_comp]
          have hEq : y_op ≫ j = σ_op := by
            dsimp only [y_op, j]
            rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map σ_L), ← SSet.opFunctor.map_comp,
              hσ_L_ι]
            exact hOpCancel
          rw [hEq, Equiv.apply_symm_apply]
  let eHom : E_U_LTop.op ⟶ (componentSubcomplex E_P_raw P_EP : SSet.{u + 2}) :=
    Subcomplex.lift j (le_of_eq hRange)
  have heHom_ι : eHom ≫ (componentSubcomplex E_P_raw P_EP).ι = j := Subcomplex.lift_ι j (le_of_eq hRange)
  have : Mono eHom := mono_of_mono_fac heHom_ι
  have : IsIso eHom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    refine ⟨(mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app eHom).1 inferInstance d), fun ⟨y, hy⟩ ↦ ?_⟩
    rw [← hRange] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, Subtype.ext ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app heHom_ι d) z).trans hz
  let e : E_U_LTop.op ≅ (componentSubcomplex E_P_raw P_EP : SSet.{u + 2}) := asIso eHom
  have he_ι : e.hom ≫ (componentSubcomplex E_P_raw P_EP).ι = j := heHom_ι
  let e₀Cat : E_U_Cat _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uCat))
      (SSet.const (sliceBaseOpVertex U))
      (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
  have hι_e0 : ι_LTop.app (op ⦋0⦌) e₀LTop = e₀Cat := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]; dsimp only [e₀LTop, e₀Cat]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        pullback.lift_fst, SSet.const_comp]
      exact congrArg SSet.const (simplicialUndercategoryPostcomp_idVertex postLTop uLTop uCat huCat)
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have he_e0 : (componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (opObjEquiv.symm e₀LTop)) =
      (eCatOpIso hX U).hom.app (op ⦋0⦌) (opObjEquiv.symm e₀Cat) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app he_ι (op ⦋0⦌)) (opObjEquiv.symm e₀LTop)
    exact h1.trans (congrArg ((eCatOpIso hX U).hom.app (op ⦋0⦌)) (congrArg opObjEquiv.symm hι_e0))
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← Category.assoc, he_ι]
    dsimp only [j]
    rw [Category.assoc, eCatOpIso_hom_snd hX U, ← Category.assoc, ← SSet.opFunctor.map_comp,
      pullback.lift_snd]
  · exact (congrArg ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌)) he_e0).trans
      (eCatOpIso_hom_idVertex hX U).1
  · exact (congrArg (fun z ↦ overcategoryVertexEdgeMap (resC_P.app (op ⦋0⦌)
      ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) z))) he_e0).trans
      (eCatOpIso_hom_idVertex hX U).2

end PartACompletion

end

end HigherToposTheory.EtaleSliceFullFaithfulness
