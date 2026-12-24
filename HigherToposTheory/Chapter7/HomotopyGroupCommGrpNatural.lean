module

public import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
public import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SlicePullbackFunctors
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-! doc -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

section Fibre

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- compat -/
private theorem isMonHom_fibreAt_natIso
    [CartesianMonoidalCategory C.HomotopyCategory] {s g : ((ihom Z).obj C) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory] {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) (z : Z _⦋0⦌)
    [(P.fibreFunctorAt z).Monoidal]
    (hqF : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C =
      SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g))
    (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g) : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
    [P'.fibreFunctor.Monoidal]
    (θ : P.fibreFunctorAt z ≅
      mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor) :
    letI := functorSimplicialSet_quasicategory Z C
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hqF hlim'
    letI := (P.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    letI := P'.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation _ hqF (boundaryLastVertex (n + 1))))
    IsMonHom (θ.hom.app
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≫
      P'.fibreFunctor.map (eqToHom (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation _ hq hqF (boundaryLastVertex (n + 1)))))) := by
  let F := evalAtVertex z C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hqF hlim'
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
  let W₁ := HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hqF (boundaryLastVertex (n + 1)))
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := P'.fibreFunctor.monObjObj W₁
  let Φ := mapHomotopyCategory (pointSliceMap F g)
  let ε : Φ.obj W ≅ W₁ := eqToIso (congrArg HomotopyCategory.mk
    (pointSliceMap_cotensorEvaluation F hq hqF (boundaryLastVertex (n + 1))))
  let i₁ : (P.fibreFunctorAt z).obj W ≅ P'.fibreFunctor.obj W₁ :=
    θ.app W ≪≫ P'.fibreFunctor.mapIso ε
  refine isMonHom_of_map_fst_mul_snd (P.fibreFunctorAt z) i₁ ?_
  have key (f : W ⊗ W ⟶ W) : (P.fibreFunctorAt z).map f ≫ i₁.hom =
      θ.hom.app (W ⊗ W) ≫ P'.fibreFunctor.map (Φ.map f ≫ ε.hom) := by
    change _ ≫ θ.hom.app W ≫ _ = _
    rw [← Category.assoc, θ.hom.naturality, Category.assoc, Functor.map_comp]
    rfl
  rw [key, key, key, ← MonObj.comp_mul, ← Functor.map_mul]
  exact congrArg (fun f ↦ θ.hom.app (W ⊗ W) ≫ P'.fibreFunctor.map f)
    (map_mul_cotensorEvaluation F hq hlim hqF hlim' (fst W W) (snd W W))

end Fibre

section Transformation

private theorem conj_eqToHom {D : Type*} [Category* D] {x y a b x' y' a' b' : D} (hx : x = a)
    (hy : y = b) (hx' : x' = a') (hy' : y' = b') {f : x ⟶ y} {f' : x' ⟶ y'} {e : a ⟶ a'}
    {e' : b ⟶ b'} (h : e ≫ eqToHom hx'.symm ≫ f' ≫ eqToHom hy' =
      (eqToHom hx.symm ≫ f ≫ eqToHom hy) ≫ e') :
    f ≫ eqToHom hy ≫ e' ≫ eqToHom hy'.symm =
      (eqToHom hx ≫ e ≫ eqToHom hx'.symm) ≫ f' := by
  subst hx hy hx' hy'
  simpa using h.symm

private theorem comp_eqToHom_comp_eqToHom {D : Type*} [Category* D] {x a a' x' : D} (h : x = a)
    (h' : x' = a') (e : a ⟶ a') :
    (eqToHom h ≫ e ≫ eqToHom h'.symm) ≫ eqToHom h' = eqToHom h ≫ e := by
  simp

private theorem comp_comp_eq {D : Type*} [Category* D] {x y y' v v' w : D} {b : y ⟶ y'}
    {e : y' ⟶ v'} {e₀ : y ⟶ v} {p : v ⟶ v'} (h : b ≫ e = e₀ ≫ p) (a : x ⟶ y) (c : v' ⟶ w) :
    (a ≫ b) ≫ e ≫ c = (a ≫ e₀) ≫ p ≫ c := by
  rw [Category.assoc, reassoc_of% h, Category.assoc]

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- An object which is isomorphic to a discrete object is discrete. -/
private theorem isTruncatedObject_of_iso_discrete' (D : discreteObjectsCategory C) {a : C _⦋0⦌}
    (i : (discreteObjectsInclusion C).obj D ≅ HomotopyCategory.mk a) : IsTruncatedObject 0 a := by
  induction D using HomotopyCategory.rec with | mk d => ?_
  exact (isTruncatedObject_iff_of_iso i 0).1 ((mem_fullSubcategory_obj_zero _ _).1 d.property)

/-- **Pointwise isomorphisms.** Let `m` and `m'` be functors `Z ⟶ C`, and `ε : m ⟶ m'` a morphism
of `Fun(Z, C)` whose values are equivalences. The values are the components of a natural isomorphism
of functors on homotopy categories. -/
private theorem exists_natIso_of_edge [Z.Quasicategory] {v v' : ((ihom Z).obj C) _⦋0⦌} (ε : Edge v v')
    (hε : ∀ z : Z _⦋0⦌, IsIso (homMk (ε.map (evalAtVertex z C)))) (m m' : Z ⟶ C)
    (hm : functionSpaceVertexEquiv Z C m = v) (hm' : functionSpaceVertexEquiv Z C m' = v') :
    ∃ B : mapHomotopyCategory m ≅ mapHomotopyCategory m', ∀ (z : Z _⦋0⦌)
      (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) = HomotopyCategory.mk _)
      (h' : (mapHomotopyCategory m').obj (HomotopyCategory.mk z) = HomotopyCategory.mk _),
      B.hom.app (HomotopyCategory.mk z) ≫ eqToHom h' =
        eqToHom h ≫ homMk (ε.map (evalAtVertex z C)) := by
  have hz (z : Z _⦋0⦌) : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) =
      HomotopyCategory.mk ((evalAtVertex z C).app (op ⦋0⦌) v) :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m z).symm).trans (congrArg _ hm))
  have hz' (z : Z _⦋0⦌) : (mapHomotopyCategory m').obj (HomotopyCategory.mk z) =
      HomotopyCategory.mk ((evalAtVertex z C).app (op ⦋0⦌) v') :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m' z).symm).trans (congrArg _ hm'))
  let β (z : Z.HomotopyCategory) : (mapHomotopyCategory m).obj z ≅ (mapHomotopyCategory m').obj z :=
    eqToIso (hz (HomotopyCategory.objEquiv z)) ≪≫
      @asIso _ _ _ _ _ (hε (HomotopyCategory.objEquiv z)) ≪≫
        eqToIso (hz' (HomotopyCategory.objEquiv z)).symm
  refine ⟨NatIso.ofComponents β ?_, fun z h h' ↦ ?_⟩
  · intro z w f
    induction z using HomotopyCategory.rec with | mk z => ?_
    induction w using HomotopyCategory.rec with | mk w => ?_
    obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq f
    obtain ⟨σ, hσ⟩ := exists_natTrans_evalAtVertex (C := C) f
    have h₁ := hσ m v hm
    have h₂ := hσ m' v' hm'
    have h₃ : homMk (ε.map (evalAtVertex z C)) ≫ σ.app (HomotopyCategory.mk v') =
        σ.app (HomotopyCategory.mk v) ≫ homMk (ε.map (evalAtVertex w C)) :=
      σ.naturality (homMk ε)
    rw [h₁, h₂] at h₃
    change homMk (f.map m) ≫ eqToHom (hz w) ≫ homMk (ε.map (evalAtVertex w C)) ≫
      eqToHom (hz' w).symm = (eqToHom (hz z) ≫ homMk (ε.map (evalAtVertex z C)) ≫
        eqToHom (hz' z).symm) ≫ homMk (f.map m')
    exact conj_eqToHom (hz z) (hz w) (hz' z) (hz' w) h₃
  · change (eqToHom (hz z) ≫ homMk (ε.map (evalAtVertex z C)) ≫ eqToHom (hz' z).symm) ≫
      eqToHom h' = _
    exact comp_eqToHom_comp_eqToHom h h' _

end Transformation

private theorem eqToHom_comp_homMk_ofEq {D : SSet.{u}} [D.Quasicategory] {a a' b : D _⦋0⦌}
    (f : Edge a b) (h : a = a') (h' : HomotopyCategory.mk a = HomotopyCategory.mk a') :
    eqToHom h' ≫ homMk (f.ofEq h rfl) = homMk f := by
  subst h
  exact Category.id_comp _

section EilenbergMacLane

variable {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [BraidedCategory (discreteObjectsCategory C)] [CartesianMonoidalCategory C.HomotopyCategory]
  (hC : ConnectivityAmbient C)
  (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ)

/-- The functor `(1 ⟶ x) ↦ x` on the Eilenberg-MacLane objects of degree `n`, as an object of
`Fun(EM_n(C), C)`. -/
abbrev eilenbergMacLaneTargetVertex (C : SSet.{u}) (n : ℕ) :
    ((ihom (eilenbergMacLaneObjects C n : SSet.{u})).obj C) _⦋0⦌ :=
  functionSpaceVertexEquiv _ C (Subcomplex.homOfLE
    (eilenbergMacLaneObjects_le_pointedObjects (C := C) n) ≫ pointedObjectsTarget C)

theorem exists_natIso_eilenbergMacLane_homotopyGroup [(discreteObjectsInclusion C).Monoidal]
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex C (n + 2)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := C) (n + 2)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶
      (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex C (n + 2)))
    (hlim : IsLimitDiagram q)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex C (n + 2)) :
      (Δ[0] : SSet.{u}) ⟶ (ihom (eilenbergMacLaneObjects C (n + 2) : SSet.{u})).obj C)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t)
    (hτ : ∀ z, IsNConnective 1
      ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C)))
    (ht : ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct _ t).map (evalAtVertex z C)))
    (m : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) ⟶ C)
    (hm : functionSpaceVertexEquiv _ C m =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
    ∃ A : eilenbergMacLaneCommGrpFunctor hC hEffective n ⋙ CommGrp.forget _ ⋙
        discreteObjectsInclusion C ≅ mapHomotopyCategory m,
      ∀ (z : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌)
        [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
          ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C (n + 2))) :
            (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
        {s' : C _⦋0⦌}
        {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex C (n + 2)))}
        (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
        [P'.fibreFunctor.Monoidal]
        (θ : P.fibreFunctorAt z ≅
          mapHomotopyCategory (pointSliceMap (evalAtVertex z C) _) ⋙ P'.fibreFunctor)
        (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C = SSet.const _)
        (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C))
        [GrpObj (HomotopyCategory.mk ((pointSliceMap (evalAtVertex z C) _).app (op ⦋0⦌) t))]
        (_ : letI := sphereEvaluationGrpObj hq' hlim'
          IsMonHom (homMk ((τ.map (pointSliceMap (evalAtVertex z C) _)).ofEq
            (pointSliceMap_cotensorEvaluation _ hq hq' _) rfl)))
        (h : (mapHomotopyCategory m).obj (HomotopyCategory.mk z) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)),
        letI := (discreteObjectsInclusion C).monObjObj
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
        letI := P'.fibreFunctor.monObjObj
          (HomotopyCategory.mk ((pointSliceMap (evalAtVertex z C) _).app (op ⦋0⦌) t))
        IsMonHom (M := (discreteObjectsInclusion C).obj
          ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X)
          (N := P'.fibreFunctor.obj
            (HomotopyCategory.mk ((pointSliceMap (evalAtVertex z C) _).app (op ⦋0⦌) t)))
          (A.hom.app (HomotopyCategory.mk z) ≫ eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)) := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C (n + 2)
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2))
  let g : ((ihom Z).obj C) _⦋0⦌ := eilenbergMacLaneTargetVertex C (n + 2)
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs := isFinal_basePointEdge_source G
  have hprod := hasFiniteProductDiagrams_overcategory
    (FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC') g
  have := hprod.hasFiniteProducts
  let _ : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory :=
    .ofHasFiniteProducts
  have (z : Z _⦋0⦌) := preservesFiniteProducts_fibreAt hC' hs P z
  let _ (z : Z _⦋0⦌) : (P.fibreFunctorAt z).Monoidal := .ofChosenFiniteProducts _
  let _ := sphereEvaluationGrpObj hq hlim
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))
  obtain ⟨m₀, hm₀⟩ := (functionSpaceVertexEquiv Z C).surjective
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌)
      (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))))
  obtain ⟨A₀, hA₀⟩ := exists_natIso_eilenbergMacLaneCommGrpFunctor hC hEffective n P
    hq hlim m₀ hm₀
  have hz₀ (z : Z _⦋0⦌) : (mapHomotopyCategory m₀).obj (HomotopyCategory.mk z) =
      (P.fibreFunctorAt z).obj W :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m₀ z).symm).trans (congrArg _ hm₀))
  -- The pullback of the truncation is an equivalence at every vertex.
  have hiso (z : Z _⦋0⦌) : IsIso (homMk ((P.arrow τ).map (evalAtVertex z C))) := by
    have hsq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C} (hs : IsPullbackSquare s) :=
      SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC') hs z
    have hs' : IsFinal C ((evalAtVertex z C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
    have hl := (hsq (P.isPullbackSquare_objectSquare t)).isPullbackObject
      ((P.isSquareWithSides_objectSquare t).map' (evalAtVertex z C))
    refine isIso_homMk_of_isLocalizationMorphism_zero
      (hC.isLocalizationMorphism_of_isPullbackObject hs' hl (ht z) (hτ z)
        (hsq ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)))
        ((P.isSquareWithSides_morphismSquare τ).swapSelfProduct.map' (evalAtVertex z C))
        (Iso.refl _) (Category.id_comp _).symm) ?_
    exact isTruncatedObject_of_iso_discrete' _ (A₀.app (HomotopyCategory.mk z) ≪≫ eqToIso (hz₀ z))
  obtain ⟨B, hB⟩ := exists_natIso_of_edge (P.arrow τ) hiso m₀ m hm₀ hm
  refine ⟨A₀ ≪≫ B, fun z _ s' e' P' _ θ hq' hlim' _ hG h ↦ ?_⟩
  let _ := sphereEvaluationGrpObj hq' hlim'
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := (discreteObjectsInclusion C).monObjObj
    ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk ((pointSliceMap (evalAtVertex z C) g).app (op ⦋0⦌) t))
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation _ hq' (boundaryLastVertex (n + 1 + 1))))
  have h₁ := hA₀ z (hz₀ z)
  have h₂ := isMonHom_fibreAt_natIso P hq hlim z hq' hlim' P' θ
  have h₃ := hG
  have h₄ : IsMonHom (P'.fibreFunctor.map (homMk ((τ.map (pointSliceMap (evalAtVertex z C) _)).ofEq
      (pointSliceMap_cotensorEvaluation _ hq hq' (boundaryLastVertex (n + 1 + 1))) rfl))) :=
    inferInstance
  have key := isMonHom_comp h₁ (isMonHom_comp h₂ h₄)
  have h₅ : P'.fibreFunctor.map (eqToHom (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation (evalAtVertex z C) hq hq'
          (boundaryLastVertex (n + 1 + 1))))) ≫
      P'.fibreFunctor.map (homMk ((τ.map (pointSliceMap (evalAtVertex z C) _)).ofEq
        (pointSliceMap_cotensorEvaluation _ hq hq' (boundaryLastVertex (n + 1 + 1))) rfl)) =
      P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) := by
    rw [← Functor.map_comp, eqToHom_comp_homMk_ofEq]
  have h₆ : (P.fibreFunctorAt z).map (homMk τ) ≫ θ.hom.app (HomotopyCategory.mk t) =
      θ.hom.app W ≫ P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) :=
    θ.hom.naturality (homMk τ)
  have h₇ : B.hom.app (HomotopyCategory.mk z) ≫ eqToHom h =
      eqToHom (hz₀ z) ≫ (P.fibreFunctorAt z).map (homMk τ) := hB z (hz₀ z) h
  have h₈ : (A₀ ≪≫ B).hom.app (HomotopyCategory.mk z) ≫ eqToHom h ≫
      θ.hom.app (HomotopyCategory.mk t) = (A₀.hom.app (HomotopyCategory.mk z) ≫ eqToHom (hz₀ z)) ≫
        θ.hom.app W ≫
          P'.fibreFunctor.map (homMk (τ.map (pointSliceMap (evalAtVertex z C) g))) := by
    rw [← h₆]
    exact comp_comp_eq h₇ _ _
  have h₉ := h₈.trans (congrArg (fun f ↦ (A₀.hom.app (HomotopyCategory.mk z) ≫ eqToHom (hz₀ z)) ≫ f)
    ((congrArg (θ.hom.app W ≫ ·) h₅.symm).trans (Category.assoc _ _ _).symm))
  exact h₉ ▸ key

end EilenbergMacLane

end

end HigherToposTheory
