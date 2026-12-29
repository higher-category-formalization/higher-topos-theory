module

import all HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.SphereCotensorGroupObjects
import HigherToposTheory.Foundations.NaturalMonoidStructures
import all HigherToposTheory.Chapter6.ConstantConeMappingSets
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import all HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import HigherToposTheory.Chapter7.SphereComultiplication
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SlicePullbackFunctors
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural

/-!
# Comparing the sphere fibre at a member of the Eilenberg–Mac Lane family

Evaluate the limit cone at the given vertex and compare its sphere
evaluations with those of the specified local cone. The comparison
of pullbacks respects the projection at every object of the slice.
Choose the natural comparison on the whole family before evaluating
at the coefficient used in HTT 7.2.2.26.
-/

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} (F : C ⟶ D)
variable [C.Quasicategory] [D.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
  {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
section GroupObject

variable [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}

theorem coneIsoOnTests (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) {q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim' : IsLimitDiagram q') :
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hlim'
    ∃ e : HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) ≅
      HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))),
      IsMonHom e.hom ∧
      (∀ {d} (a), sphereEvaluationHom d hq hlim a ≫ e.hom = sphereEvaluationHom d hq' hlim' a) ∧
      ∀ i : HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) ⟶
        HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))),
        (∀ {d} (a), sphereEvaluationHom d hq hlim a ≫ i = sphereEvaluationHom d hq' hlim' a) →
          i = e.hom := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hlim'
  have key {q q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
      (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hlim' : IsLimitDiagram q') :
      ∃ e : HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) ⟶
        HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))),
        ∀ {d} (a), sphereEvaluationHom d hq hlim a ≫ e = sphereEvaluationHom d hq' hlim' a := by
    obtain ⟨i, hi⟩ := (bijective_sphereEvaluationHom hq hlim).2 (𝟙 _)
    refine ⟨sphereEvaluationHom _ hq' hlim' i, fun {d} a ↦ ?_⟩
    obtain ⟨f, hf⟩ := SliceClassification.exists_homMk_eq (sphereEvaluationHom d hq hlim a)
    obtain ⟨φ, hφ, h⟩ := exists_homMk_comp_sphereEvaluationHom f
    have h₁ := h hq hlim i
    rw [hi, Category.comp_id, hf] at h₁
    rw [← hf, h, ← (bijective_sphereEvaluationHom hq hlim).1 h₁]
  obtain ⟨e, he⟩ := key hq hlim hq' hlim'
  obtain ⟨e', he'⟩ := key hq' hlim' hq hlim
  have h₁ : e ≫ e' = 𝟙 _ := by
    obtain ⟨i, hi⟩ := (bijective_sphereEvaluationHom hq hlim).2 (𝟙 _)
    rw [← Category.id_comp e, ← hi, he, he', hi]
  have h₂ : e' ≫ e = 𝟙 _ := by
    obtain ⟨i, hi⟩ := (bijective_sphereEvaluationHom hq' hlim').2 (𝟙 _)
    rw [← Category.id_comp e', ← hi, he', he, hi]
  refine ⟨⟨e, e', h₁, h₂⟩, ?_, he, ?_⟩
  case refine_2 =>
    intro i hi
    obtain ⟨a, ha⟩ := (bijective_sphereEvaluationHom hq hlim).2 (𝟙 _)
    exact (Category.id_comp i).symm.trans ((congrArg (· ≫ i) ha.symm).trans
      ((hi a).trans ((he a).symm.trans ((congrArg (· ≫ e) ha).trans (Category.id_comp e)))))
  refine isMonHom_of_comp_mul _ fun {W} a b ↦ ?_
  induction W using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 b
  rw [← sphereEvaluationHom_mul, he, he, he]
  exact sphereEvaluationHom_mul hq' hlim' _ _

end GroupObject

end

end HigherToposTheory
end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section
section Comparison

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}
theorem fibreOnTests
    [CartesianMonoidalCategory C.HomotopyCategory] {s g : ((ihom Z).obj C) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory] {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) (z : Z _⦋0⦌)
    (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C)) [(P.fibreFunctorAt z).Monoidal]
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g) : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P' : SlicePullback (SSet.const s') (SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g)) (SSet.yonedaEquiv.symm e'.edge))
    [P'.fibreFunctor.Monoidal]
    (θ : P.fibreFunctorAt z ≅ mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor)
    (hqF : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z C =
      SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g))
    {q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const ((evalAtVertex z C).app (op ⦋0⦌) g)) (hqlim' : IsLimitDiagram q') :
    letI := functorSimplicialSet_quasicategory Z C
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hqlim'
    letI := (P.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    letI := P'.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))))
    let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
    let ε := eqToIso (congrArg HomotopyCategory.mk
      (pointSliceMap_cotensorEvaluation (evalAtVertex z C) hq hqF (boundaryLastVertex (n + 1))))
    letI := sphereEvaluationGrpObj hqF hlim'
    ∃ i₂ : HomotopyCategory.mk (cotensorEvaluation (q ≫ evalAtVertex z C) hqF (boundaryLastVertex (n+1))) ≅
        HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n+1))),
      (∀ {d} (a), sphereEvaluationHom d hqF hlim' a ≫ i₂.hom = sphereEvaluationHom d hq' hqlim' a) ∧
      IsMonHom (((θ.app W ≪≫ P'.fibreFunctor.mapIso ε) ≪≫ P'.fibreFunctor.mapIso i₂).hom) := by
  let F := evalAtVertex z C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hqlim'
  let _ := sphereEvaluationGrpObj hqF hlim'
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
  let W₁ := HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hqF (boundaryLastVertex (n + 1)))
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := P'.fibreFunctor.monObjObj W₁
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))))
  let Φ := mapHomotopyCategory (pointSliceMap F g)
  let ε : Φ.obj W ≅ W₁ := eqToIso (congrArg HomotopyCategory.mk
    (pointSliceMap_cotensorEvaluation F hq hqF (boundaryLastVertex (n + 1))))
  let i₁ : (P.fibreFunctorAt z).obj W ≅ P'.fibreFunctor.obj W₁ :=
    θ.app W ≪≫ P'.fibreFunctor.mapIso ε
  have h₁ : IsMonHom i₁.hom := isMonHom_fibreAt_natIso P hq hlim z hqF hlim' P' θ
  obtain ⟨i₂, h₂, law, _⟩ := coneIsoOnTests hqF hlim' hq' hqlim'
  refine ⟨i₂, law, ?_⟩
  exact inferInstanceAs (IsMonHom (i₁.hom ≫ P'.fibreFunctor.map i₂.hom))
end Comparison
end
end HigherToposTheory
end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section
section Comparison

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

set_option maxHeartbeats 520000 in
def testFibreIso (hC : AdmitsFiniteColimits C.op)
    [CartesianMonoidalCategory C.HomotopyCategory] {s g : ((ihom Z).obj C) _⦋0⦌}
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory] {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge))
    {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g) (hlim : IsLimitDiagram q) (z : Z _⦋0⦌)
    (hlim' : IsLimitDiagram (q ≫ evalAtVertex z C)) [(P.fibreFunctorAt z).Monoidal]
    {x s' : C _⦋0⦌} (hx : (evalAtVertex z C).app (op ⦋0⦌) g = x) {e' : Edge s' x}
    (he : (e.map (evalAtVertex z C)).edge = e'.edge)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P' : SlicePullback (SSet.const s') (SSet.const x) (SSet.yonedaEquiv.symm e'.edge))
    [P'.fibreFunctor.Monoidal]
    {q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const x) (hqlim' : IsLimitDiagram q') :
    letI := functorSimplicialSet_quasicategory Z C
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hqlim'
    letI := (P.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))))
    letI := P'.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))))
    { i : (P.fibreFunctorAt z).obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≅
      P'.fibreFunctor.obj
        (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1)))) //
      IsMonHom i.hom } := by
  subst hx
  let F := evalAtVertex z C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have hqF : simplicialJoinInr _ _ ≫ q ≫ F = SSet.const (F.app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := sphereEvaluationGrpObj hq' hqlim'
  let _ := sphereEvaluationGrpObj hqF hlim'
  let W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))
  let W₁ := HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hqF (boundaryLastVertex (n + 1)))
  let _ := (P.fibreFunctorAt z).monObjObj W
  let _ := P'.fibreFunctor.monObjObj W₁
  let _ := P'.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (n + 1))))
  let θ := (BandedGerbeEMAdapter.exists_fibreFunctorAt_iso_edge hC P z he P').choose
  let ε := eqToIso (congrArg HomotopyCategory.mk
    (pointSliceMap_cotensorEvaluation F hq hqF (boundaryLastVertex (n + 1))))
  have E := fibreOnTests P hq hlim z hlim' P' θ hqF hq' hqlim'
  exact ⟨(θ.app W ≪≫ P'.fibreFunctor.mapIso ε) ≪≫ P'.fibreFunctor.mapIso E.choose,
    E.choose_spec.2⟩
end Comparison
end
end HigherToposTheory
end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section
section EilenbergMacLane

variable {C : SSet.{u}} [C.Quasicategory] [CartesianMonoidalCategory (discreteObjectsCategory C)]
  [BraidedCategory (discreteObjectsCategory C)] [CartesianMonoidalCategory C.HomotopyCategory]
  (hC : ConnectivityAmbient C)
  (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) (n : ℕ)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
def familyIso
    [(discreteObjectsInclusion C).Monoidal] :
    ∀ (z : (eilenbergMacLaneObjects C (n + 2) : SSet.{u}) _⦋0⦌) {s x : C _⦋0⦌} {e : Edge s x}
    (_he : (arrowVertexEdge z.1).edge = e.edge)
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge))
    [P.fibreFunctor.Monoidal]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q),
    letI := sphereEvaluationGrpObj hq hlim
    letI := (discreteObjectsInclusion C).monObjObj
      ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
    letI := P.fibreFunctor.monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))
    { i : (discreteObjectsInclusion C).obj
        ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X ≅
      P.fibreFunctor.obj
        (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))) //
      IsMonHom i.hom } := by
  let Z : SSet.{u} := eilenbergMacLaneObjects C (n + 2)
  let G : Z ⟶ (pointedObjects C : SSet.{u}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (n + 2))
  let g : ((ihom Z).obj C) _⦋0⦌ := functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)
  have hC' := hC.admitsFiniteColimits_op
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs := isFinal_basePointEdge_source G
  let P₀ := (nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      (isCartesianFibration_of_admits hC') Z) (basePointEdge G)).some
  have Q := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ (ihom Z).obj C) fun z ↦
      exists_isLimitDiagram_of_admitsFiniteColimits_op hC' (∂Δ[n + 1 + 1 + 1] : SSet.{u})
        (SSet.const g ≫ evalAtVertex z _)
  let q₀ := Q.choose
  have hq₀ := Q.choose_spec.1
  have hlim₀ := Q.choose_spec.2.1
  have hq₀' := Q.choose_spec.2.2
  have hprod := hasFiniteProductDiagrams_overcategory
    (FunctorFilteredColimits.admitsFiniteLimits_functor Z C hC') g
  have := hprod.hasFiniteProducts
  let _ : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)).HomotopyCategory :=
    .ofHasFiniteProducts
  have (z : Z _⦋0⦌) := preservesFiniteProducts_fibreAt hC' hs P₀ z
  let _ (z : Z _⦋0⦌) : (P₀.fibreFunctorAt z).Monoidal := .ofChosenFiniteProducts _
  let _ := sphereEvaluationGrpObj hq₀ hlim₀
  let W := HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (n + 1 + 1)))
  let m := (functionSpaceVertexEquiv Z C).symm
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌)
      (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (n + 1 + 1)))))
  have hm := (functionSpaceVertexEquiv Z C).apply_symm_apply
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌)
      (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (n + 1 + 1)))))
  have H := exists_natIso_eilenbergMacLaneCommGrpFunctor hC hEffective n P₀
    hq₀ hlim₀ m hm
  let A := H.choose
  have hA := H.choose_spec
  intro z s x e he cart P mon q hq hlim
  have hz : HomotopyCategory.mk (m.app (op ⦋0⦌) z) = (P₀.fibreFunctorAt z).obj W :=
    congrArg HomotopyCategory.mk
      (((evalAtVertex_app_functionSpaceVertexEquiv m z).symm).trans (congrArg _ hm))
  let _ (z : Z _⦋0⦌) : MonObj ((P₀.fibreFunctorAt z).obj W) := (P₀.fibreFunctorAt z).monObjObj W
  have hα := hA z hz
  have hx : (G ≫ pointedObjectsTarget C).app (op ⦋0⦌) z = x := by
    rw [← e.tgt_eq, ← he, (arrowVertexEdge z.1).tgt_eq]
    rfl
  let i := testFibreIso hC' P₀ hq₀ hlim₀ z (hq₀' z)
    ((evalAtVertex_app_functionSpaceVertexEquiv (G ≫ pointedObjectsTarget C) z).trans hx)
    ((map_basePointEdge_edge G z).trans he) P hq hlim
  let _ := sphereEvaluationGrpObj hq hlim
  let _ := (discreteObjectsInclusion C).monObjObj
    ((eilenbergMacLaneCommGrpFunctor hC hEffective n).obj (HomotopyCategory.mk z)).X
  let _ := P.fibreFunctor.monObjObj
    (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))))
  exact ⟨(A.app (HomotopyCategory.mk z) ≪≫ eqToIso hz) ≪≫ i.val, isMonHom_comp hα i.property⟩

end EilenbergMacLane
end
end HigherToposTheory
end
