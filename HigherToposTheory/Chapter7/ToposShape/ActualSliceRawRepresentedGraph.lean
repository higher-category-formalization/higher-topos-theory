module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphDiagonalTransport
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceLiteralCoefficientComparison
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import HigherToposTheory.Chapter3.CatInfinityObjectwiseOpposite

/-!
# The actual marked graph and raw represented classifier evaluation

The literal classifier map at the identity evaluates to a categorical
equivalence. An inverse at that point identifies evaluation of a fixed
coefficient arrow with the actual graph. The right-anodyne point lifts
that comparison over the whole strict slice.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-- Transpose the actual marked graph as a section of the right fibration of
marked coefficients, with its original base projection. -/
def actualSliceMarkedGraphTranspose {B : SSet.{v}} (C : SSet.{v}) (P : Over B)
    (Z : MarkedSSetOver B)
    (g : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj P) (MarkedSSet.flat.obj C) ⟶ Z) :
    P ⟶ Over.mk (MarkedSSet.coefficientProjection C Z) :=
  MarkedSSet.coefficientOverHomEquiv C P Z g

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homotopy on the final-point evaluations of two maps of right fibrations
extends to a single homotopy over the whole original base. -/
private theorem homotopicOver_of_finalPointSectionHomotopy {S : SSet.{u}} {P Q : Over S}
    (hQ : rightFibrations Q.hom) (i : (Δ[0] : SSet.{u}) ⟶ P.left)
    (hi : rightAnodyneExtensions i) (f g : P ⟶ Q) :
    let r := pointSectionEvaluation Q.hom P.hom i
    Nonempty (SSet.Homotopy (sliceSectionPoint f ≫ r) (sliceSectionPoint g ≫ r)) →
      SimplicialHomotopicOver f g := by
  intro r ⟨H⟩
  let A := (Δ[0] : SSet.{u})
  let I := (Δ[1] : SSet.{u})
  let X := sectionSpace Q.hom P.hom
  let l : A ⨿ A ⟶ A ⊗ I := coprod.desc (SSet.ι₀ : A ⟶ A ⊗ I) SSet.ι₁
  have hm : Mono l := mono_coprod_desc_const_endpoints A I (by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h))
  have hr := rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne Q.hom hQ P.hom i hi
  let a : A ⨿ A ⟶ X := coprod.desc (sliceSectionPoint f) (sliceSectionPoint g)
  let sq : CommSq a l r H.h := ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, H.h₀]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, H.h₁]⟩
  have : HasLiftingProperty l r := hr _ hm
  apply (homotopicOver_iff_sectionPoints f g).2
  refine ⟨simplicialHomotopyOfCylinder sq.lift ?_ ?_⟩
  · have h := congrArg (coprod.inl ≫ ·) sq.fac_left
    simpa only [a, l, ← Category.assoc, coprod.inl_desc] using h
  · have h := congrArg (coprod.inr ≫ ·) sq.fac_left
    simpa only [a, l, ← Category.assoc, coprod.inr_desc] using h


private theorem functionSpaceVertexEquiv_fst_local {X Y : SSet.{v}} (f : X ⟶ Y) :
    functionSpaceVertexEquiv X Y f = SSet.yonedaEquiv (curry (fst X (Δ[0] : SSet.{v}) ≫ f)) := by
  unfold functionSpaceVertexEquiv
  simp only [Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left]
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem pointHomotopy_of_areHomotopic_functors {C F : SSet.{v}} [F.Quasicategory]
    (f g : C ⟶ F) (h : AreHomotopic f g)
    (f₀ g₀ : (Δ[0] : SSet.{v}) ⟶ (equivalenceCore ((ihom C).obj F) : SSet.{v}))
    (hf : SSet.yonedaEquiv (f₀ ≫ (equivalenceCore ((ihom C).obj F)).ι) =
      functionSpaceVertexEquiv C F f)
    (hg : SSet.yonedaEquiv (g₀ ≫ (equivalenceCore ((ihom C).obj F)).ι) =
      functionSpaceVertexEquiv C F g) :
    Nonempty (SSet.Homotopy f₀ g₀) := by
  let W := SSet.coherentIso.{v}
  let T := ((ihom C).obj F)
  let K := equivalenceCore T
  let : W.KanComplex := coherentIso_kanComplex
  let : T.Quasicategory := quasicategory_ihom _ _
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let J : W ⟶ T := curry H
  let J' : W ⟶ (K : SSet.{v}) := Subcomplex.lift J (range_le_equivalenceCore_of_kanComplex J)
  have hJ (j : W _⦋0⦌) (k : C ⟶ F)
      (hj : lift (𝟙 C) (SSet.const j) ≫ H = k)
      (p : (Δ[0] : SSet.{v}) ⟶ (K : SSet.{v}))
      (hp : SSet.yonedaEquiv (p ≫ K.ι) = functionSpaceVertexEquiv C F k) :
      SSet.const j ≫ J' = p := by
    apply (cancel_mono K.ι).mp
    rw [Category.assoc, Subcomplex.lift_ι]
    apply SSet.yonedaEquiv.injective
    rw [hp, functionSpaceVertexEquiv_fst_local, show J = curry H from rfl,
      ← curry_natural_left]
    congr 2
    have hLift : (C ◁ (SSet.const j : (Δ[0] : SSet.{v}) ⟶ W)) =
        fst C Δ[0] ≫ lift (𝟙 C) (SSet.const j) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
      · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]
    rw [hLift, Category.assoc, hj]
  have e₀ := hJ SSet.coherentIso.x₀ f h₀ f₀ hf
  have e₁ := hJ SSet.coherentIso.x₁ g h₁ g₀ hg
  let a : (Δ[1] : SSet.{v}) ⟶ (K : SSet.{v}) :=
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ J'
  exact ⟨simplicialHomotopyOfCylinder (snd (Δ[0] : SSet.{v}) Δ[1] ≫ a)
    (by rw [← Category.assoc, SSet.ι₀_snd]
        rw [← stdSimplex.δ_one_eq_const]
        rw [show a = _ ≫ J' from rfl, ← Category.assoc, Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, e₀])
    (by rw [← Category.assoc, SSet.ι₁_snd]
        rw [← stdSimplex.δ_zero_eq_const]
        rw [show a = _ ≫ J' from rfl, ← Category.assoc, Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, e₁])⟩


private theorem pointSectionEvaluation_sectionPoint_fst_local
    {B : SSet.{v}} {P Q : Over B} (x : (Δ[0] : SSet.{v}) ⟶ P.left)
    (f : P ⟶ Q) :
    sliceSectionPoint f ≫ pointSectionEvaluation Q.hom P.hom x ≫ pullback.fst Q.hom (x ≫ P.hom) =
      x ≫ f.left := by
  rw [pointSectionEvaluation_fst_eq_family, sliceSectionPoint, Equiv.apply_symm_apply,
    whiskerRight_fst_assoc, lift_fst_assoc]
  rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]

private abbrev rawCoefficientObject {B : SSet.{v}} (C : SSet.{v}) (Z : MarkedSSetOver B) :=
  Over.mk (MarkedSSet.coefficientProjection C Z)

private def coefficientSectionPointFunctor {B C : SSet.{v}} {P : Over B}
    {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (Δ[0] : SSet.{v}) ⟶ P.left) (f : P ⟶ rawCoefficientObject C Z) :
    C ⟶ pullback Z.hom.hom (x ≫ P.hom) :=
  let s := x ≫ P.hom
  let r := pointSectionEvaluation (MarkedSSet.coefficientProjection C Z) P.hom x
  (functionSpaceVertexEquiv C (pullback Z.hom.hom s)).symm
    (SSet.yonedaEquiv (sliceSectionPoint f ≫ r ≫ (coefficientFiberCoreIso C Z hZ s).hom ≫
      (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))).ι))

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientSectionPointFunctor_pre {B C D : SSet.{v}} {P : Over B}
    {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (Δ[0] : SSet.{v}) ⟶ P.left) (f : P ⟶ rawCoefficientObject D Z) (k : C ⟶ D) :
    coefficientSectionPointFunctor hZ x (f ≫ coefficientProjectionPre k Z) =
      k ≫ coefficientSectionPointFunctor hZ x f := by
  let s := x ≫ P.hom
  let Q := rawCoefficientObject D Z
  let Q' := rawCoefficientObject C Z
  let r := pointSectionEvaluation Q.hom P.hom x
  let r' := pointSectionEvaluation Q'.hom P.hom x
  let p := coefficientProjectionPre k Z
  let m := ((Over.pullback s).map p).left
  have hPt : sliceSectionPoint (f ≫ p) ≫ r' = (sliceSectionPoint f ≫ r) ≫ m := by
    apply pullback.hom_ext
    · change (sliceSectionPoint (f ≫ p) ≫ r') ≫ pullback.fst Q'.hom s =
          ((sliceSectionPoint f ≫ r) ≫ m) ≫ pullback.fst Q'.hom s
      have hm : m ≫ pullback.fst Q'.hom s = pullback.fst Q.hom s ≫ p.left := pullback.lift_fst _ _ _
      rw [Category.assoc, pointSectionEvaluation_sectionPoint_fst_local, Category.assoc,
        hm, ← Category.assoc, Category.assoc (sliceSectionPoint f) r,
        pointSectionEvaluation_sectionPoint_fst_local, Category.assoc, Over.comp_left]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  apply (functionSpaceVertexEquiv C (pullback Z.hom.hom s)).injective
  rw [← functionSpaceVertexEquiv_pre, coefficientSectionPointFunctor, coefficientSectionPointFunctor,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp]
  congr 1
  change sliceSectionPoint (f ≫ p) ≫ r' ≫ (coefficientFiberCoreIso C Z hZ s).hom ≫ _ =
    (sliceSectionPoint f ≫ r ≫ (coefficientFiberCoreIso D Z hZ s).hom ≫ _) ≫ _
  have hm : m ≫ (coefficientFiberCoreIso C Z hZ s).hom =
      (coefficientFiberCoreIso D Z hZ s).hom ≫ equivalenceCoreMap ((pre k).app _) :=
    coefficientFiberCoreIso_natural_pre k Z hZ s
  rw [← Category.assoc, ← Category.assoc, hPt, Category.assoc (sliceSectionPoint f ≫ r) m, hm]
  simp only [Category.assoc, equivalenceCoreMap_ι]
  rfl

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_coefficientProjectionPre_of_homotopicAtPoint
    {B C D : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (Δ[0] : SSet.{v}) ⟶ P.left) (hx : rightAnodyneExtensions x)
    (f : P ⟶ rawCoefficientObject D Z) (g : P ⟶ rawCoefficientObject C Z)
    (e : C ⟶ D)
    (H : AreHomotopic (e ≫ coefficientSectionPointFunctor hZ x f) (coefficientSectionPointFunctor hZ x g)) :
    SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) g := by
  let s := x ≫ P.hom
  let F := pullback Z.hom.hom s
  have hCart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration Z.hom.hom := hCart.innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let f' := f ≫ coefficientProjectionPre e Z
  let Q := rawCoefficientObject C Z
  let r := pointSectionEvaluation Q.hom P.hom x
  let iso := coefficientFiberCoreIso C Z hZ s
  have hEq : AreHomotopic (coefficientSectionPointFunctor hZ x f')
      (coefficientSectionPointFunctor hZ x g) := by
    rw [show f' = f ≫ coefficientProjectionPre e Z from rfl, coefficientSectionPointFunctor_pre]
    exact H
  apply homotopicOver_of_finalPointSectionHomotopy
    (MarkedSSet.rightFibrations_coefficientProjection C Z hZ) x hx f' g
  obtain ⟨K⟩ := pointHomotopy_of_areHomotopic_functors _ _ hEq
    (sliceSectionPoint f' ≫ r ≫ iso.hom) (sliceSectionPoint g ≫ r ≫ iso.hom)
    (by simp only [coefficientSectionPointFunctor, Equiv.apply_symm_apply, iso, r, Category.assoc]; rfl)
    (by simp only [coefficientSectionPointFunctor, Equiv.apply_symm_apply, iso, r, Category.assoc]; rfl)
  refine ⟨simplicialHomotopyOfCylinder (K.h ≫ iso.inv) ?_ ?_⟩
  · rw [← Category.assoc, K.h₀, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, K.h₁, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_homotopicOver_coefficientProjectionPre_of_equivalenceAtPoint
    {B C D : SSet.{v}} [D.Quasicategory] {P : Over B}
    {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (Δ[0] : SSet.{v}) ⟶ P.left) (hx : rightAnodyneExtensions x)
    (f : P ⟶ rawCoefficientObject D Z) (g : P ⟶ rawCoefficientObject C Z)
    (hf : categoricalEquivalences (coefficientSectionPointFunctor hZ x f)) :
    ∃ e : C ⟶ D, SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) g := by
  let s := x ≫ P.hom
  let F := pullback Z.hom.hom s
  have hCart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration Z.hom.hom := hCart.innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨i, -, hi⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hf
  have hInv : AreHomotopic (i ≫ coefficientSectionPointFunctor hZ x f) (𝟙 F) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hi
  let e := coefficientSectionPointFunctor hZ x g ≫ i
  refine ⟨e, ?_⟩
  apply homotopicOver_coefficientProjectionPre_of_homotopicAtPoint hZ x hx f g e
  have h := hInv.comp_left (coefficientSectionPointFunctor hZ x g)
  rw [Category.comp_id] at h
  simpa only [e, Category.assoc] using h


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_coefficientSectionPointFunctor
    {B C : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : P.left _⦋0⦌) (f : P ⟶ rawCoefficientObject C Z)
    (hf : categoricalEquivalences (coefficientVertexFunctor hZ (f.left.app (op ⦋0⦌) x))) :
    categoricalEquivalences (coefficientSectionPointFunctor hZ (SSet.const x) f) := by
  let A := (Δ[0] : SSet.{v})
  let y := f.left.app (op ⦋0⦌) x
  let p := MarkedSSet.coefficientProjection C Z
  let b : A ⟶ B := SSet.const (p.app (op ⦋0⦌) y)
  let a : A ⟶ P.left := SSet.const x
  have hb : a ≫ P.hom = b := by
    rw [← f.w, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    rfl
  have calcPoint (s : A ⟶ B) (hs : s = b) (z : A ⟶ pullback p s)
      (hz : z ≫ pullback.fst p s = SSet.const y) :
      categoricalEquivalences ((functionSpaceVertexEquiv C (pullback Z.hom.hom s)).symm
        (SSet.yonedaEquiv (z ≫ (coefficientFiberCoreIso C Z hZ s).hom ≫
          (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))).ι))) := by
    subst s
    let z₀ : A ⟶ pullback p b := pullback.lift (SSet.const y) (𝟙 A)
      (by rw [SSet.const_comp, Category.id_comp])
    have hz' : z = z₀ := by
      apply pullback.hom_ext
      · rw [hz, show z₀ ≫ pullback.fst p b = SSet.const y from pullback.lift_fst _ _ _]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    subst z
    let F := pullback Z.hom.hom b
    let e := coefficientFiberCoreIso C Z hZ b
    have hPoint : SSet.yonedaEquiv (z₀ ≫ e.hom ≫ (equivalenceCore ((ihom C).obj F)).ι) =
        ((e.hom.app (op ⦋0⦌)) (SSet.yonedaEquiv z₀)).val := by
      simp only [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    change categoricalEquivalences ((functionSpaceVertexEquiv C F).symm
      (SSet.yonedaEquiv (z₀ ≫ e.hom ≫ (equivalenceCore ((ihom C).obj F)).ι)))
    have hFun := functionSpaceVertexEquiv_coefficientVertexFunctor hZ y
    change functionSpaceVertexEquiv C F (coefficientVertexFunctor hZ y) =
      ((e.hom.app (op ⦋0⦌)) (SSet.yonedaEquiv z₀)).val at hFun
    rw [hPoint, ← hFun, Equiv.symm_apply_apply]
    exact hf
  let r := pointSectionEvaluation p P.hom a
  let z := sliceSectionPoint f ≫ r
  have hz : z ≫ pullback.fst p (a ≫ P.hom) = SSet.const y := by
    rw [show z = sliceSectionPoint f ≫ r from rfl, Category.assoc]
    exact (pointSectionEvaluation_sectionPoint_fst_local a f).trans (SSet.const_comp x f.left)
  unfold coefficientSectionPointFunctor
  have h := calcPoint (a ≫ P.hom) hb z hz
  unfold z at h
  rw [Category.assoc] at h
  exact h


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_rawClassifierEvaluation_finalPoint
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ (ihom I).obj C := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let S := Over.mk (U.map (i ≫ a))
    let χ := actualSliceRawClassifierDiagram ψ
    let Z := cartesianClassifierPullback χ
    let D := actualSliceRawClassifierCoefficient ψ K
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let A : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let v : (simplicialOvercategory A) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
      (A ≫ b)))
    let z := (actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v
    let hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp χ
    ∃ m : S ⟶ Q,
      SimplicialHomotopicOver (actualSliceStrictSourceComparison K ≫ m) f ∧
      m.left.app (op ⦋0⦌) z = f.left.app (op ⦋0⦌) v ∧
      rightAnodyneExtensions (SSet.const z : (Δ[0] : SSet.{u + 2}) ⟶ S.left) ∧
      categoricalEquivalences (coefficientSectionPointFunctor hZ (SSet.const z)
        (m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫ classifierCoefficientComparisonOver χ D)) := by
  intro C I d P i a U B S χ Z D b k A v f Q z hZ
  obtain ⟨m, hm, hmv⟩ := exists_actualSliceClassifierSliceMap_throughStrictSource ψ K
  let q := actualSliceStrictSourceComparison K
  let ρ := actualSliceClassifierForgetToRawCoefficient ψ K
  let ε := classifierCoefficientComparisonOver χ D
  let M : S ⟶ rawCoefficientObject (catInfinity.lift D) Z := m ≫ ρ ≫ ε
  have hs : rightFibrations S.hom := rightFibrations_ulift (rightFibrations_actualStrictSource d)
  have hp := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection
      (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ B))
  let : (simplicialOvercategory
    (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ B)).Quasicategory := quasicategory_simplicialOvercategory _
  let : InnerFibration S.hom := ⟨rightFibrations_le_innerFibrations _ hs⟩
  let : S.left.Quasicategory := quasicategory_of_innerFibration S.hom
  have hqe := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence q hp hs).1
    (rightFibrationPointwiseEquivalence_actualSliceStrictSourceComparison K)
  have hz : IsFinal S.left z := (SimplicialMap.isHFinal_iff_isFinal z).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hqe v).2
      ((SimplicialMap.isHFinal_iff_isFinal v).2 (isFinal_overcategoryVertex_id k)))
  have hv : categoricalEquivalences (coefficientVertexFunctor hZ (M.left.app (op ⦋0⦌) z)) := by
    have hExact : M.left.app (op ⦋0⦌) z = (f ≫ ρ ≫ ε).left.app (op ⦋0⦌) v := by
      change (ρ ≫ ε).left.app (op ⦋0⦌) (m.left.app (op ⦋0⦌) z) =
        (ρ ≫ ε).left.app (op ⦋0⦌) (f.left.app (op ⦋0⦌) v)
      exact congrArg ((ρ ≫ ε).left.app (op ⦋0⦌)) hmv
    rw [hExact]
    exact categoricalEquivalences_actualSliceClassifierSliceMap_identity_evaluation ψ K
  exact ⟨m, hm, hmv, hz.rightAnodyneExtensions_point,
    categoricalEquivalences_coefficientSectionPointFunctor hZ z M hv⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_rawClassifierEvaluation_for_markedGraph
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ (ihom I).obj C := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let S := Over.mk (U.map (i ≫ a))
    let χ := actualSliceRawClassifierDiagram ψ
    let Z := cartesianClassifierPullback χ
    let D := actualSliceRawClassifierCoefficient ψ K
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let A : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let v : (simplicialOvercategory A) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
      (A ≫ b)))
    let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj I))
    ∀ g : G ⟶ Z, ∃ (m : S ⟶ Q) (e : U.obj I ⟶ catInfinity.lift D),
      SimplicialHomotopicOver (actualSliceStrictSourceComparison K ≫ m) f ∧
      m.left.app (op ⦋0⦌) ((actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v) =
        f.left.app (op ⦋0⦌) v ∧
      SimplicialHomotopicOver
        (m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫
          classifierCoefficientComparisonOver χ D ≫ coefficientProjectionPre e Z)
        (actualSliceMarkedGraphTranspose (U.obj I) S Z g) := by
  intro C I d P i a U B S χ Z D b k A v f Q G g
  obtain ⟨m, hm, hmv, hz, hv⟩ := exists_rawClassifierEvaluation_finalPoint ψ K
  let q := actualSliceStrictSourceComparison K
  let z := q.left.app (op ⦋0⦌) v
  let z₀ : (Δ[0] : SSet.{u + 2}) ⟶ S.left := SSet.const z
  let ρ := actualSliceClassifierForgetToRawCoefficient ψ K
  let ε := classifierCoefficientComparisonOver χ D
  let M : S ⟶ rawCoefficientObject (catInfinity.lift D) Z := m ≫ ρ ≫ ε
  let N : S ⟶ rawCoefficientObject (U.obj I) Z :=
    actualSliceMarkedGraphTranspose (U.obj I) S Z g
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp χ
  let : (catInfinity.lift D).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  obtain ⟨e, he⟩ := exists_homotopicOver_coefficientProjectionPre_of_equivalenceAtPoint
    hZ z₀ hz M N hv
  exact ⟨m, e, hm, hmv, by simpa only [M, N, Category.assoc] using he⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Over the entire literal fixed slice, the transpose of the actual marked
graph is the raw represented classifier evaluation precomposed by an arrow
in the fixed coefficient. The factor of literal classifier postcomposition
retains its exact identity value. -/
theorem exists_actualSliceMarkedGraph_homotopicOver_rawClassifierEvaluation
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let S := Over.mk (U.map (i ≫ a))
    let χ := actualSliceRawClassifierDiagram ψ
    let Z := cartesianClassifierPullback χ
    let D := actualSliceRawClassifierCoefficient ψ K
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let A : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let v : (simplicialOvercategory A) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection
      (A ≫ b)))
    let G := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj S) (MarkedSSet.flat.obj (U.obj I))
    ∀ (t : I ⟶ (ihom E).obj E),
      t ≫ (ihom E).map p = stdSimplex.σ 0 ≫ functionSpaceDiagramPoint a →
      (∀ j : I ⟶ E, HigherToposTheory.IsCartesianEdge p (j ≫ SSet.ι₀ ≫ uncurry t)) →
      (∀ j : I ⟶ E, j ≫ p = SSet.const K →
        HigherToposTheory.IsCartesianEdge p (j ≫ SSet.ι₁ ≫ uncurry t)) →
      ∃ (m : S ⟶ Q) (c : U.obj E ⟶ Z.left.obj) (g : G ⟶ Z) (e : U.obj I ⟶ catInfinity.lift D),
        SimplicialHomotopicOver (actualSliceStrictSourceComparison K ≫ m) f ∧
        m.left.app (op ⦋0⦌) ((actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v) =
          f.left.app (op ⦋0⦌) v ∧
        c ≫ Z.hom.hom = U.map p ∧ categoricalEquivalences c ∧
        (∀ j : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E,
          HigherToposTheory.IsCartesianEdge (U.map p) j →
          HigherToposTheory.IsCartesianEdge Z.hom.hom (j ≫ c)) ∧
        g.left.hom = (Functor.Monoidal.μIso U P I).hom ≫ U.map ((i ▷ I) ≫ uncurry t) ≫ c ∧
        SimplicialHomotopicOver
          (m ≫ actualSliceClassifierForgetToRawCoefficient ψ K ≫
            classifierCoefficientComparisonOver χ D ≫ coefficientProjectionPre e Z)
          (actualSliceMarkedGraphTranspose (U.obj I) S Z g) := by
  intro C I E p d P i a U B S χ Z D b k A v f Q G t ht h₀ h₁
  obtain ⟨c, g, hc, hcCart, hcEq, hg, _⟩ :=
    exists_markedGraphOfCertifiedActualSlice hψ K t ht h₀ h₁
  obtain ⟨m, e, hm, hmv, he⟩ := exists_rawClassifierEvaluation_for_markedGraph ψ K g
  exact ⟨m, c, g, e, hm, hmv, hc, hcEq, hcCart, hg, he⟩


end
end HigherToposTheory.ToposShape
