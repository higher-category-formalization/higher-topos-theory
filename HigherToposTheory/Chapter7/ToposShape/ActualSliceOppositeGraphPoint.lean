module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceRawRepresentedGraph
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# Point evaluation of the marked slice graph after taking opposites

A homotopy of marked coefficient sections gives a homotopy of the
evaluated functors in the same strict point fiber. The comparison retains
the chosen coefficient precomposition and the basepoint transports.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v

namespace HigherToposTheory.ToposShape

noncomputable section

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_coefficientSectionPointFunctor_of_homotopicOver
    {B C : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (Δ[0] : SSet.{v}) ⟶ P.left) (f g : P ⟶ rawCoefficientObject C Z)
    (h : SimplicialHomotopicOver f g) :
    AreHomotopic (coefficientSectionPointFunctor hZ x f) (coefficientSectionPointFunctor hZ x g) := by
  obtain ⟨H⟩ := (homotopicOver_iff_sectionPoints f g).1 h
  let s := x ≫ P.hom
  let Q := rawCoefficientObject C Z
  let F := pullback Z.hom.hom s
  let T := (ihom C).obj F
  let W : SSet.{v} := equivalenceCore T
  let r := pointSectionEvaluation Q.hom P.hom x
  let e := coefficientFiberCoreIso C Z hZ s
  let a := r ≫ e.hom
  have hCart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  let : InnerFibration Z.hom.hom := hCart.innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : T.Quasicategory := quasicategory_ihom _ _
  let : W.KanComplex := equivalenceCore_kanComplex _
  let z := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let γ := (SliceClassification.homEdge H z).map a
  have hγ : IsIso (homMk γ) := by
    have hIso := isIso_homMk_of_kanComplex γ.edge
    exact isIso_homMk_of_edge_eq (Edge.mk' γ.edge) γ rfl hIso
  let γ' := γ.map (equivalenceCore T).ι
  have hγ' : IsIso (homMk γ') := by
    change IsIso ((mapHomotopyCategory (equivalenceCore T).ι).map (homMk γ))
    infer_instance
  have hPoint (j : P ⟶ Q) :
      functionSpaceVertexEquiv C F (coefficientSectionPointFunctor hZ x j) =
        ((sliceSectionPoint j ≫ a ≫ (equivalenceCore T).ι).app (op ⦋0⦌)) z := by
    unfold coefficientSectionPointFunctor
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (sliceSectionPoint j ≫ r ≫ e.hom ≫ (equivalenceCore T).ι) = _
    have hz : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) = z :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [show a = r ≫ e.hom from rfl, Category.assoc, ← hz, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, hPoint f, hPoint g]
  exact ⟨asIso (homMk γ')⟩


set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coefficientSectionPointFunctor_eq_vertexFunctor_of_base_eq
    {B C : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (x : P.left _⦋0⦌)
    (f : P ⟶ rawCoefficientObject C Z)
    (b : (Δ[0] : SSet.{v}) ⟶ B)
    (ha : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P.left) ≫ P.hom = b)
    (hf : (SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌)
      (f.left.app (op ⦋0⦌) x)) : (Δ[0] : SSet.{v}) ⟶ B) = b) :
    coefficientSectionPointFunctor hZ (SSet.const x) f ≫ (pullback.congrHom rfl ha).hom =
      coefficientVertexFunctor hZ (f.left.app (op ⦋0⦌) x) ≫ (pullback.congrHom rfl hf).hom := by
  let A := (Δ[0] : SSet.{v})
  let y := f.left.app (op ⦋0⦌) x
  let p := MarkedSSet.coefficientProjection C Z
  let w : A ⟶ B := SSet.const (p.app (op ⦋0⦌) y)
  let a : A ⟶ P.left := SSet.const x
  let r := pointSectionEvaluation p P.hom a
  let z := sliceSectionPoint f ≫ r
  have hz : z ≫ pullback.fst p (a ≫ P.hom) = SSet.const y := by
    rw [show z = sliceSectionPoint f ≫ r from rfl, Category.assoc]
    exact (pointSectionEvaluation_sectionPoint_fst_local a f).trans (SSet.const_comp x f.left)
  have pointCalc (s b' : A ⟶ B) (hs : s = b') (hw : w = b')
      (t : A ⟶ pullback p s) (ht : t ≫ pullback.fst p s = SSet.const y) :
      (functionSpaceVertexEquiv C (pullback Z.hom.hom s)).symm
        (SSet.yonedaEquiv (t ≫ (coefficientFiberCoreIso C Z hZ s).hom ≫
          (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))).ι)) ≫ (pullback.congrHom rfl hs).hom =
        coefficientVertexFunctor hZ y ≫ (pullback.congrHom rfl hw).hom := by
    subst b'
    subst s
    let t₀ : A ⟶ pullback p w := pullback.lift (SSet.const y) (𝟙 A)
      (by rw [SSet.const_comp, Category.id_comp])
    have hT : t = t₀ := by
      apply pullback.hom_ext
      · rw [ht, show t₀ ≫ pullback.fst p w = SSet.const y from pullback.lift_fst _ _ _]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    subst t
    let F := pullback Z.hom.hom w
    let e := coefficientFiberCoreIso C Z hZ w
    have hPoint : SSet.yonedaEquiv (t₀ ≫ e.hom ≫ (equivalenceCore ((ihom C).obj F)).ι) =
        ((e.hom.app (op ⦋0⦌)) (SSet.yonedaEquiv t₀)).val := by
      simp only [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    have hEval : (functionSpaceVertexEquiv C F).symm
        (SSet.yonedaEquiv (t₀ ≫ e.hom ≫ (equivalenceCore ((ihom C).obj F)).ι)) =
        coefficientVertexFunctor hZ y := by
      have hFun := functionSpaceVertexEquiv_coefficientVertexFunctor hZ y
      change functionSpaceVertexEquiv C F (coefficientVertexFunctor hZ y) =
        ((e.hom.app (op ⦋0⦌)) (SSet.yonedaEquiv t₀)).val at hFun
      rw [hPoint, ← hFun, Equiv.symm_apply_apply]
    exact congrArg (· ≫ (pullback.congrHom rfl (rfl : w = w)).hom) hEval
  unfold coefficientSectionPointFunctor
  have h := pointCalc (a ≫ P.hom) b ha hf z hz
  unfold z at h
  rw [Category.assoc] at h
  exact h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_coefficientVertexFunctor_pre_of_homotopicOver
    {B C D : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (x : P.left _⦋0⦌)
    (f : P ⟶ rawCoefficientObject D Z) (g : P ⟶ rawCoefficientObject C Z)
    (e : C ⟶ D) (h : SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) g)
    (b : (Δ[0] : SSet.{v}) ⟶ B)
    (ha : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P.left) ≫ P.hom = b)
    (hf : (SSet.const ((MarkedSSet.coefficientProjection D Z).app (op ⦋0⦌)
      (f.left.app (op ⦋0⦌) x)) : (Δ[0] : SSet.{v}) ⟶ B) = b)
    (hg : (SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌)
      (g.left.app (op ⦋0⦌) x)) : (Δ[0] : SSet.{v}) ⟶ B) = b) :
    AreHomotopic
      (e ≫ coefficientVertexFunctor hZ (f.left.app (op ⦋0⦌) x) ≫ (pullback.congrHom rfl hf).hom)
      (coefficientVertexFunctor hZ (g.left.app (op ⦋0⦌) x) ≫ (pullback.congrHom rfl hg).hom) := by
  let k := (pullback.congrHom (rfl : Z.hom.hom = Z.hom.hom) ha).hom
  have hPt := (areHomotopic_coefficientSectionPointFunctor_of_homotopicOver hZ (SSet.const x) _ _ h).comp_right k
  rw [coefficientSectionPointFunctor_pre, Category.assoc] at hPt
  have hf' := coefficientSectionPointFunctor_eq_vertexFunctor_of_base_eq hZ x f b ha hf
  have hg' := coefficientSectionPointFunctor_eq_vertexFunctor_of_base_eq hZ x g b ha hg
  change AreHomotopic (e ≫ coefficientSectionPointFunctor hZ (SSet.const x) f ≫ k)
    (coefficientSectionPointFunctor hZ (SSet.const x) g ≫ k) at hPt
  rw [hf', hg'] at hPt
  exact hPt

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the same precomposition in the opposite of the strict marked
coefficient fiber. The second section may be identified in that fiber
with a chosen canonical arrow before taking opposites. -/
theorem areHomotopic_oppositeCoefficientVertexFunctor_pre_of_homotopicOver
    {B C D : SSet.{v}} {P : Over B} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (x : P.left _⦋0⦌)
    (f : P ⟶ Over.mk (MarkedSSet.coefficientProjection D Z)) (g : P ⟶ Over.mk (MarkedSSet.coefficientProjection C Z))
    (e : C ⟶ D) (h : SimplicialHomotopicOver (f ≫ coefficientProjectionPre e Z) g)
    (b : (Δ[0] : SSet.{v}) ⟶ B)
    (ha : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ P.left) ≫ P.hom = b)
    (hf : (SSet.const ((MarkedSSet.coefficientProjection D Z).app (op ⦋0⦌)
      (f.left.app (op ⦋0⦌) x)) : (Δ[0] : SSet.{v}) ⟶ B) = b)
    (hg : (SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌)
      (g.left.app (op ⦋0⦌) x)) : (Δ[0] : SSet.{v}) ⟶ B) = b)
    (α : C ⟶ pullback Z.hom.hom b)
    (hα : AreHomotopic
      (coefficientVertexFunctor hZ (g.left.app (op ⦋0⦌) x) ≫ (pullback.congrHom rfl hg).hom) α) :
    let F := coefficientVertexFunctor hZ (f.left.app (op ⦋0⦌) x) ≫ (pullback.congrHom rfl hf).hom
    AreHomotopic (SSet.opFunctor.map e ≫ SSet.opFunctor.map F) (SSet.opFunctor.map α) := by
  intro F
  have hPoint := areHomotopic_coefficientVertexFunctor_pre_of_homotopicOver hZ x f g e h b ha hf hg
  have hFull : AreHomotopic (e ≫ F) α := hPoint.trans hα
  let : InnerFibration Z.hom.hom := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : (pullback Z.hom.hom b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  simpa only [Functor.map_comp] using hFull.op

end
end HigherToposTheory.ToposShape
