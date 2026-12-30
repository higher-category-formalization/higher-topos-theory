module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalBivariateSections
public import HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections
import all HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Transport of the universal overcategory along the marked comparison

The time edges of the actual marked bivariate cylinder are Cartesian over
identities. The cylinder therefore extends along the walking isomorphism
with its original edge retained. Both unmarked universal overcategories
embed by pointwise equivalences in its pullback over the original base.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

/-- Exchange the coefficient and homotopy coordinates of a marked bivariate cylinder. -/
def coefficientCylinderReindex (A K I : SSet.{u}) : (A ⊗ K) ⊗ I ⟶ (A ⊗ I) ⊗ K :=
  lift (lift (fst (A ⊗ K) I ≫ fst A K) (snd (A ⊗ K) I)) (fst (A ⊗ K) I ≫ snd A K)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceBivariateEquivalenceCylinder
    {T : SSet.{u + 2}} {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u}) :
    let I := (Δ[1] : SSet.{u + 2})
    let S := (LTop.{u} : SSet.{u + 2}).op
    let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
    let b := d ≫ actualSliceOppositeBase ψ
    let A := Over.mk (fst T I ≫ b)
    let Z := lTopMarkedFibration.{u}
    ∀ (F : MarkedSSet.diagramParameter ((MarkedSSet.sharpOver S).obj A) (MarkedSSet.flat.obj K) ⟶ Z),
    ∃ H : (T ⊗ K) ⊗ SSet.coherentIso.{u + 2} ⟶ Z.left.obj,
      ((T ⊗ K) ◁ (SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge : I ⟶ SSet.coherentIso.{u + 2})) ≫ H =
        coefficientCylinderReindex T K I ≫ F.left.hom := by
  intro I S K b A Z F
  let p := Z.hom.hom
  let V := Z.left.obj
  let D := T ⊗ K
  let a := coefficientCylinderReindex T K I ≫ F.left.hom
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration p := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration p
  let : ((ihom D).obj V).Quasicategory := functorSimplicialSet_quasicategory D V
  have hF : F.left.hom ≫ p = fst (T ⊗ I) K ≫ fst T I ≫ b := by
    exact congrArg MarkedSSet.Hom.hom (Over.w F)
  have hMark : ∀ e, e ∈ Z.left.marked ↔ HigherToposTheory.IsCartesianEdge p e :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 rlp_lTopMarkedFibration.{u}).2
  have hA : IsEquivalenceEdge (curry a) := (isEquivalenceEdge_iff_pointwise _).2 fun w ↦ by
    let x := (fst T K).app (op ⦋0⦌) w
    let k := (snd T K).app (op ⦋0⦌) w
    let v : I ⟶ T ⊗ I := lift (SSet.const x) (𝟙 I)
    let e : I ⟶ (T ⊗ I) ⊗ K := lift v (SSet.const k)
    have he : lift (SSet.const w) (𝟙 I) ≫ coefficientCylinderReindex T K I = e := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [coefficientCylinderReindex, e, v, Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp]
          rfl
        · simp only [coefficientCylinderReindex, e, v, Category.assoc, lift_fst, lift_snd]
      · simp only [coefficientCylinderReindex, e, Category.assoc, lift_snd, lift_fst_assoc, SSet.const_comp]
        rfl
    change IsEquivalenceEdge (lift (SSet.const w) (𝟙 I) ≫ uncurry (curry a))
    rw [uncurry_curry]
    change IsEquivalenceEdge (lift (SSet.const w) (𝟙 I) ≫ coefficientCylinderReindex T K I ≫ F.left.hom)
    rw [← Category.assoc, he]
    have hE : e ≫ F.left.hom ≫ p = SSet.const (b.app (op ⦋0⦌) x) := by
      rw [hF, lift_fst_assoc, lift_fst_assoc, SSet.const_comp]
    have hem : e ∈ (((MarkedSSet.sharpOver S).obj A).left ⊗ (MarkedSSet.flat.obj K)).marked := by
      apply (MarkedSSet.mem_tensorObj_marked_iff _ _ _).2
      refine ⟨trivial, ?_⟩
      change e ≫ snd (T ⊗ I) K ∈ (MarkedSSet.flat.obj K).marked
      rw [show e ≫ snd (T ⊗ I) K = SSet.const k from lift_snd _ _]
      exact (MarkedSSet.flat.obj K).const_mem k
    let E := Edge.mk' (SSet.yonedaEquiv (e ≫ F.left.hom))
    unfold IsEquivalenceEdge
    apply (HigherToposTheory.isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p E).2
    constructor
    · change HigherToposTheory.IsCartesianEdge p (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (_ ≫ F.left.hom)))
      rw [Equiv.symm_apply_apply]
      exact (hMark _).1 (F.left.map_mem hem)
    · have hDeg : IsDegenerateEdge ((e ≫ F.left.hom) ≫ p) :=
        ⟨_, by rw [Category.assoc, hE]⟩
      have hi := (isIso_homMk_iff_nonempty_invStruct _).2 (nonempty_invStruct_of_isDegenerateEdge hDeg)
      exact isIso_homMk_of_edge_eq _ _ (by
        simp only [E, Edge.mk'_edge, Edge.map_edge, SSet.yonedaEquiv_comp]) hi
  obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (curry a)).1
    ((isIso_homMk_iff_nonempty_invStruct _).1 hA)
  refine ⟨uncurry g, ?_⟩
  rw [← uncurry_natural_left, hg, uncurry_curry]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_rightFibrationCoherentEndpointSpan
    {A X E : SSet.{u}} [A.Quasicategory] [E.Quasicategory]
    {p : X ⟶ E} (hp : rightFibrations p) (H : A ⊗ SSet.coherentIso.{u} ⟶ E)
    (v₀ v₁ : SSet.coherentIso.{u} _⦋0⦌) :
    let J := SSet.coherentIso.{u}
    let i (v : J _⦋0⦌) : A ⟶ A ⊗ J := lift (𝟙 A) (SSet.const v)
    let M := Over.mk (pullback.snd p H ≫ fst A J)
    let P (v : J _⦋0⦌) := Over.mk (pullback.snd p (i v ≫ H))
    ∃ (f₀ : P v₀ ⟶ M) (f₁ : P v₁ ⟶ M), rightFibrations M.hom ∧
      RightFibrationPointwiseEquivalence f₀ ∧ RightFibrationPointwiseEquivalence f₁ ∧
      f₀.left ≫ pullback.fst p H = pullback.fst p (i v₀ ≫ H) ∧
      f₁.left ≫ pullback.fst p H = pullback.fst p (i v₁ ≫ H) ∧
      f₀.left ≫ pullback.snd p H = pullback.snd p (i v₀ ≫ H) ≫ i v₀ ∧
      f₁.left ≫ pullback.snd p H = pullback.snd p (i v₁ ≫ H) ≫ i v₁ := by
  intro J i M P
  let : J.KanComplex := coherentIso_kanComplex
  let : J.Quasicategory := inferInstance
  let : (A ⊗ J).Quasicategory := HigherToposTheory.quasicategory_tensor A J
  have hfib : trivialKanFibrations (fst A J) :=
    trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible A J coherentIso_isWeaklyContractible
  have hfibR : rightFibrations (fst A J) := by
    rintro _ _ _ @⟨n, k, hk⟩
    exact (trivialKanFibrations_eq_rlp_monomorphisms ▸ hfib) _ (inferInstance : Mono Λ[n + 1, k].ι)
  have hM : rightFibrations M.hom := rightFibrations.comp_mem _ _
    (rightFibrations.pullback_snd _ _ hp) hfibR
  have hP (v : J _⦋0⦌) : rightFibrations (P v).hom := rightFibrations.pullback_snd _ _ hp
  let f (v : J _⦋0⦌) : P v ⟶ M :=
    Over.homMk (pullback.lift (pullback.fst p (i v ≫ H)) (pullback.snd p (i v ≫ H) ≫ i v)
      (by rw [Category.assoc, pullback.condition]))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd p H ≫ fst A J = _
        rw [pullback.lift_snd_assoc, Category.assoc]
        have h : i v ≫ fst A J = 𝟙 A := lift_fst _ _
        rw [h, Category.comp_id]
        rfl)
  have hFirst (v : J _⦋0⦌) : (f v).left ≫ pullback.fst p H = pullback.fst p (i v ≫ H) :=
    pullback.lift_fst _ _ _
  have hf (v : J _⦋0⦌) : RightFibrationPointwiseEquivalence (f v) := by
    have hA : categoricalEquivalences (i v) := coherentIso.categoricalEquivalence_cylinder_endpoint A v
    have hp' : quasicategoryIsofibrations p := quasicategoryIsofibrations_of_isRightFibration
      ((isRightFibration_iff_rightFibrations _).2 hp)
    have hIsoP : categoricalEquivalences (f v).left := categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback p (i v ≫ H)).flip (IsPullback.of_hasPullback p H).flip hp' hp'
      (by rw [Category.comp_id]) (by simp only [Category.comp_id, Category.id_comp])
      hA (categoricalEquivalences.of_isIso (𝟙 E)) (categoricalEquivalences.of_isIso (𝟙 X))
      (pullback.lift_snd _ _ _) (by simpa only [Category.comp_id] using hFirst v)
    exact (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ (hP v) hM).2
      (.of_categoricalEquivalences _ hIsoP)
  have hSecond (v : J _⦋0⦌) : (f v).left ≫ pullback.snd p H = pullback.snd p (i v ≫ H) ≫ i v :=
    pullback.lift_snd _ _ _
  exact ⟨f v₀, f v₁, hM, hf v₀, hf v₁, hFirst v₀, hFirst v₁, hSecond v₀, hSecond v₁⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extend the specified marked bivariate cylinder through the coherent interval
while retaining its literal edge. The pulled-back unmarked universal overcategory
then has an exact pointwise comparison on both endpoints. -/
theorem exists_actualSliceBivariateUniversalOvercategory_matchedSpan
    {T : SSet.{u + 2}} [T.Quasicategory]
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u}) :
    let I := (Δ[1] : SSet.{u + 2})
    let S := (LTop.{u} : SSet.{u + 2}).op
    let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
    let J := SSet.coherentIso.{u + 2}
    let η : I ⟶ J := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
    let b := d ≫ actualSliceOppositeBase ψ
    let Z := lTopMarkedFibration.{u}
    let p := MarkedSSet.coefficientProjection K Z
    let C := Over.mk (fst T I ≫ b)
    let q := lTopOverInitialProj.{u}
    ∀ (s t : Over.mk (𝟙 T) ⟶ (Over.pullback b).obj (Over.mk p)),
    let A := Over.mk b
    let U := MarkedSSet.sharpOver S
    let W := MarkedSSet.flat.obj K
    let u₀ : A ⟶ C := Over.homMk SSet.ι₀ (SSet.ι₀_fst_assoc _ _)
    let u₁ : A ⟶ C := Over.homMk SSet.ι₁ (SSet.ι₁_fst_assoc _ _)
    ∀ (F : MarkedSSet.diagramParameter (U.obj C) W ⟶ Z),
      MarkedSSet.diagramParameterMap (U.map u₀) (𝟙 W) ≫ F = actualSliceOppositeCoefficientFamily d s →
      MarkedSSet.diagramParameterMap (U.map u₁) (𝟙 W) ≫ F = actualSliceOppositeCoefficientFamily d t →
    let a := (actualSliceOppositeCoefficientFamily d s).left.hom
    let c := (actualSliceOppositeCoefficientFamily d t).left.hom
    let P := Over.mk (pullback.snd q a)
    let Q := Over.mk (pullback.snd q c)
    ∃ H : (T ⊗ K) ⊗ J ⟶ Z.left.obj,
      ((T ⊗ K) ◁ η) ≫ H = coefficientCylinderReindex T K I ≫ F.left.hom ∧
      let M := Over.mk (pullback.snd q H ≫ fst (T ⊗ K) J)
      ∃ (f : P ⟶ M) (g : Q ⟶ M), rightFibrations M.hom ∧
        RightFibrationPointwiseEquivalence f ∧ RightFibrationPointwiseEquivalence g ∧
        f.left ≫ pullback.fst q H = pullback.fst q a ∧
        g.left ≫ pullback.fst q H = pullback.fst q c ∧
        f.left ≫ pullback.snd q H = pullback.snd q a ≫ SSet.ι₀ ≫ (T ⊗ K) ◁ η ∧
        g.left ≫ pullback.snd q H = pullback.snd q c ≫ SSet.ι₁ ≫ (T ⊗ K) ◁ η := by
  intro I S K J η b Z p C q s t A U W u₀ u₁ F h₀ h₁ a c P Q
  obtain ⟨H, hH⟩ := exists_actualSliceBivariateEquivalenceCylinder d F
  let v₀ := η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let v₁ := η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let D := T ⊗ K
  let i (v : J _⦋0⦌) : D ⟶ D ⊗ J := lift (𝟙 D) (SSet.const v)
  have e₀ : (SSet.ι₀ (X := T) ▷ K) ≫ F.left.hom = a := by
    have h := congrArg (fun f ↦ f.left.hom) h₀
    change (((MarkedSSet.sharp.map (SSet.ι₀ (X := T))) ⊗ₘ 𝟙 (MarkedSSet.flat.obj K)) ≫ F.left).hom = a at h
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id] at h
    exact h
  have e₁ : (SSet.ι₁ (X := T) ▷ K) ≫ F.left.hom = c := by
    have h := congrArg (fun f ↦ f.left.hom) h₁
    change (((MarkedSSet.sharp.map (SSet.ι₁ (X := T))) ⊗ₘ 𝟙 (MarkedSSet.flat.obj K)) ≫ F.left).hom = c at h
    rw [MarkedSSet.comp_hom, MarkedSSet.tensorHom_hom, MarkedSSet.id_hom, tensorHom_id] at h
    exact h
  have hi₀ : i v₀ = SSet.ι₀ (X := D) ≫ D ◁ η := by
    simp [i, v₀, SSet.ι₀, lift_whiskerLeft, SSet.const_comp]
    rfl
  have hi₁ : i v₁ = SSet.ι₁ (X := D) ≫ D ◁ η := by
    simp [i, v₁, SSet.ι₁, lift_whiskerLeft, SSet.const_comp]
    rfl
  have hr₀ : SSet.ι₀ (X := D) ≫ coefficientCylinderReindex T K I = SSet.ι₀ (X := T) ▷ K := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [coefficientCylinderReindex, D, SSet.ι₀]
        exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (lift_fst _ _).symm)
      · simp [coefficientCylinderReindex, D, SSet.ι₀, SSet.comp_const]
    · simp [coefficientCylinderReindex, D, SSet.ι₀]
      exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (whiskerRight_snd _ _).symm)
  have hr₁ : SSet.ι₁ (X := D) ≫ coefficientCylinderReindex T K I = SSet.ι₁ (X := T) ▷ K := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [coefficientCylinderReindex, D, SSet.ι₁]
        exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (lift_fst _ _).symm)
      · simp [coefficientCylinderReindex, D, SSet.ι₁, SSet.comp_const]
    · simp [coefficientCylinderReindex, D, SSet.ι₁]
      exact (lift_fst_assoc _ _ _).trans ((Category.id_comp _).trans (whiskerRight_snd _ _).symm)
  have ha : i v₀ ≫ H = a := by
    rw [hi₀, Category.assoc, hH, ← Category.assoc, hr₀, e₀]
  have hc : i v₁ ≫ H = c := by
    rw [hi₁, Category.assoc, hH, ← Category.assoc, hr₁, e₁]
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : K.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : D.Quasicategory := HigherToposTheory.quasicategory_tensor T K
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  let M := Over.mk (pullback.snd q H ≫ fst D J)
  let Points (a c : D ⟶ Z.left.obj) : Prop :=
    ∃ (f : Over.mk (pullback.snd q a) ⟶ M) (g : Over.mk (pullback.snd q c) ⟶ M),
      rightFibrations M.hom ∧ RightFibrationPointwiseEquivalence f ∧ RightFibrationPointwiseEquivalence g ∧
        f.left ≫ pullback.fst q H = pullback.fst q a ∧ g.left ≫ pullback.fst q H = pullback.fst q c ∧
        f.left ≫ pullback.snd q H = pullback.snd q a ≫ i v₀ ∧
        g.left ≫ pullback.snd q H = pullback.snd q c ≫ i v₁
  have hs : Points (i v₀ ≫ H) (i v₁ ≫ H) := exists_rightFibrationCoherentEndpointSpan hq H v₀ v₁
  rw [ha, hc] at hs
  obtain ⟨f, g, hM, hf, hg, hfa, hgc, hf₀, hg₁⟩ := hs
  exact ⟨H, hH, f, g, hM, hf, hg, hfa, hgc,
    hf₀.trans (congrArg (fun e : D ⟶ D ⊗ J ↦ pullback.snd q a ≫ e) hi₀),
    hg₁.trans (congrArg (fun e : D ⟶ D ⊗ J ↦ pullback.snd q c ≫ e) hi₁)⟩

end
end HigherToposTheory.ToposShape
