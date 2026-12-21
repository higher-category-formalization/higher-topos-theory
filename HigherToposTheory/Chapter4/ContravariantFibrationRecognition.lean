module

public import HigherToposTheory.Chapter2.ContravariantSimplicialModel
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Contravariant fibrations between right fibrations

[HTT Corollary 2.2.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=104).
An extension into the source right fibration over the base can first be
chosen without its prescribed projection to the target. A relative homotopy
in the target adjusts the projection. Right lifting at the terminal endpoint
then gives the strict lift in the original square.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

/-- Two extensions into a right fibration of a map across a monomorphic contravariant
equivalence are joined by a cylinder fixed over the source and over the base. -/
private theorem exists_relativeCylinder_of_contravariantHEquivalence
    {A B Y : Over S} (j : A ⟶ B) (hj : contravariantCofibrations S j)
    (hw : contravariantHEquivalences S j) (hq : rightFibrations Y.hom)
    (b₀ b₁ : B ⟶ Y) (hb : j ≫ b₀ = j ≫ b₁) :
    ∃ H : B.left ⊗ Δ[1] ⟶ Y.left,
      ι₀ ≫ H = b₀.left ∧ ι₁ ≫ H = b₁.left ∧
      (j.left ▷ Δ[1]) ≫ H = fst A.left Δ[1] ≫ (j ≫ b₀).left ∧
      H ≫ Y.hom = fst B.left Δ[1] ≫ B.hom := by
  let g := (boundary.{u} 1).ι
  let P := sliceTensorPushoutSquare j g
  let ends := boundaryOneFamily b₀.left b₁.left
  let side := fst A.left Δ[1] ≫ (j ≫ b₀).left
  have compatible : (j.left ▷ (∂Δ[1] : SSet.{u})) ≫ ends = (A.left ◁ g) ≫ side := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, e⟩
    let v : Fin 2 := (stdSimplex.asOrderHom e.1) 0
    have hv : e = boundaryEndpointSimplex v := boundaryOne_is_endpoint e
    change ends.app d (j.left.app d a, e) = (j ≫ b₀).left.app d a
    rw [hv, boundaryOneFamily_app_endpoint]
    split
    · rfl
    · exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg Over.Hom.left hb) d) a).symm
  let top := P.isPushout.desc ends side compatible
  have ht : top ≫ Y.hom = P.ι ≫ ((sliceSimplicialTensor S Δ[1]).obj B).hom := by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc P.inl, P.inl_ι]
      change ends ≫ Y.hom = (B.left ◁ g) ≫ fst B.left Δ[1] ≫ B.hom
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, e⟩
      let v : Fin 2 := (stdSimplex.asOrderHom e.1) 0
      have hv : e = boundaryEndpointSimplex v := boundaryOne_is_endpoint e
      change Y.hom.app d (ends.app d (a, e)) = B.hom.app d a
      rw [hv, boundaryOneFamily_app_endpoint]
      split
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app b₀.w d) a
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app b₁.w d) a
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc P.inr, P.inr_ι]
      change side ≫ Y.hom = (j.left ▷ Δ[1]) ≫ fst B.left Δ[1] ≫ B.hom
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, Over.w]
      rw [j.w]
  let pp := sliceSimplicialPushoutProduct j g
  obtain ⟨hp, he⟩ := contravariantCofibrations_sliceSimplicialPushoutProduct j g hj inferInstance
  let : Mono pp.left := (contravariantCofibrations_iff pp).1 hp
  obtain ⟨L, hL⟩ :=
    extends_into_rightFibration_of_contravariantHEquivalence pp (he (Or.inl hw)) hq (Over.homMk top ht)
  let H := L.left
  have eq : P.ι ≫ H = top := congrArg Over.Hom.left hL
  have he : (B.left ◁ g) ≫ H = ends := by
    change ((curriedTensor SSet.{u}).obj B.left).map g ≫ H = ends
    rw [← P.inl_ι, Category.assoc, eq, P.isPushout.inl_desc]
  refine ⟨H, ?_, ?_, ?_, L.w⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun e : B.left ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y.left ↦
      e.app d (a, boundaryEndpointSimplex 0)) he).trans
      (boundaryOneFamily_app_endpoint _ _ 0 a)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun e : B.left ⊗ (∂Δ[1] : SSet.{u}) ⟶ Y.left ↦
      e.app d (a, boundaryEndpointSimplex 1)) he).trans
      (boundaryOneFamily_app_endpoint _ _ 1 a)
  · change ((curriedTensor SSet.{u}).map j.left).app Δ[1] ≫ H = side
    rw [← P.inr_ι, Category.assoc, eq, P.isPushout.inr_desc]

private theorem terminalEndpoint_whisker (B : SSet.{u}) :
    B ◁ stdSimplex.δ (0 : Fin 2) = fst B Δ[0] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- The terminal lift of a relative base cylinder extends across its original mono boundary. -/
private theorem exists_relativeLift_from_terminal
    {A B X Y : SSet.{u}} {j : A ⟶ B} [Mono j] {f : X ⟶ Y}
    (hf : rightFibrations f) (a : A ⟶ X) (l : B ⟶ X) (b : B ⟶ Y)
    (H : B ⊗ Δ[1] ⟶ Y) (hl : j ≫ l = a)
    (h₀ : ι₀ ≫ H = b) (h₁ : ι₁ ≫ H = l ≫ f)
    (hA : (j ▷ Δ[1]) ≫ H = fst A Δ[1] ≫ a ≫ f) :
    ∃ k : B ⟶ X, j ≫ k = a ∧ k ≫ f = b := by
  let g := stdSimplex.δ (0 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j g
  let top := P.isPushout.desc (fst B Δ[0] ≫ l) (fst A Δ[1] ≫ a) (by
    change (j ▷ Δ[0]) ≫ fst B Δ[0] ≫ l = (A ◁ g) ≫ fst A Δ[1] ≫ a
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc, hl])
  let sq : CommSq top P.ι f H := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc P.inl, P.inl_ι]
      change (fst B Δ[0] ≫ l) ≫ f = (B ◁ g) ≫ H
      rw [terminalEndpoint_whisker, Category.assoc (fst B Δ[0]) ι₁ H, h₁, Category.assoc]
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc P.inr, P.inr_ι]
      change (fst A Δ[1] ≫ a) ≫ f = (j ▷ Δ[1]) ≫ H
      rw [hA, Category.assoc]⟩
  have hP : rightAnodyneExtensions P.ι :=
    rightAnodyneExtensions_cartesianPushoutProduct rightAnodyneExtensions_terminalEndpoint P
  obtain ⟨E⟩ := ((hP _ hf).sq_hasLift sq).exists_lift
  have hside : (j ▷ Δ[1]) ≫ E.l = fst A Δ[1] ≫ a := by
    change ((curriedTensor SSet.{u}).map j).app Δ[1] ≫ E.l = _
    rw [← P.inr_ι, Category.assoc, E.fac_left, P.isPushout.inr_desc]
  exact ⟨ι₀ ≫ E.l, by rw [← ι₀_comp_assoc, hside, ι₀_fst_assoc],
    by rw [Category.assoc, E.fac_right, h₀]⟩

open HomotopicalAlgebra in
/-- HTT Corollary 2.2.3.14. Between right fibrations, the contravariant
model fibrations are precisely the maps whose underlying map is a right fibration. -/
theorem contravariantHFibrations_iff_rightFibrations {X Y : Over S}
    (p : X ⟶ Y) (hX : rightFibrations X.hom) (hY : rightFibrations Y.hom) :
    contravariantHFibrations S p ↔ rightFibrations p.left := by
  constructor
  · intro hp
    exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_of_contravariantHFibrations hp)
  · intro hp
    obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
    let := M
    rw [← hF, ← rlp_eq_of_wfs (trivialCofibrations (Over S)) (fibrations (Over S))]
    intro A B j hj
    rw [trivialCofibrations, hC, hW] at hj
    let : Mono j.left := (contravariantCofibrations_iff j).1 hj.1
    apply HasLiftingProperty.mk
    intro a b sq
    obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence j hj.2 hX a
    have hb : j ≫ b = j ≫ (l ≫ p) := by rw [← sq.w, ← Category.assoc, hl]
    obtain ⟨H, h₀, h₁, hA, _⟩ :=
      exists_relativeCylinder_of_contravariantHEquivalence j hj.1 hj.2 hY b (l ≫ p) hb
    have hA' : (j.left ▷ Δ[1]) ≫ H = fst A.left Δ[1] ≫ a.left ≫ p.left := by
      rw [hA, ← sq.w, Over.comp_left]
    obtain ⟨k, hk, kp⟩ := exists_relativeLift_from_terminal hp a.left l.left b.left H
      (congrArg Over.Hom.left hl) h₀ h₁ hA'
    have kS : k ≫ X.hom = B.hom := by rw [← p.w, ← Category.assoc, kp, b.w]
    exact ⟨⟨Over.homMk k kS, Over.OverMorphism.ext hk, Over.OverMorphism.ext kp⟩⟩

end

end HigherToposTheory
