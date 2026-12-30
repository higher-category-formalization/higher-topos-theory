module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Free cell attachments over an ordinary diagram

A family of pointwise attaching squares extends to a single pushout in the
ordinary functor category. Its equations are natural by construction.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe u v w

variable {I : Type u} [SmallCategory I]
  {A : Type v} [Category.{w} A] [ModelCategory A]
  [HasProducts.{u} A]

/-- A lift against every projective fibration tests trivial cofibrations
on all components. Cofree evaluation turns an ambient fibration into a
pointwise fibration by taking a product of its copies. -/
theorem trivialCofibrations_app_of_projectiveFibrations_llp
    {G H : I ⥤ A} {i : G ⟶ H} (hi : (projectiveFibrations I A).llp i) :
    ∀ j, trivialCofibrations A (i.app j) := by
  intro j
  rw [← fibrations_llp]
  intro U V f hf
  apply ((evaluationAdjunctionLeft A j).hasLiftingProperty_iff i f).2
  apply hi
  intro k
  rw [← trivialCofibrations_rlp]
  intro X X' s hs
  change HasLiftingProperty s (Limits.Pi.lift (fun t : k ⟶ j ↦ Limits.Pi.π _ t ≫ f))
  have he : Limits.Pi.lift (fun t : k ⟶ j ↦ Limits.Pi.π _ t ≫ f) =
      Limits.Pi.map (fun _ : k ⟶ j ↦ f) := Limits.Pi.hom_ext _ _ (by simp)
  rw [he]
  let : ∀ _ : k ⟶ j, HasLiftingProperty s f :=
    fun _ ↦ hasLiftingProperty_of_wfs _ _ hs hf
  infer_instance

variable [HasColimitsOfSize.{u,u} A]

/-- Attach a small family of actual trivial cofibrations over a strict
comparison `η`. The resulting inclusion is a projective trivial cofibration
in the sense of the ordinary lifting classes, and is pointwise trivial. -/
theorem exists_attachFreeTrivialCofibrations
    {G Y : I ⥤ A} (η : G ⟶ Y)
    {K : Type u} (index : K → I) {D E : K → A}
    (cell : ∀ k, D k ⟶ E k) (hc : ∀ k, trivialCofibrations A (cell k))
    (attach : ∀ k, D k ⟶ G.obj (index k)) (over : ∀ k, E k ⟶ Y.obj (index k))
    (comm : ∀ k, cell k ≫ over k = attach k ≫ η.app (index k)) :
    ∃ (H : I ⥤ A) (i : G ⟶ H) (p : H ⟶ Y)
      (lift : ∀ k, E k ⟶ H.obj (index k)),
      i ≫ p = η ∧ (projectiveFibrations I A).llp i ∧
      (∀ j, trivialCofibrations A (i.app j)) ∧
      ∀ k, cell k ≫ lift k = attach k ≫ i.app (index k) ∧
        lift k ≫ p.app (index k) = over k := by
  let F k := evaluationLeftAdjoint A (index k)
  let adj k := evaluationAdjunctionRight A (index k)
  let g (k : K) := (F k).map (cell k)
  let a k := ((adj k).homEquiv (D k) G).symm (attach k)
  let b k := ((adj k).homEquiv (E k) Y).symm (over k)
  have h k : g k ≫ b k = a k ≫ η := by
    apply ((adj k).homEquiv (D k) Y).injective
    change ((adj k).homEquiv (D k) Y) ((F k).map (cell k) ≫ b k) = _
    rw [(adj k).homEquiv_naturality_left, (adj k).homEquiv_naturality_right]
    simp only [a, b, Equiv.apply_symm_apply]
    exact comm k
  let attachingMap := Limits.Sigma.desc a
  let overMap := Limits.Sigma.desc b
  let freeMap := Limits.Sigma.map g
  have commSquare : attachingMap ≫ η = freeMap ≫ overMap := by
    apply Limits.Sigma.hom_ext
    intro k
    simpa only [attachingMap, overMap, freeMap, Limits.Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc] using (h k).symm
  let H := pushout attachingMap freeMap
  let i := pushout.inl attachingMap freeMap
  let d := pushout.inr attachingMap freeMap
  let p := pushout.desc η overMap commSquare
  let lift (k : K) := (adj k).homEquiv (E k) H (Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ d)
  have hg : (projectiveFibrations I A).llp freeMap := by
    intro P Q q hq
    let : ∀ k, HasLiftingProperty (g k) q := fun k ↦
      ((adj k).hasLiftingProperty_iff (cell k) q).2
        (hasLiftingProperty_of_wfs _ _ (hc k) (hq (index k)))
    change HasLiftingProperty (Limits.Sigma.map g) q
    infer_instance
  have hi : (projectiveFibrations I A).llp i :=
    ((projectiveFibrations I A).llp).of_isPushout (IsPushout.of_hasPushout attachingMap freeMap) hg
  refine ⟨H, i, p, lift, pushout.inl_desc _ _ _, hi, trivialCofibrations_app_of_projectiveFibrations_llp hi, fun k ↦ ⟨?_, ?_⟩⟩
  · have he : g k ≫ Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ d = a k ≫ i := by
      change g k ≫ Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ pushout.inr attachingMap freeMap = a k ≫ pushout.inl attachingMap freeMap
      rw [← Limits.Sigma.ι_map_assoc, ← pushout.condition, Limits.Sigma.ι_comp_desc_assoc]
    change cell k ≫ ((adj k).homEquiv (E k) H)
      (Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ d) = _
    rw [← (adj k).homEquiv_naturality_left, he, (adj k).homEquiv_naturality_right]
    simp only [a, Equiv.apply_symm_apply]
    rfl
  · have he : (Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ d) ≫ p = b k := by
      change (Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ pushout.inr attachingMap freeMap) ≫
        pushout.desc η overMap commSquare = b k
      rw [Category.assoc, pushout.inr_desc]
      exact Limits.Sigma.ι_comp_desc b k
    change ((adj k).homEquiv (E k) H) (Limits.Sigma.ι (fun k ↦ (F k).obj (E k)) k ≫ d) ≫
      ((evaluation I A).obj (index k)).map p = _
    rw [← (adj k).homEquiv_naturality_right, he]
    exact ((adj k).homEquiv (E k) Y).apply_symm_apply _

/-- The comparison `i ≫ p` lifts every componentwise trivial-cofibration
square after its top map is composed with `i`. -/
@[expose] def ExtendsTrivialCofibrationLifts {G H Y : I ⥤ A} (i : G ⟶ H) (p : H ⟶ Y) : Prop :=
  ∀ (j : I) {D E : A} (g : D ⟶ E), trivialCofibrations A g →
    ∀ (a : D ⟶ G.obj j) (b : E ⟶ Y.obj j), CommSq a g ((i ≫ p).app j) b →
      ∃ l : E ⟶ H.obj j, g ≫ l = a ≫ i.app j ∧ l ≫ p.app j = b

/-- One ambient factorization per object suffices to solve, at the next
stage, every componentwise lifting problem against the old comparison.
The pushout assembles these choices into a strict natural transformation. -/
theorem exists_extendTrivialCofibrationLifts {G Y : I ⥤ A} (η : G ⟶ Y) :
    ∃ (H : I ⥤ A) (i : G ⟶ H) (p : H ⟶ Y),
      i ≫ p = η ∧ (projectiveFibrations I A).llp i ∧
      (∀ j, trivialCofibrations A (i.app j)) ∧ ExtendsTrivialCofibrationLifts i p := by
  let d (j : I) := factorizationData (trivialCofibrations A) (fibrations A) (η.app j)
  obtain ⟨H, i, p, k, fac, hi, hTC, hk⟩ :=
    exists_attachFreeTrivialCofibrations η (fun j : I ↦ j) (fun j ↦ (d j).i)
      (fun j ↦ (d j).hi) (fun _ ↦ 𝟙 _) (fun j ↦ (d j).p)
      (fun j ↦ (d j).fac.trans (Category.id_comp _).symm)
  refine ⟨H, i, p, fac, hi, hTC, ?_⟩
  intro j D E g hg a b sq
  have comm : a ≫ η.app j = g ≫ b := by
    have h := sq.w
    rwa [fac] at h
  let sq' : CommSq (a ≫ (d j).i) g (d j).p b :=
    ⟨by rw [Category.assoc, (d j).fac, comm]⟩
  let := hasLiftingProperty_of_wfs _ _ hg (d j).hp
  refine ⟨sq'.lift ≫ k j, ?_, ?_⟩
  · calc
      g ≫ (sq'.lift ≫ k j) = a ≫ (d j).i ≫ k j := by
        rw [← Category.assoc, sq'.fac_left, Category.assoc]
      _ = a ≫ i.app j := by rw [(hk j).1, Category.id_comp]
  · rw [Category.assoc, (hk j).2, sq'.fac_right]

end HigherToposTheory
