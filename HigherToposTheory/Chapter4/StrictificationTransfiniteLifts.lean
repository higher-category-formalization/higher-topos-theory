module

public import HigherToposTheory.Chapter4.StrictificationFreeCellAttachment
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Transfinite extension of pointwise lifting problems

The iteration takes place in the ordinary slice over the chosen comparison
target. It uses the small family of actual component factorizations at each
successor and the colimit of the earlier strict diagrams at each limit.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe u v w

variable {I : Type u} [SmallCategory I]
  {A : Type v} [Category.{w} A] [ModelCategory A]
  [HasProducts.{u} A] [HasColimitsOfSize.{u,u} A]

private structure LiftStage {Y : I ⥤ A} (x : Over Y) where
  target : Over Y
  incl : x ⟶ target
  trivial : (projectiveFibrations I A).llp incl.left
  lifts : ExtendsTrivialCofibrationLifts incl.left target.hom

private noncomputable def liftStage {Y : I ⥤ A} (x : Over Y) : LiftStage x :=
  Classical.choice (by
    obtain ⟨H, i, p, fac, ht, _, hl⟩ := exists_extendTrivialCofibrationLifts x.hom
    exact ⟨⟨Over.mk p, Over.homMk i fac, ht, hl⟩⟩)

private noncomputable def liftSuccessor {G Y : I ⥤ A} (η : G ⟶ Y) :
    SmallObject.SuccStruct (Over Y) where
  X₀ := Over.mk η
  succ x := (liftStage x).target
  toSucc x := (liftStage x).incl

/-- For any small well-ordered index with no last stage, a transfinite
composition of strict free-cell attachments over `η` lifts each
componentwise trivial-cofibration square whose top map factors through a
stage. The whole inclusion is pointwise a trivial cofibration. -/
theorem exists_transfiniteLiftExtension {G Y : I ⥤ A} (η : G ⟶ Y) (J : Type u)
    [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J] :
    ∃ (H : I ⥤ A) (i : G ⟶ H) (p : H ⟶ Y)
      (T : (projectiveFibrations I A).llp.TransfiniteCompositionOfShape J i),
      i ≫ p = η ∧ (∀ j, trivialCofibrations A (i.app j)) ∧
      ∀ (m : J) (j : I) {D E : A} (g : D ⟶ E), trivialCofibrations A g →
        ∀ (a : D ⟶ (T.F.obj m).obj j) (b : E ⟶ Y.obj j),
          CommSq (a ≫ (T.incl.app m).app j) g (p.app j) b →
          ∃ l : E ⟶ H.obj j, g ≫ l = a ≫ (T.incl.app m).app j ∧ l ≫ p.app j = b := by
  let : HasColimitsOfSize.{u,u} (Over Y) := ⟨fun _ _ ↦ inferInstance⟩
  let : PreservesWellOrderContinuousOfShape J (Over.forget Y) := ⟨fun _ _ ↦ inferInstance⟩
  let Φ := liftSuccessor η
  let i := Φ.ιIteration J
  let P := (projectiveFibrations I A).llp
  have hP : Φ.prop ≤ P.inverseImage (Over.forget Y) := by
    intro X Z f hf
    obtain ⟨x, hx⟩ := (ofHoms_iff _ f).1 hf
    have he : Arrow.mk f.left = Arrow.mk (Φ.toSucc x).left :=
      congrArg (fun a : Arrow (Over Y) ↦ Arrow.mk a.hom.left) hx
    change P f.left
    rw [← P.arrow_mk_mem_toSet_iff, he, P.arrow_mk_mem_toSet_iff]
    exact (liftStage x).trivial
  let T : P.TransfiniteCompositionOfShape J i.left :=
    ((Φ.transfiniteCompositionOfShapeιIteration J).ofLE hP).map
  have hi : P i.left := P.transfiniteCompositionsOfShape_le J i.left (T.mem i.left)
  refine ⟨(Φ.iteration J).left, i.left, (Φ.iteration J).hom, T, Over.w i,
    trivialCofibrations_app_of_projectiveFibrations_llp hi, ?_⟩
  intro m j D E g hg a b sq
  let x := (Φ.iterationFunctor J).obj m
  have hT : T.incl.app m = (colimit.ι (Φ.iterationFunctor J) m).left :=
    Category.comp_id _
  rw [hT] at sq ⊢
  change D ⟶ x.left.obj j at a
  let leg : x.left.obj j ⟶ (Φ.iteration J).left.obj j :=
    (colimit.ι (Φ.iterationFunctor J) m).left.app j
  change CommSq (a ≫ leg) g ((Φ.iteration J).hom.app j) b at sq
  change ∃ l : E ⟶ (Φ.iteration J).left.obj j,
    g ≫ l = a ≫ leg ∧ l ≫ (Φ.iteration J).hom.app j = b
  let k : (liftStage x).target ⟶ Φ.iteration J :=
    (Φ.iterationFunctorObjSuccIso m (not_isMax m)).inv ≫
      colimit.ι (Φ.iterationFunctor J) (Order.succ m)
  have hleg : (liftStage x).incl ≫ k = colimit.ι (Φ.iterationFunctor J) m := by
    change Φ.toSucc x ≫ ((Φ.iterationFunctorObjSuccIso m (not_isMax m)).inv ≫
      colimit.ι (Φ.iterationFunctor J) (Order.succ m)) = _
    rw [← Category.assoc, ← Φ.iterationFunctor_map_succ m (not_isMax m), colimit.w]
  have hlegApp := congrArg (fun f ↦ f.left.app j) hleg
  change (liftStage x).incl.left.app j ≫ k.left.app j = leg at hlegApp
  have htarget := congrArg (fun f ↦ f.app j) (Over.w k)
  change k.left.app j ≫ (Φ.iteration J).hom.app j = (liftStage x).target.hom.app j at htarget
  have hm := congrArg (fun f ↦ f.app j) (Over.w (colimit.ι (Φ.iterationFunctor J) m))
  change leg ≫ (Φ.iteration J).hom.app j = x.hom.app j at hm
  have sq₀ : CommSq a g (((liftStage x).incl.left ≫ (liftStage x).target.hom).app j) b := ⟨by
    rw [Over.w, ← hm, ← Category.assoc]
    exact sq.w⟩
  obtain ⟨l, hl, hr⟩ := (liftStage x).lifts j g hg a b sq₀
  exact ⟨l ≫ k.left.app j, by rw [← Category.assoc, hl, Category.assoc, hlegApp],
    by rw [Category.assoc, htarget, hr]⟩

/-- Given an ambient trivial-cofibration factor of a component of the final
comparison, each bounded family of stages has a single section through that
factor over the same target. The section agrees with the colimit inclusions
throughout the bounded family. -/
theorem exists_transfiniteLiftExtension_stageRetractions {G Y : I ⥤ A} (η : G ⟶ Y)
    (J : Type u) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J] :
    ∃ (H : I ⥤ A) (i : G ⟶ H) (p : H ⟶ Y)
      (T : (projectiveFibrations I A).llp.TransfiniteCompositionOfShape J i),
      i ≫ p = η ∧ (∀ j, trivialCofibrations A (i.app j)) ∧
      ∀ (j : I) {E : A} (g : H.obj j ⟶ E), trivialCofibrations A g →
        ∀ (q : E ⟶ Y.obj j), g ≫ q = p.app j → ∀ m : J,
          ∃ l : E ⟶ H.obj j, l ≫ p.app j = q ∧
            ∀ n ≤ m, (T.incl.app n).app j ≫ g ≫ l = (T.incl.app n).app j := by
  obtain ⟨H, i, p, T, fac, hi, hLift⟩ := exists_transfiniteLiftExtension η J
  refine ⟨H, i, p, T, fac, hi, ?_⟩
  intro j E g hg q hq m
  let leg := (T.incl.app m).app j
  have hTail : (projectiveFibrations I A).llp (T.incl.app m) :=
    (projectiveFibrations I A).llp.transfiniteCompositionsOfShape_le (Set.Ici m)
      (T.incl.app m) ((T.ici m).mem _)
  have hc := (trivialCofibrations A).comp_mem leg g
    (trivialCofibrations_app_of_projectiveFibrations_llp hTail j) hg
  have sq : CommSq (𝟙 _ ≫ leg) (leg ≫ g) (p.app j) q :=
    ⟨by rw [Category.id_comp, Category.assoc, hq]⟩
  obtain ⟨l, hl, hr⟩ := hLift m j (leg ≫ g) hc (𝟙 _) q sq
  have hm : leg ≫ g ≫ l = leg := by rw [← Category.assoc, hl, Category.id_comp]
  refine ⟨l, hr, fun n hnm ↦ ?_⟩
  have hn := NatTrans.congr_app (T.incl.naturality (homOfLE hnm)) j
  change (T.F.map (homOfLE hnm)).app j ≫ leg = (T.incl.app n).app j ≫ 𝟙 _ at hn
  rw [Category.comp_id] at hn
  rw [← hn, Category.assoc, hm]

end HigherToposTheory
