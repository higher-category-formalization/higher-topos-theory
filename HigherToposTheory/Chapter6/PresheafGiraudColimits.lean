module

public import HigherToposTheory.Chapter5.PresheafSmallLimits
public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.PointedMappingFibration
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.PrintedRepresentableArrowColimits
import LeanFormalizations.Quasicategories.FilteredUniverse

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresheafAmbient

open IndAmbient

private theorem small_in_printed_ambient (K : SSet.{max (u+1) w}) [FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u+1} K :=
  fun d ↦ _root_.small_lift.{_,u+1,u} (K.obj d)

/-- The ambient presheaves have colimits at the original shape bound. -/
theorem admitsSmallColimits (A : SSet.{u}) :
    AdmitsSmallColimits.{u} (presheaves.{u,w} A) :=
  AdmitsSmallColimits.ulift (D := printedPresheaves A) (fun d ↦ exists_colimitDiagram_functorSpaces d)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_baseInclusion_iff_iso {K J C E : SSet.{v}}
    (e : J ≅ K) (p : E ⟶ C) (q : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p q) (simplicialRightConeDiagram.app K)) ↔
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p (simplicialRightConeFunctor.map e.hom ≫ q))
        (simplicialRightConeDiagram.app J)) := by
  let r := simplicialRightConeFunctor.mapIso e
  let F := Over.pullback p
  let a := simplicialRightConeDiagram.app J
  let b := simplicialRightConeDiagram.app K
  have h : e.hom ≫ b = a ≫ r.hom := simplicialRightConeDiagram.naturality e.hom
  let top : Over.mk (a ≫ r.hom ≫ q) ⟶ Over.mk (r.hom ≫ q) := Over.homMk a rfl
  let bottom : Over.mk (b ≫ q) ⟶ Over.mk q := Over.homMk b rfl
  let left : Over.mk (a ≫ r.hom ≫ q) ≅ Over.mk (b ≫ q) :=
    Over.isoMk e (by
      change e.hom ≫ b ≫ q = (a ≫ r.hom) ≫ q
      rw [← Category.assoc, h])
  let right : Over.mk (r.hom ≫ q) ≅ Over.mk q := Over.isoMk r rfl
  have hs : left.hom ≫ bottom = top ≫ right.hom := Over.OverMorphism.ext h
  have hsF := congrArg (fun f : Over.mk (a ≫ r.hom ≫ q) ⟶ Over.mk q ↦ (F.map f).left) hs
  simp only [Functor.map_comp, Over.comp_left] at hsF
  let : IsIso (F.map left.hom).left := inferInstance
  let : IsIso (F.map right.hom).left := inferInstance
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p q) b) ↔
    simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p (r.hom ≫ q)) a)
  rw [geometric_rightConePullbackBaseInclusion_iff p q,
    geometric_rightConePullbackBaseInclusion_iff p (r.hom ≫ q)]
  change simplicialGeometricWeakEquivalences (F.map bottom).left ↔
    simplicialGeometricWeakEquivalences (F.map top).left
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (F.map left.hom).left,
    hsF, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
/-- Ambient Yoneda vertices remain completely compact at the original shape
bound. The test is on the literal ambient cone and fixed-source projection. -/
theorem isCompletelyCompact_yoneda (A : SSet.{u})
    (a : (ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A)) _⦋0⦌) :
    IsCompletelyCompact.{u,max (u+1) w} ((yoneda.{u,w} A).app (op ⦋0⦌) a) := by
  obtain ⟨⟨a⟩, rfl⟩ := ULift.up_surjective a
  intro K hK c hc
  let : FunctorToTypes.Small.{u+1} K := small_in_printed_ambient K
  let J := FunctorToTypes.shrink.{u+1} K
  let e := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective (f := fun x ↦ e.hom.app n (ULift.up x))
      ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let q := descendCone.{u+1,w} (simplicialRightConeFunctor.map e.hom ≫ c)
  have hLift : liftCone.{u+1,w} q = simplicialRightConeFunctor.map e.hom ≫ c :=
    liftCone_descendCone _
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_liftCone_iff.{u+1,w} q).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc)
  let y := printedYonedaVertex a
  let y' : (presheaves.{u,w} A) _⦋0⦌ := ULift.up y
  let p := fixedSourceArrowsTarget y'
  change simplicialGeometricWeakEquivalences
    (pullback.fst (pullback.snd p c) (simplicialRightConeDiagram.app K))
  apply (geometric_baseInclusion_iff_iso e p c).2
  have he := congrArg (fun t : simplicialRightCone (lift.{u+1,w}.obj J) ⟶ presheaves.{u,w} A ↦
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd p t) (simplicialRightConeDiagram.app _))) hLift
  apply he.mp
  exact geometric_pullback_liftCone (fixedSourceArrowsTarget y) q p
    (liftFixedSourceIso.{u+1,w} y) (liftFixedSourceIso_target.{u+1,w} y)
    (isCompletelyCompact_printedYonedaVertex a q hq)

end HigherToposTheory.PresheafAmbient
