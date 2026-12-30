module
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SliceGraph
import all HigherToposTheory.Chapter6.SliceCounitSquares
open CategoryTheory MonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open SliceClassification EtaleSliceFunctor EtaleTransition

/-! HTT 6.3.5.13 (b″), p. 625. The shift square follows Keima Akasaka
(@Yonoha), Hub #4060 comment 8021263839, §1. In the strict model of
6.3.5.8 we use the given lift of the unit, including its entire homotopy. -/

/-- Naturality for the lifted unit and the specified slice counit.
The equality over the slice identifies the square on every moving edge. -/
private theorem cartUnit {X : SSet.{u + 1}} {U : X _⦋0⦌}
    [X.Quasicategory] [(sliceOver U).Quasicategory]
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
    (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage) (hη : η.IsUnit)
    (c : SSet.Homotopy (π.inverseImage ≫ sliceProj U) (𝟙 X))
    (hc : natTransHom c = hη.counit) :
    (∀ {M : SSet.{u + 1}} {i : X ⟶ M} {t : M ⟶ sliceOver U} (_ht : trivialKanFibrations t)
    (η' : AdjunctionUnitTransformation (t ≫ sliceProj U) i)
    (_hη' : η'.h ≫ t = (t ▷ Δ[1]) ≫ η.h),
    ∀ {a b : M _⦋0⦌} (e : Edge a b),
      IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫ η'.h)) ∧
    (∀ {x y : X _⦋0⦌} (e : Edge x y),
      IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫ c.h)) := by
  have hb (V : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌) : Function.Bijective
      fun g : HomotopyCategory.mk V ⟶ HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge c x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) V) ⟶ HomotopyCategory.mk x) := by
    let adj := ordinaryAdjunction η hη
    refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ ?_))
      (adj.homEquiv (HomotopyCategory.mk V) (HomotopyCategory.mk x)).symm.bijective
    exact (congrArg ((mapHomotopyCategory (sliceProj U)).map g ≫ ·)
      (counit_app η hη c hc x)).trans (Adjunction.homEquiv_counit adj
        (HomotopyCategory.mk V) (HomotopyCategory.mk x) g).symm
  have hX := π.targetTopos.connectivityAmbient
  constructor
  · intro M i t ht η' hη' a b e
    have hr := isRightFibration_of_trivialKanFibrations ht
    let : InnerFibration t :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge t).1 hr).1.innerFibration
    let : M.Quasicategory := quasicategory_of_innerFibration t
    rw [isPullbackSquare_iff_comp_rightFibration hr,
      Category.assoc, hη', ← Category.assoc, ← comp_whiskerRight]
    have h := isPullbackSquare_unit U η c hX.isCartesianFibration hX.exists_isFinal
      (fun V ↦ (sliceUnitGraph η hη c hc V).1) hb (e.map t)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp] at h
    exact h
  · exact fun e ↦ isPullbackSquare_counit_naturality U c hX.isCartesianFibration
      hX.exists_isFinal hb e

end HigherToposTheory.ShiftSection
