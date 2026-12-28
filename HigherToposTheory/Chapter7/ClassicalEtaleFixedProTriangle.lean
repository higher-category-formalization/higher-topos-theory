module

import all HigherToposTheory.Chapter7.ClassicalEtaleFixedShapeComponents

/-! Ordinary shape and the classical pro-object at the same joint test colimit. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false


variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev ordinaryTestComponents := fixedTestComponents X (fixedOrdinaryIso X)
private abbrev postnikovTestComponents := fixedTestComponents X (fixedPostnikovIso X)

private abbrev ordinaryColimitIso := fixedTestComparison X (fixedOrdinaryIso X)
private abbrev postnikovColimitIso := fixedTestComparison X (fixedPostnikovIso X)

private def ordinaryPostnikovComponents :
    ordinaryTestComponents X ≅ postnikovTestComponents X :=
  NatIso.ofComponents (testValueIso (liftedOrdinaryToPostnikov X))
    (fun f ↦ testValueIso_natural (liftedOrdinaryToPostnikov X) f)

private theorem ordinaryComponents_triangle :
    ordinaryPostnikovComponents X ≪≫ postnikovColimitIso X = ordinaryColimitIso X := by
  apply Iso.ext
  ext Y : 2
  change spacesπ₀.map (stageValueHom (liftedOrdinaryToPostnikov X).hom (testPoint Y)) ≫
      spacesπ₀.map (stageValueHom (fixedPostnikovIso X).hom (testPoint Y)) =
    spacesπ₀.map (stageValueHom ((liftedOrdinaryToPostnikov X).hom ≫
      (fixedPostnikovIso X).hom) (testPoint Y))
  rw [stageValueHom_comp, spacesπ₀.map_comp]

private def classicalProOrdinaryIso :
    finiteKanTests.{u}.ι ⋙ kanTestToHomotopy ⋙ classicalProEvaluation X ≅ ordinaryTestComponents X :=
  classicalProColimitIso X ≪≫ (ordinaryColimitIso X).symm

private theorem classicalProOrdinary_triangle :
    classicalProOrdinaryIso X ≪≫ ordinaryColimitIso X = classicalProColimitIso X := by
  simp [classicalProOrdinaryIso]

private theorem classicalProPostnikov_triangle :
    classicalProOrdinaryIso X ≪≫ ordinaryPostnikovComponents X ≪≫ postnikovColimitIso X =
      classicalProColimitIso X := by
  rw [ordinaryComponents_triangle, classicalProOrdinary_triangle]

private theorem classicalProOrdinary_strict {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    (classicalProEvaluation X).map (kanTestToHomotopy.map f.hom) ≫ (classicalProOrdinaryIso X).hom.app Z =
      (classicalProOrdinaryIso X).hom.app Y ≫ testAction (liftTests (ordinaryEtaleTests X)) f :=
  (classicalProOrdinaryIso X).hom.naturality f

private theorem ordinaryPostnikov_strict {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    testAction (liftTests (ordinaryEtaleTests X)) f ≫ (ordinaryPostnikovComponents X).hom.app Z =
      (ordinaryPostnikovComponents X).hom.app Y ≫ testAction (liftTests (coherentPostnikovTests X)) f :=
  (ordinaryPostnikovComponents X).hom.naturality f

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
