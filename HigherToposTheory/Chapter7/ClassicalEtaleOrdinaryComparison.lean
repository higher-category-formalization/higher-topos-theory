module

public import HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
public import HigherToposTheory.Chapter7.SmallEtaleHypercompleteShape
public import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.ClassicalEtaleSmallOrdinaryInsertion

/-! Ordinary étale sections on finitely truncated Kan tests, HTT Example 7.1.6.9 (1), (3). -/

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- For a locally Noetherian scheme the classical pro-object evaluates on each
finitely truncated Kan complex as the lifted components of ordinary étale
sections of the constant object. Every coefficient class has a strict
representative, and every such representative gives the same commuting square. -/
public theorem exists_classicalProEvaluation_iso_ordinarySections
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    let F := (ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward
    ∃ e : ∀ (Y : KanCat.{u}) (_ : TruncatedTest Y),
        (classicalProEvaluation X).obj (toKanHomotopyCategory.obj Y.obj) ≅
          ULift.{u + 1} (spacesπ₀.obj (.mk (F.app (op ⦋0⦌) (spaces.ofKan Y)))),
      ∀ (Y Z : KanCat.{u}) (hY : TruncatedTest Y) (hZ : TruncatedTest Z)
        (a : toKanHomotopyCategory.obj Y.obj ⟶ toKanHomotopyCategory.obj Z.obj),
        (∃ f : Y ⟶ Z, toKanHomotopyCategory.map f.hom = a) ∧
        ∀ f : Y ⟶ Z, toKanHomotopyCategory.map f.hom = a →
          (classicalProEvaluation X).map a ≫ (e Z hZ).hom =
            (e Y hY).hom ≫ CategoryTheory.uliftFunctor.{u + 1, u}.map
              (spacesπ₀.map (homMk ((spacesEdgeOfHom f).map F))) := by
  intro F
  refine ⟨fun Y h ↦ (classicalSmallOrdinaryIso X).app (strictTestClass.obj ⟨Y, h⟩), ?_⟩
  intro Y Z hY hZ a
  let T := strictTestClass.obj ⟨Y, hY⟩
  let U := strictTestClass.obj ⟨Z, hZ⟩
  constructor
  · obtain ⟨f, hf⟩ := testClass_representative (show T ⟶ U from InducedCategory.homMk a)
    exact ⟨f.hom, congrArg includeHomTests.map hf⟩
  · intro f hf
    subst a
    let g : (⟨Y, hY⟩ : finiteKanTests.FullSubcategory) ⟶ ⟨Z, hZ⟩ := finiteKanTests.homMk f
    have h := (classicalSmallOrdinaryIso X).hom.naturality (strictTestClass.map g)
    rw [Functor.comp_map (smallOrdinaryOnClasses X), smallOrdinary_strict] at h
    exact h


end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
