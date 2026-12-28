module

public import HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import all HigherToposTheory.Chapter7.ClassicalEtaleRepresentedTests
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! Coefficient edges and original radial legs for the ordinary classical evaluation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality

universe u

noncomputable section

variable (X : Scheme.{u})

public abbrev TruncatedTest (Y : KanCat.{u}) :=
  ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)

private abbrev boundedTestClass (Y : KanCat.{u}) :=
  HomotopyCategory.mk
    ((boundedMappingFunctor (topology X) (⊤_ (Site X))).app (op ⦋0⦌) (spaces.ofKan Y))

private def postnikovTestValueIso (Y : KanCat.{u}) (h : TruncatedTest Y) :
    boundedPostnikovWeakTest X Y h ≅ ULift.{u + 1} (spacesπ₀.obj (boundedTestClass X Y)) :=
  eqToIso (congrArg (fun v ↦ ULift.{u + 1} (spacesπ₀.obj (HomotopyCategory.mk v)))
    (boundedPostnikovTestValue_eq X (testVertex Y h)))

/-- The literal bounded test map is induced by the original coefficient edge
under the bounded mapping functor and passage to components. -/
public def postnikovWeakTestMap {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    boundedPostnikovWeakTest X Y hy ⟶ boundedPostnikovWeakTest X Z hz :=
  (postnikovTestValueIso X Y hy).hom ≫
    liftTestTypes.map (spacesπ₀.map (SSet.HomotopyCategory.homMk
      ((spacesEdgeOfHom f).map (boundedMappingFunctor (topology X) (⊤_ (Site X)))))) ≫
    (postnikovTestValueIso X Z hz).inv

public abbrev connectedPostnikovRadial [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : TruncatedTest Y) (a : (OriginalIndex X)ᵒᵖ) :=
  liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
    (connectedEtaleColimitIsoPostnikov X Y h).hom

set_option backward.isDefEq.respectTransparency false in
/-- The remaining coefficient square for the literal Postnikov comparison is
equivalent to its restriction along the original connected affine radial legs. -/
public theorem actualPostnikov_naturality_iff_radial [IsLocallyNoetherian X] {Y Z : KanCat.{u}}
    (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    (liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
        (actualClassicalColimitIsoPostnikov X Z hz).hom =
      (actualClassicalColimitIsoPostnikov X Y hy).hom ≫ postnikovWeakTestMap X f hy hz) ↔
    ∀ a : (OriginalIndex X)ᵒᵖ,
      liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
          connectedPostnikovRadial X Z hz a =
        connectedPostnikovRadial X Y hy a ≫ postnikovWeakTestMap X f hy hz := by
  let t := kanTestToHomotopy.map f
  let e (K : KanCat.{u}) := liftTestTypes.mapIso (connectedToActualClassicalColimit X K)
  let p := postnikovWeakTestMap X f hy hz
  have hcomp : liftTestTypes.map (colimMap (connectedClassicalTestMap X t)) ≫ (e Z).hom =
      (e Y).hom ≫ liftTestTypes.map (colimMap (actualClassicalTestMap X t)) := by
    change _ ≫ liftTestTypes.map _ = liftTestTypes.map _ ≫ _
    rw [← liftTestTypes.map_comp, ← liftTestTypes.map_comp, connectedToActualClassicalColimit_testMap]
  have hleg (K : KanCat.{u}) (hk : TruncatedTest K) :
      (e K).hom ≫ (actualClassicalColimitIsoPostnikov X K hk).hom =
        (connectedEtaleColimitIsoPostnikov X K hk).hom := by
    change (e K).hom ≫ (e K).inv ≫ _ = _
    simp
  rw [← cancel_epi (e Y).hom, ← Category.assoc, ← hcomp, Category.assoc, hleg,
    ← Category.assoc, hleg]
  constructor
  · intro h a
    have ha := congrArg (liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ ·) h
    rw [← Category.assoc, ← liftTestTypes.map_comp, ι_colimMap, liftTestTypes.map_comp,
      Category.assoc] at ha
    exact ha
  · intro h
    apply (isColimitOfPreserves liftTestTypes
      (colimit.isColimit (connectedEtaleRepresentedTests X Y))).hom_ext
    intro a
    change liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _ =
      liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _
    rw [← Category.assoc, ← liftTestTypes.map_comp, ι_colimMap, liftTestTypes.map_comp, Category.assoc]
    exact h a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
