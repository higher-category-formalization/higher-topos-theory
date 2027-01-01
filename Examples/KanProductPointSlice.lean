module

import HigherToposTheory.Chapter5.KanProductIdentityLimit

/-! Concrete witnesses for the identity limit cone of a small product of spaces. -/

open CategoryTheory Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open LeanFormalizations.Quasicategories

noncomputable section

private abbrev twoPoint : KanCat.{0} := discreteKan (Fin 2)
private abbrev onePoint : KanCat.{0} := discreteKan Unit
private def finTwoFamily : Fin 2 → KanCat.{0} :=
  fun i ↦ if i = 0 then twoPoint else onePoint

example : IsInfinityLimit (kanProductPointDiagram (fun _ : Unit => twoPoint))
    (kanProductIdentityVertex (fun _ : Unit => twoPoint)) :=
  isInfinityLimit_kanProductIdentityVertex _

example : IsInfinityLimit
    (kanProductPointDiagram (fun i : Empty => (isEmptyElim i : KanCat.{0})))
    (kanProductIdentityVertex (fun i : Empty => (isEmptyElim i : KanCat.{0}))) :=
  isInfinityLimit_kanProductIdentityVertex _

example : IsInfinityLimit (kanProductPointDiagram finTwoFamily)
    (kanProductIdentityVertex finTwoFamily) :=
  isInfinityLimit_kanProductIdentityVertex finTwoFamily
example : (simplicialOvercategoryProjection
    (kanProductPointDiagram (fun _ : Unit => twoPoint))).app (op ⦋0⦌)
    (kanProductIdentityVertex (fun _ : Unit => twoPoint)) =
    spaces.ofKan (KanCat.product (fun _ : Unit => twoPoint)) :=
  kanProductIdentityVertex_apex _

example : (simplicialOvercategoryProjection
    (kanProductPointDiagram (fun i : Empty => (isEmptyElim i : KanCat.{0})))).app (op ⦋0⦌)
    (kanProductIdentityVertex (fun i : Empty => (isEmptyElim i : KanCat.{0}))) =
    spaces.ofKan (KanCat.product (fun i : Empty => (isEmptyElim i : KanCat.{0}))) :=
  kanProductIdentityVertex_apex _

example : (simplicialOvercategoryProjection (kanProductPointDiagram finTwoFamily)).app
    (op ⦋0⦌) (kanProductIdentityVertex finTwoFamily) =
    spaces.ofKan (KanCat.product finTwoFamily) :=
  kanProductIdentityVertex_apex finTwoFamily

example : (kanProductPointSliceRestriction finTwoFamily (ULift.up 0)).app (op ⦋0⦌)
    (kanProductIdentityVertex finTwoFamily) =
    nervePointSliceArrowVertex (KanCat.productProjection finTwoFamily 0) :=
  kanProductIdentityVertex_restriction finTwoFamily (ULift.up 0)

example : (kanProductPointSliceRestriction finTwoFamily (ULift.up 1)).app (op ⦋0⦌)
    (kanProductIdentityVertex finTwoFamily) =
    overcategoryVertex (spacesEdgeOfHom (KanCat.productProjection finTwoFamily 1)) :=
  kanProductIdentityVertex_leg finTwoFamily (ULift.up 1)
