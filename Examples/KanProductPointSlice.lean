module

import HigherToposTheory.Chapter5.KanProductIdentityLimit

/-! Concrete witnesses for the identity limit cone of a small product of spaces. -/

open CategoryTheory HigherToposTheory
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
