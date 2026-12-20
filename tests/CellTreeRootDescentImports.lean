module

import HigherToposTheory.Chapter1.CellTreeRootDescent

open CategoryTheory CategoryTheory.Limits HigherToposTheory

example : List Lean.Name :=
  [``CellTree.RootDescent, ``CellTree.rootDescent, ``CellTree.exists_rootDescent,
    ``CellTree.RootDescent.colimitIso, ``CellTree.RootDescent.colimitIsPushout,
    ``CellTree.RootDescent.totalIsPushout]

example {C : Type*} [Category* C] [HasColimitsOfSize.{w, w} C]
    {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
    {T : CellTree S X A} {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (D : T.RootDescent κ) (B : Set A) :
    D.colimitIso B =
      D.tree.baseChangeColimitIso D.rootMap B ≪≫
        HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
          (show Monotone ((↑) : B → A) from fun _ _ h ↦ h).functor D.diagramIso) :=
  rfl
