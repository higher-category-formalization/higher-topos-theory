import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.SplitUniverseQuillen.ObjectPresentation.isSimplicialModelCategory_objects,
   ``HigherToposTheory.SimplicialModelCat.liftObjects,
   ``HigherToposTheory.SimplicialModelCat.liftObjectsBifibrantNerveIso,
   ``HigherToposTheory.SimplicialModelCat.isQuillenEquivalentTo_liftObjects,
   ``HigherToposTheory.SimplicialModelCat.isQuillenEquivalentTo_sameUniverseLift,
   ``HigherToposTheory.SimplicialModelCat.exists_categoricalEquivalence_of_liftObjects_isJoinedTo]

open HigherToposTheory HigherToposTheory.SplitUniverseQuillen

example (X : SimplicialModelCat.{0, 1}) :
    (X.liftObjects.{0, 1, 3}).carrier = ObjectPresentation.Objects.{3} X.carrier := rfl
