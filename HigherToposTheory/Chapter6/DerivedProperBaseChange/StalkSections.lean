module

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.KInjectiveDirectImage
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat

namespace HigherToposTheory.DerivedProperBaseChange

open KInjectiveDirectImage (AbSh)

noncomputable abbrev stalkAt {X : TopCat.{u}} (x : X) : AbSh X ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x

noncomputable def homologyStalkIso {X : TopCat.{u}} (I : CochainComplex (AbSh X) ℤ)
    (x : X) (d : ℤ) :
    (stalkAt x).obj (I.homology d) ≅
      (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology d :=
  ((I.sc d).mapHomologyIso (stalkAt x)).symm

open Classical in
noncomputable def pullbackStalkIso {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    TopCat.Sheaf.pullback AddCommGrpCat.{u} f ⋙ stalkAt x ≅ stalkAt (f x) :=
  (conjugateIsoEquiv (stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{u}) (f x))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).comp
      (stalkSkyscraperSheafAdjunction x))).symm (Iso.refl _)


end HigherToposTheory.DerivedProperBaseChange
