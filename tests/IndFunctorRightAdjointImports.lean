module

import HigherToposTheory.Chapter5.IndFunctorRightAdjoint

open CategoryTheory SSet HigherToposTheory

universe u v

namespace HigherToposTheory

-- If `Ind_κ(f)` and `Ind_κ(f')` have right adjoints, then every model of `Ind_κ(f ≫ f')` has one.
example {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] {f : C ⟶ D}
    {f' : D ⟶ E} {κ : Cardinal.{v}} {hκ : κ.IsRegular}
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1})}
    {F' : (indObjects D κ : SSet.{u + 1}) ⟶ (indObjects E κ : SSet.{u + 1})}
    {H : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects E κ : SSet.{u + 1})}
    (hF : IsIndFunctor f hκ F) (hF' : IsIndFunctor f' hκ F') (hH : IsIndFunctor (f ≫ f') hκ H)
    (h : ∃ g, IsQuasicategoryLeftAdjoint F g) (h' : ∃ g, IsQuasicategoryLeftAdjoint F' g) :
    ∃ g, IsQuasicategoryLeftAdjoint H g :=
  (hH.isKappaRightExact_tfae.out 1 3).1
    (IsKappaRightExact.comp ((hF.isKappaRightExact_tfae.out 1 3).2 h)
      ((hF'.isKappaRightExact_tfae.out 1 3).2 h'))

example : List Lean.Name :=
  [``IsQuasicategoryLeftAdjoint.isKappaRightExact,
    ``extensionSpace_indFunctor_contractibleKan,
    ``isIndFunctor_iff_areHomotopic_ι,
    ``exists_isIndFunctor_restriction,
    ``IsIndFunctor.isQuasicategoryLeftAdjoint_restriction,
    ``IsIndFunctor.areHomotopic_rightAdjoint_ι]

end HigherToposTheory
