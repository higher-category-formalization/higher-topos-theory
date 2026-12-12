module

public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import LeanFormalizations.Quasicategories.JoinExtensionsCategoricalEquivalence

/-!
# Postcomposition by categorical equivalences on both slices

[HTT Proposition 1.2.9.3 and Remark 1.2.9.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
(April 9, 2017, printed p. 43). The comparison of overcategories
preserves the extension on every probe, so it intertwines postcomposition.
The dual square for undercategories is already available.

We transfer the [shared invariance theorems](https://github.com/higher-category-formalization/lean-formalizations/blob/a74fbc34a255140d6dacd508375800179ddf182b/LeanFormalizations/Quasicategories/JoinExtensionsCategoricalEquivalence.lean)
to the Book maps. Here `SSet.categoricalEquivalences` tests restriction
on isomorphism classes of functors into quasicategories. Its comparison
with the H-enriched realization definition in HTT 1.1.5.14 remains open.
-/

public section

open CategoryTheory
open LeanFormalizations.Quasicategories (simplicialJoinUnderRightAdjunction
  leftJoinExtensions leftJoinExtensionsPostcomp joinExtensionsPostcomp
  categoricalEquivalences_leftJoinExtensionsPostcomp categoricalEquivalences_joinExtensionsPostcomp)

universe u

namespace HigherToposTheory
noncomputable section

/-- The overcategory comparison commutes with every change of ambient simplicial set. -/
theorem simplicialOvercategoryIsoShared_postcomp {K C D : SSet.{u}} (p : K ⟶ C) (q : C ⟶ D) :
    simplicialOvercategoryPostcomp p q ≫ (simplicialOvercategoryIsoShared (p ≫ q)).hom =
      (simplicialOvercategoryIsoShared p).hom ≫ leftJoinExtensionsPostcomp p q := by
  let U := simplicialOvercategory p
  let adj := simplicialJoinUnderRightAdjunction K
  let f : Under.mk p ⟶ Under.mk (p ≫ q) := Under.homMk q rfl
  apply (adj.homEquiv U (Under.mk (p ≫ q))).symm.injective
  apply Under.UnderMorphism.ext
  refine (simplicialOvercategoryIsoShared_homEquiv (p ≫ q) (simplicialOvercategoryPostcomp p q)).trans ?_
  have h := simplicialOvercategoryHomEquiv_postcomp p q (𝟙 U)
  have e := simplicialOvercategoryIsoShared_homEquiv p (𝟙 U)
  rw [Category.id_comp] at h
  let extend := fun x : U ⟶ leftJoinExtensions p ↦ ((adj.homEquiv U (Under.mk p)).symm x).right
  have he := e.symm.trans (congrArg extend (Category.id_comp (simplicialOvercategoryIsoShared p).hom))
  have hn := adj.homEquiv_naturality_right_symm (simplicialOvercategoryIsoShared p).hom f
  exact h.trans ((congrArg (· ≫ q) he).trans (congrArg Under.Hom.right hn.symm))

/-- For any diagram, postcomposition by a categorical equivalence of quasicategories
induces a categorical equivalence on the Book overcategories in the restriction test. -/
theorem categoricalEquivalences_simplicialOvercategoryPostcomp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) (q : C ⟶ D) (hq : SSet.categoricalEquivalences q) :
    SSet.categoricalEquivalences (simplicialOvercategoryPostcomp p q) :=
  (SSet.categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk' _ (leftJoinExtensionsPostcomp p q) (simplicialOvercategoryIsoShared p)
      (simplicialOvercategoryIsoShared (p ≫ q)) (simplicialOvercategoryIsoShared_postcomp p q).symm)).2
    (categoricalEquivalences_leftJoinExtensionsPostcomp p q hq)

/-- The dual restriction-test result on the Book undercategories, with the shape fixed. -/
theorem categoricalEquivalences_simplicialUndercategoryChange
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) (q : C ⟶ D) (hq : SSet.categoricalEquivalences q) :
    SSet.categoricalEquivalences
      (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 K) q (Category.id_comp _)) :=
  (SSet.categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk' _ (joinExtensionsPostcomp p q) (simplicialUndercategoryIsoShared p)
      (simplicialUndercategoryIsoShared (p ≫ q)) (simplicialUndercategoryIsoShared_postcomp p q).symm)).2
    (categoricalEquivalences_joinExtensionsPostcomp p q hq)

end
end HigherToposTheory
