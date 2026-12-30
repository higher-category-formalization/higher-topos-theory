module

public import HigherToposTheory.Chapter6.OneTopoi
public import HigherToposTheory.Chapter6.OrdinaryToposClassifier

/-!
# `1`-topoi and subobject classifiers

By [HTT Remark 6.4.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657), the `1`-topoi
are the ∞-categories which are equivalent to nerves of ordinary topoi (`isNTopos_one_iff`). This
module combines this with the characterization of ordinary topoi in
[HTT Remark 6.4.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660)
(`isOrdinaryTopos_iff_hasSubobjectClassifier`).

## Main results

- `isNTopos_one_nerve_iff_hasSubobjectClassifier`: the nerve of a category `T` is a `1`-topos if
  and only if `T` is presentable, small colimits in `T` are universal and `T` has a subobject
  classifier.
- `isNTopos_one_iff_homotopyCategory_hasSubobjectClassifier`: an ∞-category `X` is a `1`-topos if
  and only if `X ⟶ N(hX)` is an equivalence and `hX` has these three properties.

The three properties are those of the ordinary category `T` or `hX`. They are not compared here
with presentability, universal colimits and subobject classifiers of the ∞-category `X`.
-/

public section

open CategoryTheory SSet

universe u v

namespace HigherToposTheory

/-- The nerve of a category `T` is a `1`-topos if and only if `T` is presentable, small colimits in
`T` are universal and `T` has a subobject classifier. -/
theorem isNTopos_one_nerve_iff_hasSubobjectClassifier {T : Type (max (u + 1) v)}
    [SmallCategory T] :
    IsNTopos.{u, v} 1 (nerve T) ↔ IsLocallyPresentable.{u} T ∧
      HasUniversalOrdinarySmallColimits.{u} T ∧ HasSubobjectClassifier T :=
  isNTopos_one_nerve_iff.{u, v}.trans isOrdinaryTopos_iff_hasSubobjectClassifier

/-- An ∞-category `X` is a `1`-topos if and only if it is equivalent to the nerve of its homotopy
category `hX`, and `hX` is a presentable category with universal small colimits and a subobject
classifier. -/
theorem isNTopos_one_iff_homotopyCategory_hasSubobjectClassifier {X : SSet.{max (u + 1) v}}
    [X.Quasicategory] :
    IsNTopos.{u, v} 1 X ↔ categoricalEquivalences (nerveAdjunction.unit.app X) ∧
      IsLocallyPresentable.{u} X.HomotopyCategory ∧
      HasUniversalOrdinarySmallColimits.{u} X.HomotopyCategory ∧
      HasSubobjectClassifier X.HomotopyCategory :=
  isNTopos_one_iff_homotopyCategory.{u, v}.trans
    (and_congr_right fun _ ↦ isOrdinaryTopos_iff_hasSubobjectClassifier)

end HigherToposTheory
