module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter6.LocalicSheafEquivalence
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Moving examples for HTT Lemma 6.4.5.6 (`LocalicSheafEquivalence`)

1. **`n = 0` on the 4-object locale site `nerve (Set (Fin 2))`**: for any Grothendieck topology
   `J` on `nerve (Set (Fin 2))` and any ∞-topos `Y : SSet.{1}` (e.g. `presheaves D` or
   `SiteSheaves.sheavesOnSite J'`), both the geometric-morphism restriction equivalence
   `θ : Fun_*(Y, Shv(C)) ⟶ Fun_*(τ≤-1 Y, Shv≤-1(C))` (into both `τ≤-1 Shv(C)` and
   `Shv(C) ∩ P≤-1(C)`), the dual left-exact left-adjoint restriction equivalence, and the
   commutativity of the printed square hold.
2. **`n = 1` on any small ordinary category `E` with finite limits and moving ambient universe
   `{u, v}`**: instantiates `localicSheafRestrictionEquivalence.{u, v} 1` and
   `ambientSiteSheaves_leftExactRestriction_categoricalEquivalences` on `C = nerve E` and any
   `Y = ambientSiteSheaves.{u, v} J'` (for a moving second small site `(D, J')`).
3. **Truncation characterization and sheaf-factorization criterion**: for any Grothendieck
   topology `J` on `nerve (Set (Fin 2))` (without assuming `J` subcanonical) and any `k : ℤ`,
   `τ≤k Shv(C) ≅ Shv(C) ∩ P≤k(C)` and a geometric pushforward `g : Y ⟶ P(C)` into presheaves
   factors through `Shv(C)` as a geometric pushforward iff it carries `(-1)`-truncated objects to
   `J`-sheaves.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.LocalicSheafEquivalence

noncomputable section

/-- **Moving `n = 0` example (4-object site `Set (Fin 2)`):** for any Grothendieck topology `J`
on `nerve (Set (Fin 2))` and any ∞-topos `Y : SSet.{1}`, all three forms of HTT Lemma 6.4.5.6
(geometric morphisms into `τ≤-1 Shv(C)`, geometric morphisms into `Shv(C) ∩ P≤-1(C)`, and left
exact left adjoints) are categorical equivalences, and the printed square commutes. -/
theorem setFin2_sheafRestrictionEquivalence
    (J : InfinityGrothendieckTopology (nerve (Set (Fin 2))))
    (Y : SSet.{1}) (hY : IsInfinityTopos.{0, 1} Y) :
    letI : Y.Quasicategory := hY.quasicategory
    letI : (SiteSheaves.sheavesOnSite J : SSet.{1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    categoricalEquivalences (truncationRestriction hY.admitsFiniteColimits_op
        (admitsFiniteColimits_op_sheavesOnSite J) (-1)) ∧
      categoricalEquivalences (sheafIntersectionRestriction hY.admitsFiniteColimits_op (-1) J) ∧
      categoricalEquivalences (leftExactRestriction (admitsFiniteColimits_op_sheavesOnSite J)
        hY.admitsFiniteColimits_op (-1)) ∧
      truncationRestriction hY.admitsFiniteColimits_op
          (admitsFiniteColimits_op_sheavesOnSite J) (-1) ≫
          truncatedSheafGeometricInclusion Y (-1) J =
        sheafGeometricInclusion Y J ≫
          truncationRestriction hY.admitsFiniteColimits_op
            (admitsFiniteColimits_op_printedPresheaves (nerve (Set (Fin 2)))) (-1) := by
  let : Y.Quasicategory := hY.quasicategory
  let : (SiteSheaves.sheavesOnSite J : SSet.{1}).Quasicategory :=
    GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
  have hC0 : IsNCategory (0 : ℤ) (nerve (Set (Fin 2))) := isNCategory_zero_nerve (Set (Fin 2))
  have hCfin : AdmitsFiniteColimits (nerve (Set (Fin 2))).op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := Set (Fin 2))
  exact ⟨sheafTruncationRestriction_categoricalEquivalences (n := 0) hC0 hCfin J hY,
    sheafIntersectionRestriction_categoricalEquivalences (n := 0) hC0 hCfin J hY,
    sheafLeftExactRestriction_categoricalEquivalences (n := 0) hC0 hCfin J hY,
    sheafTruncationRestriction_square hY.admitsFiniteColimits_op (-1) J⟩

/-- **Moving `n = 1` example across arbitrary universes `{u, v}`:** for any small ordinary
category `E` with finite limits, any Grothendieck topology `J` on `nerve E`, and any second small
site `(D, J')` (with `Y = ambientSiteSheaves.{u, v} J'`), both the geometric-morphism restriction
map and the left-exact left-adjoint restriction map for `ambientSiteSheaves.{u, v} J` are
categorical equivalences. -/
theorem nerveCategory_ambientSheafRestrictionEquivalence {E : Type u} [SmallCategory E]
    [HasFiniteLimits E] (J : InfinityGrothendieckTopology (nerve E))
    {D : SSet.{u}} [D.Quasicategory] (J' : InfinityGrothendieckTopology D) :
    letI : (ambientSiteSheaves.{u, v} J').Quasicategory :=
      quasicategory_ambientSiteSheaves.{u, v} J'
    letI : (ambientSiteSheaves.{u, v} J).Quasicategory :=
      quasicategory_ambientSiteSheaves.{u, v} J
    categoricalEquivalences (truncationRestriction
        (isInfinityTopos_ambientSiteSheaves.{u, v} J').admitsFiniteColimits_op
        (isInfinityTopos_ambientSiteSheaves.{u, v} J).admitsFiniteColimits_op 0) ∧
      categoricalEquivalences (leftExactRestriction
        (isInfinityTopos_ambientSiteSheaves.{u, v} J).admitsFiniteColimits_op
        (isInfinityTopos_ambientSiteSheaves.{u, v} J').admitsFiniteColimits_op 0) := by
  have hC1 : IsNCategory (1 : ℤ) (nerve E) := isNCategory_one_nerve E
  have hCfin : AdmitsFiniteColimits (nerve E).op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := E)
  have hY : IsInfinityTopos.{u, v} (ambientSiteSheaves.{u, v} J') :=
    isInfinityTopos_ambientSiteSheaves.{u, v} J'
  exact ⟨localicSheafRestrictionEquivalence.{u, v} 1 (nerve E) hC1 hCfin J _ hY,
    ambientSiteSheaves_leftExactRestriction_categoricalEquivalences.{u, v} (n := 1) hC1 hCfin J hY⟩

/-- **Moving higher-truncation example (`n : ℕ` arbitrary) on a complete lattice site:** for any
small complete lattice `P`, any `n : ℕ`, any Grothendieck topology `J` on `nerve P`, and any
second site `(D, J')`, the restriction map
`Fun_*(Shv(D, J'), Shv(nerve P, J)) ⟶ Fun_*(τ≤n-1 Shv(D, J'), Shv≤n-1(nerve P, J))` is a
categorical equivalence, and `τ≤n-1 Shv(nerve P, J) ≅ Shv(nerve P, J) ∩ P≤n-1(nerve P)`. -/
theorem completeLattice_sheafToSheaf_restrictionEquivalence {P : Type u} [CompleteLattice P]
    (J : InfinityGrothendieckTopology (nerve P)) (n : ℕ)
    {D : SSet.{u}} [D.Quasicategory] (J' : InfinityGrothendieckTopology D) :
    letI : (SiteSheaves.sheavesOnSite J' : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J'
    letI : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
      GrothendieckSiteSheaves.quasicategory_sheavesOnSite J
    categoricalEquivalences (truncationRestriction (admitsFiniteColimits_op_sheavesOnSite J')
        (admitsFiniteColimits_op_sheavesOnSite J) ((n : ℤ) - 1)) ∧
      Nonempty ((truncatedObjects ((n : ℤ) - 1)
          (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) : SSet.{u + 1}) ≅
        (truncatedSheavesInPresheaves ((n : ℤ) - 1) J : SSet.{u + 1})) := by
  have hCn : IsNCategory (n : ℤ) (nerve P) :=
    (isNCategory_zero_nerve P).of_le (Int.natCast_nonneg n)
  have hCfin : AdmitsFiniteColimits (nerve P).op :=
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := P)
  exact ⟨sheafTruncationRestriction_categoricalEquivalences (n := n) hCn hCfin J
      (isInfinityTopos_sheavesOnSite J'),
    ⟨truncatedObjects_sheavesOnSite_iso_truncatedSheavesInPresheaves ((n : ℤ) - 1) J⟩⟩

/-- **Concrete sheaf-factorization criterion on `nerve (Set (Fin 2))`:** for any Grothendieck
topology `J` on `nerve (Set (Fin 2))` and any geometric pushforward `g : Y ⟶ P(nerve (Set (Fin 2)))`
from an ∞-category `Y` with finite limits, `g` factors through `Shv(nerve (Set (Fin 2)), J)` as a
geometric pushforward iff it sends `(-1)`-truncated objects of `Y` to `J`-sheaves. -/
theorem setFin2_geometricPushforward_factors_iff
    (J : InfinityGrothendieckTopology (nerve (Set (Fin 2))))
    {Y : SSet.{1}} [Y.Quasicategory] (hY : AdmitsFiniteColimits Y.op)
    {g : Y ⟶ presheaves (nerve (Set (Fin 2)))} (hg : IsGeometricPushforward g) :
    (∃ r : Y ⟶ (SiteSheaves.sheavesOnSite J : SSet.{1}),
        r ≫ (SiteSheaves.sheavesOnSite J).ι = g ∧ IsGeometricPushforward r) ↔
      ∀ y : Y _⦋0⦌, IsTruncatedObject (-1) y →
        GrothendieckSiteSheaves.IsSheaf J (g.app (op ⦋0⦌) y) :=
  isGeometricPushforward_factors_sheavesOnSite_iff_truncated (n := 0)
    (isNCategory_zero_nerve (Set (Fin 2))) J hY hg

end

end HigherToposTheoryExamples.LocalicSheafEquivalence
