module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
public import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryFat

/-!
# The fat undercategory preserves categorical fibrations and equivalences

[HTT §4.2.1, printed p. 241](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=259), the
paragraph before Proposition 4.2.1.5. For a fixed simplicial set `K`, the functor `Y ↦ K ⋄ Y` to
simplicial sets under `K` has the right adjoint `(p : K ⟶ C) ↦ C^{p/}`. The source observes that
`Y ↦ K ⋄ Y` preserves cofibrations and categorical equivalences, and concludes that the passage
from `C` to `C^{p/}` preserves categorical fibrations, and categorical equivalences between
∞-categories.

A morphism of simplicial sets under `K` from `p : K ⟶ C` is a map `q : C ⟶ D`, with target
`p ≫ q`, and the functor sends it to `fatUndercategoryPostcomp p q : C^{p/} ⟶ D^{pq/}`.

* `categoricalFibrations_fatUndercategoryPostcomp`: if `q` is a categorical fibration, then so is
  `C^{p/} ⟶ D^{pq/}`. A lifting problem for `j : A ⟶ B` against this map is a lifting problem
  for `K ⋄ j` against `q` (`hasLift_fatUndercategoryPostcomp_iff_fatJoin`), and `K ⋄ j` is a
  monomorphism and a categorical equivalence when `j` is. No ∞-category hypothesis is used.
* `categoricalEquivalences_fatUndercategoryPostcomp`: if `C` and `D` are ∞-categories and `q` is
  a categorical equivalence, then so is `C^{p/} ⟶ D^{pq/}`. The comparison maps
  `C_{p/} ⟶ C^{p/}` and `D_{pq/} ⟶ D^{pq/}` of Proposition 4.2.1.5 are categorical equivalences
  and commute with postcomposition, and `C_{p/} ⟶ D_{pq/}` is a categorical equivalence by
  Proposition 1.2.9.3.

`trivialKanFibrations_fatUndercategoryPostcomp` records the same lifting argument for trivial Kan
fibrations, which only needs that `Y ↦ K ⋄ Y` preserves monomorphisms.

Both printed statements are given for the shared classes `SSet.categoricalFibrations` and
`SSet.categoricalEquivalences`, and for the Book forms of §2.2.5 and Definition 1.1.5.14.
-/

public section

open CategoryTheory MorphismProperty SSet

universe u

namespace HigherToposTheory

variable {K C D : SSet.{u}}

/-- A map with the right lifting property against `K ⋄ j` induces a map of fat undercategories
with the right lifting property against `j`. -/
theorem hasLiftingProperty_fatUndercategoryPostcomp {A B : SSet.{u}} (j : A ⟶ B) (p : K ⟶ C)
    (q : C ⟶ D) [HasLiftingProperty (fatJoin.map (𝟙 K) j) q] :
    HasLiftingProperty j (fatUndercategoryPostcomp p q) where
  sq_hasLift {b g} sq := by
    rw [PointwiseKanExtension.hasLift_fatUndercategoryPostcomp_iff_fatJoin]
    have w : (fatUndercategoryHomEquiv p A b).val ≫ q =
        fatJoin.map (𝟙 K) j ≫ (fatUndercategoryHomEquiv (p ≫ q) B g).val := by
      rw [← fatUndercategoryHomEquiv_postcomp, ← fatUndercategoryHomEquiv_naturality, sq.w]
    have sq' : CommSq (fatUndercategoryHomEquiv p A b).val (fatJoin.map (𝟙 K) j) q
        (fatUndercategoryHomEquiv (p ≫ q) B g).val := ⟨w⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩

/-- **HTT §4.2.1, before Proposition 4.2.1.5**: the passage from `C` to `C^{p/}` preserves
categorical fibrations. For a categorical fibration `q : C ⟶ D` and any diagram `p : K ⟶ C`, the
induced map `C^{p/} ⟶ D^{pq/}` is a categorical fibration. -/
theorem categoricalFibrations_fatUndercategoryPostcomp (p : K ⟶ C) {q : C ⟶ D}
    (hq : categoricalFibrations q) :
    categoricalFibrations (fatUndercategoryPostcomp p q) := by
  rintro A B j ⟨hj, he⟩
  let : Mono j := hj
  have := hq (fatJoin.map (𝟙 K) j) ⟨mono_fatJoin_map (𝟙 K) j,
    categoricalEquivalences_fatJoin_map (categoricalEquivalences.of_isIso (𝟙 K)) he⟩
  exact hasLiftingProperty_fatUndercategoryPostcomp j p q

/-- The passage from `C` to `C^{p/}` preserves trivial Kan fibrations, because `Y ↦ K ⋄ Y`
preserves monomorphisms. No ∞-category hypothesis is used. -/
theorem trivialKanFibrations_fatUndercategoryPostcomp (p : K ⟶ C) {q : C ⟶ D}
    (hq : trivialKanFibrations q) :
    trivialKanFibrations (fatUndercategoryPostcomp p q) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq ⊢
  intro A B j hj
  let : Mono j := hj
  have := hq (fatJoin.map (𝟙 K) j) (mono_fatJoin_map (𝟙 K) j)
  exact hasLiftingProperty_fatUndercategoryPostcomp j p q

/-- The preservation of categorical fibrations by `C ↦ C^{p/}`, for the Book
categorical-fibration test of §2.2.5. -/
theorem isCategoricalFibration_fatUndercategoryPostcomp (p : K ⟶ C) {q : C ⟶ D}
    (hq : SimplicialMap.IsCategoricalFibration q) :
    SimplicialMap.IsCategoricalFibration (fatUndercategoryPostcomp p q) :=
  (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).2
    (categoricalFibrations_fatUndercategoryPostcomp p
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq))

/-- **HTT §4.2.1, before Proposition 4.2.1.5**: the passage from `C` to `C^{p/}` preserves
categorical equivalences between ∞-categories. For a categorical equivalence `q : C ⟶ D` of
∞-categories and any diagram `p : K ⟶ C`, the induced map `C^{p/} ⟶ D^{pq/}` is a categorical
equivalence. -/
theorem categoricalEquivalences_fatUndercategoryPostcomp [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) {q : C ⟶ D} (hq : categoricalEquivalences q) :
    categoricalEquivalences (fatUndercategoryPostcomp p q) := by
  apply categoricalEquivalences.of_precomp (fatUndercategoryComparison p) _
    (categoricalEquivalences_fatUndercategoryComparison p)
  rw [fatUndercategoryComparison_postcomp]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_simplicialUndercategoryChange p q hq)
    (categoricalEquivalences_fatUndercategoryComparison (p ≫ q))

/-- The preservation of categorical equivalences between ∞-categories by `C ↦ C^{p/}`, for
categorical equivalences in the sense of HTT Definition 1.1.5.14. -/
theorem SimplicialMap.IsCategoricalEquivalence.fatUndercategoryPostcomp [C.Quasicategory]
    [D.Quasicategory] {q : C ⟶ D} (hq : SimplicialMap.IsCategoricalEquivalence q) (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence (HigherToposTheory.fatUndercategoryPostcomp p q) :=
  .of_categoricalEquivalences _
    (categoricalEquivalences_fatUndercategoryPostcomp p hq.categoricalEquivalences)

end HigherToposTheory
