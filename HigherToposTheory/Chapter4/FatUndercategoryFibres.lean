module

public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter2.UndercategoryFibers
public import HigherToposTheory.Chapter4.FatUndercategory
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
public import LeanFormalizations.Quasicategories.MappingSpacesKan
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
-- For Keima Akasaka's private `core_fiber_comparison_homotopyEquivalence` in
-- `LeanFormalizations/Quasicategories/KanFiberEquivalence.lean`, lean-formalizations 261fbe0.
import all LeanFormalizations.Quasicategories.KanFiberEquivalence

/-!
# Fibres of the two undercategories and the three mapping spaces

[HTT Corollaries 4.2.1.7 and 4.2.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=260),
printed p. 242.

**Corollary 4.2.1.7.** Take an ∞-category `C`, a diagram `p : K ⟶ C` and a vertex `x` of `C`,
given as a map `Δ⁰ ⟶ C` as for `simplicialUndercategoryFiber`. Restricting the comparison
`C_{p/} ⟶ C^{p/}` of Proposition 4.2.1.5 to the strict fibres over `x` gives
`fatUndercategoryFiberComparison p x`. Both fibres are Kan complexes
(`kanComplex_simplicialUndercategoryFiber`, `kanComplex_fatUndercategoryFiber`), and the map has a
simplicial homotopy inverse (`hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison`).
Between Kan complexes, such a map is an isomorphism in the homotopy category of Kan complexes.

The printed proof uses three facts. The comparison is a categorical equivalence
(`categoricalEquivalences_fatUndercategoryComparison`). It commutes with the projections to `C`
(`fatUndercategoryComparison_projection`). Both projections are left fibrations
(`isLeftFibration_simplicialUndercategoryProjection`, `isLeftFibration_fatUndercategoryProjection`).
The printed proof then applies Proposition 3.3.1.5. Here, instead, Keima Akasaka's private
`core_fiber_comparison_homotopyEquivalence` (lean-formalizations 261fbe0) supplies the
fibrewise statement. It passes to the equivalence cores, which are Kan fibrations over the core
of `C`.

**Corollary 4.2.1.8.** For vertices `x` and `y` of an ∞-category `C`, the two inclusions
`Hom^R_C(x, y) ⟶ Hom_C(x, y) ⟵ Hom^L_C(x, y)` of Remark 1.2.2.5 have simplicial homotopy inverses
(`hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions`). The objects of §1.2.2:
* `Hom^R_C(x, y)` is the Book's `rightMappingSpace x y` of Proposition 1.2.2.3. It is isomorphic
  to the shared `LeanFormalizations.Quasicategories.rightMappingSpace x y` by
  `rightMappingSpaceIso`, compatibly with the descriptions of probes (`rightMappingSpaceIso_probe`).
* `Hom^L_C(x, y)` is the shared `leftMappingSpace x y`, which the Book already uses. The Book
  identifies it with the strict fibre of `C_{x/} ⟶ C` over `y`
  (`simplicialUndercategoryPointFiberIsoLeftMappingSpace`).
* `Hom_C(x, y) = {x} ×_C C^{Δ¹} ×_C {y}` is the shared `cylinderMappingFiber x y`: the strict
  fibre over `(x, y)` of the two endpoint evaluations.

All three are Kan complexes. In the printed remark, the inclusions come from retracting the
cylinder `Δⁿ × Δ¹` onto a maximal simplex. On an `n`-simplex of `Hom^R_C(x, y)` the inclusion
`rightMappingSpaceCylinderInclusion` precomposes with the shared collapse
`cylinderToSuffixPointJoin`, which sends `(i, 0)` to `i` and `(i, 1)` to the appended vertex
(`rightMappingSpaceCylinderInclusion_computation`). On an `n`-simplex of `Hom^L_C(x, y)` the shared
`leftMappingSpaceToCylinderFiber` precomposes with `cylinderToPrefixPointJoin`, which sends `(i, 0)`
to the prepended vertex and `(i, 1)` to `i` (`leftMappingSpaceToCylinderFiber_computation`). The
shared library writes the cylinder as `Δ¹ ⊗ Δⁿ`, with the two coordinates swapped. Both
maps are monomorphisms. The two homotopy equivalences are Keima Akasaka's shared theorems
`hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber` and
`hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber`. The left one is the vertex case of
the fibrewise criterion above, as in the printed proof. The right one is its dual.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_iso_square kanPullbackMapOver cylinderMappingFiber
  cylinderMappingFiberHomEquiv cylinderToSuffixPointJoin leftMappingSpace
  leftMappingSpaceToCylinderFiber rightMappingSpaceToCylinderFiber
  cylinderMappingFiber_kanComplex hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Fibres

variable {K C : SSet.{u}}

/-- The strict fibre `C^{p/} ×_C {x}` of the fat undercategory over a vertex `x`. -/
abbrev fatUndercategoryFiber (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) : SSet.{u} :=
  pullback (fatUndercategoryProjection p) x

/-- The map `C_{p/} ×_C {x} ⟶ C^{p/} ×_C {x}` of HTT Corollary 4.2.1.7: the comparison of
Proposition 4.2.1.5 on the strict fibres over `x`. -/
def fatUndercategoryFiberComparison (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber p x ⟶ fatUndercategoryFiber p x :=
  kanPullbackMapOver (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p) x

/-- On the total spaces, the fibre comparison is the comparison of Proposition 4.2.1.5. -/
@[reassoc (attr := simp)]
theorem fatUndercategoryFiberComparison_fst (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    fatUndercategoryFiberComparison p x ≫ pullback.fst (fatUndercategoryProjection p) x =
      pullback.fst (simplicialUndercategoryProjection p) x ≫ fatUndercategoryComparison p :=
  pullback.lift_fst _ _ _

/-- The fibre comparison lies over the vertex. -/
@[reassoc (attr := simp)]
theorem fatUndercategoryFiberComparison_snd (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    fatUndercategoryFiberComparison p x ≫ pullback.snd (fatUndercategoryProjection p) x =
      pullback.snd (simplicialUndercategoryProjection p) x :=
  pullback.lift_snd _ _ _

/-- Over an ∞-category, the fibre `C^{p/} ×_C {x}` is a Kan complex. -/
theorem kanComplex_fatUndercategoryFiber [C.Quasicategory] (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) : (fatUndercategoryFiber p x).KanComplex :=
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)) x

/-- **HTT Corollary 4.2.1.7.** For an ∞-category `C`, a diagram `p : K ⟶ C` and a vertex `x`
of `C`, the map `C_{p/} ×_C {x} ⟶ C^{p/} ×_C {x}` has a simplicial homotopy inverse. Both
fibres are Kan complexes (`kanComplex_simplicialUndercategoryFiber`,
`kanComplex_fatUndercategoryFiber`). -/
theorem hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison [C.Quasicategory]
    (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    HasSimplicialHomotopyInverse (fatUndercategoryFiberComparison p x) :=
  LeanFormalizations.Quasicategories.core_fiber_comparison_homotopyEquivalence
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p))
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p))
    (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p) x
    (categoricalEquivalences_fatUndercategoryComparison p)

end Fibres

section MappingSpaces

variable {C : SSet.{u}}

/-- The inclusion `Hom^R_C(x, y) ⟶ Hom_C(x, y)` of HTT Remark 1.2.2.5 on the Book right mapping
space: Keima Akasaka's shared comparison after `rightMappingSpaceIso`. -/
@[expose] def rightMappingSpaceCylinderInclusion (x y : C _⦋0⦌) :
    rightMappingSpace x y ⟶ cylinderMappingFiber x y :=
  (rightMappingSpaceIso x y).hom ≫ rightMappingSpaceToCylinderFiber x y

/-- On an `n`-simplex of `Hom^R_C(x, y)`, the inclusion precomposes with the collapse of the
cylinder `Δⁿ × Δ¹` that sends its upper side to the appended vertex. The shared library writes
the cylinder as `Δ¹ ⊗ Δⁿ`. -/
theorem rightMappingSpaceCylinderInclusion_computation (x y : C _⦋0⦌) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    (cylinderMappingFiberHomEquiv x y (f ≫ rightMappingSpaceCylinderInclusion x y)).val =
      cylinderToSuffixPointJoin n ≫ (rightMappingSpaceHomEquiv Δ[n] x y f).val := by
  rw [rightMappingSpaceCylinderInclusion, ← Category.assoc,
    LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_computation,
    rightMappingSpaceIso_probe]

/-- The map `Hom^R_C(x, y) ⟶ Hom_C(x, y)` is an inclusion. -/
instance mono_rightMappingSpaceCylinderInclusion (x y : C _⦋0⦌) :
    Mono (rightMappingSpaceCylinderInclusion x y) :=
  have := LeanFormalizations.Quasicategories.mono_rightMappingSpaceToCylinderFiber x y
  mono_comp _ _

/-- Over an ∞-category, the inclusion `Hom^R_C(x, y) ⟶ Hom_C(x, y)` has a simplicial homotopy
inverse. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion [C.Quasicategory]
    (x y : C _⦋0⦌) : HasSimplicialHomotopyInverse (rightMappingSpaceCylinderInclusion x y) := by
  have := rightMappingSpace_kanComplex x y
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := cylinderMappingFiber_kanComplex x y
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ (rightMappingSpaceIso x y).inv (𝟙 _)
    (by simp [rightMappingSpaceCylinderInclusion])
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)

/-- **HTT Corollary 4.2.1.8.** For vertices `x` and `y` of an ∞-category `C`, the inclusions
`Hom^R_C(x, y) ⟶ Hom_C(x, y) ⟵ Hom^L_C(x, y)` have simplicial homotopy inverses. The three
mapping spaces are Kan complexes (`rightMappingSpace_kanComplex`,
`LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex`,
`LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex`). -/
theorem hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions [C.Quasicategory]
    (x y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceCylinderInclusion x y) ∧
      HasSimplicialHomotopyInverse (leftMappingSpaceToCylinderFiber x y) :=
  ⟨hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion x y,
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y⟩

end MappingSpaces

end

end HigherToposTheory
