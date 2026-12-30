module

public import HigherToposTheory.Chapter6.SpacesSliceConnectivity
public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel

/-!
# Homotopy groups in slices of spaces, moved to the base (Hub #3459)

[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658),
[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679),
[HTT Proposition 6.5.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683).

The homotopy group condition `HasTrivialHomotopyGroup x n` of HTT 6.5.1.1 at an object `x` of a
slice `C_{/z}` consists of a sphere cotensor `x^{S^n}` in `C_{/z}`, its evaluation edge
`ev : x^{S^n} → x`, and the finality of the relative `0`-truncation of `ev` in `(C_{/z})_{/x}`.
The last part only depends on the image of `ev` in `C`: the slice comparison
`(C_{/z})_{/x} → C_{/x}` is a trivial Kan fibration (`pointSliceMap`), and final relative
truncations are invariant under trivial Kan fibrations.

* `hasFinalRelativeTruncation_iff_map_sliceProjection`: the relative `k`-truncation of an edge of
  `C_{/z}` is final exactly when that of its image in `C` is (the truncation analogue of HTT
  6.5.1.19).
* `hasTrivialHomotopyGroup_iff_map_sliceProjection`: `HasTrivialHomotopyGroup x n` in `C_{/z}`
  is the sphere cotensor in `C_{/z}` together with the final relative `0`-truncation of the
  image in `C` of its evaluation edge.
* `hasTrivialHomotopyGroup_spacesSlice_of_model`: in `spaces_{/Y}`, the latter is the Kan model
  test of `SpacesSliceMapping.hasFinalRelativeTruncation_spacesEdge` when the image of the
  evaluation edge is `spacesEdge e`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- A final relative truncation unit at `v` is carried by a categorical equivalence. -/
theorem exists_finalTruncationUnit_map {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F) (k : ℤ) {v : C _⦋0⦌}
    (h : ∃ t : C _⦋0⦌, IsTruncatedObject (-2) t ∧ ∃ unit : Edge v t,
        IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm unit.edge)) :
    ∃ t : D _⦋0⦌, IsTruncatedObject (-2) t ∧ ∃ unit : Edge (F.app (op ⦋0⦌) v) t,
        IsLocalizationMorphism (truncatedObjectProperty k D) (SSet.yonedaEquiv.symm unit.edge) := by
  obtain ⟨t, ht, unit, hu⟩ := h
  exact ⟨F.app (op ⦋0⦌) t, (isTruncatedObject_iff_of_categoricalEquivalence hF t).2 ht,
    unit.map F, truncationUnit_map hF k unit hu⟩

/-- Final relative truncation units at `v` and at its image under a trivial Kan fibration
determine each other. -/
theorem exists_finalTruncationUnit_iff_of_trivialKanFibration
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : trivialKanFibrations F) (k : ℤ) (v : C _⦋0⦌) :
    (∃ t : C _⦋0⦌, IsTruncatedObject (-2) t ∧ ∃ unit : Edge v t,
        IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm unit.edge)) ↔
      ∃ t : D _⦋0⦌, IsTruncatedObject (-2) t ∧ ∃ unit : Edge (F.app (op ⦋0⦌) v) t,
        IsLocalizationMorphism (truncatedObjectProperty k D) (SSet.yonedaEquiv.symm unit.edge) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hF
  have heF := categoricalEquivalence_of_rlp_monomorphisms hF
  refine ⟨exists_finalTruncationUnit_map heF k, fun h ↦ ?_⟩
  let w := (SSet.const (F.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ D)
  let u := (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)
  let sq : CommSq u w F (𝟙 D) := ⟨by rw [Category.comp_id]; exact SSet.const_comp v F⟩
  let : Mono w := stdSimplex.isTerminalObj₀.mono_from w
  let : sq.HasLift := (hF w (MorphismProperty.monomorphisms.infer_property w)).sq_hasLift sq
  have heS : categoricalEquivalences sq.lift := by
    apply categoricalEquivalences.of_postcomp _ F heF
    rw [sq.fac_right]
    exact categoricalEquivalences.of_isIso _
  have hs : sq.lift.app (op ⦋0⦌) (F.app (op ⦋0⦌) v) = v := by
    have hv := congrArg SSet.yonedaEquiv sq.fac_left
    simpa only [w, u, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hv
  exact hs ▸ exists_finalTruncationUnit_map heS k h

/-- **Final relative truncations in a slice are computed in the base** (the truncation analogue
of HTT Proposition 6.5.1.19). For an edge `f` of `C_{/z}`, the relative `k`-truncation of `f` is
final exactly when the relative `k`-truncation of its image in `C` is. -/
theorem hasFinalRelativeTruncation_iff_map_sliceProjection {C : SSet.{u}} [C.Quasicategory]
    (z : (Δ[0] : SSet.{u}) ⟶ C) {a b : (simplicialOvercategory z) _⦋0⦌} (f : Edge a b)
    (k : ℤ) :
    SpacesSliceMapping.HasFinalRelativeTruncation k f ↔
      SpacesSliceMapping.HasFinalRelativeTruncation k
        (f.map (simplicialOvercategoryProjection z)) := by
  let F := simplicialOvercategoryProjection z
  have hF := isRightFibration_simplicialOvercategoryProjection z
  let := quasicategory_simplicialOvercategory z
  let := quasicategory_simplicialOvercategory
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory z)
  let := quasicategory_simplicialOvercategory
    (SSet.const (F.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ C)
  have h := exists_finalTruncationUnit_iff_of_trivialKanFibration
    (hF.trivialKanFibrations_pointSliceMap b) k (overcategoryVertex f)
  rw [pointSliceMap_overcategoryVertex] at h
  unfold SpacesSliceMapping.HasFinalRelativeTruncation
  exact h

/-- **HTT Definition 6.5.1.1 in a slice, with the truncation moved to the base.** The `n`-th
homotopy group of an object `x` of `C_{/z}` is trivial exactly when there is a sphere cotensor
`x^{S^n}` in `C_{/z}` whose evaluation edge has, as an edge of `C`, a final relative
`0`-truncation. -/
theorem hasTrivialHomotopyGroup_iff_map_sliceProjection {C : SSet.{u}} [C.Quasicategory]
    (z : (Δ[0] : SSet.{u}) ⟶ C) (x : (simplicialOvercategory z) _⦋0⦌) (n : ℕ) :
    HasTrivialHomotopyGroup x n ↔
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory z,
        simplicialJoinInr _ _ ≫ q = SSet.const x ∧ IsLimitDiagram q ∧
          ∃ (a : (simplicialOvercategory z) _⦋0⦌) (ev : Edge a x),
            SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q ∧
              SpacesSliceMapping.HasFinalRelativeTruncation 0
                (ev.map (simplicialOvercategoryProjection z)) := by
  unfold HasTrivialHomotopyGroup
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun a ↦ exists_congr fun ev ↦ and_congr_right fun _ ↦ ?_
  have h := hasFinalRelativeTruncation_iff_map_sliceProjection z ev 0
  unfold SpacesSliceMapping.HasFinalRelativeTruncation at h
  exact h

/-- Final relative truncations of two edges with the same underlying `1`-simplex agree. -/
theorem hasFinalRelativeTruncation_congr {C : SSet.{u}} (k : ℤ) {a b a' b' : C _⦋0⦌}
    (g : Edge a b) (g' : Edge a' b') (hg : g.edge = g'.edge) :
    SpacesSliceMapping.HasFinalRelativeTruncation k g ↔
      SpacesSliceMapping.HasFinalRelativeTruncation k g' := by
  have ha : a = a' := by rw [← g.src_eq, ← g'.src_eq, hg]
  have hb : b = b' := by rw [← g.tgt_eq, ← g'.tgt_eq, hg]
  subst ha hb
  rw [Edge.ext hg]

/-- **HTT Definition 6.5.1.1 in `spaces_{/Y}` from the Kan model.** Let `q` be a sphere cotensor
of `x` in `spaces_{/Y}` with evaluation edge `ev`. If the image of `ev` in `spaces` is
`spacesEdge e` for a map `e : P → B` of Kan complexes, and precomposition with `e` is a weak
equivalence on strict relative mapping objects into every Kan fibration over `B` with
`0`-truncated fibers (the Kan model of a connected relative `0`-truncation), then the `n`-th
homotopy group of `x` is trivial. -/
theorem hasTrivialHomotopyGroup_spacesSlice_of_model {Y : SSet.{u}} [Y.KanComplex]
    {x : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌} {n : ℕ}
    (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌} (ev : Edge a x)
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    {P B : SSet.{u}} [P.KanComplex] [B.KanComplex] (e : P ⟶ B)
    (he : (ev.map (simplicialOvercategoryProjection _)).edge = (spacesEdge e).edge)
    (h : ∀ {A : SSet.{u}} (p : A ⟶ B) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ B, IsHomotopyTruncated 0 (pullback p v)) →
          simplicialGeometricWeakEquivalences
            (RealizationConnectivity.slicePrecomp p e (𝟙 B) e (Category.comp_id e))) :
    HasTrivialHomotopyGroup x n := by
  rw [hasTrivialHomotopyGroup_iff_map_sliceProjection]
  refine ⟨q, hq, hlim, a, ev, hev, ?_⟩
  rw [hasFinalRelativeTruncation_congr 0 _ _ he]
  exact SpacesSliceMapping.hasFinalRelativeTruncation_spacesEdge e 0 h

end

end HigherToposTheory
