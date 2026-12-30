module

public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# The mapping-space criterion for relative colimits

This file proves the relative form of the mapping-space criterion of
[HTT Lemma 4.2.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275) for the relative
colimits of [HTT Definition 4.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=279).
It is the form used in the printed proof of
[HTT Lemma 6.3.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=625) (printed pp. 607–608),
which checks the defining trivial fibration "when restricted to the inverse image" of each object
and then compares spaces of maps out of the cone with spaces of maps out of its base.

Let `f : C ⟶ D` be an inner fibration into a quasicategory and `p : K ⋆ Δ⁰ ⟶ C` a cone with base
`p₀`. The comparison `φ : C_{p/} ⟶ C_{p₀/} ×_{D_{f p₀/}} D_{f p/}` is a map over `C`. Both sides
project to `C` by left fibrations, and `φ` is itself a left fibration (Proposition 2.1.2.1). So
`φ` is a trivial Kan fibration exactly when, for every vertex `x` of `C`, its map of strict fibers
`φ_x : C_{p/} ×_C {x} ⟶ (C_{p₀/} ×_{D_{f p₀/}} D_{f p/}) ×_C {x}` is a homotopy equivalence of
Kan complexes
(`isPRelativeColimitDiagram_iff_hasSimplicialHomotopyInverse_relativeColimitFiberComparison`).
This is the undercategory dual of the argument of HTT Proposition 2.4.4.3, proved on `main` as
`trivialKanFibrations_simplicialOvercategoryRelativeComparison_iff`. Along the way we prove the
left-fibration forms of the two pointwise lifting tests used there.

The target fiber of `φ_x` maps to `C_{p₀/} ×_C {x}` by a base change of the restriction of strict
fibers `D_{f p/} ×_D {f x} ⟶ D_{f p₀/} ×_D {f x}`. Two cases occur in Lemma 6.3.3.6.

* If that restriction in `D` is a trivial Kan fibration, `φ_x` is a homotopy equivalence exactly
  when the restriction `C_{p/} ×_C {x} ⟶ C_{p₀/} ×_C {x}` in `C` is one
  (`hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_of_trivialKanFibrations`).
  By the strict-fiber models of Lemma 4.2.4.3 this happens exactly when the comparison
  `Map_C(p(∞), x) ⟶ Map_{Fun(K, C)}(p₀, δ x)` of mapping spaces is a homotopy equivalence
  (`hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_mappingSpace`).
* If `D_{f p/} ×_D {f x}` has no vertex, then both fibers of `φ_x` are empty and `φ_x` is a
  homotopy equivalence
  (`hasSimplicialHomotopyInverse_relativeColimitFiberComparison_of_isEmpty`).

`isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers` packages the two
cases.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Pointwise tests for left fibrations -/

/-- A left fibration over a Kan complex that has a simplicial homotopy inverse
lifts against every monomorphism. Its domain is then a Kan complex as well, and
the left fibration is a Kan fibration (HTT Lemma 2.1.3.3). -/
theorem rlp_monomorphisms_of_leftFibrations_of_hasSimplicialHomotopyInverse
    {X Y : SSet.{u}} [Y.KanComplex] (q : X ⟶ Y) (hq : leftFibrations q)
    (h : HasSimplicialHomotopyInverse q) : (monomorphisms SSet.{u}).rlp q := by
  have hFib : Fibration q := fibration_of_leftFibrations_of_kanComplex q hq
  have hX : X.KanComplex := isFibrant_of_fibration q
  obtain ⟨t, ⟨H⟩, ⟨K⟩⟩ := h
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse q t H K

/-- A left fibration between simplicial sets over a common base lifts against
every monomorphism if each of its maps of strict vertex fibers does. The fiber
of the left fibration over a vertex is a fiber of the map of strict fibers over
the image of that vertex in the base. -/
theorem rlp_monomorphisms_of_leftFibrations_of_rlp_vertexFiberMap {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (t : X ⟶ X') (ht : t ≫ q = p) (hr : leftFibrations t)
    (hv : ∀ w : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (vertexFiberMap p q t ht w)) :
    (monomorphisms SSet.{u}).rlp t := by
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _ hr
  intro v
  let w := v ≫ q
  let k : (Δ[0] : SSet.{u}) ⟶ pullback q w :=
    pullback.lift v (𝟙 _) (Category.id_comp _).symm
  have hk : k ≫ pullback.fst q w = v := pullback.lift_fst _ _ _
  have hkS : k ≫ pullback.snd q w = 𝟙 _ := pullback.lift_snd _ _ _
  have hcond : pullback.fst t v ≫ p = pullback.snd t v ≫ w := by
    rw [← ht, ← Category.assoc, pullback.condition, Category.assoc]
  let l : pullback t v ⟶ pullback p w :=
    pullback.lift (pullback.fst t v) (pullback.snd t v) hcond
  have hl : l ≫ pullback.fst p w = pullback.fst t v := pullback.lift_fst _ _ _
  have hlS : l ≫ pullback.snd p w = pullback.snd t v := pullback.lift_snd _ _ _
  let j := vertexFiberMap p q t ht w
  have hJ : j ≫ pullback.fst q w = pullback.fst p w ≫ t := pullback.lift_fst _ _ _
  have hJS : j ≫ pullback.snd q w = pullback.snd p w := pullback.lift_snd _ _ _
  have he : l ≫ j = pullback.snd t v ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hJ, hk, ← Category.assoc, hl, pullback.condition]
    · rw [Category.assoc, Category.assoc, hJS, hkS, hlS, Category.comp_id]
  have h : IsPullback l (pullback.snd t v) j k := by
    apply IsPullback.of_right _ he (isPullback_vertexFiberMap p q t ht w)
    rw [hl, hk]
    exact IsPullback.of_hasPullback _ _
  have hS := (monomorphisms SSet.{u}).rlp.of_isPullback h (hv w)
  have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (pullback t v) = pullback.snd t v ≫ terminal.from _ from
    terminalIsTerminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hS (MorphismProperty.of_isIso _ _)

/-! ### Fibers of the relative undercategory comparison -/

/-- The projection of the target `X_{/k ≫ p} ×_{S_{k ≫ p ≫ q/}} S_{p ≫ q/}` of the relative
undercategory comparison to `X`. It forgets the second factor and then retains the free right
factor of a join extension into `X`. -/
@[expose]
def relativeSimplicialUndercategoryProjection {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) : relativeSimplicialUndercategory k p q ⟶ X :=
  pullback.fst _ _ ≫ simplicialUndercategoryProjection (k ≫ p)

/-- The relative undercategory comparison is a map over `X`. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryRelativeComparison_projection {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialUndercategoryRelativeComparison k p q ≫
        relativeSimplicialUndercategoryProjection k p q =
      simplicialUndercategoryProjection p := by
  rw [relativeSimplicialUndercategoryProjection,
    simplicialUndercategoryRelativeComparison_fst_assoc, simplicialUndercategoryChange_projection,
    Category.comp_id]

/-- If `X` and `S` are quasicategories and the diagram restriction is monic, the target of the
relative undercategory comparison projects to `X` by a left fibration. It is a base change of the
restriction `S_{p ≫ q/} → S_{k ≫ p ≫ q/}` followed by the undercategory projection of
`X_{k ≫ p/}`. -/
theorem isLeftFibration_relativeSimplicialUndercategoryProjection {A B X S : SSet.{u}}
    [X.Quasicategory] [S.Quasicategory] (k : A ⟶ B) [Mono k] (p : B ⟶ X) (q : X ⟶ S) :
    IsLeftFibration (relativeSimplicialUndercategoryProjection k p q) := by
  rw [isLeftFibration_iff_leftFibrations, relativeSimplicialUndercategoryProjection]
  refine leftFibrations.comp_mem _ _ (leftFibrations.pullback_fst _ _ ?_)
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection (k ≫ p)))
  exact (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryRestrict k (p ≫ q))

/-- The strict fiber `(X_{k ≫ p/} ×_{S_{k ≫ p ≫ q/}} S_{p ≫ q/}) ×_X {x}` of the target of the
relative undercategory comparison over a vertex `x` of `X`. -/
abbrev relativeSimplicialUndercategoryFiber {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) : SSet.{u} :=
  pullback (relativeSimplicialUndercategoryProjection k p q) x

/-- The relative undercategory comparison on strict fibers over a vertex `x` of `X`:
`X_{p/} ×_X {x} → (X_{k ≫ p/} ×_{S_{k ≫ p ≫ q/}} S_{p ≫ q/}) ×_X {x}`. -/
@[expose]
def simplicialUndercategoryFiberRelativeComparison {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialUndercategoryFiber p x ⟶ relativeSimplicialUndercategoryFiber k p q x :=
  vertexFiberMap (simplicialUndercategoryProjection p)
    (relativeSimplicialUndercategoryProjection k p q)
    (simplicialUndercategoryRelativeComparison k p q)
    (simplicialUndercategoryRelativeComparison_projection k p q) x

/-- On the undercategory legs, the map of fibers acts by the relative comparison. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryFiberRelativeComparison_fst {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialUndercategoryFiberRelativeComparison k p q x ≫
        pullback.fst (relativeSimplicialUndercategoryProjection k p q) x =
      pullback.fst (simplicialUndercategoryProjection p) x ≫
        simplicialUndercategoryRelativeComparison k p q :=
  pullback.lift_fst _ _ _

/-- The map of fibers preserves the point leg. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryFiberRelativeComparison_snd {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialUndercategoryFiberRelativeComparison k p q x ≫
        pullback.snd (relativeSimplicialUndercategoryProjection k p q) x =
      pullback.snd (simplicialUndercategoryProjection p) x :=
  pullback.lift_snd _ _ _

/-- The map of fibers over `x` is the base change of the relative comparison along the inclusion
of the fiber of its target. -/
theorem isPullback_simplicialUndercategoryFiberRelativeComparison {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    IsPullback (pullback.fst (simplicialUndercategoryProjection p) x)
      (simplicialUndercategoryFiberRelativeComparison k p q x)
      (simplicialUndercategoryRelativeComparison k p q)
      (pullback.fst (relativeSimplicialUndercategoryProjection k p q) x) :=
  isPullback_vertexFiberMap _ _ _ _ x

/-- If the relative undercategory comparison is a trivial Kan fibration, then so is its map of
strict fibers over every vertex. -/
theorem trivialKanFibrations_simplicialUndercategoryFiberRelativeComparison
    {A B X S : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S)
    (h : trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q))
    (x : (Δ[0] : SSet.{u}) ⟶ X) :
    trivialKanFibrations (simplicialUndercategoryFiberRelativeComparison k p q x) :=
  trivialKanFibrations.of_isPullback
    (isPullback_simplicialUndercategoryFiberRelativeComparison k p q x) h

/-- The relative undercategory comparison over an inner fibration into a quasicategory is a
trivial Kan fibration exactly when its maps of strict fibers over all vertices are homotopy
equivalences. This is the undercategory dual of the argument of HTT Proposition 2.4.4.3, for an
arbitrary monic diagram restriction. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_fibers
    {A B X S : SSet.{u}} [S.Quasicategory] (k : A ⟶ B) [Mono k] (p : B ⟶ X) (q : X ⟶ S)
    [SSet.InnerFibration q] :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q) ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ X,
        HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRelativeComparison k p q x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := trivialKanFibrations_simplicialUndercategoryFiberRelativeComparison k p q h x
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hx
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hx
  · have : X.Quasicategory := SSet.quasicategory_of_innerFibration q
    have hφ := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryRelativeComparison k p q)
    have hT := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_relativeSimplicialUndercategoryProjection k p q)
    have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    refine rlp_monomorphisms_of_leftFibrations_of_rlp_vertexFiberMap _ _ _
      (simplicialUndercategoryRelativeComparison_projection k p q) hφ fun x ↦ ?_
    have : (relativeSimplicialUndercategoryFiber k p q x).KanComplex :=
      kanComplex_pullback_of_leftFibrations _ hT x
    exact rlp_monomorphisms_of_leftFibrations_of_hasSimplicialHomotopyInverse _
      (leftFibrations.of_isPullback
        (isPullback_simplicialUndercategoryFiberRelativeComparison k p q x) hφ) (h x)

/-! ### Relative colimits -/

/-- HTT's comparison for a cone `p : K ⋆ Δ⁰ ⟶ C`, a map `f : C ⟶ D` and a vertex `x` of `C`:
the relative undercategory comparison of Definition 4.3.1.1 on strict fibers over `x`,
`C_{p/} ×_C {x} ⟶ (C_{p₀/} ×_{D_{f p₀/}} D_{f p/}) ×_C {x}`, where `p₀` is the base of `p`. -/
abbrev relativeColimitFiberComparison {K C D : SSet.{u}} (f : C ⟶ D)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber p x ⟶
      relativeSimplicialUndercategoryFiber (simplicialJoinInl K Δ[0]) p f x :=
  simplicialUndercategoryFiberRelativeComparison (simplicialJoinInl K Δ[0]) p f x

/-- **The mapping-space criterion for relative colimits** (the relative form of HTT Lemma
4.2.4.3, as used in the proof of HTT Lemma 6.3.3.6). Let `f : C ⟶ D` be an inner fibration
into a quasicategory and `p : K ⋆ Δ⁰ ⟶ C` a cone. Then `p` is an `f`-colimit diagram exactly when
for every vertex `x` of `C` the comparison
`C_{p/} ×_C {x} ⟶ (C_{p₀/} ×_{D_{f p₀/}} D_{f p/}) ×_C {x}` of strict fibers is a homotopy
equivalence of Kan complexes. -/
theorem isPRelativeColimitDiagram_iff_hasSimplicialHomotopyInverse_relativeColimitFiberComparison
    {K C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ C,
        HasSimplicialHomotopyInverse (relativeColimitFiberComparison f p x) := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_fibers _ p f

/-! ### Reduction to absolute mapping spaces -/

section Reduction

variable {A B X S : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X)

/-- The map from the target fiber of the relative comparison to `X_{k ≫ p/} ×_X {x}`, forgetting
the factor in `S`. -/
@[expose]
def relativeSimplicialUndercategoryFiberForget :
    relativeSimplicialUndercategoryFiber k p q x ⟶ simplicialUndercategoryFiber (k ≫ p) x :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)

/-- The map from the target fiber of the relative comparison to `S_{p ≫ q/} ×_S {q x}`, forgetting
the factor in `X`. -/
@[expose]
def relativeSimplicialUndercategoryFiberBase :
    relativeSimplicialUndercategoryFiber k p q x ⟶ simplicialUndercategoryFiber (p ≫ q) (x ≫ q) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) (by
    have h₁ := simplicialUndercategoryChange_projection (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 S)
      (by simp)
    have h₂ := simplicialUndercategoryChange_projection (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q
      (by simp)
    have hc := pullback.condition
      (f := simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by simp))
      (g := simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 S) (by simp))
    have hx : pullback.fst (relativeSimplicialUndercategoryProjection k p q) x ≫
        pullback.fst _ _ ≫ simplicialUndercategoryProjection (k ≫ p) = pullback.snd _ _ ≫ x :=
      pullback.condition
    simp only [Category.comp_id] at h₁
    calc (pullback.fst _ _ ≫ pullback.snd _ _) ≫ simplicialUndercategoryProjection (p ≫ q)
        = pullback.fst _ _ ≫ pullback.snd _ _ ≫
            simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 S) (by simp) ≫
              simplicialUndercategoryProjection (k ≫ p ≫ q) := by
          rw [h₁, Category.assoc]
      _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫
            simplicialUndercategoryProjection (k ≫ p) ≫ q := by
          rw [← reassoc_of% hc, h₂]
      _ = pullback.snd _ _ ≫ x ≫ q := by
          rw [reassoc_of% hx])

/-- On the undercategory leg, forgetting the factor in `X` is the second pullback projection. -/
@[reassoc]
theorem relativeSimplicialUndercategoryFiberBase_fst :
    relativeSimplicialUndercategoryFiberBase k p q x ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ :=
  pullback.lift_fst _ _ _

/-- The relative comparison followed by forgetting the factor in `S` is the restriction of
strict fibers in `X`. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryFiberRelativeComparison_forget :
    simplicialUndercategoryFiberRelativeComparison k p q x ≫
        relativeSimplicialUndercategoryFiberForget k p q x =
      simplicialUndercategoryFiberRestrict p k x := by
  apply pullback.hom_ext
  · simp [relativeSimplicialUndercategoryFiberForget, simplicialUndercategoryFiberRestrict]
  · simp [relativeSimplicialUndercategoryFiberForget, simplicialUndercategoryFiberRestrict]

/-- Forgetting the factor in `S` is a base change of the restriction of strict fibers
`S_{p ≫ q/} ×_S {q x} ⟶ S_{k ≫ p ≫ q/} ×_S {q x}`. -/
theorem isPullback_relativeSimplicialUndercategoryFiberForget :
    IsPullback (relativeSimplicialUndercategoryFiberBase k p q x)
      (relativeSimplicialUndercategoryFiberForget k p q x)
      (simplicialUndercategoryFiberRestrict (p ≫ q) k (x ≫ q))
      (simplicialUndercategoryFiberChange (k ≫ p) (𝟙 A) q (by simp) x rfl) := by
  let post := simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by simp)
  let res := simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 S) (by simp)
  let ρ := relativeSimplicialUndercategoryFiberForget k p q x
  have hρ : ρ ≫ pullback.fst (simplicialUndercategoryProjection (k ≫ p)) x =
      pullback.fst _ x ≫ pullback.fst post res := pullback.lift_fst _ _ _
  have hρS : ρ ≫ pullback.snd (simplicialUndercategoryProjection (k ≫ p)) x =
      pullback.snd _ x := pullback.lift_snd _ _ _
  -- The fiber over `x` of `R → X_{k ≫ p/}`, as a pullback of `R → X_{k ≫ p/}`.
  have hleft : IsPullback (pullback.fst (relativeSimplicialUndercategoryProjection k p q) x) ρ
      (pullback.fst post res) (pullback.fst (simplicialUndercategoryProjection (k ≫ p)) x) := by
    apply IsPullback.of_bot _ hρ.symm (IsPullback.of_hasPullback _ _)
    rw [hρS]
    exact IsPullback.of_hasPullback _ _
  have hright : IsPullback (pullback.snd post res) (pullback.fst post res) res post :=
    (IsPullback.of_hasPullback post res).flip
  have houter := hleft.paste_horiz hright
  have hfib := (isPullback_simplicialUndercategoryFiberRestrict (p ≫ q) k (x ≫ q)).flip
  have hb := simplicialUndercategoryFiberChange_fst (k ≫ p) (r := k ≫ p ≫ q) (𝟙 A) q (by simp) x
    (rfl : x ≫ q = x ≫ q)
  apply IsPullback.of_right _ _ hfib
  · rw [relativeSimplicialUndercategoryFiberBase_fst, hb]
    simpa only [Category.assoc] using houter
  · apply pullback.hom_ext
    · simp only [Category.assoc, simplicialUndercategoryFiberChange_fst]
      rw [relativeSimplicialUndercategoryFiberBase_fst_assoc, reassoc_of% hρ]
      exact congrArg (pullback.fst _ x ≫ ·) pullback.condition.symm
    · simp [relativeSimplicialUndercategoryFiberBase, relativeSimplicialUndercategoryFiberForget]

/-- If the restriction of strict fibers `S_{p ≫ q/} ×_S {q x} ⟶ S_{k ≫ p ≫ q/} ×_S {q x}` is a
trivial Kan fibration, then the relative comparison on strict fibers over `x` is a homotopy
equivalence exactly when the restriction `X_{p/} ×_X {x} ⟶ X_{k ≫ p/} ×_X {x}` is one. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRelativeComparison_iff
    [S.Quasicategory] [Mono k] [SSet.InnerFibration q]
    (h : trivialKanFibrations (simplicialUndercategoryFiberRestrict (p ≫ q) k (x ≫ q))) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRelativeComparison k p q x) ↔
      HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRestrict p k x) := by
  have : X.Quasicategory := SSet.quasicategory_of_innerFibration q
  have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (simplicialUndercategoryFiber p x).KanComplex :=
    kanComplex_simplicialUndercategoryFiber p x
  have : (simplicialUndercategoryFiber (k ≫ p) x).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (k ≫ p) x
  have : (relativeSimplicialUndercategoryFiber k p q x).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_relativeSimplicialUndercategoryProjection k p q)) x
  have hρ : HasSimplicialHomotopyInverse (relativeSimplicialUndercategoryFiberForget k p q x) := by
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations.of_isPullback
      (isPullback_relativeSimplicialUndercategoryFiberForget k p q x) h
  rw [← simplicialUndercategoryFiberRelativeComparison_forget,
    homotopyInverse_postcomp_iff _ _ hρ]

/-- If `S_{p ≫ q/} ×_S {q x}` has no vertex, then the relative comparison on strict fibers over
`x` is a homotopy equivalence: both of its fibers are empty. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRelativeComparison_of_isEmpty
    (h : IsEmpty ((simplicialUndercategoryFiber (p ≫ q) (x ≫ q)) _⦋0⦌)) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberRelativeComparison k p q x) := by
  let φ := simplicialUndercategoryFiberRelativeComparison k p q x
  let g := relativeSimplicialUndercategoryFiberBase k p q x
  have hT : IsEmpty ((relativeSimplicialUndercategoryFiber k p q x) _⦋0⦌) :=
    ⟨fun a ↦ h.false (g.app _ a)⟩
  have hS : IsEmpty ((simplicialUndercategoryFiber p x) _⦋0⦌) :=
    ⟨fun a ↦ hT.false (φ.app _ a)⟩
  obtain ⟨iS⟩ := nonempty_isInitial_iff_isEmpty.2 hS
  obtain ⟨iT⟩ := nonempty_isInitial_iff_isEmpty.2 hT
  have he : simplicialUndercategoryFiberRelativeComparison k p q x = (iS.uniqueUpToIso iT).hom :=
    iS.hom_ext _ _
  rw [he]
  exact hasSimplicialHomotopyInverse_of_isIso _

end Reduction

/-- For a cone `p` with an inner fibration `f : C ⟶ D` into a quasicategory, if the restriction
of strict fibers `D_{f p/} ×_D {f x} ⟶ D_{f p₀/} ×_D {f x}` is a trivial Kan fibration, then the
relative comparison over `x` is a homotopy equivalence exactly when the restriction
`C_{p/} ×_C {x} ⟶ C_{p₀/} ×_C {x}` in `C` is one. -/
theorem hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_of_trivialKanFibrations
    {K C D : SSet.{u}} [D.Quasicategory] (f : C ⟶ D) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (h : trivialKanFibrations
      (simplicialUndercategoryFiberRestrict (p ≫ f) (simplicialJoinInl K Δ[0]) (x ≫ f))) :
    HasSimplicialHomotopyInverse (relativeColimitFiberComparison f p x) ↔
      HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict p (simplicialJoinInl K Δ[0]) x) := by
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  exact hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRelativeComparison_iff _ p f x h

/-- If `D_{f p/} ×_D {f x}` has no vertex, the relative comparison over `x` is a homotopy
equivalence. -/
theorem hasSimplicialHomotopyInverse_relativeColimitFiberComparison_of_isEmpty
    {K C D : SSet.{u}} (f : C ⟶ D) (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C)
    (h : IsEmpty ((simplicialUndercategoryFiber (p ≫ f) (x ≫ f)) _⦋0⦌)) :
    HasSimplicialHomotopyInverse (relativeColimitFiberComparison f p x) :=
  hasSimplicialHomotopyInverse_simplicialUndercategoryFiberRelativeComparison_of_isEmpty _ p f x h

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory `C`, the restriction `C_{p/} ×_C {y} ⟶ C_{p₀/} ×_C {y}` of strict fibers
of a cone `p` with base `p₀` is a homotopy equivalence exactly when the comparison
`Map_C(p(∞), y) ⟶ Map_{Fun(K, C)}(p₀, δ y)` of HTT Lemma 4.2.4.3 is one. -/
theorem hasSimplicialHomotopyInverse_coneFiberRestriction_iff_colimitMappingSpaceComposition
    {K C : SSet.{u}} [C.Quasicategory] (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict p (simplicialJoinInl K Δ[0]) (SSet.const y)) ↔
      HasSimplicialHomotopyInverse (colimitMappingSpaceComposition p y) := by
  let p₀ := colimitConeDiagram p
  let w := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : (simplicialUndercategoryFiber p w).KanComplex := kanComplex_simplicialUndercategoryFiber p w
  let : (simplicialUndercategoryFiber (simplicialJoinInr K Δ[0] ≫ p) w).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ w
  let : (simplicialUndercategoryFiber p₀ w).KanComplex :=
    kanComplex_simplicialUndercategoryFiber p₀ w
  let : (LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex p) y).KanComplex :=
    LeanFormalizations.Quasicategories.leftMappingSpace_kanComplex _ _
  let : (fatUndercategoryFiber p₀ w).KanComplex := kanComplex_fatUndercategoryFiber p₀ w
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (diagramMappingSpaceToConstant p₀ y).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
  have hApex := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_coneApexFiberRestriction p y)
  have hSection :=
    homotopyInverse_of_section _ _ (colimitConeApexFiberSection_restriction p y) hApex
  have ha := hasSimplicialHomotopyInverse_of_rlp_monomorphisms (colimitConeApexFiberIso p y).inv
    (MorphismProperty.of_isIso _ _)
  have hb := hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison p₀ w
  have hc := hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    (fatUndercategoryFiberIsoMappingSpaceToConstant p₀ y).hom (MorphismProperty.of_isIso _ _)
  have e1 : HasSimplicialHomotopyInverse (colimitConeFiberComposition p y) ↔
      HasSimplicialHomotopyInverse
        (simplicialUndercategoryFiberRestrict p (simplicialJoinInl K Δ[0]) (SSet.const y)) :=
    homotopyInverse_comp_iff (colimitConeApexFiberSection p y) _ hSection
  rw [← e1]
  unfold colimitMappingSpaceComposition
  simp only [← Category.assoc]
  rw [homotopyInverse_postcomp_iff _ _ hc, homotopyInverse_postcomp_iff _ _ hb,
    homotopyInverse_comp_iff _ _ ha]

/-- **The mapping-space form, for a vertex with trivial base restriction.** Let `f : C ⟶ D` be
an inner fibration into a quasicategory, `p : K ⋆ Δ⁰ ⟶ C` a cone and `y` a vertex of `C`. If
the restriction `D_{f p/} ×_D {f y} ⟶ D_{f p₀/} ×_D {f y}` is a trivial Kan fibration, then the
relative comparison over `y` is a homotopy equivalence exactly when the comparison
`Map_C(p(∞), y) ⟶ Map_{Fun(K, C)}(p₀, δ y)` of HTT Lemma 4.2.4.3 is one. -/
theorem hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_mappingSpace
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (y : C _⦋0⦌)
    (h : trivialKanFibrations (simplicialUndercategoryFiberRestrict (p ≫ f)
      (simplicialJoinInl K Δ[0]) (SSet.const y ≫ f))) :
    HasSimplicialHomotopyInverse (relativeColimitFiberComparison f p (SSet.const y)) ↔
      HasSimplicialHomotopyInverse (colimitMappingSpaceComposition p y) :=
  (hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_of_trivialKanFibrations
    f p _ h).trans
    (hasSimplicialHomotopyInverse_coneFiberRestriction_iff_colimitMappingSpaceComposition p y)

/-- **The relative mapping-space criterion in the form of the proof of HTT Lemma 6.3.3.6.** Let
`f : C ⟶ D` be an inner fibration into a quasicategory and `p : K ⋆ Δ⁰ ⟶ C` a cone with base
`p₀`. Suppose that for each vertex `y` of `C`, either the restriction
`D_{f p/} ×_D {f y} ⟶ D_{f p₀/} ×_D {f y}` is a trivial Kan fibration, or `D_{f p/} ×_D {f y}` has
no vertex. Then `p` is an `f`-colimit diagram exactly when, for every vertex `y` of the first
kind, the comparison `Map_C(p(∞), y) ⟶ Map_{Fun(K, C)}(p₀, δ y)` is a homotopy equivalence. -/
theorem isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hbase : ∀ y : C _⦋0⦌,
      trivialKanFibrations (simplicialUndercategoryFiberRestrict (p ≫ f)
        (simplicialJoinInl K Δ[0]) (SSet.const y ≫ f)) ∨
      IsEmpty ((simplicialUndercategoryFiber (p ≫ f) (SSet.const y ≫ f)) _⦋0⦌)) :
    IsPRelativeColimitDiagram f p ↔
      ∀ y : C _⦋0⦌,
        trivialKanFibrations (simplicialUndercategoryFiberRestrict (p ≫ f)
          (simplicialJoinInl K Δ[0]) (SSet.const y ≫ f)) →
        HasSimplicialHomotopyInverse (colimitMappingSpaceComposition p y) := by
  rw [isPRelativeColimitDiagram_iff_hasSimplicialHomotopyInverse_relativeColimitFiberComparison]
  have hx : ∀ x : (Δ[0] : SSet.{u}) ⟶ C, SSet.const (SSet.yonedaEquiv x) = x := fun x ↦ by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  constructor
  · intro H y hy
    exact (hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_mappingSpace
      f p y hy).1 (H _)
  · intro H x
    rw [← hx x]
    rcases hbase (SSet.yonedaEquiv x) with hy | hy
    · exact (hasSimplicialHomotopyInverse_relativeColimitFiberComparison_iff_mappingSpace
        f p _ hy).2 (H _ hy)
    · exact hasSimplicialHomotopyInverse_relativeColimitFiberComparison_of_isEmpty f p _ hy

end

end HigherToposTheory
