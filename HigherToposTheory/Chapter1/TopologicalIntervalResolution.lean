module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
public import HigherToposTheory.Chapter1.SphereExtendsToBall
public import HigherToposTheory.Chapter1.TopologicalEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
public import Mathlib.Topology.Homotopy.Equiv

import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.Tactic.Linarith

/-!
# Topological interval resolution of the commuting square

[HTT Remark 1.2.7.1, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57)
(April 9, 2017).

We construct a genuine CGWH-enriched topological category `intervalResolution` whose hom spaces
are compact Hausdorff subspaces of `ℝ`, with the long hom space from `(false, false)` to
`(true, true)` homeomorphic to the closed unit interval `[0, 1]`, the two intermediate
composites landing at its distinct endpoints `0` and `1`, and composition given by real addition.
The coordinate projection `projection : intervalResolution ⟶ commutingSquare` to the discrete
commuting square `[1] × [1]` is:

- a topological equivalence in the sense of HTT Definition 1.1.3.6 (`IsGeometricEquivalence`),
- an object-surjective map whose hom maps are homotopy equivalences with the homotopy lifting
  property against every topological space (hence weak homotopy equivalences and cubical Serre
  fibrations), and
- a trivial fibration in the Quillen/Berger–Moerdijk right lifting class of the generating
  cofibrations `{∅ → *, [1](|∂Δ[n]|) → [1](|Δ[n]|)}` of `TopologicalCategory.{0, 0}`
  (equivalently, object-surjective with each `cgSingular` hom map a trivial Kan fibration).

Nevertheless `projection` admits no strict enriched functorial section. Since `commutingSquare`
is the categorical binary product `[1] × [1]` in `TopologicalCategory.{0, 0}` of the walking
arrow `walkingArrow` (built from `EnrichedModel.WalkingArrow`), while `walkingArrow` lifts
against every morphism in either right class, cofibrancy in `TopologicalCategory.{0, 0}` is not
stable under binary products.

Finally, taking the two horizontal functors `lower, upper : walkingArrow ⟶ intervalResolution`,
strict enriched natural transformations `EnrichedFunctorCategory.of lower ⟶ of upper` are empty,
whereas after postcomposition with `projection` there is a unique strict enriched natural
transformation; hence whiskering by `projection` is not surjective on strict enriched natural
transformations, even though the two composites in the long hom space are joined by an explicit
path `t ↦ t`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open HomotopicalAlgebra MorphismProperty TopologicalSpace ContinuousMap SSet
open scoped unitInterval Topology

namespace HigherToposTheory.TopologicalCategory.IntervalResolution

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

/-! ### Initial object and walking arrows in CGWH-enriched topological categories -/

section InitialAndWalkingArrow

universe u

/-- The empty space as an object of `CompactlyGeneratedWeakHausdorff`. -/
@[expose] def cgEmpty : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of PEmpty.{u + 1}, isWeakHausdorff_of_t2 PEmpty.{u + 1}⟩

/-- `cgEmpty` is initial in `CompactlyGeneratedWeakHausdorff`. -/
def cgEmptyIsInitial : IsInitial (cgEmpty.{u}) :=
  IsInitial.ofUniqueHom
    (fun _ ↦ cgHom ⟨PEmpty.elim, by
      change Continuous (fun x : PEmpty.{u + 1} ↦ x.elim)
      exact continuous_of_discreteTopology⟩)
    (fun _ _ ↦ by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact x.elim)

/-- `CompactlyGeneratedWeakHausdorff` has an initial object. -/
scoped instance cgHasInitial : HasInitial (CompactlyGeneratedWeakHausdorff.{u}) :=
  cgEmptyIsInitial.hasInitial

private theorem noInitialPoint (t : (⊥_ CompactlyGeneratedWeakHausdorff.{u}).obj) : False :=
  PEmpty.elim (cgContinuousMap (initial.to cgEmpty.{u}) t)

private def cgIsInitialOfEmpty (Z : CompactlyGeneratedWeakHausdorff.{u}) (h : Z.obj → False) :
    IsInitial Z :=
  IsInitial.ofUniqueHom
    (fun _ ↦ cgHom ⟨fun z ↦ (h z).elim, by
      let _ : IsEmpty Z.obj := ⟨h⟩
      exact continuous_of_discreteTopology⟩)
    (fun _ _ ↦ by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro z
      exact (h z).elim)

/-- Tensoring on the left with a CGWH space preserves the initial object. -/
scoped instance cgTensorLeftPreservesInitial (Z : CompactlyGeneratedWeakHausdorff.{u}) :
    PreservesColimit (Functor.empty.{0} CompactlyGeneratedWeakHausdorff.{u}) (tensorLeft Z) :=
  preservesInitial_of_iso _
    (initialIsInitial.uniqueUpToIso
      (cgIsInitialOfEmpty (Z ⊗ ⊥_ CompactlyGeneratedWeakHausdorff.{u})
        (fun t ↦ noInitialPoint t.2)))

/-- Tensoring on the right with a CGWH space preserves the initial object. -/
scoped instance cgTensorRightPreservesInitial (Z : CompactlyGeneratedWeakHausdorff.{u}) :
    PreservesColimit (Functor.empty.{0} CompactlyGeneratedWeakHausdorff.{u}) (tensorRight Z) :=
  preservesInitial_of_iso _
    (initialIsInitial.uniqueUpToIso
      (cgIsInitialOfEmpty ((⊥_ CompactlyGeneratedWeakHausdorff.{u}) ⊗ Z)
        (fun t ↦ noInitialPoint t.1)))

end InitialAndWalkingArrow

open scoped IntervalResolution

/-- The empty CGWH-enriched topological category. -/
@[expose] def emptyCategory : TopologicalCategory.{0, 0} where
  Obj := PEmpty.{1}
  enrichment :=
    { Hom := fun x _ ↦ x.elim
      id := fun x ↦ x.elim
      comp := fun x _ _ ↦ x.elim
      id_comp := fun x _ ↦ x.elim
      comp_id := fun x _ ↦ x.elim
      assoc := fun x _ _ _ ↦ x.elim }

/-- `emptyCategory` is initial in `TopologicalCategory.{0, 0}`. -/
def emptyCategoryIsInitial : IsInitial emptyCategory :=
  IsInitial.ofUniqueHom
    (fun _ ↦
      { obj := fun x ↦ x.elim
        map := fun x _ ↦ x.elim
        map_id := fun x ↦ x.elim
        map_comp := fun x _ _ ↦ x.elim })
    (fun _ _ ↦ EnrichedFunctor.ext _ (fun x ↦ x.elim) (fun x _ ↦ x.elim))

/-- The one-object discrete CGWH-enriched topological category. -/
@[expose] def pointCategory : TopologicalCategory.{0, 0} where
  Obj := PUnit.{1}
  enrichment :=
    { Hom := fun _ _ ↦ 𝟙_ CompactlyGeneratedWeakHausdorff.{0}
      id := fun _ ↦ 𝟙 _
      comp := fun _ _ _ ↦ (λ_ _).hom
      id_comp := fun _ _ ↦ by simp
      comp_id := fun _ _ ↦ by simp [unitors_equal]
      assoc := fun _ _ _ _ ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := PUnit.{1}) _ _ }

/-- The inclusion of the empty topological category into the one-object point category. -/
@[expose] def addObject : emptyCategory ⟶ pointCategory where
  obj x := x.elim
  map x _ := x.elim
  map_id x := x.elim
  map_comp x _ _ := x.elim

/-- The functor picking an object of a topological category. -/
@[expose] def selectObject {C : TopologicalCategory.{0, 0}} (x : C) : pointCategory ⟶ C where
  obj _ := x
  map _ _ := eId CompactlyGeneratedWeakHausdorff.{0} x
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ CompactlyGeneratedWeakHausdorff.{0})).hom ≫
        eId CompactlyGeneratedWeakHausdorff.{0} x =
      (eId CompactlyGeneratedWeakHausdorff.{0} x ⊗ₘ eId CompactlyGeneratedWeakHausdorff.{0} x) ≫
        eComp CompactlyGeneratedWeakHausdorff.{0} x x x
    rw [tensorHom_def', ← leftUnitor_naturality, ← cancel_epi (λ_ _).inv]
    simp

/-- The walking arrow enriched over `CompactlyGeneratedWeakHausdorff.{0}` with forward hom space
`K`, built from the Book's `EnrichedModel.WalkingArrow`. -/
@[expose] def walkingArrowOf (K : CompactlyGeneratedWeakHausdorff.{0}) :
    TopologicalCategory.{0, 0} where
  Obj := HigherToposTheory.EnrichedModel.WalkingArrow.Obj.{0} K
  enrichment := HigherToposTheory.EnrichedModel.WalkingArrow.enrichment K

/-- Functoriality of `walkingArrowOf` in the forward hom space. -/
@[expose] def walkingArrowMap {K L : CompactlyGeneratedWeakHausdorff.{0}} (f : K ⟶ L) :
    walkingArrowOf K ⟶ walkingArrowOf L :=
  HigherToposTheory.EnrichedModel.WalkingArrow.desc K .source .target f

/-- The walking arrow `[1]` as a CGWH-enriched topological category. -/
abbrev walkingArrow : TopologicalCategory.{0, 0} :=
  walkingArrowOf (𝟙_ CompactlyGeneratedWeakHausdorff.{0})

/-! ### Compact Hausdorff interval hom spaces and the interval resolution -/

/-- Coordinates of the four vertices of the commuting square `[1] × [1]`. -/
abbrev SquarePos := Bool × Bool

/-- The initial vertex `(0, 0)` of the square. -/
abbrev v00 : SquarePos := (false, false)
/-- The lower-right vertex `(1, 0)` of the square. -/
abbrev v10 : SquarePos := (true, false)
/-- The upper-left vertex `(0, 1)` of the square. -/
abbrev v01 : SquarePos := (false, true)
/-- The terminal vertex `(1, 1)` of the square. -/
abbrev v11 : SquarePos := (true, true)

/-- Lower weight bound on the hom space from `x` to `y`: `1` on `(0, 1) → (1, 1)`, `0` otherwise. -/
@[expose] def lo (x y : SquarePos) : ℕ := if x = v01 ∧ y = v11 then 1 else 0

/-- Upper weight bound on the hom space from `x` to `y`: `1` on `(0, 1) → (1, 1)` and
`(0, 0) → (1, 1)`, `0` otherwise. -/
@[expose] def hi (x y : SquarePos) : ℕ := if (x = v01 ∨ x = v00) ∧ y = v11 then 1 else 0

private theorem lo_le_hi : ∀ x y : SquarePos, lo x y ≤ hi x y := by decide
private theorem lo_add : ∀ x y z : SquarePos, x ≤ y → y ≤ z → lo x z ≤ lo x y + lo y z := by decide
private theorem hi_add : ∀ x y z : SquarePos, x ≤ y → y ≤ z → hi x y + hi y z ≤ hi x z := by decide
private theorem diag_zero : ∀ x : SquarePos, lo x x = 0 ∧ hi x x = 0 := by decide

/-- Hom spaces of the topological interval resolution: every nonempty hom is a genuine closed
real interval `[lo x y, hi x y] ⊆ ℝ` with the subspace topology, and incomparable pairs have
empty hom spaces. -/
abbrev ResolutionHom (x y : SquarePos) :=
  { t : ℝ // x ≤ y ∧ (lo x y : ℝ) ≤ t ∧ t ≤ (hi x y : ℝ) }

/-- Hom spaces of the underlying thin commuting square, as subspaces of `ℝ`. -/
abbrev SquareHom (x y : SquarePos) :=
  { t : ℝ // x ≤ y ∧ t = 0 }

instance instSubsingletonSquareHom (x y : SquarePos) : Subsingleton (SquareHom x y) :=
  ⟨fun a b ↦ Subtype.ext (a.property.2.trans b.property.2.symm)⟩

/-- Every hom space of the interval resolution is compact. -/
theorem compactSpace_resolutionHom (x y : SquarePos) : CompactSpace (ResolutionHom x y) := by
  apply (isCompact_iff_compactSpace
    (s := { t : ℝ | x ≤ y ∧ (lo x y : ℝ) ≤ t ∧ t ≤ (hi x y : ℝ) })).mp
  by_cases h : x ≤ y
  · convert isCompact_Icc (a := (lo x y : ℝ)) (b := (hi x y : ℝ)) using 1
    ext t
    simp [h]
  · simp [h]

/-- Every hom space of the interval resolution is Hausdorff. -/
theorem t2Space_resolutionHom (x y : SquarePos) : T2Space (ResolutionHom x y) :=
  inferInstance

/-- Every hom space of the commuting square is compact. -/
theorem compactSpace_squareHom (x y : SquarePos) : CompactSpace (SquareHom x y) := by
  apply (isCompact_iff_compactSpace (s := { t : ℝ | x ≤ y ∧ t = 0 })).mp
  by_cases h : x ≤ y <;> simp [h]

/-- Every hom space of the commuting square is Hausdorff. -/
theorem t2Space_squareHom (x y : SquarePos) : T2Space (SquareHom x y) :=
  inferInstance

/-- Every hom space of the commuting square is discrete. -/
theorem discreteTopology_squareHom (x y : SquarePos) : DiscreteTopology (SquareHom x y) :=
  inferInstance

/-- The identity arrow in `ResolutionHom x x`, at weight `0`. -/
@[expose] def resolutionId (x : SquarePos) : ResolutionHom x x :=
  ⟨0, le_rfl, by simp [(diag_zero x).1], by simp⟩

/-- The identity arrow in `SquareHom x x`. -/
@[expose] def squareId (x : SquarePos) : SquareHom x x :=
  ⟨0, le_rfl, rfl⟩

/-- The unique arrow in `SquareHom x y` when `x ≤ y`. -/
@[expose] def squareArrow (x y : SquarePos) (h : x ≤ y) : SquareHom x y :=
  ⟨0, h, rfl⟩

/-- Composition in the interval resolution is literal addition of real weights. -/
@[expose] def resolutionComp (x y z : SquarePos) :
    C(ResolutionHom x y × ResolutionHom y z, ResolutionHom x z) :=
  ⟨fun ⟨f, g⟩ ↦ ⟨f.val + g.val, le_trans f.property.1 g.property.1,
    by
      have h : (lo x z : ℝ) ≤ lo x y + lo y z := by
        exact_mod_cast lo_add x y z f.property.1 g.property.1
      exact h.trans (add_le_add f.property.2.1 g.property.2.1),
    by
      have h : (hi x y : ℝ) + hi y z ≤ hi x z := by
        exact_mod_cast hi_add x y z f.property.1 g.property.1
      exact (add_le_add f.property.2.2 g.property.2.2).trans h⟩,
    by fun_prop⟩

/-- Composition in the thin commuting square. -/
@[expose] def squareComp (x y z : SquarePos) :
    C(SquareHom x y × SquareHom y z, SquareHom x z) :=
  ⟨fun ⟨f, g⟩ ↦ ⟨0, le_trans f.property.1 g.property.1, rfl⟩, continuous_const.subtype_mk _⟩

/-- The local projection from the interval resolution to the commuting square. -/
@[expose] def homProj (x y : SquarePos) : C(ResolutionHom x y, SquareHom x y) :=
  ⟨fun f ↦ ⟨0, f.property.1, rfl⟩, continuous_const.subtype_mk _⟩

/-- The constant local section sending the unique arrow to the lower endpoint `lo x y`. -/
@[expose] def homSect (x y : SquarePos) : C(SquareHom x y, ResolutionHom x y) :=
  ⟨fun f ↦ ⟨lo x y, f.property.1, le_rfl, by exact_mod_cast lo_le_hi x y⟩,
    continuous_const.subtype_mk _⟩

/-- Every local projection is a homotopy equivalence via straight-line deformation retraction. -/
def homProj_homotopyEquiv (x y : SquarePos) :
    ContinuousMap.HomotopyEquiv (ResolutionHom x y) (SquareHom x y) where
  toFun := homProj x y
  invFun := homSect x y
  left_inv := by
    refine ⟨{ toFun := fun ⟨t, f⟩ ↦ ⟨(1 - (t : ℝ)) * lo x y + (t : ℝ) * f.val,
                f.property.1, ?_, ?_⟩
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr f.property.2.1)]
    · have lh : (lo x y : ℝ) ≤ hi x y := by exact_mod_cast lo_le_hi x y
      nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr lh),
        mul_nonneg t.2.1 (sub_nonneg.mpr f.property.2.2)]
    · intro f
      apply Subtype.ext
      simp [homSect, homProj]
    · intro f
      apply Subtype.ext
      simp
  right_inv := by
    have h : (homProj x y).comp (homSect x y) = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro _
      exact Subsingleton.elim _ _
    rw [h]

/-- Every local projection is a weak homotopy equivalence in the Book's sense. -/
theorem homProj_isWeakHomotopyEquivalence (x y : SquarePos) :
    IsWeakHomotopyEquivalence (homProj x y) := by
  let e := homProj_homotopyEquiv x y
  exact isWeakHomotopyEquivalence_of_homotopyInverse _ e.invFun e.left_inv.some e.right_inv.some

/-- Every local projection has the homotopy lifting property against every topological space
(including empty hom spaces). -/
theorem homProj_lifts_homotopies (x y : SquarePos) {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, ResolutionHom x y)) (h : C(I × Z, SquareHom x y)) :
    ∃ l : C(I × Z, ResolutionHom x y), (∀ z, l (0, z) = f z) ∧ (homProj x y).comp l = h := by
  refine ⟨f.comp ContinuousMap.snd, fun _ ↦ rfl, ?_⟩
  apply ContinuousMap.ext
  intro _
  exact Subsingleton.elim _ _

/-- The hom space `ResolutionHom x y` as an object of `CompactlyGeneratedWeakHausdorff.{0}`. -/
@[expose] def cgResolutionHom (x y : SquarePos) : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (ResolutionHom x y), isWeakHausdorff_of_t2 (ResolutionHom x y)⟩

/-- The hom space `SquareHom x y` as an object of `CompactlyGeneratedWeakHausdorff.{0}`. -/
@[expose] def cgSquareHom (x y : SquarePos) : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (SquareHom x y), isWeakHausdorff_of_t2 (SquareHom x y)⟩

/-- Because every hom space is compact Hausdorff, the compactly generated product topology on
`cgResolutionHom x y ⊗ cgResolutionHom y z` coincides with the ordinary product topology. -/
theorem cgProduct_resolutionHom_topology_eq (x y z : SquarePos) :
    TopologicalSpace.compactlyGenerated.{0} (ResolutionHom x y × ResolutionHom y z) =
      (inferInstance : TopologicalSpace (ResolutionHom x y × ResolutionHom y z)) := by
  let _ : CompactSpace (ResolutionHom x y) := compactSpace_resolutionHom x y
  let _ : UCompactlyGeneratedSpace.{0} (ResolutionHom x y × ResolutionHom y z) :=
    compactlyGenerated_prod_of_compactHausdorff (ResolutionHom x y) (ResolutionHom y z)
  exact eq_compactlyGenerated.symm

/-- The long hom space `ResolutionHom v00 v11` is homeomorphic to the unit interval `[0, 1]`. -/
@[expose] def longHomHomeo : ResolutionHom v00 v11 ≃ₜ I where
  toFun f := ⟨f.val, by simpa [lo] using f.property.2.1, by simpa [hi] using f.property.2.2⟩
  invFun t := ⟨t.val, by decide, by simpa [lo] using t.property.1, by simpa [hi] using t.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- Every local projection lifts against every Euclidean disk boundary inclusion `∂𝔻 n ↪ 𝔻 n`,
including `n = 0` (`∅ ↪ *`) and empty hom spaces. -/
theorem homProj_hasLiftingProperty_diskBoundary (x y : SquarePos) (n : ℕ) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{0} n) (TopCat.ofHom (homProj x y)) := by
  constructor
  intro f g sq
  by_cases hxy : x ≤ y
  · cases n with
    | zero =>
      have hEmpty : IsEmpty (TopCat.diskBoundary.{0} 0) :=
        ⟨fun u ↦ by simpa [Subsingleton.elim u.down.1 0] using u.down.2⟩
      let pt : ResolutionHom x y := ⟨lo x y, hxy, le_rfl, by exact_mod_cast lo_le_hi x y⟩
      let l : TopCat.disk.{0} 0 ⟶ TopCat.of (ResolutionHom x y) :=
        TopCat.ofHom (ContinuousMap.const _ pt)
      refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
      · apply ConcreteCategory.hom_ext
        intro u
        exact hEmpty.elim u
      · apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := SquareHom x y) _ _
    | succ k =>
      let f₀ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ResolutionHom x y) :=
        ⟨fun s ↦ f (ULift.up s), f.hom.continuous.comp continuous_uliftUp⟩
      let pt : ResolutionHom x y := ⟨lo x y, hxy, le_rfl, by exact_mod_cast lo_le_hi x y⟩
      have hNull : ∃ c : ResolutionHom x y, f₀.Homotopic (ContinuousMap.const _ c) := by
        refine ⟨pt, ⟨{
          toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) * (f₀ p.2).val + (p.1 : ℝ) * lo x y, hxy, ?_, ?_⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun s ↦ by apply Subtype.ext; simp
          map_one_left := fun s ↦ by apply Subtype.ext; simp [pt] }⟩⟩
        · nlinarith [mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr (f₀ p.2).property.2.1)]
        · have lh : (lo x y : ℝ) ≤ hi x y := by exact_mod_cast lo_le_hi x y
          nlinarith [mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr (f₀ p.2).property.2.2),
            mul_nonneg p.1.2.1 (sub_nonneg.mpr lh)]
      obtain ⟨l₀, hl₀⟩ :=
        (HigherToposTheory.SphereExtendsToBall.homotopic_const_iff_exists_extension k f₀).mp hNull
      let l : TopCat.disk.{0} (k + 1) ⟶ TopCat.of (ResolutionHom x y) :=
        TopCat.ofHom ⟨fun z ↦ l₀ z.down, l₀.continuous.comp continuous_uliftDown⟩
      refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
      · apply ConcreteCategory.hom_ext
        intro s
        have hsp : (TopCat.diskBoundaryInclusion.{0} (k + 1) s).down =
            HigherToposTheory.SphereExtendsToBall.sphereInclusion k s.down :=
          Subtype.ext (HigherToposTheory.SphereExtendsToBall.sphereInclusion_val k s.down).symm
        change l₀ (TopCat.diskBoundaryInclusion.{0} (k + 1) s).down = f₀ s.down
        rw [hsp]
        exact DFunLike.congr_fun hl₀ s.down
      · apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := SquareHom x y) _ _
  · let z₀ : TopCat.disk.{0} n := ULift.up ⟨0, by simp⟩
    exact (hxy (g z₀).property.1).elim

/-- Every local projection lifts against every realized simplicial boundary inclusion in `CG`. -/
theorem cgProj_hasLiftingProperty_boundary (x y : SquarePos) (n : ℕ) :
    HasLiftingProperty
      (cgGeometricRealization.map (SSet.boundary.{0} n).ι)
      (cgHom (X := cgResolutionHom x y) (Y := cgSquareHom x y) (homProj x y)) := by
  let _ : HasLiftingProperty (TopCat.diskBoundaryInclusion.{0} n)
      (cgForgetToTop.map (cgHom (X := cgResolutionHom x y) (Y := cgSquareHom x y) (homProj x y))) :=
    homProj_hasLiftingProperty_diskBoundary x y n
  have hTop : HasLiftingProperty (toTop.map (SSet.boundary.{0} n).ι)
      (cgForgetToTop.map (cgHom (X := cgResolutionHom x y) (Y := cgSquareHom x y) (homProj x y))) :=
    HasLiftingProperty.of_arrow_iso_left (RealizedSimplex.boundaryArrowIso.{0} n).symm _
  constructor
  intro f g sq
  have sqTop : CommSq (cgForgetToTop.map f) (toTop.map (SSet.boundary.{0} n).ι)
      (cgForgetToTop.map (cgHom (X := cgResolutionHom x y) (Y := cgSquareHom x y) (homProj x y)))
      (cgForgetToTop.map g) :=
    ⟨by
      change cgForgetToTop.map f ≫ cgForgetToTop.map _ =
        cgForgetToTop.map (cgGeometricRealization.map (SSet.boundary.{0} n).ι) ≫ cgForgetToTop.map g
      rw [← cgForgetToTop.map_comp, ← cgForgetToTop.map_comp, sq.w]⟩
  obtain ⟨lift⟩ := (hTop.sq_hasLift sqTop).exists_lift
  let lTop : cgForgetToTop.obj (cgGeometricRealization.obj (SSet.stdSimplex.obj (SimplexCategory.mk n))) ⟶
      cgForgetToTop.obj (cgResolutionHom x y) := lift.l
  refine ⟨⟨⟨cgForgetToTopFullyFaithful.preimage lTop, ?_, ?_⟩⟩⟩
  · apply cgForgetToTopFullyFaithful.map_injective
    rw [cgForgetToTop.map_comp, cgForgetToTopFullyFaithful.map_preimage]
    exact lift.fac_left
  · apply cgForgetToTopFullyFaithful.map_injective
    rw [cgForgetToTop.map_comp, cgForgetToTopFullyFaithful.map_preimage]
    exact lift.fac_right

/-- Under the Book's Kan–Quillen model structure on `SSet.{0}`, `cgSingular` sends every local
projection of `intervalResolution` to a trivial Kan fibration. -/
theorem cgProj_trivialFibration_singular (x y : SquarePos) :
    trivialFibrations SSet.{0}
      (cgSingular.map (cgHom (X := cgResolutionHom x y) (Y := cgSquareHom x y) (homProj x y))) := by
  rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.I, MorphismProperty.ofHoms_iff] at hi
  obtain ⟨n, hn⟩ := hi
  have hLift : HasLiftingProperty (SSet.boundary.{0} n).ι
      (cgSingular.map (cgHom (X := cgResolutionHom x y) (Y := cgSquareHom x y) (homProj x y))) :=
    (cgGeometricRealizationAdjunction.hasLiftingProperty_iff _ _).1
      (cgProj_hasLiftingProperty_boundary x y n)
  exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hn.symm) _).1 hLift

/-! ### The CGWH-enriched topological categories and projection -/

/-- Object wrapper for the topological interval resolution. -/
structure ResolutionObj where
  /-- Coordinate in the commuting square `Bool × Bool`. -/
  pos : SquarePos
deriving DecidableEq

/-- Object wrapper for the discrete commuting square. -/
structure SquareObj where
  /-- Coordinate in the commuting square `Bool × Bool`. -/
  pos : SquarePos
deriving DecidableEq

/-- The topological interval resolution of the commuting square as a genuine CGWH-enriched
`TopologicalCategory.{0, 0}` with compact Hausdorff hom spaces and additive composition. -/
@[expose] def intervalResolution : TopologicalCategory.{0, 0} where
  Obj := ResolutionObj
  enrichment :=
    { Hom := fun x y ↦ cgResolutionHom x.pos y.pos
      id := fun x ↦ cgHom (ContinuousMap.const _ (resolutionId x.pos))
      comp := fun x y z ↦ cgHom ⟨(resolutionComp x.pos y.pos z.pos).toFun,
        continuous_le_dom (compactGeneration_refines _) (resolutionComp x.pos y.pos z.pos).continuous⟩
      id_comp := fun x y ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        apply Subtype.ext
        exact zero_add f.val
      comp_id := fun x y ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro f
        apply Subtype.ext
        exact add_zero f.val
      assoc := fun x y z w ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro v
        apply Subtype.ext
        exact add_assoc v.1.val v.2.1.val v.2.2.val }

/-- The discrete commuting square `[1] × [1]` as a genuine CGWH-enriched
`TopologicalCategory.{0, 0}`. -/
@[expose] def commutingSquare : TopologicalCategory.{0, 0} where
  Obj := SquareObj
  enrichment :=
    { Hom := fun x y ↦ cgSquareHom x.pos y.pos
      id := fun x ↦ cgHom (ContinuousMap.const _ (squareId x.pos))
      comp := fun x y z ↦ cgHom ⟨(squareComp x.pos y.pos z.pos).toFun,
        continuous_le_dom (compactGeneration_refines _) (squareComp x.pos y.pos z.pos).continuous⟩
      id_comp := fun _ _ ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := SquareHom _ _) _ _
      comp_id := fun _ _ ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := SquareHom _ _) _ _
      assoc := fun _ _ _ _ ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := SquareHom _ _) _ _ }

/-- The coordinate-preserving enriched projection from the interval resolution to the commuting
square. -/
@[expose] def projection : intervalResolution ⟶ commutingSquare where
  obj x := ⟨x.pos⟩
  map x y := cgHom (homProj x.pos y.pos)
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact Subsingleton.elim (α := SquareHom _ _) _ _
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact Subsingleton.elim (α := SquareHom _ _) _ _

/-- `projection` is a weak equivalence of topological categories (HTT Definition 1.1.3.6). -/
theorem projection_isGeometricEquivalence :
    TopologicalCategory.IsGeometricEquivalence projection := by
  rw [TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence]
  exact ⟨fun x y ↦ homProj_isWeakHomotopyEquivalence x.pos y.pos,
    fun d ↦ ⟨⟨d.pos⟩, ⟨Iso.refl _⟩⟩⟩

/-- Control: reverse hom space from `(1, 0)` to `(0, 0)` in `intervalResolution` is empty. -/
theorem isEmpty_resolutionHom_reverse :
    IsEmpty (homSpace (C := intervalResolution) ⟨v10⟩ ⟨v00⟩) :=
  ⟨fun f ↦ (by decide : ¬ v10 ≤ v00) f.property.1⟩

/-- Control: reverse hom space from `(1, 0)` to `(0, 0)` in `commutingSquare` is empty. -/
theorem isEmpty_squareHom_reverse :
    IsEmpty (homSpace (C := commutingSquare) ⟨v10⟩ ⟨v00⟩) :=
  ⟨fun f ↦ (by decide : ¬ v10 ≤ v00) f.property.1⟩

/-- The lower horizontal edge of the interval resolution, carrying weight `0`. -/
@[expose] def lowerEdge : homSpace (C := intervalResolution) ⟨v00⟩ ⟨v10⟩ :=
  ⟨0, by decide, by norm_num [lo], by norm_num [hi]⟩

/-- The upper horizontal edge of the interval resolution, carrying weight `1`. -/
@[expose] def upperEdge : homSpace (C := intervalResolution) ⟨v01⟩ ⟨v11⟩ :=
  ⟨1, by decide, by norm_num [lo], by norm_num [hi]⟩

/-- The left vertical edge of the interval resolution, carrying weight `0`. -/
@[expose] def westEdge : homSpace (C := intervalResolution) ⟨v00⟩ ⟨v01⟩ :=
  ⟨0, by decide, by norm_num [lo], by norm_num [hi]⟩

/-- The right vertical edge of the interval resolution, carrying weight `0`. -/
@[expose] def eastEdge : homSpace (C := intervalResolution) ⟨v10⟩ ⟨v11⟩ :=
  ⟨0, by decide, by norm_num [lo], by norm_num [hi]⟩

/-- Control: the midpoint of weight `1 / 2` in the long hom space of `intervalResolution`. -/
@[expose] def midpoint : homSpace (C := intervalResolution) ⟨v00⟩ ⟨v11⟩ :=
  ⟨1 / 2, by decide, by norm_num [lo], by norm_num [hi]⟩

/-- Composition of points in `intervalResolution` adds their real weights. -/
@[simp] theorem composePoints_intervalResolution_val {x y z : intervalResolution}
    (f : homSpace (C := intervalResolution) x y) (g : homSpace (C := intervalResolution) y z) :
    (composePoints (C := intervalResolution) f g).val = f.val + g.val := by
  rfl

/-- The lower-then-right composite lands at endpoint `0` of `[0, 1]`. -/
theorem longHomHomeo_lowerEast :
    longHomHomeo (composePoints (C := intervalResolution) lowerEdge eastEdge) = 0 := by
  apply Subtype.ext
  exact (composePoints_intervalResolution_val lowerEdge eastEdge).trans
    (by norm_num [lowerEdge, eastEdge])

/-- The left-then-upper composite lands at endpoint `1` of `[0, 1]`. -/
theorem longHomHomeo_westUpper :
    longHomHomeo (composePoints (C := intervalResolution) westEdge upperEdge) = 1 := by
  apply Subtype.ext
  exact (composePoints_intervalResolution_val westEdge upperEdge).trans
    (by norm_num [westEdge, upperEdge])

/-- Control: the midpoint lies in the same projection fiber as both composites and equals
neither. -/
theorem midpoint_distinct_and_same_fiber :
    midpoint ≠ composePoints (C := intervalResolution) lowerEdge eastEdge ∧
      midpoint ≠ composePoints (C := intervalResolution) westEdge upperEdge ∧
      cgContinuousMap (projection.map ⟨v00⟩ ⟨v11⟩) midpoint =
        cgContinuousMap (projection.map ⟨v00⟩ ⟨v11⟩)
          (composePoints (C := intervalResolution) lowerEdge eastEdge) := by
  refine ⟨?_, ?_, Subsingleton.elim (α := SquareHom v00 v11) _ _⟩
  · intro h
    have hv := (congrArg Subtype.val h).trans (composePoints_intervalResolution_val lowerEdge eastEdge)
    norm_num [midpoint, lowerEdge, eastEdge] at hv
  · intro h
    have hv := (congrArg Subtype.val h).trans (composePoints_intervalResolution_val westEdge upperEdge)
    norm_num [midpoint, westEdge, upperEdge] at hv

/-- An explicit path in the long hom space `homSpace ⟨v00⟩ ⟨v11⟩` connecting the two composites. -/
@[expose] def commutingPath :
    Path (composePoints (C := intervalResolution) lowerEdge eastEdge)
      (composePoints (C := intervalResolution) westEdge upperEdge) where
  toFun t := longHomHomeo.symm t
  continuous_toFun := longHomHomeo.symm.continuous
  source' := by
    apply Subtype.ext
    have h0 : (longHomHomeo.symm 0).val = 0 := by norm_num [longHomHomeo]
    exact h0.trans ((composePoints_intervalResolution_val lowerEdge eastEdge).trans
      (by norm_num [lowerEdge, eastEdge])).symm
  target' := by
    apply Subtype.ext
    have h1 : (longHomHomeo.symm 1).val = 1 := by norm_num [longHomHomeo]
    exact h1.trans ((composePoints_intervalResolution_val westEdge upperEdge).trans
      (by norm_num [westEdge, upperEdge])).symm

/-! ### Impossibility of a strict enriched section -/

private def left0 : SquareHom v00 v10 := squareArrow v00 v10 (by decide)
private def left1 : SquareHom v10 v11 := squareArrow v10 v11 (by decide)
private def right0 : SquareHom v00 v01 := squareArrow v00 v01 (by decide)
private def right1 : SquareHom v01 v11 := squareArrow v01 v11 (by decide)

/-- No CGWH-enriched functor `commutingSquare ⟶ intervalResolution` can preserve object
coordinates. -/
theorem noFixedSection (F : commutingSquare ⟶ intervalResolution)
    (h : ∀ x : SquarePos, (F.obj ⟨x⟩).pos = x) : False := by
  let lift {x y : SquarePos} (v : SquareHom x y) : ResolutionHom x y := by
    have hv : ResolutionHom (F.obj ⟨x⟩).pos (F.obj ⟨y⟩).pos := cgContinuousMap (F.map ⟨x⟩ ⟨y⟩) v
    exact ⟨hv.val, by simpa [h] using hv.property⟩
  have scalar {x y z : SquarePos} (f : SquareHom x y) (g : SquareHom y z) :
      (lift (squareComp x y z (f, g))).val = (lift f).val + (lift g).val := by
    have eqv := congrArg (fun k ↦ cgContinuousMap k (f, g)) (F.map_comp ⟨x⟩ ⟨y⟩ ⟨z⟩)
    exact congrArg Subtype.val eqv
  have weight {x y : SquarePos} (f : SquareHom x y) (e : lo x y = hi x y) :
      (lift f).val = lo x y :=
    le_antisymm ((lift f).property.2.2.trans_eq (congrArg (Nat.cast : ℕ → ℝ) e.symm))
      (lift f).property.2.1
  have a := weight left0 (by decide)
  have b := weight left1 (by decide)
  have c := weight right0 (by decide)
  have d := weight right1 (by decide)
  have bad := congrArg (fun k : SquareHom v00 v11 ↦ (lift k).val)
    (Subsingleton.elim (squareComp v00 v10 v11 (left0, left1))
      (squareComp v00 v01 v11 (right0, right1)))
  change (lift (squareComp v00 v10 v11 (left0, left1))).val =
    (lift (squareComp v00 v01 v11 (right0, right1))).val at bad
  rw [scalar, scalar, a, b, c, d] at bad
  norm_num [lo] at bad

/-- `projection : intervalResolution ⟶ commutingSquare` admits no strict enriched functorial
section. -/
theorem noSection (F : commutingSquare ⟶ intervalResolution)
    (h : F ≫ projection = 𝟙 commutingSquare) : False :=
  noFixedSection F (fun x ↦ congrArg (fun (e : commutingSquare ⟶ commutingSquare) ↦ (e.obj ⟨x⟩).pos) h)

/-! ### Binary product universal property `[1] × [1]` in `TopologicalCategory.{0, 0}` -/

private abbrev WObj := HigherToposTheory.EnrichedModel.WalkingArrow.Obj.{0}
  (𝟙_ CompactlyGeneratedWeakHausdorff.{0})

private def flag : WObj → Bool
  | .source => false
  | .target => true

private def ofFlag : Bool → WObj
  | false => .source
  | true => .target

private theorem ofFlag_flag (x : WObj) : ofFlag (flag x) = x := by
  cases x <;> rfl

private theorem flag_ofFlag (b : Bool) : flag (ofFlag b) = b := by
  cases b <;> rfl

private theorem wLe {x y : WObj} (t : homSpace (C := walkingArrow) x y) : flag x ≤ flag y := by
  cases x <;> cases y <;> first | decide | exact (noInitialPoint t).elim

private def mkFor {x y : Bool} (h : x ≤ y) : homSpace (C := walkingArrow) (ofFlag x) (ofFlag y) := by
  cases x <;> cases y <;> first | exact PUnit.unit | exact (by decide : ¬ true ≤ false).elim h

private instance instSubsingletonWalkingHom (x y : WObj) :
    Subsingleton (homSpace (C := walkingArrow) x y) := by
  cases x <;> cases y
  · exact inferInstanceAs (Subsingleton PUnit.{1})
  · exact inferInstanceAs (Subsingleton PUnit.{1})
  · exact ⟨fun t _ ↦ (noInitialPoint t).elim⟩
  · exact inferInstanceAs (Subsingleton PUnit.{1})

private theorem wThin {x y : WObj} {K : CompactlyGeneratedWeakHausdorff.{0}}
    (f g : K ⟶ (x ⟶[CompactlyGeneratedWeakHausdorff.{0}] y)) : f = g := by
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro _
  exact Subsingleton.elim (α := homSpace (C := walkingArrow) x y) _ _

private theorem wExt {C : TopologicalCategory.{0, 0}} {F G : C ⟶ walkingArrow}
    (h : ∀ x : C, F.obj x = G.obj x) : F = G :=
  EnrichedFunctor.ext _ h (fun _ _ ↦ wThin _ _)

/-- A monotone projection from the commuting square to the walking arrow. -/
def coordinate (k : SquarePos → Bool) (hk : Monotone k) :
    commutingSquare ⟶ walkingArrow where
  obj x := ofFlag (k x.pos)
  map x y := cgHom ⟨fun t ↦ mkFor (hk (show x.pos ≤ y.pos from t.property.1)), by
    change Continuous (fun (t : SquareHom x.pos y.pos) ↦ mkFor (hk t.property.1))
    let _ := instSubsingletonWalkingHom (ofFlag (k x.pos)) (ofFlag (k y.pos))
    exact continuous_of_indiscreteTopology⟩
  map_id _ := wThin _ _
  map_comp _ _ _ := wThin _ _

/-- First product projection `[1] × [1] ⟶ [1]` in `TopologicalCategory.{0, 0}`. -/
def fst : commutingSquare ⟶ walkingArrow :=
  coordinate Prod.fst (fun _ _ h ↦ h.1)

/-- Second product projection `[1] × [1] ⟶ [1]` in `TopologicalCategory.{0, 0}`. -/
def snd : commutingSquare ⟶ walkingArrow :=
  coordinate Prod.snd (fun _ _ h ↦ h.2)

/-- Object action of `fst` on the commuting square. -/
@[simp] theorem fst_obj (x : SquareObj) :
    fst.obj x = match x.pos.1 with | false => .source | true => .target := by
  rcases x with ⟨⟨a, b⟩⟩
  cases a <;> rfl

/-- Object action of `snd` on the commuting square. -/
@[simp] theorem snd_obj (x : SquareObj) :
    snd.obj x = match x.pos.2 with | false => .source | true => .target := by
  rcases x with ⟨⟨a, b⟩⟩
  cases b <;> rfl

/-- Pairing of two CGWH-enriched functors into `walkingArrow` against an arbitrary
`TopologicalCategory.{0, 0}` source. -/
def pair {C : TopologicalCategory.{0, 0}} (F G : C ⟶ walkingArrow) :
    C ⟶ commutingSquare where
  obj x := ⟨flag (F.obj x), flag (G.obj x)⟩
  map x y := cgHom ⟨fun t ↦ ⟨0, ⟨wLe (cgContinuousMap (F.map x y) t),
    wLe (cgContinuousMap (G.map x y) t)⟩, rfl⟩, continuous_const.subtype_mk _⟩
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact Subsingleton.elim (α := SquareHom _ _) _ _
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact Subsingleton.elim (α := SquareHom _ _) _ _

/-- `commutingSquare` is the categorical binary product `walkingArrow × walkingArrow` in
`HigherToposTheory.TopologicalCategory.{0, 0}`. -/
def commutingSquareIsProduct : IsLimit (BinaryFan.mk fst snd) :=
  BinaryFan.isLimitMk (fun c ↦ pair c.fst c.snd)
    (fun c ↦ wExt (fun x ↦ ofFlag_flag (c.fst.obj x)))
    (fun c ↦ wExt (fun x ↦ ofFlag_flag (c.snd.obj x)))
    (by
      intro c m h k
      refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun _ _ ↦ by
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro _
        exact Subsingleton.elim (α := SquareHom _ _) _ _)
      have hh := congrArg (fun (e : c.pt ⟶ walkingArrow) ↦ flag (e.obj x)) h
      have kk := congrArg (fun (e : c.pt ⟶ walkingArrow) ↦ flag (e.obj x)) k
      change flag (ofFlag (m.obj x).pos.1) = _ at hh
      change flag (ofFlag (m.obj x).pos.2) = _ at kk
      rw [flag_ofFlag] at hh kk
      exact congrArg SquareObj.mk (Prod.ext hh kk))

/-! ### Cofibrancy tests and right lifting classes in `TopologicalCategory.{0, 0}` -/

/-- Objectwise and hom-pointwise surjectivity for a morphism of topological categories. -/
@[expose] def ObjHomOnto {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D) : Prop :=
  Function.Surjective F.obj ∧ ∀ (x y : C), Function.Surjective (cgContinuousMap (F.map x y))

/-- The walking arrow lifts against every object- and hom-surjective morphism in
`TopologicalCategory.{0, 0}`. -/
theorem walkingArrow_lifts {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D)
    (hF : ObjHomOnto F) (G : walkingArrow ⟶ D) :
    ∃ H : walkingArrow ⟶ C, H ≫ F = G := by
  obtain ⟨x, hx⟩ := hF.1 (G.obj .source)
  obtain ⟨y, hy⟩ := hF.1 (G.obj .target)
  let hxy : (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{0}] F.obj y) =
      (G.obj .source ⟶[CompactlyGeneratedWeakHausdorff.{0}] G.obj .target) := by
    rw [hx, hy]
  let f : 𝟙_ CompactlyGeneratedWeakHausdorff.{0} ⟶
      (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{0}] F.obj y) :=
    G.map .source .target ≫ eqToHom hxy.symm
  obtain ⟨v, hv⟩ := hF.2 x y (cgContinuousMap f PUnit.unit)
  let r : 𝟙_ CompactlyGeneratedWeakHausdorff.{0} ⟶
      (x ⟶[CompactlyGeneratedWeakHausdorff.{0}] y) :=
    cgHom (ContinuousMap.const _ v)
  have hr : r ≫ F.map x y = f := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact hv
  refine ⟨HigherToposTheory.EnrichedModel.WalkingArrow.desc
      (𝟙_ CompactlyGeneratedWeakHausdorff.{0}) x y r,
    HigherToposTheory.EnrichedModel.WalkingArrow.ext _ hx hy ?_⟩
  change (r ≫ F.map x y) ≫ eqToHom hxy = _
  rw [hr]
  change (G.map .source .target ≫ eqToHom hxy.symm) ≫ eqToHom hxy = G.map .source .target
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- `projection` is surjective on objects and on every hom space. -/
theorem projection_objHomOnto : ObjHomOnto projection :=
  ⟨fun x ↦ ⟨⟨x.pos⟩, rfl⟩,
    fun x y g ↦ ⟨homSect x.pos y.pos g, Subsingleton.elim (α := SquareHom _ _) _ _⟩⟩

/-- Object-cofibrancy test against a right morphism class `J` in `TopologicalCategory.{0, 0}`. -/
@[expose] def ObjectLLP (J : MorphismProperty TopologicalCategory.{0, 0})
    (X : TopologicalCategory.{0, 0}) : Prop :=
  ∀ {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D), J F → ∀ f : X ⟶ D, ∃ g : X ⟶ C, g ≫ F = f

/-- `ObjectLLP J X` is equivalent to the left lifting property of the unique map from any initial
topological category to `X` against every morphism in `J`. -/
theorem objectLLP_iff_initial {Init : TopologicalCategory.{0, 0}} (hI : IsInitial Init)
    (J : MorphismProperty TopologicalCategory.{0, 0}) (X : TopologicalCategory.{0, 0}) :
    ObjectLLP J X ↔ ∀ {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D), J F →
      HasLiftingProperty (hI.to X) F := by
  constructor
  · intro h C D F hF
    constructor
    intro a b _
    obtain ⟨g, hg⟩ := h F hF b
    exact ⟨⟨⟨g, hI.hom_ext _ _, hg⟩⟩⟩
  · intro h C D F hF f
    have sq : CommSq (hI.to C) (hI.to X) F f := ⟨hI.hom_ext _ _⟩
    obtain ⟨s⟩ := ((h F hF).sq_hasLift sq).exists_lift
    exact ⟨s.l, s.fac_right⟩

/-- For any right class `J` in `TopologicalCategory.{0, 0}` containing `projection` and consisting
of object- and hom-surjective functors, `walkingArrow` is `J`-cofibrant while its binary product
`commutingSquare` is not. -/
theorem cofibrant_not_product (J : MorphismProperty TopologicalCategory.{0, 0})
    (hp : J projection)
    (hJ : ∀ {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D), J F → ObjHomOnto F) :
    ObjectLLP J walkingArrow ∧ ¬ ObjectLLP J commutingSquare := by
  refine ⟨fun F hF ↦ walkingArrow_lifts F (hJ F hF), fun h ↦ ?_⟩
  obtain ⟨G, hG⟩ := h projection hp (𝟙 commutingSquare)
  exact noSection G hG

/-! #### Right class 1: Acyclic cubical Serre fibrations -/

/-- Component-surjectivity and path lifting imply literal surjectivity on points. -/
theorem surjective_of_component_and_path {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U, V)) (hc : ∀ v, ∃ u, Joined (f u) v)
    (hl : ∀ u (g : C(I, V)), g 0 = f u → ∃ H : C(I, U), H 0 = u ∧ f.comp H = g) :
    Function.Surjective f := by
  intro v
  obtain ⟨u, ⟨path⟩⟩ := hc v
  obtain ⟨H, _, h⟩ := hl u path.toContinuousMap path.source
  exact ⟨H 1, (congrArg (fun k : C(I, V) ↦ k 1) h).trans path.target⟩

/-- Cubical Serre fibration property: homotopy lifting against every finite cube `I^n`,
including the `0`-cube. -/
@[expose] def CubicalSerre {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U, V)) : Prop :=
  ∀ n : ℕ, ∀ g : C(Fin n → I, U), ∀ h : C(I × (Fin n → I), V),
    (∀ z, h (0, z) = f (g z)) →
      ∃ l : C(I × (Fin n → I), U), (∀ z, l (0, z) = g z) ∧ f.comp l = h

/-- An acyclic cubical Serre fibration is surjective on points, derived from `π₀`-surjectivity
and `0`-cube path lifting. -/
theorem surjective_of_acyclicSerre {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U, V)) (hw : IsWeakHomotopyEquivalence f) (hs : CubicalSerre f) :
    Function.Surjective f := by
  apply surjective_of_component_and_path f
  · intro v
    obtain ⟨a, ha⟩ := hw.1.surjective (ZerothHomotopy.mk v)
    obtain ⟨u, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ⟨u, Quotient.exact ha⟩
  · intro u g hg
    let z : Fin 0 → I := Fin.elim0
    obtain ⟨l, hl, he⟩ := hs 0 (ContinuousMap.const _ u) (g.comp ContinuousMap.fst) (fun _ ↦ hg)
    refine ⟨l.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ z)), hl z, ?_⟩
    apply ContinuousMap.ext
    intro t
    exact congrArg (fun k : C(I × (Fin 0 → I), V) ↦ k (t, z)) he

/-- The right class of object-surjective topological functors that are homwise weak homotopy
equivalences and cubical Serre fibrations. -/
@[expose] def acyclicSerreRight : MorphismProperty TopologicalCategory.{0, 0} :=
  fun _ _ F ↦ Function.Surjective F.obj ∧
    ∀ x y, IsWeakHomotopyEquivalence (cgContinuousMap (F.map x y)) ∧
      CubicalSerre (cgContinuousMap (F.map x y))

/-- `projection` belongs to `acyclicSerreRight`. -/
theorem projection_mem_acyclicSerreRight : acyclicSerreRight projection := by
  refine ⟨projection_objHomOnto.1, fun x y ↦ ⟨homProj_isWeakHomotopyEquivalence x.pos y.pos, ?_⟩⟩
  intro _ g h _
  exact homProj_lifts_homotopies x.pos y.pos g h

/-- In `TopologicalCategory.{0, 0}` with right class `acyclicSerreRight`, `walkingArrow` is
cofibrant while its product `commutingSquare` is not. -/
theorem acyclicSerreRight_product_obstruction :
    ObjectLLP acyclicSerreRight walkingArrow ∧ ¬ ObjectLLP acyclicSerreRight commutingSquare :=
  cofibrant_not_product acyclicSerreRight projection_mem_acyclicSerreRight
    (fun _ h ↦ ⟨h.1, fun x y ↦ surjective_of_acyclicSerre _ (h.2 x y).1 (h.2 x y).2⟩)

/-! #### Right class 2: Quillen / Berger–Moerdijk trivial fibrations of `TopologicalCategory` -/

/-- The generating cofibrations of `TopologicalCategory.{0, 0}`: adding a free object `∅ → *`
together with `[1](|∂Δ[n]|) → [1](|Δ[n]|)` for every `n : ℕ`. -/
@[expose] def topologicalCofibrationGenerators : MorphismProperty TopologicalCategory.{0, 0} :=
  MorphismProperty.ofHoms (fun _ : Unit ↦ addObject) ⊔
    MorphismProperty.ofHoms (fun n : ℕ ↦
      walkingArrowMap (cgGeometricRealization.map (SSet.boundary.{0} n).ι))

/-- The Quillen/Berger–Moerdijk trivial fibrations in `TopologicalCategory.{0, 0}`: surjective on
objects, and sending every hom map under `cgSingular` to a trivial Kan fibration in the Book's
`kanQuillenModelCategory`. -/
@[expose] def quillenTrivialFibrations : MorphismProperty TopologicalCategory.{0, 0} :=
  fun _ _ F ↦ Function.Surjective F.obj ∧
    ∀ x y, trivialFibrations SSet.{0} (cgSingular.map (F.map x y))

private theorem homMapEq {C D : TopologicalCategory.{0, 0}} {F G : C ⟶ D}
    (e : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by subst G; rfl) = G.map x y := by
  subst G
  exact Category.comp_id _

private theorem homMapNaturality {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D)
    {x x' y y' : C} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ F.map x' y' = F.map x y ≫ eqToHom (by rw [hx, hy]) := by
  subst x' y'
  simp

private theorem transportId {C : TopologicalCategory.{0, 0}} {a b : C} (h : a = b) :
    eId CompactlyGeneratedWeakHausdorff.{0} a ≫ eqToHom (by rw [h]) =
      eId CompactlyGeneratedWeakHausdorff.{0} b := by
  subst h
  exact Category.comp_id _

private theorem hasLiftingProperty_addObject_iff {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D) :
    HasLiftingProperty addObject F ↔ Function.Surjective F.obj := by
  constructor
  · intro h y
    let sq : CommSq (emptyCategoryIsInitial.to C) addObject F (selectObject y) :=
      ⟨emptyCategoryIsInitial.hom_ext _ _⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨lift.l.obj PUnit.unit,
      congrArg (fun G : pointCategory ⟶ D ↦ G.obj PUnit.unit) lift.fac_right⟩
  · intro h
    constructor
    intro a b _
    obtain ⟨x, hx⟩ := h (b.obj PUnit.unit)
    refine ⟨⟨⟨selectObject x, emptyCategoryIsInitial.hom_ext _ _, ?_⟩⟩⟩
    refine EnrichedFunctor.ext _ (fun u ↦ by cases u; exact hx) (fun u v ↦ ?_)
    cases u; cases v
    have hb := b.map_id PUnit.unit
    change 𝟙 _ ≫ b.map PUnit.unit PUnit.unit = _ at hb
    rw [Category.id_comp] at hb
    rw [hb]
    change (eId CompactlyGeneratedWeakHausdorff.{0} x ≫ F.map x x) ≫ eqToHom (by rw [hx]) =
      eId CompactlyGeneratedWeakHausdorff.{0} (b.obj PUnit.unit)
    rw [F.map_id x]
    exact transportId hx

private theorem hasLiftingProperty_walkingArrowMap_iff {C D : TopologicalCategory.{0, 0}}
    (F : C ⟶ D) {K L : CompactlyGeneratedWeakHausdorff.{0}} (i : K ⟶ L) :
    HasLiftingProperty (walkingArrowMap i) F ↔ ∀ x y : C, HasLiftingProperty i (F.map x y) := by
  constructor
  · intro h x y
    constructor
    intro a b square
    let top : walkingArrowOf K ⟶ C :=
      HigherToposTheory.EnrichedModel.WalkingArrow.desc K x y a
    let bot : walkingArrowOf L ⟶ D :=
      HigherToposTheory.EnrichedModel.WalkingArrow.desc L (F.obj x) (F.obj y) b
    let sq : CommSq top (walkingArrowMap i) F bot :=
      ⟨HigherToposTheory.EnrichedModel.WalkingArrow.ext K rfl rfl (by
        change (a ≫ F.map x y) ≫ 𝟙 _ = i ≫ b
        rw [Category.comp_id, square.w])⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    have hx : lift.l.obj .source = x :=
      congrArg (fun G : walkingArrowOf K ⟶ C ↦ G.obj .source) lift.fac_left
    have hy : lift.l.obj .target = y :=
      congrArg (fun G : walkingArrowOf K ⟶ C ↦ G.obj .target) lift.fac_left
    exact CommSq.HasLift.mk'
      { l := lift.l.map .source .target ≫ eqToHom (by rw [hx, hy])
        fac_left := (Category.assoc _ _ _).symm.trans (homMapEq lift.fac_left .source .target)
        fac_right := (Category.assoc _ _ _).trans
          ((congrArg (fun g ↦ lift.l.map .source .target ≫ g) (homMapNaturality F hx hy)).trans
            ((Category.assoc _ _ _).symm.trans (homMapEq lift.fac_right .source .target))) }
  · intro h
    constructor
    intro a b sq
    let x : C := a.obj .source
    let y : C := a.obj .target
    have hs : b.obj .source = F.obj x :=
      (congrArg (fun G : walkingArrowOf K ⟶ D ↦ G.obj .source) sq.w).symm
    have ht : b.obj .target = F.obj y :=
      (congrArg (fun G : walkingArrowOf K ⟶ D ↦ G.obj .target) sq.w).symm
    have hxy : (b.obj .source ⟶[CompactlyGeneratedWeakHausdorff.{0}] b.obj .target) =
        (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{0}] F.obj y) := by
      rw [hs, ht]
    let f : K ⟶ (x ⟶[CompactlyGeneratedWeakHausdorff.{0}] y) := a.map .source .target
    let g : L ⟶ (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{0}] F.obj y) :=
      b.map .source .target ≫ eqToHom hxy
    have hsq : CommSq f i (F.map x y) g := ⟨by
      have hm := homMapEq sq.w.symm .source .target
      change (i ≫ b.map .source .target) ≫ eqToHom hxy = a.map .source .target ≫ F.map x y at hm
      exact hm.symm.trans (Category.assoc i (b.map .source .target) (eqToHom hxy))⟩
    obtain ⟨lift⟩ := ((h x y).sq_hasLift hsq).exists_lift
    let l : walkingArrowOf L ⟶ C :=
      HigherToposTheory.EnrichedModel.WalkingArrow.desc L x y lift.l
    refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
    · refine HigherToposTheory.EnrichedModel.WalkingArrow.ext K rfl rfl ?_
      change (i ≫ lift.l) ≫ 𝟙 _ = a.map .source .target
      rw [Category.comp_id, lift.fac_left]
    · refine HigherToposTheory.EnrichedModel.WalkingArrow.ext L hs.symm ht.symm ?_
      change (lift.l ≫ F.map x y) ≫ eqToHom hxy.symm = b.map .source .target
      rw [lift.fac_right]
      change (b.map .source .target ≫ eqToHom hxy) ≫ eqToHom hxy.symm = b.map .source .target
      rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Exact right-class identification: `quillenTrivialFibrations` is precisely the right lifting
orthogonal `topologicalCofibrationGenerators.rlp` of the generating cofibrations of
`TopologicalCategory.{0, 0}`. -/
theorem quillenTrivialFibrations_eq_rlp :
    quillenTrivialFibrations = topologicalCofibrationGenerators.rlp := by
  ext C D F
  change (Function.Surjective F.obj ∧ ∀ x y, trivialFibrations SSet.{0} (cgSingular.map (F.map x y))) ↔
    topologicalCofibrationGenerators.rlp F
  have hrlp_sSet : ∀ (x y : C),
      trivialFibrations SSet.{0} (cgSingular.map (F.map x y)) ↔
        ∀ n : ℕ, HasLiftingProperty (cgGeometricRealization.map (SSet.boundary.{0} n).ι) (F.map x y) := by
    intro x y
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
    constructor
    · intro h n
      exact (cgGeometricRealizationAdjunction.hasLiftingProperty_iff _ _).2
        (h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n))
    · intro h A B i hi
      simp only [SSet.modelCategoryQuillen.I, MorphismProperty.ofHoms_iff] at hi
      obtain ⟨n, hn⟩ := hi
      exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hn.symm) _).1
        ((cgGeometricRealizationAdjunction.hasLiftingProperty_iff _ _).1 (h n))
  simp_rw [hrlp_sSet]
  constructor
  · rintro ⟨hObj, hHom⟩ X Y j hj
    rcases hj with hj | hj
    · simp only [MorphismProperty.ofHoms_iff] at hj
      obtain ⟨⟨⟩, hj⟩ := hj
      exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hj.symm) _).1
        ((hasLiftingProperty_addObject_iff F).2 hObj)
    · simp only [MorphismProperty.ofHoms_iff] at hj
      obtain ⟨n, hj⟩ := hj
      exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso hj.symm) _).1
        ((hasLiftingProperty_walkingArrowMap_iff F _).2 fun x y ↦ hHom x y n)
  · intro h
    refine ⟨(hasLiftingProperty_addObject_iff F).1 (h _ (Or.inl ⟨()⟩)), fun x y n ↦ ?_⟩
    exact (hasLiftingProperty_walkingArrowMap_iff F _).1 (h _ (Or.inr ⟨n⟩)) x y

/-- Every morphism in `quillenTrivialFibrations` is surjective on objects and on every hom
space (the latter deduced from lifting against `|∂Δ[0]| ↪ |Δ[0]|`). -/
theorem quillenTrivialFibrations_objHomOnto {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D)
    (hF : quillenTrivialFibrations F) : ObjHomOnto F := by
  rw [quillenTrivialFibrations_eq_rlp] at hF
  refine ⟨(hasLiftingProperty_addObject_iff F).1 (hF _ (Or.inl ⟨()⟩)), fun x y d ↦ ?_⟩
  have hCG : HasLiftingProperty (cgGeometricRealization.map (SSet.boundary.{0} 0).ι) (F.map x y) :=
    (hasLiftingProperty_walkingArrowMap_iff F _).1 (hF _ (Or.inr ⟨0⟩)) x y
  have _ : HasLiftingProperty (toTop.map (SSet.boundary.{0} 0).ι)
      (cgForgetToTop.map (F.map x y)) := by
    constructor
    intro f g sq
    let f' : cgForgetToTop.obj (cgGeometricRealization.obj (SSet.boundary.{0} 0 : SSet.{0})) ⟶
        cgForgetToTop.obj (x ⟶[CompactlyGeneratedWeakHausdorff.{0}] y) := f
    let g' : cgForgetToTop.obj
        (cgGeometricRealization.obj (SSet.stdSimplex.obj (SimplexCategory.mk 0))) ⟶
        cgForgetToTop.obj (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{0}] F.obj y) := g
    have sqCG : CommSq (cgForgetToTopFullyFaithful.preimage f')
        (cgGeometricRealization.map (SSet.boundary.{0} 0).ι) (F.map x y)
        (cgForgetToTopFullyFaithful.preimage g') :=
      ⟨cgForgetToTopFullyFaithful.map_injective (by
        rw [cgForgetToTop.map_comp, cgForgetToTop.map_comp,
          cgForgetToTopFullyFaithful.map_preimage, cgForgetToTopFullyFaithful.map_preimage]
        exact sq.w)⟩
    obtain ⟨lift⟩ := (hCG.sq_hasLift sqCG).exists_lift
    refine ⟨⟨⟨cgForgetToTop.map lift.l, ?_, ?_⟩⟩⟩
    · change cgForgetToTop.map (cgGeometricRealization.map (SSet.boundary.{0} 0).ι) ≫
        cgForgetToTop.map lift.l = f'
      rw [← cgForgetToTop.map_comp, lift.fac_left, cgForgetToTopFullyFaithful.map_preimage]
    · change cgForgetToTop.map lift.l ≫ cgForgetToTop.map (F.map x y) = g'
      rw [← cgForgetToTop.map_comp, lift.fac_right, cgForgetToTopFullyFaithful.map_preimage]
  have hDisk0 : HasLiftingProperty (TopCat.diskBoundaryInclusion.{0} 0)
      (cgForgetToTop.map (F.map x y)) :=
    HasLiftingProperty.of_arrow_iso_left (RealizedSimplex.boundaryArrowIso.{0} 0) _
  have hEmpty : IsEmpty (TopCat.diskBoundary.{0} 0) :=
    ⟨fun u ↦ by simpa [Subsingleton.elim u.down.1 0] using u.down.2⟩
  let f : TopCat.diskBoundary.{0} 0 ⟶
      cgForgetToTop.obj (x ⟶[CompactlyGeneratedWeakHausdorff.{0}] y) :=
    TopCat.ofHom ⟨fun u ↦ hEmpty.elim u, continuous_of_discreteTopology⟩
  let g : TopCat.disk.{0} 0 ⟶
      cgForgetToTop.obj (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{0}] F.obj y) :=
    TopCat.ofHom (ContinuousMap.const _ d)
  have sq : CommSq f (TopCat.diskBoundaryInclusion.{0} 0) (cgForgetToTop.map (F.map x y)) g :=
    ⟨ConcreteCategory.hom_ext _ _ fun u ↦ hEmpty.elim u⟩
  obtain ⟨lift⟩ := (hDisk0.sq_hasLift sq).exists_lift
  let z₀ : TopCat.disk.{0} 0 := ULift.up ⟨0, by simp⟩
  exact ⟨lift.l z₀, ConcreteCategory.congr_hom lift.fac_right z₀⟩

/-- Every morphism in `quillenTrivialFibrations` is a weak equivalence of topological categories
in the sense of HTT Definition 1.1.3.6. -/
theorem quillenTrivialFibrations_isGeometricEquivalence {C D : TopologicalCategory.{0, 0}}
    (F : C ⟶ D) (hF : quillenTrivialFibrations F) :
    TopologicalCategory.IsGeometricEquivalence F := by
  rw [TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun x y ↦ ?_, fun d ↦ ?_⟩
  · have hw : WeakEquivalence (cgSingular.map (F.map x y)) :=
      ((mem_trivialFibrations_iff _).1 (hF.2 x y)).2
    exact (cgWeakEquivalences_iff (F.map x y)).1
      ((cgSingular_weakEquivalence_iff (F.map x y)).1 ((weakEquivalence_iff _).1 hw))
  · obtain ⟨x, hx⟩ := hF.1 d
    exact ⟨x, ⟨eqToIso (congrArg toHo hx)⟩⟩

/-- `projection` belongs to `quillenTrivialFibrations`. -/
theorem projection_mem_quillenTrivialFibrations : quillenTrivialFibrations projection :=
  ⟨projection_objHomOnto.1, fun x y ↦ cgProj_trivialFibration_singular x.pos y.pos⟩

/-- In `TopologicalCategory.{0, 0}` with the Quillen/Berger–Moerdijk trivial fibrations
`quillenTrivialFibrations = topologicalCofibrationGenerators.rlp`, `walkingArrow` is cofibrant
while its binary product `commutingSquare` is not. -/
theorem quillen_product_obstruction :
    ObjectLLP quillenTrivialFibrations walkingArrow ∧
      ¬ ObjectLLP quillenTrivialFibrations commutingSquare :=
  cofibrant_not_product quillenTrivialFibrations projection_mem_quillenTrivialFibrations
    quillenTrivialFibrations_objHomOnto

/-- Expressed directly via Mathlib's `HasLiftingProperty` out of `emptyCategory` against
`topologicalCofibrationGenerators.rlp`: `∅ → [1]` has the LLP against all trivial fibrations
in `TopologicalCategory.{0, 0}`, whereas `∅ → [1] × [1]` does not. -/
theorem quillen_hasLiftingProperty_obstruction :
    (∀ {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D),
      topologicalCofibrationGenerators.rlp F →
        HasLiftingProperty (emptyCategoryIsInitial.to walkingArrow) F) ∧
    ¬ (∀ {C D : TopologicalCategory.{0, 0}} (F : C ⟶ D),
      topologicalCofibrationGenerators.rlp F →
        HasLiftingProperty (emptyCategoryIsInitial.to commutingSquare) F) := by
  rw [← quillenTrivialFibrations_eq_rlp,
    ← objectLLP_iff_initial emptyCategoryIsInitial quillenTrivialFibrations walkingArrow,
    ← objectLLP_iff_initial emptyCategoryIsInitial quillenTrivialFibrations commutingSquare]
  exact quillen_product_obstruction

/-! ### Disappearance of strict enriched natural transformations -/

/-- The lower horizontal walking arrow `(0, 0) → (1, 0)` inside `intervalResolution`. -/
@[expose] def lower : walkingArrow ⟶ intervalResolution :=
  HigherToposTheory.EnrichedModel.WalkingArrow.desc (𝟙_ CompactlyGeneratedWeakHausdorff.{0})
    (⟨v00⟩ : intervalResolution) (⟨v10⟩ : intervalResolution)
    (cgHom (ContinuousMap.const _ lowerEdge))

/-- The upper horizontal walking arrow `(0, 1) → (1, 1)` inside `intervalResolution`. -/
@[expose] def upper : walkingArrow ⟶ intervalResolution :=
  HigherToposTheory.EnrichedModel.WalkingArrow.desc (𝟙_ CompactlyGeneratedWeakHausdorff.{0})
    (⟨v01⟩ : intervalResolution) (⟨v11⟩ : intervalResolution)
    (cgHom (ContinuousMap.const _ upperEdge))

/-- Postcomposition (right whiskering) of a strict enriched natural transformation in the Book's
`EnrichedFunctorCategory CompactlyGeneratedWeakHausdorff.{0}` by an enriched functor
`P : D ⟶ E`. -/
@[expose] def postcompTransformation {C D E : TopologicalCategory.{0, 0}}
    {F G : C ⟶ D}
    (α : EnrichedFunctorCategory.of F ⟶ EnrichedFunctorCategory.of G)
    (P : D ⟶ E) :
    EnrichedFunctorCategory.of (F ≫ P) ⟶ EnrichedFunctorCategory.of (G ≫ P) :=
  EnrichedFunctorCategory.homOfComponents
    (fun x ↦ P.forget.map (EnrichedFunctorCategory.app α x))
    (fun x y ↦ by
      have hnat := congrArg (fun k ↦ cgContinuousMap k)
        (EnrichedFunctorCategory.naturality α x y)
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro t
      have hpt := DFunLike.congr_fun hnat t
      have hl : cgContinuousMap (P.map (F.obj x) (G.obj y))
          (composePoints (cgContinuousMap (F.map x y) t)
            (underlyingPoint (EnrichedFunctorCategory.app α y))) =
          composePoints (cgContinuousMap ((F ≫ P).map x y) t)
            (underlyingPoint (P.forget.map (EnrichedFunctorCategory.app α y))) := by
        exact congrArg (fun k ↦ cgContinuousMap k
          (cgContinuousMap (F.map x y) t,
            underlyingPoint (EnrichedFunctorCategory.app α y)))
          (P.map_comp (F.obj x) (F.obj y) (G.obj y))
      have hr : cgContinuousMap (P.map (F.obj x) (G.obj y))
          (composePoints (underlyingPoint (EnrichedFunctorCategory.app α x))
            (cgContinuousMap (G.map x y) t)) =
          composePoints (underlyingPoint (P.forget.map (EnrichedFunctorCategory.app α x)))
            (cgContinuousMap ((G ≫ P).map x y) t) := by
        exact congrArg (fun k ↦ cgContinuousMap k
          (underlyingPoint (EnrichedFunctorCategory.app α x),
            cgContinuousMap (G.map x y) t))
          (P.map_comp (F.obj x) (G.obj x) (G.obj y))
      exact hl.symm.trans ((congrArg (cgContinuousMap (P.map (F.obj x) (G.obj y))) hpt).trans hr))

/-- There is no strict CGWH-enriched natural transformation from `lower` to `upper` in
`intervalResolution`. -/
theorem noStrictTransformation :
    IsEmpty (EnrichedFunctorCategory.of lower ⟶ EnrichedFunctorCategory.of upper) := by
  constructor
  intro α
  let a₀ : ResolutionHom v00 v01 := underlyingPoint (EnrichedFunctorCategory.app α .source)
  let a₁ : ResolutionHom v10 v11 := underlyingPoint (EnrichedFunctorCategory.app α .target)
  have hz₀ : a₀.val = 0 :=
    le_antisymm (by simpa [hi] using a₀.property.2.2) (by simpa [lo] using a₀.property.2.1)
  have hz₁ : a₁.val = 0 :=
    le_antisymm (by simpa [hi] using a₁.property.2.2) (by simpa [lo] using a₁.property.2.1)
  have hnat := congrArg
    (fun (k : (𝟙_ CompactlyGeneratedWeakHausdorff.{0}) ⟶ cgResolutionHom v00 v11) ↦
      (cgContinuousMap k PUnit.unit).val)
    (EnrichedFunctorCategory.naturality α .source .target)
  change (0 : ℝ) + a₁.val = a₀.val + 1 at hnat
  rw [hz₀, hz₁] at hnat
  norm_num at hnat

/-- After postcomposition with `projection`, a strict enriched natural transformation from
`lower ≫ projection` to `upper ≫ projection` exists. -/
@[expose] def projectedTransformation :
    EnrichedFunctorCategory.of (lower ≫ projection) ⟶
      EnrichedFunctorCategory.of (upper ≫ projection) :=
  EnrichedFunctorCategory.homOfComponents
    (fun x ↦ by
      cases x
      · exact ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{0}
          (cgHom (ContinuousMap.const _ (squareArrow v00 v01 (by decide))))
      · exact ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{0}
          (cgHom (ContinuousMap.const _ (squareArrow v10 v11 (by decide)))))
    (fun _ _ ↦ by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      exact Subsingleton.elim (α := SquareHom _ _) _ _)

/-- The projected strict enriched natural transformation is unique. -/
@[instance_reducible] def onlyProjectedTransformation :
    Unique (EnrichedFunctorCategory.of (lower ≫ projection) ⟶
      EnrichedFunctorCategory.of (upper ≫ projection)) where
  default := projectedTransformation
  uniq α := by
    apply EnrichedFunctorCategory.hom_ext
    intro x
    rw [← ForgetEnrichment.homOf_homTo CompactlyGeneratedWeakHausdorff.{0}
        (EnrichedFunctorCategory.app α x),
      ← ForgetEnrichment.homOf_homTo CompactlyGeneratedWeakHausdorff.{0}
        (EnrichedFunctorCategory.app projectedTransformation x)]
    congr 1
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact Subsingleton.elim (α := SquareHom _ _) _ _

/-- Postcomposing strict enriched natural transformations with the trivial fibration `projection`
is not surjective: the unique strict transformation in `commutingSquare` has no strict lift to
`intervalResolution`. -/
theorem postcompTransformation_not_surjective :
    ¬ Function.Surjective
      (fun α : EnrichedFunctorCategory.of lower ⟶ EnrichedFunctorCategory.of upper ↦
        postcompTransformation α projection) := by
  intro h
  obtain ⟨α, _⟩ := h projectedTransformation
  exact noStrictTransformation.false α

end

end HigherToposTheory.TopologicalCategory.IntervalResolution
