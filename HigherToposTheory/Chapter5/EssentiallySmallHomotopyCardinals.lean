module

public import HigherToposTheory.Chapter2.RightMappingSpaces
public import HigherToposTheory.Chapter5.CompactEssentiallySmall
public import HigherToposTheory.Chapter5.CompactSmallQuasicategories
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
public import Mathlib.Tactic.TFAE

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import HigherToposTheory.Chapter5.CoherentBoundaryHomotopy
import HigherToposTheory.Chapter5.CoherentNerveBoundaryFillers
import HigherToposTheory.Chapter5.RelativeJoyalHomotopyMinimality
import HigherToposTheory.Chapter5.SmallPosetNerve
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.PartialCellAttachments
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Based homotopy-set cardinality characterization of essentially `κ`-small `∞`-categories

This module completes condition (1) of
[HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=437)
(April 9, 2017, printed pp. 419–421, PDF pp. 437–439): for a quasicategory `C` and an
uncountable regular cardinal `κ`, `C` is essentially `κ`-small if and only if
`C.HomotopyCategory` has fewer than `κ` isomorphism classes of objects and for every morphism
`f : x → y` in `C` (vertex of `rightMappingSpace x y`) and every `n ≥ 0`, the based homotopy
set `π_n(Hom^R_C(x, y), f)` (`SimplicialHomotopyGroup (rightMappingSpace x y) n f`) has
cardinality strictly less than `κ`.

Combined with the mounted equivalences `(2) ⇔ (3) ⇔ (4)` in
`HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories` and `(3) ⇔ (5)` in
`HigherToposTheory.Chapter5.CompactEssentiallySmall` and
`HigherToposTheory.Chapter5.CompactSmallQuasicategories`, this yields the full 5-way
equivalence `(1) ⇔ (2) ⇔ (3) ⇔ (4) ⇔ (5)` of HTT Proposition 5.4.1.2 (`essentiallyKappaSmall_tfae`).

## Proof outline and attribution

* **Degree 0 and `(3) ⇒ (1)`**: For every simplicial set `X` and vertex `x`,
  `SimplicialHomotopyGroup.equivPiZero` identifies `SimplicialHomotopyGroup X 0 x` with `π₀ X`.
  Invariance of `HasKappaSmallHomotopyInvariants` under categorical equivalences between
  quasicategories reduces `(3) ⇒ (1)` to a `κ`-small quasicategory `Q`, where each
  `(rightMappingSpace a b).PtSimplex n f` embeds into `Q _⦋n + 1⦌` (valid for every regular
  cardinal `κ`, independent of the simplicial universe).
* **Finite relative-cell component bound for `(1) ⇒ (2)`**: Following the finite relative-cell
  cardinality-only route proposed by Yonoha on
  [Hub #4086 (comment 8041836362)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8041836362),
  we bound `π₀ (Z^B ×_{Z^A} {c})` for any Kan complex `Z` with `κ`-small homotopy sets, any
  finite simplicial set `B`, and any monomorphism `i : A ⟶ B`:
  - The endpoint-lifting path transport and strict regular-cardinal Kan-fibration component
    bound (`cardLT_components_of_fibration`, `horn_one_eq_face_compl`, `endpointHornIso`)
    are adapted from Yonoha's verified Lean code on
    [Hub #4086 (comment 8043180505)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8043180505)
    and
    [Hub #4086 (comment 8043436898)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8043436898).
  - The iterated relative-cell pullback fiber isomorphism (`relativeMap`, `relativeMap_isPullback`,
    `actualCellFiberIso`) is adapted from Yonoha's verified Lean code on
    [Hub #4086 (comment 8043615203)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8043615203).
  - Single-cell simplex boundaries `∂Δⁿ ↪ Δⁿ` are reduced to constant boundaries by contracting
    `Δⁿ` and transporting strict Kan fibers via `fibration_iff_edgeTransport_homotopyInverse`,
    then bounded by a surjection from `SimplicialHomotopyGroup Z n z`.
  - Finite cell induction along Mathlib's `skeletonOfMono` / `relativeCellComplexOfMono`
    applies this bound to the simplicial cube boundary `(simplicialCubeBoundary m).ι`.
* **Minimal-model induction**: Replacing `C` by the coherent nerve `N(D)` of a locally Kan
  simplicial category via `JoyalBergner.derivedUnit_weakEquivalence_singularRealization` and
  transferring homotopy-set bounds to the enriched Homs via `coherentNerveRightMappingComposite`,
  we bound each degree `M _⦋n⦌` of `minimalModel (terminal.from N)` by induction on `n`, using
  HTT Lemma 5.4.1.1 (`CoherentBoundaryHomotopy.nerve_relativeLeftHomotopy_iff_endpoint_of_locallyKan`),
  left properness of the Kan model structure (`KanModelStructure.leftProper`), and
  `RelativeJoyalHomotopyMinimality.isHomotopicRelBoundary_of_relativeLeftHomotopy`.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.EssentiallySmallInfinityCategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Degree-0 simplicial homotopy sets and Condition (1) -/

namespace SimplicialHomotopyGroup

/-- In degree `0`, the simplicial homotopy set `SimplicialHomotopyGroup X 0 x` is canonically
in bijection with `π₀ X` (for any simplicial set `X` and any base vertex `x : X _⦋0⦌`). -/
@[expose]
public def equivPiZero (X : SSet.{u}) (x : X _⦋0⦌) :
    SimplicialHomotopyGroup X 0 x ≃ π₀ X where
  toFun := Quot.lift (fun p ↦ π₀.mk (SSet.yonedaEquiv p.map)) fun p q ⟨r⟩ ↦ by
    have h₁ : stdSimplex.δ (1 : Fin 2) ≫ r.map = q.map := r.δ_succ_map
    have h₀ : stdSimplex.δ (0 : Fin 2) ≫ r.map = p.map := r.δ_castSucc_map
    have he : SSet.Edge (SSet.yonedaEquiv q.map) (SSet.yonedaEquiv p.map) :=
      SSet.Edge.mk (SSet.yonedaEquiv r.map)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀])
    exact (π₀.sound he).symm
  invFun := π₀.lift (fun y ↦ mk ⟨SSet.const y, boundary.hom_ext₀⟩) fun y z e ↦ by
    let sy : X.PtSimplex 0 x := ⟨SSet.const y, boundary.hom_ext₀⟩
    let sz : X.PtSimplex 0 x := ⟨SSet.const z, boundary.hom_ext₀⟩
    obtain ⟨r⟩ := (nonempty_relStruct₀_iff sz sy).2
      ⟨SSet.yonedaEquiv.symm e.edge, fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simpa only [ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_true, sy,
            SSet.yonedaEquiv_symm_zero] using e.δ_zero_yonedaEquiv_symm
        · obtain rfl := Subsingleton.elim i (0 : Fin 1)
          simpa only [show (0 : Fin 1).succ = 1 from rfl, show (1 : Fin 2) ≠ 0 by decide,
            ite_false, sz, SSet.yonedaEquiv_symm_zero] using e.δ_one_yonedaEquiv_symm⟩
    exact (mk_eq_mk_of_relStruct r).symm
  left_inv g := by
    induction g using induction_on with
    | h p =>
      change mk ⟨SSet.const (SSet.yonedaEquiv p.map), boundary.hom_ext₀⟩ = mk p
      congr 1
      ext : 1
      change SSet.const (SSet.yonedaEquiv p.map) = p.map
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  right_inv c := by
    induction c using π₀.rec with
    | mk y =>
      change π₀.mk (SSet.yonedaEquiv (SSet.const y)) = π₀.mk y
      rw [SSet.yonedaEquiv_const]

@[simp]
public theorem equivPiZero_mk {X : SSet.{u}} {x : X _⦋0⦌} (p : X.PtSimplex 0 x) :
    equivPiZero X x (mk p) = π₀.mk (SSet.yonedaEquiv p.map) := rfl

@[simp]
public theorem equivPiZero_symm_mk {X : SSet.{u}} {x : X _⦋0⦌} (y : X _⦋0⦌) :
    (equivPiZero X x).symm (π₀.mk y) = mk ⟨SSet.const y, boundary.hom_ext₀⟩ := rfl

end SimplicialHomotopyGroup

/-- **Condition (1) of HTT Proposition 5.4.1.2.**
An `∞`-category `C` has `κ`-small homotopy invariants if its homotopy category has fewer than
`κ` isomorphism classes of objects and for every pair of vertices `x y : C _⦋0⦌`, every morphism
`f : (rightMappingSpace x y) _⦋0⦌`, and every `n : ℕ`, the based homotopy set
`SimplicialHomotopyGroup (rightMappingSpace x y) n f` has cardinality strictly less than `κ`. -/
@[expose]
public def HasKappaSmallHomotopyInvariants (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  HasCardinalLT (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) κ ∧
    ∀ (x y : C _⦋0⦌) (f : (rightMappingSpace x y) _⦋0⦌) (n : ℕ),
      HasCardinalLT (SimplicialHomotopyGroup (rightMappingSpace x y) n f) κ

/-- Condition (1) is invariant under lifting the cardinal universe. -/
public theorem hasKappaSmallHomotopyInvariants_lift_iff (C : SSet.{u}) (κ : Cardinal.{v}) :
    HasKappaSmallHomotopyInvariants C (Cardinal.lift.{w} κ) ↔
      HasKappaSmallHomotopyInvariants C κ := by
  simp only [HasKappaSmallHomotopyInvariants, hasCardinalLT_lift_iff]

/-- For any nonzero cardinal `κ`, condition (1) is equivalent to bounding object isomorphism
classes, `π₀ (rightMappingSpace x y)` for all `x, y`, and all positive based homotopy groups
`SimplicialHomotopyGroup (rightMappingSpace x y) (n + 1) f`. -/
public theorem hasKappaSmallHomotopyInvariants_iff_piZero_and_pos (C : SSet.{u})
    {κ : Cardinal.{v}} (hκ : 0 < κ) :
    HasKappaSmallHomotopyInvariants C κ ↔
      HasCardinalLT (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) κ ∧
      (∀ x y : C _⦋0⦌, HasCardinalLT (π₀ (rightMappingSpace x y)) κ) ∧
      ∀ (x y : C _⦋0⦌) (f : (rightMappingSpace x y) _⦋0⦌) (n : ℕ),
        HasCardinalLT (SimplicialHomotopyGroup (rightMappingSpace x y) (n + 1) f) κ := by
  constructor
  · rintro ⟨hObj, hπ⟩
    refine ⟨hObj, fun x y ↦ ?_, fun x y f n ↦ hπ x y f (n + 1)⟩
    by_cases hne : Nonempty ((rightMappingSpace x y) _⦋0⦌)
    · obtain ⟨f⟩ := hne
      exact (hasCardinalLT_iff_of_equiv (SimplicialHomotopyGroup.equivPiZero _ f) κ).1 (hπ x y f 0)
    · have : IsEmpty (π₀ (rightMappingSpace x y)) :=
        ⟨fun c ↦ c.rec (fun v ↦ hne ⟨v⟩)⟩
      rw [HasCardinalLT, Cardinal.mk_eq_zero]
      simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.{v, u}.2 hκ
  · rintro ⟨hObj, hπ₀, hπpos⟩
    refine ⟨hObj, fun x y f n ↦ ?_⟩
    cases n with
    | zero =>
      exact (hasCardinalLT_iff_of_equiv (SimplicialHomotopyGroup.equivPiZero _ f) κ).2 (hπ₀ x y)
    | succ m => exact hπpos x y f m

/-! ### Invariance under categorical equivalences and `(3) ⇒ (1)` -/

namespace EssentiallySmallHomotopyCardinals

private theorem bijective_mapπ₀_of_hasSimplicialHomotopyInverse {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (mapπ₀ f) :=
  (isIso_iff_bijective (π₀Functor.map f)).mp
    (simplicialGeometricWeakEquivalences_invertedBy_components f
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hf))

private theorem hasCardinalLT_homotopySets_of_hasSimplicialHomotopyInverse
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) {κ : Cardinal.{v}}
    (hY : ∀ (y : Y _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup Y n y) κ)
    (x : X _⦋0⦌) (n : ℕ) :
    HasCardinalLT (SimplicialHomotopyGroup X n x) κ := by
  cases n with
  | zero =>
    let e₀ : π₀ X ≃ π₀ Y := Equiv.ofBijective (mapπ₀ f)
      (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hf)
    let e := (SimplicialHomotopyGroup.equivPiZero X x).trans
      (e₀.trans (SimplicialHomotopyGroup.equivPiZero Y (f.app (op ⦋0⦌) x)).symm)
    exact (hasCardinalLT_iff_of_equiv e κ).2 (hY (f.app (op ⦋0⦌) x) 0)
  | succ m =>
    let e := Equiv.ofBijective
      (SimplicialHomotopyGroup.map (n := m + 1) (x := x) f (f.app (op ⦋0⦌) x) rfl)
      (SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse hf _ rfl)
    exact (hasCardinalLT_iff_of_equiv e κ).2 (hY (f.app (op ⦋0⦌) x) (m + 1))

private theorem hasCardinalLT_isomorphismClasses_of_equivalence {C D : Type*}
    [Category* C] [Category* D] (F : C ⥤ D) [F.IsEquivalence] {κ : Cardinal.{v}}
    (hD : HasCardinalLT (isomorphismClasses.obj (Cat.of D)) κ) :
    HasCardinalLT (isomorphismClasses.obj (Cat.of C)) κ := by
  refine hD.of_injective
    (Quotient.lift (fun c : C ↦ Quotient.mk (isIsomorphicSetoid D) (F.obj c))
      (fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨F.mapIso e⟩)) ?_
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun c₁ c₂ h ↦ ?_) hab
  obtain ⟨e⟩ := Quotient.exact h
  exact Quotient.sound ⟨F.preimageIso e⟩

private theorem hasKappaSmallHomotopyInvariants_of_categoricalEquivalence_target
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) {κ : Cardinal.{v}}
    (hD : HasKappaSmallHomotopyInvariants D κ) :
    HasKappaSmallHomotopyInvariants C κ := by
  have : (mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  refine ⟨hasCardinalLT_isomorphismClasses_of_equivalence (mapHomotopyCategory f) hD.1, ?_⟩
  intro x y g n
  have hff : SimplicialMap.IsFullyFaithful f :=
    ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1
  have hφ : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
      hff x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  have : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact hasCardinalLT_homotopySets_of_hasSimplicialHomotopyInverse hφ
    (hD.2 (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) g n

private theorem hasCardinalLT_degree_of_isKappaSmall {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hX : IsKappaSmall X κ) (n : ℕ) : HasCardinalLT (X _⦋n⦌) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  refine (hasCardinalLT_sigma (fun s : X.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hX
    (fun _ ↦ hasCardinalLT_of_finite _ κ hκ)).of_surjective
      (fun ⟨s, f⟩ ↦ X.map f.op s.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem hasKappaSmallHomotopyInvariants_of_isKappaSmall {Q : SSet.{u}} [Q.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hQ : IsKappaSmall Q κ) :
    HasKappaSmallHomotopyInvariants Q κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall
    (isEssentiallyKappaSmall_of_isKappaSmall hQ), fun x y f n ↦ ?_⟩
  have hdeg : HasCardinalLT (Q _⦋n + 1⦌) κ := hasCardinalLT_degree_of_isKappaSmall hQ (n + 1)
  have hpt : HasCardinalLT ((rightMappingSpace x y).PtSimplex n f) κ := by
    refine hdeg.of_injective
      (fun p : (rightMappingSpace x y).PtSimplex n f ↦
        SSet.yonedaEquiv (rightMappingSpaceStdSimplexEquiv x y n p.map).val) ?_
    intro p q h
    ext : 1
    apply (rightMappingSpaceStdSimplexEquiv x y n).injective
    apply Subtype.ext
    exact SSet.yonedaEquiv.injective h
  exact hpt.of_surjective SimplicialHomotopyGroup.mk SimplicialHomotopyGroup.mk_surjective

end EssentiallySmallHomotopyCardinals

/-- Condition (1) of HTT Proposition 5.4.1.2 is invariant under categorical equivalences between
quasicategories. -/
public theorem hasKappaSmallHomotopyInvariants_iff_of_categoricalEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (κ : Cardinal.{v}) :
    HasKappaSmallHomotopyInvariants C κ ↔ HasKappaSmallHomotopyInvariants D κ := by
  constructor
  · intro hC
    obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1
      hf.categoricalEquivalences
    have hg : SimplicialMap.IsCategoricalEquivalence g :=
      .of_categoricalEquivalences g
        ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩)
    exact EssentiallySmallHomotopyCardinals.hasKappaSmallHomotopyInvariants_of_categoricalEquivalence_target
      hg hC
  · exact EssentiallySmallHomotopyCardinals.hasKappaSmallHomotopyInvariants_of_categoricalEquivalence_target hf

/-- **HTT Proposition 5.4.1.2, (3) ⇒ (1)** (valid for every regular cardinal `κ`).
Every essentially `κ`-small quasicategory has `κ`-small object isomorphism classes and `κ`-small
based homotopy sets `π_n(Hom^R_C(x, y), f)` for all `x, y`, `f : x → y`, and `n ≥ 0`. -/
public theorem hasKappaSmallHomotopyInvariants_of_isEssentiallyKappaSmall
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : IsEssentiallyKappaSmall C κ) :
    HasKappaSmallHomotopyInvariants C κ := by
  obtain ⟨Q, g, hQcat, hQsmall, hg⟩ := hC
  let : Q.Quasicategory := hQcat
  exact (hasKappaSmallHomotopyInvariants_iff_of_categoricalEquivalence hg κ).1
    (EssentiallySmallHomotopyCardinals.hasKappaSmallHomotopyInvariants_of_isKappaSmall hκ hQsmall)

/-! ### Finite relative-cell component bounds (for `(1) ⇒ (2)`) -/

namespace EssentiallySmallHomotopyCardinals

section KanFibrationComponents

/-!
The endpoint-lifting path-transport argument and Kan-fibration regular-cardinal component bound
in this section are adapted from Yonoha's verified Lean code on
[Hub #4086 (comment 8043180505)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8043180505)
and
[Hub #4086 (comment 8043436898)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8043436898).
-/

variable {E V : SSet.{u}}

private def EndpointLifts (p : E ⟶ V) : Prop :=
  ∀ i : Fin 2, HasLiftingProperty (SSet.stdSimplex.δ i) p

private def Moves (p : E ⟶ V) (a b : V _⦋0⦌) : Prop :=
  ∀ (x : E _⦋0⦌), p.app (op ⦋0⦌) x = a →
    ∃ y : E _⦋0⦌, p.app (op ⦋0⦌) y = b ∧ SSet.π₀.mk x = SSet.π₀.mk y

private theorem move_forward (p : E ⟶ V) (H : EndpointLifts p) {a b : V _⦋0⦌}
    (e : V.Edge a b) : Moves p a b := by
  intro x hx
  have : HasLiftingProperty (SSet.stdSimplex.δ (1 : Fin 2)) p := H 1
  have sq : CommSq (SSet.yonedaEquiv.symm x) (SSet.stdSimplex.δ (1 : Fin 2))
      p (SSet.yonedaEquiv.symm e.edge) := ⟨by
    rw [SSet.yonedaEquiv_symm_comp, hx, e.δ_one_yonedaEquiv_symm]⟩
  let l := sq.lift
  let s : E _⦋1⦌ := SSet.yonedaEquiv l
  have hsrc : E.δ (1 : Fin 2) s = x := by
    change E.δ (1 : Fin 2) (SSet.yonedaEquiv l) = x
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,
      show SSet.stdSimplex.δ 1 ≫ l = SSet.yonedaEquiv.symm x from sq.fac_left,
      Equiv.apply_symm_apply]
  let y := E.δ (0 : Fin 2) s
  have hy : p.app (op ⦋0⦌) y = b := by
    change p.app (op ⦋0⦌) (E.δ (0 : Fin 2) (SSet.yonedaEquiv l)) = b
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
      show l ≫ p = SSet.yonedaEquiv.symm e.edge from sq.fac_right,
      e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
  refine ⟨y, hy, ?_⟩
  have hh := SSet.π₀.sound (SSet.Edge.mk' s)
  change SSet.π₀.mk (E.δ (1 : Fin 2) s) = SSet.π₀.mk (E.δ (0 : Fin 2) s) at hh
  rwa [hsrc] at hh

private theorem move_backward (p : E ⟶ V) (H : EndpointLifts p) {a b : V _⦋0⦌}
    (e : V.Edge a b) : Moves p b a := by
  intro x hx
  have : HasLiftingProperty (SSet.stdSimplex.δ (0 : Fin 2)) p := H 0
  have sq : CommSq (SSet.yonedaEquiv.symm x) (SSet.stdSimplex.δ (0 : Fin 2))
      p (SSet.yonedaEquiv.symm e.edge) := ⟨by
    rw [SSet.yonedaEquiv_symm_comp, hx, e.δ_zero_yonedaEquiv_symm]⟩
  let l := sq.lift
  let s : E _⦋1⦌ := SSet.yonedaEquiv l
  have htgt : E.δ (0 : Fin 2) s = x := by
    change E.δ (0 : Fin 2) (SSet.yonedaEquiv l) = x
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,
      show SSet.stdSimplex.δ 0 ≫ l = SSet.yonedaEquiv.symm x from sq.fac_left,
      Equiv.apply_symm_apply]
  let y := E.δ (1 : Fin 2) s
  have hy : p.app (op ⦋0⦌) y = a := by
    change p.app (op ⦋0⦌) (E.δ (1 : Fin 2) (SSet.yonedaEquiv l)) = a
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
      show l ≫ p = SSet.yonedaEquiv.symm e.edge from sq.fac_right,
      e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  refine ⟨y, hy, ?_⟩
  have hh := SSet.π₀.sound (SSet.Edge.mk' s)
  change SSet.π₀.mk (E.δ (1 : Fin 2) s) = SSet.π₀.mk (E.δ (0 : Fin 2) s) at hh
  rw [htgt] at hh
  exact hh.symm

private theorem moves_trans {p : E ⟶ V} {a b c : V _⦋0⦌}
    (hab : Moves p a b) (hbc : Moves p b c) : Moves p a c := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hab x hx
  obtain ⟨z, hz, hyz⟩ := hbc y hy
  exact ⟨z, hz, hxy.trans hyz⟩

private theorem moves_both (p : E ⟶ V) (H : EndpointLifts p) {a b : V _⦋0⦌}
    (r : Relation.EqvGen SSet.π₀Rel a b) : Moves p a b ∧ Moves p b a := by
  induction r with
  | rel _ _ h =>
    obtain ⟨e⟩ := h
    exact ⟨move_forward p H e, move_backward p H e⟩
  | refl _ =>
    exact ⟨fun x hx ↦ ⟨x, hx, rfl⟩, fun x hx ↦ ⟨x, hx, rfl⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨moves_trans ih₁.1 ih₂.1, moves_trans ih₂.2 ih₁.2⟩

private theorem moves_of_component (p : E ⟶ V) (H : EndpointLifts p) {a b : V _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : Moves p a b :=
  (moves_both p H ((SSet.π₀.mk_eq_mk_iff a b).1 h)).1

private def compRep (V : SSet.{u}) (q : SSet.π₀ V) : V _⦋0⦌ :=
  Classical.choose (SSet.π₀.mk_surjective q)

private theorem compRep_eq (V : SSet.{u}) (q : SSet.π₀ V) :
    SSet.π₀.mk (compRep V q) = q :=
  Classical.choose_spec (SSet.π₀.mk_surjective q)

private abbrev pbFiber (p : E ⟶ V) (b : V _⦋0⦌) : SSet.{u} :=
  pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ V)

private theorem componentMap_surjective (p : E ⟶ V) (H : EndpointLifts p) :
    Function.Surjective
      (fun s : Σ q : SSet.π₀ V, SSet.π₀ (pbFiber p (compRep V q)) ↦
        mapπ₀ (pullback.fst p (SSet.const (compRep V s.1) : (Δ[0] : SSet.{u}) ⟶ V)) s.2) := by
  intro c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  let q := SSet.π₀.mk (p.app (op ⦋0⦌) x)
  have hq : SSet.π₀.mk (p.app (op ⦋0⦌) x) = SSet.π₀.mk (compRep V q) := (compRep_eq V q).symm
  obtain ⟨y, hy, hxy⟩ := moves_of_component p H hq x rfl
  let f : (Δ[0] : SSet.{u}) ⟶ pbFiber p (compRep V q) :=
    pullback.lift (SSet.yonedaEquiv.symm y) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, hy, SSet.yonedaEquiv_symm_zero])
  refine ⟨⟨q, SSet.π₀.mk (SSet.yonedaEquiv f)⟩, ?_⟩
  dsimp only
  rw [mapπ₀_mk]
  have hf : (pullback.fst p (SSet.const (compRep V q) : (Δ[0] : SSet.{u}) ⟶ V)).app (op ⦋0⦌)
      (SSet.yonedaEquiv f) = y := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  rw [hf]
  exact hxy.symm

private theorem horn_one_eq_face_compl (j : Fin 2) :
    SSet.horn.{u} 1 j.rev = SSet.stdSimplex.face {j}ᶜ := by
  have hjj : j ≠ j.rev := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev] at hv
    omega
  apply le_antisymm
  · rw [SSet.horn_eq_iSup]
    refine iSup_le fun k ↦ ?_
    have hk : k.val = j := by
      have hkr : k.val ≠ j.rev := k.property
      have hkv : k.val.val ≠ j.rev.val := fun h ↦ hkr (Fin.ext h)
      simp only [Fin.val_rev] at hkv
      apply Fin.ext
      omega
    simpa only [hk] using (le_refl (SSet.stdSimplex.face.{u} {j}ᶜ))
  · exact SSet.face_le_horn j j.rev hjj

private def endpointHornIso (j : Fin 2) :
    (Δ[0] : SSet.{u}) ≅ (SSet.horn 1 j.rev : SSet.{u}) :=
  SSet.stdSimplex.faceSingletonComplIso j ≪≫
    SSet.Subcomplex.eqToIso (horn_one_eq_face_compl j).symm

private theorem endpointHornIso_hom_ι (j : Fin 2) :
    (endpointHornIso.{u} j).hom ≫ (SSet.horn 1 j.rev).ι = SSet.stdSimplex.δ j := by
  change ((SSet.stdSimplex.faceSingletonComplIso j).hom ≫
      SSet.Subcomplex.homOfLE (horn_one_eq_face_compl j).symm.le) ≫
      (SSet.horn 1 j.rev).ι = _
  rw [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.stdSimplex.faceSingletonComplIso_hom_ι]

private theorem endpointLifts_of_fibration (p : E ⟶ V) [Fibration p] :
    EndpointLifts p := by
  intro j
  have : HasLiftingProperty (SSet.horn 1 j.rev).ι p := by infer_instance
  rw [← endpointHornIso_hom_ι j]
  infer_instance

/-- **Regular-cardinal component bound for a Kan fibration** (adapted from Yonoha on Hub #4086,
comments 8043180505 and 8043436898). -/
public theorem cardLT_components_of_fibration (p : E ⟶ V) [Fibration p]
    {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hV : HasCardinalLT (SSet.π₀ V) κ)
    (hF : ∀ b : V _⦋0⦌, HasCardinalLT (SSet.π₀ (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ V))) κ) :
    HasCardinalLT (SSet.π₀ E) κ :=
  (hasCardinalLT_sigma (fun q : SSet.π₀ V ↦ SSet.π₀ (pbFiber p (compRep V q)))
    κ hV (fun q ↦ hF (compRep V q))).of_surjective _
      (componentMap_surjective p (endpointLifts_of_fibration p))

end KanFibrationComponents

section IteratedCellFiber

/-!
The iterated pullback fiber isomorphism in this section is adapted from Yonoha's verified Lean code
on [Hub #4086 (comment 8043615203)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4086#issuecomment-8043615203).
-/

private def relativeMap {A₀ A₁ A₂ Z : SSet.{u}}
    (a : A₀ ⟶ A₁) (s : A₁ ⟶ A₂) (c : (Δ[0] : SSet.{u}) ⟶ (ihom A₀).obj Z) :
    pullback ((pre (a ≫ s)).app Z) c ⟶ pullback ((pre a).app Z) c :=
  pullback.lift
    (pullback.fst _ _ ≫ (pre s).app Z)
    (pullback.snd _ _)
    (by
      have hw : (pre (a ≫ s)).app Z = (pre s).app Z ≫ (pre a).app Z := by
        simp only [pre_map, NatTrans.comp_app]
      rw [Category.assoc, ← hw, pullback.condition])

private theorem relativeMap_fst {A₀ A₁ A₂ Z : SSet.{u}}
    (a : A₀ ⟶ A₁) (s : A₁ ⟶ A₂) (c : (Δ[0] : SSet.{u}) ⟶ (ihom A₀).obj Z) :
    relativeMap a s c ≫ pullback.fst ((pre a).app Z) c =
      pullback.fst ((pre (a ≫ s)).app Z) c ≫ (pre s).app Z :=
  pullback.lift_fst _ _ _

private theorem relativeMap_snd {A₀ A₁ A₂ Z : SSet.{u}}
    (a : A₀ ⟶ A₁) (s : A₁ ⟶ A₂) (c : (Δ[0] : SSet.{u}) ⟶ (ihom A₀).obj Z) :
    relativeMap a s c ≫ pullback.snd ((pre a).app Z) c =
      pullback.snd ((pre (a ≫ s)).app Z) c :=
  pullback.lift_snd _ _ _

private theorem relativeMap_isPullback {A₀ A₁ A₂ Z : SSet.{u}}
    (a : A₀ ⟶ A₁) (s : A₁ ⟶ A₂) (c : (Δ[0] : SSet.{u}) ⟶ (ihom A₀).obj Z) :
    IsPullback (pullback.fst ((pre (a ≫ s)).app Z) c) (relativeMap a s c)
      ((pre s).app Z) (pullback.fst ((pre a).app Z) c) := by
  have hw : (pre (a ≫ s)).app Z = (pre s).app Z ≫ (pre a).app Z := by
    simp only [pre_map, NatTrans.comp_app]
  have hOuter : IsPullback (pullback.fst ((pre (a ≫ s)).app Z) c)
      (relativeMap a s c ≫ pullback.snd ((pre a).app Z) c)
      ((pre s).app Z ≫ (pre a).app Z) c := by
    rw [relativeMap_snd, ← hw]
    exact IsPullback.of_hasPullback _ _
  exact hOuter.of_bot (relativeMap_fst a s c).symm (IsPullback.of_hasPullback _ _)

private def actualCellFiberIso {A₀ A₁ A₂ K L Z P : SSet.{u}}
    (a : A₀ ⟶ A₁) (s : A₁ ⟶ A₂) (b : K ⟶ A₁) (i : K ⟶ L) (j : L ⟶ A₂)
    (c : (Δ[0] : SSet.{u}) ⟶ (ihom A₀).obj Z)
    (h : IsPullback ((pre j).app Z) ((pre s).app Z) ((pre i).app Z) ((pre b).app Z))
    (t : P ⟶ pullback ((pre a).app Z) c) :
    pullback (relativeMap a s c) t ≅
      pullback ((pre i).app Z) (t ≫ pullback.fst ((pre a).app Z) c ≫ (pre b).app Z) :=
  ((IsPullback.of_hasPullback (relativeMap a s c) t).paste_horiz
    ((relativeMap_isPullback a s c).paste_horiz h)).isoPullback

end IteratedCellFiber

section RelativeMappingFiber

/-- The strict relative mapping fiber `Z^B ×_{Z^A} {ζ}` over `ζ : A ⟶ Z`. -/
private abbrev relFiber {A B Z : SSet.{u}} (i : A ⟶ B) (ζ : A ⟶ Z) : SSet.{u} :=
  pullback ((pre i).app Z) (functionSpaceDiagramPoint ζ)

private theorem functionSpaceDiagramPoint_pre {A B Z : SSet.{u}} (i : A ⟶ B) (g : B ⟶ Z) :
    functionSpaceDiagramPoint g ≫ (pre i).app Z = functionSpaceDiagramPoint (i ≫ g) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change ((pre i).app Z).app (op ⦋0⦌) (SSet.yonedaEquiv (functionSpaceDiagramPoint g)) =
    SSet.yonedaEquiv (functionSpaceDiagramPoint (i ≫ g))
  simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
  exact functionSpaceVertexEquiv_pre i g

private def relFiberVertexEquiv {A B Z : SSet.{u}} (i : A ⟶ B) (ζ : A ⟶ Z) :
    ((Δ[0] : SSet.{u}) ⟶ relFiber i ζ) ≃ { η : B ⟶ Z // i ≫ η = ζ } where
  toFun v :=
    ⟨(functionSpaceVertexEquiv B Z).symm (SSet.yonedaEquiv (v ≫ pullback.fst _ _)), by
      apply (functionSpaceVertexEquiv A Z).injective
      apply SSet.yonedaEquiv.symm.injective
      change functionSpaceDiagramPoint
          (i ≫ (functionSpaceVertexEquiv B Z).symm (SSet.yonedaEquiv (v ≫ pullback.fst _ _))) =
          functionSpaceDiagramPoint ζ
      rw [← functionSpaceDiagramPoint_pre]
      have h1 : functionSpaceDiagramPoint
          ((functionSpaceVertexEquiv B Z).symm (SSet.yonedaEquiv (v ≫ pullback.fst _ _))) =
          v ≫ pullback.fst _ _ := by
        simp [functionSpaceDiagramPoint]
      rw [h1, Category.assoc, pullback.condition, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (v ≫ pullback.snd _ _) (𝟙 Δ[0]), Category.id_comp]⟩
  invFun η :=
    pullback.lift (functionSpaceDiagramPoint η.1) (𝟙 Δ[0]) (by
      rw [Category.id_comp, functionSpaceDiagramPoint_pre, η.2])
  left_inv v := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simp [functionSpaceDiagramPoint]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv η := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst]
    simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- An edge in `relFiber i ζ` gives a simplicial prism relative to `i`. -/
private theorem exists_relHomotopy_of_relFiber_edge {A B Z : SSet.{u}} (i : A ⟶ B) (ζ : A ⟶ Z)
    {v₀ v₁ : (Δ[0] : SSet.{u}) ⟶ relFiber i ζ}
    (e : (relFiber i ζ).Edge (SSet.yonedaEquiv v₀) (SSet.yonedaEquiv v₁)) :
    ∃ H : B ⊗ Δ[1] ⟶ Z,
      SSet.ι₀ ≫ H = (relFiberVertexEquiv i ζ v₀).1 ∧
      SSet.ι₁ ≫ H = (relFiberVertexEquiv i ζ v₁).1 ∧
      (i ▷ (Δ[1] : SSet.{u})) ≫ H = fst A Δ[1] ≫ ζ := by
  let g : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj Z :=
    SSet.yonedaEquiv.symm e.edge ≫ pullback.fst ((pre i).app Z) (functionSpaceDiagramPoint ζ)
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = v₀ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = v₁ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g =
      functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1 := by
    dsimp only [g]
    rw [← Category.assoc, hδ₁]
    simp [relFiberVertexEquiv, functionSpaceDiagramPoint]
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g =
      functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1 := by
    dsimp only [g]
    rw [← Category.assoc, hδ₀]
    simp [relFiberVertexEquiv, functionSpaceDiagramPoint]
  have hEpi : Epi (fst B (Δ[0] : SSet.{u})) :=
    epi_of_epi_fac
      (CartesianMonoidalCategory.lift_fst (𝟙 B) (stdSimplex.isTerminalObj₀.from B))
  have end₀ : SSet.ι₀ ≫ uncurry g = (relFiberVertexEquiv i ζ v₀).1 := by
    have eq := congrArg uncurry hg₀
    rw [uncurry_natural_left] at eq
    have hw : (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry g =
        fst B Δ[0] ≫ SSet.ι₀ ≫ uncurry g := by
      have : B ◁ stdSimplex.δ (1 : Fin 2) = fst B Δ[0] ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀_fst]
        · simp [SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [this, Category.assoc]
    have hpt : uncurry (functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1) =
        fst B Δ[0] ≫ (relFiberVertexEquiv i ζ v₀).1 := by
      have h1 : functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1 =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
            functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1 := by
        rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
      rw [h1, uncurry_functionSpaceDiagramPoint]
    rw [hw, hpt] at eq
    exact (cancel_epi (fst B Δ[0])).1 eq
  have end₁ : SSet.ι₁ ≫ uncurry g = (relFiberVertexEquiv i ζ v₁).1 := by
    have eq := congrArg uncurry hg₁
    rw [uncurry_natural_left] at eq
    have hw : (B ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry g =
        fst B Δ[0] ≫ SSet.ι₁ ≫ uncurry g := by
      have : B ◁ stdSimplex.δ (0 : Fin 2) = fst B Δ[0] ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁_fst]
        · simp [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [this, Category.assoc]
    have hpt : uncurry (functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1) =
        fst B Δ[0] ≫ (relFiberVertexEquiv i ζ v₁).1 := by
      have h1 : functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1 =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
            functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1 := by
        rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
      rw [h1, uncurry_functionSpaceDiagramPoint]
    rw [hw, hpt] at eq
    exact (cancel_epi (fst B Δ[0])).1 eq
  refine ⟨uncurry g, end₀, end₁, ?_⟩
  rw [← uncurry_pre_app]
  have hgB : g ≫ (pre i).app Z =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫
        functionSpaceDiagramPoint ζ := by
    dsimp only [g]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hgB, uncurry_functionSpaceDiagramPoint]

/-- Conversely, a simplicial prism relative to `i` gives an edge in `relFiber i ζ`. -/
private theorem piZero_mk_eq_of_relHomotopy {A B Z : SSet.{u}} (i : A ⟶ B) (ζ : A ⟶ Z)
    {η₀ η₁ : { η : B ⟶ Z // i ≫ η = ζ }}
    (H : B ⊗ Δ[1] ⟶ Z)
    (h₀ : SSet.ι₀ ≫ H = η₀.1) (h₁ : SSet.ι₁ ≫ H = η₁.1)
    (hrel : (i ▷ Δ[1]) ≫ H = fst A Δ[1] ≫ ζ) :
    SSet.π₀.mk (SSet.yonedaEquiv ((relFiberVertexEquiv i ζ).symm η₀)) =
      SSet.π₀.mk (SSet.yonedaEquiv ((relFiberVertexEquiv i ζ).symm η₁)) := by
  have hcur : curry H ≫ (pre i).app Z =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ functionSpaceDiagramPoint ζ := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, hrel]
    have hconst : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hconst, uncurry_functionSpaceDiagramPoint]
  let φ : (Δ[1] : SSet.{u}) ⟶ relFiber i ζ :=
    pullback.lift (curry H) (stdSimplex.isTerminalObj₀.from Δ[1]) hcur
  have hφ₀ : stdSimplex.δ (1 : Fin 2) ≫ φ = (relFiberVertexEquiv i ζ).symm η₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, relFiberVertexEquiv]
      dsimp only [Equiv.coe_fn_symm_mk]
      rw [pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hw : (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ H = fst B Δ[0] ≫ SSet.ι₀ ≫ H := by
        have : B ◁ stdSimplex.δ (1 : Fin 2) = fst B Δ[0] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀_fst]
          · simp [SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [this, Category.assoc]
      have hpt : uncurry (functionSpaceDiagramPoint η₀.1) = fst B Δ[0] ≫ η₀.1 := by
        have h1 : functionSpaceDiagramPoint η₀.1 =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
              functionSpaceDiagramPoint η₀.1 := by
          rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
        rw [h1, uncurry_functionSpaceDiagramPoint]
      rw [hw, h₀, hpt]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hφ₁ : stdSimplex.δ (0 : Fin 2) ≫ φ = (relFiberVertexEquiv i ζ).symm η₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, relFiberVertexEquiv]
      dsimp only [Equiv.coe_fn_symm_mk]
      rw [pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hw : (B ◁ stdSimplex.δ (0 : Fin 2)) ≫ H = fst B Δ[0] ≫ SSet.ι₁ ≫ H := by
        have : B ◁ stdSimplex.δ (0 : Fin 2) = fst B Δ[0] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁_fst]
          · simp [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [this, Category.assoc]
      have hpt : uncurry (functionSpaceDiagramPoint η₁.1) = fst B Δ[0] ≫ η₁.1 := by
        have h1 : functionSpaceDiagramPoint η₁.1 =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
              functionSpaceDiagramPoint η₁.1 := by
          rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
        rw [h1, uncurry_functionSpaceDiagramPoint]
      rw [hw, h₁, hpt]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv φ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hφ₀])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hφ₁]))

/-- The prism collapse `Δ[n] × Δ[1] ⟶ Δ[n + 1]` sending `(i, 0) ↦ i` and advancing `n` at `t = 1`. -/
private def prismCollapse (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := ↾fun z ↦ stdSimplex.objMk (n := ⦋n + 1⦌) (m := m)
    { toFun i := if (stdSimplex.objEquiv z.1).toOrderHom i = Fin.last n ∧
        (stdSimplex.objEquiv z.2).toOrderHom i = 1 then Fin.last (n + 1)
        else ((stdSimplex.objEquiv z.1).toOrderHom i).castSucc
      monotone' i j hij := by
        have h₁ := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · refine (hj ⟨?_, ?_⟩).elim
          · exact le_antisymm (Fin.le_last _) (hi.1 ▸ h₁)
          · exact le_antisymm (Fin.le_last _) (hi.2 ▸ h₂)
        · exact Fin.le_last _
        · exact Fin.castSucc_le_castSucc_iff.2 h₁ }
  naturality _ _ _ := rfl

private theorem prismCollapse_apply {n d : ℕ} (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (t : (Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((prismCollapse.{u} n).app (op ⦋d⦌) (z, t) : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i =
      if z i = Fin.last n ∧ t i = 1 then Fin.last (n + 1) else (z i).castSucc := rfl

private theorem δ_app_apply {n d : ℕ} (j : Fin (n + 2)) (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((stdSimplex.{u}.δ j).app (op ⦋d⦌) z : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i = j.succAbove (z i) :=
  rfl

private theorem ι₀_prismCollapse (n : ℕ) :
    SSet.ι₀ ≫ prismCollapse.{u} n = stdSimplex.δ (Fin.last n).succ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ?_
  refine (prismCollapse_apply z _ i).trans (Eq.trans ?_ (δ_app_apply _ z i).symm)
  rw [ite_eq_right (fun h ↦ zero_ne_one h.2), Fin.succ_last, Fin.succAbove_last]

private theorem ι₁_prismCollapse (n : ℕ) :
    SSet.ι₁ ≫ prismCollapse.{u} n = stdSimplex.δ (Fin.last n).castSucc := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ?_
  refine (prismCollapse_apply z _ i).trans (Eq.trans ?_ (δ_app_apply _ z i).symm)
  by_cases h : z i = Fin.last n
  · rw [ite_eq_left ⟨h, rfl⟩, h, Fin.succAbove_castSucc_self, Fin.succ_last]
  · rw [ite_eq_right (fun h' ↦ h h'.1), Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 h))]

private theorem exists_δ_app_eq {n d : ℕ} (j : Fin (n + 2)) (w : (Δ[n + 1] : SSet.{u}) _⦋d⦌)
    (hw : j ∉ Set.range w) : ∃ z, (stdSimplex.{u}.δ j).app (op ⦋d⦌) z = w := by
  have h : w ∈ (Subcomplex.range (stdSimplex.{u}.δ j)).obj (op ⦋d⦌) := by
    rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
    intro i
    simpa using fun h ↦ hw ⟨i, h⟩
  exact h

/-- `SimplicialHomotopyGroup Z n z` surjects onto `π₀ (relFiber (boundary n).ι (SSet.const z))`. -/
private theorem hasCardinalLT_piZero_relFiber_boundary_const
    {Z : SSet.{u}} (z : Z _⦋0⦌) (n : ℕ) {κ : Cardinal.{v}}
    (hπ : HasCardinalLT (SimplicialHomotopyGroup Z n z) κ) :
    HasCardinalLT (π₀ (relFiber (boundary n).ι (SSet.const z : (∂Δ[n] : SSet.{u}) ⟶ Z))) κ := by
  have hconst_eq : (SSet.const ⟨z, Subcomplex.mem_ofSimplex_obj z⟩ :
      (∂Δ[n] : SSet.{u}) ⟶ Subcomplex.ofSimplex z) ≫ (Subcomplex.ofSimplex z).ι =
      SSet.const z := by simp
  let toVertex (p : Z.PtSimplex n z) :
      { η : (Δ[n] : SSet.{u}) ⟶ Z // (boundary n).ι ≫ η = SSet.const z } :=
    ⟨p.map, p.comm.trans hconst_eq⟩
  let φ : SimplicialHomotopyGroup Z n z →
      π₀ (relFiber (boundary n).ι (SSet.const z : (∂Δ[n] : SSet.{u}) ⟶ Z)) :=
    Quot.lift (fun p ↦ π₀.mk (SSet.yonedaEquiv ((relFiberVertexEquiv _ _).symm (toVertex p))))
      fun p q ⟨r⟩ ↦ by
        refine (piZero_mk_eq_of_relHomotopy (boundary n).ι (SSet.const z)
          (prismCollapse n ≫ r.map) ?_ ?_ ?_).symm
        · rw [← Category.assoc, ι₀_prismCollapse, r.δ_succ_map]
        · rw [← Category.assoc, ι₁_prismCollapse, r.δ_castSucc_map]
        · ext ⟨⟨d⟩⟩ ⟨u, t⟩
          change r.map.app _ ((prismCollapse n).app _ (u.1, t)) =
            (SSet.const z : (∂Δ[n] : SSet.{u}) ⟶ Z).app _ u
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range u.1).1 u.2
          by_cases hj' : j = Fin.last n
          · subst hj'
            have hu : (prismCollapse n).app _ (u.1, t) =
                (stdSimplex.{u}.δ (Fin.last n).succ).app (op ⦋d⦌) u.1 := by
              refine stdSimplex.ext _ _ fun i ↦ ?_
              refine (prismCollapse_apply u.1 _ i).trans (Eq.trans ?_ (δ_app_apply _ u.1 i).symm)
              rw [ite_eq_right (fun h ↦ hj ⟨i, h.1⟩), Fin.succ_last, Fin.succAbove_last]
            rw [hu]
            have hq1 := congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Z ↦ f.app (op ⦋d⦌) u.1) r.δ_succ_map
            have hq2 := congrArg (fun f : (∂Δ[n] : SSet.{u}) ⟶ Z ↦ f.app (op ⦋d⦌) u)
              (q.comm.trans hconst_eq)
            exact hq1.trans hq2
          · obtain ⟨w, hw⟩ := exists_δ_app_eq j.castSucc ((prismCollapse n).app _ (u.1, t)) (by
              rintro ⟨i, hi⟩
              rw [prismCollapse_apply] at hi
              split_ifs at hi with hi'
              · exact (Fin.castSucc_ne_last j) hi.symm
              · exact hj ⟨i, Fin.castSucc_injective _ hi⟩)
            rw [← hw]
            exact congrArg (fun f : (Δ[n] : SSet.{u}) ⟶ Z ↦ f.app (op ⦋d⦌) w)
              (r.δ_map_of_lt _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 hj')))
  refine hπ.of_surjective φ fun c ↦ ?_
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c
  let η := relFiberVertexEquiv (boundary n).ι (SSet.const z) (SSet.yonedaEquiv.symm v)
  let p : Z.PtSimplex n z := ⟨η.1, η.2.trans hconst_eq.symm⟩
  refine ⟨SimplicialHomotopyGroup.mk p, ?_⟩
  change π₀.mk (SSet.yonedaEquiv ((relFiberVertexEquiv _ _).symm η)) = π₀.mk v
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Contraction of `Δ[n]` to vertex `0`: `(j, 0) ↦ 0` and `(j, 1) ↦ j`. -/
private def simplexContraction (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app m := ↾fun z ↦ stdSimplex.objMk (n := ⦋n⦌) (m := m)
    { toFun i := if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then 0
        else (stdSimplex.objEquiv z.1).toOrderHom i
      monotone' i j hij := by
        have h₁ := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exfalso
          exact hi (le_antisymm (h₂.trans (le_of_eq hj)) (Fin.zero_le _))
        · exact h₁ }
  naturality _ _ _ := rfl

private theorem ι₀_simplexContraction (n : ℕ) :
    SSet.ι₀ ≫ simplexContraction.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext ⟨⟨d⟩⟩ z i
  rfl

private theorem ι₁_simplexContraction (n : ℕ) :
    SSet.ι₁ ≫ simplexContraction.{u} n = 𝟙 (Δ[n] : SSet.{u}) := by
  ext ⟨⟨d⟩⟩ z i
  change (if (1 : Fin 2) = 0 then (0 : Fin (n + 1)) else z i).val = (z i).val
  simp

/-- For a Kan complex `Z` with `κ`-small homotopy sets (`0 < κ`), any prescribed boundary
`ζ : ∂Δ[n] ⟶ Z` has a relative filler space `relFiber (boundary n).ι ζ` with `< κ` components. -/
private theorem hasCardinalLT_piZero_relFiber_boundary {Z : SSet.{u}} [Z.KanComplex]
    {κ : Cardinal.{v}} (hκ : 0 < κ)
    (hπ : ∀ (z : Z _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup Z n z) κ)
    (n : ℕ) (ζ : (∂Δ[n] : SSet.{u}) ⟶ Z) :
    HasCardinalLT (π₀ (relFiber (boundary n).ι ζ)) κ := by
  by_cases hne : Nonempty ((relFiber (boundary n).ι ζ) _⦋0⦌)
  · obtain ⟨v⟩ := hne
    let η := relFiberVertexEquiv (boundary n).ι ζ (SSet.yonedaEquiv.symm v)
    let z₀ : Z _⦋0⦌ := η.1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let H : (∂Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Z :=
      ((boundary n).ι ▷ Δ[1]) ≫ simplexContraction n ≫ η.1
    let g : (Δ[1] : SSet.{u}) ⟶ (ihom (∂Δ[n] : SSet.{u})).obj Z := curry H
    have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g =
        functionSpaceDiagramPoint (SSet.const z₀ : (∂Δ[n] : SSet.{u}) ⟶ Z) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hw : ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ H =
          fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ SSet.ι₀ ≫ H := by
        have : (∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) =
            fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀_fst]
          · simp [SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [this, Category.assoc]
      have h0 : SSet.ι₀ ≫ H = SSet.const z₀ := by
        dsimp only [H]
        rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀,
          ι₀_simplexContraction, SSet.const_comp, SSet.comp_const]
      have hpt : uncurry (functionSpaceDiagramPoint (SSet.const z₀ : (∂Δ[n] : SSet.{u}) ⟶ Z)) =
          fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ SSet.const z₀ := by
        have h1 : functionSpaceDiagramPoint (SSet.const z₀ : (∂Δ[n] : SSet.{u}) ⟶ Z) =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
              functionSpaceDiagramPoint (SSet.const z₀) := by
          rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
        rw [h1, uncurry_functionSpaceDiagramPoint]
      rw [hw, h0, hpt]
    have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = functionSpaceDiagramPoint ζ := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hw : ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ H =
          fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ SSet.ι₁ ≫ H := by
        have : (∂Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) =
            fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁_fst]
          · simp [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [this, Category.assoc]
      have h1 : SSet.ι₁ ≫ H = ζ := by
        dsimp only [H]
        rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁,
          ι₁_simplexContraction, Category.id_comp, η.2]
      have hpt : uncurry (functionSpaceDiagramPoint ζ) = fst (∂Δ[n] : SSet.{u}) Δ[0] ≫ ζ := by
        have h1' : functionSpaceDiagramPoint ζ =
            (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
              functionSpaceDiagramPoint ζ := by
          rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
        rw [h1', uncurry_functionSpaceDiagramPoint]
      rw [hw, h1, hpt]
    let p := (pre (boundary n).ι).app Z
    have : Fibration p := inferInstance
    have hpL : leftFibrations p := by
      rintro _ _ _ @⟨m, i, _⟩
      infer_instance
    obtain ⟨s, -, hs⟩ := (fibration_iff_edgeTransport_homotopyInverse p hpL).1 inferInstance g
    have hbij : Function.Bijective (mapπ₀ (s ≫ edgeSectionEvaluation p g 0)) :=
      bijective_mapπ₀_of_hasSimplicialHomotopyInverse hs
    let e₀ : relFiber (boundary n).ι (SSet.const z₀) ≅
        pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) :=
      pullback.congrHom rfl hg₀.symm
    let e₁ : pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) ≅ relFiber (boundary n).ι ζ :=
      pullback.congrHom rfl hg₁
    have hconst := hasCardinalLT_piZero_relFiber_boundary_const z₀ n (hπ z₀ n)
    have hbij' : Function.Bijective
        (mapπ₀ (e₀.hom ≫ (s ≫ edgeSectionEvaluation p g 0) ≫ e₁.hom)) := by
      have hc : mapπ₀ (e₀.hom ≫ (s ≫ edgeSectionEvaluation p g 0) ≫ e₁.hom) =
          mapπ₀ e₁.hom ∘ mapπ₀ (s ≫ edgeSectionEvaluation p g 0) ∘ mapπ₀ e₀.hom := by
        funext x
        simp only [Function.comp_apply, ← mapπ₀_comp_apply, Category.assoc]
      rw [hc]
      have hbe₀ : Function.Bijective (mapπ₀ e₀.hom) :=
        (isIso_iff_bijective (π₀Functor.map e₀.hom)).mp (π₀Functor.mapIso e₀).isIso_hom
      have hbe₁ : Function.Bijective (mapπ₀ e₁.hom) :=
        (isIso_iff_bijective (π₀Functor.map e₁.hom)).mp (π₀Functor.mapIso e₁).isIso_hom
      exact hbe₁.comp (hbij.comp hbe₀)
    exact (hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ hbij') κ).1 hconst
  · have : IsEmpty (π₀ (relFiber (boundary n).ι ζ)) := ⟨fun c ↦ c.rec (fun v ↦ hne ⟨v⟩)⟩
    rw [HasCardinalLT, Cardinal.mk_eq_zero]
    simpa only [Cardinal.lift_zero] using Cardinal.lift_lt.{v, u}.2 hκ

/-- Single-cell induction step: attaching one `d`-cell preserves `< κ` components of the
relative mapping fiber over a fixed base map `a : A₀ ⟶ A₁`. -/
private theorem hasCardinalLT_piZero_relFiber_of_isPushout {A₀ A₁ A₂ Z : SSet.{u}} [Z.KanComplex]
    {d : ℕ} {a : A₀ ⟶ A₁} {b : (∂Δ[d] : SSet.{u}) ⟶ A₁} {s : A₁ ⟶ A₂} {j : (Δ[d] : SSet.{u}) ⟶ A₂}
    (hpo : IsPushout b (boundary d).ι s j)
    {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hπ : ∀ (z : Z _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup Z n z) κ)
    (ζ : A₀ ⟶ Z)
    (hA₁ : HasCardinalLT (π₀ (relFiber a ζ)) κ) :
    HasCardinalLT (π₀ (relFiber (a ≫ s) ζ)) κ := by
  have hκpos : 0 < κ := lt_of_lt_of_le Cardinal.aleph0_pos (Fact.out : κ.IsRegular).aleph0_le
  have hpb : IsPullback ((pre j).app Z) ((pre s).app Z)
      ((pre (boundary d).ι).app Z) ((pre b).app Z) :=
    (isPullback_pre_of_isPushout hpo Z).flip
  have : Mono s := (monomorphisms SSet.{u}).of_isPushout hpo (inferInstance : Mono (boundary d).ι)
  have : Fibration ((pre s).app Z) := inferInstance
  let ρ := relativeMap a s (functionSpaceDiagramPoint ζ)
  have : Fibration ρ := by
    have hpbρ := relativeMap_isPullback a s (functionSpaceDiagramPoint ζ)
    exact (SSet.modelCategoryQuillen.fibration_iff ρ).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback hpbρ
        ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  refine cardLT_components_of_fibration ρ hA₁ fun t₀ ↦ ?_
  let t : (Δ[0] : SSet.{u}) ⟶ relFiber a ζ := SSet.const t₀
  let iso := actualCellFiberIso a s b (boundary d).ι j (functionSpaceDiagramPoint ζ) hpb t
  let η : A₁ ⟶ Z := (relFiberVertexEquiv a ζ t).1
  have ht : t ≫ pullback.fst ((pre a).app Z) (functionSpaceDiagramPoint ζ) ≫ (pre b).app Z =
      functionSpaceDiagramPoint (b ≫ η) := by
    rw [← Category.assoc, ← functionSpaceDiagramPoint_pre]
    congr 1
    simp [η, relFiberVertexEquiv, functionSpaceDiagramPoint]
  let iso' : pullback ρ t ≅ relFiber (boundary d).ι (b ≫ η) :=
    iso ≪≫ pullback.congrHom rfl ht
  have hbij : Function.Bijective (mapπ₀ iso'.hom) :=
    (isIso_iff_bijective (π₀Functor.map iso'.hom)).mp (π₀Functor.mapIso iso').isIso_hom
  exact (hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ hbij) κ).2
    (hasCardinalLT_piZero_relFiber_boundary hκpos hπ d (b ≫ η))

/-- Transport the relative-fiber component bound along an isomorphism of targets under `A₀`. -/
private theorem hasCardinalLT_piZero_relFiber_of_iso {A₀ X Y Z : SSet.{u}}
    {a : A₀ ⟶ X} {a' : A₀ ⟶ Y} (e : X ≅ Y) (h : a ≫ e.hom = a')
    {κ : Cardinal.{v}} {ζ : A₀ ⟶ Z}
    (hX : HasCardinalLT (π₀ (relFiber a ζ)) κ) :
    HasCardinalLT (π₀ (relFiber a' ζ)) κ := by
  have he : (pre a').app Z = (pre e.hom).app Z ≫ (pre a).app Z := by
    rw [← h]; simp only [pre_map, NatTrans.comp_app]
  have he' : (pre a).app Z = (pre e.inv).app Z ≫ (pre a').app Z := by
    rw [← h]
    change (pre a).app Z = (pre e.inv ≫ pre (a ≫ e.hom)).app Z
    rw [← pre_map, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let φ : relFiber a' ζ ≅ relFiber a ζ :=
    { hom := pullback.lift (pullback.fst _ _ ≫ (pre e.hom).app Z) (pullback.snd _ _)
        (by rw [Category.assoc, ← he, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ (pre e.inv).app Z) (pullback.snd _ _)
        (by rw [Category.assoc, ← he', pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
          change pullback.fst _ _ ≫ ((pre e.hom ≫ pre e.inv).app Z) = pullback.fst _ _
          rw [← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app, Category.comp_id]
        · simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
          change pullback.fst _ _ ≫ ((pre e.inv ≫ pre e.hom).app Z) = pullback.fst _ _
          rw [← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app, Category.comp_id]
        · simp }
  have hbij : Function.Bijective (mapπ₀ φ.hom) :=
    (isIso_iff_bijective (π₀Functor.map φ.hom)).mp (π₀Functor.mapIso φ).isIso_hom
  exact (hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ hbij) κ).2 hX

/-- Attaching finitely many `d`-cells preserves `< κ` components of the relative mapping fiber. -/
private theorem hasCardinalLT_piZero_relFiber_of_attachCells {A₀ X Y Z : SSet.{u}} [Z.KanComplex]
    {d : ℕ} {a : A₀ ⟶ X} {f : X ⟶ Y}
    (c : HomotopicalAlgebra.AttachCells.{u} (fun (_ : Unit) ↦ (boundary.{u} d).ι) f)
    [Finite c.ι] {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hπ : ∀ (z : Z _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup Z n z) κ)
    (ζ : A₀ ⟶ Z) (hX : HasCardinalLT (π₀ (relFiber a ζ)) κ) :
    HasCardinalLT (π₀ (relFiber (a ≫ f) ζ)) κ := by
  classical
  have : Fintype c.ι := Fintype.ofFinite _
  have key (s : Finset c.ι) :
      HasCardinalLT (π₀ (relFiber (a ≫ c.partialBase ↑s) ζ)) κ := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact hasCardinalLT_piZero_relFiber_of_iso c.partialAttachmentEmptyIso.symm rfl hX
    | insert x s hx ih =>
      rw [Finset.coe_insert]
      have hpo := c.partialTransition_isPushout_insert ↑s x (Finset.mem_coe.not.2 hx)
      have hcomp : a ≫ c.partialBase (insert x (↑s : Set c.ι)) =
          (a ≫ c.partialBase ↑s) ≫
            c.partialTransition (Set.subset_insert x (↑s : Set c.ι)) := by
        rw [Category.assoc, c.partialBase_transition]
      rw [hcomp]
      exact hasCardinalLT_piZero_relFiber_of_isPushout hpo.flip hπ ζ ih
  have huniv := key Finset.univ
  rw [Finset.coe_univ] at huniv
  have hcomp : (a ≫ c.partialBase Set.univ) ≫ c.partialAttachmentUnivIso.hom = a ≫ f := by
    rw [Category.assoc, c.partialBase_comp_univIso]
  exact hasCardinalLT_piZero_relFiber_of_iso c.partialAttachmentUnivIso hcomp huniv

/-- **Finite relative-cell component bound** (following Yonoha on Hub #4086, comment 8041836362).
For any Kan complex `Z` whose homotopy sets are `< κ` (for regular `κ`), any finite simplicial set
`B`, any monomorphism `i : A ⟶ B`, and any `ζ : A ⟶ Z`, the relative filler space
`relFiber i ζ = Z^B ×_{Z^A} {ζ}` has `< κ` path components. -/
private theorem hasCardinalLT_piZero_relFiber_of_finite {A B Z : SSet.{u}} [Z.KanComplex]
    [B.Finite] (i : A ⟶ B) [Mono i] {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (hπ : ∀ (z : Z _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup Z n z) κ)
    (ζ : A ⟶ Z) :
    HasCardinalLT (π₀ (relFiber i ζ)) κ := by
  let e₀ : A ≅ (skeletonOfMono i 0 : SSet.{u}) :=
    asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso (skeletonOfMono_zero i).symm
  let inc (d : ℕ) : A ⟶ (skeletonOfMono i d : SSet.{u}) :=
    e₀.hom ≫ Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le d))
  have hd (d : ℕ) : HasCardinalLT (π₀ (relFiber (inc d) ζ)) κ := by
    induction d with
    | zero =>
      have hid : (𝟙 A : A ⟶ A) ≫ e₀.hom = inc 0 := by
        dsimp only [inc]
        rw [Category.id_comp, Subcomplex.homOfLE_refl, Category.comp_id]
      refine hasCardinalLT_piZero_relFiber_of_iso e₀ hid ?_
      have hterm : IsTerminal (relFiber (𝟙 A) ζ) := by
        let φ : relFiber (𝟙 A) ζ ≅ (Δ[0] : SSet.{u}) :=
          { hom := pullback.snd _ _
            inv := pullback.lift (functionSpaceDiagramPoint ζ) (𝟙 Δ[0])
              (by rw [pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp])
            hom_inv_id := by
              apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
                have hc := pullback.condition (f := (pre (𝟙 A)).app Z)
                  (g := functionSpaceDiagramPoint ζ)
                simpa only [pre_id, NatTrans.id_app, Category.comp_id] using hc.symm
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
        exact stdSimplex.isTerminalObj₀.ofIso φ.symm
      have : Subsingleton (π₀ (relFiber (𝟙 A) ζ)) := by
        refine ⟨fun c₁ c₂ ↦ ?_⟩
        obtain ⟨x₁, rfl⟩ := π₀.mk_surjective c₁
        obtain ⟨x₂, rfl⟩ := π₀.mk_surjective c₂
        have hx : x₁ = x₂ := by
          apply SSet.yonedaEquiv.symm.injective
          exact hterm.hom_ext _ _
        rw [hx]
      exact hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le
    | succ d ih =>
      let c := (relativeCellComplexOfMono i).attachCells d (not_isMax d)
      have : Finite c.ι :=
        Finite.of_injective (fun cell : relativeCellComplexOfMono.Cell i d ↦ cell.simplex)
          (fun _ _ ↦ relativeCellComplexOfMono.Cell.ext)
      have hstep : inc d ≫ Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.le_succ d)) =
          inc (d + 1) := by
        dsimp only [inc]
        rw [Category.assoc, Subcomplex.homOfLE_comp]
      rw [← hstep]
      exact hasCardinalLT_piZero_relFiber_of_attachCells c hπ ζ ih
  obtain ⟨N, _⟩ := hasDimensionLT_of_finite B
  have htop : skeletonOfMono i N = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ N]
    intro j hj
    rw [skeletonOfMono_obj_eq_top i hj]
    exact Set.subset_univ _
  let eN : (skeletonOfMono i N : SSet.{u}) ≅ B :=
    Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso B
  have hcomp : inc N ≫ eN.hom = i := by
    dsimp only [inc, e₀, eN]
    simp only [Iso.trans_hom, asIso_hom, Category.assoc]
    change Subcomplex.toRange i ≫
      Subcomplex.homOfLE (skeletonOfMono_zero i).symm.le ≫
      Subcomplex.homOfLE ((skeletonOfMono i).monotone (Nat.zero_le N)) ≫
      Subcomplex.homOfLE htop.le ≫ (Subcomplex.topIso B).hom = i
    rw [Subcomplex.topIso_hom]
    simp only [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  exact hasCardinalLT_piZero_relFiber_of_iso eN hcomp (hd N)

private theorem finite_simplicialCube (m : ℕ) : (simplicialCube.{u} m).Finite :=
  (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u, 0} _).1
    ((hasCardinalLT_nonDegenerate_posetNerve_iff (κ := Cardinal.aleph0.{0}) le_rfl).2
      (hasCardinalLT_of_finite _ Cardinal.aleph0.{0} le_rfl))

end RelativeMappingFiber

/-! ### Relative geometric left homotopy from a strict relative prism -/

section RelativeCylinder

private theorem mono_whiskerRight_stdSimplexOne {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (i ▷ (Δ[1] : SSet.{u})) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  change (i.app d x.1, x.2) = (i.app d y.1, y.2) at h
  exact Prod.ext ((mono_iff_injective (i.app d)).1 inferInstance (Prod.mk.inj h).1) (Prod.mk.inj h).2

private theorem simplicialGeometricWeakEquivalences_fst (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (fst X (Δ[1] : SSet.{u})) := by
  refine simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨SSet.ι₀, ⟨?_⟩, ⟨?_⟩⟩
  · refine ⟨(α_ X (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ (X ◁ simplexContraction 1),
      ?_, ?_, ?_⟩
    · apply NatTrans.ext
      funext ⟨d⟩
      induction d using SimplexCategory.rec with
      | _ d =>
        apply ConcreteCategory.hom_ext
        rintro ⟨x, t⟩
        apply Prod.ext rfl
        ext j
        rfl
    · apply NatTrans.ext
      funext ⟨d⟩
      induction d using SimplexCategory.rec with
      | _ d =>
        apply ConcreteCategory.hom_ext
        rintro ⟨x, t⟩
        change (x, (simplexContraction 1).app (op ⦋d⦌) (t, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (X ⊗ Δ[1]) ⟶ Δ[1]).app (op ⦋d⦌) (x, t))) = (x, t)
        refine congrArg (Prod.mk x) ?_
        ext j
        change (if (1 : Fin 2) = 0 then (0 : Fin 2) else t j).val = (t j).val
        simp
    · apply NatTrans.ext
      funext ⟨d⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨u, _⟩
      exact u.2.elim
  · rw [SSet.ι₀_fst]
    exact SSet.RelativeMorphism.Homotopy.refl _

private theorem relativeLeftHomotopy_of_relHomotopy {A B Z : SSet.{u}}
    (i : A ⟶ B) [Mono i] (ζ : A ⟶ Z) {f g : B ⟶ Z}
    (H : B ⊗ Δ[1] ⟶ Z) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g)
    (hrel : (i ▷ Δ[1]) ≫ H = fst A Δ[1] ≫ ζ) :
    CoherentBoundaryHomotopy.RelativeLeftHomotopy
      simplicialGeometricWeakEquivalences i ζ f g := by
  let P := pushout (i ▷ (Δ[1] : SSet.{u})) (fst A Δ[1])
  let inl : B ⊗ Δ[1] ⟶ P := pushout.inl _ _
  let inr : A ⟶ P := pushout.inr _ _
  let j₀ : B ⟶ P := SSet.ι₀ ≫ inl
  let j₁ : B ⟶ P := SSet.ι₁ ≫ inl
  let π : P ⟶ B := pushout.desc (fst B Δ[1]) i (by
    rw [CartesianMonoidalCategory.whiskerRight_fst])
  have hj₀π : j₀ ≫ π = 𝟙 B := by
    dsimp only [j₀, π, inl]
    rw [Category.assoc, pushout.inl_desc, SSet.ι₀_fst]
  have hj₁π : j₁ ≫ π = 𝟙 B := by
    dsimp only [j₁, π, inl]
    rw [Category.assoc, pushout.inl_desc, SSet.ι₁_fst]
  let T : P ⟶ Z := pushout.desc H ζ hrel
  have hT₀ : j₀ ≫ T = f := by
    dsimp only [j₀, T, inl]
    rw [Category.assoc, pushout.inl_desc, h₀]
  have hT₁ : j₁ ≫ T = g := by
    dsimp only [j₁, T, inl]
    rw [Category.assoc, pushout.inl_desc, h₁]
  have hi₀ : i ≫ j₀ = inr := by
    dsimp only [j₀, inl, inr]
    rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, pushout.condition, SSet.ι₀_fst_assoc]
  have hi₁ : i ≫ j₁ = inr := by
    dsimp only [j₁, inl, inr]
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, pushout.condition, SSet.ι₁_fst_assoc]
  have hinrT : inr ≫ T = ζ := pushout.inr_desc H ζ hrel
  have hπ : simplicialGeometricWeakEquivalences π := by
    let : ModelCategory SSet.{u} := kanQuillenModelCategory
    have hmono : Mono (i ▷ (Δ[1] : SSet.{u})) := mono_whiskerRight_stdSimplexOne i
    have hinl : simplicialGeometricWeakEquivalences inl := by
      have hlp := (isLeftProper_iff SSet.{u}).1 KanModelStructure.leftProper
        (IsPushout.of_hasPushout (i ▷ (Δ[1] : SSet.{u})) (fst A Δ[1]))
        ((SSet.modelCategoryQuillen.cofibration_iff _).2 hmono)
        ((weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_fst A))
      exact (weakEquivalence_iff _).1 hlp
    have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact simplicialGeometricWeakEquivalences.of_precomp inl π hinl
      (by rw [pushout.inl_desc]; exact simplicialGeometricWeakEquivalences_fst B)
  exact ⟨⟨P, j₀, j₁, π, hj₀π, hj₁π⟩, inr, ⟨T, hT₀, hT₁⟩, hπ, hi₀, hi₁, hinrT⟩

end RelativeCylinder

/-! ### Transferring homotopy-set bounds to enriched Homs and minimal-model induction -/

section MinimalModelInduction

private theorem hasCardinalLT_enrichedHom_of_nerve
    (D : SmallSimplicialCategory.{u}) [hDKan : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    {κ : Cardinal.{v}}
    (hN : HasKappaSmallHomotopyInvariants (simplicialNerveFunctor.obj D) κ)
    (a b : D) (z : (a ⟶[SSet.{u}] b) _⦋0⦌) (n : ℕ) :
    HasCardinalLT (SimplicialHomotopyGroup (a ⟶[SSet.{u}] b) n z) κ := by
  let x := (coherentNerveVertexEquiv D).symm a
  let y := (coherentNerveVertexEquiv D).symm b
  let N := simplicialNerveFunctor.obj D
  have : N.Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ (fun u v ↦ hDKan u v)
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let K := toKanHomotopyCategory.{u}
  have hproj : IsIso (K.map (coherentRightMappingProjection.app (rightMappingSpace x y))) :=
    isIso_map_coherentRightMappingProjection (rightMappingSpace x y)
  have hcomp_we : simplicialGeometricWeakEquivalences (coherentNerveRightMappingComposite x y) := by
    have : (coherentNerveVertexEquiv D x ⟶[SSet.{u}] coherentNerveVertexEquiv D y).KanComplex := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hDKan a b
    exact coherentNerveRightMappingComposite_geometricWeakEquivalence x y
  have hcomp : IsIso (K.map (coherentNerveRightMappingComposite x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hcomp_we
  let eqObj : (coherentNerveVertexEquiv D x ⟶[SSet.{u}] coherentNerveVertexEquiv D y) ≅
      (a ⟶[SSet.{u}] b) :=
    eqToIso (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  let kIso : K.obj (a ⟶[SSet.{u}] b) ≅ K.obj (rightMappingSpace x y) :=
    (K.mapIso eqObj).symm ≪≫ (asIso (K.map (coherentNerveRightMappingComposite x y))).symm ≪≫
      asIso (K.map (coherentRightMappingProjection.app (rightMappingSpace x y)))
  obtain ⟨φ, hφ⟩ := surjective_map_into_kan_of_geometric_localization K kIso.hom
  have hφInv : HasSimplicialHomotopyInverse φ :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan φ).1 (by rw [hφ]; infer_instance)
  exact hasCardinalLT_homotopySets_of_hasSimplicialHomotopyInverse hφInv (hN.2 x y) z n

private theorem hasCardinalLT_minimalModel_zero {N : SSet.{u}} [N.Quasicategory]
    [InnerFibration (terminal.from N)] {κ : Cardinal.{v}}
    (hObj : HasCardinalLT (isomorphismClasses.obj (Cat.of N.HomotopyCategory)) κ) :
    HasCardinalLT ((minimalModel (terminal.from N)).toSSet _⦋0⦌) κ := by
  let M := minimalModel (terminal.from N)
  refine hObj.of_injective
    (fun x : M.toSSet _⦋0⦌ ↦
      Quotient.mk (isIsomorphicSetoid N.HomotopyCategory) (HomotopyCategory.mk (M.ι.app _ x))) ?_
  intro x y hxy
  obtain ⟨e⟩ := Quotient.exact hxy
  obtain ⟨edge, hedge⟩ := exists_edge_of_homotopyCategory_hom e.hom
  have hinv : Nonempty edge.InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct edge).1 (by rw [hedge]; exact e.isIso_hom)
  let σ : (Δ[0] : SSet.{u}) ⟶ N := SSet.const (M.ι.app (op ⦋0⦌) x)
  let τ : (Δ[0] : SSet.{u}) ⟶ N := SSet.const (M.ι.app (op ⦋0⦌) y)
  let F : (Δ[0] ⊗ Δ[1] : SSet.{u}) ⟶ N := snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm edge.edge
  have hrel : IsHomotopicRelBoundary (terminal.from N) σ τ := by
    apply (isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).2
    refine ⟨F, ?_, ?_, ?_, fun b ↦ ?_⟩
    · dsimp only [F]
      rw [← Category.assoc, SSet.ι₀_snd, ← stdSimplex.δ_one_eq_const, edge.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero]
      rfl
    · dsimp only [F]
      rw [← Category.assoc, SSet.ι₁_snd, ← stdSimplex.δ_zero_eq_const, edge.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero]
      rfl
    · ext ⟨⟨d⟩⟩ ⟨u, _⟩
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range u.1).1 u.2
      exact (hj ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩).elim
    · have hce : cylinderEdge F b = edge.edge := by
        dsimp only [cylinderEdge, F]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
          Equiv.apply_symm_apply]
      obtain ⟨I⟩ := hinv
      exact ⟨I.ofEq hce.symm⟩
  have hσM : Subcomplex.range σ ≤ M := by
    intro d w hw
    rcases hw with ⟨u, rfl⟩
    change (SSet.const x ≫ M.ι).app d u ∈ M.obj d
    exact ((SSet.const x).app d u).2
  have hτM : Subcomplex.range τ ≤ M := by
    intro d w hw
    rcases hw with ⟨u, rfl⟩
    change (SSet.const y ≫ M.ι).app d u ∈ M.obj d
    exact ((SSet.const y).app d u).2
  have hστ : σ = τ := hrel.eq_of_range_le_minimalModel hσM hτM
  have hval : M.ι.app (op ⦋0⦌) x = M.ι.app (op ⦋0⦌) y := by
    simpa only [σ, τ, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hστ
  exact Subtype.ext hval

private theorem hasCardinalLT_fun_fin {α : Type u} {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) (hα : HasCardinalLT α κ) (k : ℕ) :
    HasCardinalLT (Fin k → α) κ := by
  induction k with
  | zero => exact hasCardinalLT_of_finite _ _ hκ
  | succ k ih =>
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (hasCardinalLT_iff_of_equiv e κ).2 (hasCardinalLT_prod hκ hα ih)

private theorem hasCardinalLT_boundary_hom {M : SSet.{u}} {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) (m : ℕ) (hM : HasCardinalLT (M _⦋m⦌) κ) :
    HasCardinalLT ((∂Δ[m + 1] : SSet.{u}) ⟶ M) κ := by
  have hδle (i : Fin (m + 2)) : Subcomplex.range (stdSimplex.{u}.δ i) ≤ ∂Δ[m + 1] := by
    rw [stdSimplex.range_δ, boundary_eq_iSup]
    exact le_iSup (fun j : Fin (m + 2) ↦ stdSimplex.face {j}ᶜ) i
  refine (hasCardinalLT_fun_fin hκ hM (m + 2)).of_injective
    (fun b i ↦ SSet.yonedaEquiv (Subcomplex.lift (stdSimplex.δ i) (hδle i) ≫ b)) ?_
  intro b₁ b₂ h
  apply NatTrans.ext
  funext ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ d =>
    apply ConcreteCategory.hom_ext
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range x).1 hx
    obtain ⟨z, hz⟩ := exists_δ_app_eq i x hi
    have hi' := congrArg (fun f ↦ f i) h
    have hmap := SSet.yonedaEquiv.injective hi'
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋d⦌)) z
    have hsub : (Subcomplex.lift (stdSimplex.δ i) (hδle i)).app (op ⦋d⦌) z =
        (⟨x, hx⟩ : (∂Δ[m + 1] : SSet.{u}) _⦋d⦌) := Subtype.ext hz
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, hsub] using happ

/-- Inductive simplex-count on the minimal model of a locally Kan coherent nerve. -/
private theorem isKappaSmall_minimalModel_of_locallyKan_nerve
    (D : SmallSimplicialCategory.{u}) [hDKan : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (hN : HasKappaSmallHomotopyInvariants (simplicialNerveFunctor.obj D) κ) :
    let N := simplicialNerveFunctor.obj D
    let : N.Quasicategory :=
      @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ (fun a b ↦ hDKan a b)
    let : InnerFibration (terminal.from N) :=
      (SSet.quasicategory_iff_innerFibration N).1 inferInstance
    IsKappaSmall (minimalModel (terminal.from N)).toSSet κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  let N := simplicialNerveFunctor.obj D
  let : N.Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ (fun a b ↦ hDKan a b)
  let : InnerFibration (terminal.from N) :=
    (SSet.quasicategory_iff_innerFibration N).1 inferInstance
  let M := minimalModel (terminal.from N)
  have hdeg : ∀ n : ℕ, HasCardinalLT (M.toSSet _⦋n⦌) κ := by
    intro n
    induction n with
    | zero => exact hasCardinalLT_minimalModel_zero hN.1
    | succ m ih =>
      have hbd : HasCardinalLT ((∂Δ[m + 1] : SSet.{u}) ⟶ M.toSSet) κ :=
        hasCardinalLT_boundary_hom hκ.aleph0_le m ih
      let Fiber (b : (∂Δ[m + 1] : SSet.{u}) ⟶ M.toSSet) :=
        { σ : (Δ[m + 1] : SSet.{u}) ⟶ M.toSSet // (boundary (m + 1)).ι ≫ σ = b }
      have hfib (b : (∂Δ[m + 1] : SSet.{u}) ⟶ M.toSSet) : HasCardinalLT (Fiber b) κ := by
        let f₀ : (∂Δ[m + 1] : SSet.{u}) ⟶ N := b ≫ M.ι
        let iC := (simplicialCubeBoundary.{u} m).ι
        let cC := CoherentNerveBoundaryFillers.endpointBoundaryMap f₀
        have : (simplicialCube.{u} m).Finite := finite_simplicialCube m
        have hZ : HasCardinalLT (π₀ (relFiber iC cC)) κ :=
          hasCardinalLT_piZero_relFiber_of_finite iC
            (hasCardinalLT_enrichedHom_of_nerve D hN _ _) cC
        let toNF (σ : Fiber b) : CoherentNerveBoundaryFillers.NerveFillers f₀ :=
          ⟨σ.1 ≫ M.ι, by rw [← Category.assoc, σ.2]⟩
        let Φ (σ : Fiber b) : π₀ (relFiber iC cC) :=
          π₀.mk (SSet.yonedaEquiv
            ((relFiberVertexEquiv iC cC).symm
              (CoherentNerveBoundaryFillers.endpointFiller f₀ (toNF σ))))
        refine hZ.of_injective Φ fun σ₁ σ₂ hΦ ↦ ?_
        let toNerve (v : (relFiber iC cC) _⦋0⦌) :
            CoherentNerveBoundaryFillers.NerveFillers f₀ :=
          (CoherentNerveBoundaryFillers.fillerEquiv f₀).symm
            (relFiberVertexEquiv iC cC (SSet.yonedaEquiv.symm v))
        have hEqvGen : ∀ v₁ v₂ : (relFiber iC cC) _⦋0⦌,
            Relation.EqvGen SSet.π₀Rel v₁ v₂ →
              IsHomotopicRelBoundary (terminal.from N) (toNerve v₁).val (toNerve v₂).val := by
          intro v₁ v₂ hr
          induction hr with
          | refl v => exact IsHomotopicRelBoundary.refl _ _
          | symm _ _ _ ih =>
            exact (isHomotopicRelBoundary_equivalence (terminal.from N) (m + 1)).symm ih
          | trans _ _ _ _ _ ih₁ ih₂ =>
            exact (isHomotopicRelBoundary_equivalence (terminal.from N) (m + 1)).trans ih₁ ih₂
          | rel a b h =>
            obtain ⟨e⟩ := h
            obtain ⟨H, hH₀, hH₁, hHrel⟩ := exists_relHomotopy_of_relFiber_edge iC cC
              (v₀ := SSet.yonedaEquiv.symm a) (v₁ := SSet.yonedaEquiv.symm b)
              (by simpa only [Equiv.apply_symm_apply] using e)
            have hrlh_cube : CoherentBoundaryHomotopy.RelativeLeftHomotopy
                simplicialGeometricWeakEquivalences iC cC
                (CoherentNerveBoundaryFillers.endpointFiller f₀ (toNerve a)).val
                (CoherentNerveBoundaryFillers.endpointFiller f₀ (toNerve b)).val := by
              have ha : (CoherentNerveBoundaryFillers.endpointFiller f₀ (toNerve a)).val =
                  (relFiberVertexEquiv iC cC (SSet.yonedaEquiv.symm a)).1 := by
                rw [← CoherentNerveBoundaryFillers.fillerEquiv_apply]
                simp only [toNerve, Equiv.apply_symm_apply]
              have hb : (CoherentNerveBoundaryFillers.endpointFiller f₀ (toNerve b)).val =
                  (relFiberVertexEquiv iC cC (SSet.yonedaEquiv.symm b)).1 := by
                rw [← CoherentNerveBoundaryFillers.fillerEquiv_apply]
                simp only [toNerve, Equiv.apply_symm_apply]
              rw [ha, hb]
              exact relativeLeftHomotopy_of_relHomotopy iC cC H hH₀ hH₁ hHrel
            have hrlh_nerve :=
              (CoherentBoundaryHomotopy.nerve_relativeLeftHomotopy_iff_endpoint_of_locallyKan
                f₀ (toNerve a) (toNerve b)).2 hrlh_cube
            have hrlh_nerve' : CoherentBoundaryHomotopy.RelativeLeftHomotopy
                SSet.categoricalEquivalences (boundary (m + 1)).ι
                ((boundary (m + 1)).ι ≫ (toNerve a).val) (toNerve a).val (toNerve b).val := by
              have hbd_eq : (boundary (m + 1)).ι ≫ (toNerve a).val = f₀ := (toNerve a).prop
              exact hbd_eq.symm ▸ hrlh_nerve
            exact RelativeJoyalHomotopyMinimality.isHomotopicRelBoundary_of_relativeLeftHomotopy
              hrlh_nerve'
        have hrel := hEqvGen _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 hΦ)
        have hback (σ : Fiber b) :
            toNerve (SSet.yonedaEquiv ((relFiberVertexEquiv iC cC).symm
              (CoherentNerveBoundaryFillers.endpointFiller f₀ (toNF σ)))) = toNF σ := by
          dsimp only [toNerve]
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
            ← CoherentNerveBoundaryFillers.fillerEquiv_apply]
          exact (CoherentNerveBoundaryFillers.fillerEquiv f₀).symm_apply_apply (toNF σ)
        rw [hback σ₁, hback σ₂] at hrel
        have hrange (σ : Fiber b) : Subcomplex.range (toNF σ).val ≤ M := by
          intro d w hw
          rcases hw with ⟨u, rfl⟩
          exact (σ.1.app d u).2
        have heq : (toNF σ₁).val = (toNF σ₂).val :=
          hrel.eq_of_range_le_minimalModel (hrange σ₁) (hrange σ₂)
        exact Subtype.ext ((cancel_mono M.ι).1 heq)
      refine (hasCardinalLT_sigma Fiber κ hbd hfib).of_surjective
        (fun p : Σ b, Fiber b ↦ SSet.yonedaEquiv p.2.1) ?_
      intro x
      let σ : (Δ[m + 1] : SSet.{u}) ⟶ M.toSSet := SSet.yonedaEquiv.symm x
      exact ⟨⟨(boundary (m + 1)).ι ≫ σ, ⟨σ, rfl⟩⟩, Equiv.apply_symm_apply _ x⟩
  have hNat : HasCardinalLT ℕ κ := by
    rw [HasCardinalLT, Cardinal.mk_nat]
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.{v, 0}.2 hκ₀
  exact (hasCardinalLT_sigma (fun n : ℕ ↦ M.toSSet _⦋n⦌) κ hNat hdeg).of_injective
    (fun s : M.toSSet.N ↦ ⟨s.dim, s.simplex⟩) fun s t h ↦ by
      obtain ⟨n, x, rfl⟩ := s.mk_surjective
      obtain ⟨m, y, rfl⟩ := t.mk_surjective
      have hn : n = m := congrArg Sigma.fst h
      subst m
      have hs : x.val = y.val := eq_of_heq (Sigma.mk.inj h).2
      have hxy : x = y := Subtype.ext hs
      subst hxy
      rfl

end MinimalModelInduction

end EssentiallySmallHomotopyCardinals

/-! ### Main theorems for HTT Proposition 5.4.1.2 -/

/-- **HTT Proposition 5.4.1.2, (1) ⇒ (3).**
For an uncountable regular cardinal `κ`, if an `∞`-category `C` has fewer than `κ` equivalence
classes of objects and all based homotopy sets `π_n(Hom^R_C(x, y), f)` (`n ≥ 0`) are `κ`-small,
then `C` is essentially `κ`-small. -/
public theorem isEssentiallyKappaSmall_of_hasKappaSmallHomotopyInvariants
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (hC : HasKappaSmallHomotopyInvariants C κ) :
    IsEssentiallyKappaSmall C κ := by
  let D := JoyalBergner.bergnerKanReplacement.obj (coherentRealization.obj C)
  let e : C ⟶ simplicialNerveFunctor.obj D :=
    coherentRealizationAdjunction.unit.app C ≫
      simplicialNerveFunctor.map (cgEnrichmentAdjunction.unit.app (coherentRealization.obj C))
  have heW : letI := joyalModelCategory.{u}; weakEquivalences SSet.{u} e :=
    JoyalBergner.derivedUnit_weakEquivalence_singularRealization C
  have he : SimplicialMap.IsCategoricalEquivalence e :=
    (joyalModelCategory_weakEquivalences_iff e).1 heW
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _
      (fun a b ↦ singularEnrichmentHom_kanComplex _ a b)
  have hD : HasKappaSmallHomotopyInvariants (simplicialNerveFunctor.obj D) κ :=
    (hasKappaSmallHomotopyInvariants_iff_of_categoricalEquivalence he κ).1 hC
  have hMinSmall :=
    EssentiallySmallHomotopyCardinals.isKappaSmall_minimalModel_of_locallyKan_nerve D hκ hκ₀ hD
  have hDEss : IsEssentiallyKappaSmall (simplicialNerveFunctor.obj D) κ :=
    (isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel _ κ).2 hMinSmall
  exact hDEss.of_categoricalEquivalence_symm he

/-- **HTT Proposition 5.4.1.2, (1) ⇒ (2)** (chosen minimal model form). -/
public theorem isKappaSmall_minimalModel_of_hasKappaSmallHomotopyInvariants
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (hC : HasKappaSmallHomotopyInvariants C κ) :
    let : InnerFibration (terminal.from C) :=
      (SSet.quasicategory_iff_innerFibration C).1 inferInstance
    IsKappaSmall (minimalModel (terminal.from C)).toSSet κ :=
  (isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel C κ).1
    (isEssentiallyKappaSmall_of_hasKappaSmallHomotopyInvariants hκ hκ₀ hC)

/-- **HTT Proposition 5.4.1.2, (1) ⇒ (2)** (universal minimal model form). -/
public theorem isKappaSmall_of_isMinimalQuasicategory_of_hasKappaSmallHomotopyInvariants
    {C M : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (hC : HasKappaSmallHomotopyInvariants C κ)
    (hM : IsMinimalQuasicategory M) {i : M ⟶ C}
    (hi : SimplicialMap.IsCategoricalEquivalence i) :
    IsKappaSmall M κ :=
  isKappaSmall_of_isMinimalQuasicategory
    (isEssentiallyKappaSmall_of_hasKappaSmallHomotopyInvariants hκ hκ₀ hC) hM hi

/-- **HTT Proposition 5.4.1.2, (1) ⇔ (3).**
For an uncountable regular cardinal `κ` (in an arbitrary cardinal universe `v`), a quasicategory
`C : SSet.{u}` is essentially `κ`-small if and only if its object equivalence classes and all based
homotopy sets `π_n(Hom^R_C(x, y), f)` (`n ≥ 0`) have cardinality strictly less than `κ`. -/
public theorem isEssentiallyKappaSmall_iff_hasKappaSmallHomotopyInvariants
    (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ) :
    IsEssentiallyKappaSmall C κ ↔ HasKappaSmallHomotopyInvariants C κ :=
  ⟨hasKappaSmallHomotopyInvariants_of_isEssentiallyKappaSmall hκ,
    isEssentiallyKappaSmall_of_hasKappaSmallHomotopyInvariants hκ hκ₀⟩

/-- **HTT Proposition 5.4.1.2 (full 5-way equivalence).**
Let `C : SSet.{u}` be an `∞`-category and `κ : Cardinal.{u}` an uncountable regular cardinal.
The following five conditions are equivalent:
1. `HasKappaSmallHomotopyInvariants C κ`: the equivalence classes of objects of `C` and all based
   homotopy sets `π_n(Hom^R_C(x, y), f)` (`n ≥ 0`) are `κ`-small;
2. every minimal model `M ⟶ C` of `C` is `κ`-small;
3. `IsEssentiallyKappaSmall C κ`: there exist a `κ`-small `∞`-category `C₀` and a categorical
   equivalence `C₀ ⟶ C`;
4. `HasKappaSmallPresentation C κ`: there exist a `κ`-small simplicial set `K` and a categorical
   equivalence `K ⟶ C`;
5. `C` is a `κ`-compact object of `Cat_∞`. -/
public theorem essentiallyKappaSmall_tfae (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ) :
    List.TFAE
      [ HasKappaSmallHomotopyInvariants C κ,
        ∀ (M : SSet.{u}) (i : M ⟶ C),
          IsMinimalQuasicategory M → SimplicialMap.IsCategoricalEquivalence i → IsKappaSmall M κ,
        IsEssentiallyKappaSmall C κ,
        HasKappaSmallPresentation C κ,
        IsKappaCompactObject.{u + 1, u, u} κ
          (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩) ] := by
  tfae_have 1 ↔ 3 := (isEssentiallyKappaSmall_iff_hasKappaSmallHomotopyInvariants C hκ hκ₀).symm
  tfae_have 2 ↔ 3 := (isEssentiallyKappaSmall_iff_forall_minimalModel C κ).symm
  tfae_have 3 ↔ 4 := isEssentiallyKappaSmall_iff_hasKappaSmallPresentation C hκ hκ₀
  tfae_have 3 ↔ 5 :=
    ⟨isKappaCompactObject_of_isEssentiallyKappaSmall hκ hκ₀,
      isEssentiallyKappaSmall_of_isKappaCompactObject hκ hκ₀⟩
  tfae_finish

end

end HigherToposTheory
