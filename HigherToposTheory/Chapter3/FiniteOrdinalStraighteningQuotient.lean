module

public import HigherToposTheory.Chapter3.RelativeNerveStraighteningMate
public import HigherToposTheory.Chapter3.RelativeNerveStraighteningFormula
import all HigherToposTheory.Chapter3.RelativeNerveStraighteningFormula
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointIdentity
public import HigherToposTheory.Chapter3.StraighteningJoinedSimplices
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
public import LeanFormalizations.Quasicategories.SubdivisionQuotientDeformation
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite-ordinal straightening quotient: normal form, obstructions, and universal categorical equivalence

[HTT Remark 3.2.5.10 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
(April 9, 2017, printed pp. 197–198).

Requirement (3) of HTT Remark 3.2.5.10 asserts that for a partially ordered set `P` and `X = N(P)`
over itself, the ordinary-counit straightening `St_φ(N(P)ᵒᵖ)(p)` can be identified with the nerve
of the poset of nonempty finite chains in `P` with largest element `p`. As recorded in the source
erratum [Hub #3639](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639)
(authored by `@windshower` / Émillie de Chanterive) and already witnessed in
`Examples/RelativeNerveChainModelCounterexample.lean`, that literal identification fails for
`P = [2]` and `p = 2` (and `docs/ledger.csv` preserves row `3.2.5.10` as `refuted`).

This module formalizes the complete positive and negative finite-ordinal theory developed by
`@Yonoha` on Hub `#3639` together with the Shared-provider bridge, enriched-cone isomorphism, and
`SubdivisionCollapseQuotient` / `MixedPathQuotient` / `mixedHomWeight` comparison checked by
`@u9lyfish` on [Hub #4767](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4767),
for every finite linear order `P ≃o Fin (n + 1)` in an arbitrary universe:

1. **General fiberwise vertex-constant deformation retraction criterion** (`VertexConstantDeformation`,
   adapted from `@Yonoha`'s functor-category argument in
   [`#3639#issuecomment-8045075396`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639#issuecomment-8045075396),
   and routed through Shared's `categoricalEquivalences_of_vertex_constant_deformation` via
   cylinder braiding, reversal, and opposite-equivalence reflection following `@u9lyfish` on Hub
   `#4767`):
   any simplicial map `π : A ⟶ B` admitting a strict section `s : B ⟶ A` (`s ≫ π = 𝟙 B`) and a
   fiberwise vertex-constant homotopy `H : A ⊗ Δ[1] ⟶ A` from `𝟙 A` to `π ≫ s` is a **universal
   categorical equivalence** — both `π` itself and every literal pullback along any simplicial map
   `g : Z ⟶ B` (with no quasicategory or fibrancy assumption on `A`, `B`, or `Z`) are categorical
   equivalences (`VertexConstantDeformation.isCategoricalEquivalence`,
   `VertexConstantDeformation.isCategoricalEquivalence_of_isPullback`).
2. **Literal all-degree quotient normal form and two-sided enriched-cone isomorphism**
   (`NormalizedFlag`, `normalizedQuotient`, `finiteOrdinalNormalPresheaf`,
   `finiteOrdinalStraighteningIso`, `coherentRelativeConeIsoCorrespondence`,
   `coherentRelativeConeIsoNormalForm`, adapted from `@Yonoha` in
   [`#3639#issuecomment-8042748015`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639#issuecomment-8042748015)
   and `@u9lyfish` on Hub `#4767`):
   in reversed labels `q = (e p).rev`, the actual straightening value `St_φ(N(P)ᵒᵖ)(op p)` is
   naturally isomorphic to the simplicial set `normalizedQuotient n q` whose `d`-simplices are pairs
   `(m, B_•)` with `q ≤ m`, `B_0 = {m}`, nested `B_0 ⊆ ⋯ ⊆ B_d ⊆ [m, n]`, and re-cut simplicial
   operators. Moreover, the relative enriched cone
   `coherentRelativeCone (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)` is two-sided isomorphic
   to `asSCat (finiteOrdinalNormalPresheaf e)` via `coherentRelativeConeIsoNormalForm`. Under this
   isomorphism, the tautological cone's forward Hom is normalization (`normalizeMixedPath`), and
   the mounted Book comparison `relativeNerveStraighteningComparison P` is identified with the
   maximum-label projection `normalizedQuotientProjection` (`finiteOrdinalComparison_comm`).
3. **Exact finite-ordinal vertex counts and split surjection** (adapted from `@Yonoha` in
   [`#3639#issuecomment-7981018138`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639#issuecomment-7981018138)):
   `card_vertices_finiteOrdinalStraightening` proves that `St_φ(N(P)ᵒᵖ)(op p)` has exactly
   `(e p).val + 1` vertices (in particular, exactly `3` vertices at `P = [2], p = 2`), and
   `finiteOrdinalComparison_splitSurjective` supplies the strict all-degrees simplicial section.
4. **Non-nerve and non-Kan-fibration obstructions at `P = [2], p = 2`** (adapted from `@Yonoha` in
   [`#3639#issuecomment-8042748015`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639#issuecomment-8042748015)):
   - `isEmpty_finiteOrdinalStraightening_iso_nerve`: `St_φ(N([2])ᵒᵖ)(op 2)` is not isomorphic to the
     nerve of **any** ordinary category (two distinct edges `{0} ⊂ {0, 2}` and `{0} ⊂ {0, 1, 2}`
     span a 2-simplex whose `d₀` face is degenerate).
   - `not_kanFibrations_finiteOrdinalComparison` and `not_leftFibrations_finiteOrdinalComparison`:
     the literal Book comparison at `P = [2], p = 2` fails the `Λ²₀` horn-lifting test, hence is
     neither a Kan fibration nor a left fibration.
5. **Explicit relative deformation retraction, universal categorical equivalence, and terminal
   strict vertex fibers** (adapted from `@Yonoha` in
   [`#3639#issuecomment-8045075396`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3639#issuecomment-8045075396)):
   `normalizedQuotientSection`, `normalizedQuotientHomotopy`, and `finiteOrdinalComparisonDeformation`
   yield:
   - `isCategoricalEquivalence_finiteOrdinalComparison`: the Book comparison `α_P(N(P))(op p)` is a
     categorical equivalence (stronger than the weak homotopy equivalence of HTT Lemma 3.2.5.17(1));
   - `isCategoricalEquivalence_pullback_finiteOrdinalComparison`: it remains a categorical
     equivalence after any literal simplicial-set base change `Z ⟶ 𝔉_{N(P)}(P)(p)ᵒᵖ` (no fibrancy
     assumption on `Z`);
   - `isTerminal_vertexFiber_finiteOrdinalComparison`: every strict vertex fiber is terminal
     (hence isomorphic to `Δ[0]`).
6. **Direct comparison with Shared's `SubdivisionCollapseQuotient` (`Q^n`), `SubdivisionQuotientDeformation`,
   `MixedPathQuotient`, and Book's `mixedHomWeight`** (following `@u9lyfish` on Hub `#4767`):
   - `finiteOrdinalStraighteningToSubdivision e p : St_φ(N(P)ᵒᵖ)(op p) ⟶ subdivisionCollapseQuotient.obj ⦋n⦌`
     fits in a literal simplicial pullback square with the Book comparison `α_P(N(P))(op p)` and
     Shared's projection `subdivisionQuotientProjection.app ⦋n⦌`
     (`isPullback_finiteOrdinalStraighteningToSubdivision`), and reaches all of `Q^n` (is an
     epimorphism, equivalently an isomorphism) if and only if `(e p).rev = 0`
     (`epi_finiteOrdinalStraighteningToSubdivision_iff`,
     `isIso_finiteOrdinalStraighteningToSubdivision_iff`).
   - Pulling back Shared's section `SubdivisionCollapseQuotient.sectionMap n` and cylinder
     `SubdivisionCollapseQuotient.deformation n` along this pullback square recovers literally
     `finiteOrdinalComparisonDeformation e p`
     (`finiteOrdinalComparisonDeformation_section_comp_toSubdivision`,
     `finiteOrdinalComparisonDeformation_homotopy_comp_toSubdivision`).
   - On the universal simplex generator `straighteningSimplexValue`, postcomposition with
     `finiteOrdinalStraighteningToSubdivision` equals `MixedPathQuotient.toQuotient i.rev` via the
     common first maximum as collapse coordinate (`straighteningSimplexValue_comp_toSubdivision`),
     recovering Book's `mixedHomWeight i` after projection and reversal
     (`straighteningSimplexValue_comp_toSubdivision_projection`).

This module leaves the refuted literal chain-poset identification in HTT Remark 3.2.5.10 (3)
unchanged and makes no claim on arbitrary (non-linear) posets.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet SSet.HomotopyCategory
open HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion reverseHomIsInitial)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip pathPrefix mem_prefix)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

attribute [local instance 2000] MonoidalClosed.enrichedCategorySelf

/-! ## Section 1: Fiberwise vertex-constant deformation retractions -/

private theorem ι₀_whiskerRight_local {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₀ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, SSet.ι₀_fst_assoc, Category.assoc, SSet.ι₀_fst,
      Category.comp_id]
  · rw [Category.assoc, whiskerRight_snd, SSet.ι₀_snd, Category.assoc, SSet.ι₀_snd,
      SSet.comp_const]

private theorem ι₁_whiskerRight_local {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.ι₁ ≫ (f ▷ (Δ[1] : SSet.{u})) = f ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, SSet.ι₁_fst_assoc, Category.assoc, SSet.ι₁_fst,
      Category.comp_id]
  · rw [Category.assoc, whiskerRight_snd, SSet.ι₁_snd, Category.assoc, SSet.ι₁_snd,
      SSet.comp_const]

/-- A strict fiberwise deformation retraction `s` of `π : A ⟶ B` whose cylinder homotopy
`H : A ⊗ Δ[1] ⟶ A` from `𝟙 A` to `π ≫ s` lies strictly over `B` and is degenerate on every vertex
of `A`.

No quasicategory or fibrancy assumption is placed on `A` or `B`. Adapted from `@Yonoha`'s
functor-category argument in Hub `#3639#issuecomment-8045075396`. -/
structure VertexConstantDeformation {A B : SSet.{u}} (π : A ⟶ B) where
  /-- Strict simplicial section of `π`. -/
  sectionMap : B ⟶ A
  /-- `sectionMap` is a strict right inverse to `π`. -/
  section_comp : sectionMap ≫ π = 𝟙 B
  /-- Cylinder homotopy from `𝟙 A` to `π ≫ sectionMap`. -/
  homotopy : A ⊗ (Δ[1] : SSet.{u}) ⟶ A
  /-- At endpoint `0`, the homotopy is the identity. -/
  homotopy_zero : SSet.ι₀ ≫ homotopy = 𝟙 A
  /-- At endpoint `1`, the homotopy is the retraction `π ≫ sectionMap`. -/
  homotopy_one : SSet.ι₁ ≫ homotopy = π ≫ sectionMap
  /-- The homotopy lies strictly over `B`. -/
  homotopy_over : homotopy ≫ π = fst A (Δ[1] : SSet.{u}) ≫ π
  /-- On every vertex of `A`, the homotopy edge is degenerate. -/
  homotopy_vertex : ∀ a : A _⦋0⦌, cylinderEdge homotopy a = A.σ 0 a

namespace VertexConstantDeformation

/-- Transport a `VertexConstantDeformation` across an isomorphism of arrows `eA.hom ≫ π' = π ≫ eB.hom`. -/
@[expose]
def ofIso {A B A' B' : SSet.{u}} {π : A ⟶ B} {π' : A' ⟶ B'}
    (D : VertexConstantDeformation π) (eA : A ≅ A') (eB : B ≅ B')
    (hcomm : eA.hom ≫ π' = π ≫ eB.hom) : VertexConstantDeformation π' where
  sectionMap := eB.inv ≫ D.sectionMap ≫ eA.hom
  section_comp := by
    rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc D.sectionMap, D.section_comp,
      Category.id_comp, eB.inv_hom_id]
  homotopy := (eA.inv ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy ≫ eA.hom
  homotopy_zero := by
    rw [← Category.assoc, ι₀_whiskerRight_local, Category.assoc, ← Category.assoc SSet.ι₀,
      D.homotopy_zero, Category.id_comp, eA.inv_hom_id]
  homotopy_one := by
    have hcomm' : π' ≫ eB.inv = eA.inv ≫ π := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hcomm]
    rw [← Category.assoc, ι₁_whiskerRight_local, Category.assoc, ← Category.assoc SSet.ι₁,
      D.homotopy_one, ← Category.assoc, ← Category.assoc, ← hcomm', Category.assoc, Category.assoc]
  homotopy_over := by
    rw [Category.assoc, Category.assoc, hcomm, ← Category.assoc D.homotopy, D.homotopy_over,
      ← Category.assoc, ← Category.assoc, whiskerRight_fst, Category.assoc, Category.assoc, ← hcomm,
      ← Category.assoc eA.inv, eA.inv_hom_id, Category.id_comp]
  homotopy_vertex a' := by
    let a := eA.inv.app (op ⦋0⦌) a'
    have hLift : lift (SSet.const a') (𝟙 (Δ[1] : SSet.{u})) ≫ (eA.inv ▷ (Δ[1] : SSet.{u})) =
        lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
    have hEdge : cylinderEdge ((eA.inv ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy ≫ eA.hom) a' =
        eA.hom.app (op ⦋1⦌) (cylinderEdge D.homotopy a) := by
      unfold cylinderEdge
      rw [← Category.assoc, hLift, ← Category.assoc, SSet.yonedaEquiv_comp]
    rw [hEdge, D.homotopy_vertex a]
    have hnat : eA.hom.app (op ⦋1⦌) (A.σ 0 a) = A'.σ 0 (eA.hom.app (op ⦋0⦌) a) :=
      eA.hom.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op a
    have ha : eA.hom.app (op ⦋0⦌) a = a' :=
      ConcreteCategory.congr_hom (NatTrans.congr_app eA.inv_hom_id (op ⦋0⦌)) a'
    rw [hnat, ha]

private theorem isIso_homMk_degenerate {Q : SSet.{u}} [Q.Quasicategory] (q : Q _⦋0⦌) :
    IsIso (homMk (Edge.mk' (Q.σ 0 q))) := by
  have h1 : Q.δ 1 (Q.σ 0 q) = q := SSet.δ_comp_σ_succ_apply (0 : Fin 1) q
  have h0 : Q.δ 0 (Q.σ 0 q) = q := SSet.δ_comp_σ_self_apply (0 : Fin 1) q
  have hsub : ∀ {x y : Q _⦋0⦌} (hx : x = q) (hy : y = q) (e' : Q.Edge x y),
      e'.edge = Q.σ 0 q → IsIso (homMk e') := by
    rintro x y rfl rfl e' he'
    have hId : IsIso (homMk (Edge.id y)) := by
      rw [HomotopyCategory.homMk_id]
      infer_instance
    have : e' = Edge.id y := Edge.ext he'
    exact this ▸ hId
  exact hsub h1 h0 (Edge.mk' (Q.σ 0 q)) rfl

/-- Postcomposing a vertex-constant homotopy with any map into a quasicategory yields an
equivalence cylinder in the internal functor quasicategory. -/
theorem isEquivalenceCylinder_postcomp {A B Q : SSet.{u}} [Q.Quasicategory] {π : A ⟶ B}
    (D : VertexConstantDeformation π) (g : A ⟶ Q) :
    EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder (D.homotopy ≫ g) := by
  rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
  intro a
  have hEdge : cylinderEdge (D.homotopy ≫ g) a = Q.σ 0 (g.app (op ⦋0⦌) a) := by
    have h1 : cylinderEdge (D.homotopy ≫ g) a = g.app (op ⦋1⦌) (cylinderEdge D.homotopy a) := by
      unfold cylinderEdge
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h1, D.homotopy_vertex a]
    exact g.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op a
  rw [hEdge]
  exact isIso_homMk_degenerate (g.app (op ⦋0⦌) a)

private theorem fst_comp_ι₀_local (A : SSet.{u}) :
    fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₀ = A ◁ stdSimplex.δ (1 : Fin 2) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id, whiskerLeft_fst]
  · rw [Category.assoc, SSet.ι₀_snd, whiskerLeft_snd, SSet.comp_const, stdSimplex.δ_one_eq_const,
      SSet.comp_const]

private theorem fst_comp_ι₁_local (A : SSet.{u}) :
    fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ = A ◁ stdSimplex.δ (0 : Fin 2) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id, whiskerLeft_fst]
  · rw [Category.assoc, SSet.ι₁_snd, whiskerLeft_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const,
      SSet.comp_const]

private theorem functionSpaceVertexEquiv_eq_yoneda_local {A Q : SSet.{u}} (f : A ⟶ Q) :
    SSet.functionSpaceVertexEquiv A Q f = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f)) := by
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change SSet.yonedaEquiv (e.inv ≫ curry' f) = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{u}) ≫ f))
  congr 1

/-- For any map `g : A ⟶ Q` into a quasicategory, `g` and `π ≫ D.sectionMap ≫ g` represent the
same isomorphism class in the functor quasicategory `Fun(A, Q)`. -/
theorem functionSpaceIsoClass_retract {A B Q : SSet.{u}} [Q.Quasicategory] {π : A ⟶ B}
    (D : VertexConstantDeformation π) (g : A ⟶ Q) :
    SSet.functionSpaceIsoClass g = SSet.functionSpaceIsoClass (π ≫ D.sectionMap ≫ g) := by
  let H := D.homotopy ≫ g
  have h0 : SSet.ι₀ ≫ H = g := by
    rw [← Category.assoc, D.homotopy_zero, Category.id_comp]
  have h1 : SSet.ι₁ ≫ H = π ≫ D.sectionMap ≫ g := by
    rw [← Category.assoc, D.homotopy_one, Category.assoc]
  have hCyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H :=
    D.isEquivalenceCylinder_postcomp g
  have hsrc : ((ihom A).obj Q).δ 1 (SSet.yonedaEquiv (curry H)) =
      SSet.functionSpaceVertexEquiv A Q g := by
    rw [← h0, functionSpaceVertexEquiv_eq_yoneda_local, ← Category.assoc, fst_comp_ι₀_local,
      ← stdSimplex.yonedaEquiv_δ_comp, curry_natural_left]
  have htgt : ((ihom A).obj Q).δ 0 (SSet.yonedaEquiv (curry H)) =
      SSet.functionSpaceVertexEquiv A Q (π ≫ D.sectionMap ≫ g) := by
    rw [← h1, functionSpaceVertexEquiv_eq_yoneda_local, ← Category.assoc, fst_comp_ι₁_local,
      ← stdSimplex.yonedaEquiv_δ_comp, curry_natural_left]
  let e : ((ihom A).obj Q).Edge (SSet.functionSpaceVertexEquiv A Q g)
      (SSet.functionSpaceVertexEquiv A Q (π ≫ D.sectionMap ≫ g)) :=
    Edge.mk (SSet.yonedaEquiv (curry H)) hsrc htgt
  have heIso : IsIso (homMk e) := by
    have hInv := (isIso_homMk_iff_nonempty_invStruct _).1 hCyl
    exact (isIso_homMk_iff_nonempty_invStruct e).2 (hInv.map fun I ↦ I.ofEq rfl)
  exact Quotient.sound ⟨@asIso _ _ _ _ _ heIso⟩

private theorem homotopy_vertex_const {A B : SSet.{u}} {π : A ⟶ B}
    (D : VertexConstantDeformation π) (a : A _⦋0⦌) :
    ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy =
      fst (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ SSet.const a := by
  have h1 : lift (SSet.const a : (Δ[1] : SSet.{u}) ⟶ A) (𝟙 (Δ[1] : SSet.{u})) ≫ D.homotopy =
      SSet.const a := by
    apply SSet.yonedaEquiv.injective
    change cylinderEdge D.homotopy a = SSet.yonedaEquiv (SSet.const a : (Δ[1] : SSet.{u}) ⟶ A)
    rw [D.homotopy_vertex a]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map f.op a) (Subsingleton.elim _ _)
  have hsec : snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
      lift (SSet.const a : (Δ[1] : SSet.{u}) ⟶ A) (𝟙 (Δ[1] : SSet.{u})) =
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, whiskerRight_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id, whiskerRight_snd]
  rw [← hsec, Category.assoc, h1, SSet.comp_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- A map admitting a fiberwise vertex-constant deformation retraction is a categorical equivalence
in the Joyal model structure (`SSet.categoricalEquivalences`), with no quasicategory hypothesis on
domain or codomain.

Reuses Shared's `categoricalEquivalences_of_vertex_constant_deformation` by braiding the cylinder,
reversing the interval via `cylinderReverse`, and reflecting through `categoricalEquivalences_op_iff`
(matching `MarkedQRealizationEquivalence`). -/
theorem categoricalEquivalences {A B : SSet.{u}} {π : A ⟶ B}
    (D : VertexConstantDeformation π) : SSet.categoricalEquivalences π := by
  let H : (Δ[1] : SSet.{u}) ⊗ A ⟶ A := (β_ (Δ[1] : SSet.{u}) A).hom ≫ D.homotopy
  have flipTwice : (β_ A (Δ[1] : SSet.{u})).hom ≫ (β_ (Δ[1] : SSet.{u}) A).hom = 𝟙 _ :=
    SymmetricCategory.symmetry A (Δ[1] : SSet.{u})
  have h0 : leftCylinderEndpoint 0 A ≫ H = 𝟙 A := by
    dsimp only [H]
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact D.homotopy_zero
  have h1 : leftCylinderEndpoint 1 A ≫ H = π ≫ D.sectionMap := by
    dsimp only [H]
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, reassoc_of% flipTwice]
    exact D.homotopy_one
  have hv (a : A _⦋0⦌) :
      ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A)) ≫ H =
        snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const a := by
    dsimp only [H]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
      D.homotopy_vertex_const a, CartesianMonoidalCategory.braiding_hom_fst_assoc]
  apply (SSet.categoricalEquivalences_op_iff π).1
  refine (categoricalEquivalences_of_vertex_constant_deformation
    (p := SSet.opFunctor.map π) (s := SSet.opFunctor.map D.sectionMap) ?_
    ((cylinderReverse A).hom ≫ SSet.opFunctor.map H) ?_ ?_ ?_).1
  · rw [← Functor.map_comp, D.section_comp]
    exact SSet.opFunctor.map_id _
  · change leftCylinderEndpoint 0 A.op ≫ ((cylinderReverse A).hom ≫ SSet.opFunctor.map H) = _
    rw [← Category.assoc, cylinderReverse_hom_endpoint, ← Functor.map_comp]
    change SSet.opFunctor.map (leftCylinderEndpoint 1 A ≫ H) = _
    rw [h1, Functor.map_comp]
  · change leftCylinderEndpoint 1 A.op ≫ ((cylinderReverse A).hom ≫ SSet.opFunctor.map H) = _
    rw [← Category.assoc, cylinderReverse_hom_endpoint, ← Functor.map_comp]
    change SSet.opFunctor.map (leftCylinderEndpoint 0 A ≫ H) = _
    rw [h0]
    exact SSet.opFunctor.map_id _
  · intro v
    let w : A _⦋0⦌ := SSet.opObjEquiv v
    let a : (Δ[0] : SSet.{u}) ⟶ A := SSet.const w
    let e := (stdSimplex.opIso.{u} ⦋0⦌).inv
    have h : e ≫ SSet.opFunctor.map a = SSet.const v := by
      dsimp only [a, w]
      rw [op_const, Equiv.symm_apply_apply, SSet.comp_const]
    rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc
      ((Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map a), cylinderReverse_hom_natural,
      Category.assoc _ (SSet.opFunctor.map ((Δ[1] : SSet.{u}) ◁ a)),
      ← Functor.map_comp, hv w, Functor.map_comp]
    rfl

/-- A map admitting a fiberwise vertex-constant deformation retraction is a categorical equivalence
in the Book's sense (`SimplicialMap.IsCategoricalEquivalence`). -/
theorem isCategoricalEquivalence {A B : SSet.{u}} {π : A ⟶ B}
    (D : VertexConstantDeformation π) : SimplicialMap.IsCategoricalEquivalence π :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences π D.categoricalEquivalences

/-- Any literal pullback of a fiberwise vertex-constant deformation retraction along an arbitrary
simplicial map `g : Z ⟶ B` (with no fibrancy assumption on `Z`) inherits a fiberwise
vertex-constant deformation retraction. -/
@[expose]
def pullback {A B P Z : SSet.{u}} {π : A ⟶ B} {g : Z ⟶ B} {p₁ : P ⟶ A} {p₂ : P ⟶ Z}
    (D : VertexConstantDeformation π) (pb : IsPullback p₁ p₂ π g) :
    VertexConstantDeformation p₂ where
  sectionMap := pb.lift (g ≫ D.sectionMap) (𝟙 Z) (by
    rw [Category.assoc, D.section_comp, Category.comp_id, Category.id_comp])
  section_comp := pb.lift_snd _ _ _
  homotopy := pb.lift ((p₁ ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy) (fst P (Δ[1] : SSet.{u}) ≫ p₂) (by
    rw [Category.assoc, D.homotopy_over, ← Category.assoc, whiskerRight_fst, Category.assoc,
      pb.w, Category.assoc])
  homotopy_zero := by
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, ← Category.assoc, ι₀_whiskerRight_local, Category.assoc,
        D.homotopy_zero, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pb.lift_snd, ← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  homotopy_one := by
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, Category.assoc, pb.lift_fst, ← Category.assoc,
        ι₁_whiskerRight_local, Category.assoc, D.homotopy_one, ← Category.assoc, pb.w,
        Category.assoc]
    · rw [Category.assoc, pb.lift_snd, Category.assoc, pb.lift_snd, Category.comp_id,
        ← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  homotopy_over := pb.lift_snd _ _ _
  homotopy_vertex v := by
    have hw : ((p₁ ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy) ≫ π =
        (fst P (Δ[1] : SSet.{u}) ≫ p₂) ≫ g := by
      rw [Category.assoc, D.homotopy_over, ← Category.assoc, whiskerRight_fst, Category.assoc,
        pb.w, Category.assoc]
    apply SSet.yonedaEquiv.symm.injective
    apply pb.hom_ext
    · have hL : SSet.yonedaEquiv.symm (cylinderEdge
          (pb.lift ((p₁ ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy) (fst P (Δ[1] : SSet.{u}) ≫ p₂) hw) v) ≫
            p₁ = lift (SSet.const (p₁.app (op ⦋0⦌) v)) (𝟙 (Δ[1] : SSet.{u})) ≫ D.homotopy := by
        unfold cylinderEdge
        rw [Equiv.symm_apply_apply, Category.assoc, pb.lift_fst, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
        · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
      rw [hL]
      have hD : SSet.yonedaEquiv.symm (P.σ 0 v) ≫ p₁ =
          SSet.yonedaEquiv.symm (A.σ 0 (p₁.app (op ⦋0⦌) v)) := by
        rw [SSet.yonedaEquiv_symm_comp]
        congr 1
        exact p₁.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op v
      rw [hD, ← D.homotopy_vertex (p₁.app (op ⦋0⦌) v)]
      unfold cylinderEdge
      rw [Equiv.symm_apply_apply]
    · have hR : SSet.yonedaEquiv.symm (cylinderEdge
          (pb.lift ((p₁ ▷ (Δ[1] : SSet.{u})) ≫ D.homotopy) (fst P (Δ[1] : SSet.{u}) ≫ p₂) hw) v) ≫
            p₂ = SSet.const (p₂.app (op ⦋0⦌) v) := by
        unfold cylinderEdge
        rw [Equiv.symm_apply_apply, Category.assoc, pb.lift_snd, ← Category.assoc, lift_fst,
          SSet.const_comp]
      rw [hR, SSet.yonedaEquiv_symm_comp]
      have hnat : p₂.app (op ⦋1⦌) (P.σ 0 v) = Z.σ 0 (p₂.app (op ⦋0⦌) v) :=
        p₂.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op v
      rw [hnat]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ Z.map f.op (p₂.app (op ⦋0⦌) v))
        (Subsingleton.elim _ _)

/-- **Universal categorical equivalence**: every literal pullback of a map admitting a fiberwise
vertex-constant deformation retraction is a categorical equivalence, with no fibrancy assumption
on the base-change target `Z`. -/
theorem isCategoricalEquivalence_of_isPullback {A B P Z : SSet.{u}} {π : A ⟶ B} {g : Z ⟶ B}
    {p₁ : P ⟶ A} {p₂ : P ⟶ Z} (D : VertexConstantDeformation π) (pb : IsPullback p₁ p₂ π g) :
    SimplicialMap.IsCategoricalEquivalence p₂ :=
  (D.pullback pb).isCategoricalEquivalence

/-- Universal categorical equivalence for the canonical pullback `pullback π g ⟶ Z`. -/
theorem isCategoricalEquivalence_pullback_snd {A B Z : SSet.{u}} {π : A ⟶ B}
    (D : VertexConstantDeformation π) (g : Z ⟶ B) :
    SimplicialMap.IsCategoricalEquivalence (Limits.pullback.snd π g) :=
  D.isCategoricalEquivalence_of_isPullback (IsPullback.of_hasPullback π g)

end VertexConstantDeformation

/-! ## Section 2: All-degree finite-ordinal quotient normal form -/

/-- A normalized `d`-simplex of the finite-ordinal straightening quotient at reversed base label
`q : Fin (n + 1)` (corresponding to original label `q.rev`).

It records a cut `m ≥ q` together with a nested flag `B_0 ⊆ ⋯ ⊆ B_d ⊆ [m, n]` of subsets of old
labels with `B_0 = {m}` (the apex `t` is implicitly present in every member). Adapted from
`@Yonoha`'s normal-form description in Hub `#3639#issuecomment-8042748015`. -/
@[ext]
structure NormalizedFlag (n d : ℕ) (q : Fin (n + 1)) where
  /-- The normalized lower cut `m = max (A_0 \ {t})`. -/
  cut : Fin (n + 1)
  /-- The cut lies at or above the reversed base index `q`. -/
  le_cut : q ≤ cut
  /-- The nested family of old-label subsets `B_i \ {t}`. -/
  flag : Fin (d + 1) → Finset (Fin (n + 1))
  /-- The initial member contains only the cut `m` (plus the implicit apex `t`). -/
  flag_zero : flag 0 = {cut}
  /-- The flag is nested under inclusion. -/
  flag_mono : Monotone flag
  /-- Every label in the flag lies at or above the cut `m`. -/
  cut_le_mem : ∀ i x, x ∈ flag i → cut ≤ x

namespace NormalizedFlag

variable {n d e : ℕ} {q : Fin (n + 1)}

/-- The cut `m` belongs to every member of the normalized flag. -/
theorem cut_mem (x : NormalizedFlag n d q) (i : Fin (d + 1)) : x.cut ∈ x.flag i := by
  have h0 : x.cut ∈ x.flag 0 := by rw [x.flag_zero]; exact Finset.mem_singleton_self _
  exact x.flag_mono (Fin.zero_le i) h0

/-- Every member of a normalized flag is nonempty. -/
theorem flag_nonempty (x : NormalizedFlag n d q) (i : Fin (d + 1)) : (x.flag i).Nonempty :=
  ⟨x.cut, x.cut_mem i⟩

/-- The greatest old label `a_i = max (B_i \ {t})` in the `i`-th member of the flag. -/
@[expose]
def maxAt (x : NormalizedFlag n d q) (i : Fin (d + 1)) : Fin (n + 1) :=
  (x.flag i).max' (x.flag_nonempty i)

@[simp]
theorem maxAt_mem (x : NormalizedFlag n d q) (i : Fin (d + 1)) : x.maxAt i ∈ x.flag i :=
  Finset.max'_mem _ _

theorem le_maxAt_of_mem (x : NormalizedFlag n d q) {i : Fin (d + 1)} {a : Fin (n + 1)}
    (ha : a ∈ x.flag i) : a ≤ x.maxAt i :=
  Finset.le_max' _ a ha

@[simp]
theorem maxAt_zero (x : NormalizedFlag n d q) : x.maxAt 0 = x.cut := by
  unfold maxAt
  apply le_antisymm
  · have hm : (x.flag 0).max' (x.flag_nonempty 0) ∈ ({x.cut} : Finset (Fin (n + 1))) :=
      x.flag_zero ▸ Finset.max'_mem (x.flag 0) (x.flag_nonempty 0)
    exact le_of_eq (Finset.mem_singleton.mp hm)
  · exact x.cut_le_mem 0 _ (Finset.max'_mem _ _)

theorem maxAt_mono (x : NormalizedFlag n d q) : Monotone x.maxAt := by
  intro i j hij
  exact x.le_maxAt_of_mem (x.flag_mono hij (x.maxAt_mem i))

theorem cut_le_maxAt (x : NormalizedFlag n d q) (i : Fin (d + 1)) : x.cut ≤ x.maxAt i :=
  x.cut_le_mem i _ (x.maxAt_mem i)

theorem le_maxAt (x : NormalizedFlag n d q) (i : Fin (d + 1)) : q ≤ x.maxAt i :=
  x.le_cut.trans (x.cut_le_maxAt i)

/-- Apply a simplicial operator `θ : ⦋e⦌ ⟶ ⦋d⦌` by selecting/repeating flag members and re-cutting
at `m' = max (B_{θ(0)})`. -/
@[expose]
def restrict (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : NormalizedFlag n d q) : NormalizedFlag n e q where
  cut := x.maxAt (θ.toOrderHom 0)
  le_cut := x.le_maxAt (θ.toOrderHom 0)
  flag j := (x.flag (θ.toOrderHom j)).filter (x.maxAt (θ.toOrderHom 0) ≤ ·)
  flag_zero := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hge⟩
      exact le_antisymm (x.le_maxAt_of_mem ha) hge
    · rintro rfl
      exact ⟨x.maxAt_mem _, le_rfl⟩
  flag_mono := fun j₁ j₂ hj a ha ↦ by
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨x.flag_mono (θ.toOrderHom.monotone hj) ha.1, ha.2⟩
  cut_le_mem := fun _ _ ha ↦ (Finset.mem_filter.mp ha).2

@[simp]
theorem maxAt_restrict (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : NormalizedFlag n d q) (j : Fin (e + 1)) :
    (x.restrict θ).maxAt j = x.maxAt (θ.toOrderHom j) := by
  apply le_antisymm
  · have hm := (x.restrict θ).maxAt_mem j
    exact x.le_maxAt_of_mem (Finset.mem_filter.mp hm).1
  · apply (x.restrict θ).le_maxAt_of_mem
    rw [restrict, Finset.mem_filter]
    exact ⟨x.maxAt_mem _, x.maxAt_mono (θ.toOrderHom.monotone (Fin.zero_le j))⟩

theorem restrict_id (x : NormalizedFlag n d q) : x.restrict (𝟙 ⦋d⦌) = x := by
  apply NormalizedFlag.ext
  · exact x.maxAt_zero
  · funext i
    change (x.flag i).filter (x.maxAt 0 ≤ ·) = x.flag i
    rw [x.maxAt_zero]
    ext a
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact x.cut_le_mem i a

theorem restrict_comp {k : ℕ} (θ₁ : ⦋k⦌ ⟶ ⦋e⦌) (θ₂ : ⦋e⦌ ⟶ ⦋d⦌) (x : NormalizedFlag n d q) :
    (x.restrict θ₂).restrict θ₁ = x.restrict (θ₁ ≫ θ₂) := by
  apply NormalizedFlag.ext
  · exact x.maxAt_restrict θ₂ (θ₁.toOrderHom 0)
  · funext i
    change ((x.flag (θ₂.toOrderHom (θ₁.toOrderHom i))).filter (x.maxAt (θ₂.toOrderHom 0) ≤ ·)).filter
        ((x.restrict θ₂).maxAt (θ₁.toOrderHom 0) ≤ ·) =
      (x.flag (θ₂.toOrderHom (θ₁.toOrderHom i))).filter
        (x.maxAt (θ₂.toOrderHom (θ₁.toOrderHom 0)) ≤ ·)
    rw [x.maxAt_restrict θ₂ (θ₁.toOrderHom 0), Finset.filter_filter]
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, _, h2⟩
      exact ⟨ha, h2⟩
    · rintro ⟨ha, h2⟩
      exact ⟨ha, (x.maxAt_mono (θ₂.toOrderHom.monotone (Fin.zero_le _))).trans h2, h2⟩

/-- Relax the lower bound `q₂` to any smaller `q₁ ≤ q₂` without changing the normalized flag. -/
@[expose]
def weaken {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) (x : NormalizedFlag n d q₂) :
    NormalizedFlag n d q₁ where
  cut := x.cut
  le_cut := h.trans x.le_cut
  flag := x.flag
  flag_zero := x.flag_zero
  flag_mono := x.flag_mono
  cut_le_mem := x.cut_le_mem

@[simp]
theorem weaken_restrict {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) (θ : ⦋e⦌ ⟶ ⦋d⦌)
    (x : NormalizedFlag n d q₂) :
    (x.weaken h).restrict θ = (x.restrict θ).weaken h := rfl

@[simp]
theorem weaken_maxAt {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) (x : NormalizedFlag n d q₂)
    (i : Fin (d + 1)) : (x.weaken h).maxAt i = x.maxAt i := rfl

end NormalizedFlag

/-- The simplicial set of normalized flags at reversed base label `q : Fin (n + 1)`. -/
@[expose]
def normalizedQuotient (n : ℕ) (q : Fin (n + 1)) : SSet.{u} where
  obj d := ULift.{u} (NormalizedFlag n d.unop.len q)
  map θ := ↾fun x ↦ ⟨x.down.restrict θ.unop⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (x.down.restrict_id)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (x.down.restrict_comp _ _).symm

/-- Inclusion of normalized flags when weakening the lower bound `q₁ ≤ q₂`. -/
@[expose]
def normalizedQuotientWeaken {n : ℕ} {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) :
    normalizedQuotient.{u} n q₂ ⟶ normalizedQuotient.{u} n q₁ where
  app _ := ↾fun x ↦ ⟨x.down.weaken h⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The upper interval `[q, n] ⊆ Fin (n + 1)` in reversed labels, lifted to universe `u`. -/
abbrev ReversedInterval (n : ℕ) (q : Fin (n + 1)) : Type u :=
  ULift.{u} {a : Fin (n + 1) // q ≤ a}

/-- Inclusion of upper intervals `[q₂, n] ↪ [q₁, n]` for `q₁ ≤ q₂`. -/
@[expose]
def reversedIntervalInclusion {n : ℕ} {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) :
    ReversedInterval.{u} n q₂ ⥤ ReversedInterval.{u} n q₁ where
  obj a := ⟨⟨a.down.val, h.trans a.down.property⟩⟩
  map f := homOfLE (leOfHom f)

/-- The projection `π : normalizedQuotient n q ⟶ nerve (ReversedInterval n q)` recording the
sequence of greatest old labels `a_i = max (B_i \ {t})`. -/
@[expose]
def normalizedQuotientProjection (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotient.{u} n q ⟶ nerve (ReversedInterval.{u} n q) where
  app d := ↾fun x ↦
    { obj := fun i ↦ ⟨⟨x.down.maxAt i, x.down.le_maxAt i⟩⟩
      map := fun {i j} f ↦ homOfLE (x.down.maxAt_mono (leOfHom f)) }
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro x
    refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply Subtype.ext
    exact x.down.maxAt_restrict θ.unop j

theorem reversedInterval_le_of_hom {n : ℕ} {q : Fin (n + 1)}
    {a b : ReversedInterval.{u} n q} (f : a ⟶ b) : a.down.val ≤ b.down.val :=
  (leOfHom (X := ReversedInterval.{u} n q) f)

/-- The normalized flag assigned by `normalizedQuotientSection` to a chain in `[q, n]`. -/
@[expose]
def sectionFlag {n d : ℕ} {q : Fin (n + 1)}
    (a : ComposableArrows (ReversedInterval.{u} n q) d) : NormalizedFlag n d q where
  cut := (a.obj 0).down.val
  le_cut := (a.obj 0).down.property
  flag i := Finset.Icc (a.obj 0).down.val (a.obj i).down.val
  flag_zero := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩⟩
  flag_mono := fun i j hij x hx ↦ by
    simp only [Finset.mem_Icc] at hx ⊢
    exact ⟨hx.1, hx.2.trans (reversedInterval_le_of_hom (a.map (homOfLE hij)))⟩
  cut_le_mem := fun _ _ hx ↦ (Finset.mem_Icc.mp hx).1

theorem sectionFlag_maxAt {n d : ℕ} {q : Fin (n + 1)}
    (a : ComposableArrows (ReversedInterval.{u} n q) d) (i : Fin (d + 1)) :
    (sectionFlag a).maxAt i = (a.obj i).down.val := by
  have h0 : (a.obj 0).down.val ≤ (a.obj i).down.val :=
    reversedInterval_le_of_hom (a.map (homOfLE (Fin.zero_le i)))
  exact le_antisymm (Finset.mem_Icc.mp ((sectionFlag a).maxAt_mem i)).2
    ((sectionFlag a).le_maxAt_of_mem (Finset.mem_Icc.mpr ⟨h0, le_rfl⟩))

/-- The explicit simplicial section `s : nerve (ReversedInterval n q) ⟶ normalizedQuotient n q`
sending `(a_0 ≤ ⋯ ≤ a_d)` to `(a_0, ([a_0, a_i])_i)`, following `@Yonoha` in Hub
`#3639#issuecomment-8045075396`. -/
@[expose]
def normalizedQuotientSection (n : ℕ) (q : Fin (n + 1)) :
    nerve (ReversedInterval.{u} n q) ⟶ normalizedQuotient.{u} n q where
  app d := ↾fun (a : ComposableArrows (ReversedInterval.{u} n q) d.unop.len) ↦ ⟨sectionFlag a⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    let a' : ComposableArrows (ReversedInterval.{u} n q) d.unop.len := a
    apply congrArg ULift.up
    have h0 : (a'.obj 0).down.val ≤ (a'.obj (θ.unop.toOrderHom 0)).down.val :=
      reversedInterval_le_of_hom (a'.map (homOfLE (Fin.zero_le _)))
    apply NormalizedFlag.ext
    · exact (sectionFlag_maxAt a' (θ.unop.toOrderHom 0)).symm
    · funext j
      change Finset.Icc (a'.obj (θ.unop.toOrderHom 0)).down.val
          (a'.obj (θ.unop.toOrderHom j)).down.val =
        (Finset.Icc (a'.obj 0).down.val (a'.obj (θ.unop.toOrderHom j)).down.val).filter
          ((sectionFlag a').maxAt (θ.unop.toOrderHom 0) ≤ ·)
      rw [sectionFlag_maxAt a' (θ.unop.toOrderHom 0)]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨⟨h0.trans hx.1, hx.2⟩, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1.2⟩⟩

/-- `normalizedQuotientSection` is a strict right inverse of `normalizedQuotientProjection`. -/
@[reassoc, simp]
theorem normalizedQuotientSection_comp_projection (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotientSection.{u} n q ≫ normalizedQuotientProjection.{u} n q = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let a' : ComposableArrows (ReversedInterval.{u} n q) d.unop.len := a
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply Subtype.ext
  exact sectionFlag_maxAt a' i

/-- The normalized flag assigned by `normalizedQuotientHomotopy` to `(x, ε)`. -/
@[expose]
def homotopyFlag {n d : ℕ} {q : Fin (n + 1)} (x : NormalizedFlag n d q)
    (ε : Fin (d + 1) →o Fin 2) : NormalizedFlag n d q where
  cut := x.cut
  le_cut := x.le_cut
  flag i := if ε i = 0 then x.flag i else Finset.Icc x.cut (x.maxAt i)
  flag_zero := by
    by_cases h : ε 0 = 0
    · simp [h, x.flag_zero]
    · simp only [h, ↓reduceIte, NormalizedFlag.maxAt_zero]
      ext a
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ha ↦ le_antisymm ha.2 ha.1, fun ha ↦ ⟨le_of_eq ha.symm, le_of_eq ha⟩⟩
  flag_mono := fun i j hij a ha ↦ by
    have hε : ε i ≤ ε j := ε.monotone hij
    by_cases hi : ε i = 0
    · simp only [hi, ↓reduceIte] at ha
      by_cases hj : ε j = 0
      · simp only [hj, ↓reduceIte]
        exact x.flag_mono hij ha
      · simp only [hj, ↓reduceIte, Finset.mem_Icc]
        exact ⟨x.cut_le_mem i a ha, (x.le_maxAt_of_mem ha).trans (x.maxAt_mono hij)⟩
    · have hj : ε j ≠ 0 := by
        intro h0
        exact hi (le_antisymm (h0 ▸ hε) (Fin.zero_le _))
      simp only [hi, hj, ↓reduceIte, Finset.mem_Icc] at ha ⊢
      exact ⟨ha.1, ha.2.trans (x.maxAt_mono hij)⟩
  cut_le_mem := fun i a ha ↦ by
    by_cases hi : ε i = 0
    · simp only [hi, ↓reduceIte] at ha
      exact x.cut_le_mem i a ha
    · simp only [hi, ↓reduceIte, Finset.mem_Icc] at ha
      exact ha.1

private theorem homotopyFlag_maxAt {n d : ℕ} {q : Fin (n + 1)} (x : NormalizedFlag n d q)
    (ε : Fin (d + 1) →o Fin 2) (i : Fin (d + 1)) :
    (homotopyFlag x ε).maxAt i = x.maxAt i := by
  by_cases h : ε i = 0
  · apply le_antisymm
    · have hm := (homotopyFlag x ε).maxAt_mem i
      change (homotopyFlag x ε).maxAt i ∈ (if ε i = 0 then x.flag i else _) at hm
      simp only [h, ↓reduceIte] at hm
      exact x.le_maxAt_of_mem hm
    · apply (homotopyFlag x ε).le_maxAt_of_mem
      change x.maxAt i ∈ (if ε i = 0 then x.flag i else _)
      simp only [h, ↓reduceIte]
      exact x.maxAt_mem i
  · apply le_antisymm
    · have hm := (homotopyFlag x ε).maxAt_mem i
      change (homotopyFlag x ε).maxAt i ∈ (if ε i = 0 then x.flag i else Finset.Icc x.cut (x.maxAt i)) at hm
      simp only [h, ↓reduceIte, Finset.mem_Icc] at hm
      exact hm.2
    · apply (homotopyFlag x ε).le_maxAt_of_mem
      change x.maxAt i ∈ (if ε i = 0 then x.flag i else Finset.Icc x.cut (x.maxAt i))
      simp only [h, ↓reduceIte, Finset.mem_Icc]
      exact ⟨x.cut_le_maxAt i, le_rfl⟩

/-- The explicit fiberwise vertex-constant homotopy
`H : normalizedQuotient n q ⊗ Δ[1] ⟶ normalizedQuotient n q` closing each flag member `B_i` to
the interval `[m, a_i]` once `ε(i) = 1`, following `@Yonoha` in Hub
`#3639#issuecomment-8045075396`. -/
@[expose]
def normalizedQuotientHomotopy (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotient.{u} n q ⊗ (Δ[1] : SSet.{u}) ⟶ normalizedQuotient.{u} n q where
  app d := ↾fun p ↦ ⟨homotopyFlag p.1.down (stdSimplex.objEquiv p.2).toOrderHom⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, ε₀⟩
    let ε : Fin (d.unop.len + 1) →o Fin 2 := (stdSimplex.objEquiv ε₀).toOrderHom
    apply congrArg ULift.up
    apply NormalizedFlag.ext
    · exact (homotopyFlag_maxAt x ε (θ.unop.toOrderHom 0)).symm
    · funext j
      change (if ε (θ.unop.toOrderHom j) = 0 then (x.restrict θ.unop).flag j
            else Finset.Icc (x.restrict θ.unop).cut ((x.restrict θ.unop).maxAt j)) =
          ((homotopyFlag x ε).flag (θ.unop.toOrderHom j)).filter
            ((homotopyFlag x ε).maxAt (θ.unop.toOrderHom 0) ≤ ·)
      rw [homotopyFlag_maxAt x ε (θ.unop.toOrderHom 0)]
      change _ = (if ε (θ.unop.toOrderHom j) = 0 then x.flag (θ.unop.toOrderHom j)
            else Finset.Icc x.cut (x.maxAt (θ.unop.toOrderHom j))).filter _
      by_cases hj : ε (θ.unop.toOrderHom j) = 0
      · simp only [hj, ↓reduceIte, NormalizedFlag.restrict]
      · simp only [hj, ↓reduceIte]
        rw [NormalizedFlag.maxAt_restrict]
        simp only [NormalizedFlag.restrict]
        ext a
        simp only [Finset.mem_Icc, Finset.mem_filter]
        exact ⟨fun ha ↦ ⟨⟨(x.cut_le_maxAt _).trans ha.1, ha.2⟩, ha.1⟩,
          fun ha ↦ ⟨ha.2, ha.1.2⟩⟩

@[simp]
theorem normalizedQuotientHomotopy_zero (n : ℕ) (q : Fin (n + 1)) :
    SSet.ι₀ ≫ normalizedQuotientHomotopy.{u} n q = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · rfl
  · funext j
    change (if (0 : Fin 2) = 0 then x.down.flag j else Finset.Icc x.down.cut (x.down.maxAt j)) =
      x.down.flag j
    simp

@[simp]
theorem normalizedQuotientHomotopy_one (n : ℕ) (q : Fin (n + 1)) :
    SSet.ι₁ ≫ normalizedQuotientHomotopy.{u} n q =
      normalizedQuotientProjection.{u} n q ≫ normalizedQuotientSection.{u} n q := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · exact x.down.maxAt_zero.symm
  · funext j
    change (if (1 : Fin 2) = 0 then x.down.flag j else Finset.Icc x.down.cut (x.down.maxAt j)) =
      Finset.Icc (x.down.maxAt 0) (x.down.maxAt j)
    simp [NormalizedFlag.maxAt_zero]

@[reassoc, simp]
theorem normalizedQuotientHomotopy_over (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotientHomotopy.{u} n q ≫ normalizedQuotientProjection.{u} n q =
      fst _ _ ≫ normalizedQuotientProjection.{u} n q := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ε₀⟩
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply Subtype.ext
  exact homotopyFlag_maxAt x (stdSimplex.objEquiv ε₀).toOrderHom i

/-- The deformation homotopy fixes the image of `normalizedQuotientSection` throughout. -/
theorem normalizedQuotientHomotopy_fixes_section (n : ℕ) (q : Fin (n + 1)) :
    (normalizedQuotientSection.{u} n q ▷ (Δ[1] : SSet.{u})) ≫
        normalizedQuotientHomotopy.{u} n q =
      fst _ _ ≫ normalizedQuotientSection.{u} n q := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, ε₀⟩
  let a' : ComposableArrows (ReversedInterval.{u} n q) d.unop.len := a
  let ε : Fin (d.unop.len + 1) →o Fin 2 := (stdSimplex.objEquiv ε₀).toOrderHom
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · rfl
  · funext i
    change (if ε i = 0 then (sectionFlag a').flag i
        else Finset.Icc (sectionFlag a').cut ((sectionFlag a').maxAt i)) =
      (sectionFlag a').flag i
    rw [sectionFlag_maxAt a' i]
    change (if ε i = 0 then Finset.Icc (a'.obj 0).down.val (a'.obj i).down.val
        else Finset.Icc (a'.obj 0).down.val (a'.obj i).down.val) =
      Finset.Icc (a'.obj 0).down.val (a'.obj i).down.val
    simp

theorem normalizedQuotientHomotopy_vertex (n : ℕ) (q : Fin (n + 1))
    (v : (normalizedQuotient.{u} n q) _⦋0⦌) :
    cylinderEdge (normalizedQuotientHomotopy.{u} n q) v =
      (normalizedQuotient.{u} n q).σ 0 v := by
  let x : NormalizedFlag n 0 q := v.down
  let y : NormalizedFlag n 1 q := x.restrict (SimplexCategory.σ (0 : Fin 1))
  have hcut : y.cut = x.cut := by
    change x.maxAt ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 0) = x.cut
    rw [Fin.fin_one_eq_zero ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 0), x.maxAt_zero]
  have hflag (i : Fin 2) : y.flag i = {x.cut} := by
    change (x.flag ((SimplexCategory.σ (0 : Fin 1)).toOrderHom i)).filter
      (x.maxAt ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 0) ≤ ·) = {x.cut}
    rw [Fin.fin_one_eq_zero ((SimplexCategory.σ (0 : Fin 1)).toOrderHom i),
      Fin.fin_one_eq_zero ((SimplexCategory.σ (0 : Fin 1)).toOrderHom 0),
      x.flag_zero, x.maxAt_zero]
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    intro h
    exact le_of_eq h.symm
  have hmax (i : Fin 2) : y.maxAt i = x.cut := by
    rw [NormalizedFlag.maxAt_restrict,
      Fin.fin_one_eq_zero ((SimplexCategory.σ (0 : Fin 1)).toOrderHom i), x.maxAt_zero]
  have hlift : (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (⟨y⟩, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    apply Prod.ext
    · change ((SSet.const v).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = ⟨y⟩
      apply congrArg ULift.up
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ x.restrict f) (Subsingleton.elim _ _)
    · rfl
  change (normalizedQuotientHomotopy.{u} n q).app (op ⦋1⦌)
      ((lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))).app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = ⟨y⟩
  rw [hlift]
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · rfl
  · funext i
    change (if (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))).toOrderHom i = 0
        then y.flag i else Finset.Icc y.cut (y.maxAt i)) = y.flag i
    rw [hflag i, hcut, hmax i, Finset.Icc_self, ite_self]

/-- Naturality of `normalizedQuotientProjection` under weakening the base label `q₁ ≤ q₂`. -/
theorem normalizedQuotientProjection_natural {n : ℕ} {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) :
    normalizedQuotientWeaken.{u} h ≫ normalizedQuotientProjection.{u} n q₁ =
      normalizedQuotientProjection.{u} n q₂ ≫ nerveMap (reversedIntervalInclusion.{u} h) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- Naturality of `normalizedQuotientSection` under weakening the base label `q₁ ≤ q₂`. -/
theorem normalizedQuotientSection_natural {n : ℕ} {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) :
    nerveMap (reversedIntervalInclusion.{u} h) ≫ normalizedQuotientSection.{u} n q₁ =
      normalizedQuotientSection.{u} n q₂ ≫ normalizedQuotientWeaken.{u} h := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  exact congrArg ULift.up (NormalizedFlag.ext rfl rfl)

/-- Naturality of `normalizedQuotientHomotopy` under weakening the base label `q₁ ≤ q₂`. -/
theorem normalizedQuotientHomotopy_natural {n : ℕ} {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂) :
    (normalizedQuotientWeaken.{u} h ▷ (Δ[1] : SSet.{u})) ≫
        normalizedQuotientHomotopy.{u} n q₁ =
      normalizedQuotientHomotopy.{u} n q₂ ≫ normalizedQuotientWeaken.{u} h := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ε⟩
  exact congrArg ULift.up (NormalizedFlag.ext rfl rfl)

/-- The bundled fiberwise vertex-constant deformation retraction of
`normalizedQuotientProjection n q`. -/
@[expose]
def normalizedQuotientDeformation (n : ℕ) (q : Fin (n + 1)) :
    VertexConstantDeformation (normalizedQuotientProjection.{u} n q) where
  sectionMap := normalizedQuotientSection.{u} n q
  section_comp := normalizedQuotientSection_comp_projection.{u} n q
  homotopy := normalizedQuotientHomotopy.{u} n q
  homotopy_zero := normalizedQuotientHomotopy_zero.{u} n q
  homotopy_one := normalizedQuotientHomotopy_one.{u} n q
  homotopy_over := normalizedQuotientHomotopy_over.{u} n q
  homotopy_vertex := normalizedQuotientHomotopy_vertex.{u} n q

/-- Every strict vertex fiber of `normalizedQuotientProjection n q` is terminal (`≅ Δ[0]`):
a constant sequence `a_i = k` forces `m = k` and `B_i = {k}` at every degree. -/
def isTerminal_pullback_normalizedQuotientProjection_const (n : ℕ) (q : Fin (n + 1))
    (k : (nerve (ReversedInterval.{u} n q)) _⦋0⦌) :
    IsTerminal (Limits.pullback (normalizedQuotientProjection.{u} n q)
      (SSet.const k : (Δ[0] : SSet.{u}) ⟶ nerve (ReversedInterval.{u} n q))) := by
  let kc : (Δ[0] : SSet.{u}) ⟶ nerve (ReversedInterval.{u} n q) := SSet.const k
  let ptMap : (Δ[0] : SSet.{u}) ⟶ Limits.pullback (normalizedQuotientProjection.{u} n q) kc :=
    Limits.pullback.lift (kc ≫ normalizedQuotientSection.{u} n q) (𝟙 _) (by
      rw [Category.assoc, normalizedQuotientSection_comp_projection, Category.comp_id,
        Category.id_comp])
  refine IsTerminal.ofUniqueHom (fun Z ↦ SSet.stdSimplex.isTerminalObj₀.from Z ≫ ptMap) ?_
  intro Z f
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, ← Category.assoc]
    have hconst : SSet.stdSimplex.isTerminalObj₀.from Z ≫ kc = (SSet.const k : Z ⟶ _) := by
      rw [SSet.comp_const]
    rw [hconst]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    rcases d with ⟨⟨m⟩⟩
    have hval : ∀ i : Fin (m + 1),
        ((Limits.pullback.fst (normalizedQuotientProjection.{u} n q) kc).app (op ⦋m⦌)
          (f.app (op ⦋m⦌) z)).down.maxAt i = (k.obj 0).down.val := fun i ↦ by
      have h := congrArg (fun c : ComposableArrows (ReversedInterval.{u} n q) m ↦ (c.obj i).down.val)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (show f ≫ Limits.pullback.fst _ _ ≫ normalizedQuotientProjection.{u} n q =
              f ≫ Limits.pullback.snd _ _ ≫ kc by
            rw [Limits.pullback.condition]) (op ⦋m⦌)) z)
      exact h
    let x := ((Limits.pullback.fst (normalizedQuotientProjection.{u} n q) kc).app (op ⦋m⦌)
      (f.app (op ⦋m⦌) z)).down
    apply congrArg ULift.up
    apply NormalizedFlag.ext
    · have h0 := hval 0
      rw [NormalizedFlag.maxAt_zero] at h0
      exact h0
    · funext i
      have h0 := hval 0
      rw [NormalizedFlag.maxAt_zero] at h0
      have hi := hval i
      change x.flag i = Finset.Icc (k.obj 0).down.val (k.obj 0).down.val
      ext a
      simp only [Finset.mem_Icc]
      constructor
      · intro ha
        exact ⟨h0 ▸ x.cut_le_mem i a ha, hi ▸ x.le_maxAt_of_mem ha⟩
      · rintro ⟨h1, h2⟩
        have ha : a = x.cut := (le_antisymm h2 h1).trans h0.symm
        exact ha ▸ x.cut_mem i
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ## Section 3: Normalization of mixed paths and presheaf isomorphism -/

/-- Extract the nonempty finite set of old labels in `[0, n]` of a mixed path `p : pt i ⟶ tip n`. -/
@[expose]
def mixedPathOldLabels {n : ℕ} {i : Fin (n + 1)} (p : pt.{u} i ⟶ tip n) :
    Finset (Fin (n + 1)) :=
  (pathPrefix p).finset.image ULift.down

theorem mem_mixedPathOldLabels {n : ℕ} {i : Fin (n + 1)} (p : pt.{u} i ⟶ tip n)
    (k : Fin (n + 1)) :
    k ∈ mixedPathOldLabels p ↔ ULift.up k.castSucc ∈ p.I := by
  simp only [mixedPathOldLabels, Finset.mem_image]
  constructor
  · rintro ⟨⟨a⟩, ha, rfl⟩
    exact (mem_prefix p a).1 ha
  · intro hk
    exact ⟨ULift.up k, (mem_prefix p k).2 hk, rfl⟩

theorem i_mem_mixedPathOldLabels {n : ℕ} {i : Fin (n + 1)} (p : pt.{u} i ⟶ tip n) :
    i ∈ mixedPathOldLabels p :=
  (mem_mixedPathOldLabels p i).2 p.left

theorem mixedPathOldLabels_nonempty {n : ℕ} {i : Fin (n + 1)} (p : pt.{u} i ⟶ tip n) :
    (mixedPathOldLabels p).Nonempty :=
  ⟨i, i_mem_mixedPathOldLabels p⟩

theorem mixedPathOldLabels_max'_eq {n : ℕ} {i : Fin (n + 1)} (p : pt.{u} i ⟶ tip n) :
    (mixedPathOldLabels p).max' (mixedPathOldLabels_nonempty p) =
      (subdivisionMaximum n (pathPrefix p)).down := by
  apply le_antisymm
  · have hm := Finset.max'_mem (mixedPathOldLabels p) (mixedPathOldLabels_nonempty p)
    have hm' : ULift.up ((mixedPathOldLabels p).max' (mixedPathOldLabels_nonempty p)) ∈
        (pathPrefix p).finset := (mem_prefix p _).2 ((mem_mixedPathOldLabels p _).1 hm)
    exact Finset.le_max' (pathPrefix p).finset _ hm'
  · have hm := Finset.max'_mem (pathPrefix p).finset (pathPrefix p).nonempty
    exact Finset.le_max' (mixedPathOldLabels p) _
      ((mem_mixedPathOldLabels p _).2 ((mem_prefix p _).1 hm))

/-- Normalize a `d`-simplex of mixed paths `pt i.rev ⟶ tip n` by cutting at
`m = max (A_0 \ {t})` and trimming every member to `[m, n]`. -/
@[expose]
def normalizeMixedFlag {n d : ℕ} {i : Fin (n + 1)}
    (w : (MixedHom.{u} i) _⦋d⦌) : NormalizedFlag n d i.rev where
  cut := (mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty (w.obj 0))
  le_cut := Finset.le_max' _ _ (i_mem_mixedPathOldLabels (w.obj 0))
  flag j := (mixedPathOldLabels (w.obj j)).filter
    ((mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty (w.obj 0)) ≤ ·)
  flag_zero := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hge⟩
      exact le_antisymm (Finset.le_max' _ _ ha) hge
    · rintro rfl
      exact ⟨Finset.max'_mem _ _, le_rfl⟩
  flag_mono := fun j₁ j₂ hj a ha ↦ by
    simp only [Finset.mem_filter] at ha ⊢
    refine ⟨?_, ha.2⟩
    rw [mem_mixedPathOldLabels] at ha ⊢
    exact (w.map (homOfLE hj)).hom.down.down ha.1
  cut_le_mem := fun _ _ ha ↦ (Finset.mem_filter.mp ha).2

private theorem normalizeMixedFlag_maxAt {n d : ℕ} {i : Fin (n + 1)}
    (w : (MixedHom.{u} i) _⦋d⦌) (j : Fin (d + 1)) :
    (normalizeMixedFlag w).maxAt j =
      (mixedPathOldLabels (w.obj j)).max' (mixedPathOldLabels_nonempty (w.obj j)) := by
  apply le_antisymm
  · have hm : (normalizeMixedFlag w).maxAt j ∈ (mixedPathOldLabels (w.obj j)).filter _ :=
      (normalizeMixedFlag w).maxAt_mem j
    exact Finset.le_max' _ _ (Finset.mem_filter.mp hm).1
  · apply (normalizeMixedFlag w).le_maxAt_of_mem
    change _ ∈ (mixedPathOldLabels (w.obj j)).filter _
    rw [Finset.mem_filter]
    refine ⟨Finset.max'_mem _ _, ?_⟩
    have hm0 := Finset.max'_mem (mixedPathOldLabels (w.obj 0)) (mixedPathOldLabels_nonempty _)
    have hm0j : (mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty _) ∈
        mixedPathOldLabels (w.obj j) := by
      rw [mem_mixedPathOldLabels] at hm0 ⊢
      exact (w.map (homOfLE (Fin.zero_le j))).hom.down.down hm0
    exact Finset.le_max' _ _ hm0j

/-- Naturality of `normalizeMixedFlag` under simplicial restriction. -/
private theorem normalizeMixedFlag_map {n d₁ d₂ : ℕ} {i : Fin (n + 1)}
    (θ : op ⦋d₁⦌ ⟶ op ⦋d₂⦌) (w : (MixedHom.{u} i) _⦋d₁⦌) :
    normalizeMixedFlag ((MixedHom.{u} i).map θ w) = (normalizeMixedFlag w).restrict θ.unop := by
  apply NormalizedFlag.ext
  · exact (normalizeMixedFlag_maxAt w (θ.unop.toOrderHom 0)).symm
  · funext j
    change (mixedPathOldLabels (w.obj (θ.unop.toOrderHom j))).filter
        ((mixedPathOldLabels (w.obj (θ.unop.toOrderHom 0))).max'
          (mixedPathOldLabels_nonempty _) ≤ ·) =
      ((mixedPathOldLabels (w.obj (θ.unop.toOrderHom j))).filter
        ((mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty _) ≤ ·)).filter
        ((normalizeMixedFlag w).maxAt (θ.unop.toOrderHom 0) ≤ ·)
    rw [normalizeMixedFlag_maxAt w (θ.unop.toOrderHom 0), Finset.filter_filter]
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hge⟩
      refine ⟨ha, ?_, hge⟩
      have hm0 := Finset.max'_mem (mixedPathOldLabels (w.obj 0)) (mixedPathOldLabels_nonempty _)
      have hm0' : (mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty _) ∈
          mixedPathOldLabels (w.obj (θ.unop.toOrderHom 0)) := by
        rw [mem_mixedPathOldLabels] at hm0 ⊢
        exact (w.map (homOfLE (Fin.zero_le _))).hom.down.down hm0
      exact (Finset.le_max' _ _ hm0').trans hge
    · rintro ⟨ha, _, hge⟩
      exact ⟨ha, hge⟩

/-- The normalization map `MixedHom i ⟶ normalizedQuotient n i.rev` as a simplicial morphism. -/
@[expose]
def normalizeMixedPath {n : ℕ} (i : Fin (n + 1)) :
    MixedHom.{u} i ⟶ normalizedQuotient.{u} n i.rev where
  app d := ↾fun w ↦ ⟨normalizeMixedFlag w⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro w
    rcases d with ⟨⟨d⟩⟩; rcases e with ⟨⟨e⟩⟩
    exact congrArg ULift.up (normalizeMixedFlag_map θ w)

/-- Embed a normalized flag `(m, B_•)` as a `d`-simplex of `pt m ⟶[SSet] tip n` by adjoining the
apex `t` to every member. -/
@[expose]
def embedNormalizedFlag {n d : ℕ} {q : Fin (n + 1)} (x : NormalizedFlag n d q) :
    (pt.{u} x.cut ⟶[SSet.{u}] tip n) _⦋d⦌ where
  obj j :=
    { I := {t | t.down = Fin.last (n + 1) ∨ ∃ k ∈ x.flag j, t.down = k.castSucc}
      left := Or.inr ⟨x.cut, x.cut_mem j, rfl⟩
      right := Or.inl rfl
      left_le := by
        rintro ⟨t⟩ (ht | ⟨k, hk, ht⟩)
        · change x.cut.castSucc ≤ t
          dsimp only at ht
          rw [ht]
          exact Fin.le_last _
        · change x.cut.castSucc ≤ t
          dsimp only at ht
          rw [ht]
          exact Fin.castSucc_le_castSucc_iff.mpr (x.cut_le_mem j k hk)
      le_right := fun ⟨t⟩ _ ↦ Fin.le_last t }
  map {j₁ j₂} hj := ⟨⟨⟨fun t ht ↦ ht.imp id fun ⟨k, hk, h⟩ ↦ ⟨k, x.flag_mono (leOfHom hj) hk, h⟩⟩⟩⟩

/-- Normalizing an embedded normalized flag recovers the original flag strictly. -/
theorem normalizeMixedFlag_embed {n d : ℕ} {q : Fin (n + 1)} (x : NormalizedFlag n d q) :
    (normalizeMixedFlag (i := x.cut.rev)
      ((eqToHom (congrArg (fun a : Fin (n + 1) ↦ pt.{u} a ⟶[SSet.{u}] tip n)
        (Fin.rev_rev x.cut).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} x))).weaken
        (by rw [Fin.rev_rev]; exact x.le_cut) = x := by
  let w : (MixedHom.{u} x.cut.rev) _⦋d⦌ :=
    (eqToHom (congrArg (fun a : Fin (n + 1) ↦ pt.{u} a ⟶[SSet.{u}] tip n)
      (Fin.rev_rev x.cut).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} x)
  have hmem (j : Fin (d + 1)) (k : Fin (n + 1)) :
      k ∈ mixedPathOldLabels (w.obj j) ↔ k ∈ x.flag j := by
    have hEq : ∀ {a : Fin (n + 1)} (ha : x.cut = a) (u : (pt.{u} x.cut ⟶[SSet.{u}] tip n) _⦋d⦌),
        (((eqToHom (congrArg (fun b : Fin (n + 1) ↦ pt.{u} b ⟶[SSet.{u}] tip n) ha)).app
          (op ⦋d⦌) u).obj j).I = (u.obj j).I := by
      rintro a rfl u
      rfl
    rw [mem_mixedPathOldLabels, hEq (Fin.rev_rev x.cut).symm]
    change (k.castSucc = Fin.last (n + 1) ∨ ∃ a ∈ x.flag j, k.castSucc = a.castSucc) ↔ k ∈ x.flag j
    simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  have hset (j : Fin (d + 1)) : mixedPathOldLabels (w.obj j) = x.flag j := by
    ext k
    exact hmem j k
  have hcut : (mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty (w.obj 0)) = x.cut := by
    have hm : (mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty (w.obj 0)) ∈
        ({x.cut} : Finset (Fin (n + 1))) :=
      x.flag_zero ▸ hset 0 ▸ Finset.max'_mem (mixedPathOldLabels (w.obj 0))
        (mixedPathOldLabels_nonempty (w.obj 0))
    exact Finset.mem_singleton.mp hm
  apply NormalizedFlag.ext
  · exact hcut
  · funext j
    change (mixedPathOldLabels (w.obj j)).filter
      ((mixedPathOldLabels (w.obj 0)).max' (mixedPathOldLabels_nonempty (w.obj 0)) ≤ ·) = x.flag j
    rw [hcut, hset j]
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ha ↦ ha.1, fun ha ↦ ⟨ha, x.cut_le_mem j a ha⟩⟩

/-- Prefix old-block simplex extracting vertices `≤ m` from a `d`-simplex of mixed paths. -/
private def mixedPathPrefixSimplex {n d : ℕ} {i : Fin (n + 1)} (w : (MixedHom.{u} i) _⦋d⦌) :
    (pt.{u} i.rev ⟶[SSet.{u}] pt.{u} (normalizeMixedFlag w).cut) _⦋d⦌ where
  obj j :=
    let m := (normalizeMixedFlag w).cut
    { I := {t | t ∈ (w.obj j).I ∧ t ≤ ULift.up m.castSucc}
      left := ⟨(w.obj j).left, Fin.castSucc_le_castSucc_iff.mpr (normalizeMixedFlag w).le_cut⟩
      right := ⟨(mem_mixedPathOldLabels (w.obj j) m).1 (by
        have hm0 : m ∈ mixedPathOldLabels (w.obj 0) :=
          Finset.max'_mem (mixedPathOldLabels (w.obj 0)) (mixedPathOldLabels_nonempty (w.obj 0))
        rw [mem_mixedPathOldLabels] at hm0 ⊢
        exact (w.map (homOfLE (Fin.zero_le j))).hom.down.down hm0), le_rfl⟩
      left_le := fun t ht ↦ (w.obj j).left_le t ht.1
      le_right := fun _ ht ↦ ht.2 }
  map {j₁ j₂} hj := ⟨⟨⟨fun t ht ↦ ⟨(w.map hj).hom.down.down ht.1, ht.2⟩⟩⟩⟩

/-- **All-degree mixed-path decomposition**: every `d`-simplex `w` of `pt i.rev ⟶ tip n` factors
strictly in the enriched thickening as the composition of its prefix old-block simplex
`pt i.rev ⟶ pt m` with the embedded normalized flag `pt m ⟶ tip n`. -/
private theorem mixedPath_eq_eComp_embed {n d : ℕ} {i : Fin (n + 1)} (w : (MixedHom.{u} i) _⦋d⦌) :
    (eComp SSet.{u} (pt.{u} i.rev) (pt.{u} (normalizeMixedFlag w).cut) (tip n)).app (op ⦋d⦌)
      ⟨mixedPathPrefixSimplex w, embedNormalizedFlag (normalizeMixedFlag w)⟩ = w := by
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path (pt.{u} i.rev).as (tip n).as)
    (funext fun j ↦ ?_)
  apply SimplicialThickening.Path.ext
  ext ⟨t⟩
  change (ULift.up t ∈ (w.obj j).I ∧
        (ULift.up t : ULift.{u} (Fin (n + 2))) ≤ ULift.up (normalizeMixedFlag w).cut.castSucc) ∨
      (t = Fin.last (n + 1) ∨ ∃ k ∈ (normalizeMixedFlag w).flag j, t = k.castSucc) ↔
    ULift.up t ∈ (w.obj j).I
  cases t using Fin.lastCases with
  | last =>
    exact iff_of_true (Or.inr (Or.inl rfl)) (w.obj j).right
  | cast k =>
    constructor
    · rintro (⟨hk, _⟩ | hlast | ⟨a, ha, hka⟩)
      · exact hk
      · exact absurd hlast (Fin.castSucc_ne_last k)
      · have hka' : k = a := Fin.castSucc_injective _ hka
        subst hka'
        have ha' : k ∈ (mixedPathOldLabels (w.obj j)).filter _ := ha
        exact (mem_mixedPathOldLabels (w.obj j) k).1 (Finset.mem_filter.mp ha').1
    · intro hk
      by_cases hle : k ≤ (normalizeMixedFlag w).cut
      · exact Or.inl ⟨hk, Fin.castSucc_le_castSucc_iff.mpr hle⟩
      · refine Or.inr (Or.inr ⟨k, ?_, rfl⟩)
        change k ∈ (mixedPathOldLabels (w.obj j)).filter _
        rw [Finset.mem_filter]
        exact ⟨(mem_mixedPathOldLabels (w.obj j) k).2 hk, le_of_not_ge hle⟩

/-- Precomposing a mixed path by any old-block path simplex preserves its normalized flag
(just relaxing the lower bound). -/
private theorem normalizeMixedFlag_eComp {n d : ℕ} {i j : Fin (n + 1)} (h : j.rev ≤ i.rev)
    (a : (pt.{u} j.rev ⟶[SSet.{u}] pt.{u} i.rev) _⦋d⦌) (b : (MixedHom.{u} i) _⦋d⦌) :
    normalizeMixedFlag ((eComp SSet.{u} (pt.{u} j.rev) (pt.{u} i.rev) (tip n)).app (op ⦋d⦌) ⟨a, b⟩) =
      (normalizeMixedFlag b).weaken h := by
  let c := (eComp SSet.{u} (pt.{u} j.rev) (pt.{u} i.rev) (tip n)).app (op ⦋d⦌) ⟨a, b⟩
  have hmem (r : Fin (d + 1)) (k : Fin (n + 1)) :
      k ∈ mixedPathOldLabels (c.obj r) ↔
        ULift.up k.castSucc ∈ (a.obj r).I ∨ k ∈ mixedPathOldLabels (b.obj r) := by
    rw [mem_mixedPathOldLabels, mem_mixedPathOldLabels]
    rfl
  have hcut : (mixedPathOldLabels (c.obj 0)).max' (mixedPathOldLabels_nonempty (c.obj 0)) =
      (normalizeMixedFlag b).cut := by
    apply le_antisymm
    · have hm := Finset.max'_mem (mixedPathOldLabels (c.obj 0))
        (mixedPathOldLabels_nonempty (c.obj 0))
      rcases (hmem 0 _).1 hm with ha | hb
      · have hle : _ ≤ i.rev := Fin.castSucc_le_castSucc_iff.mp ((a.obj 0).le_right _ ha)
        exact hle.trans (normalizeMixedFlag b).le_cut
      · exact Finset.le_max' _ _ hb
    · apply Finset.le_max'
      exact (hmem 0 _).2 (Or.inr (Finset.max'_mem (mixedPathOldLabels (b.obj 0))
        (mixedPathOldLabels_nonempty (b.obj 0))))
  apply NormalizedFlag.ext
  · exact hcut
  · funext r
    change (mixedPathOldLabels (c.obj r)).filter
        ((mixedPathOldLabels (c.obj 0)).max' (mixedPathOldLabels_nonempty (c.obj 0)) ≤ ·) =
      (mixedPathOldLabels (b.obj r)).filter ((normalizeMixedFlag b).cut ≤ ·)
    rw [hcut]
    ext k
    simp only [Finset.mem_filter, hmem r k]
    constructor
    · rintro ⟨ha | hb, hge⟩
      · have hle : k ≤ i.rev := Fin.castSucc_le_castSucc_iff.mp ((a.obj r).le_right _ ha)
        have hki : k = i.rev := le_antisymm hle ((normalizeMixedFlag b).le_cut.trans hge)
        subst hki
        exact ⟨i_mem_mixedPathOldLabels (b.obj r), hge⟩
      · exact ⟨hb, hge⟩
    · rintro ⟨hb, hge⟩
      exact ⟨Or.inr hb, hge⟩

/-! ### Simplicial presheaf of normalized quotients on a finite linear order -/

section FiniteLinearOrder

variable {n : ℕ} {P : Type u} [LinearOrder P] (e : P ≃o Fin (n + 1))

/-- The ordinary covariant diagram `P ⥤ SSet.{u}` sending `p` to `normalizedQuotient n (e p).rev`
and `b ≤ a` to `normalizedQuotientWeaken`. -/
@[expose]
def finiteOrdinalNormalFunctor : P ⥤ SSet.{u} where
  obj p := normalizedQuotient.{u} n (e p).rev
  map f := normalizedQuotientWeaken.{u} (Fin.rev_le_rev.mpr (e.monotone (leOfHom f)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial presheaf on `OrdinaryOppositeBase P` assigning `normalizedQuotient n (e p).rev`
to `op p`, with old-arrow action given by `normalizedQuotientWeaken`. -/
@[expose]
def finiteOrdinalNormalPresheaf : SimplicialPresheaf (OrdinaryOppositeBase P) :=
  (doubleDiscreteOpposite P).comp SSet.{u}
    (@ordinaryFunctorEnriched P _ SSet.{u} _ (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u})
      (finiteOrdinalNormalFunctor e))

/-- The action of `finiteOrdinalNormalPresheaf e` on an arrow `f : b ⟶ a` in `P` (i.e. `f.op` in
`OrdinaryOppositeBase P`) is `normalizedQuotientWeaken`. -/
theorem finiteOrdinalNormalPresheaf_action_app {d : SimplexCategoryᵒᵖ} (a b : P) (f : b ⟶ a)
    (z : (normalizedQuotient.{u} n (e b).rev).obj d) :
    ((finiteOrdinalNormalPresheaf e).action (op a) (op b)).app d ⟨f.op, z⟩ =
      (normalizedQuotientWeaken.{u} (Fin.rev_le_rev.mpr (e.monotone (leOfHom f)))).app d z := by
  let A := normalizedQuotient.{u} n (e b).rev
  let E := normalizedQuotient.{u} n (e a).rev
  let H := @EnrichedCategory.Hom SSet.{u} _ _ (OrdinaryOppositeBase P) _ (op a) (op b)
  let k : A ⟶ E := normalizedQuotientWeaken.{u} (Fin.rev_le_rev.mpr (e.monotone (leOfHom f)))
  let η : H ⟶ (CategoryTheory.ihom A).obj E :=
    (finiteOrdinalNormalPresheaf e).map (op (op b : OrdinaryOppositeBase P))
      (op (op a : OrdinaryOppositeBase P))
  change (MonoidalClosed.uncurry η : A ⊗ H ⟶ E).app d ⟨z, f.op⟩ = k.app d z
  have hη : η.app d f.op = (MonoidalClosed.curry' k).app d PUnit.unit := rfl
  rw [MonoidalClosed.uncurry_eq]
  change ((CategoryTheory.ihom.ev A).app E).app d ⟨z, η.app d f.op⟩ = k.app d z
  rw [hη]
  have h : MonoidalClosed.uncurry (MonoidalClosed.curry' k) = (ρ_ A).hom ≫ k := by
    rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_eq] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨z, PUnit.unit⟩

/-- The tautological identity `n`-simplex of `nerve P` induced by `e : P ≃o Fin (n + 1)`. -/
@[expose]
def finiteOrdinalIdSimplex : (nerve P) _⦋n⦌ :=
  e.symm.monotone.functor

/-- `N(P)` over itself by the identity. -/
abbrev finiteOrdinalOver : Over (nerve P) :=
  Over.mk (𝟙 (nerve P))

/-- The actual straightening presheaf `St_φ(N(P)ᵒᵖ)` for `P`. -/
abbrev finiteOrdinalStraightening : SimplicialPresheaf (OrdinaryOppositeBase P) :=
  ((coherentStraighteningFunctor (ordinaryOppositeAugmentation P)).obj
    ((overOpFunctor (nerve P)).obj (finiteOrdinalOver (P := P)))).presheaf

/-- The opposite simplex `Δ[n] ⟶ (nerve P)ᵒᵖ` corresponding to `finiteOrdinalIdSimplex e`. -/
private abbrev oppIdSimplex : (Δ[n] : SSet.{u}) ⟶ (nerve P).op :=
  SSet.yonedaEquiv.symm (opObjEquiv.symm (finiteOrdinalIdSimplex e))

/-- The standard-simplex isomorphism `Δ[n] ≅ nerve P` induced by `e : P ≃o Fin (n + 1)`. -/
@[expose]
def finiteOrdinalSimplexIso : (Δ[n] : SSet.{u}) ≅ nerve P :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso (stdSimplex.objEquiv.trans
    { toFun := fun g ↦ g.toOrderHom.monotone.functor ⋙ e.symm.monotone.functor
      invFun := fun F ↦ SimplexCategory.mkHom
        { toFun := fun j ↦ e (F.obj j)
          monotone' := fun _ _ h ↦ e.monotone (leOfHom (F.map (homOfLE h))) }
      left_inv := fun g ↦ by
        apply SimplexCategory.Hom.ext
        ext j
        exact congrArg Fin.val (e.apply_symm_apply (g.toOrderHom j))
      right_inv := fun F ↦ ComposableArrows.ext (fun j ↦ e.symm_apply_apply _)
        (fun _ _ ↦ Subsingleton.elim _ _) })) (fun {d₁ d₂} a ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private theorem yonedaEquiv_symm_finiteOrdinalIdSimplex :
    SSet.yonedaEquiv.symm (finiteOrdinalIdSimplex e) = (finiteOrdinalSimplexIso e).hom := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem oppIdSimplex_eq :
    oppIdSimplex e = (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (finiteOrdinalSimplexIso e).hom := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hop : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋n⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) := by
    apply stdSimplex.ext
    intro j
    exact (stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u, u} (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) j).trans
      (Fin.rev_rev j)
  change finiteOrdinalIdSimplex e =
    (finiteOrdinalSimplexIso e).hom.app (op ⦋n⦌)
      (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋n⦌).inv))
  rw [hop, ← yonedaEquiv_symm_finiteOrdinalIdSimplex e]
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv (finiteOrdinalIdSimplex e)).symm

private instance isIso_oppIdSimplex : IsIso (oppIdSimplex e) := by
  rw [oppIdSimplex_eq e]
  infer_instance

/-- Publicly transparent cone map on `cosimplicialThickening ⦋n + 1⦌` into the relative cone of
`N(P)ᵒᵖ`. -/
private def localCone :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶
      coherentRelativeCone (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) :=
  (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫
    straighteningJoinedSimplex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) (oppIdSimplex e)

/-- The old-block base map `cosimplicialThickening ⦋n⦌ ⟶ OrdinaryOppositeBase P` on `oppIdSimplex`. -/
private def localBase :
    cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ OrdinaryOppositeBase P :=
  (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫
    coherentRealization.map (oppIdSimplex e) ≫ ordinaryOppositeAugmentation P

set_option backward.isDefEq.respectTransparency false in
private theorem localBase_obj (i : Fin (n + 1)) :
    (localBase e).obj ⟨⟨i.rev⟩⟩ = op (e.symm i) := by
  let v₀ : coherentRealization.obj (Δ[n] : SSet.{u}) :=
    RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
      (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev)))
  have hv₀ : (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv.obj ⟨⟨i.rev⟩⟩ = v₀ := by
    have h := coherentRealizationObjectsIso_stdSimplex ⦋n⦌
      ((coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv.obj ⟨⟨i.rev⟩⟩)
    have ht : (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj
        ((coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv.obj ⟨⟨i.rev⟩⟩) = ⟨⟨i.rev⟩⟩ :=
      congrArg (fun f : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶
        cosimplicialThickening.{u}.obj ⦋n⦌ ↦ f.obj ⟨⟨i.rev⟩⟩)
          (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv_hom_id
    rw [ht] at h
    refine (Iso.hom_inv_id_app_apply coherentRealizationObjectsIso.{u} _ _).symm.trans
      (congrArg (coherentRealizationObjectsIso.{u}.inv.app _) (h.trans ?_))
    apply stdSimplex.ext
    intro l
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    rfl
  have hmap := RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
    (oppIdSimplex e) (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev)))
  have hpt : (oppIdSimplex e).app (op ⦋0⦌)
      (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev))) =
      opObjEquiv.symm (nerveEquiv.symm (e.symm i)) := by
    rw [oppIdSimplex_eq e]
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine ComposableArrows.ext₀ ?_
    change e.symm ((opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev))))) 0) = e.symm i
    rw [show (opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev))))) 0 =
        i.rev.rev from stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u, u} _ 0, Fin.rev_rev]
  change (ordinaryOppositeAugmentation P).obj ((coherentRealization.map (oppIdSimplex e)).obj
    ((coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv.obj ⟨⟨i.rev⟩⟩)) = op (e.symm i)
  rw [hv₀, hmap, hpt]
  exact ordinaryOppositeAugmentation_vertex (e.symm i)

private theorem localCone_oldFace :
    relativeConeOldInclusion.{u} n ≫ localCone e =
      localBase e ≫ coherentRelativeConeBase (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) := by
  have hOldIncl : relativeConeOldInclusion.{u} n =
      cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) :=
    congrArg SimplicialThickening.functor (by
      ext t : 2
      exact congrArg ULift.up (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ t.down).symm)
  rw [hOldIncl]
  unfold localCone localBase
  have hn := coherentRealizationStdSimplexIso.{u}.inv.naturality
    (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)
  calc
    cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫
        (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫
        straighteningJoinedSimplex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) (oppIdSimplex e)
      = (cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫
          coherentRealizationStdSimplexIso.inv.app ⦋n + 1⦌) ≫
          straighteningJoinedSimplex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) (oppIdSimplex e) := by
        rw [Category.assoc]; rfl
    _ = (coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫
          (stdSimplex ⋙ coherentRealization).map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) ≫
          straighteningJoinedSimplex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) (oppIdSimplex e) :=
        congrArg (· ≫ _) hn
    _ = (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫
          coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) ≫
          straighteningJoinedSimplex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) (oppIdSimplex e) := by
        rw [Category.assoc]; rfl
    _ = _ := by
        rw [straighteningJoinedSimplex_oldFace, Category.comp_id, Category.assoc, Category.assoc]

private theorem localCone_obj_old (i : Fin (n + 1)) :
    (localCone e).obj (pt.{u} i.rev) =
      (coherentRelativeConeBase (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)).obj (op (e.symm i)) := by
  have h := congrArg (fun f : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶
      coherentRelativeCone (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ↦ f.obj ⟨⟨i.rev⟩⟩)
    (localCone_oldFace e)
  exact h.trans (congrArg (coherentRelativeConeBase (𝟙 (nerve P).op)
    (ordinaryOppositeAugmentation P)).obj (localBase_obj e i))

private theorem localCone_obj_tip :
    (localCone e).obj (tip n) =
      coherentRelativeConeApex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) := by
  let v : coherentRealization.obj (Δ[n + 1] : SSet.{u}) := RightMappingComparison.vertex
    coherentRealization coherentRealizationObjectsIso
      (SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)))
  have hv : (coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv.obj (tip n) = v := by
    have h := coherentRealizationObjectsIso_stdSimplex ⦋n + 1⦌
      ((coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv.obj (tip n))
    have ht : (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 1⦌).obj
        ((coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv.obj (tip n)) = tip n :=
      congrArg (fun f : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶
        cosimplicialThickening.{u}.obj ⦋n + 1⦌ ↦ f.obj (tip n))
          (coherentRealizationStdSimplexIso.{u}.app ⦋n + 1⦌).inv_hom_id
    rw [ht] at h
    refine (Iso.hom_inv_id_app_apply coherentRealizationObjectsIso.{u} _ _).symm.trans
      (congrArg (coherentRealizationObjectsIso.{u}.inv.app _) (h.trans ?_))
    apply stdSimplex.ext
    intro l
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    exact (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ 0).symm
  exact (congrArg (straighteningJoinedSimplex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)
    (oppIdSimplex e)).obj hv).trans (straighteningJoinedSimplex_apex _ _ _)

/-- The tautological forward Hom map `MixedHom i ⟶ St_φ(N(P)ᵒᵖ)(op (e.symm i))` induced by
`localCone e`. -/
private def localSimplexValue (i : Fin (n + 1)) :
    MixedHom.{u} i ⟶ (finiteOrdinalStraightening (P := P)).value (op (e.symm i)) :=
  homMap (localCone e) (localCone_obj_old e i) (localCone_obj_tip e)

/-- Helper extracting `i ≤ j` from a path `pt i ⟶ pt j` in `SimplicialThickening (ULift (Fin (n + 2)))`. -/
private theorem pt_path_le {a b : Fin (n + 1)} (p : pt.{u} a ⟶ pt.{u} b) : a ≤ b :=
  Fin.castSucc_le_castSucc_iff.mp (show (ULift.up a.castSucc : ULift.{u} (Fin (n + 2))) ≤
    ULift.up b.castSucc from SimplicialThickening.Path.le p)

/-- Helper deriving `False` from a path `tip n ⟶ pt j`. -/
private theorem tip_path_false {b : Fin (n + 1)} (p : tip.{u} n ⟶ pt.{u} b) : False :=
  (Fin.castSucc_lt_last b).not_ge (show (ULift.up (Fin.last (n + 1)) : ULift.{u} (Fin (n + 2))) ≤
    ULift.up b.castSucc from SimplicialThickening.Path.le p)

/-- Object map of `normalFormCone e`. -/
private def normalFormConeObj (t : cosimplicialThickening.{u}.obj ⦋n + 1⦌) :
    asSCat (finiteOrdinalNormalPresheaf e) :=
  Fin.lastCases (motive := fun _ : Fin (n + 2) ↦ asSCat (finiteOrdinalNormalPresheaf e))
    (apex (finiteOrdinalNormalPresheaf e))
    (fun i ↦ old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)))
    t.as.down

private theorem normalFormConeObj_tip :
    normalFormConeObj e (tip.{u} n) = apex (finiteOrdinalNormalPresheaf e) :=
  Fin.lastCases_last

private theorem normalFormConeObj_pt (i : Fin (n + 1)) :
    normalFormConeObj e (pt.{u} i) = old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)) :=
  Fin.lastCases_castSucc i

/-- Old-block component of `normalFormConeMap e`. -/
private def normalFormConeOldHom (i j : Fin (n + 1)) :
    (pt.{u} i ⟶[SSet.{u}] pt.{u} j) ⟶
      (old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)) ⟶[SSet.{u}]
        old (finiteOrdinalNormalPresheaf e) (op (e.symm j.rev))) where
  app d := ↾fun (p : (pt.{u} i ⟶[SSet.{u}] pt.{u} j).obj d) ↦
    (homOfLE (e.symm.monotone (Fin.rev_le_rev.mpr (pt_path_le (p.obj 0)))) :
      e.symm j.rev ⟶ e.symm i.rev).op
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Mixed component of `normalFormConeMap e`. -/
private def normalFormConeMixedHom (i : Fin (n + 1)) :
    (pt.{u} i ⟶[SSet.{u}] tip.{u} n) ⟶
      (old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)) ⟶[SSet.{u}]
        apex (finiteOrdinalNormalPresheaf e)) :=
  eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n) (Fin.rev_rev i).symm) ≫
    normalizeMixedPath.{u} i.rev ≫
    eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k)
      (congrArg Fin.rev (e.apply_symm_apply i.rev).symm))

/-- Morphism map of `normalFormCone e`, defined by case split on `a, b : Fin (n + 2)`. -/
private def normalFormConeMap (a b : cosimplicialThickening.{u}.obj ⦋n + 1⦌) :
    (a ⟶[SSet.{u}] b) ⟶ (normalFormConeObj e a ⟶[SSet.{u}] normalFormConeObj e b) := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  refine Fin.lastCases (motive := fun x : Fin (n + 2) ↦
      (SimplicialThickening.mk (ULift.up x) ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up b)) ⟶
        (normalFormConeObj e ⟨⟨x⟩⟩ ⟶[SSet.{u}] normalFormConeObj e ⟨⟨b⟩⟩)) ?_ ?_ a
  · refine Fin.lastCases (motive := fun y : Fin (n + 2) ↦
        (tip.{u} n ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up y)) ⟶
          (normalFormConeObj e (tip.{u} n) ⟶[SSet.{u}] normalFormConeObj e ⟨⟨y⟩⟩)) ?_ ?_ b
    · exact toUnit (C := SSet.{u}) _ ≫
        eqToHom (by rw [normalFormConeObj_tip e]; rfl)
    · intro j
      exact (simplicialThickening_isInitial_of_lt (tip.{u} n) (pt.{u} j)
        (Fin.castSucc_lt_last j)).to _
  · intro i
    refine Fin.lastCases (motive := fun y : Fin (n + 2) ↦
        (pt.{u} i ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up y)) ⟶
          (normalFormConeObj e (pt.{u} i) ⟶[SSet.{u}] normalFormConeObj e ⟨⟨y⟩⟩)) ?_ ?_ b
    · exact normalFormConeMixedHom e i ≫
        eqToHom (by rw [normalFormConeObj_pt e i, normalFormConeObj_tip e]; rfl)
    · intro j
      exact normalFormConeOldHom e i j ≫
        eqToHom (by rw [normalFormConeObj_pt e i, normalFormConeObj_pt e j]; rfl)

private theorem normalFormConeMap_pt_tip (i : Fin (n + 1)) :
    normalFormConeMap e (pt.{u} i) (tip.{u} n) =
      normalFormConeMixedHom e i ≫
        eqToHom (by rw [normalFormConeObj_pt e i, normalFormConeObj_tip e]; rfl) := by
  simp only [normalFormConeMap, pt, tip, Fin.lastCases_castSucc, Fin.lastCases_last]
  rfl

private theorem normalFormConeMap_pt_pt (i j : Fin (n + 1)) :
    normalFormConeMap e (pt.{u} i) (pt.{u} j) =
      normalFormConeOldHom e i j ≫
        eqToHom (by rw [normalFormConeObj_pt e i, normalFormConeObj_pt e j]; rfl) := by
  simp only [normalFormConeMap, pt, Fin.lastCases_castSucc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The direct enriched cone map `cosimplicialThickening ⦋n + 1⦌ ⟶ asSCat (finiteOrdinalNormalPresheaf e)`
sending old vertices to `op (e.symm i.rev)`, the tip to `apex`, old Homs to the unique arrows in
`OrdinaryOppositeBase P`, and mixed Homs to `normalizeMixedPath`. -/
private def normalFormCone :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ asSCat (finiteOrdinalNormalPresheaf e) where
  obj := normalFormConeObj e
  map := normalFormConeMap e
  map_id a := by
    rcases a with ⟨⟨a⟩⟩
    cases a using Fin.lastCases with
    | last =>
      have hterm : IsTerminal (normalFormConeObj e (tip.{u} n) ⟶[SSet.{u}]
          normalFormConeObj e (tip.{u} n)) :=
        CartesianMonoidalCategory.isTerminalTensorUnit.ofIso
          (eqToIso (by rw [normalFormConeObj_tip e]; rfl))
      exact hterm.hom_ext _ _
    | cast i =>
      have hsub : ∀ d, Subsingleton ((normalFormConeObj e (pt.{u} i) ⟶[SSet.{u}]
          normalFormConeObj e (pt.{u} i)).obj d) := by
        intro d
        have h : normalFormConeObj e (pt.{u} i) =
            old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)) := normalFormConeObj_pt e i
        rw [h]
        exact ⟨fun u v ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      exact (hsub d).elim _ _
  map_comp a b c := by
    rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩; rcases c with ⟨⟨c⟩⟩
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last =>
        cases c using Fin.lastCases with
        | last =>
          have hterm : IsTerminal (normalFormConeObj e (tip.{u} n) ⟶[SSet.{u}]
              normalFormConeObj e (tip.{u} n)) :=
            CartesianMonoidalCategory.isTerminalTensorUnit.ofIso
              (eqToIso (by rw [normalFormConeObj_tip e]; rfl))
          exact hterm.hom_ext _ _
        | cast k =>
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, g⟩
          exact (tip_path_false (g.obj 0)).elim
      | cast j =>
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, _⟩
        exact (tip_path_false (f.obj 0)).elim
    | cast i =>
      cases b using Fin.lastCases with
      | last =>
        cases c using Fin.lastCases with
        | last =>
          have htip_id : eId SSet.{u} (normalFormConeObj e (tip.{u} n)) =
              eqToHom (by rw [normalFormConeObj_tip e]; rfl) := by
            have hterm : IsTerminal (normalFormConeObj e (tip.{u} n) ⟶[SSet.{u}]
                normalFormConeObj e (tip.{u} n)) :=
              CartesianMonoidalCategory.isTerminalTensorUnit.ofIso
                (eqToIso (by rw [normalFormConeObj_tip e]; rfl))
            exact hterm.hom_ext _ _
          have hmap_tt : normalFormConeMap e (tip.{u} n) (tip.{u} n) =
              toUnit (C := SSet.{u}) _ ≫ eId SSet.{u} (normalFormConeObj e (tip.{u} n)) := by
            rw [htip_id]
            simp only [normalFormConeMap, tip, Fin.lastCases_last]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, g⟩
          have hg : g = (eId SSet.{u} (tip.{u} n)).app d PUnit.unit := by
            have hIso : IsIso (eId SSet.{u} (tip.{u} n)) := SimplicialThickening.isIso_eId _
            have hterm : IsTerminal (tip.{u} n ⟶[SSet.{u}] tip.{u} n) :=
              CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso (eId SSet.{u} (tip.{u} n)))
            have hsub : Subsingleton ((tip.{u} n ⟶[SSet.{u}] tip.{u} n).obj d) := by
              constructor
              intro u v
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
                (hterm.hom_ext (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm v)) d)
                (stdSimplex.objEquiv.symm (𝟙 d.unop))
              exact (Equiv.apply_symm_apply SSet.yonedaEquiv u).symm.trans
                (h1.trans (Equiv.apply_symm_apply SSet.yonedaEquiv v))
            exact hsub.elim _ _
          have hfg : (eComp SSet.{u} (pt.{u} i) (tip.{u} n) (tip.{u} n)).app d ⟨f, g⟩ = f := by
            rw [hg]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app
              (e_comp_id SSet.{u} (pt.{u} i) (tip.{u} n)) d) f
          have hrhs := ConcreteCategory.congr_hom (NatTrans.congr_app
            (e_comp_id SSet.{u} (normalFormConeObj e (pt.{u} i))
              (normalFormConeObj e (tip.{u} n))) d)
            ((normalFormConeMap e (pt.{u} i) (tip.{u} n)).app d f)
          change (normalFormConeMap e (pt.{u} i) (tip.{u} n)).app d
              ((eComp SSet.{u} (pt.{u} i) (tip.{u} n) (tip.{u} n)).app d ⟨f, g⟩) =
            (eComp SSet.{u} (normalFormConeObj e (pt.{u} i))
              (normalFormConeObj e (tip.{u} n)) (normalFormConeObj e (tip.{u} n))).app d
              ⟨(normalFormConeMap e (pt.{u} i) (tip.{u} n)).app d f,
                (normalFormConeMap e (tip.{u} n) (tip.{u} n)).app d g⟩
          rw [hfg, hmap_tt]
          exact hrhs.symm
        | cast k =>
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨_, g⟩
          exact (tip_path_false (g.obj 0)).elim
      | cast j =>
        cases c using Fin.lastCases with
        | last =>
          have hbase : eComp SSet.{u} (pt.{u} i) (pt.{u} j) (tip.{u} n) ≫
                normalFormConeMixedHom e i =
              (normalFormConeOldHom e i j ⊗ₘ normalFormConeMixedHom e j) ≫
                eComp SSet.{u} (old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)))
                  (old (finiteOrdinalNormalPresheaf e) (op (e.symm j.rev)))
                  (apex (finiteOrdinalNormalPresheaf e)) := by
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨f, g⟩
            have hij : i ≤ j := pt_path_le (f.obj 0)
            have hRHS := finiteOrdinalNormalPresheaf_action_app e (e.symm i.rev) (e.symm j.rev)
              (homOfLE (e.symm.monotone (Fin.rev_le_rev.mpr hij)))
              ((normalFormConeMixedHom e j).app d g)
            have hLHS : ∀ {i' j' : Fin (n + 1)} (hi : i = i'.rev) (hj : j = j'.rev)
                (he_i : i'.rev = (e (e.symm i.rev)).rev) (he_j : j'.rev = (e (e.symm j.rev)).rev)
                (ff : (pt.{u} i ⟶[SSet.{u}] pt.{u} j).obj d)
                (gg : (pt.{u} j ⟶[SSet.{u}] tip n).obj d),
                ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n) hi) ≫
                  normalizeMixedPath.{u} i' ≫
                  eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k) he_i)).app d
                  ((eComp SSet.{u} (pt.{u} i) (pt.{u} j) (tip n)).app d ⟨ff, gg⟩)) =
                (normalizedQuotientWeaken.{u}
                  (show (e (e.symm i.rev)).rev ≤ (e (e.symm j.rev)).rev by
                    rw [← he_i, ← he_j, ← hi, ← hj]; exact pt_path_le (ff.obj 0))).app d
                  ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n) hj) ≫
                    normalizeMixedPath.{u} j' ≫
                    eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k) he_j)).app d gg) := by
              intro i' j' hi hj he_i he_j ff gg
              subst hi; subst hj
              revert he_i he_j
              generalize (e (e.symm i'.rev.rev)).rev = qi
              generalize (e (e.symm j'.rev.rev)).rev = qj
              rintro rfl rfl
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              exact congrArg ULift.up (normalizeMixedFlag_eComp (pt_path_le (ff.obj 0)) ff gg)
            exact (hLHS (Fin.rev_rev i).symm (Fin.rev_rev j).symm
              (congrArg Fin.rev (e.apply_symm_apply i.rev).symm)
              (congrArg Fin.rev (e.apply_symm_apply j.rev).symm) f g).trans hRHS.symm
          have htr : ∀ {x y z : asSCat (finiteOrdinalNormalPresheaf e)}
              (hx : x = old (finiteOrdinalNormalPresheaf e) (op (e.symm i.rev)))
              (hy : y = old (finiteOrdinalNormalPresheaf e) (op (e.symm j.rev)))
              (hz : z = apex (finiteOrdinalNormalPresheaf e)),
              eComp SSet.{u} (pt.{u} i) (pt.{u} j) (tip.{u} n) ≫
                  (normalFormConeMixedHom e i ≫ eqToHom (by rw [hx, hz])) =
                ((normalFormConeOldHom e i j ≫ eqToHom (by rw [hx, hy])) ⊗ₘ
                  (normalFormConeMixedHom e j ≫ eqToHom (by rw [hy, hz]))) ≫
                  eComp SSet.{u} x y z := by
            rintro x y z rfl rfl rfl
            rw [eqToHom_refl, eqToHom_refl, eqToHom_refl,
              Category.comp_id, Category.comp_id, Category.comp_id]
            exact hbase
          rw [normalFormConeMap_pt_tip e i, normalFormConeMap_pt_pt e i j,
            normalFormConeMap_pt_tip e j]
          exact htr (normalFormConeObj_pt e i) (normalFormConeObj_pt e j) (normalFormConeObj_tip e)
        | cast k =>
          have hsub : ∀ d, Subsingleton ((normalFormConeObj e (pt.{u} i) ⟶[SSet.{u}]
              normalFormConeObj e (pt.{u} k)).obj d) := by
            intro d
            rw [normalFormConeObj_pt e i, normalFormConeObj_pt e k]
            exact ⟨fun u v ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
          exact (hsub d).elim _ _

private theorem normalFormCone_old_obj (i : Fin (n + 1)) :
    (normalFormCone e).obj (pt.{u} i.rev) = old (finiteOrdinalNormalPresheaf e) (op (e.symm i)) := by
  simpa only [normalFormCone, Fin.rev_rev] using normalFormConeObj_pt e i.rev

private theorem normalFormCone_tip :
    (normalFormCone e).obj (tip n) = apex (finiteOrdinalNormalPresheaf e) :=
  normalFormConeObj_tip e

set_option backward.isDefEq.respectTransparency false in
private theorem normalFormCone_mixed (i : Fin (n + 1)) :
    homMap (normalFormCone e) (normalFormCone_old_obj e i) (normalFormCone_tip e) =
      normalizeMixedPath.{u} i ≫
        eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k)
          (congrArg Fin.rev (e.apply_symm_apply i).symm)) := by
  unfold homMap
  change normalFormConeMap e (pt.{u} i.rev) (tip.{u} n) ≫ _ = _
  rw [normalFormConeMap_pt_tip e i.rev, Category.assoc, eqToHom_trans]
  unfold normalFormConeMixedHom
  rw [Category.assoc, Category.assoc, eqToHom_trans]
  have h1 : ∀ {k : Fin (n + 1)} (hk : k = i),
      eqToHom (congrArg (fun t : Fin (n + 1) ↦ pt.{u} t ⟶[SSet.{u}] tip n)
          (congrArg Fin.rev hk.symm)) ≫
        normalizeMixedPath.{u} k ≫
        eqToHom (congrArg (fun t : Fin (n + 1) ↦ normalizedQuotient.{u} n t)
          (by rw [hk]; exact congrArg Fin.rev (e.apply_symm_apply i).symm)) =
      normalizeMixedPath.{u} i ≫
        eqToHom (congrArg (fun t : Fin (n + 1) ↦ normalizedQuotient.{u} n t)
          (congrArg Fin.rev (e.apply_symm_apply i).symm)) := by
    rintro k rfl
    simp only [eqToHom_refl, Category.id_comp]
  exact h1 (Fin.rev_rev i)

private theorem normalFormCone_oldFace :
    relativeConeOldInclusion.{u} n ≫ normalFormCone e =
      localBase e ≫ inclusion (finiteOrdinalNormalPresheaf e) := by
  refine EnrichedFunctor.ext SSet.{u} (fun a ↦ ?_) (fun a b ↦ ?_)
  · rcases a with ⟨⟨a⟩⟩
    obtain ⟨i, rfl⟩ : ∃ i, i.rev = a := ⟨a.rev, Fin.rev_rev a⟩
    exact (normalFormCone_old_obj e i).trans
      (congrArg (old (finiteOrdinalNormalPresheaf e)) (localBase_obj e i).symm)
  · rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro p
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- Canonical isomorphism `cosimplicialThickening ⦋n + 1⦌ ≅ coherentRealization (N(P)ᵒᵖ ⋆ Δ⁰)`. -/
private def coneJoinIso :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ≅
      coherentRealization.obj (simplicialJoin (nerve P).op (Δ[0] : SSet.{u})) :=
  (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).symm ≪≫
    coherentRealization.mapIso ((simplicialJoinStdIso n 0).symm ≪≫
      simplicialJoinBifunctor.mapIso ((asIso (oppIdSimplex e)).prod (Iso.refl (Δ[0] : SSet.{u}))))

private theorem coneJoinIso_hom_inl :
    (coneJoinIso e).hom ≫
        pushout.inl (coherentRealization.map (simplicialJoinInl (nerve P).op (Δ[0] : SSet.{u})))
          (coherentRealization.map (𝟙 (nerve P).op) ≫ ordinaryOppositeAugmentation P) =
      localCone e := by
  simp only [coneJoinIso, localCone, straighteningJoinedSimplex, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The forward morphism of straightening diagrams
`toNormalDiagram : St_φ(N(P)ᵒᵖ) ⟶ ⟨finiteOrdinalNormalPresheaf e⟩`, constructed directly from
the strict enriched pushout universal property of `coherentRelativeCone`. -/
private def toNormalConeMap :
    coherentRelativeCone (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ⟶
      asSCat (finiteOrdinalNormalPresheaf e) := by
  let σ := oppIdSimplex e
  let eOld : cosimplicialThickening.{u}.obj ⦋n⦌ ≅ coherentRealization.obj (nerve P).op :=
    (coherentRealizationStdSimplexIso.app ⦋n⦌).symm ≪≫ coherentRealization.mapIso (asIso σ)
  have hFace : eOld.hom ≫ coherentRealization.map (simplicialJoinInl (nerve P).op (Δ[0] : SSet.{u})) =
      relativeConeOldInclusion.{u} n ≫ (coneJoinIso e).hom := by
    have hOldIncl : relativeConeOldInclusion.{u} n =
        cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) :=
      congrArg SimplicialThickening.functor (by
        ext t : 2
        exact congrArg ULift.up (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ t.down).symm)
    rw [hOldIncl]
    have hn := coherentRealizationStdSimplexIso.{u}.inv.naturality
      (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)
    dsimp only [eOld, coneJoinIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom]
    rw [Category.assoc, ← coherentRealization.map_comp, ← Category.assoc]
    refine Eq.trans ?_ ((congrArg (· ≫ _) hn).symm)
    rw [Category.assoc]
    change _ = coherentRealizationStdSimplexIso.inv.app ⦋n⦌ ≫
      coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) ≫
      coherentRealization.map _
    rw [← coherentRealization.map_comp]
    congr 2
    rw [← Category.assoc, ← simplicialJoinStdIso_inl, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality σ (𝟙 (Δ[0] : SSet.{u}))).symm
  refine pushout.desc ((coneJoinIso e).inv ≫ normalFormCone e)
    (inclusion (finiteOrdinalNormalPresheaf e)) ?_
  rw [← cancel_epi eOld.hom, ← Category.assoc, hFace, Category.assoc, Iso.hom_inv_id_assoc,
    coherentRealization.map_id, Category.id_comp]
  exact normalFormCone_oldFace e

private theorem toNormalConeMap_base :
    coherentRelativeConeBase (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ≫
        toNormalConeMap e =
      inclusion (finiteOrdinalNormalPresheaf e) :=
  pushout.inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem localCone_comp_toNormalConeMap :
    localCone e ≫ toNormalConeMap e = normalFormCone e := by
  rw [← coneJoinIso_hom_inl e, Category.assoc, toNormalConeMap, pushout.inl_desc,
    Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem toNormalConeMap_apex :
    (toNormalConeMap e).obj
        (coherentRelativeConeApex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)) =
      apex (finiteOrdinalNormalPresheaf e) := by
  rw [← localCone_obj_tip e]
  exact (congrArg (fun k : cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶
    asSCat (finiteOrdinalNormalPresheaf e) ↦ k.obj (tip n))
    (localCone_comp_toNormalConeMap e)).trans (normalFormCone_tip e)

private def toNormalDiagram :
    (coherentStraighteningFunctor (ordinaryOppositeAugmentation P)).obj
      ((overOpFunctor (nerve P)).obj (finiteOrdinalOver (P := P))) ⟶
      ⟨finiteOrdinalNormalPresheaf e⟩ :=
  coherentStraighteningHomEquiv (ordinaryOppositeAugmentation P)
    (Over.mk (𝟙 (nerve P).op)) ⟨finiteOrdinalNormalPresheaf e⟩
    ((coherentUnstraighteningHomEquiv (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)
      (inclusion (finiteOrdinalNormalPresheaf e)) (apex (finiteOrdinalNormalPresheaf e))).symm
      ⟨toNormalConeMap e, toNormalConeMap_base e, toNormalConeMap_apex e⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem toNormalDiagram_on_localSimplexValue (i : Fin (n + 1)) :
    localSimplexValue e i ≫
        SimplicialPresheafDiagram.component (toNormalDiagram e) (op (e.symm i)) =
      normalizeMixedPath.{u} i ≫
        eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k)
          (congrArg Fin.rev (e.apply_symm_apply i).symm)) := by
  let m := (coherentUnstraighteningHomEquiv (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)
    (inclusion (finiteOrdinalNormalPresheaf e)) (apex (finiteOrdinalNormalPresheaf e))).symm
    ⟨toNormalConeMap e, toNormalConeMap_base e, toNormalConeMap_apex e⟩
  unfold toNormalDiagram localSimplexValue
  rw [coherentStraighteningHomEquiv_mk_component]
  have hEq := (coherentUnstraighteningHomEquiv (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)
    (inclusion (finiteOrdinalNormalPresheaf e)) (apex (finiteOrdinalNormalPresheaf e))).apply_symm_apply
    ⟨toNormalConeMap e, toNormalConeMap_base e, toNormalConeMap_apex e⟩
  have hgCone : localCone e ≫ (coherentUnstraighteningHomEquiv (𝟙 (nerve P).op)
      (ordinaryOppositeAugmentation P) (inclusion (finiteOrdinalNormalPresheaf e))
      (apex (finiteOrdinalNormalPresheaf e)) m).val = normalFormCone e := by
    rw [congrArg Subtype.val hEq]
    exact localCone_comp_toNormalConeMap e
  exact (homMap_comp hgCone _ _ _ _ (normalFormCone_old_obj e i) (normalFormCone_tip e)).trans
    (normalFormCone_mixed e i)

set_option backward.isDefEq.respectTransparency false in
/-- All-degree version of `exists_value_comp`: precomposing a `d`-simplex of mixed paths with an
old-block `d`-simplex acts on `localSimplexValue` through the unique arrow in `Pᵒᵖ`. -/
private theorem localSimplexValue_eComp {d : ℕ} {i j : Fin (n + 1)}
    (a : (pt.{u} j.rev ⟶[SSet.{u}] pt.{u} i.rev) _⦋d⦌) (b : (MixedHom.{u} i) _⦋d⦌) :
    (localSimplexValue e j).app (op ⦋d⦌)
        ((eComp SSet.{u} (pt.{u} j.rev) (pt.{u} i.rev) (tip n)).app (op ⦋d⦌) ⟨a, b⟩) =
      ((finiteOrdinalStraightening (P := P)).action (op (e.symm j)) (op (e.symm i))).app (op ⦋d⦌)
        ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (pt_path_le (a.obj 0)))) :
            e.symm i ⟶ e.symm j).op,
          (localSimplexValue e i).app (op ⦋d⦌) b⟩ := by
  let φ := ordinaryOppositeAugmentation P
  let B := coherentRelativeConeBase (𝟙 (nerve P).op) φ
  let k := localBase e
  let s : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨j.rev⟩⟩
  let t : cosimplicialThickening.{u}.obj ⦋n⦌ := ⟨⟨i.rev⟩⟩
  have hs : k.obj s = op (e.symm j) := localBase_obj e j
  have ht : k.obj t = op (e.symm i) := localBase_obj e i
  have haFull : IsIso ((relativeConeOldInclusion.{u} n).map s t) := by
    apply isIso_simplicialThickening_map
    · intro p₁ p₂ h; exact Fin.castSucc_lt_castSucc_iff.mpr h
    · constructor
      rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ ⟨r⟩ hr
      cases r using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last p₂.down).not_ge hr.2).elim
      | cast r' => exact ⟨ULift.up r', rfl⟩
  let a₀ := (inv ((relativeConeOldInclusion.{u} n).map s t)).app (op ⦋d⦌) a
  have ha₀ : ((relativeConeOldInclusion.{u} n).map s t).app (op ⦋d⦌) a₀ = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id ((relativeConeOldInclusion.{u} n).map s t)) (op ⦋d⦌)) a
  have hhomMap_eComp : ∀ {A D : SmallSimplicialCategory.{u}} (f : A ⟶ D) {x₁ x₂ x₃ : A}
      {y₁ y₂ y₃ : D} (hx₁ : f.obj x₁ = y₁) (hx₂ : f.obj x₂ = y₂) (hx₃ : f.obj x₃ = y₃),
      eComp SSet.{u} x₁ x₂ x₃ ≫ homMap f hx₁ hx₃ =
        (homMap f hx₁ hx₂ ⊗ₘ homMap f hx₂ hx₃) ≫ eComp SSet.{u} y₁ y₂ y₃ := by
    intro A D f x₁ x₂ x₃ y₁ y₂ y₃ hx₁ hx₂ hx₃
    subst y₁; subst y₂; subst y₃
    simpa only [homMap, eqToHom_refl, Category.comp_id] using f.map_comp x₁ x₂ x₃
  have h₁ := (homMap_comp (F := relativeConeOldInclusion.{u} n) (G := localCone e)
    (H := k ≫ B) (localCone_oldFace e) (a := s) (b := t) rfl rfl (localCone_obj_old e j)
      (localCone_obj_old e i) (congrArg B.obj hs) (congrArg B.obj ht)).trans
    (homMap_comp (F := k) (G := B) (H := k ≫ B) rfl hs ht rfl rfl _ _).symm
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋d⦌)) a₀
  have hv : (homMap (localCone e) (localCone_obj_old e j) (localCone_obj_old e i)).app (op ⦋d⦌) a =
      (B.map _ _).app (op ⦋d⦌) ((homMap k hs ht).app (op ⦋d⦌) a₀) :=
    (congrArg ((homMap (localCone e) (localCone_obj_old e j) (localCone_obj_old e i)).app
      (op ⦋d⦌)) ha₀.symm).trans h₂
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (hhomMap_eComp (localCone e) (localCone_obj_old e j) (localCone_obj_old e i)
      (localCone_obj_tip e)) (op ⦋d⦌)) ⟨a, b⟩
  have hact := ConcreteCategory.congr_hom (NatTrans.congr_app (enrichedHomPresheaf_action B
    (coherentRelativeConeApex (𝟙 (nerve P).op) φ) (op (e.symm j)) (op (e.symm i))) (op ⦋d⦌))
    ⟨(homMap k hs ht).app (op ⦋d⦌) a₀, (localSimplexValue e i).app (op ⦋d⦌) b⟩
  have huniq : (homMap k hs ht).app (op ⦋d⦌) a₀ =
      (homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (pt_path_le (a.obj 0)))) :
        e.symm i ⟶ e.symm j).op :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [← huniq]
  change (eComp SSet.{u} (pt.{u} j.rev) (pt.{u} i.rev) (tip n) ≫ localSimplexValue e j).app
      (op ⦋d⦌) ⟨a, b⟩ = _
  refine h₃.trans (Eq.trans ?_ hact.symm)
  exact congrArg (fun v ↦ (eComp SSet.{u} _ _ _).app (op ⦋d⦌) ⟨v,
    (localSimplexValue e i).app (op ⦋d⦌) b⟩) hv

/-- Clean helper evaluating `localSimplexValue e j` on any `w : MixedHom j _⦋d⦌` via its
normalized flag `y = normalizeMixedFlag w`. -/
private theorem localSimplexValue_eq_action_embed {d : ℕ} {j : Fin (n + 1)}
    (w : (MixedHom.{u} j) _⦋d⦌) :
    let y := normalizeMixedFlag w
    let m := y.cut
    (localSimplexValue e j).app (op ⦋d⦌) w =
      ((finiteOrdinalStraightening (P := P)).action (op (e.symm j)) (op (e.symm m.rev))).app (op ⦋d⦌)
        ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact y.le_cut))) :
            e.symm m.rev ⟶ e.symm j).op,
          (localSimplexValue e m.rev).app (op ⦋d⦌)
            ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
              (Fin.rev_rev m).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} y))⟩ := by
  intro y m
  have hstep : ∀ {c : Fin (n + 1)} (hc : c = m.rev.rev)
      (a : (pt.{u} j.rev ⟶[SSet.{u}] pt.{u} c) _⦋d⦌)
      (b : (pt.{u} c ⟶[SSet.{u}] tip n) _⦋d⦌),
      (localSimplexValue e j).app (op ⦋d⦌)
        ((eComp SSet.{u} (pt.{u} j.rev) (pt.{u} c) (tip n)).app (op ⦋d⦌) ⟨a, b⟩) =
      ((finiteOrdinalStraightening (P := P)).action (op (e.symm j)) (op (e.symm m.rev))).app (op ⦋d⦌)
        ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact y.le_cut))) :
            e.symm m.rev ⟶ e.symm j).op,
          (localSimplexValue e m.rev).app (op ⦋d⦌)
            ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n) hc)).app
              (op ⦋d⦌) b)⟩ := by
    rintro c rfl a b
    simpa only [eqToHom_refl, NatTrans.id_app, types_id_apply] using
      localSimplexValue_eComp e (i := m.rev) (j := j) a b
  rw [← mixedPath_eq_eComp_embed w]
  exact hstep (Fin.rev_rev m).symm (mixedPathPrefixSimplex w) (embedNormalizedFlag y)

/-- Transport `embedNormalizedFlag` along `weaken`. -/
private theorem embedNormalizedFlag_of_weaken_eq {d : ℕ} {q₁ q₂ : Fin (n + 1)} (h : q₁ ≤ q₂)
    {y : NormalizedFlag n d q₂} {x' : NormalizedFlag n d q₁} (hy : y.weaken h = x') :
    ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
      (Fin.rev_rev y.cut).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} y)) =
    (eqToHom (congrArg (fun k : Fin (n + 1) ↦ MixedHom.{u} k)
      (congrArg (fun t : NormalizedFlag n d q₁ ↦ t.cut.rev) hy).symm)).app (op ⦋d⦌)
      ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
        (Fin.rev_rev x'.cut).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} x')) := by
  cases y; cases x'; cases hy; rfl

private theorem ordinaryOpposite_action_naturality
    (F : SimplicialPresheaf (OrdinaryOppositeBase P)) {a b : P} (h : b ≤ a)
    {d₁ d₂ : SimplexCategoryᵒᵖ} (θ : d₁ ⟶ d₂) (v : (F.value (op b)).obj d₁) :
    (F.value (op a)).map θ ((F.action (op a) (op b)).app d₁ ⟨(homOfLE h : b ⟶ a).op, v⟩) =
      (F.action (op a) (op b)).app d₂ ⟨(homOfLE h : b ⟶ a).op, (F.value (op b)).map θ v⟩ := by
  have hnat := (F.action (op a) (op b)).naturality_apply θ ⟨(homOfLE h : b ⟶ a).op, v⟩
  exact hnat.symm.trans (congrArg ((F.action (op a) (op b)).app d₂)
    (Prod.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) rfl))

private theorem ordinaryOpposite_action_comp
    (F : SimplicialPresheaf (OrdinaryOppositeBase P)) {a b c : P} (hab : b ≤ a) (hbc : c ≤ b)
    {d : SimplexCategoryᵒᵖ} (v : (F.value (op c)).obj d) :
    (F.action (op a) (op b)).app d ⟨(homOfLE hab : b ⟶ a).op,
        (F.action (op b) (op c)).app d ⟨(homOfLE hbc : c ⟶ b).op, v⟩⟩ =
      (F.action (op a) (op c)).app d ⟨(homOfLE (hbc.trans hab) : c ⟶ a).op, v⟩ := by
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.action_comp (op a) (op b) (op c)) d)
    ⟨(homOfLE hab : b ⟶ a).op, (homOfLE hbc : c ⟶ b).op, v⟩
  exact hcomp.symm.trans (congrArg (fun u ↦ (F.action (op a) (op c)).app d ⟨u, v⟩)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem ordinaryOpposite_transformation_action_naturality
    {F G : SimplicialPresheaf (OrdinaryOppositeBase P)} (η : SimplicialPresheaf.Transformation F G)
    {a b : P} (h : b ≤ a) {d : SimplexCategoryᵒᵖ} (v : (F.value (op b)).obj d) :
    (η.mapValue (op a)).app d ((F.action (op a) (op b)).app d ⟨(homOfLE h : b ⟶ a).op, v⟩) =
      (G.action (op a) (op b)).app d ⟨(homOfLE h : b ⟶ a).op, (η.mapValue (op b)).app d v⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (η.action_naturality (op a) (op b)) d)
    ⟨(homOfLE h : b ⟶ a).op, v⟩

/-- Abstract construction of `fromNormalComponent` for any presheaf `F` equipped with a family
`val : ∀ i, MixedHom i ⟶ F.value (op (e.symm i))` satisfying the action-embedding formula. Keeping
`F` abstract prevents Lean's `whnf` from unfolding `coherentStraighteningFunctor`. -/
private def fromNormalComponentAux (F : SimplicialPresheaf (OrdinaryOppositeBase P))
    (val : ∀ i : Fin (n + 1), MixedHom.{u} i ⟶ F.value (op (e.symm i)))
    (hval : ∀ {d : ℕ} {j : Fin (n + 1)} (w : (MixedHom.{u} j) _⦋d⦌),
      let y := normalizeMixedFlag w
      let m := y.cut
      (val j).app (op ⦋d⦌) w =
        (F.action (op (e.symm j)) (op (e.symm m.rev))).app (op ⦋d⦌)
          ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact y.le_cut))) :
              e.symm m.rev ⟶ e.symm j).op,
            (val m.rev).app (op ⦋d⦌)
              ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
                (Fin.rev_rev m).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} y))⟩)
    (p : P) :
    (finiteOrdinalNormalPresheaf e).value (op p) ⟶ F.value (op p) where
  app d := ↾fun z ↦
    let x := z.down
    let m := x.cut
    have hm : e.symm m.rev ≤ p := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact x.le_cut)
    let w : (MixedHom.{u} m.rev) _⦋d.unop.len⦌ :=
      (eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
        (Fin.rev_rev m).symm)).app d (embedNormalizedFlag.{u} x)
    (F.action (op p) (op (e.symm m.rev))).app d
      ⟨(homOfLE hm : e.symm m.rev ⟶ p).op, (val m.rev).app d w⟩
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext
    intro z
    rcases d₁ with ⟨⟨d₁⟩⟩; rcases d₂ with ⟨⟨d₂⟩⟩
    let x : NormalizedFlag n d₁ (e p).rev := z.down
    let m := x.cut
    let x' : NormalizedFlag n d₂ (e p).rev := x.restrict θ.unop
    let m' := x'.cut
    have hm : e.symm m.rev ≤ p := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact x.le_cut)
    have hm' : e.symm m'.rev ≤ p := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact x'.le_cut)
    have hmm' : e.symm m'.rev ≤ e.symm m.rev :=
      e.symm.monotone (Fin.rev_le_rev.mpr (x.cut_le_maxAt (θ.unop.toOrderHom 0)))
    let w : (MixedHom.{u} m.rev) _⦋d₁⦌ :=
      (eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
        (Fin.rev_rev m).symm)).app (op ⦋d₁⦌) (embedNormalizedFlag.{u} x)
    let w_res : (MixedHom.{u} m.rev) _⦋d₂⦌ := (MixedHom.{u} m.rev).map θ w
    let w' : (MixedHom.{u} m'.rev) _⦋d₂⦌ :=
      (eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
        (Fin.rev_rev m').symm)).app (op ⦋d₂⦌) (embedNormalizedFlag.{u} x')
    have hnat2 : (F.value (op (e.symm m.rev))).map θ ((val m.rev).app (op ⦋d₁⦌) w) =
        (val m.rev).app (op ⦋d₂⦌) w_res :=
      ((val m.rev).naturality_apply θ w).symm
    have hle_m : (e p).rev ≤ m.rev.rev := by rw [Fin.rev_rev]; exact x.le_cut
    have hnorm_res : (normalizeMixedFlag w_res).weaken hle_m = x' := by
      rw [normalizeMixedFlag_map θ w, ← NormalizedFlag.weaken_restrict, normalizeMixedFlag_embed x]
    have hact_comp : (val m.rev).app (op ⦋d₂⦌) w_res =
        (F.action (op (e.symm m.rev)) (op (e.symm m'.rev))).app (op ⦋d₂⦌)
          ⟨(homOfLE hmm' : e.symm m'.rev ⟶ e.symm m.rev).op, (val m'.rev).app (op ⦋d₂⦌) w'⟩ := by
      have h1 := hval w_res
      have hemb := embedNormalizedFlag_of_weaken_eq hle_m hnorm_res
      have hcut_eq : (normalizeMixedFlag w_res).cut.rev = m'.rev :=
        congrArg (fun t : NormalizedFlag n d₂ (e p).rev ↦ t.cut.rev) hnorm_res
      have hsub : ∀ {a b : Fin (n + 1)} (hab : a = b) (ha : e.symm a ≤ e.symm m.rev)
          (hb : e.symm b ≤ e.symm m.rev) (u : (MixedHom.{u} b) _⦋d₂⦌),
          (F.action (op (e.symm m.rev)) (op (e.symm a))).app (op ⦋d₂⦌)
            ⟨(homOfLE ha : e.symm a ⟶ e.symm m.rev).op,
              (val a).app (op ⦋d₂⦌)
                ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ MixedHom.{u} k) hab.symm)).app
                  (op ⦋d₂⦌) u)⟩ =
          (F.action (op (e.symm m.rev)) (op (e.symm b))).app (op ⦋d₂⦌)
            ⟨(homOfLE hb : e.symm b ⟶ e.symm m.rev).op, (val b).app (op ⦋d₂⦌) u⟩ := by
        rintro a b rfl ha hb u
        rfl
      rw [h1, hemb]
      exact hsub hcut_eq _ hmm' w'
    have hstep : (F.value (op p)).map θ
          ((F.action (op p) (op (e.symm m.rev))).app (op ⦋d₁⦌)
            ⟨(homOfLE hm : e.symm m.rev ⟶ p).op, (val m.rev).app (op ⦋d₁⦌) w⟩) =
        (F.action (op p) (op (e.symm m'.rev))).app (op ⦋d₂⦌)
          ⟨(homOfLE hm' : e.symm m'.rev ⟶ p).op, (val m'.rev).app (op ⦋d₂⦌) w'⟩ := by
      rw [ordinaryOpposite_action_naturality F hm θ, hnat2, hact_comp,
        ordinaryOpposite_action_comp F hm hmm']
    exact hstep.symm

/-- The backward map on each value `p : P`: embed a normalized flag `(m, B_•)` at `m.rev` and
act by the unique arrow `op p ⟶ op (e.symm m.rev)` in `OrdinaryOppositeBase P`. -/
private def fromNormalComponent (p : P) :
    (finiteOrdinalNormalPresheaf e).value (op p) ⟶
      (finiteOrdinalStraightening (P := P)).value (op p) :=
  fromNormalComponentAux e (finiteOrdinalStraightening (P := P)) (localSimplexValue e)
    (fun w ↦ localSimplexValue_eq_action_embed e w) p

private theorem fromNormalComponentAux_action_naturality
    (F : SimplicialPresheaf (OrdinaryOppositeBase P))
    (val : ∀ i : Fin (n + 1), MixedHom.{u} i ⟶ F.value (op (e.symm i)))
    (hval : ∀ {d : ℕ} {j : Fin (n + 1)} (w : (MixedHom.{u} j) _⦋d⦌),
      let y := normalizeMixedFlag w
      let m := y.cut
      (val j).app (op ⦋d⦌) w =
        (F.action (op (e.symm j)) (op (e.symm m.rev))).app (op ⦋d⦌)
          ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact y.le_cut))) :
              e.symm m.rev ⟶ e.symm j).op,
            (val m.rev).app (op ⦋d⦌)
              ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
                (Fin.rev_rev m).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} y))⟩)
    (a b : OrdinaryOppositeBase P) :
    (finiteOrdinalNormalPresheaf e).action a b ≫ fromNormalComponentAux e F val hval a.unop =
      ((a ⟶[SSet.{u}] b) ◁ fromNormalComponentAux e F val hval b.unop) ≫ F.action a b := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, z⟩
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : P, a = op a₀ := ⟨a.unop, rfl⟩
  obtain ⟨b₀, rfl⟩ : ∃ b₀ : P, b = op b₀ := ⟨b.unop, rfl⟩
  have hf : b₀ ≤ a₀ := leOfHom f.unop
  let x := z.down
  let m := x.cut
  have hm_b : e.symm m.rev ≤ b₀ := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact x.le_cut)
  have hact_norm := finiteOrdinalNormalPresheaf_action_app e a₀ b₀ (homOfLE hf) z
  have hcomp := ordinaryOpposite_action_comp F hf hm_b
    ((val m.rev).app d ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
      (Fin.rev_rev m).symm)).app d (embedNormalizedFlag.{u} x)))
  have hf_eq : f = (homOfLE hf : b₀ ⟶ a₀).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  change (fromNormalComponentAux e F val hval a₀).app d
      (((finiteOrdinalNormalPresheaf e).action (op a₀) (op b₀)).app d ⟨f, z⟩) =
    (F.action (op a₀) (op b₀)).app d
      ⟨f, (fromNormalComponentAux e F val hval b₀).app d z⟩
  rw [hf_eq, hact_norm]
  exact hcomp.symm

private def fromNormalDiagramAux (F : SimplicialPresheaf (OrdinaryOppositeBase P))
    (val : ∀ i : Fin (n + 1), MixedHom.{u} i ⟶ F.value (op (e.symm i)))
    (hval : ∀ {d : ℕ} {j : Fin (n + 1)} (w : (MixedHom.{u} j) _⦋d⦌),
      let y := normalizeMixedFlag w
      let m := y.cut
      (val j).app (op ⦋d⦌) w =
        (F.action (op (e.symm j)) (op (e.symm m.rev))).app (op ⦋d⦌)
          ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact y.le_cut))) :
              e.symm m.rev ⟶ e.symm j).op,
            (val m.rev).app (op ⦋d⦌)
              ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
                (Fin.rev_rev m).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} y))⟩) :
    SimplicialPresheaf.Transformation (finiteOrdinalNormalPresheaf e) F :=
  SimplicialPresheaf.Transformation.ofAction (fun c ↦ fromNormalComponentAux e F val hval c.unop)
    (fromNormalComponentAux_action_naturality e F val hval)

/-- The backward morphism of straightening diagrams
`fromNormalDiagram : ⟨finiteOrdinalNormalPresheaf e⟩ ⟶ St_φ(N(P)ᵒᵖ)`. -/
private def fromNormalDiagram :
    ⟨finiteOrdinalNormalPresheaf e⟩ ⟶
      (coherentStraighteningFunctor (ordinaryOppositeAugmentation P)).obj
        ((overOpFunctor (nerve P)).obj (finiteOrdinalOver (P := P))) :=
  fromNormalDiagramAux e (finiteOrdinalStraightening (P := P)) (localSimplexValue e)
    (fun w ↦ localSimplexValue_eq_action_embed e w)

private theorem fromNormalDiagramAux_mapValue (F : SimplicialPresheaf (OrdinaryOppositeBase P))
    (val : ∀ i : Fin (n + 1), MixedHom.{u} i ⟶ F.value (op (e.symm i)))
    (hval : ∀ {d : ℕ} {j : Fin (n + 1)} (w : (MixedHom.{u} j) _⦋d⦌),
      let y := normalizeMixedFlag w
      let m := y.cut
      (val j).app (op ⦋d⦌) w =
        (F.action (op (e.symm j)) (op (e.symm m.rev))).app (op ⦋d⦌)
          ⟨(homOfLE (e.symm.monotone (Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact y.le_cut))) :
              e.symm m.rev ⟶ e.symm j).op,
            (val m.rev).app (op ⦋d⦌)
              ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
                (Fin.rev_rev m).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} y))⟩)
    (p : P) :
    (fromNormalDiagramAux e F val hval).mapValue (op p) =
      fromNormalComponentAux e F val hval p :=
  SimplicialPresheaf.Transformation.mapValue_ofAction
    (fun c : OrdinaryOppositeBase P ↦ fromNormalComponentAux e F val hval c.unop)
    (fromNormalComponentAux_action_naturality e F val hval) (op p)

private theorem fromNormalDiagram_component (p : P) :
    SimplicialPresheafDiagram.component (fromNormalDiagram e) (op p) =
      fromNormalComponent e p :=
  fromNormalDiagramAux_mapValue e (finiteOrdinalStraightening (P := P)) (localSimplexValue e)
    (fun w ↦ localSimplexValue_eq_action_embed e w) p

private theorem fromNormalComponent_eqToHom (p : P) {d : ℕ} {q : Fin (n + 1)}
    (hq : q = (e p).rev) (z : (normalizedQuotient.{u} n q) _⦋d⦌) :
    (fromNormalComponent e p).app (op ⦋d⦌)
        ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k) hq)).app (op ⦋d⦌) z) =
      ((finiteOrdinalStraightening (P := P)).action (op p) (op (e.symm z.down.cut.rev))).app
        (op ⦋d⦌)
        ⟨(homOfLE (by
            rw [← e.le_iff_le, e.apply_symm_apply]
            exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev, ← hq]; exact z.down.le_cut)) :
            e.symm z.down.cut.rev ⟶ p).op,
          (localSimplexValue e z.down.cut.rev).app (op ⦋d⦌)
            ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
              (Fin.rev_rev z.down.cut).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} z.down))⟩ := by
  subst hq
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localSimplexValue_comp_toNormal_fromNormal (i : Fin (n + 1)) :
    localSimplexValue e i ≫
        SimplicialPresheafDiagram.component (toNormalDiagram e ≫ fromNormalDiagram e)
          (op (e.symm i)) =
      localSimplexValue e i := by
  rw [SimplicialPresheafDiagram.component_comp, ← Category.assoc,
    toNormalDiagram_on_localSimplexValue e i, fromNormalDiagram_component e (e.symm i)]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro w
  rcases d with ⟨⟨d⟩⟩
  change (fromNormalComponent e (e.symm i)).app (op ⦋d⦌)
      ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k)
        (congrArg Fin.rev (e.apply_symm_apply i).symm))).app (op ⦋d⦌)
        ((normalizeMixedPath.{u} i).app (op ⦋d⦌) w)) =
    (localSimplexValue e i).app (op ⦋d⦌) w
  rw [fromNormalComponent_eqToHom e (e.symm i) (congrArg Fin.rev (e.apply_symm_apply i).symm)]
  exact (localSimplexValue_eq_action_embed e w).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fromNormal_comp_toNormal :
    fromNormalDiagram e ≫ toNormalDiagram e =
      𝟙 ({ presheaf := finiteOrdinalNormalPresheaf e } :
        SimplicialPresheafDiagram (OrdinaryOppositeBase P)) := by
  apply SimplicialPresheafDiagram.hom_ext
  intro c
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  let p : P := c.unop
  let x := z.down
  let m := x.cut
  have hm : e.symm m.rev ≤ p := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact x.le_cut)
  let w : (MixedHom.{u} m.rev) _⦋d.unop.len⦌ :=
    (eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
      (Fin.rev_rev m).symm)).app d (embedNormalizedFlag.{u} x)
  have hcomp_from : SimplicialPresheafDiagram.component (fromNormalDiagram e) (op p) =
      fromNormalComponent e p :=
    fromNormalDiagram_component e p
  have hact_nat := ordinaryOpposite_transformation_action_naturality (toNormalDiagram e) hm
    ((localSimplexValue e m.rev).app d w)
  have hid := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toNormalDiagram_on_localSimplexValue e m.rev) d) w
  change (SimplicialPresheafDiagram.component (toNormalDiagram e) (op p)).app d
      ((SimplicialPresheafDiagram.component (fromNormalDiagram e) (op p)).app d z) = z
  rw [hcomp_from]
  change (SimplicialPresheafDiagram.component (toNormalDiagram e) (op p)).app d
      (((finiteOrdinalStraightening (P := P)).action (op p) (op (e.symm m.rev))).app d
        ⟨(homOfLE hm : e.symm m.rev ⟶ p).op, (localSimplexValue e m.rev).app d w⟩) = z
  rw [hact_nat]
  change ((finiteOrdinalNormalPresheaf e).action (op p) (op (e.symm m.rev))).app d
      ⟨(homOfLE hm : e.symm m.rev ⟶ p).op,
        (localSimplexValue e m.rev ≫
          SimplicialPresheafDiagram.component (toNormalDiagram e) (op (e.symm m.rev))).app d w⟩ = z
  rw [hid, finiteOrdinalNormalPresheaf_action_app e p (e.symm m.rev) (homOfLE hm)]
  have hfin : ∀ {q' : Fin (n + 1)} (hq : m.rev.rev = q') (hle : (e p).rev ≤ q'),
      (normalizedQuotientWeaken.{u} hle).app d
        ((eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k) hq)).app d
          ((normalizeMixedPath.{u} m.rev).app d w)) = z := by
    rintro q' rfl hle
    exact congrArg ULift.up (normalizeMixedFlag_embed x)
  exact hfin (congrArg Fin.rev (e.apply_symm_apply m.rev).symm) _

set_option backward.isDefEq.respectTransparency false in
private theorem toNormal_comp_fromNormal :
    toNormalDiagram e ≫ fromNormalDiagram e =
      𝟙 ((coherentStraighteningFunctor (ordinaryOppositeAugmentation P)).obj
        ((overOpFunctor (nerve P)).obj (finiteOrdinalOver (P := P)))) := by
  let P' := Over.mk (𝟙 (nerve P).op)
  let φ := ordinaryOppositeAugmentation P
  let Q := finiteOrdinalStraightening (P := P)
  let eqS := coherentStraighteningHomEquiv φ P' ⟨Q⟩
  let eqU := coherentUnstraighteningHomEquiv (𝟙 (nerve P).op) φ (inclusion Q) (apex Q)
  -- Check equality after applying `eqS.symm` and `eqU` (gives two marked functors out of the pushout).
  apply eqS.symm.injective
  apply eqU.injective
  apply Subtype.ext
  let f₁ := (eqU (eqS.symm (toNormalDiagram e ≫ fromNormalDiagram e))).val
  let f₂ := (eqU (eqS.symm (𝟙 _))).val
  have hbase₁ := (eqU (eqS.symm (toNormalDiagram e ≫ fromNormalDiagram e))).property.1
  have hbase₂ := (eqU (eqS.symm (𝟙 _))).property.1
  have hapex₁ := (eqU (eqS.symm (toNormalDiagram e ≫ fromNormalDiagram e))).property.2
  have hapex₂ := (eqU (eqS.symm (𝟙 _))).property.2
  -- By `pushout.hom_ext`, it suffices to compare after precomposing with `localCone e`!
  apply pushout.hom_ext
  · rw [← cancel_epi (coneJoinIso e).hom]
    change (coneJoinIso e).hom ≫ pushout.inl _ _ ≫ f₁ = (coneJoinIso e).hom ≫ pushout.inl _ _ ≫ f₂
    rw [← Category.assoc, ← Category.assoc, coneJoinIso_hom_inl e]
    -- Compare the two enriched functors `cosimplicialThickening ⦋n + 1⦌ ⟶ asSCat Q`.
    have hold (g : coherentRelativeCone (𝟙 (nerve P).op) φ ⟶ asSCat Q)
        (hg : coherentRelativeConeBase (𝟙 (nerve P).op) φ ≫ g = inclusion Q) :
        relativeConeOldInclusion.{u} n ≫ localCone e ≫ g = localBase e ≫ inclusion Q := by
      rw [← Category.assoc, localCone_oldFace e, Category.assoc, hg]
    have hold₁ := hold f₁ hbase₁
    have hold₂ := hold f₂ hbase₂
    have htip₁ : (localCone e ≫ f₁).obj (tip n) = apex Q :=
      (congrArg f₁.obj (localCone_obj_tip e)).trans hapex₁
    have htip₂ : (localCone e ≫ f₂).obj (tip n) = apex Q :=
      (congrArg f₂.obj (localCone_obj_tip e)).trans hapex₂
    have hobj (a : cosimplicialThickening.{u}.obj ⦋n + 1⦌) :
        (localCone e ≫ f₁).obj a = (localCone e ≫ f₂).obj a := by
      rcases a with ⟨⟨a⟩⟩
      cases a using Fin.lastCases with
      | last => exact htip₁.trans htip₂.symm
      | cast j =>
        have h1 := congrArg (fun k : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ asSCat Q ↦ k.obj ⟨⟨j⟩⟩)
          (hold₁.trans hold₂.symm)
        exact h1
    refine EnrichedFunctor.ext SSet.{u} hobj fun a b ↦ ?_
    rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last =>
        have hIso : IsIso (eId SSet.{u} (tip.{u} n)) := SimplicialThickening.isIso_eId _
        apply (cancel_epi (eId SSet.{u} (tip.{u} n))).1
        change eId SSet.{u} (tip n) ≫ ((localCone e ≫ f₁).map (tip n) (tip n) ≫ eqToHom _) =
          eId SSet.{u} (tip n) ≫ (localCone e ≫ f₂).map (tip n) (tip n)
        have hcast : ∀ {u v : asSCat Q} (h : u = v),
            eId SSet.{u} u ≫ eqToHom (by rw [h]) = eId SSet.{u} v := by
          rintro u v rfl; exact Category.comp_id _
        rw [← Category.assoc, (localCone e ≫ f₁).map_id, hcast (hobj (tip n)),
          (localCone e ≫ f₂).map_id]
      | cast j =>
        exact (simplicialThickening_isInitial_of_lt (tip n) (pt j)
          (Fin.castSucc_lt_last j)).hom_ext _ _
    | cast j =>
      cases b using Fin.lastCases with
      | cast k =>
        have hFull : IsIso ((relativeConeOldInclusion.{u} n).map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩) := by
          apply isIso_simplicialThickening_map
          · intro p₁ p₂ h; exact Fin.castSucc_lt_castSucc_iff.mpr h
          · constructor
            rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ ⟨r⟩ hr
            cases r using Fin.lastCases with
            | last => exact ((Fin.castSucc_lt_last p₂.down).not_ge hr.2).elim
            | cast r' => exact ⟨ULift.up r', rfl⟩
        apply (cancel_epi ((relativeConeOldInclusion.{u} n).map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩)).1
        have h12 : relativeConeOldInclusion.{u} n ≫ localCone e ≫ f₁ =
            relativeConeOldInclusion.{u} n ≫ localCone e ≫ f₂ := hold₁.trans hold₂.symm
        have hc := homMap_comp (F := relativeConeOldInclusion.{u} n) (G := localCone e ≫ f₁)
          (H := relativeConeOldInclusion.{u} n ≫ localCone e ≫ f₂) h12
          (a := ⟨⟨j⟩⟩) (b := ⟨⟨k⟩⟩) (show (relativeConeOldInclusion.{u} n).obj ⟨⟨j⟩⟩ = pt.{u} j from rfl)
          (show (relativeConeOldInclusion.{u} n).obj ⟨⟨k⟩⟩ = pt.{u} k from rfl)
          (hobj (pt j)) (hobj (pt k)) rfl rfl
        change (relativeConeOldInclusion.{u} n).map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩ ≫
            ((localCone e ≫ f₁).map (pt.{u} j) (pt.{u} k) ≫ eqToHom _) =
          (relativeConeOldInclusion.{u} n ≫ localCone e ≫ f₂).map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩
        simpa only [homMap, eqToHom_refl, Category.comp_id] using hc
      | last =>
        obtain ⟨i, rfl⟩ : ∃ i, i.rev = j := ⟨j.rev, Fin.rev_rev j⟩
        -- Check on mixed Homs `pt i.rev ⟶ tip n` via `toNormalDiagram_on_localSimplexValue`!
        have hval (m : ((coherentStraighteningFunctor φ).obj P' ⟶ ⟨Q⟩)) :
            let g := (eqU (eqS.symm m)).val
            let hg := (eqU (eqS.symm m)).property
            homMap (localCone e ≫ g)
                ((congrArg g.obj (localCone_obj_old e i)).trans
                  (congrArg (fun k : OrdinaryOppositeBase P ⟶ asSCat Q ↦ k.obj _) hg.1))
                ((congrArg g.obj (localCone_obj_tip e)).trans hg.2) =
              localSimplexValue e i ≫ SimplicialPresheafDiagram.component m (op (e.symm i)) := by
          dsimp only
          have hm := coherentStraighteningHomEquiv_mk_component φ (𝟙 (nerve P).op) ⟨Q⟩
            (eqS.symm m) (op (e.symm i))
          rw [Equiv.apply_symm_apply] at hm
          rw [hm]
          exact (homMap_comp (F := localCone e) (G := (eqU (eqS.symm m)).val) rfl
            (localCone_obj_old e i) (localCone_obj_tip e) _ _ _ _).symm
        have hcomp_id : localSimplexValue e i ≫
            SimplicialPresheafDiagram.component (toNormalDiagram e ≫ fromNormalDiagram e)
              (op (e.symm i)) =
            localSimplexValue e i ≫ SimplicialPresheafDiagram.component
              (𝟙 ((coherentStraighteningFunctor φ).obj P')) (op (e.symm i)) := by
          rw [SimplicialPresheafDiagram.component_id]
          exact (localSimplexValue_comp_toNormal_fromNormal e i).trans (Category.comp_id _).symm
        have h12 := (hval (toNormalDiagram e ≫ fromNormalDiagram e)).trans
          (hcomp_id.trans (hval (𝟙 _)).symm)
        have hcancel : ∀ {x₁ y₁ : asSCat Q} (hx₁ : (localCone e ≫ f₁).obj (pt i.rev) = x₁)
            (hy₁ : (localCone e ≫ f₁).obj (tip n) = y₁)
            (hx₂ : (localCone e ≫ f₂).obj (pt i.rev) = x₁)
            (hy₂ : (localCone e ≫ f₂).obj (tip n) = y₁),
            homMap (localCone e ≫ f₁) hx₁ hy₁ = homMap (localCone e ≫ f₂) hx₂ hy₂ →
            (localCone e ≫ f₁).map (pt i.rev) (tip n) ≫ eqToHom (by rw [hobj (pt i.rev), hobj (tip n)]) =
              (localCone e ≫ f₂).map (pt i.rev) (tip n) := by
          intro x₁ y₁ hx₁ hy₁ hx₂ hy₂ heq
          unfold homMap at heq
          rw [← cancel_mono (eqToHom (by rw [hx₂, hy₂] :
            ((localCone e ≫ f₂).obj (pt i.rev) ⟶[SSet.{u}] (localCone e ≫ f₂).obj (tip n)) =
            (x₁ ⟶[SSet.{u}] y₁)))]
          simpa only [Category.assoc, eqToHom_trans] using heq
        exact hcancel _ _ _ _ h12
  · exact hbase₁.trans hbase₂.symm

/-- **All-degree finite-ordinal straightening isomorphism (Hub `#3639`)**: for any finite linear
order `P ≃o Fin (n + 1)`, the actual ordinary-counit straightening diagram `St_φ(N(P)ᵒᵖ)` is
canonically isomorphic to `⟨finiteOrdinalNormalPresheaf e⟩`.

Adapted from `@Yonoha`'s coend normal form in Hub `#3639#issuecomment-8042748015`. -/
def finiteOrdinalStraighteningIso :
    (coherentStraighteningFunctor (ordinaryOppositeAugmentation P)).obj
      ((overOpFunctor (nerve P)).obj (finiteOrdinalOver (P := P))) ≅
      ⟨finiteOrdinalNormalPresheaf e⟩ where
  hom := toNormalDiagram e
  inv := fromNormalDiagram e
  hom_inv_id := toNormal_comp_fromNormal e
  inv_hom_id := fromNormal_comp_toNormal e

set_option backward.isDefEq.respectTransparency false in
/-- Valuewise isomorphism `St_φ(N(P)ᵒᵖ)(op p) ≅ normalizedQuotient n (e p).rev`. -/
@[expose]
def finiteOrdinalStraighteningValueIso (p : P) :
    (finiteOrdinalStraightening (P := P)).value (op p) ≅
      normalizedQuotient.{u} n (e p).rev where
  hom := SimplicialPresheafDiagram.component (finiteOrdinalStraighteningIso e).hom (op p)
  inv := SimplicialPresheafDiagram.component (finiteOrdinalStraighteningIso e).inv (op p)
  hom_inv_id := by
    rw [← SimplicialPresheafDiagram.component_comp, (finiteOrdinalStraighteningIso e).hom_inv_id,
      SimplicialPresheafDiagram.component_id]
  inv_hom_id := by
    rw [← SimplicialPresheafDiagram.component_comp, (finiteOrdinalStraighteningIso e).inv_hom_id,
      SimplicialPresheafDiagram.component_id]
    rfl

/-! ### Two-sided enriched-cone isomorphism (Hub `#4767`) -/

set_option backward.isDefEq.respectTransparency false in
/-- On any relative enriched cone, evaluation followed by the canonical cone section is the
identity on `asSCat (coherentStraighteningPresheaf p φ)`. -/
theorem coherentStraighteningEvaluation_section {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    coherentStraighteningEvaluation p φ ≫ coherentStraighteningSection p φ =
      𝟙 (asSCat (coherentStraighteningPresheaf p φ)) := by
  let Q := coherentStraighteningPresheaf p φ
  have hobj (x : asSCat Q) :
      (coherentStraighteningEvaluation p φ ≫ coherentStraighteningSection p φ).obj x = x := by
    cases x with
    | some b =>
      exact congrArg (fun k : B ⟶ asSCat Q ↦ k.obj b) (coherentStraighteningSection_base p φ)
    | none =>
      exact coherentStraighteningSection_apex p φ
  refine EnrichedFunctor.ext SSet.{u} hobj fun x y ↦ ?_
  cases x <;> cases y
  case some.some x y =>
    have hc : inclusion Q ≫
        (coherentStraighteningEvaluation p φ ≫ coherentStraighteningSection p φ) = inclusion Q := by
      rw [← Category.assoc, enrichedHomPresheafEvaluation_inclusion,
        coherentStraighteningSection_base]
    have h := homMap_comp (F := inclusion Q)
      (G := coherentStraighteningEvaluation p φ ≫ coherentStraighteningSection p φ)
      (H := inclusion Q) hc (a := x) (b := y) rfl rfl (hobj (old Q x)) (hobj (old Q y)) rfl rfl
    change (𝟙 _ ≫ 𝟙 _) ≫
        homMap (coherentStraighteningEvaluation p φ ≫ coherentStraighteningSection p φ)
          (hobj (old Q x)) (hobj (old Q y)) = 𝟙 _ ≫ 𝟙 _ at h
    change homMap (coherentStraighteningEvaluation p φ ≫ coherentStraighteningSection p φ)
        (hobj (old Q x)) (hobj (old Q y)) = 𝟙 _
    simpa only [Category.id_comp, Category.comp_id] using h
  case some.none x =>
    change (𝟙 _ ≫ (coherentStraighteningSection p φ).map
        ((coherentRelativeConeBase p φ).obj x) (coherentRelativeConeApex p φ)) ≫ eqToHom _ = 𝟙 _
    rw [Category.id_comp]
    exact coherentStraighteningSection_forward p φ x
  case none.some y =>
    exact (reverseHomIsInitial Q y).hom_ext _ _
  case none.none =>
    exact (SimplicialPresheaf.Correspondence.apexHomIsTerminal (F := Q)).hom_ext _ _

/-- **Two-sided correspondence isomorphism for any relative enriched cone**: the canonical cone
section `coherentStraighteningSection p φ` and evaluation `coherentStraighteningEvaluation p φ`
are mutual inverses. -/
@[expose]
def coherentRelativeConeIsoCorrespondence {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) :
    coherentRelativeCone p φ ≅ asSCat (coherentStraighteningPresheaf p φ) where
  hom := coherentStraighteningSection p φ
  inv := coherentStraighteningEvaluation p φ
  hom_inv_id := coherentStraighteningSection_evaluation p φ
  inv_hom_id := coherentStraighteningEvaluation_section p φ

private theorem correspondence_map_identity {B : SmallSimplicialCategory.{u}}
    (F : SimplicialPresheaf B) :
    SimplicialPresheaf.Correspondence.map (𝟙 ({ presheaf := F } : SimplicialPresheafDiagram B)) =
      𝟙 (asSCat F) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  cases x <;> cases y
  case none.none => exact Category.comp_id _
  case none.some _ => exact Category.comp_id _
  case some.none a =>
    change SimplicialPresheafDiagram.component
      (𝟙 ({ presheaf := F } : SimplicialPresheafDiagram B)) a ≫ 𝟙 _ = 𝟙 _
    rw [SimplicialPresheafDiagram.component_id, Category.comp_id]
  case some.some _ _ => exact Category.comp_id _

private theorem correspondence_map_compose {B : SmallSimplicialCategory.{u}}
    {F G H : SimplicialPresheafDiagram B} (α : F ⟶ G) (β : G ⟶ H) :
    SimplicialPresheaf.Correspondence.map (α ≫ β) =
      SimplicialPresheaf.Correspondence.map α ≫ SimplicialPresheaf.Correspondence.map β := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  cases x <;> cases y
  case none.none => exact Category.comp_id _
  case none.some _ => exact Category.comp_id _
  case some.none a =>
    change SimplicialPresheafDiagram.component (α ≫ β) a ≫ 𝟙 _ =
      SimplicialPresheafDiagram.component α a ≫ SimplicialPresheafDiagram.component β a
    rw [SimplicialPresheafDiagram.component_comp, Category.comp_id]
  case some.some _ _ => exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem toNormalConeMap_hom_forward (p : P) :
    homMap (toNormalConeMap e)
        (congrArg (fun k : OrdinaryOppositeBase P ⟶ asSCat (finiteOrdinalNormalPresheaf e) ↦
          k.obj (op p)) (toNormalConeMap_base e))
        (toNormalConeMap_apex e) =
      (finiteOrdinalStraighteningValueIso e p).hom := by
  let pId := 𝟙 (nerve P).op
  let φ := ordinaryOppositeAugmentation P
  let F := finiteOrdinalNormalPresheaf e
  let g : coherentStraighteningMarkedMaps pId φ F :=
    ⟨toNormalConeMap e, toNormalConeMap_base e, toNormalConeMap_apex e⟩
  let m := (coherentUnstraighteningHomEquiv pId φ (inclusion F) (apex F)).symm g
  have hEq := (coherentUnstraighteningHomEquiv pId φ (inclusion F) (apex F)).apply_symm_apply g
  have hComp := coherentStraighteningHomEquiv_mk_component φ pId ⟨F⟩ m (op p)
  have hVal : (finiteOrdinalStraighteningValueIso e p).hom =
      homMap (coherentUnstraighteningHomEquiv pId φ (inclusion F) (apex F) m).val
        (congrArg (fun k : OrdinaryOppositeBase P ⟶ asSCat F ↦ k.obj (op p))
          (coherentUnstraighteningHomEquiv pId φ (inclusion F) (apex F) m).property.1)
        (coherentUnstraighteningHomEquiv pId φ (inclusion F) (apex F) m).property.2 :=
    hComp
  exact (homMap_congr_functor (congrArg Subtype.val hEq).symm _ _ _ _).trans hVal.symm

set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_comp_toNormalConeMap :
    coherentStraighteningEvaluation (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ≫
        toNormalConeMap e =
      SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).hom := by
  let pId := 𝟙 (nerve P).op
  let φ := ordinaryOppositeAugmentation P
  let Q := coherentStraighteningPresheaf pId φ
  let F := finiteOrdinalNormalPresheaf e
  let ev := coherentStraighteningEvaluation pId φ
  have hobj (x : asSCat Q) :
      (ev ≫ toNormalConeMap e).obj x =
        (SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).hom).obj x := by
    cases x with
    | some b =>
      exact congrArg (fun k : OrdinaryOppositeBase P ⟶ asSCat F ↦ k.obj b) (toNormalConeMap_base e)
    | none =>
      exact toNormalConeMap_apex e
  refine EnrichedFunctor.ext SSet.{u} hobj fun x y ↦ ?_
  cases x <;> cases y
  case some.some x y =>
    have hc : inclusion Q ≫ (ev ≫ toNormalConeMap e) = inclusion F := by
      rw [← Category.assoc, enrichedHomPresheafEvaluation_inclusion, toNormalConeMap_base e]
    have h := homMap_comp (F := inclusion Q) (G := ev ≫ toNormalConeMap e) (H := inclusion F)
      hc (a := x) (b := y) rfl rfl (hobj (old Q x)) (hobj (old Q y)) rfl rfl
    change (𝟙 _ ≫ 𝟙 _) ≫ homMap (ev ≫ toNormalConeMap e) (hobj (old Q x)) (hobj (old Q y)) =
      𝟙 _ ≫ 𝟙 _ at h
    change homMap (ev ≫ toNormalConeMap e) (hobj (old Q x)) (hobj (old Q y)) = 𝟙 _
    simpa only [Category.id_comp, Category.comp_id] using h
  case some.none x =>
    change (𝟙 _ ≫ (toNormalConeMap e).map ((coherentRelativeConeBase pId φ).obj x)
        (coherentRelativeConeApex pId φ)) ≫ eqToHom _ =
      (finiteOrdinalStraighteningValueIso e x.unop).hom
    rw [Category.id_comp]
    exact toNormalConeMap_hom_forward e x.unop
  case none.some y =>
    exact (reverseHomIsInitial Q y).hom_ext _ _
  case none.none =>
    exact (SimplicialPresheaf.Correspondence.apexHomIsTerminal (F := F)).hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem toNormalConeMap_eq_section_comp :
    toNormalConeMap e =
      coherentStraighteningSection (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ≫
        SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).hom := by
  rw [← evaluation_comp_toNormalConeMap e, ← Category.assoc,
    coherentStraighteningSection_evaluation, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **Two-sided enriched-cone isomorphism for finite linear orders** (Hub `#3639`, `#4767`,
following `@u9lyfish`): for every finite linear order `P ≃o Fin (n + 1)`, the relative enriched
cone `coherentRelativeCone (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)` is isomorphic to
`asSCat (finiteOrdinalNormalPresheaf e)`, with forward map `toNormalConeMap e` and inverse
`SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).inv ≫
coherentStraighteningEvaluation (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)`. -/
def coherentRelativeConeIsoNormalForm :
    coherentRelativeCone (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ≅
      asSCat (finiteOrdinalNormalPresheaf e) where
  hom := toNormalConeMap e
  inv := SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).inv ≫
    coherentStraighteningEvaluation (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)
  hom_inv_id := by
    let pId := 𝟙 (nerve P).op
    let φ := ordinaryOppositeAugmentation P
    let s := coherentStraighteningSection pId φ
    let ev := coherentStraighteningEvaluation pId φ
    have hcomp : SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).hom ≫
        SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).inv =
        𝟙 (asSCat (coherentStraighteningPresheaf pId φ)) := by
      rw [← correspondence_map_compose, (finiteOrdinalStraighteningIso e).hom_inv_id]
      exact correspondence_map_identity (coherentStraighteningPresheaf pId φ)
    calc
      toNormalConeMap e ≫ (SimplicialPresheaf.Correspondence.map
          (finiteOrdinalStraighteningIso e).inv ≫ ev)
        = (s ≫ SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).hom) ≫
            (SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).inv ≫ ev) := by
          rw [toNormalConeMap_eq_section_comp e]
      _ = s ≫ (SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).hom ≫
            SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).inv) ≫ ev := by
          simp only [Category.assoc]
      _ = s ≫ ev := by rw [hcomp, Category.id_comp]
      _ = 𝟙 _ := coherentStraighteningSection_evaluation pId φ
  inv_hom_id := by
    rw [Category.assoc, evaluation_comp_toNormalConeMap e, ← correspondence_map_compose,
      (finiteOrdinalStraighteningIso e).inv_hom_id]
    exact correspondence_map_identity (finiteOrdinalNormalPresheaf e)

/-- The enriched-cone isomorphism restricts on the old base to `inclusion`. -/
theorem coherentRelativeConeIsoNormalForm_base :
    coherentRelativeConeBase (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) ≫
        (coherentRelativeConeIsoNormalForm e).hom =
      inclusion (finiteOrdinalNormalPresheaf e) :=
  toNormalConeMap_base e

/-- The enriched-cone isomorphism sends the relative-cone apex to the correspondence apex. -/
theorem coherentRelativeConeIsoNormalForm_apex :
    (coherentRelativeConeIsoNormalForm e).hom.obj
        (coherentRelativeConeApex (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P)) =
      apex (finiteOrdinalNormalPresheaf e) :=
  toNormalConeMap_apex e

set_option backward.isDefEq.respectTransparency false in
/-- Explicit formula for the inverse of `coherentRelativeConeIsoNormalForm`. -/
theorem coherentRelativeConeIsoNormalForm_inv :
    (coherentRelativeConeIsoNormalForm e).inv =
      SimplicialPresheaf.Correspondence.map (finiteOrdinalStraighteningIso e).inv ≫
        coherentStraighteningEvaluation (𝟙 (nerve P).op) (ordinaryOppositeAugmentation P) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On each forward Hom at `op p`, `coherentRelativeConeIsoNormalForm` recovers
`(finiteOrdinalStraighteningValueIso e p).hom`. -/
theorem coherentRelativeConeIsoNormalForm_hom_forward (p : P) :
    homMap (coherentRelativeConeIsoNormalForm e).hom
        (congrArg (fun k : OrdinaryOppositeBase P ⟶ asSCat (finiteOrdinalNormalPresheaf e) ↦
          k.obj (op p)) (coherentRelativeConeIsoNormalForm_base e))
        (coherentRelativeConeIsoNormalForm_apex e) =
      (finiteOrdinalStraighteningValueIso e p).hom :=
  toNormalConeMap_hom_forward e p

/-! ## Section 4: Identification of the Book comparison and universal categorical equivalence -/

set_option backward.isDefEq.respectTransparency false in
/-- Direct public-API computation of the Book comparison `α_P(N(P))` composed with
`localSimplexValue e i` and forgetting the arrow to `e.symm i`. -/
private theorem localSimplexValue_comparison_toInput (i : Fin (n + 1)) :
    localSimplexValue e i ≫
        SimplicialPresheafDiagram.component
          ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
          (op (e.symm i)) ≫
        opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) (e.symm i)) =
      mixedHomWeight.{u} i ≫ opFunctor.map (SSet.yonedaEquiv.symm (finiteOrdinalIdSimplex e)) := by
  let X := finiteOrdinalOver (P := P)
  let x := finiteOrdinalIdSimplex e
  let P' := (overOpFunctor (nerve P)).obj X
  let φ := ordinaryOppositeAugmentation P
  let Q := ordinaryOppositePresheaf (leftAdjointObj X)
  let m : Over.mk P'.hom ⟶ Q.unstraightening φ :=
    (overOpFunctor (nerve P)).map (adjunction.unit.app X) ≫
      relativeNerveToCoherentUnstraightening (leftAdjointFunctor.obj X)
  have hα : (relativeNerveStraighteningComparison P).app X =
      coherentStraighteningHomEquiv φ (Over.mk P'.hom) ⟨Q⟩ m := by
    apply ((coherentStraighteningAdjunction φ).homEquiv P' ⟨Q⟩).injective
    refine (homEquiv_relativeNerveStraighteningComparison X).trans ?_
    exact (coherentStraighteningAdjunction_homEquiv_symm φ P' ⟨Q⟩ m).symm ▸
      (Equiv.apply_symm_apply _ _).symm
  have hm := (congrArg (fun k ↦ SimplicialPresheafDiagram.component k (op (e.symm i))) hα).trans
    (coherentStraighteningHomEquiv_mk_component φ P'.hom ⟨Q⟩ m (op (e.symm i)))
  let c := coherentUnstraighteningHomEquiv P'.hom φ (inclusion Q) (apex Q) m
  let τ : Simplex (leftAdjointObj X) n := unitSimplex X (d := ⦋n⦌) x x rfl
  have hcone : localCone e ≫ c.val = relativeSimplexCoherentCone τ := by
    let sMap := m.left ≫ pullback.fst (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)))
        ((coherentRealizationAdjunction.homEquiv _ _) (φ ≫ inclusion Q))
    have hl : sMap = opFunctor.map (unitMap X) ≫ relativeNerveCoherentSliceMap (leftAdjointObj X) :=
      (Category.assoc _ _ _).trans (congrArg (opFunctor.map (unitMap X) ≫ ·)
        (relativeNerveToCoherentUnstraightening_left_fst (leftAdjointObj X)))
    have hσ : oppIdSimplex e ≫ opFunctor.map (unitMap X) =
        SSet.yonedaEquiv.symm (opObjEquiv.symm τ) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    have hleg := coherentUnstraighteningHomEquiv_coneLeg P'.hom φ (inclusion Q) (apex Q) m
    let a : (Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin P'.left (Δ[0] : SSet.{u}) :=
      (simplicialJoinStdIso n 0).inv ≫
        simplicialJoinBifunctor.map (oppIdSimplex e ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    let s := (simplicialOvercategoryHomEquiv
      (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) P'.left sMap).val
    have hgen := coherentRealizationAdjunction_generator
      ((coherentRealizationAdjunction.homEquiv _ (asSCat Q)).symm s) a
    rw [Equiv.apply_symm_apply] at hgen
    have hc : localCone e ≫ c.val =
        (coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫ coherentRealization.map a ≫
          (coherentRealizationAdjunction.homEquiv _ (asSCat Q)).symm s := by
      change ((coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫
        coherentRealization.map a ≫ pushout.inl _ _) ≫ c.val = _
      rw [Category.assoc, Category.assoc]
      exact congrArg ((coherentRealizationStdSimplexIso.app ⦋n + 1⦌).inv ≫
        coherentRealization.map a ≫ ·) hleg
    have hclass : localCone e ≫ c.val =
        SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) (Δ[n] : SSet.{u})
            (oppIdSimplex e ≫ sMap)).val) := by
      refine hc.trans (hgen.symm.trans ((SSet.yonedaEquiv_comp a s).symm.trans ?_))
      exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg ((simplicialJoinStdIso n 0).inv ≫ ·) (simplicialOvercategoryHomEquiv_naturality
          (coherentUnstraighteningNervePoint (D := asSCat Q) (apex Q)) (oppIdSimplex e) sMap).symm))
    have hg := relativeNerveCoherentSliceMap_generator τ
    rw [← hσ, Category.assoc, ← hl] at hg
    refine hclass.trans ?_
    refine (congrArg (fun k ↦ SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ k)) hg).trans ?_
    rw [Iso.inv_hom_id_assoc]
    exact Equiv.apply_symm_apply _ _
  have hcomp : localSimplexValue e i ≫
      SimplicialPresheafDiagram.component ((relativeNerveStraighteningComparison P).app X)
        (op (e.symm i)) =
      mixedHomPrefix.{u} i ≫ opFunctor.map (SSet.yonedaEquiv.symm (prefixGenerator X x x rfl i)) := by
    refine (congrArg (localSimplexValue e i ≫ ·) hm).trans ?_
    refine (homMap_comp hcone _ _ _ _
      (relativeSimplexCoherentCone_old_obj τ i) (relativeSimplexCoherentCone_tip τ)).trans ?_
    exact relativeSimplexCoherentCone_mixed τ i
  let g := prefixGenerator X (d := ⦋n⦌) x x rfl i
  let q := leftAdjointValueToInput X (e.symm i)
  have hg : SSet.yonedaEquiv.symm g ≫ q =
      stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ i.isLt)) ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_comp]
    apply congrArg SSet.yonedaEquiv.symm
    have hpb : q = leftAdjointValueToOverNerve X (e.symm i) ≫ nerveMap (Over.forget _) := by
      have h := (isPullback_leftAdjointValue X (e.symm i)).w
      exact (Category.comp_id _).symm.trans h
    refine (congrArg (fun f : (leftAdjointObj X).obj (e.symm i) ⟶ nerve P ↦ f.app (op ⦋i.val⦌) g) hpb).trans ?_
    refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change (((leftAdjointValueToOverNerve X (e.symm i)).app (op ⦋i.val⦌) g).obj j).left = _
    rw [leftAdjointValueToOverNerve_app_obj]
    rfl
  calc
    _ = (mixedHomPrefix.{u} i ≫ opFunctor.map (SSet.yonedaEquiv.symm g)) ≫ opFunctor.map q :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ opFunctor.map q) hcomp)
    _ = mixedHomPrefix.{u} i ≫ opFunctor.map (SSet.yonedaEquiv.symm g ≫ q) := by
      rw [Functor.map_comp, Category.assoc]
    _ = _ := by rw [hg, Functor.map_comp, ← mixedHomPrefix_toFull, Category.assoc]

/-- The order-reversing equivalence `(Over p)ᵒᵖ ≌ ReversedInterval n (e p).rev` for a finite
linear order `P ≃o Fin (n + 1)`. -/
@[expose]
def overOpToReversedIntervalFunctor (p : P) :
    (Over p)ᵒᵖ ⥤ ReversedInterval.{u} n (e p).rev where
  obj x := ⟨⟨(e x.unop.left).rev, Fin.rev_le_rev.mpr (e.monotone (leOfHom x.unop.hom))⟩⟩
  map f := homOfLE (Fin.rev_le_rev.mpr (e.monotone (leOfHom f.unop.left)))

/-- Inverse functor `ReversedInterval n (e p).rev ⥤ (Over p)ᵒᵖ`. -/
@[expose]
def reversedIntervalToOverOpFunctor (p : P) :
    ReversedInterval.{u} n (e p).rev ⥤ (Over p)ᵒᵖ where
  obj a := op (Over.mk (homOfLE (show e.symm a.down.val.rev ≤ p by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact a.down.property))))
  map {a b} f :=
    (Over.homMk (homOfLE (e.symm.monotone (Fin.rev_le_rev.mpr (reversedInterval_le_of_hom f))))
      (Subsingleton.elim _ _)).op

private theorem over_eq_of_left_eq {p : P} {x y : Over p} (h : x.left = y.left) : x = y := by
  rcases x with ⟨l₁, ⟨⟩, h₁⟩
  rcases y with ⟨l₂, ⟨⟩, h₂⟩
  subst h
  congr 1
  exact Subsingleton.elim _ _

/-- Isomorphism of nerves `(nerve (Over p)).op ≅ nerve (ReversedInterval n (e p).rev)`. -/
@[expose]
def overNerveOpIsoReversedInterval (p : P) :
    (nerve (Over p)).op ≅ nerve (ReversedInterval.{u} n (e p).rev) :=
  (nerveOpIso (Over p)).symm ≪≫
    { hom := nerveMap (overOpToReversedIntervalFunctor e p)
      inv := nerveMap (reversedIntervalToOverOpFunctor e p)
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ ?_)
        · apply Opposite.unop_injective
          apply over_eq_of_left_eq
          change e.symm (e (c.obj i).unop.left).rev.rev = (c.obj i).unop.left
          rw [Fin.rev_rev, e.symm_apply_apply]
        · apply Quiver.Hom.unop_inj
          apply Over.OverMorphism.ext
          exact Subsingleton.elim _ _
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        apply ULift.ext
        apply Subtype.ext
        change (e (e.symm (c.obj i).down.val.rev)).rev = (c.obj i).down.val
        rw [e.apply_symm_apply, Fin.rev_rev] }

/-- Identification of the opposite left-adjoint value `𝔉_{N(P)}(P)(p)ᵒᵖ` with
`nerve (ReversedInterval n (e p).rev)`. -/
@[expose]
def leftAdjointValueOpIsoReversedInterval (p : P) :
    ((leftAdjointObj (finiteOrdinalOver (P := P))).obj p).op ≅
      nerve (ReversedInterval.{u} n (e p).rev) :=
  opFunctor.mapIso (leftAdjointIdentityIso.app p) ≪≫ overNerveOpIsoReversedInterval e p

set_option backward.isDefEq.respectTransparency false in
/-- **Exact identification of the Book comparison**: under `finiteOrdinalStraighteningValueIso`
and `leftAdjointValueOpIsoReversedInterval`, the mounted comparison
`relativeNerveStraighteningComparison P` at `X = N(P)` and `op p` is literally
`normalizedQuotientProjection n (e p).rev`. -/
theorem finiteOrdinalComparison_comm (p : P) :
    SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p) ≫
      (leftAdjointValueOpIsoReversedInterval e p).hom =
    (finiteOrdinalStraighteningValueIso e p).hom ≫
      normalizedQuotientProjection.{u} n (e p).rev := by
  rw [← Iso.inv_comp_eq]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  rcases d with ⟨⟨d⟩⟩
  let x := z.down
  let m := x.cut
  have hm : e.symm m.rev ≤ p := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact x.le_cut)
  let w : (MixedHom.{u} m.rev) _⦋d⦌ :=
    (eqToHom (congrArg (fun k : Fin (n + 1) ↦ pt.{u} k ⟶[SSet.{u}] tip n)
      (Fin.rev_rev m).symm)).app (op ⦋d⦌) (embedNormalizedFlag.{u} x)
  have hcomp_inv : (finiteOrdinalStraighteningValueIso e p).inv = fromNormalComponent e p :=
    fromNormalDiagram_component e p
  have hact_nat := ordinaryOpposite_transformation_action_naturality
    ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) hm
    ((localSimplexValue e m.rev).app (op ⦋d⦌) w)
  have hα_action := ordinaryOppositePresheaf_action_app
    (leftAdjointObj (finiteOrdinalOver (P := P))) p (e.symm m.rev) (homOfLE hm)
    ((SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
      (op (e.symm m.rev))).app (op ⦋d⦌) ((localSimplexValue e m.rev).app (op ⦋d⦌) w))
  refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply Subtype.ext
  have hforget_obj (q : P) (s : ((leftAdjointObj (finiteOrdinalOver (P := P))).obj q).op _⦋d⦌)
      (r : Fin (d + 1)) :
      (((leftAdjointValueOpIsoReversedInterval e q).hom.app (op ⦋d⦌) s).obj r).down.val =
        (e ((opObjEquiv ((opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) q)).app
          (op ⦋d⦌) s)).obj r.rev)).rev := by
    let y : (nerve (Over q)).op _⦋d⦌ :=
      (opFunctor.map (leftAdjointIdentityIso.hom.app q)).app (op ⦋d⦌) s
    let t : ComposableArrows (Over q)ᵒᵖ d := (nerveOpIso (Over q)).inv.app (op ⦋d⦌) y
    have hty : (nerveOpIso (Over q)).hom.app (op ⦋d⦌) t = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOpIso (Over q)).inv_hom_id (op ⦋d⦌)) y
    have hobj_rev : (t.obj r).unop = (opObjEquiv y).obj r.rev := by
      have h := nerveOpIso_hom_app_obj (Over q) t r.rev
      rw [hty, Fin.rev_rev] at h
      exact h.symm
    change (e (t.obj r).unop.left).rev = _
    rw [hobj_rev]
    have hleft : ((opObjEquiv y).obj r.rev).left =
        (opObjEquiv ((opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) q)).app
          (op ⦋d⦌) s)).obj r.rev := by
      have hpb : leftAdjointValueToInput (finiteOrdinalOver (P := P)) q =
          leftAdjointIdentityIso.hom.app q ≫ nerveMap (Over.forget q) :=
        (Category.comp_id _).symm.trans (isPullback_leftAdjointValue (finiteOrdinalOver (P := P)) q).w
      exact (congrArg (fun f : (leftAdjointObj (finiteOrdinalOver (P := P))).obj q ⟶ nerve P ↦
        (f.app (op ⦋d⦌) (opObjEquiv s)).obj r.rev) hpb).symm
    rw [hleft]
  change (((leftAdjointValueOpIsoReversedInterval e p).hom.app (op ⦋d⦌)
      ((SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p)).app
        (op ⦋d⦌) ((finiteOrdinalStraighteningValueIso e p).inv.app (op ⦋d⦌) z))).obj j).down.val =
    x.maxAt j
  rw [hforget_obj p _ j, hcomp_inv]
  have hstep1 : (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p)).app
        (op ⦋d⦌) ((fromNormalComponent e p).app (op ⦋d⦌) z) =
      (opFunctor.map ((leftAdjointObj (finiteOrdinalOver (P := P))).map (homOfLE hm))).app (op ⦋d⦌)
        ((SimplicialPresheafDiagram.component
          ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
          (op (e.symm m.rev))).app (op ⦋d⦌) ((localSimplexValue e m.rev).app (op ⦋d⦌) w)) :=
    hact_nat.trans hα_action
  refine (congrArg (fun u ↦ (e ((opObjEquiv
      ((opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) p)).app (op ⦋d⦌) u)).obj
        j.rev)).rev) hstep1).trans ?_
  have htoInput_nat : (leftAdjointObj (finiteOrdinalOver (P := P))).map (homOfLE hm) ≫
      leftAdjointValueToInput (finiteOrdinalOver (P := P)) p =
      leftAdjointValueToInput (finiteOrdinalOver (P := P)) (e.symm m.rev) := by
    have hpb_p : leftAdjointValueToInput (finiteOrdinalOver (P := P)) p =
        leftAdjointValueToOverNerve (finiteOrdinalOver (P := P)) p ≫ nerveMap (Over.forget p) :=
      (Category.comp_id _).symm.trans (isPullback_leftAdjointValue (finiteOrdinalOver (P := P)) p).w
    have hpb_m : leftAdjointValueToInput (finiteOrdinalOver (P := P)) (e.symm m.rev) =
        leftAdjointValueToOverNerve (finiteOrdinalOver (P := P)) (e.symm m.rev) ≫
          nerveMap (Over.forget (e.symm m.rev)) :=
      (Category.comp_id _).symm.trans
        (isPullback_leftAdjointValue (finiteOrdinalOver (P := P)) (e.symm m.rev)).w
    rw [hpb_p, hpb_m, ← Category.assoc,
      leftAdjointValueToOverNerve_naturality (finiteOrdinalOver (P := P)) (homOfLE hm),
      Category.assoc]
    rfl
  have hcomm_toInput : (opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) p)).app
      (op ⦋d⦌) ((opFunctor.map ((leftAdjointObj (finiteOrdinalOver (P := P))).map (homOfLE hm))).app
        (op ⦋d⦌) ((SimplicialPresheafDiagram.component
          ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
          (op (e.symm m.rev))).app (op ⦋d⦌) ((localSimplexValue e m.rev).app (op ⦋d⦌) w))) =
      ((localSimplexValue e m.rev ≫
        SimplicialPresheafDiagram.component
          ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
          (op (e.symm m.rev)) ≫
        opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) (e.symm m.rev))).app
        (op ⦋d⦌) w) := by
    have h1 : opFunctor.map ((leftAdjointObj (finiteOrdinalOver (P := P))).map (homOfLE hm)) ≫
        opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) p) =
        opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) (e.symm m.rev)) := by
      rw [← Functor.map_comp, htoInput_nat]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋d⦌)) _
  rw [hcomm_toInput, localSimplexValue_comparison_toInput e m.rev]
  have hwt : (e ((opObjEquiv ((mixedHomWeight.{u} m.rev ≫
      opFunctor.map (SSet.yonedaEquiv.symm (finiteOrdinalIdSimplex e))).app (op ⦋d⦌) w)).obj j.rev)).rev =
      (subdivisionMaximum n (pathPrefix (w.obj j))).down := by
    rw [yonedaEquiv_symm_finiteOrdinalIdSimplex e]
    change (e (((finiteOrdinalSimplexIso e).hom.app (op ⦋d⦌)
        (opObjEquiv ((mixedHomWeight.{u} m.rev).app (op ⦋d⦌) w))).obj j.rev)).rev = _
    change (e (e.symm ((opObjEquiv ((mixedHomWeight.{u} m.rev).app (op ⦋d⦌) w)) j.rev))).rev = _
    rw [e.apply_symm_apply, mixedHomWeight_vertex, Fin.rev_rev j, Fin.rev_rev]
  refine hwt.trans ?_
  rw [← mixedPathOldLabels_max'_eq (w.obj j)]
  have hset : mixedPathOldLabels (w.obj j) = x.flag j := by
    ext k
    have hEq : ∀ {a : Fin (n + 1)} (ha : x.cut = a) (u : (pt.{u} x.cut ⟶[SSet.{u}] tip n) _⦋d⦌),
        (((eqToHom (congrArg (fun b : Fin (n + 1) ↦ pt.{u} b ⟶[SSet.{u}] tip n) ha)).app
          (op ⦋d⦌) u).obj j).I = (u.obj j).I := by
      rintro a rfl u; rfl
    rw [mem_mixedPathOldLabels, hEq (Fin.rev_rev x.cut).symm]
    change (k.castSucc = Fin.last (n + 1) ∨ ∃ a ∈ x.flag j, k.castSucc = a.castSucc) ↔ k ∈ x.flag j
    simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  have hmax : ∀ {s t : Finset (Fin (n + 1))} (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → s.max' hs = t.max' ht := by
    rintro s t hs ht rfl; rfl
  exact hmax (mixedPathOldLabels_nonempty (w.obj j)) (x.flag_nonempty j) hset

set_option backward.isDefEq.respectTransparency false in
/-- **Explicit relative deformation retraction of the actual Book comparison** (Hub `#3639`,
`@Yonoha` `#3639#issuecomment-8045075396`): for every finite linear order `P ≃o Fin (n + 1)` and
every `p : P`, the actual comparison `α_P(N(P))(op p) : St_φ(N(P)ᵒᵖ)(op p) ⟶ 𝔉_{N(P)}(P)(p)ᵒᵖ`
admits a strict section and a strict fiberwise vertex-constant deformation retraction. -/
@[expose]
def finiteOrdinalComparisonDeformation (p : P) :
    VertexConstantDeformation (SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p)) :=
  (normalizedQuotientDeformation.{u} n (e p).rev).ofIso
    (finiteOrdinalStraighteningValueIso e p).symm
    (leftAdjointValueOpIsoReversedInterval e p).symm
    (by
      have hc := finiteOrdinalComparison_comm e p
      rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hc)

include e in
/-- **Categorical equivalence for the finite-ordinal comparison** (Hub `#3639`, `@Yonoha`
`#3639#issuecomment-8045075396`): `α_P(N(P))(op p)` is a categorical equivalence (strictly stronger
than the weak homotopy equivalence of HTT Lemma 3.2.5.17(1)). -/
theorem isCategoricalEquivalence_finiteOrdinalComparison (p : P) :
    SimplicialMap.IsCategoricalEquivalence (SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p)) :=
  (finiteOrdinalComparisonDeformation e p).isCategoricalEquivalence

include e in
/-- **Universal categorical equivalence for the finite-ordinal comparison** (Hub `#3639`, `@Yonoha`
`#3639#issuecomment-8045075396`): after any literal simplicial-set base change
`g : Z ⟶ 𝔉_{N(P)}(P)(p)ᵒᵖ` (with no fibrancy assumption on `Z`), the pullback projection is a
categorical equivalence. -/
theorem isCategoricalEquivalence_pullback_finiteOrdinalComparison (p : P) {Z : SSet.{u}}
    (g : Z ⟶ ((leftAdjointObj (finiteOrdinalOver (P := P))).obj p).op) :
    SimplicialMap.IsCategoricalEquivalence (Limits.pullback.snd
      (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p)) g) :=
  (finiteOrdinalComparisonDeformation e p).isCategoricalEquivalence_pullback_snd g

set_option backward.isDefEq.respectTransparency false in
/-- Every strict vertex fiber of the actual Book comparison `α_P(N(P))(op p)` is terminal
(`≅ Δ[0]`). -/
def isTerminal_vertexFiber_finiteOrdinalComparison (p : P)
    (k : (((leftAdjointObj (finiteOrdinalOver (P := P))).obj p).op) _⦋0⦌) :
    IsTerminal (Limits.pullback
      (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p))
      (SSet.const k : (Δ[0] : SSet.{u}) ⟶ _)) := by
  let α : (finiteOrdinalStraightening (P := P)).value (op p) ⟶
      ((leftAdjointObj (finiteOrdinalOver (P := P))).obj p).op :=
    SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p)
  let eA := finiteOrdinalStraighteningValueIso e p
  let eB := leftAdjointValueOpIsoReversedInterval e p
  let k' := eB.hom.app (op ⦋0⦌) k
  have hk' : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ _) ≫ eB.hom = SSet.const k' :=
    SSet.const_comp k eB.hom
  have hcomm : α ≫ eB.hom = eA.hom ≫ normalizedQuotientProjection.{u} n (e p).rev :=
    finiteOrdinalComparison_comm e p
  have hcomm_inv : normalizedQuotientProjection.{u} n (e p).rev ≫ eB.inv = eA.inv ≫ α := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hcomm]
  have hk'_inv : (SSet.const k' : (Δ[0] : SSet.{u}) ⟶ _) ≫ eB.inv = SSet.const k := by
    rw [Iso.comp_inv_eq, hk']
  let isoPb : Limits.pullback α (SSet.const k : (Δ[0] : SSet.{u}) ⟶ _) ≅
      Limits.pullback (normalizedQuotientProjection.{u} n (e p).rev)
        (SSet.const k' : (Δ[0] : SSet.{u}) ⟶ _) :=
    { hom := Limits.pullback.map α (SSet.const k) (normalizedQuotientProjection.{u} n (e p).rev)
        (SSet.const k') eA.hom (𝟙 _) eB.hom hcomm (by rw [Category.id_comp, hk'])
      inv := Limits.pullback.map (normalizedQuotientProjection.{u} n (e p).rev) (SSet.const k')
        α (SSet.const k) eA.inv (𝟙 _) eB.inv hcomm_inv (by rw [Category.id_comp, hk'_inv])
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
            Category.assoc, eA.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
            Category.comp_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc,
            Category.assoc, eA.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
            Category.comp_id, Category.comp_id, Category.id_comp] }
  exact (isTerminal_pullback_normalizedQuotientProjection_const.{u} n (e p).rev k').ofIso isoPb.symm

include e in
/-- **All-degrees split surjection** (Hub `#3639`, `@Yonoha` `#3639#issuecomment-7981018138`):
the Book comparison `α_P(N(P))(op p)` has a strict simplicial right inverse in all degrees. -/
theorem finiteOrdinalComparison_splitSurjective (p : P) :
    ∃ s : ((leftAdjointObj (finiteOrdinalOver (P := P))).obj p).op ⟶
        (finiteOrdinalStraightening (P := P)).value (op p),
      s ≫ SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p) = 𝟙 _ :=
  ⟨(finiteOrdinalComparisonDeformation e p).sectionMap,
    (finiteOrdinalComparisonDeformation e p).section_comp⟩

/-- **Exact vertex cardinality of `St_φ(N(P)ᵒᵖ)(op p)`** (Hub `#3639`, `@Yonoha`
`#3639#issuecomment-7981018138`): the value at `p` has literally `(e p).val + 1` vertices (in
particular, `3` vertices at `P = [2], p = 2`). -/
theorem card_vertices_finiteOrdinalStraightening (p : P) :
    Nat.card ((finiteOrdinalStraightening (P := P)).value (op p) _⦋0⦌) = (e p).val + 1 := by
  let eV := ConcreteCategory.bijective_of_isIso
    ((finiteOrdinalStraighteningValueIso e p).hom.app (op ⦋0⦌))
  let eq1 : ((finiteOrdinalStraightening (P := P)).value (op p) _⦋0⦌) ≃
      (normalizedQuotient.{u} n (e p).rev _⦋0⦌) := Equiv.ofBijective _ eV
  let eq2 : (normalizedQuotient.{u} n (e p).rev _⦋0⦌) ≃ {a : Fin (n + 1) // (e p).rev ≤ a} :=
    { toFun := fun z ↦ ⟨z.down.cut, z.down.le_cut⟩
      invFun := fun a ↦
        ⟨{ cut := a.val
           le_cut := a.property
           flag := fun _ ↦ {a.val}
           flag_zero := rfl
           flag_mono := fun _ _ _ ↦ Finset.Subset.rfl
           cut_le_mem := fun _ _ hx ↦ le_of_eq (Finset.mem_singleton.mp hx).symm }⟩
      left_inv := fun z ↦ by
        apply congrArg ULift.up
        apply NormalizedFlag.ext
        · rfl
        · funext i
          obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          exact z.down.flag_zero.symm
      right_inv := fun _ ↦ rfl }
  let eq3 : {a : Fin (n + 1) // (e p).rev ≤ a} ≃ Fin ((e p).val + 1) :=
    { toFun := fun a ↦ ⟨a.val.rev.val, Nat.lt_succ_of_le
        (show a.val.rev ≤ e p from Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact a.property))⟩
      invFun := fun k ↦
        ⟨(Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ (e p).isLt)) k).rev,
          Fin.rev_le_rev.mpr (Nat.le_of_lt_succ k.isLt)⟩
      left_inv := fun a ↦ by
        apply Subtype.ext
        apply Fin.ext
        simp [Fin.rev]
        omega
      right_inv := fun k ↦ by
        apply Fin.ext
        simp [Fin.rev]
        omega }
  rw [Nat.card_congr (eq1.trans (eq2.trans eq3)), Nat.card_eq_fintype_card, Fintype.card_fin]

end FiniteLinearOrder

/-! ## Section 5: Concrete obstructions at `P = [2]`, `p = 2` (Hub `#3639`) -/

/-- The short normalized edge `{0} ⊂ {0, 2}` in `normalizedQuotient 2 0`. -/
@[expose]
def shortEdgeFin3 : NormalizedFlag 2 1 0 where
  cut := 0
  le_cut := le_rfl
  flag i := if i = 0 then {0} else {0, 2}
  flag_zero := rfl
  flag_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  cut_le_mem := fun _ _ _ ↦ Fin.zero_le _

/-- The full normalized edge `{0} ⊂ {0, 1, 2}` in `normalizedQuotient 2 0`. -/
@[expose]
def fullEdgeFin3 : NormalizedFlag 2 1 0 where
  cut := 0
  le_cut := le_rfl
  flag i := if i = 0 then {0} else {0, 1, 2}
  flag_zero := rfl
  flag_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  cut_le_mem := fun _ _ _ ↦ Fin.zero_le _

/-- The normalized 2-simplex `{0} ⊂ {0, 2} ⊂ {0, 1, 2}` with `d₂ = shortEdgeFin3`,
`d₁ = fullEdgeFin3`, and degenerate `d₀ = σ₀(2)`. -/
@[expose]
def shortFullTriangleFin3 : NormalizedFlag 2 2 0 where
  cut := 0
  le_cut := le_rfl
  flag
    | 0 => {0}
    | 1 => {0, 2}
    | 2 => {0, 1, 2}
  flag_zero := rfl
  flag_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  cut_le_mem := fun _ _ _ ↦ Fin.zero_le _

/-- The vertex `{2}` in `normalizedQuotient 2 0`. -/
@[expose]
def vertexTwoFin3 : NormalizedFlag 2 0 0 where
  cut := 2
  le_cut := Fin.zero_le 2
  flag _ := {2}
  flag_zero := rfl
  flag_mono := fun _ _ _ ↦ Finset.Subset.rfl
  cut_le_mem := fun _ _ hx ↦ le_of_eq (Finset.mem_singleton.mp hx).symm

theorem shortEdgeFin3_ne_fullEdgeFin3 : shortEdgeFin3 ≠ fullEdgeFin3 := by
  intro h
  have h1 := congrArg (fun x : NormalizedFlag 2 1 0 ↦ (1 : Fin 3) ∈ x.flag 1) h
  simp [shortEdgeFin3, fullEdgeFin3] at h1

theorem shortFullTriangleFin3_δ₂ :
    (normalizedQuotient.{u} 2 0).δ (2 : Fin 3) ⟨shortFullTriangleFin3⟩ = ⟨shortEdgeFin3⟩ := by
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · decide
  · funext i
    fin_cases i <;> decide

theorem shortFullTriangleFin3_δ₁ :
    (normalizedQuotient.{u} 2 0).δ (1 : Fin 3) ⟨shortFullTriangleFin3⟩ = ⟨fullEdgeFin3⟩ := by
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · decide
  · funext i
    fin_cases i <;> decide

theorem shortFullTriangleFin3_δ₀ :
    (normalizedQuotient.{u} 2 0).δ (0 : Fin 3) ⟨shortFullTriangleFin3⟩ =
      (normalizedQuotient.{u} 2 0).σ (0 : Fin 1) ⟨vertexTwoFin3⟩ := by
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · decide
  · funext i
    fin_cases i <;> decide

/-- In any ordinary nerve `nerve D`, a 2-simplex whose `d₀` face is degenerate has equal `d₁` and
`d₂` faces. -/
private theorem nerve_δ₁_eq_δ₂_of_δ₀_degenerate {D : Type u} [Category.{u} D]
    (τ : (nerve D) _⦋2⦌) (v : (nerve D) _⦋0⦌)
    (h0 : (nerve D).δ (0 : Fin 3) τ = (nerve D).σ (0 : Fin 1) v) :
    (nerve D).δ (1 : Fin 3) τ = (nerve D).δ (2 : Fin 3) τ := by
  have hobj1 : τ.obj 1 = v.obj 0 :=
    congrArg (fun c : ComposableArrows D 1 ↦ c.obj 0) h0
  have hobj2 : τ.obj 2 = v.obj 0 :=
    congrArg (fun c : ComposableArrows D 1 ↦ c.obj 1) h0
  have h12 : τ.obj 1 = τ.obj 2 := hobj1.trans hobj2.symm
  have hmap12 : τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = eqToHom h12 := by
    have hm := Functor.congr_hom h0 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    change τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        eqToHom hobj1 ≫ v.map (𝟙 0) ≫ eqToHom hobj2.symm at hm
    rw [v.map_id, Category.id_comp, eqToHom_trans] at hm
    exact hm
  refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
  · fin_cases i
    · rfl
    · exact h12.symm
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    change τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      eqToHom rfl ≫ τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom h12
    rw [eqToHom_refl, Category.id_comp, ← hmap12, ← τ.map_comp]
    rfl

/-- **Non-nerve obstruction** (Hub `#3639`, `@Yonoha` `#3639#issuecomment-8042748015`):
`normalizedQuotient 2 0` is not isomorphic to the nerve of **any** ordinary category `D`. -/
theorem isEmpty_normalizedQuotient_iso_nerve (D : Type u) [SmallCategory D] :
    IsEmpty (normalizedQuotient.{u} 2 0 ≅ nerve D) := by
  refine ⟨fun iso ↦ ?_⟩
  let xτ : (normalizedQuotient.{u} 2 0) _⦋2⦌ := ⟨shortFullTriangleFin3⟩
  let xv : (normalizedQuotient.{u} 2 0) _⦋0⦌ := ⟨vertexTwoFin3⟩
  let x1 : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨fullEdgeFin3⟩
  let x2 : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨shortEdgeFin3⟩
  let τ : (nerve D) _⦋2⦌ := iso.hom.app (op ⦋2⦌) xτ
  let v : (nerve D) _⦋0⦌ := iso.hom.app (op ⦋0⦌) xv
  have h0 : (nerve D).δ (0 : Fin 3) τ = (nerve D).σ (0 : Fin 1) v := by
    have hL := (iso.hom.naturality_apply (SimplexCategory.δ (0 : Fin 3)).op xτ).symm
    have hR := (iso.hom.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op xv).symm
    exact hL.trans ((congrArg (iso.hom.app (op ⦋1⦌)) shortFullTriangleFin3_δ₀).trans hR.symm)
  have h12 := nerve_δ₁_eq_δ₂_of_δ₀_degenerate τ v h0
  have h1 : (nerve D).δ (1 : Fin 3) τ = iso.hom.app (op ⦋1⦌) x1 :=
    (iso.hom.naturality_apply (SimplexCategory.δ (1 : Fin 3)).op xτ).symm.trans
      (congrArg (iso.hom.app (op ⦋1⦌)) shortFullTriangleFin3_δ₁)
  have h2 : (nerve D).δ (2 : Fin 3) τ = iso.hom.app (op ⦋1⦌) x2 :=
    (iso.hom.naturality_apply (SimplexCategory.δ (2 : Fin 3)).op xτ).symm.trans
      (congrArg (iso.hom.app (op ⦋1⦌)) shortFullTriangleFin3_δ₂)
  rw [h1, h2] at h12
  have hinj := (ConcreteCategory.bijective_of_isIso (iso.hom.app (op ⦋1⦌))).injective h12
  exact shortEdgeFin3_ne_fullEdgeFin3 (congrArg ULift.down hinj).symm

/-- **Non-nerve obstruction for actual straightening** (Hub `#3639`, `@Yonoha`
`#3639#issuecomment-8042748015`): for any 3-element linear order `P ≃o Fin 3`, the actual
straightening value `St_φ(N(P)ᵒᵖ)(op (e.symm 2))` is not isomorphic to the nerve of **any**
ordinary category `D`. -/
theorem isEmpty_finiteOrdinalStraightening_iso_nerve {P : Type u} [LinearOrder P]
    (e : P ≃o Fin 3) (D : Type u) [SmallCategory D] :
    IsEmpty ((finiteOrdinalStraightening (P := P)).value (op (e.symm 2)) ≅ nerve D) := by
  refine ⟨fun iso ↦ (isEmpty_normalizedQuotient_iso_nerve.{u} D).false ?_⟩
  have hrev : (e (e.symm 2)).rev = 0 := by
    rw [e.apply_symm_apply]; decide
  exact eqToIso (congrArg (fun k : Fin 3 ↦ normalizedQuotient.{u} 2 k) hrev.symm) ≪≫
    (finiteOrdinalStraighteningValueIso e (e.symm 2)).symm ≪≫ iso

@[expose]
def reverseHorn20Faces (j : Fin 3) (_ : j ≠ 0) :
    (Δ[1] : SSet.{u}) ⟶ normalizedQuotient.{u} 2 0 :=
  if j = 2 then SSet.yonedaEquiv.symm ⟨fullEdgeFin3⟩
  else SSet.yonedaEquiv.symm ⟨shortEdgeFin3⟩

theorem reverseHorn20Faces_compatible :
    horn.IsCompatible (i := (0 : Fin 3)) reverseHorn20Faces.{u} := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  rcases j with ⟨j, hjlt⟩
  rcases k with ⟨k, hklt⟩
  have hj0 : j ≠ 0 := fun h ↦ hj (Fin.ext h)
  have hk0 : k ≠ 0 := fun h ↦ hk (Fin.ext h)
  have hjk' : j < k := hjk
  have hj1 : j = 1 := by omega
  have hk2 : k = 2 := by omega
  subst hj1; subst hk2
  let eFull : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨fullEdgeFin3⟩
  let eShort : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨shortEdgeFin3⟩
  change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eShort =
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eFull
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  apply congrArg SSet.yonedaEquiv.symm
  apply congrArg ULift.up
  apply NormalizedFlag.ext
  · decide
  · funext i
    fin_cases i
    decide

/-- The reverse horn `Λ²₀ ⟶ normalizedQuotient 2 0` with `d₂ = fullEdgeFin3` and
`d₁ = shortEdgeFin3`, mapping over the base 2-simplex `(0, 2, 2)`. Adapted from `@Yonoha` in
Hub `#3639#issuecomment-8042748015`. -/
@[expose]
def reverseHorn20Map : ((horn.{u} 2 0 : SSet.{u}) : SSet.{u}) ⟶ normalizedQuotient.{u} 2 0 :=
  reverseHorn20Faces_compatible.{u}.desc

/-- The 2-simplex `(0, 2, 2)` in `nerve (ReversedInterval 2 0)`. -/
@[expose]
def baseTriangle022Simplex : (nerve (ReversedInterval.{u} 2 0)) _⦋2⦌ where
  obj i := match i with
    | 0 => ⟨⟨0, le_rfl⟩⟩
    | 1 => ⟨⟨2, Fin.zero_le 2⟩⟩
    | 2 => ⟨⟨2, Fin.zero_le 2⟩⟩
  map {i j} hij := homOfLE (by
    fin_cases i <;> fin_cases j <;> first | decide | exact absurd (leOfHom hij) (by decide))

/-- The base 2-simplex `(0, 2, 2)` as a map `Δ[2] ⟶ nerve (ReversedInterval 2 0)`. -/
@[expose]
def baseTriangle022 : (Δ[2] : SSet.{u}) ⟶ nerve (ReversedInterval.{u} 2 0) :=
  SSet.yonedaEquiv.symm baseTriangle022Simplex.{u}

private theorem reverseHorn20_comm :
    reverseHorn20Map.{u} ≫ normalizedQuotientProjection.{u} 2 0 =
      (horn.{u} 2 0).ι ≫ baseTriangle022.{u} := by
  apply horn.hom_ext
  intro j hj
  rw [← horn.yonedaEquiv_ι (i := (0 : Fin 3)) j hj, ← SSet.yonedaEquiv_comp,
    ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [← Category.assoc, ← Category.assoc, horn.ι_ι]
  let eShort : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨shortEdgeFin3⟩
  let eFull : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨fullEdgeFin3⟩
  fin_cases j
  · exact (hj rfl).elim
  · change (horn.ι (0 : Fin 3) 1 (by decide) ≫ reverseHorn20Map.{u}) ≫
        normalizedQuotientProjection.{u} 2 0 =
      stdSimplex.δ (1 : Fin 3) ≫ baseTriangle022.{u}
    rw [reverseHorn20Map, reverseHorn20Faces_compatible.ι_desc (1 : Fin 3) (by decide)]
    change SSet.yonedaEquiv.symm eShort ≫ normalizedQuotientProjection.{u} 2 0 =
      stdSimplex.δ (1 : Fin 3) ≫ baseTriangle022.{u}
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, baseTriangle022,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl
  · change (horn.ι (0 : Fin 3) 2 (by decide) ≫ reverseHorn20Map.{u}) ≫
        normalizedQuotientProjection.{u} 2 0 =
      stdSimplex.δ (2 : Fin 3) ≫ baseTriangle022.{u}
    rw [reverseHorn20Map, reverseHorn20Faces_compatible.ι_desc (2 : Fin 3) (by decide)]
    change SSet.yonedaEquiv.symm eFull ≫ normalizedQuotientProjection.{u} 2 0 =
      stdSimplex.δ (2 : Fin 3) ≫ baseTriangle022.{u}
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, baseTriangle022,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i <;> rfl

/-- The reverse horn `reverseHorn20Map : Λ²₀ ⟶ normalizedQuotient 2 0` has **no** filler in
`normalizedQuotient 2 0` (even without the base-simplex condition). -/
theorem not_exists_filler_reverseHorn20 :
    ¬ ∃ σ : (Δ[2] : SSet.{u}) ⟶ normalizedQuotient.{u} 2 0,
        (horn.{u} 2 0).ι ≫ σ = reverseHorn20Map.{u} := by
  rintro ⟨σ, hσ⟩
  let y : (normalizedQuotient.{u} 2 0) _⦋2⦌ := SSet.yonedaEquiv σ
  let x : NormalizedFlag 2 2 0 := y.down
  let eFull : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨fullEdgeFin3⟩
  let eShort : (normalizedQuotient.{u} 2 0) _⦋1⦌ := ⟨shortEdgeFin3⟩
  have h2 : (normalizedQuotient.{u} 2 0).δ (2 : Fin 3) y = eFull := by
    have h := congrArg (fun f : ((horn.{u} 2 0 : SSet.{u}) : SSet.{u}) ⟶ normalizedQuotient.{u} 2 0 ↦
      SSet.yonedaEquiv (horn.ι (0 : Fin 3) 2 (by decide) ≫ f)) hσ
    rw [← Category.assoc, horn.ι_ι, reverseHorn20Map,
      reverseHorn20Faces_compatible.ι_desc (2 : Fin 3) (by decide)] at h
    exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (h.trans (SSet.yonedaEquiv.apply_symm_apply eFull))
  have h1 : (normalizedQuotient.{u} 2 0).δ (1 : Fin 3) y = eShort := by
    have h := congrArg (fun f : ((horn.{u} 2 0 : SSet.{u}) : SSet.{u}) ⟶ normalizedQuotient.{u} 2 0 ↦
      SSet.yonedaEquiv (horn.ι (0 : Fin 3) 1 (by decide) ≫ f)) hσ
    rw [← Category.assoc, horn.ι_ι, reverseHorn20Map,
      reverseHorn20Faces_compatible.ι_desc (1 : Fin 3) (by decide)] at h
    exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (h.trans (SSet.yonedaEquiv.apply_symm_apply eShort))
  have hcut : x.cut = 0 := by
    have hc := congrArg (fun z : ULift.{u} (NormalizedFlag 2 1 0) ↦ z.down.cut) h2
    change x.maxAt 0 = 0 at hc
    rw [NormalizedFlag.maxAt_zero] at hc
    exact hc
  have hmem1 : (1 : Fin 3) ∈ x.flag 1 := by
    have hf := congrArg (fun z : ULift.{u} (NormalizedFlag 2 1 0) ↦ (1 : Fin 3) ∈ z.down.flag 1) h2
    have h1in : (1 : Fin 3) ∈ fullEdgeFin3.flag 1 := by decide
    have hfilt : (1 : Fin 3) ∈ (x.flag 1).filter (x.maxAt 0 ≤ ·) := hf.mpr h1in
    exact (Finset.mem_filter.mp hfilt).1
  have hmem2 : (1 : Fin 3) ∈ x.flag 2 := x.flag_mono (by decide : (1 : Fin 3) ≤ 2) hmem1
  have hnotmem2 : (1 : Fin 3) ∉ (x.flag 2).filter (x.maxAt 0 ≤ ·) := by
    have hf := congrArg (fun z : ULift.{u} (NormalizedFlag 2 1 0) ↦ (1 : Fin 3) ∈ z.down.flag 1) h1
    intro hm
    have h1in : (1 : Fin 3) ∈ shortEdgeFin3.flag 1 := hf.mp hm
    exact absurd h1in (by decide)
  exact hnotmem2 (Finset.mem_filter.mpr ⟨hmem2, by rw [NormalizedFlag.maxAt_zero, hcut]; exact Fin.zero_le _⟩)

/-- **Non-lifting obstruction** (Hub `#3639`, `@Yonoha` `#3639#issuecomment-8042748015`):
`normalizedQuotientProjection 2 0` fails the `Λ²₀` horn-lifting property. -/
theorem not_hasLiftingProperty_horn20_normalizedQuotientProjection :
    ¬ HasLiftingProperty (horn.{u} 2 0).ι (normalizedQuotientProjection.{u} 2 0) := by
  intro hLift
  have sq : CommSq reverseHorn20Map.{u} (horn.{u} 2 0).ι
      (normalizedQuotientProjection.{u} 2 0) baseTriangle022.{u} := ⟨reverseHorn20_comm.{u}⟩
  obtain ⟨⟨l, hl, _⟩⟩ := hLift.sq_hasLift sq
  exact not_exists_filler_reverseHorn20.{u} ⟨l, hl⟩

/-- `normalizedQuotientProjection 2 0` is not a left fibration. -/
theorem not_leftFibrations_normalizedQuotientProjection :
    ¬ leftFibrations (normalizedQuotientProjection.{u} 2 0) := by
  intro hL
  apply not_hasLiftingProperty_horn20_normalizedQuotientProjection.{u}
  exact hL (horn.{u} 2 0).ι (leftHornInclusions.intro (0 : Fin 3) (by decide))

/-- `normalizedQuotientProjection 2 0` is not a Kan fibration. -/
theorem not_kanFibrations_normalizedQuotientProjection :
    ¬ HomotopicalAlgebra.fibrations SSet.{u} (normalizedQuotientProjection.{u} 2 0) := fun hK ↦
  not_leftFibrations_normalizedQuotientProjection.{u}
    ((kanFibrations_eq_left_inf_right.le _ hK).1)

/-- **Non-left-fibration obstruction for the actual Book comparison** (Hub `#3639`, `@Yonoha`
`#3639#issuecomment-8042748015`): at `P = [2], p = 2`, the literal comparison
`α_{[2]}(N([2]))(op 2)` is not a left fibration. -/
theorem not_leftFibrations_finiteOrdinalComparison {P : Type u} [LinearOrder P]
    (e : P ≃o Fin 3) :
    ¬ leftFibrations (SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
      (op (e.symm 2))) := by
  intro hL
  apply not_leftFibrations_normalizedQuotientProjection.{u}
  have hrev : (e (e.symm 2)).rev = 0 := by rw [e.apply_symm_apply]; decide
  have htr : ∀ {A B : SSet.{u}} {α : A ⟶ B} {q : Fin 3} (hq : q = 0)
      (eA : A ≅ normalizedQuotient.{u} 2 q) (eB : B ≅ nerve (ReversedInterval.{u} 2 q)),
      α ≫ eB.hom = eA.hom ≫ normalizedQuotientProjection.{u} 2 q →
      leftFibrations α → leftFibrations (normalizedQuotientProjection.{u} 2 0) := by
    rintro A B α q rfl eA eB hc hα
    have hcomm : eA.inv ≫ α = normalizedQuotientProjection.{u} 2 0 ≫ eB.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hc]
    exact (MorphismProperty.arrow_mk_iso_iff _ (Arrow.isoMk eA.symm eB.symm hcomm)).2 hα
  exact htr hrev (finiteOrdinalStraighteningValueIso e (e.symm 2))
    (leftAdjointValueOpIsoReversedInterval e (e.symm 2))
    (finiteOrdinalComparison_comm e (e.symm 2)) hL

/-- **Non-Kan-fibration obstruction for the actual Book comparison** (Hub `#3639`, `@Yonoha`
`#3639#issuecomment-8042748015`): at `P = [2], p = 2`, the literal comparison
`α_{[2]}(N([2]))(op 2)` is not a Kan fibration, even though it is a universal categorical
equivalence with terminal strict vertex fibers. -/
theorem not_kanFibrations_finiteOrdinalComparison {P : Type u} [LinearOrder P]
    (e : P ≃o Fin 3) :
    ¬ HomotopicalAlgebra.fibrations SSet.{u} (SimplicialPresheafDiagram.component
      ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P)))
      (op (e.symm 2))) := fun hK ↦
  not_leftFibrations_finiteOrdinalComparison e ((kanFibrations_eq_left_inf_right.le _ hK).1)

/-! ## Section 6: Direct comparison with `SubdivisionCollapseQuotient`, `MixedPathQuotient`, and `mixedHomWeight` (Hub `#4767`) -/

open scoped Classical in
/-- View a normalized flag `(m, B_•)` as a `d`-simplex in Mathlib's subdivision `sd Δ[n]`. -/
@[expose]
def NormalizedFlag.toSubdivision {n d : ℕ} {q : Fin (n + 1)} (x : NormalizedFlag n d q) :
    (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌ where
  obj j :=
    ({ finset := (x.flag j).image ULift.up
       nonempty := (x.flag_nonempty j).image ULift.up
       comparable := fun _ _ ↦ le_total _ _ } :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
  map {i j} h := homOfLE (show Finset.image ULift.up (x.flag i) ⊆ Finset.image ULift.up (x.flag j) from
    Finset.image_subset_image (x.flag_mono (leOfHom h)))

private theorem NormalizedFlag.mem_toSubdivision_iff {n d : ℕ} {q : Fin (n + 1)}
    (x : NormalizedFlag n d q) (j : Fin (d + 1)) (k : Fin (n + 1)) :
    ULift.up.{u} k ∈ (x.toSubdivision.obj j).finset ↔ k ∈ x.flag j := by
  let s : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.toSubdivision.{u}.obj j
  change ULift.up.{u} k ∈ s.finset ↔ k ∈ x.flag j
  dsimp only [s, NormalizedFlag.toSubdivision]
  exact ⟨fun h ↦ by obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h; cases heq; exact ha,
    fun h ↦ Finset.mem_image.mpr ⟨k, h, rfl⟩⟩

private theorem NormalizedFlag.subdivisionMaximum_toSubdivision {n d : ℕ} {q : Fin (n + 1)}
    (x : NormalizedFlag n d q) (j : Fin (d + 1)) :
    subdivisionMaximum n (x.toSubdivision.{u}.obj j) = ULift.up (x.maxAt j) := by
  let s : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.toSubdivision.{u}.obj j
  apply (Finset.max'_eq_iff s.finset s.nonempty _).mpr
  refine ⟨(x.mem_toSubdivision_iff j _).2 (x.maxAt_mem j), fun ⟨a⟩ ha ↦ ?_⟩
  exact x.le_maxAt_of_mem ((x.mem_toSubdivision_iff j a).1 ha)

/-- Send each normalized flag `(m, B_•)` to its class in Shared's
`subdivisionCollapseQuotient.obj ⦋n⦌` (`Q^n`).

Simplicial naturality holds using the common first maximum `x.maxAt (θ 0)` as the
`SubdivisionCollapse` coordinate. -/
@[expose]
def normalizedQuotientToSubdivision (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotient.{u} n q ⟶ subdivisionCollapseQuotient.{u}.obj ⦋n⦌ where
  app d := ↾fun z ↦ (SubdivisionCollapseQuotient.mk n).app d z.down.toSubdivision
  naturality d₁ d₂ θ := by
    apply ConcreteCategory.hom_ext
    intro z
    rcases d₁ with ⟨⟨d₁⟩⟩; rcases d₂ with ⟨⟨d₂⟩⟩
    let x := z.down
    change (SubdivisionCollapseQuotient.mk n).app (op ⦋d₂⦌) (x.restrict θ.unop).toSubdivision =
      (SubdivisionCollapseQuotient.mk n).app (op ⦋d₂⦌)
        ((SimplexCategory.sd.obj ⦋n⦌).map θ x.toSubdivision)
    apply SubdivisionCollapseQuotient.mk_eq_iff.mpr
    refine ⟨x.maxAt (θ.unop.toOrderHom 0), fun j ↦ ?_⟩
    have hm1 : ULift.up.{u} (x.maxAt (θ.unop.toOrderHom 0)) ∈
        ((x.restrict θ.unop).toSubdivision.{u}.obj j).finset :=
      ((x.restrict θ.unop).mem_toSubdivision_iff j _).2 ((x.restrict θ.unop).cut_mem j)
    have hm2 : ULift.up.{u} (x.maxAt (θ.unop.toOrderHom 0)) ∈
        (((SimplexCategory.sd.obj ⦋n⦌).map θ x.toSubdivision.{u}).obj j).finset :=
      (x.mem_toSubdivision_iff (θ.unop.toOrderHom j) _).2
        (x.flag_mono (θ.unop.toOrderHom.monotone (Fin.zero_le j)) (x.maxAt_mem _))
    refine ⟨hm1, hm2, fun k hk ↦ ?_⟩
    rw [(x.restrict θ.unop).mem_toSubdivision_iff j k]
    change k ∈ (x.flag (θ.unop.toOrderHom j)).filter (x.maxAt (θ.unop.toOrderHom 0) ≤ ·) ↔
      ULift.up.{u} k ∈ (x.toSubdivision.{u}.obj (θ.unop.toOrderHom j)).finset
    rw [x.mem_toSubdivision_iff (θ.unop.toOrderHom j) k, Finset.mem_filter]
    exact ⟨And.left, fun h ↦ ⟨h, hk.le⟩⟩

/-- Canonical inclusion `nerve (ReversedInterval n q) ⟶ Δ[n]` forgetting the lower bound `q ≤ ·`. -/
@[expose]
def reversedIntervalToStdSimplex (n : ℕ) (q : Fin (n + 1)) :
    nerve (ReversedInterval.{u} n q) ⟶ (Δ[n] : SSet.{u}) where
  app d := ↾fun a ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun := fun i ↦ (a.obj i).down.val
      monotone' := fun _ _ h ↦ reversedInterval_le_of_hom (a.map (homOfLE h)) })
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    apply stdSimplex.ext
    intro j
    rfl

private theorem reversedIntervalToStdSimplex_apply {n d : ℕ} {q : Fin (n + 1)}
    (a : (nerve (ReversedInterval.{u} n q)) _⦋d⦌) (j : Fin (d + 1)) :
    ((reversedIntervalToStdSimplex.{u} n q).app (op ⦋d⦌) a) j = (a.obj j).down.val := rfl

/-- The square comparing `normalizedQuotientProjection n q` with Shared's
`subdivisionQuotientProjection.app ⦋n⦌` commutes. -/
theorem normalizedQuotientToSubdivision_comm (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotientToSubdivision.{u} n q ≫ subdivisionQuotientProjection.{u}.app ⦋n⦌ =
      normalizedQuotientProjection.{u} n q ≫ reversedIntervalToStdSimplex.{u} n q := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro j
  change ((subdivisionLastVertex.app ⦋n⦌).app (op ⦋d⦌) z.down.toSubdivision) j =
    z.down.maxAt j
  rw [subdivisionLastVertex_apply]
  exact congrArg ULift.down (z.down.subdivisionMaximum_toSubdivision j)

/-- Normalize any `d`-simplex of `sd Δ[n]` into a `NormalizedFlag n d 0` by cutting at its first
maximum `m = max (c_0)`. -/
private def normalizeSubdivisionFlag0 {n d : ℕ} (c : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) :
    NormalizedFlag n d 0 :=
  let s : Fin (d + 1) → PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
    fun j ↦ c.obj j
  { cut := (subdivisionMaximum n (s 0)).down
    le_cut := Fin.zero_le _
    flag := fun j ↦ ((s j).finset.image ULift.down).filter ((subdivisionMaximum n (s 0)).down ≤ ·)
    flag_zero := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨b⟩, hb, rfl⟩, hge⟩
        exact le_antisymm ((s 0).finset.le_max' (ULift.up b) hb) hge
      · rintro rfl
        exact ⟨⟨subdivisionMaximum n (s 0), (s 0).finset.max'_mem (s 0).nonempty, rfl⟩, le_rfl⟩
    flag_mono := fun i j hij a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_image] at ha ⊢
      rcases ha with ⟨⟨b, hb, rfl⟩, hge⟩
      exact ⟨⟨b, (PartialOrder.NonemptyFiniteChains.le_iff (s i) (s j)).mp
        (c.map (homOfLE hij)).le hb, rfl⟩, hge⟩
    cut_le_mem := fun _ _ ha ↦ (Finset.mem_filter.mp ha).2 }

private theorem normalizeSubdivisionFlag0_eq_of_collapse {n d : ℕ} {i : Fin (n + 1)}
    {c₁ c₂ : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌} (h : SubdivisionCollapse i c₁ c₂) :
    normalizeSubdivisionFlag0 c₁ = normalizeSubdivisionFlag0 c₂ := by
  let s₁ : Fin (d + 1) → PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
    fun j ↦ c₁.obj j
  let s₂ : Fin (d + 1) → PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
    fun j ↦ c₂.obj j
  have hm : subdivisionMaximum n (s₁ 0) = subdivisionMaximum n (s₂ 0) :=
    congrArg ULift.up (congrArg (fun z : (Δ[n] : SSet.{u}) _⦋d⦌ ↦ z 0) h.lastVertex_eq)
  have him : i ≤ (subdivisionMaximum n (s₁ 0)).down :=
    (s₁ 0).finset.le_max' (ULift.up i) (h 0).1
  apply NormalizedFlag.ext
  · exact congrArg ULift.down hm
  · funext j
    change ((s₁ j).finset.image ULift.down).filter ((subdivisionMaximum n (s₁ 0)).down ≤ ·) =
      ((s₂ j).finset.image ULift.down).filter ((subdivisionMaximum n (s₂ 0)).down ≤ ·)
    rw [hm]
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨b⟩, hb, rfl⟩, hge⟩
      refine ⟨⟨ULift.up b, ?_, rfl⟩, hge⟩
      rcases eq_or_lt_of_le hge with heq | hlt
      · have heq' : ULift.up b = subdivisionMaximum n (s₂ 0) := ULift.ext heq.symm
        rw [heq']
        exact (PartialOrder.NonemptyFiniteChains.le_iff (s₂ 0) (s₂ j)).mp
          (c₂.map (homOfLE (Fin.zero_le j))).le ((s₂ 0).finset.max'_mem (s₂ 0).nonempty)
      · exact ((h j).2.2 b (lt_of_le_of_lt (hm ▸ him) hlt)).1 hb
    · rintro ⟨⟨⟨b⟩, hb, rfl⟩, hge⟩
      refine ⟨⟨ULift.up b, ?_, rfl⟩, hge⟩
      rcases eq_or_lt_of_le hge with heq | hlt
      · have heq' : ULift.up b = subdivisionMaximum n (s₁ 0) :=
          (ULift.ext heq.symm).trans hm.symm
        rw [heq']
        exact (PartialOrder.NonemptyFiniteChains.le_iff (s₁ 0) (s₁ j)).mp
          (c₁.map (homOfLE (Fin.zero_le j))).le ((s₁ 0).finset.max'_mem (s₁ 0).nonempty)
      · exact ((h j).2.2 b (lt_of_le_of_lt (hm ▸ him) hlt)).2 hb

private theorem normalizeSubdivisionFlag0_toSubdivision {n d : ℕ}
    (x : NormalizedFlag n d 0) :
    normalizeSubdivisionFlag0 x.toSubdivision.{u} = x := by
  let s : Fin (d + 1) → PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
    fun j ↦ x.toSubdivision.{u}.obj j
  have hm0 : (subdivisionMaximum n (s 0)).down = x.cut := by
    rw [x.subdivisionMaximum_toSubdivision 0, x.maxAt_zero]
  apply NormalizedFlag.ext
  · exact hm0
  · funext j
    change ((s j).finset.image ULift.down).filter ((subdivisionMaximum n (s 0)).down ≤ ·) = x.flag j
    rw [hm0]
    ext a
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨b⟩, hb, rfl⟩, _⟩
      exact (x.mem_toSubdivision_iff j b).1 hb
    · intro ha
      exact ⟨⟨ULift.up a, (x.mem_toSubdivision_iff j a).2 ha, rfl⟩, x.cut_le_mem j a ha⟩

private theorem toSubdivision_normalizeSubdivisionFlag0_collapse {n d : ℕ}
    (c : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) :
    SubdivisionCollapse (subdivisionMaximum n (c.obj 0)).down
      (normalizeSubdivisionFlag0 c).toSubdivision.{u} c := by
  intro j
  let s : Fin (d + 1) → PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) :=
    fun k ↦ c.obj k
  let x := normalizeSubdivisionFlag0 c
  let m := (subdivisionMaximum n (s 0)).down
  have hm1 : ULift.up.{u} m ∈ (x.toSubdivision.{u}.obj j).finset :=
    (x.mem_toSubdivision_iff j m).2 (x.cut_mem j)
  have hm2 : ULift.up.{u} m ∈ (s j).finset :=
    (PartialOrder.NonemptyFiniteChains.le_iff (s 0) (s j)).mp
      (c.map (homOfLE (Fin.zero_le j))).le ((s 0).finset.max'_mem (s 0).nonempty)
  refine ⟨hm1, hm2, fun k hk ↦ ?_⟩
  rw [x.mem_toSubdivision_iff j k]
  change k ∈ ((s j).finset.image ULift.down).filter (m ≤ ·) ↔ ULift.up.{u} k ∈ (s j).finset
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨b⟩, hb, rfl⟩, _⟩; exact hb
  · intro hk'; exact ⟨⟨ULift.up k, hk', rfl⟩, hk.le⟩

/-- Inverse to `normalizedQuotientToSubdivision n 0`, descending `normalizeSubdivisionFlag0`
through the collapse quotient. -/
private def subdivisionToNormalizedQuotientZero (n : ℕ) :
    subdivisionCollapseQuotient.{u}.obj ⦋n⦌ ⟶ normalizedQuotient.{u} n 0 :=
  SubdivisionCollapseQuotient.desc
    { app := fun _ ↦ ↾fun c ↦ ⟨normalizeSubdivisionFlag0 c⟩
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext
        intro c
        rcases d₁ with ⟨⟨d₁⟩⟩; rcases d₂ with ⟨⟨d₂⟩⟩
        apply congrArg ULift.up
        have hcol := (toSubdivision_normalizeSubdivisionFlag0_collapse c).restrict θ.unop
        have h1 := normalizeSubdivisionFlag0_eq_of_collapse hcol
        have h2 : normalizeSubdivisionFlag0
            (((SimplexCategory.sd.obj ⦋n⦌).map θ (normalizeSubdivisionFlag0 c).toSubdivision.{u})) =
            (normalizeSubdivisionFlag0 c).restrict θ.unop := by
          let y := normalizeSubdivisionFlag0 c
          have hcol' : SubdivisionCollapse (y.maxAt (θ.unop.toOrderHom 0))
              (y.restrict θ.unop).toSubdivision.{u}
              ((SimplexCategory.sd.obj ⦋n⦌).map θ y.toSubdivision.{u}) := by
            intro j
            refine ⟨((y.restrict θ.unop).mem_toSubdivision_iff j _).2 ((y.restrict θ.unop).cut_mem j),
              (y.mem_toSubdivision_iff (θ.unop.toOrderHom j) _).2
                (y.flag_mono (θ.unop.toOrderHom.monotone (Fin.zero_le j)) (y.maxAt_mem _)),
              fun k hk ↦ ?_⟩
            rw [(y.restrict θ.unop).mem_toSubdivision_iff j k]
            change k ∈ (y.flag (θ.unop.toOrderHom j)).filter (y.maxAt (θ.unop.toOrderHom 0) ≤ ·) ↔
              ULift.up.{u} k ∈ (y.toSubdivision.{u}.obj (θ.unop.toOrderHom j)).finset
            rw [y.mem_toSubdivision_iff (θ.unop.toOrderHom j) k, Finset.mem_filter]
            exact ⟨And.left, fun h ↦ ⟨h, hk.le⟩⟩
          exact (normalizeSubdivisionFlag0_eq_of_collapse hcol').symm.trans
            (normalizeSubdivisionFlag0_toSubdivision (y.restrict θ.unop))
        exact h1.symm.trans h2 }
    (fun _ _ _ _ h ↦ congrArg ULift.up (normalizeSubdivisionFlag0_eq_of_collapse h))

/-- **Canonical isomorphism `normalizedQuotient n 0 ≅ Q^n`**: at `q = 0`, the normalized-flag
quotient is literally isomorphic to Shared's `subdivisionCollapseQuotient.obj ⦋n⦌`. -/
def normalizedQuotientZeroIsoSubdivision (n : ℕ) :
    normalizedQuotient.{u} n 0 ≅ subdivisionCollapseQuotient.{u}.obj ⦋n⦌ where
  hom := normalizedQuotientToSubdivision.{u} n 0
  inv := subdivisionToNormalizedQuotientZero.{u} n
  hom_inv_id := by
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    exact congrArg ULift.up (normalizeSubdivisionFlag0_toSubdivision z.down)
  inv_hom_id := by
    apply (cancel_epi (subdivisionCollapseQuotientMap.{u}.app ⦋n⦌)).1
    rw [Category.comp_id, ← Category.assoc]
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro c
    exact SubdivisionCollapseQuotient.mk_eq_iff.mpr
      ⟨(subdivisionMaximum n (c.obj 0)).down, toSubdivision_normalizeSubdivisionFlag0_collapse c⟩

@[simp]
theorem normalizedQuotientZeroIsoSubdivision_hom (n : ℕ) :
    (normalizedQuotientZeroIsoSubdivision.{u} n).hom = normalizedQuotientToSubdivision.{u} n 0 := by
  rfl

instance isIso_normalizedQuotientToSubdivision_zero (n : ℕ) :
    IsIso (normalizedQuotientToSubdivision.{u} n 0) := by
  rw [← normalizedQuotientZeroIsoSubdivision_hom]
  infer_instance

/-- **Simplicial pullback square for `normalizedQuotient n q` inside `Q^n`**: `normalizedQuotient n q`
is literally the pullback of Shared's `subdivisionQuotientProjection.app ⦋n⦌ : Q^n ⟶ Δ[n]` along
the upper-interval inclusion `nerve (ReversedInterval n q) ⟶ Δ[n]`. -/
theorem isPullback_normalizedQuotientToSubdivision (n : ℕ) (q : Fin (n + 1)) :
    IsPullback (normalizedQuotientToSubdivision.{u} n q)
      (normalizedQuotientProjection.{u} n q)
      (subdivisionQuotientProjection.{u}.app ⦋n⦌)
      (reversedIntervalToStdSimplex.{u} n q) := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (normalizedQuotientToSubdivision.{u} n q)
    (normalizedQuotientProjection.{u} n q) (normalizedQuotientToSubdivision_comm.{u} n q)) ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ _ ↦ ?_)
  · refine
      { app := fun d ↦ ↾fun z ↦
          let x0 := ((normalizedQuotientZeroIsoSubdivision.{u} n).inv.app d (s.fst.app d z)).down
          have hcut : q ≤ x0.cut := by
            rcases d with ⟨⟨d⟩⟩
            have hcomm := congrArg (fun f : s.pt ⟶ (Δ[n] : SSet.{u}) ↦ (f.app (op ⦋d⦌) z) 0) s.condition
            have hproj := congrArg (fun f : normalizedQuotient.{u} n 0 ⟶ (Δ[n] : SSet.{u}) ↦
              (f.app (op ⦋d⦌) ⟨x0⟩) 0) (normalizedQuotientToSubdivision_comm.{u} n 0)
            have hid : (normalizedQuotientToSubdivision.{u} n 0).app (op ⦋d⦌) ⟨x0⟩ =
                s.fst.app (op ⦋d⦌) z := by
              rw [← normalizedQuotientZeroIsoSubdivision_hom]
              exact ConcreteCategory.congr_hom (NatTrans.congr_app
                (normalizedQuotientZeroIsoSubdivision.{u} n).inv_hom_id (op ⦋d⦌)) (s.fst.app (op ⦋d⦌) z)
            have hx0 : x0.cut = ((s.snd.app (op ⦋d⦌) z).obj 0).down.val := by
              change ((subdivisionQuotientProjection.{u}.app ⦋n⦌).app (op ⦋d⦌)
                ((normalizedQuotientToSubdivision.{u} n 0).app (op ⦋d⦌) ⟨x0⟩)) 0 =
                x0.maxAt 0 at hproj
              rw [hid, NormalizedFlag.maxAt_zero] at hproj
              exact hproj.symm.trans hcomm
            rw [hx0]
            exact ((s.snd.app (op ⦋d⦌) z).obj 0).down.property
          ⟨{ cut := x0.cut
             le_cut := hcut
             flag := x0.flag
             flag_zero := x0.flag_zero
             flag_mono := x0.flag_mono
             cut_le_mem := x0.cut_le_mem }⟩
        naturality := fun d₁ d₂ θ ↦ by
          apply ConcreteCategory.hom_ext
          intro z
          apply congrArg ULift.up
          have hnat := (s.fst ≫ (normalizedQuotientZeroIsoSubdivision.{u} n).inv).naturality_apply θ z
          have hcut : ((normalizedQuotientZeroIsoSubdivision.{u} n).inv.app d₂
              (s.fst.app d₂ (s.pt.map θ z))).down.cut =
              (((normalizedQuotientZeroIsoSubdivision.{u} n).inv.app d₁
                (s.fst.app d₁ z)).down.restrict θ.unop).cut :=
            congrArg (fun u : ULift.{u} (NormalizedFlag n d₂.unop.len 0) ↦ u.down.cut) hnat
          have hflag : ((normalizedQuotientZeroIsoSubdivision.{u} n).inv.app d₂
              (s.fst.app d₂ (s.pt.map θ z))).down.flag =
              (((normalizedQuotientZeroIsoSubdivision.{u} n).inv.app d₁
                (s.fst.app d₁ z)).down.restrict θ.unop).flag :=
            congrArg (fun u : ULift.{u} (NormalizedFlag n d₂.unop.len 0) ↦ u.down.flag) hnat
          exact NormalizedFlag.ext hcut hflag }
  · apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (normalizedQuotientZeroIsoSubdivision.{u} n).inv_hom_id (op ⦋d⦌)) (s.fst.app (op ⦋d⦌) z)
  · apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply Subtype.ext
    let x0 := ((normalizedQuotientZeroIsoSubdivision.{u} n).inv.app (op ⦋d⦌)
      (s.fst.app (op ⦋d⦌) z)).down
    have hcomm := congrArg (fun f : s.pt ⟶ (Δ[n] : SSet.{u}) ↦ (f.app (op ⦋d⦌) z) j) s.condition
    have hproj := congrArg (fun f : normalizedQuotient.{u} n 0 ⟶ (Δ[n] : SSet.{u}) ↦
      (f.app (op ⦋d⦌) ⟨x0⟩) j) (normalizedQuotientToSubdivision_comm.{u} n 0)
    have hid : (normalizedQuotientToSubdivision.{u} n 0).app (op ⦋d⦌) ⟨x0⟩ =
        s.fst.app (op ⦋d⦌) z := by
      rw [← normalizedQuotientZeroIsoSubdivision_hom]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (normalizedQuotientZeroIsoSubdivision.{u} n).inv_hom_id (op ⦋d⦌)) (s.fst.app (op ⦋d⦌) z)
    change x0.maxAt j = ((s.snd.app (op ⦋d⦌) z).obj j).down.val
    change ((subdivisionQuotientProjection.{u}.app ⦋n⦌).app (op ⦋d⦌)
      ((normalizedQuotientToSubdivision.{u} n 0).app (op ⦋d⦌) ⟨x0⟩)) j =
      x0.maxAt j at hproj
    rw [hid] at hproj
    exact hproj.symm.trans hcomm
  · apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    have hw : normalizedQuotientWeaken.{u} (Fin.zero_le q) ≫
        (normalizedQuotientZeroIsoSubdivision.{u} n).hom =
        normalizedQuotientToSubdivision.{u} n q := by
      rw [normalizedQuotientZeroIsoSubdivision_hom]
      apply SSet.hom_ext
      intro d'
      apply ConcreteCategory.hom_ext
      intro x'
      rfl
    have hm' : m ≫ normalizedQuotientWeaken.{u} (Fin.zero_le q) =
        s.fst ≫ (normalizedQuotientZeroIsoSubdivision.{u} n).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, hw]
      exact hm₁
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hm' (op ⦋d⦌)) z
    apply congrArg ULift.up
    exact NormalizedFlag.ext
      (congrArg (fun u : ULift.{u} (NormalizedFlag n d 0) ↦ u.down.cut) h)
      (congrArg (fun u : ULift.{u} (NormalizedFlag n d 0) ↦ u.down.flag) h)

/-- `normalizedQuotientToSubdivision n q` is surjective on vertices iff `q = 0`. -/
theorem surjective_vertices_normalizedQuotientToSubdivision_iff (n : ℕ) (q : Fin (n + 1)) :
    Function.Surjective ((normalizedQuotientToSubdivision.{u} n q).app (op ⦋0⦌)) ↔ q = 0 := by
  constructor
  · intro hsurj
    let v0 : (normalizedQuotient.{u} n 0) _⦋0⦌ :=
      ⟨{ cut := 0
         le_cut := le_rfl
         flag := fun _ ↦ {0}
         flag_zero := rfl
         flag_mono := fun _ _ _ ↦ Finset.Subset.rfl
         cut_le_mem := fun _ _ hx ↦ le_of_eq (Finset.mem_singleton.mp hx).symm }⟩
    obtain ⟨z, hz⟩ := hsurj ((normalizedQuotientToSubdivision.{u} n 0).app (op ⦋0⦌) v0)
    have hproj := congrArg (fun y ↦ ((subdivisionQuotientProjection.{u}.app ⦋n⦌).app (op ⦋0⦌) y) 0) hz
    have hL := congrArg (fun f : normalizedQuotient.{u} n q ⟶ (Δ[n] : SSet.{u}) ↦
      (f.app (op ⦋0⦌) z) 0) (normalizedQuotientToSubdivision_comm.{u} n q)
    have hR := congrArg (fun f : normalizedQuotient.{u} n 0 ⟶ (Δ[n] : SSet.{u}) ↦
      (f.app (op ⦋0⦌) v0) 0) (normalizedQuotientToSubdivision_comm.{u} n 0)
    have hcut : z.down.cut = 0 := by
      have h1 : z.down.maxAt 0 = v0.down.maxAt 0 := hL.symm.trans (hproj.trans hR)
      simpa only [NormalizedFlag.maxAt_zero] using h1
    exact le_antisymm (hcut ▸ z.down.le_cut) (Fin.zero_le q)
  · rintro rfl
    exact (ConcreteCategory.bijective_of_isIso
      ((normalizedQuotientToSubdivision.{u} n 0).app (op ⦋0⦌))).surjective

/-- `normalizedQuotientToSubdivision n q` is an epimorphism iff `q = 0`. -/
theorem epi_normalizedQuotientToSubdivision_iff (n : ℕ) (q : Fin (n + 1)) :
    Epi (normalizedQuotientToSubdivision.{u} n q) ↔ q = 0 := by
  constructor
  · intro _
    exact (surjective_vertices_normalizedQuotientToSubdivision_iff.{u} n q).1
      ((epi_iff_surjective _).1 inferInstance)
  · rintro rfl
    infer_instance

/-- `normalizedQuotientToSubdivision n q` is an isomorphism iff `q = 0`. -/
theorem isIso_normalizedQuotientToSubdivision_iff (n : ℕ) (q : Fin (n + 1)) :
    IsIso (normalizedQuotientToSubdivision.{u} n q) ↔ q = 0 := by
  constructor
  · intro _
    exact (epi_normalizedQuotientToSubdivision_iff.{u} n q).1 inferInstance
  · rintro rfl
    infer_instance

/-- **Pullback compatibility of the section**: `normalizedQuotientSection n q` maps to Shared's
`SubdivisionCollapseQuotient.sectionMap n` (using the common first maximum `a_0` as collapse
coordinate). -/
theorem normalizedQuotientSection_comp_toSubdivision (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotientSection.{u} n q ≫ normalizedQuotientToSubdivision.{u} n q =
      reversedIntervalToStdSimplex.{u} n q ≫ SubdivisionCollapseQuotient.sectionMap.{u} n := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let a' : ComposableArrows (ReversedInterval.{u} n q) d := a
  change (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌) (sectionFlag a').toSubdivision =
    (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌)
      ((SubdivisionCollapseQuotient.lastVertexSection n).app (op ⦋d⦌)
        ((reversedIntervalToStdSimplex.{u} n q).app (op ⦋d⦌) a'))
  apply SubdivisionCollapseQuotient.mk_eq_iff.mpr
  refine ⟨(a'.obj 0).down.val, fun j ↦ ?_⟩
  have h0j : (a'.obj 0).down.val ≤ (a'.obj j).down.val :=
    reversedInterval_le_of_hom (a'.map (homOfLE (Fin.zero_le j)))
  have hL : ULift.up.{u} (a'.obj 0).down.val ∈ ((sectionFlag a').toSubdivision.{u}.obj j).finset :=
    ((sectionFlag a').mem_toSubdivision_iff j _).2 (Finset.mem_Icc.mpr ⟨le_rfl, h0j⟩)
  have hR : ULift.up.{u} (a'.obj 0).down.val ∈
      (((SubdivisionCollapseQuotient.lastVertexSection n).app (op ⦋d⦌)
        ((reversedIntervalToStdSimplex.{u} n q).app (op ⦋d⦌) a')).obj j).finset :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0j⟩
  refine ⟨hL, hR, fun k hk ↦ ?_⟩
  rw [(sectionFlag a').mem_toSubdivision_iff j k]
  change k ∈ Finset.Icc (a'.obj 0).down.val (a'.obj j).down.val ↔
    ULift.up.{u} k ∈ Finset.univ.filter (· ≤ ULift.up.{u} (a'.obj j).down.val)
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hle ↦ ⟨hk.le, hle⟩⟩

/-- **Pullback compatibility of the deformation cylinder**: `normalizedQuotientHomotopy n q` maps
to Shared's `SubdivisionCollapseQuotient.deformation n` (using the common first maximum `x.cut` as
collapse coordinate). -/
theorem normalizedQuotientHomotopy_comp_toSubdivision (n : ℕ) (q : Fin (n + 1)) :
    normalizedQuotientHomotopy.{u} n q ≫ normalizedQuotientToSubdivision.{u} n q =
      (normalizedQuotientToSubdivision.{u} n q ▷ (Δ[1] : SSet.{u})) ≫
        SubdivisionCollapseQuotient.deformation.{u} n := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x⟩, ε₀⟩
  let ε : Fin (d + 1) →o Fin 2 := (stdSimplex.objEquiv ε₀).toOrderHom
  change (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌) (homotopyFlag x ε).toSubdivision =
    (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌)
      (SubdivisionCollapseQuotient.enlarge x.toSubdivision ε₀)
  apply SubdivisionCollapseQuotient.mk_eq_iff.mpr
  refine ⟨x.cut, fun j ↦ ?_⟩
  have hL : ULift.up.{u} x.cut ∈ ((homotopyFlag x ε).toSubdivision.{u}.obj j).finset :=
    ((homotopyFlag x ε).mem_toSubdivision_iff j x.cut).2 ((homotopyFlag x ε).cut_mem j)
  have hmax : subdivisionMaximum n (x.toSubdivision.{u}.obj j) = ULift.up (x.maxAt j) :=
    x.subdivisionMaximum_toSubdivision j
  by_cases hj : ε j = 0
  · have hR : ULift.up.{u} x.cut ∈
        ((SubdivisionCollapseQuotient.enlarge x.toSubdivision.{u} ε₀).obj j).finset := by
      change ULift.up.{u} x.cut ∈ (SubdivisionCollapseQuotient.enlargeSet (x.toSubdivision.{u}.obj j)
        (ε j)).finset
      simp only [SubdivisionCollapseQuotient.enlargeSet, hj, ↓reduceIte]
      exact (x.mem_toSubdivision_iff j x.cut).2 (x.cut_mem j)
    refine ⟨hL, hR, fun k _ ↦ ?_⟩
    rw [(homotopyFlag x ε).mem_toSubdivision_iff j k]
    change k ∈ (if ε j = 0 then x.flag j else Finset.Icc x.cut (x.maxAt j)) ↔
      ULift.up.{u} k ∈ (SubdivisionCollapseQuotient.enlargeSet (x.toSubdivision.{u}.obj j) (ε j)).finset
    simp only [SubdivisionCollapseQuotient.enlargeSet, hj, ↓reduceIte]
    exact (x.mem_toSubdivision_iff j k).symm
  · have hR : ULift.up.{u} x.cut ∈
        ((SubdivisionCollapseQuotient.enlarge x.toSubdivision.{u} ε₀).obj j).finset := by
      change ULift.up.{u} x.cut ∈ (SubdivisionCollapseQuotient.enlargeSet (x.toSubdivision.{u}.obj j)
        (ε j)).finset
      simp only [SubdivisionCollapseQuotient.enlargeSet, hj, ↓reduceIte, hmax,
        SubdivisionCollapseQuotient.initialSegment]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.cut_le_maxAt j⟩
    refine ⟨hL, hR, fun k hk ↦ ?_⟩
    rw [(homotopyFlag x ε).mem_toSubdivision_iff j k]
    change k ∈ (if ε j = 0 then x.flag j else Finset.Icc x.cut (x.maxAt j)) ↔
      ULift.up.{u} k ∈ (SubdivisionCollapseQuotient.enlargeSet (x.toSubdivision.{u}.obj j) (ε j)).finset
    simp only [SubdivisionCollapseQuotient.enlargeSet, hj, ↓reduceIte, hmax]
    change k ∈ Finset.Icc x.cut (x.maxAt j) ↔
      ULift.up.{u} k ∈ Finset.univ.filter (· ≤ ULift.up.{u} (x.maxAt j))
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hle ↦ ⟨hk.le, hle⟩⟩

/-- **Comparison with `MixedPathQuotient`**: normalizing a mixed path and passing to `Q^n` is
literally `MixedPathQuotient.toQuotient i.rev`, using the common first maximum as the collapse
coordinate. -/
theorem normalizeMixedPath_comp_toSubdivision {n : ℕ} (i : Fin (n + 1)) :
    normalizeMixedPath.{u} i ≫ normalizedQuotientToSubdivision.{u} n i.rev =
      MixedPathQuotient.toQuotient.{u} i.rev := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro w
  change (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌) (normalizeMixedFlag w).toSubdivision =
    (SubdivisionCollapseQuotient.mk n).app (op ⦋d⦌)
      ((MixedPathQuotient.chain i.rev).app (op ⦋d⦌) w)
  apply SubdivisionCollapseQuotient.mk_eq_iff.mpr
  let m := (normalizeMixedFlag w).cut
  refine ⟨m, fun j ↦ ?_⟩
  have hm1 : ULift.up.{u} m ∈ ((normalizeMixedFlag w).toSubdivision.{u}.obj j).finset :=
    ((normalizeMixedFlag w).mem_toSubdivision_iff j m).2 ((normalizeMixedFlag w).cut_mem j)
  have hm0 : m ∈ mixedPathOldLabels (w.obj 0) :=
    Finset.max'_mem (mixedPathOldLabels (w.obj 0)) (mixedPathOldLabels_nonempty (w.obj 0))
  have hm2 : ULift.up.{u} m ∈ (pathPrefix (w.obj j)).finset :=
    (mem_prefix (w.obj j) m).2
      ((w.map (homOfLE (Fin.zero_le j))).hom.down.down ((mem_mixedPathOldLabels (w.obj 0) m).1 hm0))
  refine ⟨hm1, hm2, fun k hk ↦ ?_⟩
  rw [(normalizeMixedFlag w).mem_toSubdivision_iff j k]
  change k ∈ (mixedPathOldLabels (w.obj j)).filter (m ≤ ·) ↔
    ULift.up.{u} k ∈ (pathPrefix (w.obj j)).finset
  rw [Finset.mem_filter, mem_mixedPathOldLabels, mem_prefix]
  exact ⟨And.left, fun h ↦ ⟨h, hk.le⟩⟩

section FiniteLinearOrderSubdivision

variable {n : ℕ} {P : Type u} [LinearOrder P] (e : P ≃o Fin (n + 1))

/-- The comparison map `j_p : St_φ(N(P)ᵒᵖ)(op p) ⟶ Q^n` into Shared's
`SubdivisionCollapseQuotient`, defined via `finiteOrdinalStraighteningValueIso e p` followed by
taking the normalized flag's class in `Q^n`. -/
@[expose]
def finiteOrdinalStraighteningToSubdivision (p : P) :
    (finiteOrdinalStraightening (P := P)).value (op p) ⟶
      subdivisionCollapseQuotient.{u}.obj ⦋n⦌ :=
  (finiteOrdinalStraighteningValueIso e p).hom ≫
    normalizedQuotientToSubdivision.{u} n (e p).rev

/-- The inclusion of the opposite left-adjoint value `𝔉_{N(P)}(P)(p)ᵒᵖ` into `Δ[n]` induced by
`leftAdjointValueOpIsoReversedInterval e p` and `reversedIntervalToStdSimplex n (e p).rev`. -/
@[expose]
def finiteOrdinalBaseToStdSimplex (p : P) :
    ((leftAdjointObj (finiteOrdinalOver (P := P))).obj p).op ⟶ (Δ[n] : SSet.{u}) :=
  (leftAdjointValueOpIsoReversedInterval e p).hom ≫
    reversedIntervalToStdSimplex.{u} n (e p).rev

/-- `finiteOrdinalBaseToStdSimplex e p` agrees with forgetting to `N(P)ᵒᵖ` via
`leftAdjointValueToInput`, translating along `finiteOrdinalSimplexIso e`, and reversing `Δ[n]`. -/
theorem finiteOrdinalBaseToStdSimplex_eq_toInput (p : P) :
    finiteOrdinalBaseToStdSimplex e p =
      opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) p) ≫
        opFunctor.map (finiteOrdinalSimplexIso e).inv ≫ (stdSimplex.opIso ⦋n⦌).hom := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply stdSimplex.ext
  intro j
  let y : (nerve (Over p)).op _⦋d⦌ :=
    (opFunctor.map (leftAdjointIdentityIso.hom.app p)).app (op ⦋d⦌) s
  let t : ComposableArrows (Over p)ᵒᵖ d := (nerveOpIso (Over p)).inv.app (op ⦋d⦌) y
  have hty : (nerveOpIso (Over p)).hom.app (op ⦋d⦌) t = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (nerveOpIso (Over p)).inv_hom_id (op ⦋d⦌)) y
  have hobj_rev : (t.obj j).unop = (opObjEquiv y).obj j.rev := by
    have h := nerveOpIso_hom_app_obj (Over p) t j.rev
    rw [hty, Fin.rev_rev] at h
    exact h.symm
  have hleft : ((opObjEquiv y).obj j.rev).left =
      (opObjEquiv ((opFunctor.map (leftAdjointValueToInput (finiteOrdinalOver (P := P)) p)).app
        (op ⦋d⦌) s)).obj j.rev := by
    have hpb : leftAdjointValueToInput (finiteOrdinalOver (P := P)) p =
        leftAdjointIdentityIso.hom.app p ≫ nerveMap (Over.forget p) :=
      (Category.comp_id _).symm.trans (isPullback_leftAdjointValue (finiteOrdinalOver (P := P)) p).w
    exact (congrArg (fun f : (leftAdjointObj (finiteOrdinalOver (P := P))).obj p ⟶ nerve P ↦
      (f.app (op ⦋d⦌) (opObjEquiv s)).obj j.rev) hpb).symm
  change (e (t.obj j).unop.left).rev = _
  rw [hobj_rev, hleft]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Simplicial pullback square for `j_p` and the Book comparison `α_p`** (Hub `#4767`):
`St_φ(N(P)ᵒᵖ)(op p)` is the ordinary simplicial pullback of Shared's
`subdivisionQuotientProjection.app ⦋n⦌ : Q^n ⟶ Δ[n]` along `finiteOrdinalBaseToStdSimplex e p`. -/
theorem isPullback_finiteOrdinalStraighteningToSubdivision (p : P) :
    IsPullback (finiteOrdinalStraighteningToSubdivision e p)
      (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p))
      (subdivisionQuotientProjection.{u}.app ⦋n⦌)
      (finiteOrdinalBaseToStdSimplex e p) := by
  have hpb := isPullback_normalizedQuotientToSubdivision.{u} n (e p).rev
  let eA := finiteOrdinalStraighteningValueIso e p
  let eB := leftAdjointValueOpIsoReversedInterval e p
  have htop : IsPullback eA.hom
      (SimplicialPresheafDiagram.component
        ((relativeNerveStraighteningComparison P).app (finiteOrdinalOver (P := P))) (op p))
      (normalizedQuotientProjection.{u} n (e p).rev) eB.hom :=
    IsPullback.of_horiz_isIso ⟨(finiteOrdinalComparison_comm e p).symm⟩
  simpa only [finiteOrdinalStraighteningToSubdivision, finiteOrdinalBaseToStdSimplex] using
    htop.paste_horiz hpb

/-- `j_p : St_φ(N(P)ᵒᵖ)(op p) ⟶ Q^n` is surjective on vertices iff `(e p).rev = 0`
(i.e. `p` is the largest element of `P`). -/
theorem surjective_vertices_finiteOrdinalStraighteningToSubdivision_iff (p : P) :
    Function.Surjective ((finiteOrdinalStraighteningToSubdivision e p).app (op ⦋0⦌)) ↔
      (e p).rev = 0 := by
  rw [← surjective_vertices_normalizedQuotientToSubdivision_iff.{u} n (e p).rev]
  have hbij := ConcreteCategory.bijective_of_isIso
    ((finiteOrdinalStraighteningValueIso e p).hom.app (op ⦋0⦌))
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨(finiteOrdinalStraighteningValueIso e p).hom.app (op ⦋0⦌) x, hx⟩
  · intro h y
    obtain ⟨z, hz⟩ := h y
    obtain ⟨x, rfl⟩ := hbij.surjective z
    exact ⟨x, hz⟩

set_option backward.isDefEq.respectTransparency false in
/-- `j_p : St_φ(N(P)ᵒᵖ)(op p) ⟶ Q^n` is an epimorphism (reaches all of `Q^n`) iff `(e p).rev = 0`. -/
theorem epi_finiteOrdinalStraighteningToSubdivision_iff (p : P) :
    Epi (finiteOrdinalStraighteningToSubdivision e p) ↔ (e p).rev = 0 := by
  rw [← epi_normalizedQuotientToSubdivision_iff.{u} n (e p).rev]
  constructor
  · intro _
    have h : (finiteOrdinalStraighteningValueIso e p).inv ≫
        finiteOrdinalStraighteningToSubdivision e p =
        normalizedQuotientToSubdivision.{u} n (e p).rev := by
      rw [finiteOrdinalStraighteningToSubdivision, Iso.inv_hom_id_assoc]
    rw [← h]
    infer_instance
  · intro _
    rw [finiteOrdinalStraighteningToSubdivision]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- `j_p : St_φ(N(P)ᵒᵖ)(op p) ⟶ Q^n` is an isomorphism iff `(e p).rev = 0`. -/
theorem isIso_finiteOrdinalStraighteningToSubdivision_iff (p : P) :
    IsIso (finiteOrdinalStraighteningToSubdivision e p) ↔ (e p).rev = 0 := by
  rw [finiteOrdinalStraighteningToSubdivision, isIso_comp_left_iff]
  exact isIso_normalizedQuotientToSubdivision_iff.{u} n (e p).rev

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back Shared's section `SubdivisionCollapseQuotient.sectionMap n` along the pullback
square for `j_p` recovers `(finiteOrdinalComparisonDeformation e p).sectionMap`. -/
theorem finiteOrdinalComparisonDeformation_section_comp_toSubdivision (p : P) :
    (finiteOrdinalComparisonDeformation e p).sectionMap ≫
        finiteOrdinalStraighteningToSubdivision e p =
      finiteOrdinalBaseToStdSimplex e p ≫ SubdivisionCollapseQuotient.sectionMap.{u} n := by
  change ((leftAdjointValueOpIsoReversedInterval e p).hom ≫
        normalizedQuotientSection.{u} n (e p).rev ≫
        (finiteOrdinalStraighteningValueIso e p).inv) ≫
      ((finiteOrdinalStraighteningValueIso e p).hom ≫
        normalizedQuotientToSubdivision.{u} n (e p).rev) = _
  rw [Category.assoc, Category.assoc, ← Category.assoc (finiteOrdinalStraighteningValueIso e p).inv,
    Iso.inv_hom_id, Category.id_comp, normalizedQuotientSection_comp_toSubdivision,
    ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back Shared's cylinder `SubdivisionCollapseQuotient.deformation n` along the pullback
square for `j_p` recovers `(finiteOrdinalComparisonDeformation e p).homotopy`. -/
theorem finiteOrdinalComparisonDeformation_homotopy_comp_toSubdivision (p : P) :
    (finiteOrdinalComparisonDeformation e p).homotopy ≫
        finiteOrdinalStraighteningToSubdivision e p =
      (finiteOrdinalStraighteningToSubdivision e p ▷ (Δ[1] : SSet.{u})) ≫
        SubdivisionCollapseQuotient.deformation.{u} n := by
  change (((finiteOrdinalStraighteningValueIso e p).hom ▷ (Δ[1] : SSet.{u})) ≫
        normalizedQuotientHomotopy.{u} n (e p).rev ≫
        (finiteOrdinalStraighteningValueIso e p).inv) ≫
      ((finiteOrdinalStraighteningValueIso e p).hom ≫
        normalizedQuotientToSubdivision.{u} n (e p).rev) = _
  rw [Category.assoc, Category.assoc, ← Category.assoc (finiteOrdinalStraighteningValueIso e p).inv,
    Iso.inv_hom_id, Category.id_comp, normalizedQuotientHomotopy_comp_toSubdivision,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem straighteningSimplexValue_eq_localSimplexValue (i : Fin (n + 1)) :
    straighteningSimplexValue (finiteOrdinalOver (P := P)) (finiteOrdinalIdSimplex e) i =
      localSimplexValue e i := by
  have hcone : straighteningSimplexCone (finiteOrdinalOver (P := P)) (finiteOrdinalIdSimplex e) =
      localCone e := rfl
  exact homMap_congr_functor hcone _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Universal simplex generator comparison with `MixedPathQuotient`**: on the universal simplex
`finiteOrdinalIdSimplex e` of `N(P)`, postcomposing `straighteningSimplexValue` with `j_{e⁻¹(i)}`
equals Shared's `MixedPathQuotient.toQuotient i.rev`. -/
theorem straighteningSimplexValue_comp_toSubdivision (i : Fin (n + 1)) :
    straighteningSimplexValue (finiteOrdinalOver (P := P)) (finiteOrdinalIdSimplex e) i ≫
        finiteOrdinalStraighteningToSubdivision e (e.symm i) =
      MixedPathQuotient.toQuotient.{u} i.rev := by
  rw [straighteningSimplexValue_eq_localSimplexValue e i, finiteOrdinalStraighteningToSubdivision,
    ← Category.assoc]
  have h1 := toNormalDiagram_on_localSimplexValue e i
  change localSimplexValue e i ≫ (finiteOrdinalStraighteningValueIso e (e.symm i)).hom = _ at h1
  rw [h1, Category.assoc]
  have htr : ∀ {q : Fin (n + 1)} (hq : i.rev = q),
      eqToHom (congrArg (fun k : Fin (n + 1) ↦ normalizedQuotient.{u} n k) hq) ≫
          normalizedQuotientToSubdivision.{u} n q =
        normalizedQuotientToSubdivision.{u} n i.rev := by
    rintro q rfl
    exact Category.id_comp _
  rw [htr (congrArg Fin.rev (e.apply_symm_apply i).symm)]
  exact normalizeMixedPath_comp_toSubdivision.{u} i

set_option backward.isDefEq.respectTransparency false in
/-- **Recovery of Book's `mixedHomWeight`**: postcomposing
`straighteningSimplexValue_comp_toSubdivision` with Shared's projection
`subdivisionQuotientProjection.app ⦋n⦌` and the opposite-simplex reversal `(stdSimplex.opIso ⦋n⦌).inv`
recovers Book's `mixedHomWeight i` literally. -/
theorem straighteningSimplexValue_comp_toSubdivision_projection (i : Fin (n + 1)) :
    straighteningSimplexValue (finiteOrdinalOver (P := P)) (finiteOrdinalIdSimplex e) i ≫
        finiteOrdinalStraighteningToSubdivision e (e.symm i) ≫
        subdivisionQuotientProjection.{u}.app ⦋n⦌ ≫ (stdSimplex.opIso ⦋n⦌).inv =
      mixedHomWeight.{u} i := by
  rw [← Category.assoc, ← Category.assoc, straighteningSimplexValue_comp_toSubdivision e i,
    Category.assoc, mixedHomWeight_eq_lastVertex, MixedPathQuotient.toQuotient, Category.assoc,
    ← NatTrans.comp_app_assoc, subdivisionCollapseQuotientMap_projection]

end FiniteLinearOrderSubdivision

end

end HigherToposTheory.RelativeNerve
