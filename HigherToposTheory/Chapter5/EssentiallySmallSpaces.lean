module

public import HigherToposTheory.Chapter2.MinimalKanFibrations
public import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter5.CompactSpacesCardinalSmall
public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology
public import HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.SetTheory.Cardinal.Free

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.LeftFibrationTransport
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter5.SimplicialHomotopyAction
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Essentially `κ`-small spaces and the Corollary 5.4.1.5 erratum repair

[HTT Corollary 5.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=439)
(April 9, 2017, printed pp. 421–422), together with the source erratum recorded in
[Hub #3405](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3405).

## The source erratum (Hub #3405)

In the printed text of HTT Corollary 5.4.1.5, an uncountable regular cardinal `κ` is fixed
and conditions (1)–(5) all refer to that fixed cardinal `κ`, whereas condition (6) omits `κ`
and says only that the Kan complex `X` is "essentially small" (which HTT Definition 5.4.1.3
defines as being essentially `λ`-small for *some* small regular cardinal `λ`). As recorded in
Hub #3405 (and matching the fixed-cardinal formulation in Lo Monaco, *Dependent products and
1-inaccessible universes*, TAC 37 (2021), No. 5), the printed condition (6) is strictly weaker
than conditions (1)–(5), even for connected Kan complexes.

## Main results

1. **Corrected 6-way equivalence (`corollary_5_4_1_5_tfae`)**:
   For any Kan complex `X : SSet.{u}` and any uncountable regular cardinal `κ : Cardinal.{v}`
   across independent universes `u` and `v`, the following six conditions are equivalent:
   * `(1)` `HasKappaSmallHomotopySets X κ`: `π₀(X)` and all positive simplicial homotopy
     groups `π_{n+1}(X, x)` are `κ`-small (equivalently, `SimplicialHomotopyGroup X n x` is
     `κ`-small for all `x : X _⦋0⦌` and all `n : ℕ`,
     `hasKappaSmallHomotopySets_iff_forall_simplicialHomotopyGroup`).
   * `(2)` Every minimal model `M` categorically equivalent to `X` (equivalently the chosen
     `minimalModel (terminal.from X)`) is `κ`-small.
   * `(3)` There exists a `κ`-small Kan complex `X'` with a simplicial homotopy equivalence
     `X' ⟶ X` (equivalently `IsEssentiallyCardinalSmallSpace κ (spaces.ofKan ⟨X, inferInstance⟩)`).
   * `(4)` There exists a `κ`-small simplicial set `K` with a geometric weak homotopy equivalence
     `K ⟶ X`.
   * `(5)` `X` is `κ`-compact as an object of `spaces.{u}`
     (`IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan ⟨X, inferInstance⟩)`).
   * `(6)` **(Corrected per Hub #3405)** `X` is *essentially `κ`-small* as an `∞`-category
     (`EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall X κ`).

   In particular, `(1) ⇒ (2)` is proved directly for Kan complexes via degree induction on a
   minimal Kan model `M` using boundary-restriction Kan fibrations
   `M^{Δ[n+1]} ⟶ M^{∂Δ[n+1]}` and fiber transport (`LeftFibrationTransport`) to the constant
   boundary fiber `π₀(F_{const x₀}) ≃ SimplicialHomotopyGroup M (n + 1) x₀`.

2. **Formalized counterexamples to the printed unparameterized condition (6)**:
   * **Discrete Kan counterexample (`refute_printed_corollary_5_4_1_5_discrete`)**:
     `nerve (Discrete κ.out)` is a Kan complex that is essentially small
     (`IsEssentiallySmall.{u}`), yet has `#π₀ = κ`, violating fixed-`κ` conditions (1)–(6).
   * **Connected free-group Kan counterexample (`refute_printed_corollary_5_4_1_5_connected`)**:
     `BG (FreeGroup κ.out) = nerve (SingleObj (FreeGroup κ.out))` is a *connected* Kan complex
     (`Nonempty` and `Subsingleton` `π₀`) that is essentially small (`IsEssentiallySmall.{u}`),
     yet `π₁(BG (FreeGroup κ.out), *) ≃* FreeGroup κ.out` has cardinality `κ`
     (`Cardinal.mk_freeGroup`), violating fixed-`κ` conditions (1)–(6) even after imposing
     connectivity.
   * **Ordinary-nerve faithful-comparison fixed-cardinal bound and finite `Bool` control**:
     For a group `G` and functor `F : SingleObj G ⥤ C`, `nerveTagSimplex F : G → (nerve C).N`
     sends each `g : G` to the vertex `F(*)` when `F.map (toEnd g) = 𝟙 (F.obj *)` (in particular
     `g = 1`) and to the nondegenerate `1`-simplex `nerveMap F (mk₁ g)` otherwise; it is
     injective iff `F` is faithful (`injective_nerveTagSimplex_iff_faithful`), yielding an
     explicit embedding `faithfulNerveTag F : G ↪ (nerve C).N`. For `G = Equiv.Perm (Option I)`,
     the swaps `optionSwap i := Equiv.swap none (some i)` yield distinct nondegenerate
     `1`-simplices in `nerve C`, obstructing any faithful functor into a `κ`-small ordinary
     nerve when `¬ HasCardinalLT I κ` (`not_exists_faithful_functor_of_isKappaSmall_nerve`). The
     finite `Bool` diagonal vs. constant-one functors into `SingleObj (G × G)` provide the
     positive and negative controls (`boolDiagFunctor_swaps_nonDegenerate_and_ne`,
     `boolConstOneFunctor_swaps_degenerate_and_eq`).

## Attribution

* `@ochachacha` (`Ocha`) identified the source erratum in HTT Corollary 5.4.1.5 (6), proposed
  the fixed-`κ` correction, and supplied the discrete counterexample `nerve (Discrete κ.out)` in
  [Hub #3405](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3405).
* `@Yonoha` (`Keima Akasaka`) supplied the connected Kan counterexample
  `nerve (SingleObj (FreeGroup I))` using Mathlib's `Cardinal.mk_freeGroup` in
  [Hub #3405#issuecomment-7940455631](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3405#issuecomment-7940455631)
  (formalized here in `piOneBGEquiv`, `card_piOne_BG_freeGroup`, and
  `refute_printed_corollary_5_4_1_5_connected`), and supplied the ordinary-nerve faithful-comparison
  fixed-cardinal bound (`G = Perm (Option I)` swaps and finite `Bool` diagonal vs. constant-one
  control) in
  [Hub #3405#issuecomment-7953709029](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3405#issuecomment-7953709029)
  (formalized here in `nerveTagSimplex`, `injective_nerveTagSimplex_iff_faithful`,
  `faithfulNerveTag`, `optionSwap`, `not_exists_faithful_functor_of_isKappaSmall_nerve`,
  `boolDiagFunctor_swaps_nonDegenerate_and_ne`, and
  `boolConstOneFunctor_swaps_degenerate_and_eq`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EssentiallySmallInfinityCategories
open scoped Cardinal Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.EssentiallySmallSpaces

noncomputable section

/-! ### Part 1: Simplicial homotopy-set smallness and Kan-complex equivalences -/

/-- **Condition (1) of HTT Corollary 5.4.1.5**: for a simplicial set `X` and cardinal `κ`,
`π₀(X)` and every positive simplicial homotopy group `π_{n+1}(X, x)` are `κ`-small. -/
@[expose]
def HasKappaSmallHomotopySets (X : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  HasCardinalLT (π₀ X) κ ∧
    ∀ (x : X _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup X (n + 1) x) κ

/-- Canonical bijection `π₀(X) ≃ SimplicialHomotopyGroup X 0 x` for any simplicial set `X`
and vertex `x : X _⦋0⦌`. -/
@[expose]
def piZeroEquivSimplicialHomotopyGroupZero (X : SSet.{u}) (x : X _⦋0⦌) :
    π₀ X ≃ SimplicialHomotopyGroup X 0 x where
  toFun := π₀.lift
    (fun y ↦ SimplicialHomotopyGroup.mk (⟨SSet.const y, SSet.boundary.hom_ext₀⟩ : X.PtSimplex 0 x))
    (fun y z e ↦ by
      let py : X.PtSimplex 0 x := ⟨SSet.const y, SSet.boundary.hom_ext₀⟩
      let pz : X.PtSimplex 0 x := ⟨SSet.const z, SSet.boundary.hom_ext₀⟩
      have he : Nonempty (pz.RelStruct py (Fin.last 0)) := by
        refine ⟨(SSet.PtSimplex.RelStruct₀.equiv₀ (f := pz) (g := py)).symm ?_⟩
        refine Edge.mk e.edge ?_ ?_
        · simp [py, SSet.PtSimplex.equiv₀, SSet.yonedaEquiv_const]
        · simp [pz, SSet.PtSimplex.equiv₀, SSet.yonedaEquiv_const]
      exact (SimplicialHomotopyGroup.mk_eq_mk_of_relStruct he.some).symm)
  invFun := Quot.lift
    (fun p : X.PtSimplex 0 x ↦ π₀.mk (SSet.PtSimplex.equiv₀ x p))
    (fun p q ⟨r⟩ ↦ (π₀.sound (SSet.PtSimplex.RelStruct₀.equiv₀ r)).symm)
  left_inv c := by
    induction c with
    | _ y =>
      change π₀.mk (SSet.yonedaEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) = π₀.mk y
      rw [SSet.yonedaEquiv_const]
  right_inv c := by
    induction c using SimplicialHomotopyGroup.induction_on with
    | h p =>
      change SimplicialHomotopyGroup.mk ⟨SSet.const (SSet.PtSimplex.equiv₀ x p), _⟩ =
        SimplicialHomotopyGroup.mk p
      congr 1
      ext : 1
      exact (SSet.PtSimplex.map_eq_const_equiv₀ p).symm

@[simp]
theorem piZeroEquivSimplicialHomotopyGroupZero_mk (X : SSet.{u}) (x y : X _⦋0⦌) :
    piZeroEquivSimplicialHomotopyGroupZero X x (π₀.mk y) =
      SimplicialHomotopyGroup.mk (⟨SSet.const y, SSet.boundary.hom_ext₀⟩ : X.PtSimplex 0 x) :=
  rfl

/-- For any nonzero cardinal `κ`, `HasKappaSmallHomotopySets X κ` is equivalent to the uniform
condition `∀ x n, HasCardinalLT (SimplicialHomotopyGroup X n x) κ` across all `n ≥ 0`. -/
theorem hasKappaSmallHomotopySets_iff_forall_simplicialHomotopyGroup (X : SSet.{u})
    {κ : Cardinal.{v}} (hκ : 0 < κ) :
    HasKappaSmallHomotopySets X κ ↔
      ∀ (x : X _⦋0⦌) (n : ℕ), HasCardinalLT (SimplicialHomotopyGroup X n x) κ := by
  constructor
  · rintro ⟨h0, hpos⟩ x n
    cases n with
    | zero => exact (hasCardinalLT_iff_of_equiv (piZeroEquivSimplicialHomotopyGroupZero X x) κ).1 h0
    | succ m => exact hpos x m
  · intro h
    refine ⟨?_, fun x n ↦ h x (n + 1)⟩
    by_cases hne : Nonempty (X _⦋0⦌)
    · obtain ⟨x⟩ := hne
      exact (hasCardinalLT_iff_of_equiv (piZeroEquivSimplicialHomotopyGroupZero X x) κ).2 (h x 0)
    · have : IsEmpty (π₀ X) := ⟨fun c ↦ by
        induction c with
        | _ y => exact hne ⟨y⟩⟩
      simpa [HasCardinalLT] using hκ

/-- A quasicategory categorically equivalent to a Kan complex is itself a Kan complex. -/
theorem kanComplex_of_categoricalEquivalence_kan {Q X : SSet.{u}} [Q.Quasicategory]
    [X.KanComplex] {f : Q ⟶ X} (hf : SimplicialMap.IsCategoricalEquivalence f) :
    Q.KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid Q).2 ⟨inferInstance, ⟨fun g ↦ ?_⟩⟩
  have : (mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  have : IsGroupoid X.HomotopyCategory :=
    (kanComplex_iff_quasicategory_and_homotopyGroupoid X).1 inferInstance |>.2
  have : IsIso ((mapHomotopyCategory f).map g) := IsGroupoid.all_isIso _
  exact isIso_of_reflects_iso g (mapHomotopyCategory f)

/-- For a Kan complex `X` and any cardinal `κ`, essential `κ`-smallness (corrected condition (6)
of HTT Corollary 5.4.1.5) is equivalent to condition (3): receiving a simplicial homotopy
equivalence from a `κ`-small Kan complex. -/
theorem isEssentiallyKappaSmall_iff_exists_kanHomotopyEquiv (X : SSet.{u}) [X.KanComplex]
    (κ : Cardinal.{v}) :
    IsEssentiallyKappaSmall X κ ↔
      ∃ (X' : SSet.{u}) (f : X' ⟶ X),
        X'.KanComplex ∧ IsKappaSmall X' κ ∧ HasSimplicialHomotopyInverse f := by
  constructor
  · rintro ⟨Q, g, hQcat, hQsmall, hg⟩
    let : Q.Quasicategory := hQcat
    have : Q.KanComplex := kanComplex_of_categoricalEquivalence_kan hg
    exact ⟨Q, g, inferInstance, hQsmall,
      (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).1
        hg.categoricalEquivalences⟩
  · rintro ⟨X', f, hX'Kan, hX'small, hf⟩
    let : X'.KanComplex := hX'Kan
    exact ⟨X', f, inferInstance, hX'small,
      .of_categoricalEquivalences f
        ((SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).2 hf)⟩

/-- For a Kan complex `X`, `IsEssentiallyKappaSmall X κ` agrees with
`IsEssentiallyCardinalSmallSpace κ (spaces.ofKan ⟨X, inferInstance⟩)`. -/
theorem isEssentiallyKappaSmall_iff_isEssentiallyCardinalSmallSpace (X : SSet.{u}) [X.KanComplex]
    (κ : Cardinal.{v}) :
    IsEssentiallyKappaSmall X κ ↔
      IsEssentiallyCardinalSmallSpace κ (spaces.ofKan ⟨X, inferInstance⟩) := by
  rw [isEssentiallyKappaSmall_iff_exists_kanHomotopyEquiv,
    isEssentiallyCardinalSmallSpace_iff_exists_kanModel, spaces.vertexEquiv_ofKan]
  constructor
  · rintro ⟨X', f, h1, h2, h3⟩; exact ⟨X', h1, h2, f, h3⟩
  · rintro ⟨X', h1, h2, f, h3⟩; exact ⟨X', f, h1, h2, h3⟩

/-! ### Part 2: Homotopy invariance and `(3) ⇒ (1)` -/

/-- A map with a simplicial homotopy inverse induces a bijection on `π₀`. -/
private theorem bijective_mapπ₀_of_hasSimplicialHomotopyInverse {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) :
    Function.Bijective (mapπ₀ f) := by
  have h := simplicialGeometricWeakEquivalences_invertedBy_components f
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hf)
  exact (CategoryTheory.isIso_iff_bijective (π₀Functor.map f)).1 h

/-- `HasKappaSmallHomotopySets` is preserved under simplicial homotopy equivalences of Kan
complexes. -/
theorem hasKappaSmallHomotopySets_of_hasSimplicialHomotopyInverse {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f)
    {κ : Cardinal.{v}} (hX : HasKappaSmallHomotopySets X κ) :
    HasKappaSmallHomotopySets Y κ := by
  obtain ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩ := hf
  have hg : HasSimplicialHomotopyInverse g := ⟨f, ⟨Hgf⟩, ⟨Hfg⟩⟩
  refine ⟨?_, fun y n ↦ ?_⟩
  · have hbij := bijective_mapπ₀_of_hasSimplicialHomotopyInverse ⟨g, ⟨Hfg⟩, ⟨Hgf⟩⟩
    exact (hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ hbij) κ).1 hX.1
  · have hbij := SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse
      (n := n) (x := y) hg (g.app (op ⦋0⦌) y) rfl
    exact (hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ hbij) κ).2 (hX.2 (g.app (op ⦋0⦌) y) n)

private theorem hasCardinalLT_simplices_of_isKappaSmall {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hX : IsKappaSmall X κ) (n : ℕ) :
    HasCardinalLT (X _⦋n⦌) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  refine (hasCardinalLT_sigma (fun s : X.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hX
    (fun _ ↦ hasCardinalLT_of_finite _ κ hκ)).of_surjective
      (fun ⟨s, f⟩ ↦ X.map f.op s.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

/-- Every `κ`-small Kan complex (for regular `κ`) has `κ`-small homotopy sets. -/
theorem hasKappaSmallHomotopySets_of_isKappaSmall {X : SSet.{u}} [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hX : IsKappaSmall X κ) :
    HasKappaSmallHomotopySets X κ := by
  let : Fact κ.IsRegular := ⟨hκreg⟩
  refine ⟨hX.vertices.of_surjective π₀.mk π₀.mk_surjective, fun x n ↦ ?_⟩
  have hdeg : HasCardinalLT (X _⦋n + 1⦌) κ := hasCardinalLT_simplices_of_isKappaSmall hX (n + 1)
  have hpt : HasCardinalLT (X.PtSimplex (n + 1) x) κ :=
    hdeg.of_injective (fun p : X.PtSimplex (n + 1) x ↦ SSet.yonedaEquiv p.map) fun p q h ↦ by
      ext : 1
      exact SSet.yonedaEquiv.injective h
  exact hpt.of_surjective SimplicialHomotopyGroup.mk SimplicialHomotopyGroup.mk_surjective

/-! ### Part 3: Direct proof of `(1) ⇒ (2)` for minimal Kan complexes -/

section MinimalKanCardinality

/-- An assignment of values to a finite set has cardinality `< κ` for uncountable `κ`. -/
private theorem hasCardinalLT_finiteFun {α : Type} [Fintype α] {β : Type u}
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 < κ) (hβ : HasCardinalLT β κ) :
    HasCardinalLT (α → β) κ := by
  simp only [HasCardinalLT, Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_power,
    Cardinal.mk_fintype α, Cardinal.lift_natCast]
  exact Cardinal.power_nat_le_max.trans_lt (max_lt hβ (by simpa using hκ))

/-- If every degree `X _⦋n⦌` has cardinality `< κ` for uncountable regular `κ`, then `X` is
`κ`-small. -/
private theorem isKappaSmall_of_all_degrees {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hX : ∀ n : ℕ, HasCardinalLT (X _⦋n⦌) κ) :
    IsKappaSmall X κ := by
  refine (hasCardinalLT_sigma (fun n : ℕ ↦ X _⦋n⦌) κ
    (show HasCardinalLT ℕ κ by simpa [HasCardinalLT] using hκ) hX).of_injective
    (fun s : X.N ↦ ⟨s.dim, s.simplex⟩) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : X.nonDegenerate n ↦ SSet.N.mk z.1 z.2)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

private theorem stdSimplex_ext {n : ℕ} {d : SimplexCategory} {x y : (Δ[n] : SSet.{u}).obj (op d)}
    (h : ∀ i : Fin (d.len + 1), stdSimplex.asOrderHom x i = stdSimplex.asOrderHom y i) :
    x = y :=
  ULift.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The canonical contraction `Δ[n] ⊗ Δ[1] ⟶ Δ[n]` sending `(k, 0) ↦ 0` and `(k, 1) ↦ k`. -/
private def stdSimplexContraction (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app d := ↾fun p ↦ stdSimplex.objMk
    ⟨fun i ↦ if stdSimplex.asOrderHom p.2 i = 0 then 0 else stdSimplex.asOrderHom p.1 i, by
      intro a b hab
      have h1 : stdSimplex.asOrderHom p.1 a ≤ stdSimplex.asOrderHom p.1 b :=
        (stdSimplex.asOrderHom p.1).monotone hab
      have h2 : stdSimplex.asOrderHom p.2 a ≤ stdSimplex.asOrderHom p.2 b :=
        (stdSimplex.asOrderHom p.2).monotone hab
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exfalso
        have : stdSimplex.asOrderHom p.2 a = 0 :=
          le_antisymm (h2.trans (le_of_eq hb)) (Fin.zero_le _)
        exact ha this
      · exact h1⟩
  naturality _ _ f := by
    ext p
    apply stdSimplex_ext
    intro i
    rfl

private theorem ι₀_stdSimplexContraction (n : ℕ) :
    SSet.ι₀ ≫ stdSimplexContraction.{u} n =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) := by
  ext d x
  apply stdSimplex_ext
  intro i
  rfl

private theorem ι₁_stdSimplexContraction (n : ℕ) :
    SSet.ι₁ ≫ stdSimplexContraction.{u} n = 𝟙 (Δ[n] : SSet.{u}) := by
  ext d x
  apply stdSimplex_ext
  intro i
  rfl

private theorem uncurry_comp_pre {A B C D : SSet.{u}} (i : A ⟶ B) (u : D ⟶ (ihom B).obj C) :
    MonoidalClosed.uncurry (u ≫ (MonoidalClosed.pre i).app C) =
      (i ▷ D) ≫ MonoidalClosed.uncurry u := by
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
    ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]

private theorem uncurry_const_diagram {A C T : SSet.{u}} (u : A ⟶ C) :
    MonoidalClosed.uncurry (SSet.const (X := T) (SSet.functionSpaceVertexEquiv A C u)) =
      fst A T ≫ u := by
  simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using
    uncurry_functionSpaceDiagramPoint u T

/-- For a minimal Kan complex `M`, the quotient map `M _⦋0⦌ → π₀ M` is injective. -/
private theorem piZero_mk_injective_of_minimal {M : SSet.{u}} [M.KanComplex]
    (hM : IsMinimalQuasicategory M) : Function.Injective (π₀.mk (X := M)) := by
  have hMinKan : IsMinimalKanFibration (terminal.from M) :=
    (isMinimalInnerFibration_iff_isMinimalKanFibration (terminal.from M)).1 hM
  have hEdge : ∀ {x y : M _⦋0⦌}, Edge x y → x = y := fun {x y} e ↦ by
    have hconst : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ M) = SSet.const y := by
      refine hMinKan.2 0 (SSet.const x) (SSet.const y)
        ⟨snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_,
          terminal.hom_ext _ _, ?_⟩
      · rw [← Category.assoc, SSet.ι₀_snd, ← stdSimplex.δ_one_eq_const,
          stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
      · rw [← Category.assoc, SSet.ι₁_snd, ← stdSimplex.δ_zero_eq_const,
          stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
      · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, ha⟩, _⟩
        rw [SSet.boundary_zero] at ha; exact ha.elim
    have h' := congrArg SSet.yonedaEquiv hconst
    simpa only [SSet.yonedaEquiv_const] using h'
  intro x y hxy
  exact congrArg (π₀.lift id (fun _ _ e ↦ hEdge e)) hxy

/-- Uncurrying a map `Δ[1] ⟶ (ihom A).obj M` yields a cylinder `A ⊗ Δ[1] ⟶ M` whose endpoints
are the vertices of the original edge. -/
private theorem uncurry_edge_endpoints {A M : SSet.{u}} {f g : A ⟶ M}
    (e : Edge (SSet.functionSpaceVertexEquiv A M f) (SSet.functionSpaceVertexEquiv A M g)) :
    SSet.ι₀ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) = f ∧
      SSet.ι₁ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) = g := by
  have hcomp (i : Fin 2) (k : A ⟶ M)
      (hi : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A M k)) :
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) = k := by
    have h1 : A ◁ stdSimplex.δ i ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A M k)) := by
      rw [← MonoidalClosed.uncurry_natural_left, hi]
    have h2 : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A M k)) =
        fst A (Δ[0] : SSet.{u}) ≫ k := by
      rw [SSet.yonedaEquiv_symm_zero]
      exact uncurry_const_diagram k
    have h3 : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        (A ◁ stdSimplex.δ i) = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
        fin_cases i
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    calc lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge)
        = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
            (A ◁ stdSimplex.δ i) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) := by
          rw [← Category.assoc, h3]
      _ = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
            fst A (Δ[0] : SSet.{u}) ≫ k := by rw [h1, h2]
      _ = k := by rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  constructor
  · exact hcomp 1 f (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq])
  · exact hcomp 0 g (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq])

/-- Vertices of the strict fiber of `(pre (∂Δ[n]).ι).app M` over `b` correspond bijectively to
simplices `σ : Δ[n] ⟶ M` with `(∂Δ[n]).ι ≫ σ = b`. -/
private def boundaryFiberVertexEquiv {M : SSet.{u}} {n : ℕ}
    (b : (∂Δ[n] : SSet.{u}) ⟶ M) :
    (pullback ((MonoidalClosed.pre (SSet.boundary.{u} n).ι).app M)
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b))) _⦋0⦌ ≃
      { σ : (Δ[n] : SSet.{u}) ⟶ M // (SSet.boundary.{u} n).ι ≫ σ = b } :=
  let r := (MonoidalClosed.pre (SSet.boundary.{u} n).ι).app M
  let bv := SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b)
  { toFun := fun v ↦
      let σ := (SSet.functionSpaceVertexEquiv Δ[n] M).symm
        ((pullback.fst r bv).app (op ⦋0⦌) v)
      ⟨σ, by
        apply (SSet.functionSpaceVertexEquiv (∂Δ[n]) M).injective
        rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
        have h : ((pullback.fst r bv ≫ r).app (op ⦋0⦌)) v =
            ((pullback.snd r bv ≫ bv).app (op ⦋0⦌)) v :=
          congrArg (fun φ : pullback r bv ⟶ (ihom (∂Δ[n] : SSet.{u})).obj M ↦ φ.app (op ⦋0⦌) v)
            (pullback.condition (f := r) (g := bv))
        change ((pullback.fst r bv ≫ r).app (op ⦋0⦌)) v = _
        rw [h]
        have hsnd : (pullback.snd r bv).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
          stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
        change bv.app (op ⦋0⦌) ((pullback.snd r bv).app (op ⦋0⦌) v) = _
        rw [hsnd]
        dsimp only [bv]
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
        have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
        change ((ihom (∂Δ[n] : SSet.{u})).obj M).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
        rw [hconst, op_id, CategoryTheory.Functor.map_id]
        rfl⟩
    invFun := fun s ↦
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv Δ[n] M s.1))
        (𝟙 (Δ[0] : SSet.{u}))
        (by
          rw [Category.id_comp]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          change (r.app (op ⦋0⦌)) (SSet.functionSpaceVertexEquiv Δ[n] M s.1) = _
          rw [SSet.functionSpaceVertexEquiv_pre, s.2]))
    left_inv := fun v ↦ by
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    right_inv := fun s ↦ by
      apply Subtype.ext
      change (SSet.functionSpaceVertexEquiv Δ[n] M).symm
        ((pullback.fst r bv).app (op ⦋0⦌)
          (SSet.yonedaEquiv (pullback.lift
            (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv Δ[n] M s.1))
            (𝟙 (Δ[0] : SSet.{u})) _))) = s.1
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply] }

private theorem boundaryFiberVertexEquiv_fst {M : SSet.{u}} {n : ℕ}
    (b : (∂Δ[n] : SSet.{u}) ⟶ M)
    (v : (pullback ((MonoidalClosed.pre (SSet.boundary.{u} n).ι).app M)
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b))) _⦋0⦌) :
    (pullback.fst ((MonoidalClosed.pre (SSet.boundary.{u} n).ι).app M)
        (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b))).app (op ⦋0⦌) v =
      SSet.functionSpaceVertexEquiv Δ[n] M (boundaryFiberVertexEquiv b v).1 :=
  ((SSet.functionSpaceVertexEquiv Δ[n] M).apply_symm_apply _).symm

/-- For a minimal Kan complex `M`, the strict fiber `F_b` of boundary restriction over any
`b : ∂Δ[n] ⟶ M` has injective `π₀.mk : F_b _⦋0⦌ → π₀ F_b`. -/
private theorem piZero_mk_injective_boundaryFiber {M : SSet.{u}} [M.KanComplex]
    (hM : IsMinimalQuasicategory M) {n : ℕ} (b : (∂Δ[n] : SSet.{u}) ⟶ M) :
    Function.Injective (π₀.mk (X := pullback ((MonoidalClosed.pre (SSet.boundary.{u} n).ι).app M)
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b)))) := by
  have hMinKan : IsMinimalKanFibration (terminal.from M) :=
    (isMinimalInnerFibration_iff_isMinimalKanFibration (terminal.from M)).1 hM
  let r := (MonoidalClosed.pre (SSet.boundary.{u} n).ι).app M
  let bv := SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b)
  have hEdge : ∀ {v₁ v₂ : (pullback r bv) _⦋0⦌}, Edge v₁ v₂ → v₁ = v₂ := fun {v₁ v₂} e ↦ by
    let s₁ := boundaryFiberVertexEquiv b v₁
    let s₂ := boundaryFiberVertexEquiv b v₂
    have hv₁ := boundaryFiberVertexEquiv_fst b v₁
    have hv₂ := boundaryFiberVertexEquiv_fst b v₂
    let e' : Edge (SSet.functionSpaceVertexEquiv Δ[n] M s₁.1)
        (SSet.functionSpaceVertexEquiv Δ[n] M s₂.1) :=
      Edge.mk ((e.map (pullback.fst r bv)).edge)
        ((e.map (pullback.fst r bv)).src_eq.trans hv₁)
        ((e.map (pullback.fst r bv)).tgt_eq.trans hv₂)
    let F : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ M := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e'.edge)
    have ⟨h₀, h₁⟩ := uncurry_edge_endpoints e'
    have hbd : ((SSet.boundary.{u} n).ι ▷ Δ[1]) ≫ F = fst _ _ ≫ (SSet.boundary.{u} n).ι ≫ s₁.1 := by
      rw [s₁.2]
      have hpre : (SSet.yonedaEquiv.symm e'.edge) ≫ r =
          SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b) := by
        have he' : SSet.yonedaEquiv.symm e'.edge =
            SSet.yonedaEquiv.symm e.edge ≫ pullback.fst r bv :=
          (SSet.yonedaEquiv_symm_comp e.edge (pullback.fst r bv)).symm
        have hbv : bv = SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b) :=
          SSet.yonedaEquiv_symm_zero _
        rw [he', Category.assoc, pullback.condition]
        exact (congrArg (SSet.yonedaEquiv.symm e.edge ≫ pullback.snd r bv ≫ ·) hbv).trans
          (by rw [← Category.assoc, SSet.comp_const])
      calc ((SSet.boundary.{u} n).ι ▷ Δ[1]) ≫ F
          = MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm e'.edge) ≫ r) := by
            dsimp only [F, r]
            exact (uncurry_comp_pre (SSet.boundary.{u} n).ι _).symm
        _ = MonoidalClosed.uncurry (SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n]) M b)) := by
            rw [hpre]
        _ = fst _ _ ≫ b := uncurry_const_diagram b
    have hEq : s₁.1 = s₂.1 := hMinKan.2 n s₁.1 s₂.1 ⟨F, h₀, h₁, terminal.hom_ext _ _, hbd⟩
    exact (boundaryFiberVertexEquiv b).injective (Subtype.ext hEq)
  intro v₁ v₂ h
  exact congrArg (π₀.lift id (fun _ _ e ↦ hEdge e)) h

/-- For a Kan complex `M`, the connected components of the constant-boundary fiber over `x₀`
are in bijection with `SimplicialHomotopyGroup M (n + 1) x₀`. -/
private theorem piZero_constBoundaryFiber_equiv {M : SSet.{u}} [M.KanComplex]
    (n : ℕ) (x₀ : M _⦋0⦌) :
    Nonempty (π₀ (pullback ((MonoidalClosed.pre (SSet.boundary.{u} (n + 1)).ι).app M)
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M (SSet.const x₀)))) ≃
      SimplicialHomotopyGroup M (n + 1) x₀) := by
  let r := (MonoidalClosed.pre (SSet.boundary.{u} (n + 1)).ι).app M
  let b₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ M := SSet.const x₀
  let bv := SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀)
  let toPt (v : (pullback r bv) _⦋0⦌) : M.PtSimplex (n + 1) x₀ :=
    ⟨(boundaryFiberVertexEquiv b₀ v).1, (boundaryFiberVertexEquiv b₀ v).2.trans (by simp [b₀])⟩
  let ofPt (p : M.PtSimplex (n + 1) x₀) : (pullback r bv) _⦋0⦌ :=
    (boundaryFiberVertexEquiv b₀).symm ⟨p.map, simSphere2.ptSimplex_comm p⟩
  have htoOf (p : M.PtSimplex (n + 1) x₀) : toPt (ofPt p) = p := by
    ext : 1
    dsimp only [toPt, ofPt]
    exact congrArg Subtype.val ((boundaryFiberVertexEquiv b₀).apply_symm_apply ⟨p.map, _⟩)
  let fwd : π₀ (pullback r bv) → SimplicialHomotopyGroup M (n + 1) x₀ :=
    π₀.lift (fun v ↦ SimplicialHomotopyGroup.mk (toPt v)) fun v₁ v₂ e ↦ by
      let s₁ := boundaryFiberVertexEquiv b₀ v₁
      let s₂ := boundaryFiberVertexEquiv b₀ v₂
      have hv₁ := boundaryFiberVertexEquiv_fst b₀ v₁
      have hv₂ := boundaryFiberVertexEquiv_fst b₀ v₂
      let e' : Edge (SSet.functionSpaceVertexEquiv Δ[n + 1] M s₁.1)
          (SSet.functionSpaceVertexEquiv Δ[n + 1] M s₂.1) :=
        Edge.mk ((e.map (pullback.fst r bv)).edge)
          ((e.map (pullback.fst r bv)).src_eq.trans hv₁)
          ((e.map (pullback.fst r bv)).tgt_eq.trans hv₂)
      let F : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ M :=
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e'.edge)
      have ⟨h₀, h₁⟩ := uncurry_edge_endpoints e'
      exact SimplicialHomotopyGroup.mk_eq_mk_of_homotopy
        ⟨F, h₀, h₁, by
          have hpre : (SSet.yonedaEquiv.symm e'.edge) ≫ r =
              SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀) := by
            have he' : SSet.yonedaEquiv.symm e'.edge =
                SSet.yonedaEquiv.symm e.edge ≫ pullback.fst r bv :=
              (SSet.yonedaEquiv_symm_comp e.edge (pullback.fst r bv)).symm
            have hbv : bv = SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀) :=
              SSet.yonedaEquiv_symm_zero _
            rw [he', Category.assoc, pullback.condition]
            exact (congrArg (SSet.yonedaEquiv.symm e.edge ≫ pullback.snd r bv ≫ ·) hbv).trans
              (by rw [← Category.assoc, SSet.comp_const])
          calc ((SSet.boundary.{u} (n + 1)).ι ▷ Δ[1]) ≫ F
              = MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm e'.edge) ≫ r) := by
                dsimp only [F, r]
                exact (uncurry_comp_pre (SSet.boundary.{u} (n + 1)).ι _).symm
            _ = MonoidalClosed.uncurry
                  (SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀)) := by
                rw [hpre]
            _ = fst _ _ ≫ b₀ := uncurry_const_diagram b₀
            _ = _ := by
                change fst _ _ ≫ SSet.const x₀ = _
                simp⟩
  refine ⟨Equiv.ofBijective fwd ⟨fun c₁ c₂ hc ↦ ?_, fun a ↦ ?_⟩⟩
  · induction c₁ with
    | _ v₁ =>
      induction c₂ with
      | _ v₂ =>
        obtain ⟨H⟩ := nonempty_relativeHomotopy_of_mk_eq hc
        let u : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[n + 1] : SSet.{u})).obj M :=
          MonoidalClosed.curry H.h
        have hur : u ≫ r = SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀) := by
          apply MonoidalClosed.uncurry_injective
          rw [uncurry_comp_pre, MonoidalClosed.uncurry_curry,
            uncurry_const_diagram]
          simp [b₀, H.rel]
        let eHom : (Δ[1] : SSet.{u}) ⟶ pullback r bv :=
          pullback.lift u (stdSimplex.isTerminalObj₀.from _) (by
            have hbv : bv = SSet.const (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀) :=
              SSet.yonedaEquiv_symm_zero _
            rw [hur, hbv, SSet.comp_const])
        have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eHom = SSet.yonedaEquiv.symm v₁ := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            apply MonoidalClosed.uncurry_injective
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            have h1 : (Δ[n + 1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) =
                fst (Δ[n + 1] : SSet.{u}) Δ[0] ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
            rw [h1, Category.assoc, H.h₀]
            have h2 : SSet.yonedaEquiv.symm v₁ ≫ pullback.fst r bv =
                SSet.const (SSet.functionSpaceVertexEquiv Δ[n + 1] M (toPt v₁).map) := by
              rw [SSet.yonedaEquiv_symm_comp, boundaryFiberVertexEquiv_fst b₀ v₁,
                SSet.yonedaEquiv_symm_zero]
            rw [h2, uncurry_const_diagram]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        have htgt : stdSimplex.δ (0 : Fin 2) ≫ eHom = SSet.yonedaEquiv.symm v₂ := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            apply MonoidalClosed.uncurry_injective
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            have h1 : (Δ[n + 1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) =
                fst (Δ[n + 1] : SSet.{u}) Δ[0] ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
            rw [h1, Category.assoc, H.h₁]
            have h2 : SSet.yonedaEquiv.symm v₂ ≫ pullback.fst r bv =
                SSet.const (SSet.functionSpaceVertexEquiv Δ[n + 1] M (toPt v₂).map) := by
              rw [SSet.yonedaEquiv_symm_comp, boundaryFiberVertexEquiv_fst b₀ v₂,
                SSet.yonedaEquiv_symm_zero]
            rw [h2, uncurry_const_diagram]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        refine π₀.sound (Edge.mk (SSet.yonedaEquiv eHom) ?_ ?_)
        · rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply]
        · rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, Equiv.apply_symm_apply]
  · induction a using SimplicialHomotopyGroup.induction_on with
    | h p => exact ⟨π₀.mk (ofPt p), congrArg SimplicialHomotopyGroup.mk (htoOf p)⟩

/-- **HTT Corollary 5.4.1.5, `(1) ⇒ (2)` for minimal Kan complexes.**
If `M` is a minimal Kan complex with `κ`-small homotopy sets for uncountable regular `κ`,
then `M` is `κ`-small. -/
theorem isKappaSmall_of_isMinimalQuasicategory_of_hasKappaSmallHomotopySets
    {M : SSet.{u}} [M.KanComplex] (hM : IsMinimalQuasicategory M)
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ)
    (hπ : HasKappaSmallHomotopySets M κ) :
    IsKappaSmall M κ := by
  let : Fact κ.IsRegular := ⟨hκreg⟩
  have hdeg : ∀ n : ℕ, HasCardinalLT (M _⦋n⦌) κ := by
    intro n
    induction n with
    | zero =>
      exact hπ.1.of_injective π₀.mk (piZero_mk_injective_of_minimal hM)
    | succ n ih =>
      -- Boundaries `∂Δ[n + 1] ⟶ M` inject into `(Fin (n + 2) → M _⦋n⦌)`.
      have hBdry : HasCardinalLT ((∂Δ[n + 1] : SSet.{u}) ⟶ M) κ := by
        refine (hasCardinalLT_finiteFun (α := Fin (n + 2)) hκ ih).of_injective
          (fun b i ↦ SSet.yonedaEquiv (SSet.boundary.ι i ≫ b)) ?_
        intro b₁ b₂ h
        refine SSet.boundary.hom_ext fun i ↦ ?_
        exact SSet.yonedaEquiv.injective (congrFun h i)
      -- Each boundary fiber has cardinality `< κ`.
      have hFib : ∀ b : (∂Δ[n + 1] : SSet.{u}) ⟶ M,
          HasCardinalLT { σ : (Δ[n + 1] : SSet.{u}) ⟶ M // (SSet.boundary.{u} (n + 1)).ι ≫ σ = b }
            κ := by
        intro b
        by_cases hne : Nonempty { σ : (Δ[n + 1] : SSet.{u}) ⟶ M //
            (SSet.boundary.{u} (n + 1)).ι ≫ σ = b }
        · obtain ⟨⟨σ₀, hσ₀⟩⟩ := hne
          let x₀ : M _⦋0⦌ := σ₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)))
          let r := (MonoidalClosed.pre (SSet.boundary.{u} (n + 1)).ι).app M
          have : Fibration r := inferInstance
          have hrLeft : IsLeftFibration r := fun _ _ _ ↦ inferInstance
          -- Contract `b` to `const x₀` inside `(ihom ∂Δ[n + 1]).obj M`.
          let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ M :=
            ((SSet.boundary.{u} (n + 1)).ι ▷ Δ[1]) ≫ stdSimplexContraction (n + 1) ≫ σ₀
          let eHom : (Δ[1] : SSet.{u}) ⟶ (ihom (∂Δ[n + 1] : SSet.{u})).obj M :=
            MonoidalClosed.curry H
          let b₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ M := SSet.const x₀
          have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eHom =
              SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀) := by
            apply MonoidalClosed.uncurry_injective
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
              SSet.yonedaEquiv_symm_zero, uncurry_const_diagram]
            have h1 : (∂Δ[n + 1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) =
                fst (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
            rw [h1, Category.assoc]
            dsimp only [H]
            rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, ι₀_stdSimplexContraction,
              SSet.const_comp, SSet.comp_const]
          have htgt : stdSimplex.δ (0 : Fin 2) ≫ eHom =
              SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b) := by
            apply MonoidalClosed.uncurry_injective
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
              SSet.yonedaEquiv_symm_zero, uncurry_const_diagram]
            have h1 : (∂Δ[n + 1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) =
                fst (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
            rw [h1, Category.assoc]
            dsimp only [H]
            rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, ι₁_stdSimplexContraction,
              Category.id_comp, hσ₀]
          let e : Edge (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀)
              (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b) :=
            Edge.mk (SSet.yonedaEquiv eHom)
              (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply])
              (by rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, Equiv.apply_symm_apply])
          obtain ⟨P, t, hP, hP₀, ht⟩ := exists_leftFibrationTransport_lift r hrLeft e
          have htIso : IsIso ((leftFibrationTransport r hrLeft).map (SSet.HomotopyCategory.homMk e)) :=
            (fibration_iff_isIso_leftFibrationTransport_map_homMk r hrLeft).1 inferInstance e
          have htInv : HasSimplicialHomotopyInverse t :=
            (isIso_leftFibrationTransport_map_homMk_iff r hrLeft e P hP hP₀ t ht).1 htIso
          have hπ₀Bij : Function.Bijective (mapπ₀ t) :=
            bijective_mapπ₀_of_hasSimplicialHomotopyInverse htInv
          obtain ⟨eConst⟩ := piZero_constBoundaryFiber_equiv (M := M) n x₀
          have hπ₀b : HasCardinalLT
              (π₀ (pullback r (SSet.yonedaEquiv.symm
                (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b)))) κ := by
            have h0 : HasCardinalLT
                (π₀ (pullback r (SSet.yonedaEquiv.symm
                  (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b₀)))) κ :=
              (hasCardinalLT_iff_of_equiv eConst κ).2 (hπ.2 x₀ n)
            exact (hasCardinalLT_iff_of_equiv (Equiv.ofBijective _ hπ₀Bij) κ).1 h0
          have hFb : HasCardinalLT
              ((pullback r (SSet.yonedaEquiv.symm
                (SSet.functionSpaceVertexEquiv (∂Δ[n + 1]) M b))) _⦋0⦌) κ :=
            hπ₀b.of_injective π₀.mk (piZero_mk_injective_boundaryFiber hM b)
          exact (hasCardinalLT_iff_of_equiv (boundaryFiberVertexEquiv b) κ).1 hFb
        · have : IsEmpty { σ : (Δ[n + 1] : SSet.{u}) ⟶ M //
              (SSet.boundary.{u} (n + 1)).ι ≫ σ = b } := ⟨fun s ↦ hne ⟨s⟩⟩
          simpa [HasCardinalLT] using Cardinal.aleph0_pos.trans hκ
      refine (hasCardinalLT_sigma _ κ hBdry hFib).of_injective
        (fun σ : M _⦋n + 1⦌ ↦ ⟨(SSet.boundary.{u} (n + 1)).ι ≫ SSet.yonedaEquiv.symm σ,
          ⟨SSet.yonedaEquiv.symm σ, rfl⟩⟩) ?_
      intro σ₁ σ₂ h
      have h' := congrArg (fun p : Σ b : (∂Δ[n + 1] : SSet.{u}) ⟶ M,
          { σ : (Δ[n + 1] : SSet.{u}) ⟶ M // (SSet.boundary.{u} (n + 1)).ι ≫ σ = b } ↦
          p.2.1) h
      exact SSet.yonedaEquiv.symm.injective h'
  exact isKappaSmall_of_all_degrees hκ hdeg

end MinimalKanCardinality

/-! ### Part 4: `(4) ⇒ (5)` across independent universes and the 6-way equivalence -/

private theorem hasSmallKappaFilteredColimits_spaces_of_regular {κ : Cardinal.{v}}
    (hκreg : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} spaces.{u} κ :=
  ⟨inferInstance, hκreg, fun _ p ↦ exists_colimitDiagram_spaces p⟩

private theorem isKappaCompactObject_onePointSpace_of_regular {κ : Cardinal.{v}}
    (hκreg : κ.IsRegular) :
    IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan onePointSpace.{u}) := by
  let ptIso : (Δ[0] : SSet.{u}) ≅ onePointSpace.{u}.obj :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso
      (IsTerminal.ofUniqueHom (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }) fun _ _ ↦ rfl)
  have h0 : IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0.{u}
      (spaces.ofKan onePointSpace.{u}) :=
    (isCompactObject_iff_isKappaCompactObject.{u + 1, u, u} _).1
      (isCompactObject_spaces_of_finite (Y := (Δ[0] : SSet.{u})) onePointSpace.{u} ptIso.hom
        (simplicialGeometricWeakEquivalences.of_isIso ptIso.hom))
  have hLift : IsKappaCompactObject.{u + 1, max u v, u} (Cardinal.lift.{v} Cardinal.aleph0.{u})
      (spaces.ofKan onePointSpace.{u}) :=
    isKappaCompactObject_lift_iff.2 h0
  have hLe : IsKappaCompactObject.{u + 1, max u v, u} (Cardinal.lift.{u} κ)
      (spaces.ofKan onePointSpace.{u}) := by
    refine hLift.of_le hκreg.lift ?_
    simpa only [Cardinal.lift_aleph0] using (Cardinal.lift_le.2 hκreg.aleph0_le)
  exact isKappaCompactObject_lift_iff.1 hLe

/-- **HTT Corollary 5.4.1.5, `(4) ⇒ (5)`** across independent universes `u, v`:
if a Kan complex `X : SSet.{u}` receives a geometric weak homotopy equivalence from a `κ`-small
simplicial set `K` (for uncountable regular `κ : Cardinal.{v}`), then `X` is `κ`-compact in
`spaces.{u}`. -/
theorem isKappaCompactObject_spaces_of_weakHomotopyEquiv {K X : SSet.{u}} [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ)
    (hK : IsKappaSmall K κ) (f : K ⟶ X) (hf : simplicialGeometricWeakEquivalences f) :
    IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan ⟨X, inferInstance⟩) := by
  obtain ⟨q, hb, hq, ha⟩ := exists_isColimitDiagram_constPoint_of_geometric ⟨X, inferInstance⟩ f hf
  let τ : Cardinal.{u + 1} :=
    Order.succ (max (Cardinal.lift.{u + 1} (Cardinal.mk K.N)) Cardinal.aleph0.{u + 1})
  have hτreg : τ.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have hKτ : HasCardinalLT ((SSet.uliftFunctor.{u + 1, u}).obj K).N τ := by
    have eN : ((SSet.uliftFunctor.{u + 1, u}).obj K).N ≃ ULift.{u + 1} K.N :=
      { toFun := fun s ↦ ULift.up (SSet.N.mk s.simplex.down
          ((nonDegenerate_ulift_iff K s.simplex.down).1 s.nonDegenerate))
        invFun := fun s ↦ SSet.N.mk (ULift.up s.down.simplex)
          ((nonDegenerate_ulift_iff K s.down.simplex).2 s.down.nonDegenerate)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [hasCardinalLT_iff_of_equiv eN, HasCardinalLT, Cardinal.mk_uLift, Cardinal.lift_id,
      Cardinal.lift_id]
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hXτ : IsKappaCompactObject.{u + 1, u + 1, u} τ (spaces.ofKan ⟨X, inferInstance⟩) := by
    rw [← ha]
    refine IsKappaCompactObject.of_isColimitDiagram
      (hasSmallKappaFilteredColimits_spaces_of_regular hτreg) hKτ q hq fun l ↦ ?_
    rw [hb]
    exact isKappaCompactObject_onePointSpace_of_regular hτreg
  have hτle : Cardinal.lift.{v} τ ≤ Cardinal.lift.{u + 1} κ := by
    dsimp only [τ]
    rw [Cardinal.lift_succ, Order.succ_le_iff, Cardinal.lift_max, Cardinal.lift_aleph0,
      Cardinal.lift_lift]
    refine max_lt ?_ ?_
    · have hK' : Cardinal.lift.{v, u} (Cardinal.mk K.N) < Cardinal.lift.{u, v} κ := hK
      have hK'' : Cardinal.lift.{u + 1, max u v} (Cardinal.lift.{v, u} (Cardinal.mk K.N)) <
          Cardinal.lift.{u + 1, max u v} (Cardinal.lift.{u, v} κ) :=
        Cardinal.lift_lt.2 hK'
      simpa only [Cardinal.lift_lift] using hK''
    · have hκ' : Cardinal.lift.{u + 1, v} Cardinal.aleph0.{v} < Cardinal.lift.{u + 1, v} κ :=
        Cardinal.lift_lt.2 hκ
      simpa only [Cardinal.lift_aleph0] using hκ'
  have hXlift : IsKappaCompactObject.{u + 1, max (u + 1) v, u} (Cardinal.lift.{u + 1} κ)
      (spaces.ofKan ⟨X, inferInstance⟩) :=
    (isKappaCompactObject_lift_iff.2 hXτ).of_le hκreg.lift hτle
  exact isKappaCompactObject_lift_iff.1 hXlift

/-- **Corrected HTT Corollary 5.4.1.5 (6-way equivalence)** with the fixed regular uncountable
cardinal `κ` in condition (6) (Hub #3405).

For a Kan complex `X : SSet.{u}` and an uncountable regular cardinal `κ : Cardinal.{v}`,
the following six conditions are equivalent:
1. `HasKappaSmallHomotopySets X κ` (`π_n(X, x)` is `κ`-small for all `x` and `n ≥ 0`),
2. every minimal model `M` categorically equivalent to `X` is `κ`-small,
3. there exists a `κ`-small Kan complex `X'` with a simplicial homotopy equivalence `X' ⟶ X`,
4. there exists a `κ`-small simplicial set `K` with a geometric weak homotopy equivalence `K ⟶ X`,
5. `X` is `κ`-compact in `spaces.{u}`,
6. `X` is essentially `κ`-small as an `∞`-category (`IsEssentiallyKappaSmall X κ`). -/
theorem corollary_5_4_1_5_tfae (X : SSet.{u}) [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    List.TFAE
      [ HasKappaSmallHomotopySets X κ,
        ∀ (M : SSet.{u}) (i : M ⟶ X),
          IsMinimalQuasicategory M → SimplicialMap.IsCategoricalEquivalence i → IsKappaSmall M κ,
        ∃ (X' : SSet.{u}) (f : X' ⟶ X),
          X'.KanComplex ∧ IsKappaSmall X' κ ∧ HasSimplicialHomotopyInverse f,
        ∃ (K : SSet.{u}) (f : K ⟶ X),
          IsKappaSmall K κ ∧ simplicialGeometricWeakEquivalences f,
        IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan ⟨X, inferInstance⟩),
        IsEssentiallyKappaSmall X κ ] := by
  tfae_have 1 → 2 := by
    intro h1 M i hM hi
    have : InnerFibration (terminal.from M) := hM.1
    have : M.Quasicategory := (SSet.quasicategory_iff_innerFibration M).2 this
    have : M.KanComplex := kanComplex_of_categoricalEquivalence_kan hi
    have hiInv : HasSimplicialHomotopyInverse i :=
      (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan i).1
        hi.categoricalEquivalences
    obtain ⟨g, ⟨Hig⟩, ⟨Hgi⟩⟩ := hiInv
    have hgInv : HasSimplicialHomotopyInverse g := ⟨i, ⟨Hgi⟩, ⟨Hig⟩⟩
    have hMπ : HasKappaSmallHomotopySets M κ :=
      hasKappaSmallHomotopySets_of_hasSimplicialHomotopyInverse hgInv h1
    exact isKappaSmall_of_isMinimalQuasicategory_of_hasKappaSmallHomotopySets hM hκreg hκ hMπ
  tfae_have 2 → 6 := (isEssentiallyKappaSmall_iff_forall_minimalModel X κ).2
  tfae_have 6 → 3 := (isEssentiallyKappaSmall_iff_exists_kanHomotopyEquiv X κ).1
  tfae_have 3 → 4 := by
    rintro ⟨X', f, _, hX'small, hf⟩
    exact ⟨X', f, hX'small, simplicialGeometricWeakEquivalences_of_homotopyInverse hf⟩
  tfae_have 4 → 5 := by
    rintro ⟨K, f, hK, hf⟩
    exact isKappaCompactObject_spaces_of_weakHomotopyEquiv hκreg hκ hK f hf
  tfae_have 5 → 3 := by
    intro h5
    exact (isEssentiallyKappaSmall_iff_exists_kanHomotopyEquiv X κ).1
      ((isEssentiallyKappaSmall_iff_isEssentiallyCardinalSmallSpace X κ).2
        (h5.isEssentiallyCardinalSmallSpace hκreg hκ))
  tfae_have 3 → 1 := by
    rintro ⟨X', f, hX'Kan, hX'small, hf⟩
    let : X'.KanComplex := hX'Kan
    exact hasKappaSmallHomotopySets_of_hasSimplicialHomotopyInverse hf
      (hasKappaSmallHomotopySets_of_isKappaSmall hκreg hX'small)
  tfae_finish

/-- Corrected HTT Corollary 5.4.1.5: `(1) ↔ (6_κ)`. -/
theorem hasKappaSmallHomotopySets_iff_isEssentiallyKappaSmall (X : SSet.{u}) [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    HasKappaSmallHomotopySets X κ ↔ IsEssentiallyKappaSmall X κ :=
  (corollary_5_4_1_5_tfae X hκreg hκ).out 1 6

/-- Corrected HTT Corollary 5.4.1.5: `(5) ↔ (1)`. -/
theorem isKappaCompactObject_spaces_iff_hasKappaSmallHomotopySets (X : SSet.{u}) [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan ⟨X, inferInstance⟩) ↔
      HasKappaSmallHomotopySets X κ :=
  (corollary_5_4_1_5_tfae X hκreg hκ).out 5 1

/-- Corrected HTT Corollary 5.4.1.5: `(5) ↔ (6_κ)`. -/
theorem isKappaCompactObject_spaces_iff_isEssentiallyKappaSmall (X : SSet.{u}) [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan ⟨X, inferInstance⟩) ↔
      IsEssentiallyKappaSmall X κ :=
  (corollary_5_4_1_5_tfae X hκreg hκ).out 5 6

/-- Corrected HTT Corollary 5.4.1.5: `(5) ↔ (4)`. -/
theorem isKappaCompactObject_spaces_iff_exists_weakHomotopyEquiv (X : SSet.{u}) [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    IsKappaCompactObject.{u + 1, v, u} κ (spaces.ofKan ⟨X, inferInstance⟩) ↔
      ∃ (K : SSet.{u}) (f : K ⟶ X),
        IsKappaSmall K κ ∧ simplicialGeometricWeakEquivalences f :=
  (corollary_5_4_1_5_tfae X hκreg hκ).out 5 4

/-- Corrected HTT Corollary 5.4.1.5: `(1) ↔ (2)` (chosen minimal model form). -/
theorem hasKappaSmallHomotopySets_iff_isKappaSmall_minimalModel (X : SSet.{u}) [X.KanComplex]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    let : InnerFibration (terminal.from X) :=
      (SSet.quasicategory_iff_innerFibration X).1 inferInstance
    HasKappaSmallHomotopySets X κ ↔ IsKappaSmall (minimalModel (terminal.from X)).toSSet κ :=
  (hasKappaSmallHomotopySets_iff_isEssentiallyKappaSmall X hκreg hκ).trans
    (isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel X κ)

/-! ### Part 5: Formalized `#3405` counterexamples to printed unparameterized (6) -/

section Counterexamples

/-! #### 5a. Discrete Kan counterexample (`@ochachacha`, Hub `#3405`) -/

/-- The nerve of a discrete category is a Kan complex. -/
theorem kanComplex_nerve_discrete (α : Type u) : (nerve (Discrete α)).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun f ↦ ?_⟩⟩
  let e : Cat.of (nerve (Discrete α)).HomotopyCategory ≅ Cat.of (Discrete α) :=
    nerveFunctorCompHoFunctorIso.app (Cat.of (Discrete α))
  let F : (nerve (Discrete α)).HomotopyCategory ⥤ Discrete α := e.hom.toFunctor
  let G : Discrete α ⥤ (nerve (Discrete α)).HomotopyCategory := e.inv.toFunctor
  have hFG : F ⋙ G = 𝟭 _ := congrArg Cat.Hom.toFunctor e.hom_inv_id
  have hGF : G ⋙ F = 𝟭 _ := congrArg Cat.Hom.toFunctor e.inv_hom_id
  let eqv : (nerve (Discrete α)).HomotopyCategory ≌ Discrete α :=
    { functor := F, inverse := G, unitIso := eqToIso hFG.symm, counitIso := eqToIso hGF }
  have : F.IsEquivalence := eqv.isEquivalence_functor
  have : IsIso (F.map f) := by
    have h := Discrete.eq_of_hom (F.map f)
    have hobj : F.obj _ = F.obj _ := Discrete.ext h
    refine ⟨⟨eqToHom hobj.symm, ?_, ?_⟩⟩ <;> exact Subsingleton.elim _ _
  exact isIso_of_reflects_iso f F

/-- Every `n`-simplex of `nerve (Discrete α)` is uniquely determined by its `0`-th vertex,
so `nerve (Discrete α)` is `τ`-small for any uncountable regular `τ > #α`. -/
theorem isKappaSmall_nerve_discrete {α : Type u} {τ : Cardinal.{v}}
    (hτreg : τ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hα : HasCardinalLT α τ) :
    IsKappaSmall (nerve (Discrete α)) τ := by
  let : Fact τ.IsRegular := ⟨hτreg⟩
  refine isKappaSmall_of_all_degrees hτ fun n ↦ ?_
  refine hα.of_injective (fun s : (nerve (Discrete α)) _⦋n⦌ ↦ (s.obj 0).as) ?_
  intro s₁ s₂ h
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have h1 : (s₁.obj 0).as = (s₁.obj i).as :=
    Discrete.eq_of_hom (s₁.map (homOfLE (Fin.zero_le i)))
  have h2 : (s₂.obj 0).as = (s₂.obj i).as :=
    Discrete.eq_of_hom (s₂.map (homOfLE (Fin.zero_le i)))
  exact Discrete.ext (h1.symm.trans (h.trans h2))

/-- For any type `α : Type u`, `nerve (Discrete α)` is essentially `u`-small
(satisfying printed condition (6) of HTT Corollary 5.4.1.5). -/
theorem isEssentiallySmall_nerve_discrete (α : Type u) :
    IsEssentiallySmall.{u} (nerve (Discrete α)) := by
  let τ : Cardinal.{u} := Order.succ (max (Cardinal.mk α) Cardinal.aleph0.{u})
  have hτreg : τ.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have hτ : Cardinal.aleph0.{u} < τ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have hα : HasCardinalLT α τ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  exact ⟨τ, hτreg, hτ, isEssentiallyKappaSmall_of_isKappaSmall
    (isKappaSmall_nerve_discrete hτreg hτ hα)⟩

/-- **Hub #3405 discrete counterexample (`@ochachacha`).**
For every uncountable regular cardinal `κ : Cardinal.{u}`, `X = nerve (Discrete κ.out)` is a
Kan complex that is essentially small (printed condition (6)), yet fails fixed-`κ` conditions
(1), (4), (5), and (6_κ). -/
theorem refute_printed_corollary_5_4_1_5_discrete {κ : Cardinal.{u}}
    (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    let : (nerve (Discrete κ.out)).KanComplex := kanComplex_nerve_discrete κ.out
    IsEssentiallySmall.{u} (nerve (Discrete κ.out)) ∧
      ¬ HasKappaSmallHomotopySets (nerve (Discrete κ.out)) κ ∧
      ¬ IsEssentiallyKappaSmall (nerve (Discrete κ.out)) κ ∧
      ¬ IsKappaCompactObject.{u + 1, u, u} κ
          (spaces.ofKan ⟨nerve (Discrete κ.out), kanComplex_nerve_discrete κ.out⟩) ∧
      ¬ (∃ (K : SSet.{u}) (f : K ⟶ nerve (Discrete κ.out)),
          IsKappaSmall K κ ∧ simplicialGeometricWeakEquivalences f) := by
  let : (nerve (Discrete κ.out)).KanComplex := kanComplex_nerve_discrete κ.out
  have hnot6 : ¬ IsEssentiallyKappaSmall (nerve (Discrete κ.out)) κ :=
    not_isEssentiallyKappaSmall_nerve_discrete_out κ
  have htfae := corollary_5_4_1_5_tfae (nerve (Discrete κ.out)) hκreg hκ
  refine ⟨isEssentiallySmall_nerve_discrete κ.out,
    fun h1 ↦ hnot6 ((htfae.out 1 6).1 h1),
    hnot6,
    fun h5 ↦ hnot6 ((htfae.out 5 6).1 h5),
    fun h4 ↦ hnot6 ((htfae.out 4 6).1 h4)⟩

/-! #### 5b. Connected free-group Kan counterexample (`@Yonoha`, Hub `#3405#issuecomment-7940455631`) -/

/-- The unique vertex of `BG G = nerve (SingleObj G)`. -/
abbrev bgVertex (G : Type u) [Group G] : (BG G) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star G)

/-- The `1`-simplex of `BG G = nerve (SingleObj G)` labelled by `g : G`. -/
abbrev bgEdge {G : Type u} [Group G] (g : G) : (BG G) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g

/-- `BG G = nerve (SingleObj G)` is connected: `π₀(BG G)` is a nonempty subsingleton. -/
theorem subsingleton_piZero_BG (G : Type u) [Group G] : Subsingleton (π₀ (BG G)) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  induction c₁ with
  | _ x =>
    induction c₂ with
    | _ y =>
      have hxy : x = y := ComposableArrows.ext₀ (Subsingleton.elim _ _)
      rw [hxy]

/-- `π₀(BG G)` is nonempty. -/
theorem nonempty_piZero_BG (G : Type u) [Group G] : Nonempty (π₀ (BG G)) :=
  ⟨π₀.mk (bgVertex G)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Direct identification of the fundamental group `π₁(BG G, *)` with `G` (sending a pointed
`1`-simplex `p` to `((SSet.yonedaEquiv p.map).hom)⁻¹ : G`, matching `SingleObj.comp_as_mul`,
with inverse sending `g : G` to `bgEdge g⁻¹`). -/
@[expose]
def piOneBGEquiv (G : Type u) [Group G] :
    SimplicialHomotopyGroup (BG G) 1 (bgVertex G) ≃* G := by
  let toG : (BG G).PtSimplex 1 (bgVertex G) → G :=
    fun p ↦ ((SSet.yonedaEquiv p.map).hom : G)⁻¹
  let ofG (g : G) : (BG G).PtSimplex 1 (bgVertex G) :=
    ⟨SSet.yonedaEquiv.symm (bgEdge g⁻¹),
      SSet.boundary.hom_ext fun i ↦ by
        apply SSet.yonedaEquiv.injective
        exact ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩
  have hface_eq {s : (BG G) _⦋2⦌} (i : Fin 3) :
      ((BG G).δ i s).hom =
        match i with
        | 0 => s.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))
        | 1 => s.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))
        | 2 => s.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) := by
    fin_cases i <;> rfl
  have hrel : ∀ (p q : (BG G).PtSimplex 1 (bgVertex G)),
      Nonempty (p.RelStruct q (Fin.last 1)) → toG p = toG q := by
    rintro p q ⟨r⟩
    let s : (BG G) _⦋2⦌ := SSet.yonedaEquiv r.map
    have hd0 : (BG G).δ 0 s = SSet.yonedaEquiv (SSet.const (bgVertex G) : (Δ[1] : SSet.{u}) ⟶ BG G) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv (r.δ_map_of_lt 0 (by decide))
    have hd1 : (BG G).δ 1 s = SSet.yonedaEquiv p.map := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv r.δ_castSucc_map
    have hd2 : (BG G).δ 2 s = SSet.yonedaEquiv q.map := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv r.δ_succ_map
    have hcomp : s.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        s.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        s.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
      (s.map_comp _ _).symm
    have h0 : s.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = 𝟙 (SingleObj.star G) := by
      have := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦ c.hom) hd0
      rw [hface_eq 0] at this
      exact this
    have h1 : s.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = (SSet.yonedaEquiv p.map).hom := by
      have := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦ c.hom) hd1
      rw [hface_eq 1] at this
      exact this
    have h2 : s.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = (SSet.yonedaEquiv q.map).hom := by
      have := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦ c.hom) hd2
      rw [hface_eq 2] at this
      exact this
    have hcomp' : ((SSet.yonedaEquiv q.map).hom : SingleObj.star G ⟶ SingleObj.star G) ≫
        𝟙 (SingleObj.star G) = (SSet.yonedaEquiv p.map).hom := by
      rw [← h0, ← h1, ← h2]
      exact hcomp
    rw [SingleObj.comp_as_mul, SingleObj.id_as_one, one_mul] at hcomp'
    exact congrArg Inv.inv hcomp'.symm
  let fwd : SimplicialHomotopyGroup (BG G) 1 (bgVertex G) → G := Quot.lift toG hrel
  have hleft : Function.LeftInverse (fun g ↦ SimplicialHomotopyGroup.mk (ofG g)) fwd := by
    intro c
    induction c using SimplicialHomotopyGroup.induction_on with
    | h p =>
      change SimplicialHomotopyGroup.mk (ofG (toG p)) = SimplicialHomotopyGroup.mk p
      congr 1
      ext : 1
      apply SSet.yonedaEquiv.injective
      dsimp only [ofG]
      rw [Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by
        simp [toG, bgEdge])
  have hright : Function.RightInverse (fun g ↦ SimplicialHomotopyGroup.mk (ofG g)) fwd := by
    intro g
    change ((SSet.yonedaEquiv (SSet.yonedaEquiv.symm (bgEdge g⁻¹))).hom : G)⁻¹ = g
    rw [Equiv.apply_symm_apply]
    simp [bgEdge]
  refine MulEquiv.mk ⟨fwd, fun g ↦ SimplicialHomotopyGroup.mk (ofG g), hleft, hright⟩ ?_
  intro a b
  induction a using SimplicialHomotopyGroup.induction_on with
  | h p =>
    induction b using SimplicialHomotopyGroup.induction_on with
    | h q =>
      rw [SimplicialHomotopyGroup.mk_mul_mk]
      let hmul := SimplicialHomotopyGroup.mulStruct p q (Fin.last 0)
      let s : (BG G) _⦋2⦌ := SSet.yonedaEquiv hmul.map
      have hd0 : (BG G).δ 0 s = SSet.yonedaEquiv q.map := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv hmul.δ_castSucc_castSucc_map
      have hd1 : (BG G).δ 1 s = SSet.yonedaEquiv (SimplicialHomotopyGroup.mulSimplex p q (Fin.last 0)).map := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv hmul.δ_succ_castSucc_map
      have hd2 : (BG G).δ 2 s = SSet.yonedaEquiv p.map := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv hmul.δ_succ_succ_map
      have hcomp : s.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          s.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
          s.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
        (s.map_comp _ _).symm
      have h0 : s.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = (SSet.yonedaEquiv q.map).hom := by
        have := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦ c.hom) hd0
        rw [hface_eq 0] at this; exact this
      have h1 : s.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
          (SSet.yonedaEquiv (SimplicialHomotopyGroup.mulSimplex p q (Fin.last 0)).map).hom := by
        have := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦ c.hom) hd1
        rw [hface_eq 1] at this; exact this
      have h2 : s.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = (SSet.yonedaEquiv p.map).hom := by
        have := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦ c.hom) hd2
        rw [hface_eq 2] at this; exact this
      have hcomp' : ((SSet.yonedaEquiv p.map).hom : SingleObj.star G ⟶ SingleObj.star G) ≫
          ((SSet.yonedaEquiv q.map).hom : SingleObj.star G ⟶ SingleObj.star G) =
          (SSet.yonedaEquiv (SimplicialHomotopyGroup.mulSimplex p q (Fin.last 0)).map).hom := by
        rw [← h0, ← h1, ← h2]
        exact hcomp
      rw [SingleObj.comp_as_mul] at hcomp'
      change ((SSet.yonedaEquiv (SimplicialHomotopyGroup.mulSimplex p q (Fin.last 0)).map).hom : G)⁻¹ =
        ((SSet.yonedaEquiv p.map).hom : G)⁻¹ * ((SSet.yonedaEquiv q.map).hom : G)⁻¹
      rw [← hcomp', mul_inv_rev]

set_option backward.isDefEq.respectTransparency false in
/-- For any group `G : Type u` and uncountable regular `τ > #G`, `BG G` is `τ`-small. -/
theorem isKappaSmall_BG_of_hasCardinalLT {G : Type u} [Group G] {τ : Cardinal.{v}}
    (hτreg : τ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hG : HasCardinalLT G τ) :
    IsKappaSmall (BG G) τ := by
  let : Fact τ.IsRegular := ⟨hτreg⟩
  refine isKappaSmall_of_all_degrees hτ fun n ↦ ?_
  refine (hasCardinalLT_finiteFun (α := Fin n) hτ hG).of_injective
    (fun s i ↦ (s.map (homOfLE (show i.castSucc ≤ i.succ from Nat.le_succ i.val)) : G)) ?_
  intro s₁ s₂ h
  refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) fun i j hij ↦ ?_
  change Fin (n + 1) at i j
  have hle : i.val ≤ j.val := leOfHom hij
  suffices ∀ d : ℕ, ∀ (a : Fin (n + 1)) (ha : a.val + d < n + 1),
      s₁.map (homOfLE (show a ≤ ⟨a.val + d, ha⟩ from Nat.le_add_right a.val d)) =
        s₂.map (homOfLE (show a ≤ ⟨a.val + d, ha⟩ from Nat.le_add_right a.val d)) by
    have hlt : i.val + (j.val - i.val) < n + 1 := by have := j.isLt; omega
    have hj_eq : (⟨i.val + (j.val - i.val), hlt⟩ : Fin (n + 1)) = j :=
      Fin.ext (Nat.add_sub_of_le hle)
    have hEq := this (j.val - i.val) i hlt
    have hmap : ∀ (k : Fin (n + 1)) (hk : i ≤ k),
        (⟨i.val + (j.val - i.val), hlt⟩ : Fin (n + 1)) = k →
        s₁.map (homOfLE hk) = s₂.map (homOfLE hk) := by
      rintro _ _ rfl
      exact hEq
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hmap j hle hj_eq
  intro d
  induction d with
  | zero =>
    intro a ha
    have ha_eq : (⟨a.val + 0, ha⟩ : Fin (n + 1)) = a := Fin.ext (Nat.add_zero a.val)
    cases ha_eq
    change s₁.map (𝟙 a) = s₂.map (𝟙 a)
    rw [s₁.map_id, s₂.map_id]
    rfl
  | succ d ih =>
    intro a ha
    let idx : Fin n := ⟨a.val + d, by omega⟩
    have ham : a ≤ idx.castSucc := Nat.le_add_right a.val d
    have hmb : idx.castSucc ≤ idx.succ := Nat.le_succ idx.val
    have htarget : (⟨a.val + (d + 1), ha⟩ : Fin (n + 1)) = idx.succ :=
      Fin.ext (by dsimp [idx]; omega)
    have hcomp : homOfLE (show a ≤ idx.succ from by
        change a.val ≤ idx.val + 1; dsimp [idx]; omega) =
        homOfLE ham ≫ homOfLE hmb := rfl
    have hstep : ∀ (k : Fin (n + 1)) (hk : a ≤ k), k = idx.succ →
        s₁.map (homOfLE hk) = s₂.map (homOfLE hk) := by
      rintro _ _ rfl
      rw [hcomp, s₁.map_comp, s₂.map_comp]
      have hih : s₁.map (homOfLE ham) = s₂.map (homOfLE ham) := ih a (by omega)
      rw [hih]
      congr 1
      exact congrFun h idx
    exact hstep ⟨a.val + (d + 1), ha⟩ (Nat.le_add_right a.val (d + 1)) htarget

/-- For any group `G : Type u`, `BG G` is essentially `u`-small (satisfying printed
condition (6) of HTT Corollary 5.4.1.5). -/
theorem isEssentiallySmall_BG (G : Type u) [Group G] :
    IsEssentiallySmall.{u} (BG G) := by
  let τ : Cardinal.{u} := Order.succ (max (Cardinal.mk G) Cardinal.aleph0.{u})
  have hτreg : τ.IsRegular := Cardinal.isRegular_succ (le_max_right _ _)
  have hτ : Cardinal.aleph0.{u} < τ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have hG : HasCardinalLT G τ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  exact ⟨τ, hτreg, hτ, isEssentiallyKappaSmall_of_isKappaSmall
    (isKappaSmall_BG_of_hasCardinalLT hτreg hτ hG)⟩

/-- Cardinality of `π₁(BG (FreeGroup I), *)` via Mathlib's `Cardinal.mk_freeGroup`
(`@Yonoha`, Hub `#3405#issuecomment-7940455631`). -/
theorem card_piOne_BG_freeGroup (I : Type u) [Nonempty I] :
    Cardinal.mk (SimplicialHomotopyGroup (BG (FreeGroup I)) 1 (bgVertex (FreeGroup I))) =
      max (Cardinal.mk I) Cardinal.aleph0.{u} := by
  rw [Cardinal.mk_congr (piOneBGEquiv (FreeGroup I)).toEquiv, Cardinal.mk_freeGroup]

/-- **Hub `#3405#issuecomment-7940455631` connected Kan counterexample (`@Yonoha`).**
For every uncountable regular cardinal `κ : Cardinal.{u}`, `X = BG (FreeGroup κ.out)` is a
*connected* Kan complex (`Nonempty (π₀ X)` and `Subsingleton (π₀ X)`) that is essentially small
(printed condition (6)), yet `#π₁(X, *) = κ`, violating fixed-`κ` conditions (1), (4), (5),
and (6_κ) even after imposing connectivity. -/
theorem refute_printed_corollary_5_4_1_5_connected {κ : Cardinal.{u}}
    (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    Nonempty (π₀ (BG (FreeGroup κ.out))) ∧
      Subsingleton (π₀ (BG (FreeGroup κ.out))) ∧
      IsEssentiallySmall.{u} (BG (FreeGroup κ.out)) ∧
      Cardinal.mk (SimplicialHomotopyGroup (BG (FreeGroup κ.out)) 1
        (bgVertex (FreeGroup κ.out))) = κ ∧
      ¬ HasKappaSmallHomotopySets (BG (FreeGroup κ.out)) κ ∧
      ¬ IsEssentiallyKappaSmall (BG (FreeGroup κ.out)) κ ∧
      ¬ IsKappaCompactObject.{u + 1, u, u} κ
          (spaces.ofKan ⟨BG (FreeGroup κ.out), inferInstance⟩) ∧
      ¬ (∃ (K : SSet.{u}) (f : K ⟶ BG (FreeGroup κ.out)),
          IsKappaSmall K κ ∧ simplicialGeometricWeakEquivalences f) := by
  have : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans hκ)
  have hcard : Cardinal.mk (SimplicialHomotopyGroup (BG (FreeGroup κ.out)) 1
      (bgVertex (FreeGroup κ.out))) = κ := by
    rw [card_piOne_BG_freeGroup, Cardinal.mk_out, max_eq_left hκ.le]
  have hnot1 : ¬ HasKappaSmallHomotopySets (BG (FreeGroup κ.out)) κ := by
    intro h1
    have hlt := h1.2 (bgVertex (FreeGroup κ.out)) 0
    rw [hasCardinalLT_iff_cardinal_mk_lt, hcard] at hlt
    exact lt_irrefl κ hlt
  have htfae := corollary_5_4_1_5_tfae (BG (FreeGroup κ.out)) hκreg hκ
  refine ⟨nonempty_piZero_BG _, subsingleton_piZero_BG _, isEssentiallySmall_BG _,
    hcard, hnot1,
    fun h6 ↦ hnot1 ((htfae.out 6 1).1 h6),
    fun h5 ↦ hnot1 ((htfae.out 5 1).1 h5),
    fun h4 ↦ hnot1 ((htfae.out 4 1).1 h4)⟩

/-! #### 5c. Ordinary-nerve faithful-comparison bound & finite `Bool` control
(`@Yonoha`, Hub `#3405#issuecomment-7953709029`) -/

section FaithfulNerveBound

set_option backward.isDefEq.respectTransparency false in
/-- A `1`-simplex `ComposableArrows.mk₁ f` of `nerve C` for an endomorphism `f : x ⟶ x` is
degenerate if and only if `f = 𝟙 x`. -/
theorem mem_degenerate_nerve_mk₁_iff {C : Type u} [SmallCategory C] {x : C} (f : x ⟶ x) :
    (ComposableArrows.mk₁ f : (nerve C) _⦋1⦌) ∈ (nerve C).degenerate 1 ↔ f = 𝟙 x := by
  constructor
  · intro hs
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hs
    obtain ⟨i, y, hy⟩ := hs
    have hi : i = 0 := by fin_cases i; rfl
    subst hi
    change ComposableArrows C 0 at y
    have h0 : y.obj 0 = x := congrArg (fun c : ComposableArrows C 1 ↦ c.obj 0) hy
    have h1 : 𝟙 (y.obj 0) = y.map (𝟙 (0 : Fin 1)) := (y.map_id 0).symm
    have hy' : (nerve C).σ 0 y = ComposableArrows.mk₁ (𝟙 (y.obj 0)) := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      change y.map (homOfLE (show (0 : Fin 1) ≤ 0 from le_rfl)) =
        𝟙 (y.obj 0) ≫ 𝟙 (y.obj 0) ≫ 𝟙 (y.obj 0)
      rw [Category.id_comp, Category.id_comp]
      exact h1.symm
    have hmk : ComposableArrows.mk₁ (𝟙 (y.obj 0)) = ComposableArrows.mk₁ f := hy'.symm.trans hy
    cases h0
    have hsig : (⟨y.obj 0, y.obj 0, 𝟙 (y.obj 0)⟩ : Σ a b : C, a ⟶ b) = ⟨y.obj 0, y.obj 0, f⟩ :=
      congrArg (fun c : ComposableArrows C 1 ↦ (⟨c.left, c.right, c.hom⟩ : Σ a b : C, a ⟶ b)) hmk
    exact (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hsig).2)).2).symm
  · rintro rfl
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
    refine ⟨0, ComposableArrows.mk₀ x, ComposableArrows.ext₁ rfl rfl ?_⟩
    change (ComposableArrows.mk₀ x).map (homOfLE (show (0 : Fin 1) ≤ 0 from le_rfl)) =
      𝟙 x ≫ 𝟙 x ≫ 𝟙 x
    rw [Category.id_comp, Category.id_comp]
    exact (ComposableArrows.mk₀ x).map_id 0

set_option backward.isDefEq.respectTransparency false in
/-- A `1`-simplex `ComposableArrows.mk₁ f` of `nerve C` for an endomorphism `f : x ⟶ x` is
nondegenerate if and only if `f ≠ 𝟙 x`. -/
theorem mem_nonDegenerate_nerve_mk₁_iff {C : Type u} [SmallCategory C] {x : C} (f : x ⟶ x) :
    (ComposableArrows.mk₁ f : (nerve C) _⦋1⦌) ∈ (nerve C).nonDegenerate 1 ↔ f ≠ 𝟙 x := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, mem_degenerate_nerve_mk₁_iff]

/-- The simplicial map `BG G ⟶ nerve C` induced by a functor `F : SingleObj G ⥤ C` across
arbitrary universe `u` (matching `nerveMap F` when `u = 0`). -/
@[expose]
def bgNerveMap {G : Type u} [Group G] {C : Type u} [SmallCategory C]
    (F : SingleObj G ⥤ C) : BG G ⟶ nerve C where
  app _ := ↾fun s ↦ s ⋙ F
  naturality _ _ _ := rfl

private theorem bgNerveMap_bgEdge {G : Type u} [Group G] {C : Type u} [SmallCategory C]
    (F : SingleObj G ⥤ C) (g : G) :
    (bgNerveMap F).app (op ⦋1⦌) (bgEdge g) =
      ComposableArrows.mk₁ (F.map (X := SingleObj.star G) (Y := SingleObj.star G) g) :=
  ComposableArrows.ext₁ rfl rfl (by
    change F.map ((bgEdge g).hom) = 𝟙 _ ≫ F.map (X := SingleObj.star G) (Y := SingleObj.star G) g ≫ 𝟙 _
    simp [bgEdge])

set_option backward.isDefEq.respectTransparency false in
/-- For a group `G` and functor `F : SingleObj G ⥤ C`, send each `g : G` to the unique
nondegenerate simplex underlying `(bgNerveMap F).app (op ⦋1⦌) (bgEdge g)`:
namely the vertex `F(*)` in degree `0` when `F.map (g : SingleObj.star G ⟶ SingleObj.star G) = 𝟙`
(in particular for `g = 1`), and the nondegenerate `1`-simplex `(bgNerveMap F) (bgEdge g)` otherwise.
Formalizes `@Yonoha`'s tagging map in Hub `#3405#issuecomment-7953709029`. -/
@[expose]
def nerveTagSimplex {G : Type u} [Group G] {C : Type u} [SmallCategory C]
    (F : SingleObj G ⥤ C) (g : G) : (nerve C).N := by
  classical
  exact if h : F.map (g : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (F.obj (SingleObj.star G)) then
    SSet.N.mk (X := nerve C) (n := 0) ((bgNerveMap F).app (op ⦋0⦌) (bgVertex G)) (by simp)
  else
    SSet.N.mk (X := nerve C) (n := 1) ((bgNerveMap F).app (op ⦋1⦌) (bgEdge g))
      (by
        rw [bgNerveMap_bgEdge, mem_nonDegenerate_nerve_mk₁_iff]
        exact h)

@[simp]
theorem nerveTagSimplex_one {G : Type u} [Group G] {C : Type u} [SmallCategory C]
    (F : SingleObj G ⥤ C) :
    nerveTagSimplex F 1 =
      SSet.N.mk (X := nerve C) (n := 0) ((bgNerveMap F).app (op ⦋0⦌) (bgVertex G)) (by simp) := by
  classical
  have h1 : F.map ((1 : G) : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (F.obj (SingleObj.star G)) :=
    F.map_id (SingleObj.star G)
  simp [nerveTagSimplex, h1]

theorem nerveTagSimplex_of_map_ne_id {G : Type u} [Group G] {C : Type u} [SmallCategory C]
    (F : SingleObj G ⥤ C) {g : G}
    (hg : F.map (g : SingleObj.star G ⟶ SingleObj.star G) ≠ 𝟙 (F.obj (SingleObj.star G))) :
    (nerveTagSimplex F g).toS =
      SSet.S.mk (X := nerve C) (dim := 1) ((bgNerveMap F).app (op ⦋1⦌) (bgEdge g)) := by
  classical
  simp only [nerveTagSimplex, hg, ↓reduceDIte]
  rfl

/-- `nerveTagSimplex F : G → (nerve C).N` is injective if and only if `F : SingleObj G ⥤ C` is
faithful (`@Yonoha`, Hub `#3405#issuecomment-7953709029`). -/
theorem injective_nerveTagSimplex_iff_faithful {G : Type u} [Group G] {C : Type u}
    [SmallCategory C] (F : SingleObj G ⥤ C) :
    Function.Injective (nerveTagSimplex F) ↔ F.Faithful := by
  classical
  constructor
  · intro hinj
    refine ⟨fun {X Y} f₁ f₂ hf ↦ ?_⟩
    cases X; cases Y
    apply hinj
    by_cases h1 : F.map (f₁ : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (F.obj (SingleObj.star G))
    · have h2 : F.map (f₂ : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (F.obj (SingleObj.star G)) :=
        hf.symm.trans h1
      simp only [nerveTagSimplex, h1, h2, ↓reduceDIte]
    · have h2 : F.map (f₂ : SingleObj.star G ⟶ SingleObj.star G) ≠ 𝟙 (F.obj (SingleObj.star G)) :=
        fun h ↦ h1 (hf.trans h)
      apply (SSet.N.ext_iff _ _).2
      rw [nerveTagSimplex_of_map_ne_id F h1, nerveTagSimplex_of_map_ne_id F h2]
      congr 1
      rw [bgNerveMap_bgEdge, bgNerveMap_bgEdge, hf]
  · intro hF g₁ g₂ h
    have hmap_eq_id (g : G) :
        F.map (g : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (F.obj (SingleObj.star G)) ↔ g = 1 := by
      constructor
      · intro hg
        exact hF.map_injective (hg.trans (F.map_id _).symm)
      · rintro rfl
        exact F.map_id (SingleObj.star G)
    by_cases h1 : g₁ = 1 <;> by_cases h2 : g₂ = 1
    · exact h1.trans h2.symm
    · have h1' := (hmap_eq_id g₁).2 h1
      have h2' : F.map (g₂ : SingleObj.star G ⟶ SingleObj.star G) ≠ 𝟙 (F.obj (SingleObj.star G)) :=
        mt (hmap_eq_id g₂).1 h2
      have hdim := congrArg (fun z : (nerve C).N ↦ z.dim) h
      simp only [nerveTagSimplex, h1', h2', ↓reduceDIte] at hdim
      change (0 : ℕ) = 1 at hdim
      exact absurd hdim (by decide)
    · have h1' : F.map (g₁ : SingleObj.star G ⟶ SingleObj.star G) ≠ 𝟙 (F.obj (SingleObj.star G)) :=
        mt (hmap_eq_id g₁).1 h1
      have h2' := (hmap_eq_id g₂).2 h2
      have hdim := congrArg (fun z : (nerve C).N ↦ z.dim) h
      simp only [nerveTagSimplex, h1', h2', ↓reduceDIte] at hdim
      change (1 : ℕ) = 0 at hdim
      exact absurd hdim (by decide)
    · have h1' : F.map (g₁ : SingleObj.star G ⟶ SingleObj.star G) ≠ 𝟙 (F.obj (SingleObj.star G)) :=
        mt (hmap_eq_id g₁).1 h1
      have h2' : F.map (g₂ : SingleObj.star G ⟶ SingleObj.star G) ≠ 𝟙 (F.obj (SingleObj.star G)) :=
        mt (hmap_eq_id g₂).1 h2
      have htoS := congrArg SSet.N.toS h
      rw [nerveTagSimplex_of_map_ne_id F h1', nerveTagSimplex_of_map_ne_id F h2'] at htoS
      have hs := (SSet.S.ext_iff _ _).1 htoS
      rw [bgNerveMap_bgEdge, bgNerveMap_bgEdge] at hs
      have hsig : (⟨F.obj (SingleObj.star G), F.obj (SingleObj.star G),
          F.map (g₁ : SingleObj.star G ⟶ SingleObj.star G)⟩ : Σ a b : C, a ⟶ b) =
          ⟨F.obj (SingleObj.star G), F.obj (SingleObj.star G),
          F.map (g₂ : SingleObj.star G ⟶ SingleObj.star G)⟩ :=
        congrArg (fun c : ComposableArrows C 1 ↦ (⟨c.left, c.right, c.hom⟩ : Σ a b : C, a ⟶ b)) hs
      have hmap : F.map (g₁ : SingleObj.star G ⟶ SingleObj.star G) =
          F.map (g₂ : SingleObj.star G ⟶ SingleObj.star G) :=
        eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hsig).2)).2
      exact hF.map_injective hmap

/-- When `F : SingleObj G ⥤ C` is faithful, `nerveTagSimplex F` is an explicit injection
`G ↪ (nerve C).N` (`@Yonoha`, Hub `#3405#issuecomment-7953709029`). -/
@[expose]
def faithfulNerveTag {G : Type u} [Group G] {C : Type u} [SmallCategory C]
    (F : SingleObj G ⥤ C) [F.Faithful] : G ↪ (nerve C).N :=
  ⟨nerveTagSimplex F, (injective_nerveTagSimplex_iff_faithful F).2 inferInstance⟩

/-- The transposition swapping `none` and `some i` in `Equiv.Perm (Option I)`
(`@Yonoha`, Hub `#3405#issuecomment-7953709029`). -/
@[expose]
def optionSwap {I : Type u} [DecidableEq I] (i : I) : Equiv.Perm (Option I) :=
  Equiv.swap none (some i)

@[simp]
theorem optionSwap_apply_none {I : Type u} [DecidableEq I] (i : I) :
    optionSwap i none = some i :=
  Equiv.swap_apply_left none (some i)

theorem optionSwap_ne_one {I : Type u} [DecidableEq I] (i : I) :
    optionSwap i ≠ 1 := by
  intro h
  have h0 := congrArg (fun e : Equiv.Perm (Option I) ↦ e none) h
  simp only [optionSwap_apply_none, Equiv.Perm.one_apply] at h0
  exact Option.some_ne_none i h0

theorem optionSwap_injective {I : Type u} [DecidableEq I] :
    Function.Injective (optionSwap (I := I)) := by
  intro i j h
  have h0 := congrArg (fun e : Equiv.Perm (Option I) ↦ e none) h
  simp only [optionSwap_apply_none] at h0
  exact Option.some.inj h0

set_option backward.isDefEq.respectTransparency false in
/-- For any faithful functor `F : SingleObj (Equiv.Perm (Option I)) ⥤ C`, the indexed swaps
produce distinct degree-1 nondegenerate edges in `nerve C`
(`@Yonoha`, Hub `#3405#issuecomment-7953709029`). -/
@[expose]
def faithfulOptionSwapEdge {I : Type u} [DecidableEq I] {C : Type u} [SmallCategory C]
    (F : SingleObj (Equiv.Perm (Option I)) ⥤ C) [F.Faithful] :
    I ↪ (nerve C).nonDegenerate 1 where
  toFun i :=
    ⟨(bgNerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap i)), by
      have hne : F.map (X := SingleObj.star (Equiv.Perm (Option I)))
          (Y := SingleObj.star (Equiv.Perm (Option I))) (optionSwap i) ≠
          𝟙 (F.obj (SingleObj.star (Equiv.Perm (Option I)))) := by
        intro h
        exact optionSwap_ne_one i (F.map_injective (h.trans (F.map_id _).symm))
      rw [bgNerveMap_bgEdge, mem_nonDegenerate_nerve_mk₁_iff]
      exact hne⟩
  inj' := by
    intro i j h
    have hval := congrArg Subtype.val h
    dsimp only at hval
    rw [bgNerveMap_bgEdge, bgNerveMap_bgEdge] at hval
    have hsig : (⟨F.obj (SingleObj.star (Equiv.Perm (Option I))),
        F.obj (SingleObj.star (Equiv.Perm (Option I))),
        F.map (X := SingleObj.star (Equiv.Perm (Option I)))
          (Y := SingleObj.star (Equiv.Perm (Option I))) (optionSwap i)⟩ : Σ a b : C, a ⟶ b) =
        ⟨F.obj (SingleObj.star (Equiv.Perm (Option I))),
        F.obj (SingleObj.star (Equiv.Perm (Option I))),
        F.map (X := SingleObj.star (Equiv.Perm (Option I)))
          (Y := SingleObj.star (Equiv.Perm (Option I))) (optionSwap j)⟩ :=
      congrArg (fun c : ComposableArrows C 1 ↦ (⟨c.left, c.right, c.hom⟩ : Σ a b : C, a ⟶ b)) hval
    have hmap : F.map (X := SingleObj.star (Equiv.Perm (Option I)))
        (Y := SingleObj.star (Equiv.Perm (Option I))) (optionSwap i) =
        F.map (X := SingleObj.star (Equiv.Perm (Option I)))
        (Y := SingleObj.star (Equiv.Perm (Option I))) (optionSwap j) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hsig).2)).2
    exact optionSwap_injective (F.map_injective hmap)

/-- **Fixed-cardinal ordinary-nerve obstruction (`@Yonoha`, Hub `#3405#issuecomment-7953709029`).**
If `¬ HasCardinalLT I κ` (e.g., `#I ≥ κ`), then no faithful functor
`SingleObj (Equiv.Perm (Option I)) ⥤ C` can land in an ordinary category `C` whose nerve is
`κ`-small. -/
theorem not_exists_faithful_functor_of_isKappaSmall_nerve {I : Type u} {κ : Cardinal.{v}}
    (hI : ¬ HasCardinalLT I κ) {C : Type u} [SmallCategory C] (hC : IsKappaSmall (nerve C) κ) :
    ¬ ∃ F : SingleObj (Equiv.Perm (Option I)) ⥤ C, F.Faithful := by
  classical
  rintro ⟨F, hF⟩
  let emb : I ↪ (nerve C).N :=
    (faithfulOptionSwapEdge F).trans
      ⟨fun x ↦ SSet.N.mk (X := nerve C) (n := 1) x.1 x.2, fun x y h ↦
        Subtype.ext ((SSet.S.ext_iff _ _).1 (congrArg SSet.N.toS h))⟩
  exact hI (hC.of_injective emb emb.injective)

/-! ##### Finite `Bool` positive & negative controls (`@Yonoha`, Hub `#3405#issuecomment-7953709029`) -/

/-- The finite permutation group `Equiv.Perm (Option Bool)` used in `@Yonoha`'s control. -/
abbrev BoolOptionPerm : Type := Equiv.Perm (Option Bool)

/-- Diagonal functor `SingleObj G ⥤ SingleObj (G × G)` sending `g ↦ (g, g)`. -/
@[expose]
def diagSingleObjFunctor (G : Type u) [Group G] : SingleObj G ⥤ SingleObj (G × G) :=
  SingleObj.mapHom G (G × G) (MonoidHom.prod (MonoidHom.id G) (MonoidHom.id G))

/-- Constant-one functor `SingleObj G ⥤ SingleObj (G × G)` sending every `g ↦ (1, 1)`. -/
@[expose]
def constOneSingleObjFunctor (G : Type u) [Group G] : SingleObj G ⥤ SingleObj (G × G) :=
  SingleObj.mapHom G (G × G) (1 : G →* G × G)

instance diagSingleObjFunctor_faithful (G : Type u) [Group G] :
    (diagSingleObjFunctor G).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    cases X; cases Y
    exact congrArg Prod.fst h

/-- **Positive finite `Bool` control (`@Yonoha`, Hub `#3405#issuecomment-7953709029`)**:
the diagonal functor `G ⥤ G × G` for `G = Perm (Option Bool)` sends the two swaps
`(none, some false)` and `(none, some true)` to distinct nondegenerate `1`-simplices of
`nerve (SingleObj (G × G))`. -/
theorem boolDiagFunctor_swaps_nonDegenerate_and_ne :
    let F := diagSingleObjFunctor BoolOptionPerm
    let eFalse := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap false))
    let eTrue := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap true))
    eFalse ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).nonDegenerate 1 ∧
      eTrue ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).nonDegenerate 1 ∧
      eFalse ≠ eTrue := by
  let F := diagSingleObjFunctor BoolOptionPerm
  have heq (b : Bool) : (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap b)) =
      (faithfulOptionSwapEdge F b).1 := rfl
  refine ⟨heq false ▸ (faithfulOptionSwapEdge F false).2,
    heq true ▸ (faithfulOptionSwapEdge F true).2, fun h ↦ ?_⟩
  have h' : faithfulOptionSwapEdge F false = faithfulOptionSwapEdge F true :=
    Subtype.ext ((heq false).symm.trans (h.trans (heq true)))
  exact Bool.false_ne_true ((faithfulOptionSwapEdge F).injective h')

set_option backward.isDefEq.respectTransparency false in
/-- **Negative finite `Bool` control (`@Yonoha`, Hub `#3405#issuecomment-7953709029`)**:
the constant-one functor `G ⥤ G × G` agrees with the diagonal functor on the chosen vertex `F(*)`,
yet sends both swaps to the degenerate `1`-simplex `σ₀ (F(*))` and identifies them. -/
theorem boolConstOneFunctor_swaps_degenerate_and_eq :
    let F := constOneSingleObjFunctor BoolOptionPerm
    let D := diagSingleObjFunctor BoolOptionPerm
    let v := (nerveMap F).app (op ⦋0⦌) (bgVertex BoolOptionPerm)
    let eFalse := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap false))
    let eTrue := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap true))
    v = (nerveMap D).app (op ⦋0⦌) (bgVertex BoolOptionPerm) ∧
      eFalse = (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).σ 0 v ∧
      eTrue = (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).σ 0 v ∧
      eFalse ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).degenerate 1 ∧
      eTrue ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).degenerate 1 ∧
      eFalse = eTrue := by
  have hmap1 (g : BoolOptionPerm) :
      (nerveMap (constOneSingleObjFunctor BoolOptionPerm)).app (op ⦋1⦌) (bgEdge g) =
        ComposableArrows.mk₁ (𝟙 (SingleObj.star (BoolOptionPerm × BoolOptionPerm))) := by
    change (bgNerveMap (constOneSingleObjFunctor BoolOptionPerm)).app (op ⦋1⦌) (bgEdge g) = _
    rw [bgNerveMap_bgEdge]
    rfl
  have hσ : (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).σ 0
      ((nerveMap (constOneSingleObjFunctor BoolOptionPerm)).app (op ⦋0⦌) (bgVertex BoolOptionPerm)) =
      ComposableArrows.mk₁ (𝟙 (SingleObj.star (BoolOptionPerm × BoolOptionPerm))) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change ((nerveMap (constOneSingleObjFunctor BoolOptionPerm)).app (op ⦋0⦌)
      (bgVertex BoolOptionPerm)).map (homOfLE (show (0 : Fin 1) ≤ 0 from le_rfl)) =
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    exact ((nerveMap (constOneSingleObjFunctor BoolOptionPerm)).app (op ⦋0⦌)
      (bgVertex BoolOptionPerm)).map_id 0
  have hdeg : (ComposableArrows.mk₁ (𝟙 (SingleObj.star (BoolOptionPerm × BoolOptionPerm))) :
      (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))) _⦋1⦌) ∈
      (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).degenerate 1 :=
    (mem_degenerate_nerve_mk₁_iff _).2 rfl
  refine ⟨rfl, (hmap1 _).trans hσ.symm, (hmap1 _).trans hσ.symm, ?_, ?_,
    (hmap1 _).trans (hmap1 _).symm⟩
  · rw [hmap1]; exact hdeg
  · rw [hmap1]; exact hdeg

end FaithfulNerveBound

end Counterexamples

end

end HigherToposTheory.EssentiallySmallSpaces
