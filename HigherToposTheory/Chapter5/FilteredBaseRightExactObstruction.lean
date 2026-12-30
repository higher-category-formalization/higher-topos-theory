module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.ClassifiedRightExactness
public import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter4.RepresentableSpacesFunctors
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.RightExactInvariance
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Filtered-base counterexample to right exactness of Ind-object functors (HTT 5.3.5.14 erratum)

This module formalizes the strengthened counterexample to the printed proof step in
[HTT Proposition 5.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=427)
(April 9, 2017, printed pp. 409–410) and the corresponding converse in
[HTT Remark 5.3.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411)
(printed p. 393).

## Provenance and Attribution

* **Original erratum report**: `@windshower` (Émillie de Chanterive) on
  [Hub #3590](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3590),
  identifying the gap in the printed proof of Proposition 5.3.5.14 (which asserts that the functor
  `C ⟶ 𝒮ᵒᵖ` corresponding to an object `P ∈ Ind_κ(C)` is `κ`-right exact), noting that `𝒮ᵒᵖ` has a
  final object so a `κ`-right exact functor into `𝒮ᵒᵖ` requires a `κ`-filtered source, and
  supplying the valid proof via `isKappaRightExact_yoneda_indObjects` mounted in
  `HigherToposTheory.Chapter5.IndYonedaColimits`.
* **Strengthened filtered-base counterexample**: `@Yonoha` in
  [Hub #3590#issuecomment-8042363483](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3590#issuecomment-8042363483),
  constructing the 3-object category `C = {a, c, t}` with terminal object `t`, parallel arrows
  `f ≠ g : a ⟶ c`, unique arrows `h : c ⟶ t` and `k : a ⟶ t` satisfying `h ∘ f = h ∘ g = k`,
  and proving that `P = y(c) ∈ Ind_κ(C)` fails `κ`-right exactness at the two-point discrete space
  `K = Bool` via HTT Proposition 5.3.2.5 — showing that imposing a terminal object (hence
  `κ`-filteredness for every regular cardinal `κ`) on the base does **not** repair the printed
  inference.

## Direct imports vs. new formalization

* **Direct imports**: `IsKappaRightExact` and HTT Proposition 5.3.2.5
  (`HigherToposTheory.Chapter5.RightExact`), HTT Remark 5.3.2.11 and `rightFibrationClassifier`
  (`HigherToposTheory.Chapter5.ClassifiedRightExactness`), the mounted proof of HTT Proposition
  5.3.5.14 (`HigherToposTheory.Chapter5.IndYonedaColimits`), `spacesπ₀` / `mapπ₀_spacesHom_comp`
  (`HigherToposTheory.Chapter1.SpacesComponents`), and the fiber comparisons
  (`HigherToposTheory.Chapter2.PullbackCategoricalEquivalence`,
  `HigherToposTheory.Chapter3.SharpCategoricalEquivalences`,
  `HigherToposTheory.Chapter4.RepresentableRightFibrations`,
  `HigherToposTheory.Chapter4.RepresentableSpacesFunctors`,
  `HigherToposTheory.Chapter5.CompactYonedaInInd`,
  `HigherToposTheory.Chapter1.SliceNerve`).
* **Adapted from `@Yonoha`'s comment (`#3590#issuecomment-8042363483`)**:
  - `FilteredFork`: the finite 3-object category `{a, c, t}` with terminal object `t`
    (`isTerminal_objT`, `isFinal_nerve_objT`, `isKappaFiltered_nerve_filteredFork`).
  - `not_isKappaFiltered_pullback_twoPointOvercategory` and
    `not_isKappaRightExact_of_valueKan_components`: general point-overcategory obstruction at
    `twoPointSpace = discreteKan (ULift Bool)` for any functor `F : N(C)↑ ⟶ spaces.op` whose
    values at `a, c, t` have nontrivial, subsingleton, and empty `π₀` respectively.
  - Unconditional instantiation for all three models of `P = y(c)`:
    1. the strict discrete representable `strictRepresentableOp`
       (`not_isKappaRightExact_strictRepresentableOp`, `not_isKappaLeftExact_strictRepresentable`);
    2. the literal Book `Ind_κ`-object `yonedaObjCVertex = printedYonedaVertex (mk₀ objC)` and its
       opposite `yonedaPresheafOp` (`isIndObject_yonedaObjC`,
       `not_isKappaRightExact_yonedaPresheafOp`,
       `not_isKappaLeftExact_printedYonedaPresheaf_objC`), even though it preserves all `κ`-small
       colimits existing in `N(C)` (`isColimitDiagram_comp_yonedaPresheafOp`);
    3. the right-fibration classifier `classifiedObjC = rightFibrationClassifier overObjCProjection`
       (`not_isKappaRightExact_classifiedObjC`,
       `exists_isFinal_isKappaFiltered_not_isKappaRightExact_classifier`), directly strengthening
       `ClassifiedRightExactness.exists_isKappaFiltered_not_isKappaRightExact_classifier`.
  - `prop_5_3_5_14_printed_step_counterexample_with_final_base`: direct bridge contrasting the
    failure of the printed step (`¬ IsKappaRightExact yonedaPresheafOp κ`) with the mounted proof
    of Proposition 5.3.5.14 (`isKappaRightExact_yoneda_indObjects` and
    `isColimitDiagram_yoneda_indObjects`) on the same `κ`-filtered category `N(FilteredFork)`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

namespace FilteredBaseRightExactObstruction

/-! ## Section 1: The 3-object filtered fork category `C = {a, c, t}` -/

/-- The underlying 3-element object type `{a, c, t}` of `@Yonoha`'s filtered-base
counterexample (`#3590#issuecomment-8042363483`). -/
inductive FilteredForkObj : Type where
  | a
  | c
  | t
  deriving DecidableEq

/-- The 3-object category `C = {a, c, t}` in universe `u`. -/
abbrev FilteredFork : Type u := ULift.{u} FilteredForkObj

/-- The object `a` of `FilteredFork`. -/
abbrev objA : FilteredFork.{u} := ULift.up FilteredForkObj.a

/-- The object `c` of `FilteredFork`. -/
abbrev objC : FilteredFork.{u} := ULift.up FilteredForkObj.c

/-- The terminal object `t` of `FilteredFork`. -/
abbrev objT : FilteredFork.{u} := ULift.up FilteredForkObj.t

/-- Morphism types of `FilteredFork`:
- `Hom a c = ULift Bool` (two distinct parallel arrows `f`, `g`),
- `Hom a t = PUnit` (`k`), `Hom c t = PUnit` (`h`),
- identities on `a, c, t`, and empty otherwise. -/
@[expose]
def FilteredForkHom (x y : FilteredForkObj) : Type u :=
  match x, y with
  | .a, .a => PUnit.{u + 1}
  | .a, .c => ULift.{u} Bool
  | .a, .t => PUnit.{u + 1}
  | .c, .a => PEmpty.{u + 1}
  | .c, .c => PUnit.{u + 1}
  | .c, .t => PUnit.{u + 1}
  | .t, .a => PEmpty.{u + 1}
  | .t, .c => PEmpty.{u + 1}
  | .t, .t => PUnit.{u + 1}

/-- Identities in `FilteredFork`. -/
@[expose]
def filteredForkId (x : FilteredForkObj) : FilteredForkHom.{u} x x :=
  match x with
  | .a => PUnit.unit
  | .c => PUnit.unit
  | .t => PUnit.unit

/-- Composition in `FilteredFork`, with `h ∘ f = h ∘ g = k`. -/
@[expose]
def filteredForkComp {x y z : FilteredForkObj}
    (φ : FilteredForkHom.{u} x y) (ψ : FilteredForkHom.{u} y z) : FilteredForkHom.{u} x z :=
  match x, y, z, φ, ψ with
  | .a, .a, .a, _, _ => PUnit.unit
  | .a, .a, .c, _, φ => φ
  | .a, .a, .t, _, _ => PUnit.unit
  | .a, .c, .a, _, ψ => PEmpty.elim ψ
  | .a, .c, .c, φ, _ => φ
  | .a, .c, .t, _, _ => PUnit.unit
  | .a, .t, .a, _, ψ => PEmpty.elim ψ
  | .a, .t, .c, _, ψ => PEmpty.elim ψ
  | .a, .t, .t, _, _ => PUnit.unit
  | .c, .a, _, φ, _ => PEmpty.elim φ
  | .c, .c, .a, _, ψ => PEmpty.elim ψ
  | .c, .c, .c, _, _ => PUnit.unit
  | .c, .c, .t, _, _ => PUnit.unit
  | .c, .t, .a, _, ψ => PEmpty.elim ψ
  | .c, .t, .c, _, ψ => PEmpty.elim ψ
  | .c, .t, .t, _, _ => PUnit.unit
  | .t, .a, _, φ, _ => PEmpty.elim φ
  | .t, .c, _, φ, _ => PEmpty.elim φ
  | .t, .t, .a, _, ψ => PEmpty.elim ψ
  | .t, .t, .c, _, ψ => PEmpty.elim ψ
  | .t, .t, .t, _, _ => PUnit.unit

/-- The `SmallCategory` structure on `FilteredFork.{u}`. -/
instance filteredForkSmallCategory : SmallCategory FilteredFork.{u} where
  Hom x y := FilteredForkHom.{u} x.down y.down
  id x := filteredForkId x.down
  comp {x y z} φ ψ := filteredForkComp φ ψ
  id_comp := by
    rintro ⟨x⟩ ⟨y⟩ φ
    cases x <;> cases y
    all_goals cases φ
    all_goals rfl
  comp_id := by
    rintro ⟨x⟩ ⟨y⟩ φ
    cases x <;> cases y
    all_goals cases φ
    all_goals rfl
  assoc := by
    rintro ⟨w⟩ ⟨x⟩ ⟨y⟩ ⟨z⟩ φ ψ χ
    cases w <;> cases x <;> cases y <;> cases z
    all_goals cases φ
    all_goals cases ψ
    all_goals cases χ
    all_goals rfl

/-- The first arrow `f : a ⟶ c`. -/
@[expose] def arrF : objA.{u} ⟶ objC.{u} := ULift.up false

/-- The second arrow `g : a ⟶ c`. -/
@[expose] def arrG : objA.{u} ⟶ objC.{u} := ULift.up true

/-- The unique arrow `h : c ⟶ t`. -/
@[expose] def arrH : objC.{u} ⟶ objT.{u} := PUnit.unit

/-- The unique arrow `k : a ⟶ t`. -/
@[expose] def arrK : objA.{u} ⟶ objT.{u} := PUnit.unit

/-- The two parallel arrows `f, g : a ⟶ c` are distinct. -/
theorem arrF_ne_arrG : arrF.{u} ≠ arrG.{u} := by
  intro h
  have := congrArg ULift.down h
  exact Bool.false_ne_true this

/-- `h ∘ f = k`. -/
theorem arrF_comp_arrH : arrF.{u} ≫ arrH.{u} = arrK.{u} := rfl

/-- `h ∘ g = k`. -/
theorem arrG_comp_arrH : arrG.{u} ≫ arrH.{u} = arrK.{u} := rfl

/-- `objA` has only the identity endomorphism. -/
theorem hom_objA_objA_eq_id (u : objA.{u} ⟶ objA.{u}) : u = 𝟙 objA.{u} := rfl

/-- `objC` has only the identity endomorphism. -/
theorem hom_objC_objC_eq_id (u : objC.{u} ⟶ objC.{u}) : u = 𝟙 objC.{u} := rfl

/-- There are no morphisms `objT ⟶ objC`. -/
instance isEmpty_hom_objT_objC : IsEmpty (objT.{u} ⟶ objC.{u}) :=
  inferInstanceAs (IsEmpty PEmpty.{u + 1})

/-- `objT` is terminal in `FilteredFork`. -/
def isTerminal_objT : Limits.IsTerminal objT.{u} :=
  Limits.IsTerminal.ofUniqueHom
    (fun ⟨x⟩ ↦ by cases x <;> exact PUnit.unit)
    (fun ⟨x⟩ _ ↦ by cases x <;> rfl)

/-- The vertex `objT` is strongly final in `nerve FilteredFork`. -/
theorem isFinal_nerve_objT :
    LeanFormalizations.Quasicategories.IsFinal (nerve FilteredFork.{u})
      (ComposableArrows.mk₀ objT.{u}) :=
  (isFinal_nerve_iff_nonempty_isTerminal objT.{u}).2 ⟨isTerminal_objT.{u}⟩

/-- `nerve FilteredFork` is `κ`-filtered for every regular cardinal `κ`, since `objT` is final. -/
theorem isKappaFiltered_nerve_filteredFork {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve FilteredFork.{u}) κ :=
  isKappaFiltered_of_isFinal hκ (ComposableArrows.mk₀ objT.{u}) isFinal_nerve_objT.{u}

/-- The universe-lifted nerve of `FilteredFork` is `κ`-filtered for every regular cardinal `κ`. -/
theorem isKappaFiltered_ulift_nerve_filteredFork {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})) κ :=
  (isKappaFiltered_iff_shared _ κ).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff (nerve FilteredFork.{u}) κ).2
      ((isKappaFiltered_iff_shared _ κ).1 (isKappaFiltered_nerve_filteredFork hκ)))

noncomputable section

/-! ## Section 2: General point-overcategory obstruction at `K = Bool` (HTT 5.3.2.5) -/

/-- The two-point discrete Kan complex `K = Bool` in `KanCat.{u}`. -/
abbrev twoPointSpace : KanCat.{u} := discreteKan (ULift.{u} Bool)

/-- The two-point discrete space regarded as a vertex of `spaces.{u}.op`. -/
def twoPointSpaceOp : spaces.{u}.op _⦋0⦌ :=
  opObjEquiv.symm (spaces.ofKan twoPointSpace.{u})

/-- The Kan complex assigned by `F : N(FilteredFork)↑ ⟶ spaces.op` to an object `x`. -/
def valueKan (F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op)
    (x : FilteredFork.{u}) : KanCat.{u} :=
  spaces.vertexEquiv (opObjEquiv (F.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ x))))

/-- Build a map of Kan complexes from `twoPointSpace` into `X` sending `false ↦ p₀`, `true ↦ p₁`. -/
private def pairMap {X : KanCat.{u}} (p₀ p₁ : X.obj _⦋0⦌) : twoPointSpace.{u} ⟶ X :=
  ObjectProperty.homMk
    { app := fun n ↦ TypeCat.ofHom fun b ↦
        X.obj.map (n.unop.const ⦋0⦌ 0).op (if b.down then p₁ else p₀)
      naturality := fun m n φ ↦ by
        ext b
        change X.obj.map (n.unop.const ⦋0⦌ 0).op (if b.down then p₁ else p₀) =
          X.obj.map φ (X.obj.map (m.unop.const ⦋0⦌ 0).op (if b.down then p₁ else p₀))
        rw [← Functor.map_comp_apply]
        congr 2 }

private theorem mapπ₀_pairMap_false {X : KanCat.{u}} (p₀ p₁ : X.obj _⦋0⦌) :
    mapπ₀ (pairMap p₀ p₁).hom (π₀.mk (ULift.up false)) = π₀.mk p₀ := by
  change π₀.mk (X.obj.map (⦋0⦌.const ⦋0⦌ 0).op p₀) = π₀.mk p₀
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

private theorem mapπ₀_pairMap_true {X : KanCat.{u}} (p₀ p₁ : X.obj _⦋0⦌) :
    mapπ₀ (pairMap p₀ p₁).hom (π₀.mk (ULift.up true)) = π₀.mk p₁ := by
  change π₀.mk (X.obj.map (⦋0⦌.const ⦋0⦌ 0).op p₁) = π₀.mk p₁
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- Projection of a simplex of `simplicialOvercategory p` restricts its join map to the left
factor. -/
private theorem simplicialOvercategoryProjection_app_eq {K S : SSet.{u}} (p : K ⟶ S)
    (n : SimplexCategory) (v : (simplicialOvercategory p).obj (op n)) :
    (simplicialOvercategoryProjection p).app (op n) v =
      SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj n) K ≫
        (simplicialOvercategorySimplexEquiv p n v).val) := by
  have h := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm v))
  rw [simplicialOvercategoryHomEquiv_stdSimplex] at h
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ simplicialOvercategoryProjection p) =
    SSet.yonedaEquiv (simplicialJoinInl _ K ≫ (simplicialOvercategorySimplexEquiv p n
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm v))).val) at h
  rw [Equiv.apply_symm_apply] at h
  simpa [SSet.yonedaEquiv_comp] using h

/-- An edge `e : x ⟶ y` in a simplicial set `S` determines a vertex of `S_{/y}` projecting to `x`. -/
private def pointOverVertexOfEdge {S : SSet.{u}} {x y : S _⦋0⦌} (e : SSet.Edge x y) :
    (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌ :=
  (simplicialOvercategorySimplexEquiv (SSet.const y) ⦋0⦌).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge, by
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      have h0 : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      rw [h0]
      change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge) =
        SSet.yonedaEquiv (SSet.const y)
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, e.tgt_eq]⟩

private theorem pointOverVertexOfEdge_proj {S : SSet.{u}} {x y : S _⦋0⦌} (e : SSet.Edge x y) :
    (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)).app (op ⦋0⦌)
      (pointOverVertexOfEdge e) = x := by
  rw [simplicialOvercategoryProjection_app_eq]
  dsimp only [pointOverVertexOfEdge]
  rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inl]
  have h1 : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    ext i; fin_cases i; rfl
  rw [h1]
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge) = x
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]

/-- Recover the edge `x ⟶ y` underlying a vertex of `S_{/y}`. -/
private def pointOverVertexEdge {S : SSet.{u}} {y : S _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
    SSet.Edge
      ((simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)).app (op ⦋0⦌) v)
      y := by
  let f := (simplicialOvercategorySimplexEquiv (SSet.const y) ⦋0⦌ v).val
  let e1 : S _⦋1⦌ := SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ f)
  refine SSet.Edge.mk e1 ?_ ?_
  · rw [simplicialOvercategoryProjection_app_eq]
    have h1 : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i; rfl
    change S.δ 1 (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ f)) =
      SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ f)
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      (simplicialJoinStdIso 0 0).inv ≫ f) = _
    rw [← h1, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]
  · have h0 : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      ext i; fin_cases i; rfl
    change S.δ 0 (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ f)) = y
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso 0 0).inv ≫ f) = y
    rw [← h0, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
      (simplicialOvercategorySimplexEquiv (SSet.const y) ⦋0⦌ v).property, SSet.yonedaEquiv_const]

private theorem pointOverVertexEdge_ofEdge {S : SSet.{u}} {x y : S _⦋0⦌} (e : SSet.Edge x y) :
    (pointOverVertexEdge (pointOverVertexOfEdge e)).edge = e.edge := by
  change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ (simplicialJoinStdIso 0 0).hom ≫
    SSet.yonedaEquiv.symm e.edge) = e.edge
  rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

/-- A 1-simplex (edge) of `S_{/y}` yields a 2-simplex of `S` witnessing a composition triangle
whose sides are the projected base edge, the target vertex's edge to `y`, and the source vertex's
edge to `y`. -/
private def pointOverEdgeCompStruct {S : SSet.{u}} {y : S _⦋0⦌}
    (α : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)) _⦋1⦌) :
    SSet.Edge.CompStruct
      (SSet.Edge.mk'
        ((simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ S)).app (op ⦋1⦌) α))
      (SSet.Edge.mk (pointOverVertexEdge ((simplicialOvercategory (SSet.const y)).δ 0 α)).edge
        ((pointOverVertexEdge _).src_eq.trans
          (SSet.δ_naturality_apply (simplicialOvercategoryProjection (SSet.const y)) 0 α))
        (pointOverVertexEdge _).tgt_eq)
      (SSet.Edge.mk (pointOverVertexEdge ((simplicialOvercategory (SSet.const y)).δ 1 α)).edge
        ((pointOverVertexEdge _).src_eq.trans
          (SSet.δ_naturality_apply (simplicialOvercategoryProjection (SSet.const y)) 1 α))
        (pointOverVertexEdge _).tgt_eq) := by
  let f := (simplicialOvercategorySimplexEquiv (SSet.const y) ⦋1⦌ α).val
  let σ : S _⦋2⦌ := SSet.yonedaEquiv ((simplicialJoinStdIso 1 0).inv ≫ f)
  refine SSet.Edge.CompStruct.mk σ ?_ ?_ ?_
  · change S.δ 2 (SSet.yonedaEquiv ((simplicialJoinStdIso 1 0).inv ≫ f)) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋1⦌) α
    rw [simplicialOvercategoryProjection_app_eq]
    have h2 : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
      (simplicialJoinStdIso 1 0).inv ≫ f) = _
    rw [← h2, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]
  · have h0 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
        SimplexCategory.δ (0 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    change S.δ 0 (SSet.yonedaEquiv ((simplicialJoinStdIso 1 0).inv ≫ f)) =
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.stdSimplex.δ 0 ×ₘ 𝟙 Δ[0]) ≫ f)
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      (simplicialJoinStdIso 1 0).inv ≫ f) = _
    rw [← h0]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    change stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) =
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 1 0).hom)
    rw [hnat, Iso.inv_hom_id_assoc]
  · have h1 : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
        SimplexCategory.δ (1 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    change S.δ 1 (SSet.yonedaEquiv ((simplicialJoinStdIso 1 0).inv ≫ f)) =
      SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.stdSimplex.δ 1 ×ₘ 𝟙 Δ[0]) ≫ f)
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      (simplicialJoinStdIso 1 0).inv ≫ f) = _
    rw [← h1]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    change stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) =
      (simplicialJoinStdIso 0 0).inv ≫
        (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso 1 0).hom)
    rw [hnat, Iso.inv_hom_id_assoc]

/-- Opposite of an edge in `S.op` is an edge in `S` with reversed endpoints. -/
private def unopEdge {S : SSet.{u}} {x y : S.op _⦋0⦌} (e : SSet.Edge x y) :
    SSet.Edge (opObjEquiv y) (opObjEquiv x) :=
  SSet.Edge.mk (opObjEquiv e.edge)
    (by
      have h := SSet.δ_opObjEquiv (X := S) (i := (1 : Fin 2)) e.edge
      change S.δ 1 (opObjEquiv e.edge) = opObjEquiv y
      rw [h]
      exact congrArg opObjEquiv e.tgt_eq)
    (by
      have h := SSet.δ_opObjEquiv (X := S) (i := (0 : Fin 2)) e.edge
      change S.δ 0 (opObjEquiv e.edge) = opObjEquiv x
      rw [h]
      exact congrArg opObjEquiv e.src_eq)

/-- Opposite of a 2-simplex composition structure in `S.op` is a reversed composition structure
in `S`. -/
private def unopCompStruct {S : SSet.{u}} {x y z : S.op _⦋0⦌}
    {e : SSet.Edge x y} {f : SSet.Edge y z} {g : SSet.Edge x z}
    (h : SSet.Edge.CompStruct e f g) :
    SSet.Edge.CompStruct (unopEdge f) (unopEdge e) (unopEdge g) :=
  SSet.Edge.CompStruct.mk (opObjEquiv h.simplex)
    (by
      change S.δ 2 (opObjEquiv h.simplex) = opObjEquiv f.edge
      rw [SSet.δ_opObjEquiv]
      exact congrArg opObjEquiv h.d₀)
    (by
      change S.δ 0 (opObjEquiv h.simplex) = opObjEquiv e.edge
      rw [SSet.δ_opObjEquiv]
      exact congrArg opObjEquiv h.d₂)
    (by
      change S.δ 1 (opObjEquiv h.simplex) = opObjEquiv g.edge
      rw [SSet.δ_opObjEquiv]
      exact congrArg opObjEquiv h.d₁)

/-- A `κ`-filtered simplicial set has the cospan property on pairs of vertices: any two vertices
admit edges into a common target vertex. -/
private theorem exists_cospan_of_isKappaFiltered {E : SSet.{u}} {κ : Cardinal.{v}}
    (hE : IsKappaFiltered E κ) (v₁ v₂ : E _⦋0⦌) :
    ∃ (w : E _⦋0⦌) (α₁ α₂ : E _⦋1⦌),
      E.δ 1 α₁ = v₁ ∧ E.δ 0 α₁ = w ∧ E.δ 1 α₂ = v₂ ∧ E.δ 0 α₂ = w := by
  let K : SSet.{u} := (SimplicialObject.const (Type u)).obj (ULift.{u} Bool)
  have hK : HasCardinalLT K.N κ := by
    refine (hasCardinalLT_of_finite Bool κ hE.2.1.aleph0_le).of_injective
      (fun s : K.N ↦ s.simplex.down) ?_
    intro x y hxy
    have hdim : ∀ (k : ℕ) (c : K _⦋k⦌), c ∈ K.nonDegenerate k → k = 0 := by
      intro k c hc
      cases k with
      | zero => rfl
      | succ k =>
        exfalso
        apply hc
        rw [SSet.mem_degenerate_iff]
        exact ⟨k, Nat.lt_succ_self k, SimplexCategory.σ (0 : Fin (k + 1)), inferInstance, c, rfl⟩
    obtain ⟨n, a, rfl⟩ := x.mk_surjective
    obtain ⟨m, b, rfl⟩ := y.mk_surjective
    obtain rfl : n = 0 := hdim n a.val a.property
    obtain rfl : m = 0 := hdim m b.val b.property
    exact (SSet.N.ext_iff _ _).2 ((SSet.S.ext_iff _ _).2 (ULift.ext hxy))
  let d : K ⟶ E :=
    { app := fun n ↦ TypeCat.ofHom fun b ↦
        E.map (n.unop.const ⦋0⦌ 0).op (if b.down then v₂ else v₁)
      naturality := fun m n φ ↦ by
        ext b
        change E.map (n.unop.const ⦋0⦌ 0).op (if b.down then v₂ else v₁) =
          E.map φ (E.map (m.unop.const ⦋0⦌ 0).op (if b.down then v₂ else v₁))
        rw [← Functor.map_comp_apply]
        congr 2 }
  obtain ⟨g, hg⟩ := hE.2.2 hK d
  let w : E _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ g)
  let i₁ : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (ULift.up false)
  let i₂ : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (ULift.up true)
  let m₁ : (Δ[1] : SSet.{u}) ⟶ E :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (i₁ ×ₘ 𝟙 Δ[0]) ≫ g
  let m₂ : (Δ[1] : SSet.{u}) ⟶ E :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (i₂ ×ₘ 𝟙 Δ[0]) ≫ g
  have h1 : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    ext i; fin_cases i; rfl
  have h0 : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
    ext i; fin_cases i; rfl
  have hnl₁ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialJoinBifunctor.map (i₁ ×ₘ 𝟙 Δ[0]) ≫ g = i₁ ≫ d := by
    have h := congrArg (· ≫ g) (simplicialJoinInl_naturality i₁ (𝟙 (Δ[0] : SSet.{u})))
    exact (Category.assoc _ _ _).symm.trans
      (h.trans ((Category.assoc _ _ _).trans (congrArg (i₁ ≫ ·) hg)))
  have hnr₁ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialJoinBifunctor.map (i₁ ×ₘ 𝟙 Δ[0]) ≫ g = simplicialRightConePoint.app K ≫ g := by
    have h := congrArg (· ≫ g) (simplicialJoinInr_naturality i₁ (𝟙 (Δ[0] : SSet.{u})))
    exact (Category.assoc _ _ _).symm.trans (h.trans (by rw [Category.id_comp]; rfl))
  have hnl₂ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialJoinBifunctor.map (i₂ ×ₘ 𝟙 Δ[0]) ≫ g = i₂ ≫ d := by
    have h := congrArg (· ≫ g) (simplicialJoinInl_naturality i₂ (𝟙 (Δ[0] : SSet.{u})))
    exact (Category.assoc _ _ _).symm.trans
      (h.trans ((Category.assoc _ _ _).trans (congrArg (i₂ ≫ ·) hg)))
  have hnr₂ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialJoinBifunctor.map (i₂ ×ₘ 𝟙 Δ[0]) ≫ g = simplicialRightConePoint.app K ≫ g := by
    have h := congrArg (· ≫ g) (simplicialJoinInr_naturality i₂ (𝟙 (Δ[0] : SSet.{u})))
    exact (Category.assoc _ _ _).symm.trans (h.trans (by rw [Category.id_comp]; rfl))
  refine ⟨w, SSet.yonedaEquiv m₁, SSet.yonedaEquiv m₂, ?_, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ m₁) = v₁
    rw [← h1, ← simplicialJoinStdIso_inl]
    dsimp only [m₁]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hnl₁, SSet.const_comp, SSet.yonedaEquiv_const]
    change E.map (⦋0⦌.const ⦋0⦌ 0).op v₁ = v₁
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ m₁) = w
    rw [← h0, ← simplicialJoinStdIso_inr]
    dsimp only [m₁, w]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hnr₁]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ m₂) = v₂
    rw [← h1, ← simplicialJoinStdIso_inl]
    dsimp only [m₂]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hnl₂, SSet.const_comp, SSet.yonedaEquiv_const]
    change E.map (⦋0⦌.const ⦋0⦌ 0).op v₂ = v₂
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ m₂) = w
    rw [← h0, ← simplicialJoinStdIso_inr]
    dsimp only [m₂, w]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hnr₂]

/-- Build an edge of `spaces.{u}.op` from a vertex `x` to `twoPointSpaceOp` out of a map
`twoPointSpace ⟶ spaces.vertexEquiv (opObjEquiv x)`. -/
private def opEdgeFromTwoPoint {x : spaces.{u}.op _⦋0⦌}
    (φ : twoPointSpace.{u} ⟶ spaces.vertexEquiv (opObjEquiv x)) :
    SSet.Edge x twoPointSpaceOp.{u} := by
  let e : SSet.Edge (spaces.ofKan twoPointSpace.{u}) (opObjEquiv x) :=
    SSet.Edge.mk (spacesEdgeOfHom φ).edge (spacesEdgeOfHom φ).src_eq
      ((spacesEdgeOfHom φ).tgt_eq.trans (spaces.ofKan_vertexEquiv _))
  refine SSet.Edge.mk (opObjEquiv.symm e.edge) ?_ ?_
  · apply opObjEquiv.injective
    have h := SSet.δ_opObjEquiv (X := spaces.{u}) (i := (0 : Fin 2)) (opObjEquiv.symm e.edge)
    rw [show (1 : Fin 2) = Fin.rev (0 : Fin 2) from rfl, ← h, Equiv.apply_symm_apply]
    exact e.tgt_eq
  · apply opObjEquiv.injective
    have h := SSet.δ_opObjEquiv (X := spaces.{u}) (i := (1 : Fin 2)) (opObjEquiv.symm e.edge)
    rw [show (0 : Fin 2) = Fin.rev (1 : Fin 2) from rfl, ← h, Equiv.apply_symm_apply,
      twoPointSpaceOp, Equiv.apply_symm_apply]
    exact e.src_eq

private theorem spacesHom_unop_opEdgeFromTwoPoint {x : spaces.{u}.op _⦋0⦌}
    (φ : twoPointSpace.{u} ⟶ spaces.vertexEquiv (opObjEquiv x))
    (e' : SSet.Edge (spaces.ofKan twoPointSpace.{u}) (opObjEquiv x))
    (he' : e'.edge = opObjEquiv (opEdgeFromTwoPoint φ).edge) :
    mapπ₀ (spacesHom e').hom = mapπ₀ φ.hom := by
  have hgen : ∀ (y : spaces.{u} _⦋0⦌) (X : KanCat.{u}) (hy : y = spaces.ofKan X)
      (ψ : twoPointSpace.{u} ⟶ X)
      (e : SSet.Edge (spaces.ofKan twoPointSpace.{u}) y)
      (_ : e.edge = (spacesEdgeOfHom ψ).edge),
      mapπ₀ (spacesHom e).hom =
        mapπ₀ (ψ ≫ eqToHom (by rw [hy, spaces.vertexEquiv_ofKan])).hom := by
    intro y X hy ψ e he
    subst hy
    have heq : e = spacesEdgeOfHom ψ := SSet.Edge.ext he
    subst heq
    rw [spacesHom_spacesEdgeOfHom ψ]
    exact congrArg (fun f : twoPointSpace.{u} ⟶ X ↦ mapπ₀ f.hom) (Category.comp_id ψ).symm
  have hx : opObjEquiv x = spaces.ofKan (spaces.vertexEquiv (opObjEquiv x)) :=
    (spaces.ofKan_vertexEquiv _).symm
  have h := hgen (opObjEquiv x) (spaces.vertexEquiv (opObjEquiv x)) hx φ e'
    (he'.trans (Equiv.apply_symm_apply _ _))
  simpa using h

/-- Comparing `mapπ₀ (spacesHom _)` across equal source vertices of `spaces`. -/
private theorem mapπ₀_spacesHom_eq_of_src_eq {x₁ x₂ y : spaces.{u} _⦋0⦌}
    (hx : x₁ = x₂) (e₁ : SSet.Edge x₁ y) (e₂ : SSet.Edge x₂ y) (he : e₁.edge = e₂.edge)
    (a : π₀ (spaces.vertexEquiv x₁).obj) :
    mapπ₀ (spacesHom e₁).hom a =
      mapπ₀ (spacesHom e₂).hom (cast (congrArg (fun x ↦ π₀ (spaces.vertexEquiv x).obj) hx) a) := by
  subst hx
  have : e₁ = e₂ := SSet.Edge.ext he
  subst this
  rfl

/-- **Core point-overcategory obstruction at `K = Bool` (adapted from `@Yonoha`,
`#3590#issuecomment-8042363483`)**.

Let `F : N(FilteredFork)↑ ⟶ spaces.op` be any functor whose Kan-complex values at `a, c, t` satisfy:
1. `π₀ (valueKan F objA)` is nontrivial (at least two path components, e.g. `f` and `g`),
2. `π₀ (valueKan F objC)` is a subsingleton (e.g. `{id_c}`),
3. `π₀ (valueKan F objT)` is empty (no morphisms `t ⟶ c`).

Then for **every** cardinal `κ` (in particular every regular cardinal `κ`), the point-overcategory
pullback `N(FilteredFork)↑ ×_{spaces.op} (spaces.op)_{/K}` at the two-point discrete space
`K = Bool` is **not** `κ`-filtered. -/
theorem not_isKappaFiltered_pullback_twoPointOvercategory
    (F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op)
    (hA : Nontrivial (π₀ (valueKan F objA.{u}).obj))
    (hC : Subsingleton (π₀ (valueKan F objC.{u}).obj))
    (hT : IsEmpty (π₀ (valueKan F objT.{u}).obj))
    {κ : Cardinal.{v}} :
    ¬ IsKappaFiltered
      (pullback F (simplicialOvercategoryProjection
        (SSet.const twoPointSpaceOp.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op))) κ := by
  intro hE
  obtain ⟨c₀, c₁, hc⟩ := hA.exists_pair_ne
  obtain ⟨p₀, rfl⟩ := π₀.mk_surjective c₀
  obtain ⟨p₁, rfl⟩ := π₀.mk_surjective c₁
  let p := simplicialOvercategoryProjection
    (SSet.const twoPointSpaceOp.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op)
  let a₀ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ objA.{u})
  let e₁ : SSet.Edge (F.app (op ⦋0⦌) a₀) twoPointSpaceOp.{u} :=
    opEdgeFromTwoPoint (pairMap p₀ p₁)
  let e₂ : SSet.Edge (F.app (op ⦋0⦌) a₀) twoPointSpaceOp.{u} :=
    opEdgeFromTwoPoint (pairMap p₁ p₀)
  let v₁ : (pullback F p) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const a₀) (SSet.const (pointOverVertexOfEdge e₁)) (by
      rw [SSet.const_comp, SSet.const_comp, pointOverVertexOfEdge_proj]))
  let v₂ : (pullback F p) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const a₀) (SSet.const (pointOverVertexOfEdge e₂)) (by
      rw [SSet.const_comp, SSet.const_comp, pointOverVertexOfEdge_proj]))
  obtain ⟨w, α₁, α₂, hα₁_src, hα₁_tgt, hα₂_src, hα₂_tgt⟩ :=
    exists_cospan_of_isKappaFiltered hE v₁ v₂
  let u₁ : ComposableArrows FilteredFork.{u} 1 := ((pullback.fst F p).app (op ⦋1⦌) α₁).down
  let u₂ : ComposableArrows FilteredFork.{u} 1 := ((pullback.fst F p).app (op ⦋1⦌) α₂).down
  let β₁ := (pullback.snd F p).app (op ⦋1⦌) α₁
  let β₂ := (pullback.snd F p).app (op ⦋1⦌) α₂
  let z : FilteredFork.{u} := (((pullback.fst F p).app (op ⦋0⦌) w).down).obj 0
  have hv₁_fst : (pullback.fst F p).app (op ⦋0⦌) v₁ = a₀ := by
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst F p) = a₀
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have hv₂_fst : (pullback.fst F p).app (op ⦋0⦌) v₂ = a₀ := by
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst F p) = a₀
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have hv₁_snd : (pullback.snd F p).app (op ⦋0⦌) v₁ = pointOverVertexOfEdge e₁ := by
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd F p) = _
    rw [pullback.lift_snd, SSet.yonedaEquiv_const]
  have hv₂_snd : (pullback.snd F p).app (op ⦋0⦌) v₂ = pointOverVertexOfEdge e₂ := by
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd F p) = _
    rw [pullback.lift_snd, SSet.yonedaEquiv_const]
  have hu₁_src : u₁.obj 0 = objA.{u} :=
    congrArg (fun s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})) _⦋0⦌ ↦
      s.down.obj 0) ((SSet.δ_naturality_apply (pullback.fst F p) 1 α₁).symm.trans
        ((congrArg ((pullback.fst F p).app (op ⦋0⦌)) hα₁_src).trans hv₁_fst))
  have hu₂_src : u₂.obj 0 = objA.{u} :=
    congrArg (fun s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})) _⦋0⦌ ↦
      s.down.obj 0) ((SSet.δ_naturality_apply (pullback.fst F p) 1 α₂).symm.trans
        ((congrArg ((pullback.fst F p).app (op ⦋0⦌)) hα₂_src).trans hv₂_fst))
  have hu₁_tgt : u₁.obj 1 = z :=
    congrArg (fun s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})) _⦋0⦌ ↦
      s.down.obj 0) ((SSet.δ_naturality_apply (pullback.fst F p) 0 α₁).symm.trans
        (congrArg ((pullback.fst F p).app (op ⦋0⦌)) hα₁_tgt))
  have hu₂_tgt : u₂.obj 1 = z :=
    congrArg (fun s : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})) _⦋0⦌ ↦
      s.down.obj 0) ((SSet.δ_naturality_apply (pullback.fst F p) 0 α₂).symm.trans
        (congrArg ((pullback.fst F p).app (op ⦋0⦌)) hα₂_tgt))
  have hcomp₁ := mapπ₀_spacesHom_comp (unopCompStruct (pointOverEdgeCompStruct β₁))
  have hβ₁_src : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₁ =
      pointOverVertexOfEdge e₁ :=
    (SSet.δ_naturality_apply (pullback.snd F p) 1 α₁).symm.trans
      ((congrArg ((pullback.snd F p).app (op ⦋0⦌)) hα₁_src).trans hv₁_snd)
  have hβ₂_src : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₂ =
      pointOverVertexOfEdge e₂ :=
    (SSet.δ_naturality_apply (pullback.snd F p) 1 α₂).symm.trans
      ((congrArg ((pullback.snd F p).app (op ⦋0⦌)) hα₂_src).trans hv₂_snd)
  have hβ₁_tgt : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β₁ =
      (pullback.snd F p).app (op ⦋0⦌) w :=
    (SSet.δ_naturality_apply (pullback.snd F p) 0 α₁).symm.trans
      (congrArg ((pullback.snd F p).app (op ⦋0⦌)) hα₁_tgt)
  have hβ₂_tgt : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β₂ =
      (pullback.snd F p).app (op ⦋0⦌) w :=
    (SSet.δ_naturality_apply (pullback.snd F p) 0 α₂).symm.trans
      (congrArg ((pullback.snd F p).app (op ⦋0⦌)) hα₂_tgt)
  have hw_proj : p.app (op ⦋0⦌) ((pullback.snd F p).app (op ⦋0⦌) w) =
      F.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ z)) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := F) (g := p)) (op ⦋0⦌)) w
    have hz : (pullback.fst F p).app (op ⦋0⦌) w = ULift.up (ComposableArrows.mk₀ z) :=
      ULift.ext (ComposableArrows.ext₀ rfl)
    exact h1.symm.trans (congrArg (F.app (op ⦋0⦌)) hz)
  have hβ₁_p_src : p.app (op ⦋0⦌) ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₁) =
      F.app (op ⦋0⦌) a₀ := by
    rw [hβ₁_src, pointOverVertexOfEdge_proj]
  have hβ₁_p_tgt : p.app (op ⦋0⦌) ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β₁) =
      F.app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ z)) := by
    rw [hβ₁_tgt, hw_proj]
  rcases z with ⟨z₀⟩
  cases z₀ with
  | t =>
    have hval : spaces.vertexEquiv (opObjEquiv (spaces.{u}.op.δ 0 (p.app (op ⦋1⦌) β₁))) =
        valueKan F objT.{u} := by
      have h := (SSet.δ_naturality_apply p 0 β₁).symm.trans hβ₁_p_tgt
      unfold valueKan; rw [h]
    let eW := unopEdge (SSet.Edge.mk
      (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β₁)).edge
      ((pointOverVertexEdge _).src_eq.trans (SSet.δ_naturality_apply p 0 β₁))
      (pointOverVertexEdge _).tgt_eq)
    have hpt : π₀ (spaces.vertexEquiv (opObjEquiv (spaces.{u}.op.δ 0 (p.app (op ⦋1⦌) β₁)))).obj :=
      mapπ₀ (spacesHom eW).hom (π₀.mk (ULift.up false))
    exact hT.false (cast (congrArg (fun X : KanCat.{u} ↦ π₀ X.obj) hval) hpt)
  | c =>
    have hvalC : spaces.vertexEquiv (opObjEquiv (spaces.{u}.op.δ 0 (p.app (op ⦋1⦌) β₁))) =
        valueKan F objC.{u} := by
      have h := (SSet.δ_naturality_apply p 0 β₁).symm.trans hβ₁_p_tgt
      unfold valueKan; rw [h]
    have hSub : Subsingleton
        (π₀ (spaces.vertexEquiv (opObjEquiv (spaces.{u}.op.δ 0 (p.app (op ⦋1⦌) β₁)))).obj) := by
      rw [hvalC]; exact hC
    have hEqComp := congrFun hcomp₁ (π₀.mk (ULift.up false))
    have hEqComp' := congrFun hcomp₁ (π₀.mk (ULift.up true))
    change mapπ₀ ((spacesHom _).hom ≫ (spacesHom _).hom) _ = _ at hEqComp hEqComp'
    rw [mapπ₀_comp_apply] at hEqComp hEqComp'
    have hMid :
        mapπ₀ (spacesHom (unopEdge (SSet.Edge.mk
          (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β₁)).edge
          ((pointOverVertexEdge _).src_eq.trans (SSet.δ_naturality_apply p 0 β₁))
          (pointOverVertexEdge _).tgt_eq))).hom (π₀.mk (ULift.up false)) =
        mapπ₀ (spacesHom (unopEdge (SSet.Edge.mk
          (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β₁)).edge
          ((pointOverVertexEdge _).src_eq.trans (SSet.δ_naturality_apply p 0 β₁))
          (pointOverVertexEdge _).tgt_eq))).hom (π₀.mk (ULift.up true)) :=
      Subsingleton.elim _ _
    have hSame :
        mapπ₀ (spacesHom (unopEdge (SSet.Edge.mk
          (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₁)).edge
          ((pointOverVertexEdge _).src_eq.trans (SSet.δ_naturality_apply p 1 β₁))
          (pointOverVertexEdge _).tgt_eq))).hom (π₀.mk (ULift.up false)) =
        mapπ₀ (spacesHom (unopEdge (SSet.Edge.mk
          (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₁)).edge
          ((pointOverVertexEdge _).src_eq.trans (SSet.δ_naturality_apply p 1 β₁))
          (pointOverVertexEdge _).tgt_eq))).hom (π₀.mk (ULift.up true)) := by
      rw [← hEqComp, ← hEqComp', hMid]
    have hp1 : spaces.{u}.op.δ 1 (p.app (op ⦋1⦌) β₁) = F.app (op ⦋0⦌) a₀ :=
      (SSet.δ_naturality_apply p 1 β₁).symm.trans hβ₁_p_src
    have he1_eq :
        (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₁)).edge =
          e₁.edge := by
      rw [hβ₁_src, pointOverVertexEdge_ofEdge]
    let e_src := unopEdge (SSet.Edge.mk
      (pointOverVertexEdge ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β₁)).edge
      ((pointOverVertexEdge _).src_eq.trans (SSet.δ_naturality_apply p 1 β₁))
      (pointOverVertexEdge _).tgt_eq)
    have he_src_cast :
        ∀ (x' : spaces.{u}.op _⦋0⦌) (hx' : x' = F.app (op ⦋0⦌) a₀)
          (e : SSet.Edge (spaces.ofKan twoPointSpace.{u}) (opObjEquiv x'))
          (_ : e.edge = opObjEquiv e₁.edge),
          mapπ₀ (spacesHom e).hom (π₀.mk (ULift.up false)) =
            mapπ₀ (spacesHom e).hom (π₀.mk (ULift.up true)) → False := by
      intro x' hx' e he hEq
      subst hx'
      have hmap := spacesHom_unop_opEdgeFromTwoPoint (pairMap p₀ p₁) e he
      have hf := (congrFun hmap (π₀.mk (ULift.up false))).trans (mapπ₀_pairMap_false p₀ p₁)
      have ht := (congrFun hmap (π₀.mk (ULift.up true))).trans (mapπ₀_pairMap_true p₀ p₁)
      exact hc (hf.symm.trans (hEq.trans ht))
    have hKeq : spaces.ofKan twoPointSpace.{u} = opObjEquiv twoPointSpaceOp.{u} :=
      (Equiv.apply_symm_apply opObjEquiv _).symm
    let e_cast : SSet.Edge (spaces.ofKan twoPointSpace.{u}) (opObjEquiv (spaces.{u}.op.δ 1 (p.app (op ⦋1⦌) β₁))) :=
      SSet.Edge.mk e_src.edge (e_src.src_eq.trans hKeq.symm) e_src.tgt_eq
    have hcast_f : cast (congrArg (fun x ↦ π₀ (spaces.vertexEquiv x).obj) hKeq)
        (π₀.mk (ULift.up false) : π₀ (spaces.vertexEquiv (spaces.ofKan twoPointSpace.{u})).obj) =
        (π₀.mk (ULift.up false) : π₀ (spaces.vertexEquiv (opObjEquiv twoPointSpaceOp.{u})).obj) := by
      cases hKeq; rfl
    have hcast_t : cast (congrArg (fun x ↦ π₀ (spaces.vertexEquiv x).obj) hKeq)
        (π₀.mk (ULift.up true) : π₀ (spaces.vertexEquiv (spaces.ofKan twoPointSpace.{u})).obj) =
        (π₀.mk (ULift.up true) : π₀ (spaces.vertexEquiv (opObjEquiv twoPointSpaceOp.{u})).obj) := by
      cases hKeq; rfl
    exact he_src_cast _ hp1 e_cast (congrArg opObjEquiv he1_eq) (by
      rw [mapπ₀_spacesHom_eq_of_src_eq hKeq e_cast e_src rfl, hcast_f,
        mapπ₀_spacesHom_eq_of_src_eq hKeq e_cast e_src rfl, hcast_t]
      exact hSame)
  | a =>
    have hsubA : ∀ (x y : FilteredFork.{u}), x = objA.{u} → y = objA.{u} → Subsingleton (x ⟶ y) := by
      intro x y hx hy; subst hx hy; exact inferInstanceAs (Subsingleton PUnit.{u + 1})
    have hu_deg : ∀ (u : ComposableArrows FilteredFork.{u} 1),
        u.obj 0 = objA.{u} → u.obj 1 = objA.{u} →
        u = (nerve FilteredFork.{u}).σ 0 (ComposableArrows.mk₀ objA.{u}) := by
      intro u h0 h1
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j φ ↦ ?_)
      · fin_cases i
        · exact h0
        · exact h1
      · have hi : u.obj i = objA.{u} := by fin_cases i <;> assumption
        have hj : u.obj j = objA.{u} := by fin_cases j <;> assumption
        exact (hsubA _ _ hi hj).elim _ _
    have hu₁_deg : u₁ = (nerve FilteredFork.{u}).σ 0 (ComposableArrows.mk₀ objA.{u}) :=
      hu_deg u₁ hu₁_src hu₁_tgt
    have hu₂_deg : u₂ = (nerve FilteredFork.{u}).σ 0 (ComposableArrows.mk₀ objA.{u}) :=
      hu_deg u₂ hu₂_src hu₂_tgt
    have hβ₁_deg : p.app (op ⦋1⦌) β₁ = spaces.{u}.op.σ 0 (F.app (op ⦋0⦌) a₀) := by
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := F) (g := p)) (op ⦋1⦌)) α₁
      have hfst : (pullback.fst F p).app (op ⦋1⦌) α₁ =
          ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})).σ 0 a₀ :=
        ULift.ext hu₁_deg
      change ((pullback.snd F p ≫ p).app (op ⦋1⦌)) α₁ = _
      rw [← hcond]
      change F.app (op ⦋1⦌) ((pullback.fst F p).app (op ⦋1⦌) α₁) = _
      rw [hfst]
      exact SSet.σ_naturality_apply F 0 a₀
    have hβ₂_deg : p.app (op ⦋1⦌) β₂ = spaces.{u}.op.σ 0 (F.app (op ⦋0⦌) a₀) := by
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := F) (g := p)) (op ⦋1⦌)) α₂
      have hfst : (pullback.fst F p).app (op ⦋1⦌) α₂ =
          ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})).σ 0 a₀ :=
        ULift.ext hu₂_deg
      change ((pullback.snd F p ≫ p).app (op ⦋1⦌)) α₂ = _
      rw [← hcond]
      change F.app (op ⦋1⦌) ((pullback.fst F p).app (op ⦋1⦌) α₂) = _
      rw [hfst]
      exact SSet.σ_naturality_apply F 0 a₀
    have hdeg_eq : ∀ (β : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})) _⦋1⦌)
        (hβ : p.app (op ⦋1⦌) β = spaces.{u}.op.σ 0 (F.app (op ⦋0⦌) a₀))
        (φ : twoPointSpace.{u} ⟶ valueKan F objA.{u})
        (hsrc : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β =
          pointOverVertexOfEdge (opEdgeFromTwoPoint φ))
        (htgt : (simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β =
          (pullback.snd F p).app (op ⦋0⦌) w),
        mapπ₀ φ.hom (π₀.mk (ULift.up false)) =
          mapπ₀ (spacesHom (unopEdge (SSet.Edge.mk
            (pointOverVertexEdge ((pullback.snd F p).app (op ⦋0⦌) w)).edge
            ((pointOverVertexEdge _).src_eq.trans hw_proj)
            (pointOverVertexEdge _).tgt_eq))).hom (π₀.mk (ULift.up false)) := by
      intro β hβ φ hsrc htgt
      have htri := congrFun (mapπ₀_spacesHom_comp (unopCompStruct (pointOverEdgeCompStruct β)))
        (π₀.mk (ULift.up false))
      change mapπ₀ ((spacesHom _).hom ≫ (spacesHom _).hom) _ = _ at htri
      rw [mapπ₀_comp_apply] at htri
      have hδ0 : spaces.{u}.op.δ 0 (p.app (op ⦋1⦌) β) = F.app (op ⦋0⦌) a₀ := by
        rw [hβ]; exact (SSet.Edge.id (F.app (op ⦋0⦌) a₀)).tgt_eq
      have hδ1 : spaces.{u}.op.δ 1 (p.app (op ⦋1⦌) β) = F.app (op ⦋0⦌) a₀ := by
        rw [hβ]; exact (SSet.Edge.id (F.app (op ⦋0⦌) a₀)).src_eq
      have hid_edge : ∀ (x₀ x₁ : spaces.{u}.op _⦋0⦌)
          (hx₀ : x₀ = F.app (op ⦋0⦌) a₀) (hx₁ : x₁ = F.app (op ⦋0⦌) a₀)
          (s : spaces.{u}.op _⦋1⦌) (hs : s = spaces.{u}.op.σ 0 (F.app (op ⦋0⦌) a₀))
          (e_base : SSet.Edge x₁ x₀) (he_base : e_base.edge = s)
          (e_tgt : SSet.Edge x₀ twoPointSpaceOp.{u})
          (e_src : SSet.Edge x₁ twoPointSpaceOp.{u})
          (he_src : e_src.edge = (opEdgeFromTwoPoint φ).edge)
          (he_tgt : e_tgt.edge = (pointOverVertexEdge ((pullback.snd F p).app (op ⦋0⦌) w)).edge)
          (hcomp : mapπ₀ (spacesHom (unopEdge e_base)).hom
            (mapπ₀ (spacesHom (unopEdge e_tgt)).hom (π₀.mk (ULift.up false))) =
            mapπ₀ (spacesHom (unopEdge e_src)).hom (π₀.mk (ULift.up false))),
          mapπ₀ φ.hom (π₀.mk (ULift.up false)) =
            mapπ₀ (spacesHom (unopEdge (SSet.Edge.mk
              (pointOverVertexEdge ((pullback.snd F p).app (op ⦋0⦌) w)).edge
              ((pointOverVertexEdge _).src_eq.trans hw_proj)
              (pointOverVertexEdge _).tgt_eq))).hom (π₀.mk (ULift.up false)) := by
        intro x₀ x₁ hx₀ hx₁ s hs e_base he_base e_tgt e_src he_src he_tgt hcomp
        subst hx₀ hx₁ hs
        have hbase_id : unopEdge e_base = SSet.Edge.id (opObjEquiv (F.app (op ⦋0⦌) a₀)) := by
          apply SSet.Edge.ext
          change opObjEquiv e_base.edge = spaces.{u}.σ 0 (opObjEquiv (F.app (op ⦋0⦌) a₀))
          rw [he_base, SSet.σ_opObjEquiv]
          rfl
        rw [hbase_id, spacesHom_id] at hcomp
        change mapπ₀ (𝟙 _) _ = _ at hcomp
        rw [mapπ₀_id_apply] at hcomp
        have he_tgt_eq : unopEdge e_tgt = unopEdge (SSet.Edge.mk
            (pointOverVertexEdge ((pullback.snd F p).app (op ⦋0⦌) w)).edge
            ((pointOverVertexEdge _).src_eq.trans hw_proj)
            (pointOverVertexEdge _).tgt_eq) :=
          SSet.Edge.ext (congrArg opObjEquiv he_tgt)
        rw [he_tgt_eq] at hcomp
        rw [hcomp]
        have hKeq : spaces.ofKan twoPointSpace.{u} = opObjEquiv twoPointSpaceOp.{u} :=
          (Equiv.apply_symm_apply opObjEquiv _).symm
        let e_cast : SSet.Edge (spaces.ofKan twoPointSpace.{u}) (opObjEquiv (F.app (op ⦋0⦌) a₀)) :=
          SSet.Edge.mk (unopEdge e_src).edge ((unopEdge e_src).src_eq.trans hKeq.symm)
            (unopEdge e_src).tgt_eq
        have hmap := spacesHom_unop_opEdgeFromTwoPoint φ e_cast (congrArg opObjEquiv he_src)
        have hcast_f : cast (congrArg (fun x ↦ π₀ (spaces.vertexEquiv x).obj) hKeq)
            (π₀.mk (ULift.up false) : π₀ (spaces.vertexEquiv (spaces.ofKan twoPointSpace.{u})).obj) =
            (π₀.mk (ULift.up false) : π₀ (spaces.vertexEquiv (opObjEquiv twoPointSpaceOp.{u})).obj) := by
          cases hKeq; rfl
        exact (congrFun hmap (π₀.mk (ULift.up false))).symm.trans
          ((mapπ₀_spacesHom_eq_of_src_eq hKeq e_cast (unopEdge e_src) rfl _).trans
            (by rw [hcast_f]))
      exact hid_edge _ _ hδ0 hδ1 _ hβ _ rfl _ _
        (by
          change (pointOverVertexEdge
            ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 1 β)).edge =
            (opEdgeFromTwoPoint φ).edge
          rw [hsrc, pointOverVertexEdge_ofEdge])
        (by
          change (pointOverVertexEdge
            ((simplicialOvercategory (SSet.const twoPointSpaceOp.{u})).δ 0 β)).edge =
            (pointOverVertexEdge ((pullback.snd F p).app (op ⦋0⦌) w)).edge
          rw [htgt]) htri
    have h1 := hdeg_eq β₁ hβ₁_deg (pairMap p₀ p₁) hβ₁_src hβ₁_tgt
    have h2 := hdeg_eq β₂ hβ₂_deg (pairMap p₁ p₀) hβ₂_src hβ₂_tgt
    rw [mapπ₀_pairMap_false] at h1 h2
    exact hc (h1.trans h2.symm)

/-- **General failure of `κ`-right exactness on `FilteredFork` (via HTT Proposition 5.3.2.5)**.

Any functor `F : N(FilteredFork)↑ ⟶ spaces.op` whose Kan-complex values at `a, c, t` have
nontrivial, subsingleton, and empty `π₀` respectively is **not** `κ`-right exact for any cardinal
`κ`. -/
theorem not_isKappaRightExact_of_valueKan_components
    (F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op)
    (hA : Nontrivial (π₀ (valueKan F objA.{u}).obj))
    (hC : Subsingleton (π₀ (valueKan F objC.{u}).obj))
    (hT : IsEmpty (π₀ (valueKan F objT.{u}).obj))
    {κ : Cardinal.{v}} :
    ¬ IsKappaRightExact F κ :=
  fun hF ↦ not_isKappaFiltered_pullback_twoPointOvercategory F hA hC hT
    (hF.isKappaFiltered_pullback_simplicialOvercategoryProjection twoPointSpaceOp.{u})

/-! ## Section 3: Model 1 — Strict discrete representable `P = y(c)` -/

/-- The strict discrete representable presheaf `x ↦ discreteKan (x ⟶ objC)` as a functor
`FilteredForkᵒᵖ ⥤ SSet.{u}`. -/
def strictRepresentableFunctor : FilteredFork.{u}ᵒᵖ ⥤ SSet.{u} :=
  yoneda.obj objC.{u} ⋙ discreteKanFunctor.{u} ⋙ ObjectProperty.ι _

private theorem strictRepresentableFunctor_kan (x : FilteredFork.{u}ᵒᵖ) :
    (strictRepresentableFunctor.{u}.obj x).KanComplex :=
  (discreteKan (x.unop ⟶ objC.{u})).property

/-- The strict discrete representable `y(c) : (N(FilteredFork).op)↑ ⟶ spaces`. -/
def strictRepresentable :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}).op ⟶ spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso FilteredFork.{u}).inv ≫
    strictKanDiagramNerve strictRepresentableFunctor.{u} strictRepresentableFunctor_kan.{u}

/-- The opposite functor `y(c)ᵒᵖ : N(FilteredFork)↑ ⟶ spaces.op` of the strict discrete
representable. -/
def strictRepresentableOp :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op :=
  ((SSet.uliftFunctor.{u + 1, u}).mapIso
      (SSet.opFunctorCompOpFunctorIso.app (nerve FilteredFork.{u}))).inv ≫
    SSet.opFunctor.map strictRepresentable.{u}

private theorem opFunctorCompOpFunctorIso_inv_vertex {X : SSet.{u}} (v : X _⦋0⦌) :
    (SSet.opFunctorCompOpFunctorIso.app X).inv.app (op ⦋0⦌) v =
      opObjEquiv.symm (opObjEquiv.symm v) := by
  have hn := SSet.opFunctorCompOpFunctorIso.{u}.inv.naturality (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X)
  have h0 : SSet.yonedaEquiv ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ≫
      (SSet.opFunctorCompOpFunctorIso.app X).inv) =
      (SSet.opFunctorCompOpFunctorIso.app X).inv.app (op ⦋0⦌) v := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← h0]
  refine (congrArg SSet.yonedaEquiv hn).trans ?_
  change SSet.yonedaEquiv ((SSet.opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).inv ≫
    SSet.opFunctor.map (SSet.opFunctor.map (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X))) = _
  rw [opFunctor_map_const_vertex, Functor.map_comp, opFunctor_map_const_vertex,
    ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.yonedaEquiv_const]

/-- The Kan-complex value of `strictRepresentableOp` at `x` is `discreteKan (x ⟶ objC)`. -/
theorem valueKan_strictRepresentableOp (x : FilteredFork.{u}) :
    valueKan strictRepresentableOp.{u} x = discreteKan (x ⟶ objC.{u}) := by
  unfold valueKan strictRepresentableOp strictRepresentable
  have hv : ((SSet.uliftFunctor.{u + 1, u}).mapIso
      (SSet.opFunctorCompOpFunctorIso.app (nerve FilteredFork.{u}))).inv.app (op ⦋0⦌)
      (ULift.up (ComposableArrows.mk₀ x)) =
      ULift.up (opObjEquiv.symm (opObjEquiv.symm (ComposableArrows.mk₀ x : (nerve FilteredFork.{u}) _⦋0⦌))) :=
    ULift.ext (opFunctorCompOpFunctorIso_inv_vertex (X := nerve FilteredFork.{u})
      (ComposableArrows.mk₀ x : (nerve FilteredFork.{u}) _⦋0⦌))
  have h1 : opObjEquiv
      ((((SSet.uliftFunctor.{u + 1, u}).mapIso
          (SSet.opFunctorCompOpFunctorIso.app (nerve FilteredFork.{u}))).inv ≫
        SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso FilteredFork.{u}).inv ≫
          strictKanDiagramNerve strictRepresentableFunctor.{u}
            strictRepresentableFunctor_kan.{u})).app (op ⦋0⦌)
        (ULift.up (ComposableArrows.mk₀ x))) =
      (strictKanDiagramNerve strictRepresentableFunctor.{u}
        strictRepresentableFunctor_kan.{u}).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (op x))) := by
    change (strictKanDiagramNerve strictRepresentableFunctor.{u}
        strictRepresentableFunctor_kan.{u}).app (op ⦋0⦌)
      (((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso FilteredFork.{u}).inv).app (op ⦋0⦌)
        (opObjEquiv (((SSet.uliftFunctor.{u + 1, u}).mapIso
          (SSet.opFunctorCompOpFunctorIso.app (nerve FilteredFork.{u}))).inv.app (op ⦋0⦌)
          (ULift.up (ComposableArrows.mk₀ x))))) = _
    rw [hv]
    congr 1
    apply ULift.ext
    change (nerveOpIso FilteredFork.{u}).inv.app (op ⦋0⦌)
      (opObjEquiv.symm (ComposableArrows.mk₀ x : (nerve FilteredFork.{u}) _⦋0⦌)) = _
    rw [nerveOpIso_inv_app]
    exact ComposableArrows.ext₀ rfl
  rw [h1, strictKanDiagramNerve_vertex, spaces.vertexEquiv_ofKan]
  rfl

/-- The point-overcategory pullback of `strictRepresentableOp` at `K = Bool` is not `κ`-filtered. -/
theorem not_isKappaFiltered_pullback_strictRepresentableOp_twoPointOvercategory
    {κ : Cardinal.{v}} :
    ¬ IsKappaFiltered
      (pullback strictRepresentableOp.{u}
        (simplicialOvercategoryProjection
          (SSet.const twoPointSpaceOp.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op))) κ := by
  apply not_isKappaFiltered_pullback_twoPointOvercategory
  · rw [valueKan_strictRepresentableOp]
    exact ⟨⟨π₀.mk arrF.{u}, π₀.mk arrG.{u}, fun h ↦ arrF_ne_arrG
      ((π₀DiscreteKanEquiv_mk arrF.{u}).symm.trans
        ((congrArg (π₀DiscreteKanEquiv _) h).trans (π₀DiscreteKanEquiv_mk arrG.{u})))⟩⟩
  · rw [valueKan_strictRepresentableOp]
    exact (π₀DiscreteKanEquiv _).subsingleton_congr.2 ⟨fun φ ψ ↦
      (hom_objC_objC_eq_id φ).trans (hom_objC_objC_eq_id ψ).symm⟩
  · rw [valueKan_strictRepresentableOp]
    exact (π₀DiscreteKanEquiv _).isEmpty_congr.2 isEmpty_hom_objT_objC.{u}

/-- The strict discrete representable `y(c)ᵒᵖ : N(FilteredFork)↑ ⟶ spaces.op` is not
`κ`-right exact for any cardinal `κ`, even though `N(FilteredFork)` has terminal object `t` and
is `κ`-filtered for every regular `κ`. -/
theorem not_isKappaRightExact_strictRepresentableOp {κ : Cardinal.{v}} :
    ¬ IsKappaRightExact strictRepresentableOp.{u} κ :=
  fun hF ↦ not_isKappaFiltered_pullback_strictRepresentableOp_twoPointOvercategory
    (hF.isKappaFiltered_pullback_simplicialOvercategoryProjection twoPointSpaceOp.{u})

/-- Equivalently, `strictRepresentable : (N(FilteredFork).op)↑ ⟶ spaces` is not `κ`-left exact. -/
theorem not_isKappaLeftExact_strictRepresentable {κ : Cardinal.{v}} :
    ¬ IsKappaLeftExact strictRepresentable.{u} κ := by
  intro hL
  have hR : IsKappaRightExact (SSet.opFunctor.map strictRepresentable.{u}) κ :=
    (isKappaLeftExact_iff_op strictRepresentable.{u} κ).1 hL
  let : (nerve FilteredFork.{u}).op.Quasicategory := quasicategory_op
  let : ((opFunctor.{u} ⋙ opFunctor.{u}).obj (nerve FilteredFork.{u})).Quasicategory :=
    quasicategory_op (X := (nerve FilteredFork.{u}).op)
  let : ((𝟭 SSet.{u}).obj (nerve FilteredFork.{u})).Quasicategory :=
    inferInstanceAs (nerve FilteredFork.{u}).Quasicategory
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj ((𝟭 SSet.{u}).obj (nerve FilteredFork.{u}))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj ((opFunctor.{u} ⋙ opFunctor.{u}).obj (nerve FilteredFork.{u}))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}).op).op.Quasicategory :=
    quasicategory_op
  have hIso : IsKappaRightExact
      ((SSet.uliftFunctor.{u + 1, u}).mapIso
        (SSet.opFunctorCompOpFunctorIso.app (nerve FilteredFork.{u}))).inv κ :=
    isKappaRightExact_of_isIso hR.2.2.1 _
  exact not_isKappaRightExact_strictRepresentableOp (hIso.comp hR)

/-! ## Section 4: Fiber `π₀` identification for classifiers of `N(C)_{/c} ⟶ N(C)` -/

/-- `π₀` is preserved under universe lifting of simplicial sets. -/
private def piZeroULiftEquiv (K : SSet.{u}) :
    π₀ K ≃ π₀ ((SSet.uliftFunctor.{u + 1, u}).obj K) where
  toFun := π₀.lift (fun x ↦ π₀.mk (ULift.up x)) (fun _ _ e ↦
    π₀.sound (Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
  invFun := π₀.lift (fun x ↦ π₀.mk (ULift.down x)) (fun _ _ e ↦
    π₀.sound (Edge.mk (ULift.down e.edge) (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)))
  left_inv x := by obtain ⟨x, rfl⟩ := π₀.mk_surjective x; rfl
  right_inv x := by obtain ⟨x, rfl⟩ := π₀.mk_surjective x; rfl

/-- `π₀` is preserved by simplicial isomorphisms. -/
private def piZeroIsoEquiv {A B : SSet.{u}} (e : A ≅ B) : π₀ A ≃ π₀ B where
  toFun := mapπ₀ e.hom
  invFun := mapπ₀ e.inv
  left_inv x := by
    rw [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply]
  right_inv x := by
    rw [← mapπ₀_comp_apply, e.inv_hom_id, mapπ₀_id_apply]

/-- For any `b : S ⟶ spaces.op` and vertex `s : S _⦋0⦌`, `π₀ (spacesPresheafValue b s)` is
bijective with `π₀` of the strict fiber of `rightFibrationClassifierPullback b` over `s`. -/
private theorem nonempty_piZero_spacesPresheafValue_equiv_fiber {S : SSet.{u + 1}}
    (b : S ⟶ spaces.{u}.op) (s : S _⦋0⦌) :
    Nonempty (π₀ (spacesPresheafValue b s).obj ≃
      π₀ (pullback (rightFibrationClassifierPullback b).hom
        (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))) := by
  let vtx : S _⦋0⦌ → coherentRealization.obj S :=
    LeanFormalizations.Quasicategories.RightMappingComparison.vertex
      coherentRealization coherentRealizationObjectsIso
  have hbij := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory
    (rightFibrationClassifierFiberComparison b s)
    (isIso_rightFibrationClassifierFiberComparison b s)
  have hval : ((show KanCat.{u}ᵒᵖ from (coherentOppositeSpacesLabel b).obj (vtx s)).unop) =
      spacesPresheafValue b s :=
    congrArg Opposite.unop (coherentOppositeSpacesLabel_vertex b s)
  let e1 : π₀ (spacesPresheafValue b s).obj ≃
      π₀ ((SSet.uliftFunctor.{u + 1, u}).obj
        ((show KanCat.{u}ᵒᵖ from (coherentOppositeSpacesLabel b).obj (vtx s)).unop).obj) :=
    (piZeroULiftEquiv _).trans
      (piZeroIsoEquiv (eqToIso (congrArg (fun K : KanCat.{u} ↦
        (SSet.uliftFunctor.{u + 1, u}).obj K.obj) hval.symm)))
  exact ⟨e1.trans (Equiv.ofBijective _ hbij)⟩

/-- `nerveOvercategoryIso` commutes with the projections to `nerve C`. -/
private theorem nerveOvercategoryIso_comp_forget {C : Type u} [SmallCategory C] (c : C) :
    (nerveOvercategoryIso C c).hom ≫ nerveMap (Over.forget c) =
      simplicialOvercategoryProjection
        ((SSet.yonedaEquiv (X := nerve C)).symm (nerveEquiv.symm c)) := by
  apply SSet.hom_ext
  intro d
  obtain ⟨⟨n⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  have h := nerveOvercategoryIso_hom_app_forget c n x
  change ((nerveOvercategoryIso C c).hom.app (op ⦋n⦌) x) ⋙ Over.forget c = _
  rw [h, simplicialOvercategoryProjection_app_eq]
  change (nerve C).map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).op
      (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
        (simplicialOvercategorySimplexEquiv _ ⦋n⦌ x).val)) = _
  rw [SSet.yonedaEquiv_naturality, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]

/-- The strict fiber of `nerveMap (Over.forget c)` over `x` has `π₀` bijective with `x ⟶ c`. -/
private def nerveOverForgetFiberPiZeroEquiv {C : Type u} [SmallCategory C] (c x : C) :
    π₀ (pullback (nerveMap (Over.forget c))
      (SSet.const (ComposableArrows.mk₀ x) : (Δ[0] : SSet.{u}) ⟶ nerve C)) ≃ (x ⟶ c) := by
  let p := nerveMap (Over.forget c)
  let q : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (ComposableArrows.mk₀ x)
  have hPull (n : SimplexCategoryᵒᵖ) (s : (pullback p q).obj n)
      (i : Fin (n.unop.len + 1)) :
      (((pullback.fst p q).app n s).obj i).left = x := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := p) (g := q)) n) s
    exact congrArg (fun a : ComposableArrows C n.unop.len ↦ a.obj i) h
  have hPullMap (n : SimplexCategoryᵒᵖ) (s : (pullback p q).obj n)
      {i j : Fin (n.unop.len + 1)} (f : i ⟶ j) :
      ((((pullback.fst p q).app n s).map f).left) =
        eqToHom (hPull n s i) ≫ eqToHom (hPull n s j).symm := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := p) (g := q)) n) s
    have hm := CategoryTheory.Functor.congr_hom h f
    change ((((pullback.fst p q).app n s).map f).left) =
      eqToHom _ ≫ 𝟙 x ≫ eqToHom _ at hm
    simpa only [Category.id_comp] using hm
  have hcast : ∀ {A B : Over c} (hAB : A = B) (hA : A.left = x) (hB : B.left = x),
      eqToHom hA.symm ≫ A.hom = eqToHom hB.symm ≫ B.hom := by
    intro A B hAB hA hB; subst hAB; rfl
  let pt (φ : x ⟶ c) : (nerve (Over c)) _⦋0⦌ := ComposableArrows.mk₀ (Over.mk φ)
  let mkPt (φ : x ⟶ c) : (Δ[0] : SSet.{u}) ⟶ pullback p q :=
    pullback.lift
      (SSet.const (pt φ))
      (𝟙 Δ[0]) (by
        rw [SSet.const_comp, Category.id_comp]
        rfl)
  refine
    { toFun := π₀.lift
        (fun s ↦ eqToHom (hPull (op ⦋0⦌) s 0).symm ≫ (((pullback.fst p q).app (op ⦋0⦌) s).obj 0).hom)
        (fun s₀ s₁ e ↦ by
          have h0 := (SSet.δ_naturality_apply (pullback.fst p q) 1 e.edge).symm.trans
            (congrArg ((pullback.fst p q).app (op ⦋0⦌)) e.src_eq)
          have h1 := (SSet.δ_naturality_apply (pullback.fst p q) 0 e.edge).symm.trans
            (congrArg ((pullback.fst p q).app (op ⦋0⦌)) e.tgt_eq)
          have hobj0 : (((pullback.fst p q).app (op ⦋1⦌) e.edge).obj 0) =
              (((pullback.fst p q).app (op ⦋0⦌) s₀).obj 0) :=
            congrArg (fun a : ComposableArrows (Over c) 0 ↦ a.obj 0) h0
          have hobj1 : (((pullback.fst p q).app (op ⦋1⦌) e.edge).obj 1) =
              (((pullback.fst p q).app (op ⦋0⦌) s₁).obj 0) :=
            congrArg (fun a : ComposableArrows (Over c) 0 ↦ a.obj 0) h1
          have hw := (((pullback.fst p q).app (op ⦋1⦌) e.edge).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).w
          have hf := hPullMap (op ⦋1⦌) e.edge (homOfLE (by decide : (0 : Fin 2) ≤ 1))
          have hmid :
              eqToHom (hPull (op ⦋1⦌) e.edge 0).symm ≫ (((pullback.fst p q).app (op ⦋1⦌) e.edge).obj 0).hom =
              eqToHom (hPull (op ⦋1⦌) e.edge 1).symm ≫ (((pullback.fst p q).app (op ⦋1⦌) e.edge).obj 1).hom := by
            rw [← hw, hf, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact (hcast hobj0.symm (hPull (op ⦋0⦌) s₀ 0) (hPull (op ⦋1⦌) e.edge 0)).trans
            (hmid.trans (hcast hobj1 (hPull (op ⦋1⦌) e.edge 1) (hPull (op ⦋0⦌) s₁ 0))))
      invFun := fun φ ↦ π₀.mk (SSet.yonedaEquiv (mkPt φ))
      left_inv := fun s ↦ by
        obtain ⟨s, rfl⟩ := π₀.mk_surjective s
        apply congrArg π₀.mk
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · dsimp only [mkPt]
          rw [pullback.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hL : (((pullback.fst p q).app (op ⦋0⦌) s).obj 0).left = x := hPull (op ⦋0⦌) s 0
          have hOverMk : ∀ (A : Over c) (hA : A.left = x),
              Over.mk (eqToHom hA.symm ≫ A.hom) = A := by
            rintro ⟨left, ⟨⟨⟩⟩, hom⟩ rfl
            rw [eqToHom_refl, Category.id_comp]
            rfl
          exact ComposableArrows.ext₀ (hOverMk _ hL)
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      right_inv := fun φ ↦ by
        have hfst : (pullback.fst p q).app (op ⦋0⦌) (SSet.yonedaEquiv (mkPt φ)) = pt φ := by
          change SSet.yonedaEquiv (mkPt φ ≫ pullback.fst p q) = pt φ
          dsimp only [mkPt]
          rw [pullback.lift_fst, SSet.yonedaEquiv_const]
        have hobj : (((pullback.fst p q).app (op ⦋0⦌) (SSet.yonedaEquiv (mkPt φ))).obj 0) =
            Over.mk φ :=
          congrArg (fun a : ComposableArrows (Over c) 0 ↦ a.obj 0) hfst
        exact (hcast hobj (hPull (op ⦋0⦌) (SSet.yonedaEquiv (mkPt φ)) 0) rfl).trans
          (Category.id_comp φ) }

/-- The overcategory projection `N(FilteredFork)_{/c} ⟶ N(FilteredFork)`. -/
abbrev overObjCProjection :
    simplicialOvercategory
      (SSet.const (ComposableArrows.mk₀ objC.{u}) : (Δ[0] : SSet.{u}) ⟶ nerve FilteredFork.{u}) ⟶
      nerve FilteredFork.{u} :=
  simplicialOvercategoryProjection
    (SSet.const (ComposableArrows.mk₀ objC.{u}) : (Δ[0] : SSet.{u}) ⟶ nerve FilteredFork.{u})

/-- **Unified fiber `π₀` identification (pure public API, zero `import all`)**:
if `F : N(FilteredFork)↑ ⟶ spaces.op` admits a categorical equivalence over `N(FilteredFork)↑`
from `L(N(FilteredFork)_{/c})` to `pullback F universalRightFibration.hom`, then
`π₀ (valueKan F x) ≃ (x ⟶ objC)` for every object `x` of `FilteredFork`. -/
private theorem nonempty_piZero_valueKan_equiv_hom_of_equivalence
    (F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op)
    (e : (SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialOvercategory (SSet.const (ComposableArrows.mk₀ objC.{u}) :
        (Δ[0] : SSet.{u}) ⟶ nerve FilteredFork.{u})) ⟶
      pullback F universalRightFibration.{u}.hom)
    (he : categoricalEquivalences e)
    (hw : e ≫ pullback.fst F universalRightFibration.{u}.hom =
      (SSet.uliftFunctor.{u + 1, u}).map overObjCProjection.{u})
    (x : FilteredFork.{u}) :
    Nonempty (π₀ (valueKan F x).obj ≃ (x ⟶ objC.{u})) := by
  let C := nerve FilteredFork.{u}
  let L := SSet.uliftFunctor.{u + 1, u}
  let p := overObjCProjection.{u}
  let s : (L.obj C) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  -- Step 1: `π₀ (valueKan F x) ≃ π₀ (pullback (rightFibrationClassifierPullback F).hom (const s))`.
  obtain ⟨eVal⟩ := nonempty_piZero_spacesPresheafValue_equiv_fiber F s
  -- Step 2: Compare `pullback F universalRightFibration.hom` with `rightFibrationClassifierPullback F`
  -- over `L.obj C` using `universalRightFibrationOppositeIso`.
  let U := universalRightFibrationOppositeIso.{u}
  have hsqU : IsPullback
      (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) F)
      (pullback.fst (SSet.opFunctor.map pointedSpacesProjection) F ≫ U.inv.left)
      F universalRightFibration.{u}.hom := by
    refine (IsPullback.of_hasPullback (SSet.opFunctor.map pointedSpacesProjection) F).flip.of_iso
      (Iso.refl _) (Iso.refl _) ((Over.forget _).mapIso U.symm) (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    change SSet.opFunctor.map pointedSpacesProjection ≫ 𝟙 _ =
      U.inv.left ≫ universalRightFibration.{u}.hom
    rw [Category.comp_id]
    exact (Over.w U.inv).symm
  let e' : L.obj (simplicialOvercategory (SSet.const (ComposableArrows.mk₀ objC.{u}) :
      (Δ[0] : SSet.{u}) ⟶ C)) ⟶ (rightFibrationClassifierPullback F).left :=
    e ≫ hsqU.isoPullback.inv
  have he' : categoricalEquivalences e' :=
    categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)
  have hw' : e' ≫ (rightFibrationClassifierPullback F).hom = L.map p := by
    change (e ≫ hsqU.isoPullback.inv) ≫ pullback.snd (SSet.opFunctor.map pointedSpacesProjection) F =
      L.map p
    rw [Category.assoc, hsqU.isoPullback_inv_fst, hw]
  -- Step 3: Pull back the categorical equivalence `e'` over `L.obj C` to the vertex fiber over `const s`
  -- using `categoricalEquivalences_of_pullbackMap` (HTT Proposition 3.3.1.3 / Riehl–Verity Prop. 3.3.4).
  have hp_rf : IsRightFibration (L.map p) :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations_ulift ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  have hq_rf : IsRightFibration (rightFibrationClassifierPullback F).hom :=
    (isRightFibration_iff_rightFibrations _).2
      (rightFibrations.of_isPullback
        (IsPullback.of_hasPullback (SSet.opFunctor.map pointedSpacesProjection) F)
        ((leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection))
  let m : pullback (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C) (L.map p) ⟶
      pullback (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C)
        (rightFibrationClassifierPullback F).hom :=
    pullback.map _ _ _ _ (𝟙 Δ[0]) e' (𝟙 (L.obj C)) (by simp) (by rw [Category.comp_id, hw'])
  have hm_cat : categoricalEquivalences m :=
    categoricalEquivalences_of_pullbackMap
      (r := 𝟙 Δ[0]) (p := 𝟙 (L.obj C)) (q := e') (m := m)
      (IsPullback.of_hasPullback (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C) (L.map p))
      (IsPullback.of_hasPullback (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C)
        (rightFibrationClassifierPullback F).hom)
      (quasicategoryIsofibrations_of_isRightFibration hp_rf)
      (quasicategoryIsofibrations_of_isRightFibration hq_rf)
      (by simp) (by rw [Category.comp_id, hw'])
      (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.of_isIso _)
      he'
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hm_geo : simplicialGeometricWeakEquivalences m :=
    simplicialGeometricWeakEquivalences_of_categoricalEquivalences hm_cat
  have hm_bij : Function.Bijective (mapπ₀ m) :=
    (isIso_iff_bijective (π₀Functor.map m)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components m hm_geo)
  -- Step 4: Identify `pullback (const s) (L.map p)` with `L.obj (pullback p (const (mk₀ x)))`.
  let : PreservesFiniteLimits L := by
    dsimp only [L]
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let e0 : L.obj (Δ[0] : SSet.{u}) ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))
      hom_inv_id := by
        apply SSet.hom_ext; intro n; ext a
        apply ULift.ext
        exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hsqL : IsPullback
      (L.map (pullback.snd p (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌))) ≫ e0.hom)
      (L.map (pullback.fst p (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌))))
      (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C) (L.map p) := by
    refine ((IsPullback.of_hasPullback p (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌))).flip.map L).of_iso
      (Iso.refl _) e0 (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id]
    apply SSet.hom_ext; intro n; ext a
    rfl
  let eLeft : pullback (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C) (L.map p) ≅
      L.obj (pullback p (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌))) :=
    hsqL.isoPullback.symm
  -- Step 5: Identify `pullback p (const (mk₀ x))` with `pullback (nerveMap (Over.forget objC)) (const (mk₀ x))`.
  have hp_eq : (SSet.yonedaEquiv (X := C)).symm (nerveEquiv.symm objC.{u}) =
      (SSet.const (ComposableArrows.mk₀ objC.{u} : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C) :=
    SSet.yonedaEquiv_symm_zero _
  let eIso : simplicialOvercategory (SSet.const (ComposableArrows.mk₀ objC.{u} : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C) ≅
      nerve (Over objC.{u}) :=
    eqToIso (congrArg simplicialOvercategory hp_eq.symm) ≪≫ nerveOvercategoryIso FilteredFork.{u} objC.{u}
  have heIso : eIso.hom ≫ nerveMap (Over.forget objC.{u}) = p := by
    simp only [eIso, Iso.trans_hom, Category.assoc]
    rw [nerveOvercategoryIso_comp_forget]
    cases hp_eq
    rfl
  let eOver : pullback p (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌)) ≅
      pullback (nerveMap (Over.forget objC.{u})) (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌)) :=
    asIso (pullback.map p (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌))
      (nerveMap (Over.forget objC.{u})) (SSet.const (ComposableArrows.mk₀ x : C _⦋0⦌))
      eIso.hom (𝟙 Δ[0]) (𝟙 C) (by rw [Category.comp_id, heIso]) (by rw [Category.id_comp, Category.comp_id]))
  let eSym := pullbackSymmetry (rightFibrationClassifierPullback F).hom
    (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ L.obj C)
  exact ⟨eVal.trans ((piZeroIsoEquiv eSym).trans
    ((Equiv.ofBijective _ hm_bij).symm.trans ((piZeroIsoEquiv eLeft).trans
      ((piZeroULiftEquiv _).symm.trans ((piZeroIsoEquiv eOver).trans
        (nerveOverForgetFiberPiZeroEquiv objC.{u} x))))))⟩

/-! ## Section 5: Model 2 — Literal Book `Ind_κ`-object `P = y(c) ∈ Ind_κ(N(C))` (HTT 5.3.5.14) -/

/-- The vertex `objC` of `nerve FilteredFork`. -/
abbrev objCVertex : (nerve FilteredFork.{u}) _⦋0⦌ := ComposableArrows.mk₀ objC.{u}

/-- The literal Book Yoneda presheaf vertex `y(c) ∈ P(N(FilteredFork))` for `c = objC`. -/
abbrev yonedaObjCVertex : (printedPresheaves (nerve FilteredFork.{u})) _⦋0⦌ :=
  printedYonedaVertex (A := nerve FilteredFork.{u}) objCVertex.{u}

/-- The functor `y(c)ᵒᵖ : N(FilteredFork)↑ ⟶ spaces.op` corresponding to the literal Book
`Ind_κ`-object `yonedaObjCVertex` — the exact functor asserted to be `κ`-right exact in the
printed proof of HTT Proposition 5.3.5.14. -/
def yonedaPresheafOp :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op :=
  (printedPresheafRightFibrationBaseIso (nerve FilteredFork.{u})).inv ≫
    SSet.opFunctor.map (printedPresheafMap (nerve FilteredFork.{u}) yonedaObjCVertex.{u})

/-- `yonedaObjCVertex` is an `Ind_κ`-object of `nerve FilteredFork` for every regular cardinal `κ`. -/
theorem isIndObject_yonedaObjC {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIndObject (nerve FilteredFork.{u}) κ yonedaObjCVertex.{u} :=
  isIndObject_printedYonedaVertex (C := nerve FilteredFork.{u}) hκ objCVertex.{u}

/-- `yonedaObjCVertex` belongs to `indObjects (nerve FilteredFork) κ` for every regular `κ`. -/
theorem mem_indObjects_yonedaObjC {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    yonedaObjCVertex.{u} ∈ (indObjects (nerve FilteredFork.{u}) κ).obj (op ⦋0⦌) :=
  (mem_indObjects_obj_zero _ _ _).2 (isIndObject_yonedaObjC hκ)

/-- Pullback square identifying the classified total space of `yonedaPresheafOp` with
`(pullback pointedSpacesProjection (printedPresheafMap _ yonedaObjCVertex)).op`. -/
private def yonedaPresheafPullbackIso :
    (pullback pointedSpacesProjection
      (printedPresheafMap (nerve FilteredFork.{u}) yonedaObjCVertex.{u})).op ≅
      pullback yonedaPresheafOp.{u} universalRightFibration.{u}.hom := by
  let b := printedPresheafRightFibrationBaseIso (nerve FilteredFork.{u})
  let P := printedPresheafMap (nerve FilteredFork.{u}) yonedaObjCVertex.{u}
  let U := universalRightFibrationOppositeIso.{u}
  let : PreservesLimits SSet.opFunctor.{u + 1} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have hsq : IsPullback
      (SSet.opFunctor.map (pullback.snd pointedSpacesProjection P) ≫ b.hom)
      (SSet.opFunctor.map (pullback.fst pointedSpacesProjection P) ≫ U.inv.left)
      yonedaPresheafOp.{u} universalRightFibration.{u}.hom := by
    refine ((IsPullback.of_hasPullback pointedSpacesProjection P).map SSet.opFunctor).flip.of_iso
      (Iso.refl _) b ((Over.forget _).mapIso U.symm) (Iso.refl _)
      (by simp) (by simp)
      (by
        change SSet.opFunctor.map P ≫ 𝟙 _ = b.hom ≫ b.inv ≫ SSet.opFunctor.map P
        rw [Category.comp_id, Iso.hom_inv_id_assoc])
      (by
        change SSet.opFunctor.map pointedSpacesProjection ≫ 𝟙 _ =
          U.inv.left ≫ universalRightFibration.{u}.hom
        rw [Category.comp_id]
        exact (Over.w U.inv).symm)
  exact hsq.isoPullback

private theorem yonedaPresheafPullbackIso_fst :
    yonedaPresheafPullbackIso.{u}.hom ≫ pullback.fst yonedaPresheafOp.{u} universalRightFibration.{u}.hom =
      printedPresheafRightFibration (nerve FilteredFork.{u}) yonedaObjCVertex.{u} := by
  unfold yonedaPresheafPullbackIso
  exact IsPullback.isoPullback_hom_fst _

/-- The right fibration classified by `yonedaPresheafOp` has `κ`-filtered total space for every
regular cardinal `κ`. -/
theorem isKappaFiltered_pullback_yonedaPresheafOp_universalRightFibration
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (pullback yonedaPresheafOp.{u} universalRightFibration.{u}.hom) κ :=
  (isKappaFiltered_iff_of_iso yonedaPresheafPullbackIso.{u} κ).1 (isIndObject_yonedaObjC hκ)

/-- Even though `yonedaPresheafOp` is not `κ`-right exact, it **does** preserve every `κ`-small
colimit that exists in `N(FilteredFork)` (by `isColimitDiagram_comp_of_isKappaFiltered_classified`,
HTT Remark 5.3.2.11). -/
theorem isColimitDiagram_comp_yonedaPresheafOp {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {K : SSet.{u + 1}} (hK : HasCardinalLT K.N κ)
    {c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})}
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ yonedaPresheafOp.{u}) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  exact isColimitDiagram_comp_of_isKappaFiltered_classified yonedaPresheafOp.{u}
    (isKappaFiltered_pullback_yonedaPresheafOp_universalRightFibration hκ) hK hc

/-- Path components of the value of `yonedaPresheafOp` at `x` are bijective with `x ⟶ objC`. -/
theorem nonempty_piZero_valueKan_yonedaPresheafOp_equiv (x : FilteredFork.{u}) :
    Nonempty (π₀ (valueKan yonedaPresheafOp.{u} x).obj ≃ (x ⟶ objC.{u})) :=
  nonempty_piZero_valueKan_equiv_hom_of_equivalence yonedaPresheafOp.{u}
    (printedYonedaOvercategoryToClassifier (C := nerve FilteredFork.{u}) objCVertex.{u} ≫
      yonedaPresheafPullbackIso.{u}.hom)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_printedYonedaOvercategoryToClassifier (C := nerve FilteredFork.{u}) objCVertex.{u})
      (categoricalEquivalences.of_isIso _))
    (by
      rw [Category.assoc, yonedaPresheafPullbackIso_fst,
        printedYonedaOvercategoryToClassifier_projection])
    x

/-- The point-overcategory pullback of `yonedaPresheafOp` at `K = Bool` is not `κ`-filtered. -/
theorem not_isKappaFiltered_pullback_yonedaPresheafOp_twoPointOvercategory
    {κ : Cardinal.{v}} :
    ¬ IsKappaFiltered
      (pullback yonedaPresheafOp.{u}
        (simplicialOvercategoryProjection
          (SSet.const twoPointSpaceOp.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op))) κ := by
  obtain ⟨eA⟩ := nonempty_piZero_valueKan_yonedaPresheafOp_equiv.{u} objA.{u}
  obtain ⟨eC⟩ := nonempty_piZero_valueKan_yonedaPresheafOp_equiv.{u} objC.{u}
  obtain ⟨eT⟩ := nonempty_piZero_valueKan_yonedaPresheafOp_equiv.{u} objT.{u}
  apply not_isKappaFiltered_pullback_twoPointOvercategory
  · exact eA.nontrivial_congr.2 ⟨⟨arrF.{u}, arrG.{u}, arrF_ne_arrG⟩⟩
  · exact eC.subsingleton_congr.2 ⟨fun φ ψ ↦
      (hom_objC_objC_eq_id φ).trans (hom_objC_objC_eq_id ψ).symm⟩
  · exact eT.isEmpty_congr.2 isEmpty_hom_objT_objC.{u}

/-- **Refutation of the printed proof step of HTT Proposition 5.3.5.14 on a `κ`-filtered base with
terminal object (`#3590`, `@Yonoha` `#3590#issuecomment-8042363483`)**.

Even though `N(FilteredFork)` has a terminal object `objT` (hence is `κ`-filtered for every regular
cardinal `κ`), and `yonedaObjCVertex ∈ Ind_κ(N(FilteredFork))` (so its classified right fibration
has `κ`-filtered total space and `yonedaPresheafOp` preserves all `κ`-small colimits existing in
`N(FilteredFork)`), the opposite functor `yonedaPresheafOp : N(FilteredFork)↑ ⟶ spaces.op` is
**not** `κ`-right exact for any cardinal `κ`. -/
theorem not_isKappaRightExact_yonedaPresheafOp {κ : Cardinal.{v}} :
    ¬ IsKappaRightExact yonedaPresheafOp.{u} κ :=
  fun hF ↦ not_isKappaFiltered_pullback_yonedaPresheafOp_twoPointOvercategory
    (hF.isKappaFiltered_pullback_simplicialOvercategoryProjection twoPointSpaceOp.{u})

/-- Dual formulation: the literal Book representable presheaf
`printedPresheafMap (nerve FilteredFork) yonedaObjCVertex : (N(FilteredFork).op)↑ ⟶ spaces` is
**not** `κ`-left exact for any cardinal `κ`. -/
theorem not_isKappaLeftExact_printedYonedaPresheaf_objC {κ : Cardinal.{v}} :
    ¬ IsKappaLeftExact (printedPresheafMap (nerve FilteredFork.{u}) yonedaObjCVertex.{u}) κ := by
  intro hL
  have hR : IsKappaRightExact
      (SSet.opFunctor.map (printedPresheafMap (nerve FilteredFork.{u}) yonedaObjCVertex.{u})) κ :=
    (isKappaLeftExact_iff_op _ κ).1 hL
  let : (nerve FilteredFork.{u}).op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}).op).op.Quasicategory :=
    quasicategory_op
  have hIso : IsKappaRightExact (printedPresheafRightFibrationBaseIso (nerve FilteredFork.{u})).inv κ :=
    isKappaRightExact_of_isIso hR.2.2.1 _
  exact not_isKappaRightExact_yonedaPresheafOp (hIso.comp hR)

/-! ## Section 6: Model 3 — `rightFibrationClassifier` (strengthening HTT Remark 5.3.2.11) and
bridge to mounted HTT Proposition 5.3.5.14 -/

/-- The classifying functor `N(FilteredFork)↑ ⟶ spaces.op` of `N(FilteredFork)_{/c} ⟶ N(FilteredFork)`
in the API of `HigherToposTheory.Chapter5.ClassifiedRightExactness`. -/
def classifiedObjC :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶ spaces.{u}.op :=
  rightFibrationClassifier overObjCProjection.{u}

/-- The total space classified by `classifiedObjC` is `κ`-filtered for every regular cardinal `κ`. -/
theorem isKappaFiltered_classifiedObjC_total {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (pullback classifiedObjC.{u} universalRightFibration.{u}.hom) κ :=
  (isKappaFiltered_rightFibrationClassifier_iff overObjCProjection.{u}
    (isRightFibration_simplicialOvercategoryProjection _) κ).2
    (isKappaFiltered_simplicialOvercategory_point (B := nerve FilteredFork.{u}) hκ
      (ComposableArrows.mk₀ objC.{u}))

/-- Path components of the value of `classifiedObjC` at `x` are bijective with `x ⟶ objC`. -/
theorem nonempty_piZero_valueKan_classifiedObjC_equiv (x : FilteredFork.{u}) :
    Nonempty (π₀ (valueKan classifiedObjC.{u} x).obj ≃ (x ⟶ objC.{u})) := by
  obtain ⟨e, he, hw⟩ := exists_equivalence_rightFibrationClassifier overObjCProjection.{u}
    (isRightFibration_simplicialOvercategoryProjection _)
  exact nonempty_piZero_valueKan_equiv_hom_of_equivalence classifiedObjC.{u} e he hw x

/-- The point-overcategory pullback of `classifiedObjC` at `K = Bool` is not `κ`-filtered. -/
theorem not_isKappaFiltered_pullback_classifiedObjC_twoPointOvercategory {κ : Cardinal.{v}} :
    ¬ IsKappaFiltered
      (pullback classifiedObjC.{u}
        (simplicialOvercategoryProjection
          (SSet.const twoPointSpaceOp.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op))) κ := by
  obtain ⟨eA⟩ := nonempty_piZero_valueKan_classifiedObjC_equiv.{u} objA.{u}
  obtain ⟨eC⟩ := nonempty_piZero_valueKan_classifiedObjC_equiv.{u} objC.{u}
  obtain ⟨eT⟩ := nonempty_piZero_valueKan_classifiedObjC_equiv.{u} objT.{u}
  apply not_isKappaFiltered_pullback_twoPointOvercategory
  · exact eA.nontrivial_congr.2 ⟨⟨arrF.{u}, arrG.{u}, arrF_ne_arrG⟩⟩
  · exact eC.subsingleton_congr.2 ⟨fun φ ψ ↦
      (hom_objC_objC_eq_id φ).trans (hom_objC_objC_eq_id ψ).symm⟩
  · exact eT.isEmpty_congr.2 isEmpty_hom_objT_objC.{u}

/-- `classifiedObjC : N(FilteredFork)↑ ⟶ spaces.op` is not `κ`-right exact for any cardinal `κ`,
even though both the base `N(FilteredFork)` and the total space `N(FilteredFork)_{/c}` have
strongly final vertices and are `κ`-filtered for every regular `κ`. -/
theorem not_isKappaRightExact_classifiedObjC {κ : Cardinal.{v}} :
    ¬ IsKappaRightExact classifiedObjC.{u} κ :=
  fun hF ↦ not_isKappaFiltered_pullback_classifiedObjC_twoPointOvercategory
    (hF.isKappaFiltered_pullback_simplicialOvercategoryProjection twoPointSpaceOp.{u})

/-- **Strengthening of `ClassifiedRightExactness.exists_isKappaFiltered_not_isKappaRightExact_classifier`
(HTT Remark 5.3.2.11)**: there exists a right fibration `p : E ⟶ C` of small quasicategories such
that **both** the base `C` (via a strongly final vertex `t`) and the total space `E` (and the
classified total space) are `κ`-filtered for every regular cardinal `κ`, yet
`rightFibrationClassifier p` is **not** `κ`-right exact for any regular cardinal `κ`. -/
theorem exists_isFinal_isKappaFiltered_not_isKappaRightExact_classifier :
    ∃ (E C : SSet.{u}) (_ : C.Quasicategory) (t : C _⦋0⦌) (p : E ⟶ C),
      LeanFormalizations.Quasicategories.IsFinal C t ∧
      IsRightFibration p ∧
      ∀ κ : Cardinal.{v}, κ.IsRegular →
        IsKappaFiltered C κ ∧
        IsKappaFiltered E κ ∧
        IsKappaFiltered (pullback (rightFibrationClassifier p) universalRightFibration.{u}.hom) κ ∧
        ¬ IsKappaRightExact (rightFibrationClassifier p) κ :=
  ⟨_, nerve FilteredFork.{u}, inferInstance, ComposableArrows.mk₀ objT.{u}, overObjCProjection.{u},
    isFinal_nerve_objT.{u},
    isRightFibration_simplicialOvercategoryProjection _,
    fun _ hκ ↦
      ⟨isKappaFiltered_nerve_filteredFork hκ,
        isKappaFiltered_simplicialOvercategory_point (B := nerve FilteredFork.{u}) hκ
          (ComposableArrows.mk₀ objC.{u}),
        isKappaFiltered_classifiedObjC_total hκ,
        not_isKappaRightExact_classifiedObjC⟩⟩

/-- **Bridge to the mounted proof of HTT Proposition 5.3.5.14 (`IndYonedaColimits.lean`)**.

On `C = nerve FilteredFork.{u}`, for every regular cardinal `κ`:
1. `C` has a strongly final vertex `objT` and is `κ`-filtered;
2. `P = yonedaObjCVertex` belongs to `Ind_κ(C)` and its opposite functor `yonedaPresheafOp`
   preserves every `κ`-small colimit that exists in `C`;
3. **Failure of the printed proof step (`#3590`, `@Yonoha` `#3590#issuecomment-8042363483`)**:
   `yonedaPresheafOp : C↑ ⟶ spaces.op` is **not** `κ`-right exact;
4. **Validity of the mounted proof (`IndYonedaColimits.lean`)**: the actual Yoneda factorization
   `J : C↑ ⟶ Ind_κ(C)` **is** `κ`-right exact (`isKappaRightExact_yoneda_indObjects`) and preserves
   all `κ`-small colimits (`isColimitDiagram_yoneda_indObjects`). -/
theorem prop_5_3_5_14_printed_step_counterexample_with_final_base
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    LeanFormalizations.Quasicategories.IsFinal (nerve FilteredFork.{u})
      (ComposableArrows.mk₀ objT.{u}) ∧
    IsKappaFiltered (nerve FilteredFork.{u}) κ ∧
    IsIndObject (nerve FilteredFork.{u}) κ yonedaObjCVertex.{u} ∧
    ¬ IsKappaRightExact yonedaPresheafOp.{u} κ ∧
    ∀ (J : (SSet.uliftFunctor.{u + 1, u}).obj (nerve FilteredFork.{u}) ⟶
        (indObjects (nerve FilteredFork.{u}) κ : SSet.{u + 1})),
      J ≫ (indObjects (nerve FilteredFork.{u}) κ).ι =
        printedYonedaEmbedding (nerve FilteredFork.{u}) →
      IsKappaRightExact J κ :=
  ⟨isFinal_nerve_objT.{u},
    isKappaFiltered_nerve_filteredFork hκ,
    isIndObject_yonedaObjC hκ,
    not_isKappaRightExact_yonedaPresheafOp,
    fun _ hJ ↦ isKappaRightExact_yoneda_indObjects hκ hJ⟩

end

end FilteredBaseRightExactObstruction

end HigherToposTheory
