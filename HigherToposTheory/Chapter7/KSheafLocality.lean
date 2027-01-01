module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.GroupoidObjects
public import Mathlib.Topology.Compactness.Compact

import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.DiagramDecomposition
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import Mathlib.Topology.Separation.Basic

/-!
# K-sheaves on locally compact Hausdorff spaces and locality under open coverings

Formalization of **HTT Definition 7.3.4.1** and **HTT Lemma 7.3.4.8**
([April 9, 2017, PDF pp. 786–789](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=786),
printed pp. 768–771).

## Main definitions (HTT Definition 7.3.4.1)

* `CompactSubsets X`: the poset `K(X)` of compact subsets of a topological space `X`, ordered by
  inclusion.
* `WayBelow K K'`: the relation `K ⋐ K'` asserting that `K ⊆ U ⊆ K'` for some open set `U ⊆ X`,
  and `WayAboveSubposet K` (`K_{K ⋐}(X)`).
* `IsKSheaf F`: a presheaf `F : N(K(X))ᵒᵖ ⟶ C` is a `K`-sheaf if:
  1. `F(∅)` is final in `C`,
  2. for every `K, K' ∈ K(X)`, the square on `(K ∪ K', K, K', K ∩ K')` maps to a pullback square
     in `C`, and
  3. for every `K ∈ K(X)`, the cocone `wayAboveCocone K ≫ F` over `N(K_{K ⋐}(X))ᵒᵖ` with apex
     `F(K)` is a colimit diagram in `C`.
* `kSheaves X C` (`Shv_K(X; C)`) and `kSheavesSpaces X` (`Shv_K(X)`): the full subcategories of
  `Fun(N(K(X))ᵒᵖ, C)` and `Fun(N(K(X))ᵒᵖ, S)` spanned by the `K`-sheaves.

## Main result (HTT Lemma 7.3.4.8)

* `isPointwiseRightKan_of_isKSheaf`: for any Hausdorff space `X` (in particular, every locally
  compact Hausdorff space), any quasicategory `C` (strictly more general than a presentable
  ∞-category with left-exact filtered colimits), any open covering `W` of `X`, and any `K`-sheaf
  `F : N(K(X))ᵒᵖ ⟶ C`, `F` is a pointwise right Kan extension of its restriction to
  `N(K_W(X))ᵒᵖ`.
* `isPointwiseRightKan_of_empty_and_pullback`: the sharper form using only axioms `(1)` and `(2)`
  of `IsKSheaf`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.KSheafLocality

noncomputable section

/-! ### Section 1: Compact subsets, `K ⋐ K'`, and K-sheaves (HTT Definition 7.3.4.1) -/

/-- The poset `K(X)` of compact subsets of a topological space `X`, ordered by inclusion. -/
abbrev CompactSubsets (X : Type u) [TopologicalSpace X] : Type u :=
  { K : Set X // IsCompact K }

/-- The empty compact subset `∅ ∈ K(X)`. -/
@[expose] def emptyCompact {X : Type u} [TopologicalSpace X] : CompactSubsets X :=
  ⟨∅, isCompact_empty⟩

/-- The union `K ∪ K' ∈ K(X)` of two compact subsets. -/
@[expose] def unionCompact {X : Type u} [TopologicalSpace X]
    (K K' : CompactSubsets X) : CompactSubsets X :=
  ⟨K.1 ∪ K'.1, K.2.union K'.2⟩

/-- The intersection `K ∩ K' ∈ K(X)` of two compact subsets in a Hausdorff space. -/
@[expose] def interCompact {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) : CompactSubsets X :=
  ⟨K.1 ∩ K'.1, K.2.inter K'.2⟩

/-- **HTT Definition 7.3.4.1.** For subsets `K, K' ⊆ X`, `WayBelow K K'` (`K ⋐ K'`) holds if
there exists an open subset `U ⊆ X` with `K ⊆ U ⊆ K'`. -/
@[expose] def WayBelow {X : Type u} [TopologicalSpace X] (K K' : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ U ⊆ K'

theorem wayBelow_subset {X : Type u} [TopologicalSpace X] {K K' : Set X}
    (h : WayBelow K K') : K ⊆ K' := by
  rcases h with ⟨_, _, hKU, hUK'⟩
  exact hKU.trans hUK'

/-- **HTT Definition 7.3.4.1.** The subposet `K_{K ⋐}(X) = { K' ∈ K(X) : K ⋐ K' }`. -/
abbrev WayAboveSubposet {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) : Type u :=
  { K' : CompactSubsets X // WayBelow K.1 K'.1 }

/-- The vertex of `N(K(X))ᵒᵖ` corresponding to a compact subset `K ∈ K(X)`. -/
@[expose] def compactVertex {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) : (nerve (CompactSubsets X)).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex K)

private def compactSquareObj {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) (p : Fin 2 × Fin 2) : CompactSubsets X :=
  match p with
  | (0, 0) => unionCompact K K'
  | (1, 0) => K
  | (0, 1) => K'
  | (1, 1) => interCompact K K'

private theorem compactSquareObj_anti {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) {p q : Fin 2 × Fin 2} (h : p ≤ q) :
    compactSquareObj K K' q ≤ compactSquareObj K K' p := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2
  all_goals first
    | exact le_rfl
    | exact Set.subset_union_left
    | exact Set.subset_union_right
    | exact Set.inter_subset_left
    | exact Set.inter_subset_right
    | exact Set.inter_subset_left.trans Set.subset_union_left
    | (exfalso; exact absurd h (by decide))

/-- The contravariant functor `Fin 2 × Fin 2 ⥤ K(X)ᵒᵖ` sending `(0, 0) ↦ K ∪ K'`, `(1, 0) ↦ K`,
`(0, 1) ↦ K'`, `(1, 1) ↦ K ∩ K'`. -/
private def compactSquareFunctor {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) : SquarePoset.{u} ⥤ (CompactSubsets X)ᵒᵖ where
  obj p := op (compactSquareObj K K' p.down)
  map f := (homOfLE (compactSquareObj_anti K K' f.down.down)).op

/-- The commutative square `Δ¹ ⊗ Δ¹ ⟶ N(K(X))ᵒᵖ` with corners `K ∪ K'`, `K`, `K'`, `K ∩ K'`. -/
def compactSquare {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (nerve (CompactSubsets X)).op :=
  squareIsoNerve.hom ≫ nerveMap (compactSquareFunctor K K') ≫ (nerveOpIso (CompactSubsets X)).hom

private abbrev Pt : Type u := Discrete PUnit.{u + 1}

private def wayAboveJoinFunctor {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    Join Pt.{u} (WayAboveSubposet K) ⥤ CompactSubsets X :=
  Join.mkFunctor ((Functor.const _).obj K) (Monotone.functor fun _ _ h ↦ h)
    { app := fun p ↦ homOfLE (wayBelow_subset p.2.2)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- The canonical right cocone `N(K_{K ⋐}(X))ᵒᵖ ⋆ Δ⁰ ⟶ N(K(X))ᵒᵖ` with cone point `K`. -/
def wayAboveCocone {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    simplicialJoin (nerve (WayAboveSubposet K)).op (Δ[0] : SSet.{u}) ⟶
      (nerve (CompactSubsets X)).op :=
  (simplicialLeftConeOpIso (nerve (WayAboveSubposet K))).inv ≫
    SSet.opFunctor.map
      (simplicialJoinBifunctor.map
          (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ 𝟙 _) ≫
        (nerveJoinIso Pt.{u} (WayAboveSubposet K)).inv ≫
        nerveMap (wayAboveJoinFunctor K))

/-- **HTT Definition 7.3.4.1.** A presheaf `F : N(K(X))ᵒᵖ ⟶ C` is a `K`-sheaf if:
1. `F(∅)` is a final object of `C`,
2. for every `K, K' ∈ K(X)`, `F` carries the square `(K ∪ K', K, K', K ∩ K')` to a pullback
   square in `C`, and
3. for every `K ∈ K(X)`, the cocone `wayAboveCocone K ≫ F` with base `N(K_{K ⋐}(X))ᵒᵖ` and cone
   point `F(K)` is a colimit diagram in `C`. -/
@[expose] def IsKSheaf {X : Type u} [TopologicalSpace X] [T2Space X] {C : SSet.{u}}
    (F : (nerve (CompactSubsets X)).op ⟶ C) : Prop :=
  IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)) ∧
    (∀ K K' : CompactSubsets X, IsPullbackSquare (compactSquare K K' ≫ F)) ∧
    (∀ K : CompactSubsets X, IsColimitDiagram (wayAboveCocone K ≫ F))

/-- Defining equivalence for `IsKSheaf`. -/
theorem isKSheaf_iff {X : Type u} [TopologicalSpace X] [T2Space X] {C : SSet.{u}}
    (F : (nerve (CompactSubsets X)).op ⟶ C) :
    IsKSheaf F ↔
      IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)) ∧
        (∀ K K' : CompactSubsets X, IsPullbackSquare (compactSquare K K' ≫ F)) ∧
        (∀ K : CompactSubsets X, IsColimitDiagram (wayAboveCocone K ≫ F)) :=
  Iff.rfl

/-- Equivalence between vertices of `Fun(N(K(X))ᵒᵖ, C)` and maps `N(K(X))ᵒᵖ ⟶ C`. -/
@[expose] def kPresheafVertexEquiv (X : Type u) [TopologicalSpace X] (C : SSet.{u}) :
    ((ihom (nerve (CompactSubsets X)).op).obj C) _⦋0⦌ ≃
      ((nerve (CompactSubsets X)).op ⟶ C) where
  toFun x :=
    CartesianMonoidalCategory.lift (𝟙 (nerve (CompactSubsets X)).op)
        (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)
  invFun F :=
    SSet.yonedaEquiv (MonoidalClosed.curry
      (CartesianMonoidalCategory.fst (nerve (CompactSubsets X)).op (Δ[0] : SSet.{u}) ≫ F))
  left_inv x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
    have hId : CartesianMonoidalCategory.fst (nerve (CompactSubsets X)).op (Δ[0] : SSet.{u}) ≫
        CartesianMonoidalCategory.lift (𝟙 (nerve (CompactSubsets X)).op)
          (SSet.stdSimplex.isTerminalObj₀.from _) =
        𝟙 ((nerve (CompactSubsets X)).op ⊗ (Δ[0] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId, Category.id_comp]
  right_inv F := by
    dsimp only
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- The object property on `h(Fun(N(K(X))ᵒᵖ, C))` selecting the `K`-sheaves. -/
@[expose] def kSheafProperty (X : Type u) [TopologicalSpace X] [T2Space X] (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve (CompactSubsets X)).op).obj C).HomotopyCategory :=
  fun v ↦ IsKSheaf (kPresheafVertexEquiv X C (SSet.HomotopyCategory.objEquiv v))

/-- **HTT Definition 7.3.4.1.** The full subcategory `Shv_K(X; C) ⊆ Fun(N(K(X))ᵒᵖ, C)` spanned by
the `K`-sheaves. -/
@[expose] def kSheaves (X : Type u) [TopologicalSpace X] [T2Space X] (C : SSet.{u}) :
    ((ihom (nerve (CompactSubsets X)).op).obj C).Subcomplex :=
  fullSubcategory ((ihom (nerve (CompactSubsets X)).op).obj C) (kSheafProperty X C)

/-- **HTT Definition 7.3.4.1.** The ∞-category `Shv_K(X) = Shv_K(X; S)` of space-valued
`K`-sheaves. -/
abbrev kSheavesSpaces (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] :
    ((ihom (nerve (CompactSubsets X)).op).obj spaces.{u}).Subcomplex :=
  kSheaves X spaces.{u}

/-- **HTT Lemma 7.3.4.8.** For a collection `W` of subsets of `X`, the object property on
`N(K(X))ᵒᵖ` selecting `K_W(X) = { K ∈ K(X) : ∃ U ∈ W, K ⊆ U }`. -/
@[expose] def coveredCompactProperty {X : Type u} [TopologicalSpace X]
    (W : Set (Set X)) :
    ObjectProperty (nerve (CompactSubsets X)).op.HomotopyCategory :=
  fun v ↦
    ∃ U ∈ W, ((SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv v)).obj 0).1 ⊆ U

theorem coveredCompactProperty_compactVertex_iff {X : Type u} [TopologicalSpace X]
    (W : Set (Set X)) (K : CompactSubsets X) :
    coveredCompactProperty W (SSet.HomotopyCategory.mk (compactVertex K)) ↔
      ∃ U ∈ W, K.1 ⊆ U := by
  change (∃ U ∈ W, ((SSet.opObjEquiv (SSet.opObjEquiv.symm (nerveVertex K))).obj 0).1 ⊆ U) ↔ _
  rw [Equiv.apply_symm_apply]
  rfl

/-! ### Section 2: General thin-nerve and cone/Kan helpers -/

private theorem nerveVertex_eq {J : Type u} [SmallCategory J] (v : (nerve J) _⦋0⦌) :
    v = nerveVertex (v.obj 0) :=
  ComposableArrows.ext₀ rfl

private theorem nerve_hom_ext_of_thin {S : SSet.{u}} {J : Type u} [SmallCategory J]
    [Quiver.IsThin J] {f g : S ⟶ nerve J} (h : f.app (op ⦋0⦌) = g.app (op ⦋0⦌)) : f = g := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  have hObj (i : Fin (m + 1)) : (f.app (op ⦋m⦌) x).obj i = (g.app (op ⦋m⦌) x).obj i := by
    have hi (u : S ⟶ nerve J) :
        (u.app (op ⦋m⦌) x).obj i =
          (u.app (op ⦋0⦌) (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x)).obj 0 := by
      have hnat := ConcreteCategory.congr_hom
        (u.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) x
      exact (congrArg (fun c : ComposableArrows J 0 ↦ c.obj 0) hnat).symm
    rw [hi f, hi g, h]
  exact CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) (fun _ ↦ Subsingleton.elim _ _)) hObj

private theorem nerve_hom_ext_of_thin_apply {S : SSet.{u}} {J : Type u} [SmallCategory J]
    [Quiver.IsThin J] {f g : S ⟶ nerve J}
    (h : ∀ x : S _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply nerve_hom_ext_of_thin
  apply ConcreteCategory.hom_ext
  exact h

private theorem nerveOp_hom_ext_of_thin {S : SSet.{u}} {J : Type u} [SmallCategory J]
    [Quiver.IsThin J] {f g : S ⟶ (nerve J).op}
    (h : ∀ x : S _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply (cancel_mono (nerveOpIso J).inv).1
  apply nerve_hom_ext_of_thin_apply
  intro x
  change (nerveOpIso J).inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) =
    (nerveOpIso J).inv.app (op ⦋0⦌) (g.app (op ⦋0⦌) x)
  rw [h x]

@[reassoc]
private theorem nerveMap_comp' {I J K : Type u} [SmallCategory I] [SmallCategory J]
    [SmallCategory K] (F : I ⥤ J) (G : J ⥤ K) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

@[reassoc]
private theorem nerveJoinIso_inl' (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInl (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclLeft A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl A B

@[reassoc]
private theorem nerveJoinIso_inr' (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInr (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclRight A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr A B

private theorem nerveOpIso_hom_nerveVertex {J : Type u} [SmallCategory J] (a : J) :
    (nerveOpIso J).hom.app (op ⦋0⦌) (nerveVertex (op a)) =
      SSet.opObjEquiv.symm (nerveVertex a) := by
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ (nerveOpIso_hom_app_obj J (nerveVertex (op a)) 0)

private theorem nerveOpIso_inv_nerveVertex {J : Type u} [SmallCategory J] (a : J) :
    (nerveOpIso J).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex a)) =
      nerveVertex (op a) := by
  have h := congrArg ((nerveOpIso J).inv.app (op ⦋0⦌)) (nerveOpIso_hom_nerveVertex a).symm
  rwa [Iso.hom_inv_id_app_apply] at h

private theorem isFinal_iff_isInitial_op {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsInitial C.op (SSet.opObjEquiv.symm x) := by
  let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
  have h : e.hom.app (op ⦋0⦌) x = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x) := rfl
  change IsFinal C x ↔ IsFinal C.op.op (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x))
  rw [← h]
  refine ⟨fun hx ↦ hx.map_iso e, fun hx ↦ ?_⟩
  have hx' := hx.map_iso e.symm
  change IsFinal C (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at hx'
  rwa [Iso.hom_inv_id_app_apply] at hx'

private theorem isColimitDiagram_of_iso {K L C : SSet.{u}} [C.Quasicategory] (e : K ≅ L)
    (c : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔
      IsColimitDiagram (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) :=
  isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c

private theorem stdSimplexZero_eq (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    x = SSet.stdSimplex.obj₀Equiv.symm 0 :=
  SSet.stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)

private theorem simplicialJoinInr_zero_eq_vertex (K : SSet.{u}) :
    (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      simplicialRightConeVertex K := by
  have h0 : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
    (stdSimplexZero_eq _).symm
  rw [h0, simplicialRightConeVertex]
  exact (SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (simplicialRightConePoint.app K)).symm.trans
    (congrArg SSet.yonedaEquiv (Category.id_comp _))

private def joinOpIso (X Y : SSet.{u}) :
    (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  simplicialJoinOpIso X Y

private theorem joinOpIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl X Y) ≫ (joinOpIso X Y).hom =
      simplicialJoinInr Y.op X.op :=
  simplicialJoinOpIso_inl X Y

private theorem joinOpIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫ (joinOpIso X' Y').hom =
      (joinOpIso X Y).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) :=
  simplicialJoinOpIso_naturality f g

private def leftConeOpIso (K : SSet.{u}) :
    (simplicialJoin (Δ[0] : SSet.{u}) K).op ≅ simplicialJoin K.op (Δ[0] : SSet.{u}) :=
  joinOpIso (Δ[0] : SSet.{u}) K ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (stdSimplex.opIso ⦋0⦌))

private theorem leftConeOpIso_inv_inl (K : SSet.{u}) :
    simplicialJoinInl K.op (Δ[0] : SSet.{u}) ≫ (leftConeOpIso K).inv =
      SSet.opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) K) :=
  simplicialLeftConeOpIso_inv_diagram K

private theorem leftConeOpIso_inv_inr (K : SSet.{u}) :
    simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫ (leftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
  rw [Iso.comp_inv_eq]
  dsimp only [leftConeOpIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
    joinOpIso_inl,
    show simplicialJoinInr K.op (Δ[0] : SSet.{u}).op ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom) =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInr K.op (Δ[0] : SSet.{u}) from
      simplicialJoinInr_naturality _ _,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem sset_hom_ext_simplicialJoin_app {A B C : SSet.{u}}
    {f g : simplicialJoin A B ⟶ C}
    (hL : simplicialJoinInl A B ≫ f = simplicialJoinInl A B ≫ g)
    (hR : simplicialJoinInr A B ≫ f = simplicialJoinInr A B ≫ g)
    (v : (simplicialJoin A B) _⦋0⦌) :
    f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v := by
  rcases HigherToposTheory.simplicialJoin_vertex_mem_range A B v with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) b

/-- Evaluation of `compactSquare K K'` at the `(0, 0)` corner (`K ∪ K'`). -/
theorem compactSquare_zero_zero {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) =
      compactVertex (unionCompact K K') := by
  dsimp only [compactSquare]
  change (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
    (nerveVertex (op (unionCompact K K'))) = compactVertex (unionCompact K K')
  exact nerveOpIso_hom_nerveVertex (unionCompact K K')

/-- Evaluation of `compactSquare K K'` at the `(1, 0)` corner (`K`). -/
theorem compactSquare_one_zero {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 0) =
      compactVertex K := by
  dsimp only [compactSquare]
  change (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
    (nerveVertex (op K)) = compactVertex K
  exact nerveOpIso_hom_nerveVertex K

/-- Evaluation of `compactSquare K K'` at the `(0, 1)` corner (`K'`). -/
theorem compactSquare_zero_one {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) =
      compactVertex K' := by
  dsimp only [compactSquare]
  change (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
    (nerveVertex (op K')) = compactVertex K'
  exact nerveOpIso_hom_nerveVertex K'

/-- Evaluation of `compactSquare K K'` at the `(1, 1)` corner (`K ∩ K'`). -/
theorem compactSquare_one_one {X : Type u} [TopologicalSpace X] [T2Space X]
    (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 1) =
      compactVertex (interCompact K K') := by
  dsimp only [compactSquare]
  change (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
    (nerveVertex (op (interCompact K K'))) = compactVertex (interCompact K K')
  exact nerveOpIso_hom_nerveVertex (interCompact K K')

/-- Restricting `wayAboveCocone K` to its base `N(K_{K ⋐}(X))ᵒᵖ` recovers the opposite of the
canonical inclusion `K_{K ⋐}(X) ⥤ K(X)`. -/
theorem wayAboveCocone_inl {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    simplicialJoinInl (nerve (WayAboveSubposet K)).op (Δ[0] : SSet.{u}) ≫ wayAboveCocone K =
      SSet.opFunctor.map (nerveMap (Monotone.functor (f := (Subtype.val : WayAboveSubposet K →
        CompactSubsets X)) fun _ _ h ↦ h)) := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (WayAboveSubposet K)) ⟶
      simplicialJoin (nerve Pt.{u}) (nerve (WayAboveSubposet K)) :=
    simplicialJoinBifunctor.map (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ 𝟙 _)
  change simplicialJoinInl _ _ ≫ (leftConeOpIso (nerve (WayAboveSubposet K))).inv ≫
      SSet.opFunctor.map (f ≫ (nerveJoinIso Pt.{u} (WayAboveSubposet K)).inv ≫
        nerveMap (wayAboveJoinFunctor K)) = _
  rw [← Category.assoc, leftConeOpIso_inv_inl, ← CategoryTheory.Functor.map_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc,
    show simplicialJoinInr _ _ ≫ f =
      𝟙 _ ≫ simplicialJoinInr (nerve Pt.{u}) (nerve (WayAboveSubposet K)) from
      simplicialJoinInr_naturality _ _,
    Category.id_comp, Category.assoc, nerveJoinIso_inr'_assoc, nerveMap_comp']
  rfl

/-- Restricting `wayAboveCocone K` to its cone point `Δ⁰` picks out the vertex `K`. -/
theorem wayAboveCocone_inr {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    simplicialJoinInr (nerve (WayAboveSubposet K)).op (Δ[0] : SSet.{u}) ≫ wayAboveCocone K =
      SSet.const (compactVertex K) := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (WayAboveSubposet K)) ⟶
      simplicialJoin (nerve Pt.{u}) (nerve (WayAboveSubposet K)) :=
    simplicialJoinBifunctor.map (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ 𝟙 _)
  change simplicialJoinInr _ _ ≫ (leftConeOpIso (nerve (WayAboveSubposet K))).inv ≫
      SSet.opFunctor.map (f ≫ (nerveJoinIso Pt.{u} (WayAboveSubposet K)).inv ≫
        nerveMap (wayAboveJoinFunctor K)) = _
  rw [← Category.assoc, leftConeOpIso_inv_inr, Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hInl :
      simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (WayAboveSubposet K)) ≫
          f ≫ (nerveJoinIso Pt.{u} (WayAboveSubposet K)).inv ≫
          nerveMap (wayAboveJoinFunctor K) =
        SSet.const (nerveVertex K) := by
    rw [← Category.assoc,
      show simplicialJoinInl _ _ ≫ f =
        SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ≫
          simplicialJoinInl (nerve Pt.{u}) (nerve (WayAboveSubposet K)) from
        simplicialJoinInl_naturality _ _,
      Category.assoc, nerveJoinIso_inl'_assoc, nerveMap_comp']
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hInl]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

private theorem isLimitDiagram_iff_leftConeOpIso {K C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram q ↔ IsColimitDiagram ((leftConeOpIso K).inv ≫ SSet.opFunctor.map q) :=
  isLimitDiagram_iff_isColimitDiagram_opposite (K := K) q

private theorem isLimitDiagram_of_iso {K L C : SSet.{u}} [C.Quasicategory] (e : K ≅ L)
    (c : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ C) :
    IsLimitDiagram c ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ c) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_leftConeOpIso, isLimitDiagram_iff_leftConeOpIso]
  have hEq :
      (leftConeOpIso K).inv ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ c) =
        simplicialJoinBifunctor.map ((SSet.opFunctor.mapIso e).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (leftConeOpIso L).inv ≫ SSet.opFunctor.map c := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.eq_comp_inv, Category.assoc]
    have hnat := joinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) e.hom
    rw [CategoryTheory.Functor.map_id] at hnat
    dsimp only [leftConeOpIso, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
      Functor.mapIso_hom]
    rw [Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
      ← Category.assoc (SSet.opFunctor.map _), hnat, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.comp_id, ← Functor.map_comp, prod_comp, Category.comp_id,
      Iso.inv_hom_id]
  rw [hEq]
  exact isColimitDiagram_of_iso (SSet.opFunctor.mapIso e) ((leftConeOpIso L).inv ≫ SSet.opFunctor.map c)

private def pullbackIsoOfIsos {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SSet.{u}}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : eX.hom ≫ f₂ = f₁ ≫ eZ.hom) (hg : eY.hom ≫ g₂ = g₁ ≫ eZ.hom) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.lift (pullback.fst f₁ g₁ ≫ eX.hom) (pullback.snd f₁ g₁ ≫ eY.hom) (by
    rw [Category.assoc, hf, Category.assoc, hg, ← Category.assoc, pullback.condition,
      Category.assoc])
  inv := pullback.lift (pullback.fst f₂ g₂ ≫ eX.inv) (pullback.snd f₂ g₂ ≫ eY.inv) (by
    have hf' : eX.inv ≫ f₁ = f₂ ≫ eZ.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hg' : eY.inv ≫ g₁ = g₂ ≫ eZ.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, hf', Category.assoc, hg', ← Category.assoc, pullback.condition,
      Category.assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private def overIsoOfIso {S X Y : SSet.{u}} {σ : S ⟶ X} {τ : S ⟶ Y}
    (e : X ≅ Y) (h : σ ≫ e.hom = τ) :
    simplicialOvercategory σ ≅ simplicialOvercategory τ where
  hom := simplicialOvercategoryChange σ (𝟙 S) e.hom (by rw [Category.id_comp, h])
  inv := simplicialOvercategoryChange τ (𝟙 S) e.inv
    (by rw [Category.id_comp, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (simplicialOvercategoryHomEquiv σ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange σ _ _ _),
      simplicialOvercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.id_comp]
    have hId : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory σ) ×ₘ 𝟙 S) = 𝟙 _ :=
      CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory σ, S)
    rw [hId, Category.id_comp]
  inv_hom_id := by
    apply (simplicialOvercategoryHomEquiv τ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange τ _ _ _),
      simplicialOvercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.id_comp]
    have hId : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory τ) ×ₘ 𝟙 S) = 𝟙 _ :=
      CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory τ, S)
    rw [hId, Category.id_comp]

private def underIsoOfIso {S X Y : SSet.{u}} {σ : S ⟶ X} {τ : S ⟶ Y}
    (e : X ≅ Y) (h : σ ≫ e.hom = τ) :
    simplicialUndercategory σ ≅ simplicialUndercategory τ where
  hom := simplicialUndercategoryChange σ (𝟙 S) e.hom (by rw [Category.id_comp, h])
  inv := simplicialUndercategoryChange τ (𝟙 S) e.inv
    (by rw [Category.id_comp, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv σ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange σ _ _ _),
      simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.id_comp]
    have hId : simplicialJoinBifunctor.map (𝟙 S ×ₘ 𝟙 (simplicialUndercategory σ)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id simplicialJoinBifunctor (S, simplicialUndercategory σ)
    rw [hId, Category.id_comp]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv τ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange τ _ _ _),
      simplicialUndercategoryHomEquiv_change, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc, ← Functor.map_comp, prod_comp,
      Category.id_comp, Category.id_comp]
    have hId : simplicialJoinBifunctor.map (𝟙 S ×ₘ 𝟙 (simplicialUndercategory τ)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id simplicialJoinBifunctor (S, simplicialUndercategory τ)
    rw [hId, Category.id_comp]

private def nerveOrderIso {A B : Type u} [PartialOrder A] [PartialOrder B] (e : A ≃o B) :
    nerve A ≅ nerve B where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := by
    apply nerve_hom_ext_of_thin_apply
    intro x
    exact ComposableArrows.ext₀ (e.symm_apply_apply (x.obj 0))
  inv_hom_id := by
    apply nerve_hom_ext_of_thin_apply
    intro x
    exact ComposableArrows.ext₀ (e.apply_symm_apply (x.obj 0))

private theorem isColimitDiagram_of_isEmpty {K C : SSet.{u}} [C.Quasicategory]
    (hEmpty : IsEmpty (K _⦋0⦌)) (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔
      IsInitial C (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  have hK : IsInitial K := by
    refine IsInitial.ofUniqueHom (fun Y ↦ {
      app := fun d ↦ TypeCat.ofHom fun x ↦
        (hEmpty.false (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x)).elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (hEmpty.false (K.map (SimplexCategory.const ⦋0⦌ _ 0).op x)).elim })
      fun Y f ↦ by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro x
        exact (hEmpty.false (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x)).elim
  let e : ⊥_ SSet.{u} ≅ K := initialIsInitial.uniqueUpToIso hK
  rw [isColimitDiagram_of_iso e c]
  have hConst :
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c =
        (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).inv ≫
          SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    apply (cancel_epi (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u}))
      (Δ[0] : SSet.{u})).hom).1
    rw [Iso.hom_inv_id_assoc]
    have hInr :
        (simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})).hom =
          simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) := rfl
    rw [hInr, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hConst]
  exact (isInitial_iff_isColimitDiagram_empty _).symm

/-- Transitivity of `IsPointwiseRightKan` (HTT Proposition 4.3.2.8, opposite form). -/
private theorem isPointwiseRightKan_iff_of_middleExtension
    {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁) (F : B ⟶ C)
    (h₁ : IsPointwiseRightKan
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
      ((fullSubcategory B P₁).ι ≫ F)) :
    IsPointwiseRightKan P₁ F ↔ IsPointwiseRightKan P₀ F := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : (⊤_ SSet.{u}).op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : SSet.InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  let : SSet.InnerFibration (SSet.opFunctor.map (terminal.from C)) :=
    (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations
        (terminal.from C)).1 (SSet.mem_innerFibrations _))
  rw [isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension P₁ F,
    isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension P₀ F,
    PointwiseKanExtension.isPointwiseRelativeRightKanExtension_iff_opposite,
    PointwiseKanExtension.isPointwiseRelativeRightKanExtension_iff_opposite]
  let Q₀ := PointwiseKanExtension.oppositeObjectProperty P₀
  let Q₁ := PointwiseKanExtension.oppositeObjectProperty P₁
  have hQ : Q₀ ≤ Q₁ := by
    intro y hy
    obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    exact h _ hy
  have hPrefix₁ :
      PointwiseKanExtension.oppositeFullSubcategoryDiagram P₁ ((fullSubcategory B P₁).ι ≫ F) =
        (fullSubcategory B.op Q₁).ι ≫ SSet.opFunctor.map F := by
    dsimp only [PointwiseKanExtension.oppositeFullSubcategoryDiagram]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq]
    exact (PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι P₁).symm
  have hPrefix₀ :
      PointwiseKanExtension.oppositeFullSubcategoryDiagram P₀ ((fullSubcategory B P₀).ι ≫ F) =
        (fullSubcategory B.op Q₀).ι ≫ SSet.opFunctor.map F := by
    dsimp only [PointwiseKanExtension.oppositeFullSubcategoryDiagram]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq]
    exact (PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι P₀).symm
  rw [hPrefix₁, hPrefix₀]
  let B₁ : SSet.{u} := (fullSubcategory B P₁ : SSet.{u})
  let : B₁.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory P₁
  let : B₁.op.Quasicategory := quasicategory_op
  let R₀ : ObjectProperty B₁.HomotopyCategory :=
    P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι)
  have hMidRel :=
    (isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension R₀
      ((fullSubcategory B P₁).ι ≫ F)).1 h₁
  have hMidOp :=
    (PointwiseKanExtension.isPointwiseRelativeRightKanExtension_iff_opposite R₀
      ((fullSubcategory B₁ R₀).ι ≫ (fullSubcategory B P₁).ι ≫ F) (terminal.from C)
      (terminal.from B₁) ((fullSubcategory B P₁).ι ≫ F)).1 hMidRel
  let eB₁ : B₁.op ≅ (fullSubcategory B.op Q₁ : SSet.{u}) :=
    PointwiseKanExtension.fullSubcategoryOppositeIso P₁
  have heB₁_ι : eB₁.inv ≫ SSet.opFunctor.map (fullSubcategory B P₁).ι =
      (fullSubcategory B.op Q₁).ι := by
    rw [Iso.inv_comp_eq]
    exact (PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι P₁).symm
  let Q₀' : ObjectProperty (fullSubcategory B.op Q₁ : SSet.{u}).HomotopyCategory :=
    Q₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B.op Q₁).ι)
  have hMid :
      PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension Q₀'
        ((fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι ≫
          (fullSubcategory B.op Q₁).ι ≫ SSet.opFunctor.map F)
        (SSet.opFunctor.map (terminal.from C))
        ((fullSubcategory B.op Q₁).ι ≫ SSet.opFunctor.map (terminal.from B))
        ((fullSubcategory B.op Q₁).ι ≫ SSet.opFunctor.map F) := by
    refine ⟨rfl, ?_, fun y ↦ ?_⟩
    · rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← heB₁_ι,
        Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp]
      exact congrArg (fun g ↦ eB₁.inv ≫ SSet.opFunctor.map g) (terminal.hom_ext _ _)
    · let x : B₁.op _⦋0⦌ := eB₁.inv.app (op ⦋0⦌) y
      have hPt := hMidOp.pointwise x
      let subIso :
          (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀' : SSet.{u}) ≅
            (fullSubcategory B₁.op (PointwiseKanExtension.oppositeObjectProperty R₀) : SSet.{u}) :=
        { hom := SSet.Subcomplex.lift ((fullSubcategory _ Q₀').ι ≫ eB₁.inv) (by
            apply range_le_fullSubcategory_of_vertices
            intro v
            have hv : Q₀' (SSet.HomotopyCategory.mk v.val) :=
              (mem_fullSubcategory_obj_zero Q₀' v.val).1 v.property
            change PointwiseKanExtension.oppositeObjectProperty R₀
              (SSet.HomotopyCategory.mk (eB₁.inv.app (op ⦋0⦌) v.val))
            obtain ⟨w, hw⟩ := SSet.opObjEquiv.symm.surjective (eB₁.inv.app (op ⦋0⦌) v.val)
            rw [← hw, PointwiseKanExtension.oppositeObjectProperty_mk]
            change P₀ (SSet.HomotopyCategory.mk ((fullSubcategory B P₁).ι.app (op ⦋0⦌) w))
            have hveq : (fullSubcategory B.op Q₁).ι.app (op ⦋0⦌) v.val =
                SSet.opObjEquiv.symm ((fullSubcategory B P₁).ι.app (op ⦋0⦌) w) := by
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heB₁_ι (op ⦋0⦌)) v.val
              change (SSet.opFunctor.map (fullSubcategory B P₁).ι).app (op ⦋0⦌)
                (eB₁.inv.app (op ⦋0⦌) v.val) = (fullSubcategory B.op Q₁).ι.app (op ⦋0⦌) v.val at h1
              rw [← h1, ← hw]
              rfl
            dsimp only [Q₀', Q₀] at hv
            rw [ObjectProperty.prop_inverseImage_iff, SSet.mapHomotopyCategory_obj_mk,
              hveq, PointwiseKanExtension.oppositeObjectProperty_mk] at hv
            exact hv)
          inv := SSet.Subcomplex.lift ((fullSubcategory _ _).ι ≫ eB₁.hom) (by
            apply range_le_fullSubcategory_of_vertices
            intro v
            have hv : PointwiseKanExtension.oppositeObjectProperty R₀
                (SSet.HomotopyCategory.mk v.val) :=
              (mem_fullSubcategory_obj_zero _ v.val).1 v.property
            change Q₀' (SSet.HomotopyCategory.mk (eB₁.hom.app (op ⦋0⦌) v.val))
            dsimp only [Q₀', Q₀]
            rw [ObjectProperty.prop_inverseImage_iff, SSet.mapHomotopyCategory_obj_mk]
            obtain ⟨w, hw⟩ := SSet.opObjEquiv.symm.surjective v.val
            rw [← hw, PointwiseKanExtension.oppositeObjectProperty_mk] at hv
            have hveq : (fullSubcategory B.op Q₁).ι.app (op ⦋0⦌) (eB₁.hom.app (op ⦋0⦌) v.val) =
                SSet.opObjEquiv.symm ((fullSubcategory B P₁).ι.app (op ⦋0⦌) w) := by
              have h1 := ConcreteCategory.congr_hom
                (NatTrans.congr_app (PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι P₁) (op ⦋0⦌))
                v.val
              change (fullSubcategory B.op Q₁).ι.app (op ⦋0⦌) (eB₁.hom.app (op ⦋0⦌) v.val) =
                (SSet.opFunctor.map (fullSubcategory B P₁).ι).app (op ⦋0⦌) v.val at h1
              rw [h1, ← hw]
              rfl
            rw [hveq, PointwiseKanExtension.oppositeObjectProperty_mk]
            exact hv)
          hom_inv_id := by
            apply (cancel_mono (fullSubcategory _ Q₀').ι).1
            rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
              SSet.Subcomplex.lift_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id,
              Category.id_comp]
          inv_hom_id := by
            apply (cancel_mono (fullSubcategory _ _).ι).1
            rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
              SSet.Subcomplex.lift_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id,
              Category.id_comp] }
      have hxYon : SSet.yonedaEquiv.symm y ≫ eB₁.inv = SSet.yonedaEquiv.symm x := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      let overIso :
          simplicialOvercategory (SSet.yonedaEquiv.symm y) ≅
            simplicialOvercategory (SSet.yonedaEquiv.symm x) :=
        overIsoOfIso eB₁.symm hxYon
      let commaIso :
          PointwiseKanExtension.commaLink Q₀' y ≅
            PointwiseKanExtension.commaLink
              (PointwiseKanExtension.oppositeObjectProperty R₀) x :=
        pullbackIsoOfIsos overIso subIso eB₁.symm
          (by dsimp only [overIso, overIsoOfIso]; rw [simplicialOvercategoryChange_projection])
          (by dsimp only [subIso]; rw [SSet.Subcomplex.lift_ι]; rfl)
      have hCone :
          PointwiseKanExtension.inducedCommaCone Q₀'
              ((fullSubcategory B.op Q₁).ι ≫ SSet.opFunctor.map F) y =
            simplicialJoinBifunctor.map (commaIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              PointwiseKanExtension.inducedCommaCone
                (PointwiseKanExtension.oppositeObjectProperty R₀)
                (SSet.opFunctor.map ((fullSubcategory B P₁).ι ≫ F)) x := by
        dsimp only [PointwiseKanExtension.inducedCommaCone]
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        have hEval :
            PointwiseKanExtension.linkEvaluation (fullSubcategory _ Q₀').ι
                (SSet.yonedaEquiv.symm y) ≫ eB₁.inv =
              simplicialJoinBifunctor.map (commaIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                PointwiseKanExtension.linkEvaluation
                  (fullSubcategory B₁.op (PointwiseKanExtension.oppositeObjectProperty R₀)).ι
                  (SSet.yonedaEquiv.symm x) := by
          have hL :
              PointwiseKanExtension.linkEvaluation (fullSubcategory _ Q₀').ι
                  (SSet.yonedaEquiv.symm y) =
                (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm y) _
                  (pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
                    (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι)).val := by
            have h := PointwiseKanExtension.linkEvaluation_on_probe
              (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι
              (SSet.yonedaEquiv.symm y) (𝟙 _)
            rw [show 𝟙 _ ×ₘ 𝟙 (Δ[0] : SSet.{u}) = 𝟙 _ from rfl,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
            exact h
          have hR := PointwiseKanExtension.linkEvaluation_on_probe
            (fullSubcategory B₁.op (PointwiseKanExtension.oppositeObjectProperty R₀)).ι
            (SSet.yonedaEquiv.symm x) commaIso.hom
          have h2 := simplicialOvercategoryHomEquiv_change (SSet.yonedaEquiv.symm y)
            (𝟙 (Δ[0] : SSet.{u})) eB₁.inv (by rw [Category.id_comp, hxYon])
            (pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
              (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι)
          have hId :
              simplicialJoinBifunctor.map
                  (𝟙 (pullback (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
                    (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι) ×ₘ
                    𝟙 (Δ[0] : SSet.{u})) =
                𝟙 (simplicialJoin
                  (pullback (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
                    (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι)
                  (Δ[0] : SSet.{u})) :=
            CategoryTheory.Functor.map_id simplicialJoinBifunctor _
          have h2' :
              (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm y) _
                  (pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
                    (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι)).val ≫
                eB₁.inv =
                (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) _
                  (pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
                    (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι ≫
                    overIso.hom)).val := by
            dsimp only [overIso, overIsoOfIso, Iso.symm_hom]
            simpa only [hId, Category.id_comp] using h2.symm
          have hFst : commaIso.hom ≫
              pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x))
                (fullSubcategory B₁.op (PointwiseKanExtension.oppositeObjectProperty R₀)).ι =
              pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
                (fullSubcategory (fullSubcategory B.op Q₁ : SSet.{u}) Q₀').ι ≫ overIso.hom :=
            pullback.lift_fst _ _ _
          rw [hL, hR, hFst]
          exact h2'
        rw [← heB₁_ι, ← Category.assoc (PointwiseKanExtension.linkEvaluation _ _), hEval,
          Category.assoc, Category.assoc]
      have hTermOp : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
        IsTerminal.ofUniqueHom
          (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
            SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
          (fun X m ↦ by
            apply SSet.opEquivalence.inverse.map_injective
            have h1 : SSet.opEquivalence.inverse.obj (SSet.opFunctor.obj (⊤_ SSet.{u})) ≅
                ⊤_ SSet.{u} :=
              SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
            exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTermOp] at hPt ⊢
      rw [hCone]
      exact (isColimitDiagram_of_iso commaIso _).1 hPt
  exact PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_middleExtension
    hQ (SSet.opFunctor.map F) (SSet.opFunctor.map (terminal.from C))
    (SSet.opFunctor.map (terminal.from B)) hMid

/-! ### Section 3: Compact-Hausdorff separation and poset infrastructure -/

/-- For a compact subset `K` of a Hausdorff space covered by two open sets `W₁, W₂`,
there exist compact subsets `K₁ ⊆ W₁` and `K₂ ⊆ W₂` with `K₁ ∪ K₂ = K`. -/
private theorem exists_compact_cover_pair {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hSub : K.1 ⊆ W₁ ∪ W₂) :
    ∃ K₁ K₂ : CompactSubsets X, K₁.1 ⊆ W₁ ∧ K₂.1 ⊆ W₂ ∧ K₁.1 ∪ K₂.1 = K.1 := by
  obtain ⟨K₁, K₂, hK₁, hK₂, h₁, h₂, hU⟩ := K.2.binary_compact_cover hW₁ hW₂ hSub
  exact ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩, h₁, h₂, hU.symm⟩

/-- The subposet `{ K' ∈ K(X) : K' ⊆ K }` of compact subsets of `K`. -/
private abbrev DownCompact {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) : Type u :=
  { K' : CompactSubsets X // K' ≤ K }

/-- The inclusion functor `DownCompact K ⥤ CompactSubsets X`. -/
private def downCompactIncl {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    DownCompact K ⥤ CompactSubsets X :=
  Monotone.functor fun _ _ h ↦ h

/-- The subposet `K_W(K) = { K' ∈ K(X) : K' ⊆ K ∧ ∃ U ∈ W, K' ⊆ U }`. -/
private abbrev CoveredDownCompact {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) : Type u :=
  { K' : CompactSubsets X // K' ≤ K ∧ ∃ U ∈ W, K'.1 ⊆ U }

/-- The inclusion functor `CoveredDownCompact K W ⥤ CompactSubsets X`. -/
private def coveredDownIncl {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    CoveredDownCompact K W ⥤ CompactSubsets X :=
  Monotone.functor fun _ _ h ↦ h

/-- The join functor `N(K_W(K)) ⋆ [0] ⥤ K(X)` sending the cone point to `K`. -/
private def coveredDownRightConeFunctor {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    Join (CoveredDownCompact K W) Pt.{u} ⥤ CompactSubsets X :=
  Join.mkFunctor (coveredDownIncl K W) ((Functor.const _).obj K)
    { app := fun p ↦ homOfLE p.1.2.1
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- The join functor `[0] ⋆ K_W(K)ᵒᵖ ⥤ K(X)ᵒᵖ` sending the cone point to `K`. -/
private def coveredDownLeftConeFunctor {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    Join Pt.{u} (CoveredDownCompact K W)ᵒᵖ ⥤ (CompactSubsets X)ᵒᵖ :=
  Join.mkFunctor ((Functor.const _).obj (op K)) (coveredDownIncl K W).op
    { app := fun p ↦ (homOfLE p.2.unop.2.1).op
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- The right cocone `N(K_W(K)) ⋆ Δ⁰ ⟶ N(K(X))` sending the cone point to `K`. -/
private def coveredDownRightCocone {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    simplicialJoin (nerve (CoveredDownCompact K W)) (Δ[0] : SSet.{u}) ⟶
      nerve (CompactSubsets X) :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u}))) ≫
    (nerveJoinIso (CoveredDownCompact K W) Pt.{u}).inv ≫
    nerveMap (coveredDownRightConeFunctor K W)

/-- The left cone `Δ⁰ ⋆ N(K_W(K))ᵒᵖ ⟶ N(K(X))ᵒᵖ` sending the cone point to `K`. -/
private def coveredDownLeftCone {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (CoveredDownCompact K W)).op ⟶
      (nerve (CompactSubsets X)).op :=
  simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ
        (nerveOpIso (CoveredDownCompact K W)).inv) ≫
    (nerveJoinIso Pt.{u} (CoveredDownCompact K W)ᵒᵖ).inv ≫
    nerveMap (coveredDownLeftConeFunctor K W) ≫
    (nerveOpIso (CompactSubsets X)).hom

private theorem coveredDownLeftCone_inl {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (CoveredDownCompact K W)).op ≫
        coveredDownLeftCone K W =
      SSet.const (compactVertex K) := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (CoveredDownCompact K W)).op ⟶
      simplicialJoin (nerve Pt.{u}) (nerve (CoveredDownCompact K W)ᵒᵖ) :=
    simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ
        (nerveOpIso (CoveredDownCompact K W)).inv)
  change simplicialJoinInl _ _ ≫ f ≫
      (nerveJoinIso Pt.{u} (CoveredDownCompact K W)ᵒᵖ).inv ≫
      nerveMap (coveredDownLeftConeFunctor K W) ≫ (nerveOpIso (CompactSubsets X)).hom = _
  rw [← Category.assoc,
    show simplicialJoinInl _ _ ≫ f =
      SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ≫
        simplicialJoinInl (nerve Pt.{u}) (nerve (CoveredDownCompact K W)ᵒᵖ) from
      simplicialJoinInl_naturality _ _,
    Category.assoc, nerveJoinIso_inl'_assoc, nerveMap_comp'_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact nerveOpIso_hom_nerveVertex K

private theorem coveredDownLeftCone_inr {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (CoveredDownCompact K W)).op ≫
        coveredDownLeftCone K W =
      (nerveOpIso (CoveredDownCompact K W)).inv ≫
        nerveMap (coveredDownIncl K W).op ≫ (nerveOpIso (CompactSubsets X)).hom := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve (CoveredDownCompact K W)).op ⟶
      simplicialJoin (nerve Pt.{u}) (nerve (CoveredDownCompact K W)ᵒᵖ) :=
    simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ
        (nerveOpIso (CoveredDownCompact K W)).inv)
  change simplicialJoinInr _ _ ≫ f ≫
      (nerveJoinIso Pt.{u} (CoveredDownCompact K W)ᵒᵖ).inv ≫
      nerveMap (coveredDownLeftConeFunctor K W) ≫ (nerveOpIso (CompactSubsets X)).hom = _
  rw [← Category.assoc,
    show simplicialJoinInr _ _ ≫ f =
      (nerveOpIso (CoveredDownCompact K W)).inv ≫
        simplicialJoinInr (nerve Pt.{u}) (nerve (CoveredDownCompact K W)ᵒᵖ) from
      simplicialJoinInr_naturality _ _,
    Category.assoc, nerveJoinIso_inr'_assoc, nerveMap_comp'_assoc]
  rfl

private theorem coveredDownRightCocone_inl {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    simplicialJoinInl (nerve (CoveredDownCompact K W)) (Δ[0] : SSet.{u}) ≫
        coveredDownRightCocone K W =
      nerveMap (coveredDownIncl K W) := by
  let f : simplicialJoin (nerve (CoveredDownCompact K W)) (Δ[0] : SSet.{u}) ⟶
      simplicialJoin (nerve (CoveredDownCompact K W)) (nerve Pt.{u}) :=
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})))
  change simplicialJoinInl _ _ ≫ f ≫
      (nerveJoinIso (CoveredDownCompact K W) Pt.{u}).inv ≫
      nerveMap (coveredDownRightConeFunctor K W) = _
  rw [← Category.assoc,
    show simplicialJoinInl _ _ ≫ f =
      simplicialJoinInl (nerve (CoveredDownCompact K W)) (nerve Pt.{u}) from
      (simplicialJoinInl_naturality _ _).trans (Category.id_comp _),
    nerveJoinIso_inl'_assoc, nerveMap_comp']
  rfl

private theorem coveredDownRightCocone_inr {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W : Set (Set X)) :
    simplicialJoinInr (nerve (CoveredDownCompact K W)) (Δ[0] : SSet.{u}) ≫
        coveredDownRightCocone K W =
      SSet.const (nerveVertex K) := by
  let f : simplicialJoin (nerve (CoveredDownCompact K W)) (Δ[0] : SSet.{u}) ⟶
      simplicialJoin (nerve (CoveredDownCompact K W)) (nerve Pt.{u}) :=
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})))
  change simplicialJoinInr _ _ ≫ f ≫
      (nerveJoinIso (CoveredDownCompact K W) Pt.{u}).inv ≫
      nerveMap (coveredDownRightConeFunctor K W) = _
  rw [← Category.assoc,
    show simplicialJoinInr _ _ ≫ f =
      SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ≫
        simplicialJoinInr (nerve (CoveredDownCompact K W)) (nerve Pt.{u}) from
      simplicialJoinInr_naturality _ _,
    Category.assoc, nerveJoinIso_inr'_assoc, nerveMap_comp']
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

private theorem oppositeLimitConeDiagram_coveredDownLeftCone {X : Type u} [TopologicalSpace X]
    {C : SSet.{u}} (K : CompactSubsets X) (W : Set (Set X))
    (F : (nerve (CompactSubsets X)).op ⟶ C) :
    (leftConeOpIso (nerve (CoveredDownCompact K W)).op).inv ≫
        SSet.opFunctor.map (coveredDownLeftCone K W ≫ F) =
      simplicialJoinBifunctor.map
          ((SSet.opFunctorCompOpFunctorIso.app (nerve (CoveredDownCompact K W))).hom ×ₘ
            𝟙 (Δ[0] : SSet.{u})) ≫
        coveredDownRightCocone K W ≫
        (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
        SSet.opFunctor.map F := by
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply nerve_hom_ext_of_thin_apply
  apply sset_hom_ext_simplicialJoin_app
  · rw [← Category.assoc, ← Category.assoc, leftConeOpIso_inv_inl,
      ← CategoryTheory.Functor.map_comp, coveredDownLeftCone_inr,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc]
    dsimp only [Functor.id_obj]
    rw [coveredDownRightCocone_inl]
    apply nerve_hom_ext_of_thin_apply
    intro a
    let w : CoveredDownCompact K W := (SSet.opObjEquiv (SSet.opObjEquiv a)).obj 0
    have ha : SSet.opObjEquiv a = SSet.opObjEquiv.symm (nerveVertex w) := by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact nerveVertex_eq _
    change SSet.opObjEquiv ((nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
      ((nerveMap (coveredDownIncl K W).op).app (op ⦋0⦌)
        ((nerveOpIso (CoveredDownCompact K W)).inv.app (op ⦋0⦌) (SSet.opObjEquiv a)))) =
      (nerveMap (coveredDownIncl K W)).app (op ⦋0⦌) (SSet.opObjEquiv (SSet.opObjEquiv a))
    rw [ha, nerveOpIso_inv_nerveVertex]
    change SSet.opObjEquiv ((nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
      (nerveVertex (op w.1))) = _
    rw [nerveOpIso_hom_nerveVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · rw [← Category.assoc, ← Category.assoc, leftConeOpIso_inv_inr, Category.assoc, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map (simplicialJoinInl _ _)),
      ← CategoryTheory.Functor.map_comp,
      coveredDownLeftCone_inl, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.id_comp]
    dsimp only [Functor.id_obj]
    rw [coveredDownRightCocone_inr]
    apply nerve_hom_ext_of_thin_apply
    intro b
    have hb := stdSimplexZero_eq b
    subst hb
    rfl

/-- `coveredDownLeftCone K W ≫ F` is a limit diagram in `C` iff the dual right cocone
`coveredDownRightCocone K W` mapped into `C.op` is a colimit diagram in `C.op`. -/
private theorem isLimitDiagram_coveredDownLeftCone_iff {X : Type u} [TopologicalSpace X]
    {C : SSet.{u}} [C.Quasicategory] (K : CompactSubsets X) (W : Set (Set X))
    (F : (nerve (CompactSubsets X)).op ⟶ C) :
    IsLimitDiagram (coveredDownLeftCone K W ≫ F) ↔
      IsColimitDiagram (coveredDownRightCocone K W ≫
        (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
        SSet.opFunctor.map F) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_leftConeOpIso, oppositeLimitConeDiagram_coveredDownLeftCone]
  exact (isColimitDiagram_of_iso
    (SSet.opFunctorCompOpFunctorIso.app (nerve (CoveredDownCompact K W))) _).symm

/-! ### Section 4: Binary open cover (`W = {W₁, W₂}`) via diagram decomposition -/

/-- The directed poset `P` of compact pairs `(K₁, K₂)` with `K₁ ⊆ W₁`, `K₂ ⊆ W₂`, `K₁ ∪ K₂ = K`. -/
private abbrev SplitPairs {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) : Type u :=
  { p : CompactSubsets X × CompactSubsets X //
      p.1.1 ⊆ W₁ ∧ p.2.1 ⊆ W₂ ∧ p.1.1 ∪ p.2.1 = K.1 }

private theorem splitPairs_nonempty {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hSub : K.1 ⊆ W₁ ∪ W₂) :
    Nonempty (SplitPairs K W₁ W₂) := by
  obtain ⟨K₁, K₂, h1, h2, hU⟩ := exists_compact_cover_pair K hW₁ hW₂ hSub
  exact ⟨⟨(K₁, K₂), h1, h2, hU⟩⟩

private theorem splitPairs_directed {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) :
    IsDirectedOrder (SplitPairs K W₁ W₂) := by
  refine ⟨fun a b ↦ ?_⟩
  refine ⟨⟨(unionCompact a.1.1 b.1.1, unionCompact a.1.2 b.1.2), ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Set.union_subset a.2.1 b.2.1
  · exact Set.union_subset a.2.2.1 b.2.2.1
  · change (a.1.1.1 ∪ b.1.1.1) ∪ (a.1.2.1 ∪ b.1.2.1) = K.1
    rw [Set.union_union_union_comm, a.2.2.2, b.2.2.2, Set.union_self]
  · exact ⟨Set.subset_union_left, Set.subset_union_left⟩
  · exact ⟨Set.subset_union_right, Set.subset_union_right⟩

/-- For `α = (K₁, K₂) ∈ P`, the subposet `K_α = { K' ∈ K_W(K) : K' ⊆ K₁ ∨ K' ⊆ K₂ }`. -/
private abbrev StagePoset {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂) : Type u :=
  { K' : CoveredDownCompact K ({W₁, W₂} : Set (Set X)) //
      K'.1 ≤ α.1.1 ∨ K'.1 ≤ α.1.2 }

/-- The inclusion functor `StagePoset K W₁ W₂ α ⥤ CoveredDownCompact K {W₁, W₂}`. -/
private def stageIncl {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂) :
    StagePoset K W₁ W₂ α ⥤ CoveredDownCompact K ({W₁, W₂} : Set (Set X)) :=
  Monotone.functor fun _ _ h ↦ h

/-- The subcomplex `N(K_α) ≤ N(K_W(K))` as a monotone map `P →o Subcomplex`. -/
private def stageSubcomplex {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) :
    SplitPairs K W₁ W₂ →o (nerve (CoveredDownCompact K ({W₁, W₂} : Set (Set X)))).Subcomplex where
  toFun α := SSet.Subcomplex.range (nerveMap (stageIncl K W₁ W₂ α))
  monotone' α β hαβ d x hx := by
    rcases hx with ⟨y, rfl⟩
    let j : StagePoset K W₁ W₂ α ⥤ StagePoset K W₁ W₂ β :=
      { obj := fun t ↦ ⟨t.1, t.2.imp (fun h ↦ h.trans hαβ.1) (fun h ↦ h.trans hαβ.2)⟩
        map := fun f ↦ homOfLE (leOfHom f) }
    refine ⟨(nerveMap j).app d y, ?_⟩
    have hComp : nerveMap j ≫ nerveMap (stageIncl K W₁ W₂ β) =
        nerveMap (stageIncl K W₁ W₂ α) := by
      rw [nerveMap_comp']; rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hComp d) y

private theorem stageSubcomplex_iSup_eq_top {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hSub : K.1 ⊆ W₁ ∪ W₂) :
    (⨆ α : SplitPairs K W₁ W₂, stageSubcomplex K W₁ W₂ α) = ⊤ := by
  obtain ⟨⟨⟨L₁, L₂⟩, hL₁, hL₂, hLU⟩⟩ := splitPairs_nonempty K hW₁ hW₂ hSub
  apply le_antisymm le_top
  intro d x _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  let last : CoveredDownCompact K ({W₁, W₂} : Set (Set X)) :=
    x.obj (Fin.last d.unop.len)
  have hLastSub (i : Fin (d.unop.len + 1)) : (x.obj i).1.1 ⊆ last.1.1 :=
    leOfHom (x.map (homOfLE (Fin.le_last i)))
  rcases last.2.2 with ⟨U, hU, hLastU⟩
  rcases hU with hEq | hEq
  · subst U
    let α : SplitPairs K W₁ W₂ :=
      ⟨(unionCompact L₁ last.1, L₂), Set.union_subset hL₁ hLastU, hL₂, by
        change (L₁.1 ∪ last.1.1) ∪ L₂.1 = K.1
        rw [Set.union_right_comm, hLU, Set.union_eq_left.2 last.2.1]⟩
    refine ⟨α, ?_⟩
    let y : ComposableArrows (StagePoset K W₁ W₂ α) d.unop.len :=
      { obj := fun i ↦ ⟨x.obj i, Or.inl ((hLastSub i).trans Set.subset_union_right)⟩
        map := fun f ↦ homOfLE (leOfHom (x.map f)) }
    exact ⟨y, rfl⟩
  · subst U
    let α : SplitPairs K W₁ W₂ :=
      ⟨(L₁, unionCompact L₂ last.1), hL₁, Set.union_subset hL₂ hLastU, by
        change L₁.1 ∪ (L₂.1 ∪ last.1.1) = K.1
        rw [← Set.union_assoc, hLU, Set.union_eq_left.2 last.2.1]⟩
    refine ⟨α, ?_⟩
    let y : ComposableArrows (StagePoset K W₁ W₂ α) d.unop.len :=
      { obj := fun i ↦ ⟨x.obj i, Or.inr ((hLastSub i).trans Set.subset_union_right)⟩
        map := fun f ↦ homOfLE (leOfHom (x.map f)) }
    exact ⟨y, rfl⟩

/-- The nerve of `StagePoset K W₁ W₂ α` is isomorphic to the subcomplex `stageSubcomplex α`. -/
private def stageNerveIso {X : Type u} [TopologicalSpace X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂) :
    nerve (StagePoset K W₁ W₂ α) ≅ (stageSubcomplex K W₁ W₂ α : SSet.{u}) where
  hom := SSet.Subcomplex.toRange (nerveMap (stageIncl K W₁ W₂ α))
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        { obj := fun i ↦ ⟨x.1.obj i, by
            rcases x.2 with ⟨y, hy⟩
            have hObj : (y.obj i).1 = x.1.obj i := congrArg (fun c ↦ c.obj i) hy
            exact hObj ▸ (y.obj i).2⟩
          map := fun f ↦ homOfLE (leOfHom (x.1.map f)) }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        apply CategoryTheory.Functor.ext_of_iso
          (NatIso.ofComponents (fun _ ↦ eqToIso rfl) (fun _ ↦ Subsingleton.elim _ _))
        intro i; rfl }
  hom_inv_id := by
    apply nerve_hom_ext_of_thin_apply
    intro x
    exact ComposableArrows.ext₀ rfl
  inv_hom_id := by
    apply (cancel_mono (stageSubcomplex K W₁ W₂ α).ι).1
    apply nerve_hom_ext_of_thin_apply
    intro x
    exact ComposableArrows.ext₀ rfl

/-- The functor `FaceCospanᵒᵖ ⥤ StagePoset K W₁ W₂ α` sending `one ↦ K₁ ∩ K₂`, `left ↦ K₁`,
`right ↦ K₂`. -/
private def spanToStageObj {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂)
    (w : WalkingCospan) : StagePoset K W₁ W₂ α :=
  match w with
  | some WalkingPair.left =>
    ⟨⟨α.1.1, Set.subset_union_left.trans α.2.2.2.le,
        ⟨W₁, Or.inl rfl, α.2.1⟩⟩, Or.inl le_rfl⟩
  | some WalkingPair.right =>
    ⟨⟨α.1.2, Set.subset_union_right.trans α.2.2.2.le,
        ⟨W₂, Or.inr rfl, α.2.2.1⟩⟩, Or.inr le_rfl⟩
  | none =>
    ⟨⟨interCompact α.1.1 α.1.2,
        Set.inter_subset_left.trans (Set.subset_union_left.trans α.2.2.2.le),
        ⟨W₁, Or.inl rfl, Set.inter_subset_left.trans α.2.1⟩⟩,
      Or.inl Set.inter_subset_left⟩

private theorem spanToStageObj_le {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂)
    {a b : WalkingCospan} (f : a ⟶ b) :
    spanToStageObj K W₁ W₂ α b ≤ spanToStageObj K W₁ W₂ α a := by
  have f' : WidePullbackShape.Hom a b := f
  cases f' with
  | id => exact le_rfl
  | term j =>
    cases j
    · exact Set.inter_subset_left
    · exact Set.inter_subset_right

private def spanToStage {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂) :
    SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ⥤ StagePoset K W₁ W₂ α where
  obj x := spanToStageObj K W₁ W₂ α (AsSmall.down.obj x.unop)
  map f := homOfLE (spanToStageObj_le K W₁ W₂ α f.unop.down)

private theorem isCofinal_spanToStage {X : Type u} [TopologicalSpace X] [T2Space X]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂) :
    IsCofinal (nerveMap (spanToStage K W₁ W₂ α)) := by
  rw [isCofinal_nerveMap_iff]
  intro t
  let cCenter : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ :=
    op (AsSmall.up.obj WalkingCospan.one)
  let cLeft : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ :=
    op (AsSmall.up.obj WalkingCospan.left)
  let cRight : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ :=
    op (AsSmall.up.obj WalkingCospan.right)
  have hThin : Quiver.IsThin SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ := fun a b ↦
    ⟨fun f g ↦ Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim f.unop.down g.unop.down))⟩
  by_cases h1 : t.1.1 ≤ α.1.1
  · by_cases h2 : t.1.1 ≤ α.1.2
    · let init : StructuredArrow t (spanToStage K W₁ W₂ α) :=
        StructuredArrow.mk (Y := cCenter) (homOfLE (show t.1.1.1 ⊆ α.1.1.1 ∩ α.1.2.1 from
          Set.subset_inter h1 h2))
      apply isWeaklyContractible_nerve_of_isInitial (c := init)
      refine IsInitial.ofUniqueHom (fun s ↦ ?_) (fun s m ↦ by
        apply StructuredArrow.hom_ext
        exact (hThin _ _).elim _ _)
      rcases s with ⟨⟨⟨⟩⟩, ⟨⟨w⟩⟩, hom⟩
      cases w with
      | none =>
        exact StructuredArrow.homMk (𝟙 cCenter) (Subsingleton.elim _ _)
      | some j =>
        cases j
        · exact StructuredArrow.homMk (AsSmall.up.map WalkingCospan.Hom.inl).op
            (Subsingleton.elim _ _)
        · exact StructuredArrow.homMk (AsSmall.up.map WalkingCospan.Hom.inr).op
            (Subsingleton.elim _ _)
    · let init : StructuredArrow t (spanToStage K W₁ W₂ α) :=
        StructuredArrow.mk (Y := cLeft) (homOfLE h1)
      apply isWeaklyContractible_nerve_of_isInitial (c := init)
      refine IsInitial.ofUniqueHom (fun s ↦ ?_) (fun s m ↦ by
        apply StructuredArrow.hom_ext
        exact (hThin _ _).elim _ _)
      rcases s with ⟨⟨⟨⟩⟩, ⟨⟨w⟩⟩, hom⟩
      cases w with
      | none =>
        exfalso
        have hle : t.1.1 ≤ interCompact α.1.1 α.1.2 := leOfHom hom
        exact h2 (hle.trans Set.inter_subset_right)
      | some j =>
        cases j
        · exact StructuredArrow.homMk (𝟙 cLeft) (Subsingleton.elim _ _)
        · exfalso
          have hle : t.1.1 ≤ α.1.2 := leOfHom hom
          exact h2 hle
  · have h2 : t.1.1 ≤ α.1.2 := t.2.resolve_left h1
    let init : StructuredArrow t (spanToStage K W₁ W₂ α) :=
      StructuredArrow.mk (Y := cRight) (homOfLE h2)
    apply isWeaklyContractible_nerve_of_isInitial (c := init)
    refine IsInitial.ofUniqueHom (fun s ↦ ?_) (fun s m ↦ by
      apply StructuredArrow.hom_ext
      exact (hThin _ _).elim _ _)
    rcases s with ⟨⟨⟨⟩⟩, ⟨⟨w⟩⟩, hom⟩
    cases w with
    | none =>
      exfalso
      have hle : t.1.1 ≤ interCompact α.1.1 α.1.2 := leOfHom hom
      exact h1 (hle.trans Set.inter_subset_left)
    | some j =>
      cases j
      · exfalso
        have hle : t.1.1 ≤ α.1.1 := leOfHom hom
        exact h1 hle
      · exact StructuredArrow.homMk (𝟙 cRight) (Subsingleton.elim _ _)

/-- Each stage cocone `N(K_α) ⋆ Δ⁰ ⟶ N(K(X)) ⟶ Cᵒᵖ` is a colimit diagram, by cofinality of
`N(FaceCospanᵒᵖ) ⟶ N(K_α)` and the pullback square axiom `(2)` of `IsKSheaf`. -/
private theorem isColimitDiagram_stageCocone {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (K : CompactSubsets X) (W₁ W₂ : Set X) (α : SplitPairs K W₁ W₂)
    (F : (nerve (CompactSubsets X)).op ⟶ C)
    (hPB : IsPullbackSquare (compactSquare α.1.1 α.1.2 ≫ F)) :
    IsColimitDiagram
      (simplicialJoinBifunctor.map ((stageSubcomplex K W₁ W₂ α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coveredDownRightCocone K ({W₁, W₂} : Set (Set X)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
        SSet.opFunctor.map F) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isColimitDiagram_of_iso (stageNerveIso K W₁ W₂ α)]
  rw [isColimitDiagram_restrict_iff (isCofinal_spanToStage K W₁ W₂ α)]
  have hLim : IsLimitDiagram (faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2 ≫ F) :=
    (isLimitDiagram_faceSquareShapeIso_iff _).2 hPB
  have hColim : IsColimitDiagram
      ((leftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
        SSet.opFunctor.map (faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2 ≫ F)) :=
    (isLimitDiagram_iff_leftConeOpIso _).1 hLim
  let eFC : nerve SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ≅
      (nerve SimplicialObjectRestriction.FaceCospan.{u}).op :=
    nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}
  have hColim' : IsColimitDiagram
      (simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (leftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
        SSet.opFunctor.map (faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2 ≫ F)) :=
    (isColimitDiagram_of_iso eFC _).1 hColim
  suffices hEq :
      simplicialJoinBifunctor.map (nerveMap (spanToStage K W₁ W₂ α) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((stageNerveIso K W₁ W₂ α).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((stageSubcomplex K W₁ W₂ α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coveredDownRightCocone K ({W₁, W₂} : Set (Set X)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
          SSet.opFunctor.map F =
        simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (leftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
          SSet.opFunctor.map (faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2 ≫ F) by
    rw [hEq]
    exact hColim'
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hLAssoc :
      simplicialJoinBifunctor.map (nerveMap (spanToStage K W₁ W₂ α) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((stageNerveIso K W₁ W₂ α).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((stageSubcomplex K W₁ W₂ α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coveredDownRightCocone K ({W₁, W₂} : Set (Set X)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
          SSet.opFunctor.map F =
        (simplicialJoinBifunctor.map (nerveMap (spanToStage K W₁ W₂ α) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((stageNerveIso K W₁ W₂ α).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((stageSubcomplex K W₁ W₂ α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coveredDownRightCocone K ({W₁, W₂} : Set (Set X)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv) ≫
          SSet.opFunctor.map F := by
    simp only [Category.assoc]
  have hRAssoc :
      simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (leftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
          SSet.opFunctor.map faceSquareShapeIso.hom ≫
          SSet.opFunctor.map (compactSquare α.1.1 α.1.2) ≫ SSet.opFunctor.map F =
        (simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (leftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
          SSet.opFunctor.map faceSquareShapeIso.hom ≫
          SSet.opFunctor.map (compactSquare α.1.1 α.1.2)) ≫ SSet.opFunctor.map F := by
    simp only [Category.assoc]
  rw [hLAssoc, hRAssoc]
  refine congrArg (· ≫ SSet.opFunctor.map F) ?_
  apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply nerve_hom_ext_of_thin_apply
  apply sset_hom_ext_simplicialJoin_app
  · have hLeft :
        simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (nerveMap (spanToStage K W₁ W₂ α) ×ₘ 𝟙 _) ≫
          simplicialJoinBifunctor.map ((stageNerveIso K W₁ W₂ α).hom ×ₘ 𝟙 _) ≫
          simplicialJoinBifunctor.map ((stageSubcomplex K W₁ W₂ α).ι ×ₘ 𝟙 _) ≫
          coveredDownRightCocone K ({W₁, W₂} : Set (Set X)) =
        nerveMap (spanToStage K W₁ W₂ α ⋙ stageIncl K W₁ W₂ α ⋙
          coveredDownIncl K ({W₁, W₂} : Set (Set X))) := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc]
      have hStage : (stageNerveIso K W₁ W₂ α).hom ≫ (stageSubcomplex K W₁ W₂ α).ι =
          nerveMap (stageIncl K W₁ W₂ α) := by
        dsimp only [stageNerveIso]
        exact SSet.Subcomplex.toRange_ι _
      rw [coveredDownRightCocone_inl, ← Category.assoc (stageNerveIso K W₁ W₂ α).hom, hStage,
        ← Category.assoc, nerveMap_comp', nerveMap_comp']
      rfl
    have hRight :
        simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 _) ≫
          (leftConeOpIso _).inv ≫
          SSet.opFunctor.map faceSquareShapeIso.hom ≫
          SSet.opFunctor.map (compactSquare α.1.1 α.1.2) ≫
          (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).hom =
        eFC.hom ≫
          SSet.opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫
            faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2) ≫
          (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).hom := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, leftConeOpIso_inv_inl,
        Category.assoc, Category.assoc,
        ← Category.assoc (SSet.opFunctor.map faceSquareShapeIso.hom),
        ← CategoryTheory.Functor.map_comp,
        ← Category.assoc (SSet.opFunctor.map (simplicialJoinInr _ _)),
        ← CategoryTheory.Functor.map_comp]
    rw [hLeft, hRight]
    let cospanIncl : CospanPoset.{u} ⥤ SquarePoset.{u} :=
      { obj := fun x ↦ ⟨x.down.1⟩
        map := fun f ↦ ULift.up (PLift.up f.down.down) }
    have hInrFace :
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
            faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
          nerveMap SquareShapeComparison.faceCospanToCospanPoset ≫ nerveMap cospanIncl := by
      dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
        simplicialJoinInr_naturality, Category.assoc, simplicialJoinInr_horn22LeftConeIsoSquare]
      dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
      have hCospan :
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
              joinCospanNerveIsoSquare.hom =
            nerveMap cospanIncl := by
        apply nerve_hom_ext_of_thin_apply
        intro c
        rw [nerveVertex_eq c]
        rfl
      rw [hCospan]
      rfl
    have hCompSq :
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
            faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2 =
          nerveMap (SquareShapeComparison.faceCospanToCospanPoset ⋙
            cospanIncl ⋙ compactSquareFunctor α.1.1 α.1.2) ≫
            (nerveOpIso (CompactSubsets X)).hom := by
      dsimp only [compactSquare]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInr _ _), hInrFace,
        nerveMap_comp', ← Category.assoc, nerveMap_comp']
      rfl
    rw [hCompSq]
    apply nerve_hom_ext_of_thin_apply
    intro a
    obtain ⟨w, rfl⟩ : ∃ w : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ, a = nerveVertex w :=
      ⟨a.obj 0, nerveVertex_eq a⟩
    have heFC : eFC.hom.app (op ⦋0⦌) (nerveVertex w) = SSet.opObjEquiv.symm (nerveVertex w.unop) :=
      nerveOpIso_hom_nerveVertex w.unop
    change nerveVertex ((spanToStage K W₁ W₂ α).obj w).1.1 =
      SSet.opObjEquiv (((nerveMap _ ≫ (nerveOpIso (CompactSubsets X)).hom).app (op ⦋0⦌)
        (SSet.opObjEquiv (eFC.hom.app (op ⦋0⦌) (nerveVertex w)))))
    rw [heFC, Equiv.apply_symm_apply]
    change nerveVertex ((spanToStage K W₁ W₂ α).obj w).1.1 =
      SSet.opObjEquiv ((nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
        (nerveVertex (op (compactSquareObj α.1.1 α.1.2
          (SquareShapeComparison.faceCospanPoint (AsSmall.down.obj w.unop)).down.1))))
    rw [nerveOpIso_hom_nerveVertex, Equiv.apply_symm_apply]
    congr 1
    rcases w with ⟨⟨w⟩⟩
    cases w with
    | none => rfl
    | some j => cases j <;> rfl
  · have hLeft :
        simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (nerveMap (spanToStage K W₁ W₂ α) ×ₘ 𝟙 _) ≫
          simplicialJoinBifunctor.map ((stageNerveIso K W₁ W₂ α).hom ×ₘ 𝟙 _) ≫
          simplicialJoinBifunctor.map ((stageSubcomplex K W₁ W₂ α).ι ×ₘ 𝟙 _) ≫
          coveredDownRightCocone K ({W₁, W₂} : Set (Set X)) =
        SSet.const (nerveVertex K) := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        coveredDownRightCocone_inr]
    have hConePt :
        simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
            faceSquareShapeIso.hom ≫ compactSquare α.1.1 α.1.2 =
          SSet.const (compactVertex K) := by
      have hSqPt :
          simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
              faceSquareShapeIso.hom ≫ squareIsoNerve.hom =
            SSet.const (nerveVertex (⟨(0, 0)⟩ : SquarePoset.{u})) := by
        dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
        rw [Iso.prod_hom, Iso.refl_hom, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
          simplicialJoinInl_naturality, Category.id_comp, simplicialJoinInl_horn22LeftConeIsoSquare]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      dsimp only [compactSquare]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _), hSqPt]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
        (nerveVertex (op (unionCompact α.1.1 α.1.2))) = compactVertex K
      have hUnion : unionCompact α.1.1 α.1.2 = K := Subtype.ext α.2.2.2
      rw [hUnion]
      exact nerveOpIso_hom_nerveVertex K
    have hRight :
        simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫
            simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 _) ≫
            (leftConeOpIso _).inv ≫
            SSet.opFunctor.map faceSquareShapeIso.hom ≫
            SSet.opFunctor.map (compactSquare α.1.1 α.1.2) ≫
            (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).hom =
          (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const (compactVertex K)) ≫
            (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).hom := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        ← Category.assoc, ← Category.assoc, ← Category.assoc, leftConeOpIso_inv_inr,
        Category.assoc, Category.assoc, Category.assoc,
        ← Category.assoc (SSet.opFunctor.map faceSquareShapeIso.hom),
        ← CategoryTheory.Functor.map_comp,
        ← Category.assoc (SSet.opFunctor.map (simplicialJoinInl _ _)),
        ← CategoryTheory.Functor.map_comp, hConePt]
    rw [hLeft, hRight]
    apply nerve_hom_ext_of_thin_apply
    intro b
    have hb := stdSimplexZero_eq b
    subst hb
    rfl

private def stdZeroIsoNervePt : (Δ[0] : SSet.{u}) ≅ nerve Pt.{u} where
  hom := SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u}))
  inv := SSet.stdSimplex.isTerminalObj₀.from (nerve Pt.{u})
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply nerve_hom_ext_of_thin_apply
    intro x
    exact (nerveVertex_eq x).symm

/-- For any poset `Q`, `simplicialJoin (nerve Q) Δ[0]` is isomorphic to the nerve of the thin
category `Join Q Pt`, so maps into it are determined by their action on vertices. -/
private theorem nerveRightCone_hom_ext {Q : Type u} [PartialOrder Q] {S : SSet.{u}}
    {f g : S ⟶ simplicialJoin (nerve Q) (Δ[0] : SSet.{u})}
    (h : ∀ x : S _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  let e : simplicialJoin (nerve Q) (Δ[0] : SSet.{u}) ≅ nerve (Join Q Pt.{u}) :=
    simplicialJoinBifunctor.mapIso ((Iso.refl (nerve Q)).prod stdZeroIsoNervePt) ≪≫
      (nerveJoinIso Q Pt.{u}).symm
  have : Quiver.IsThin (Join Q Pt.{u}) := fun a b ↦ by
    cases a <;> cases b <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance
  apply (cancel_mono e.hom).1
  apply nerve_hom_ext_of_thin_apply
  intro x
  change e.hom.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = e.hom.app (op ⦋0⦌) (g.app (op ⦋0⦌) x)
  rw [h x]

/-- Core binary case of HTT Lemma 7.3.4.8: for compact `K ⊆ W₁ ∪ W₂` (`W₁, W₂` open),
`F` exhibits `F(K)` as a limit of `F | N(K_{{W₁, W₂}}(K))ᵒᵖ`. -/
private theorem isLimitDiagram_binaryCover {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (K : CompactSubsets X) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hSub : K.1 ⊆ W₁ ∪ W₂)
    (F : (nerve (CompactSubsets X)).op ⟶ C)
    (hPB : ∀ K₁ K₂ : CompactSubsets X, IsPullbackSquare (compactSquare K₁ K₂ ≫ F)) :
    IsLimitDiagram (coveredDownLeftCone K ({W₁, W₂} : Set (Set X)) ≫ F) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_coveredDownLeftCone_iff]
  let W : Set (Set X) := {W₁, W₂}
  let Kbase : SSet.{u} := nerve (CoveredDownCompact K W)
  let P := SplitPairs K W₁ W₂
  let : Nonempty P := splitPairs_nonempty K hW₁ hW₂ hSub
  let : IsDirectedOrder P := splitPairs_directed K W₁ W₂
  let hFiltP : CategoryTheory.IsFiltered P :=
    { cocone_objs := fun a b ↦ by
        obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a b
        exact ⟨c, homOfLE hac, homOfLE hbc, trivial⟩
      cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := inferInstance }
  let A : P →o Kbase.Subcomplex := stageSubcomplex K W₁ W₂
  let D := DiagramDecomposition.subcomplexDiagram A
  let c : simplicialJoin Kbase (Δ[0] : SSet.{u}) ⟶ C.op :=
    coveredDownRightCocone K W ≫
      (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
      SSet.opFunctor.map F
  let toPt : DiagramDecomposition.DiagramHom D (DiagramDecomposition.pointDiagram Kbase) :=
    { base := 𝟙 Kbase
      index := Functor.star P
      lift := fun α ↦ (A α).ι
      lift_hom := fun α ↦ by simp [D, DiagramDecomposition.subcomplexDiagram,
        DiagramDecomposition.pointDiagram]
      lift_naturality := fun f ↦ by
        simp [D, DiagramDecomposition.subcomplexDiagram, DiagramDecomposition.pointDiagram] }
  let eCone :
      simplicialJoin Kbase (Δ[0] : SSet.{u}) ≅
        DiagramDecomposition.decompositionSSet (DiagramDecomposition.pointDiagram Kbase) :=
    @asIso _ _ _ _ (DiagramDecomposition.coneComparison Kbase)
      (DiagramDecomposition.isIso_coneComparison Kbase)
  let collapse : DiagramDecomposition.decompositionSSet D ⟶ simplicialJoin Kbase (Δ[0] : SSet.{u}) :=
    toPt.map ≫ eCone.inv
  have hCollapsePrefix :
      DiagramDecomposition.prefixInclusion D ≫ collapse = simplicialJoinInl Kbase Δ[0] := by
    dsimp only [collapse]
    rw [← Category.assoc, toPt.prefixInclusion_comp_map, Category.id_comp, Iso.comp_inv_eq]
    exact (DiagramDecomposition.simplicialJoinInl_coneComparison Kbase).symm
  have hCollapseNerve :
      DiagramDecomposition.nerveInclusion D ≫ collapse =
        SSet.stdSimplex.isTerminalObj₀.from (nerve P) ≫ simplicialJoinInr Kbase Δ[0] := by
    apply nerveRightCone_hom_ext
    intro v
    apply (ConcreteCategory.bijective_of_isIso (eCone.hom.app (op ⦋0⦌))).1
    have h1 :
        DiagramDecomposition.nerveInclusion D ≫ collapse ≫ eCone.hom =
          nerveMap toPt.index ≫ DiagramDecomposition.nerveInclusion _ := by
      dsimp only [collapse]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, toPt.nerveInclusion_comp_map]
    have h2 :
        SSet.stdSimplex.isTerminalObj₀.from (nerve P) ≫
            simplicialJoinInr Kbase Δ[0] ≫ eCone.hom =
          SSet.const (DiagramDecomposition.vertex (DiagramDecomposition.pointDiagram Kbase) ⟨⟨⟩⟩) := by
      rw [show simplicialJoinInr Kbase Δ[0] ≫ eCone.hom = DiagramDecomposition.conePoint Kbase from
        DiagramDecomposition.simplicialJoinInr_coneComparison Kbase]
      exact SSet.comp_const _ _
    change (DiagramDecomposition.nerveInclusion D ≫ collapse ≫ eCone.hom).app (op ⦋0⦌) v =
      (SSet.stdSimplex.isTerminalObj₀.from (nerve P) ≫
        simplicialJoinInr Kbase Δ[0] ≫ eCone.hom).app (op ⦋0⦌) v
    rw [h1, h2]
    have hv : (nerveMap toPt.index).app (op ⦋0⦌) v = nerveVertex (⟨PUnit.unit⟩ : Pt.{u}) :=
      ComposableArrows.ext₀ rfl
    rw [NatTrans.comp_app, types_comp_apply, hv]
    simp only [SSet.const_app,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.Hom.ext_zero_left _ _ rfl,
      op_id, Functor.map_id_apply]
    rfl
  have hCollapseStage (α : P) :
      DiagramDecomposition.coneMap D α ≫ collapse =
        simplicialJoinBifunctor.map ((A α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    apply nerveRightCone_hom_ext
    intro v
    rcases HigherToposTheory.simplicialJoin_vertex_mem_range _ _ v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have h1 :
          simplicialJoinInl (A α : SSet.{u}) Δ[0] ≫ DiagramDecomposition.coneMap D α ≫ collapse =
            (A α).ι ≫ simplicialJoinInl Kbase Δ[0] := by
        have hcone : simplicialJoinInl (A α : SSet.{u}) Δ[0] ≫ DiagramDecomposition.coneMap D α =
            (A α).ι ≫ DiagramDecomposition.prefixInclusion D :=
          DiagramDecomposition.simplicialRightConeDiagram_coneMap D α
        let m : simplicialJoin (A α : SSet.{u}) (Δ[0] : SSet.{u}) ⟶
            DiagramDecomposition.decompositionSSet D := DiagramDecomposition.coneMap D α
        change simplicialJoinInl (A α : SSet.{u}) Δ[0] ≫ m ≫ collapse = _
        rw [← Category.assoc, show simplicialJoinInl _ _ ≫ m =
          (A α).ι ≫ DiagramDecomposition.prefixInclusion D from hcone,
          Category.assoc, hCollapsePrefix]
      have h2 :
          simplicialJoinInl (A α : SSet.{u}) Δ[0] ≫
              simplicialJoinBifunctor.map ((A α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
            (A α).ι ≫ simplicialJoinInl Kbase Δ[0] :=
        simplicialJoinInl_naturality (A α).ι (𝟙 (Δ[0] : SSet.{u}))
      change (simplicialJoinInl (A α : SSet.{u}) Δ[0] ≫
          DiagramDecomposition.coneMap D α ≫ collapse).app (op ⦋0⦌) a =
        (simplicialJoinInl (A α : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map ((A α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌) a
      rw [h1, h2]
    · have hb := stdSimplexZero_eq b
      subst hb
      apply (ConcreteCategory.bijective_of_isIso (eCone.hom.app (op ⦋0⦌))).1
      have hV : (DiagramDecomposition.coneMap D α).app (op ⦋0⦌)
          ((simplicialJoinInr (A α : SSet.{u}) Δ[0]).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm 0)) = DiagramDecomposition.vertex D α := by
        rw [simplicialJoinInr_zero_eq_vertex]
        exact DiagramDecomposition.coneMap_vertex D α
      have hL :
          DiagramDecomposition.coneMap D α ≫ collapse ≫ eCone.hom =
            DiagramDecomposition.coneMap D α ≫ toPt.map := by
        dsimp only [collapse]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hR :
          simplicialJoinInr (A α : SSet.{u}) Δ[0] ≫
              simplicialJoinBifunctor.map ((A α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ eCone.hom =
            DiagramDecomposition.conePoint Kbase := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        exact DiagramDecomposition.simplicialJoinInr_coneComparison Kbase
      let x0 : (simplicialRightCone (D.obj α).left) _⦋0⦌ :=
        (simplicialJoinInr (A α : SSet.{u}) Δ[0]).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
      change (DiagramDecomposition.coneMap D α ≫ collapse ≫ eCone.hom).app (op ⦋0⦌) x0 =
        (simplicialJoinInr _ _ ≫
          simplicialJoinBifunctor.map ((A α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ eCone.hom).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0)
      rw [hL, hR]
      change toPt.map.app (op ⦋0⦌) ((DiagramDecomposition.coneMap D α).app (op ⦋0⦌) x0) =
        (DiagramDecomposition.conePoint Kbase).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
      rw [hV, toPt.map_vertex]
      simp only [DiagramDecomposition.conePoint, SSet.const_app,
        show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.Hom.ext_zero_left _ _ rfl,
        op_id, Functor.map_id_apply]
      rfl
  let p : Kbase ⟶ C.op := simplicialJoinInl Kbase Δ[0] ≫ c
  let q : DiagramDecomposition.decompositionSSet D ⟶ C.op := collapse ≫ c
  have hp : DiagramDecomposition.prefixInclusion D ≫ q = p := by
    dsimp only [q, p]
    rw [← Category.assoc, hCollapsePrefix]
  have hStageColim (α : P) : IsColimitDiagram (DiagramDecomposition.coneMap D α ≫ q) := by
    have hEq :
        (DiagramDecomposition.coneMap D α ≫ q :
            simplicialJoin (A α : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C.op) =
          simplicialJoinBifunctor.map ((A α).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c := by
      let m : simplicialJoin (A α : SSet.{u}) (Δ[0] : SSet.{u}) ⟶
          DiagramDecomposition.decompositionSSet D := DiagramDecomposition.coneMap D α
      change m ≫ collapse ≫ c = _
      rw [← Category.assoc]
      exact congrArg (· ≫ c) (hCollapseStage α)
    exact Eq.mpr (congrArg IsColimitDiagram hEq)
      (isColimitDiagram_stageCocone K W₁ W₂ α F (hPB α.1.1 α.1.2))
  have hRightAnodyne : IsRightAnodyne (DiagramDecomposition.nerveInclusion D) := by
    have hAll : ∀ (n : ℕ) (σ : Kbase _⦋n⦌),
        IsWeaklyContractible (nerve (DiagramDecomposition.SimplexLiftCategory D σ)) :=
      fun _ σ ↦ DiagramDecomposition.isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram
        A (stageSubcomplex_iSup_eq_top K hW₁ hW₂ hSub) σ
    obtain ⟨hnd, hdeg⟩ :=
      (DiagramDecomposition.simplexLiftConditions_subcomplexDiagram_iff A).2 hAll
    exact DiagramDecomposition.isRightAnodyne_nerveInclusion D hnd hdeg
  let t : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let idT : simplicialJoin Kbase (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ⟶
      simplicialJoin Kbase (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.map (𝟙 Kbase ×ₘ t)
  let assocK :
      simplicialJoin (simplicialJoin Kbase (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
        simplicialJoin Kbase (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    simplicialJoinAssociator Kbase (Δ[0] : SSet.{u}) Δ[0]
  have a₁ : simplicialJoinInl (simplicialJoin Kbase (Δ[0] : SSet.{u})) Δ[0] ≫ assocK.hom =
      simplicialJoinBifunctor.map (𝟙 Kbase ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
    simplicialJoinInl_comp_associator Kbase (Δ[0] : SSet.{u}) Δ[0]
  have a₂ :
      simplicialJoinBifunctor.map (simplicialJoinInl Kbase (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          assocK.hom =
        simplicialJoinBifunctor.map (𝟙 Kbase ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    simplicialJoinMapInl_comp_associator Kbase (Δ[0] : SSet.{u}) Δ[0]
  have a₃ :
      simplicialJoinBifunctor.map (simplicialJoinInr Kbase (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          assocK.hom =
        simplicialJoinInr Kbase (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    simplicialJoinMapInr_comp_associator Kbase (Δ[0] : SSet.{u}) Δ[0]
  let vCone : (simplicialJoin Kbase (Δ[0] : SSet.{u})) _⦋0⦌ := simplicialRightConeVertex Kbase
  let collapseCone :
      simplicialJoin (DiagramDecomposition.decompositionSSet D) (Δ[0] : SSet.{u}) ⟶
        simplicialJoin Kbase (Δ[0] : SSet.{u}) :=
    simplicialJoinBifunctor.map (collapse ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ assocK.hom ≫ idT
  have hConeBase :
      simplicialJoinInl (DiagramDecomposition.decompositionSSet D) Δ[0] ≫ collapseCone =
        collapse := by
    have hInner :
        simplicialJoinInl (simplicialJoin Kbase (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
            assocK.hom ≫ idT =
          𝟙 (simplicialJoin Kbase (Δ[0] : SSet.{u})) := by
      rw [← Category.assoc, a₁]
      dsimp only [idT]
      rw [← Functor.map_comp, prod_comp, Category.id_comp,
        show simplicialJoinInl Δ[0] Δ[0] ≫ t = 𝟙 Δ[0] from
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (Kbase, (Δ[0] : SSet.{u}))
    dsimp only [collapseCone]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hInner, Category.comp_id]
  have hConePrefix :
      simplicialJoinBifunctor.map (DiagramDecomposition.prefixInclusion D ×ₘ 𝟙 Δ[0]) ≫
          collapseCone =
        𝟙 (simplicialJoin Kbase (Δ[0] : SSet.{u})) := by
    have hInner :
        simplicialJoinBifunctor.map (simplicialJoinInl Kbase (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            assocK.hom ≫ idT =
          𝟙 (simplicialJoin Kbase (Δ[0] : SSet.{u})) := by
      rw [← Category.assoc, a₂]
      dsimp only [idT]
      rw [← Functor.map_comp, prod_comp, Category.id_comp,
        show simplicialJoinInr Δ[0] Δ[0] ≫ t = 𝟙 Δ[0] from
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (Kbase, (Δ[0] : SSet.{u}))
    dsimp only [collapseCone]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, hCollapsePrefix, Category.comp_id]
    exact hInner
  have hConeNerve :
      simplicialJoinBifunctor.map (DiagramDecomposition.nerveInclusion D ×ₘ 𝟙 Δ[0]) ≫
          collapseCone =
        SSet.const vCone := by
    dsimp only [collapseCone]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, hCollapseNerve, Category.comp_id]
    have hSplit :
        simplicialJoinBifunctor.map
            ((SSet.stdSimplex.isTerminalObj₀.from (nerve P) ≫
              simplicialJoinInr Kbase Δ[0]) ×ₘ 𝟙 Δ[0]) =
          simplicialJoinBifunctor.map
              (SSet.stdSimplex.isTerminalObj₀.from (nerve P) ×ₘ 𝟙 Δ[0]) ≫
            simplicialJoinBifunctor.map (simplicialJoinInr Kbase Δ[0] ×ₘ 𝟙 Δ[0]) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp]
    have hInner :
        simplicialJoinBifunctor.map (simplicialJoinInr Kbase (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            assocK.hom ≫ idT =
          t ≫ simplicialJoinInr Kbase Δ[0] := by
      rw [← Category.assoc, a₃]
      exact simplicialJoinInr_naturality (𝟙 Kbase) t
    rw [hSplit, Category.assoc, hInner, ← Category.assoc]
    have hTerm :
        simplicialJoinBifunctor.map
            (SSet.stdSimplex.isTerminalObj₀.from (nerve P) ×ₘ 𝟙 Δ[0]) ≫ t =
          SSet.stdSimplex.isTerminalObj₀.from (simplicialJoin (nerve P) Δ[0]) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm]
    have hInrConst : simplicialJoinInr Kbase (Δ[0] : SSet.{u}) = SSet.const vCone := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    rw [hInrConst, SSet.comp_const]
  let qCone : simplicialJoin (DiagramDecomposition.decompositionSSet D) (Δ[0] : SSet.{u}) ⟶ C.op :=
    collapseCone ≫ c
  have hqConeBase : simplicialJoinInl _ Δ[0] ≫ qCone = q := by
    dsimp only [qCone, q]
    rw [← Category.assoc, hConeBase]
  let cVert : (simplicialUndercategory q) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv q).symm ⟨qCone, hqConeBase⟩
  have hComp := DiagramDecomposition.isHInitial_colimitComparison_iff D p q hp hStageColim
    hRightAnodyne cVert
  have hPrefixVert :
      (DiagramDecomposition.prefixUndercategoryRestriction D p q hp).app (op ⦋0⦌) cVert =
        (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩ := by
    apply (simplicialUndercategoryVertexEquiv p).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have hY : SSet.yonedaEquiv.symm
          ((DiagramDecomposition.prefixUndercategoryRestriction D p q hp).app (op ⦋0⦌) cVert) =
        SSet.yonedaEquiv.symm cVert ≫
          DiagramDecomposition.prefixUndercategoryRestriction D p q hp := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hY, DiagramDecomposition.prefixUndercategoryRestriction,
      simplicialUndercategoryHomEquiv_change, Category.comp_id]
    dsimp only [cVert]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
    dsimp only [qCone]
    rw [← Category.assoc, hConePrefix, Category.id_comp]
  have hNerveBase :
      simplicialJoinInl (nerve P) (Δ[0] : SSet.{u}) ≫
          SSet.const (c.app (op ⦋0⦌) vCone) =
        DiagramDecomposition.nerveInclusion D ≫ q := by
    rw [SSet.comp_const, ← hqConeBase, ← Category.assoc]
    have hNat := (simplicialJoinInl_naturality (DiagramDecomposition.nerveInclusion D)
      (𝟙 (Δ[0] : SSet.{u}))).symm
    rw [hNat, Category.assoc]
    dsimp only [qCone]
    rw [← Category.assoc (simplicialJoinBifunctor.map (DiagramDecomposition.nerveInclusion D ×ₘ 𝟙 Δ[0])),
      hConeNerve, SSet.const_comp, SSet.comp_const]
  have hNerveVert :
      (DiagramDecomposition.nerveUndercategoryRestriction D q).app (op ⦋0⦌) cVert =
        (simplicialUndercategoryVertexEquiv (DiagramDecomposition.nerveInclusion D ≫ q)).symm
          ⟨SSet.const (c.app (op ⦋0⦌) vCone), hNerveBase⟩ := by
    apply (simplicialUndercategoryVertexEquiv (DiagramDecomposition.nerveInclusion D ≫ q)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have hY : SSet.yonedaEquiv.symm
          ((DiagramDecomposition.nerveUndercategoryRestriction D q).app (op ⦋0⦌) cVert) =
        SSet.yonedaEquiv.symm cVert ≫
          DiagramDecomposition.nerveUndercategoryRestriction D q := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hY, DiagramDecomposition.nerveUndercategoryRestriction,
      simplicialUndercategoryHomEquiv_change, Category.comp_id]
    dsimp only [cVert]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
    dsimp only [qCone]
    rw [← Category.assoc (simplicialJoinBifunctor.map (DiagramDecomposition.nerveInclusion D ×ₘ 𝟙 Δ[0])),
      hConeNerve, SSet.const_comp]
  have hNerveColim :
      SimplicialMap.IsHInitial
        ((DiagramDecomposition.nerveUndercategoryRestriction D q).app (op ⦋0⦌) cVert) := by
    rw [hNerveVert]
    apply (isInfinityColimit_iff_isHInitial _ _).1
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact isColimitDiagram_const_of_isWeaklyContractible
      (@isWeaklyContractible_nerve_of_isFiltered P _ hFiltP) _
  have hPrefixColim :
      SimplicialMap.IsHInitial
        ((DiagramDecomposition.prefixUndercategoryRestriction D p q hp).app (op ⦋0⦌) cVert) :=
    hComp.1.1 (hComp.2.2 hNerveColim)
  rw [hPrefixVert] at hPrefixColim
  have hInf := (isInfinityColimit_iff_isHInitial p _).2 hPrefixColim
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply] at hInf
  exact hInf

/-! ### Section 5: General poset comma identification, finite-cover induction, and HTT Lemma 7.3.4.8 -/

/-- For a poset `Q` and a predicate `p : Q → Prop`, the object property on `N(Q)ᵒᵖ` selecting `p`. -/
private def posetOpProperty {Q : Type u} [PartialOrder Q] (p : Q → Prop) :
    ObjectProperty (nerve Q).op.HomotopyCategory :=
  fun v ↦ p ((SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv v)).obj 0)

private theorem posetOpProperty_of_mem_fullSubcategory {Q : Type u} [PartialOrder Q]
    (p : Q → Prop) {d : SimplexCategoryᵒᵖ}
    (y : (fullSubcategory (nerve Q).op (posetOpProperty p)).obj d)
    (i : Fin (d.unop.len + 1)) :
    p (((nerveOpIso Q).inv.app d y.1).obj i).unop := by
  let c : ComposableArrows Qᵒᵖ d.unop.len := (nerveOpIso Q).inv.app d y.1
  have hyEq : (nerveOpIso Q).hom.app d c = y.1 := Iso.inv_hom_id_app_apply (nerveOpIso Q) d y.1
  have hNat := ConcreteCategory.congr_hom
    ((nerveOpIso Q).hom.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) c
  have hMapC : (nerve Qᵒᵖ).map (SimplexCategory.const ⦋0⦌ d.unop i).op c =
      nerveVertex (c.obj i) := ComposableArrows.ext₀ rfl
  let vi : (nerve Q).op _⦋0⦌ := (nerve Q).op.map (SimplexCategory.const ⦋0⦌ d.unop i).op y.1
  have hvi : vi = SSet.opObjEquiv.symm (nerveVertex (c.obj i).unop) := by
    change (nerve Q).op.map _ y.1 = _
    rw [← hyEq]
    have h1 : (nerve Q).op.map (SimplexCategory.const ⦋0⦌ d.unop i).op
        ((nerveOpIso Q).hom.app d c) =
        (nerveOpIso Q).hom.app (op ⦋0⦌)
          ((nerve Qᵒᵖ).map (SimplexCategory.const ⦋0⦌ d.unop i).op c) := hNat.symm
    rw [h1, hMapC]
    exact nerveOpIso_hom_nerveVertex (c.obj i).unop
  have hP : posetOpProperty p (SSet.HomotopyCategory.mk vi) :=
    y.2 (SimplexCategory.const ⦋0⦌ d.unop i)
  change p ((SSet.opObjEquiv vi).obj 0) at hP
  rw [hvi, Equiv.apply_symm_apply] at hP
  exact hP

private def subtypeIncl {Q : Type u} [PartialOrder Q] (p : Q → Prop) : { q : Q // p q } ⥤ Q where
  obj x := x.1
  map f := homOfLE (leOfHom f)

private def fullSubcategoryPosetOpInv {Q : Type u} [PartialOrder Q] (p : Q → Prop) :
    (fullSubcategory (nerve Q).op (posetOpProperty p) : SSet.{u}) ⟶ nerve { q : Q // p q }ᵒᵖ where
  app d := TypeCat.ofHom fun y ↦
    { obj := fun i ↦ op ⟨(((nerveOpIso Q).inv.app d y.1).obj i).unop,
        posetOpProperty_of_mem_fullSubcategory p y i⟩
      map := fun {i j} g ↦ (homOfLE (leOfHom (((nerveOpIso Q).inv.app d y.1).map g).unop)).op }
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro y
    have hObj (i : Fin (n.unop.len + 1)) :
        (op ⟨((((nerveOpIso Q).inv.app n ((nerve Q).op.map f y.1)).obj i)).unop,
          posetOpProperty_of_mem_fullSubcategory p
            (⟨(nerve Q).op.map f y.1, (fullSubcategory _ _).map f y.2⟩) i⟩ :
            { q : Q // p q }ᵒᵖ) =
        op ⟨((((nerveOpIso Q).inv.app m y.1).obj (f.unop.toOrderHom i))).unop,
          posetOpProperty_of_mem_fullSubcategory p y (f.unop.toOrderHom i)⟩ := by
      have hNat := ConcreteCategory.congr_hom ((nerveOpIso Q).inv.naturality f) y.1
      apply Opposite.unop_injective
      apply Subtype.ext
      exact congrArg (fun c : ComposableArrows Qᵒᵖ n.unop.len ↦ (c.obj i).unop) hNat
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) (fun _ ↦ Subsingleton.elim _ _)) hObj

/-- The full subcategory of `N(Q)ᵒᵖ` on `posetOpProperty p` is isomorphic to `N({q // p q}ᵒᵖ)`. -/
private def fullSubcategoryPosetOpIso {Q : Type u} [PartialOrder Q] (p : Q → Prop) :
    nerve { q : Q // p q }ᵒᵖ ≅
      (fullSubcategory (nerve Q).op (posetOpProperty p) : SSet.{u}) where
  hom := SSet.Subcomplex.lift
    (nerveMap (subtypeIncl p).op ≫ (nerveOpIso Q).hom)
    (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      obtain ⟨w, rfl⟩ : ∃ w : { q : Q // p q }ᵒᵖ, v = nerveVertex w :=
        ⟨v.obj 0, nerveVertex_eq v⟩
      change p ((SSet.opObjEquiv ((nerveOpIso Q).hom.app (op ⦋0⦌)
        (nerveVertex (op w.unop.1)))).obj 0)
      rw [nerveOpIso_hom_nerveVertex, Equiv.apply_symm_apply]
      exact w.unop.2)
  inv := fullSubcategoryPosetOpInv p
  hom_inv_id := by
    apply nerve_hom_ext_of_thin_apply
    intro x
    obtain ⟨w, rfl⟩ : ∃ w : { q : Q // p q }ᵒᵖ, x = nerveVertex w := ⟨x.obj 0, nerveVertex_eq x⟩
    apply ComposableArrows.ext₀
    apply Opposite.unop_injective
    apply Subtype.ext
    change (((nerveOpIso Q).inv.app (op ⦋0⦌)
      ((nerveOpIso Q).hom.app (op ⦋0⦌) (nerveVertex (op w.unop.1)))).obj 0).unop = w.unop.1
    rw [Iso.hom_inv_id_app_apply]
    rfl
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory (nerve Q).op (posetOpProperty p)).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.id_comp]
    apply nerveOp_hom_ext_of_thin
    intro y
    have h0 :
        (nerveMap (subtypeIncl p).op).app (op ⦋0⦌)
            ((fullSubcategoryPosetOpInv p).app (op ⦋0⦌) y) =
          (nerveOpIso Q).inv.app (op ⦋0⦌) y.1 :=
      ComposableArrows.ext₀ rfl
    change (nerveOpIso Q).hom.app (op ⦋0⦌)
      ((nerveMap (subtypeIncl p).op).app (op ⦋0⦌)
        ((fullSubcategoryPosetOpInv p).app (op ⦋0⦌) y)) = y.1
    rw [h0, Iso.inv_hom_id_app_apply]

private theorem fullSubcategoryPosetOpIso_hom_ι {Q : Type u} [PartialOrder Q] (p : Q → Prop) :
    (fullSubcategoryPosetOpIso p).hom ≫
        (fullSubcategory (nerve Q).op (posetOpProperty p)).ι =
      nerveMap (subtypeIncl p).op ≫ (nerveOpIso Q).hom := by
  dsimp only [fullSubcategoryPosetOpIso]
  exact SSet.Subcomplex.lift_ι _ _

private def rightCommaToStructuredArrow {Q : Type u} [PartialOrder Q] (p : Q → Prop) (q₀ : Q) :
    { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ ⥤ StructuredArrow (op q₀) (subtypeIncl p).op where
  obj t := StructuredArrow.mk (Y := op (⟨t.unop.1, t.unop.2.2⟩ : { q : Q // p q }))
    (show op q₀ ⟶ (subtypeIncl p).op.obj (op ⟨t.unop.1, t.unop.2.2⟩) from (homOfLE t.unop.2.1).op)
  map f := StructuredArrow.homMk (homOfLE (leOfHom f.unop)).op (Subsingleton.elim _ _)

/-- For any poset `Q`, predicate `p : Q → Prop`, and `q₀ : Q`, the outgoing comma object
`rightCommaLink (posetOpProperty p) (opObjEquiv.symm (nerveVertex q₀))` is isomorphic to
`N({ q : Q // q ≤ q₀ ∧ p q })ᵒᵖ`. -/
private def rightCommaLinkPosetOpIso {Q : Type u} [PartialOrder Q] (p : Q → Prop) (q₀ : Q) :
    (nerve { q : Q // q ≤ q₀ ∧ p q }).op ≅
      PointwiseKanExtension.rightCommaLink (posetOpProperty p)
        (SSet.opObjEquiv.symm (nerveVertex q₀)) := by
  let incl : { q : Q // p q } ⥤ Q := subtypeIncl p
  let x : (nerve Q).op _⦋0⦌ := SSet.opObjEquiv.symm (nerveVertex q₀)
  let Fcat := rightCommaToStructuredArrow p q₀
  let Gcat : StructuredArrow (op q₀) incl.op ⥤ { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ :=
    { obj := fun s ↦ op ⟨s.right.unop.1, leOfHom s.hom.unop, s.right.unop.2⟩
      map := fun f ↦ (homOfLE (leOfHom f.right.unop)).op }
  have : Quiver.IsThin (StructuredArrow (op q₀) incl.op) := fun _ _ ↦
    ⟨fun f g ↦ by apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _⟩
  let eCat : nerve { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ ≅ nerve (StructuredArrow (op q₀) incl.op) :=
    { hom := nerveMap Fcat
      inv := nerveMap Gcat
      hom_inv_id := by
        apply nerve_hom_ext_of_thin_apply
        intro v
        exact ComposableArrows.ext₀ rfl
      inv_hom_id := by
        apply nerve_hom_ext_of_thin_apply
        intro v
        apply ComposableArrows.ext₀
        change Fcat.obj (Gcat.obj (v.obj 0)) = v.obj 0
        rcases v.obj 0 with ⟨⟨⟨⟩⟩, right, hom⟩
        exact congrArg (StructuredArrow.mk (Y := right)) (Subsingleton.elim _ _) }
  have hxEq : SSet.const (nerveVertex (op q₀)) ≫ (nerveOpIso Q).hom = SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const]
    exact nerveOpIso_hom_nerveVertex q₀
  let underIso :
      simplicialUndercategory (SSet.const (nerveVertex (op q₀)) : Δ[0] ⟶ nerve Qᵒᵖ) ≅
        simplicialUndercategory (SSet.yonedaEquiv.symm x) :=
    underIsoOfIso (nerveOpIso Q) hxEq
  let pbIso :
      pullback (nerveMap incl.op)
          (simplicialUndercategoryProjection (SSet.const (nerveVertex (op q₀)) : Δ[0] ⟶ nerve Qᵒᵖ)) ≅
        PointwiseKanExtension.rightCommaLink (posetOpProperty p) x :=
    pullbackSymmetry _ _ ≪≫
      pullbackIsoOfIsos underIso (fullSubcategoryPosetOpIso p) (nerveOpIso Q)
        (by dsimp only [underIso, underIsoOfIso]; rw [simplicialUndercategoryChange_projection])
        (fullSubcategoryPosetOpIso_hom_ι p)
  exact (nerveOpIso _).symm ≪≫ eCat ≪≫
    HigherToposTheory.nerveStructuredArrowIso incl.op (op q₀) ≪≫ pbIso

/-- The canonical left cone `Δ⁰ ⋆ N({ q : Q // q ≤ q₀ ∧ p q })ᵒᵖ ⟶ N(Q)ᵒᵖ` with cone point `q₀`. -/
private def posetDownLeftCone {Q : Type u} [PartialOrder Q] (p : Q → Prop) (q₀ : Q) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }).op ⟶ (nerve Q).op :=
  simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ (nerveOpIso _).inv) ≫
    (nerveJoinIso Pt.{u} { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ).inv ≫
    nerveMap (Join.mkFunctor ((Functor.const _).obj (op q₀))
      (subtypeIncl (fun q : Q ↦ q ≤ q₀ ∧ p q)).op
      { app := fun s ↦ (homOfLE s.2.unop.2.1).op
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }) ≫
    (nerveOpIso Q).hom

private theorem posetDownLeftCone_inl {Q : Type u} [PartialOrder Q] (p : Q → Prop) (q₀ : Q) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }).op ≫
        posetDownLeftCone p q₀ =
      SSet.const (SSet.opObjEquiv.symm (nerveVertex q₀)) := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }).op ⟶
      simplicialJoin (nerve Pt.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ) :=
    simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ (nerveOpIso _).inv)
  change simplicialJoinInl _ _ ≫ f ≫
      (nerveJoinIso Pt.{u} { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ).inv ≫
      nerveMap _ ≫ (nerveOpIso Q).hom = _
  rw [← Category.assoc,
    show simplicialJoinInl _ _ ≫ f =
      SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ≫
        simplicialJoinInl (nerve Pt.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ) from
      simplicialJoinInl_naturality _ _,
    Category.assoc, nerveJoinIso_inl'_assoc, nerveMap_comp'_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact nerveOpIso_hom_nerveVertex q₀

private theorem posetDownLeftCone_inr {Q : Type u} [PartialOrder Q] (p : Q → Prop) (q₀ : Q) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }).op ≫
        posetDownLeftCone p q₀ =
      (nerveOpIso { q : Q // q ≤ q₀ ∧ p q }).inv ≫
        nerveMap (subtypeIncl (fun q : Q ↦ q ≤ q₀ ∧ p q)).op ≫ (nerveOpIso Q).hom := by
  let f : simplicialJoin (Δ[0] : SSet.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }).op ⟶
      simplicialJoin (nerve Pt.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ) :=
    simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Pt.{u})) ×ₘ (nerveOpIso _).inv)
  change simplicialJoinInr _ _ ≫ f ≫
      (nerveJoinIso Pt.{u} { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ).inv ≫
      nerveMap _ ≫ (nerveOpIso Q).hom = _
  rw [← Category.assoc,
    show simplicialJoinInr _ _ ≫ f =
      (nerveOpIso { q : Q // q ≤ q₀ ∧ p q }).inv ≫
        simplicialJoinInr (nerve Pt.{u}) (nerve { q : Q // q ≤ q₀ ∧ p q }ᵒᵖ) from
      simplicialJoinInr_naturality _ _,
    Category.assoc, nerveJoinIso_inr'_assoc, nerveMap_comp'_assoc]
  rfl

/-- Under `rightCommaLinkPosetOpIso`, `inducedRightCommaCone` is literally `posetDownLeftCone ≫ G`. -/
private theorem isLimitDiagram_inducedRightCommaCone_poset_iff
    {Q : Type u} [PartialOrder Q] {C : SSet.{u}} [C.Quasicategory]
    (p : Q → Prop) (q₀ : Q) (G : (nerve Q).op ⟶ C) :
    IsLimitDiagram
        (PointwiseKanExtension.inducedRightCommaCone (posetOpProperty p) G
          (SSet.opObjEquiv.symm (nerveVertex q₀))) ↔
      IsLimitDiagram (posetDownLeftCone p q₀ ≫ G) := by
  let e := rightCommaLinkPosetOpIso p q₀
  rw [isLimitDiagram_of_iso e]
  suffices hEq :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫
          PointwiseKanExtension.coLinkEvaluation
            (fullSubcategory (nerve Q).op (posetOpProperty p)).ι
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm (nerveVertex q₀))) =
        posetDownLeftCone p q₀ by
    dsimp only [PointwiseKanExtension.inducedRightCommaCone]
    rw [← Category.assoc, hEq]
  apply nerveOp_hom_ext_of_thin
  apply sset_hom_ext_simplicialJoin_app
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      PointwiseKanExtension.coLinkEvaluation_inl, posetDownLeftCone_inl]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      PointwiseKanExtension.coLinkEvaluation_inr, posetDownLeftCone_inr]
    dsimp only [e, rightCommaLinkPosetOpIso, Iso.trans_hom, Iso.symm_hom,
      PointwiseKanExtension.coLinkProjection, pullbackIsoOfIsos]
    simp only [Category.assoc, pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    rw [fullSubcategoryPosetOpIso_hom_ι,
      ← Category.assoc (HigherToposTheory.nerveStructuredArrowIso _ _).hom]
    have hFst :
        (HigherToposTheory.nerveStructuredArrowIso (subtypeIncl p).op (op q₀)).hom ≫
            pullback.fst _ _ =
          nerveMap (StructuredArrow.proj _ _) :=
      HigherToposTheory.nerveStructuredArrowToPullback_fst _ _
    rw [hFst, ← Category.assoc (nerveMap (rightCommaToStructuredArrow p q₀)), nerveMap_comp',
      ← Category.assoc (nerveMap _), nerveMap_comp']
    rfl

/-- For `K₀ ∈ K(X)`, `K ≤ K₀`, and `W`, `posetDownLeftCone` on `DownCompact K₀` agrees with
`coveredDownLeftCone K.1 W` up to canonical isomorphism of the indexing poset. -/
private theorem isLimitDiagram_posetDown_downCompact_iff {X : Type u} [TopologicalSpace X]
    {C : SSet.{u}} [C.Quasicategory] (K₀ : CompactSubsets X) (W : Set (Set X))
    (F : (nerve (CompactSubsets X)).op ⟶ C) (K : DownCompact K₀) :
    IsLimitDiagram
        (PointwiseKanExtension.inducedRightCommaCone
          (posetOpProperty (fun t : DownCompact K₀ ↦ ∃ U ∈ W, t.1.1 ⊆ U))
          (SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) ≫ F)
          (SSet.opObjEquiv.symm (nerveVertex K))) ↔
      IsLimitDiagram (coveredDownLeftCone K.1 W ≫ F) := by
  rw [isLimitDiagram_inducedRightCommaCone_poset_iff]
  let ordIso :
      { t : DownCompact K₀ // t ≤ K ∧ ∃ U ∈ W, t.1.1 ⊆ U } ≃o CoveredDownCompact K.1 W :=
    { toFun := fun t ↦ ⟨t.1.1, t.2.1, t.2.2⟩
      invFun := fun t ↦ ⟨⟨t.1, t.2.1.trans K.2⟩, t.2.1, t.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e : (nerve { t : DownCompact K₀ // t ≤ K ∧ ∃ U ∈ W, t.1.1 ⊆ U }).op ≅
      (nerve (CoveredDownCompact K.1 W)).op :=
    SSet.opFunctor.mapIso (nerveOrderIso ordIso)
  rw [isLimitDiagram_of_iso e (coveredDownLeftCone K.1 W ≫ F)]
  suffices hEq :
      posetDownLeftCone (fun t : DownCompact K₀ ↦ ∃ U ∈ W, t.1.1 ⊆ U) K ≫
          SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫
          coveredDownLeftCone K.1 W by
    rw [← Category.assoc, hEq, Category.assoc]
  apply nerveOp_hom_ext_of_thin
  apply sset_hom_ext_simplicialJoin_app
  · rw [← Category.assoc, posetDownLeftCone_inl, SSet.const_comp,
      ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      coveredDownLeftCone_inl]
    rfl
  · rw [← Category.assoc, posetDownLeftCone_inr, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
      coveredDownLeftCone_inr]
    apply nerveOp_hom_ext_of_thin
    intro b
    obtain ⟨u, rfl⟩ := SSet.opObjEquiv.symm.surjective b
    obtain ⟨w, rfl⟩ : ∃ w : { t : DownCompact K₀ // t ≤ K ∧ ∃ U ∈ W, t.1.1 ⊆ U },
        u = nerveVertex w := ⟨u.obj 0, nerveVertex_eq u⟩
    change (SSet.opFunctor.map (nerveMap (downCompactIncl K₀))).app (op ⦋0⦌)
      ((nerveOpIso (DownCompact K₀)).hom.app (op ⦋0⦌)
        ((nerveMap _).app (op ⦋0⦌) ((nerveOpIso _).inv.app (op ⦋0⦌)
          (SSet.opObjEquiv.symm (nerveVertex w))))) =
      (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
        ((nerveMap (coveredDownIncl K.1 W).op).app (op ⦋0⦌)
          ((nerveOpIso (CoveredDownCompact K.1 W)).inv.app (op ⦋0⦌)
            (SSet.opObjEquiv.symm (nerveVertex (ordIso w)))))
    rw [nerveOpIso_inv_nerveVertex, nerveOpIso_inv_nerveVertex]
    change (SSet.opFunctor.map (nerveMap (downCompactIncl K₀))).app (op ⦋0⦌)
      ((nerveOpIso (DownCompact K₀)).hom.app (op ⦋0⦌) (nerveVertex (op w.1))) =
      (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌) (nerveVertex (op w.1.1))
    rw [nerveOpIso_hom_nerveVertex, nerveOpIso_hom_nerveVertex]
    rfl

/-- `IsGoodOn F K₀ W` means that for every compact `K ⊆ K₀`, `F` exhibits `F(K)` as a limit of
`F | N(K_W(K))ᵒᵖ`. -/
private def IsGoodOn {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    (F : (nerve (CompactSubsets X)).op ⟶ C) (K₀ : CompactSubsets X) (W : Set (Set X)) : Prop :=
  ∀ K : CompactSubsets X, K ≤ K₀ → IsLimitDiagram (coveredDownLeftCone K W ≫ F)

/-- `IsGoodOn F K₀ W` is equivalent to `IsPointwiseRightKan` on `N(DownCompact K₀)ᵒᵖ`. -/
private theorem isGoodOn_iff_isPointwiseRightKan {X : Type u} [TopologicalSpace X]
    {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve (CompactSubsets X)).op ⟶ C) (K₀ : CompactSubsets X) (W : Set (Set X)) :
    IsGoodOn F K₀ W ↔
      IsPointwiseRightKan
        (posetOpProperty (fun t : DownCompact K₀ ↦ ∃ U ∈ W, t.1.1 ⊆ U))
        (SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) ≫ F) := by
  constructor
  · intro h x
    obtain ⟨u, rfl⟩ := SSet.opObjEquiv.symm.surjective x
    obtain ⟨K, rfl⟩ : ∃ K : DownCompact K₀, u = nerveVertex K := ⟨u.obj 0, nerveVertex_eq u⟩
    exact (isLimitDiagram_posetDown_downCompact_iff K₀ W F K).2 (h K.1 K.2)
  · intro h K hK
    exact (isLimitDiagram_posetDown_downCompact_iff K₀ W F ⟨K, hK⟩).1
      (h (SSet.opObjEquiv.symm (nerveVertex ⟨K, hK⟩)))

/-- If `K` is already covered by a single member of `W`, then `coveredDownLeftCone K W ≫ F` is
automatically a limit diagram (included vertex of a right Kan extension). -/
private theorem isLimitDiagram_coveredDownLeftCone_of_covered {X : Type u} [TopologicalSpace X]
    {C : SSet.{u}} [C.Quasicategory]
    (K : CompactSubsets X) (W : Set (Set X)) (hCov : ∃ U ∈ W, K.1 ⊆ U)
    (F : (nerve (CompactSubsets X)).op ⟶ C) :
    IsLimitDiagram (coveredDownLeftCone K W ≫ F) := by
  let K₀ := K
  let K' : DownCompact K₀ := ⟨K, le_rfl⟩
  rw [← isLimitDiagram_posetDown_downCompact_iff K₀ W F K']
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  let : (nerve (DownCompact K₀)).op.Quasicategory := quasicategory_op
  let P := posetOpProperty (fun t : DownCompact K₀ ↦ ∃ U ∈ W, t.1.1 ⊆ U)
  let x : (nerve (DownCompact K₀)).op _⦋0⦌ := SSet.opObjEquiv.symm (nerveVertex K')
  have hx : P (PointwiseKanExtension.vertexAt x 0) := by
    have h0 : PointwiseKanExtension.vertexAt x 0 = SSet.HomotopyCategory.mk x := by
      have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
      simp [PointwiseKanExtension.vertexAt, h]
    rw [h0]
    change ∃ U ∈ W, ((SSet.opObjEquiv (SSet.opObjEquiv.symm (nerveVertex K'))).obj 0).1.1 ⊆ U
    rw [Equiv.apply_symm_apply]
    exact hCov
  have hRel := PointwiseKanExtension.isRelativeLimitDiagram_inducedRightCommaCone_of_included P
    (terminal.from C) (SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) ≫ F) x hx
  have hTermOp : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
        SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        have h1 : SSet.opEquivalence.inverse.obj (SSet.opFunctor.obj (⊤_ SSet.{u})) ≅
            ⊤_ SSet.{u} :=
          SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
        exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
  have hColimOp :
      IsColimitDiagram ((leftConeOpIso (PointwiseKanExtension.rightCommaLink P x)).inv ≫
        SSet.opFunctor.map (PointwiseKanExtension.inducedRightCommaCone P
          (SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) ≫ F) x)) := by
    let : (⊤_ SSet.{u}).op.Quasicategory := quasicategory_op
    let : SSet.InnerFibration (SSet.opFunctor.map (terminal.from C)) :=
      (SSet.innerFibration_iff _).2
        ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations
          (terminal.from C)).1 (SSet.mem_innerFibrations _))
    let q : simplicialJoin (Δ[0] : SSet.{u}) (PointwiseKanExtension.rightCommaLink P x) ⟶ C :=
      PointwiseKanExtension.inducedRightCommaCone P
        (SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) ≫ F) x
    have h1 : PointwiseKanExtension.IsRelativeColimitDiagram (SSet.opFunctor.map (terminal.from C))
        ((leftConeOpIso (PointwiseKanExtension.rightCommaLink P x)).inv ≫ SSet.opFunctor.map q) :=
      hRel
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTermOp] at h1
    exact h1
  exact (isLimitDiagram_iff_leftConeOpIso _).2 hColimOp

/-- Transitivity of `IsGoodOn` (from HTT Proposition 4.3.2.8): if `W₁ ⊆ W₂` and every compact
`K ≤ K₀` covered by `W₂` satisfies `IsLimitDiagram (coveredDownLeftCone K W₁ ≫ F)`, then
`IsGoodOn F K₀ W₂ ↔ IsGoodOn F K₀ W₁`. -/
private theorem isGoodOn_iff_of_subset {X : Type u} [TopologicalSpace X]
    {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve (CompactSubsets X)).op ⟶ C) (K₀ : CompactSubsets X)
    {W₁ W₂ : Set (Set X)} (hSub : W₁ ⊆ W₂)
    (hMid : ∀ K : CompactSubsets X, K ≤ K₀ → (∃ U ∈ W₂, K.1 ⊆ U) →
      IsLimitDiagram (coveredDownLeftCone K W₁ ≫ F)) :
    IsGoodOn F K₀ W₂ ↔ IsGoodOn F K₀ W₁ := by
  rw [isGoodOn_iff_isPointwiseRightKan, isGoodOn_iff_isPointwiseRightKan]
  let : (nerve (DownCompact K₀)).op.Quasicategory := quasicategory_op
  let p₁ : DownCompact K₀ → Prop := fun t ↦ ∃ U ∈ W₁, t.1.1 ⊆ U
  let p₂ : DownCompact K₀ → Prop := fun t ↦ ∃ U ∈ W₂, t.1.1 ⊆ U
  let P₁ := posetOpProperty p₁
  let P₂ := posetOpProperty p₂
  have hP : P₁ ≤ P₂ := fun _ ⟨U, hU, hK⟩ ↦ ⟨U, hSub hU, hK⟩
  let F₀ := SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) ≫ F
  apply isPointwiseRightKan_iff_of_middleExtension hP F₀
  let Q := { t : DownCompact K₀ // p₂ t }
  let eSub : (nerve Q).op ≅ (fullSubcategory (nerve (DownCompact K₀)).op P₂ : SSet.{u}) :=
    (nerveOpIso Q).symm ≪≫ fullSubcategoryPosetOpIso p₂
  let R₁ := P₁.inverseImage (SSet.mapHomotopyCategory (fullSubcategory _ P₂).ι)
  let q₁ : Q → Prop := fun t ↦ p₁ t.1
  have hSubIncl : eSub.hom ≫ (fullSubcategory _ P₂).ι =
      SSet.opFunctor.map (nerveMap (subtypeIncl p₂)) := by
    dsimp only [eSub, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, fullSubcategoryPosetOpIso_hom_ι, Iso.inv_comp_eq]
    exact nerveMap_op_comp_nerveOpIso_hom (subtypeIncl p₂)
  have hMidQ : IsPointwiseRightKan (posetOpProperty q₁) (eSub.hom ≫ (fullSubcategory _ P₂).ι ≫ F₀) := by
    intro y
    obtain ⟨u, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    obtain ⟨t, rfl⟩ : ∃ t : Q, u = nerveVertex t := ⟨u.obj 0, nerveVertex_eq u⟩
    rw [isLimitDiagram_inducedRightCommaCone_poset_iff]
    let ordIso : { s : Q // s ≤ t ∧ q₁ s } ≃o CoveredDownCompact t.1.1 W₁ :=
      { toFun := fun s ↦ ⟨s.1.1.1, s.2.1, s.2.2⟩
        invFun := fun s ↦
          ⟨⟨⟨s.1, s.2.1.trans t.1.2⟩, by
            rcases s.2.2 with ⟨U, hU, hsU⟩
            exact ⟨U, hSub hU, hsU⟩⟩, s.2.1, s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let eOrd : (nerve { s : Q // s ≤ t ∧ q₁ s }).op ≅ (nerve (CoveredDownCompact t.1.1 W₁)).op :=
      SSet.opFunctor.mapIso (nerveOrderIso ordIso)
    have hLim := (isLimitDiagram_of_iso eOrd (coveredDownLeftCone t.1.1 W₁ ≫ F)).1
      (hMid t.1.1 t.1.2 t.2)
    suffices hEq :
        posetDownLeftCone q₁ t ≫ eSub.hom ≫ (fullSubcategory _ P₂).ι ≫
            SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eOrd.hom) ≫
            coveredDownLeftCone t.1.1 W₁ by
      have hGoal :
          posetDownLeftCone q₁ t ≫ eSub.hom ≫ (fullSubcategory _ P₂).ι ≫ F₀ =
            (posetDownLeftCone q₁ t ≫ eSub.hom ≫ (fullSubcategory _ P₂).ι ≫
              SSet.opFunctor.map (nerveMap (downCompactIncl K₀))) ≫ F := by
        dsimp only [F₀]
        simp only [Category.assoc]
      rw [hGoal, hEq, Category.assoc]
      exact hLim
    have hPre :
        posetDownLeftCone q₁ t ≫ eSub.hom ≫ (fullSubcategory _ P₂).ι ≫
            SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) =
          posetDownLeftCone q₁ t ≫
            SSet.opFunctor.map (nerveMap (subtypeIncl p₂)) ≫
            SSet.opFunctor.map (nerveMap (downCompactIncl K₀)) := by
      congr 1
      rw [← Category.assoc, hSubIncl]
    rw [hPre]
    apply nerveOp_hom_ext_of_thin
    apply sset_hom_ext_simplicialJoin_app
    · rw [← Category.assoc, posetDownLeftCone_inl, SSet.const_comp,
        ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        coveredDownLeftCone_inl]
      rfl
    · rw [← Category.assoc, posetDownLeftCone_inr, Category.assoc, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
        coveredDownLeftCone_inr]
      apply nerveOp_hom_ext_of_thin
      intro b
      obtain ⟨u, rfl⟩ := SSet.opObjEquiv.symm.surjective b
      obtain ⟨w, rfl⟩ : ∃ w : { s : Q // s ≤ t ∧ q₁ s }, u = nerveVertex w :=
        ⟨u.obj 0, nerveVertex_eq u⟩
      change (SSet.opFunctor.map (nerveMap (downCompactIncl K₀))).app (op ⦋0⦌)
        ((SSet.opFunctor.map (nerveMap (subtypeIncl p₂))).app (op ⦋0⦌)
          ((nerveOpIso Q).hom.app (op ⦋0⦌)
            ((nerveMap _).app (op ⦋0⦌) ((nerveOpIso _).inv.app (op ⦋0⦌)
              (SSet.opObjEquiv.symm (nerveVertex w)))))) =
        (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌)
          ((nerveMap (coveredDownIncl t.1.1 W₁).op).app (op ⦋0⦌)
            ((nerveOpIso (CoveredDownCompact t.1.1 W₁)).inv.app (op ⦋0⦌)
              (SSet.opObjEquiv.symm (nerveVertex (ordIso w)))))
      rw [nerveOpIso_inv_nerveVertex, nerveOpIso_inv_nerveVertex]
      change (SSet.opFunctor.map (nerveMap (downCompactIncl K₀))).app (op ⦋0⦌)
        ((SSet.opFunctor.map (nerveMap (subtypeIncl p₂))).app (op ⦋0⦌)
          ((nerveOpIso Q).hom.app (op ⦋0⦌) (nerveVertex (op w.1)))) =
        (nerveOpIso (CompactSubsets X)).hom.app (op ⦋0⦌) (nerveVertex (op w.1.1.1))
      rw [nerveOpIso_hom_nerveVertex, nerveOpIso_hom_nerveVertex]
      rfl
  intro x
  let y : (nerve Q).op _⦋0⦌ := eSub.inv.app (op ⦋0⦌) x
  have hyYon : SSet.yonedaEquiv.symm y ≫ eSub.hom = SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact Iso.inv_hom_id_app_apply eSub (op ⦋0⦌) x
  let subIso :
      (fullSubcategory (nerve Q).op (posetOpProperty q₁) : SSet.{u}) ≅
        (fullSubcategory (fullSubcategory (nerve (DownCompact K₀)).op P₂ : SSet.{u}) R₁ : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift ((fullSubcategory _ _).ι ≫ eSub.hom) (by
        apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : posetOpProperty q₁ (SSet.HomotopyCategory.mk v.1) :=
          (mem_fullSubcategory_obj_zero _ v.1).1 v.2
        change R₁ (SSet.HomotopyCategory.mk (eSub.hom.app (op ⦋0⦌) v.1))
        dsimp only [R₁]
        rw [ObjectProperty.prop_inverseImage_iff, SSet.mapHomotopyCategory_obj_mk]
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hSubIncl (op ⦋0⦌)) v.1
        change (fullSubcategory _ P₂).ι.app (op ⦋0⦌) (eSub.hom.app (op ⦋0⦌) v.1) = _ at h1
        rw [h1]
        obtain ⟨u, hu⟩ := SSet.opObjEquiv.symm.surjective v.1
        obtain ⟨w, rfl⟩ : ∃ w : Q, u = nerveVertex w := ⟨u.obj 0, nerveVertex_eq u⟩
        rw [← hu] at hv ⊢
        exact hv)
      inv := SSet.Subcomplex.lift ((fullSubcategory _ _).ι ≫ eSub.inv) (by
        apply range_le_fullSubcategory_of_vertices
        intro v
        have hv : R₁ (SSet.HomotopyCategory.mk v.1) := (mem_fullSubcategory_obj_zero _ v.1).1 v.2
        change posetOpProperty q₁ (SSet.HomotopyCategory.mk (eSub.inv.app (op ⦋0⦌) v.1))
        dsimp only [R₁] at hv
        rw [ObjectProperty.prop_inverseImage_iff, SSet.mapHomotopyCategory_obj_mk] at hv
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hSubIncl (op ⦋0⦌))
          (eSub.inv.app (op ⦋0⦌) v.1)
        change (fullSubcategory _ P₂).ι.app (op ⦋0⦌)
          (eSub.hom.app (op ⦋0⦌) (eSub.inv.app (op ⦋0⦌) v.1)) = _ at h1
        rw [Iso.inv_hom_id_app_apply] at h1
        obtain ⟨u, hu⟩ := SSet.opObjEquiv.symm.surjective (eSub.inv.app (op ⦋0⦌) v.1)
        obtain ⟨w, rfl⟩ : ∃ w : Q, u = nerveVertex w := ⟨u.obj 0, nerveVertex_eq u⟩
        rw [← hu] at h1 ⊢
        rw [h1] at hv
        exact hv)
      hom_inv_id := by
        apply (cancel_mono (fullSubcategory _ _).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory _ _).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.lift_ι,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] }
  let underIso :
      simplicialUndercategory (SSet.yonedaEquiv.symm y) ≅
        simplicialUndercategory (SSet.yonedaEquiv.symm x) :=
    underIsoOfIso eSub hyYon
  let commaIso :
      PointwiseKanExtension.rightCommaLink (posetOpProperty q₁) y ≅
        PointwiseKanExtension.rightCommaLink R₁ x :=
    pullbackIsoOfIsos underIso subIso eSub
      (by dsimp only [underIso, underIsoOfIso]; rw [simplicialUndercategoryChange_projection])
      (by dsimp only [subIso]; rw [SSet.Subcomplex.lift_ι])
  have hCone :
      PointwiseKanExtension.inducedRightCommaCone (posetOpProperty q₁)
          (eSub.hom ≫ (fullSubcategory _ P₂).ι ≫ F₀) y =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ commaIso.hom) ≫
          PointwiseKanExtension.inducedRightCommaCone R₁ ((fullSubcategory _ P₂).ι ≫ F₀) x := by
    dsimp only [PointwiseKanExtension.inducedRightCommaCone]
    rw [← Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _)]
    refine congrArg (· ≫ (fullSubcategory _ P₂).ι ≫ F₀) ?_
    apply (cancel_mono (fullSubcategory (nerve (DownCompact K₀)).op P₂).ι).1
    apply nerveOp_hom_ext_of_thin
    apply sset_hom_ext_simplicialJoin_app
    · rw [← Category.assoc, ← Category.assoc, PointwiseKanExtension.coLinkEvaluation_inl, hyYon,
        Category.assoc (simplicialJoinBifunctor.map _),
        ← Category.assoc (simplicialJoinInl _ _) (simplicialJoinBifunctor.map _),
        simplicialJoinInl_naturality, Category.id_comp,
        ← Category.assoc (simplicialJoinInl _ _), PointwiseKanExtension.coLinkEvaluation_inl]
    · rw [← Category.assoc, ← Category.assoc, PointwiseKanExtension.coLinkEvaluation_inr,
        Category.assoc, Category.assoc, Category.assoc (simplicialJoinBifunctor.map _),
        ← Category.assoc (simplicialJoinInr _ _) (simplicialJoinBifunctor.map _),
        simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), PointwiseKanExtension.coLinkEvaluation_inr,
        Category.assoc]
      dsimp only [commaIso, PointwiseKanExtension.coLinkProjection, pullbackIsoOfIsos]
      have hSubHom :
          subIso.hom ≫
              (fullSubcategory (fullSubcategory (nerve (DownCompact K₀)).op P₂ : SSet.{u}) R₁).ι =
            (fullSubcategory (nerve Q).op (posetOpProperty q₁)).ι ≫ eSub.hom := by
        dsimp only [subIso]
        exact SSet.Subcomplex.lift_ι _ _
      rw [pullback.lift_snd_assoc, Category.assoc, reassoc_of% hSubHom]
  have hyLim := hMidQ y
  rw [hCone] at hyLim
  exact (isLimitDiagram_of_iso commaIso _).2 hyLim

/-- Inductive step on finite subcover size for HTT Lemma 7.3.4.8: whenever a family `W` of open
sets contains at most `n` members whose union covers `K₀`, `IsGoodOn F K₀ W` holds. -/
private theorem isGoodOn_of_finite_subcover {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (F : (nerve (CompactSubsets X)).op ⟶ C)
    (hEmpty : IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)))
    (hPB : ∀ K K' : CompactSubsets X, IsPullbackSquare (compactSquare K K' ≫ F)) :
    ∀ (n : ℕ) (K₀ : CompactSubsets X) (W : Set (Set X)),
      (∀ U ∈ W, IsOpen U) →
      (∃ s : Finset (Set X), (s : Set (Set X)) ⊆ W ∧ s.card ≤ n ∧ K₀.1 ⊆ ⋃ U ∈ s, U) →
      IsGoodOn F K₀ W := by
  intro n
  induction n with
  | zero =>
    intro K₀ W _ ⟨s, _, hCard, hCov⟩
    have hsEmpty : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hCard)
    subst hsEmpty
    have hK₀ : K₀ = emptyCompact := by
      apply Subtype.ext
      exact Set.eq_empty_of_subset_empty (by simpa using hCov)
    subst hK₀
    intro K hK
    have hKe : K = emptyCompact := Subtype.ext (Set.eq_empty_of_subset_empty hK)
    subst hKe
    by_cases hW : W.Nonempty
    · obtain ⟨U, hU⟩ := hW
      exact isLimitDiagram_coveredDownLeftCone_of_covered emptyCompact W
        ⟨U, hU, Set.empty_subset U⟩ F
    · let : C.op.Quasicategory := quasicategory_op
      rw [isLimitDiagram_coveredDownLeftCone_iff]
      have hNo : IsEmpty ((nerve (CoveredDownCompact emptyCompact W)) _⦋0⦌) :=
        ⟨fun v ↦ by
          obtain ⟨U, hU, _⟩ := (v.obj 0).2.2
          exact hW ⟨U, hU⟩⟩
      rw [isColimitDiagram_of_isEmpty hNo]
      have hApex :
          (coveredDownRightCocone emptyCompact W ≫
            (SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv ≫
            SSet.opFunctor.map F).app (op ⦋0⦌)
            (simplicialRightConeVertex (nerve (CoveredDownCompact emptyCompact W))) =
          SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (compactVertex emptyCompact)) := by
        have hInr :
            simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫ coveredDownRightCocone emptyCompact W =
              SSet.const (nerveVertex emptyCompact) := by
          dsimp only [coveredDownRightCocone]
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            nerveJoinIso_inr'_assoc, nerveMap_comp']
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          rfl
        have hApp :
            (coveredDownRightCocone emptyCompact W).app (op ⦋0⦌)
              (simplicialRightConeVertex (nerve (CoveredDownCompact emptyCompact W))) =
            nerveVertex emptyCompact := by
          rw [← simplicialJoinInr_zero_eq_vertex]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hInr (op ⦋0⦌))
            (SSet.stdSimplex.obj₀Equiv.symm 0)
        change (SSet.opFunctor.map F).app (op ⦋0⦌)
          ((SSet.opFunctorCompOpFunctorIso.app (nerve (CompactSubsets X))).inv.app (op ⦋0⦌)
            ((coveredDownRightCocone emptyCompact W).app (op ⦋0⦌)
              (simplicialRightConeVertex (nerve (CoveredDownCompact emptyCompact W))))) = _
        rw [hApp]
        rfl
      rw [hApex]
      exact (isFinal_iff_isInitial_op _).1 hEmpty
  | succ n ih =>
    intro K₀ W hOpen ⟨s, hsW, hCard, hCov⟩
    by_cases hsEmpty : s = ∅
    · exact ih K₀ W hOpen ⟨∅, by simp, Nat.zero_le n, by simpa [hsEmpty] using hCov⟩
    · obtain ⟨U₁, hU₁s⟩ := Finset.nonempty_iff_ne_empty.2 hsEmpty
      let s' : Finset (Set X) := s.erase U₁
      have hs'Card : s'.card ≤ n := by
        have hErase : s'.card = s.card - 1 := Finset.card_erase_of_mem hU₁s
        omega
      have hs'W : (s' : Set (Set X)) ⊆ W :=
        (Finset.coe_subset.2 (Finset.erase_subset U₁ s)).trans hsW
      let V : Set X := ⋃ U ∈ s', U
      have hVOpen : IsOpen V := isOpen_biUnion fun U hU ↦ hOpen U (hs'W hU)
      have hU₁Open : IsOpen U₁ := hOpen U₁ (hsW hU₁s)
      have hK₀Sub : K₀.1 ⊆ U₁ ∪ V := by
        intro x hx
        obtain ⟨U, hUs, hxU⟩ := Set.mem_iUnion₂.1 (hCov hx)
        by_cases hEq : U = U₁
        · exact Or.inl (hEq ▸ hxU)
        · exact Or.inr (Set.mem_iUnion₂.2 ⟨U, Finset.mem_erase.2 ⟨hEq, hUs⟩, hxU⟩)
      let W' : Set (Set X) := insert V W
      have hWW' : W ⊆ W' := Set.subset_insert V W
      have hIff1 : IsGoodOn F K₀ W' ↔ IsGoodOn F K₀ W := by
        apply isGoodOn_iff_of_subset F K₀ hWW'
        intro K hKK₀ ⟨U, hUW', hKU⟩
        rcases hUW' with rfl | hUW
        · exact ih K W hOpen ⟨s', hs'W, hs'Card, hKU⟩ K le_rfl
        · exact isLimitDiagram_coveredDownLeftCone_of_covered K W ⟨U, hUW, hKU⟩ F
      let W₂ : Set (Set X) := {U₁, V}
      have hW₂W' : W₂ ⊆ W' := by
        rintro U (rfl | rfl)
        · exact Or.inr (hsW hU₁s)
        · exact Or.inl rfl
      have hGood₂ : IsGoodOn F K₀ W₂ := fun K hKK₀ ↦
        isLimitDiagram_binaryCover K hU₁Open hVOpen (Set.Subset.trans hKK₀ hK₀Sub) F hPB
      have hIff2 : IsGoodOn F K₀ W' ↔ IsGoodOn F K₀ W₂ :=
        isGoodOn_iff_of_subset F K₀ hW₂W' (fun K hKK₀ _ ↦ hGood₂ K hKK₀)
      exact hIff1.1 (hIff2.2 hGood₂)

/-- Sharper form of **HTT Lemma 7.3.4.8** using only axioms `(1)` (final `F(∅)`) and `(2)`
(pullback squares for `K ∪ K'`, `K`, `K'`, `K ∩ K'`) of `IsKSheaf`, for any Hausdorff space `X`
and any quasicategory `C`. -/
theorem isPointwiseRightKan_of_empty_and_pullback
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (W : Set (Set X)) (hOpen : ∀ U ∈ W, IsOpen U) (hCover : ⋃₀ W = Set.univ)
    (F : (nerve (CompactSubsets X)).op ⟶ C)
    (hEmpty : IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)))
    (hPB : ∀ K K' : CompactSubsets X, IsPullbackSquare (compactSquare K K' ≫ F)) :
    IsPointwiseRightKan (coveredCompactProperty W) F := by
  intro x
  obtain ⟨u, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  obtain ⟨K, rfl⟩ : ∃ K : CompactSubsets X, u = nerveVertex K := ⟨u.obj 0, nerveVertex_eq u⟩
  have hPropEq : coveredCompactProperty W =
      posetOpProperty (fun L : CompactSubsets X ↦ ∃ U ∈ W, L.1 ⊆ U) := rfl
  rw [hPropEq, isLimitDiagram_inducedRightCommaCone_poset_iff]
  have hCovK : K.1 ⊆ ⋃ U ∈ W, U := by
    rw [← Set.sUnion_eq_biUnion, hCover]
    exact Set.subset_univ K.1
  obtain ⟨t, htW, htFin, htCov⟩ := K.2.elim_finite_subcover_image (fun U hU ↦ hOpen U hU) hCovK
  let s : Finset (Set X) := htFin.toFinset
  have hsW : (s : Set (Set X)) ⊆ W := by simpa [s] using htW
  have hsCov : K.1 ⊆ ⋃ U ∈ s, U := by simpa [s] using htCov
  exact isGoodOn_of_finite_subcover F hEmpty hPB s.card K W hOpen
    ⟨s, hsW, le_rfl, hsCov⟩ K le_rfl

/-- **HTT Lemma 7.3.4.8.** Given a Hausdorff space `X` (hence any locally compact Hausdorff space),
a quasicategory `C` (without assuming presentability or left-exactness of filtered colimits), an
open covering `W` of `X`, and a `K`-sheaf `F : N(K(X))ᵒᵖ ⟶ C`, `F` is a pointwise right Kan
extension from the full subcategory `N(K_W(X))ᵒᵖ`. -/
theorem isPointwiseRightKan_of_isKSheaf
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (W : Set (Set X)) (hOpen : ∀ U ∈ W, IsOpen U) (hCover : ⋃₀ W = Set.univ)
    (F : (nerve (CompactSubsets X)).op ⟶ C) (hF : IsKSheaf F) :
    IsPointwiseRightKan (coveredCompactProperty W) F :=
  isPointwiseRightKan_of_empty_and_pullback W hOpen hCover F hF.1 hF.2.1

end

end HigherToposTheory.KSheafLocality
