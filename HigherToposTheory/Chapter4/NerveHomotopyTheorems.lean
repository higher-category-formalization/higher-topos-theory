/-
The lifting argument of `anodyneExtensions_opFunctor_map` follows
LeanFormalizations/Quasicategories/FibrationDuality.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.IsConnected
import all LeanFormalizations.Quasicategories.FibrationDuality
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Homotopy theorems for nerves of ordinary categories

Three facts about nerves of small categories, stated for the weak homotopy equivalences
`simplicialGeometricWeakEquivalences` of HTT p. 19 so that they compose with Quillen's
Theorem A (HTT Corollary 4.1.3.3, printed p. 238,
[PDF p. 256](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=256)) in
`HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA`. Categories have objects and
morphisms in one universe `u`, as there.

## Natural transformations

A natural transformation `α : F ⟶ G` of functors `C ⥤ D` is a functor `C × [1] ⥤ D`.
Composing its nerve with `N(C) ⊗ Δ[1] ≅ N(C) ⊗ N([1]) ⟶ N(C × [1])` gives a simplicial
homotopy `nerveNatTransHomotopy α` from `N(F)` to `N(G)` (Quillen, *Higher algebraic
K-theory I*, §1, Proposition 2). Any functor that inverts the weak homotopy equivalences,
such as Kan replacement into the homotopy category of Kan complexes, therefore identifies
the nerves of functors joined by a zigzag of natural transformations. In particular, a
category whose identity functor is joined to a constant functor has a weakly contractible
nerve. For an adjunction `L ⊣ R` the unit and counit make `N(L)` and `N(R)` mutually
inverse there, so both are weak homotopy equivalences, and so is the nerve of an
equivalence of categories.

## The dual of Theorem A

The nerve of `Aᵒᵖ` is the simplicial opposite of the nerve of `A` (`nerveOpIso`): an
`n`-simplex of `N(Aᵒᵖ)` is a chain of `A` read backwards. Reversing simplices sends horns
to horns, so it preserves Kan fibrations and anodyne extensions. Kan replacement after
reversal then factors through the localization at anodyne extensions, so reversal
preserves and reflects weak homotopy equivalences and weak contractibility. Since the
opposite of `CostructuredArrow F d` is `StructuredArrow (op d) Fᵒᵖ`, Theorem A for `Fᵒᵖ`
gives the dual form: `N(F)` is a weak homotopy equivalence if every `CostructuredArrow F d`
has a weakly contractible nerve.

## Grothendieck constructions

Let `η : F ⟶ G` be a natural transformation of functors `J ⥤ Cat` and
`Φ = Grothendieck.map η`. For an object `(j, y)` of `∫G`, the fibre comma category
`CostructuredArrow (η.app j) y` includes into `CostructuredArrow Φ (j, y)` by
`grothendieckMapFiberCommaInclusion`. An object of the latter is an object `x` of `∫F`
with an arrow `(b, φ) : Φ x ⟶ (j, y)`. Transporting `x` along `b` gives an object of the
fibre comma category, with a map to it from `(x, (b, φ))` that is initial among maps into
the fibre comma category. So Theorem A makes the inclusion a weak homotopy equivalence.
The dual of Theorem A then shows that `N(Φ)` is a weak homotopy equivalence when every
fibre comma category has a weakly contractible nerve, for example when each `η.app j` has
a right adjoint. For `G` constant at the point, the fibre comma category over the point is
equivalent to the fibre `F j`, and `∫G` projects to `J` by an equivalence. So the projection
`Grothendieck.forget F` is a weak homotopy equivalence on nerves if every fibre has a weakly
contractible nerve (`simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget`). The
same holds for the projection `Comma I G ⥤ J`, Mathlib's model of the Grothendieck
construction of `j ↦ CostructuredArrow I (G j)`
(`simplicialGeometricWeakEquivalences_nerveMap_commaSnd`).

The hypothesis cannot be weakened to "each `N(η.app j)` is a weak homotopy equivalence"
by this route. Take `J = [1]`, `F` constant at the point, `G 0` the point, `G 1` the
cospan `a ⟶ b ⟵ c`, and `G (0 ⟶ 1)` and `η.app 1` both picking `a`. Each `N(η.app j)` is
a weak homotopy equivalence, and so is `N(Φ)`, since `∫F ≅ [1]` and `(1, b)` is terminal
in `∫G`. But no object in the image of `Φ` maps to `(1, c)` or receives a map from it, so
both comma categories of `Φ` at `(1, c)` are empty. The levelwise statement follows from
Thomason's homotopy colimit theorem. It needs the relative form of Theorem A over a base,
or the diagonal lemma for bisimplicial sets, and is not proved here.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
  (toKanHomotopyCategory map_eq_of_homotopy_of_inverts_anodyneExtensions
   hasLiftingProperty_opHorn_iff isIso_toKanHomotopyCategory_map_of_anodyneExtensions
   toKanHomotopyCategory_isLocalization simplicialHomotopyOfCylinder)

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The comparison `N(C) × N(E) ⟶ N(C × E)` on simplices pairs two chains. -/
def nerveProdComparison (C E : Type u) [Category.{u} C] [Category.{u} E] :
    nerve C ⊗ nerve E ⟶ nerve (C × E) where
  app _ := ↾fun x ↦ x.1.prod' x.2
  naturality _ _ _ := rfl

/-- On `n`-simplices the comparison pairs the two chains. -/
@[simp]
theorem nerveProdComparison_app (C E : Type u) [Category.{u} C] [Category.{u} E]
    (n : SimplexCategoryᵒᵖ) (x : (nerve C ⊗ nerve E).obj n) :
    (nerveProdComparison C E).app n x = x.1.prod' x.2 := by
  rfl

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- The projection `[1] ⥤ Fin 2` from the lifted interval. -/
private abbrev intervalDown : ULift.{u} (Fin 2) ⥤ Fin 2 :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor

/-- The functor `C × [1] ⥤ D` of a natural transformation `α : F ⟶ G`. It is `F` on
`C × {0}`, `G` on `C × {1}`, and sends the edge from `(c, 0)` to `(c, 1)` to `α.app c`. -/
def natTransCylinderFunctor {F G : C ⥤ D} (α : F ⟶ G) : C × ULift.{u} (Fin 2) ⥤ D :=
  (𝟭 C).prod intervalDown ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α).flip

/-- On `C × {0}` the functor of `α : F ⟶ G` is `F`. -/
@[simp]
theorem natTransCylinderFunctor_obj_zero {F G : C ⥤ D} (α : F ⟶ G) (c : C) :
    (natTransCylinderFunctor α).obj (c, ULift.up 0) = F.obj c := by
  rfl

/-- On `C × {1}` the functor of `α : F ⟶ G` is `G`. -/
@[simp]
theorem natTransCylinderFunctor_obj_one {F G : C ⥤ D} (α : F ⟶ G) (c : C) :
    (natTransCylinderFunctor α).obj (c, ULift.up 1) = G.obj c := by
  rfl

/-- The simplicial homotopy `N(C) ⊗ Δ[1] ⟶ N(D)` of a natural transformation. -/
def nerveNatTransCylinder {F G : C ⥤ D} (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D :=
  (nerve C ◁ (stdSimplex.isoNerve 1).hom) ≫ nerveProdComparison C _ ≫
    nerveMap (natTransCylinderFunctor α)

/-- The cylinder of `α` is the nerve of its functor `C × [1] ⥤ D` after the product
comparison. -/
theorem nerveNatTransCylinder_eq {F G : C ⥤ D} (α : F ⟶ G) :
    nerveNatTransCylinder α = (nerve C ◁ (stdSimplex.isoNerve 1).hom) ≫
      nerveProdComparison C _ ≫ nerveMap (natTransCylinderFunctor α) := by
  rfl

private theorem ι₀_cylinderComparison :
    ι₀ ≫ (nerve C ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫ nerveProdComparison C _ =
      nerveMap ((𝟭 C).prod' ((Functor.const C).obj (ULift.up 0))) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem ι₁_cylinderComparison :
    ι₁ ≫ (nerve C ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫ nerveProdComparison C _ =
      nerveMap ((𝟭 C).prod' ((Functor.const C).obj (ULift.up 1))) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem natTransCylinderFunctor_zero {F G : C ⥤ D} (α : F ⟶ G) :
    (𝟭 C).prod' ((Functor.const C).obj (ULift.up 0)) ⋙ natTransCylinderFunctor α = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    simp only [natTransCylinderFunctor]
    simp
    exact (Category.id_comp _).symm)

private theorem natTransCylinderFunctor_one {F G : C ⥤ D} (α : F ⟶ G) :
    (𝟭 C).prod' ((Functor.const C).obj (ULift.up 1)) ⋙ natTransCylinderFunctor α = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    simp only [natTransCylinderFunctor]
    simp
    exact (Category.id_comp _).symm)

/-- At time `0` the homotopy of `α : F ⟶ G` is `N(F)`. -/
theorem ι₀_nerveNatTransCylinder {F G : C ⥤ D} (α : F ⟶ G) :
    ι₀ ≫ nerveNatTransCylinder α = nerveMap F := by
  rw [nerveNatTransCylinder, ← Category.assoc, ← Category.assoc, Category.assoc ι₀,
    ι₀_cylinderComparison]
  exact congrArg nerveMap (natTransCylinderFunctor_zero α)

/-- At time `1` the homotopy of `α : F ⟶ G` is `N(G)`. -/
theorem ι₁_nerveNatTransCylinder {F G : C ⥤ D} (α : F ⟶ G) :
    ι₁ ≫ nerveNatTransCylinder α = nerveMap G := by
  rw [nerveNatTransCylinder, ← Category.assoc, ← Category.assoc, Category.assoc ι₁,
    ι₁_cylinderComparison]
  exact congrArg nerveMap (natTransCylinderFunctor_one α)

/-- A natural transformation `α : F ⟶ G` gives a simplicial homotopy from `N(F)` to
`N(G)`. It is the nerve of the functor `C × [1] ⥤ D` of `α`. -/
def nerveNatTransHomotopy {F G : C ⥤ D} (α : F ⟶ G) :
    SSet.Homotopy (nerveMap F) (nerveMap G) :=
  simplicialHomotopyOfCylinder (nerveNatTransCylinder α) (ι₀_nerveNatTransCylinder α)
    (ι₁_nerveNatTransCylinder α)

/-- The homotopy of `α` is its cylinder `nerveNatTransCylinder α`. -/
@[simp]
theorem nerveNatTransHomotopy_h {F G : C ⥤ D} (α : F ⟶ G) :
    (nerveNatTransHomotopy α).h = nerveNatTransCylinder α := by
  rfl

section Localization

variable {E : Type*} [Category* E] (L : SSet.{u} ⥤ E)
  (hL : simplicialGeometricWeakEquivalences.IsInvertedBy L)
include hL

/-- A functor that inverts the weak homotopy equivalences identifies the nerves of two
functors related by a natural transformation. -/
theorem map_nerveMap_eq_of_natTrans {F G : C ⥤ D} (α : F ⟶ G) :
    L.map (nerveMap F) = L.map (nerveMap G) :=
  map_eq_of_homotopy_of_inverts_anodyneExtensions L
    (fun _ _ _ hi ↦ hL _ (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi))
    (nerveNatTransHomotopy α)

/-- A functor that inverts the weak homotopy equivalences identifies the nerves of two
functors joined by a zigzag of natural transformations. -/
theorem map_nerveMap_eq_of_zigzag {F G : C ⥤ D} (h : Zigzag F G) :
    L.map (nerveMap F) = L.map (nerveMap G) := by
  induction h with
  | refl => rfl
  | tail _ hz ih =>
    refine ih.trans ?_
    rcases hz with ⟨⟨α⟩⟩ | ⟨⟨α⟩⟩
    · exact map_nerveMap_eq_of_natTrans L hL α
    · exact (map_nerveMap_eq_of_natTrans L hL α).symm

end Localization

/-- In the homotopy category of Kan complexes, which localizes simplicial sets at the weak
homotopy equivalences, functors joined by a zigzag of natural transformations have the
same nerve. -/
theorem toKanHomotopyCategory_map_nerveMap_eq_of_zigzag {F G : C ⥤ D} (h : Zigzag F G) :
    toKanHomotopyCategory.map (nerveMap F) = toKanHomotopyCategory.map (nerveMap G) :=
  map_nerveMap_eq_of_zigzag _ (fun _ _ f hf ↦
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf) h

/-- If two functors are joined by a zigzag of natural transformations, then the nerve of
one is a weak homotopy equivalence exactly when the nerve of the other is. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_iff_of_zigzag {F G : C ⥤ D}
    (h : Zigzag F G) :
    simplicialGeometricWeakEquivalences (nerveMap F) ↔
      simplicialGeometricWeakEquivalences (nerveMap G) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    toKanHomotopyCategory_map_nerveMap_eq_of_zigzag h]

/-- A small category whose identity functor is joined to a constant functor by a zigzag of
natural transformations has a weakly contractible nerve. The zigzag identifies the identity of
`N(C)` with a map that factors through the point in the homotopy category of Kan
complexes. -/
theorem isWeaklyContractible_nerve_of_zigzag_const (c : C)
    (h : Zigzag (𝟭 C) ((Functor.const C).obj c)) : IsWeaklyContractible (nerve C) := by
  let P := Discrete PUnit.{u + 1}
  let p : C ⥤ P := (Functor.const C).obj ⟨PUnit.unit⟩
  let s : P ⥤ C := (Functor.const P).obj c
  have hps : toKanHomotopyCategory.map (nerveMap p) ≫ toKanHomotopyCategory.map (nerveMap s) =
      𝟙 _ := by
    rw [← Functor.map_comp]
    exact (toKanHomotopyCategory_map_nerveMap_eq_of_zigzag h).symm.trans
      (CategoryTheory.Functor.map_id _ _)
  have hsp : toKanHomotopyCategory.map (nerveMap s) ≫ toKanHomotopyCategory.map (nerveMap p) =
      𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (fun F ↦ toKanHomotopyCategory.map (nerveMap F))
      (Functor.punit_ext' (s ⋙ p) (𝟭 P))).trans (CategoryTheory.Functor.map_id _ _)
  have hp : simplicialGeometricWeakEquivalences (nerveMap p) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 ⟨_, hps, hsp⟩
  refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hp).2 ?_
  exact isWeaklyContractible_nerve_of_isInitial (c := (⟨PUnit.unit⟩ : P))
    (IsInitial.ofUniqueHom (fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _)

/-- The unit of an adjunction joins `L ⋙ R` to the identity. -/
private theorem toKanHomotopyCategory_map_nerveMap_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    toKanHomotopyCategory.map (nerveMap L) ≫ toKanHomotopyCategory.map (nerveMap R) = 𝟙 _ := by
  rw [← Functor.map_comp]
  exact (toKanHomotopyCategory_map_nerveMap_eq_of_zigzag
    (.single (Zag.of_inv adj.unit))).trans (CategoryTheory.Functor.map_id _ _)

/-- The counit of an adjunction joins `R ⋙ L` to the identity. -/
private theorem toKanHomotopyCategory_map_nerveMap_counit {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) :
    toKanHomotopyCategory.map (nerveMap R) ≫ toKanHomotopyCategory.map (nerveMap L) = 𝟙 _ := by
  rw [← Functor.map_comp]
  exact (toKanHomotopyCategory_map_nerveMap_eq_of_zigzag
    (.single (Zag.of_hom adj.counit))).trans (CategoryTheory.Functor.map_id _ _)

/-- The nerve of a left adjoint between small categories is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) : simplicialGeometricWeakEquivalences (nerveMap L) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    ⟨_, toKanHomotopyCategory_map_nerveMap_unit adj, toKanHomotopyCategory_map_nerveMap_counit adj⟩

/-- The nerve of a right adjoint between small categories is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) : simplicialGeometricWeakEquivalences (nerveMap R) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    ⟨_, toKanHomotopyCategory_map_nerveMap_counit adj, toKanHomotopyCategory_map_nerveMap_unit adj⟩

/-- A functor with a right adjoint has a nerve that is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_of_isLeftAdjoint (L : C ⥤ D)
    [L.IsLeftAdjoint] : simplicialGeometricWeakEquivalences (nerveMap L) :=
  simplicialGeometricWeakEquivalences_nerveMap_left_of_adjunction (Adjunction.ofIsLeftAdjoint L)

/-- A functor with a left adjoint has a nerve that is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_of_isRightAdjoint (R : D ⥤ C)
    [R.IsRightAdjoint] : simplicialGeometricWeakEquivalences (nerveMap R) :=
  simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction
    (Adjunction.ofIsRightAdjoint R)

/-- An equivalence of small categories has a nerve that is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence (F : C ⥤ D)
    [F.IsEquivalence] : simplicialGeometricWeakEquivalences (nerveMap F) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isLeftAdjoint F

/-! ### Opposites -/

section Opposite

/-- Reversal of the ordinal `[n]`, as a functor to its opposite category. -/
@[expose]
def revFunctor (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := op i.rev
  map h := (homOfLE (Fin.rev_le_rev.2 (leOfHom h))).op

private theorem revFunctor_comp_leftOp (n : ℕ) :
    revFunctor n ⋙ (revFunctor n).leftOp = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun i ↦ Fin.rev_rev i) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem leftOp_comp_revFunctor (n : ℕ) :
    (revFunctor n).leftOp ⋙ revFunctor n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun i ↦ congrArg op (Fin.rev_rev i.unop))
    (fun _ _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Functors into the opposite of an ordinal agree when they agree on objects. -/
private theorem functor_ext_fin_op {X : Type*} [Category* X] {k : ℕ} {F G : X ⥤ (Fin k)ᵒᵖ}
    (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Reversal intertwines a map of ordinals with its reversed map. -/
private theorem revFunctor_comp_op {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (revFunctor m ⋙ (SimplexCategory.toCat.map f).toFunctor.op : Fin (m + 1) ⥤ (Fin (n + 1))ᵒᵖ) =
      (SimplexCategory.toCat.map (SimplexCategory.rev.map f)).toFunctor ⋙ revFunctor n :=
  functor_ext_fin_op (fun _ ↦ congrArg op (Fin.rev_rev _).symm)

variable (A : Type*) [Category* A]

/-- Read an ordinary chain backwards as a chain in its opposite category. -/
@[expose]
def reverseNerveChain {n : ℕ} (x : ComposableArrows A n) : ComposableArrows Aᵒᵖ n :=
  ((revFunctor n).leftOp ⋙ x).rightOp

/-- A chain of `Aᵒᵖ`, read backwards, is a chain of `A`. -/
private def nerveOpObjEquiv (n : ℕ) : ComposableArrows Aᵒᵖ n ≃ ComposableArrows A n where
  toFun x := revFunctor n ⋙ x.leftOp
  invFun := reverseNerveChain A
  left_inv x := by
    change (((revFunctor n).leftOp ⋙ revFunctor n) ⋙ x.leftOp).rightOp = x
    rw [leftOp_comp_revFunctor]
    rfl
  right_inv y := by
    change (revFunctor n ⋙ (revFunctor n).leftOp) ⋙ y = y
    rw [revFunctor_comp_leftOp]
    rfl

private theorem nerveOpObjEquiv_map {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (x : ComposableArrows Aᵒᵖ m) :
    nerveOpObjEquiv A n ((SimplexCategory.toCat.map f).toFunctor ⋙ x) =
      (SimplexCategory.toCat.map (SimplexCategory.rev.map f)).toFunctor ⋙
        nerveOpObjEquiv A m x :=
  congrArg (fun G : Fin (n + 1) ⥤ (Fin (m + 1))ᵒᵖ ↦ G ⋙ x.leftOp) (revFunctor_comp_op f)

/-- The nerve of the opposite category is the opposite of the nerve: an `n`-simplex
`a₀ ⟵ a₁ ⟵ ⋯ ⟵ aₙ` of `N(Aᵒᵖ)` is the `n`-simplex `aₙ ⟶ ⋯ ⟶ a₀` of `N(A)` with its
vertices reversed. -/
def nerveOpIso : nerve Aᵒᵖ ≅ (nerve A).op :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso (nerveOpObjEquiv A d.unop.len)) (by
    rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨f⟩
    ext x
    exact nerveOpObjEquiv_map A f x)

/-- The inverse comparison on a simplex is reversal of its ordinary chain. -/
theorem nerveOpIso_inv_app {n : ℕ} (x : ComposableArrows A n) :
    (nerveOpIso A).inv.app (op ⦋n⦌) (opObjEquiv.symm x) = reverseNerveChain A x := by
  rfl

/-- Vertex `i` of the reversed chain is vertex `i.rev` of the chain in `Aᵒᵖ`. -/
@[simp]
theorem nerveOpIso_hom_app_obj {n : ℕ} (x : ComposableArrows Aᵒᵖ n) (i : Fin (n + 1)) :
    (opObjEquiv ((nerveOpIso A).hom.app (op ⦋n⦌) x)).obj i = (x.obj i.rev).unop := by
  rfl

/-- The arrow `i ⟶ j` of the reversed chain is the arrow `j.rev ⟶ i.rev` of the chain in
`Aᵒᵖ`, read in `A`. -/
theorem nerveOpIso_hom_app_map {n : ℕ} (x : ComposableArrows Aᵒᵖ n) {i j : Fin (n + 1)}
    (f : i ⟶ j) :
    (opObjEquiv ((nerveOpIso A).hom.app (op ⦋n⦌) x)).map f =
      eqToHom (nerveOpIso_hom_app_obj A x i) ≫
        (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f)))).unop ≫
          eqToHom (nerveOpIso_hom_app_obj A x j).symm := by
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The comparison is natural in the category. -/
@[reassoc]
theorem nerveMap_op_comp_nerveOpIso_hom {A B : Type v} [Category.{w} A] [Category.{w} B]
    (F : A ⥤ B) :
    nerveMap F.op ≫ (nerveOpIso B).hom = (nerveOpIso A).hom ≫ opFunctor.map (nerveMap F) := by
  apply SSet.hom_ext
  intro _
  rfl

end Opposite

/-- Reversing simplices preserves Kan fibrations. -/
private theorem fibrations_opFunctor_map {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : HomotopicalAlgebra.fibrations SSet.{u} p) :
    HomotopicalAlgebra.fibrations SSet.{u} (opFunctor.map p) := by
  intro _ _ j hj
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  rw [← Fin.rev_rev i]
  exact (hasLiftingProperty_opHorn_iff p (n + 1) i.rev).2
    (hp _ (modelCategoryQuillen.horn_ι_mem_J (n + 1) i.rev))

/-- Reversing simplices preserves anodyne extensions. -/
theorem anodyneExtensions_opFunctor_map {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) : anodyneExtensions (opFunctor.map i) := by
  intro _ _ p hp
  exact (HasLiftingProperty.iff_of_arrow_iso_right _
    (Arrow.isoOfNatIso opFunctorCompOpFunctorIso (Arrow.mk p))).1
      ((opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i _).2
        (hi _ (fibrations_opFunctor_map hp)))

/-- Reversing simplices preserves weak homotopy equivalences. Kan replacement inverts
reversed anodyne extensions, so it factors through the localization at anodyne
extensions. -/
private theorem simplicialGeometricWeakEquivalences_opFunctor_map_of {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (opFunctor.map f) := by
  have hG : anodyneExtensions.IsInvertedBy (opFunctor ⋙ toKanHomotopyCategory) :=
    fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (anodyneExtensions_opFunctor_map hi)
  have := toKanHomotopyCategory_isLocalization.{u}
  have : IsIso (toKanHomotopyCategory.map f) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact (NatIso.isIso_map_iff
    (Localization.fac (opFunctor ⋙ toKanHomotopyCategory) hG toKanHomotopyCategory) f).1
      (inferInstanceAs (IsIso ((Localization.lift _ hG _).map (toKanHomotopyCategory.map f))))

/-- A map of simplicial sets is a weak homotopy equivalence exactly when its simplicial
opposite is one. -/
theorem simplicialGeometricWeakEquivalences_opFunctor_map_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences (opFunctor.map f) ↔
      simplicialGeometricWeakEquivalences f :=
  ⟨fun h ↦ (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoOfNatIso opFunctorCompOpFunctorIso (Arrow.mk f))).1
      (simplicialGeometricWeakEquivalences_opFunctor_map_of h),
    simplicialGeometricWeakEquivalences_opFunctor_map_of⟩

/-- A simplicial set is weakly contractible exactly when its opposite is. -/
theorem isWeaklyContractible_op_iff (X : SSet.{u}) :
    IsWeaklyContractible X.op ↔ IsWeaklyContractible X := by
  have e : stdSimplex.isTerminalObj₀.from X.op =
      opFunctor.map (stdSimplex.isTerminalObj₀.from X) ≫ (stdSimplex.opIso ⦋0⦌).hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [IsWeaklyContractible, IsWeaklyContractible, e,
    MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences,
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]

/-- The nerve of a category is weakly contractible exactly when the nerve of its opposite
is. -/
theorem isWeaklyContractible_nerve_op_iff (A : Type*) [Category* A] :
    IsWeaklyContractible (nerve Aᵒᵖ) ↔ IsWeaklyContractible (nerve A) :=
  (isWeaklyContractible_iff_of_iso (nerveOpIso A)).trans (isWeaklyContractible_op_iff _)

/-- The nerve of a category with a terminal object is weakly contractible. -/
theorem isWeaklyContractible_nerve_of_isTerminal {A : Type*} [Category* A] {c : A}
    (hc : IsTerminal c) : IsWeaklyContractible (nerve A) :=
  (isWeaklyContractible_nerve_op_iff A).1 (isWeaklyContractible_nerve_of_isInitial hc.op)

/-! ### The dual of Quillen's Theorem A -/

/-- The dual of HTT Corollary 4.1.3.3 (Quillen's Theorem A). For a functor `F : C ⥤ D` of
small categories, `N(F)` is a weak homotopy equivalence as soon as every comma category
`CostructuredArrow F d`, which stands for `C ×_D D_{/d}`, has a weakly contractible nerve.

It follows from Theorem A for `Fᵒᵖ`: the opposite of `CostructuredArrow F d` is
`StructuredArrow (op d) Fᵒᵖ`, the nerve of `Cᵒᵖ` is the opposite of the nerve of `C`, and
reversing simplices preserves and reflects weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow
    (F : C ⥤ D) (h : ∀ d : D, IsWeaklyContractible (nerve (CostructuredArrow F d))) :
    simplicialGeometricWeakEquivalences (nerveMap F) := by
  have hop : simplicialGeometricWeakEquivalences (nerveMap F.op) := by
    refine
      simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow
        F.op fun d ↦ ?_
    refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
        (costructuredArrowOpEquivalence F d.unop).functor)).1 ?_
    exact (isWeaklyContractible_nerve_op_iff _).2 (h d.unop)
  rw [← simplicialGeometricWeakEquivalences_opFunctor_map_iff,
    ← MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences
      (nerveOpIso C).hom, ← nerveMap_op_comp_nerveOpIso_hom,
    MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences]
  exact hop

/-! ### Grothendieck constructions -/

section GrothendieckMapComma

variable {J : Type u} [Category.{u} J]

/-- The arrow from `X` to the transport of its fibre along `b`, landing in the fibre. -/
private def transportHom {H : J ⥤ Cat.{u, u}} (X : Grothendieck H) {j : J} (b : X.base ⟶ j) :
    X ⟶ (Grothendieck.ι H j).obj ((H.map b).toFunctor.obj X.fiber) :=
  ⟨b, 𝟙 _⟩

private theorem ι_map_fiber {H : J ⥤ Cat.{u, u}} {j : J} {z z' : H.obj j} (f : z ⟶ z') :
    ((Grothendieck.ι H j).map f).fiber =
      eqToHom (by simp : (H.map (𝟙 j)).toFunctor.obj z = z) ≫ f :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A morphism into a fibre factors through the transport along its base. -/
private theorem transportHom_comp_ι_map {H : J ⥤ Cat.{u, u}} (X : Grothendieck H) {j : J}
    (b : X.base ⟶ j) {z : H.obj j} (f : (H.map b).toFunctor.obj X.fiber ⟶ z) :
    transportHom X b ≫ (Grothendieck.ι H j).map f = ⟨b, f⟩ := by
  apply Grothendieck.ext _ _ (Category.comp_id _)
  simp [transportHom, ι_map_fiber]

variable {F G : J ⥤ Cat.{u, u}} (η : F ⟶ G)

set_option backward.isDefEq.respectTransparency false in
private theorem map_map_ι_map {j : J} {x x' : F.obj j} (θ : x ⟶ x') :
    (Grothendieck.map η).map ((Grothendieck.ι F j).map θ) =
      (Grothendieck.ι G j).map ((η.app j).toFunctor.map θ) := by
  refine Grothendieck.ext _ _ ?_ ?_
  · rfl
  · simp [eqToHom_map, ι_map_fiber]
    rfl

private theorem naturality_obj {a j : J} (b : a ⟶ j) (x : F.obj a) :
    (η.app j).toFunctor.obj ((F.map b).toFunctor.obj x) =
      (G.map b).toFunctor.obj ((η.app a).toFunctor.obj x) :=
  Functor.congr_obj congr($(η.naturality b).toFunctor) x

set_option backward.isDefEq.respectTransparency false in
private theorem map_transportHom_comp_ι_map (X : Grothendieck F) {j : J} (b : X.base ⟶ j)
    {w : G.obj j} (f : (η.app j).toFunctor.obj ((F.map b).toFunctor.obj X.fiber) ⟶ w) :
    (Grothendieck.map η).map (transportHom X b) ≫ (Grothendieck.ι G j).map f =
      ⟨b, eqToHom (naturality_obj η b X.fiber).symm ≫ f⟩ := by
  apply Grothendieck.ext _ _ (Category.comp_id _)
  simp [transportHom, eqToHom_map, ι_map_fiber]

set_option backward.isDefEq.respectTransparency false in
private theorem cancel_map_transportHom (X : Grothendieck F) {j : J} (b : X.base ⟶ j)
    {w : G.obj j} {f f' : (η.app j).toFunctor.obj ((F.map b).toFunctor.obj X.fiber) ⟶ w}
    (h : (Grothendieck.map η).map (transportHom X b) ≫ (Grothendieck.ι G j).map f =
      (Grothendieck.map η).map (transportHom X b) ≫ (Grothendieck.ι G j).map f') : f = f' := by
  rw [map_transportHom_comp_ι_map, map_transportHom_comp_ι_map] at h
  have h' := Grothendieck.congr h
  simp only [eqToHom_refl, Category.id_comp] at h'
  exact (cancel_epi _).1 h'

set_option backward.isDefEq.respectTransparency false in
private theorem cancel_transportHom {H : J ⥤ Cat.{u, u}} (X : Grothendieck H) {j : J}
    (b : X.base ⟶ j) {z : H.obj j} {f f' : (H.map b).toFunctor.obj X.fiber ⟶ z}
    (h : transportHom X b ≫ (Grothendieck.ι H j).map f =
      transportHom X b ≫ (Grothendieck.ι H j).map f') : f = f' := by
  rw [transportHom_comp_ι_map, transportHom_comp_ι_map] at h
  exact (Grothendieck.congr h).trans (by simp)

variable (j : J) (y : G.obj j)

/-- The inclusion of the fibre comma category `F(j) ×_{G(j)} G(j)_{/y}` into the comma
category `∫F ×_{∫G} (∫G)_{/(j, y)}`. -/
@[expose, simps! obj_left obj_hom map_left]
def grothendieckMapFiberCommaInclusion : CostructuredArrow (η.app j).toFunctor y ⥤
    CostructuredArrow (Grothendieck.map η) ((Grothendieck.ι G j).obj y) where
  obj Z := CostructuredArrow.mk (Y := (Grothendieck.ι F j).obj Z.left)
    ((Grothendieck.ι G j).map Z.hom :
      (Grothendieck.map η).obj ((Grothendieck.ι F j).obj Z.left) ⟶ _)
  map θ := CostructuredArrow.homMk ((Grothendieck.ι F j).map θ.left) (by
    have h := congrArg (Grothendieck.ι G j).map (CostructuredArrow.w θ)
    rw [Functor.map_comp, ← map_map_ι_map] at h
    exact h)
  map_id Z := CostructuredArrow.hom_ext _ _ ((Grothendieck.ι F j).map_id _)
  map_comp θ θ' := CostructuredArrow.hom_ext _ _ ((Grothendieck.ι F j).map_comp _ _)

variable {η j y}

variable (X : CostructuredArrow (Grothendieck.map η) ((Grothendieck.ι G j).obj y))

/-- The base of the structure arrow of `X`. -/
private def homBase : X.left.base ⟶ j := X.hom.base

/-- The fibre of the structure arrow of `X`. -/
private def homFiber :
    (G.map (homBase X)).toFunctor.obj ((η.app X.left.base).toFunctor.obj X.left.fiber) ⟶ y :=
  X.hom.fiber

private theorem hom_eq : X.hom = ⟨homBase X, homFiber X⟩ := rfl

/-- The fibre part of the structure arrow of `X`, after transport to the fibre over `j`. -/
private def pushHom :
    (η.app j).toFunctor.obj ((F.map (homBase X)).toFunctor.obj X.left.fiber) ⟶ y :=
  eqToHom (naturality_obj η (homBase X) X.left.fiber) ≫ homFiber X

set_option backward.isDefEq.respectTransparency false in
private theorem map_transportHom_comp_pushHom :
    (Grothendieck.map η).map (transportHom X.left (homBase X)) ≫
      (Grothendieck.ι G j).map (pushHom X) = X.hom := by
  rw [map_transportHom_comp_ι_map, hom_eq X]
  congr 1
  simp [pushHom]

/-- The object `X` pushed into the fibre comma category. -/
private def pushObj : CostructuredArrow (η.app j).toFunctor y :=
  CostructuredArrow.mk (Y := (F.map (homBase X)).toFunctor.obj X.left.fiber) (pushHom X)

/-- The universal arrow from `X` to the fibre comma category. -/
private def pushUnit : X ⟶ (grothendieckMapFiberCommaInclusion η j y).obj (pushObj X) :=
  CostructuredArrow.homMk (transportHom X.left (homBase X))
    (map_transportHom_comp_pushHom X)

variable {X}

section Desc

variable (A : StructuredArrow X (grothendieckMapFiberCommaInclusion η j y))

/-- The map in `∫F` underlying `A`. -/
private def descHom : X.left ⟶ (Grothendieck.ι F j).obj A.right.left := A.hom.left

/-- The base of a map from `X` into the fibre comma category is the base of `X`. -/
private theorem descHom_base : (descHom A).base = homBase X := by
  have h := congrArg Grothendieck.Hom.base (CostructuredArrow.w A.hom)
  exact (Category.comp_id _).symm.trans h

/-- The fibre component of the map from the pushed object. -/
private def descFiber : (F.map (homBase X)).toFunctor.obj X.left.fiber ⟶ A.right.left :=
  eqToHom (congrArg (fun b ↦ (F.map b).toFunctor.obj X.left.fiber) (descHom_base A).symm) ≫
    (descHom A).fiber

set_option backward.isDefEq.respectTransparency false in
private theorem transportHom_comp_ι_map_descFiber :
    transportHom X.left (homBase X) ≫ (Grothendieck.ι F j).map (descFiber A) = descHom A := by
  rw [transportHom_comp_ι_map]
  exact Grothendieck.ext _ _ (descHom_base A).symm (by simp [descFiber])

set_option backward.isDefEq.respectTransparency false in
private theorem descFiber_w :
    (η.app j).toFunctor.map (descFiber A) ≫ A.right.hom = pushHom X := by
  apply cancel_map_transportHom η X.left (homBase X)
  have h₁ : (Grothendieck.map η).map (descHom A) ≫ (Grothendieck.ι G j).map A.right.hom =
      X.hom := CostructuredArrow.w A.hom
  rw [← transportHom_comp_ι_map_descFiber A, Functor.map_comp, Category.assoc,
    map_map_ι_map, ← Functor.map_comp] at h₁
  rw [h₁, map_transportHom_comp_pushHom]

/-- The map from the pushed object to `A`. -/
private def desc : StructuredArrow.mk (pushUnit X) ⟶ A :=
  StructuredArrow.homMk (CostructuredArrow.homMk (descFiber A) (descFiber_w A))
    (CostructuredArrow.hom_ext _ _ (transportHom_comp_ι_map_descFiber A))

private theorem eq_desc (m : StructuredArrow.mk (pushUnit X) ⟶ A) : m = desc A := by
  refine StructuredArrow.hom_ext _ _ (CostructuredArrow.hom_ext _ _ ?_)
  apply cancel_transportHom X.left (homBase X)
  refine Eq.trans ?_ (transportHom_comp_ι_map_descFiber A).symm
  exact congrArg CommaMorphism.left (StructuredArrow.w m)

end Desc

/-- The pushed object is initial among maps from `X` into the fibre comma category. -/
private def isInitialPushUnit : IsInitial (StructuredArrow.mk (pushUnit X)) :=
  IsInitial.ofUniqueHom (fun A ↦ desc A) (fun A m ↦ eq_desc A m)

end GrothendieckMapComma

variable {J : Type u} [Category.{u} J] {F G : J ⥤ Cat.{u, u}} (η : F ⟶ G)

/-- The nerve of the inclusion of a fibre comma category into the comma category of
`Grothendieck.map η` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_grothendieckMapFiberCommaInclusion
    (j : J) (y : G.obj j) :
    simplicialGeometricWeakEquivalences (nerveMap (grothendieckMapFiberCommaInclusion η j y)) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow _
    fun _ ↦ isWeaklyContractible_nerve_of_isInitial isInitialPushUnit

/-- Fibre criterion for Grothendieck constructions. Let `η : F ⟶ G` be a natural
transformation of functors `J ⥤ Cat`. If for every `j` and every object `y` of `G j` the
comma category `CostructuredArrow (η.app j) y` has a weakly contractible nerve, then the
nerve of `Grothendieck.map η : ∫F ⥤ ∫G` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap
    (h : ∀ (j : J) (y : G.obj j),
      IsWeaklyContractible (nerve (CostructuredArrow (η.app j).toFunctor y))) :
    simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.map η)) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow _
    fun d ↦ (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_grothendieckMapFiberCommaInclusion η
        d.base d.fiber)).1 (h d.base d.fiber)

/-- If each component of `η : F ⟶ G` has a right adjoint, then the nerve of
`Grothendieck.map η` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap_of_isLeftAdjoint
    [∀ j, (η.app j).toFunctor.IsLeftAdjoint] :
    simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.map η)) :=
  simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap η fun j y ↦
    isWeaklyContractible_nerve_of_isTerminal
      (mkTerminalOfRightAdjoint _ (Adjunction.ofIsLeftAdjoint (η.app j).toFunctor) y)

section GrothendieckForget

/-- The point, as a small category. -/
private abbrev pointCat : Cat.{u, u} :=
  Cat.of (Discrete PUnit.{u + 1})

/-- The transformation from `F` to the constant functor at the point. -/
private def grothendieckToPoint (F : J ⥤ Cat.{u, u}) : F ⟶ (Functor.const J).obj pointCat.{u} where
  app j := Cat.Hom.ofFunctor ((Functor.const (F.obj j)).obj ⟨PUnit.unit⟩)
  naturality _ _ _ := Cat.ext (Functor.punit_ext' _ _)

/-- Over the point, the comma category of a functor is the source category. -/
private theorem isEquivalence_costructuredArrowProj {C : Type u} [Category.{u} C]
    (P : C ⥤ Discrete PUnit.{u + 1}) (y : Discrete PUnit.{u + 1}) :
    (CostructuredArrow.proj P y).IsEquivalence where
  full := ⟨fun g ↦ ⟨CostructuredArrow.homMk g (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun c ↦ ⟨CostructuredArrow.mk (Y := c) (Discrete.eqToHom rfl), ⟨Iso.refl _⟩⟩⟩

/-- The projection of the Grothendieck construction of the constant functor at the point is an
equivalence. -/
private instance isEquivalence_forget_const_point :
    (Grothendieck.forget ((Functor.const J).obj pointCat.{u})).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ Grothendieck.ext _ _ h
    (Subsingleton.elim (α := (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ⟶ ⟨PUnit.unit⟩) _ _)⟩
  full := ⟨fun f ↦ ⟨⟨f, (Discrete.eqToHom rfl :
    (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) ⟶ ⟨PUnit.unit⟩)⟩, rfl⟩⟩
  essSurj := ⟨fun j ↦ ⟨⟨j, ⟨PUnit.unit⟩⟩, ⟨Iso.refl _⟩⟩⟩

/-- The projection of a Grothendieck construction whose fibres have weakly contractible nerves
is a weak homotopy equivalence on nerves.

This is the fibre-comma criterion `simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap`
for the transformation from `F` to the constant functor at the point: the fibre comma category
over the point is equivalent to the fibre, and the Grothendieck construction of the point is
equivalent to `J`. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget (F : J ⥤ Cat.{u, u})
    (h : ∀ j, IsWeaklyContractible (nerve (F.obj j))) :
    simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.forget F)) := by
  have hmap :
      simplicialGeometricWeakEquivalences (nerveMap (Grothendieck.map (grothendieckToPoint F))) :=
    simplicialGeometricWeakEquivalences_nerveMap_grothendieckMap _ fun j y ↦
      have := isEquivalence_costructuredArrowProj ((grothendieckToPoint F).app j).toFunctor y
      (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
          (CostructuredArrow.proj ((grothendieckToPoint F).app j).toFunctor y))).2 (h j)
  have hforget : simplicialGeometricWeakEquivalences
      (nerveMap (Grothendieck.forget ((Functor.const J).obj pointCat.{u}))) :=
    simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hmap hforget ⊢
  change IsIso (toKanHomotopyCategory.map
    (nerveMap (Grothendieck.map (grothendieckToPoint F)) ≫
      nerveMap (Grothendieck.forget ((Functor.const J).obj pointCat.{u}))))
  rw [Functor.map_comp]
  infer_instance

/-- The projection `Comma I G ⥤ J` is a weak homotopy equivalence on nerves if every
costructured arrow category `CostructuredArrow I (G j)` has a weakly contractible nerve. The
comma category is Mathlib's model of the Grothendieck construction of
`j ↦ CostructuredArrow I (G j)`, and its projection is the projection of that construction. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_commaSnd {𝒟 : Type*} [Category.{u} 𝒟]
    {C J : Type u} [Category.{u} C] [Category.{u} J] (I : C ⥤ 𝒟) (G : J ⥤ 𝒟)
    (h : ∀ j, IsWeaklyContractible (nerve (CostructuredArrow I (G.obj j)))) :
    simplicialGeometricWeakEquivalences (nerveMap (Comma.snd I G)) := by
  have hforget := simplicialGeometricWeakEquivalences_nerveMap_grothendieckForget
    (G ⋙ CostructuredArrow.functor I) h
  have hinv := simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
    (CostructuredArrow.grothendieckPrecompFunctorEquivalence I G).inverse
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hforget hinv ⊢
  change IsIso (toKanHomotopyCategory.map
    (nerveMap (CostructuredArrow.grothendieckPrecompFunctorEquivalence I G).inverse ≫
      nerveMap (Grothendieck.forget (G ⋙ CostructuredArrow.functor I))))
  rw [Functor.map_comp]
  infer_instance

end GrothendieckForget

end

end HigherToposTheory
