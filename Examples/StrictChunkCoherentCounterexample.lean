module

public import Examples.StrictChunkFolkModel
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors

/-!
# Literal coherent-nerve and Bergner counterexample for HTT Proposition 4.2.4.4 and Corollary A.3.4.14 (Hub #3400)

This module closes the [Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400)
counterexample to the printed arbitrary-index, arbitrary-chunk statements of
[HTT Proposition 4.2.4.4 (p. 258)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
and [HTT Corollary A.3.4.14 (p. 890)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908):

1. Over the folk simplicial model category `FolkCat.{u + 1}` (`StrictChunkFolkModel`) and the
   discrete single-object simplicial indexing category `discreteBC₂ := discreteSimplicialCategory (Cat.of BC₂.{u + 1})`,
   every hom object of `discreteBC₂` is constant (hence Kan), so the coherent nerve counit
   `bc₂Counit : coherentRealization.obj bc₂Shape ⟶ discreteBC₂` is a Bergner equivalence
   (`bc₂Counit_isGeometricEquivalence`). Strict enriched diagrams
   `EnrichedFunctorCategory SSet.{u + 1} discreteBC₂ FolkCat.{u + 1}` identify with strict `C₂`
   involutions (`bc₂EnrichedDiagramEquiv`).
2. `closureChunk.{u}` (the `Small.{u}` countable stage closure of `{seedW}` under all finite
   ambient and projective incoming/outgoing fans via `smallArities.{u}` from `StrictChunkArities`)
   and `allSmallUnequalChunk.{u}` both contain `seedW`, consist exclusively of bifibrant thin
   two-component groupoids with unequal component cardinalities (`UnequalChunkObj`), and are closed
   under both chunk factorization clauses in the ambient and projective folk model classes.
3. We construct in closed form an explicit coherent transposition diagram
   `coherentTransposition : SSet.uliftFunctor.obj (nerve BC₂) ⟶ enrichedNerve Q.FullSubcategory`
   (and its small-model version `coherentTranspositionSmall : nerve BC₂ ⟶ simplicialNerveFunctor.obj closureB`)
   by folding `seedTransposition` along the strictly increasing vertex list of each path in
   `SimplicialThickening`, using thinness of `seedW` to supply canonical higher natural
   isomorphisms in `Core (seedW ⥤ seedW)`.
4. Projecting via the canonical connected-components simplicial functor `pi0Enriched` into the
   discrete one-object monoid category `EndBool` (`Bool → Bool`), the coherent transposition
   diagram induces the fixed-point-free swap `(!·)` on `Bool`, whereas every strict `BC₂`-diagram
   valued in any `Q` satisfying `UnequalChunkObj` induces `id` on `Bool`.
5. **HTT Proposition 4.2.4.4 counterexample**: the literal restriction map
   `StrictSimplicialDiagrams.restriction discreteBC₂ P Q hPQ bc₂Counit` is neither essentially
   surjective (`not_isEssentiallySurjective_restriction`) nor a categorical equivalence
   (`not_isCategoricalEquivalence_restriction`), instantiated on both `closureChunk` and
   `allSmallUnequalChunk` (and for any `P` landing in `Q`, including projectively bifibrant
   diagrams).
6. **HTT Corollary A.3.4.14 counterexample**: in the Bergner localization `hCat_Δ` of
   `SmallSimplicialCategory.{u + 1}` at `SimplicialFunctor.IsGeometricEquivalence`, the localized
   evaluation map `localizedEvalClosure` at the terminal test `D_pt = discrete(PUnit)` is not
   surjective (`not_surjective_localizedEvalClosure`) and hence not bijective
   (`not_bijective_localizedEvalClosure`), and no strict `discreteBC₂`-diagram in `closureChunk`
   can descend the coherent transposition on `coherentRealization.obj bc₂Shape` up to projective
   weak equivalence (`no_strict_projective_descent`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory
open HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.Examples.UnequalComponents
open HigherToposTheory.Examples.UnequalComponents.Padding
open HigherToposTheory.Examples.UnequalComponents.Padding.FolkModel
open scoped Simplicial

namespace HigherToposTheory.Examples.UnequalComponents.Padding.Counterexample

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

/-! ### 1. Discrete `BC₂` index, counit Bergner equivalence, and unequal-component chunks -/

/-- The discrete single-object simplicial category `BC₂` in `SmallSimplicialCategory.{u + 1}`. -/
abbrev discreteBC₂ : SmallSimplicialCategory.{u + 1} :=
  discreteSimplicialCategory (Cat.of BC₂.{u + 1})

/-- Its coherent nerve `S = N(BC₂)` (isomorphic to the ordinary nerve `nerve BC₂`). -/
abbrev bc₂Shape : SSet.{u + 1} :=
  simplicialNerveFunctor.obj discreteBC₂.{u}

/-- The coherent nerve counit `u : C[N(BC₂)] ⟶ BC₂`. -/
abbrev bc₂Counit : coherentRealization.obj bc₂Shape.{u} ⟶ discreteBC₂.{u} :=
  coherentRealizationAdjunction.counit.app discreteBC₂.{u}

/-- Constant simplicial set `A` is isomorphic to the nerve of the discrete category `Discrete A`. -/
def constIsoNerveDiscrete (A : Type v) :
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A ≅ nerve (Discrete A) where
  hom :=
    { app n := ↾fun a ↦ (CategoryTheory.Functor.const (Fin (n.unop.len + 1))).obj (Discrete.mk a)
      naturality _ _ _ := rfl }
  inv :=
    { app n := ↾fun c ↦ (c.obj 0).as
      naturality n m θ := by
        apply ConcreteCategory.hom_ext
        intro c
        exact (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm }
  hom_inv_id := rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro c
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le k))))

/-- Transfer `KanComplex` across an isomorphism of simplicial sets. -/
theorem kanComplex_of_iso {X Y : SSet.{v}} (e : X ≅ Y) [X.KanComplex] : Y.KanComplex := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ e.inv)
  refine ⟨φ ≫ e.hom, fun j hj ↦ ?_⟩
  have h1 : stdSimplex.δ j ≫ φ = f j hj ≫ e.inv := by
    have hι := congrArg (fun g ↦ horn.ι (n := n) (i := i) j hj ≫ g) hφ
    simpa [Category.assoc] using hι.symm
  rw [← Category.assoc, h1, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Any constant simplicial set is a Kan complex. -/
theorem const_kanComplex (A : Type v) :
    SSet.KanComplex ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A) := by
  let _ : Groupoid (Discrete A) :=
    { inv := fun f ↦ eqToHom (Discrete.ext (Discrete.eq_of_hom f).symm)
      inv_comp := fun _ ↦ Subsingleton.elim _ _
      comp_inv := fun _ ↦ Subsingleton.elim _ _ }
  have _ : (nerve (Discrete A)).KanComplex := nerve_kanComplex (Discrete A)
  exact kanComplex_of_iso (constIsoNerveDiscrete A).symm

/-- Every hom simplicial set of a discrete simplicial category is a Kan complex. -/
theorem discreteSimplicialCategory_locallyKan (C : Type v) [SmallCategory C]
    (x y : discreteSimplicialCategory (Cat.of C)) :
    (x ⟶[SSet.{v}] y).KanComplex := by
  let e : (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj
      ((show C from x) ⟶ (show C from y)) ≅ (x ⟶[SSet.{v}] y) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun a ↦ by
      apply ConcreteCategory.hom_ext
      intro f
      exact (discreteSimplicialHom_restrict (C := Cat.of C) (x := x) (y := y) a f).symm)
  have _ : SSet.KanComplex ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj
      ((show C from x) ⟶ (show C from y))) := const_kanComplex _
  exact kanComplex_of_iso e

/-- The coherent nerve counit `C[N(BC₂)] ⟶ BC₂` is a Bergner equivalence (HTT Theorem 2.2.0.1). -/
theorem bc₂Counit_isGeometricEquivalence :
    SimplicialFunctor.IsGeometricEquivalence bc₂Counit.{u} := by
  have hKan : ∀ x y : discreteBC₂.{u}, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    discreteSimplicialCategory_locallyKan BC₂.{u + 1}
  exact @coherentNerveCounit_isGeometricEquivalence.{u + 1} discreteBC₂.{u} hKan

/-- Strict enriched `BC₂`-diagrams in `FolkCat` biject with categories carrying a strict `C₂`
involution (`StrictC₂Cat`). -/
def bc₂EnrichedDiagramEquiv :
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} ≃
      StrictC₂Cat.{u + 1} where
  toFun D :=
    let pt : discreteBC₂.{u} := PUnit.unit
    let X : FolkCat.{u + 1} := D.toEnrichedFunctor.obj pt
    let A : X.Carrier ⥤ X.Carrier :=
      (((D.toEnrichedFunctor.map pt pt).app (op ⦋0⦌) (ULift.up true)).obj 0).of
    { X := X
      A := A
      aa := by
        have hcomp := congr($(D.toEnrichedFunctor.map_comp pt pt pt).app (op ⦋0⦌)
          ((ULift.up true, ULift.up true) :
            ((pt ⟶[SSet.{u + 1}] pt) ⊗ (pt ⟶[SSet.{u + 1}] pt)) _⦋0⦌))
        have hid := congr($(D.toEnrichedFunctor.map_id pt).app (op ⦋0⦌) PUnit.unit)
        have hcomp' : (D.toEnrichedFunctor.map pt pt).app (op ⦋0⦌) (ULift.up false) =
            (eComp SSet.{u + 1} X X X).app (op ⦋0⦌)
              ((D.toEnrichedFunctor.map pt pt).app (op ⦋0⦌) (ULift.up true),
                (D.toEnrichedFunctor.map pt pt).app (op ⦋0⦌) (ULift.up true)) := hcomp
        have hid' : (D.toEnrichedFunctor.map pt pt).app (op ⦋0⦌) (ULift.up false) =
            (eId SSet.{u + 1} X).app (op ⦋0⦌) PUnit.unit := hid
        exact congrArg (fun c : ComposableArrows (Core (X.Carrier ⥤ X.Carrier)) 0 ↦ (c.obj 0).of)
          (hcomp'.symm.trans hid') }
  invFun S :=
    EnrichedFunctorCategory.of (ordinaryFunctorEnriched (bc₂DiagramEquiv.symm S))
  left_inv D := by
    refine EnrichedFunctor.ext SSet.{u + 1} (fun x ↦ by rcases x with ⟨⟩; rfl) (fun x y ↦ ?_)
    rcases x with ⟨⟩; rcases y with ⟨⟩
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro g
    let pt : discreteBC₂.{u} := PUnit.unit
    have hDeg : (D.map pt pt).app n g =
        (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.monotone.functor ⋙
          (D.map pt pt).app (op ⦋0⦌) g := by
      have hnat := (D.map pt pt).naturality_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op g
      have hrest := discreteSimplicialHom_restrict (C := Cat.of BC₂.{u + 1}) (x := pt) (y := pt)
        (SimplexCategory.const n.unop ⦋0⦌ 0).op g
      rw [hrest] at hnat
      exact hnat
    refine Eq.trans ?_ hDeg.symm
    rcases g with ⟨_ | _⟩
    · have hid := congr($(D.map_id pt).app (op ⦋0⦌) PUnit.unit)
      have h0 : (D.map pt pt).app (op ⦋0⦌) (ULift.up false) =
          (CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩ := hid
      rw [h0]
      rfl
    · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j _ ↦ ?_)
      apply Core.hom_ext
      change 𝟙 _ = (eqToHom _ ≫ ((D.map pt pt).app (op ⦋0⦌)
        (ULift.up true)).map (𝟙 (0 : Fin 1)) ≫ eqToHom _).iso.hom
      rw [((D.map pt pt).app (op ⦋0⦌) (ULift.up true)).map_id]
      simp
  right_inv S := by
    cases S
    rfl

/-- An object of `FolkCat.{u + 1}` belongs to the unequal-component thin-groupoid class if its
underlying category is a thin groupoid with two components of unequal object-set cardinalities. -/
def UnequalChunkObj (X : FolkCat.{u + 1}) : Prop :=
  ∃ (_ : Quiver.IsThin X.Carrier) (p : X.Carrier → Bool),
    Function.Surjective p ∧
    (∀ x y : X.Carrier, Nonempty (x ⟶ y) ↔ p x = p y) ∧
    Unequal p

/-- The countable chunk closure of `{seedW}` inside `FolkCat.{u + 1}`, closed under all finite
ambient and projective incoming/outgoing fans via the single fixed `smallArities.{u}`. -/
def closureChunk : ObjectProperty FolkCat.{u + 1} :=
  fun X ↦ ∃ idx : ClosureIndex.{u}, X = FolkCat.of (closureObj idx).Carrier

/-- The larger ambient class of all `Small.{u}` unequal-component thin groupoids in
`FolkCat.{u + 1}`. -/
def allSmallUnequalChunk : ObjectProperty FolkCat.{u + 1} :=
  fun X ↦ Small.{u} X.Carrier ∧ UnequalChunkObj X

theorem closureChunk_seedW : closureChunk.{u} (FolkCat.of SeedWCarrier.{u}) :=
  ⟨seedIndex.{u}, rfl⟩

theorem closureChunk_unequal {X : FolkCat.{u + 1}} (hX : closureChunk.{u} X) :
    UnequalChunkObj X := by
  rcases hX with ⟨idx, rfl⟩
  exact ⟨(closureObj idx).thin, (closureObj idx).p, (closureObj idx).surj,
    (closureObj idx).hc, (closureObj idx).unequal⟩

theorem closureChunk_le_allSmall : closureChunk.{u} ≤ allSmallUnequalChunk.{u} := by
  intro X hX
  rcases hX with ⟨idx, rfl⟩
  exact ⟨(closureObj idx).small, closureChunk_unequal ⟨idx, rfl⟩⟩

instance small_closureChunk : Small.{u + 1} closureChunk.{u}.FullSubcategory := by
  refine small_of_surjective
    (f := fun idx : ClosureIndex.{u} ↦
      (⟨FolkCat.of (closureObj idx).Carrier, ⟨idx, rfl⟩⟩ : closureChunk.{u}.FullSubcategory)) ?_
  rintro ⟨X, idx, rfl⟩
  exact ⟨idx, rfl⟩

theorem allSmallUnequalChunk_seedW : allSmallUnequalChunk.{u} (FolkCat.of SeedWCarrier.{u}) :=
  closureChunk_le_allSmall _ closureChunk_seedW

/-! ### 2. Connected-components functor into the discrete one-object monoid `EndBool` -/

/-- Single-object monoid category whose morphisms are functions `Bool → Bool` (covariant
composition `f ≫ g = g ∘ f`). Defined as a distinct type from `BC₂` so their `SmallCategory`
instances do not collide. -/
structure EndBool : Type v where

abbrev EndBool.pt : EndBool.{v} := EndBool.mk

instance endBoolCategory : SmallCategory EndBool.{v} where
  Hom _ _ := ULift.{v} (Bool → Bool)
  id _ := ⟨_root_.id⟩
  comp f g := ⟨g.down ∘ f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Discrete simplicial category on `EndBool`. -/
abbrev discreteEndBool : SmallSimplicialCategory.{v} :=
  discreteSimplicialCategory (Cat.of EndBool.{v})

/-- Connected components of a small category as the quotient by existence of morphisms. -/
def CatComponents (X : Type v) [SmallCategory X] : Type v :=
  Quot (fun a b : X ↦ Nonempty (a ⟶ b))

def catComponentsMap {X Y : Type v} [SmallCategory X] [SmallCategory Y] (F : X ⥤ Y) :
    CatComponents X → CatComponents Y :=
  Quot.lift (fun x ↦ Quot.mk _ (F.obj x)) (fun _ _ ⟨f⟩ ↦ Quot.sound ⟨F.map f⟩)

theorem catComponentsMap_id (X : Type v) [SmallCategory X] :
    catComponentsMap (𝟭 X) = _root_.id := by
  funext c
  induction c using Quot.ind with
  | _ x => rfl

theorem catComponentsMap_comp {X Y Z : Type v} [SmallCategory X] [SmallCategory Y]
    [SmallCategory Z] (F : X ⥤ Y) (G : Y ⥤ Z) :
    catComponentsMap (F ⋙ G) = catComponentsMap G ∘ catComponentsMap F := by
  funext c
  induction c using Quot.ind with
  | _ x => rfl

theorem catComponentsMap_eq_of_natIso {X Y : Type v} [SmallCategory X] [SmallCategory Y]
    {F G : X ⥤ Y} (e : F ≅ G) :
    catComponentsMap F = catComponentsMap G := by
  funext c
  induction c using Quot.ind with
  | _ x => exact Quot.sound ⟨e.hom.app x⟩

/-- Any unequal-component thin groupoid has a chosen bijection `CatComponents X ≃ Bool`. -/
def unequalCompEquiv {X : FolkCat.{u + 1}} (hX : UnequalChunkObj X) :
    CatComponents X.Carrier ≃ Bool := by
  let p : X.Carrier → Bool := hX.choose_spec.choose
  have hsurj : Function.Surjective p := hX.choose_spec.choose_spec.1
  have hc : ∀ x y : X.Carrier, Nonempty (x ⟶ y) ↔ p x = p y := hX.choose_spec.choose_spec.2.1
  let toBool : CatComponents X.Carrier → Bool :=
    Quot.lift p (fun x y h ↦ (hc x y).mp h)
  let ofBool : Bool → CatComponents X.Carrier :=
    fun b ↦ Quot.mk _ (hsurj b).choose
  refine ⟨toBool, ofBool, fun c ↦ ?_, fun b ↦ (hsurj b).choose_spec⟩
  induction c using Quot.ind with
  | _ x => exact Quot.sound ((hc (hsurj (p x)).choose x).mpr (hsurj (p x)).choose_spec)

/-- Induced `Bool → Bool` component action of any functor between unequal-component objects. -/
def boolAction {X Y : FolkCat.{u + 1}} (hX : UnequalChunkObj X) (hY : UnequalChunkObj Y)
    (F : X.Carrier ⥤ Y.Carrier) : Bool → Bool :=
  unequalCompEquiv hY ∘ catComponentsMap F ∘ (unequalCompEquiv hX).symm

theorem boolAction_id {X : FolkCat.{u + 1}} (hX : UnequalChunkObj X) :
    boolAction hX hX (𝟭 X.Carrier) = id := by
  funext b
  simp [boolAction, catComponentsMap_id]

theorem boolAction_comp {X Y Z : FolkCat.{u + 1}}
    (hX : UnequalChunkObj X) (hY : UnequalChunkObj Y) (hZ : UnequalChunkObj Z)
    (F : X.Carrier ⥤ Y.Carrier) (G : Y.Carrier ⥤ Z.Carrier) :
    boolAction hX hZ (F ⋙ G) = boolAction hY hZ G ∘ boolAction hX hY F := by
  funext b
  simp [boolAction, catComponentsMap_comp]

theorem boolAction_eq_of_natIso {X Y : FolkCat.{u + 1}}
    (hX : UnequalChunkObj X) (hY : UnequalChunkObj Y) {F G : X.Carrier ⥤ Y.Carrier}
    (e : F ≅ G) :
    boolAction hX hY F = boolAction hX hY G := by
  unfold boolAction
  rw [catComponentsMap_eq_of_natIso e]

/-- Every bijection `e : Bool ≃ Bool` commutes with negation `(!·)`, so any fixed-point-free
endomorphism on a 2-element set conjugates to `(!·)`. -/
theorem bool_eq_not_of_no_fixed {f : Bool → Bool} (hf : ∀ b, f b ≠ b) : f = (!·) := by
  funext b
  cases b <;> cases h : f _ <;> simp_all

/-- Every strict `C₂` involution on an unequal-component thin groupoid induces the identity on
`Bool` components. -/
theorem boolAction_strictInvolution_eq_id {X : FolkCat.{u + 1}} (hX : UnequalChunkObj X)
    (A : X.Carrier ⥤ X.Carrier) (aa : A ⋙ A = 𝟭 X.Carrier) :
    boolAction hX hX A = id := by
  let p : X.Carrier → Bool := hX.choose_spec.choose
  have hsurj : Function.Surjective p := hX.choose_spec.choose_spec.1
  have hc : ∀ x y : X.Carrier, Nonempty (x ⟶ y) ↔ p x = p y := hX.choose_spec.choose_spec.2.1
  have hun : Unequal p := hX.choose_spec.choose_spec.2.2
  have hfix : ∀ x : X.Carrier, p (A.obj x) = p x :=
    involution_preserves_component hun
      (fun x y h ↦ (hc (A.obj x) (A.obj y)).mp ⟨A.map ((hc x y).mpr h).some⟩)
      (fun x ↦ CategoryTheory.Functor.congr_obj aa x)
  funext b
  have h0 : catComponentsMap A ((unequalCompEquiv hX).symm b) = (unequalCompEquiv hX).symm b := by
    let x := (hsurj b).choose
    change Quot.mk _ (A.obj x) = Quot.mk _ x
    exact Quot.sound ((hc (A.obj x) x).mpr (hfix x))
  simp [boolAction, h0]

/-- Canonical simplicial functor `pi0Enriched : Q.FullSubcategory ⟶ discreteEndBool.{u + 1}` for
any property `Q` of unequal-component objects in `FolkCat.{u + 1}`. -/
def pi0Enriched (Q : ObjectProperty FolkCat.{u + 1})
    (hQ : ∀ X, Q X → UnequalChunkObj X) :
    EnrichedFunctor SSet.{u + 1} Q.FullSubcategory discreteEndBool.{u + 1} where
  obj _ := EndBool.pt
  map X Y :=
    { app _ := ↾fun α ↦ ULift.up (boolAction (hQ X.obj X.property) (hQ Y.obj Y.property) (α.obj 0).of)
      naturality n m θ := by
        apply ConcreteCategory.hom_ext
        intro α
        let k : Fin (n.unop.len + 1) := θ.unop.toOrderHom 0
        have hIso : (α.obj 0).of ≅ (α.obj k).of := (α.map (homOfLE (Fin.zero_le k))).iso
        exact congrArg ULift.up (boolAction_eq_of_natIso _ _ hIso).symm }
  map_id X := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact congrArg ULift.up (boolAction_id (hQ X.obj X.property))
  map_comp X Y Z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨α, β⟩
    exact congrArg ULift.up
      (boolAction_comp (hQ X.obj X.property) (hQ Y.obj Y.property) (hQ Z.obj Z.property)
        (α.obj 0).of (β.obj 0).of)

/-- Induced map on coherent nerves `enrichedNerve Q.FullSubcategory ⟶ nerve EndBool.{u + 2}`
in `SSet.{u + 2}`. -/
def pi0Nerve (Q : ObjectProperty FolkCat.{u + 1})
    (hQ : ∀ X, Q X → UnequalChunkObj X) :
    enrichedNerve Q.FullSubcategory ⟶ nerve EndBool.{u + 2} where
  app n := ↾fun σ ↦
    { obj _ := EndBool.pt
      map {i j} h :=
        let p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j) :=
          SimplicialThickening.Path.Icc (show ULift.up i ≤ ULift.up j from leOfHom h)
        let F := (((σ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p)).obj 0).of
        ULift.up (boolAction (hQ (σ.obj ⟨⟨i⟩⟩).obj (σ.obj ⟨⟨i⟩⟩).property)
          (hQ (σ.obj ⟨⟨j⟩⟩).obj (σ.obj ⟨⟨j⟩⟩).property) F)
      map_id i := by
        have hid := congr($(σ.map_id ⟨⟨i⟩⟩).app (op ⦋0⦌) PUnit.unit)
        have hEq : SimplicialThickening.Path.Icc (le_refl (ULift.up.{u + 1} i)) =
            𝟙 (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u + 1} (Fin (n.unop.len + 1)))) := by
          apply SimplicialThickening.Path.ext
          rw [SimplicialThickening.Path.Icc_I, SimplicialThickening.id_I]
          exact Set.Icc_self _
        have hF : (((σ.map ⟨⟨i⟩⟩ ⟨⟨i⟩⟩).app (op ⦋0⦌)
            (nerveEquiv.symm (SimplicialThickening.Path.Icc (le_refl (ULift.up.{u + 1} i))))).obj 0).of =
            𝟭 (σ.obj ⟨⟨i⟩⟩).obj.Carrier := by
          rw [hEq]
          exact congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) hid
        change ULift.up (boolAction _ _ _) = ULift.up _root_.id
        rw [hF, boolAction_id]
      map_comp {i j k} f g := by
        let vi : SimplicialThickening (ULift.{u + 1} (Fin (n.unop.len + 1))) := ⟨⟨i⟩⟩
        let vj : SimplicialThickening (ULift.{u + 1} (Fin (n.unop.len + 1))) := ⟨⟨j⟩⟩
        let vk : SimplicialThickening (ULift.{u + 1} (Fin (n.unop.len + 1))) := ⟨⟨k⟩⟩
        let p₁ : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j) :=
          SimplicialThickening.Path.Icc (show ULift.up i ≤ ULift.up j from leOfHom f)
        let p₂ : SimplicialThickening.Path (ULift.up.{u + 1} j) (ULift.up.{u + 1} k) :=
          SimplicialThickening.Path.Icc (show ULift.up j ≤ ULift.up k from leOfHom g)
        have hcomp := congr($(σ.map_comp vi vj vk).app (op ⦋0⦌)
          ((nerveEquiv.symm p₁, nerveEquiv.symm p₂) :
            ((vi ⟶[SSet.{u + 1}] vj) ⊗ (vj ⟶[SSet.{u + 1}] vk)) _⦋0⦌))
        have hUnion : p₁.I ∪ p₂.I =
            (SimplicialThickening.Path.Icc (show ULift.up.{u + 1} i ≤ ULift.up.{u + 1} k from
              (leOfHom f).trans (leOfHom g))).I := by
          simp only [p₁, p₂, SimplicialThickening.Path.Icc_I]
          exact Set.Icc_union_Icc_eq_Icc (show ULift.up i ≤ ULift.up j from leOfHom f)
            (show ULift.up j ≤ ULift.up k from leOfHom g)
        have hPath : (p₁ ≫ p₂ : vi ⟶ vk) =
            SimplicialThickening.Path.Icc (show ULift.up.{u + 1} i ≤ ULift.up.{u + 1} k from
              (leOfHom f).trans (leOfHom g)) :=
          SimplicialThickening.Path.ext hUnion
        have hF := congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) hcomp
        change (((σ.map vi vk).app (op ⦋0⦌) (nerveEquiv.symm (p₁ ≫ p₂ : vi ⟶ vk))).obj 0).of =
          ((((σ.map vi vj).app (op ⦋0⦌) (nerveEquiv.symm p₁)).obj 0).of ⋙
            (((σ.map vj vk).app (op ⦋0⦌) (nerveEquiv.symm p₂)).obj 0).of) at hF
        rw [hPath] at hF
        change ULift.up (boolAction _ _ _) = ULift.up (_ ∘ _)
        rw [hF, boolAction_comp] }
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro σ
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j h ↦ ?_)
    let i' : Fin (n.unop.len + 1) := θ.unop.toOrderHom i
    let j' : Fin (n.unop.len + 1) := θ.unop.toOrderHom j
    let p₁ : SimplicialThickening.Path (ULift.up.{u + 1} i') (ULift.up.{u + 1} j') :=
      (SimplicialThickening.functorMap θ.unop.toOrderHom.uliftMap ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).obj
        (SimplicialThickening.Path.Icc (show ULift.up i ≤ ULift.up j from leOfHom h))
    let p₂ : SimplicialThickening.Path (ULift.up.{u + 1} i') (ULift.up.{u + 1} j') :=
      SimplicialThickening.Path.Icc (show ULift.up.{u + 1} i' ≤ ULift.up.{u + 1} j' from
        θ.unop.toOrderHom.monotone (leOfHom h))
    have hSub : p₁.I ⊆ p₂.I := by
      rintro t ⟨s, hs, rfl⟩
      rw [SimplicialThickening.Path.Icc_I] at hs
      rw [SimplicialThickening.Path.Icc_I]
      exact ⟨θ.unop.toOrderHom.monotone hs.1, θ.unop.toOrderHom.monotone hs.2⟩
    let edge : ComposableArrows (Core _) 1 :=
      (σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE (X := Set _) hSub) : p₁ ⟶ p₂))
    have hIso : (edge.obj 0).of ≅ (edge.obj 1).of := (edge.map (homOfLE (Fin.zero_le 1))).iso
    have h0 : (edge.obj 0).of =
        (((σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p₁)).obj 0).of := by
      have hnat := congr($((σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE (X := Set _) hSub) : p₁ ⟶ p₂)))
      exact (congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) hnat).symm
    have h1 : (edge.obj 1).of =
        (((σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p₂)).obj 0).of := by
      have hnat := congr($((σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE (X := Set _) hSub) : p₁ ⟶ p₂)))
      exact (congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) hnat).symm
    have hAct : boolAction (hQ (σ.obj ⟨⟨i'⟩⟩).obj (σ.obj ⟨⟨i'⟩⟩).property)
          (hQ (σ.obj ⟨⟨j'⟩⟩).obj (σ.obj ⟨⟨j'⟩⟩).property) (edge.obj 0).of =
        boolAction (hQ (σ.obj ⟨⟨i'⟩⟩).obj (σ.obj ⟨⟨i'⟩⟩).property)
          (hQ (σ.obj ⟨⟨j'⟩⟩).obj (σ.obj ⟨⟨j'⟩⟩).property) (edge.obj 1).of :=
      boolAction_eq_of_natIso _ _ hIso
    rw [h0, h1] at hAct
    have hEq : ULift.up.{u + 2} (boolAction (hQ (σ.obj ⟨⟨i'⟩⟩).obj (σ.obj ⟨⟨i'⟩⟩).property)
          (hQ (σ.obj ⟨⟨j'⟩⟩).obj (σ.obj ⟨⟨j'⟩⟩).property)
          ((((σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p₁)).obj 0).of)) =
        ULift.up.{u + 2} (boolAction (hQ (σ.obj ⟨⟨i'⟩⟩).obj (σ.obj ⟨⟨i'⟩⟩).property)
          (hQ (σ.obj ⟨⟨j'⟩⟩).obj (σ.obj ⟨⟨j'⟩⟩).property)
          ((((σ.map ⟨⟨i'⟩⟩ ⟨⟨j'⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p₂)).obj 0).of)) :=
      congrArg ULift.up hAct
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hEq

/-! ### 3. Closed-form coherent transposition diagram `nerve BC₂ ⟶ enrichedNerve Q` -/

/-- Lifted component-swapping equivalence functor on `SeedWCarrier.{u}` (`ULift W`). -/
def seedTransposition : SeedWCarrier.{u} ⥤ SeedWCarrier.{u} where
  obj x := ⟨transposition.functor.obj x.down⟩
  map f := ⟨transposition.functor.map f.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem seedTransposition_component (x : SeedWCarrier.{u}) :
    component (seedTransposition.obj x).down = !(component x.down) := by
  cases x with | up w =>
  cases w with
  | single => rfl
  | pair b => rfl

/-- Step functor associated to an element of `Bool`: `false ↦ 𝟭`, `true ↦ seedTransposition`. -/
def stepFunctor (b : Bool) : SeedWCarrier.{u} ⥤ SeedWCarrier.{u} :=
  Bool.rec (𝟭 SeedWCarrier.{u}) seedTransposition.{u} b

theorem stepFunctor_component (b : Bool) (x : SeedWCarrier.{u}) :
    component ((stepFunctor b).obj x).down = xor b (component x.down) := by
  cases b
  · exact (Bool.false_xor _).symm
  · exact (seedTransposition_component x).trans (Bool.true_xor _).symm

/-- Fold a step function along a list of vertices. -/
def foldSteps {α : Type*} (step : α → α → (SeedWCarrier.{u} ⥤ SeedWCarrier.{u})) :
    List α → (SeedWCarrier.{u} ⥤ SeedWCarrier.{u}) :=
  fun l ↦ match l with
  | [] => 𝟭 SeedWCarrier.{u}
  | [_] => 𝟭 SeedWCarrier.{u}
  | a :: b :: rest => step a b ⋙ foldSteps step (b :: rest)

theorem foldSteps_append_cons {α : Type*}
    (step : α → α → (SeedWCarrier.{u} ⥤ SeedWCarrier.{u})) :
    ∀ (l₁ : List α) (j : α) (l₂ : List α),
      foldSteps step (l₁ ++ j :: l₂) = foldSteps step (l₁ ++ [j]) ⋙ foldSteps step (j :: l₂) := by
  intro l₁ j l₂
  induction l₁ with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' =>
      change step a b ⋙ foldSteps step ((b :: r') ++ j :: l₂) =
        (step a b ⋙ foldSteps step ((b :: r') ++ [j])) ⋙ foldSteps step (j :: l₂)
      rw [ih]
      rfl

theorem foldSteps_map {α β : Type*} (g : α → β)
    (step : β → β → (SeedWCarrier.{u} ⥤ SeedWCarrier.{u})) :
    ∀ l : List α, foldSteps (fun a b ↦ step (g a) (g b)) l = foldSteps step (l.map g) := by
  intro l
  induction l with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' =>
      change step (g a) (g b) ⋙ foldSteps (fun x y ↦ step (g x) (g y)) (b :: r') =
        step (g a) (g b) ⋙ foldSteps step (g b :: r'.map g)
      rw [ih]
      rfl

/-- Remove consecutive duplicate elements from a list. -/
def dedupAdj {α : Type*} [DecidableEq α] : List α → List α :=
  fun l ↦ match l with
  | [] => []
  | [a] => [a]
  | a :: b :: r => if a = b then dedupAdj (b :: r) else a :: dedupAdj (b :: r)

theorem foldSteps_dedupAdj {α : Type*} [DecidableEq α]
    (step : α → α → (SeedWCarrier.{u} ⥤ SeedWCarrier.{u}))
    (hdiag : ∀ a, step a a = 𝟭 SeedWCarrier.{u}) :
    ∀ l : List α, foldSteps step (dedupAdj l) = foldSteps step l := by
  intro l
  induction l with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' =>
      unfold dedupAdj
      split
      · rename_i hab
        subst hab
        change foldSteps step (dedupAdj (a :: r')) = step a a ⋙ foldSteps step (a :: r')
        rw [hdiag a, ih]
        rfl
      · rename_i hab
        cases hr : dedupAdj (b :: r') with
        | nil =>
          exfalso
          clear hdiag hab ih
          induction r' generalizing b with
          | nil => cases hr
          | cons c t ih' =>
            unfold dedupAdj at hr
            split at hr
            · exact ih' c hr
            · cases hr
        | cons c t =>
          have hhead : c = b := by
            clear hdiag hab ih
            induction r' generalizing b c t with
            | nil =>
              simp [dedupAdj] at hr
              exact hr.1.symm
            | cons d r'' ih' =>
              unfold dedupAdj at hr
              split at hr
              · rename_i hbd
                rw [← hbd] at hr
                exact ih' b c t hr
              · cases hr
                rfl
          rw [hhead] at hr ⊢
          rw [hr] at ih
          change step a b ⋙ foldSteps step (b :: t) = step a b ⋙ foldSteps step (b :: r')
          rw [ih]

theorem mem_dedupAdj {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ dedupAdj l ↔ x ∈ l := by
  intro l x
  induction l with
  | nil => exact Iff.rfl
  | cons a r ih =>
    cases r with
    | nil => exact Iff.rfl
    | cons b r' =>
      unfold dedupAdj
      split
      · rename_i hab
        subst hab
        rw [ih]
        simp [List.mem_cons]
      · simp [List.mem_cons, ih]

theorem pairwise_lt_dedupAdj {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → (dedupAdj l).Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    cases r with
    | nil => exact List.pairwise_singleton _ _
    | cons b r' =>
      obtain ⟨hab, hbr⟩ := List.pairwise_cons.mp h
      have ih' := ih hbr
      unfold dedupAdj
      split
      · exact ih'
      · rename_i hne
        refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih'⟩
        rw [mem_dedupAdj] at hx
        have hlt_ab : a < b := lt_of_le_of_ne (hab b (List.mem_cons_self ..)) hne
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hlt_ab
        · exact lt_of_lt_of_le hlt_ab ((List.pairwise_cons.mp hbr).1 x hxr)

theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((hmem b).mpr (List.mem_cons_self ..)))
  | cons a r₁ ih =>
    intro l₂ h₁ h₂ hmem
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil ((hmem a).mp (List.mem_cons_self ..)))
    | cons b r₂ =>
      obtain ⟨ha, hr₁⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, hr₂⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have ha2 : a = b ∨ a ∈ r₂ := List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..))
        have hb1 : b = a ∨ b ∈ r₁ := List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..))
        rcases ha2 with rfl | har₂
        · rfl
        · rcases hb1 with rfl | hbr₁
          · rfl
          · exact False.elim (lt_asymm (hb a har₂) (ha b hbr₁))
      subst hab
      refine congrArg (a :: ·) (ih hr₁ hr₂ fun x ↦ ?_)
      constructor
      · intro hx
        have hne : x ≠ a := ne_of_gt (ha x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := ne_of_gt (hb x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

/-- The strictly increasing list of vertices in a path `p : Path (ULift.up i) (ULift.up j)`. -/
def pathPts {n : ℕ} {i j : Fin (n + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j)) : List (Fin (n + 1)) :=
  open Classical in
  (List.finRange (n + 1)).filter (fun k ↦ decide (ULift.up.{u + 1} k ∈ p.I))

theorem mem_pathPts {n : ℕ} {i j : Fin (n + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j)) (k : Fin (n + 1)) :
    k ∈ pathPts p ↔ ULift.up.{u + 1} k ∈ p.I := by
  open Classical in
  simp [pathPts, List.mem_finRange]

theorem pairwise_lt_pathPts {n : ℕ} {i j : Fin (n + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j)) :
    (pathPts p).Pairwise (· < ·) := by
  open Classical in
  exact (List.pairwise_lt_finRange (n + 1)).filter _

/-- Extract the underlying `Bool` from a morphism in `BC₂`. -/
abbrev bc₂Bool {x y : BC₂.{v}} (f : x ⟶ y) : Bool := (show ULift.{v} Bool from f).down

/-- The nontrivial generator `true` of `BC₂`. -/
abbrev bc₂True : (PUnit.unit : BC₂.{v}) ⟶ PUnit.unit := ULift.up true

/-- Construct a morphism in `EndBool` from a function `Bool → Bool`. -/
abbrev endBoolHom (f : Bool → Bool) : (EndBool.pt : EndBool.{v}) ⟶ EndBool.pt := ULift.up f

/-- Step function for a composable chain `c : ComposableArrows BC₂ n`. -/
def chainStep {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) (a b : Fin (n + 1)) :
    SeedWCarrier.{u} ⥤ SeedWCarrier.{u} :=
  if h : a ≤ b then stepFunctor (bc₂Bool (c.map (homOfLE h))) else 𝟭 SeedWCarrier.{u}

theorem chainStep_diag {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) (a : Fin (n + 1)) :
    chainStep c a a = 𝟭 SeedWCarrier.{u} := by
  unfold chainStep
  rw [dite_eq_left (le_refl a)]
  have hid : c.map (homOfLE (le_refl a)) = 𝟙 (c.obj a) := c.map_id a
  change stepFunctor (bc₂Bool (c.map (homOfLE (le_refl a)))) = 𝟭 SeedWCarrier.{u}
  rw [hid]
  rfl

/-- Explicit closed-form functor `SeedWCarrier ⥤ SeedWCarrier` attached to a path in
`SimplicialThickening (ULift (Fin (n + 1)))` over a simplex `c` of `nerve BC₂`. -/
def pathFunctor {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) {i j : Fin (n + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j)) :
    SeedWCarrier.{u} ⥤ SeedWCarrier.{u} :=
  foldSteps (chainStep c) (pathPts p)

theorem pathFunctor_id {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) (i : Fin (n + 1)) :
    pathFunctor c (𝟙 (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u + 1} (Fin (n + 1))))) =
      𝟭 SeedWCarrier.{u} := by
  have hpts : pathPts (𝟙 (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u + 1} (Fin (n + 1))))) = [i] := by
    apply eq_of_pairwise_lt_of_mem_iff (pairwise_lt_pathPts _) (List.pairwise_singleton _ _)
    intro k
    rw [mem_pathPts, List.mem_singleton]
    change ULift.up.{u + 1} k ∈ ({ULift.up.{u + 1} i} : Set _) ↔ k = i
    simp
  unfold pathFunctor
  rw [hpts]
  rfl

theorem pathFunctor_comp {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) {i j k : Fin (n + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j))
    (q : SimplicialThickening.Path (ULift.up.{u + 1} j) (ULift.up.{u + 1} k)) :
    pathFunctor c (p ≫ q : (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u + 1} (Fin (n + 1)))) ⟶ ⟨⟨k⟩⟩) =
      pathFunctor c p ⋙ pathFunctor c q := by
  let l₁ := (pathPts p).filter (fun x ↦ decide (x < j))
  let l₂ := (pathPts q).filter (fun x ↦ decide (j < x))
  have hl₁_lt : ∀ x ∈ l₁, x < j := fun x hx ↦ by
    simpa [l₁] using (List.mem_filter.mp hx).2
  have hl₂_gt : ∀ x ∈ l₂, j < x := fun x hx ↦ by
    simpa [l₂] using (List.mem_filter.mp hx).2
  have hp_eq : pathPts p = l₁ ++ [j] := by
    apply eq_of_pairwise_lt_of_mem_iff (pairwise_lt_pathPts p)
    · rw [List.pairwise_append]
      exact ⟨(pairwise_lt_pathPts p).filter _, List.pairwise_singleton _ _,
        fun x hx y hy ↦ by rw [List.mem_singleton.mp hy]; exact hl₁_lt x hx⟩
    · intro x
      rw [mem_pathPts, List.mem_append, List.mem_singleton, List.mem_filter, mem_pathPts]
      simp only [decide_eq_true_eq]
      constructor
      · intro hx
        rcases lt_or_eq_of_le (p.le_right ⟨x⟩ hx) with hlt | heq
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr (ULift.up_injective heq)
      · rintro (⟨hx, _⟩ | rfl)
        · exact hx
        · exact p.right
  have hq_eq : pathPts q = j :: l₂ := by
    apply eq_of_pairwise_lt_of_mem_iff (pairwise_lt_pathPts q)
    · exact List.pairwise_cons.mpr ⟨hl₂_gt, (pairwise_lt_pathPts q).filter _⟩
    · intro x
      rw [mem_pathPts, List.mem_cons, List.mem_filter, mem_pathPts]
      simp only [decide_eq_true_eq]
      constructor
      · intro hx
        rcases lt_or_eq_of_le (q.left_le ⟨x⟩ hx) with hlt | heq
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl (ULift.up_injective heq.symm)
      · rintro (rfl | ⟨hx, _⟩)
        · exact q.left
        · exact hx
  have hpq_eq : pathPts (p ≫ q : (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u + 1} (Fin (n + 1)))) ⟶ ⟨⟨k⟩⟩) =
      l₁ ++ j :: l₂ := by
    apply eq_of_pairwise_lt_of_mem_iff (pairwise_lt_pathPts _)
    · rw [List.pairwise_append]
      refine ⟨(pairwise_lt_pathPts p).filter _,
        List.pairwise_cons.mpr ⟨hl₂_gt, (pairwise_lt_pathPts q).filter _⟩, fun x hx y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy₂
      · exact hl₁_lt x hx
      · exact lt_trans (hl₁_lt x hx) (hl₂_gt y hy₂)
    · intro x
      rw [mem_pathPts, List.mem_append, List.mem_cons, List.mem_filter, List.mem_filter,
        mem_pathPts, mem_pathPts]
      simp only [decide_eq_true_eq]
      change ULift.up.{u + 1} x ∈ p.I ∪ q.I ↔ _
      constructor
      · rintro (hx | hx)
        · rcases lt_or_eq_of_le (p.le_right ⟨x⟩ hx) with hlt | heq
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr (Or.inl (ULift.up_injective heq))
        · rcases lt_or_eq_of_le (q.left_le ⟨x⟩ hx) with hlt | heq
          · exact Or.inr (Or.inr ⟨hx, hlt⟩)
          · exact Or.inr (Or.inl (ULift.up_injective heq.symm))
      · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
        · exact Or.inl hx
        · exact Or.inl p.right
        · exact Or.inr hx
  unfold pathFunctor
  rw [hpq_eq, hp_eq, hq_eq]
  exact foldSteps_append_cons (chainStep c) l₁ j l₂

theorem pathFunctor_natural {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (c : ComposableArrows BC₂.{u + 1} n)
    {i j : Fin (m + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j)) :
    pathFunctor ((nerve BC₂.{u + 1}).map θ.op c) p =
      pathFunctor c ((SimplicialThickening.functorMap θ.toOrderHom.uliftMap ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).obj p) := by
  have hstep : chainStep ((nerve BC₂.{u + 1}).map θ.op c) =
      fun a b ↦ chainStep c (θ.toOrderHom a) (θ.toOrderHom b) := by
    funext a b
    unfold chainStep
    by_cases h : a ≤ b
    · rw [dite_eq_left h, dite_eq_left (θ.toOrderHom.monotone h)]
      rfl
    · rw [dite_eq_right h]
      by_cases h' : θ.toOrderHom a ≤ θ.toOrderHom b
      · have heq : θ.toOrderHom a = θ.toOrderHom b :=
          le_antisymm h' (θ.toOrderHom.monotone (le_of_not_ge h))
        rw [dite_eq_left h']
        have hmap : c.map (homOfLE h') = 𝟙 (c.obj (θ.toOrderHom a)) := by
          generalize θ.toOrderHom b = y at h' heq
          subst heq
          exact c.map_id _
        change 𝟭 _ = stepFunctor (bc₂Bool (c.map (homOfLE h')))
        rw [hmap]; rfl
      · rw [dite_eq_right h']
  have hpts : dedupAdj ((pathPts p).map θ.toOrderHom) =
      pathPts ((SimplicialThickening.functorMap θ.toOrderHom.uliftMap ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).obj p) := by
    apply eq_of_pairwise_lt_of_mem_iff
    · apply pairwise_lt_dedupAdj
      exact ((pairwise_lt_pathPts p).imp (fun h ↦ le_of_lt h)).map θ.toOrderHom
        (fun _ _ h ↦ θ.toOrderHom.monotone h)
    · exact pairwise_lt_pathPts _
    · intro k
      rw [mem_dedupAdj, List.mem_map, mem_pathPts]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a⟩, (mem_pathPts p a).mp ha, rfl⟩
      · rintro ⟨⟨a⟩, ha, heq⟩
        exact ⟨a, (mem_pathPts p a).mpr ha, ULift.up_injective heq⟩
  unfold pathFunctor
  rw [hstep, foldSteps_map θ.toOrderHom (chainStep c) (pathPts p),
    ← foldSteps_dedupAdj (chainStep c) (chainStep_diag c) ((pathPts p).map θ.toOrderHom), hpts]

theorem foldSteps_component {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) :
    ∀ (l : List (Fin (n + 1))) (a b : Fin (n + 1)) (h : a ≤ b),
      (a :: l).Pairwise (· ≤ ·) → (a :: l).getLast (List.cons_ne_nil a l) = b →
      ∀ (x : SeedWCarrier.{u}),
      component ((foldSteps (chainStep c) (a :: l)).obj x).down =
        xor (bc₂Bool (c.map (homOfLE h))) (component x.down) := by
  intro l
  induction l with
  | nil =>
    intro a b h _ hLast x
    have hab : a = b := hLast
    subst hab
    have hid : c.map (homOfLE h) = 𝟙 (c.obj a) := c.map_id a
    change component x.down = xor (bc₂Bool (c.map (homOfLE h))) (component x.down)
    rw [hid]
    exact (Bool.false_xor _).symm
  | cons d r ih =>
    intro a b h hPair hLast x
    obtain ⟨had, hdr⟩ := List.pairwise_cons.mp hPair
    have h_ad : a ≤ d := had d (List.mem_cons_self ..)
    have h_db : d ≤ b := by
      rw [← hLast]
      have hmem : (d :: r).getLast (List.cons_ne_nil d r) ∈ d :: r := List.getLast_mem _
      rcases List.mem_cons.mp hmem with heq | hmem'
      · exact le_of_eq heq.symm
      · exact (List.pairwise_cons.mp hdr).1 _ hmem'
    have hLast' : (d :: r).getLast (List.cons_ne_nil d r) = b := hLast
    have ih' := ih d b h_db hdr hLast' ((chainStep c a d).obj x)
    change component ((foldSteps (chainStep c) (d :: r)).obj ((chainStep c a d).obj x)).down = _
    rw [ih']
    have hstep : component ((chainStep c a d).obj x).down =
        xor (bc₂Bool (c.map (homOfLE h_ad))) (component x.down) := by
      unfold chainStep
      rw [dite_eq_left h_ad]
      exact stepFunctor_component _ x
    rw [hstep, ← Bool.xor_assoc]
    have hcomp : c.map (homOfLE h_ad ≫ homOfLE h_db) = c.map (homOfLE h) :=
      congrArg c.map (Subsingleton.elim _ _)
    have hxor : xor (bc₂Bool (c.map (homOfLE h_db))) (bc₂Bool (c.map (homOfLE h_ad))) =
        bc₂Bool (c.map (homOfLE h)) := by
      rw [← hcomp, c.map_comp]
      exact Bool.xor_comm _ _
    rw [hxor]

theorem le_getLast_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ (a : α) (r : List α), (a :: r).Pairwise (· < ·) →
      ∀ j ∈ a :: r, j ≤ (a :: r).getLast (List.cons_ne_nil a r) := by
  intro a r
  induction r generalizing a with
  | nil =>
    intro _ j hj
    exact le_of_eq (List.mem_singleton.mp hj)
  | cons d t ih =>
    intro hPair j hj
    rcases List.mem_cons.mp hj with rfl | hjt
    · have had : j < d := (List.pairwise_cons.mp hPair).1 d (List.mem_cons_self ..)
      exact le_trans (le_of_lt had) (ih d (List.pairwise_cons.mp hPair).2 d (List.mem_cons_self ..))
    · exact ih d (List.pairwise_cons.mp hPair).2 j hjt

theorem pathFunctor_component {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) {i j : Fin (n + 1)}
    (p : SimplicialThickening.Path (ULift.up.{u + 1} i) (ULift.up.{u + 1} j))
    (x : SeedWCarrier.{u}) :
    component ((pathFunctor c p).obj x).down =
      xor (bc₂Bool (c.map (homOfLE (show i ≤ j from p.le)))) (component x.down) := by
  have hi : i ∈ pathPts p := (mem_pathPts p i).mpr p.left
  cases hpts : pathPts p with
  | nil => rw [hpts] at hi; cases hi
  | cons a r =>
    have hPair : (a :: r).Pairwise (· < ·) := hpts ▸ pairwise_lt_pathPts p
    have ha_eq : a = i := by
      have ha_in : ULift.up.{u + 1} a ∈ p.I := (mem_pathPts p a).mp (by rw [hpts]; exact List.mem_cons_self ..)
      have hia : i ≤ a := p.left_le ⟨a⟩ ha_in
      have hai : a ≤ i := by
        rw [hpts] at hi
        rcases List.mem_cons.mp hi with rfl | hir
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hPair).1 i hir)
      exact le_antisymm hai hia
    subst a
    have hLast : (i :: r).getLast (List.cons_ne_nil i r) = j := by
      let last := (i :: r).getLast (List.cons_ne_nil i r)
      have hlast_mem : last ∈ pathPts p := by rw [hpts]; exact List.getLast_mem _
      have hlj : last ≤ j := p.le_right ⟨last⟩ ((mem_pathPts p last).mp hlast_mem)
      have hj_mem : j ∈ i :: r := hpts ▸ (mem_pathPts p j).mpr p.right
      exact le_antisymm hlj (le_getLast_of_pairwise_lt i r hPair j hj_mem)
    unfold pathFunctor
    rw [hpts]
    exact foldSteps_component c r i j (show i ≤ j from p.le)
      (hPair.imp (fun h ↦ le_of_lt h)) hLast x

/-- Since `SeedWCarrier` is a thin groupoid, any two functors `SeedWCarrier ⥤ SeedWCarrier`
inducing the same component function are uniquely naturally isomorphic. -/
def seedNatIso {F G : SeedWCarrier.{u} ⥤ SeedWCarrier.{u}}
    (h : ∀ x : SeedWCarrier.{u}, component (F.obj x).down = component (G.obj x).down) :
    F ≅ G :=
  NatIso.ofComponents
    (fun x ↦
      { hom := ⟨(⟨h x⟩ : WArrow (F.obj x).down (G.obj x).down)⟩
        inv := ⟨(⟨(h x).symm⟩ : WArrow (G.obj x).down (F.obj x).down)⟩
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ })
    (fun _ ↦ Subsingleton.elim _ _)

/-- Path-indexed functor into `Core (SeedWCarrier ⥤ SeedWCarrier)`. -/
def pathCoreFunctor {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n)
    (i j : SimplicialThickening (ULift.{u + 1} (Fin (n + 1)))) :
    (i ⟶ j) ⥤ Core (SeedWCarrier.{u} ⥤ SeedWCarrier.{u}) where
  obj p := ⟨pathFunctor c p⟩
  map {p q} _ := ⟨seedNatIso (fun x ↦
    (pathFunctor_component c p x).trans (pathFunctor_component c q x).symm)⟩
  map_id _ := Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))
  map_comp _ _ := Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))

/-- An `n`-simplex of `enrichedNerve Q.FullSubcategory` representing the coherent transposition
action over a composable chain `c : ComposableArrows BC₂ n`. -/
def coherentSimplex {Q : ObjectProperty FolkCat.{u + 1}}
    (hW : Q (FolkCat.of SeedWCarrier.{u})) {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) :
    EnrichedFunctor SSet.{u + 1} (SimplicialThickening (ULift.{u + 1} (Fin (n + 1))))
      Q.FullSubcategory where
  obj _ := ⟨FolkCat.of SeedWCarrier.{u}, hW⟩
  map i j := nerveMap (pathCoreFunctor c i j)
  map_id i := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ ?_)
    · exact congrArg Core.mk (pathFunctor_id c i.as.down)
    · exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))
  map_comp i j k := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨α, β⟩
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun _ _ _ ↦ ?_)
    · exact congrArg Core.mk (pathFunctor_comp c (α.obj r) (β.obj r))
    · exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))

/-- Explicit closed-form coherent transposition map
`SSet.uliftFunctor (nerve BC₂) ⟶ enrichedNerve Q.FullSubcategory`. -/
def coherentTransposition {Q : ObjectProperty FolkCat.{u + 1}}
    (hW : Q (FolkCat.of SeedWCarrier.{u})) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve BC₂.{u + 1}) ⟶
      enrichedNerve Q.FullSubcategory where
  app n := ↾fun c ↦ coherentSimplex hW c.down
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨c⟩
    refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) (fun i j ↦ ?_)
    rcases i with ⟨⟨i⟩⟩
    rcases j with ⟨⟨j⟩⟩
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro α
    refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun _ _ _ ↦ ?_)
    · exact congrArg Core.mk (pathFunctor_natural θ.unop c (α.obj r))
    · have _ : Quiver.IsThin SeedWCarrier.{u} := (seedW.{u}).thin
      exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))

/-- Transported coherent transposition diagram on `SSet.uliftFunctor (bc₂Shape)`. -/
def coherentDiagram {Q : ObjectProperty FolkCat.{u + 1}}
    (hW : Q (FolkCat.of SeedWCarrier.{u})) :
    SSet.uliftFunctor.{u + 2, u + 1}.obj bc₂Shape.{u} ⟶ enrichedNerve Q.FullSubcategory :=
  SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).inv ≫
    coherentTransposition hW

/-- The coherent transposition as a vertex of the functor simplicial set
`Fun(ulift bc₂Shape, enrichedNerve Q.FullSubcategory)`. -/
def coherentVertex {Q : ObjectProperty FolkCat.{u + 1}}
    (hW : Q (FolkCat.of SeedWCarrier.{u})) :
    (functorSimplicialSet (SSet.uliftFunctor.{u + 2, u + 1}.obj bc₂Shape.{u})
      (enrichedNerve Q.FullSubcategory)) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv _ _).symm (coherentDiagram hW)

/-! ### 4. Extraction to `BC₂ ⥤ EndBool` and literal refutation of HTT Proposition 4.2.4.4 -/

/-- Canonical isomorphism `nerve BC₂.{u + 2} ≅ SSet.uliftFunctor (nerve BC₂.{u + 1})`. -/
def nerveBC₂UliftIso :
    nerve BC₂.{u + 2} ≅ SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve BC₂.{u + 1}) where
  hom :=
    { app _ := ↾fun c ↦
        ⟨{ obj _ := PUnit.unit
           map f := ULift.up (c.map f).down
           map_id i := congrArg ULift.up (congrArg ULift.down (c.map_id i))
           map_comp f g := congrArg ULift.up (congrArg ULift.down (c.map_comp f g)) }⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun c ↦
        { obj _ := PUnit.unit
          map f := ULift.up (c.down.map f).down
          map_id i := congrArg ULift.up (congrArg ULift.down (c.down.map_id i))
          map_comp f g := congrArg ULift.up (congrArg ULift.down (c.down.map_comp f g)) }
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Lift `Fin (n + 1)` into universe `v`. -/
def uliftFinFunctor (n : ℕ) : Fin (n + 1) ⥤ ULift.{v} (Fin (n + 1)) where
  obj i := ULift.up.{v} i
  map h := ULift.up.{v} (PLift.up h.down.down)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Lift an order-preserving map `θ : ⦋m⦌ ⟶ ⦋n⦌` to a functor on `ULift.{v} (Fin _)`. -/
def uliftSimplexFunctor {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    ULift.{v} (Fin (m + 1)) ⥤ ULift.{v} (Fin (n + 1)) where
  obj i := ULift.up.{v} (θ.toOrderHom i.down)
  map h := ULift.up.{v} (PLift.up (θ.toOrderHom.monotone h.down.down))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical comparison map `nerve (C × ULift (Fin (n + 1))) ⟶ nerve C ⊗ Δ[n]`. -/
def nerveProdStdSimplex (C : Type v) [SmallCategory C] (n : ℕ) :
    nerve (C × ULift.{v} (Fin (n + 1))) ⟶ nerve C ⊗ (Δ[n] : SSet.{v}) :=
  CartesianMonoidalCategory.lift
    (nerveMap (CategoryTheory.Prod.fst C (ULift.{v} (Fin (n + 1)))))
    (nerveMap (CategoryTheory.Prod.snd C (ULift.{v} (Fin (n + 1)))) ≫
      (stdSimplex.isoNerve.{v} n).inv)

theorem nerveProdStdSimplex_naturality (C : Type v) [SmallCategory C] {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    nerveMap (CategoryTheory.Functor.prod (𝟭 C) (uliftSimplexFunctor.{v} θ)) ≫
        nerveProdStdSimplex C n =
      nerveProdStdSimplex C m ≫ (nerve C ◁ SSet.stdSimplex.map θ) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [nerveProdStdSimplex, Category.assoc, CartesianMonoidalCategory.lift_fst]
    rfl
  · simp only [nerveProdStdSimplex, Category.assoc, CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro c
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl

/-- Symmetry functor `A × C ⥤ C × A`. -/
def swapProd (A C : Type v) [SmallCategory A] [SmallCategory C] : A × C ⥤ C × A where
  obj p := (p.2, p.1)
  map f := (f.2, f.1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Currying commutes strictly with precomposing the first factor. -/
theorem curry_prod_comp {A B C E : Type v} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] [SmallCategory E] (H : A ⥤ B) (K : C × B ⥤ E) :
    CategoryTheory.Functor.curry.obj
        (swapProd A C ⋙ CategoryTheory.Functor.prod (𝟭 C) H ⋙ K) =
      H ⋙ CategoryTheory.Functor.curry.obj (swapProd B C ⋙ K) := by
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a₁ a₂ f ↦ ?_)
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun c₁ c₂ g ↦ ?_)
    have hmap : ((𝟭 C).prod H).map ((g, 𝟙 a) : (c₁, a) ⟶ (c₂, a)) =
        ((g, 𝟙 (H.obj a)) : (c₁, H.obj a) ⟶ (c₂, H.obj a)) := by
      change (g, H.map (𝟙 a)) = (g, 𝟙 (H.obj a))
      rw [H.map_id]
    change K.map (((𝟭 C).prod H).map ((g, 𝟙 a) : (c₁, a) ⟶ (c₂, a))) =
      𝟙 _ ≫ K.map ((g, 𝟙 (H.obj a)) : (c₁, H.obj a) ⟶ (c₂, H.obj a)) ≫ 𝟙 _
    rw [hmap, Category.id_comp, Category.comp_id]
  · apply NatTrans.ext
    funext c
    simp [swapProd]

/-- Currying along `ULift (Fin 1)` followed by evaluation at `ULift.up 0` recovers `K`. -/
theorem curry_fst_eval0 {C E : Type v} [SmallCategory C] [SmallCategory E] (K : C ⥤ E) :
    (CategoryTheory.Functor.curry.obj
      (swapProd (ULift.{v} (Fin 1)) C ⋙
        CategoryTheory.Prod.fst C (ULift.{v} (Fin 1)) ⋙ K)).obj (ULift.up 0) = K := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
  change K.map _ = 𝟙 _ ≫ K.map _ ≫ 𝟙 _
  simp

/-- Explicit simplicial map `functorSimplicialSet (nerve C) (nerve E) ⟶ nerve (C ⥤ E)` for small
categories `C, E` in the same universe `v`. -/
def functorNerveToNerveFunctor (C E : Type v) [SmallCategory C] [SmallCategory E] :
    functorSimplicialSet (nerve C) (nerve E) ⟶ nerve (C ⥤ E) where
  app n := ↾fun σ ↦
    let σ' : nerve C ⊗ (Δ[n.unop.len] : SSet.{v}) ⟶ nerve E :=
      functorSimplicialSetSimplexEquiv (nerve C) (nerve E) n.unop σ
    let F_prod : C × ULift.{v} (Fin (n.unop.len + 1)) ⥤ E :=
      nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C n.unop.len ≫ σ'))
    uliftFinFunctor.{v} n.unop.len ⋙
      CategoryTheory.Functor.curry.obj (swapProd (ULift.{v} (Fin (n.unop.len + 1))) C ⋙ F_prod)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro σ
    let σn := functorSimplicialSetSimplexEquiv (nerve C) (nerve E) n.unop σ
    let σm := functorSimplicialSetSimplexEquiv (nerve C) (nerve E) m.unop
      ((functorSimplicialSet (nerve C) (nerve E)).map θ σ)
    have hσ : σm = (nerve C ◁ SSet.stdSimplex.map θ.unop) ≫ σn := by
      dsimp only [σm, σn]
      exact functorSimplicialSetSimplexEquiv_naturality (nerve C) (nerve E) θ.unop σ
    have hMap : nerveProdStdSimplex C m.unop.len ≫ σm =
        nerveMap (CategoryTheory.Functor.prod (𝟭 C) (uliftSimplexFunctor.{v} θ.unop)) ≫
          (nerveProdStdSimplex C n.unop.len ≫ σn) := by
      rw [hσ, ← Category.assoc, ← nerveProdStdSimplex_naturality, Category.assoc]
    have hF : nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C m.unop.len ≫ σm)) =
        CategoryTheory.Functor.prod (𝟭 C) (uliftSimplexFunctor.{v} θ.unop) ⋙
          nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C n.unop.len ≫ σn)) := by
      have hEq : (nerve.functorOfNerveMap ((SSet.truncation 2).map
          (nerveProdStdSimplex C m.unop.len ≫ σm))).toCatHom =
          (CategoryTheory.Functor.prod (𝟭 C) (uliftSimplexFunctor.{v} θ.unop) ⋙
            nerve.functorOfNerveMap ((SSet.truncation 2).map
              (nerveProdStdSimplex C n.unop.len ≫ σn))).toCatHom := by
        apply nerve.fullyFaithfulNerveFunctor₂.map_injective
        rw [nerve.nerveFunctor₂_map_functorOfNerveMap, hMap, CategoryTheory.Functor.map_comp]
        have hcomp : CategoryTheory.Nerve.nerveFunctor₂.map
            ((CategoryTheory.Functor.prod (𝟭 C) (uliftSimplexFunctor.{v} θ.unop)).toCatHom ≫
              (nerve.functorOfNerveMap ((SSet.truncation 2).map
                (nerveProdStdSimplex C n.unop.len ≫ σn))).toCatHom) =
            (SSet.truncation 2).map (nerveMap (CategoryTheory.Functor.prod (𝟭 C)
              (uliftSimplexFunctor.{v} θ.unop))) ≫
            (SSet.truncation 2).map (nerveProdStdSimplex C n.unop.len ≫ σn) := by
          rw [CategoryTheory.Functor.map_comp, nerve.nerveFunctor₂_map_functorOfNerveMap]
          rfl
        exact hcomp.symm
      exact congrArg Cat.Hom.toFunctor hEq
    change uliftFinFunctor.{v} m.unop.len ⋙
      CategoryTheory.Functor.curry.obj (swapProd (ULift.{v} (Fin (m.unop.len + 1))) C ⋙
        nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C m.unop.len ≫ σm))) =
      θ.unop.toOrderHom.monotone.functor ⋙ uliftFinFunctor.{v} n.unop.len ⋙
        CategoryTheory.Functor.curry.obj (swapProd (ULift.{v} (Fin (n.unop.len + 1))) C ⋙
          nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C n.unop.len ≫ σn)))
    rw [hF, curry_prod_comp (C := C) (uliftSimplexFunctor.{v} θ.unop) _]
    rfl

/-- On any vertex `v` of `functorSimplicialSet (nerve C) (nerve E)`, `functorNerveToNerveFunctor`
extracts `nerve.functorOfNerveMap ((truncation 2).map (functorSimplicialSetVertexEquiv _ _ v))`. -/
theorem functorNerveToNerveFunctor_vertex (C E : Type v) [SmallCategory C] [SmallCategory E]
    (v : (functorSimplicialSet (nerve C) (nerve E)) _⦋0⦌) :
    ((functorNerveToNerveFunctor C E).app (op ⦋0⦌) v).obj 0 =
      nerve.functorOfNerveMap
        ((SSet.truncation 2).map (functorSimplicialSetVertexEquiv (nerve C) (nerve E) v)) := by
  let g := functorSimplicialSetVertexEquiv (nerve C) (nerve E) v
  let σ' := functorSimplicialSetSimplexEquiv (nerve C) (nerve E) ⦋0⦌ v
  have hProd : nerveProdStdSimplex C 0 ≫ σ' =
      nerveMap (CategoryTheory.Prod.fst C (ULift.{v} (Fin 1))) ≫ g := by
    let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit
    have hg : g = (ρ_ (nerve C)).inv ≫ (𝟙 (nerve C) ⊗ₘ e.inv) ≫ σ' := by
      dsimp only [g, σ', functorSimplicialSetVertexEquiv, e]
      simp [Iso.homCongr]
    rw [hg, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [nerveProdStdSimplex, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
      rfl
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hF : nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C 0 ≫ σ')) =
      CategoryTheory.Prod.fst C (ULift.{v} (Fin 1)) ⋙
        nerve.functorOfNerveMap ((SSet.truncation 2).map g) := by
    have hEq : (nerve.functorOfNerveMap ((SSet.truncation 2).map
        (nerveProdStdSimplex C 0 ≫ σ'))).toCatHom =
        (CategoryTheory.Prod.fst C (ULift.{v} (Fin 1)) ⋙
          nerve.functorOfNerveMap ((SSet.truncation 2).map g)).toCatHom := by
      apply nerve.fullyFaithfulNerveFunctor₂.map_injective
      rw [nerve.nerveFunctor₂_map_functorOfNerveMap, hProd, CategoryTheory.Functor.map_comp]
      have hcomp : CategoryTheory.Nerve.nerveFunctor₂.map
          ((CategoryTheory.Prod.fst C (ULift.{v} (Fin 1))).toCatHom ≫
            (nerve.functorOfNerveMap ((SSet.truncation 2).map g)).toCatHom) =
          (SSet.truncation 2).map (nerveMap (CategoryTheory.Prod.fst C (ULift.{v} (Fin 1)))) ≫
          (SSet.truncation 2).map g := by
        rw [CategoryTheory.Functor.map_comp, nerve.nerveFunctor₂_map_functorOfNerveMap]
        rfl
      exact hcomp.symm
    exact congrArg Cat.Hom.toFunctor hEq
  change (CategoryTheory.Functor.curry.obj (swapProd (ULift.{v} (Fin 1)) C ⋙
    nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveProdStdSimplex C 0 ≫ σ')))).obj (ULift.up 0) = _
  rw [hF]
  exact curry_fst_eval0 _

/-- Yoneda naturality for `SSet.yonedaEquiv.symm` on morphisms. -/
theorem yonedaEquiv_symm_app {X Y : SSet.{v}} (f : X ⟶ Y) {n : SimplexCategory}
    (x : X.obj (op n)) :
    SSet.yonedaEquiv.symm (f.app (op n) x) = SSet.yonedaEquiv.symm x ≫ f := by
  apply SSet.yonedaEquiv.injective
  simp [SSet.yonedaEquiv_comp]

/-- Evaluating the coherent transposition at the nontrivial 1-simplex `true : BC₂` after `pi0Nerve`
yields negation `(!·)` on `Bool`. -/
theorem pi0Nerve_coherentTransposition_true {Q : ObjectProperty FolkCat.{u + 1}}
    (hW : Q (FolkCat.of SeedWCarrier.{u})) (hQ : ∀ X, Q X → UnequalChunkObj X) :
    let c₁ : ComposableArrows BC₂.{u + 1} 1 :=
      ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True
    ((coherentTransposition hW ≫ pi0Nerve Q hQ).app (op ⦋1⦌) ⟨c₁⟩).map (homOfLE (Fin.zero_le 1)) =
      endBoolHom (!·) := by
  intro c₁
  have hpts : pathPts (SimplicialThickening.Path.Icc (show (⟨0⟩ : ULift.{u + 1} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1)) =
      [0, 1] := by
    apply eq_of_pairwise_lt_of_mem_iff (pairwise_lt_pathPts _)
      (List.pairwise_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Nat.zero_lt_one,
        List.pairwise_singleton _ _⟩)
    intro k
    rw [mem_pathPts, SimplicialThickening.Path.Icc_I]
    fin_cases k <;> simp
  have hF : pathFunctor c₁ (SimplicialThickening.Path.Icc (show (⟨0⟩ : ULift.{u + 1} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1)) =
      seedTransposition.{u} := by
    unfold pathFunctor
    rw [hpts]
    change chainStep c₁ 0 1 ⋙ 𝟭 SeedWCarrier.{u} = seedTransposition.{u}
    unfold chainStep
    rw [dite_eq_left (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)]
    rfl
  change ULift.up (boolAction (hQ _ hW) (hQ _ hW)
    (pathFunctor c₁ ((nerveEquiv.symm (SimplicialThickening.Path.Icc _)).obj 0))) = ULift.up (!·)
  have hobj0 : (nerveEquiv.symm (SimplicialThickening.Path.Icc
      (show (⟨0⟩ : ULift.{u + 1} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1))).obj 0 =
      SimplicialThickening.Path.Icc (show (⟨0⟩ : ULift.{u + 1} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1) := rfl
  rw [hobj0, hF]
  apply congrArg ULift.up
  apply bool_eq_not_of_no_fixed
  intro b hfix
  let hW' := hQ _ hW
  let p := hW'.choose_spec.choose
  have hsurj : Function.Surjective p := hW'.choose_spec.choose_spec.1
  have hc : ∀ x y : SeedWCarrier.{u}, Nonempty (x ⟶ y) ↔ p x = p y := hW'.choose_spec.choose_spec.2.1
  let x := (hsurj b).choose
  have hx : p (seedTransposition.obj x) = p x := by
    have hq : catComponentsMap seedTransposition (Quot.mk _ x) = Quot.mk _ x :=
      (unequalCompEquiv hW').injective (hfix.trans ((unequalCompEquiv hW').apply_symm_apply b).symm)
    exact congrArg (unequalCompEquiv hW') hq
  obtain ⟨f⟩ := (hc (seedTransposition.obj x) x).mpr hx
  have hcomp : component (seedTransposition.obj x).down = component x.down := f.down.down
  rw [seedTransposition_component] at hcomp
  cases hcx : component x.down <;> rw [hcx] at hcomp <;> cases hcomp

/-- Helper avoiding dependent motive issues when rewriting an input simplex to `pi0Nerve`. -/
theorem pi0Nerve_app_map_congr {Q : ObjectProperty FolkCat.{u + 1}}
    (hQ : ∀ X, Q X → UnequalChunkObj X) {n : SimplexCategoryᵒᵖ}
    {σ₁ σ₂ : (enrichedNerve Q.FullSubcategory).obj n} (h : σ₁ = σ₂)
    {i j : Fin (n.unop.len + 1)} (f : i ⟶ j) :
    ((pi0Nerve Q hQ).app n σ₁).map f = ((pi0Nerve Q hQ).app n σ₂).map f := by
  subst h; rfl

/-- Evaluating ANY strict enriched `BC₂`-diagram `D ∈ P` restricted along `bc₂Counit` at the
nontrivial 1-simplex `true : BC₂` after `pi0Nerve` yields the identity `id` on `Bool`. -/
theorem pi0Nerve_strictRestriction_true {Q : ObjectProperty FolkCat.{u + 1}}
    (hQ : ∀ X, Q X → UnequalChunkObj X)
    {P : ObjectProperty (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1})}
    (hPQ : ∀ (F : P.FullSubcategory) (X : discreteBC₂.{u}), Q (F.obj.toEnrichedFunctor.obj X))
    (v : (enrichedNerve P.FullSubcategory) _⦋0⦌) :
    let c₁ : ComposableArrows BC₂.{u + 1} 1 :=
      ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True
    let res := StrictSimplicialDiagrams.restriction discreteBC₂.{u} P Q hPQ bc₂Counit.{u}
    let diag : SSet.uliftFunctor.{u + 2, u + 1}.obj (nerve BC₂.{u + 1}) ⟶
        enrichedNerve Q.FullSubcategory :=
      SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).hom ≫
        functorSimplicialSetVertexEquiv _ _ (res.app (op ⦋0⦌) v)
    ((diag ≫ pi0Nerve Q hQ).app (op ⦋1⦌) ⟨c₁⟩).map (homOfLE (Fin.zero_le 1)) =
      endBoolHom _root_.id := by
  intro c₁ res diag
  let F : P.FullSubcategory := v.obj ⟨⟨0⟩⟩
  let S := bc₂EnrichedDiagramEquiv F.obj
  have hInv : boolAction (hQ S.X (hPQ F PUnit.unit)) (hQ S.X (hPQ F PUnit.unit)) S.A = _root_.id :=
    boolAction_strictInvolution_eq_id (hQ S.X (hPQ F PUnit.unit)) S.A S.aa
  have hEval : ((diag ≫ pi0Nerve Q hQ).app (op ⦋1⦌) ⟨c₁⟩).map (homOfLE (Fin.zero_le 1)) =
      endBoolHom (boolAction (hQ S.X (hPQ F PUnit.unit)) (hQ S.X (hPQ F PUnit.unit)) S.A) := by
    have hCounit : coherentRealizationAdjunction.homEquiv _ _ bc₂Counit.{u} = 𝟙 bc₂Shape.{u} :=
      ((coherentRealizationAdjunction.homEquiv _ _).eq_symm_apply).mp
        (by rw [Adjunction.homEquiv_symm_id])
    have hResUncurry : uncurry res = nerveEvaluation discreteBC₂.{u} P Q hPQ := by
      dsimp only [res]
      rw [uncurry_restriction, hCounit, CategoryTheory.Functor.map_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit
    have hVert : functorSimplicialSetVertexEquiv _ _ (res.app (op ⦋0⦌) v) =
        (ρ_ (SSet.uliftFunctor.{u + 2, u + 1}.obj bc₂Shape.{u})).inv ≫
          (𝟙 _ ⊗ₘ e.inv) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}.obj bc₂Shape.{u} ◁ SSet.yonedaEquiv.symm v) ≫
          nerveEvaluation discreteBC₂.{u} P Q hPQ := by
      change (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ e.inv) ≫
        uncurry (SSet.yonedaEquiv.symm (res.app (op ⦋0⦌) v)) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      congr 2
      exact (congrArg uncurry (yonedaEquiv_symm_app res v)).trans
        ((uncurry_natural_left (SSet.yonedaEquiv.symm v) res).trans (by rw [hResUncurry]))
    have hDiagApp : diag.app (op ⦋1⦌) ⟨c₁⟩ =
        evaluate discreteBC₂.{u} P Q hPQ
          ((enrichedNerve P.FullSubcategory).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)
          (discreteNerveChain c₁) := by
      dsimp only [diag]
      rw [hVert]
      let X₁ := SSet.uliftFunctor.{u + 2, u + 1}.obj bc₂Shape.{u}
      let p1 : (X₁ ⊗ 𝟙_ SSet.{u + 2}).obj (op ⦋1⦌) :=
        (ρ_ X₁).inv.app (op ⦋1⦌) ⟨discreteNerveChain c₁⟩
      have hp1_fst : p1.1 = ⟨discreteNerveChain c₁⟩ :=
        congr($(CartesianMonoidalCategory.rightUnitor_inv_fst X₁).app (op ⦋1⦌)
          ⟨discreteNerveChain c₁⟩)
      have hConst : (SSet.yonedaEquiv.symm v).app (op ⦋1⦌) (e.inv.app (op ⦋1⦌) p1.2) =
          (enrichedNerve P.FullSubcategory).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v := by
        have huniq : e.inv.app (op ⦋1⦌) p1.2 =
            (Δ[0] : SSet.{u + 2}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
          apply SSet.stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext
          ext i
          exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
        rw [huniq]
        have hnat := (SSet.yonedaEquiv.symm v).naturality_apply
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        rw [hnat]
        congr 1
        exact SSet.yonedaEquiv.apply_symm_apply v
      let f₁ : X₁ ⟶ X₁ ⊗ enrichedNerve P.FullSubcategory :=
        (ρ_ X₁).inv ≫ (𝟙 X₁ ⊗ₘ e.inv) ≫ (X₁ ◁ SSet.yonedaEquiv.symm v)
      have hf₁_eq : f₁.app (op ⦋1⦌) ⟨discreteNerveChain c₁⟩ =
          (⟨discreteNerveChain c₁⟩,
            (enrichedNerve P.FullSubcategory).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) := by
        apply Prod.ext
        · have h1 := congr($(CartesianMonoidalCategory.whiskerLeft_fst X₁ (SSet.yonedaEquiv.symm v)).app
            (op ⦋1⦌) ((𝟙 X₁ ⊗ₘ e.inv).app (op ⦋1⦌) p1))
          have h2 := congr($(CartesianMonoidalCategory.tensorHom_fst (𝟙 X₁) e.inv).app (op ⦋1⦌) p1)
          exact h1.trans (h2.trans hp1_fst)
        · have h1 := congr($(CartesianMonoidalCategory.whiskerLeft_snd X₁ (SSet.yonedaEquiv.symm v)).app
            (op ⦋1⦌) ((𝟙 X₁ ⊗ₘ e.inv).app (op ⦋1⦌) p1))
          have h2 := congr($(CartesianMonoidalCategory.tensorHom_snd (𝟙 X₁) e.inv).app (op ⦋1⦌) p1)
          exact h1.trans ((congrArg ((SSet.yonedaEquiv.symm v).app (op ⦋1⦌)) h2).trans hConst)
      have hf₁_comp : (SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).hom ≫
          (ρ_ X₁).inv ≫ (𝟙 X₁ ⊗ₘ e.inv) ≫ (X₁ ◁ SSet.yonedaEquiv.symm v) ≫
          nerveEvaluation discreteBC₂.{u} P Q hPQ) =
          SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).hom ≫
          f₁ ≫ nerveEvaluation discreteBC₂.{u} P Q hPQ := by
        simp only [f₁, Category.assoc]
      rw [hf₁_comp, discreteSimplicialNerveIso_hom]
      exact congrArg ((nerveEvaluation discreteBC₂.{u} P Q hPQ).app (op ⦋1⦌)) hf₁_eq
    let v0 : SimplicialThickening (ULift.{u + 1} (Fin 2)) := ⟨⟨0⟩⟩
    let v1 : SimplicialThickening (ULift.{u + 1} (Fin 2)) := ⟨⟨1⟩⟩
    let p01 : SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 2)) (ULift.up.{u + 1} 1) :=
      SimplicialThickening.Path.Icc (show ULift.up.{u + 1} (0 : Fin 2) ≤ ULift.up.{u + 1} 1 from
        Fin.zero_le 1)
    let constDeg := (enrichedNerve P.FullSubcategory).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
    have hMapApp := evaluate_map_app discreteBC₂.{u} P Q hPQ constDeg (discreteNerveChain c₁)
      v0 v1 (op ⦋0⦌) (nerveEquiv.symm p01)
    have hDegMap : (constDeg.map v0 v1).app (op ⦋0⦌) (nerveEquiv.symm p01) =
        (eId SSet.{u + 1} F.obj).app (op ⦋0⦌) PUnit.unit := by
      let z0 : SimplicialThickening (ULift.{u + 1} (Fin 1)) := ⟨⟨0⟩⟩
      have hid := congr($(v.map_id z0).app (op ⦋0⦌) PUnit.unit)
      have hp : (SimplicialThickening.functorMap
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap v0 v1).obj p01 = 𝟙 z0 := by
        apply SimplicialThickening.Path.ext
        ext ⟨k⟩
        fin_cases k
        rw [SimplicialThickening.id_I, Set.mem_singleton_iff]
        exact iff_of_true ⟨ULift.up (0 : Fin 2), p01.left, rfl⟩ rfl
      change (v.map z0 z0).app (op ⦋0⦌)
        (nerveEquiv.symm ((SimplicialThickening.functorMap
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap v0 v1).obj p01)) = _
      rw [hp]
      exact hid
    have hIdComp : (diagramEnrichedHomProjection F.obj.toEnrichedFunctor
        F.obj.toEnrichedFunctor PUnit.unit).app (op ⦋0⦌)
        ((eId SSet.{u + 1} F.obj).app (op ⦋0⦌) PUnit.unit) =
        (eId SSet.{u + 1} (F.obj.toEnrichedFunctor.obj PUnit.unit)).app (op ⦋0⦌) PUnit.unit := by
      have h1 := congr($(diagramId_diagramHomIso F.obj).app (op ⦋0⦌) PUnit.unit)
      have h2 := congr($(diagramHomIso_hom_app F.obj F.obj PUnit.unit).app (op ⦋0⦌)
        ((eId SSet.{u + 1} F.obj).app (op ⦋0⦌) PUnit.unit))
      change ((diagramHomIso F.obj F.obj).hom ≫
        homApp F.obj.toEnrichedFunctor F.obj.toEnrichedFunctor PUnit.unit).app (op ⦋0⦌) _ = _ at h2
      rw [← h2]
      exact congrArg (fun z ↦ (homApp F.obj.toEnrichedFunctor F.obj.toEnrichedFunctor PUnit.unit).app (op ⦋0⦌) z) h1
    have hChain : ((discreteNerveChain c₁).map v0 v1).app (op ⦋0⦌) (nerveEquiv.symm p01) =
        bc₂True := rfl
    have hFun : (((evaluate discreteBC₂.{u} P Q hPQ constDeg (discreteNerveChain c₁)).map
        v0 v1).app (op ⦋0⦌) (nerveEquiv.symm p01)).obj 0 =
        (((F.obj.toEnrichedFunctor.map PUnit.unit PUnit.unit).app (op ⦋0⦌) bc₂True).obj 0) := by
      rw [hMapApp, hDegMap, hChain]
      change (compAt ((diagramEnrichedHomProjection F.obj.toEnrichedFunctor
        F.obj.toEnrichedFunctor PUnit.unit).app (op ⦋0⦌)
        ((eId SSet.{u + 1} F.obj).app (op ⦋0⦌) PUnit.unit))
        ((F.obj.toEnrichedFunctor.map PUnit.unit PUnit.unit).app (op ⦋0⦌) bc₂True)).obj 0 = _
      rw [hIdComp]
      have hUnit := congr($(e_id_comp SSet.{u + 1} S.X S.X).app (op ⦋0⦌)
        ((F.obj.toEnrichedFunctor.map PUnit.unit PUnit.unit).app (op ⦋0⦌) bc₂True))
      exact congrArg (fun c : ComposableArrows (Core _) 0 ↦ c.obj 0) hUnit
    refine (pi0Nerve_app_map_congr hQ hDiagApp (homOfLE (Fin.zero_le 1))).trans ?_
    exact congrArg (fun a : Core (S.X.Carrier ⥤ S.X.Carrier) ↦
      ULift.up (boolAction (hQ S.X (hPQ F PUnit.unit)) (hQ S.X (hPQ F PUnit.unit)) a.of)) hFun
  rw [hEval, hInv]

/-- No two functors `BC₂ ⥤ EndBool` sending `true` to `id` and `(!·)` respectively can be
naturally isomorphic. -/
theorem no_natIso_id_not (F G : BC₂.{v} ⥤ EndBool.{v})
    (hF : F.map (X := PUnit.unit) (Y := PUnit.unit) bc₂True = endBoolHom _root_.id)
    (hG : G.map (X := PUnit.unit) (Y := PUnit.unit) bc₂True = endBoolHom (!·)) :
    ¬ Nonempty (F ≅ G) := by
  rintro ⟨e⟩
  have hnat := e.hom.naturality (X := PUnit.unit) (Y := PUnit.unit) bc₂True
  rw [hF, hG] at hnat
  have hfalse : (show ULift.{v} (Bool → Bool) from e.hom.app PUnit.unit).down false =
      !((show ULift.{v} (Bool → Bool) from e.hom.app PUnit.unit).down false) :=
    congrFun (congrArg ULift.down hnat) false
  cases hval : (show ULift.{v} (Bool → Bool) from e.hom.app PUnit.unit).down false <;>
    simp [hval] at hfalse

/-! ### 5. Literal refutation of HTT Proposition 4.2.4.4 (`StrictSimplicialDiagrams.restriction`) -/

/-- **Refutation of printed HTT Proposition 4.2.4.4 (essential surjectivity failure)**:
for any full subcategory `Q` of `FolkCat.{u + 1}` containing `seedW` whose objects all have two
unequal thin components (in particular `closureChunk` and `allSmallUnequalChunk`), and any
subcategory `P` of strict enriched `BC₂`-diagrams landing in `Q` (in particular projectively
bifibrant diagrams), the literal restriction map along the Bergner equivalence
`bc₂Counit : C[N(BC₂)] ⟶ BC₂` is **not** essentially surjective. -/
theorem not_isEssentiallySurjective_restriction
    (Q : ObjectProperty FolkCat.{u + 1})
    (hW : Q (FolkCat.of SeedWCarrier.{u}))
    (hQ : ∀ X, Q X → UnequalChunkObj X)
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}))
    (hPQ : ∀ (F : P.FullSubcategory) (X : discreteBC₂.{u}), Q (F.obj.toEnrichedFunctor.obj X)) :
    ¬ SimplicialMap.IsEssentiallySurjective
        (StrictSimplicialDiagrams.restriction discreteBC₂.{u} P Q hPQ bc₂Counit.{u}) := by
  intro hEss
  let res := StrictSimplicialDiagrams.restriction discreteBC₂.{u} P Q hPQ bc₂Counit.{u}
  obtain ⟨v₀, ⟨e₀⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk (coherentVertex hW))
  let w₀ : (enrichedNerve P.FullSubcategory) _⦋0⦌ := v₀.as.as
  let K₁ : SSet.{u + 2} := SSet.uliftFunctor.{u + 2, u + 1}.obj bc₂Shape.{u}
  let K₂ : SSet.{u + 2} := nerve BC₂.{u + 2}
  let pre : K₂ ⟶ K₁ :=
    nerveBC₂UliftIso.{u}.hom ≫
      SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).hom
  let post : enrichedNerve Q.FullSubcategory ⟶ nerve EndBool.{u + 2} := pi0Nerve Q hQ
  let mapFun : functorSimplicialSet K₁ (enrichedNerve Q.FullSubcategory) ⟶
      functorSimplicialSet K₂ (nerve EndBool.{u + 2}) :=
    MonoidalClosed.curry ((pre ▷ _) ≫ MonoidalClosed.uncurry (𝟙 _) ≫ post)
  let totalMap : functorSimplicialSet K₁ (enrichedNerve Q.FullSubcategory) ⟶
      nerve (BC₂.{u + 2} ⥤ EndBool.{u + 2}) :=
    mapFun ≫ functorNerveToNerveFunctor BC₂.{u + 2} EndBool.{u + 2}
  let Ψ : (functorSimplicialSet K₁ (enrichedNerve Q.FullSubcategory)).HomotopyCategory ⥤
      (BC₂.{u + 2} ⥤ EndBool.{u + 2}) :=
    SSet.Truncated.HomotopyCategory.functorEquiv.symm ((SSet.truncation 2).map totalMap)
  have hΨobj (w : (functorSimplicialSet K₁ (enrichedNerve Q.FullSubcategory)) _⦋0⦌) :
      Ψ.obj (HomotopyCategory.mk w) =
        nerve.functorOfNerveMap ((SSet.truncation 2).map
          (pre ≫ functorSimplicialSetVertexEquiv K₁ (enrichedNerve Q.FullSubcategory) w ≫ post)) := by
    have h1 : Ψ.obj (HomotopyCategory.mk w) =
        ((functorNerveToNerveFunctor BC₂.{u + 2} EndBool.{u + 2}).app (op ⦋0⦌)
          (mapFun.app (op ⦋0⦌) w)).obj 0 := rfl
    rw [h1, functorNerveToNerveFunctor_vertex]
    refine congrArg (fun f ↦ nerve.functorOfNerveMap ((SSet.truncation 2).map f)) ?_
    let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit
    dsimp only [functorSimplicialSetVertexEquiv, functorSimplicialSetSimplexEquiv, e]
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.trans_inv, Iso.refl_inv, Iso.refl_hom,
      tensorIso_inv, Category.comp_id, Category.assoc]
    change (ρ_ K₂).inv ≫ (𝟙 K₂ ⊗ₘ e.inv) ≫ uncurry (SSet.yonedaEquiv.symm (mapFun.app (op ⦋0⦌) w)) =
      pre ≫ (ρ_ K₁).inv ≫ (𝟙 K₁ ⊗ₘ e.inv) ≫ uncurry (SSet.yonedaEquiv.symm w) ≫ post
    have hmap : uncurry (SSet.yonedaEquiv.symm (mapFun.app (op ⦋0⦌) w)) =
        (K₂ ◁ SSet.yonedaEquiv.symm w) ≫ (pre ▷ _) ≫ uncurry (𝟙 _) ≫ post := by
      have h0 : uncurry (SSet.yonedaEquiv.symm (mapFun.app (op ⦋0⦌) w)) =
          uncurry (SSet.yonedaEquiv.symm w ≫ mapFun) :=
        congrArg uncurry (yonedaEquiv_symm_app mapFun w)
      exact h0.trans ((uncurry_natural_left (SSet.yonedaEquiv.symm w) mapFun).trans
        (by dsimp only [mapFun]; rw [uncurry_curry]))
    have hwhisk : (ρ_ K₂).inv ≫ (𝟙 K₂ ⊗ₘ e.inv) ≫ (K₂ ◁ SSet.yonedaEquiv.symm w) ≫
        (pre ▷ functorSimplicialSet K₁ (enrichedNerve Q.FullSubcategory)) =
        pre ≫ (ρ_ K₁).inv ≫ (𝟙 K₁ ⊗ₘ e.inv) ≫ (K₁ ◁ SSet.yonedaEquiv.symm w) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
    calc (ρ_ K₂).inv ≫ (𝟙 K₂ ⊗ₘ e.inv) ≫ uncurry (SSet.yonedaEquiv.symm (mapFun.app (op ⦋0⦌) w))
        = (ρ_ K₂).inv ≫ (𝟙 K₂ ⊗ₘ e.inv) ≫ (K₂ ◁ SSet.yonedaEquiv.symm w) ≫
            (pre ▷ _) ≫ uncurry (𝟙 _) ≫ post := by rw [hmap]
      _ = ((ρ_ K₂).inv ≫ (𝟙 K₂ ⊗ₘ e.inv) ≫ (K₂ ◁ SSet.yonedaEquiv.symm w) ≫ (pre ▷ _)) ≫
            uncurry (𝟙 _) ≫ post := by simp only [Category.assoc]
      _ = (pre ≫ (ρ_ K₁).inv ≫ (𝟙 K₁ ⊗ₘ e.inv) ≫ (K₁ ◁ SSet.yonedaEquiv.symm w)) ≫
            uncurry (𝟙 _) ≫ post := by rw [hwhisk]
      _ = pre ≫ (ρ_ K₁).inv ≫ (𝟙 K₁ ⊗ₘ e.inv) ≫ uncurry (SSet.yonedaEquiv.symm w) ≫ post := by
            have hunc : (K₁ ◁ SSet.yonedaEquiv.symm w) ≫
                uncurry (𝟙 (functorSimplicialSet K₁ (enrichedNerve Q.FullSubcategory))) =
                uncurry (SSet.yonedaEquiv.symm w) := by
              rw [← uncurry_natural_left, Category.comp_id]
              rfl
            simp only [Category.assoc]
            rw [← Category.assoc (K₁ ◁ SSet.yonedaEquiv.symm w), hunc]
  have hFunctorOfNerveMap_true (g : K₂ ⟶ nerve EndBool.{u + 2}) :
      (nerve.functorOfNerveMap ((SSet.truncation 2).map g)).map
        (X := PUnit.unit) (Y := PUnit.unit) bc₂True =
        (g.app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True)).map
          (homOfLE (Fin.zero_le 1)) := by
    change (nerve.homEquiv ((nerve.edgeMk bc₂True).toTruncated.map ((SSet.truncation 2).map g))) = _
    rfl
  have hc₁Eq : nerveBC₂UliftIso.{u}.hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True) =
      ⟨ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True⟩ := by
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j h ↦ ?_)
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact False.elim (Nat.not_succ_le_zero 0 (leOfHom h))
    · rfl
  let eCat : Ψ.obj (HomotopyCategory.mk (res.app (op ⦋0⦌) w₀)) ≅
      Ψ.obj (HomotopyCategory.mk (coherentVertex hW)) :=
    Ψ.mapIso e₀
  let F_strict : BC₂.{u + 2} ⥤ EndBool.{u + 2} :=
    Ψ.obj (HomotopyCategory.mk (res.app (op ⦋0⦌) w₀))
  let F_coh : BC₂.{u + 2} ⥤ EndBool.{u + 2} :=
    Ψ.obj (HomotopyCategory.mk (coherentVertex hW))
  have hF_strict : F_strict.map (X := PUnit.unit) (Y := PUnit.unit) bc₂True = endBoolHom _root_.id := by
    dsimp only [F_strict]
    rw [hΨobj, hFunctorOfNerveMap_true]
    change (((SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).hom ≫
        functorSimplicialSetVertexEquiv K₁ (enrichedNerve Q.FullSubcategory) (res.app (op ⦋0⦌) w₀) ≫
        post).app (op ⦋1⦌)) (nerveBC₂UliftIso.{u}.hom.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True))).map (homOfLE (Fin.zero_le 1)) = _
    rw [hc₁Eq]
    exact pi0Nerve_strictRestriction_true hQ hPQ w₀
  have hF_coh : F_coh.map (X := PUnit.unit) (Y := PUnit.unit) bc₂True = endBoolHom (!·) := by
    dsimp only [F_coh]
    rw [hΨobj, hFunctorOfNerveMap_true]
    have hPreCoh : pre ≫
        functorSimplicialSetVertexEquiv K₁ (enrichedNerve Q.FullSubcategory) (coherentVertex hW) ≫ post =
        nerveBC₂UliftIso.{u}.hom ≫ coherentTransposition hW ≫ post := by
      dsimp only [pre, coherentVertex, coherentDiagram]
      rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc]
      have hIso : SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).hom ≫
          SSet.uliftFunctor.{u + 2, u + 1}.map (discreteSimplicialNerveIso BC₂.{u + 1}).inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      congr 1
      rw [← Category.assoc, hIso, Category.id_comp]
    rw [hPreCoh]
    change ((coherentTransposition hW ≫ post).app (op ⦋1⦌) (nerveBC₂UliftIso.{u}.hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True))).map (homOfLE (Fin.zero_le 1)) = _
    rw [hc₁Eq]
    exact pi0Nerve_coherentTransposition_true hW hQ
  exact no_natIso_id_not F_strict F_coh hF_strict hF_coh ⟨eCat⟩

/-- **Refutation of printed HTT Proposition 4.2.4.4 (categorical equivalence failure)**:
the literal restriction map along `bc₂Counit` is not a categorical equivalence. -/
theorem not_isCategoricalEquivalence_restriction
    (Q : ObjectProperty FolkCat.{u + 1})
    (hW : Q (FolkCat.of SeedWCarrier.{u}))
    (hQ : ∀ X, Q X → UnequalChunkObj X)
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}))
    (hPQ : ∀ (F : P.FullSubcategory) (X : discreteBC₂.{u}), Q (F.obj.toEnrichedFunctor.obj X)) :
    ¬ SimplicialMap.IsCategoricalEquivalence
        (StrictSimplicialDiagrams.restriction discreteBC₂.{u} P Q hPQ bc₂Counit.{u}) := by
  intro hCat
  apply not_isEssentiallySurjective_restriction Q hW hQ P hPQ
  rw [SimplicialMap.isEssentiallySurjective_iff]
  rw [SimplicialMap.isCategoricalEquivalence_iff_simplicial] at hCat
  exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1 hCat).2

/-- Instantiation of HTT Proposition 4.2.4.4 failure on the countable small chunk `closureChunk.{u}`
(which is closed under all finite ambient and projective incoming/outgoing fans via `smallArities.{u}`
and consists solely of bifibrant thin two-component groupoids in `FolkCat.{u + 1}`). -/
theorem not_isCategoricalEquivalence_restriction_closureChunk
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}))
    (hPQ : ∀ (F : P.FullSubcategory) (X : discreteBC₂.{u}),
      closureChunk.{u} (F.obj.toEnrichedFunctor.obj X)) :
    ¬ SimplicialMap.IsCategoricalEquivalence
        (StrictSimplicialDiagrams.restriction discreteBC₂.{u} P closureChunk.{u} hPQ bc₂Counit.{u}) :=
  not_isCategoricalEquivalence_restriction closureChunk.{u} closureChunk_seedW
    (fun _ h ↦ closureChunk_unequal h) P hPQ

/-- Instantiation of HTT Proposition 4.2.4.4 failure on the larger chunk `allSmallUnequalChunk.{u}`
of all `Small.{u}` unequal-component thin groupoids in `FolkCat.{u + 1}`. -/
theorem not_isCategoricalEquivalence_restriction_allSmall
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}))
    (hPQ : ∀ (F : P.FullSubcategory) (X : discreteBC₂.{u}),
      allSmallUnequalChunk.{u} (F.obj.toEnrichedFunctor.obj X)) :
    ¬ SimplicialMap.IsCategoricalEquivalence
        (StrictSimplicialDiagrams.restriction discreteBC₂.{u} P allSmallUnequalChunk.{u} hPQ bc₂Counit.{u}) :=
  not_isCategoricalEquivalence_restriction allSmallUnequalChunk.{u} allSmallUnequalChunk_seedW
    (fun _ h ↦ h.2) P hPQ

/-! ### 6. Literal refutation of HTT Corollary A.3.4.14 (`hCat_Δ` Bergner localization) -/

open LeanFormalizations.Quasicategories.SimplicialComponents

/-- Carrier type for the small simplicial category `closureB` of objects in the countable chunk
closure `closureChunk.{u}`. -/
abbrev ClosureBCarrier : Type (u + 1) := ClosureIndex.{u}

/-- The simplicial enrichment on `ClosureBCarrier.{u}` inherited from `FolkCat.{u + 1}`. -/
instance closureBEnrichment : EnrichedCategory SSet.{u + 1} ClosureBCarrier.{u} where
  Hom i j :=
    (FolkCat.of (closureObj i).Carrier ⟶[SSet.{u + 1}]
      FolkCat.of (closureObj j).Carrier)
  id i := eId SSet.{u + 1} (FolkCat.of (closureObj i).Carrier)
  comp i j k :=
    eComp SSet.{u + 1} (FolkCat.of (closureObj i).Carrier)
      (FolkCat.of (closureObj j).Carrier) (FolkCat.of (closureObj k).Carrier)
  id_comp i j :=
    e_id_comp SSet.{u + 1} (FolkCat.of (closureObj i).Carrier)
      (FolkCat.of (closureObj j).Carrier)
  comp_id i j :=
    e_comp_id SSet.{u + 1} (FolkCat.of (closureObj i).Carrier)
      (FolkCat.of (closureObj j).Carrier)
  assoc i j k l :=
    e_assoc SSet.{u + 1} (FolkCat.of (closureObj i).Carrier)
      (FolkCat.of (closureObj j).Carrier) (FolkCat.of (closureObj k).Carrier)
      (FolkCat.of (closureObj l).Carrier)

/-- The small simplicial category `closureB : SmallSimplicialCategory.{u + 1}` presenting the
bifibrant countable chunk closure `closureChunk.{u}`. -/
def closureB : SmallSimplicialCategory.{u + 1} :=
  EnrichedCat.of SSet.{u + 1} ClosureBCarrier.{u}

/-- An object of the small strict `BC₂`-diagram category `closureE`: an index in `closureB`
equipped with a strict `C₂` involution. -/
structure ClosureStrictDiag : Type (u + 1) where
  idx : ClosureBCarrier.{u}
  A : (closureObj idx).Carrier ⥤ (closureObj idx).Carrier
  aa : A ⋙ A = 𝟭 (closureObj idx).Carrier

/-- A strictly equivariant functor between two strict `BC₂`-diagrams in `closureB`. -/
structure ClosureStrictHom (D₁ D₂ : ClosureStrictDiag.{u}) : Type (u + 1) where
  F : (closureObj D₁.idx).Carrier ⥤ (closureObj D₂.idx).Carrier
  eqv : D₁.A ⋙ F = F ⋙ D₂.A

/-- A strictly equivariant natural transformation between two strictly equivariant functors. -/
structure ClosureStrictNatTrans {D₁ D₂ : ClosureStrictDiag.{u}}
    (H₁ H₂ : ClosureStrictHom D₁ D₂) : Type (u + 1) where
  α : H₁.F ⟶ H₂.F
  eqv_app : ∀ x, α.app (D₁.A.obj x) ≫ eqToHom (CategoryTheory.Functor.congr_obj H₂.eqv x) =
    eqToHom (CategoryTheory.Functor.congr_obj H₁.eqv x) ≫ D₂.A.map (α.app x)

@[ext]
theorem ClosureStrictNatTrans.ext {D₁ D₂ : ClosureStrictDiag.{u}}
    {H₁ H₂ : ClosureStrictHom D₁ D₂} {η₁ η₂ : ClosureStrictNatTrans H₁ H₂}
    (h : η₁.α = η₂.α) : η₁ = η₂ := by
  cases η₁; cases η₂; cases h; rfl

instance closureStrictHomCategory (D₁ D₂ : ClosureStrictDiag.{u}) :
    SmallCategory (ClosureStrictHom D₁ D₂) where
  Hom := ClosureStrictNatTrans
  id H :=
    { α := 𝟙 H.F
      eqv_app x := by
        have _ : Quiver.IsThin (closureObj D₂.idx).Carrier := (closureObj D₂.idx).thin
        exact Subsingleton.elim _ _ }
  comp η₁ η₂ :=
    { α := η₁.α ≫ η₂.α
      eqv_app x := by
        have _ : Quiver.IsThin (closureObj D₂.idx).Carrier := (closureObj D₂.idx).thin
        exact Subsingleton.elim _ _ }
  id_comp _ := ClosureStrictNatTrans.ext (Category.id_comp _)
  comp_id _ := ClosureStrictNatTrans.ext (Category.comp_id _)
  assoc _ _ _ := ClosureStrictNatTrans.ext (Category.assoc _ _ _)

/-- Forget equivariance on `ClosureStrictHom`. -/
def closureStrictHomForget (D₁ D₂ : ClosureStrictDiag.{u}) :
    ClosureStrictHom D₁ D₂ ⥤
      ((closureObj D₁.idx).Carrier ⥤ (closureObj D₂.idx).Carrier) where
  obj H := H.F
  map η := η.α
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Whiskering on the left by `D₁.A` on `ClosureStrictHom`. -/
def closureStrictHomTwist (D₁ D₂ : ClosureStrictDiag.{u}) :
    ClosureStrictHom D₁ D₂ ⥤
      ((closureObj D₁.idx).Carrier ⥤ (closureObj D₂.idx).Carrier) where
  obj H := D₁.A ⋙ H.F
  map η := CategoryTheory.Functor.whiskerLeft D₁.A η.α
  map_id _ := CategoryTheory.Functor.whiskerLeft_id D₁.A
  map_comp _ _ := CategoryTheory.Functor.whiskerLeft_comp D₁.A _ _

/-- Horizontal composition of strictly equivariant functors and natural transformations. -/
def closureStrictHomComp (D₁ D₂ D₃ : ClosureStrictDiag.{u}) :
    ClosureStrictHom D₁ D₂ × ClosureStrictHom D₂ D₃ ⥤ ClosureStrictHom D₁ D₃ where
  obj p :=
    { F := p.1.F ⋙ p.2.F
      eqv := by
        calc D₁.A ⋙ p.1.F ⋙ p.2.F = (D₁.A ⋙ p.1.F) ⋙ p.2.F := rfl
          _ = (p.1.F ⋙ D₂.A) ⋙ p.2.F := by rw [p.1.eqv]
          _ = p.1.F ⋙ (D₂.A ⋙ p.2.F) := rfl
          _ = p.1.F ⋙ (p.2.F ⋙ D₃.A) := by rw [p.2.eqv]
          _ = (p.1.F ⋙ p.2.F) ⋙ D₃.A := rfl }
  map {p q} f :=
    { α := NatTrans.hcomp f.1.α f.2.α
      eqv_app x := by
        have _ : Quiver.IsThin (closureObj D₃.idx).Carrier := (closureObj D₃.idx).thin
        exact Subsingleton.elim _ _ }
  map_id _ := ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦ by
    have _ : Quiver.IsThin (closureObj D₃.idx).Carrier := (closureObj D₃.idx).thin
    exact Subsingleton.elim _ _))
  map_comp _ _ := ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦ by
    have _ : Quiver.IsThin (closureObj D₃.idx).Carrier := (closureObj D₃.idx).thin
    exact Subsingleton.elim _ _))

/-- Simplicial enrichment on `ClosureStrictDiag.{u}` via nerves of cores of equivariant hom
categories. -/
instance closureEEnrichment : EnrichedCategory SSet.{u + 1} ClosureStrictDiag.{u} where
  Hom D₁ D₂ := nerve (Core (ClosureStrictHom D₁ D₂))
  id D :=
    { app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj
        ⟨{ F := 𝟭 _, eqv := rfl }⟩
      naturality _ _ _ := rfl }
  comp D₁ D₂ D₃ :=
    { app n := ↾fun (α, β) ↦
        { obj i := ⟨(closureStrictHomComp D₁ D₂ D₃).obj ((α.obj i).of, (β.obj i).of)⟩
          map {i j} h := ⟨(closureStrictHomComp D₁ D₂ D₃).mapIso
            ((α.map h).iso.prod (β.map h).iso)⟩
          map_id _ := Core.hom_ext (ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦ by
            have _ : Quiver.IsThin (closureObj D₃.idx).Carrier := (closureObj D₃.idx).thin
            exact Subsingleton.elim _ _)))
          map_comp _ _ := Core.hom_ext (ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦ by
            have _ : Quiver.IsThin (closureObj D₃.idx).Carrier := (closureObj D₃.idx).thin
            exact Subsingleton.elim _ _))) }
      naturality _ _ _ := rfl }
  id_comp D₁ D₂ := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro α
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    have _ : Quiver.IsThin (closureObj D₂.idx).Carrier := (closureObj D₂.idx).thin
    exact Core.hom_ext (ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦
      Subsingleton.elim _ _)))
  comp_id D₁ D₂ := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro α
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    have _ : Quiver.IsThin (closureObj D₂.idx).Carrier := (closureObj D₂.idx).thin
    exact Core.hom_ext (ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦
      Subsingleton.elim _ _)))
  assoc D₁ D₂ D₃ D₄ := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨α, β, γ⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    have _ : Quiver.IsThin (closureObj D₄.idx).Carrier := (closureObj D₄.idx).thin
    exact Core.hom_ext (ClosureStrictNatTrans.ext (NatTrans.ext (funext fun _ ↦
      Subsingleton.elim _ _)))

/-- The small simplicial category `closureE : SmallSimplicialCategory.{u + 1}` of strict
`BC₂`-diagrams in `closureB`. -/
def closureE : SmallSimplicialCategory.{u + 1} :=
  EnrichedCat.of SSet.{u + 1} ClosureStrictDiag.{u}

/-- Identity simplices in a product of small simplicial categories compute coordinatewise. -/
theorem simplicialProduct_eId_app {C D : SmallSimplicialCategory.{v}}
    (p : SimplicialCategoryProduct.obj C D) (n : SimplexCategoryᵒᵖ) :
    (eId SSet.{v} p).app n PUnit.unit =
      ((eId SSet.{v} p.1).app n PUnit.unit, (eId SSet.{v} p.2).app n PUnit.unit) :=
  Prod.ext
    (congr($(CartesianMonoidalCategory.lift_fst (eId SSet.{v} p.1) (eId SSet.{v} p.2)).app n PUnit.unit))
    (congr($(CartesianMonoidalCategory.lift_snd (eId SSet.{v} p.1) (eId SSet.{v} p.2)).app n PUnit.unit))

/-- Composition simplices in a product of small simplicial categories compute coordinatewise. -/
theorem simplicialProduct_eComp_app {C D : SmallSimplicialCategory.{v}}
    (p q r : SimplicialCategoryProduct.obj C D) (n : SimplexCategoryᵒᵖ)
    (x : ((p ⟶[SSet.{v}] q) ⊗ (q ⟶[SSet.{v}] r)).obj n) :
    (eComp SSet.{v} p q r).app n x =
      ((eComp SSet.{v} p.1 q.1 r.1).app n (x.1.1, x.2.1),
       (eComp SSet.{v} p.2 q.2 r.2).app n (x.1.2, x.2.2)) := by
  apply Prod.ext
  · have h1 := congr($(CartesianMonoidalCategory.lift_fst
      ((CartesianMonoidalCategory.fst _ _ ⊗ₘ CartesianMonoidalCategory.fst _ _) ≫
        eComp SSet.{v} p.1 q.1 r.1)
      ((CartesianMonoidalCategory.snd _ _ ⊗ₘ CartesianMonoidalCategory.snd _ _) ≫
        eComp SSet.{v} p.2 q.2 r.2)).app n x)
    have h2 : ((CartesianMonoidalCategory.fst (p.1 ⟶[SSet.{v}] q.1) (p.2 ⟶[SSet.{v}] q.2) ⊗ₘ
        CartesianMonoidalCategory.fst (q.1 ⟶[SSet.{v}] r.1) (q.2 ⟶[SSet.{v}] r.2)).app n x) =
        (x.1.1, x.2.1) :=
      Prod.ext
        (congr($(CartesianMonoidalCategory.tensorHom_fst
          (CartesianMonoidalCategory.fst (p.1 ⟶[SSet.{v}] q.1) (p.2 ⟶[SSet.{v}] q.2))
          (CartesianMonoidalCategory.fst (q.1 ⟶[SSet.{v}] r.1) (q.2 ⟶[SSet.{v}] r.2))).app n x))
        (congr($(CartesianMonoidalCategory.tensorHom_snd
          (CartesianMonoidalCategory.fst (p.1 ⟶[SSet.{v}] q.1) (p.2 ⟶[SSet.{v}] q.2))
          (CartesianMonoidalCategory.fst (q.1 ⟶[SSet.{v}] r.1) (q.2 ⟶[SSet.{v}] r.2))).app n x))
    exact h1.trans (congrArg ((eComp SSet.{v} p.1 q.1 r.1).app n) h2)
  · have h1 := congr($(CartesianMonoidalCategory.lift_snd
      ((CartesianMonoidalCategory.fst _ _ ⊗ₘ CartesianMonoidalCategory.fst _ _) ≫
        eComp SSet.{v} p.1 q.1 r.1)
      ((CartesianMonoidalCategory.snd _ _ ⊗ₘ CartesianMonoidalCategory.snd _ _) ≫
        eComp SSet.{v} p.2 q.2 r.2)).app n x)
    have h2 : ((CartesianMonoidalCategory.snd (p.1 ⟶[SSet.{v}] q.1) (p.2 ⟶[SSet.{v}] q.2) ⊗ₘ
        CartesianMonoidalCategory.snd (q.1 ⟶[SSet.{v}] r.1) (q.2 ⟶[SSet.{v}] r.2)).app n x) =
        (x.1.2, x.2.2) :=
      Prod.ext
        (congr($(CartesianMonoidalCategory.tensorHom_fst
          (CartesianMonoidalCategory.snd (p.1 ⟶[SSet.{v}] q.1) (p.2 ⟶[SSet.{v}] q.2))
          (CartesianMonoidalCategory.snd (q.1 ⟶[SSet.{v}] r.1) (q.2 ⟶[SSet.{v}] r.2))).app n x))
        (congr($(CartesianMonoidalCategory.tensorHom_snd
          (CartesianMonoidalCategory.snd (p.1 ⟶[SSet.{v}] q.1) (p.2 ⟶[SSet.{v}] q.2))
          (CartesianMonoidalCategory.snd (q.1 ⟶[SSet.{v}] r.1) (q.2 ⟶[SSet.{v}] r.2))).app n x))
    exact h1.trans (congrArg ((eComp SSet.{v} p.2 q.2 r.2).app n) h2)

/-- Auxiliary hom-space map for `closureEval`. -/
def closureEvalMap (p q : SimplicialCategoryProduct.obj discreteBC₂.{u} closureE.{u}) :
    (p ⟶[SSet.{u + 1}] q) ⟶ (p.2.idx ⟶[SSet.{u + 1}] q.2.idx) where
  app n := ↾fun (g, α) ↦
    if bc₂Bool g then
      (nerveMap (closureStrictHomTwist p.2 q.2).core).app n α
    else
      (nerveMap (closureStrictHomForget p.2 q.2).core).app n α
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g, α⟩
    have hrest : ((p.1 ⟶[SSet.{u + 1}] q.1).map θ g) = g :=
      discreteSimplicialHom_restrict (C := Cat.of BC₂.{u + 1}) (x := p.1) (y := q.1) θ g
    change (if bc₂Bool ((p.1 ⟶[SSet.{u + 1}] q.1).map θ g) then
        (nerveMap (closureStrictHomTwist p.2 q.2).core).app m ((p.2 ⟶[SSet.{u + 1}] q.2).map θ α)
      else
        (nerveMap (closureStrictHomForget p.2 q.2).core).app m ((p.2 ⟶[SSet.{u + 1}] q.2).map θ α)) =
      (p.2.idx ⟶[SSet.{u + 1}] q.2.idx).map θ (if bc₂Bool g then
        (nerveMap (closureStrictHomTwist p.2 q.2).core).app n α
      else
        (nerveMap (closureStrictHomForget p.2 q.2).core).app n α)
    rw [hrest]
    rcases g with ⟨_ | _⟩ <;> rfl

/-- The strict enriched evaluation functor
`closureEval : discreteBC₂ × closureE ⟶ closureB` in `SmallSimplicialCategory.{u + 1}`. -/
def closureEval :
    SimplicialCategoryProduct.obj discreteBC₂.{u} closureE.{u} ⟶ closureB.{u} where
  obj p := p.2.idx
  map p q := closureEvalMap p q
  map_id p := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    have hid := simplicialProduct_eId_app p n
    change (closureEvalMap p p).app n ((eId SSet.{u + 1} p).app n PUnit.unit) =
      (eId SSet.{u + 1} p.2.idx).app n PUnit.unit
    rw [hid]
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    have _ : Quiver.IsThin (closureObj p.2.idx).Carrier := (closureObj p.2.idx).thin
    exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))
  map_comp p q r := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext
    rintro ⟨⟨g₁, α₁⟩, ⟨g₂, α₂⟩⟩
    have hThin : Quiver.IsThin (closureObj r.2.idx).Carrier := (closureObj r.2.idx).thin
    have hcomp := simplicialProduct_eComp_app p q r n ((g₁, α₁), (g₂, α₂))
    have hRhs : ((closureEvalMap p q ⊗ₘ closureEvalMap q r).app n ((g₁, α₁), (g₂, α₂))) =
        ((closureEvalMap p q).app n (g₁, α₁), (closureEvalMap q r).app n (g₂, α₂)) :=
      Prod.ext
        (congr($(CartesianMonoidalCategory.tensorHom_fst
          (closureEvalMap p q) (closureEvalMap q r)).app n ((g₁, α₁), (g₂, α₂))))
        (congr($(CartesianMonoidalCategory.tensorHom_snd
          (closureEvalMap p q) (closureEvalMap q r)).app n ((g₁, α₁), (g₂, α₂))))
    change (closureEvalMap p r).app n ((eComp SSet.{u + 1} p q r).app n ((g₁, α₁), (g₂, α₂))) =
      (eComp SSet.{u + 1} p.2.idx q.2.idx r.2.idx).app n
        ((closureEvalMap p q ⊗ₘ closureEvalMap q r).app n ((g₁, α₁), (g₂, α₂)))
    rw [hcomp, hRhs]
    rcases g₁ with ⟨_ | _⟩ <;> rcases g₂ with ⟨_ | _⟩
    · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))
    · refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦
        Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))
      exact congrArg Core.mk (by
        change p.2.A ⋙ (α₁.obj i).of.F ⋙ (α₂.obj i).of.F = (α₁.obj i).of.F ⋙ q.2.A ⋙ (α₂.obj i).of.F
        change (p.2.A ⋙ (α₁.obj i).of.F) ⋙ (α₂.obj i).of.F = _
        rw [(α₁.obj i).of.eqv]; rfl)
    · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦
        Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))
    · refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦
        Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))
      exact congrArg Core.mk (by
        change (α₁.obj i).of.F ⋙ (α₂.obj i).of.F =
          (p.2.A ⋙ (α₁.obj i).of.F) ⋙ (q.2.A ⋙ (α₂.obj i).of.F)
        calc (α₁.obj i).of.F ⋙ (α₂.obj i).of.F
            = 𝟭 _ ⋙ (α₁.obj i).of.F ⋙ (α₂.obj i).of.F := rfl
          _ = (p.2.A ⋙ p.2.A) ⋙ (α₁.obj i).of.F ⋙ (α₂.obj i).of.F := by rw [p.2.aa]
          _ = p.2.A ⋙ (p.2.A ⋙ (α₁.obj i).of.F) ⋙ (α₂.obj i).of.F := rfl
          _ = p.2.A ⋙ ((α₁.obj i).of.F ⋙ q.2.A) ⋙ (α₂.obj i).of.F := by rw [(α₁.obj i).of.eqv]
          _ = (p.2.A ⋙ (α₁.obj i).of.F) ⋙ (q.2.A ⋙ (α₂.obj i).of.F) := rfl)

/-- The class of Bergner weak equivalences (`SimplicialFunctor.IsGeometricEquivalence`) in
`SmallSimplicialCategory.{u + 1}`. -/
def bergnerW : MorphismProperty SmallSimplicialCategory.{u + 1} :=
  fun _ _ F ↦ SimplicialFunctor.IsGeometricEquivalence F

/-- The functor `D ↦ C × D` on `SmallSimplicialCategory.{u + 1}`. -/
def prodLeft (C : SmallSimplicialCategory.{u + 1}) :
    SmallSimplicialCategory.{u + 1} ⥤ SmallSimplicialCategory.{u + 1} where
  obj D := SimplicialCategoryProduct.obj C D
  map G := SimplicialCategoryProduct.map (𝟙 C) G
  map_id D := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit C D)
    · simp
    · simp
  map_comp F G := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit C _)
    · simp
    · simp

theorem π₀ProdEquiv_homMk {C D : SmallSimplicialCategory.{u + 1}}
    {c₁ c₂ : C} {d₁ d₂ : D}
    (f₁ : (c₁ ⟶[SSet.{u + 1}] c₂) _⦋0⦌) (f₂ : (d₁ ⟶[SSet.{u + 1}] d₂) _⦋0⦌) :
    π₀ProdEquiv (c₁ ⟶[SSet.{u + 1}] c₂) (d₁ ⟶[SSet.{u + 1}] d₂)
      (homMk (C := SimplicialCategoryProduct.obj C D) (x := (c₁, d₁)) (y := (c₂, d₂)) (f₁, f₂)) =
      (homMk f₁, homMk f₂) :=
  π₀ProdEquiv_mk (c₁ ⟶[SSet.{u + 1}] c₂) (d₁ ⟶[SSet.{u + 1}] d₂) (f₁, f₂)

private theorem componentFunctor_comp' {C D E : SmallSimplicialCategory.{u + 1}}
    (F : C ⟶ D) (G : D ⟶ E) :
    componentFunctor (F ≫ G) = componentFunctor F ⋙ componentFunctor G :=
  componentFunctor_comp F G

/-- `prodLeft C` preserves Bergner equivalences (`bergnerW`). -/
theorem prodLeft_preserves_bergnerW (C : SmallSimplicialCategory.{u + 1})
    {D₁ D₂ : SmallSimplicialCategory.{u + 1}} (G : D₁ ⟶ D₂)
    (hG : bergnerW G) : bergnerW ((prodLeft C).map G) := by
  obtain ⟨hFF, hEss⟩ := (SimplicialFunctor.isGeometricEquivalence_iff G).1 hG
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · rw [SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hFF ⊢
    intro x y
    change IsIso (toSimplicialGeometricHomotopyCategory.map
      ((SimplicialCategoryProduct.map (𝟙 C) G).map x y))
    rw [SimplicialCategoryProduct.map_hom]
    have _ : IsIso (toSimplicialGeometricHomotopyCategory.map
        ((EnrichedFunctor.id SSet.{u + 1} C).map x.1 y.1)) := by
      change IsIso (toSimplicialGeometricHomotopyCategory.map (𝟙 _))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    have _ : IsIso (toSimplicialGeometricHomotopyCategory.map (G.map x.2 y.2)) := hFF x.2 y.2
    have hsq := CategoryTheory.Functor.LaxMonoidal.μ_natural
      toSimplicialGeometricHomotopyCategory ((EnrichedFunctor.id SSet.{u + 1} C).map x.1 y.1)
      (G.map x.2 y.2)
    have _ : IsIso (CategoryTheory.Functor.LaxMonoidal.μ toSimplicialGeometricHomotopyCategory
        (x.1 ⟶[SSet.{u + 1}] y.1) (x.2 ⟶[SSet.{u + 1}] y.2) ≫
        toSimplicialGeometricHomotopyCategory.map
          ((EnrichedFunctor.id SSet.{u + 1} C).map x.1 y.1 ⊗ₘ G.map x.2 y.2)) := by
      rw [← hsq]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (CategoryTheory.Functor.LaxMonoidal.μ toSimplicialGeometricHomotopyCategory _ _) _
  · constructor
    intro y
    let c : C := y.1
    let d : D₂ := y.2
    obtain ⟨x, ⟨e⟩⟩ := hEss.mem_essImage (of d)
    let x' : D₁ := x
    obtain ⟨f, hf⟩ := homMk_surjective (G.obj x') d e.hom
    obtain ⟨g, hg⟩ := homMk_surjective d (G.obj x') e.inv
    let idc : (c ⟶[SSet.{u + 1}] c) _⦋0⦌ := (eId SSet.{u + 1} c).app (op ⦋0⦌) PUnit.unit
    refine ⟨of (C := SimplicialCategoryProduct.obj C D₁) (c, x'), ⟨{
      hom := homMk (C := SimplicialCategoryProduct.obj C D₂) (x := (c, G.obj x')) (y := (c, d)) (idc, f)
      inv := homMk (C := SimplicialCategoryProduct.obj C D₂) (x := (c, d)) (y := (c, G.obj x')) (idc, g)
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩⟩
    · rw [homMk_comp (C := SimplicialCategoryProduct.obj C D₂)]
      refine Eq.trans ?_ (homMk_id (C := SimplicialCategoryProduct.obj C D₂) (c, G.obj x'))
      apply (π₀ProdEquiv (c ⟶[SSet.{u + 1}] c) (G.obj x' ⟶[SSet.{u + 1}] G.obj x')).injective
      rw [simplicialProduct_eComp_app, simplicialProduct_eId_app]
      dsimp only
      rw [π₀ProdEquiv_homMk, π₀ProdEquiv_homMk]
      apply Prod.ext
      · change homMk ((eComp SSet.{u + 1} c c c).app (op ⦋0⦌) (idc, idc)) = homMk idc
        rw [← homMk_comp, homMk_id, Category.id_comp]
      · change homMk ((eComp SSet.{u + 1} (G.obj x') d (G.obj x')).app (op ⦋0⦌) (f, g)) =
          homMk ((eId SSet.{u + 1} (G.obj x')).app (op ⦋0⦌) PUnit.unit)
        rw [← homMk_comp, homMk_id, hf, hg, e.hom_inv_id]
        rfl
    · rw [homMk_comp (C := SimplicialCategoryProduct.obj C D₂)]
      refine Eq.trans ?_ (homMk_id (C := SimplicialCategoryProduct.obj C D₂) (c, d))
      apply (π₀ProdEquiv (c ⟶[SSet.{u + 1}] c) (d ⟶[SSet.{u + 1}] d)).injective
      rw [simplicialProduct_eComp_app, simplicialProduct_eId_app]
      dsimp only
      rw [π₀ProdEquiv_homMk, π₀ProdEquiv_homMk]
      apply Prod.ext
      · change homMk ((eComp SSet.{u + 1} c c c).app (op ⦋0⦌) (idc, idc)) = homMk idc
        rw [← homMk_comp, homMk_id, Category.id_comp]
      · change homMk ((eComp SSet.{u + 1} d (G.obj x') d).app (op ⦋0⦌) (g, f)) =
          homMk ((eId SSet.{u + 1} d).app (op ⦋0⦌) PUnit.unit)
        rw [← homMk_comp, homMk_id, hf, hg, e.inv_hom_id]

/-- Descended left product functor `C × -` on the Bergner homotopy category `hCat_Δ`. -/
def hProdLeft (C : SmallSimplicialCategory.{u + 1}) :
    bergnerW.{u}.Localization ⥤ bergnerW.{u}.Localization :=
  Localization.lift (prodLeft C ⋙ bergnerW.{u}.Q)
    (fun _ _ G hG ↦ Localization.inverts bergnerW.{u}.Q bergnerW.{u} _
      (prodLeft_preserves_bergnerW C G hG))
    bergnerW.{u}.Q

/-- Witness isomorphism `Q ⋙ hProdLeft C ≅ prodLeft C ⋙ Q`. -/
def hProdLeftIso (C : SmallSimplicialCategory.{u + 1}) :
    bergnerW.{u}.Q ⋙ hProdLeft C ≅ prodLeft C ⋙ bergnerW.{u}.Q :=
  Localization.fac (prodLeft C ⋙ bergnerW.{u}.Q)
    (fun _ _ G hG ↦ Localization.inverts bergnerW.{u}.Q bergnerW.{u} _
      (prodLeft_preserves_bergnerW C G hG))
    bergnerW.{u}.Q

/-- The literal localized evaluation map in `hCat_Δ` from HTT Corollary A.3.4.14:
given any small simplicial category `E` with a strict evaluation `ev : discreteBC₂ × E ⟶ closureB`
and any test simplicial category `D`, map `f : D ⟶ E` in `hCat_Δ` to
`ev ∘ (id × f) : discreteBC₂ × D ⟶ closureB` in `hCat_Δ`. -/
def localizedEval (E : SmallSimplicialCategory.{u + 1})
    (ev : SimplicialCategoryProduct.obj discreteBC₂.{u} E ⟶ closureB.{u})
    (D : SmallSimplicialCategory.{u + 1})
    (f : bergnerW.{u}.Q.obj D ⟶ bergnerW.{u}.Q.obj E) :
    bergnerW.{u}.Q.obj (SimplicialCategoryProduct.obj discreteBC₂.{u} D) ⟶
      bergnerW.{u}.Q.obj closureB.{u} :=
  (hProdLeftIso discreteBC₂.{u}).inv.app D ≫
    (hProdLeft discreteBC₂.{u}).map f ≫
    (hProdLeftIso discreteBC₂.{u}).hom.app E ≫
    bergnerW.{u}.Q.map ev

/-- The quotient of `Cat.{v, v}` identifying naturally isomorphic functors. -/
structure IsoCatQuot : Type (v + 1) where
  cat : Cat.{v, v}

def functorIsoSetoid (C D : Cat.{v, v}) : Setoid (C ⥤ D) where
  r F G := Nonempty (F ≅ G)
  iseqv :=
    { refl := fun F ↦ ⟨Iso.refl F⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

instance isoCatQuotCategory : Category.{v} IsoCatQuot.{v} where
  Hom C D := Quotient (functorIsoSetoid C.cat D.cat)
  id C := Quotient.mk (functorIsoSetoid C.cat C.cat) (𝟭 C.cat)
  comp {C D E} :=
    Quotient.lift₂
      (fun F G ↦ Quotient.mk (functorIsoSetoid C.cat E.cat) (F ⋙ G))
      (fun F₁ G₁ F₂ G₂ ⟨e₁⟩ ⟨e₂⟩ ↦ Quotient.sound
        ⟨CategoryTheory.Functor.isoWhiskerRight e₁ G₁ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft F₂ e₂⟩)
  id_comp {C D} f := by
    induction f using Quotient.ind with
    | _ F => exact Quotient.sound ⟨CategoryTheory.Functor.leftUnitor F⟩
  comp_id {C D} f := by
    induction f using Quotient.ind with
    | _ F => exact Quotient.sound ⟨CategoryTheory.Functor.rightUnitor F⟩
  assoc {A B C D} f g h := by
    induction f using Quotient.ind with
    | _ F =>
    induction g using Quotient.ind with
    | _ G =>
    induction h using Quotient.ind with
    | _ H => exact Quotient.sound ⟨CategoryTheory.Functor.associator F G H⟩

/-- Projection `Cat.{v, v} ⥤ IsoCatQuot.{v}` sending every equivalence of categories to an
isomorphism. -/
def toIsoCatQuot : Cat.{v, v} ⥤ IsoCatQuot.{v} where
  obj C := ⟨C⟩
  map {C D} F := Quotient.mk (functorIsoSetoid C D) F.toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toIsoCatQuot_isIso_of_isEquivalence {C D : Cat.{v, v}} (F : C ⟶ D)
    [F.toFunctor.IsEquivalence] : IsIso (toIsoCatQuot.map F) := by
  let e := F.toFunctor.asEquivalence
  refine ⟨⟨Quotient.mk (functorIsoSetoid D C) e.inverse, ?_, ?_⟩⟩
  · exact Quotient.sound ⟨e.unitIso.symm⟩
  · exact Quotient.sound ⟨e.counitIso⟩

/-- Left product functor `K × -` on `IsoCatQuot.{v}`. -/
def isoProdLeft (K : Cat.{v, v}) : IsoCatQuot.{v} ⥤ IsoCatQuot.{v} where
  obj C := ⟨Cat.of (K × C.cat)⟩
  map {C D} :=
    Quotient.lift
      (fun F ↦ Quotient.mk (functorIsoSetoid (Cat.of (K × C.cat)) (Cat.of (K × D.cat)))
        ((𝟭 K).prod F))
      (fun F₁ F₂ ⟨e⟩ ↦ Quotient.sound ⟨NatIso.ofComponents
        (fun p ↦ Iso.prod (Iso.refl p.1) (e.app p.2))
        (fun f ↦ by
          apply Prod.ext
          · simp
          · exact e.hom.naturality f.2)⟩)
  map_id C := Quotient.sound ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)⟩
  map_comp {C D E} f g := by
    induction f using Quotient.ind with
    | _ F =>
    induction g using Quotient.ind with
    | _ G =>
      exact Quotient.sound ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)⟩

/-- Component category functor `SmallSimplicialCategory ⥤ Cat`. -/
def componentCatFunctor : SmallSimplicialCategory.{u + 1} ⥤ Cat.{u + 1, u + 1} where
  obj C := Cat.of (ComponentCategory.{u + 1} C)
  map F := (componentFunctor F).toCatHom
  map_id C := by
    apply Cat.Hom.ext
    exact componentFunctor_id
  map_comp F G := by
    apply Cat.Hom.ext
    exact componentFunctor_comp F G

/-- `componentCatFunctor ⋙ toIsoCatQuot` inverts all Bergner equivalences `bergnerW`. -/
theorem componentCatFunctor_inverts_bergnerW :
    bergnerW.{u}.IsInvertedBy (componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1}) := by
  intro C D F hF
  obtain ⟨hFF, hEss⟩ := (SimplicialFunctor.isGeometricEquivalence_iff F).1 hF
  have _ : (componentCatFunctor.map F).toFunctor.IsEquivalence :=
    (SimplicialFunctor.IsFullyFaithful.isEquivalence_iff F hFF).2 hEss
  exact toIsoCatQuot_isIso_of_isEquivalence (componentCatFunctor.map F)

/-- Descended component-category functor `hComp : hCat_Δ ⥤ IsoCatQuot.{u + 1}`. -/
def hComp : bergnerW.{u}.Localization ⥤ IsoCatQuot.{u + 1} :=
  Localization.lift (componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1})
    componentCatFunctor_inverts_bergnerW.{u} bergnerW.{u}.Q

/-- Witness isomorphism `Q ⋙ hComp ≅ componentCatFunctor ⋙ toIsoCatQuot`. -/
def hCompIso : bergnerW.{u}.Q ⋙ hComp.{u} ≅ componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1} :=
  Localization.fac (componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1})
    componentCatFunctor_inverts_bergnerW.{u} bergnerW.{u}.Q

/-- Component-category comparison isomorphism for binary products of small simplicial categories. -/
def componentProdIso (C D : SmallSimplicialCategory.{u + 1}) :
    Cat.of (ComponentCategory.{u + 1} (SimplicialCategoryProduct.obj C D)) ≅
      Cat.of (ComponentCategory.{u + 1} C × ComponentCategory.{u + 1} D) where
  hom :=
    ({ obj := fun p ↦ (of p.1, of p.2)
       map := fun {p q} f ↦ π₀ProdEquiv (p.1 ⟶[SSet.{u + 1}] q.1) (p.2 ⟶[SSet.{u + 1}] q.2) f
       map_id := fun p ↦ by
         let p' : SimplicialCategoryProduct.obj C D := p
         change π₀ProdEquiv (p'.1 ⟶[SSet.{u + 1}] p'.1) (p'.2 ⟶[SSet.{u + 1}] p'.2) (𝟙 (of p')) = _
         rw [← homMk_id (C := SimplicialCategoryProduct.obj C D) p', simplicialProduct_eId_app,
           π₀ProdEquiv_homMk]
         exact Prod.ext (homMk_id p'.1) (homMk_id p'.2)
       map_comp := fun {p q r} f g ↦ by
         obtain ⟨⟨f₁, f₂⟩, rfl⟩ := homMk_surjective (C := SimplicialCategoryProduct.obj C D) p q f
         obtain ⟨⟨g₁, g₂⟩, rfl⟩ := homMk_surjective (C := SimplicialCategoryProduct.obj C D) q r g
         rw [homMk_comp (C := SimplicialCategoryProduct.obj C D), simplicialProduct_eComp_app,
           π₀ProdEquiv_homMk, π₀ProdEquiv_homMk, π₀ProdEquiv_homMk]
         exact Prod.ext (homMk_comp f₁ g₁).symm (homMk_comp f₂ g₂).symm } :
      ComponentCategory.{u + 1} (SimplicialCategoryProduct.obj C D) ⥤
        ComponentCategory.{u + 1} C × ComponentCategory.{u + 1} D).toCatHom
  inv :=
    ({ obj := fun p ↦ of (C := SimplicialCategoryProduct.obj C D) (p.1, p.2)
       map := fun {p q} f ↦
         let p1 : C := p.1; let p2 : D := p.2
         let q1 : C := q.1; let q2 : D := q.2
         (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] q1) (p2 ⟶[SSet.{u + 1}] q2)).symm f
       map_id := fun p ↦ by
         let p1 : C := p.1; let p2 : D := p.2
         apply (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] p1) (p2 ⟶[SSet.{u + 1}] p2)).injective
         rw [Equiv.apply_symm_apply]
         refine Eq.trans ?_ (congrArg
           (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] p1) (p2 ⟶[SSet.{u + 1}] p2))
           (homMk_id (C := SimplicialCategoryProduct.obj C D) (p1, p2)))
         rw [simplicialProduct_eId_app, π₀ProdEquiv_homMk]
         exact Prod.ext (homMk_id p1).symm (homMk_id p2).symm
       map_comp := fun {p q r} f g ↦ by
         let p1 : C := p.1; let p2 : D := p.2
         let q1 : C := q.1; let q2 : D := q.2
         let r1 : C := r.1; let r2 : D := r.2
         obtain ⟨f₁, hf₁⟩ := homMk_surjective p1 q1 f.1
         obtain ⟨f₂, hf₂⟩ := homMk_surjective p2 q2 f.2
         obtain ⟨g₁, hg₁⟩ := homMk_surjective q1 r1 g.1
         obtain ⟨g₂, hg₂⟩ := homMk_surjective q2 r2 g.2
         apply (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] r1) (p2 ⟶[SSet.{u + 1}] r2)).injective
         rw [Equiv.apply_symm_apply]
         have hf : (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] q1) (p2 ⟶[SSet.{u + 1}] q2)).symm f =
             homMk (C := SimplicialCategoryProduct.obj C D) (x := (p1, p2)) (y := (q1, q2)) (f₁, f₂) := by
           apply (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] q1) (p2 ⟶[SSet.{u + 1}] q2)).injective
           rw [Equiv.apply_symm_apply, π₀ProdEquiv_homMk]
           exact Prod.ext hf₁.symm hf₂.symm
         have hg : (π₀ProdEquiv (q1 ⟶[SSet.{u + 1}] r1) (q2 ⟶[SSet.{u + 1}] r2)).symm g =
             homMk (C := SimplicialCategoryProduct.obj C D) (x := (q1, q2)) (y := (r1, r2)) (g₁, g₂) := by
           apply (π₀ProdEquiv (q1 ⟶[SSet.{u + 1}] r1) (q2 ⟶[SSet.{u + 1}] r2)).injective
           rw [Equiv.apply_symm_apply, π₀ProdEquiv_homMk]
           exact Prod.ext hg₁.symm hg₂.symm
         have hcomp : homMk (C := SimplicialCategoryProduct.obj C D) (x := (p1, p2)) (y := (q1, q2)) (f₁, f₂) ≫
             homMk (C := SimplicialCategoryProduct.obj C D) (x := (q1, q2)) (y := (r1, r2)) (g₁, g₂) =
             homMk (C := SimplicialCategoryProduct.obj C D) (x := (p1, p2)) (y := (r1, r2))
               ((eComp SSet.{u + 1} p1 q1 r1).app (op ⦋0⦌) (f₁, g₁),
                (eComp SSet.{u + 1} p2 q2 r2).app (op ⦋0⦌) (f₂, g₂)) := by
           rw [homMk_comp (C := SimplicialCategoryProduct.obj C D), simplicialProduct_eComp_app]
         rw [hf, hg, hcomp, π₀ProdEquiv_homMk]
         exact Prod.ext
           (by change f.1 ≫ g.1 = _; rw [← hf₁, ← hg₁, homMk_comp])
           (by change f.2 ≫ g.2 = _; rw [← hf₂, ← hg₂, homMk_comp]) } :
      ComponentCategory.{u + 1} C × ComponentCategory.{u + 1} D ⥤
        ComponentCategory.{u + 1} (SimplicialCategoryProduct.obj C D)).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact (π₀ProdEquiv (p.1 ⟶[SSet.{u + 1}] q.1) (p.2 ⟶[SSet.{u + 1}] q.2)).symm_apply_apply f
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q f ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    let p1 : C := p.1; let p2 : D := p.2
    let q1 : C := q.1; let q2 : D := q.2
    exact (π₀ProdEquiv (p1 ⟶[SSet.{u + 1}] q1) (p2 ⟶[SSet.{u + 1}] q2)).apply_symm_apply f

/-- Natural isomorphism `prodLeft C ⋙ componentCatFunctor ≅ componentCatFunctor ⋙ (C × -)` in
`IsoCatQuot`. -/
def componentProdNatIso (C : SmallSimplicialCategory.{u + 1}) :
    prodLeft C ⋙ componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1} ≅
      componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1} ⋙
        isoProdLeft (Cat.of (ComponentCategory.{u + 1} C)) :=
  NatIso.ofComponents
    (fun D ↦ toIsoCatQuot.mapIso (componentProdIso C D))
    (fun {D₁ D₂} G ↦ by
      apply Quotient.sound
      refine ⟨NatIso.ofComponents
        (fun p ↦ Iso.refl (of (C := C) p.1, of (C := D₂) (G.obj p.2)))
        (fun {p q} f ↦ ?_)⟩
      obtain ⟨⟨f₁, f₂⟩, rfl⟩ := homMk_surjective (C := SimplicialCategoryProduct.obj C D₁) p q f
      simp only [Iso.refl_hom]
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change π₀ProdEquiv (p.1 ⟶[SSet.{u + 1}] q.1) (G.obj p.2 ⟶[SSet.{u + 1}] G.obj q.2)
          ((componentFunctor (SimplicialCategoryProduct.map (𝟙 C) G)).map
            (homMk (C := SimplicialCategoryProduct.obj C D₁) (x := p) (y := q) (f₁, f₂))) =
        ((π₀ProdEquiv (p.1 ⟶[SSet.{u + 1}] q.1) (p.2 ⟶[SSet.{u + 1}] q.2)
            (homMk (C := SimplicialCategoryProduct.obj C D₁) (x := p) (y := q) (f₁, f₂))).1,
         (componentFunctor G).map
           (π₀ProdEquiv (p.1 ⟶[SSet.{u + 1}] q.1) (p.2 ⟶[SSet.{u + 1}] q.2)
             (homMk (C := SimplicialCategoryProduct.obj C D₁) (x := p) (y := q) (f₁, f₂))).2)
      rw [componentFunctor_map_homMk, π₀ProdEquiv_homMk, componentFunctor_map_homMk]
      have hmap : ((SimplicialCategoryProduct.map (𝟙 C) G).map p q).app (op ⦋0⦌) (f₁, f₂) =
          (f₁, (G.map p.2 q.2).app (op ⦋0⦌) f₂) := by
        rw [SimplicialCategoryProduct.map_hom]
        exact Prod.ext
          (congr($(CartesianMonoidalCategory.tensorHom_fst ((𝟙 C : C ⟶ C).map p.1 q.1) (G.map p.2 q.2)).app
            (op ⦋0⦌) (f₁, f₂)))
          (congr($(CartesianMonoidalCategory.tensorHom_snd ((𝟙 C : C ⟶ C).map p.1 q.1) (G.map p.2 q.2)).app
            (op ⦋0⦌) (f₁, f₂)))
      rw [hmap, π₀ProdEquiv_homMk])

/-- Explicit `Localization.Lifting` instance for `hProdLeft C ⋙ hComp`. -/
@[instance_reducible]
def liftingProdComp (C : SmallSimplicialCategory.{u + 1}) :
    Localization.Lifting bergnerW.{u}.Q bergnerW.{u}
      (prodLeft C ⋙ componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1})
      (hProdLeft C ⋙ hComp.{u}) :=
  ⟨(CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (hProdLeftIso C) hComp.{u} ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (prodLeft C) hCompIso.{u}⟩

/-- Explicit `Localization.Lifting` instance for `hComp ⋙ isoProdLeft`. -/
@[instance_reducible]
def liftingCompProd (C : SmallSimplicialCategory.{u + 1}) :
    Localization.Lifting bergnerW.{u}.Q bergnerW.{u}
      (componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1} ⋙
        isoProdLeft (Cat.of (ComponentCategory.{u + 1} C)))
      (hComp.{u} ⋙ isoProdLeft (Cat.of (ComponentCategory.{u + 1} C))) :=
  ⟨(CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight hCompIso.{u} _ ≪≫
    CategoryTheory.Functor.associator _ _ _⟩

/-- `hComp` commutes with `hProdLeft C` up to natural isomorphism. -/
def hCompProdIso (C : SmallSimplicialCategory.{u + 1}) :
    hProdLeft C ⋙ hComp.{u} ≅
      hComp.{u} ⋙ isoProdLeft (Cat.of (ComponentCategory.{u + 1} C)) :=
  letI := liftingProdComp C
  letI := liftingCompProd C
  Localization.liftNatIso bergnerW.{u}.Q bergnerW.{u}
    (prodLeft C ⋙ componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1})
    (componentCatFunctor.{u} ⋙ toIsoCatQuot.{u + 1} ⋙
      isoProdLeft (Cat.of (ComponentCategory.{u + 1} C)))
    (hProdLeft C ⋙ hComp.{u})
    (hComp.{u} ⋙ isoProdLeft (Cat.of (ComponentCategory.{u + 1} C)))
    (componentProdNatIso C)

theorem hCompProdIso_hom_app (C D : SmallSimplicialCategory.{u + 1}) :
    (hCompProdIso C).hom.app (bergnerW.{u}.Q.obj D) =
      hComp.{u}.map ((hProdLeftIso C).hom.app D) ≫
        hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C D) ≫
        toIsoCatQuot.map (componentProdIso C D).hom ≫
        (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C))).map (hCompIso.{u}.inv.app D) := by
  let _ := liftingProdComp C
  let _ := liftingCompProd C
  simp [hCompProdIso, liftingProdComp, liftingCompProd, componentProdNatIso, prodLeft,
    Category.assoc]

/-- Connected-components simplicial functor `pi0Small : closureB ⟶ discreteEndBool`. -/
def pi0Small : closureB.{u} ⟶ discreteEndBool.{u + 1} where
  obj _ := EndBool.pt
  map i j :=
    { app _ := ↾fun α ↦ ULift.up (boolAction
        (closureChunk_unequal ⟨i, rfl⟩)
        (closureChunk_unequal ⟨j, rfl⟩) (α.obj 0).of)
      naturality n m θ := by
        apply ConcreteCategory.hom_ext
        intro α
        let k : Fin (n.unop.len + 1) := θ.unop.toOrderHom 0
        have hIso : (α.obj 0).of ≅ (α.obj k).of := (α.map (homOfLE (Fin.zero_le k))).iso
        exact congrArg ULift.up (boolAction_eq_of_natIso _ _ hIso).symm }
  map_id i := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    exact congrArg ULift.up (boolAction_id (closureChunk_unequal ⟨i, rfl⟩))
  map_comp i j k := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
    exact congrArg ULift.up (boolAction_comp
      (closureChunk_unequal ⟨i, rfl⟩) (closureChunk_unequal ⟨j, rfl⟩)
      (closureChunk_unequal ⟨k, rfl⟩) (α.obj 0).of (β.obj 0).of)

/-- Small-model coherent transposition simplex into `closureB`. -/
def coherentSimplexSmall {n : ℕ} (c : ComposableArrows BC₂.{u + 1} n) :
    cosimplicialThickening.{u + 1}.obj ⦋n⦌ ⟶ closureB.{u} where
  obj _ := seedIndex.{u}
  map i j := nerveMap (pathCoreFunctor c i j)
  map_id i := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    refine CategoryTheory.Functor.ext (fun _ ↦ congrArg Core.mk (pathFunctor_id c i.as.down))
      (fun _ _ _ ↦ by
        have _ : Quiver.IsThin SeedWCarrier.{u} := (seedW.{u}).thin
        exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))
  map_comp i j k := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
    refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk (pathFunctor_comp c (α.obj r) (β.obj r)))
      (fun _ _ _ ↦ by
        have _ : Quiver.IsThin SeedWCarrier.{u} := (seedW.{u}).thin
        exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))

/-- Small-model coherent transposition map `nerve BC₂ ⟶ simplicialNerveFunctor.obj closureB`. -/
def coherentTranspositionSmall :
    nerve BC₂.{u + 1} ⟶ simplicialNerveFunctor.obj closureB.{u} where
  app _ := ↾coherentSimplexSmall
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext; intro c
    refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) (fun i j ↦ ?_)
    rcases i with ⟨⟨i⟩⟩; rcases j with ⟨⟨j⟩⟩
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro α
    refine CategoryTheory.Functor.ext (fun r ↦ congrArg Core.mk (pathFunctor_natural θ.unop c (α.obj r)))
      (fun _ _ _ ↦ by
        have _ : Quiver.IsThin SeedWCarrier.{u} := (seedW.{u}).thin
        exact Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))

/-- Adjunct simplicial functor `coherentAdj : C[N(BC₂)] ⟶ closureB`. -/
def coherentAdj : coherentRealization.obj bc₂Shape.{u} ⟶ closureB.{u} :=
  (coherentRealizationAdjunction.homEquiv bc₂Shape.{u} closureB.{u}).symm
    ((discreteSimplicialNerveIso BC₂.{u + 1}).inv ≫ coherentTranspositionSmall.{u})

/-- Terminal discrete simplicial category `D_pt = discrete(PUnit)` used as test object in
HTT Corollary A.3.4.14. -/
abbrev D_pt : SmallSimplicialCategory.{u + 1} :=
  discreteSimplicialCategory (Cat.of (Discrete PUnit.{u + 2}))

/-- Unique simplicial functor from any small simplicial category to `D_pt`. -/
def toDPt (X : SmallSimplicialCategory.{u + 1}) : X ⟶ D_pt.{u} where
  obj _ := Discrete.mk PUnit.unit
  map _ _ :=
    { app _ := ↾fun _ ↦ 𝟙 (Discrete.mk PUnit.unit)
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The target morphism in `hCat_Δ` corresponding to the coherent transposition action:
`discreteBC₂ × D_pt --π₁--> discreteBC₂ <--counit-- C[N(BC₂)] --coherentAdj--> closureB`. -/
def coherentBergnerClass :
    bergnerW.{u}.Q.obj (SimplicialCategoryProduct.obj discreteBC₂.{u} D_pt.{u}) ⟶
      bergnerW.{u}.Q.obj closureB.{u} :=
  have _ : IsIso (bergnerW.{u}.Q.map bc₂Counit.{u}) :=
    Localization.inverts bergnerW.{u}.Q bergnerW.{u} bc₂Counit.{u} bc₂Counit_isGeometricEquivalence
  bergnerW.{u}.Q.map (SimplicialCategoryProduct.π₁ discreteBC₂.{u} D_pt.{u}) ≫
    inv (bergnerW.{u}.Q.map bc₂Counit.{u}) ≫
    bergnerW.{u}.Q.map coherentAdj.{u}

/-- General obstruction: no two functors `C ⥤ EndBool` sending an endomorphism `a : x₀ ⟶ x₀` to
`id` and `(!·)` respectively can be naturally isomorphic. -/
theorem no_natIso_id_not_endo {C : Type v} [SmallCategory C] {x₀ : C} (a : x₀ ⟶ x₀)
    (F G : C ⥤ EndBool.{v})
    (hF : F.map a = endBoolHom _root_.id)
    (hG : G.map a = endBoolHom (!·)) :
    ¬ Nonempty (F ≅ G) := by
  rintro ⟨e⟩
  have hnat := e.hom.naturality a
  rw [hF, hG] at hnat
  have hfalse : (show ULift.{v} (Bool → Bool) from e.hom.app x₀).down false =
      !((show ULift.{v} (Bool → Bool) from e.hom.app x₀).down false) :=
    congrFun (congrArg ULift.down hnat) false
  cases hval : (show ULift.{v} (Bool → Bool) from e.hom.app x₀).down false <;>
    simp [hval] at hfalse

def componentEndBoolMap {x y : discreteEndBool.{v}} (f : (x ⟶[SSet.{v}] y).π₀) :
    EndBool.pt ⟶ EndBool.pt :=
  SSet.π₀.lift _root_.id (fun _ _ e ↦ by
    have h0 : (x ⟶[SSet.{v}] y).δ 1 e.edge = e.edge :=
      discreteSimplicialHom_restrict (C := Cat.of EndBool.{v}) (x := x) (y := y)
        (SimplexCategory.δ 1).op e.edge
    have h1 : (x ⟶[SSet.{v}] y).δ 0 e.edge = e.edge :=
      discreteSimplicialHom_restrict (C := Cat.of EndBool.{v}) (x := x) (y := y)
        (SimplexCategory.δ 0).op e.edge
    exact e.src_eq.symm.trans (h0.trans (h1.symm.trans e.tgt_eq))) f

/-- Functor `ComponentCategory (discreteEndBool) ⥤ EndBool` extracting the underlying function on
`Bool` from each connected component of the constant hom space. -/
def componentEndBoolToEndBool : ComponentCategory.{v} discreteEndBool.{v} ⥤ EndBool.{v} where
  obj _ := EndBool.pt
  map {x y} f := componentEndBoolMap (x := x) (y := y) f
  map_id x := by
    let x' : discreteEndBool.{v} := x
    change componentEndBoolMap (x := x') (y := x') (𝟙 (of (C := discreteEndBool.{v}) x')) = _
    rw [← homMk_id (C := discreteEndBool.{v}) x']
    rfl
  map_comp {x y z} f g := by
    let x' : discreteEndBool.{v} := x
    let y' : discreteEndBool.{v} := y
    let z' : discreteEndBool.{v} := z
    obtain ⟨f₀, rfl⟩ := homMk_surjective (C := discreteEndBool.{v}) x' y' f
    obtain ⟨g₀, rfl⟩ := homMk_surjective (C := discreteEndBool.{v}) y' z' g
    change componentEndBoolMap (x := x') (y := z')
      (homMk (C := discreteEndBool.{v}) f₀ ≫ homMk (C := discreteEndBool.{v}) g₀) = _
    rw [homMk_comp (C := discreteEndBool.{v})]
    rfl

/-- Helper: constructing the loop endomorphism `loopTrue : x₀ ⟶ x₀` in
`ComponentCategory (coherentRealization.obj bc₂Shape)` corresponding to the generator `true : BC₂`,
together with its evaluations under `bc₂Counit` and `coherentAdj`. -/
theorem exists_bc₂_coherent_loop :
    ∃ (x₀ : ComponentCategory.{u + 1} (coherentRealization.obj bc₂Shape.{u}))
      (loopTrue : x₀ ⟶ x₀),
      (componentFunctor bc₂Counit.{u}).map loopTrue =
        homMk (C := discreteBC₂.{u}) (x := (PUnit.unit : discreteBC₂.{u}))
          (y := (PUnit.unit : discreteBC₂.{u})) bc₂True ∧
      (componentFunctor coherentAdj.{u} ⋙ componentFunctor pi0Small.{u} ⋙
          componentEndBoolToEndBool.{u + 1}).map loopTrue =
        endBoolHom (!·) := by
  let c₁ : ComposableArrows BC₂.{u + 1} 1 :=
    ComposableArrows.mk₁ (X₀ := PUnit.unit) (X₁ := PUnit.unit) bc₂True
  let σ₁ : bc₂Shape.{u} _⦋1⦌ := (discreteSimplicialNerveIso BC₂.{u + 1}).hom.app (op ⦋1⦌) c₁
  let γ : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ coherentRealization.obj bc₂Shape.{u} :=
    (coherentRealizationStdSimplexIso.app ⦋1⦌).inv ≫
      coherentRealization.map ((SSet.yonedaEquiv (X := bc₂Shape.{u}) (n := ⦋1⦌)).symm σ₁)
  let v0 : SimplicialThickening (ULift.{u + 1} (Fin 2)) := ⟨⟨0⟩⟩
  let v1 : SimplicialThickening (ULift.{u + 1} (Fin 2)) := ⟨⟨1⟩⟩
  have hSub0 : Subsingleton (bc₂Shape.{u} _⦋0⦌) := by
    refine ⟨fun a b ↦ ?_⟩
    have hInv : ∀ x : bc₂Shape.{u} _⦋0⦌,
        (discreteSimplicialNerveIso BC₂.{u + 1}).hom.app (op ⦋0⦌)
          ((discreteSimplicialNerveIso BC₂.{u + 1}).inv.app (op ⦋0⦌) x) = x :=
      fun x ↦ congr($(Iso.inv_hom_id_app (discreteSimplicialNerveIso BC₂.{u + 1}) (op ⦋0⦌)) x)
    rw [← hInv a, ← hInv b]
    congr 1
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j h ↦ ?_)
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    have h0 : h = 𝟙 (0 : Fin 1) := Subsingleton.elim _ _
    rw [h0, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    simp
  have hSubObj : Subsingleton (coherentRealization.obj bc₂Shape.{u}) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective bc₂Shape.{u} a
    obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective bc₂Shape.{u} b
    rw [Subsingleton.elim x y]
  have hvEq : γ.obj v0 = γ.obj v1 := Subsingleton.elim _ _
  let p01 : SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 2)) (ULift.up.{u + 1} 1) :=
    SimplicialThickening.Path.Icc (show ULift.up.{u + 1} (0 : Fin 2) ≤ ULift.up.{u + 1} 1 from
      Fin.zero_le 1)
  let e01 : LeanFormalizations.Quasicategories.SimplicialComponents.of
      (C := cosimplicialThickening.{u + 1}.obj ⦋1⦌) v0 ⟶
      LeanFormalizations.Quasicategories.SimplicialComponents.of v1 :=
    homMk (nerveEquiv.symm p01)
  let x₀ : ComponentCategory.{u + 1} (coherentRealization.obj bc₂Shape.{u}) :=
    LeanFormalizations.Quasicategories.SimplicialComponents.of (γ.obj v0)
  let loopTrue : x₀ ⟶ x₀ :=
    (componentFunctor γ).map e01 ≫
      eqToHom (congrArg LeanFormalizations.Quasicategories.SimplicialComponents.of hvEq.symm)
  have map_eqToHom' : ∀ {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
      (F : C ⥤ D) {a b : C} (h : a = b), F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro C D _ _ F a b h; subst h; simp
  refine ⟨x₀, loopTrue, ?_, ?_⟩
  · have hCounitGen : γ ≫ bc₂Counit.{u} = discreteNerveChain c₁ := by
      have h := coherentRealizationAdjunction_generator bc₂Counit.{u}
        ((SSet.yonedaEquiv (X := bc₂Shape.{u}) (n := ⦋1⦌)).symm σ₁)
      have hId : coherentRealizationAdjunction.homEquiv _ _ bc₂Counit.{u} = 𝟙 bc₂Shape.{u} :=
        ((coherentRealizationAdjunction.homEquiv _ _).eq_symm_apply).mp
          (by rw [Adjunction.homEquiv_symm_id])
      rw [hId] at h
      have h' : γ ≫ bc₂Counit.{u} = σ₁ := by
        simpa [γ, Category.assoc, Equiv.apply_symm_apply] using h.symm
      have hσ : σ₁ = discreteNerveChain c₁ := by
        dsimp only [σ₁]
        rw [discreteSimplicialNerveIso_hom]
        rfl
      exact h'.trans hσ
    have hMap : (componentFunctor γ ⋙ componentFunctor bc₂Counit.{u}).map e01 =
        homMk (C := discreteBC₂.{u}) (x := (PUnit.unit : discreteBC₂.{u}))
          (y := (PUnit.unit : discreteBC₂.{u})) bc₂True := by
      rw [← componentFunctor_comp', hCounitGen]
      rfl
    change (componentFunctor bc₂Counit.{u}).map ((componentFunctor γ).map e01 ≫ eqToHom _) = _
    rw [CategoryTheory.Functor.map_comp, map_eqToHom']
    simpa [Category.comp_id] using hMap
  · have hAdjGen : γ ≫ coherentAdj.{u} = coherentSimplexSmall c₁ := by
      have h := coherentRealizationAdjunction_generator coherentAdj.{u}
        ((SSet.yonedaEquiv (X := bc₂Shape.{u}) (n := ⦋1⦌)).symm σ₁)
      have hEq : coherentRealizationAdjunction.homEquiv _ _ coherentAdj.{u} =
          (discreteSimplicialNerveIso BC₂.{u + 1}).inv ≫ coherentTranspositionSmall.{u} :=
        Equiv.apply_symm_apply _ _
      rw [hEq] at h
      have h1 : γ ≫ coherentAdj.{u} =
          ((discreteSimplicialNerveIso BC₂.{u + 1}).inv ≫
            coherentTranspositionSmall.{u}).app (op ⦋1⦌) σ₁ := by
        simpa [γ, Category.assoc, Equiv.apply_symm_apply] using h.symm
      have h2 : ((discreteSimplicialNerveIso BC₂.{u + 1}).inv ≫
          coherentTranspositionSmall.{u}).app (op ⦋1⦌) σ₁ = coherentSimplexSmall c₁ := by
        change coherentTranspositionSmall.{u}.app (op ⦋1⦌)
          (((discreteSimplicialNerveIso BC₂.{u + 1}).hom ≫
            (discreteSimplicialNerveIso BC₂.{u + 1}).inv).app (op ⦋1⦌) c₁) = _
        rw [Iso.hom_inv_id]
        rfl
      exact h1.trans h2
    have hpts : pathPts p01 = [0, 1] := by
      apply eq_of_pairwise_lt_of_mem_iff (pairwise_lt_pathPts _)
        (List.pairwise_cons.mpr ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact Nat.zero_lt_one,
          List.pairwise_singleton _ _⟩)
      intro k
      rw [mem_pathPts, SimplicialThickening.Path.Icc_I]
      fin_cases k <;> simp
    have hF : pathFunctor c₁ p01 = seedTransposition.{u} := by
      unfold pathFunctor
      rw [hpts]
      change chainStep c₁ 0 1 ⋙ 𝟭 SeedWCarrier.{u} = seedTransposition.{u}
      unfold chainStep
      rw [dite_eq_left (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)]
      rfl
    have hNot : boolAction (closureChunk_unequal ⟨seedIndex.{u}, rfl⟩)
        (closureChunk_unequal ⟨seedIndex.{u}, rfl⟩) seedTransposition.{u} = (!·) := by
      apply bool_eq_not_of_no_fixed
      intro b hfix
      let hW' := closureChunk_unequal ⟨seedIndex.{u}, rfl⟩
      let p := hW'.choose_spec.choose
      have hsurj : Function.Surjective p := hW'.choose_spec.choose_spec.1
      have hc : ∀ x y : SeedWCarrier.{u}, Nonempty (x ⟶ y) ↔ p x = p y :=
        hW'.choose_spec.choose_spec.2.1
      let x := (hsurj b).choose
      have hx : p (seedTransposition.obj x) = p x := by
        have hq : catComponentsMap seedTransposition (Quot.mk _ x) = Quot.mk _ x :=
          (unequalCompEquiv hW').injective (hfix.trans ((unequalCompEquiv hW').apply_symm_apply b).symm)
        exact congrArg (unequalCompEquiv hW') hq
      obtain ⟨f⟩ := (hc (seedTransposition.obj x) x).mpr hx
      have hcomp : component (seedTransposition.obj x).down = component x.down := f.down.down
      rw [seedTransposition_component] at hcomp
      cases hcx : component x.down <;> rw [hcx] at hcomp <;> cases hcomp
    have hCompMap : (componentFunctor γ ⋙ componentFunctor coherentAdj.{u} ⋙
        componentFunctor pi0Small.{u} ⋙ componentEndBoolToEndBool.{u + 1}).map e01 =
        endBoolHom (!·) := by
      rw [← CategoryTheory.Functor.assoc, ← componentFunctor_comp', hAdjGen]
      change ULift.up (boolAction (closureChunk_unequal ⟨seedIndex.{u}, rfl⟩)
        (closureChunk_unequal ⟨seedIndex.{u}, rfl⟩) (pathFunctor c₁ p01)) = ULift.up (!·)
      rw [hF, hNot]
    change (componentFunctor coherentAdj.{u} ⋙ componentFunctor pi0Small.{u} ⋙
        componentEndBoolToEndBool.{u + 1}).map ((componentFunctor γ).map e01 ≫ eqToHom _) = _
    rw [CategoryTheory.Functor.map_comp, map_eqToHom']
    simpa [Category.comp_id] using hCompMap

/-- **General refutation of printed HTT Corollary A.3.4.14 in `hCat_Δ`**:
for ANY small simplicial category `E : SmallSimplicialCategory.{u + 1}` equipped with ANY strict
simplicial evaluation `ev : discreteBC₂ × E ⟶ closureB` (in particular `closureE` with
`closureEval`), the localized evaluation map `localizedEval E ev D_pt` at the terminal test
category `D_pt` is NOT surjective onto `Hom_{hCat_Δ}(discreteBC₂ × D_pt, closureB)`. -/
theorem not_surjective_localizedEval (E : SmallSimplicialCategory.{u + 1})
    (ev : SimplicialCategoryProduct.obj discreteBC₂.{u} E ⟶ closureB.{u}) :
    ¬ Function.Surjective (localizedEval E ev D_pt.{u}) := by
  intro hSurj
  obtain ⟨f, hf⟩ := hSurj coherentBergnerClass.{u}
  let C_bc₂ : SmallSimplicialCategory.{u + 1} := discreteBC₂.{u}
  let X_coh : SmallSimplicialCategory.{u + 1} := coherentRealization.obj bc₂Shape.{u}
  let pairCounit : X_coh ⟶ SimplicialCategoryProduct.obj C_bc₂ D_pt.{u} :=
    SimplicialCategoryProduct.pair bc₂Counit.{u} (toDPt X_coh)
  have hPairEq : bergnerW.{u}.Q.map pairCounit ≫ localizedEval E ev D_pt.{u} f =
      bergnerW.{u}.Q.map coherentAdj.{u} := by
    rw [hf]
    dsimp only [coherentBergnerClass]
    rw [← Category.assoc, ← bergnerW.{u}.Q.map_comp, SimplicialCategoryProduct.pair_π₁]
    have _ : IsIso (bergnerW.{u}.Q.map bc₂Counit.{u}) :=
      Localization.inverts bergnerW.{u}.Q bergnerW.{u} bc₂Counit.{u} bc₂Counit_isGeometricEquivalence
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  -- Apply `hComp.map` to `hPairEq` and conjugate by `hCompIso` and `hCompProdIso`
  let φ_f : Cat.of (ComponentCategory.{u + 1} D_pt.{u}) ⟶ Cat.of (ComponentCategory.{u + 1} E) :=
    Cat.Hom.ofFunctor (Quotient.out
      ((hCompIso.{u}.inv.app D_pt.{u}) ≫ hComp.{u}.map f ≫ (hCompIso.{u}.hom.app E)))
  have hφ_f : toIsoCatQuot.map φ_f =
      (hCompIso.{u}.inv.app D_pt.{u}) ≫ hComp.{u}.map f ≫ (hCompIso.{u}.hom.app E) :=
    Quotient.out_eq _
  -- Transport `hComp.map (localizedEval E ev D_pt f)` into `IsoCatQuot`
  let G : ComponentCategory.{u + 1} D_pt.{u} ⥤ ComponentCategory.{u + 1} E := φ_f.toFunctor
  let prodHom : ComponentCategory.{u + 1} (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) ⥤
      ComponentCategory.{u + 1} C_bc₂ × ComponentCategory.{u + 1} D_pt.{u} :=
    (componentProdIso C_bc₂ D_pt.{u}).hom.toFunctor
  let prodInv : ComponentCategory.{u + 1} C_bc₂ × ComponentCategory.{u + 1} E ⥤
      ComponentCategory.{u + 1} (SimplicialCategoryProduct.obj C_bc₂ E) :=
    (componentProdIso C_bc₂ E).inv.toFunctor
  let F_lhs : ComponentCategory.{u + 1} X_coh ⥤ EndBool.{u + 1} :=
    componentFunctor pairCounit ⋙
      prodHom ⋙
      (𝟭 (ComponentCategory.{u + 1} C_bc₂)).prod G ⋙
      prodInv ⋙
      componentFunctor ev ⋙
      componentFunctor pi0Small.{u} ⋙
      componentEndBoolToEndBool.{u + 1}
  let F_rhs : ComponentCategory.{u + 1} X_coh ⥤ EndBool.{u + 1} :=
    componentFunctor coherentAdj.{u} ⋙
      componentFunctor pi0Small.{u} ⋙
      componentEndBoolToEndBool.{u + 1}
  have hQuotEq : Quotient.mk (functorIsoSetoid (Cat.of (ComponentCategory.{u + 1} X_coh))
        (Cat.of EndBool.{u + 1})) F_lhs =
      Quotient.mk (functorIsoSetoid (Cat.of (ComponentCategory.{u + 1} X_coh))
        (Cat.of EndBool.{u + 1})) F_rhs := by
    let tail : IsoCatQuot.mk (Cat.of (ComponentCategory.{u + 1} closureB.{u})) ⟶
        IsoCatQuot.mk (Cat.of EndBool.{u + 1}) :=
      toIsoCatQuot.map (componentCatFunctor.map pi0Small.{u} ≫ componentEndBoolToEndBool.toCatHom)
    have h1 := congrArg (fun m ↦
      hCompIso.{u}.inv.app X_coh ≫ hComp.{u}.map m ≫ hCompIso.{u}.hom.app closureB.{u} ≫ tail)
      hPairEq
    have hRHS : hCompIso.{u}.inv.app X_coh ≫ hComp.{u}.map (bergnerW.{u}.Q.map coherentAdj.{u}) ≫
        hCompIso.{u}.hom.app closureB.{u} =
        toIsoCatQuot.map (componentCatFunctor.map coherentAdj.{u}) := by
      have hnat := hCompIso.{u}.hom.naturality coherentAdj.{u}
      change hComp.{u}.map (bergnerW.{u}.Q.map coherentAdj.{u}) ≫ hCompIso.{u}.hom.app closureB.{u} =
        hCompIso.{u}.hom.app X_coh ≫ toIsoCatQuot.map (componentCatFunctor.map coherentAdj.{u}) at hnat
      rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hLHS_pair : hCompIso.{u}.inv.app X_coh ≫ hComp.{u}.map (bergnerW.{u}.Q.map pairCounit) ≫
        hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) =
        toIsoCatQuot.map (componentCatFunctor.map pairCounit) := by
      have hnat := hCompIso.{u}.hom.naturality pairCounit
      change hComp.{u}.map (bergnerW.{u}.Q.map pairCounit) ≫
        hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) =
        hCompIso.{u}.hom.app X_coh ≫ toIsoCatQuot.map (componentCatFunctor.map pairCounit) at hnat
      rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hLHS_ev : hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ E) ≫
        hComp.{u}.map (bergnerW.{u}.Q.map ev) ≫ hCompIso.{u}.hom.app closureB.{u} =
        toIsoCatQuot.map (componentCatFunctor.map ev) := by
      have hnat := hCompIso.{u}.hom.naturality ev
      change hComp.{u}.map (bergnerW.{u}.Q.map ev) ≫ hCompIso.{u}.hom.app closureB.{u} =
        hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E) ≫
          toIsoCatQuot.map (componentCatFunctor.map ev) at hnat
      rw [hnat, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hProdComm : hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) ≫
        hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u} ≫
          (hProdLeft C_bc₂).map f ≫ (hProdLeftIso C_bc₂).hom.app E) ≫
        hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E) =
        toIsoCatQuot.map (componentProdIso C_bc₂ D_pt.{u}).hom ≫
          (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (toIsoCatQuot.map φ_f) ≫
          toIsoCatQuot.map (componentProdIso C_bc₂ E).inv := by
      have hnat := (hCompProdIso C_bc₂).hom.naturality f
      have hAppD := hCompProdIso_hom_app C_bc₂ D_pt.{u}
      have hAppE := hCompProdIso_hom_app C_bc₂ E
      have hMid : hComp.{u}.map ((hProdLeft C_bc₂).map f) =
          (hCompProdIso C_bc₂).hom.app (bergnerW.{u}.Q.obj D_pt.{u}) ≫
          (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (hComp.{u}.map f) ≫
          (hCompProdIso C_bc₂).inv.app (bergnerW.{u}.Q.obj E) := by
        have hnat' : hComp.{u}.map ((hProdLeft C_bc₂).map f) ≫
            (hCompProdIso C_bc₂).hom.app (bergnerW.{u}.Q.obj E) =
            (hCompProdIso C_bc₂).hom.app (bergnerW.{u}.Q.obj D_pt.{u}) ≫
            (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (hComp.{u}.map f) := hnat
        calc hComp.{u}.map ((hProdLeft C_bc₂).map f)
            = hComp.{u}.map ((hProdLeft C_bc₂).map f) ≫
              𝟙 ((hProdLeft C_bc₂ ⋙ hComp.{u}).obj (bergnerW.{u}.Q.obj E)) :=
                (Category.comp_id _).symm
          _ = hComp.{u}.map ((hProdLeft C_bc₂).map f) ≫
              (hCompProdIso C_bc₂).hom.app (bergnerW.{u}.Q.obj E) ≫
              (hCompProdIso C_bc₂).inv.app (bergnerW.{u}.Q.obj E) := by
                rw [Iso.hom_inv_id_app]
          _ = (hComp.{u}.map ((hProdLeft C_bc₂).map f) ≫
              (hCompProdIso C_bc₂).hom.app (bergnerW.{u}.Q.obj E)) ≫
              (hCompProdIso C_bc₂).inv.app (bergnerW.{u}.Q.obj E) := by rw [Category.assoc]
          _ = _ := by rw [hnat', Category.assoc]
      have hAppEInv : (hCompProdIso C_bc₂).inv.app (bergnerW.{u}.Q.obj E) ≫
          hComp.{u}.map ((hProdLeftIso C_bc₂).hom.app E) ≫
          hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E) =
          (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (hCompIso.{u}.hom.app E) ≫
          toIsoCatQuot.map (componentProdIso C_bc₂ E).inv := by
        change ((hCompProdIso C_bc₂).app (bergnerW.{u}.Q.obj E)).inv ≫
          hComp.{u}.map ((hProdLeftIso C_bc₂).hom.app E) ≫
          hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E) = _
        rw [Iso.inv_comp_eq]
        change hComp.{u}.map ((hProdLeftIso C_bc₂).hom.app E) ≫
          hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E) =
          (hCompProdIso C_bc₂).hom.app (bergnerW.{u}.Q.obj E) ≫
          (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (hCompIso.{u}.hom.app E) ≫
          toIsoCatQuot.map (componentProdIso C_bc₂ E).inv
        rw [hAppE]
        simp only [Category.assoc]
        congr 2
        rw [← Category.assoc ((isoProdLeft _).map _), ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
          ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm
      have hCancelD : hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) ≫
          hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u}) ≫
          hComp.{u}.map ((hProdLeftIso C_bc₂).hom.app D_pt.{u}) ≫
          hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) = 𝟙 _ := by
        rw [← Category.assoc (hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u})),
          ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
      calc hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) ≫
            hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u} ≫
              (hProdLeft C_bc₂).map f ≫ (hProdLeftIso C_bc₂).hom.app E) ≫
            hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E)
          = (hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) ≫
              hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u}) ≫
              hComp.{u}.map ((hProdLeftIso C_bc₂).hom.app D_pt.{u}) ≫
              hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u})) ≫
            toIsoCatQuot.map (componentProdIso C_bc₂ D_pt.{u}).hom ≫
            (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map
              (hCompIso.{u}.inv.app D_pt.{u}) ≫
            (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (hComp.{u}.map f) ≫
            ((hCompProdIso C_bc₂).inv.app (bergnerW.{u}.Q.obj E) ≫
              hComp.{u}.map ((hProdLeftIso C_bc₂).hom.app E) ≫
              hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E)) := by
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hMid, hAppD]
              simp only [Category.assoc]
        _ = toIsoCatQuot.map (componentProdIso C_bc₂ D_pt.{u}).hom ≫
            ((isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map
              (hCompIso.{u}.inv.app D_pt.{u}) ≫
            (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (hComp.{u}.map f) ≫
            (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map
              (hCompIso.{u}.hom.app E)) ≫
            toIsoCatQuot.map (componentProdIso C_bc₂ E).inv := by
              rw [hCancelD, Category.id_comp, hAppEInv]
              simp only [Category.assoc]
        _ = toIsoCatQuot.map (componentProdIso C_bc₂ D_pt.{u}).hom ≫
            (isoProdLeft (Cat.of (ComponentCategory.{u + 1} C_bc₂))).map (toIsoCatQuot.map φ_f) ≫
            toIsoCatQuot.map (componentProdIso C_bc₂ E).inv := by
              rw [hφ_f, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hLHS_total : hCompIso.{u}.inv.app X_coh ≫
        hComp.{u}.map (bergnerW.{u}.Q.map pairCounit ≫ localizedEval E ev D_pt.{u} f) ≫
        hCompIso.{u}.hom.app closureB.{u} ≫ tail =
        Quotient.mk (functorIsoSetoid (Cat.of (ComponentCategory.{u + 1} X_coh))
          (Cat.of EndBool.{u + 1})) F_lhs := by
      dsimp only [localizedEval]
      have hsplit : bergnerW.{u}.Q.map pairCounit ≫
          (hProdLeftIso C_bc₂).inv.app D_pt.{u} ≫ (hProdLeft C_bc₂).map f ≫
          (hProdLeftIso C_bc₂).hom.app E ≫ bergnerW.{u}.Q.map ev =
          bergnerW.{u}.Q.map pairCounit ≫
          ((hProdLeftIso C_bc₂).inv.app D_pt.{u} ≫ (hProdLeft C_bc₂).map f ≫
            (hProdLeftIso C_bc₂).hom.app E) ≫
          bergnerW.{u}.Q.map ev := by simp only [Category.assoc]
      rw [hsplit, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      have hmid : hCompIso.{u}.inv.app X_coh ≫
          (hComp.{u}.map (bergnerW.{u}.Q.map pairCounit) ≫
            hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u} ≫
              (hProdLeft C_bc₂).map f ≫ (hProdLeftIso C_bc₂).hom.app E) ≫
            hComp.{u}.map (bergnerW.{u}.Q.map ev)) ≫
          hCompIso.{u}.hom.app closureB.{u} =
          (hCompIso.{u}.inv.app X_coh ≫ hComp.{u}.map (bergnerW.{u}.Q.map pairCounit) ≫
            hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u})) ≫
          (hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) ≫
            hComp.{u}.map ((hProdLeftIso C_bc₂).inv.app D_pt.{u} ≫
              (hProdLeft C_bc₂).map f ≫ (hProdLeftIso C_bc₂).hom.app E) ≫
            hCompIso.{u}.hom.app (SimplicialCategoryProduct.obj C_bc₂ E)) ≫
          (hCompIso.{u}.inv.app (SimplicialCategoryProduct.obj C_bc₂ E) ≫
            hComp.{u}.map (bergnerW.{u}.Q.map ev) ≫
            hCompIso.{u}.hom.app closureB.{u}) := by
        simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
      rw [← Category.assoc (hCompIso.{u}.inv.app X_coh), ← Category.assoc _ (hCompIso.{u}.hom.app closureB.{u}),
        Category.assoc (hCompIso.{u}.inv.app X_coh), hmid, hLHS_pair, hProdComm, hLHS_ev]
      exact Quotient.sound ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
        dsimp only [F_lhs, prodHom, prodInv, G, tail, toIsoCatQuot, componentCatFunctor, isoProdLeft]
        simp)⟩
    have hRHS_total : hCompIso.{u}.inv.app X_coh ≫
        hComp.{u}.map (bergnerW.{u}.Q.map coherentAdj.{u}) ≫
        hCompIso.{u}.hom.app closureB.{u} ≫ tail =
        Quotient.mk (functorIsoSetoid (Cat.of (ComponentCategory.{u + 1} X_coh))
          (Cat.of EndBool.{u + 1})) F_rhs := by
      rw [← Category.assoc (hCompIso.{u}.inv.app X_coh),
        ← Category.assoc _ (hCompIso.{u}.hom.app closureB.{u}),
        Category.assoc (hCompIso.{u}.inv.app X_coh), hRHS]
      exact Quotient.sound ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
        dsimp only [F_rhs, tail, toIsoCatQuot, componentCatFunctor]
        simp)⟩
    exact hLHS_total.symm.trans (h1.trans hRHS_total)
  obtain ⟨eNat⟩ := Quotient.exact hQuotEq
  obtain ⟨x₀, loopTrue, hCounitLoop, hAdjLoop⟩ := exists_bc₂_coherent_loop.{u}
  have hF_lhs_loop : F_lhs.map loopTrue = endBoolHom _root_.id := by
    let pt₀ : D_pt.{u} := Discrete.mk PUnit.unit
    let e₀ : E := G.obj (LeanFormalizations.Quasicategories.SimplicialComponents.of pt₀)
    have hPairLoop : ((componentFunctor pairCounit ⋙ prodHom).map loopTrue) =
        (homMk (C := C_bc₂) (x := (PUnit.unit : C_bc₂)) (y := (PUnit.unit : C_bc₂)) bc₂True,
          𝟙 (LeanFormalizations.Quasicategories.SimplicialComponents.of pt₀)) := by
      apply Prod.ext
      · have hπ₁ : prodHom ⋙ CategoryTheory.Prod.fst _ _ =
            componentFunctor (SimplicialCategoryProduct.π₁ C_bc₂ D_pt.{u}) := by
          refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q m ↦ ?_)
          obtain ⟨⟨f₁, f₂⟩, rfl⟩ := homMk_surjective (C := SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) p q m
          simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
            CategoryTheory.Prod.fst_obj, CategoryTheory.Prod.fst_map, eqToHom_refl,
            Category.comp_id, Category.id_comp]
          rw [componentFunctor_map_homMk]
          change (π₀ProdEquiv (p.1 ⟶[SSet.{u + 1}] q.1) (p.2 ⟶[SSet.{u + 1}] q.2)
            (homMk (C := SimplicialCategoryProduct.obj C_bc₂ D_pt.{u}) (x := p) (y := q) (f₁, f₂))).1 =
            homMk f₁
          exact congrArg Prod.fst (π₀ProdEquiv_homMk f₁ f₂)
        change (componentFunctor pairCounit ⋙ prodHom ⋙ CategoryTheory.Prod.fst _ _).map loopTrue = _
        rw [hπ₁, ← componentFunctor_comp', SimplicialCategoryProduct.pair_π₁]
        exact hCounitLoop
      · have hHomSub : ∀ (a b : ComponentCategory.{u + 1} D_pt.{u}) (m₁ m₂ : a ⟶ b), m₁ = m₂ := by
          intro a b m₁ m₂
          let a' : D_pt.{u} := a; let b' : D_pt.{u} := b
          obtain ⟨u₁, rfl⟩ := homMk_surjective (C := D_pt.{u}) a' b' m₁
          obtain ⟨u₂, rfl⟩ := homMk_surjective (C := D_pt.{u}) a' b' m₂
          let a0 : Discrete PUnit.{u + 2} := a'
          let b0 : Discrete PUnit.{u + 2} := b'
          have hu : u₁ = u₂ := Subsingleton.elim (α := a0 ⟶ b0) u₁ u₂
          exact congrArg homMk hu
        exact hHomSub _ _ _ _
    let idE : (e₀ ⟶[SSet.{u + 1}] e₀) _⦋0⦌ := (eId SSet.{u + 1} e₀).app (op ⦋0⦌) PUnit.unit
    let pairObj : SimplicialCategoryProduct.obj C_bc₂ E := ((PUnit.unit : C_bc₂), e₀)
    let actVert : (ev.obj pairObj ⟶[SSet.{u + 1}] ev.obj pairObj) _⦋0⦌ :=
      (ev.map pairObj pairObj).app (op ⦋0⦌) (bc₂True, idE)
    let A : (closureObj (ev.obj pairObj)).Carrier ⥤
        (closureObj (ev.obj pairObj)).Carrier := (actVert.obj 0).of
    have hAA : A ⋙ A = 𝟭 _ := by
      have hcomp := congr($(ev.map_comp pairObj pairObj pairObj).app
        (op ⦋0⦌) (((bc₂True, idE), (bc₂True, idE)) :
          ((pairObj ⟶[SSet.{u + 1}] pairObj) ⊗
            (pairObj ⟶[SSet.{u + 1}] pairObj)) _⦋0⦌))
      have hid := congr($(ev.map_id pairObj).app (op ⦋0⦌) PUnit.unit)
      have hIdPair : (eComp SSet.{u + 1} pairObj pairObj pairObj).app
          (op ⦋0⦌) ((bc₂True, idE), (bc₂True, idE)) =
          (eId SSet.{u + 1} pairObj).app (op ⦋0⦌) PUnit.unit := by
        rw [simplicialProduct_eComp_app, simplicialProduct_eId_app]
        apply Prod.ext
        · rfl
        · exact congr($(e_id_comp SSet.{u + 1} e₀ e₀).app (op ⦋0⦌) idE)
      have hTen : (ev.map pairObj pairObj ⊗ₘ ev.map pairObj pairObj).app (op ⦋0⦌)
          ((bc₂True, idE), (bc₂True, idE)) = (actVert, actVert) :=
        Prod.ext
          (congr($(CartesianMonoidalCategory.tensorHom_fst
            (ev.map pairObj pairObj) (ev.map pairObj pairObj)).app (op ⦋0⦌)
            ((bc₂True, idE), (bc₂True, idE))))
          (congr($(CartesianMonoidalCategory.tensorHom_snd
            (ev.map pairObj pairObj) (ev.map pairObj pairObj)).app (op ⦋0⦌)
            ((bc₂True, idE), (bc₂True, idE))))
      have h0 : (eComp SSet.{u + 1} (ev.obj pairObj) (ev.obj pairObj)
          (ev.obj pairObj)).app (op ⦋0⦌) (actVert, actVert) =
          (eId SSet.{u + 1} (ev.obj pairObj)).app (op ⦋0⦌) PUnit.unit :=
        (congrArg ((eComp SSet.{u + 1} (ev.obj pairObj) (ev.obj pairObj) (ev.obj pairObj)).app
          (op ⦋0⦌)) hTen.symm).trans
          (hcomp.symm.trans ((congrArg ((ev.map pairObj pairObj).app (op ⦋0⦌)) hIdPair).trans hid))
      exact congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) h0
    have hInv := boolAction_strictInvolution_eq_id
      (closureChunk_unequal ⟨ev.obj pairObj, rfl⟩) A hAA
    change (componentFunctor pi0Small.{u} ⋙ componentEndBoolToEndBool.{u + 1}).map
      ((componentFunctor ev).map
        (prodInv.map
          (((𝟭 (ComponentCategory.{u + 1} C_bc₂)).prod G).map
            ((componentFunctor pairCounit ⋙ prodHom).map loopTrue)))) = _
    rw [hPairLoop]
    have hProdEq : prodInv.map
        (((𝟭 (ComponentCategory.{u + 1} C_bc₂)).prod G).map
          ((homMk (C := C_bc₂) (x := (PUnit.unit : C_bc₂)) (y := (PUnit.unit : C_bc₂)) bc₂True,
            𝟙 (LeanFormalizations.Quasicategories.SimplicialComponents.of pt₀)) :
            (LeanFormalizations.Quasicategories.SimplicialComponents.of (C := C_bc₂) (PUnit.unit : C_bc₂),
              LeanFormalizations.Quasicategories.SimplicialComponents.of pt₀) ⟶
            (LeanFormalizations.Quasicategories.SimplicialComponents.of (C := C_bc₂) (PUnit.unit : C_bc₂),
              LeanFormalizations.Quasicategories.SimplicialComponents.of pt₀))) =
        homMk (C := SimplicialCategoryProduct.obj C_bc₂ E)
          (x := pairObj) (y := pairObj) (bc₂True, idE) := by
      simp only [CategoryTheory.Functor.prod_map, CategoryTheory.Functor.id_map,
        CategoryTheory.Functor.map_id]
      let u₀ : C_bc₂ := PUnit.unit
      apply (π₀ProdEquiv (u₀ ⟶[SSet.{u + 1}] u₀) (e₀ ⟶[SSet.{u + 1}] e₀)).injective
      change π₀ProdEquiv (u₀ ⟶[SSet.{u + 1}] u₀) (e₀ ⟶[SSet.{u + 1}] e₀)
          ((π₀ProdEquiv (u₀ ⟶[SSet.{u + 1}] u₀) (e₀ ⟶[SSet.{u + 1}] e₀)).symm
            (homMk (C := C_bc₂) (x := u₀) (y := u₀) bc₂True,
              𝟙 (LeanFormalizations.Quasicategories.SimplicialComponents.of e₀))) =
        π₀ProdEquiv (u₀ ⟶[SSet.{u + 1}] u₀) (e₀ ⟶[SSet.{u + 1}] e₀)
          (homMk (C := SimplicialCategoryProduct.obj C_bc₂ E)
            (x := (u₀, e₀)) (y := (u₀, e₀)) (bc₂True, idE))
      rw [Equiv.apply_symm_apply, π₀ProdEquiv_homMk]
      exact Prod.ext rfl (homMk_id e₀).symm
    rw [hProdEq]
    change ULift.up (boolAction (closureChunk_unequal ⟨ev.obj pairObj, rfl⟩)
      (closureChunk_unequal ⟨ev.obj pairObj, rfl⟩) A) = ULift.up _root_.id
    rw [hInv]
  exact no_natIso_id_not_endo loopTrue F_lhs F_rhs hF_lhs_loop hAdjLoop ⟨eNat⟩

/-- **Refutation of printed HTT Corollary A.3.4.14 (bijectivity failure for arbitrary `E`, `ev`)**. -/
theorem not_bijective_localizedEval (E : SmallSimplicialCategory.{u + 1})
    (ev : SimplicialCategoryProduct.obj discreteBC₂.{u} E ⟶ closureB.{u}) :
    ¬ Function.Bijective (localizedEval E ev D_pt.{u}) :=
  fun h ↦ not_surjective_localizedEval E ev h.2

/-- **Refutation of printed HTT Corollary A.3.4.14 on the strict diagram category `closureE`**:
`localizedEval closureE closureEval D_pt` is neither surjective nor bijective in `hCat_Δ`. -/
theorem not_surjective_localizedEvalClosure :
    ¬ Function.Surjective (localizedEval closureE.{u} closureEval.{u} D_pt.{u}) :=
  not_surjective_localizedEval closureE.{u} closureEval.{u}

theorem not_bijective_localizedEvalClosure :
    ¬ Function.Bijective (localizedEval closureE.{u} closureEval.{u} D_pt.{u}) :=
  not_bijective_localizedEval closureE.{u} closureEval.{u}

/-- **Single-index projective descent failure**: no strict enriched `BC₂`-diagram
`F : discreteBC₂ ⟶ closureB` can descend `coherentAdj : C[N(BC₂)] ⟶ closureB` along the Bergner
equivalence `bc₂Counit : C[N(BC₂)] ⟶ discreteBC₂`, even up to natural isomorphism of component
functors (hence not up to any zigzag of objectwise equivalences of categories in `FolkCat`). -/
theorem no_strict_projective_descent (F : discreteBC₂.{u} ⟶ closureB.{u}) :
    ¬ Nonempty (componentFunctor (bc₂Counit.{u} ≫ F) ≅ componentFunctor coherentAdj.{u}) := by
  rintro ⟨e⟩
  obtain ⟨x₀, loopTrue, hCounitLoop, hAdjLoop⟩ := exists_bc₂_coherent_loop.{u}
  let F_lhs : ComponentCategory.{u + 1} (coherentRealization.obj bc₂Shape.{u}) ⥤ EndBool.{u + 1} :=
    componentFunctor (bc₂Counit.{u} ≫ F) ⋙
      componentFunctor pi0Small.{u} ⋙
      componentEndBoolToEndBool.{u + 1}
  let F_rhs : ComponentCategory.{u + 1} (coherentRealization.obj bc₂Shape.{u}) ⥤ EndBool.{u + 1} :=
    componentFunctor coherentAdj.{u} ⋙
      componentFunctor pi0Small.{u} ⋙
      componentEndBoolToEndBool.{u + 1}
  have hF_lhs : F_lhs.map loopTrue = endBoolHom _root_.id := by
    dsimp only [F_lhs]
    rw [componentFunctor_comp']
    change (componentFunctor pi0Small.{u} ⋙ componentEndBoolToEndBool.{u + 1}).map
      ((componentFunctor F).map ((componentFunctor bc₂Counit.{u}).map loopTrue)) = _
    rw [hCounitLoop]
    let u₀ : discreteBC₂.{u} := PUnit.unit
    let actVert : (F.obj u₀ ⟶[SSet.{u + 1}] F.obj u₀) _⦋0⦌ :=
      (F.map u₀ u₀).app (op ⦋0⦌) bc₂True
    let A : (closureObj (F.obj u₀)).Carrier ⥤
        (closureObj (F.obj u₀)).Carrier := (actVert.obj 0).of
    have hAA : A ⋙ A = 𝟭 _ := by
      have hcomp := congr($(F.map_comp u₀ u₀ u₀).app (op ⦋0⦌)
        ((bc₂True, bc₂True) :
          ((u₀ ⟶[SSet.{u + 1}] u₀) ⊗ (u₀ ⟶[SSet.{u + 1}] u₀)) _⦋0⦌))
      have hid := congr($(F.map_id u₀).app (op ⦋0⦌) PUnit.unit)
      have hTen : (F.map u₀ u₀ ⊗ₘ F.map u₀ u₀).app (op ⦋0⦌)
          (bc₂True, bc₂True) = (actVert, actVert) :=
        Prod.ext
          (congr($(CartesianMonoidalCategory.tensorHom_fst
            (F.map u₀ u₀) (F.map u₀ u₀)).app (op ⦋0⦌)
            (bc₂True, bc₂True)))
          (congr($(CartesianMonoidalCategory.tensorHom_snd
            (F.map u₀ u₀) (F.map u₀ u₀)).app (op ⦋0⦌)
            (bc₂True, bc₂True)))
      have h0 : (eComp SSet.{u + 1} (F.obj u₀) (F.obj u₀) (F.obj u₀)).app
          (op ⦋0⦌) (actVert, actVert) =
          (eId SSet.{u + 1} (F.obj u₀)).app (op ⦋0⦌) PUnit.unit :=
        (congrArg ((eComp SSet.{u + 1} (F.obj u₀) (F.obj u₀)
          (F.obj u₀)).app (op ⦋0⦌)) hTen.symm).trans
          (hcomp.symm.trans hid)
      exact congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) h0
    have hInv := boolAction_strictInvolution_eq_id
      (closureChunk_unequal ⟨F.obj u₀, rfl⟩) A hAA
    change ULift.up (boolAction (closureChunk_unequal ⟨F.obj u₀, rfl⟩)
      (closureChunk_unequal ⟨F.obj u₀, rfl⟩) A) = ULift.up _root_.id
    rw [hInv]
  exact no_natIso_id_not_endo loopTrue F_lhs F_rhs hF_lhs hAdjLoop
    ⟨CategoryTheory.Functor.isoWhiskerRight e
      (componentFunctor pi0Small.{u} ⋙ componentEndBoolToEndBool.{u + 1})⟩

/-! ### 7. Concrete moving witness at `u = 0` -/

/-- Concrete moving witness at `u = 0` uniting:
1. `Small.{0}` smallness of `ClosureIndex.{0}` and `closureChunk.{0}.FullSubcategory`;
2. the Bergner equivalence `bc₂Counit.{0} : C[N(BC₂)] ⟶ BC₂`;
3. a genuinely non-identity strict `C₂`-action in `closureE.{0}` at stage 2 (`stage2Action`);
4. the literal refutation of printed HTT Proposition 4.2.4.4 (`StrictSimplicialDiagrams.restriction`)
   on `closureChunk.{0}`;
5. the literal refutation of printed HTT Corollary A.3.4.14 (`localizedEvalClosure`) in `hCat_Δ`. -/
def stage2StrictDiag0 : ClosureStrictDiag.{0} where
  idx := stage2Idx
  A := stage2Action
  aa := stage2Action_sq

theorem moving_counterexample_witness_u0
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{1} discreteBC₂.{0} FolkCat.{1}))
    (hPQ : ∀ (F : P.FullSubcategory) (X : discreteBC₂.{0}),
      closureChunk.{0} (F.obj.toEnrichedFunctor.obj X)) :
    Small.{0} ClosureIndex.{0} ∧
    SimplicialFunctor.IsGeometricEquivalence bc₂Counit.{0} ∧
    (∃ x : (closureObj stage2StrictDiag0.idx).Carrier,
      stage2StrictDiag0.A.obj x ≠ x) ∧
    (¬ SimplicialMap.IsCategoricalEquivalence
        (StrictSimplicialDiagrams.restriction discreteBC₂.{0} P closureChunk.{0} hPQ bc₂Counit.{0})) ∧
    (¬ Function.Bijective (localizedEval closureE.{0} closureEval.{0} D_pt.{0})) := by
  refine ⟨inferInstance, bc₂Counit_isGeometricEquivalence.{0}, ?_,
    not_isCategoricalEquivalence_restriction_closureChunk P hPQ,
    not_bijective_localizedEvalClosure.{0}⟩
  let x₀ : SeedWCarrier.{0} := ⟨W.pair false⟩
  let z₁ : stage1IncomingSpec.middleObj.Carrier :=
    (stage1IncomingSpec.toFan.leg smallArities.{0} ⟨⟨0, Nat.zero_lt_succ 1⟩⟩).obj x₀
  let z₂ : stage2OutgoingSpec.middleObj.Carrier :=
    (stage2OutgoingSpec.toFan.output.incl smallArities.{0}).obj z₁
  refine ⟨z₂, fun h ↦ ?_⟩
  have hproj1 : (stage1IncomingSpec.toFan.input.proj smallArities.{0}).obj
      ((stage2OutgoingSpec.toFan.output.retract smallArities.{0}).obj (stage2Action.obj z₂)) =
    (stage1IncomingSpec.toFan.input.proj smallArities.{0}).obj
      ((stage2OutgoingSpec.toFan.output.retract smallArities.{0}).obj z₂) :=
    congrArg (fun u ↦ (stage1IncomingSpec.toFan.input.proj smallArities.{0}).obj
      ((stage2OutgoingSpec.toFan.output.retract smallArities.{0}).obj u)) h
  change (ULift.up (W.pair true) : SeedWCarrier.{0}) = ULift.up (W.pair false) at hproj1
  have hp := congrArg ULift.down hproj1
  cases hp

end

end HigherToposTheory.Examples.UnequalComponents.Padding.Counterexample
