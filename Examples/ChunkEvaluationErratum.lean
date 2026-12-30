module

public import Examples.StrictChunkCoherentCounterexample
public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkEvaluationErratum
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Complete Lean discharge of Hub #3400 for HTT Corollary A.3.4.14

This example module discharges the remaining paper-only gap recorded in `docs/ledger.csv` row
`A.3.4.14` and [Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400),
and exercises all general repairs proved in
`HigherToposTheory/Chapter3/EnrichedModel/ChunkEvaluationErratum.lean` on moving witnesses:

1. **Combinatoriality of `FolkCat.{u}`** (`folk_isLocallyPresentable`,
   `folk_isCombinatorialModelCategory`): transports `isLocallyPresentable_cat` across
   `FolkCat.equivCat`, and exhibits the explicit 3-arrow generating cofibrations
   `folkGeneratingCofibrations` (`∅ → [0]`, `[0] ⊔ [0] → [1]`, `WalkParallel → [1]`) and
   1-arrow generating trivial cofibration `folkGeneratingTrivialCofibrations` (`[0] → WalkIso`).
2. **Simplicial model structure on `FolkCat.{u}`** (`folk_isEnrichedModelCategory`): packages
   Rezk's tensor `Π₁(K) × X` (`folkEnrichedTensors`), cotensor `Π₁(K) ⥤ Y`
   (`folkEnrichedCotensors`), and SM7 compatibility via `leftQuillenBifunctor_iff_pullbackComparisons`
   and the Kan-fibration property of `nerveMap P.core` for folk isofibrations `P`.
3. **Full `IsDiagramChunk` discharge for `closureChunk.{u}`** (`isChunk_closureChunk`,
   `isChunk_diagramsIn_closureChunk`, `isDiagramChunk_closureChunk`): assembles the padded
   incoming and outgoing fan factorizations of `StrictChunkArities` / `StrictChunkFolkModel` into
   literal `EnrichedChunk.IsChunk` and `EnrichedModel.IsDiagramChunk` witnesses over `SSet.{u + 1}`
   and `discreteBC₂.{u}`.
4. **End-to-end refutation on the Book's own `EvaluationMap.compChunkEvaluation`**
   (`not_hasChunkDiagramRepresentatives_closureChunk`,
   `not_bijective_compChunkEvaluation_closureChunk`): using the projectively bifibrant free `C₂`
   transposition diagram on `Discrete (ULift Bool)` and the exact criterion
   `EvaluationMap.bijective_compChunkEvaluation_iff_hasChunkDiagramRepresentatives`.
5. **Positive moving contrasts & negative controls**:
   - Saturated-chunk repair on `closureChunkSaturation` at the same non-cofibrant `discreteBC₂.{u}`;
   - Cofibrant-index repair on the same `FolkCat.{u + 1}` and `closureChunk.{u}` at cofibrant
     `EnrichedModel.point.{u + 1} SSet.{u + 1}`;
   - `@Yonoha`'s orbit-cardinality criterion (`Good` vs `Bad`) and sharp 4-object minimal
     enlargement bound on `{0} ⊔ {1, 2}`.

## Attribution

- **@ochachacha** ([Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400),
  [#3400#issuecomment-7929653742](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-7929653742),
  [#3400#issuecomment-8076481242](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-8076481242))
- **@Yonoha** ([#3400#issuecomment-7948787955](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-7948787955),
  [#3400#issuecomment-8045009596](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-8045009596),
  [#3400#issuecomment-8076526872](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-8076526872))
- **Charles Rezk** ([*A model category for categories*, §3 & §6](https://ncatlab.org/nlab/files/Rezk_ModelCategoryForCategories.pdf))
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.EvaluationMap
open HigherToposTheory.EnrichedModel.ChunkStrictActions
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.Examples.UnequalComponents
open HigherToposTheory.Examples.UnequalComponents.Padding
open HigherToposTheory.Examples.UnequalComponents.Padding.FolkModel
open HigherToposTheory.Examples.UnequalComponents.Padding.Counterexample
open scoped Simplicial

namespace HigherToposTheory.Examples.ChunkEvaluationErratum

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] kanQuillenModelCategory kanQuillen_isMonoidalModelCategory
  isMonoidal_weakEquivalences_kan

/-! ### 1. Local presentability and combinatoriality of `FolkCat.{u}` -/

section FolkCombinatorial

/-- `FolkCat.{u}` is locally presentable (transported from `isLocallyPresentable_cat` across
`FolkCat.equivCat`). -/
theorem folk_isLocallyPresentable : IsLocallyPresentable.{u} FolkCat.{u} := by
  have : IsLocallyPresentable.{u} Cat.{u, u} := isLocallyPresentable_cat.{u}
  exact isLocallyPresentable_of_equivalence FolkCat.equivCat.{u}.symm

/-- The walking arrow `[1]` as a small category in universe `u`. -/
structure WalkArrow : Type u where
  val : Bool

instance : SmallCategory WalkArrow.{u} where
  Hom x y := ULift.{u} (PLift (x.val = false ∨ y.val = true))
  id x := ⟨⟨by cases x.val <;> simp⟩⟩
  comp {x y z} f g := ⟨⟨by
    rcases f with ⟨⟨hf | hf⟩⟩
    · exact Or.inl hf
    · rcases g with ⟨⟨hg | hg⟩⟩
      · rw [hf] at hg; cases hg
      · exact Or.inr hg⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance walkArrow_subsingleton (x y : WalkArrow.{u}) : Subsingleton (x ⟶ y) :=
  ⟨fun a b ↦ by rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩; rfl⟩

/-- The walking parallel pair (two objects `false, true` with two distinct non-identity arrows
`false ⟶ true`). -/
structure WalkParallel : Type u where
  val : Bool

/-- Morphism type of `WalkParallel`: two arrows `false ⟶ true`, identity endomorphisms only. -/
def ParallelHom (x y : WalkParallel.{u}) : Type u :=
  match x.val, y.val with
  | false, false => PUnit.{u + 1}
  | false, true => ULift.{u} Bool
  | true, false => PEmpty.{u + 1}
  | true, true => PUnit.{u + 1}

def ParallelHom.id (x : WalkParallel.{u}) : ParallelHom x x :=
  match x with
  | ⟨false⟩ => PUnit.unit
  | ⟨true⟩ => PUnit.unit

def ParallelHom.comp {x y z : WalkParallel.{u}} :
    ParallelHom x y → ParallelHom y z → ParallelHom x z :=
  match x, y, z with
  | ⟨false⟩, ⟨false⟩, ⟨false⟩ => fun _ _ ↦ PUnit.unit
  | ⟨false⟩, ⟨false⟩, ⟨true⟩ => fun _ g ↦ g
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ => fun f _ ↦ f
  | ⟨true⟩, ⟨true⟩, ⟨true⟩ => fun _ _ ↦ PUnit.unit
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ => fun _ g ↦ g.elim
  | ⟨true⟩, ⟨false⟩, _ => fun f _ ↦ f.elim
  | ⟨true⟩, ⟨true⟩, ⟨false⟩ => fun _ g ↦ g.elim

instance : SmallCategory WalkParallel.{u} where
  Hom := ParallelHom
  id := ParallelHom.id
  comp := ParallelHom.comp
  id_comp {x y} f := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
    · rfl
    · rfl
    · exact f.elim
    · rfl
  comp_id {x y} f := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
    · rfl
    · rfl
    · exact f.elim
    · rfl
  assoc {w x y z} f g h := by
    rcases w with ⟨_ | _⟩ <;> rcases x with ⟨_ | _⟩ <;>
      rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;>
      dsimp [ParallelHom] at f g h ⊢ <;>
      cases f <;> cases g <;> cases h <;> rfl

/-- The walking isomorphism (indiscrete groupoid on 2 objects in universe `u`). -/
structure WalkIso : Type u where
  val : Bool

instance : Groupoid.{u} WalkIso.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

instance walkIso_subsingleton (x y : WalkIso.{u}) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Generating cofibration 0: `∅ ⟶ [0]` (detects surjectivity on objects). -/
def folkGenCof0 : FolkCat.of (Discrete PEmpty.{u + 1}) ⟶ FolkCat.of (Discrete PUnit.{u + 1}) where
  obj x := x.as.elim
  map {x _} _ := x.as.elim
  map_id x := x.as.elim
  map_comp {x _ _} _ _ := x.as.elim

/-- Generating cofibration 1: `[0] ⊔ [0] ⟶ [1]` (detects fullness). -/
def folkGenCof1 : FolkCat.of (Discrete (ULift.{u} Bool)) ⟶ FolkCat.of WalkArrow.{u} where
  obj x := ⟨x.as.down⟩
  map {x y} f := ⟨⟨by
    have h : x = y := Discrete.ext (Discrete.eq_of_hom f)
    subst h
    cases x.as.down <;> simp⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Generating cofibration 2: `WalkParallel ⟶ [1]` (detects faithfulness). -/
def folkGenCof2 : FolkCat.of WalkParallel.{u} ⟶ FolkCat.of WalkArrow.{u} where
  obj x := ⟨x.val⟩
  map {x y} f := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩
    · exact ⟨⟨Or.inl rfl⟩⟩
    · exact ⟨⟨Or.inl rfl⟩⟩
    · exact f.elim
    · exact ⟨⟨Or.inr rfl⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Generating trivial cofibration: `[0] ⟶ WalkIso` (detects isofibrations). -/
def folkGenTrivCof0 : FolkCat.of (Discrete PUnit.{u + 1}) ⟶ FolkCat.of WalkIso.{u} where
  obj _ := ⟨false⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 3-element generating cofibration set for `FolkCat.{u}`. -/
def folkGeneratingCofibrations : MorphismProperty FolkCat.{u} :=
  MorphismProperty.ofHoms (ι := ULift.{u} (Fin 3))
    (X := fun k ↦ match k.down with
      | ⟨0, _⟩ => FolkCat.of (Discrete PEmpty.{u + 1})
      | ⟨1, _⟩ => FolkCat.of (Discrete (ULift.{u} Bool))
      | ⟨2, _⟩ => FolkCat.of WalkParallel.{u})
    (Y := fun k ↦ match k.down with
      | ⟨0, _⟩ => FolkCat.of (Discrete PUnit.{u + 1})
      | ⟨1, _⟩ => FolkCat.of WalkArrow.{u}
      | ⟨2, _⟩ => FolkCat.of WalkArrow.{u})
    (fun k ↦ match k.down with
      | ⟨0, _⟩ => folkGenCof0.{u}
      | ⟨1, _⟩ => folkGenCof1.{u}
      | ⟨2, _⟩ => folkGenCof2.{u})

/-- The 1-element generating trivial cofibration set for `FolkCat.{u}`. -/
def folkGeneratingTrivialCofibrations : MorphismProperty FolkCat.{u} :=
  MorphismProperty.ofHoms (ι := PUnit.{u + 1})
    (X := fun _ ↦ FolkCat.of (Discrete PUnit.{u + 1}))
    (Y := fun _ ↦ FolkCat.of WalkIso.{u})
    (fun _ ↦ folkGenTrivCof0.{u})

instance : IsSmall.{u} folkGeneratingCofibrations.{u} :=
  MorphismProperty.isSmall_ofHoms _

instance : IsSmall.{u} folkGeneratingTrivialCofibrations.{u} :=
  MorphismProperty.isSmall_ofHoms _

/-- Build a functor `WalkArrow.{u} ⥤ C` from a single morphism `f : x ⟶ y`. -/
def walkArrowFunctor {C : Type u} [SmallCategory C] {x y : C} (f : x ⟶ y) :
    WalkArrow.{u} ⥤ C where
  obj b := if b.val then y else x
  map {a b} h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact 𝟙 x
    · exact f
    · exfalso; rcases h with ⟨⟨h | h⟩⟩ <;> cases h
    · exact 𝟙 y
  map_id a := by rcases a with ⟨_ | _⟩ <;> rfl
  map_comp {a b c} h₁ h₂ := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    · simp
    · simp
    · exfalso; rcases h₂ with ⟨⟨h | h⟩⟩ <;> cases h
    · simp
    · exfalso; rcases h₁ with ⟨⟨h | h⟩⟩ <;> cases h
    · exfalso; rcases h₁ with ⟨⟨h | h⟩⟩ <;> cases h
    · exfalso; rcases h₂ with ⟨⟨h | h⟩⟩ <;> cases h
    · simp

/-- Build a functor `WalkParallel.{u} ⥤ C` from two parallel morphisms `f, g : x ⟶ y`. -/
def walkParallelFunctor {C : Type u} [SmallCategory C] {x y : C} (f g : x ⟶ y) :
    WalkParallel.{u} ⥤ C where
  obj b := if b.val then y else x
  map {a b} h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact 𝟙 x
    · exact if h.down then g else f
    · exact h.elim
    · exact 𝟙 y
  map_id a := by rcases a with ⟨_ | _⟩ <;> rfl
  map_comp {a b c} h₁ h₂ := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩
    · simp
    · change PUnit.{u + 1} at h₁; cases h₁; rcases h₂ with ⟨_ | _⟩ <;>
        simp [CategoryStruct.comp, ParallelHom.comp]
    · exact h₂.elim
    · change PUnit.{u + 1} at h₂; cases h₂; rcases h₁ with ⟨_ | _⟩ <;>
        simp [CategoryStruct.comp, ParallelHom.comp]
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · simp

/-- Build a functor `WalkIso.{u} ⥤ C` from an isomorphism `e : x ≅ y`. -/
def walkIsoFunctor {C : Type u} [SmallCategory C] {x y : C} (e : x ≅ y) :
    WalkIso.{u} ⥤ C where
  obj b := if b.val then y else x
  map {a b} _ := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact 𝟙 x
    · exact e.hom
    · exact e.inv
    · exact 𝟙 y
  map_id a := by rcases a with ⟨_ | _⟩ <;> rfl
  map_comp {a b c} _ _ := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> simp

theorem folkGenCof0_rlp_iff {X Y : FolkCat.{u}} (P : X ⟶ Y) :
    HasLiftingProperty folkGenCof0.{u} P ↔ Function.Surjective P.obj := by
  constructor
  · intro h y
    let v : FolkCat.of (Discrete PUnit.{u + 1}) ⟶ Y :=
      { obj _ := y, map _ := 𝟙 y, map_id _ := rfl, map_comp _ _ := (Category.id_comp _).symm }
    let u : FolkCat.of (Discrete PEmpty.{u + 1}) ⟶ X :=
      { obj x := x.as.elim, map {x _} _ := x.as.elim, map_id x := x.as.elim,
        map_comp {x _ _} _ _ := x.as.elim }
    have sq : CommSq u folkGenCof0.{u} P v :=
      ⟨CategoryTheory.Functor.ext (fun x ↦ x.as.elim) (fun x _ _ ↦ x.as.elim)⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨lift.l.obj ⟨PUnit.unit⟩, Functor.congr_obj lift.fac_right ⟨PUnit.unit⟩⟩
  · intro hSurj
    refine ⟨fun {u v} sq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hSurj (v.obj ⟨PUnit.unit⟩)
    let L : FolkCat.of (Discrete PUnit.{u + 1}) ⟶ X :=
      { obj _ := x, map _ := 𝟙 x, map_id _ := rfl, map_comp _ _ := (Category.id_comp _).symm }
    refine ⟨⟨L, CategoryTheory.Functor.ext (fun z ↦ z.as.elim) (fun z _ _ ↦ z.as.elim),
      CategoryTheory.Functor.ext (fun z ↦ by cases z; exact hx) (fun a b f ↦ ?_)⟩⟩
    cases a; cases b
    have hf : f = 𝟙 (Discrete.mk PUnit.unit) := Subsingleton.elim _ _
    subst hf
    simp [L]

theorem folkGenCof1_rlp_iff {X Y : FolkCat.{u}} (P : X ⟶ Y) :
    HasLiftingProperty folkGenCof1.{u} P ↔ P.Full := by
  constructor
  · intro h
    refine ⟨fun {x₁ x₂} g ↦ ?_⟩
    let u : FolkCat.of (Discrete (ULift.{u} Bool)) ⟶ X :=
      { obj b := if b.as.down then x₂ else x₁
        map {a b} f := eqToHom (by rw [Discrete.eq_of_hom f])
        map_id _ := rfl
        map_comp _ _ := by simp }
    let v : FolkCat.of WalkArrow.{u} ⟶ Y := walkArrowFunctor g
    have sq : CommSq u folkGenCof1.{u} P v := ⟨CategoryTheory.Functor.ext
      (fun a ↦ by rcases a with ⟨⟨_ | _⟩⟩ <;> dsimp [u, v, walkArrowFunctor, folkGenCof1] <;> rfl)
      (fun a b f ↦ by
        have h : a = b := Discrete.ext (Discrete.eq_of_hom f)
        subst h
        have hf : f = 𝟙 a := Subsingleton.elim _ _
        subst hf
        rcases a with ⟨⟨_ | _⟩⟩ <;> simp [u, v, walkArrowFunctor, folkGenCof1])⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    have h0 : lift.l.obj ⟨false⟩ = x₁ :=
      by simpa [folkGenCof1, u] using
        Functor.congr_obj (show folkGenCof1.{u} ⋙ lift.l = u from lift.fac_left) ⟨⟨false⟩⟩
    have h1 : lift.l.obj ⟨true⟩ = x₂ :=
      by simpa [folkGenCof1, u] using
        Functor.congr_obj (show folkGenCof1.{u} ⋙ lift.l = u from lift.fac_left) ⟨⟨true⟩⟩
    refine ⟨eqToHom h0.symm ≫ lift.l.map (⟨⟨Or.inl rfl⟩⟩ : (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩) ≫
      eqToHom h1, ?_⟩
    have hm := Functor.congr_hom (show lift.l ⋙ P = v from lift.fac_right)
      (show (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩ from ⟨⟨Or.inl rfl⟩⟩)
    change P.map (lift.l.map ⟨⟨Or.inl rfl⟩⟩) = eqToHom _ ≫ g ≫ eqToHom _ at hm
    rw [P.map_comp, P.map_comp, hm]
    simp [eqToHom_map]
  · intro hFull
    refine ⟨fun {u v} sq ↦ ?_⟩
    have hsq : u ⋙ P = folkGenCof1.{u} ⋙ v := sq.w
    have h0 : P.obj (u.obj ⟨⟨false⟩⟩) = v.obj ⟨false⟩ :=
      by simpa [folkGenCof1] using Functor.congr_obj hsq ⟨⟨false⟩⟩
    have h1 : P.obj (u.obj ⟨⟨true⟩⟩) = v.obj ⟨true⟩ :=
      by simpa [folkGenCof1] using Functor.congr_obj hsq ⟨⟨true⟩⟩
    let g : P.obj (u.obj ⟨⟨false⟩⟩) ⟶ P.obj (u.obj ⟨⟨true⟩⟩) :=
      eqToHom h0 ≫ v.map (show (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩ from ⟨⟨Or.inl rfl⟩⟩) ≫
        eqToHom h1.symm
    let f : u.obj ⟨⟨false⟩⟩ ⟶ u.obj ⟨⟨true⟩⟩ := P.preimage g
    let L : FolkCat.of WalkArrow.{u} ⟶ X := walkArrowFunctor f
    refine ⟨⟨L, ?_, ?_⟩⟩
    · refine CategoryTheory.Functor.ext
        (fun a ↦ by rcases a with ⟨⟨_ | _⟩⟩ <;> dsimp [L, walkArrowFunctor, folkGenCof1] <;> rfl)
        (fun a b h ↦ ?_)
      have heq : a = b := Discrete.ext (Discrete.eq_of_hom h)
      subst heq
      have h1' : h = 𝟙 a := Subsingleton.elim _ _
      subst h1'
      rcases a with ⟨⟨_ | _⟩⟩ <;> simp [L, walkArrowFunctor, folkGenCof1]
    · refine CategoryTheory.Functor.ext
        (fun a ↦ by rcases a with ⟨_ | _⟩; exact h0; exact h1) (fun a b h ↦ ?_)
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
      · have hh : h = 𝟙 (⟨false⟩ : WalkArrow.{u}) := Subsingleton.elim _ _
        subst hh; simp [L, walkArrowFunctor]
      · have hh : h = (⟨⟨Or.inl rfl⟩⟩ : (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩) :=
          Subsingleton.elim _ _
        subst hh
        change P.map f = eqToHom h0 ≫ v.map ⟨⟨Or.inl rfl⟩⟩ ≫ eqToHom h1.symm
        exact P.map_preimage g
      · exfalso; rcases h with ⟨⟨h | h⟩⟩ <;> cases h
      · have hh : h = 𝟙 (⟨true⟩ : WalkArrow.{u}) := Subsingleton.elim _ _
        subst hh; simp [L, walkArrowFunctor]

theorem folkGenCof2_rlp_iff {X Y : FolkCat.{u}} (P : X ⟶ Y) :
    HasLiftingProperty folkGenCof2.{u} P ↔ P.Faithful := by
  constructor
  · intro h
    refine ⟨fun {x₁ x₂} f₁ f₂ hEq ↦ ?_⟩
    let u : FolkCat.of WalkParallel.{u} ⟶ X := walkParallelFunctor f₁ f₂
    let v : FolkCat.of WalkArrow.{u} ⟶ Y := walkArrowFunctor (P.map f₁)
    have sq : CommSq u folkGenCof2.{u} P v := ⟨CategoryTheory.Functor.ext
      (fun a ↦ by rcases a with ⟨_ | _⟩ <;> dsimp [u, v, walkParallelFunctor, walkArrowFunctor, folkGenCof2] <;> rfl)
      (fun a b m ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · change PUnit.{u + 1} at m; cases m
          change P.map (𝟙 x₁) = 𝟙 _ ≫ 𝟙 (P.obj x₁) ≫ 𝟙 _
          simp
        · rcases m with ⟨_ | _⟩
          · change P.map f₁ = 𝟙 _ ≫ P.map f₁ ≫ 𝟙 _; simp
          · change P.map f₂ = 𝟙 _ ≫ P.map f₁ ≫ 𝟙 _; simp [hEq]
        · exact m.elim
        · change PUnit.{u + 1} at m; cases m
          change P.map (𝟙 x₂) = 𝟙 _ ≫ 𝟙 (P.obj x₂) ≫ 𝟙 _
          simp)⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    have ht := Functor.congr_hom (show folkGenCof2.{u} ⋙ lift.l = u from lift.fac_left)
      (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false)
    have hb := Functor.congr_hom (show folkGenCof2.{u} ⋙ lift.l = u from lift.fac_left)
      (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up true)
    change lift.l.map (⟨⟨Or.inl rfl⟩⟩ : (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩) =
      eqToHom _ ≫ f₁ ≫ eqToHom _ at ht
    change lift.l.map (⟨⟨Or.inl rfl⟩⟩ : (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩) =
      eqToHom _ ≫ f₂ ≫ eqToHom _ at hb
    have h' := ht.symm.trans hb
    rw [← Category.assoc, ← Category.assoc] at h'
    simpa using (eqToHom_comp_iff _ _ _).mp ((comp_eqToHom_iff _ _ _).mp h')
  · intro hFaith
    refine ⟨fun {u v} sq ↦ ?_⟩
    have hsq : u ⋙ P = folkGenCof2.{u} ⋙ v := sq.w
    have h0 : P.obj (u.obj ⟨false⟩) = v.obj ⟨false⟩ := Functor.congr_obj hsq ⟨false⟩
    have h1 : P.obj (u.obj ⟨true⟩) = v.obj ⟨true⟩ := Functor.congr_obj hsq ⟨true⟩
    have htop := Functor.congr_hom hsq
      (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false)
    have hbot := Functor.congr_hom hsq
      (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up true)
    change P.map (u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false)) =
      eqToHom h0 ≫ v.map ⟨⟨Or.inl rfl⟩⟩ ≫ eqToHom h1.symm at htop
    change P.map (u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up true)) =
      eqToHom h0 ≫ v.map ⟨⟨Or.inl rfl⟩⟩ ≫ eqToHom h1.symm at hbot
    have htb : u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false) =
        u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up true) :=
      P.map_injective (htop.trans hbot.symm)
    let L : FolkCat.of WalkArrow.{u} ⟶ X :=
      walkArrowFunctor (u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false))
    refine ⟨⟨L, ?_, ?_⟩⟩
    · refine CategoryTheory.Functor.ext
        (fun a ↦ by rcases a with ⟨_ | _⟩ <;> dsimp [L, walkArrowFunctor, folkGenCof2] <;> rfl)
        (fun a b m ↦ ?_)
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
      · have hm : m = 𝟙 (⟨false⟩ : WalkParallel.{u}) := rfl
        rw [hm, u.map_id]; simp [L, walkArrowFunctor, folkGenCof2]
      · rcases m with ⟨_ | _⟩
        · change u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false) =
            𝟙 _ ≫ u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false) ≫ 𝟙 _
          simp
        · change u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up false) =
            𝟙 _ ≫ u.map (show (⟨false⟩ : WalkParallel.{u}) ⟶ ⟨true⟩ from ULift.up true) ≫ 𝟙 _
          simp [htb]
      · exact m.elim
      · have hm : m = 𝟙 (⟨true⟩ : WalkParallel.{u}) := rfl
        rw [hm, u.map_id]; simp [L, walkArrowFunctor, folkGenCof2]
    · refine CategoryTheory.Functor.ext
        (fun a ↦ by rcases a with ⟨_ | _⟩; exact h0; exact h1) (fun a b h ↦ ?_)
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
      · have hh : h = 𝟙 (⟨false⟩ : WalkArrow.{u}) := Subsingleton.elim _ _
        subst hh; simp [L, walkArrowFunctor]
      · have hh : h = (⟨⟨Or.inl rfl⟩⟩ : (⟨false⟩ : WalkArrow.{u}) ⟶ ⟨true⟩) :=
          Subsingleton.elim _ _
        subst hh; exact htop
      · exfalso; rcases h with ⟨⟨h | h⟩⟩ <;> cases h
      · have hh : h = 𝟙 (⟨true⟩ : WalkArrow.{u}) := Subsingleton.elim _ _
        subst hh; simp [L, walkArrowFunctor]

theorem folkGenTrivCof0_rlp_iff {X Y : FolkCat.{u}} (P : X ⟶ Y) :
    HasLiftingProperty folkGenTrivCof0.{u} P ↔ Outgoing.IsIsofibration P := by
  constructor
  · intro h x y e
    let u : FolkCat.of (Discrete PUnit.{u + 1}) ⟶ X :=
      { obj _ := x, map _ := 𝟙 x, map_id _ := rfl, map_comp _ _ := (Category.id_comp _).symm }
    let v : FolkCat.of WalkIso.{u} ⟶ Y := walkIsoFunctor e
    have sq : CommSq u folkGenTrivCof0.{u} P v := ⟨CategoryTheory.Functor.ext
      (fun _ ↦ rfl)
      (fun a b m ↦ by
        cases a; cases b
        have hm : m = 𝟙 _ := Subsingleton.elim _ _
        subst hm; simp [u, v, walkIsoFunctor, folkGenTrivCof0])⟩
    obtain ⟨lift⟩ := (h.sq_hasLift sq).exists_lift
    have h0 : lift.l.obj ⟨false⟩ = x :=
      Functor.congr_obj (show folkGenTrivCof0.{u} ⋙ lift.l = u from lift.fac_left) ⟨PUnit.unit⟩
    have h1 : P.obj (lift.l.obj ⟨true⟩) = y :=
      Functor.congr_obj (show lift.l ⋙ P = v from lift.fac_right) ⟨true⟩
    let isoW : (⟨false⟩ : WalkIso.{u}) ≅ ⟨true⟩ :=
      { hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl }
    let d : x ≅ lift.l.obj ⟨true⟩ := eqToIso h0.symm ≪≫ lift.l.mapIso isoW
    refine ⟨lift.l.obj ⟨true⟩, h1, d, Iso.ext ?_⟩
    have hm := Functor.congr_hom (show lift.l ⋙ P = v from lift.fac_right) isoW.hom
    change P.map (lift.l.map isoW.hom) = eqToHom _ ≫ e.hom ≫ eqToHom h1.symm at hm
    simp [d, hm, eqToHom_map]
  · intro hIso
    refine ⟨fun {u v} sq ↦ ?_⟩
    have hsq : u ⋙ P = folkGenTrivCof0.{u} ⋙ v := sq.w
    have h0 : P.obj (u.obj ⟨PUnit.unit⟩) = v.obj ⟨false⟩ := Functor.congr_obj hsq ⟨PUnit.unit⟩
    let isoW : (⟨false⟩ : WalkIso.{u}) ≅ ⟨true⟩ :=
      { hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl }
    let e : P.obj (u.obj ⟨PUnit.unit⟩) ≅ v.obj ⟨true⟩ := eqToIso h0 ≪≫ v.mapIso isoW
    obtain ⟨x', hx', d, hd⟩ := hIso e
    let L : FolkCat.of WalkIso.{u} ⟶ X := walkIsoFunctor d
    refine ⟨⟨L, ?_, ?_⟩⟩
    · refine CategoryTheory.Functor.ext (fun a ↦ by cases a; rfl) (fun a b m ↦ ?_)
      cases a; cases b
      have hm : m = 𝟙 _ := Subsingleton.elim _ _
      subst hm; simp [L, walkIsoFunctor, folkGenTrivCof0]
    · refine CategoryTheory.Functor.ext
        (fun a ↦ by rcases a with ⟨_ | _⟩; exact h0; exact hx') (fun a b m ↦ ?_)
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
      · have hm : m = 𝟙 (⟨false⟩ : WalkIso.{u}) := Subsingleton.elim _ _
        subst hm; change P.map (𝟙 _) = _; simp; rfl
      · have hhom := congrArg Iso.hom hd
        change P.map d.hom ≫ eqToHom hx' = eqToHom h0 ≫ v.map isoW.hom at hhom
        change P.map d.hom = eqToHom h0 ≫ v.map PUnit.unit ≫ eqToHom hx'.symm
        rw [← Category.assoc, ← hhom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · have hinv := congrArg Iso.inv hd
        change eqToHom hx'.symm ≫ P.map d.inv = v.map isoW.inv ≫ eqToHom h0.symm at hinv
        change P.map d.inv = eqToHom hx' ≫ v.map PUnit.unit ≫ eqToHom h0.symm
        calc P.map d.inv = eqToHom hx' ≫ eqToHom hx'.symm ≫ P.map d.inv := by simp
          _ = eqToHom hx' ≫ v.map PUnit.unit ≫ eqToHom h0.symm := by rw [hinv]
      · have hm : m = 𝟙 (⟨true⟩ : WalkIso.{u}) := Subsingleton.elim _ _
        subst hm; change P.map (𝟙 _) = _; simp; rfl

theorem folkGeneratingCofibrations_rlp :
    folkGeneratingCofibrations.{u}.rlp = trivialFibrations FolkCat.{u} := by
  ext X Y P
  rw [folkTrivialFibration_iff]
  constructor
  · intro h
    have h0 := (folkGenCof0_rlp_iff P).mp
      (h folkGenCof0.{u} (MorphismProperty.ofHoms.mk (⟨⟨0, by decide⟩⟩ : ULift.{u} (Fin 3))))
    have h1 := (folkGenCof1_rlp_iff P).mp
      (h folkGenCof1.{u} (MorphismProperty.ofHoms.mk (⟨⟨1, by decide⟩⟩ : ULift.{u} (Fin 3))))
    have h2 := (folkGenCof2_rlp_iff P).mp
      (h folkGenCof2.{u} (MorphismProperty.ofHoms.mk (⟨⟨2, by decide⟩⟩ : ULift.{u} (Fin 3))))
    exact ⟨h0, ⟨Functor.FullyFaithful.ofFullyFaithful P⟩⟩
  · rintro ⟨hSurj, ⟨ff⟩⟩ _ _ _ ⟨⟨k⟩⟩
    have : P.Full := ff.full
    have : P.Faithful := ff.faithful
    fin_cases k
    · exact (folkGenCof0_rlp_iff P).mpr hSurj
    · exact (folkGenCof1_rlp_iff P).mpr inferInstance
    · exact (folkGenCof2_rlp_iff P).mpr inferInstance

theorem folkGeneratingTrivialCofibrations_rlp :
    folkGeneratingTrivialCofibrations.{u}.rlp = fibrations FolkCat.{u} := by
  ext X Y P
  constructor
  · intro h
    exact (folkGenTrivCof0_rlp_iff P).mp
      (h folkGenTrivCof0.{u} (MorphismProperty.ofHoms.mk (PUnit.unit : PUnit.{u + 1})))
  · intro h _ _ _ ⟨_⟩
    exact (folkGenTrivCof0_rlp_iff P).mpr h

/-- **`FolkCat.{u}` is a combinatorial model category (HTT Definition A.2.6.1, Hub `#3400`).** -/
theorem folk_isCombinatorialModelCategory : IsCombinatorialModelCategory.{u} FolkCat.{u} := by
  have : IsLocallyPresentable.{u} FolkCat.{u} := folk_isLocallyPresentable.{u}
  exact IsCombinatorialModelCategory.of_rlp
    folkGeneratingCofibrations_rlp.{u} folkGeneratingTrivialCofibrations_rlp.{u}

end FolkCombinatorial

/-! ### 2. `IsEnrichedModelCategory SSet.{u} FolkCat.{u}` -/

section FolkEnriched

/-- Helper: two composable-arrow chains into a category agree if they agree on all vertices and
all edges (`⦋0⦌`- and `⦋1⦌`-pullbacks). -/
private theorem composableArrows_ext_of_edges {C : Type u} [SmallCategory C] {m : ℕ}
    {f g : ComposableArrows C m}
    (h0 : ∀ k : Fin (m + 1), f.obj k = g.obj k)
    (h1 : ∀ (a b : Fin (m + 1)) (hab : a ≤ b),
      (SimplexCategory.mkOfLe a b hab).toOrderHom.monotone.functor ⋙ f =
        (SimplexCategory.mkOfLe a b hab).toOrderHom.monotone.functor ⋙ g) :
    f = g := by
  refine CategoryTheory.Functor.ext h0 (fun a b hab ↦ ?_)
  have hm := Functor.congr_hom (h1 a b (leOfHom hab)) (homOfLE (Fin.zero_le 1))
  change f.map (homOfLE (leOfHom hab)) =
    eqToHom (h0 a) ≫ g.map (homOfLE (leOfHom hab)) ≫ eqToHom (h0 b).symm at hm
  exact hm

/-- Helper: naturality of a simplicial map `u : A ⟶ nerve C` at `mkOfLe a b` evaluates `u` on a
1-simplex. -/
private theorem nerve_eval_mkOfLe {A : SSet.{u}} {C : Type u} [SmallCategory C]
    (u : A ⟶ nerve C) {m : ℕ} (s : A _⦋m⦌) {a b : Fin (m + 1)} (hab : a ≤ b) :
    (SimplexCategory.mkOfLe a b hab).toOrderHom.monotone.functor ⋙ u.app (op ⦋m⦌) s =
      u.app (op ⦋1⦌) (A.map (SimplexCategory.mkOfLe a b hab).op s) :=
  (ConcreteCategory.congr_hom (u.naturality (SimplexCategory.mkOfLe a b hab).op) s).symm

private theorem sset_map_comp_apply {M : SSet.{u}} {m₁ m₂ m₃ : SimplexCategoryᵒᵖ}
    (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) (s : M.obj m₁) :
    M.map g (M.map f s) = M.map (f ≫ g) s :=
  (ConcreteCategory.congr_hom (M.map_comp f g) s).symm

private theorem simplex_const_0_eq_δ1 :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (n := 0) 1 := by
  ext j; fin_cases j; rfl

private theorem simplex_const_1_eq_δ0 :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (n := 0) 0 := by
  ext j; fin_cases j; rfl

private theorem simplex_mkOfLe_01_eq_δ2 :
    SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide) = SimplexCategory.δ (n := 1) 2 := by
  ext j; fin_cases j <;> rfl

private theorem simplex_mkOfLe_12_eq_δ0 :
    SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide) = SimplexCategory.δ (n := 1) 0 := by
  ext j; fin_cases j <;> rfl

private theorem simplex_mkOfLe_02_eq_δ1 :
    SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide) = SimplexCategory.δ (n := 1) 1 := by
  ext j; fin_cases j <;> rfl

def nerveToFund (M : SSet.{u}) (G : Type u) [Groupoid.{u} G]
    (φ : M ⟶ nerve G) : M.FundamentalGroupoid ⥤ G :=
  SSet.FundamentalGroupoid.desc
    (fun x ↦ (φ.app (op ⦋0⦌) x).obj 0)
    (fun {x y} e ↦
      have h0 : (φ.app (op ⦋1⦌) e.edge).obj 0 = (φ.app (op ⦋0⦌) x).obj 0 := by
        have hnat : φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge) =
            (nerve G).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (φ.app (op ⦋1⦌) e.edge) :=
          ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) e.edge
        have hsrc : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = x := by
          rw [simplex_const_0_eq_δ1]; exact e.src_eq
        rw [hsrc] at hnat
        exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat.symm
      have h1 : (φ.app (op ⦋1⦌) e.edge).obj 1 = (φ.app (op ⦋0⦌) y).obj 0 := by
        have hnat : φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge) =
            (nerve G).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (φ.app (op ⦋1⦌) e.edge) :=
          ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) e.edge
        have htgt : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = y := by
          rw [simplex_const_1_eq_δ0]; exact e.tgt_eq
        rw [htgt] at hnat
        exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat.symm
      eqToHom h0.symm ≫ (φ.app (op ⦋1⦌) e.edge).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom h1)
    (fun {x₀ x₁ x₂ e₀₁ e₁₂ e₀₂} h ↦ by
      let F := φ.app (op ⦋2⦌) h.simplex
      have he01 := nerve_eval_mkOfLe φ h.simplex (by decide : (0 : Fin 3) ≤ 1)
      have he12 := nerve_eval_mkOfLe φ h.simplex (by decide : (1 : Fin 3) ≤ 2)
      have he02 := nerve_eval_mkOfLe φ h.simplex (by decide : (0 : Fin 3) ≤ 2)
      have hs01 : M.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)).op h.simplex = e₀₁.edge := by
        rw [simplex_mkOfLe_01_eq_δ2]; exact h.d₂
      have hs12 : M.map (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)).op h.simplex = e₁₂.edge := by
        rw [simplex_mkOfLe_12_eq_δ0]; exact h.d₀
      have hs02 : M.map (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)).op h.simplex = e₀₂.edge := by
        rw [simplex_mkOfLe_02_eq_δ1]; exact h.d₁
      rw [hs01] at he01; rw [hs12] at he12; rw [hs02] at he02
      have hF01 := Functor.congr_hom he01 (homOfLE (Fin.zero_le 1))
      have hF12 := Functor.congr_hom he12 (homOfLE (Fin.zero_le 1))
      have hF02 := Functor.congr_hom he02 (homOfLE (Fin.zero_le 1))
      have hcomp : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
          F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := (F.map_comp _ _).symm
      have h1a : (φ.app (op ⦋1⦌) e₀₁.edge).map (homOfLE (Fin.zero_le 1)) =
          eqToHom (Functor.congr_obj he01 0).symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
            eqToHom (Functor.congr_obj he01 1) := by
        have t := eqToHom (Functor.congr_obj he01 0).symm ≫= (hF01 =≫ eqToHom (Functor.congr_obj he01 1))
        simpa [Category.assoc] using t.symm
      have h1b : (φ.app (op ⦋1⦌) e₁₂.edge).map (homOfLE (Fin.zero_le 1)) =
          eqToHom (Functor.congr_obj he12 0).symm ≫ F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
            eqToHom (Functor.congr_obj he12 1) := by
        have t := eqToHom (Functor.congr_obj he12 0).symm ≫= (hF12 =≫ eqToHom (Functor.congr_obj he12 1))
        simpa [Category.assoc] using t.symm
      have h1c : (φ.app (op ⦋1⦌) e₀₂.edge).map (homOfLE (Fin.zero_le 1)) =
          eqToHom (Functor.congr_obj he02 0).symm ≫ F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
            eqToHom (Functor.congr_obj he02 1) := by
        have t := eqToHom (Functor.congr_obj he02 0).symm ≫= (hF02 =≫ eqToHom (Functor.congr_obj he02 1))
        simpa [Category.assoc] using t.symm
      rw [h1a, h1b, h1c]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
      rw [← Category.assoc (F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))), hcomp])

theorem nerveToFund_obj (M : SSet.{u}) {G : Type u} [Groupoid.{u} G]
    (φ : M ⟶ nerve G) (x : M _⦋0⦌) :
    (nerveToFund M G φ).obj (SSet.FundamentalGroupoid.mk x) = (φ.app (op ⦋0⦌) x).obj 0 := by
  dsimp only [nerveToFund]
  exact SSet.FundamentalGroupoid.desc_obj_mk (X := M) (D := G) _ _ _ x

theorem nerveToFund_map_homMk (M : SSet.{u}) {G : Type u} [Groupoid.{u} G]
    (φ : M ⟶ nerve G) {x y : M _⦋0⦌} (e : SSet.Edge x y) :
    (nerveToFund M G φ).map (SSet.FundamentalGroupoid.homMk e) =
      eqToHom (by
        have hnat : φ.app (op ⦋0⦌) (SimplicialObject.δ M 1 e.edge) =
            (nerve G).map (SimplexCategory.δ (n := 0) 1).op (φ.app (op ⦋1⦌) e.edge) :=
          ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ (n := 0) 1).op) e.edge
        exact (nerveToFund_obj M φ x).trans
          ((congrArg (fun z ↦ (φ.app (op ⦋0⦌) z).obj 0) e.src_eq.symm).trans
            (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat))) ≫
      (φ.app (op ⦋1⦌) e.edge).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (by
        have hnat : φ.app (op ⦋0⦌) (SimplicialObject.δ M 0 e.edge) =
            (nerve G).map (SimplexCategory.δ (n := 0) 0).op (φ.app (op ⦋1⦌) e.edge) :=
          ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ (n := 0) 0).op) e.edge
        exact ((congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat).symm.trans
          (congrArg (fun z ↦ (φ.app (op ⦋0⦌) z).obj 0) e.tgt_eq)).trans
          (nerveToFund_obj M φ y).symm) := by
  dsimp only [nerveToFund]
  exact SSet.FundamentalGroupoid.desc_map_homMk (X := M) (D := G) _ _ _ e

/-- Direct universal bijection `(M ⟶ nerve G) ≃ (M.FundamentalGroupoid ⥤ G)` for any simplicial
set `M` and small groupoid `G`, built from `SSet.FundamentalGroupoid.desc`. -/
def nerveFundEquiv (M : SSet.{u}) (G : Type u) [Groupoid.{u} G] :
    (M ⟶ nerve G) ≃ (M.FundamentalGroupoid ⥤ G) where
  toFun := nerveToFund M G
  invFun F :=
    let edgeOf {m : SimplexCategoryᵒᵖ} (s : M.obj m) {a b : Fin (m.unop.len + 1)} (h : a ≤ b) :
        SSet.Edge (M.map (SimplexCategory.const ⦋0⦌ m.unop a).op s)
          (M.map (SimplexCategory.const ⦋0⦌ m.unop b).op s) :=
      SSet.Edge.mk (M.map (SimplexCategory.mkOfLe a b h).op s)
        (by
          change M.map (SimplexCategory.δ (n := 0) 1).op
            (M.map (SimplexCategory.mkOfLe a b h).op s) = _
          rw [sset_map_comp_apply]
          exact congrArg (fun f : ⦋0⦌ ⟶ m.unop ↦ M.map f.op s)
            (by ext j; match j with | ⟨0, _⟩ => rfl))
        (by
          change M.map (SimplexCategory.δ (n := 0) 0).op
            (M.map (SimplexCategory.mkOfLe a b h).op s) = _
          rw [sset_map_comp_apply]
          exact congrArg (fun f : ⦋0⦌ ⟶ m.unop ↦ M.map f.op s)
            (by ext j; match j with | ⟨0, _⟩ => rfl))
    { app m := ↾fun s ↦
        { obj k := F.obj (SSet.FundamentalGroupoid.mk
            (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s))
          map {a b} hab := F.map (SSet.FundamentalGroupoid.homMk (edgeOf s (leOfHom hab)))
          map_id a := by
            have hdeg : M.map (SimplexCategory.mkOfLe a a (le_refl a)).op s =
                M.map (SimplexCategory.σ (n := 0) 0).op
                  (M.map (SimplexCategory.const ⦋0⦌ m.unop a).op s) := by
              rw [sset_map_comp_apply]
              exact congrArg (fun f : ⦋1⦌ ⟶ m.unop ↦ M.map f.op s)
                (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
            have hedge : edgeOf s (le_refl a) =
                SSet.Edge.id (M.map (SimplexCategory.const ⦋0⦌ m.unop a).op s) := by
              ext; exact hdeg
            change F.map (SSet.FundamentalGroupoid.homMk (edgeOf s (le_refl a))) = _
            rw [hedge, SSet.FundamentalGroupoid.homMk_id, F.map_id]
          map_comp {a b c} hab hbc := by
            rw [← F.map_comp]
            congr 1
            let mk2 : ⦋2⦌ ⟶ m.unop := SimplexCategory.Hom.mk
              { toFun := fun t ↦ if t = 0 then a else if t = 1 then b else c
                monotone' := fun i j hij ↦ by
                  fin_cases i <;> fin_cases j <;>
                    simp_all [leOfHom hab, leOfHom hbc, (leOfHom hab).trans (leOfHom hbc)] }
            have hcs : SSet.Edge.CompStruct
                (edgeOf s (leOfHom hab)) (edgeOf s (leOfHom hbc))
                (edgeOf s (leOfHom (hab ≫ hbc))) :=
              SSet.Edge.CompStruct.mk (M.map mk2.op s)
                (by change M.map (SimplexCategory.δ 2).op (M.map mk2.op s) = _
                    rw [sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ m.unop ↦ M.map f.op s)
                      (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
                (by change M.map (SimplexCategory.δ 0).op (M.map mk2.op s) = _
                    rw [sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ m.unop ↦ M.map f.op s)
                      (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
                (by change M.map (SimplexCategory.δ 1).op (M.map mk2.op s) = _
                    rw [sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ m.unop ↦ M.map f.op s)
                      (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
            exact hcs.homMk_comp.symm }
      naturality m₁ m₂ θ := by
        apply ConcreteCategory.hom_ext
        intro s
        have hobj (k : Fin (m₂.unop.len + 1)) :
            M.map (SimplexCategory.const ⦋0⦌ m₂.unop k).op (M.map θ s) =
              M.map (SimplexCategory.const ⦋0⦌ m₁.unop (θ.unop.toOrderHom k)).op s := by
          rw [sset_map_comp_apply]
          exact congrArg (fun f : ⦋0⦌ ⟶ m₁.unop ↦ M.map f.op s)
            (by ext j; match j with | ⟨0, _⟩ => rfl)
        refine CategoryTheory.Functor.ext (fun k ↦ by
            change F.obj (SSet.FundamentalGroupoid.mk (M.map (SimplexCategory.const ⦋0⦌ m₂.unop k).op (M.map θ s))) =
              F.obj (SSet.FundamentalGroupoid.mk (M.map (SimplexCategory.const ⦋0⦌ m₁.unop (θ.unop.toOrderHom k)).op s))
            rw [hobj k])
          (fun a b hab ↦ ?_)
        have hsrc : M.map (SimplexCategory.mkOfLe a b (leOfHom hab)).op (M.map θ s) =
            M.map (SimplexCategory.mkOfLe (θ.unop.toOrderHom a) (θ.unop.toOrderHom b)
              (θ.unop.toOrderHom.monotone (leOfHom hab))).op s := by
          rw [sset_map_comp_apply]
          exact congrArg (fun f : ⦋1⦌ ⟶ m₁.unop ↦ M.map f.op s)
            (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        have hEdgeEq : ∀ {x₀ x₁ y₀ y₁ : M _⦋0⦌} (e₁ : SSet.Edge x₀ x₁) (e₂ : SSet.Edge y₀ y₁)
            (hx : x₀ = y₀) (hy : x₁ = y₁), e₁.edge = e₂.edge →
            F.map (SSet.FundamentalGroupoid.homMk e₁) =
              eqToHom (congrArg (fun z ↦ F.obj (SSet.FundamentalGroupoid.mk z)) hx) ≫
              F.map (SSet.FundamentalGroupoid.homMk e₂) ≫
              eqToHom (congrArg (fun z ↦ F.obj (SSet.FundamentalGroupoid.mk z)) hy).symm := by
          rintro x₀ x₁ _ _ e₁ e₂ rfl rfl he
          have : e₁ = e₂ := by ext; exact he
          subst this; simp
        exact hEdgeEq (edgeOf (M.map θ s) (leOfHom hab))
          (edgeOf s (θ.unop.toOrderHom.monotone (leOfHom hab))) (hobj a) (hobj b) hsrc }
  left_inv φ := by
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro s
    apply composableArrows_ext_of_edges
    · intro k
      have hnat := ConcreteCategory.congr_hom
        (φ.naturality (SimplexCategory.const ⦋0⦌ m.unop k).op) s
      exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat
    · intro a b hab
      rw [nerve_eval_mkOfLe φ s hab]
      refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun t₁ t₂ ht ↦ ?_)
      · fin_cases t
        · have hnat1 : φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
              (M.map (SimplexCategory.mkOfLe a b hab).op s)) =
              (nerve G).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
                (φ.app (op ⦋1⦌) (M.map (SimplexCategory.mkOfLe a b hab).op s)) :=
            ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
              (M.map (SimplexCategory.mkOfLe a b hab).op s)
          have hcomp : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
              (M.map (SimplexCategory.mkOfLe a b hab).op s) =
              M.map (SimplexCategory.const ⦋0⦌ m.unop a).op s := by
            rw [sset_map_comp_apply]
            exact congrArg (fun f : ⦋0⦌ ⟶ m.unop ↦ M.map f.op s) (by ext j; match j with | ⟨0, _⟩ => rfl)
          rw [hcomp] at hnat1
          exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat1
        · have hnat1 : φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
              (M.map (SimplexCategory.mkOfLe a b hab).op s)) =
              (nerve G).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
                (φ.app (op ⦋1⦌) (M.map (SimplexCategory.mkOfLe a b hab).op s)) :=
            ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
              (M.map (SimplexCategory.mkOfLe a b hab).op s)
          have hcomp : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
              (M.map (SimplexCategory.mkOfLe a b hab).op s) =
              M.map (SimplexCategory.const ⦋0⦌ m.unop b).op s := by
            rw [sset_map_comp_apply]
            exact congrArg (fun f : ⦋0⦌ ⟶ m.unop ↦ M.map f.op s) (by ext j; match j with | ⟨0, _⟩ => rfl)
          rw [hcomp] at hnat1
          exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat1
      · have hconst (k : Fin (m.unop.len + 1)) :
            (φ.app (op ⦋1⦌) (M.map (SimplexCategory.const ⦋1⦌ m.unop k).op s)).map
              (homOfLE (Fin.zero_le 1)) =
            eqToHom (by
              have h0 : φ.app (op ⦋1⦌) (M.map (SimplexCategory.σ (n := 0) 0).op
                  (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)) =
                  (nerve G).map (SimplexCategory.σ (n := 0) 0).op
                    (φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)) :=
                ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.σ (n := 0) 0).op)
                  (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)
              have hdeg : M.map (SimplexCategory.σ (n := 0) 0).op
                  (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s) =
                  M.map (SimplexCategory.const ⦋1⦌ m.unop k).op s := by
                rw [sset_map_comp_apply]
                exact congrArg (fun f : ⦋1⦌ ⟶ m.unop ↦ M.map f.op s)
                  (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
              rw [hdeg] at h0
              have h00 := congrArg (fun c : ComposableArrows G 1 ↦ c.obj 0) h0
              have h01 := congrArg (fun c : ComposableArrows G 1 ↦ c.obj 1) h0
              exact h00.trans h01.symm) := by
          have h0 : φ.app (op ⦋1⦌) (M.map (SimplexCategory.σ (n := 0) 0).op
              (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)) =
              (nerve G).map (SimplexCategory.σ (n := 0) 0).op
                (φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)) :=
            ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.σ (n := 0) 0).op)
              (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)
          have hdeg : M.map (SimplexCategory.σ (n := 0) 0).op
              (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s) =
              M.map (SimplexCategory.const ⦋1⦌ m.unop k).op s := by
            rw [sset_map_comp_apply]
            exact congrArg (fun f : ⦋1⦌ ⟶ m.unop ↦ M.map f.op s)
              (by ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
          rw [hdeg] at h0
          have hm := Functor.congr_hom h0 (homOfLE (Fin.zero_le 1))
          have hmap : ((nerve G).map (SimplexCategory.σ (n := 0) 0).op
              (φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s))).map
              (homOfLE (Fin.zero_le 1)) =
              𝟙 ((φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)).obj 0) :=
            (φ.app (op ⦋0⦌) (M.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)).map_id 0
          have hEqId : ∀ {a b c : G} (h₁ : a = b) (h₂ : b = c),
              eqToHom h₁ ≫ 𝟙 b ≫ eqToHom h₂ = eqToHom (h₁.trans h₂) := by
            rintro a _ _ rfl rfl; simp
          exact hm.trans (by rw [hmap]; exact hEqId _ _)
        have hSwap : ∀ {f g : ⦋1⦌ ⟶ m.unop} (hfg : f = g) {x y : M _⦋0⦌} (h1 h2),
            (φ.app (op ⦋1⦌) (SSet.Edge.mk (X := M) (x₀ := x) (x₁ := y)
                (M.map f.op s) h1 h2).edge).map (homOfLE (Fin.zero_le 1)) =
              eqToHom (congrArg (fun c : ComposableArrows G 1 ↦ c.obj 0)
                (congrArg (φ.app (op ⦋1⦌)) (congrArg (fun u : ⦋1⦌ ⟶ m.unop ↦ M.map u.op s) hfg))) ≫
                (φ.app (op ⦋1⦌) (M.map g.op s)).map (homOfLE (Fin.zero_le 1)) ≫
                eqToHom (congrArg (fun c : ComposableArrows G 1 ↦ c.obj 1)
                  (congrArg (φ.app (op ⦋1⦌))
                    (congrArg (fun u : ⦋1⦌ ⟶ m.unop ↦ M.map u.op s) hfg.symm))) := by
          rintro f _ rfl x y h1 h2; simp
        fin_cases t₁ <;> fin_cases t₂
        · have h' : ht = 𝟙 0 := Subsingleton.elim _ _; subst h'
          have hmk : SimplexCategory.mkOfLe ((SimplexCategory.mkOfLe a b hab).toOrderHom 0)
              ((SimplexCategory.mkOfLe a b hab).toOrderHom 0) (le_refl _) =
              SimplexCategory.const ⦋1⦌ m.unop a := by
            ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have hid : ((φ.app (op ⦋1⦌) (M.map (SimplexCategory.mkOfLe a b hab).op s)).map (𝟙 0)) =
              𝟙 _ :=
            CategoryTheory.Functor.map_id _ 0
          dsimp only [CategoryTheory.Functor.comp_map]
          change (nerveToFund M G φ).map (SSet.FundamentalGroupoid.homMk _) = _
          rw [nerveToFund_map_homMk]
          erw [hSwap hmk, hconst a, hid]
          simp
        · have h' : ht = homOfLE (Fin.zero_le 1) := Subsingleton.elim _ _; subst h'
          have hmk : SimplexCategory.mkOfLe ((SimplexCategory.mkOfLe a b hab).toOrderHom 0)
              ((SimplexCategory.mkOfLe a b hab).toOrderHom 1) hab =
              SimplexCategory.mkOfLe a b hab := by
            ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          dsimp only [CategoryTheory.Functor.comp_map]
          change (nerveToFund M G φ).map (SSet.FundamentalGroupoid.homMk _) = _
          rw [nerveToFund_map_homMk]
          erw [hSwap hmk]
        · exact (Nat.not_succ_le_zero 0 (leOfHom ht)).elim
        · have h' : ht = 𝟙 1 := Subsingleton.elim _ _; subst h'
          have hmk : SimplexCategory.mkOfLe ((SimplexCategory.mkOfLe a b hab).toOrderHom 1)
              ((SimplexCategory.mkOfLe a b hab).toOrderHom 1) (le_refl _) =
              SimplexCategory.const ⦋1⦌ m.unop b := by
            ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
          have hid : ((φ.app (op ⦋1⦌) (M.map (SimplexCategory.mkOfLe a b hab).op s)).map (𝟙 1)) =
              𝟙 _ :=
            CategoryTheory.Functor.map_id _ 1
          dsimp only [CategoryTheory.Functor.comp_map]
          change (nerveToFund M G φ).map (SSet.FundamentalGroupoid.homMk _) = _
          rw [nerveToFund_map_homMk]
          erw [hSwap hmk, hconst b, hid]
          simp
  right_inv F := by
    refine SSet.FundamentalGroupoid.functor_ext (X := M) (D := G) (fun x ↦ ?_) (fun {x y} e ↦ ?_)
    · rw [nerveToFund_obj]
      change F.obj (SSet.FundamentalGroupoid.mk (M.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)) =
        F.obj (SSet.FundamentalGroupoid.mk x)
      have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
        apply Quiver.Hom.op_inj; ext j; match j with | ⟨0, _⟩ => rfl
      rw [hid, M.map_id]; rfl
    · rw [nerveToFund_map_homMk]
      have hid : (SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le 1)).op = 𝟙 (op ⦋1⦌) := by
        apply Quiver.Hom.op_inj; ext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      have hsrc : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = x := by
        rw [simplex_const_0_eq_δ1]; exact e.src_eq
      have htgt : M.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = y := by
        rw [simplex_const_1_eq_δ0]; exact e.tgt_eq
      have hedge : M.map (SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le 1)).op e.edge = e.edge := by
        rw [hid, M.map_id]; rfl
      have hEdgeEq : ∀ {x₀ x₁ y₀ y₁ : M _⦋0⦌} (e₁ : SSet.Edge x₀ x₁) (e₂ : SSet.Edge y₀ y₁)
          (hx : x₀ = y₀) (hy : x₁ = y₁), e₁.edge = e₂.edge →
          F.map (SSet.FundamentalGroupoid.homMk e₁) =
            eqToHom (congrArg (fun z ↦ F.obj (SSet.FundamentalGroupoid.mk z)) hx) ≫
            F.map (SSet.FundamentalGroupoid.homMk e₂) ≫
            eqToHom (congrArg (fun z ↦ F.obj (SSet.FundamentalGroupoid.mk z)) hy).symm := by
        rintro x₀ x₁ _ _ e₁ e₂ rfl rfl he
        have : e₁ = e₂ := by ext; exact he
        subst this; simp
      have h1 := hEdgeEq (SSet.Edge.mk (M.map (SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le 1)).op e.edge)
        ((congrArg (SimplicialObject.δ M 1) hedge).trans (e.src_eq.trans hsrc.symm))
        ((congrArg (SimplicialObject.δ M 0) hedge).trans (e.tgt_eq.trans htgt.symm)))
        e hsrc htgt hedge
      change eqToHom _ ≫ F.map (SSet.FundamentalGroupoid.homMk _) ≫ eqToHom _ =
        eqToHom _ ≫ F.map (SSet.FundamentalGroupoid.homMk e) ≫ eqToHom _
      rw [h1]
      simp

theorem nerveFundEquiv_obj (M : SSet.{u}) {G : Type u} [Groupoid.{u} G]
    (φ : M ⟶ nerve G) (x : M _⦋0⦌) :
    (nerveFundEquiv M G φ).obj (SSet.FundamentalGroupoid.mk x) = (φ.app (op ⦋0⦌) x).obj 0 :=
  nerveToFund_obj M φ x

theorem nerveFundEquiv_map_homMk (M : SSet.{u}) {G : Type u} [Groupoid.{u} G]
    (φ : M ⟶ nerve G) {x y : M _⦋0⦌} (e : SSet.Edge x y) :
    (nerveFundEquiv M G φ).map (SSet.FundamentalGroupoid.homMk e) =
      eqToHom (by
        have hnat : φ.app (op ⦋0⦌) (SimplicialObject.δ M 1 e.edge) =
            (nerve G).map (SimplexCategory.δ (n := 0) 1).op (φ.app (op ⦋1⦌) e.edge) :=
          ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ (n := 0) 1).op) e.edge
        exact (nerveFundEquiv_obj M φ x).trans
          ((congrArg (fun z ↦ (φ.app (op ⦋0⦌) z).obj 0) e.src_eq.symm).trans
            (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat))) ≫
      (φ.app (op ⦋1⦌) e.edge).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (by
        have hnat : φ.app (op ⦋0⦌) (SimplicialObject.δ M 0 e.edge) =
            (nerve G).map (SimplexCategory.δ (n := 0) 0).op (φ.app (op ⦋1⦌) e.edge) :=
          ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ (n := 0) 0).op) e.edge
        exact ((congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat).symm.trans
          (congrArg (fun z ↦ (φ.app (op ⦋0⦌) z).obj 0) e.tgt_eq)).trans
          (nerveFundEquiv_obj M φ y).symm) :=
  nerveToFund_map_homMk M φ e

theorem nerveFundEquiv_natural_left {M₁ M₂ : SSet.{u}} (f : M₁ ⟶ M₂)
    {G : Type u} [Groupoid.{u} G] (φ : M₂ ⟶ nerve G) :
    nerveFundEquiv M₁ G (f ≫ φ) = SSet.mapFundamentalGroupoid f ⋙ nerveFundEquiv M₂ G φ := by
  refine SSet.FundamentalGroupoid.functor_ext (X := M₁) (D := G)
    (fun x ↦ (nerveFundEquiv_obj M₁ (f ≫ φ) x).trans (nerveFundEquiv_obj M₂ φ _).symm)
    (fun {x y} e ↦ ?_)
  simp [nerveFundEquiv_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]

theorem nerveFundEquiv_natural_right (M : SSet.{u}) {G H : Type u} [Groupoid.{u} G]
    [Groupoid.{u} H] (F : G ⥤ H) (φ : M ⟶ nerve G) :
    nerveFundEquiv M H (φ ≫ nerveMap F) = nerveFundEquiv M G φ ⋙ F := by
  refine SSet.FundamentalGroupoid.functor_ext (X := M) (D := H)
    (fun x ↦ (nerveFundEquiv_obj M (φ ≫ nerveMap F) x).trans
      (congrArg F.obj (nerveFundEquiv_obj M φ x)).symm)
    (fun {x y} e ↦ ?_)
  simp [nerveFundEquiv_map_homMk, nerveMap, eqToHom_map]

private theorem exists_fin_ne_two {n : ℕ} (hn : n ≠ 0) (a b : Fin (n + 2)) :
    ∃ m : Fin (n + 2), m ≠ a ∧ m ≠ b := by
  by_cases h0 : (0 : Fin (n + 2)) ≠ a ∧ (0 : Fin (n + 2)) ≠ b
  · exact ⟨0, h0.1, h0.2⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ a ∧ (⟨1, by omega⟩ : Fin (n + 2)) ≠ b
    · exact ⟨⟨1, by omega⟩, h1.1, h1.2⟩
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> (
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        have ha0 : a.val = 0 ∨ b.val = 0 := by
          by_contra hc
          push Not at hc
          exact h0 ⟨fun e ↦ hc.1 (congrArg Fin.val e).symm,
            fun e ↦ hc.2 (congrArg Fin.val e).symm⟩
        have ha1 : a.val = 1 ∨ b.val = 1 := by
          by_contra hc
          push Not at hc
          exact h1 ⟨fun e ↦ hc.1 (congrArg Fin.val e).symm,
            fun e ↦ hc.2 (congrArg Fin.val e).symm⟩
        omega)

private theorem yonedaEquiv_eval_const {G : Type u} [SmallCategory G] {m : ℕ}
    (v : Δ[m] ⟶ nerve G) (k : Fin (m + 1)) :
    (v.app (op ⦋0⦌) (stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).toOrderHom)).obj 0 =
      (SSet.yonedaEquiv v).obj k := by
  let idm : Δ[m] _⦋m⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)
  have hnat : v.app (op ⦋0⦌) (Δ[m].map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op idm) =
      (nerve G).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op (v.app (op ⦋m⦌) idm) :=
    ConcreteCategory.congr_hom (v.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op) idm
  have hsrc : Δ[m].map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op idm =
      stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).toOrderHom :=
    stdSimplex.ext _ _ (fun j ↦ by fin_cases j; rfl)
  rw [hsrc] at hnat
  exact congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat

/-- `n = 0` horn lifting (`Λ[1, i] ⟶ Δ[1]`) for `nerveMap P.core` of a folk isofibration `P`. -/
private theorem nerveMap_core_lift_horn1 {C D : FolkCat.{u}} (P : C ⟶ D)
    (hP : fibrations FolkCat.{u} P) (i : Fin 2) :
    HasLiftingProperty Λ[1, i].ι (nerveMap P.core) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let cY : ComposableArrows (Core D.Carrier) 1 := SSet.yonedaEquiv v
  let k : Fin 2 := i
  let k' : Fin 2 := ⟨1 - i.val, by omega⟩
  have hne : k ≠ k' := by fin_cases i <;> decide
  have hkMem : stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).toOrderHom ∈
      (Λ[1, i] : SSet.Subcomplex Δ[1]).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    exact ⟨k', hne.symm, fun ⟨_, hz⟩ ↦ hne hz⟩
  let v0 : Λ[1, i].toSSet _⦋0⦌ := ⟨stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).toOrderHom, hkMem⟩
  let x0 : Core C.Carrier := (u.app (op ⦋0⦌) v0).obj 0
  have hx0 : P.core.obj x0 = cY.obj k := by
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) v0
    have hw0 := congrArg (fun c : ComposableArrows (Core D.Carrier) 0 ↦ c.obj 0) hw
    exact hw0.trans (yonedaEquiv_eval_const v k)
  have hP0 : P.obj x0.of = (cY.obj k).of := congrArg Core.of hx0
  let eY : (cY.obj k).of ≅ (cY.obj k').of :=
    if hi : i.val = 0 then
      eqToIso (by rw [show k = 0 from Fin.ext hi]) ≪≫
        (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso ≪≫
        eqToIso (by rw [show k' = 1 from Fin.ext (by dsimp [k']; omega)])
    else
      have hi1 : i.val = 1 := by omega
      eqToIso (by rw [show k = 1 from Fin.ext hi1]) ≪≫
        (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.symm ≪≫
        eqToIso (by rw [show k' = 0 from Fin.ext (by dsimp [k']; omega)])
  obtain ⟨x1, hx1, d, hd⟩ := hP (eqToIso hP0 ≪≫ eY)
  let cX : ComposableArrows (Core C.Carrier) 1 :=
    if hi : i.val = 0 then
      ComposableArrows.mk₁ (C := Core C.Carrier) (X₀ := x0) (X₁ := ⟨x1⟩) ⟨d⟩
    else
      ComposableArrows.mk₁ (C := Core C.Carrier) (X₀ := ⟨x1⟩) (X₁ := x0) ⟨d.symm⟩
  let lift1 : Δ[1] ⟶ nerve (Core C.Carrier) := (SSet.yonedaEquiv (X := nerve (Core C.Carrier))).symm cX
  refine ⟨⟨lift1, ?_, ?_⟩⟩
  · suffices ∀ (lift1' : Δ[1] ⟶ nerve (Core C.Carrier)), SSet.yonedaEquiv lift1' = cX →
        Λ[1, i].ι ≫ lift1' = u from
      this lift1 ((SSet.yonedaEquiv (X := nerve (Core C.Carrier))).apply_symm_apply cX)
    intro lift1' hlv
    apply SSet.hom_ext
    rintro ⟨m⟩
    apply ConcreteCategory.hom_ext
    intro s
    have hsConst : s = Λ[1, i].toSSet.map (SimplexCategory.const m ⦋0⦌ 0).op v0 := by
      apply Subtype.ext
      apply stdSimplex.ext
      intro j
      obtain ⟨j₀, hj₀ne, hj₀not⟩ := (mem_horn_iff_notMem_range s.val i).mp s.property
      have hj₀ : j₀ = k' := by
        have hv : j₀.val ≠ i.val := fun h ↦ hj₀ne (Fin.ext h)
        exact Fin.ext (by dsimp [k']; omega)
      subst hj₀
      change (stdSimplex.asOrderHom s.val) j = k
      by_contra hne'
      apply hj₀not
      refine ⟨j, ?_⟩
      change (stdSimplex.asOrderHom s.val) j = k'
      have hv : ((stdSimplex.asOrderHom s.val) j).val ≠ i.val := fun h ↦ hne' (Fin.ext h)
      exact Fin.ext (by dsimp [k']; omega)
    rw [hsConst]
    have hnat1 : u.app (op m) (Λ[1, i].toSSet.map (SimplexCategory.const m ⦋0⦌ 0).op v0) =
        (nerve (Core C.Carrier)).map (SimplexCategory.const m ⦋0⦌ 0).op (u.app (op ⦋0⦌) v0) :=
      ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const m ⦋0⦌ 0).op) v0
    have hnat2 : (Λ[1, i].ι ≫ lift1').app (op m)
        (Λ[1, i].toSSet.map (SimplexCategory.const m ⦋0⦌ 0).op v0) =
        (nerve (Core C.Carrier)).map (SimplexCategory.const m ⦋0⦌ 0).op
          ((Λ[1, i].ι ≫ lift1').app (op ⦋0⦌) v0) :=
      ConcreteCategory.congr_hom ((Λ[1, i].ι ≫ lift1').naturality (SimplexCategory.const m ⦋0⦌ 0).op) v0
    refine (hnat2.trans (congrArg ((nerve (Core C.Carrier)).map (SimplexCategory.const m ⦋0⦌ 0).op) ?_)).trans hnat1.symm
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun a b f ↦ ?_)
    · rcases x with ⟨_ | n, hx⟩
      · change (lift1'.app (op ⦋0⦌) v0.val).obj 0 = x0
        have hev := yonedaEquiv_eval_const lift1' k
        rw [hlv] at hev
        rw [hev]
        fin_cases i <;> rfl
      · exact (Nat.not_succ_le_zero n (Nat.le_of_lt_succ hx)).elim
    · apply Core.hom_ext
      rcases a with ⟨_ | n, ha⟩
      · rcases b with ⟨_ | m, hb⟩
        · have hf : f = 𝟙 0 := Subsingleton.elim _ _; subst hf; simp
        · exact (Nat.not_succ_le_zero m (Nat.le_of_lt_succ hb)).elim
      · exact (Nat.not_succ_le_zero n (Nat.le_of_lt_succ ha)).elim
  · apply SSet.yonedaEquiv.injective
    change cX ⋙ P.core = cY
    fin_cases i
    · have hcX : cX = ComposableArrows.mk₁ (C := Core C.Carrier) (X₀ := x0) (X₁ := ⟨x1⟩)
          (show x0 ⟶ ⟨x1⟩ from ⟨d⟩) :=
        dite_eq_left rfl
      have heY : eY = eqToIso rfl ≪≫
          (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso ≪≫ eqToIso rfl :=
        dite_eq_left rfl
      rw [hcX]
      rw [heY] at hd
      refine CategoryTheory.Functor.ext (fun t ↦ by fin_cases t; exact hx0; exact congrArg Core.mk hx1)
        (fun a b f ↦ ?_)
      fin_cases a <;> fin_cases b
      · have hf : f = 𝟙 0 := Subsingleton.elim _ _; subst hf; simp
      · apply Core.hom_ext
        have hEqCore : ∀ {u v : Core D.Carrier} (h : u = v),
            (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by rintro u _ rfl; rfl
        have hhom := congrArg Iso.hom hd
        have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf
        change P.map d.hom = (eqToHom (hx0 : P.core.obj x0 = cY.obj 0)).iso.hom ≫
          (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.hom ≫
          (eqToHom (congrArg Core.mk hx1.symm : cY.obj 1 = P.core.obj ⟨x1⟩)).iso.hom
        rw [hEqCore, hEqCore]
        change P.map d.hom = eqToHom hP0 ≫ (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.hom ≫
          eqToHom hx1.symm
        change P.map d.hom ≫ eqToHom hx1 =
          eqToHom hP0 ≫ 𝟙 _ ≫ (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.hom ≫ 𝟙 _ at hhom
        simp only [Category.id_comp, Category.comp_id] at hhom
        rw [← Category.assoc, ← hhom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      · exact (Nat.not_succ_le_zero 0 (leOfHom f)).elim
      · have hf : f = 𝟙 1 := Subsingleton.elim _ _; subst hf; simp
    · have hcX : cX = ComposableArrows.mk₁ (C := Core C.Carrier) (X₀ := ⟨x1⟩) (X₁ := x0)
          (show ⟨x1⟩ ⟶ x0 from ⟨d.symm⟩) :=
        dite_eq_right Nat.one_ne_zero
      have heY : eY = eqToIso rfl ≪≫
          (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.symm ≪≫ eqToIso rfl :=
        dite_eq_right Nat.one_ne_zero
      rw [hcX]
      rw [heY] at hd
      refine CategoryTheory.Functor.ext (fun t ↦ by fin_cases t; exact congrArg Core.mk hx1; exact hx0)
        (fun a b f ↦ ?_)
      fin_cases a <;> fin_cases b
      · have hf : f = 𝟙 0 := Subsingleton.elim _ _; subst hf; simp
      · apply Core.hom_ext
        have hEqCore : ∀ {u v : Core D.Carrier} (h : u = v),
            (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by rintro u _ rfl; rfl
        have hinv := congrArg Iso.inv hd
        have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf
        change P.map d.inv = (eqToHom (congrArg Core.mk hx1 : P.core.obj ⟨x1⟩ = cY.obj 0)).iso.hom ≫
          (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.hom ≫
          (eqToHom (hx0.symm : cY.obj 1 = P.core.obj x0)).iso.hom
        rw [hEqCore, hEqCore]
        change P.map d.inv = eqToHom hx1 ≫ (cY.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))).iso.hom ≫
          eqToHom hP0.symm
        simp only [Iso.trans_inv, eqToIso.inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv,
          eqToHom_refl, Category.id_comp, Category.comp_id] at hinv
        have h := congrArg (eqToHom hx1 ≫ ·) hinv
        simpa [Category.assoc] using h
      · exact (Nat.not_succ_le_zero 0 (leOfHom f)).elim
      · have hf : f = 𝟙 1 := Subsingleton.elim _ _; subst hf; simp

private theorem yonedaEquiv_eval_mkOfLe {G : Type u} [SmallCategory G] {n : ℕ}
    (liftN : Δ[n + 1] ⟶ nerve G) (cX : ComposableArrows G (n + 1))
    (hlv : SSet.yonedaEquiv liftN = cX) {m : SimplexCategoryᵒᵖ} (s : Δ[n + 1].obj m)
    {a b : Fin (m.unop.len + 1)} (hab : a ≤ b) :
    liftN.app (op ⦋1⦌) (Δ[n + 1].map (SimplexCategory.mkOfLe a b hab).op s) =
      (nerve G).map (SimplexCategory.mkOfLe ((stdSimplex.asOrderHom s) a)
        ((stdSimplex.asOrderHom s) b) ((stdSimplex.asOrderHom s).monotone hab)).op cX := by
  let idn : Δ[n + 1] _⦋n + 1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)
  have hnat' : liftN.app (op ⦋1⦌)
      (Δ[n + 1].map (SimplexCategory.mkOfLe ((stdSimplex.asOrderHom s) a)
        ((stdSimplex.asOrderHom s) b) ((stdSimplex.asOrderHom s).monotone hab)).op idn) =
      (nerve G).map (SimplexCategory.mkOfLe ((stdSimplex.asOrderHom s) a)
        ((stdSimplex.asOrderHom s) b) ((stdSimplex.asOrderHom s).monotone hab)).op
        (liftN.app (op ⦋n + 1⦌) idn) :=
    ConcreteCategory.congr_hom
      (liftN.naturality (SimplexCategory.mkOfLe ((stdSimplex.asOrderHom s) a)
        ((stdSimplex.asOrderHom s) b) ((stdSimplex.asOrderHom s).monotone hab)).op) idn
  have hEqS : Δ[n + 1].map (SimplexCategory.mkOfLe ((stdSimplex.asOrderHom s) a)
        ((stdSimplex.asOrderHom s) b) ((stdSimplex.asOrderHom s).monotone hab)).op idn =
      Δ[n + 1].map (SimplexCategory.mkOfLe a b hab).op s :=
    stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  exact (congrArg (liftN.app (op ⦋1⦌)) hEqS.symm).trans (hnat'.trans (congrArg _ hlv))

private theorem horn_lift_eq_of_vertices_edges {G : Type u} [SmallCategory G] {n : ℕ}
    (i : Fin (n + 2)) (u : Λ[n + 1, i].toSSet ⟶ nerve G) (cX : ComposableArrows G (n + 1))
    (hVert : ∀ (v : Λ[n + 1, i].toSSet _⦋0⦌),
      (u.app (op ⦋0⦌) v).obj 0 = cX.obj ((stdSimplex.asOrderHom v.val) 0))
    (hEdge : ∀ (s : Λ[n + 1, i].toSSet _⦋1⦌),
      u.app (op ⦋1⦌) s =
        (nerve G).map (SimplexCategory.mkOfLe ((stdSimplex.asOrderHom s.val) 0)
          ((stdSimplex.asOrderHom s.val) 1) ((stdSimplex.asOrderHom s.val).monotone (Fin.zero_le 1))).op cX) :
    Λ[n + 1, i].ι ≫ (SSet.yonedaEquiv (X := nerve G)).symm cX = u := by
  suffices ∀ (liftN : Δ[n + 1] ⟶ nerve G), SSet.yonedaEquiv liftN = cX →
      Λ[n + 1, i].ι ≫ liftN = u from
    this _ ((SSet.yonedaEquiv (X := nerve G)).apply_symm_apply cX)
  intro liftN hlv
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro s
  apply composableArrows_ext_of_edges
  · intro k
    have hnat : u.app (op ⦋0⦌) (Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ m.unop k).op s) =
        (nerve G).map (SimplexCategory.const ⦋0⦌ m.unop k).op (u.app m s) :=
      ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ m.unop k).op) s
    have hv := hVert (Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ m.unop k).op s)
    have hu : (u.app m s).obj k = cX.obj ((stdSimplex.asOrderHom s.val) k) :=
      (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat).symm.trans hv
    have hnat' : liftN.app (op ⦋0⦌)
        (Δ[n + 1].map (SimplexCategory.const ⦋0⦌ m.unop k).op s.val) =
        (nerve G).map (SimplexCategory.const ⦋0⦌ m.unop k).op (liftN.app m s.val) :=
      ConcreteCategory.congr_hom (liftN.naturality (SimplexCategory.const ⦋0⦌ m.unop k).op) s.val
    have hs' : Δ[n + 1].map (SimplexCategory.const ⦋0⦌ m.unop k).op s.val =
        stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ ((stdSimplex.asOrderHom s.val) k)).toOrderHom :=
      stdSimplex.ext _ _ fun j ↦ by match j with | ⟨0, _⟩ => rfl
    have h0 := (congrArg (fun c : ComposableArrows G 0 ↦ c.obj 0) hnat').symm.trans
      (congrArg (fun x ↦ (liftN.app (op ⦋0⦌) x).obj 0) hs')
    have h1 := yonedaEquiv_eval_const liftN ((stdSimplex.asOrderHom s.val) k)
    rw [hlv] at h1
    exact (h0.trans h1).trans hu.symm
  · intro a b hab
    rw [nerve_eval_mkOfLe (Λ[n + 1, i].ι ≫ liftN) s hab, nerve_eval_mkOfLe u s hab]
    exact (yonedaEquiv_eval_mkOfLe liftN cX hlv s.val hab).trans
      (hEdge (Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe a b hab).op s)).symm

/-- `n ≥ 1` horn lifting (`Λ[n + 1, i] ⟶ Δ[n + 1]`) for `nerveMap P.core` (star-from-`i`). -/
private theorem nerveMap_core_lift_horn_ge2 {C D : FolkCat.{u}} (P : C ⟶ D)
    {n : ℕ} (hn : n ≠ 0) (i : Fin (n + 2)) :
    HasLiftingProperty Λ[n + 1, i].ι (nerveMap P.core) := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  let cY : ComposableArrows (Core D.Carrier) (n + 1) := SSet.yonedaEquiv v
  have hvMem (k : Fin (n + 2)) :
      stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).toOrderHom ∈
        (Λ[n + 1, i] : SSet.Subcomplex Δ[n + 1]).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨m, hmi, hmk⟩ := exists_fin_ne_two hn i k
    exact ⟨m, hmi, fun ⟨_, hz⟩ ↦ hmk hz.symm⟩
  let vOf (k : Fin (n + 2)) : Λ[n + 1, i].toSSet _⦋0⦌ :=
    ⟨stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k).toOrderHom, hvMem k⟩
  let xObj (k : Fin (n + 2)) : Core C.Carrier := (u.app (op ⦋0⦌) (vOf k)).obj 0
  have hxP (k : Fin (n + 2)) : P.core.obj (xObj k) = cY.obj k := by
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) (vOf k)
    have hw0 := congrArg (fun c : ComposableArrows (Core D.Carrier) 0 ↦ c.obj 0) hw
    exact hw0.trans (yonedaEquiv_eval_const v k)
  have heMem {a b : Fin (n + 2)} (hab : a ≤ b) (hi : a = i ∨ b = i) :
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (Λ[n + 1, i] : SSet.Subcomplex Δ[n + 1]).obj (op ⦋1⦌) := by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨m, hma, hmb⟩ := exists_fin_ne_two hn a b
    refine ⟨m, by rcases hi with rfl | rfl <;> assumption, fun ⟨t, ht⟩ ↦ ?_⟩
    fin_cases t
    · exact hma ht.symm
    · exact hmb ht.symm
  let edgeOf {a b : Fin (n + 2)} (hab : a ≤ b) (hi : a = i ∨ b = i) : Λ[n + 1, i].toSSet _⦋1⦌ :=
    ⟨stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom, heMem hab hi⟩
  have hedge0 {a b : Fin (n + 2)} (hab : a ≤ b) (hi : a = i ∨ b = i) :
      ((u.app (op ⦋1⦌) (edgeOf hab hi)).obj 0) = xObj a := by
    have hnat : u.app (op ⦋0⦌) (Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (edgeOf hab hi)) =
        (nerve (Core C.Carrier)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (u.app (op ⦋1⦌) (edgeOf hab hi)) :=
      ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (edgeOf hab hi)
    have hsrc : Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (edgeOf hab hi) = vOf a :=
      Subtype.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
    rw [hsrc] at hnat
    exact congrArg (fun c : ComposableArrows (Core C.Carrier) 0 ↦ c.obj 0) hnat.symm
  have hedge1 {a b : Fin (n + 2)} (hab : a ≤ b) (hi : a = i ∨ b = i) :
      ((u.app (op ⦋1⦌) (edgeOf hab hi)).obj 1) = xObj b := by
    have hnat : u.app (op ⦋0⦌) (Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (edgeOf hab hi)) =
        (nerve (Core C.Carrier)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (u.app (op ⦋1⦌) (edgeOf hab hi)) :=
      ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (edgeOf hab hi)
    have hsrc : Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (edgeOf hab hi) = vOf b :=
      Subtype.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
    rw [hsrc] at hnat
    exact congrArg (fun c : ComposableArrows (Core C.Carrier) 0 ↦ c.obj 0) hnat.symm
  let starIso (k : Fin (n + 2)) : xObj i ≅ xObj k :=
    if h : i ≤ k then
      let e := u.app (op ⦋1⦌) (edgeOf h (Or.inl rfl))
      eqToIso (hedge0 h (Or.inl rfl)).symm ≪≫
        asIso (e.map (homOfLE (Fin.zero_le 1))) ≪≫
        eqToIso (hedge1 h (Or.inl rfl))
    else
      let h' : k ≤ i := le_of_not_ge h
      let e := u.app (op ⦋1⦌) (edgeOf h' (Or.inr rfl))
      (eqToIso (hedge0 h' (Or.inr rfl)).symm ≪≫
        asIso (e.map (homOfLE (Fin.zero_le 1))) ≪≫
        eqToIso (hedge1 h' (Or.inr rfl))).symm
  let cX : ComposableArrows (Core C.Carrier) (n + 1) :=
    { obj := xObj
      map {a b} _ := (starIso a).inv ≫ (starIso b).hom
      map_id a := (starIso a).inv_hom_id
      map_comp {a b c} _ _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  let mk2 (x₀ x₁ x₂ : Fin (n + 2)) (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) : ⦋2⦌ ⟶ ⦋n + 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun t ↦ if t = 0 then x₀ else if t = 1 then x₁ else x₂
        monotone' := fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all [h01.trans h12] }
  have hEdgeMatch (s : Λ[n + 1, i].toSSet _⦋1⦌) :
      let a := (stdSimplex.asOrderHom s.val) 0
      let b := (stdSimplex.asOrderHom s.val) 1
      have hab : a ≤ b := (stdSimplex.asOrderHom s.val).monotone (Fin.zero_le 1)
      u.app (op ⦋1⦌) s = (SimplexCategory.mkOfLe a b hab).toOrderHom.monotone.functor ⋙ cX := by
    intro a b hab
    obtain ⟨m, hmi, hmNot⟩ := (mem_horn_iff_notMem_range s.val i).mp s.property
    have hma : m ≠ a := fun h ↦ hmNot ⟨0, h.symm⟩
    have hmb : m ≠ b := fun h ↦ hmNot ⟨1, h.symm⟩
    have hs0 : (u.app (op ⦋1⦌) s).obj 0 = xObj a := by
      have hnat : u.app (op ⦋0⦌) (Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op s) =
          (nerve (Core C.Carrier)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (u.app (op ⦋1⦌) s) :=
        ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) s
      have hsrc : Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op s = vOf a :=
        Subtype.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
      rw [hsrc] at hnat
      exact congrArg (fun c : ComposableArrows (Core C.Carrier) 0 ↦ c.obj 0) hnat.symm
    have hs1 : (u.app (op ⦋1⦌) s).obj 1 = xObj b := by
      have hnat : u.app (op ⦋0⦌) (Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op s) =
          (nerve (Core C.Carrier)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (u.app (op ⦋1⦌) s) :=
        ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) s
      have hsrc : Λ[n + 1, i].toSSet.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op s = vOf b :=
        Subtype.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
      rw [hsrc] at hnat
      exact congrArg (fun c : ComposableArrows (Core C.Carrier) 0 ↦ c.obj 0) hnat.symm
    have hmapEq : eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫
        eqToHom hs1 = (starIso a).inv ≫ (starIso b).hom := by
      by_cases hia : i ≤ a
      · have hib : i ≤ b := hia.trans hab
        have hσMem : stdSimplex.objMk (mk2 i a b hia hab).toOrderHom ∈
            (Λ[n + 1, i] : SSet.Subcomplex Δ[n + 1]).obj (op ⦋2⦌) := by
          rw [mem_horn_iff_notMem_range]
          refine ⟨m, hmi, fun ⟨t, ht⟩ ↦ ?_⟩
          fin_cases t
          · exact hmi ht.symm
          · exact hma ht.symm
          · exact hmb ht.symm
        let σ : Λ[n + 1, i].toSSet _⦋2⦌ := ⟨stdSimplex.objMk (mk2 i a b hia hab).toOrderHom, hσMem⟩
        let F := u.app (op ⦋2⦌) σ
        have h01 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)).op σ =
            edgeOf hia (Or.inl rfl) :=
          Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
        have h12 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)).op σ = s :=
          Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
        have h02 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)).op σ =
            edgeOf hib (Or.inl rfl) :=
          Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
        have he01 := nerve_eval_mkOfLe u σ (by decide : (0 : Fin 3) ≤ 1)
        have he12 := nerve_eval_mkOfLe u σ (by decide : (1 : Fin 3) ≤ 2)
        have he02 := nerve_eval_mkOfLe u σ (by decide : (0 : Fin 3) ≤ 2)
        rw [h01] at he01; rw [h12] at he12; rw [h02] at he02
        have hcomp : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
            F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
            F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
          (F.map_comp _ _).symm
        have hF01 := Functor.congr_hom he01 (homOfLE (Fin.zero_le 1))
        have hF12 := Functor.congr_hom he12 (homOfLE (Fin.zero_le 1))
        have hF02 := Functor.congr_hom he02 (homOfLE (Fin.zero_le 1))
        have hEq : (starIso a).hom ≫
            (eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom hs1) =
            (starIso b).hom := by
          dsimp only [starIso]
          rw [dite_eq_left hia, dite_eq_left hib]
          simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
          have h1 := congrArg (fun k ↦ eqToHom (hedge0 hia (Or.inl rfl)).symm ≫
            eqToHom (Functor.congr_obj he01 0).symm ≫ k ≫ eqToHom (Functor.congr_obj he02 1) ≫
            eqToHom (hedge1 hib (Or.inl rfl))) hcomp
          simp only [Category.assoc] at h1
          change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
            eqToHom (Functor.congr_obj he01 0) ≫
              (u.app (op ⦋1⦌) (edgeOf hia (Or.inl rfl))).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom (Functor.congr_obj he01 1).symm at hF01
          change F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
            eqToHom (Functor.congr_obj he12 0) ≫
              (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom (Functor.congr_obj he12 1).symm at hF12
          change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
            eqToHom (Functor.congr_obj he02 0) ≫
              (u.app (op ⦋1⦌) (edgeOf hib (Or.inl rfl))).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom (Functor.congr_obj he02 1).symm at hF02
          rw [hF01, hF12, hF02] at h1
          simpa [Category.assoc] using h1
        calc eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom hs1
            = (starIso a).inv ≫ (starIso a).hom ≫
              (eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom hs1) := by
                simp
          _ = (starIso a).inv ≫ (starIso b).hom := by rw [hEq]
      · have hai : a ≤ i := le_of_not_ge hia
        by_cases hib : i ≤ b
        · have hσMem : stdSimplex.objMk (mk2 a i b hai hib).toOrderHom ∈
              (Λ[n + 1, i] : SSet.Subcomplex Δ[n + 1]).obj (op ⦋2⦌) := by
            rw [mem_horn_iff_notMem_range]
            refine ⟨m, hmi, fun ⟨t, ht⟩ ↦ ?_⟩
            fin_cases t
            · exact hma ht.symm
            · exact hmi ht.symm
            · exact hmb ht.symm
          let σ : Λ[n + 1, i].toSSet _⦋2⦌ := ⟨stdSimplex.objMk (mk2 a i b hai hib).toOrderHom, hσMem⟩
          let F := u.app (op ⦋2⦌) σ
          have h01 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)).op σ =
              edgeOf hai (Or.inr rfl) :=
            Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
          have h12 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)).op σ =
              edgeOf hib (Or.inl rfl) :=
            Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
          have h02 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)).op σ = s :=
            Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
          have he01 := nerve_eval_mkOfLe u σ (by decide : (0 : Fin 3) ≤ 1)
          have he12 := nerve_eval_mkOfLe u σ (by decide : (1 : Fin 3) ≤ 2)
          have he02 := nerve_eval_mkOfLe u σ (by decide : (0 : Fin 3) ≤ 2)
          rw [h01] at he01; rw [h12] at he12; rw [h02] at he02
          have hcomp : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
              F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
              F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := (F.map_comp _ _).symm
          have hF01 := Functor.congr_hom he01 (homOfLE (Fin.zero_le 1))
          have hF12 := Functor.congr_hom he12 (homOfLE (Fin.zero_le 1))
          have hF02 := Functor.congr_hom he02 (homOfLE (Fin.zero_le 1))
          dsimp only [starIso]
          rw [dite_eq_right hia, dite_eq_left hib]
          simp only [Iso.symm_inv, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
          have h1 := congrArg (fun k ↦ eqToHom (hedge0 hai (Or.inr rfl)).symm ≫
            eqToHom (Functor.congr_obj he01 0).symm ≫ k ≫ eqToHom (Functor.congr_obj he02 1) ≫
            eqToHom hs1) hcomp
          change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
            eqToHom (Functor.congr_obj he01 0) ≫
              (u.app (op ⦋1⦌) (edgeOf hai (Or.inr rfl))).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom (Functor.congr_obj he01 1).symm at hF01
          change F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
            eqToHom (Functor.congr_obj he12 0) ≫
              (u.app (op ⦋1⦌) (edgeOf hib (Or.inl rfl))).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom (Functor.congr_obj he12 1).symm at hF12
          change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
            eqToHom (Functor.congr_obj he02 0) ≫
              (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom (Functor.congr_obj he02 1).symm at hF02
          rw [hF01, hF12, hF02] at h1
          simpa [Category.assoc] using h1.symm
        · have hbi : b ≤ i := le_of_not_ge hib
          have hσMem : stdSimplex.objMk (mk2 a b i hab hbi).toOrderHom ∈
              (Λ[n + 1, i] : SSet.Subcomplex Δ[n + 1]).obj (op ⦋2⦌) := by
            rw [mem_horn_iff_notMem_range]
            refine ⟨m, hmi, fun ⟨t, ht⟩ ↦ ?_⟩
            fin_cases t
            · exact hma ht.symm
            · exact hmb ht.symm
            · exact hmi ht.symm
          let σ : Λ[n + 1, i].toSSet _⦋2⦌ := ⟨stdSimplex.objMk (mk2 a b i hab hbi).toOrderHom, hσMem⟩
          let F := u.app (op ⦋2⦌) σ
          have h01 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)).op σ = s :=
            Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
          have h12 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)).op σ =
              edgeOf hbi (Or.inr rfl) :=
            Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
          have h02 : Λ[n + 1, i].toSSet.map (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)).op σ =
              edgeOf hai (Or.inr rfl) :=
            Subtype.ext (stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl)
          have he01 := nerve_eval_mkOfLe u σ (by decide : (0 : Fin 3) ≤ 1)
          have he12 := nerve_eval_mkOfLe u σ (by decide : (1 : Fin 3) ≤ 2)
          have he02 := nerve_eval_mkOfLe u σ (by decide : (0 : Fin 3) ≤ 2)
          rw [h01] at he01; rw [h12] at he12; rw [h02] at he02
          have hcomp : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
              F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
              F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) := (F.map_comp _ _).symm
          have hF01 := Functor.congr_hom he01 (homOfLE (Fin.zero_le 1))
          have hF12 := Functor.congr_hom he12 (homOfLE (Fin.zero_le 1))
          have hF02 := Functor.congr_hom he02 (homOfLE (Fin.zero_le 1))
          have hEq : (eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫
              eqToHom hs1) ≫ (starIso b).inv = (starIso a).inv := by
            dsimp only [starIso]
            rw [dite_eq_right hia, dite_eq_right hib]
            simp only [Iso.symm_inv, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
            have h1 := congrArg (fun k ↦ eqToHom hs0.symm ≫
              eqToHom (Functor.congr_obj he01 0).symm ≫ k ≫ eqToHom (Functor.congr_obj he02 1) ≫
              eqToHom (hedge1 hai (Or.inr rfl))) hcomp
            change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
              eqToHom (Functor.congr_obj he01 0) ≫
                (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫
                eqToHom (Functor.congr_obj he01 1).symm at hF01
            change F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
              eqToHom (Functor.congr_obj he12 0) ≫
                (u.app (op ⦋1⦌) (edgeOf hbi (Or.inr rfl))).map (homOfLE (Fin.zero_le 1)) ≫
                eqToHom (Functor.congr_obj he12 1).symm at hF12
            change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
              eqToHom (Functor.congr_obj he02 0) ≫
                (u.app (op ⦋1⦌) (edgeOf hai (Or.inr rfl))).map (homOfLE (Fin.zero_le 1)) ≫
                eqToHom (Functor.congr_obj he02 1).symm at hF02
            rw [hF01, hF12, hF02] at h1
            simpa [Category.assoc] using h1
          calc eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom hs1
              = ((eqToHom hs0.symm ≫ (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom hs1) ≫
                  (starIso b).inv) ≫ (starIso b).hom := by simp
            _ = (starIso a).inv ≫ (starIso b).hom := by rw [hEq]
    refine CategoryTheory.Functor.ext (fun t ↦ by fin_cases t; exact hs0; exact hs1)
      (fun t₁ t₂ ht ↦ ?_)
    fin_cases t₁ <;> fin_cases t₂
    · have h' : ht = 𝟙 0 := Subsingleton.elim _ _; subst h'; simp [cX]
    · have h' : ht = homOfLE (Fin.zero_le 1) := Subsingleton.elim _ _; subst h'
      change (u.app (op ⦋1⦌) s).map (homOfLE (Fin.zero_le 1)) =
        eqToHom hs0 ≫ ((starIso a).inv ≫ (starIso b).hom) ≫ eqToHom hs1.symm
      rw [← hmapEq]; simp
    · exact (Nat.not_succ_le_zero 0 (leOfHom ht)).elim
    · have h' : ht = 𝟙 1 := Subsingleton.elim _ _; subst h'; simp [cX]
  refine ⟨⟨(SSet.yonedaEquiv (X := nerve (Core C.Carrier))).symm cX, ?_, ?_⟩⟩
  · refine horn_lift_eq_of_vertices_edges i u cX (fun v ↦ ?_) hEdgeMatch
    have hv : v = vOf ((stdSimplex.asOrderHom v.val) 0) :=
      Subtype.ext (stdSimplex.ext _ _ fun j ↦ by match j with | ⟨0, _⟩ => rfl)
    rw [hv]; rfl
  · apply SSet.yonedaEquiv.injective
    change cX ⋙ P.core = cY
    have hPstar (k : Fin (n + 2)) :
        P.core.map (starIso k).hom =
          eqToHom (hxP i) ≫
            (if h : i ≤ k then cY.map (homOfLE h) else inv (cY.map (homOfLE (le_of_not_ge h)))) ≫
            eqToHom (hxP k).symm := by
      by_cases h : i ≤ k
      · rw [dite_eq_left h]
        dsimp only [starIso]
        rw [dite_eq_left h]
        have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋1⦌)) (edgeOf h (Or.inl rfl))
        have hw1 := Functor.congr_hom hw (homOfLE (Fin.zero_le 1))
        simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Functor.map_comp, eqToHom_map]
        change eqToHom _ ≫ ((u ≫ nerveMap P.core).app (op ⦋1⦌) (edgeOf h (Or.inl rfl))).map
          (homOfLE (Fin.zero_le 1)) ≫ eqToHom _ = _
        rw [hw1]
        have hnatv : v.app (op ⦋1⦌) (edgeOf h (Or.inl rfl)).val =
            (SimplexCategory.mkOfLe i k h).toOrderHom.monotone.functor ⋙ cY := by
          let idn : Δ[n + 1] _⦋n + 1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)
          have hnv : v.app (op ⦋1⦌) (Δ[n + 1].map (SimplexCategory.mkOfLe i k h).op idn) =
              (nerve (Core D.Carrier)).map (SimplexCategory.mkOfLe i k h).op (v.app (op ⦋n + 1⦌) idn) :=
            ConcreteCategory.congr_hom (v.naturality (SimplexCategory.mkOfLe i k h).op) idn
          have hs : Δ[n + 1].map (SimplexCategory.mkOfLe i k h).op idn = (edgeOf h (Or.inl rfl)).val :=
            stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
          rw [hs] at hnv; exact hnv
        have hmv := Functor.congr_hom hnatv (homOfLE (Fin.zero_le 1))
        change eqToHom _ ≫ (eqToHom _ ≫ (v.app (op ⦋1⦌) (edgeOf h (Or.inl rfl)).val).map _ ≫
          eqToHom _) ≫ eqToHom _ = _
        rw [hmv]; simp [Category.assoc]
      · rw [dite_eq_right h]
        let h' : k ≤ i := le_of_not_ge h
        have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋1⦌)) (edgeOf h' (Or.inr rfl))
        have hw1 := Functor.congr_hom hw (homOfLE (Fin.zero_le 1))
        have hPfwd : P.core.map (starIso k).inv =
            eqToHom (hxP k) ≫ cY.map (homOfLE h') ≫ eqToHom (hxP i).symm := by
          dsimp only [starIso]
          rw [dite_eq_right h]
          simp only [Iso.symm_inv, Iso.trans_hom, eqToIso.hom, asIso_hom, Functor.map_comp,
            eqToHom_map]
          change eqToHom _ ≫ ((u ≫ nerveMap P.core).app (op ⦋1⦌) (edgeOf h' (Or.inr rfl))).map
            (homOfLE (Fin.zero_le 1)) ≫ eqToHom _ = _
          rw [hw1]
          have hnatv : v.app (op ⦋1⦌) (edgeOf h' (Or.inr rfl)).val =
              (SimplexCategory.mkOfLe k i h').toOrderHom.monotone.functor ⋙ cY := by
            let idn : Δ[n + 1] _⦋n + 1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)
            have hnv : v.app (op ⦋1⦌) (Δ[n + 1].map (SimplexCategory.mkOfLe k i h').op idn) =
                (nerve (Core D.Carrier)).map (SimplexCategory.mkOfLe k i h').op (v.app (op ⦋n + 1⦌) idn) :=
              ConcreteCategory.congr_hom (v.naturality (SimplexCategory.mkOfLe k i h').op) idn
            have hs : Δ[n + 1].map (SimplexCategory.mkOfLe k i h').op idn = (edgeOf h' (Or.inr rfl)).val :=
              stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
            rw [hs] at hnv; exact hnv
          have hmv := Functor.congr_hom hnatv (homOfLE (Fin.zero_le 1))
          change eqToHom _ ≫ (eqToHom _ ≫ (v.app (op ⦋1⦌) (edgeOf h' (Or.inr rfl)).val).map _ ≫
            eqToHom _) ≫ eqToHom _ = _
          rw [hmv]; simp [Category.assoc]
        have hIsoInv : P.core.map (starIso k).hom ≫ P.core.map (starIso k).inv = 𝟙 _ := by
          rw [← P.core.map_comp, Iso.hom_inv_id, P.core.map_id]
        apply (cancel_mono (P.core.map (starIso k).inv)).1
        rw [hIsoInv, hPfwd]
        simp
    refine CategoryTheory.Functor.ext hxP (fun a b hab ↦ ?_)
    have hPinv (k : Fin (n + 2)) :
        P.core.map (starIso k).inv =
          eqToHom (hxP k) ≫
            (if h : i ≤ k then inv (cY.map (homOfLE h)) else cY.map (homOfLE (le_of_not_ge h))) ≫
            eqToHom (hxP i).symm := by
      apply (cancel_mono (P.core.map (starIso k).hom)).1
      rw [← P.core.map_comp, Iso.inv_hom_id, P.core.map_id, hPstar k]
      by_cases h : i ≤ k <;> simp [h]
    change P.core.map ((starIso a).inv ≫ (starIso b).hom) =
      eqToHom (hxP a) ≫ cY.map hab ≫ eqToHom (hxP b).symm
    rw [P.core.map_comp, hPinv a, hPstar b]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (eqToHom (hxP a) ≫ ·) ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ eqToHom (hxP b).symm) ?_
    have hle : a ≤ b := leOfHom hab
    by_cases hia : i ≤ a
    · have hib : i ≤ b := hia.trans hle
      rw [dite_eq_left hia, dite_eq_left hib]
      have hcomp : cY.map (homOfLE hia) ≫ cY.map hab = cY.map (homOfLE hib) :=
        (cY.map_comp _ _).symm
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    · have hai : a ≤ i := le_of_not_ge hia
      by_cases hib : i ≤ b
      · rw [dite_eq_right hia, dite_eq_left hib]
        exact (cY.map_comp _ _).symm
      · have hbi : b ≤ i := le_of_not_ge hib
        rw [dite_eq_right hia, dite_eq_right hib]
        have hcomp : cY.map hab ≫ cY.map (homOfLE hbi) = cY.map (homOfLE hai) :=
          (cY.map_comp _ _).symm
        rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- For any folk isofibration `P : C ⟶ D`, `nerveMap P.core` has the right lifting property
against every horn inclusion `Λ[n + 1, i].ι`, hence is a Kan fibration. -/
theorem nerveMap_core_kanFibration {C D : FolkCat.{u}} (P : C ⟶ D)
    (hP : fibrations FolkCat.{u} P) :
    SSet.modelCategoryQuillen.J.rlp (nerveMap P.core) := by
  intro _ _ _ hJ
  rcases (MorphismProperty.iSup_iff _ _).mp hJ with ⟨n, ⟨i⟩⟩
  by_cases hn : n = 0
  · subst hn; exact nerveMap_core_lift_horn1 P hP i
  · exact nerveMap_core_lift_horn_ge2 P hn i

/-- A Kan–Quillen trivial cofibration induces a folk trivial cofibration on fundamental groupoids
(by `nerveFundEquiv` and `nerveMap_core_kanFibration`). -/
theorem mapFundamentalGroupoid_trivialCofibration {K L : SSet.{u}} (j : K ⟶ L)
    (hj : trivialCofibrations SSet.{u} j) :
    trivialCofibrations FolkCat.{u}
      (show FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of L.FundamentalGroupoid from
        SSet.mapFundamentalGroupoid j) := by
  have hjAnod : SSet.anodyneExtensions j := by
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff j).mp hj
    have : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).mp hc
    exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).mpr
      ⟨inferInstance, (weakEquivalence_iff j).mp hw⟩
  rw [← fibrations_llp]
  intro X Y P hP
  have hKan : SSet.modelCategoryQuillen.J.rlp (nerveMap P.core) :=
    nerveMap_core_kanFibration P hP
  have hLiftNerve : HasLiftingProperty j (nerveMap P.core) := by
    rw [anodyneExtensions_eq_llp_rlp] at hjAnod
    exact hjAnod _ hKan
  let eHom (M : SSet.{u}) (Z : FolkCat.{u}) :
      (M ⟶ nerve (Core Z.Carrier)) ≃ (M.FundamentalGroupoid ⥤ Z.Carrier) :=
    (nerveFundEquiv M (Core Z.Carrier)).trans (groupoidCoreFunctorEquiv M.FundamentalGroupoid Z.Carrier)
  have hNatM {M₁ M₂ : SSet.{u}} (f : M₁ ⟶ M₂) (Z : FolkCat.{u}) (g : M₂ ⟶ nerve (Core Z.Carrier)) :
      eHom M₁ Z (f ≫ g) = SSet.mapFundamentalGroupoid f ⋙ eHom M₂ Z g := by
    change nerveFundEquiv M₁ _ (f ≫ g) ⋙ Core.inclusion _ = _
    rw [nerveFundEquiv_natural_left]
    rfl
  have hNatZ (M : SSet.{u}) {Z₁ Z₂ : FolkCat.{u}} (F : Z₁ ⟶ Z₂) (g : M ⟶ nerve (Core Z₁.Carrier)) :
      eHom M Z₂ (g ≫ nerveMap F.core) = eHom M Z₁ g ⋙ F := by
    change nerveFundEquiv M _ (g ≫ nerveMap F.core) ⋙ Core.inclusion _ = _
    rw [nerveFundEquiv_natural_right]
    rfl
  refine ⟨fun {U V} sq ↦ ?_⟩
  have hsq : (eHom K X).symm U ≫ nerveMap P.core = j ≫ (eHom L Y).symm V := by
    apply (eHom K Y).injective
    rw [hNatZ, hNatM, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact sq.w
  have sq' : CommSq ((eHom K X).symm U) j (nerveMap P.core) ((eHom L Y).symm V) := ⟨hsq⟩
  obtain ⟨lift⟩ := (hLiftNerve.sq_hasLift sq').exists_lift
  refine ⟨⟨eHom L X lift.l, ?_, ?_⟩⟩
  · change SSet.mapFundamentalGroupoid j ⋙ eHom L X lift.l = U
    rw [← hNatM, lift.fac_left, Equiv.apply_symm_apply]
  · change eHom L X lift.l ⋙ P = V
    rw [← hNatZ, lift.fac_right, Equiv.apply_symm_apply]

/-! ### 2b. `Π₁(K ⊗ L) ≅ Π₁(K) × Π₁(L)`, enriched tensors/cotensors, and SM7 -/

private theorem simplex_to_zero_unique {m : SimplexCategory} (f g : m ⟶ ⦋0⦌) : f = g := by
  ext j
  have hf := (f.toOrderHom j).isLt
  have hg := (g.toOrderHom j).isLt
  change (f.toOrderHom j).val < 1 at hf
  change (g.toOrderHom j).val < 1 at hg
  omega

/-- Constant map `M ⟶ N` into a 0-simplex `y ∈ N _⦋0⦌`, definitionally equal to `y` on `⦋0⦌`. -/
def ssetConst {M N : SSet.{u}} (y : N _⦋0⦌) : M ⟶ N where
  app m := ↾fun _ ↦
    match m with
    | Opposite.op ⟨0⟩ => y
    | Opposite.op ⟨k + 1⟩ => N.map (SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0).op y
  naturality m₁ m₂ θ := by
    apply ConcreteCategory.hom_ext; intro _
    rcases m₁ with ⟨⟨_ | k₁⟩⟩ <;> rcases m₂ with ⟨⟨_ | k₂⟩⟩
    · have hθ : θ = 𝟙 (Opposite.op ⦋0⦌) := Quiver.Hom.unop_inj (simplex_to_zero_unique θ.unop (𝟙 ⦋0⦌))
      rw [hθ, N.map_id]; rfl
    · change N.map (SimplexCategory.const ⦋k₂ + 1⦌ ⦋0⦌ 0).op y = N.map θ y
      exact congrArg (fun f : ⦋k₂ + 1⦌ ⟶ ⦋0⦌ ↦ N.map f.op y) (simplex_to_zero_unique _ θ.unop)
    · change y = N.map θ (N.map (SimplexCategory.const ⦋k₁ + 1⦌ ⦋0⦌ 0).op y)
      rw [sset_map_comp_apply]
      have hid : (SimplexCategory.const ⦋k₁ + 1⦌ ⦋0⦌ 0).op ≫ θ = 𝟙 (Opposite.op ⦋0⦌) :=
        Quiver.Hom.unop_inj (simplex_to_zero_unique _ (𝟙 ⦋0⦌))
      rw [hid, N.map_id]; rfl
    · change N.map (SimplexCategory.const ⦋k₂ + 1⦌ ⦋0⦌ 0).op y =
        N.map θ (N.map (SimplexCategory.const ⦋k₁ + 1⦌ ⦋0⦌ 0).op y)
      rw [sset_map_comp_apply]
      exact congrArg (fun f : ⦋k₂ + 1⦌ ⟶ ⦋0⦌ ↦ N.map f.op y) (simplex_to_zero_unique _ _)

/-- Left slice inclusion `K ⟶ K ⊗ L` at a fixed vertex `y : L _⦋0⦌`. -/
def sliceLeft (K : SSet.{u}) {L : SSet.{u}} (y : L _⦋0⦌) : K ⟶ K ⊗ L :=
  CartesianMonoidalCategory.lift (𝟙 K) (ssetConst y)

/-- Right slice inclusion `L ⟶ K ⊗ L` at a fixed vertex `x : K _⦋0⦌`. -/
def sliceRight {K : SSet.{u}} (L : SSet.{u}) (x : K _⦋0⦌) : L ⟶ K ⊗ L :=
  CartesianMonoidalCategory.lift (ssetConst x) (𝟙 L)

/-- The diagonal edge `(e₁, e₂)` in `K ⊗ L` factors both ways as horizontal-then-vertical and
vertical-then-horizontal inside `(K ⊗ L).FundamentalGroupoid`. -/
private theorem slice_comm_edges {K L : SSet.{u}} {x₁ x₂ : K _⦋0⦌} {y₁ y₂ : L _⦋0⦌}
    (e₁ : SSet.Edge x₁ x₂) (e₂ : SSet.Edge y₁ y₂) :
    (SSet.mapFundamentalGroupoid (sliceLeft K y₁)).map (SSet.FundamentalGroupoid.homMk e₁) ≫
      (SSet.mapFundamentalGroupoid (sliceRight L x₂)).map (SSet.FundamentalGroupoid.homMk e₂) =
    (SSet.mapFundamentalGroupoid (sliceRight L x₁)).map (SSet.FundamentalGroupoid.homMk e₂) ≫
      (SSet.mapFundamentalGroupoid (sliceLeft K y₂)).map (SSet.FundamentalGroupoid.homMk e₁) ∧
    (SSet.mapFundamentalGroupoid (sliceLeft K y₁)).map (SSet.FundamentalGroupoid.homMk e₁) ≫
      (SSet.mapFundamentalGroupoid (sliceRight L x₂)).map (SSet.FundamentalGroupoid.homMk e₂) =
    SSet.FundamentalGroupoid.homMk
      (SSet.Edge.mk (X := K ⊗ L) (x₀ := (x₁, y₁)) (x₁ := (x₂, y₂)) (e₁.edge, e₂.edge)
        (Prod.ext e₁.src_eq e₂.src_eq)
        (Prod.ext e₁.tgt_eq e₂.tgt_eq)) := by
  let diag : SSet.Edge (X := K ⊗ L) (x₁, y₁) (x₂, y₂) :=
    SSet.Edge.mk (X := K ⊗ L) (x₀ := (x₁, y₁)) (x₁ := (x₂, y₂)) (e₁.edge, e₂.edge)
      (Prod.ext e₁.src_eq e₂.src_eq)
      (Prod.ext e₁.tgt_eq e₂.tgt_eq)
  have h1 : (SSet.mapFundamentalGroupoid (sliceLeft K y₁)).map (SSet.FundamentalGroupoid.homMk e₁) ≫
      (SSet.mapFundamentalGroupoid (sliceRight L x₂)).map (SSet.FundamentalGroupoid.homMk e₂) =
      SSet.FundamentalGroupoid.homMk diag := by
    have hcs : SSet.Edge.CompStruct
        (e₁.map (sliceLeft K y₁)) (e₂.map (sliceRight L x₂)) diag :=
      SSet.Edge.CompStruct.mk
        (K.map (SimplexCategory.σ (n := 1) 1).op e₁.edge,
         L.map (SimplexCategory.σ (n := 1) 0).op e₂.edge)
        (by
          apply Prod.ext
          · change K.map (SimplexCategory.δ 2).op (K.map (SimplexCategory.σ 1).op e₁.edge) = e₁.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, K.map_id]; rfl
          · change L.map (SimplexCategory.δ 2).op (L.map (SimplexCategory.σ 0).op e₂.edge) =
              L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y₁
            calc L.map (SimplexCategory.δ 2).op (L.map (SimplexCategory.σ 0).op e₂.edge)
                = L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (L.map (SimplexCategory.δ 1).op e₂.edge) := by
                    rw [sset_map_comp_apply, sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ L.map f.op e₂.edge)
                      (by ext j; fin_cases j <;> rfl)
              _ = L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y₁ := congrArg _ e₂.src_eq)
        (by
          apply Prod.ext
          · change K.map (SimplexCategory.δ 0).op (K.map (SimplexCategory.σ 1).op e₁.edge) =
              K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₂
            calc K.map (SimplexCategory.δ 0).op (K.map (SimplexCategory.σ 1).op e₁.edge)
                = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (K.map (SimplexCategory.δ 0).op e₁.edge) := by
                    rw [sset_map_comp_apply, sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ K.map f.op e₁.edge)
                      (by ext j; fin_cases j <;> rfl)
              _ = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₂ := congrArg _ e₁.tgt_eq
          · change L.map (SimplexCategory.δ 0).op (L.map (SimplexCategory.σ 0).op e₂.edge) = e₂.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 0 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, L.map_id]; rfl)
        (by
          apply Prod.ext
          · change K.map (SimplexCategory.δ 1).op (K.map (SimplexCategory.σ 1).op e₁.edge) = e₁.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, K.map_id]; rfl
          · change L.map (SimplexCategory.δ 1).op (L.map (SimplexCategory.σ 0).op e₂.edge) = e₂.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, L.map_id]; rfl)
    simpa [SSet.mapFundamentalGroupoid_map_homMk] using hcs.homMk_comp
  have h2 : (SSet.mapFundamentalGroupoid (sliceRight L x₁)).map (SSet.FundamentalGroupoid.homMk e₂) ≫
      (SSet.mapFundamentalGroupoid (sliceLeft K y₂)).map (SSet.FundamentalGroupoid.homMk e₁) =
      SSet.FundamentalGroupoid.homMk diag := by
    have hcs : SSet.Edge.CompStruct
        (e₂.map (sliceRight L x₁)) (e₁.map (sliceLeft K y₂)) diag :=
      SSet.Edge.CompStruct.mk
        (K.map (SimplexCategory.σ (n := 1) 0).op e₁.edge,
         L.map (SimplexCategory.σ (n := 1) 1).op e₂.edge)
        (by
          apply Prod.ext
          · change K.map (SimplexCategory.δ 2).op (K.map (SimplexCategory.σ 0).op e₁.edge) =
              K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₁
            calc K.map (SimplexCategory.δ 2).op (K.map (SimplexCategory.σ 0).op e₁.edge)
                = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (K.map (SimplexCategory.δ 1).op e₁.edge) := by
                    rw [sset_map_comp_apply, sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ K.map f.op e₁.edge)
                      (by ext j; fin_cases j <;> rfl)
              _ = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₁ := congrArg _ e₁.src_eq
          · change L.map (SimplexCategory.δ 2).op (L.map (SimplexCategory.σ 1).op e₂.edge) = e₂.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 2 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, L.map_id]; rfl)
        (by
          apply Prod.ext
          · change K.map (SimplexCategory.δ 0).op (K.map (SimplexCategory.σ 0).op e₁.edge) = e₁.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 0 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, K.map_id]; rfl
          · change L.map (SimplexCategory.δ 0).op (L.map (SimplexCategory.σ 1).op e₂.edge) =
              L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y₂
            calc L.map (SimplexCategory.δ 0).op (L.map (SimplexCategory.σ 1).op e₂.edge)
                = L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (L.map (SimplexCategory.δ 0).op e₂.edge) := by
                    rw [sset_map_comp_apply, sset_map_comp_apply]
                    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ L.map f.op e₂.edge)
                      (by ext j; fin_cases j <;> rfl)
              _ = L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y₂ := congrArg _ e₂.tgt_eq)
        (by
          apply Prod.ext
          · change K.map (SimplexCategory.δ 1).op (K.map (SimplexCategory.σ 0).op e₁.edge) = e₁.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, K.map_id]; rfl
          · change L.map (SimplexCategory.δ 1).op (L.map (SimplexCategory.σ 1).op e₂.edge) = e₂.edge
            rw [sset_map_comp_apply]
            have h : SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ := by
              ext j; fin_cases j <;> rfl
            rw [← op_comp, h, op_id, L.map_id]; rfl)
    simpa [SSet.mapFundamentalGroupoid_map_homMk] using hcs.homMk_comp
  exact ⟨h1.trans h2.symm, h1⟩

private theorem groupoid_sq_inv_right {C : Type*} [Groupoid C] {a b c d : C}
    {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d} (sq : f ≫ g = h ≫ k) :
    k ≫ inv g = inv h ≫ f := by
  rw [IsIso.comp_inv_eq, Category.assoc, sq, IsIso.inv_hom_id_assoc]

private theorem groupoid_sq_inv_left {C : Type*} [Groupoid C] {a b c d : C}
    {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d} (sq : f ≫ g = h ≫ k) :
    inv f ≫ h = g ≫ inv k := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem inv_eq_id_of_eq_id {C : Type*} [Groupoid C] {x : C} (f : x ⟶ x)
    (h : f = 𝟙 x) : inv f = 𝟙 x := by
  subst h; exact IsIso.inv_id

/-- Horizontal and vertical slice maps commute for all morphisms in `Π₁(K)` and `Π₁(L)`. -/
private theorem slice_comm {K L : SSet.{u}} {x₁ x₂ : K.FundamentalGroupoid}
    {y₁ y₂ : L.FundamentalGroupoid} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂) :
    (SSet.mapFundamentalGroupoid (sliceLeft K y₁.pt)).map f ≫
      (SSet.mapFundamentalGroupoid (sliceRight (K := K) L x₂.pt)).map g =
    (SSet.mapFundamentalGroupoid (sliceRight (K := K) L x₁.pt)).map g ≫
      (SSet.mapFundamentalGroupoid (sliceLeft K y₂.pt)).map f := by
  induction f using SSet.FundamentalGroupoid.hom_rec with
  | @homMk a₁ a₂ e₁ =>
    induction g using SSet.FundamentalGroupoid.hom_rec with
    | @homMk b₁ b₂ e₂ => exact (slice_comm_edges e₁ e₂).1
    | @inv b₁ b₂ g ih =>
      have h1 := (SSet.mapFundamentalGroupoid (sliceRight (K := K) L a₂)).map_inv g
      have h2 := (SSet.mapFundamentalGroupoid (sliceRight (K := K) L a₁)).map_inv g
      exact (congrArg₂ (· ≫ ·) rfl h1).trans
        ((groupoid_sq_inv_right ih).trans (congrArg₂ (· ≫ ·) h2.symm rfl))
    | @comp b₁ b₂ b₃ g₁ g₂ ih₁ ih₂ =>
      simp only [CategoryTheory.Functor.map_comp]
      rw [← Category.assoc, ih₁, Category.assoc, ih₂, ← Category.assoc]
  | @inv a₁ a₂ f ih =>
    have h1 := (SSet.mapFundamentalGroupoid (sliceLeft (L := L) K y₁.pt)).map_inv f
    have h2 := (SSet.mapFundamentalGroupoid (sliceLeft (L := L) K y₂.pt)).map_inv f
    exact (congrArg₂ (· ≫ ·) h1 rfl).trans
      ((groupoid_sq_inv_left ih).trans (congrArg₂ (· ≫ ·) rfl h2.symm))
  | @comp a₁ a₂ a₃ f₁ f₂ ih₁ ih₂ =>
    simp only [CategoryTheory.Functor.map_comp]
    rw [Category.assoc, ih₂, ← Category.assoc, ih₁, Category.assoc]

/-- Canonical product isomorphism `Π₁(K ⊗ L) ≅ Π₁(K) × Π₁(L)`. -/
def fundProdTo (K L : SSet.{u}) :
    (K ⊗ L).FundamentalGroupoid ⥤ K.FundamentalGroupoid × L.FundamentalGroupoid :=
  (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).prod'
    (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L))

/-- Inverse of `fundProdTo K L`: `(f, g) ↦ sliceLeft(f) ≫ sliceRight(g)`. -/
def fundProdInv (K L : SSet.{u}) :
    K.FundamentalGroupoid × L.FundamentalGroupoid ⥤ (K ⊗ L).FundamentalGroupoid where
  obj p := SSet.FundamentalGroupoid.mk (p.1.pt, p.2.pt)
  map {p q} h :=
    (SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h.1 ≫
      (SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map h.2
  map_id p := by
    have h1 := (SSet.mapFundamentalGroupoid (sliceLeft (L := L) K p.2.pt)).map_id p.1
    have h2 := (SSet.mapFundamentalGroupoid (sliceRight (K := K) L p.1.pt)).map_id p.2
    exact (congrArg₂ (· ≫ ·) h1 h2).trans (Category.id_comp _)
  map_comp {p q r} h₁ h₂ := by
    have hm1 := (SSet.mapFundamentalGroupoid (sliceLeft (L := L) K p.2.pt)).map_comp h₁.1 h₂.1
    have hm2 := (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map_comp h₁.2 h₂.2
    have hcomm := slice_comm (K := K) (L := L) h₂.1 h₁.2
    calc (SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map (h₁.1 ≫ h₂.1) ≫
            (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map (h₁.2 ≫ h₂.2)
        = ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h₁.1 ≫
            (SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h₂.1) ≫
          ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map h₁.2 ≫
            (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map h₂.2) := by
              rw [hm1, hm2]
      _ = (SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h₁.1 ≫
            ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h₂.1 ≫
              (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map h₁.2) ≫
            (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map h₂.2 := by
              simp only [Category.assoc]
      _ = (SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h₁.1 ≫
            ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map h₁.2 ≫
              (SSet.mapFundamentalGroupoid (sliceLeft K q.2.pt)).map h₂.1) ≫
            (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map h₂.2 := by
              rw [hcomm]
      _ = ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h₁.1 ≫
            (SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map h₁.2) ≫
          ((SSet.mapFundamentalGroupoid (sliceLeft K q.2.pt)).map h₂.1 ≫
            (SSet.mapFundamentalGroupoid (sliceRight (K := K) L r.1.pt)).map h₂.2) := by
              simp only [Category.assoc]

theorem fundProdTo_comp_inv (K L : SSet.{u}) :
    fundProdTo K L ⋙ fundProdInv K L = 𝟭 (K ⊗ L).FundamentalGroupoid := by
  refine SSet.FundamentalGroupoid.functor_ext (X := K ⊗ L) (D := (K ⊗ L).FundamentalGroupoid)
    (fun _ ↦ rfl) (fun {x y} e ↦ ?_)
  rcases x with ⟨x₁, y₁⟩; rcases y with ⟨x₂, y₂⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.id_map]
  let e₁ : SSet.Edge x₁ x₂ := e.map (CartesianMonoidalCategory.fst K L)
  let e₂ : SSet.Edge y₁ y₂ := e.map (CartesianMonoidalCategory.snd K L)
  have h := (slice_comm_edges e₁ e₂).2
  have h' : (SSet.mapFundamentalGroupoid (sliceLeft K y₁)).map (SSet.FundamentalGroupoid.homMk e₁) ≫
      (SSet.mapFundamentalGroupoid (sliceRight (K := K) L x₂)).map (SSet.FundamentalGroupoid.homMk e₂) =
      SSet.FundamentalGroupoid.homMk e :=
    h.trans (congrArg SSet.FundamentalGroupoid.homMk (by ext; rfl))
  change (SSet.mapFundamentalGroupoid (sliceLeft K y₁)).map
      ((SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
        (SSet.FundamentalGroupoid.homMk e)) ≫
    (SSet.mapFundamentalGroupoid (sliceRight (K := K) L x₂)).map
      ((SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
        (SSet.FundamentalGroupoid.homMk e)) = SSet.FundamentalGroupoid.homMk e
  simpa only [SSet.mapFundamentalGroupoid_map_homMk] using h'

theorem fundProdInv_comp_to (K L : SSet.{u}) :
    fundProdInv K L ⋙ fundProdTo K L = 𝟭 (K.FundamentalGroupoid × L.FundamentalGroupoid) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q h ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.id_map]
  apply Prod.ext
  · change (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
        ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h.1 ≫
         (SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map h.2) = h.1
    rw [CategoryTheory.Functor.map_comp]
    have h1 : SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt) ⋙
        SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L) = 𝟭 _ := by
      refine SSet.FundamentalGroupoid.functor_ext (X := K) (D := K.FundamentalGroupoid)
        (fun _ ↦ rfl) (fun e ↦ ?_)
      simp only [CategoryTheory.Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk,
        eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.id_map]
      congr 1
    have h2 : (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
        ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map h.2) = 𝟙 q.1 := by
      have aux : ∀ {a b : L.FundamentalGroupoid} (g : a ⟶ b),
          (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
            ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map g) = 𝟙 q.1 := by
        intro a b g
        induction g using SSet.FundamentalGroupoid.hom_rec with
        | homMk e =>
          rw [SSet.mapFundamentalGroupoid_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
          have heq : (e.map (sliceRight (K := K) L q.1.pt)).map (CartesianMonoidalCategory.fst K L) =
              SSet.Edge.id q.1.pt := by
            ext
            change K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op q.1.pt =
              K.map (SimplexCategory.σ (n := 0) 0).op q.1.pt
            exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map f.op q.1.pt) (simplex_to_zero_unique _ _)
          have := congrArg SSet.FundamentalGroupoid.homMk heq
          exact this.trans (SSet.FundamentalGroupoid.homMk_id q.1.pt)
        | inv g ih =>
          let m : q.1 ⟶ q.1 := (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
            ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map g)
          have hm : (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
              ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map (inv g)) = inv m := by
            rw [CategoryTheory.Functor.map_inv, CategoryTheory.Functor.map_inv]
          exact hm.trans (inv_eq_id_of_eq_id m ih)
        | comp g₁ g₂ ih₁ ih₂ =>
          have hm : (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
              ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map (g₁ ≫ g₂)) =
            ((SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
              ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map g₁)) ≫
            ((SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.fst K L)).map
              ((SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map g₂)) := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          exact hm.trans ((congrArg₂ (· ≫ ·) ih₁ ih₂).trans (Category.comp_id _))
      exact aux h.2
    have h1a := Functor.congr_hom h1 h.1
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h1a
    exact (congrArg₂ (· ≫ ·) h1a h2).trans (Category.comp_id _)
  · change (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
        ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h.1 ≫
         (SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt)).map h.2) = h.2
    rw [CategoryTheory.Functor.map_comp]
    have h1 : (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
        ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map h.1) = 𝟙 p.2 := by
      have aux : ∀ {a b : K.FundamentalGroupoid} (f : a ⟶ b),
          (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
            ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map f) = 𝟙 p.2 := by
        intro a b f
        induction f using SSet.FundamentalGroupoid.hom_rec with
        | homMk e =>
          rw [SSet.mapFundamentalGroupoid_map_homMk, SSet.mapFundamentalGroupoid_map_homMk]
          have heq : (e.map (sliceLeft K p.2.pt)).map (CartesianMonoidalCategory.snd K L) =
              SSet.Edge.id p.2.pt := by
            ext
            change L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p.2.pt =
              L.map (SimplexCategory.σ (n := 0) 0).op p.2.pt
            exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ L.map f.op p.2.pt) (simplex_to_zero_unique _ _)
          have := congrArg SSet.FundamentalGroupoid.homMk heq
          exact this.trans (SSet.FundamentalGroupoid.homMk_id p.2.pt)
        | inv g ih =>
          let m : p.2 ⟶ p.2 := (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
            ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map g)
          have hm : (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
              ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map (inv g)) = inv m := by
            rw [CategoryTheory.Functor.map_inv, CategoryTheory.Functor.map_inv]
          exact hm.trans (inv_eq_id_of_eq_id m ih)
        | comp g₁ g₂ ih₁ ih₂ =>
          have hm : (SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
              ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map (g₁ ≫ g₂)) =
            ((SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
              ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map g₁)) ≫
            ((SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L)).map
              ((SSet.mapFundamentalGroupoid (sliceLeft K p.2.pt)).map g₂)) := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          exact hm.trans ((congrArg₂ (· ≫ ·) ih₁ ih₂).trans (Category.comp_id _))
      exact aux h.1
    have h2 : SSet.mapFundamentalGroupoid (sliceRight (K := K) L q.1.pt) ⋙
        SSet.mapFundamentalGroupoid (CartesianMonoidalCategory.snd K L) = 𝟭 _ := by
      refine SSet.FundamentalGroupoid.functor_ext (X := L) (D := L.FundamentalGroupoid)
        (fun _ ↦ rfl) (fun e ↦ ?_)
      simp only [CategoryTheory.Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk,
        eqToHom_refl, Category.id_comp, Category.comp_id, CategoryTheory.Functor.id_map]
      congr 1
    have h2a := Functor.congr_hom h2 h.2
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl,
      Category.id_comp, Category.comp_id] at h2a
    exact (congrArg₂ (· ≫ ·) h1 h2a).trans (Category.id_comp _)

/-- Horizontal composition functor on mapping groupoids `Core (X ⥤ Y) × Core (Y ⥤ Z) ⥤ Core (X ⥤ Z)`. -/
def horizontalCompCore (X Y Z : FolkCat.{u}) :
    Core (X.Carrier ⥤ Y.Carrier) × Core (Y.Carrier ⥤ Z.Carrier) ⥤ Core (X.Carrier ⥤ Z.Carrier) where
  obj p := ⟨p.1.of ⋙ p.2.of⟩
  map h := ⟨NatIso.hcomp h.1.iso h.2.iso⟩
  map_id _ := Core.hom_ext (by apply NatTrans.ext; funext _; simp)
  map_comp _ _ := Core.hom_ext (by apply NatTrans.ext; funext _; simp)

private theorem core_functor_ext_eq {C D : Type*} [Category C] [Category D]
    {F₁ G₁ F₂ G₂ : Core (C ⥤ D)} {h₁ : F₁ = G₁} {h₂ : G₂ = F₂}
    {α : F₁ ⟶ F₂} {β : G₁ ⟶ G₂}
    (hobj₁ : ∀ x, F₁.of.obj x = G₁.of.obj x) (hobj₂ : ∀ x, G₂.of.obj x = F₂.of.obj x)
    (h : ∀ x, α.iso.hom.app x = eqToHom (hobj₁ x) ≫ β.iso.hom.app x ≫ eqToHom (hobj₂ x)) :
    α = eqToHom h₁ ≫ β ≫ eqToHom h₂ := by
  subst h₁; subst h₂; apply Core.hom_ext; apply NatTrans.ext; funext x; simpa using h x

private theorem eqToHom_core_iso_hom_app {C D : Type*} [Category C] [Category D]
    {F G : Core (C ⥤ D)} (h : F = G) (x : C) :
    (eqToHom h).iso.hom.app x = eqToHom (Functor.congr_obj (congrArg Core.of h) x) := by
  subst h; rfl

private theorem eqToHom_core_hcomp {X Y Z : FolkCat.{u}}
    {F₁ F₂ F₃ F₄ : Core (X.Carrier ⥤ Y.Carrier)}
    {G₁ G₂ G₃ G₄ : Core (Y.Carrier ⥤ Z.Carrier)}
    (hF₁ : F₁ = F₂) (hF₂ : F₃ = F₄) (hG₁ : G₁ = G₂) (hG₂ : G₃ = G₄)
    (α : F₂ ⟶ F₃) (β : G₂ ⟶ G₃)
    (h₁ : Core.mk (F₁.of ⋙ G₁.of) = Core.mk (F₂.of ⋙ G₂.of))
    (h₂ : Core.mk (F₃.of ⋙ G₃.of) = Core.mk (F₄.of ⋙ G₄.of)) :
    eqToHom h₁ ≫
      (show Core.mk (F₂.of ⋙ G₂.of) ⟶ Core.mk (F₃.of ⋙ G₃.of) from ⟨NatIso.hcomp α.iso β.iso⟩) ≫
      eqToHom h₂ =
    ⟨NatIso.hcomp (eqToHom hF₁ ≫ α ≫ eqToHom hF₂).iso
      (eqToHom hG₁ ≫ β ≫ eqToHom hG₂).iso⟩ := by
  subst hF₁; subst hF₂; subst hG₁; subst hG₂
  apply Core.hom_ext; apply NatTrans.ext; funext x
  simp [NatTrans.hcomp_app]

/-- Fundamental groupoid of `(g₁ ⊗ₘ g₂) ≫ eComp` factors through `fundProdTo` and horizontal
composition on mapping groupoids. -/
theorem nerveFundEquiv_tensor_eComp {K L : SSet.{u}} {X Y Z : FolkCat.{u}}
    (g₁ : K ⟶ (X ⟶[SSet.{u}] Y)) (g₂ : L ⟶ (Y ⟶[SSet.{u}] Z)) :
    nerveFundEquiv (K ⊗ L) (Core (X.Carrier ⥤ Z.Carrier))
        ((g₁ ⊗ₘ g₂) ≫ eComp SSet.{u} X Y Z) =
      fundProdTo K L ⋙
        ((nerveFundEquiv K _ g₁).prod (nerveFundEquiv L _ g₂)) ⋙
        horizontalCompCore X Y Z := by
  refine SSet.FundamentalGroupoid.functor_ext (X := K ⊗ L)
    (D := Core (X.Carrier ⥤ Z.Carrier))
    (fun ⟨k, l⟩ ↦ by
      rw [nerveFundEquiv_obj]
      change Core.mk (((g₁.app (op ⦋0⦌) k).obj 0).of ⋙ ((g₂.app (op ⦋0⦌) l).obj 0).of) =
        Core.mk (((nerveFundEquiv K _ g₁).obj (SSet.FundamentalGroupoid.mk k)).of ⋙
          ((nerveFundEquiv L _ g₂).obj (SSet.FundamentalGroupoid.mk l)).of)
      rw [nerveFundEquiv_obj, nerveFundEquiv_obj]
      rfl)
    (fun {p q} e ↦ ?_)
  rcases p with ⟨k₁, l₁⟩; rcases q with ⟨k₂, l₂⟩
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.prod_map, fundProdTo,
    CategoryTheory.Functor.prod'_map, SSet.mapFundamentalGroupoid_map_homMk, horizontalCompCore]
  rw [nerveFundEquiv_map_homMk, nerveFundEquiv_map_homMk, nerveFundEquiv_map_homMk]
  have h1 := eqToHom_core_hcomp (X := X) (Y := Y) (Z := Z)
    (F₁ := (nerveFundEquiv K _ g₁).obj (SSet.FundamentalGroupoid.mk k₁))
    (F₂ := (g₁.app (op ⦋1⦌) e.edge.1).obj 0)
    (F₃ := (g₁.app (op ⦋1⦌) e.edge.1).obj 1)
    (F₄ := (nerveFundEquiv K _ g₁).obj (SSet.FundamentalGroupoid.mk k₂))
    (G₁ := (nerveFundEquiv L _ g₂).obj (SSet.FundamentalGroupoid.mk l₁))
    (G₂ := (g₂.app (op ⦋1⦌) e.edge.2).obj 0)
    (G₃ := (g₂.app (op ⦋1⦌) e.edge.2).obj 1)
    (G₄ := (nerveFundEquiv L _ g₂).obj (SSet.FundamentalGroupoid.mk l₂))
    (by
      have hnat := ConcreteCategory.congr_hom (g₁.naturality (SimplexCategory.δ (n := 0) 1).op) e.edge.1
      exact (nerveFundEquiv_obj K g₁ k₁).trans
        ((congrArg (fun z ↦ (g₁.app (op ⦋0⦌) z).obj 0) (congrArg Prod.fst e.src_eq).symm).trans
          (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat)))
    (by
      have hnat := ConcreteCategory.congr_hom (g₁.naturality (SimplexCategory.δ (n := 0) 0).op) e.edge.1
      exact ((congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat).symm.trans
        (congrArg (fun z ↦ (g₁.app (op ⦋0⦌) z).obj 0) (congrArg Prod.fst e.tgt_eq))).trans
        (nerveFundEquiv_obj K g₁ k₂).symm)
    (by
      have hnat := ConcreteCategory.congr_hom (g₂.naturality (SimplexCategory.δ (n := 0) 1).op) e.edge.2
      exact (nerveFundEquiv_obj L g₂ l₁).trans
        ((congrArg (fun z ↦ (g₂.app (op ⦋0⦌) z).obj 0) (congrArg Prod.snd e.src_eq).symm).trans
          (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat)))
    (by
      have hnat := ConcreteCategory.congr_hom (g₂.naturality (SimplexCategory.δ (n := 0) 0).op) e.edge.2
      exact ((congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat).symm.trans
        (congrArg (fun z ↦ (g₂.app (op ⦋0⦌) z).obj 0) (congrArg Prod.snd e.tgt_eq))).trans
        (nerveFundEquiv_obj L g₂ l₂).symm)
    ((g₁.app (op ⦋1⦌) e.edge.1).map (homOfLE (Fin.zero_le 1)))
    ((g₂.app (op ⦋1⦌) e.edge.2).map (homOfLE (Fin.zero_le 1)))
    (by
      have hnat1 := ConcreteCategory.congr_hom (g₁.naturality (SimplexCategory.δ (n := 0) 1).op) e.edge.1
      have hnat2 := ConcreteCategory.congr_hom (g₂.naturality (SimplexCategory.δ (n := 0) 1).op) e.edge.2
      have hk : (nerveFundEquiv K _ g₁).obj (SSet.FundamentalGroupoid.mk k₁) =
          (g₁.app (op ⦋1⦌) e.edge.1).obj 0 :=
        (nerveFundEquiv_obj K g₁ k₁).trans
          ((congrArg (fun z ↦ (g₁.app (op ⦋0⦌) z).obj 0) (congrArg Prod.fst e.src_eq).symm).trans
            (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat1))
      have hl : (nerveFundEquiv L _ g₂).obj (SSet.FundamentalGroupoid.mk l₁) =
          (g₂.app (op ⦋1⦌) e.edge.2).obj 0 :=
        (nerveFundEquiv_obj L g₂ l₁).trans
          ((congrArg (fun z ↦ (g₂.app (op ⦋0⦌) z).obj 0) (congrArg Prod.snd e.src_eq).symm).trans
            (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat2))
      exact congrArg₂ (fun (a : Core (X.Carrier ⥤ Y.Carrier)) (b : Core (Y.Carrier ⥤ Z.Carrier)) ↦
        Core.mk (a.of ⋙ b.of)) hk hl)
    (by
      have hnat1 := ConcreteCategory.congr_hom (g₁.naturality (SimplexCategory.δ (n := 0) 0).op) e.edge.1
      have hnat2 := ConcreteCategory.congr_hom (g₂.naturality (SimplexCategory.δ (n := 0) 0).op) e.edge.2
      have hk : (g₁.app (op ⦋1⦌) e.edge.1).obj 1 =
          (nerveFundEquiv K _ g₁).obj (SSet.FundamentalGroupoid.mk k₂) :=
        ((congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat1).symm.trans
          (congrArg (fun z ↦ (g₁.app (op ⦋0⦌) z).obj 0) (congrArg Prod.fst e.tgt_eq))).trans
          (nerveFundEquiv_obj K g₁ k₂).symm
      have hl : (g₂.app (op ⦋1⦌) e.edge.2).obj 1 =
          (nerveFundEquiv L _ g₂).obj (SSet.FundamentalGroupoid.mk l₂) :=
        ((congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hnat2).symm.trans
          (congrArg (fun z ↦ (g₂.app (op ⦋0⦌) z).obj 0) (congrArg Prod.snd e.tgt_eq))).trans
          (nerveFundEquiv_obj L g₂ l₂).symm
      exact congrArg₂ (fun (a : Core (X.Carrier ⥤ Y.Carrier)) (b : Core (Y.Carrier ⥤ Z.Carrier)) ↦
        Core.mk (a.of ⋙ b.of)) hk hl)
  erw [← h1]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- Rezk's simplicial tensor structure `EnrichedTensors SSet.{u} FolkCat.{u}` with
`tensor X K = Π₁(K) × X`. -/
def folkEnrichedTensors : EnrichedTensors SSet.{u} FolkCat.{u} where
  tensor X K := folkTensor K X
  unit X K :=
    (nerveFundEquiv K (Core (X.Carrier ⥤ (folkTensor K X).Carrier))).symm
      ((groupoidCoreFunctorEquiv K.FundamentalGroupoid (X.Carrier ⥤ (folkTensor K X).Carrier)).symm
        ((functorCurryEquiv K.FundamentalGroupoid X.Carrier (folkTensor K X).Carrier).symm
          (show K.FundamentalGroupoid × X.Carrier ⥤ (folkTensor K X).Carrier from 𝟭 _)))
  represents X Y K L := by
    let eL : (L ⟶ (folkTensor K X ⟶[SSet.{u}] Y)) ≃
        (L.FundamentalGroupoid × (K.FundamentalGroupoid × X.Carrier) ⥤ Y.Carrier) :=
      (nerveFundEquiv L _).trans
        ((groupoidCoreFunctorEquiv _ _).trans (functorCurryEquiv _ _ _))
    let eKL : (K ⊗ L ⟶ (X ⟶[SSet.{u}] Y)) ≃
        ((K ⊗ L).FundamentalGroupoid × X.Carrier ⥤ Y.Carrier) :=
      (nerveFundEquiv (K ⊗ L) _).trans
        ((groupoidCoreFunctorEquiv _ _).trans (functorCurryEquiv _ _ _))
    let reassocTo : (K ⊗ L).FundamentalGroupoid × X.Carrier ⥤
        L.FundamentalGroupoid × (K.FundamentalGroupoid × X.Carrier) :=
      { obj p := ((fundProdTo K L).obj p.1 |>.2, ((fundProdTo K L).obj p.1 |>.1, p.2))
        map h := ((fundProdTo K L).map h.1 |>.2, ((fundProdTo K L).map h.1 |>.1, h.2))
        map_id _ := by simp
        map_comp _ _ := by simp [CategoryTheory.Functor.map_comp]; rfl }
    let reassocInv : L.FundamentalGroupoid × (K.FundamentalGroupoid × X.Carrier) ⥤
        (K ⊗ L).FundamentalGroupoid × X.Carrier :=
      { obj p := ((fundProdInv K L).obj (p.2.1, p.1), p.2.2)
        map h := ((fundProdInv K L).map (h.2.1, h.1), h.2.2)
        map_id _ := Prod.ext ((fundProdInv K L).map_id _) rfl
        map_comp {p q r} f g :=
          Prod.ext ((fundProdInv K L).map_comp (X := (p.2.1, p.1)) (Y := (q.2.1, q.1))
            (Z := (r.2.1, r.1)) (f.2.1, f.1) (g.2.1, g.1)) rfl }
    let eMid : (L.FundamentalGroupoid × (K.FundamentalGroupoid × X.Carrier) ⥤ Y.Carrier) ≃
        ((K ⊗ L).FundamentalGroupoid × X.Carrier ⥤ Y.Carrier) :=
      { toFun F := reassocTo ⋙ F
        invFun G := reassocInv ⋙ G
        left_inv F := by
          refine CategoryTheory.Functor.ext (fun ⟨⟨_⟩, ⟨_⟩, _⟩ ↦ rfl) (fun p q h ↦ ?_)
          rcases p with ⟨⟨l₁⟩, ⟨k₁⟩, x₁⟩; rcases q with ⟨⟨l₂⟩, ⟨k₂⟩, x₂⟩
          let hL : SSet.FundamentalGroupoid.mk l₁ ⟶ SSet.FundamentalGroupoid.mk l₂ := h.1
          let hK : SSet.FundamentalGroupoid.mk k₁ ⟶ SSet.FundamentalGroupoid.mk k₂ := h.2.1
          let hX : x₁ ⟶ x₂ := h.2.2
          have hcomp := Functor.congr_hom (fundProdInv_comp_to K L)
            (X := (SSet.FundamentalGroupoid.mk k₁, SSet.FundamentalGroupoid.mk l₁))
            (Y := (SSet.FundamentalGroupoid.mk k₂, SSet.FundamentalGroupoid.mk l₂)) (hK, hL)
          simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl,
            Category.id_comp, Category.comp_id] at hcomp
          have hEq := congrArg (fun u : ((SSet.FundamentalGroupoid.mk k₁, SSet.FundamentalGroupoid.mk l₁) ⟶
              (SSet.FundamentalGroupoid.mk k₂, SSet.FundamentalGroupoid.mk l₂)) ↦
              F.map (X := (SSet.FundamentalGroupoid.mk l₁, SSet.FundamentalGroupoid.mk k₁, x₁))
                (Y := (SSet.FundamentalGroupoid.mk l₂, SSet.FundamentalGroupoid.mk k₂, x₂))
                (u.2, u.1, hX)) hcomp
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact hEq
        right_inv G := by
          refine CategoryTheory.Functor.ext (fun ⟨⟨_, _⟩, _⟩ ↦ rfl) (fun p q h ↦ ?_)
          rcases p with ⟨⟨k₁, l₁⟩, x₁⟩; rcases q with ⟨⟨k₂, l₂⟩, x₂⟩
          have hcomp := Functor.congr_hom (fundProdTo_comp_inv K L) h.1
          simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl,
            Category.id_comp, Category.comp_id] at hcomp
          change G.map ((fundProdInv K L).map ((fundProdTo K L).map h.1), h.2) = 𝟙 _ ≫ G.map h ≫ 𝟙 _
          rw [hcomp]; simp }
    let totalEquiv := eL.trans (eMid.trans eKL.symm)
    let unitK : K ⟶ (X ⟶[SSet.{u}] folkTensor K X) :=
      (nerveFundEquiv K (Core (X.Carrier ⥤ (folkTensor K X).Carrier))).symm
        ((groupoidCoreFunctorEquiv K.FundamentalGroupoid (X.Carrier ⥤ (folkTensor K X).Carrier)).symm
          ((functorCurryEquiv K.FundamentalGroupoid X.Carrier (folkTensor K X).Carrier).symm
            (show K.FundamentalGroupoid × X.Carrier ⥤ (folkTensor K X).Carrier from 𝟭 _)))
    suffices hEq : (fun f : L ⟶ (folkTensor K X ⟶[SSet.{u}] Y) ↦
        (unitK ⊗ₘ f) ≫ eComp SSet.{u} X (folkTensor K X) Y) = totalEquiv by
      rw [hEq]; exact totalEquiv.bijective
    funext f
    apply eKL.injective
    have hRhs : eKL (totalEquiv f) = eMid (eL f) := eKL.apply_symm_apply _
    rw [hRhs]
    apply (functorCurryEquiv _ _ _).symm.injective
    apply (groupoidCoreFunctorEquiv _ _).symm.injective
    simp only [eKL, Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (nerveFundEquiv_tensor_eComp (X := X) (Y := folkTensor K X) (Z := Y) unitK f).trans ?_
    have hunit : nerveFundEquiv K (Core (X.Carrier ⥤ (folkTensor K X).Carrier)) unitK =
        (groupoidCoreFunctorEquiv K.FundamentalGroupoid (X.Carrier ⥤ (folkTensor K X).Carrier)).symm
          ((functorCurryEquiv K.FundamentalGroupoid X.Carrier (folkTensor K X).Carrier).symm
            (show K.FundamentalGroupoid × X.Carrier ⥤ (folkTensor K X).Carrier from 𝟭 _)) :=
      (nerveFundEquiv K (Core (X.Carrier ⥤ (folkTensor K X).Carrier))).apply_symm_apply _
    rw [hunit]
    refine SSet.FundamentalGroupoid.functor_ext (D := Core (X.Carrier ⥤ Y.Carrier))
      (fun ⟨k, l⟩ ↦ by
        apply congrArg Core.mk
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x₁ x₂ m ↦ ?_)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        let kl : (K ⊗ L).FundamentalGroupoid := SSet.FundamentalGroupoid.mk (k, l)
        change (((nerveFundEquiv L _ f).obj ((fundProdTo K L).obj kl).2).of.map
            (X := (((fundProdTo K L).obj kl).1, x₁)) (Y := (((fundProdTo K L).obj kl).1, x₂))
            (𝟙 ((fundProdTo K L).obj kl).1, m)) =
          (CategoryTheory.Functor.uncurry.obj ((nerveFundEquiv L _ f) ⋙ Core.inclusion _)).map
            (X := (((fundProdTo K L).obj kl).2, ((fundProdTo K L).obj kl).1, x₁))
            (Y := (((fundProdTo K L).obj kl).2, ((fundProdTo K L).obj kl).1, x₂))
            (((fundProdTo K L).map (𝟙 kl)).2, ((fundProdTo K L).map (𝟙 kl)).1, m)
        rw [(fundProdTo K L).map_id]
        simp)
      (fun {p q} e ↦ ?_)
    refine core_functor_ext_eq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    let kl₁ : (K ⊗ L).FundamentalGroupoid := SSet.FundamentalGroupoid.mk p
    let kl₂ : (K ⊗ L).FundamentalGroupoid := SSet.FundamentalGroupoid.mk q
    let em := (fundProdTo K L).map (SSet.FundamentalGroupoid.homMk e : kl₁ ⟶ kl₂)
    change (NatTrans.hcomp
        ((((groupoidCoreFunctorEquiv K.FundamentalGroupoid (X.Carrier ⥤ (folkTensor K X).Carrier)).symm
          ((functorCurryEquiv K.FundamentalGroupoid X.Carrier (folkTensor K X).Carrier).symm
            (show K.FundamentalGroupoid × X.Carrier ⥤ (folkTensor K X).Carrier from 𝟭 _))).map em.1).iso.hom)
        (((nerveFundEquiv L (Core ((folkTensor K X).Carrier ⥤ Y.Carrier)) f).map em.2).iso.hom)).app x = _
    rw [NatTrans.hcomp_app]
    rfl

/-- Rezk's simplicial cotensor structure `EnrichedCotensors SSet.{u} FolkCat.{u}` with
`cotensor Y K = Π₁(K) ⥤ Y`. -/
def folkEnrichedCotensors : EnrichedCotensors SSet.{u} FolkCat.{u} where
  cotensor Y K := folkCotensor K Y
  counit Y K :=
    (nerveFundEquiv K (Core ((folkCotensor K Y).Carrier ⥤ Y.Carrier))).symm
      ((groupoidCoreFunctorEquiv K.FundamentalGroupoid ((folkCotensor K Y).Carrier ⥤ Y.Carrier)).symm
        (show K.FundamentalGroupoid ⥤ (folkCotensor K Y).Carrier ⥤ Y.Carrier from
          CategoryTheory.evaluation K.FundamentalGroupoid Y.Carrier))
  represents Y X K L := by
    let eL : (L ⟶ (X ⟶[SSet.{u}] folkCotensor K Y)) ≃
        (L.FundamentalGroupoid × X.Carrier ⥤ K.FundamentalGroupoid ⥤ Y.Carrier) :=
      (nerveFundEquiv L _).trans
        ((groupoidCoreFunctorEquiv _ _).trans (functorCurryEquiv _ _ _))
    let eLK : (L ⊗ K ⟶ (X ⟶[SSet.{u}] Y)) ≃
        ((L ⊗ K).FundamentalGroupoid × X.Carrier ⥤ Y.Carrier) :=
      (nerveFundEquiv (L ⊗ K) _).trans
        ((groupoidCoreFunctorEquiv _ _).trans (functorCurryEquiv _ _ _))
    let eFlat : (L.FundamentalGroupoid × X.Carrier ⥤ K.FundamentalGroupoid ⥤ Y.Carrier) ≃
        ((L.FundamentalGroupoid × X.Carrier) × K.FundamentalGroupoid ⥤ Y.Carrier) :=
      functorCurryEquiv _ _ _
    let reassocTo : (L ⊗ K).FundamentalGroupoid × X.Carrier ⥤
        (L.FundamentalGroupoid × X.Carrier) × K.FundamentalGroupoid :=
      { obj p := (((fundProdTo L K).obj p.1 |>.1, p.2), (fundProdTo L K).obj p.1 |>.2)
        map h := (((fundProdTo L K).map h.1 |>.1, h.2), (fundProdTo L K).map h.1 |>.2)
        map_id _ := by simp
        map_comp _ _ := by simp [CategoryTheory.Functor.map_comp]; rfl }
    let reassocInv : (L.FundamentalGroupoid × X.Carrier) × K.FundamentalGroupoid ⥤
        (L ⊗ K).FundamentalGroupoid × X.Carrier :=
      { obj p := ((fundProdInv L K).obj (p.1.1, p.2), p.1.2)
        map h := ((fundProdInv L K).map (h.1.1, h.2), h.1.2)
        map_id _ := Prod.ext ((fundProdInv L K).map_id _) rfl
        map_comp {p q r} f g :=
          Prod.ext ((fundProdInv L K).map_comp (X := (p.1.1, p.2)) (Y := (q.1.1, q.2))
            (Z := (r.1.1, r.2)) (f.1.1, f.2) (g.1.1, g.2)) rfl }
    let eMid : ((L.FundamentalGroupoid × X.Carrier) × K.FundamentalGroupoid ⥤ Y.Carrier) ≃
        ((L ⊗ K).FundamentalGroupoid × X.Carrier ⥤ Y.Carrier) :=
      { toFun F := reassocTo ⋙ F
        invFun G := reassocInv ⋙ G
        left_inv F := by
          refine CategoryTheory.Functor.ext (fun ⟨⟨⟨_⟩, _⟩, ⟨_⟩⟩ ↦ rfl) (fun p q h ↦ ?_)
          rcases p with ⟨⟨⟨l₁⟩, x₁⟩, ⟨k₁⟩⟩; rcases q with ⟨⟨⟨l₂⟩, x₂⟩, ⟨k₂⟩⟩
          let hL : SSet.FundamentalGroupoid.mk l₁ ⟶ SSet.FundamentalGroupoid.mk l₂ := h.1.1
          let hX : x₁ ⟶ x₂ := h.1.2
          let hK : SSet.FundamentalGroupoid.mk k₁ ⟶ SSet.FundamentalGroupoid.mk k₂ := h.2
          have hcomp := Functor.congr_hom (fundProdInv_comp_to L K)
            (X := (SSet.FundamentalGroupoid.mk l₁, SSet.FundamentalGroupoid.mk k₁))
            (Y := (SSet.FundamentalGroupoid.mk l₂, SSet.FundamentalGroupoid.mk k₂)) (hL, hK)
          simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl,
            Category.id_comp, Category.comp_id] at hcomp
          have hEq := congrArg (fun u : ((SSet.FundamentalGroupoid.mk l₁, SSet.FundamentalGroupoid.mk k₁) ⟶
              (SSet.FundamentalGroupoid.mk l₂, SSet.FundamentalGroupoid.mk k₂)) ↦
              F.map (X := ((SSet.FundamentalGroupoid.mk l₁, x₁), SSet.FundamentalGroupoid.mk k₁))
                (Y := ((SSet.FundamentalGroupoid.mk l₂, x₂), SSet.FundamentalGroupoid.mk k₂))
                ((u.1, hX), u.2)) hcomp
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact hEq
        right_inv G := by
          refine CategoryTheory.Functor.ext (fun ⟨⟨_, _⟩, _⟩ ↦ rfl) (fun p q h ↦ ?_)
          rcases p with ⟨⟨l₁, k₁⟩, x₁⟩; rcases q with ⟨⟨l₂, k₂⟩, x₂⟩
          have hcomp := Functor.congr_hom (fundProdTo_comp_inv L K) h.1
          simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl,
            Category.id_comp, Category.comp_id] at hcomp
          change G.map ((fundProdInv L K).map ((fundProdTo L K).map h.1), h.2) = 𝟙 _ ≫ G.map h ≫ 𝟙 _
          rw [hcomp]; simp }
    let totalEquiv := eL.trans (eFlat.trans (eMid.trans eLK.symm))
    let counitK : K ⟶ (folkCotensor K Y ⟶[SSet.{u}] Y) :=
      (nerveFundEquiv K (Core ((folkCotensor K Y).Carrier ⥤ Y.Carrier))).symm
        ((groupoidCoreFunctorEquiv K.FundamentalGroupoid ((folkCotensor K Y).Carrier ⥤ Y.Carrier)).symm
          (show K.FundamentalGroupoid ⥤ (folkCotensor K Y).Carrier ⥤ Y.Carrier from
            CategoryTheory.evaluation K.FundamentalGroupoid Y.Carrier))
    suffices hEq : (fun f : L ⟶ (X ⟶[SSet.{u}] folkCotensor K Y) ↦
        (f ⊗ₘ counitK) ≫ eComp SSet.{u} X (folkCotensor K Y) Y) = totalEquiv by
      rw [hEq]; exact totalEquiv.bijective
    funext f
    apply eLK.injective
    have hRhs : eLK (totalEquiv f) = eMid (eFlat (eL f)) := eLK.apply_symm_apply _
    rw [hRhs]
    apply (functorCurryEquiv _ _ _).symm.injective
    apply (groupoidCoreFunctorEquiv _ _).symm.injective
    simp only [eLK, Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (nerveFundEquiv_tensor_eComp (X := X) (Y := folkCotensor K Y) (Z := Y) f counitK).trans ?_
    have hcounit : nerveFundEquiv K (Core ((folkCotensor K Y).Carrier ⥤ Y.Carrier)) counitK =
        (groupoidCoreFunctorEquiv K.FundamentalGroupoid ((folkCotensor K Y).Carrier ⥤ Y.Carrier)).symm
          (show K.FundamentalGroupoid ⥤ (folkCotensor K Y).Carrier ⥤ Y.Carrier from
            CategoryTheory.evaluation K.FundamentalGroupoid Y.Carrier) :=
      (nerveFundEquiv K (Core ((folkCotensor K Y).Carrier ⥤ Y.Carrier))).apply_symm_apply _
    rw [hcounit]
    refine SSet.FundamentalGroupoid.functor_ext (X := L ⊗ K) (D := Core (X.Carrier ⥤ Y.Carrier))
      (fun ⟨l, k⟩ ↦ by
        apply congrArg Core.mk
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x₁ x₂ m ↦ ?_)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        let lk : (L ⊗ K).FundamentalGroupoid := SSet.FundamentalGroupoid.mk (l, k)
        change ((((nerveFundEquiv L _ f).obj ((fundProdTo L K).obj lk).1).of.map m).app
            ((fundProdTo L K).obj lk).2) =
          ((CategoryTheory.Functor.uncurry.obj ((nerveFundEquiv L _ f) ⋙ Core.inclusion _)).map
            (X := (((fundProdTo L K).obj lk).1, x₁)) (Y := (((fundProdTo L K).obj lk).1, x₂))
            (((fundProdTo L K).map (𝟙 lk)).1, m)).app ((fundProdTo L K).obj lk).2 ≫
            ((((nerveFundEquiv L _ f).obj ((fundProdTo L K).obj lk).1).of.obj x₂).map
              ((fundProdTo L K).map (𝟙 lk)).2)
        rw [(fundProdTo L K).map_id]
        simp)
      (fun {p q} e ↦ ?_)
    refine core_functor_ext_eq (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ ?_)
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    let kl₁ : (L ⊗ K).FundamentalGroupoid := SSet.FundamentalGroupoid.mk p
    let kl₂ : (L ⊗ K).FundamentalGroupoid := SSet.FundamentalGroupoid.mk q
    let em := (fundProdTo L K).map (SSet.FundamentalGroupoid.homMk e : kl₁ ⟶ kl₂)
    change (NatTrans.hcomp
        (((nerveFundEquiv L (Core (X.Carrier ⥤ (folkCotensor K Y).Carrier)) f).map em.1).iso.hom)
        ((((groupoidCoreFunctorEquiv K.FundamentalGroupoid ((folkCotensor K Y).Carrier ⥤ Y.Carrier)).symm
          (show K.FundamentalGroupoid ⥤ (folkCotensor K Y).Carrier ⥤ Y.Carrier from
            CategoryTheory.evaluation K.FundamentalGroupoid Y.Carrier)).map em.2).iso.hom)).app x =
      (((((nerveFundEquiv L _ f).map em.1).iso.hom.app x) ≫
          (((nerveFundEquiv L _ f).obj ((fundProdTo L K).obj kl₂).1).of.map (𝟙 x))).app
            ((fundProdTo L K).obj kl₁).2) ≫
        ((((nerveFundEquiv L _ f).obj ((fundProdTo L K).obj kl₂).1).of.obj x).map em.2)
    rw [NatTrans.hcomp_app, CategoryTheory.Functor.map_id, Category.comp_id]
    exact ((((nerveFundEquiv L (Core (X.Carrier ⥤ (folkCotensor K Y).Carrier)) f).map
      em.1).iso.hom.app x).naturality em.2)

private theorem mapFundamentalGroupoid_id_eq (K : SSet.{u}) :
    SSet.mapFundamentalGroupoid (𝟙 K) = 𝟭 K.FundamentalGroupoid := by
  refine SSet.FundamentalGroupoid.functor_ext (X := K) (D := K.FundamentalGroupoid)
    (fun _ ↦ rfl) (fun e ↦ ?_)
  simp only [SSet.mapFundamentalGroupoid_map_homMk, eqToHom_refl, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.id_map]
  congr 1

private theorem mapFundamentalGroupoid_comp_eq {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    SSet.mapFundamentalGroupoid (f ≫ g) =
      SSet.mapFundamentalGroupoid f ⋙ SSet.mapFundamentalGroupoid g := by
  refine SSet.FundamentalGroupoid.functor_ext (X := K) (D := M.FundamentalGroupoid)
    (fun _ ↦ rfl) (fun e ↦ ?_)
  simp only [CategoryTheory.Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  congr 1

/-- Explicit cotensor bifunctor `SSetᵒᵖ ⥤ FolkCat ⥤ FolkCat`, `(K, Y) ↦ (Π₁ K ⥤ Y)`. -/
def folkCotensorBifunctor : SSet.{u}ᵒᵖ ⥤ FolkCat.{u} ⥤ FolkCat.{u} where
  obj K :=
    { obj Y := folkCotensor K.unop Y
      map F := (CategoryTheory.Functor.whiskeringRight K.unop.FundamentalGroupoid _ _).obj F
      map_id _ := rfl
      map_comp _ _ := rfl }
  map {K L} f :=
    { app Y := (CategoryTheory.Functor.whiskeringLeft _ _ Y.Carrier).obj
        (SSet.mapFundamentalGroupoid f.unop)
      naturality _ _ _ := rfl }
  map_id K := by
    apply NatTrans.ext; funext Y
    change (CategoryTheory.Functor.whiskeringLeft _ _ Y.Carrier).obj
      (SSet.mapFundamentalGroupoid (𝟙 K.unop)) = 𝟭 _
    rw [mapFundamentalGroupoid_id_eq]
    rfl
  map_comp f g := by
    apply NatTrans.ext; funext Y
    change (CategoryTheory.Functor.whiskeringLeft _ _ Y.Carrier).obj
      (SSet.mapFundamentalGroupoid (g.unop ≫ f.unop)) =
      (CategoryTheory.Functor.whiskeringLeft _ _ Y.Carrier).obj (SSet.mapFundamentalGroupoid f.unop) ⋙
      (CategoryTheory.Functor.whiskeringLeft _ _ Y.Carrier).obj (SSet.mapFundamentalGroupoid g.unop)
    rw [mapFundamentalGroupoid_comp_eq]
    rfl

/-- Projections of `FunctorPullback I P` in `FolkCat.{u}`. -/
def functorPullbackFst {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y) :
    FolkCat.of (FunctorPullback I P) ⟶ FolkCat.of (A.Carrier ⥤ X.Carrier) where
  obj u := u.fst
  map α := α.fst
  map_id _ := rfl
  map_comp _ _ := rfl

def functorPullbackSnd {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y) :
    FolkCat.of (FunctorPullback I P) ⟶ FolkCat.of (B.Carrier ⥤ Y.Carrier) where
  obj u := u.snd
  map α := α.snd
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `FunctorPullback I P` is a categorical pullback of `whiskeringLeft I` and `whiskeringRight P`
in `FolkCat.{u}`. -/
def functorPullbackIsLimit {A B X Y : FolkCat.{u}} (I : A ⟶ B) (P : X ⟶ Y) :
    IsLimit (PullbackCone.mk
      (f := (show FolkCat.of (A.Carrier ⥤ X.Carrier) ⟶ FolkCat.of (A.Carrier ⥤ Y.Carrier) from
        (CategoryTheory.Functor.whiskeringRight A.Carrier X.Carrier Y.Carrier).obj P))
      (g := (show FolkCat.of (B.Carrier ⥤ Y.Carrier) ⟶ FolkCat.of (A.Carrier ⥤ Y.Carrier) from
        (CategoryTheory.Functor.whiskeringLeft A.Carrier B.Carrier Y.Carrier).obj I))
      (functorPullbackFst I P)
      (functorPullbackSnd I P)
      (CategoryTheory.Functor.ext (fun u ↦ u.comm) (fun u v α ↦ by
        apply NatTrans.ext; funext a
        have hc := α.comm a
        have hcomp : P.map (α.fst.app a) =
            eqToHom (Functor.congr_obj u.comm a) ≫ α.snd.app (I.obj a) ≫
              eqToHom (Functor.congr_obj v.comm a).symm := by
          rw [← Category.assoc, ← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        simp only [NatTrans.comp_app, eqToHom_app]
        exact hcomp))) :=
  PullbackCone.IsLimit.mk _
    (fun s ↦
      { obj z := ⟨s.fst.obj z, s.snd.obj z, Functor.congr_obj s.condition z⟩
        map {z₁ z₂} f := ⟨s.fst.map f, s.snd.map f, fun a ↦ by
          have hm := Functor.congr_hom s.condition f
          have ha := congrArg (fun t : ((s.fst.obj z₁) ⋙ P) ⟶ ((s.fst.obj z₂) ⋙ P) ↦ t.app a) hm
          simp only [NatTrans.comp_app, eqToHom_app] at ha
          change P.map ((s.fst.map f).app a) =
            eqToHom (Functor.congr_obj (Functor.congr_obj s.condition z₁) a) ≫
              (s.snd.map f).app (I.obj a) ≫
              eqToHom (Functor.congr_obj (Functor.congr_obj s.condition z₂) a).symm at ha
          rw [ha, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩
        map_id z := FunctorPullbackHom.ext (s.fst.map_id z) (s.snd.map_id z)
        map_comp f g := FunctorPullbackHom.ext (s.fst.map_comp f g) (s.snd.map_comp f g) })
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun s m h1 h2 ↦ by
      have hObj (z) : m.obj z = ⟨s.fst.obj z, s.snd.obj z, Functor.congr_obj s.condition z⟩ := by
        have h1o : (m.obj z).fst = s.fst.obj z := Functor.congr_obj h1 z
        have h2o : (m.obj z).snd = s.snd.obj z := Functor.congr_obj h2 z
        cases hmz : m.obj z with
        | mk f₁ s₁ c₁ =>
          rw [hmz] at h1o h2o
          dsimp at h1o h2o
          subst h1o; subst h2o; rfl
      refine CategoryTheory.Functor.ext hObj (fun z₁ z₂ f ↦ ?_)
      have h1m := Functor.congr_hom h1 f
      have h2m := Functor.congr_hom h2 f
      have hEqFst : ∀ {u v : FunctorPullback I P} (h : u = v),
          (eqToHom h).fst = eqToHom (congrArg FunctorPullback.fst h) := by rintro u _ rfl; rfl
      have hEqSnd : ∀ {u v : FunctorPullback I P} (h : u = v),
          (eqToHom h).snd = eqToHom (congrArg FunctorPullback.snd h) := by rintro u _ rfl; rfl
      apply FunctorPullbackHom.ext
      · change (m.map f).fst = (eqToHom (hObj z₁)).fst ≫ s.fst.map f ≫ (eqToHom (hObj z₂).symm).fst
        rw [hEqFst, hEqFst]; exact h1m
      · change (m.map f).snd = (eqToHom (hObj z₁)).snd ≫ s.snd.map f ≫ (eqToHom (hObj z₂).symm).snd
        rw [hEqSnd, hEqSnd]; exact h2m)

theorem folk_eHomWhiskerRight_eq_nerveMap {X Y Z : FolkCat.{u}} (f : X ⟶ Y) :
    eHomWhiskerRight SSet.{u} f Z =
      nerveMap ((CategoryTheory.Functor.whiskeringLeft X.Carrier Y.Carrier Z.Carrier).obj f).core := by
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ h ↦ Core.hom_ext (by
    apply NatTrans.ext; funext x
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (NatTrans.hcomp (NatTrans.id f) (s.map h).iso.hom).app x =
      (s.map h).iso.hom.app (f.obj x)
    rw [NatTrans.hcomp_app]
    simp))

theorem folk_eHomWhiskerLeft_eq_nerveMap {X Y Z : FolkCat.{u}} (g : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} X g =
      nerveMap ((CategoryTheory.Functor.whiskeringRight X.Carrier Y.Carrier Z.Carrier).obj g).core := by
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ h ↦ Core.hom_ext (by
    apply NatTrans.ext; funext x
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (NatTrans.hcomp (s.map h).iso.hom (NatTrans.id g)).app x =
      g.map ((s.map h).iso.hom.app x)
    rw [NatTrans.hcomp_app]
    simp))

/-- Parameterized adjunction between `folkEnrichedTensors.tensorBifunctor.flip` and
`folkCotensorBifunctor`. -/
def folkTensorCotensorAdjunction :
    folkEnrichedTensors.{u}.tensorBifunctor.flip ⊣₂ folkCotensorBifunctor.{u} := by
  let hAdjObj (K : SSet.{u}) :
      (folkEnrichedTensors.{u}.tensorBifunctor.flip.obj K) ⊣ (folkCotensorBifunctor.{u}.obj (op K)) := by
    refine Adjunction.mkOfHomEquiv
      { homEquiv X Y := folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} K X Y
        homEquiv_naturality_left_symm {X' X Y} f g := by
          apply (folkEnrichedTensors.{u}.homEquiv X' K Y).injective
          change (folkEnrichedTensors.{u}.homEquiv X' K Y)
              ((folkEnrichedTensors.{u}.homEquiv X' K Y).symm
                (folkEnrichedCotensors.{u}.homEquiv Y K (op X') (Quiver.Hom.op (f ≫ g)))) =
            (folkEnrichedTensors.{u}.homEquiv X' K Y)
              (folkEnrichedTensors.{u}.coefficientMap f K ≫
                (folkEnrichedTensors.{u}.homEquiv X K Y).symm
                  (folkEnrichedCotensors.{u}.homEquiv Y K (op X) (Quiver.Hom.op g)))
          rw [Equiv.apply_symm_apply, folkEnrichedTensors.{u}.homEquiv_apply, eHomWhiskerLeft_comp,
            folkEnrichedTensors.{u}.unit_coefficientMap_assoc, ← eHom_whisker_exchange,
            ← Category.assoc, ← folkEnrichedTensors.{u}.homEquiv_apply, Equiv.apply_symm_apply,
            folkEnrichedCotensors.{u}.homEquiv_apply, folkEnrichedCotensors.{u}.homEquiv_apply,
            Quiver.Hom.unop_op, Quiver.Hom.unop_op, eHomWhiskerRight_comp, Category.assoc]
        homEquiv_naturality_right {X Y Y'} f g := by
          apply Quiver.Hom.op_inj
          apply (folkEnrichedCotensors.{u}.homEquiv Y' K (op X)).injective
          let wg : folkCotensor K Y ⟶ folkCotensor K Y' :=
            (CategoryTheory.Functor.whiskeringRight K.FundamentalGroupoid Y.Carrier Y'.Carrier).obj g
          let f₀ : folkTensor K X ⟶ Y := f
          change (folkEnrichedCotensors.{u}.homEquiv Y' K (op X))
              (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv
                folkEnrichedTensors.{u} K X Y' (f₀ ≫ g))) =
            (folkEnrichedCotensors.{u}.homEquiv Y' K (op X))
              (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv
                folkEnrichedTensors.{u} K X Y f₀ ≫ wg))
          have hLhs : (folkEnrichedCotensors.{u}.homEquiv Y' K (op X))
                (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv
                  folkEnrichedTensors.{u} K X Y' (f₀ ≫ g))) =
              folkEnrichedTensors.{u}.homEquiv X K Y f₀ ≫ eHomWhiskerLeft SSet.{u} X g := by
            have hsimp : (folkEnrichedCotensors.{u}.homEquiv Y' K (op X))
                (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv
                  folkEnrichedTensors.{u} K X Y' (f₀ ≫ g))) =
                folkEnrichedTensors.{u}.homEquiv X K Y' (f₀ ≫ g) := by
              change (folkEnrichedCotensors.{u}.homEquiv Y' K (op X))
                ((folkEnrichedCotensors.{u}.homEquiv Y' K (op X)).symm
                  (folkEnrichedTensors.{u}.homEquiv X K Y' (f₀ ≫ g))) = _
              rw [Equiv.apply_symm_apply]
            rw [hsimp, folkEnrichedTensors.{u}.homEquiv_apply, folkEnrichedTensors.{u}.homEquiv_apply,
              eHomWhiskerLeft_comp, Category.assoc]
          rw [hLhs, folkEnrichedCotensors.{u}.homEquiv_apply, Quiver.Hom.unop_op]
          have hRhs : folkEnrichedCotensors.{u}.counit Y' K ≫ eHomWhiskerRight SSet.{u}
              (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} K X Y f₀ ≫ wg) Y' =
              (folkEnrichedCotensors.{u}.counit Y' K ≫ eHomWhiskerRight SSet.{u} wg Y') ≫
                eHomWhiskerRight SSet.{u}
                  (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} K X Y f₀) Y' := by
            rw [eHomWhiskerRight_comp, Category.assoc]
          rw [hRhs]
          have hCounitW : folkEnrichedCotensors.{u}.counit Y' K ≫ eHomWhiskerRight SSet.{u} wg Y' =
              folkEnrichedCotensors.{u}.counit Y K ≫ eHomWhiskerLeft SSet.{u} (folkCotensor K Y) g := by
            have hCounitEval (Z : FolkCat.{u}) :
                nerveFundEquiv K (Core ((folkEnrichedCotensors.{u}.cotensor Z K).Carrier ⥤ Z.Carrier))
                  (folkEnrichedCotensors.{u}.counit Z K) =
                (groupoidCoreFunctorEquiv K.FundamentalGroupoid _).symm
                  (CategoryTheory.evaluation K.FundamentalGroupoid Z.Carrier) :=
              (nerveFundEquiv K (Core ((folkCotensor K Z).Carrier ⥤ Z.Carrier))).apply_symm_apply _
            apply (nerveFundEquiv K _).injective
            rw [folk_eHomWhiskerRight_eq_nerveMap, folk_eHomWhiskerLeft_eq_nerveMap,
              nerveFundEquiv_natural_right, nerveFundEquiv_natural_right,
              hCounitEval Y', hCounitEval Y]
            refine SSet.FundamentalGroupoid.functor_ext (D := Core _) (fun _ ↦ rfl) (fun e ↦ ?_)
            apply Core.hom_ext; apply NatTrans.ext; funext F
            simp [groupoidCoreFunctorEquiv, wg]
          rw [hCounitW, Category.assoc, eHom_whisker_exchange, ← Category.assoc]
          have hEq := (folkEnrichedCotensors.{u}.homEquiv_apply Y K
            (f := Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv
              folkEnrichedTensors.{u} K X Y f₀))).symm
          rw [Quiver.Hom.unop_op] at hEq
          rw [hEq]
          change _ = (folkEnrichedCotensors.{u}.homEquiv Y K (op X))
            ((folkEnrichedCotensors.{u}.homEquiv Y K (op X)).symm
              (folkEnrichedTensors.{u}.homEquiv X K Y f₀)) ≫ _
          rw [Equiv.apply_symm_apply] }
  refine ParametrizedAdjunction.mk' hAdjObj (fun {K L} j X Y g ↦ ?_)
  have hL : (hAdjObj K).homEquiv X Y ((folkEnrichedTensors.{u}.tensorParameter X).map j ≫ g) =
      ((hAdjObj L).homEquiv X Y g) ≫ (folkCotensorBifunctor.{u}.map j.op).app Y := by
    simp only [hAdjObj, Adjunction.mkOfHomEquiv_homEquiv]
    apply Quiver.Hom.op_inj
    apply (folkEnrichedCotensors.{u}.homEquiv Y K (op X)).injective
    let wj : folkCotensor L Y ⟶ folkCotensor K Y :=
      (CategoryTheory.Functor.whiskeringLeft _ _ Y.Carrier).obj (SSet.mapFundamentalGroupoid j)
    let g₀ : folkTensor L X ⟶ Y := g
    change (folkEnrichedCotensors.{u}.homEquiv Y K (op X))
        (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} K X Y
          ((folkEnrichedTensors.{u}.tensorParameter X).map j ≫ g₀))) =
      (folkEnrichedCotensors.{u}.homEquiv Y K (op X))
        (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} L X Y g₀ ≫ wj))
    have hLhs : (folkEnrichedCotensors.{u}.homEquiv Y K (op X))
          (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} K X Y
            ((folkEnrichedTensors.{u}.tensorParameter X).map j ≫ g₀))) =
        j ≫ folkEnrichedTensors.{u}.homEquiv X L Y g₀ := by
      have hsimp : (folkEnrichedCotensors.{u}.homEquiv Y K (op X))
          (Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} K X Y
            ((folkEnrichedTensors.{u}.tensorParameter X).map j ≫ g₀))) =
          folkEnrichedTensors.{u}.homEquiv X K Y
            ((folkEnrichedTensors.{u}.tensorParameter X).map j ≫ g₀) := by
        change (folkEnrichedCotensors.{u}.homEquiv Y K (op X))
          ((folkEnrichedCotensors.{u}.homEquiv Y K (op X)).symm
            (folkEnrichedTensors.{u}.homEquiv X K Y
              ((folkEnrichedTensors.{u}.tensorParameter X).map j ≫ g₀))) = _
        rw [Equiv.apply_symm_apply]
      rw [hsimp, folkEnrichedTensors.{u}.homEquiv_apply, eHomWhiskerLeft_comp,
        folkEnrichedTensors.{u}.unit_tensorParameter_map_assoc,
        ← folkEnrichedTensors.{u}.homEquiv_apply]
    rw [hLhs, folkEnrichedCotensors.{u}.homEquiv_apply, Quiver.Hom.unop_op]
    have hRhs : folkEnrichedCotensors.{u}.counit Y K ≫ eHomWhiskerRight SSet.{u}
        (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} L X Y g₀ ≫ wj) Y =
        (folkEnrichedCotensors.{u}.counit Y K ≫ eHomWhiskerRight SSet.{u} wj Y) ≫
          eHomWhiskerRight SSet.{u}
            (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv folkEnrichedTensors.{u} L X Y g₀) Y := by
      rw [eHomWhiskerRight_comp, Category.assoc]
    rw [hRhs]
    have hCounitNat : folkEnrichedCotensors.{u}.counit Y K ≫ eHomWhiskerRight SSet.{u} wj Y =
        j ≫ folkEnrichedCotensors.{u}.counit Y L := by
      have hCounitEvalK :
          nerveFundEquiv K (Core ((folkEnrichedCotensors.{u}.cotensor Y K).Carrier ⥤ Y.Carrier))
            (folkEnrichedCotensors.{u}.counit Y K) =
          (groupoidCoreFunctorEquiv K.FundamentalGroupoid _).symm
            (CategoryTheory.evaluation K.FundamentalGroupoid Y.Carrier) :=
        (nerveFundEquiv K (Core ((folkCotensor K Y).Carrier ⥤ Y.Carrier))).apply_symm_apply _
      have hCounitEvalL :
          nerveFundEquiv L (Core ((folkCotensor L Y).Carrier ⥤ Y.Carrier))
            (folkEnrichedCotensors.{u}.counit Y L) =
          (groupoidCoreFunctorEquiv L.FundamentalGroupoid _).symm
            (CategoryTheory.evaluation L.FundamentalGroupoid Y.Carrier) :=
        (nerveFundEquiv L (Core ((folkCotensor L Y).Carrier ⥤ Y.Carrier))).apply_symm_apply _
      apply (nerveFundEquiv K _).injective
      rw [folk_eHomWhiskerRight_eq_nerveMap, nerveFundEquiv_natural_right,
        nerveFundEquiv_natural_left, hCounitEvalK, hCounitEvalL]
      refine SSet.FundamentalGroupoid.functor_ext (D := Core _) (fun _ ↦ rfl) (fun e ↦ ?_)
      apply Core.hom_ext; apply NatTrans.ext; funext F
      simp [groupoidCoreFunctorEquiv, SSet.mapFundamentalGroupoid_map_homMk, wj]
    rw [hCounitNat, Category.assoc]
    congr 1
    have hEq := (folkEnrichedCotensors.{u}.homEquiv_apply Y L
      (f := Quiver.Hom.op (folkEnrichedCotensors.{u}.tensorCotensorHomEquiv
        folkEnrichedTensors.{u} L X Y g₀))).symm
    rw [Quiver.Hom.unop_op] at hEq
    rw [hEq]
    change _ = (folkEnrichedCotensors.{u}.homEquiv Y L (op X))
      ((folkEnrichedCotensors.{u}.homEquiv Y L (op X)).symm
        (folkEnrichedTensors.{u}.homEquiv X L Y g₀))
    rw [Equiv.apply_symm_apply]
  exact hL

/-- **`FolkCat.{u}` is a simplicial (`SSet`-enriched) model category (HTT Definition A.3.1.5,
Rezk §6, Hub `#3400`).** -/
theorem folk_isEnrichedModelCategory : IsEnrichedModelCategory SSet.{u} FolkCat.{u} := by
  let T := folkEnrichedTensors.{u}
  let R := folkEnrichedCotensors.{u}
  refine ⟨⟨T⟩, ⟨R⟩, fun T' ↦ ?_⟩
  suffices hT : IsLeftQuillenBifunctor T.tensorBifunctor by
    exact ((T.isLeftQuillenBifunctor_iff R).2 ((T.isLeftQuillenBifunctor_iff R).1 hT)).of_iso
      (T.tensorBifunctorUniq T')
  rw [(leftQuillenBifunctor_iff_pullbackComparisons T.tensorHomAdjunction
    folkTensorCotensorAdjunction.{u}).2]
  intro K L X Y j P Q hj hP
  have hMono : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).mp hj
  let jF : FolkCat.of K.FundamentalGroupoid ⟶ FolkCat.of L.FundamentalGroupoid :=
    SSet.mapFundamentalGroupoid j
  have hI : cofibrations FolkCat.{u} jF := mapFundamentalGroupoid_cofibration j
  have hPf : fibrations FolkCat.{u} P := (fibration_iff P).mp hP
  let isoPb : Q.pt ≅ FolkCat.of (FunctorPullback jF P) :=
    Q.isPullback.isLimit.conePointUniqueUpToIso (functorPullbackIsLimit jF P)
  have hFst : Q.π ≫ isoPb.hom ≫ functorPullbackFst jF P =
      pullbackCotensorMap jF P ≫ functorPullbackFst jF P := by
    have h1 := Q.isPullback.isLimit.conePointUniqueUpToIso_hom_comp (functorPullbackIsLimit jF P)
      WalkingCospan.left
    change isoPb.hom ≫ functorPullbackFst jF P = Q.fst at h1
    rw [h1, Q.π_fst]
    rfl
  have hSnd : Q.π ≫ isoPb.hom ≫ functorPullbackSnd jF P =
      pullbackCotensorMap jF P ≫ functorPullbackSnd jF P := by
    have h2 := Q.isPullback.isLimit.conePointUniqueUpToIso_hom_comp (functorPullbackIsLimit jF P)
      WalkingCospan.right
    change isoPb.hom ≫ functorPullbackSnd jF P = Q.snd at h2
    rw [h2, Q.π_snd]
    rfl
  have hComp : Q.π ≫ isoPb.hom = pullbackCotensorMap jF P :=
    PullbackCone.IsLimit.hom_ext (functorPullbackIsLimit jF P) hFst hSnd
  have hIsoArr : CategoryTheory.Arrow.mk Q.π ≅ CategoryTheory.Arrow.mk (pullbackCotensorMap jF P) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) isoPb (by simp [hComp])
  refine ⟨(fibration_iff Q.π).2 (((fibrations FolkCat.{u}).arrow_mk_iso_iff hIsoArr).2
    (pullbackCotensorMap_isFibration jF P hI hPf)), fun hW ↦ ?_⟩
  rw [(trivialFibrations FolkCat.{u}).arrow_mk_iso_iff hIsoArr]
  rcases hW with hjw | hPw
  · exact pullbackCotensorMap_trivialFibration_of_trivCof jF P
      (mapFundamentalGroupoid_trivialCofibration j
        ((mem_trivialCofibrations_iff j).2 ⟨hj, hjw⟩)) hPf
  · exact pullbackCotensorMap_trivialFibration_of_trivFib jF P hI
      ((mem_trivialFibrations_iff P).2 ⟨hP, hPw⟩)

end FolkEnriched


/-! ### 3. Full `IsChunk` and `IsDiagramChunk` discharge for `closureChunk.{u}` -/

section ClosureChunkDischarge

open EnrichedChunk CategoryTheory.Enriched.FunctorCategory
open scoped EnrichedChunk

/-- Build a `Leg` from component arrows and the ordinary enriched whisker naturality equation. -/
private def mkLeg {J : Type} [SmallCategory J] {A : Type*} [Category.{u + 1} A]
    [EnrichedOrdinaryCategory SSet.{u + 1} A] {P : ObjectProperty A}
    {F G : EnrichedFunctor SSet.{u + 1} (Families P J) A}
    (f : ∀ D, F.obj D ⟶ G.obj D)
    (hnat : ∀ D E, F.map D E ≫ eHomWhiskerLeft SSet.{u + 1} _ (f E) =
      G.map D E ≫ eHomWhiskerRight SSet.{u + 1} (f D) _) :
    Leg SSet.{u + 1} F G where
  app D := eHomEquiv SSet.{u + 1} (f D)
  naturality D E := by
    erw [← cancel_epi (λ_ (D ⟶[SSet.{u + 1}] E)).inv]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc]
    exact hnat D E

private theorem mkLeg_component {J : Type} [SmallCategory J] {A : Type*} [Category.{u + 1} A]
    [EnrichedOrdinaryCategory SSet.{u + 1} A] {P : ObjectProperty A}
    {F G : EnrichedFunctor SSet.{u + 1} (Families P J) A}
    (f : ∀ D, F.obj D ⟶ G.obj D) (hnat) (D : Families P J) :
    (mkLeg f hnat).component SSet.{u + 1} D = f D :=
  (eHomEquiv SSet.{u + 1}).symm_apply_apply (f D)

private theorem folk_conj_id {A : FolkCat.{u + 1}} {A' : ChunkObj.{u}}
    (hA : A = FolkCat.of A'.Carrier) {F : A.Carrier ⥤ A.Carrier} (h : F = 𝟭 A.Carrier) :
    (eqToIso hA).inv ⋙ F ⋙ (eqToIso hA).hom = 𝟭 A'.Carrier := by
  subst hA; exact h

private theorem folk_conj_comp {A B C : FolkCat.{u + 1}}
    {A' B' C' : ChunkObj.{u}}
    (hA : A = FolkCat.of A'.Carrier) (hB : B = FolkCat.of B'.Carrier)
    (hC : C = FolkCat.of C'.Carrier)
    {F : A.Carrier ⥤ B.Carrier} {G : B.Carrier ⥤ C.Carrier}
    {H : A.Carrier ⥤ C.Carrier} (h : H = F ⋙ G) :
    (eqToIso hA).inv ⋙ H ⋙ (eqToIso hC).hom =
      ((eqToIso hA).inv ⋙ F ⋙ (eqToIso hB).hom) ⋙
        ((eqToIso hB).inv ⋙ G ⋙ (eqToIso hC).hom) := by
  subst hA; subst hB; subst hC; exact h

private theorem folk_conj_sq {A B C D : FolkCat.{u + 1}}
    {A' B' C' D' : ChunkObj.{u}}
    (hA : A = FolkCat.of A'.Carrier) (hB : B = FolkCat.of B'.Carrier)
    (hC : C = FolkCat.of C'.Carrier) (hD : D = FolkCat.of D'.Carrier)
    {F : A.Carrier ⥤ B.Carrier} {G : B.Carrier ⥤ D.Carrier}
    {H : A.Carrier ⥤ C.Carrier} {K : C.Carrier ⥤ D.Carrier}
    (h : F ⋙ G = H ⋙ K) :
    ((eqToIso hA).inv ⋙ F ⋙ (eqToIso hB).hom) ⋙
      ((eqToIso hB).inv ⋙ G ⋙ (eqToIso hD).hom) =
    ((eqToIso hA).inv ⋙ H ⋙ (eqToIso hC).hom) ⋙
      ((eqToIso hC).inv ⋙ K ⋙ (eqToIso hD).hom) := by
  subst hA; subst hB; subst hC; subst hD; exact h

private theorem folk_conj_left {A B : FolkCat.{u + 1}} {A' B' : ChunkObj.{u}}
    {Z₁ Z₂ : Type (u + 1)} [SmallCategory Z₁] [SmallCategory Z₂]
    (hA : A = FolkCat.of A'.Carrier) (hB : B = FolkCat.of B'.Carrier)
    {i₁ : A'.Carrier ⥤ Z₁} {i₂ : B'.Carrier ⥤ Z₂} {M : Z₁ ⥤ Z₂} {S : A.Carrier ⥤ B.Carrier}
    (h : i₁ ⋙ M = ((eqToIso hA).inv ⋙ S ⋙ (eqToIso hB).hom) ⋙ i₂) :
    S ⋙ ((eqToIso hB).hom ⋙ i₂) = ((eqToIso hA).hom ⋙ i₁) ⋙ M := by
  subst hA; subst hB; exact h.symm

private theorem folk_conj_right {A B : FolkCat.{u + 1}} {A' B' : ChunkObj.{u}}
    {Z₁ Z₂ : Type (u + 1)} [SmallCategory Z₁] [SmallCategory Z₂]
    (hA : A = FolkCat.of A'.Carrier) (hB : B = FolkCat.of B'.Carrier)
    {p₁ : Z₁ ⥤ A'.Carrier} {p₂ : Z₂ ⥤ B'.Carrier} {M : Z₁ ⥤ Z₂} {T : A.Carrier ⥤ B.Carrier}
    (h : p₁ ⋙ ((eqToIso hA).inv ⋙ T ⋙ (eqToIso hB).hom) = M ⋙ p₂) :
    M ⋙ (p₂ ⋙ (eqToIso hB).inv) = (p₁ ⋙ (eqToIso hA).inv) ⋙ T := by
  subst hA; subst hB; exact h.symm

private theorem folk_conj_factor {A B : FolkCat.{u + 1}} {A' B' : ChunkObj.{u}}
    {Z : Type (u + 1)} [SmallCategory Z]
    (hA : A = FolkCat.of A'.Carrier) (hB : B = FolkCat.of B'.Carrier)
    {l : A'.Carrier ⥤ Z} {r : Z ⥤ B'.Carrier} {f : A.Carrier ⥤ B.Carrier}
    (h : l ⋙ r = (eqToIso hA).inv ⋙ f ⋙ (eqToIso hB).hom) :
    ((eqToIso hA).hom ⋙ l) ⋙ (r ⋙ (eqToIso hB).inv) = f := by
  subst hA; subst hB; exact h

private theorem folk_conj_act_left {A : FolkCat.{u + 1}} {A' : ChunkObj.{u}}
    {Z : Type (u + 1)} [SmallCategory Z]
    (hA : A = FolkCat.of A'.Carrier) {actA : A.Carrier ⥤ A.Carrier} {actZ : Z ⥤ Z}
    {i : A'.Carrier ⥤ Z}
    (h : ((eqToIso hA).inv ⋙ actA ⋙ (eqToIso hA).hom) ⋙ i = i ⋙ actZ) :
    actA ⋙ ((eqToIso hA).hom ⋙ i) = ((eqToIso hA).hom ⋙ i) ⋙ actZ := by
  subst hA; exact h

private theorem folk_conj_act_right {B : FolkCat.{u + 1}} {B' : ChunkObj.{u}}
    {Z : Type (u + 1)} [SmallCategory Z]
    (hB : B = FolkCat.of B'.Carrier) {actB : B.Carrier ⥤ B.Carrier} {actZ : Z ⥤ Z}
    {p : Z ⥤ B'.Carrier}
    (h : actZ ⋙ p = p ⋙ ((eqToIso hB).inv ⋙ actB ⋙ (eqToIso hB).hom)) :
    actZ ⋙ (p ⋙ (eqToIso hB).inv) = (p ⋙ (eqToIso hB).inv) ⋙ actB := by
  subst hB; exact h

private theorem pi_eqToHom_apply {I : Type*} {C : I → Type*} [∀ i, Category (C i)]
    {x y : ∀ i, C i} (h : x = y) (i : I) :
    (eqToHom h : x ⟶ y) i = eqToHom (congrFun h i) := by
  subst h; rfl

/-- Explicit product fan for a `Fin n`-indexed family in `FolkCat.{u + 1}` with `ULift` index,
matching `Outgoing.Fan`'s `ProdY`. -/
def folkPiULiftFan {n : ℕ} (Y : Fin n → FolkCat.{u + 1}) : Fan Y :=
  Fan.mk (FolkCat.of (∀ i : ULift.{u + 1} (Fin n), (Y i.down).Carrier))
    (fun i ↦ CategoryTheory.Pi.eval (fun j : ULift.{u + 1} (Fin n) ↦ (Y j.down).Carrier) ⟨i⟩)

/-- `folkPiULiftFan Y` is a limiting fan in `FolkCat.{u + 1}`. -/
def folkPiULiftIsLimit {n : ℕ} (Y : Fin n → FolkCat.{u + 1}) :
    IsLimit (folkPiULiftFan Y) :=
  Fan.IsLimit.mk _
    (fun s ↦
      { obj x j := (s.proj j.down).obj x
        map f j := (s.proj j.down).map f
        map_id x := funext fun j ↦ (s.proj j.down).map_id x
        map_comp f g := funext fun j ↦ (s.proj j.down).map_comp f g })
    (fun _ _ ↦ rfl)
    (fun s m hm ↦ by
      refine CategoryTheory.Functor.ext
        (fun x ↦ funext fun j ↦ Functor.congr_obj (hm j.down) x)
        (fun x y f ↦ funext fun j ↦ ?_)
      have h1 := pi_eqToHom_apply
        (funext fun k : ULift.{u + 1} (Fin n) ↦ Functor.congr_obj (hm k.down) x) j
      have h2 := pi_eqToHom_apply
        (funext fun k : ULift.{u + 1} (Fin n) ↦ Functor.congr_obj (hm k.down) y).symm j
      change m.map f j =
        (eqToHom (funext fun k : ULift.{u + 1} (Fin n) ↦ Functor.congr_obj (hm k.down) x) :
            m.obj x ⟶ _) j ≫
          (s.proj j.down).map f ≫
          (eqToHom (funext fun k : ULift.{u + 1} (Fin n) ↦ Functor.congr_obj (hm k.down) y).symm :
            _ ⟶ m.obj y) j
      rw [h1, h2]
      exact Functor.congr_hom (hm j.down) f)

/-- Canonical isomorphism `FolkCat.of (∀ i : ULift (Fin n), (Y i.down).Carrier) ≅ ∏ᶜ Y`. -/
def folkPiULiftIso {n : ℕ} (Y : Fin n → FolkCat.{u + 1}) :
    FolkCat.of (∀ i : ULift.{u + 1} (Fin n), (Y i.down).Carrier) ≅ ∏ᶜ Y :=
  IsLimit.conePointUniqueUpToIso (folkPiULiftIsLimit Y) (limit.isLimit _)

theorem folkPiULiftIso_hom_π {n : ℕ} (Y : Fin n → FolkCat.{u + 1}) (i : Fin n) :
    (folkPiULiftIso Y).hom ≫ Pi.π Y i =
      CategoryTheory.Pi.eval (fun j : ULift.{u + 1} (Fin n) ↦ (Y j.down).Carrier) ⟨i⟩ :=
  IsLimit.conePointUniqueUpToIso_hom_comp (folkPiULiftIsLimit Y) (limit.isLimit _) ⟨i⟩

/-- Explicit coproduct cofan for a `Fin n`-indexed family in `FolkCat.{u + 1}` with `ULift` index,
matching `Incoming.Fan`'s `SumX`. -/
def folkSigmaULiftCofan {n : ℕ} (X : Fin n → FolkCat.{u + 1}) : Cofan X :=
  Cofan.mk (FolkCat.of (Σ i : ULift.{u + 1} (Fin n), (X i.down).Carrier))
    (fun i ↦ CategoryTheory.Sigma.incl (C := fun j : ULift.{u + 1} (Fin n) ↦ (X j.down).Carrier) ⟨i⟩)

/-- `folkSigmaULiftCofan X` is a colimiting cofan in `FolkCat.{u + 1}`. -/
def folkSigmaULiftIsColimit {n : ℕ} (X : Fin n → FolkCat.{u + 1}) :
    IsColimit (folkSigmaULiftCofan X) :=
  Cofan.IsColimit.mk _
    (fun s ↦ CategoryTheory.Sigma.desc (fun j : ULift.{u + 1} (Fin n) ↦ s.inj j.down))
    (fun _ _ ↦ rfl)
    (fun s m hm ↦ by
      refine CategoryTheory.Functor.ext
        (fun ⟨j, x⟩ ↦ Functor.congr_obj (hm j.down) x)
        (fun ⟨j₁, x⟩ ⟨j₂, y⟩ f ↦ ?_)
      rcases f with ⟨f⟩
      exact Functor.congr_hom (hm j₁.down) f)

/-- Canonical isomorphism `FolkCat.of (Σ i : ULift (Fin n), (X i.down).Carrier) ≅ ∐ X`. -/
def folkSigmaULiftIso {n : ℕ} (X : Fin n → FolkCat.{u + 1}) :
    FolkCat.of (Σ i : ULift.{u + 1} (Fin n), (X i.down).Carrier) ≅ ∐ X :=
  IsColimit.coconePointUniqueUpToIso (folkSigmaULiftIsColimit X) (colimit.isColimit _)

theorem folkSigmaULiftIso_ι_inv {n : ℕ} (X : Fin n → FolkCat.{u + 1}) (i : Fin n) :
    Limits.Sigma.ι X i ≫ (folkSigmaULiftIso X).inv =
      CategoryTheory.Sigma.incl (C := fun j : ULift.{u + 1} (Fin n) ↦ (X j.down).Carrier) ⟨i⟩ :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (folkSigmaULiftIsColimit X) (colimit.isColimit _) ⟨i⟩

private theorem closureChunk_isThin {X : FolkCat.{u + 1}} (hX : closureChunk.{u} X) :
    Quiver.IsThin X.Carrier := by
  obtain ⟨idx, rfl⟩ := hX
  exact (closureObj.{u} idx).thin

private theorem core_functor_isThin {X Y : Type (u + 1)} [SmallCategory X] [SmallCategory Y]
    [Quiver.IsThin Y] : Quiver.IsThin (Core (X ⥤ Y)) := fun _ _ ↦
  ⟨fun _ _ ↦ Core.hom_ext (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))⟩

private theorem nerveMap_whiskerRight_const_map {X Y Z : FolkCat.{u}} (f : Y ⟶ Z)
    (A : X ⟶ Y) (m : SimplexCategoryᵒᵖ) {j₁ j₂ : Fin (m.unop.len + 1)} (h : j₁ ⟶ j₂) :
    ((nerveMap ((CategoryTheory.Functor.whiskeringRight X.Carrier Y.Carrier Z.Carrier).obj f).core).app m
      ((CategoryTheory.Functor.const _).obj ⟨A⟩)).map h = 𝟙 _ := by
  apply Core.hom_ext; apply NatTrans.ext; funext x
  exact f.map_id (A.obj x)

private theorem nerveMap_whiskerLeft_const_map {X Y Z : FolkCat.{u}} (f : X ⟶ Y)
    (B : Y ⟶ Z) (m : SimplexCategoryᵒᵖ) {j₁ j₂ : Fin (m.unop.len + 1)} (h : j₁ ⟶ j₂) :
    ((nerveMap ((CategoryTheory.Functor.whiskeringLeft X.Carrier Y.Carrier Z.Carrier).obj f).core).app m
      ((CategoryTheory.Functor.const _).obj ⟨B⟩)).map h = 𝟙 _ := by
  apply Core.hom_ext; apply NatTrans.ext; funext _
  rfl

private theorem folk_eqToIso_hom_conj {A : FolkCat.{u + 1}} {A' : ChunkObj.{u}}
    (hA : A = FolkCat.of A'.Carrier) {actA : A.Carrier ⥤ A.Carrier} :
    actA ⋙ (eqToIso hA).hom =
      (eqToIso hA).hom ⋙ ((eqToIso hA).inv ⋙ actA ⋙ (eqToIso hA).hom) := by
  subst hA; rfl

private theorem folk_eqToIso_inv_conj {A : FolkCat.{u + 1}} {A' : ChunkObj.{u}}
    (hA : A = FolkCat.of A'.Carrier) {actA : A.Carrier ⥤ A.Carrier} :
    ((eqToIso hA).inv ⋙ actA ⋙ (eqToIso hA).hom) ⋙ (eqToIso hA).inv =
      (eqToIso hA).inv ⋙ actA := by
  subst hA; rfl

private theorem folk_eqToIso_inv_comm {A B : FolkCat.{u + 1}} {A' : ChunkObj.{u}}
    (hA : A = FolkCat.of A'.Carrier) {actA : A.Carrier ⥤ A.Carrier} {actB : B.Carrier ⥤ B.Carrier}
    {f : A.Carrier ⥤ B.Carrier} (h : actA ⋙ f = f ⋙ actB) :
    ((eqToIso hA).inv ⋙ actA ⋙ (eqToIso hA).hom) ⋙ ((eqToIso hA).inv ⋙ f) =
      ((eqToIso hA).inv ⋙ f) ⋙ actB := by
  subst hA; exact h

/-- Build an ambient `OutgoingSpec` from a `FanShape n` family in `closureChunk.{u}`. -/
private def ambientOutSpec {n : ℕ} (D : Families closureChunk.{u} (FanShape n)) :
    OutgoingSpec (closureObj.{u}) where
  k := n
  center := (D.property WithInitial.star).choose
  branch i := (D.property (WithInitial.of (Discrete.mk i.down))).choose
  F i := (eqToIso (D.property WithInitial.star).choose_spec).inv ⋙
    D.obj.map (WithInitial.homTo (Discrete.mk i.down)) ⋙
    (eqToIso (D.property (WithInitial.of (Discrete.mk i.down))).choose_spec).hom
  A := 𝟭 _
  B _ := 𝟭 _
  aa := rfl
  bb _ := rfl
  comm _ := rfl

private theorem ambientOutSpec_mid_mem {n : ℕ} (D : Families closureChunk.{u} (FanShape n)) :
    closureChunk.{u} (FolkCat.of ((ambientOutSpec D).toFan.output.Z smallArities.{u})) := by
  obtain ⟨idx, hidx⟩ := closure_outgoing (ambientOutSpec D)
  exact ⟨idx, congrArg (fun C : ChunkObj.{u} ↦ FolkCat.of C.Carrier) hidx.symm⟩

private def ambientOutToMaps {n : ℕ} (D E : Families closureChunk.{u} (FanShape n)) :
    (D ⟶[SSet.{u + 1}] E) ⟶
      nerve (Outgoing.Fan.Maps (ambientOutSpec D).toFan (ambientOutSpec E).toFan) where
  app m := ↾fun x ↦
    let sApex : ComposableArrows (Core ((D.obj.obj WithInitial.star).Carrier ⥤
        (E.obj.obj WithInitial.star).Carrier)) m.unop.len :=
      (enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star).app m x
    let sTgt (i : Fin n) : ComposableArrows (Core ((D.obj.obj (WithInitial.of (Discrete.mk i))).Carrier ⥤
        (E.obj.obj (WithInitial.of (Discrete.mk i))).Carrier)) m.unop.len :=
      (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i))).app m x
    let hAD := (D.property WithInitial.star).choose_spec
    let hAE := (E.property WithInitial.star).choose_spec
    let hTD (i : Fin n) := (D.property (WithInitial.of (Discrete.mk i))).choose_spec
    let hTE (i : Fin n) := (E.property (WithInitial.of (Discrete.mk i))).choose_spec
    { obj j :=
        { S := (eqToIso hAD).inv ⋙ (sApex.obj j).of ⋙ (eqToIso hAE).hom
          T i := (eqToIso (hTD i.down)).inv ⋙ (sTgt i.down |>.obj j).of ⋙
            (eqToIso (hTE i.down)).hom
          square i := by
            have hcond : enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star ≫
                eHomWhiskerLeft SSet.{u + 1} _ (E.obj.map (WithInitial.homTo (Discrete.mk i.down))) =
              enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i.down)) ≫
                eHomWhiskerRight SSet.{u + 1} (D.obj.map (WithInitial.homTo (Discrete.mk i.down))) _ :=
              enrichedHom_condition' SSet.{u + 1} D.obj E.obj (WithInitial.homTo (Discrete.mk i.down))
            rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap] at hcond
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcond m) x
            have hj : (sApex.obj j).of ⋙ E.obj.map (WithInitial.homTo (Discrete.mk i.down)) =
                D.obj.map (WithInitial.homTo (Discrete.mk i.down)) ⋙ (sTgt i.down |>.obj j).of :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq hAD (hTD i.down) hAE (hTE i.down) hj.symm
          source := rfl
          target _ := rfl }
      map {j₁ j₂} h :=
        (Functor.isoWhiskerLeft (eqToIso hAD).inv
            (Functor.isoWhiskerRight (sApex.map h).iso (eqToIso hAE).hom),
          fun i ↦ Functor.isoWhiskerLeft (eqToIso (hTD i.down)).inv
            (Functor.isoWhiskerRight ((sTgt i.down).map h).iso (eqToIso (hTE i.down)).hom))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality m₁ m₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Outgoing.Fan.Maps.ext
    · let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ := enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦ (eqToIso (D.property WithInitial.star).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property WithInitial.star).choose_spec).hom) hj
    · funext i
      let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ :=
        enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i.down))
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦
        (eqToIso (D.property (WithInitial.of (Discrete.mk i.down))).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property (WithInitial.of (Discrete.mk i.down))).choose_spec).hom) hj

/-- Build an ambient `IncomingSpec` from a `CofanShape n` family in `closureChunk.{u}`. -/
private def ambientInSpec {n : ℕ} (D : Families closureChunk.{u} (CofanShape n)) :
    IncomingSpec (closureObj.{u}) where
  k := n
  center := (D.property WithTerminal.star).choose
  branch i := (D.property (WithTerminal.of (Discrete.mk i.down))).choose
  F i := (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down))).choose_spec).inv ⋙
    D.obj.map (WithTerminal.homFrom (Discrete.mk i.down)) ⋙
    (eqToIso (D.property WithTerminal.star).choose_spec).hom
  A _ := 𝟭 _
  B := 𝟭 _
  aa _ := rfl
  bb := rfl
  comm _ := rfl

private theorem ambientInSpec_mid_mem {n : ℕ} (D : Families closureChunk.{u} (CofanShape n)) :
    closureChunk.{u} (FolkCat.of ((ambientInSpec D).toFan.input.Z smallArities.{u})) := by
  obtain ⟨idx, hidx⟩ := closure_incoming (ambientInSpec D)
  exact ⟨idx, congrArg (fun C : ChunkObj.{u} ↦ FolkCat.of C.Carrier) hidx.symm⟩

private def ambientInToMaps {n : ℕ} (D E : Families closureChunk.{u} (CofanShape n)) :
    (D ⟶[SSet.{u + 1}] E) ⟶
      nerve (Incoming.Fan.Maps (ambientInSpec D).toFan (ambientInSpec E).toFan) where
  app m := ↾fun x ↦
    let sApex : ComposableArrows (Core ((D.obj.obj WithTerminal.star).Carrier ⥤
        (E.obj.obj WithTerminal.star).Carrier)) m.unop.len :=
      (enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star).app m x
    let sSrc (i : Fin n) : ComposableArrows (Core ((D.obj.obj (WithTerminal.of (Discrete.mk i))).Carrier ⥤
        (E.obj.obj (WithTerminal.of (Discrete.mk i))).Carrier)) m.unop.len :=
      (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i))).app m x
    let hAD := (D.property WithTerminal.star).choose_spec
    let hAE := (E.property WithTerminal.star).choose_spec
    let hSD (i : Fin n) := (D.property (WithTerminal.of (Discrete.mk i))).choose_spec
    let hSE (i : Fin n) := (E.property (WithTerminal.of (Discrete.mk i))).choose_spec
    { obj j :=
        { S i := (eqToIso (hSD i.down)).inv ⋙ (sSrc i.down |>.obj j).of ⋙
            (eqToIso (hSE i.down)).hom
          T := (eqToIso hAD).inv ⋙ (sApex.obj j).of ⋙ (eqToIso hAE).hom
          square i := by
            have hcond : enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i.down)) ≫
                eHomWhiskerLeft SSet.{u + 1} _ (E.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) =
              enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star ≫
                eHomWhiskerRight SSet.{u + 1} (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) _ :=
              enrichedHom_condition' SSet.{u + 1} D.obj E.obj (WithTerminal.homFrom (Discrete.mk i.down))
            rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap] at hcond
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcond m) x
            have hj : (sSrc i.down |>.obj j).of ⋙ E.obj.map (WithTerminal.homFrom (Discrete.mk i.down)) =
                D.obj.map (WithTerminal.homFrom (Discrete.mk i.down)) ⋙ (sApex.obj j).of :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq (hSD i.down) hAD (hSE i.down) hAE hj.symm
          source _ := rfl
          target := rfl }
      map {j₁ j₂} h :=
        (fun i ↦ Functor.isoWhiskerLeft (eqToIso (hSD i.down)).inv
            (Functor.isoWhiskerRight ((sSrc i.down).map h).iso (eqToIso (hSE i.down)).hom),
          Functor.isoWhiskerLeft (eqToIso hAD).inv
            (Functor.isoWhiskerRight (sApex.map h).iso (eqToIso hAE).hom))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality m₁ m₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Incoming.Fan.Maps.ext
    · funext i
      let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ :=
        enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i.down))
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦
        (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down))).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property (WithTerminal.of (Discrete.mk i.down))).choose_spec).hom) hj
    · let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ := enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦ (eqToIso (D.property WithTerminal.star).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property WithTerminal.star).choose_spec).hom) hj

/-- **`closureChunk.{u}` is a genuine `SSet`-enriched chunk of `FolkCat.{u + 1}`**
(discharging the ambient `IsChunk` gap of `docs/ledger.csv` row `A.3.4.14`). -/
theorem isChunk_closureChunk : EnrichedChunk.IsChunk SSet.{u + 1} closureChunk.{u} where
  fan n := by
    let mid : EnrichedFunctor SSet.{u + 1} (Families closureChunk.{u} (FanShape n)) FolkCat.{u + 1} :=
      { obj D := FolkCat.of ((ambientOutSpec D).toFan.output.Z smallArities.{u})
        map D E := ambientOutToMaps D E ≫
          Outgoing.Fan.onNerve (ambientOutSpec D).toFan (ambientOutSpec E).toFan smallArities.{u}
        map_id D := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
          have hto : (ambientOutToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit) =
              (CategoryTheory.Functor.const _).obj
                (Outgoing.Fan.Maps.unit (ambientOutSpec D).toFan) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Outgoing.Fan.Maps.ext
            · have hid : eId SSet.{u + 1} D ≫ enrichedHomπ SSet.{u + 1} D.obj D.obj WithInitial.star =
                  eId SSet.{u + 1} (D.obj.obj WithInitial.star) :=
                enrichedId_π SSet.{u + 1} D.obj WithInitial.star
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property WithInitial.star).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · funext i
              have hid : eId SSet.{u + 1} D ≫
                    enrichedHomπ SSet.{u + 1} D.obj D.obj (WithInitial.of (Discrete.mk i.down)) =
                  eId SSet.{u + 1} (D.obj.obj (WithInitial.of (Discrete.mk i.down))) :=
                enrichedId_π SSet.{u + 1} D.obj (WithInitial.of (Discrete.mk i.down))
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property (WithInitial.of (Discrete.mk i.down))).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Outgoing.Fan.onNerve _ _ smallArities.{u}).app m
            ((ambientOutToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit)) = _
          rw [hto, Outgoing.Fan.onNerve_unit]
          rfl
        map_comp D E F := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro xy
          have hto : (ambientOutToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy) =
              (nerveMap (Outgoing.Fan.pasting (ambientOutSpec D).toFan
                (ambientOutSpec E).toFan (ambientOutSpec F).toFan)).app m
                (((ambientOutToMaps D E).app m xy.1).prod' ((ambientOutToMaps E F).app m xy.2)) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Outgoing.Fan.Maps.ext
            · have hcmp : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj WithInitial.star =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj WithInitial.star) ≫
                    eComp SSet.{u + 1} (D.obj.obj WithInitial.star)
                      (E.obj.obj WithInitial.star) (F.obj.obj WithInitial.star) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj WithInitial.star
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp (D.property WithInitial.star).choose_spec
                (E.property WithInitial.star).choose_spec (F.property WithInitial.star).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · funext i
              have hcmp : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj (WithInitial.of (Discrete.mk i.down)) =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i.down)) ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj (WithInitial.of (Discrete.mk i.down))) ≫
                    eComp SSet.{u + 1} (D.obj.obj (WithInitial.of (Discrete.mk i.down)))
                      (E.obj.obj (WithInitial.of (Discrete.mk i.down)))
                      (F.obj.obj (WithInitial.of (Discrete.mk i.down))) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj (WithInitial.of (Discrete.mk i.down))
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp
                (D.property (WithInitial.of (Discrete.mk i.down))).choose_spec
                (E.property (WithInitial.of (Discrete.mk i.down))).choose_spec
                (F.property (WithInitial.of (Discrete.mk i.down))).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Outgoing.Fan.onNerve _ _ smallArities.{u}).app m
            ((ambientOutToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy)) = _
          rw [hto, ← Outgoing.Fan.onNerve_comp]
          rfl }
    let leftLeg : Leg SSet.{u + 1} (EnrichedChunk.evaluation SSet.{u + 1} closureChunk.{u} WithInitial.star) mid :=
      mkLeg (fun D ↦ (eqToIso (D.property WithInitial.star).choose_spec).hom ≫
          (ambientOutSpec D).toFan.output.incl smallArities.{u})
        (fun D E ↦ by
          rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
          have hlegs := (Outgoing.Fan.onNerve_legs (ambientOutSpec D).toFan (ambientOutSpec E).toFan
            smallArities.{u}).1
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
          have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
            ((ambientOutToMaps D E).app m x)
          let _ : Quiver.IsThin (mid.obj E).Carrier := closureChunk_isThin (ambientOutSpec_mid_mem E)
          let _ := core_functor_isThin (X := (D.obj.obj WithInitial.star).Carrier) (Y := (mid.obj E).Carrier)
          refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply congrArg Core.mk
          exact folk_conj_left (D.property WithInitial.star).choose_spec
            (E.property WithInitial.star).choose_spec
            (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    let rightLeg (i : Fin n) :
        Leg SSet.{u + 1} mid (EnrichedChunk.evaluation SSet.{u + 1} closureChunk.{u} (WithInitial.of (Discrete.mk i))) :=
      mkLeg (fun D ↦ (ambientOutSpec D).toFan.leg smallArities.{u} ⟨i⟩ ≫
          (eqToIso (D.property (WithInitial.of (Discrete.mk i))).choose_spec).inv)
        (fun D E ↦ by
          rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
          have hlegs := (Outgoing.Fan.onNerve_legs (ambientOutSpec D).toFan (ambientOutSpec E).toFan
            smallArities.{u}).2 ⟨i⟩
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
          have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
            ((ambientOutToMaps D E).app m x)
          let _ : Quiver.IsThin (E.obj.obj (WithInitial.of (Discrete.mk i))).Carrier :=
            closureChunk_isThin (E.property (WithInitial.of (Discrete.mk i)))
          let _ := core_functor_isThin (X := (mid.obj D).Carrier)
            (Y := (E.obj.obj (WithInitial.of (Discrete.mk i))).Carrier)
          refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply congrArg Core.mk
          exact folk_conj_right (D.property (WithInitial.of (Discrete.mk i))).choose_spec
            (E.property (WithInitial.of (Discrete.mk i))).choose_spec
            (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    refine ⟨{
      middle := mid
      middle_mem := ambientOutSpec_mid_mem
      left := leftLeg
      right := rightLeg
      factors D i := by
        rw [mkLeg_component, mkLeg_component]
        exact folk_conj_factor (D.property WithInitial.star).choose_spec
          (D.property (WithInitial.of (Discrete.mk i))).choose_spec
          (((ambientOutSpec D).toFan.factors smallArities.{u}).1 ⟨i⟩)
      trivialCofibration D := by
        rw [mkLeg_component]
        exact ((trivialCofibrations FolkCat.{u + 1}).cancel_left_of_respectsIso _ _).2
          (outgoingFan_in_folkModelClasses (ambientOutSpec D).toFan (ambientOutSpec D).toFan
            smallArities.{u}).1
      fibration D := by
        let tgt : Fin n → FolkCat.{u + 1} :=
          fun i ↦ (EnrichedChunk.evaluation SSet.{u + 1} closureChunk.{u}
            (WithInitial.of (Discrete.mk i))).obj D
        let gIso : FolkCat.of (ambientOutSpec D).toFan.output.Y ⟶ ∏ᶜ tgt :=
          (folkPiULiftIso (fun i ↦ FolkCat.of
            (closureObj (D.property (WithInitial.of (Discrete.mk i))).choose).Carrier)).hom ≫
          Limits.Pi.map (fun i ↦
            (eqToIso (D.property (WithInitial.of (Discrete.mk i))).choose_spec).inv)
        let projF : mid.obj D ⟶ FolkCat.of (ambientOutSpec D).toFan.output.Y :=
          (ambientOutSpec D).toFan.output.proj smallArities.{u}
        have hPi : Pi.lift (fun i : Fin n ↦ (rightLeg i).component SSet.{u + 1} D) =
            projF ≫ gIso := by
          apply Pi.hom_ext; intro i
          rw [Pi.lift_comp_π, mkLeg_component, Category.assoc]
          dsimp only [gIso]
          rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc ((folkPiULiftIso _).hom),
            folkPiULiftIso_hom_π]
          rfl
        rw [hPi]
        have _ : IsIso gIso := inferInstance
        have hProj : fibrations FolkCat.{u + 1} projF :=
          ((ambientOutSpec D).toFan.factors smallArities.{u}).2.2.2
        exact fun {k l} e ↦
          ((fibrations FolkCat.{u + 1}).cancel_right_of_respectsIso projF gIso).2 hProj e }⟩
  cofan n := by
    let mid : EnrichedFunctor SSet.{u + 1} (Families closureChunk.{u} (CofanShape n)) FolkCat.{u + 1} :=
      { obj D := FolkCat.of ((ambientInSpec D).toFan.input.Z smallArities.{u})
        map D E := ambientInToMaps D E ≫
          Incoming.Fan.onNerve (ambientInSpec D).toFan (ambientInSpec E).toFan smallArities.{u}
        map_id D := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
          have hto : (ambientInToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit) =
              (CategoryTheory.Functor.const _).obj
                (Incoming.Fan.Maps.unit (ambientInSpec D).toFan) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Incoming.Fan.Maps.ext
            · funext i
              have hid : eId SSet.{u + 1} D ≫
                    enrichedHomπ SSet.{u + 1} D.obj D.obj (WithTerminal.of (Discrete.mk i.down)) =
                  eId SSet.{u + 1} (D.obj.obj (WithTerminal.of (Discrete.mk i.down))) :=
                enrichedId_π SSet.{u + 1} D.obj (WithTerminal.of (Discrete.mk i.down))
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property (WithTerminal.of (Discrete.mk i.down))).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · have hid : eId SSet.{u + 1} D ≫ enrichedHomπ SSet.{u + 1} D.obj D.obj WithTerminal.star =
                  eId SSet.{u + 1} (D.obj.obj WithTerminal.star) :=
                enrichedId_π SSet.{u + 1} D.obj WithTerminal.star
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property WithTerminal.star).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Incoming.Fan.onNerve _ _ smallArities.{u}).app m
            ((ambientInToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit)) = _
          rw [hto, Incoming.Fan.onNerve_unit]
          rfl
        map_comp D E F := by
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro xy
          have hto : (ambientInToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy) =
              (nerveMap (Incoming.Fan.pasting (ambientInSpec D).toFan
                (ambientInSpec E).toFan (ambientInSpec F).toFan)).app m
                (((ambientInToMaps D E).app m xy.1).prod' ((ambientInToMaps E F).app m xy.2)) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Incoming.Fan.Maps.ext
            · funext i
              have hcmp : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj (WithTerminal.of (Discrete.mk i.down)) =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i.down)) ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj (WithTerminal.of (Discrete.mk i.down))) ≫
                    eComp SSet.{u + 1} (D.obj.obj (WithTerminal.of (Discrete.mk i.down)))
                      (E.obj.obj (WithTerminal.of (Discrete.mk i.down)))
                      (F.obj.obj (WithTerminal.of (Discrete.mk i.down))) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj (WithTerminal.of (Discrete.mk i.down))
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp
                (D.property (WithTerminal.of (Discrete.mk i.down))).choose_spec
                (E.property (WithTerminal.of (Discrete.mk i.down))).choose_spec
                (F.property (WithTerminal.of (Discrete.mk i.down))).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · have hcmp : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj WithTerminal.star =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj WithTerminal.star) ≫
                    eComp SSet.{u + 1} (D.obj.obj WithTerminal.star)
                      (E.obj.obj WithTerminal.star) (F.obj.obj WithTerminal.star) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj WithTerminal.star
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp (D.property WithTerminal.star).choose_spec
                (E.property WithTerminal.star).choose_spec (F.property WithTerminal.star).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Incoming.Fan.onNerve _ _ smallArities.{u}).app m
            ((ambientInToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy)) = _
          rw [hto, ← Incoming.Fan.onNerve_comp]
          rfl }
    let leftLeg (i : Fin n) :
        Leg SSet.{u + 1} (EnrichedChunk.evaluation SSet.{u + 1} closureChunk.{u} (WithTerminal.of (Discrete.mk i))) mid :=
      mkLeg (fun D ↦ (eqToIso (D.property (WithTerminal.of (Discrete.mk i))).choose_spec).hom ≫
          (ambientInSpec D).toFan.leg smallArities.{u} ⟨i⟩)
        (fun D E ↦ by
          rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
          have hlegs := (Incoming.Fan.onNerve_legs (ambientInSpec D).toFan (ambientInSpec E).toFan
            smallArities.{u}).1 ⟨i⟩
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
          have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
            ((ambientInToMaps D E).app m x)
          let _ : Quiver.IsThin (mid.obj E).Carrier := closureChunk_isThin (ambientInSpec_mid_mem E)
          let _ := core_functor_isThin
            (X := (D.obj.obj (WithTerminal.of (Discrete.mk i))).Carrier) (Y := (mid.obj E).Carrier)
          refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply congrArg Core.mk
          exact folk_conj_left (D.property (WithTerminal.of (Discrete.mk i))).choose_spec
            (E.property (WithTerminal.of (Discrete.mk i))).choose_spec
            (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    let rightLeg : Leg SSet.{u + 1} mid (EnrichedChunk.evaluation SSet.{u + 1} closureChunk.{u} WithTerminal.star) :=
      mkLeg (fun D ↦ (ambientInSpec D).toFan.input.proj smallArities.{u} ≫
          (eqToIso (D.property WithTerminal.star).choose_spec).inv)
        (fun D E ↦ by
          rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
          have hlegs := (Incoming.Fan.onNerve_legs (ambientInSpec D).toFan (ambientInSpec E).toFan
            smallArities.{u}).2
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
          have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
            ((ambientInToMaps D E).app m x)
          let _ : Quiver.IsThin (E.obj.obj WithTerminal.star).Carrier :=
            closureChunk_isThin (E.property WithTerminal.star)
          let _ := core_functor_isThin (X := (mid.obj D).Carrier)
            (Y := (E.obj.obj WithTerminal.star).Carrier)
          refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply congrArg Core.mk
          exact folk_conj_right (D.property WithTerminal.star).choose_spec
            (E.property WithTerminal.star).choose_spec
            (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    refine ⟨{
      middle := mid
      middle_mem := ambientInSpec_mid_mem
      left := leftLeg
      right := rightLeg
      factors D i := by
        rw [mkLeg_component, mkLeg_component]
        exact folk_conj_factor (D.property (WithTerminal.of (Discrete.mk i))).choose_spec
          (D.property WithTerminal.star).choose_spec
          (((ambientInSpec D).toFan.factors smallArities.{u}).1 ⟨i⟩)
      cofibration D := by
        let src : Fin n → FolkCat.{u + 1} :=
          fun i ↦ (EnrichedChunk.evaluation SSet.{u + 1} closureChunk.{u}
            (WithTerminal.of (Discrete.mk i))).obj D
        let fIso : (∐ src) ⟶ FolkCat.of (ambientInSpec D).toFan.input.X :=
          Limits.Sigma.map (fun i ↦
              (eqToIso (D.property (WithTerminal.of (Discrete.mk i))).choose_spec).hom) ≫
            (folkSigmaULiftIso (fun i ↦ FolkCat.of
              (closureObj (D.property (WithTerminal.of (Discrete.mk i))).choose).Carrier)).inv
        let inclF : FolkCat.of (ambientInSpec D).toFan.input.X ⟶ mid.obj D :=
          (ambientInSpec D).toFan.input.incl smallArities.{u}
        have hSig : Limits.Sigma.desc (fun i : Fin n ↦ (leftLeg i).component SSet.{u + 1} D) =
            fIso ≫ inclF := by
          apply Limits.Sigma.hom_ext; intro i
          rw [Limits.Sigma.ι_comp_desc, mkLeg_component]
          dsimp only [fIso]
          rw [← Category.assoc, ← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Category.assoc,
            ← Category.assoc (Limits.Sigma.ι _ i), folkSigmaULiftIso_ι_inv]
          rfl
        rw [hSig]
        have _ : IsIso fIso := inferInstance
        have hIncl : cofibrations FolkCat.{u + 1} inclF :=
          ((ambientInSpec D).toFan.factors smallArities.{u}).2.1
        exact ((cofibrations FolkCat.{u + 1}).cancel_left_of_respectsIso fIso inclF).2 hIncl
      trivialFibration D := by
        rw [mkLeg_component]
        exact ((trivialFibrations FolkCat.{u + 1}).cancel_right_of_respectsIso _ _).2
          (incomingFan_in_folkModelClasses (ambientInSpec D).toFan (ambientInSpec D).toFan
            smallArities.{u}).2.1 }⟩

/-- The projective model structure on `FolkCat.{u + 1}^{discreteBC₂.{u}}`, supplied by
`exists_projectiveModel` from `isExcellentModelCategory_kan`, `folk_isCombinatorialModelCategory`,
and `folk_isEnrichedModelCategory`. -/
@[instance_reducible] def folkBC₂Model :
    ModelCategory (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}) :=
  (exists_projectiveModel isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    discreteBC₂.{u}).choose

attribute [local instance] folkBC₂Model

theorem folkBC₂_isProjectiveModel :
    IsProjectiveModel SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} :=
  (exists_projectiveModel isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    discreteBC₂.{u}).choose_spec

/-- The projective model structure on `FolkCat.{u + 1}^{point.{u + 1} SSet.{u + 1}}`. -/
@[instance_reducible] def folkPointModel :
    ModelCategory (EnrichedFunctorCategory SSet.{u + 1}
      (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1}) :=
  (exists_projectiveModel isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    (point.{u + 1} SSet.{u + 1})).choose

attribute [local instance] folkPointModel

theorem folkPoint_isProjectiveModel :
    IsProjectiveModel SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1} :=
  (exists_projectiveModel isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    (point.{u + 1} SSet.{u + 1})).choose_spec

private theorem bc₂Diagram_map_app
    (D : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1})
    (m : SimplexCategoryᵒᵖ) (b : Bool) :
    (D.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up b) =
      (CategoryTheory.Functor.const _).obj
        ⟨if b then (bc₂EnrichedDiagramEquiv D).A
          else 𝟭 (D.toEnrichedFunctor.obj PUnit.unit).Carrier⟩ := by
  have aux : ∀ S : StrictC₂Cat.{u + 1},
      ((bc₂EnrichedDiagramEquiv.symm S).toEnrichedFunctor.map PUnit.unit PUnit.unit).app m
          (ULift.up b) =
        (CategoryTheory.Functor.const _).obj
          ⟨if b then (bc₂EnrichedDiagramEquiv (bc₂EnrichedDiagramEquiv.symm S)).A
            else 𝟭 ((bc₂EnrichedDiagramEquiv.symm S).toEnrichedFunctor.obj PUnit.unit).Carrier⟩ := by
    rintro ⟨X, A, aa⟩; cases b <;> rfl
  have h := aux (bc₂EnrichedDiagramEquiv D)
  rwa [bc₂EnrichedDiagramEquiv.symm_apply_apply] at h

private theorem eComp_const_left_eq_whiskerLeft {X Y : FolkCat.{u + 1}}
    (A : X.Carrier ⥤ X.Carrier) (m : SimplexCategoryᵒᵖ)
    (s : (X ⟶[SSet.{u + 1}] Y).obj m) :
    (eComp SSet.{u + 1} X X Y).app m ((CategoryTheory.Functor.const _).obj ⟨A⟩, s) =
      (nerveMap ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj A).core).app m s := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun j₁ j₂ h ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext z
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (NatTrans.hcomp (NatTrans.id A) (s.map h).iso.hom).app z = (s.map h).iso.hom.app (A.obj z)
  rw [NatTrans.hcomp_app]; simp

private theorem eComp_const_right_eq_whiskerRight {X Y : FolkCat.{u + 1}}
    (B : Y.Carrier ⥤ Y.Carrier) (m : SimplexCategoryᵒᵖ)
    (s : (X ⟶[SSet.{u + 1}] Y).obj m) :
    (eComp SSet.{u + 1} X Y Y).app m (s, (CategoryTheory.Functor.const _).obj ⟨B⟩) =
      (nerveMap ((CategoryTheory.Functor.whiskeringRight _ _ _).obj B).core).app m s := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun j₁ j₂ h ↦ ?_)
  apply Core.hom_ext; apply NatTrans.ext; funext z
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (NatTrans.hcomp (s.map h).iso.hom (NatTrans.id B)).app z = B.map ((s.map h).iso.hom.app z)
  rw [NatTrans.hcomp_app]; simp

/-- Characterizing strict `C₂`-equivariance of simplicial maps into `diagramEnrichedHom` over
`discreteBC₂.{u}`: forward direction. -/
theorem bc₂DiagramHom_equivariant {D E : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u}
    FolkCat.{u + 1}} {K : SSet.{u + 1}} (f : K ⟶ (D ⟶[SSet.{u + 1}] E)) :
    (f ≫ diagramEnrichedHomProjection D.toEnrichedFunctor E.toEnrichedFunctor PUnit.unit) ≫
        nerveMap ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj
          (bc₂EnrichedDiagramEquiv D).A).core =
      (f ≫ diagramEnrichedHomProjection D.toEnrichedFunctor E.toEnrichedFunctor PUnit.unit) ≫
        nerveMap ((CategoryTheory.Functor.whiskeringRight _ _ _).obj
          (bc₂EnrichedDiagramEquiv E).A).core := by
  have hnat := (diagramEnrichedHomEquiv D.toEnrichedFunctor E.toEnrichedFunctor K f).naturality
    PUnit.unit PUnit.unit
  rw [diagramEnrichedHomEquiv_app] at hnat
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro k
  let pt : discreteBC₂.{u} := PUnit.unit
  have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hnat m)
    ((k, ULift.up true) : (K ⊗ (pt ⟶[SSet.{u + 1}] pt)).obj m)
  change ((eComp SSet.{u + 1} (D.toEnrichedFunctor.obj PUnit.unit)
      (D.toEnrichedFunctor.obj PUnit.unit) (E.toEnrichedFunctor.obj PUnit.unit)).app m
      ((D.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up true),
        (f ≫ diagramEnrichedHomProjection D.toEnrichedFunctor E.toEnrichedFunctor PUnit.unit).app m k)) =
    ((eComp SSet.{u + 1} (D.toEnrichedFunctor.obj PUnit.unit)
      (E.toEnrichedFunctor.obj PUnit.unit) (E.toEnrichedFunctor.obj PUnit.unit)).app m
      ((f ≫ diagramEnrichedHomProjection D.toEnrichedFunctor E.toEnrichedFunctor PUnit.unit).app m k,
        (E.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up true))) at hm
  rw [bc₂Diagram_map_app D m true, bc₂Diagram_map_app E m true] at hm
  simp only [↓reduceIte, eComp_const_left_eq_whiskerLeft, eComp_const_right_eq_whiskerRight] at hm
  exact hm

/-- Characterizing strict `C₂`-equivariance of simplicial maps into `diagramEnrichedHom` over
`discreteBC₂.{u}`: lifting direction. -/
def bc₂DiagramHomLift {D E : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}}
    {K : SSet.{u + 1}}
    (g : K ⟶ (D.toEnrichedFunctor.obj PUnit.unit ⟶[SSet.{u + 1}] E.toEnrichedFunctor.obj PUnit.unit))
    (hg : g ≫ nerveMap ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj
        (bc₂EnrichedDiagramEquiv D).A).core =
      g ≫ nerveMap ((CategoryTheory.Functor.whiskeringRight _ _ _).obj
        (bc₂EnrichedDiagramEquiv E).A).core) :
    K ⟶ (D ⟶[SSet.{u + 1}] E) :=
  (diagramEnrichedHomEquiv D.toEnrichedFunctor E.toEnrichedFunctor K).symm
    ⟨fun x ↦ by rcases x with ⟨⟩; exact g, fun x y ↦ by
      rcases x with ⟨⟩; rcases y with ⟨⟩
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨k, ⟨b⟩⟩
      cases b
      · change (eComp SSet.{u + 1} _ _ _).app m
            ((D.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up false), g.app m k) =
          (eComp SSet.{u + 1} _ _ _).app m
            (g.app m k, (E.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up false))
        rw [bc₂Diagram_map_app D m false, bc₂Diagram_map_app E m false,
          eComp_const_left_eq_whiskerLeft, eComp_const_right_eq_whiskerRight]
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun j₁ j₂ h ↦ ?_)
        apply Core.hom_ext; apply NatTrans.ext; funext z
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      · change (eComp SSet.{u + 1} _ _ _).app m
            ((D.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up true), g.app m k) =
          (eComp SSet.{u + 1} _ _ _).app m
            (g.app m k, (E.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up true))
        rw [bc₂Diagram_map_app D m true, bc₂Diagram_map_app E m true]
        simp only [↓reduceIte, eComp_const_left_eq_whiskerLeft, eComp_const_right_eq_whiskerRight]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hg m) k⟩

theorem bc₂DiagramHomLift_π {D E : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u}
    FolkCat.{u + 1}} {K : SSet.{u + 1}}
    (g : K ⟶ (D.toEnrichedFunctor.obj PUnit.unit ⟶[SSet.{u + 1}] E.toEnrichedFunctor.obj PUnit.unit))
    (hg) :
    bc₂DiagramHomLift g hg ≫
      diagramEnrichedHomProjection D.toEnrichedFunctor E.toEnrichedFunctor PUnit.unit = g :=
  diagramEnrichedHomEquiv_symm_projection (C := discreteBC₂.{u}) _ PUnit.unit

/-- Construct a morphism in `EnrichedFunctorCategory SSet discreteBC₂ FolkCat` directly from a
strictly `C₂`-equivariant functor between vertex categories. -/
def bc₂EnrichedHom {D E : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u}
    FolkCat.{u + 1}}
    (f : D.toEnrichedFunctor.obj PUnit.unit ⟶ E.toEnrichedFunctor.obj PUnit.unit)
    (hf : (bc₂EnrichedDiagramEquiv D).A ⋙ f = f ⋙ (bc₂EnrichedDiagramEquiv E).A) :
    D ⟶ E :=
  homOfOrdinaryComponents (fun x ↦ by rcases x with ⟨⟩; exact f) (fun x y ↦ by
    rcases x with ⟨⟩; rcases y with ⟨⟩
    rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨b⟩
    cases b
    · change (nerveMap _).app m
          ((D.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up false)) =
        (nerveMap _).app m
          ((E.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up false))
      rw [bc₂Diagram_map_app D m false, bc₂Diagram_map_app E m false]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ h ↦ ?_)
      rw [nerveMap_whiskerRight_const_map, nerveMap_whiskerLeft_const_map]
      simp
    · change (nerveMap _).app m
          ((D.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up true)) =
        (nerveMap _).app m
          ((E.toEnrichedFunctor.map PUnit.unit PUnit.unit).app m (ULift.up true))
      rw [bc₂Diagram_map_app D m true, bc₂Diagram_map_app E m true]
      simp only [↓reduceIte]
      refine CategoryTheory.Functor.ext (fun _ ↦ congrArg Core.mk hf) (fun _ _ h ↦ ?_)
      rw [nerveMap_whiskerRight_const_map, nerveMap_whiskerLeft_const_map]
      simp)

theorem component_bc₂EnrichedHom
    {D E : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}}
    (f : D.toEnrichedFunctor.obj PUnit.unit ⟶ E.toEnrichedFunctor.obj PUnit.unit) (hf) :
    component (C := discreteBC₂.{u}) (bc₂EnrichedHom f hf) PUnit.unit = f :=
  component_homOfOrdinaryComponents (C := discreteBC₂.{u}) _ _ PUnit.unit

private theorem bc₂EnrichedDiagramEquiv_symm_A (S : StrictC₂Cat.{u + 1}) :
    (bc₂EnrichedDiagramEquiv (bc₂EnrichedDiagramEquiv.symm S)).A = S.A := by
  rcases S with ⟨X, A, aa⟩; rfl

/-- Functor `toBC₂ : EnrichedFunctorCategory SSet discreteBC₂ FolkCat ⥤ (BC₂ ⥤ FolkCat)`
extending `bc₂EnrichedDiagramEquiv`. -/
def toBC₂ : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} ⥤
    (BC₂.{u + 1} ⥤ FolkCat.{u + 1}) where
  obj D := bc₂DiagramEquiv.symm (bc₂EnrichedDiagramEquiv D)
  map {D E} α :=
    bc₂NatTrans (component α PUnit.unit) (by
      have h := bc₂DiagramHom_equivariant (eHomEquiv SSet.{u + 1} α)
      rw [diagram_eHomEquiv_π] at h
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
      exact congrArg (fun c : ComposableArrows (Core _) 0 ↦ (c.obj 0).of) h0)
  map_id D := by ext x; rcases x with ⟨⟩; exact component_id D PUnit.unit
  map_comp α β := by ext x; rcases x with ⟨⟩; exact component_comp α β PUnit.unit

/-- Inverse functor `ofBC₂ : (BC₂ ⥤ FolkCat) ⥤ EnrichedFunctorCategory SSet discreteBC₂ FolkCat`. -/
def ofBC₂ : (BC₂.{u + 1} ⥤ FolkCat.{u + 1}) ⥤
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} where
  obj E := bc₂EnrichedDiagramEquiv.symm (bc₂DiagramEquiv E)
  map {D E} η :=
    bc₂EnrichedHom (η.app PUnit.unit)
      (η.naturality (X := PUnit.unit) (Y := PUnit.unit)
        (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit))
  map_id D := ordinaryComponent_ext (fun x ↦ by
    rcases x with ⟨⟩
    rw [component_bc₂EnrichedHom, component_id]; rfl)
  map_comp α β := ordinaryComponent_ext (fun x ↦ by
    rcases x with ⟨⟩
    rw [component_comp, component_bc₂EnrichedHom,
      component_bc₂EnrichedHom, component_bc₂EnrichedHom]; rfl)

theorem toBC₂_ofBC₂ : ofBC₂.{u} ⋙ toBC₂.{u} = 𝟭 (BC₂.{u + 1} ⥤ FolkCat.{u + 1}) := by
  refine CategoryTheory.Functor.ext (fun E ↦ by
    change bc₂DiagramEquiv.symm (bc₂EnrichedDiagramEquiv
      (bc₂EnrichedDiagramEquiv.symm (bc₂DiagramEquiv E))) = E
    rw [bc₂EnrichedDiagramEquiv.apply_symm_apply, bc₂DiagramEquiv.symm_apply_apply])
    (fun D E η ↦ ?_)
  ext x; rcases x with ⟨⟩
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map]
  dsimp only [toBC₂, ofBC₂, bc₂NatTrans]
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    component_bc₂EnrichedHom]
  simp

theorem ofBC₂_toBC₂ : toBC₂.{u} ⋙ ofBC₂.{u} =
    𝟭 (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}) := by
  refine CategoryTheory.Functor.ext (fun D ↦ by
    change bc₂EnrichedDiagramEquiv.symm (bc₂DiagramEquiv
      (bc₂DiagramEquiv.symm (bc₂EnrichedDiagramEquiv D))) = D
    rw [bc₂DiagramEquiv.apply_symm_apply, bc₂EnrichedDiagramEquiv.symm_apply_apply])
    (fun D E α ↦ ?_)
  apply ordinaryComponent_ext; rintro ⟨⟩
  let pt : discreteBC₂.{u} := PUnit.unit
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map]
  have hc (X Y : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1})
      (h : X = Y) : component (C := discreteBC₂.{u}) (eqToHom h) pt =
        eqToHom (congrArg (fun Z : EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} ↦
          Z.toEnrichedFunctor.obj pt) h) := by
    subst h; simp
  change component (C := discreteBC₂.{u}) (ofBC₂.map (toBC₂.map α)) pt =
    component (C := discreteBC₂.{u}) (eqToHom _ ≫ α ≫ eqToHom _) pt
  dsimp only [ofBC₂, toBC₂, bc₂NatTrans]
  rw [component_bc₂EnrichedHom, component_comp, component_comp, hc, hc]
  simp
  rfl

private theorem bc₂DiagramEquiv_symm_A (S : StrictC₂Cat.{u + 1}) :
    (bc₂DiagramEquiv (bc₂DiagramEquiv.symm S)).A = S.A := by
  rcases S with ⟨X, A, aa⟩; rfl

/-- Category equivalence `EnrichedFunctorCategory SSet discreteBC₂ FolkCat ≌ (BC₂ ⥤ FolkCat)`. -/
def toBC₂Equiv :
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} ≌
      (BC₂.{u + 1} ⥤ FolkCat.{u + 1}) where
  functor := toBC₂.{u}
  inverse := ofBC₂.{u}
  unitIso := NatIso.ofComponents (fun D ↦
    { hom := bc₂EnrichedHom (𝟙 _) (by
        dsimp only [CategoryTheory.Functor.comp_obj, ofBC₂, toBC₂]
        rw [bc₂EnrichedDiagramEquiv_symm_A, bc₂DiagramEquiv_symm_A]; rfl)
      inv := bc₂EnrichedHom (𝟙 _) (by
        dsimp only [CategoryTheory.Functor.comp_obj, ofBC₂, toBC₂]
        rw [bc₂EnrichedDiagramEquiv_symm_A, bc₂DiagramEquiv_symm_A]; rfl)
      hom_inv_id := ordinaryComponent_ext (fun ⟨⟩ ↦ by
        rw [component_comp, component_bc₂EnrichedHom, component_bc₂EnrichedHom,
          component_id, Category.id_comp]; rfl)
      inv_hom_id := ordinaryComponent_ext (fun ⟨⟩ ↦ by
        rw [component_comp, component_bc₂EnrichedHom, component_bc₂EnrichedHom,
          component_id, Category.id_comp]; rfl) })
    (fun f ↦ ordinaryComponent_ext (fun ⟨⟩ ↦ by
      rw [component_comp, component_comp]
      dsimp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map,
        ofBC₂, toBC₂, bc₂NatTrans]
      rw [component_bc₂EnrichedHom, component_bc₂EnrichedHom, component_bc₂EnrichedHom,
        Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents (fun E ↦
    { hom :=
        { app _ := 𝟙 (E.obj PUnit.unit)
          naturality x y g := by
            rcases x with ⟨⟩; rcases y with ⟨⟩; rcases g with ⟨_ | _⟩
            · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ E.map (𝟙 PUnit.unit)
              rw [E.map_id]
            · change (bc₂EnrichedDiagramEquiv
                  (bc₂EnrichedDiagramEquiv.symm (bc₂DiagramEquiv E))).A ⋙ 𝟭 _ =
                𝟭 _ ⋙ E.map ⟨true⟩
              rw [bc₂EnrichedDiagramEquiv_symm_A]; rfl }
      inv :=
        { app _ := 𝟙 (E.obj PUnit.unit)
          naturality x y g := by
            rcases x with ⟨⟩; rcases y with ⟨⟩; rcases g with ⟨_ | _⟩
            · change E.map (𝟙 PUnit.unit) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
              rw [E.map_id]
            · change E.map ⟨true⟩ ⋙ 𝟭 _ = 𝟭 _ ⋙
                (bc₂EnrichedDiagramEquiv
                  (bc₂EnrichedDiagramEquiv.symm (bc₂DiagramEquiv E))).A
              rw [bc₂EnrichedDiagramEquiv_symm_A]; rfl }
      hom_inv_id := by ext x; rcases x with ⟨⟩; exact Category.id_comp _
      inv_hom_id := by ext x; rcases x with ⟨⟩; exact Category.id_comp _ })
    (fun η ↦ by
      ext x; rcases x with ⟨⟩
      dsimp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map,
        NatTrans.comp_app, toBC₂, ofBC₂, bc₂NatTrans]
      rw [component_bc₂EnrichedHom]
      rfl)
  functor_unitIso_comp Z := by
    ext x; rcases x with ⟨⟩
    dsimp only [NatIso.ofComponents_hom_app, NatTrans.comp_app, NatTrans.id_app,
      toBC₂, bc₂NatTrans]
    rw [component_bc₂EnrichedHom]
    exact Category.comp_id _

/-- Lifting property transfers across the category isomorphism `toBC₂` / `ofBC₂`. -/
theorem hasLiftingProperty_of_toBC₂ {A B X Y :
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}}
    {i : A ⟶ B} {p : X ⟶ Y} (h : HasLiftingProperty (toBC₂.map i) (toBC₂.map p)) :
    HasLiftingProperty i p := by
  refine ⟨fun {U V} sq ↦ ?_⟩
  have hsq : CommSq (toBC₂.map U) (toBC₂.map i) (toBC₂.map p) (toBC₂.map V) :=
    ⟨by rw [← toBC₂.map_comp, ← toBC₂.map_comp, sq.w]⟩
  obtain ⟨L⟩ := (h.sq_hasLift hsq).exists_lift
  let l : B ⟶ X := bc₂EnrichedHom (L.l.app PUnit.unit)
    (L.l.naturality (X := PUnit.unit) (Y := PUnit.unit)
      (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit))
  refine ⟨⟨{
    l := l
    fac_left := ordinaryComponent_ext (fun x ↦ by
      rcases x with ⟨⟩
      rw [component_comp, component_bc₂EnrichedHom]
      exact NatTrans.congr_app L.fac_left PUnit.unit)
    fac_right := ordinaryComponent_ext (fun x ↦ by
      rcases x with ⟨⟩
      rw [component_comp, component_bc₂EnrichedHom]
      exact NatTrans.congr_app L.fac_right PUnit.unit) }⟩⟩

/-- Build `OutgoingSpec` from a `FanShape n` family in `diagramsIn SSet discreteBC₂ closureChunk`. -/
private def bc₂OutSpec {n : ℕ}
    (D : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (FanShape n)) :
    OutgoingSpec (closureObj.{u}) where
  k := n
  center := (D.property WithInitial.star PUnit.unit).choose
  branch i := (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose
  F i := (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).inv ⋙
    component (D.obj.map (WithInitial.homTo (Discrete.mk i.down))) PUnit.unit ⋙
    (eqToIso (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom
  A := (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).inv ⋙
    (bc₂EnrichedDiagramEquiv (D.obj.obj WithInitial.star)).A ⋙
    (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).hom
  B i := (eqToIso (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙
    (bc₂EnrichedDiagramEquiv (D.obj.obj (WithInitial.of (Discrete.mk i.down)))).A ⋙
    (eqToIso (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom
  aa := (folk_conj_comp (D.property WithInitial.star PUnit.unit).choose_spec
      (D.property WithInitial.star PUnit.unit).choose_spec
      (D.property WithInitial.star PUnit.unit).choose_spec
      (bc₂EnrichedDiagramEquiv (D.obj.obj WithInitial.star)).aa.symm).symm.trans
    (folk_conj_id (D.property WithInitial.star PUnit.unit).choose_spec rfl)
  bb i := (folk_conj_comp (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
      (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
      (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
      (bc₂EnrichedDiagramEquiv (D.obj.obj (WithInitial.of (Discrete.mk i.down)))).aa.symm).symm.trans
    (folk_conj_id (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec rfl)
  comm i := folk_conj_sq (D.property WithInitial.star PUnit.unit).choose_spec
    (D.property WithInitial.star PUnit.unit).choose_spec
    (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
    (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
    ((toBC₂.map (D.obj.map (WithInitial.homTo (Discrete.mk i.down)))).naturality
      (X := PUnit.unit) (Y := PUnit.unit)
      (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit))

private def bc₂OutMidDiagram {n : ℕ}
    (D : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (FanShape n)) :
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} :=
  bc₂EnrichedDiagramEquiv.symm
    ⟨FolkCat.of ((bc₂OutSpec D).toFan.output.Z smallArities.{u}),
      (bc₂OutSpec D).toFan.output.rotate smallArities.{u},
      (bc₂OutSpec D).toFan.output.rotate_sq smallArities.{u}⟩

private theorem bc₂OutMidDiagram_mem {n : ℕ}
    (D : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (FanShape n)) :
    diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u} (bc₂OutMidDiagram D) := by
  rintro ⟨⟩
  obtain ⟨idx, hidx⟩ := closure_outgoing (bc₂OutSpec D)
  exact ⟨idx, congrArg (fun C : ChunkObj.{u} ↦ FolkCat.of C.Carrier) hidx.symm⟩

private def bc₂OutToMaps {n : ℕ}
    (D E : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (FanShape n)) :
    (D ⟶[SSet.{u + 1}] E) ⟶
      nerve (Outgoing.Fan.Maps (bc₂OutSpec D).toFan (bc₂OutSpec E).toFan) where
  app m := ↾fun x ↦
    let fApex := enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star ≫
      diagramEnrichedHomProjection (D.obj.obj WithInitial.star).toEnrichedFunctor
        (E.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit
    let fTgt (i : Fin n) := enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i)) ≫
      diagramEnrichedHomProjection (D.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor
        (E.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor PUnit.unit
    let sApex := fApex.app m x
    let sTgt (i : Fin n) := (fTgt i).app m x
    let hAD := (D.property WithInitial.star PUnit.unit).choose_spec
    let hAE := (E.property WithInitial.star PUnit.unit).choose_spec
    let hTD (i : Fin n) := (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
    let hTE (i : Fin n) := (E.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
    { obj j :=
        { S := (eqToIso hAD).inv ⋙ (sApex.obj j).of ⋙ (eqToIso hAE).hom
          T i := (eqToIso (hTD i.down)).inv ⋙ (sTgt i.down |>.obj j).of ⋙
            (eqToIso (hTE i.down)).hom
          square i := by
            have hcond : enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star ≫
                eHomWhiskerLeft SSet.{u + 1} _ (E.obj.map (WithInitial.homTo (Discrete.mk i.down))) =
              enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.incl.obj (Discrete.mk i.down)) ≫
                eHomWhiskerRight SSet.{u + 1} (D.obj.map (WithInitial.homTo (Discrete.mk i.down))) _ :=
              enrichedHom_condition' SSet.{u + 1} D.obj E.obj (WithInitial.homTo (Discrete.mk i.down))
            have hcomm := congrArg (· ≫ diagramEnrichedHomProjection
                (D.obj.obj WithInitial.star).toEnrichedFunctor
                (E.obj.obj (WithInitial.incl.obj (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hcond
            simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π] at hcomm
            rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap] at hcomm
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm m) x
            have hj : (sApex.obj j).of ⋙
                  component (E.obj.map (WithInitial.homTo (Discrete.mk i.down))) PUnit.unit =
                component (D.obj.map (WithInitial.homTo (Discrete.mk i.down))) PUnit.unit ⋙
                  (sTgt i.down |>.obj j).of :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq hAD (hTD i.down) hAE (hTE i.down) hj.symm
          source := by
            have heq := bc₂DiagramHom_equivariant
              (enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star)
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app heq m) x
            have hj : (bc₂EnrichedDiagramEquiv (D.obj.obj WithInitial.star)).A ⋙ (sApex.obj j).of =
                (sApex.obj j).of ⋙ (bc₂EnrichedDiagramEquiv (E.obj.obj WithInitial.star)).A :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq hAD hAD hAE hAE hj
          target i := by
            have heq := bc₂DiagramHom_equivariant
              (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i.down)))
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app heq m) x
            have hj : (bc₂EnrichedDiagramEquiv (D.obj.obj (WithInitial.of (Discrete.mk i.down)))).A ⋙
                  (sTgt i.down |>.obj j).of =
                (sTgt i.down |>.obj j).of ⋙
                  (bc₂EnrichedDiagramEquiv (E.obj.obj (WithInitial.of (Discrete.mk i.down)))).A :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq (hTD i.down) (hTD i.down) (hTE i.down) (hTE i.down) hj }
      map {j₁ j₂} h :=
        (Functor.isoWhiskerLeft (eqToIso hAD).inv
            (Functor.isoWhiskerRight (sApex.map h).iso (eqToIso hAE).hom),
          fun i ↦ Functor.isoWhiskerLeft (eqToIso (hTD i.down)).inv
            (Functor.isoWhiskerRight ((sTgt i.down).map h).iso (eqToIso (hTE i.down)).hom))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality m₁ m₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Outgoing.Fan.Maps.ext
    · let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ :=
        enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star ≫
          diagramEnrichedHomProjection (D.obj.obj WithInitial.star).toEnrichedFunctor
            (E.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦ (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property WithInitial.star PUnit.unit).choose_spec).hom) hj
    · funext i
      let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ :=
        enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i.down)) ≫
          diagramEnrichedHomProjection (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor
            (E.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦
        (eqToIso (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom) hj

/-- Build `IncomingSpec` from a `CofanShape n` family in `diagramsIn SSet discreteBC₂ closureChunk`. -/
private def bc₂InSpec {n : ℕ}
    (D : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (CofanShape n)) :
    IncomingSpec (closureObj.{u}) where
  k := n
  center := (D.property WithTerminal.star PUnit.unit).choose
  branch i := (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose
  F i := (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙
    component (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) PUnit.unit ⋙
    (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).hom
  A i := (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙
    (bc₂EnrichedDiagramEquiv (D.obj.obj (WithTerminal.of (Discrete.mk i.down)))).A ⋙
    (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom
  B := (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv ⋙
    (bc₂EnrichedDiagramEquiv (D.obj.obj WithTerminal.star)).A ⋙
    (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).hom
  aa i := (folk_conj_comp (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
      (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
      (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
      (bc₂EnrichedDiagramEquiv (D.obj.obj (WithTerminal.of (Discrete.mk i.down)))).aa.symm).symm.trans
    (folk_conj_id (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec rfl)
  bb := (folk_conj_comp (D.property WithTerminal.star PUnit.unit).choose_spec
      (D.property WithTerminal.star PUnit.unit).choose_spec
      (D.property WithTerminal.star PUnit.unit).choose_spec
      (bc₂EnrichedDiagramEquiv (D.obj.obj WithTerminal.star)).aa.symm).symm.trans
    (folk_conj_id (D.property WithTerminal.star PUnit.unit).choose_spec rfl)
  comm i := folk_conj_sq (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
    (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
    (D.property WithTerminal.star PUnit.unit).choose_spec
    (D.property WithTerminal.star PUnit.unit).choose_spec
    ((toBC₂.map (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down)))).naturality
      (X := PUnit.unit) (Y := PUnit.unit)
      (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit))

private def bc₂InMidDiagram {n : ℕ}
    (D : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (CofanShape n)) :
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} :=
  bc₂EnrichedDiagramEquiv.symm
    ⟨FolkCat.of ((bc₂InSpec D).toFan.input.Z smallArities.{u}),
      Incoming.rotate (bc₂InSpec D).toFan.input.data,
      Incoming.rotate_sq (bc₂InSpec D).toFan.input.data⟩

private theorem bc₂InMidDiagram_mem {n : ℕ}
    (D : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (CofanShape n)) :
    diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u} (bc₂InMidDiagram D) := by
  rintro ⟨⟩
  obtain ⟨idx, hidx⟩ := closure_incoming (bc₂InSpec D)
  exact ⟨idx, congrArg (fun C : ChunkObj.{u} ↦ FolkCat.of C.Carrier) hidx.symm⟩

private def bc₂InToMaps {n : ℕ}
    (D E : Families (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) (CofanShape n)) :
    (D ⟶[SSet.{u + 1}] E) ⟶
      nerve (Incoming.Fan.Maps (bc₂InSpec D).toFan (bc₂InSpec E).toFan) where
  app m := ↾fun x ↦
    let fApex := enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star ≫
      diagramEnrichedHomProjection (D.obj.obj WithTerminal.star).toEnrichedFunctor
        (E.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit
    let fSrc (i : Fin n) := enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i)) ≫
      diagramEnrichedHomProjection (D.obj.obj (WithTerminal.of (Discrete.mk i))).toEnrichedFunctor
        (E.obj.obj (WithTerminal.of (Discrete.mk i))).toEnrichedFunctor PUnit.unit
    let sApex := fApex.app m x
    let sSrc (i : Fin n) := (fSrc i).app m x
    let hAD := (D.property WithTerminal.star PUnit.unit).choose_spec
    let hAE := (E.property WithTerminal.star PUnit.unit).choose_spec
    let hSD (i : Fin n) := (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
    let hSE (i : Fin n) := (E.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
    { obj j :=
        { S i := (eqToIso (hSD i.down)).inv ⋙ (sSrc i.down |>.obj j).of ⋙
            (eqToIso (hSE i.down)).hom
          T := (eqToIso hAD).inv ⋙ (sApex.obj j).of ⋙ (eqToIso hAE).hom
          square i := by
            have hcond : enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.incl.obj (Discrete.mk i.down)) ≫
                eHomWhiskerLeft SSet.{u + 1} _ (E.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) =
              enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star ≫
                eHomWhiskerRight SSet.{u + 1} (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) _ :=
              enrichedHom_condition' SSet.{u + 1} D.obj E.obj (WithTerminal.homFrom (Discrete.mk i.down))
            have hcomm := congrArg (· ≫ diagramEnrichedHomProjection
                (D.obj.obj (WithTerminal.incl.obj (Discrete.mk i.down))).toEnrichedFunctor
                (E.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit) hcond
            simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π] at hcomm
            rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap] at hcomm
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm m) x
            have hj : (sSrc i.down |>.obj j).of ⋙
                  component (E.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) PUnit.unit =
                component (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) PUnit.unit ⋙
                  (sApex.obj j).of :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq (hSD i.down) hAD (hSE i.down) hAE hj.symm
          source i := by
            have heq := bc₂DiagramHom_equivariant
              (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i.down)))
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app heq m) x
            have hj : (bc₂EnrichedDiagramEquiv (D.obj.obj (WithTerminal.of (Discrete.mk i.down)))).A ⋙
                  (sSrc i.down |>.obj j).of =
                (sSrc i.down |>.obj j).of ⋙
                  (bc₂EnrichedDiagramEquiv (E.obj.obj (WithTerminal.of (Discrete.mk i.down)))).A :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq (hSD i.down) (hSD i.down) (hSE i.down) (hSE i.down) hj
          target := by
            have heq := bc₂DiagramHom_equivariant
              (enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star)
            have hm := ConcreteCategory.congr_hom (NatTrans.congr_app heq m) x
            have hj : (bc₂EnrichedDiagramEquiv (D.obj.obj WithTerminal.star)).A ⋙ (sApex.obj j).of =
                (sApex.obj j).of ⋙ (bc₂EnrichedDiagramEquiv (E.obj.obj WithTerminal.star)).A :=
              congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
            exact folk_conj_sq hAD hAD hAE hAE hj }
      map {j₁ j₂} h :=
        (fun i ↦ Functor.isoWhiskerLeft (eqToIso (hSD i.down)).inv
            (Functor.isoWhiskerRight ((sSrc i.down).map h).iso (eqToIso (hSE i.down)).hom),
          Functor.isoWhiskerLeft (eqToIso hAD).inv
            (Functor.isoWhiskerRight (sApex.map h).iso (eqToIso hAE).hom))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality m₁ m₂ θ := by
    apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Incoming.Fan.Maps.ext
    · funext i
      let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ :=
        enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i.down)) ≫
          diagramEnrichedHomProjection (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor
            (E.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦
        (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom) hj
    · let π : (D ⟶[SSet.{u + 1}] E) ⟶ _ :=
        enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star ≫
          diagramEnrichedHomProjection (D.obj.obj WithTerminal.star).toEnrichedFunctor
            (E.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit
      have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
      have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
      exact congrArg (fun F ↦ (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv ⋙ F ⋙
        (eqToIso (E.property WithTerminal.star PUnit.unit).choose_spec).hom) hj

/-- **`diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}` is a genuine `SSet`-enriched
chunk of `FolkCat.{u + 1}^{discreteBC₂.{u}}`** under the projective model structure. -/
theorem isChunk_diagramsIn_closureChunk :
    EnrichedChunk.IsChunk SSet.{u + 1}
      (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}) := by
  let P := diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunk.{u}
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · let mid : EnrichedFunctor SSet.{u + 1} (Families P (FanShape n))
        (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}) :=
      { obj D := bc₂OutMidDiagram D
        map D E := bc₂DiagramHomLift
          (bc₂OutToMaps D E ≫
            Outgoing.Fan.onNerve (bc₂OutSpec D).toFan (bc₂OutSpec E).toFan smallArities.{u})
          (by
            rw [Category.assoc]
            exact congrArg (bc₂OutToMaps D E ≫ ·)
              (Outgoing.Fan.onNerve_equivariant (bc₂OutSpec D).toFan (bc₂OutSpec E).toFan
                smallArities.{u}))
        map_id D := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          rw [Category.assoc, bc₂DiagramHomLift_π, diagram_eId_π]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
          have hto : (bc₂OutToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit) =
              (CategoryTheory.Functor.const _).obj
                (Outgoing.Fan.Maps.unit (bc₂OutSpec D).toFan) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Outgoing.Fan.Maps.ext
            · have hid0 : eId SSet.{u + 1} D ≫ enrichedHomπ SSet.{u + 1} D.obj D.obj WithInitial.star =
                  eId SSet.{u + 1} (D.obj.obj WithInitial.star) :=
                enrichedId_π SSet.{u + 1} D.obj WithInitial.star
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithInitial.star).toEnrichedFunctor
                  (D.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property WithInitial.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · funext i
              have hid0 : eId SSet.{u + 1} D ≫
                    enrichedHomπ SSet.{u + 1} D.obj D.obj (WithInitial.of (Discrete.mk i.down)) =
                  eId SSet.{u + 1} (D.obj.obj (WithInitial.of (Discrete.mk i.down))) :=
                enrichedId_π SSet.{u + 1} D.obj (WithInitial.of (Discrete.mk i.down))
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor
                  (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Outgoing.Fan.onNerve _ _ smallArities.{u}).app m
            ((bc₂OutToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit)) = _
          rw [hto, Outgoing.Fan.onNerve_unit]
          rfl
        map_comp D E F := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          rw [Category.assoc, bc₂DiagramHomLift_π, Category.assoc, diagram_eComp_π,
            tensorHom_comp_tensorHom_assoc, bc₂DiagramHomLift_π, bc₂DiagramHomLift_π]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro xy
          have hto : (bc₂OutToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy) =
              (nerveMap (Outgoing.Fan.pasting (bc₂OutSpec D).toFan
                (bc₂OutSpec E).toFan (bc₂OutSpec F).toFan)).app m
                (((bc₂OutToMaps D E).app m xy.1).prod' ((bc₂OutToMaps E F).app m xy.2)) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Outgoing.Fan.Maps.ext
            · have hcmp0 : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj WithInitial.star =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj WithInitial.star ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj WithInitial.star) ≫
                    eComp SSet.{u + 1} (D.obj.obj WithInitial.star)
                      (E.obj.obj WithInitial.star) (F.obj.obj WithInitial.star) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj WithInitial.star
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithInitial.star).toEnrichedFunctor
                  (F.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp (D.property WithInitial.star PUnit.unit).choose_spec
                (E.property WithInitial.star PUnit.unit).choose_spec
                (F.property WithInitial.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · funext i
              have hcmp0 : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj (WithInitial.of (Discrete.mk i.down)) =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithInitial.of (Discrete.mk i.down)) ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj (WithInitial.of (Discrete.mk i.down))) ≫
                    eComp SSet.{u + 1} (D.obj.obj (WithInitial.of (Discrete.mk i.down)))
                      (E.obj.obj (WithInitial.of (Discrete.mk i.down)))
                      (F.obj.obj (WithInitial.of (Discrete.mk i.down))) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj (WithInitial.of (Discrete.mk i.down))
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor
                  (F.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp
                (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (E.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (F.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Outgoing.Fan.onNerve _ _ smallArities.{u}).app m
            ((bc₂OutToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy)) = _
          rw [hto, ← Outgoing.Fan.onNerve_comp]
          rfl }
    let pHom (D : Families P (FanShape n)) : D.obj.obj WithInitial.star ⟶ mid.obj D :=
      bc₂EnrichedHom
        ((eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).hom ≫
          (bc₂OutSpec D).toFan.output.incl smallArities.{u})
        (by
          dsimp only [mid, bc₂OutMidDiagram]
          rw [bc₂EnrichedDiagramEquiv_symm_A]
          exact folk_conj_act_left (D.property WithInitial.star PUnit.unit).choose_spec
            ((bc₂OutSpec D).toFan.actions smallArities.{u}).2.1)
    have hp_comp (D : Families P (FanShape n)) :
        component (pHom D) PUnit.unit =
          (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).hom ≫
            (bc₂OutSpec D).toFan.output.incl smallArities.{u} :=
      component_bc₂EnrichedHom _ _
    let qLeg (D : Families P (FanShape n)) (i : Fin n) :
        mid.obj D ⟶ D.obj.obj (WithInitial.of (Discrete.mk i)) :=
      bc₂EnrichedHom
        ((bc₂OutSpec D).toFan.leg smallArities.{u} ⟨i⟩ ≫
          (eqToIso (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec).inv)
        (by
          dsimp only [mid, bc₂OutMidDiagram]
          rw [bc₂EnrichedDiagramEquiv_symm_A]
          exact folk_conj_act_right (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
            (((bc₂OutSpec D).toFan.actions smallArities.{u}).2.2.1 ⟨i⟩))
    have hqLeg_comp (D : Families P (FanShape n)) (i : Fin n) :
        component (qLeg D i) PUnit.unit =
          (bc₂OutSpec D).toFan.leg smallArities.{u} ⟨i⟩ ≫
            (eqToIso (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec).inv :=
      component_bc₂EnrichedHom _ _
    let leftLeg : Leg SSet.{u + 1} (EnrichedChunk.evaluation SSet.{u + 1} P WithInitial.star) mid :=
      mkLeg pHom (fun D E ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hp_comp]
        rw [← Category.assoc (bc₂DiagramHomLift _ _), bc₂DiagramHomLift_π]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Outgoing.Fan.onNerve_legs (bc₂OutSpec D).toFan (bc₂OutSpec E).toFan
          smallArities.{u}).1
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((bc₂OutToMaps D E).app m x)
        let _ : Quiver.IsThin ((mid.obj E).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (bc₂OutMidDiagram_mem E PUnit.unit)
        let _ := core_functor_isThin
          (X := ((D.obj.obj WithInitial.star).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((mid.obj E).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_left (D.property WithInitial.star PUnit.unit).choose_spec
          (E.property WithInitial.star PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    let rightLeg (i : Fin n) :
        Leg SSet.{u + 1} mid (EnrichedChunk.evaluation SSet.{u + 1} P (WithInitial.of (Discrete.mk i))) :=
      mkLeg (fun D ↦ qLeg D i) (fun D E ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hqLeg_comp]
        rw [← Category.assoc (bc₂DiagramHomLift _ _), bc₂DiagramHomLift_π]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Outgoing.Fan.onNerve_legs (bc₂OutSpec D).toFan (bc₂OutSpec E).toFan
          smallArities.{u}).2 ⟨i⟩
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((bc₂OutToMaps D E).app m x)
        let _ : Quiver.IsThin ((E.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (E.property (WithInitial.of (Discrete.mk i)) PUnit.unit)
        let _ := core_functor_isThin
          (X := ((mid.obj D).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((E.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_right (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          (E.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    refine ⟨{
      middle := mid
      middle_mem := bc₂OutMidDiagram_mem
      left := leftLeg
      right := rightLeg
      factors D i := by
        rw [mkLeg_component, mkLeg_component]
        apply ordinaryComponent_ext; rintro ⟨⟩
        rw [component_comp, hp_comp, hqLeg_comp]
        exact folk_conj_factor (D.property WithInitial.star PUnit.unit).choose_spec
          (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          (((bc₂OutSpec D).toFan.factors smallArities.{u}).1 ⟨i⟩)
      trivialCofibration D := by
        rw [mkLeg_component, ← fibrations_llp]
        intro K L Q hQ
        apply hasLiftingProperty_of_toBC₂
        have hQfib : bc₂ProjectiveFibrations (toBC₂.map Q) := by
          rw [folkBC₂_isProjectiveModel.fibrations_eq] at hQ
          exact hQ PUnit.unit
        let DX : StrictC₂Cat.{u + 1} := ⟨FolkCat.of (bc₂OutSpec D).toFan.X,
          (bc₂OutSpec D).toFan.A, (bc₂OutSpec D).toFan.aa⟩
        let DZ : StrictC₂Cat.{u + 1} := ⟨FolkCat.of ((bc₂OutSpec D).toFan.output.Z smallArities.{u}),
          (bc₂OutSpec D).toFan.output.rotate smallArities.{u},
          (bc₂OutSpec D).toFan.output.rotate_sq smallArities.{u}⟩
        let isoA : toBC₂.obj (D.obj.obj WithInitial.star) ≅ bc₂DiagramEquiv.symm DX :=
          { hom := bc₂NatTrans (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).hom
              (folk_eqToIso_hom_conj (D.property WithInitial.star PUnit.unit).choose_spec)
            inv := bc₂NatTrans (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).inv
              (folk_eqToIso_inv_conj (D.property WithInitial.star PUnit.unit).choose_spec)
            hom_inv_id := by
              ext x; rcases x with ⟨⟩
              dsimp only [NatTrans.comp_app, NatTrans.id_app, bc₂NatTrans]
              exact (eqToIso _).hom_inv_id
            inv_hom_id := by
              ext x; rcases x with ⟨⟩
              dsimp only [NatTrans.comp_app, NatTrans.id_app, bc₂NatTrans]
              exact (eqToIso _).inv_hom_id }
        have hArr : CategoryTheory.Arrow.mk (toBC₂.map (pHom D)) ≅
            CategoryTheory.Arrow.mk (bc₂NatTrans (S := DX) (T := DZ)
              ((bc₂OutSpec D).toFan.output.incl smallArities.{u})
              ((bc₂OutSpec D).toFan.actions smallArities.{u}).2.1) :=
          CategoryTheory.Arrow.isoMk isoA (Iso.refl _) (by
            ext x; rcases x with ⟨⟩
            dsimp only [CategoryTheory.Arrow.mk_hom, Iso.refl_hom, NatTrans.comp_app,
              NatTrans.id_app, isoA, toBC₂, bc₂NatTrans]
            rw [Category.comp_id]
            exact (hp_comp D).symm)
        exact (HasLiftingProperty.iff_of_arrow_iso_left hArr (toBC₂.map Q)).2
          ((outgoingFan_in_folkModelClasses (bc₂OutSpec D).toFan (bc₂OutSpec D).toFan
            smallArities.{u}).2.2.2.1 (toBC₂.map Q) hQfib)
      fibration D := by
        rw [folkBC₂_isProjectiveModel.fibrations_eq]
        rintro ⟨⟩
        let E := EnrichedFunctorCategory.evaluation (V := SSet.{u + 1}) (A := FolkCat.{u + 1})
          (C := discreteBC₂.{u}) PUnit.unit
        let _ : E.IsRightAdjoint :=
          (folkEnrichedTensors.{u + 1}.freeEvaluationAdjunction (C := discreteBC₂.{u})
            PUnit.unit).isRightAdjoint
        let tgt : Fin n → EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} :=
          fun i ↦ (EnrichedChunk.evaluation SSet.{u + 1} P (WithInitial.of (Discrete.mk i))).obj D
        let piIso : E.obj (∏ᶜ tgt) ≅ ∏ᶜ (fun i ↦ E.obj (tgt i)) := PreservesProduct.iso E tgt
        let gIso : FolkCat.of (bc₂OutSpec D).toFan.output.Y ⟶ ∏ᶜ (fun i ↦ E.obj (tgt i)) :=
          (folkPiULiftIso (fun i ↦ FolkCat.of
            (closureObj (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose).Carrier)).hom ≫
          Limits.Pi.map (fun i ↦
            (eqToIso (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec).inv)
        have hfac : component (Pi.lift (fun i : Fin n ↦ (rightLeg i).component SSet.{u + 1} D)) PUnit.unit ≫
              piIso.hom =
            ((bc₂OutSpec D).toFan.output.proj smallArities.{u} :
              E.obj (mid.obj D) ⟶ FolkCat.of (bc₂OutSpec D).toFan.output.Y) ≫ gIso := by
          apply Pi.hom_ext; intro i
          rw [Category.assoc, Category.assoc]
          have h1 : piIso.hom ≫ Pi.π (fun j ↦ E.obj (tgt j)) i = E.map (Pi.π tgt i) :=
            piComparison_comp_π E tgt i
          rw [h1, ← E.map_comp, Pi.lift_comp_π]
          change component ((rightLeg i).component SSet.{u + 1} D) PUnit.unit = _
          dsimp only [gIso]
          rw [mkLeg_component, hqLeg_comp, Category.assoc, Limits.Pi.map_π,
            ← Category.assoc ((folkPiULiftIso _).hom), folkPiULiftIso_hom_π]
          rfl
        have _ : IsIso (gIso ≫ piIso.inv) := inferInstance
        let projF : E.obj (mid.obj D) ⟶ FolkCat.of (bc₂OutSpec D).toFan.output.Y :=
          (bc₂OutSpec D).toFan.output.proj smallArities.{u}
        have hqEq : component (Pi.lift (fun i : Fin n ↦ (rightLeg i).component SSet.{u + 1} D)) PUnit.unit =
            projF ≫ (gIso ≫ piIso.inv) := by
          have t := congrArg (· ≫ piIso.inv) hfac
          simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using t
        rw [hqEq]
        have hProj : fibrations FolkCat.{u + 1} projF :=
          ((bc₂OutSpec D).toFan.factors smallArities.{u}).2.2.2
        exact fun {k l} e ↦
          ((fibrations FolkCat.{u + 1}).cancel_right_of_respectsIso projF (gIso ≫ piIso.inv)).2
            hProj e }⟩
  · let mid : EnrichedFunctor SSet.{u + 1} (Families P (CofanShape n))
        (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}) :=
      { obj D := bc₂InMidDiagram D
        map D E := bc₂DiagramHomLift
          (bc₂InToMaps D E ≫
            Incoming.Fan.onNerve (bc₂InSpec D).toFan (bc₂InSpec E).toFan smallArities.{u})
          (by
            rw [Category.assoc]
            exact congrArg (bc₂InToMaps D E ≫ ·)
              (Incoming.Fan.onNerve_equivariant (bc₂InSpec D).toFan (bc₂InSpec E).toFan
                smallArities.{u}))
        map_id D := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          rw [Category.assoc, bc₂DiagramHomLift_π, diagram_eId_π]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
          have hto : (bc₂InToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit) =
              (CategoryTheory.Functor.const _).obj
                (Incoming.Fan.Maps.unit (bc₂InSpec D).toFan) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Incoming.Fan.Maps.ext
            · funext i
              have hid0 : eId SSet.{u + 1} D ≫
                    enrichedHomπ SSet.{u + 1} D.obj D.obj (WithTerminal.of (Discrete.mk i.down)) =
                  eId SSet.{u + 1} (D.obj.obj (WithTerminal.of (Discrete.mk i.down))) :=
                enrichedId_π SSet.{u + 1} D.obj (WithTerminal.of (Discrete.mk i.down))
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor
                  (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · have hid0 : eId SSet.{u + 1} D ≫ enrichedHomπ SSet.{u + 1} D.obj D.obj WithTerminal.star =
                  eId SSet.{u + 1} (D.obj.obj WithTerminal.star) :=
                enrichedId_π SSet.{u + 1} D.obj WithTerminal.star
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithTerminal.star).toEnrichedFunctor
                  (D.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property WithTerminal.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Incoming.Fan.onNerve _ _ smallArities.{u}).app m
            ((bc₂InToMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit)) = _
          rw [hto, Incoming.Fan.onNerve_unit]
          rfl
        map_comp D E F := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          rw [Category.assoc, bc₂DiagramHomLift_π, Category.assoc, diagram_eComp_π,
            tensorHom_comp_tensorHom_assoc, bc₂DiagramHomLift_π, bc₂DiagramHomLift_π]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro xy
          have hto : (bc₂InToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy) =
              (nerveMap (Incoming.Fan.pasting (bc₂InSpec D).toFan
                (bc₂InSpec E).toFan (bc₂InSpec F).toFan)).app m
                (((bc₂InToMaps D E).app m xy.1).prod' ((bc₂InToMaps E F).app m xy.2)) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Incoming.Fan.Maps.ext
            · funext i
              have hcmp0 : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj (WithTerminal.of (Discrete.mk i.down)) =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj (WithTerminal.of (Discrete.mk i.down)) ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj (WithTerminal.of (Discrete.mk i.down))) ≫
                    eComp SSet.{u + 1} (D.obj.obj (WithTerminal.of (Discrete.mk i.down)))
                      (E.obj.obj (WithTerminal.of (Discrete.mk i.down)))
                      (F.obj.obj (WithTerminal.of (Discrete.mk i.down))) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj (WithTerminal.of (Discrete.mk i.down))
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor
                  (F.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp
                (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (E.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (F.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · have hcmp0 : eComp SSet.{u + 1} D E F ≫
                    enrichedHomπ SSet.{u + 1} D.obj F.obj WithTerminal.star =
                  (enrichedHomπ SSet.{u + 1} D.obj E.obj WithTerminal.star ⊗ₘ
                    enrichedHomπ SSet.{u + 1} E.obj F.obj WithTerminal.star) ≫
                    eComp SSet.{u + 1} (D.obj.obj WithTerminal.star)
                      (E.obj.obj WithTerminal.star) (F.obj.obj WithTerminal.star) :=
                enrichedComp_π SSet.{u + 1} D.obj E.obj F.obj WithTerminal.star
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithTerminal.star).toEnrichedFunctor
                  (F.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp (D.property WithTerminal.star PUnit.unit).choose_spec
                (E.property WithTerminal.star PUnit.unit).choose_spec
                (F.property WithTerminal.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Incoming.Fan.onNerve _ _ smallArities.{u}).app m
            ((bc₂InToMaps D F).app m ((eComp SSet.{u + 1} D E F).app m xy)) = _
          rw [hto, ← Incoming.Fan.onNerve_comp]
          rfl }
    let pLeg (D : Families P (CofanShape n)) (i : Fin n) :
        D.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶ mid.obj D :=
      bc₂EnrichedHom
        ((eqToIso (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec).hom ≫
          (bc₂InSpec D).toFan.leg smallArities.{u} ⟨i⟩)
        (by
          dsimp only [mid, bc₂InMidDiagram]
          rw [bc₂EnrichedDiagramEquiv_symm_A]
          exact folk_conj_act_left (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
            (((bc₂InSpec D).toFan.actions smallArities.{u}).2.1 ⟨i⟩))
    have hpLeg_comp (D : Families P (CofanShape n)) (i : Fin n) :
        component (pLeg D i) PUnit.unit =
          (eqToIso (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec).hom ≫
            (bc₂InSpec D).toFan.leg smallArities.{u} ⟨i⟩ :=
      component_bc₂EnrichedHom _ _
    let qHom (D : Families P (CofanShape n)) : mid.obj D ⟶ D.obj.obj WithTerminal.star :=
      bc₂EnrichedHom
        ((bc₂InSpec D).toFan.input.proj smallArities.{u} ≫
          (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv)
        (by
          dsimp only [mid, bc₂InMidDiagram]
          rw [bc₂EnrichedDiagramEquiv_symm_A]
          exact folk_conj_act_right (D.property WithTerminal.star PUnit.unit).choose_spec
            ((bc₂InSpec D).toFan.actions smallArities.{u}).2.2)
    have hq_comp (D : Families P (CofanShape n)) :
        component (qHom D) PUnit.unit =
          (bc₂InSpec D).toFan.input.proj smallArities.{u} ≫
            (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv :=
      component_bc₂EnrichedHom _ _
    let leftLeg (i : Fin n) :
        Leg SSet.{u + 1} (EnrichedChunk.evaluation SSet.{u + 1} P (WithTerminal.of (Discrete.mk i))) mid :=
      mkLeg (fun D ↦ pLeg D i) (fun D E ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hpLeg_comp]
        rw [← Category.assoc (bc₂DiagramHomLift _ _), bc₂DiagramHomLift_π]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Incoming.Fan.onNerve_legs (bc₂InSpec D).toFan (bc₂InSpec E).toFan
          smallArities.{u}).1 ⟨i⟩
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((bc₂InToMaps D E).app m x)
        let _ : Quiver.IsThin ((mid.obj E).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (bc₂InMidDiagram_mem E PUnit.unit)
        let _ := core_functor_isThin
          (X := ((D.obj.obj (WithTerminal.of (Discrete.mk i))).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((mid.obj E).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_left (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          (E.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    let rightLeg : Leg SSet.{u + 1} mid (EnrichedChunk.evaluation SSet.{u + 1} P WithTerminal.star) :=
      mkLeg qHom (fun D E ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hq_comp]
        rw [← Category.assoc (bc₂DiagramHomLift _ _), bc₂DiagramHomLift_π]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Incoming.Fan.onNerve_legs (bc₂InSpec D).toFan (bc₂InSpec E).toFan
          smallArities.{u}).2
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((bc₂InToMaps D E).app m x)
        let _ : Quiver.IsThin ((E.obj.obj WithTerminal.star).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (E.property WithTerminal.star PUnit.unit)
        let _ := core_functor_isThin
          (X := ((mid.obj D).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((E.obj.obj WithTerminal.star).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_right (D.property WithTerminal.star PUnit.unit).choose_spec
          (E.property WithTerminal.star PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    refine ⟨{
      middle := mid
      middle_mem := bc₂InMidDiagram_mem
      left := leftLeg
      right := rightLeg
      factors D i := by
        rw [mkLeg_component, mkLeg_component]
        apply ordinaryComponent_ext; rintro ⟨⟩
        rw [component_comp, hpLeg_comp, hq_comp]
        exact folk_conj_factor (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          (D.property WithTerminal.star PUnit.unit).choose_spec
          (((bc₂InSpec D).toFan.factors smallArities.{u}).1 ⟨i⟩)
      cofibration D := by
        rw [← trivialFibrations_llp]
        intro K L Q hQ
        apply hasLiftingProperty_of_toBC₂
        have hQtf : bc₂ProjectiveTrivialFibrations (toBC₂.map Q) := by
          obtain ⟨hQf, hQw⟩ := (mem_trivialFibrations_iff Q).mp hQ
          rw [fibration_iff, folkBC₂_isProjectiveModel.fibrations_eq] at hQf
          rw [weakEquivalence_iff, folkBC₂_isProjectiveModel.weakEquivalences_eq] at hQw
          exact ⟨hQf PUnit.unit, hQw PUnit.unit⟩
        let src : Fin n → EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} :=
          fun i ↦ D.obj.obj (WithTerminal.of (Discrete.mk i))
        let DSum : StrictC₂Cat.{u + 1} := ⟨FolkCat.of (bc₂InSpec D).toFan.SumX,
          (bc₂InSpec D).toFan.input.A, (bc₂InSpec D).toFan.input.aa⟩
        let DZ : StrictC₂Cat.{u + 1} := ⟨FolkCat.of ((bc₂InSpec D).toFan.input.Z smallArities.{u}),
          Incoming.rotate (bc₂InSpec D).toFan.input.data,
          Incoming.rotate_sq (bc₂InSpec D).toFan.input.data⟩
        let sumCofan := Cofan.mk (f := fun i ↦ toBC₂.obj (src i)) (bc₂DiagramEquiv.symm DSum)
            (fun i : Fin n ↦ bc₂NatTrans
              ((eqToIso (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec).hom ≫
                (bc₂InSpec D).toFan.insert ⟨i⟩)
              (folk_conj_act_left (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
                ((bc₂InSpec D).toFan.insert_action ⟨i⟩).symm))
        let sumColim : IsColimit sumCofan :=
          Cofan.IsColimit.mk _
            (fun s ↦
              bc₂NatTrans (S := DSum) (T := bc₂DiagramEquiv s.pt)
                (CategoryTheory.Sigma.desc (fun j : ULift.{u + 1} (Fin n) ↦
                  (eqToIso (D.property (WithTerminal.of (Discrete.mk j.down)) PUnit.unit).choose_spec).inv ⋙
                    (s.inj j.down).app PUnit.unit))
                (by
                  refine (bc₂InSpec D).toFan.sum_ext (fun j ↦ ?_)
                  have hcomm := (s.inj j.down).naturality (X := PUnit.unit) (Y := PUnit.unit)
                    (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit)
                  exact folk_eqToIso_inv_comm
                    (D.property (WithTerminal.of (Discrete.mk j.down)) PUnit.unit).choose_spec hcomm) ≫
                (eqToIso (bc₂DiagramEquiv.symm_apply_apply s.pt)).hom)
            (fun s i ↦ by
              ext x; rcases x with ⟨⟩
              have h := (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
              have heq : (eqToIso (bc₂DiagramEquiv.symm_apply_apply s.pt)).hom.app PUnit.unit =
                  𝟙 (s.pt.obj PUnit.unit) := by
                change (eqToHom (bc₂DiagramEquiv.symm_apply_apply s.pt)).app PUnit.unit = _
                rw [eqToHom_app]; rfl
              change ((eqToIso h).hom ≫ (eqToIso h).inv) ⋙ (s.inj i).app PUnit.unit ⋙
                  (eqToIso (bc₂DiagramEquiv.symm_apply_apply s.pt)).hom.app PUnit.unit =
                (s.inj i).app PUnit.unit
              rw [(eqToIso h).hom_inv_id, heq]; rfl)
            (fun s m hm ↦ by
              ext x; rcases x with ⟨⟩
              refine (bc₂InSpec D).toFan.sum_ext (fun j ↦ ?_)
              have h := congrArg (fun η : _ ⟶ s.pt ↦ η.app PUnit.unit) (hm j.down)
              have heq := (D.property (WithTerminal.of (Discrete.mk j.down)) PUnit.unit).choose_spec
              have hspt : (eqToIso (bc₂DiagramEquiv.symm_apply_apply s.pt)).hom.app PUnit.unit =
                  𝟙 (s.pt.obj PUnit.unit) := by
                change (eqToHom (bc₂DiagramEquiv.symm_apply_apply s.pt)).app PUnit.unit = _
                rw [eqToHom_app]; rfl
              change ((eqToIso heq).hom ⋙ (bc₂InSpec D).toFan.insert j) ⋙ m.app PUnit.unit =
                (s.inj j.down).app PUnit.unit at h
              have h' := congrArg ((eqToIso heq).inv ⋙ ·) h
              change ((eqToIso heq).inv ≫ (eqToIso heq).hom) ⋙
                  (bc₂InSpec D).toFan.insert j ⋙ m.app PUnit.unit = _ at h'
              rw [(eqToIso heq).inv_hom_id] at h'
              change (bc₂InSpec D).toFan.insert j ⋙ m.app PUnit.unit =
                ((eqToIso heq).inv ⋙ (s.inj j.down).app PUnit.unit) ⋙
                  (eqToIso (bc₂DiagramEquiv.symm_apply_apply s.pt)).hom.app PUnit.unit
              rw [hspt]
              exact h')
        let _ : toBC₂.{u}.IsEquivalence := toBC₂Equiv.{u}.isEquivalence_functor
        let _ : PreservesColimits toBC₂.{u} := inferInstance
        let sigIso : (∐ (fun i ↦ toBC₂.obj (src i))) ≅ toBC₂.obj (∐ src) :=
          (PreservesCoproduct.iso toBC₂ src).symm
        let colimSrc : IsColimit (toBC₂.mapCocone (colimit.cocone (Discrete.functor src))) :=
          isColimitOfPreserves toBC₂.{u} (colimit.isColimit _)
        let isoSum : toBC₂.obj (∐ src) ≅ bc₂DiagramEquiv.symm DSum :=
          sigIso.symm ≪≫ IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) sumColim
        have hArr : CategoryTheory.Arrow.mk
            (toBC₂.map (Limits.Sigma.desc (fun i : Fin n ↦ (leftLeg i).component SSet.{u + 1} D))) ≅
            CategoryTheory.Arrow.mk (bc₂NatTrans (S := DSum) (T := DZ)
              ((bc₂InSpec D).toFan.input.incl smallArities.{u})
              (Incoming.inclusion_equivariant (bc₂InSpec D).toFan.input.data
                (bc₂InSpec D).toFan.hc (bc₂InSpec D).toFan.input.F (fun _ ↦ rfl)
                (bc₂InSpec D).toFan.input.A (fun _ ↦ rfl))) :=
          CategoryTheory.Arrow.isoMk isoSum (Iso.refl _) (by
            apply colimSrc.hom_ext
            rintro ⟨i⟩
            have h1 : toBC₂.map (Limits.Sigma.ι src i) ≫ isoSum.hom = sumCofan.ι.app ⟨i⟩ := by
              dsimp only [isoSum]
              rw [Iso.trans_hom, Iso.symm_hom]
              have hs : Limits.Sigma.ι (fun j ↦ toBC₂.obj (src j)) i ≫ sigIso.hom =
                  toBC₂.map (Limits.Sigma.ι src i) :=
                ι_comp_sigmaComparison toBC₂ src i
              rw [← hs, Category.assoc, Iso.hom_inv_id_assoc]
              exact IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) sumColim ⟨i⟩
            change toBC₂.map (Limits.Sigma.ι src i) ≫ isoSum.hom ≫ _ =
              toBC₂.map (Limits.Sigma.ι src i) ≫
                toBC₂.map (Limits.Sigma.desc (fun j : Fin n ↦ (leftLeg j).component SSet.{u + 1} D)) ≫ 𝟙 _
            rw [Category.comp_id, ← toBC₂.map_comp, Limits.Sigma.ι_comp_desc,
              ← Category.assoc, h1]
            ext x; rcases x with ⟨⟩
            change _ = component (C := discreteBC₂.{u}) ((leftLeg i).component SSet.{u + 1} D) PUnit.unit
            rw [mkLeg_component, hpLeg_comp]
            rfl)
        exact (HasLiftingProperty.iff_of_arrow_iso_left hArr (toBC₂.map Q)).2
          ((incomingFan_in_folkModelClasses (bc₂InSpec D).toFan (bc₂InSpec D).toFan
            smallArities.{u}).2.2.2.1 (toBC₂.map Q) hQtf)
      trivialFibration D := by
        rw [mkLeg_component, mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
          folkBC₂_isProjectiveModel.fibrations_eq, folkBC₂_isProjectiveModel.weakEquivalences_eq]
        have htf : trivialFibrations FolkCat.{u + 1} (component (qHom D) PUnit.unit) := by
          rw [hq_comp]
          exact ((trivialFibrations FolkCat.{u + 1}).cancel_right_of_respectsIso _ _).2
            (incomingFan_in_folkModelClasses (bc₂InSpec D).toFan (bc₂InSpec D).toFan
              smallArities.{u}).2.1
        obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff _).mp htf
        exact ⟨fun ⟨⟩ ↦ (fibration_iff _).mp hf, fun ⟨⟩ ↦ (weakEquivalence_iff _).mp hw⟩ }⟩

/-- **`closureChunk.{u}` is a genuine `discreteBC₂.{u}`-chunk (`IsDiagramChunk`) of
`FolkCat.{u + 1}`** (discharging the full `IsDiagramChunk` gap of `docs/ledger.csv` row
`A.3.4.14`). -/
theorem isDiagramChunk_closureChunk :
    IsDiagramChunk SSet.{u + 1} discreteBC₂.{u} closureChunk.{u} :=
  ⟨isChunk_closureChunk.{u}, isChunk_diagramsIn_closureChunk.{u}⟩

/-- Lift any simplicial map into `(D(pt) ⟶[SSet] E(pt))` to `(D ⟶[SSet] E)` for diagrams indexed
by `point.{u + 1} SSet.{u + 1}`. -/
def pointDiagramHomLift {D E : EnrichedFunctorCategory SSet.{u + 1}
    (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1}} {K : SSet.{u + 1}}
    (g : K ⟶ (D.toEnrichedFunctor.obj PUnit.unit ⟶[SSet.{u + 1}] E.toEnrichedFunctor.obj PUnit.unit)) :
    K ⟶ (D ⟶[SSet.{u + 1}] E) :=
  (diagramEnrichedHomEquiv D.toEnrichedFunctor E.toEnrichedFunctor K).symm
    ⟨fun ⟨⟩ ↦ g, fun ⟨⟩ ⟨⟩ ↦ by
      have hD : D.toEnrichedFunctor.map PUnit.unit PUnit.unit =
          eId SSet.{u + 1} (D.toEnrichedFunctor.obj PUnit.unit) :=
        (Category.id_comp _).symm.trans (D.toEnrichedFunctor.map_id PUnit.unit)
      have hE : E.toEnrichedFunctor.map PUnit.unit PUnit.unit =
          eId SSet.{u + 1} (E.toEnrichedFunctor.obj PUnit.unit) :=
        (Category.id_comp _).symm.trans (E.toEnrichedFunctor.map_id PUnit.unit)
      rw [hD, hE]
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨k, ⟨⟩⟩
      change (eComp SSet.{u + 1} _ _ _).app m
          ((CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩, g.app m k) =
        (eComp SSet.{u + 1} _ _ _).app m
          (g.app m k, (CategoryTheory.Functor.const _).obj ⟨𝟭 _⟩)
      rw [eComp_const_left_eq_whiskerLeft, eComp_const_right_eq_whiskerRight]
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
      apply Core.hom_ext; apply NatTrans.ext; funext _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl⟩

/-- Constant diagram on `point.{u + 1} SSet.{u + 1}` with value `X : FolkCat.{u + 1}`. -/
def constPointDiagram (X : FolkCat.{u + 1}) :
    EnrichedFunctorCategory SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1} :=
  EnrichedFunctorCategory.of
    { obj _ := X
      map _ _ := eId SSet.{u + 1} X
      map_id _ := Category.id_comp _
      map_comp _ _ _ := by
        change (λ_ (𝟙_ SSet.{u + 1})).hom ≫ eId SSet.{u + 1} X =
          (eId SSet.{u + 1} X ⊗ₘ eId SSet.{u + 1} X) ≫ eComp SSet.{u + 1} X X X
        rw [tensorHom_def', ← leftUnitor_naturality, ← cancel_epi (λ_ _).inv]
        simp }

/-- Construct a morphism in `EnrichedFunctorCategory SSet (point SSet) FolkCat` directly from a
functor between the vertex categories. -/
def pointEnrichedHom {D E : EnrichedFunctorCategory SSet.{u + 1}
    (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1}}
    (f : D.toEnrichedFunctor.obj PUnit.unit ⟶ E.toEnrichedFunctor.obj PUnit.unit) :
    D ⟶ E :=
  homOfOrdinaryComponents (fun ⟨⟩ ↦ f) (fun ⟨⟩ ⟨⟩ ↦ by
    have hD : D.toEnrichedFunctor.map PUnit.unit PUnit.unit =
        eId SSet.{u + 1} (D.toEnrichedFunctor.obj PUnit.unit) :=
      (Category.id_comp _).symm.trans (D.toEnrichedFunctor.map_id PUnit.unit)
    have hE : E.toEnrichedFunctor.map PUnit.unit PUnit.unit =
        eId SSet.{u + 1} (E.toEnrichedFunctor.obj PUnit.unit) :=
      (Category.id_comp _).symm.trans (E.toEnrichedFunctor.map_id PUnit.unit)
    change D.toEnrichedFunctor.map PUnit.unit PUnit.unit ≫ eHomWhiskerLeft SSet.{u + 1} _ f =
      E.toEnrichedFunctor.map PUnit.unit PUnit.unit ≫ eHomWhiskerRight SSet.{u + 1} f _
    rw [hD, hE, folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    change (nerveMap _).app m
        ((CategoryTheory.Functor.const _).obj (Core.mk (𝟭 (D.toEnrichedFunctor.obj PUnit.unit).Carrier))) =
      (nerveMap _).app m
        ((CategoryTheory.Functor.const _).obj (Core.mk (𝟭 (E.toEnrichedFunctor.obj PUnit.unit).Carrier)))
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ ?_)
    rw [nerveMap_whiskerRight_const_map, nerveMap_whiskerLeft_const_map]
    simp)

theorem component_pointEnrichedHom {D E : EnrichedFunctorCategory SSet.{u + 1}
    (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1}}
    (f : D.toEnrichedFunctor.obj PUnit.unit ⟶ E.toEnrichedFunctor.obj PUnit.unit) :
    component (C := point.{u + 1} SSet.{u + 1}) (pointEnrichedHom f) PUnit.unit = f :=
  component_homOfOrdinaryComponents (C := point.{u + 1} SSet.{u + 1}) _ _ PUnit.unit

/-- Category equivalence `EnrichedFunctorCategory SSet (point SSet) FolkCat ≌ FolkCat`. -/
def pointDiagramEquiv :
    EnrichedFunctorCategory SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1} ≌
      FolkCat.{u + 1} where
  functor := EnrichedFunctorCategory.evaluation (V := SSet.{u + 1}) (A := FolkCat.{u + 1})
    (C := point.{u + 1} SSet.{u + 1}) PUnit.unit
  inverse :=
    { obj := constPointDiagram
      map f := pointEnrichedHom f
      map_id _ := ordinaryComponent_ext (fun ⟨⟩ ↦ by
        rw [component_pointEnrichedHom, component_id]; rfl)
      map_comp _ _ := ordinaryComponent_ext (fun ⟨⟩ ↦ by
        rw [component_comp, component_pointEnrichedHom, component_pointEnrichedHom,
          component_pointEnrichedHom]) }
  unitIso := NatIso.ofComponents (fun D ↦
    { hom := pointEnrichedHom (𝟙 _)
      inv := pointEnrichedHom (𝟙 _)
      hom_inv_id := ordinaryComponent_ext (fun ⟨⟩ ↦ by
        rw [component_comp, component_pointEnrichedHom, component_pointEnrichedHom,
          component_id, Category.id_comp]; rfl)
      inv_hom_id := ordinaryComponent_ext (fun ⟨⟩ ↦ by
        rw [component_comp, component_pointEnrichedHom, component_pointEnrichedHom,
          component_id, Category.id_comp]; rfl) })
    (fun f ↦ ordinaryComponent_ext (fun ⟨⟩ ↦ by
      rw [component_comp, component_comp]
      dsimp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map]
      rw [component_pointEnrichedHom, component_pointEnrichedHom, component_pointEnrichedHom,
        Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    dsimp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, Iso.refl_hom,
      EnrichedFunctorCategory.evaluation_map]
    rw [component_pointEnrichedHom, Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    dsimp only [NatIso.ofComponents_hom_app, Iso.refl_hom, EnrichedFunctorCategory.evaluation_map]
    rw [component_pointEnrichedHom]
    exact Category.comp_id _

private theorem isDiagramChunk_point_closureChunk_fan (n : ℕ) :
    Nonempty (FanFactorization SSet.{u + 1}
      (diagramsIn SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) closureChunk.{u}) n) := by
  let P := diagramsIn SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) closureChunk.{u}
  let E := EnrichedFunctorCategory.evaluation (V := SSet.{u + 1}) (A := FolkCat.{u + 1})
    (C := point.{u + 1} SSet.{u + 1}) PUnit.unit
  let _ : E.IsEquivalence := pointDiagramEquiv.{u}.isEquivalence_functor
  let _ : PreservesLimits E := inferInstance
  refine ?_
  · let toAmb (D : Families P (FanShape n)) : Families closureChunk.{u} (FanShape n) :=
      ⟨D.obj ⋙ E, fun j ↦ D.property j PUnit.unit⟩
    let toMaps (D F : Families P (FanShape n)) :
        (D ⟶[SSet.{u + 1}] F) ⟶
          nerve (Outgoing.Fan.Maps (ambientOutSpec (toAmb D)).toFan (ambientOutSpec (toAmb F)).toFan) :=
      { app m := ↾fun x ↦
          let fApex := enrichedHomπ SSet.{u + 1} D.obj F.obj WithInitial.star ≫
            diagramEnrichedHomProjection (D.obj.obj WithInitial.star).toEnrichedFunctor
              (F.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit
          let fTgt (i : Fin n) :=
            enrichedHomπ SSet.{u + 1} D.obj F.obj (WithInitial.of (Discrete.mk i)) ≫
            diagramEnrichedHomProjection (D.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor
              (F.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor PUnit.unit
          let sApex := fApex.app m x
          let sTgt (i : Fin n) := (fTgt i).app m x
          let hAD := (D.property WithInitial.star PUnit.unit).choose_spec
          let hAF := (F.property WithInitial.star PUnit.unit).choose_spec
          let hTD (i : Fin n) := (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          let hTF (i : Fin n) := (F.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          { obj j :=
              { S := (eqToIso hAD).inv ⋙ (sApex.obj j).of ⋙ (eqToIso hAF).hom
                T i := (eqToIso (hTD i.down)).inv ⋙ (sTgt i.down |>.obj j).of ⋙
                  (eqToIso (hTF i.down)).hom
                square i := by
                  have hcond : enrichedHomπ SSet.{u + 1} D.obj F.obj WithInitial.star ≫
                      eHomWhiskerLeft SSet.{u + 1} _ (F.obj.map (WithInitial.homTo (Discrete.mk i.down))) =
                    enrichedHomπ SSet.{u + 1} D.obj F.obj (WithInitial.incl.obj (Discrete.mk i.down)) ≫
                      eHomWhiskerRight SSet.{u + 1} (D.obj.map (WithInitial.homTo (Discrete.mk i.down))) _ :=
                    enrichedHom_condition' SSet.{u + 1} D.obj F.obj (WithInitial.homTo (Discrete.mk i.down))
                  have hcomm := congrArg (· ≫ diagramEnrichedHomProjection
                      (D.obj.obj WithInitial.star).toEnrichedFunctor
                      (F.obj.obj (WithInitial.incl.obj (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hcond
                  simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π] at hcomm
                  rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap] at hcomm
                  have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm m) x
                  have hj : (sApex.obj j).of ⋙
                        component (F.obj.map (WithInitial.homTo (Discrete.mk i.down))) PUnit.unit =
                      component (D.obj.map (WithInitial.homTo (Discrete.mk i.down))) PUnit.unit ⋙
                        (sTgt i.down |>.obj j).of :=
                    congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
                  exact folk_conj_sq hAD (hTD i.down) hAF (hTF i.down) hj.symm
                source := rfl
                target _ := rfl }
            map {j₁ j₂} h :=
              (Functor.isoWhiskerLeft (eqToIso hAD).inv
                  (Functor.isoWhiskerRight (sApex.map h).iso (eqToIso hAF).hom),
                fun i ↦ Functor.isoWhiskerLeft (eqToIso (hTD i.down)).inv
                  (Functor.isoWhiskerRight ((sTgt i.down).map h).iso (eqToIso (hTF i.down)).hom))
            map_id _ := Subsingleton.elim _ _
            map_comp _ _ := Subsingleton.elim _ _ }
        naturality m₁ m₂ θ := by
          apply ConcreteCategory.hom_ext; intro x
          refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply Outgoing.Fan.Maps.ext
          · let π : (D ⟶[SSet.{u + 1}] F) ⟶ _ :=
              enrichedHomπ SSet.{u + 1} D.obj F.obj WithInitial.star ≫
                diagramEnrichedHomProjection (D.obj.obj WithInitial.star).toEnrichedFunctor
                  (F.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit
            have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
            have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
            exact congrArg (fun G ↦ (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).inv ⋙
              G ⋙ (eqToIso (F.property WithInitial.star PUnit.unit).choose_spec).hom) hj
          · funext i
            let π : (D ⟶[SSet.{u + 1}] F) ⟶ _ :=
              enrichedHomπ SSet.{u + 1} D.obj F.obj (WithInitial.of (Discrete.mk i.down)) ≫
                diagramEnrichedHomProjection (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor
                  (F.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit
            have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
            have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
            exact congrArg (fun G ↦
              (eqToIso (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙ G ⋙
              (eqToIso (F.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom) hj }
    let mid : EnrichedFunctor SSet.{u + 1} (Families P (FanShape n))
        (EnrichedFunctorCategory SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1}) :=
      { obj D := constPointDiagram (FolkCat.of ((ambientOutSpec (toAmb D)).toFan.output.Z smallArities.{u}))
        map D F := pointDiagramHomLift (toMaps D F ≫
          Outgoing.Fan.onNerve (ambientOutSpec (toAmb D)).toFan (ambientOutSpec (toAmb F)).toFan
            smallArities.{u})
        map_id D := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          dsimp only [pointDiagramHomLift]
          rw [Category.assoc, diagramEnrichedHomEquiv_symm_projection, diagram_eId_π]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
          have hto : (toMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit) =
              (CategoryTheory.Functor.const _).obj
                (Outgoing.Fan.Maps.unit (ambientOutSpec (toAmb D)).toFan) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Outgoing.Fan.Maps.ext
            · have hid0 : eId SSet.{u + 1} D ≫ enrichedHomπ SSet.{u + 1} D.obj D.obj WithInitial.star =
                  eId SSet.{u + 1} (D.obj.obj WithInitial.star) :=
                enrichedId_π SSet.{u + 1} D.obj WithInitial.star
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithInitial.star).toEnrichedFunctor
                  (D.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property WithInitial.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · funext i
              have hid0 : eId SSet.{u + 1} D ≫
                    enrichedHomπ SSet.{u + 1} D.obj D.obj (WithInitial.of (Discrete.mk i.down)) =
                  eId SSet.{u + 1} (D.obj.obj (WithInitial.of (Discrete.mk i.down))) :=
                enrichedId_π SSet.{u + 1} D.obj (WithInitial.of (Discrete.mk i.down))
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor
                  (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Outgoing.Fan.onNerve _ _ smallArities.{u}).app m
            ((toMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit)) = _
          rw [hto, Outgoing.Fan.onNerve_unit]; rfl
        map_comp D F G := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          dsimp only [pointDiagramHomLift]
          rw [Category.assoc, diagramEnrichedHomEquiv_symm_projection, Category.assoc,
            diagram_eComp_π, tensorHom_comp_tensorHom_assoc,
            diagramEnrichedHomEquiv_symm_projection, diagramEnrichedHomEquiv_symm_projection]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro xy
          have hto : (toMaps D G).app m ((eComp SSet.{u + 1} D F G).app m xy) =
              (nerveMap (Outgoing.Fan.pasting (ambientOutSpec (toAmb D)).toFan
                (ambientOutSpec (toAmb F)).toFan (ambientOutSpec (toAmb G)).toFan)).app m
                (((toMaps D F).app m xy.1).prod' ((toMaps F G).app m xy.2)) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Outgoing.Fan.Maps.ext
            · have hcmp0 : eComp SSet.{u + 1} D F G ≫
                    enrichedHomπ SSet.{u + 1} D.obj G.obj WithInitial.star =
                  (enrichedHomπ SSet.{u + 1} D.obj F.obj WithInitial.star ⊗ₘ
                    enrichedHomπ SSet.{u + 1} F.obj G.obj WithInitial.star) ≫
                    eComp SSet.{u + 1} (D.obj.obj WithInitial.star)
                      (F.obj.obj WithInitial.star) (G.obj.obj WithInitial.star) :=
                enrichedComp_π SSet.{u + 1} D.obj F.obj G.obj WithInitial.star
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithInitial.star).toEnrichedFunctor
                  (G.obj.obj WithInitial.star).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp (D.property WithInitial.star PUnit.unit).choose_spec
                (F.property WithInitial.star PUnit.unit).choose_spec
                (G.property WithInitial.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · funext i
              have hcmp0 : eComp SSet.{u + 1} D F G ≫
                    enrichedHomπ SSet.{u + 1} D.obj G.obj (WithInitial.of (Discrete.mk i.down)) =
                  (enrichedHomπ SSet.{u + 1} D.obj F.obj (WithInitial.of (Discrete.mk i.down)) ⊗ₘ
                    enrichedHomπ SSet.{u + 1} F.obj G.obj (WithInitial.of (Discrete.mk i.down))) ≫
                    eComp SSet.{u + 1} (D.obj.obj (WithInitial.of (Discrete.mk i.down)))
                      (F.obj.obj (WithInitial.of (Discrete.mk i.down)))
                      (G.obj.obj (WithInitial.of (Discrete.mk i.down))) :=
                enrichedComp_π SSet.{u + 1} D.obj F.obj G.obj (WithInitial.of (Discrete.mk i.down))
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor
                  (G.obj.obj (WithInitial.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp
                (D.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (F.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (G.property (WithInitial.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Outgoing.Fan.onNerve _ _ smallArities.{u}).app m
            ((toMaps D G).app m ((eComp SSet.{u + 1} D F G).app m xy)) = _
          rw [hto, ← Outgoing.Fan.onNerve_comp]; rfl }
    let pHom (D : Families P (FanShape n)) : D.obj.obj WithInitial.star ⟶ mid.obj D :=
      pointEnrichedHom
        ((eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).hom ≫
          ((ambientOutSpec (toAmb D)).toFan.output.incl smallArities.{u} :
            FolkCat.of (ambientOutSpec (toAmb D)).toFan.output.X ⟶ E.obj (mid.obj D)))
    have hp_ev (D) : component (pHom D) PUnit.unit =
        (eqToIso (D.property WithInitial.star PUnit.unit).choose_spec).hom ≫
          (ambientOutSpec (toAmb D)).toFan.output.incl smallArities.{u} :=
      component_pointEnrichedHom _
    let qLeg (D : Families P (FanShape n)) (i : Fin n) :
        mid.obj D ⟶ D.obj.obj (WithInitial.of (Discrete.mk i)) :=
      pointEnrichedHom
        (((ambientOutSpec (toAmb D)).toFan.leg smallArities.{u} ⟨i⟩ :
            E.obj (mid.obj D) ⟶ FolkCat.of ((ambientOutSpec (toAmb D)).toFan.Y ⟨i⟩)) ≫
          (eqToIso (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec).inv)
    have hq_ev (D) (i) : component (qLeg D i) PUnit.unit =
        (ambientOutSpec (toAmb D)).toFan.leg smallArities.{u} ⟨i⟩ ≫
          (eqToIso (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec).inv :=
      component_pointEnrichedHom _
    let leftLeg : Leg SSet.{u + 1} (EnrichedChunk.evaluation SSet.{u + 1} P WithInitial.star) mid :=
      mkLeg pHom (fun D F ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation, pointDiagramHomLift]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hp_ev]
        rw [← Category.assoc ((diagramEnrichedHomEquiv _ _ _).symm _),
          diagramEnrichedHomEquiv_symm_projection]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Outgoing.Fan.onNerve_legs (ambientOutSpec (toAmb D)).toFan
          (ambientOutSpec (toAmb F)).toFan smallArities.{u}).1
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((toMaps D F).app m x)
        let _ : Quiver.IsThin ((mid.obj F).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (ambientOutSpec_mid_mem (toAmb F))
        let _ := core_functor_isThin
          (X := ((D.obj.obj WithInitial.star).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((mid.obj F).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_left (D.property WithInitial.star PUnit.unit).choose_spec
          (F.property WithInitial.star PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    let rightLeg (i : Fin n) :
        Leg SSet.{u + 1} mid (EnrichedChunk.evaluation SSet.{u + 1} P (WithInitial.of (Discrete.mk i))) :=
      mkLeg (fun D ↦ qLeg D i) (fun D F ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation, pointDiagramHomLift]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hq_ev]
        rw [← Category.assoc ((diagramEnrichedHomEquiv _ _ _).symm _),
          diagramEnrichedHomEquiv_symm_projection]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Outgoing.Fan.onNerve_legs (ambientOutSpec (toAmb D)).toFan
          (ambientOutSpec (toAmb F)).toFan smallArities.{u}).2 ⟨i⟩
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((toMaps D F).app m x)
        let _ : Quiver.IsThin ((F.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (F.property (WithInitial.of (Discrete.mk i)) PUnit.unit)
        let _ := core_functor_isThin
          (X := ((mid.obj D).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((F.obj.obj (WithInitial.of (Discrete.mk i))).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_right (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          (F.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    refine ⟨{
      middle := mid
      middle_mem D := fun ⟨⟩ ↦ ambientOutSpec_mid_mem (toAmb D)
      left := leftLeg
      right := rightLeg
      factors D i := by
        rw [mkLeg_component, mkLeg_component]
        apply ordinaryComponent_ext; rintro ⟨⟩
        rw [component_comp, hp_ev, hq_ev]
        exact folk_conj_factor (D.property WithInitial.star PUnit.unit).choose_spec
          (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec
          (((ambientOutSpec (toAmb D)).toFan.factors smallArities.{u}).1 ⟨i⟩)
      trivialCofibration D := by
        rw [mkLeg_component, ← fibrations_llp]
        intro K L Q hQ
        rw [folkPoint_isProjectiveModel.fibrations_eq] at hQ
        have hp' : trivialCofibrations FolkCat.{u + 1} (E.map (pHom D)) := by
          change trivialCofibrations FolkCat.{u + 1} (component (pHom D) PUnit.unit)
          rw [hp_ev]
          exact ((trivialCofibrations FolkCat.{u + 1}).cancel_left_of_respectsIso _ _).2
            (outgoingFan_in_folkModelClasses (ambientOutSpec (toAmb D)).toFan
              (ambientOutSpec (toAmb D)).toFan smallArities.{u}).1
        have hLift := folk_lifting_trivCof_fib _ _ hp' (hQ PUnit.unit)
        refine ⟨fun {U V} sq ↦ ?_⟩
        have hsq : CommSq (E.map U) (E.map (pHom D)) (E.map Q) (E.map V) :=
          ⟨by rw [← E.map_comp, ← E.map_comp, sq.w]⟩
        obtain ⟨L'⟩ := (hLift.sq_hasLift hsq).exists_lift
        refine ⟨⟨{
          l := pointEnrichedHom L'.l
          fac_left := ordinaryComponent_ext (fun ⟨⟩ ↦ by
            have hl : component (C := point.{u + 1} SSet.{u + 1})
                (pointEnrichedHom (D := mid.obj D) (E := K) L'.l) PUnit.unit = L'.l :=
              component_pointEnrichedHom (D := mid.obj D) (E := K) L'.l
            rw [component_comp, hl]
            exact L'.fac_left)
          fac_right := ordinaryComponent_ext (fun ⟨⟩ ↦ by
            rw [component_comp, component_pointEnrichedHom]
            exact L'.fac_right) }⟩⟩
      fibration D := by
        rw [folkPoint_isProjectiveModel.fibrations_eq]
        rintro ⟨⟩
        let tgt : Fin n → EnrichedFunctorCategory SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1} :=
          fun i ↦ (EnrichedChunk.evaluation SSet.{u + 1} P (WithInitial.of (Discrete.mk i))).obj D
        let piIso : E.obj (∏ᶜ tgt) ≅ ∏ᶜ (fun i ↦ E.obj (tgt i)) := PreservesProduct.iso E tgt
        let gIso : FolkCat.of (ambientOutSpec (toAmb D)).toFan.output.Y ⟶
            ∏ᶜ (fun i ↦ E.obj (tgt i)) :=
          (folkPiULiftIso (fun i ↦ FolkCat.of
            (closureObj (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose).Carrier)).hom ≫
          Limits.Pi.map (fun i ↦
            (eqToIso (D.property (WithInitial.of (Discrete.mk i)) PUnit.unit).choose_spec).inv)
        have hfac : component (Pi.lift (fun i : Fin n ↦ (rightLeg i).component SSet.{u + 1} D)) PUnit.unit ≫
              piIso.hom =
            ((ambientOutSpec (toAmb D)).toFan.output.proj smallArities.{u} :
              E.obj (mid.obj D) ⟶ FolkCat.of (ambientOutSpec (toAmb D)).toFan.output.Y) ≫ gIso := by
          apply Pi.hom_ext; intro i
          rw [Category.assoc, Category.assoc]
          have h1 : piIso.hom ≫ Pi.π (fun j ↦ E.obj (tgt j)) i = E.map (Pi.π tgt i) :=
            piComparison_comp_π E tgt i
          rw [h1, ← E.map_comp, Pi.lift_comp_π]
          change component ((rightLeg i).component SSet.{u + 1} D) PUnit.unit = _
          dsimp only [gIso]
          rw [mkLeg_component, hq_ev, Category.assoc, Limits.Pi.map_π,
            ← Category.assoc ((folkPiULiftIso _).hom), folkPiULiftIso_hom_π]
          rfl
        have _ : IsIso (gIso ≫ piIso.inv) := inferInstance
        let projF : E.obj (mid.obj D) ⟶ FolkCat.of (ambientOutSpec (toAmb D)).toFan.output.Y :=
          (ambientOutSpec (toAmb D)).toFan.output.proj smallArities.{u}
        have hqEq : component (Pi.lift (fun i : Fin n ↦ (rightLeg i).component SSet.{u + 1} D)) PUnit.unit =
            projF ≫ (gIso ≫ piIso.inv) := by
          have t := congrArg (· ≫ piIso.inv) hfac
          simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using t
        rw [hqEq]
        have hProj : fibrations FolkCat.{u + 1} projF :=
          ((ambientOutSpec (toAmb D)).toFan.factors smallArities.{u}).2.2.2
        exact fun {k l} e ↦
          ((fibrations FolkCat.{u + 1}).cancel_right_of_respectsIso projF (gIso ≫ piIso.inv)).2
            hProj e }⟩

private theorem isDiagramChunk_point_closureChunk_cofan (n : ℕ) :
    Nonempty (CofanFactorization SSet.{u + 1}
      (diagramsIn SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) closureChunk.{u}) n) := by
  let P := diagramsIn SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) closureChunk.{u}
  let E := EnrichedFunctorCategory.evaluation (V := SSet.{u + 1}) (A := FolkCat.{u + 1})
    (C := point.{u + 1} SSet.{u + 1}) PUnit.unit
  let _ : E.IsEquivalence := pointDiagramEquiv.{u}.isEquivalence_functor
  let _ : PreservesColimits E := inferInstance
  refine ?_
  · let toAmb (D : Families P (CofanShape n)) : Families closureChunk.{u} (CofanShape n) :=
      ⟨D.obj ⋙ E, fun j ↦ D.property j PUnit.unit⟩
    let toMaps (D F : Families P (CofanShape n)) :
        (D ⟶[SSet.{u + 1}] F) ⟶
          nerve (Incoming.Fan.Maps (ambientInSpec (toAmb D)).toFan (ambientInSpec (toAmb F)).toFan) :=
      { app m := ↾fun x ↦
          let fApex := enrichedHomπ SSet.{u + 1} D.obj F.obj WithTerminal.star ≫
            diagramEnrichedHomProjection (D.obj.obj WithTerminal.star).toEnrichedFunctor
              (F.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit
          let fSrc (i : Fin n) :=
            enrichedHomπ SSet.{u + 1} D.obj F.obj (WithTerminal.of (Discrete.mk i)) ≫
            diagramEnrichedHomProjection (D.obj.obj (WithTerminal.of (Discrete.mk i))).toEnrichedFunctor
              (F.obj.obj (WithTerminal.of (Discrete.mk i))).toEnrichedFunctor PUnit.unit
          let sApex := fApex.app m x
          let sSrc (i : Fin n) := (fSrc i).app m x
          let hAD := (D.property WithTerminal.star PUnit.unit).choose_spec
          let hAF := (F.property WithTerminal.star PUnit.unit).choose_spec
          let hSD (i : Fin n) := (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          let hSF (i : Fin n) := (F.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          { obj j :=
              { S i := (eqToIso (hSD i.down)).inv ⋙ (sSrc i.down |>.obj j).of ⋙
                  (eqToIso (hSF i.down)).hom
                T := (eqToIso hAD).inv ⋙ (sApex.obj j).of ⋙ (eqToIso hAF).hom
                square i := by
                  have hcond : enrichedHomπ SSet.{u + 1} D.obj F.obj (WithTerminal.incl.obj (Discrete.mk i.down)) ≫
                      eHomWhiskerLeft SSet.{u + 1} _ (F.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) =
                    enrichedHomπ SSet.{u + 1} D.obj F.obj WithTerminal.star ≫
                      eHomWhiskerRight SSet.{u + 1} (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) _ :=
                    enrichedHom_condition' SSet.{u + 1} D.obj F.obj (WithTerminal.homFrom (Discrete.mk i.down))
                  have hcomm := congrArg (· ≫ diagramEnrichedHomProjection
                      (D.obj.obj (WithTerminal.incl.obj (Discrete.mk i.down))).toEnrichedFunctor
                      (F.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit) hcond
                  simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π] at hcomm
                  rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap] at hcomm
                  have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm m) x
                  have hj : (sSrc i.down |>.obj j).of ⋙
                        component (F.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) PUnit.unit =
                      component (D.obj.map (WithTerminal.homFrom (Discrete.mk i.down))) PUnit.unit ⋙
                        (sApex.obj j).of :=
                    congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm
                  exact folk_conj_sq (hSD i.down) hAD (hSF i.down) hAF hj.symm
                source _ := rfl
                target := rfl }
            map {j₁ j₂} h :=
              (fun i ↦ Functor.isoWhiskerLeft (eqToIso (hSD i.down)).inv
                  (Functor.isoWhiskerRight ((sSrc i.down).map h).iso (eqToIso (hSF i.down)).hom),
                Functor.isoWhiskerLeft (eqToIso hAD).inv
                  (Functor.isoWhiskerRight (sApex.map h).iso (eqToIso hAF).hom))
            map_id _ := Subsingleton.elim _ _
            map_comp _ _ := Subsingleton.elim _ _ }
        naturality m₁ m₂ θ := by
          apply ConcreteCategory.hom_ext; intro x
          refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
          apply Incoming.Fan.Maps.ext
          · funext i
            let π : (D ⟶[SSet.{u + 1}] F) ⟶ _ :=
              enrichedHomπ SSet.{u + 1} D.obj F.obj (WithTerminal.of (Discrete.mk i.down)) ≫
                diagramEnrichedHomProjection (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor
                  (F.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit
            have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
            have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
            exact congrArg (fun G ↦
              (eqToIso (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).inv ⋙ G ⋙
              (eqToIso (F.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec).hom) hj
          · let π : (D ⟶[SSet.{u + 1}] F) ⟶ _ :=
              enrichedHomπ SSet.{u + 1} D.obj F.obj WithTerminal.star ≫
                diagramEnrichedHomProjection (D.obj.obj WithTerminal.star).toEnrichedFunctor
                  (F.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit
            have hnat := ConcreteCategory.congr_hom (π.naturality θ) x
            have hj := congrArg (fun c : ComposableArrows (Core _) m₂.unop.len ↦ (c.obj j).of) hnat
            exact congrArg (fun G ↦ (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv ⋙
              G ⋙ (eqToIso (F.property WithTerminal.star PUnit.unit).choose_spec).hom) hj }
    let mid : EnrichedFunctor SSet.{u + 1} (Families P (CofanShape n))
        (EnrichedFunctorCategory SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1}) :=
      { obj D := constPointDiagram (FolkCat.of ((ambientInSpec (toAmb D)).toFan.input.Z smallArities.{u}))
        map D F := pointDiagramHomLift (toMaps D F ≫
          Incoming.Fan.onNerve (ambientInSpec (toAmb D)).toFan (ambientInSpec (toAmb F)).toFan
            smallArities.{u})
        map_id D := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          dsimp only [pointDiagramHomLift]
          rw [Category.assoc, diagramEnrichedHomEquiv_symm_projection, diagram_eId_π]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨⟩
          have hto : (toMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit) =
              (CategoryTheory.Functor.const _).obj
                (Incoming.Fan.Maps.unit (ambientInSpec (toAmb D)).toFan) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Incoming.Fan.Maps.ext
            · funext i
              have hid0 : eId SSet.{u + 1} D ≫
                    enrichedHomπ SSet.{u + 1} D.obj D.obj (WithTerminal.of (Discrete.mk i.down)) =
                  eId SSet.{u + 1} (D.obj.obj (WithTerminal.of (Discrete.mk i.down))) :=
                enrichedId_π SSet.{u + 1} D.obj (WithTerminal.of (Discrete.mk i.down))
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor
                  (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · have hid0 : eId SSet.{u + 1} D ≫ enrichedHomπ SSet.{u + 1} D.obj D.obj WithTerminal.star =
                  eId SSet.{u + 1} (D.obj.obj WithTerminal.star) :=
                enrichedId_π SSet.{u + 1} D.obj WithTerminal.star
              have hid := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithTerminal.star).toEnrichedFunctor
                  (D.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit) hid0
              rw [Category.assoc, diagram_eId_π] at hid
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hid m) PUnit.unit
              exact folk_conj_id (D.property WithTerminal.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Incoming.Fan.onNerve _ _ smallArities.{u}).app m
            ((toMaps D D).app m ((eId SSet.{u + 1} D).app m PUnit.unit)) = _
          rw [hto, Incoming.Fan.onNerve_unit]; rfl
        map_comp D F G := by
          apply diagramEnrichedHom_ext; rintro ⟨⟩
          dsimp only [pointDiagramHomLift]
          rw [Category.assoc, diagramEnrichedHomEquiv_symm_projection, Category.assoc,
            diagram_eComp_π, tensorHom_comp_tensorHom_assoc,
            diagramEnrichedHomEquiv_symm_projection, diagramEnrichedHomEquiv_symm_projection]
          apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro xy
          have hto : (toMaps D G).app m ((eComp SSet.{u + 1} D F G).app m xy) =
              (nerveMap (Incoming.Fan.pasting (ambientInSpec (toAmb D)).toFan
                (ambientInSpec (toAmb F)).toFan (ambientInSpec (toAmb G)).toFan)).app m
                (((toMaps D F).app m xy.1).prod' ((toMaps F G).app m xy.2)) := by
            refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
            apply Incoming.Fan.Maps.ext
            · funext i
              have hcmp0 : eComp SSet.{u + 1} D F G ≫
                    enrichedHomπ SSet.{u + 1} D.obj G.obj (WithTerminal.of (Discrete.mk i.down)) =
                  (enrichedHomπ SSet.{u + 1} D.obj F.obj (WithTerminal.of (Discrete.mk i.down)) ⊗ₘ
                    enrichedHomπ SSet.{u + 1} F.obj G.obj (WithTerminal.of (Discrete.mk i.down))) ≫
                    eComp SSet.{u + 1} (D.obj.obj (WithTerminal.of (Discrete.mk i.down)))
                      (F.obj.obj (WithTerminal.of (Discrete.mk i.down)))
                      (G.obj.obj (WithTerminal.of (Discrete.mk i.down))) :=
                enrichedComp_π SSet.{u + 1} D.obj F.obj G.obj (WithTerminal.of (Discrete.mk i.down))
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor
                  (G.obj.obj (WithTerminal.of (Discrete.mk i.down))).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp
                (D.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (F.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (G.property (WithTerminal.of (Discrete.mk i.down)) PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
            · have hcmp0 : eComp SSet.{u + 1} D F G ≫
                    enrichedHomπ SSet.{u + 1} D.obj G.obj WithTerminal.star =
                  (enrichedHomπ SSet.{u + 1} D.obj F.obj WithTerminal.star ⊗ₘ
                    enrichedHomπ SSet.{u + 1} F.obj G.obj WithTerminal.star) ≫
                    eComp SSet.{u + 1} (D.obj.obj WithTerminal.star)
                      (F.obj.obj WithTerminal.star) (G.obj.obj WithTerminal.star) :=
                enrichedComp_π SSet.{u + 1} D.obj F.obj G.obj WithTerminal.star
              have hcmp := congrArg (· ≫ diagramEnrichedHomProjection
                  (D.obj.obj WithTerminal.star).toEnrichedFunctor
                  (G.obj.obj WithTerminal.star).toEnrichedFunctor PUnit.unit) hcmp0
              rw [Category.assoc, Category.assoc, diagram_eComp_π,
                tensorHom_comp_tensorHom_assoc] at hcmp
              have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp m) xy
              exact folk_conj_comp (D.property WithTerminal.star PUnit.unit).choose_spec
                (F.property WithTerminal.star PUnit.unit).choose_spec
                (G.property WithTerminal.star PUnit.unit).choose_spec
                (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hm)
          change (Incoming.Fan.onNerve _ _ smallArities.{u}).app m
            ((toMaps D G).app m ((eComp SSet.{u + 1} D F G).app m xy)) = _
          rw [hto, ← Incoming.Fan.onNerve_comp]; rfl }
    let pLeg (D : Families P (CofanShape n)) (i : Fin n) :
        D.obj.obj (WithTerminal.of (Discrete.mk i)) ⟶ mid.obj D :=
      pointEnrichedHom
        ((eqToIso (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec).hom ≫
          ((ambientInSpec (toAmb D)).toFan.leg smallArities.{u} ⟨i⟩ :
            FolkCat.of ((ambientInSpec (toAmb D)).toFan.X ⟨i⟩) ⟶ E.obj (mid.obj D)))
    have hp_ev (D) (i) : component (pLeg D i) PUnit.unit =
        (eqToIso (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec).hom ≫
          (ambientInSpec (toAmb D)).toFan.leg smallArities.{u} ⟨i⟩ :=
      component_pointEnrichedHom _
    let qHom (D : Families P (CofanShape n)) : mid.obj D ⟶ D.obj.obj WithTerminal.star :=
      pointEnrichedHom
        (((ambientInSpec (toAmb D)).toFan.input.proj smallArities.{u} :
            E.obj (mid.obj D) ⟶ FolkCat.of (ambientInSpec (toAmb D)).toFan.input.Y) ≫
          (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv)
    have hq_ev (D) : component (qHom D) PUnit.unit =
        (ambientInSpec (toAmb D)).toFan.input.proj smallArities.{u} ≫
          (eqToIso (D.property WithTerminal.star PUnit.unit).choose_spec).inv :=
      component_pointEnrichedHom _
    let leftLeg (i : Fin n) :
        Leg SSet.{u + 1} (EnrichedChunk.evaluation SSet.{u + 1} P (WithTerminal.of (Discrete.mk i))) mid :=
      mkLeg (fun D ↦ pLeg D i) (fun D F ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation, pointDiagramHomLift]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hp_ev]
        rw [← Category.assoc ((diagramEnrichedHomEquiv _ _ _).symm _),
          diagramEnrichedHomEquiv_symm_projection]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Incoming.Fan.onNerve_legs (ambientInSpec (toAmb D)).toFan
          (ambientInSpec (toAmb F)).toFan smallArities.{u}).1 ⟨i⟩
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((toMaps D F).app m x)
        let _ : Quiver.IsThin ((mid.obj F).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (ambientInSpec_mid_mem (toAmb F))
        let _ := core_functor_isThin
          (X := ((D.obj.obj (WithTerminal.of (Discrete.mk i))).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((mid.obj F).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_left (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          (F.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    let rightLeg : Leg SSet.{u + 1} mid (EnrichedChunk.evaluation SSet.{u + 1} P WithTerminal.star) :=
      mkLeg qHom (fun D F ↦ by
        apply diagramEnrichedHom_ext; rintro ⟨⟩
        dsimp only [mid, EnrichedChunk.evaluation, pointDiagramHomLift]
        simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π, hq_ev]
        rw [← Category.assoc ((diagramEnrichedHomEquiv _ _ _).symm _),
          diagramEnrichedHomEquiv_symm_projection]
        rw [folk_eHomWhiskerLeft_eq_nerveMap, folk_eHomWhiskerRight_eq_nerveMap]
        have hlegs := (Incoming.Fan.onNerve_legs (ambientInSpec (toAmb D)).toFan
          (ambientInSpec (toAmb F)).toFan smallArities.{u}).2
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
        have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hlegs m)
          ((toMaps D F).app m x)
        let _ : Quiver.IsThin ((F.obj.obj WithTerminal.star).toEnrichedFunctor.obj PUnit.unit).Carrier :=
          closureChunk_isThin (F.property WithTerminal.star PUnit.unit)
        let _ := core_functor_isThin
          (X := ((mid.obj D).toEnrichedFunctor.obj PUnit.unit).Carrier)
          (Y := ((F.obj.obj WithTerminal.star).toEnrichedFunctor.obj PUnit.unit).Carrier)
        refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        apply congrArg Core.mk
        exact folk_conj_right (D.property WithTerminal.star PUnit.unit).choose_spec
          (F.property WithTerminal.star PUnit.unit).choose_spec
          (congrArg (fun c : ComposableArrows (Core _) m.unop.len ↦ (c.obj j).of) hl))
    refine ⟨{
      middle := mid
      middle_mem D := fun ⟨⟩ ↦ ambientInSpec_mid_mem (toAmb D)
      left := leftLeg
      right := rightLeg
      factors D i := by
        rw [mkLeg_component, mkLeg_component]
        apply ordinaryComponent_ext; rintro ⟨⟩
        rw [component_comp, hp_ev, hq_ev]
        exact folk_conj_factor (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec
          (D.property WithTerminal.star PUnit.unit).choose_spec
          (((ambientInSpec (toAmb D)).toFan.factors smallArities.{u}).1 ⟨i⟩)
      cofibration D := by
        rw [← trivialFibrations_llp]
        intro K L Q hQ
        obtain ⟨hQf, hQw⟩ := (mem_trivialFibrations_iff Q).mp hQ
        rw [fibration_iff, folkPoint_isProjectiveModel.fibrations_eq] at hQf
        rw [weakEquivalence_iff, folkPoint_isProjectiveModel.weakEquivalences_eq] at hQw
        let src : Fin n → EnrichedFunctorCategory SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) FolkCat.{u + 1} :=
          fun i ↦ (EnrichedChunk.evaluation SSet.{u + 1} P (WithTerminal.of (Discrete.mk i))).obj D
        let sigIso : (∐ (fun i ↦ E.obj (src i))) ≅ E.obj (∐ src) :=
          (PreservesCoproduct.iso E src).symm
        let pAll := Limits.Sigma.desc (fun i : Fin n ↦ (leftLeg i).component SSet.{u + 1} D)
        let fIso : (∐ (fun i ↦ E.obj (src i))) ⟶ FolkCat.of (ambientInSpec (toAmb D)).toFan.input.X :=
          Limits.Sigma.map (fun i ↦
              (eqToIso (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose_spec).hom) ≫
            (folkSigmaULiftIso (fun i ↦ FolkCat.of
              (closureObj (D.property (WithTerminal.of (Discrete.mk i)) PUnit.unit).choose).Carrier)).inv
        have hfac : sigIso.hom ≫ E.map pAll =
            fIso ≫
              ((ambientInSpec (toAmb D)).toFan.input.incl smallArities.{u} :
                FolkCat.of (ambientInSpec (toAmb D)).toFan.input.X ⟶ E.obj (mid.obj D)) := by
          apply Limits.Sigma.hom_ext; intro i
          rw [← Category.assoc]
          have h1 : Limits.Sigma.ι (fun j ↦ E.obj (src j)) i ≫ sigIso.hom =
              E.map (Limits.Sigma.ι src i) :=
            ι_comp_sigmaComparison E src i
          rw [h1, ← E.map_comp, Limits.Sigma.ι_comp_desc]
          change component ((leftLeg i).component SSet.{u + 1} D) PUnit.unit = _
          dsimp only [fIso]
          rw [mkLeg_component, hp_ev, ← Category.assoc, ← Category.assoc, Limits.Sigma.ι_map,
            Category.assoc, Category.assoc, ← Category.assoc (Limits.Sigma.ι _ i),
            folkSigmaULiftIso_ι_inv]
          rfl
        have _ : IsIso (sigIso.inv ≫ fIso) := inferInstance
        have hp' : cofibrations FolkCat.{u + 1} (E.map pAll) := by
          let inclF : FolkCat.of (ambientInSpec (toAmb D)).toFan.input.X ⟶ E.obj (mid.obj D) :=
            (ambientInSpec (toAmb D)).toFan.input.incl smallArities.{u}
          have hEq : E.map pAll = (sigIso.inv ≫ fIso) ≫ inclF := by
            have t := congrArg (sigIso.inv ≫ ·) hfac
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at t
            rw [Category.assoc]
            exact t
          rw [hEq]
          have hIncl : cofibrations FolkCat.{u + 1} inclF :=
            ((ambientInSpec (toAmb D)).toFan.factors smallArities.{u}).2.1
          exact ((cofibrations FolkCat.{u + 1}).cancel_left_of_respectsIso (sigIso.inv ≫ fIso) inclF).2
            hIncl
        have hQtf : trivialFibrations FolkCat.{u + 1} (E.map Q) :=
          (mem_trivialFibrations_iff _).mpr ⟨(fibration_iff _).mpr (hQf PUnit.unit),
            (weakEquivalence_iff _).mpr (hQw PUnit.unit)⟩
        have hLift := folk_lifting_cof_trivFib _ _ hp' hQtf
        refine ⟨fun {U V} sq ↦ ?_⟩
        have hsq : CommSq (E.map U) (E.map pAll) (E.map Q) (E.map V) :=
          ⟨by rw [← E.map_comp, ← E.map_comp, sq.w]⟩
        obtain ⟨L'⟩ := (hLift.sq_hasLift hsq).exists_lift
        refine ⟨⟨{
          l := pointEnrichedHom L'.l
          fac_left := ordinaryComponent_ext (fun ⟨⟩ ↦ by
            have hl : component (C := point.{u + 1} SSet.{u + 1})
                (pointEnrichedHom (D := mid.obj D) (E := K) L'.l) PUnit.unit = L'.l :=
              component_pointEnrichedHom (D := mid.obj D) (E := K) L'.l
            rw [component_comp, hl]
            exact L'.fac_left)
          fac_right := ordinaryComponent_ext (fun ⟨⟩ ↦ by
            rw [component_comp, component_pointEnrichedHom]
            exact L'.fac_right) }⟩⟩
      trivialFibration D := by
        rw [mkLeg_component, mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
          folkPoint_isProjectiveModel.fibrations_eq, folkPoint_isProjectiveModel.weakEquivalences_eq]
        have htf : trivialFibrations FolkCat.{u + 1} (component (qHom D) PUnit.unit) := by
          rw [hq_ev]
          exact ((trivialFibrations FolkCat.{u + 1}).cancel_right_of_respectsIso _ _).2
            (incomingFan_in_folkModelClasses (ambientInSpec (toAmb D)).toFan
              (ambientInSpec (toAmb D)).toFan smallArities.{u}).2.1
        obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff _).mp htf
        exact ⟨fun ⟨⟩ ↦ (fibration_iff _).mp hf, fun ⟨⟩ ↦ (weakEquivalence_iff _).mp hw⟩ }⟩

/-- `closureChunk.{u}` is also a `(point.{u + 1} SSet.{u + 1})`-chunk of `FolkCat.{u + 1}` (used
for the cofibrant-index positive contrast on the exact same model category and chunk). -/
theorem isDiagramChunk_point_closureChunk :
    IsDiagramChunk SSet.{u + 1} (point.{u + 1} SSet.{u + 1}) closureChunk.{u} :=
  ⟨isChunk_closureChunk.{u},
    ⟨isDiagramChunk_point_closureChunk_fan.{u}, isDiagramChunk_point_closureChunk_cofan.{u}⟩⟩

end ClosureChunkDischarge
/-! ### 4. End-to-end refutation on the Book's own `EvaluationMap.compChunkEvaluation` -/

section BookRefutation

attribute [local instance] folkBC₂Model

/-- Strict `C₂` swap endofunctor on `Discrete (ULift.{u + 1} Bool)`. -/
def boolSwapFunctor : Discrete (ULift.{u + 1} Bool) ⥤ Discrete (ULift.{u + 1} Bool) where
  obj x := ⟨⟨!x.as.down⟩⟩
  map {x y} h := eqToHom (by have heq : x = y := Discrete.ext (Discrete.eq_of_hom h); subst heq; rfl)
  map_id _ := rfl
  map_comp _ _ := Subsingleton.elim _ _

theorem boolSwapFunctor_sq : boolSwapFunctor.{u} ⋙ boolSwapFunctor.{u} = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun ⟨⟨b⟩⟩ ↦ by cases b <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The free `C₂`-transposition diagram on `Discrete (ULift.{u + 1} Bool)` in
`EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1}`. -/
def freeTranspositionDiagram :
    EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1} :=
  bc₂EnrichedDiagramEquiv.symm
    ⟨FolkCat.of (Discrete (ULift.{u + 1} Bool)), boolSwapFunctor.{u}, boolSwapFunctor_sq.{u}⟩

theorem isFibrant_freeTranspositionDiagram : IsFibrant freeTranspositionDiagram.{u} :=
  isFibrant_of_values folkEnrichedTensors.{u + 1} folkBC₂_isProjectiveModel.fibrations_eq
    freeTranspositionDiagram.{u} (fun _ ↦ folk_isFibrant _)

theorem isCofibrant_freeTranspositionDiagram : IsCofibrant freeTranspositionDiagram.{u} := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro K L Q hQ
  obtain ⟨hQf, hQw⟩ := (mem_trivialFibrations_iff Q).mp hQ
  rw [fibration_iff, folkBC₂_isProjectiveModel.fibrations_eq] at hQf
  rw [weakEquivalence_iff, folkBC₂_isProjectiveModel.weakEquivalences_eq] at hQw
  have hQtf : trivialFibrations FolkCat.{u + 1} (component Q PUnit.unit) :=
    (mem_trivialFibrations_iff _).mpr ⟨(fibration_iff _).mpr (hQf PUnit.unit),
      (weakEquivalence_iff _).mpr (hQw PUnit.unit)⟩
  obtain ⟨hQsurj, _⟩ := (folkTrivialFibration_iff (component Q PUnit.unit)).mp hQtf
  let KA := (bc₂EnrichedDiagramEquiv K).A
  let LA := (bc₂EnrichedDiagramEquiv L).A
  have hQcomm : KA ⋙ component Q PUnit.unit = component Q PUnit.unit ⋙ LA :=
    (toBC₂.map Q).naturality (X := PUnit.unit) (Y := PUnit.unit)
      (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit)
  refine ⟨fun {U V} sq ↦ ?_⟩
  let VF := component V PUnit.unit
  have hVcomm : boolSwapFunctor.{u} ⋙ VF = VF ⋙ LA :=
    (toBC₂.map V).naturality (X := PUnit.unit) (Y := PUnit.unit)
      (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit)
  let x₀ : (K.toEnrichedFunctor.obj PUnit.unit).Carrier :=
    (hQsurj (VF.obj ⟨⟨false⟩⟩)).choose
  have hx₀ : (component Q PUnit.unit).obj x₀ = VF.obj ⟨⟨false⟩⟩ :=
    (hQsurj (VF.obj ⟨⟨false⟩⟩)).choose_spec
  let H : Discrete (ULift.{u + 1} Bool) ⥤ (K.toEnrichedFunctor.obj PUnit.unit).Carrier :=
    { obj b := if b.as.down then KA.obj x₀ else x₀
      map {a b} f := eqToHom (by
        have heq : a = b := Discrete.ext (Discrete.eq_of_hom f)
        subst heq; rfl)
      map_id _ := rfl
      map_comp {a b c} f g := by
        have h1 : a = b := Discrete.ext (Discrete.eq_of_hom f)
        have h2 : b = c := Discrete.ext (Discrete.eq_of_hom g)
        subst h1; subst h2; simp }
  have hHcomm : boolSwapFunctor.{u} ⋙ H = H ⋙ KA := by
    refine CategoryTheory.Functor.ext (fun ⟨⟨b⟩⟩ ↦ ?_) (fun a b f ↦ ?_)
    · cases b
      · rfl
      · exact (Functor.congr_obj (bc₂EnrichedDiagramEquiv K).aa x₀).symm
    · have hab : a = b := Discrete.ext (Discrete.eq_of_hom f)
      subst hab
      rcases a with ⟨⟨_ | _⟩⟩ <;> simp [H, boolSwapFunctor]
  have hHQ : H ⋙ component Q PUnit.unit = VF := by
    refine CategoryTheory.Functor.ext (fun ⟨⟨b⟩⟩ ↦ ?_) (fun a b f ↦ ?_)
    · cases b
      · exact hx₀
      · change (component Q PUnit.unit).obj (KA.obj x₀) = VF.obj ⟨⟨true⟩⟩
        have h1 := Functor.congr_obj hQcomm x₀
        have h2 := Functor.congr_obj hVcomm ⟨⟨false⟩⟩
        exact h1.trans ((congrArg LA.obj hx₀).trans h2.symm)
    · have hab : a = b := Discrete.ext (Discrete.eq_of_hom f)
      subst hab
      have hf : f = 𝟙 a := Subsingleton.elim _ _
      subst hf
      simp
  let Hmor : freeTranspositionDiagram.{u} ⟶ K :=
    bc₂EnrichedHom (D := freeTranspositionDiagram.{u}) (E := K) H hHcomm
  refine ⟨⟨{
    l := Hmor
    fac_left := initial.hom_ext _ _
    fac_right := by
      apply ordinaryComponent_ext; rintro ⟨⟩
      rw [component_comp, component_bc₂EnrichedHom]
      exact hHQ }⟩⟩

/-- Explicit categorical equivalence `Discrete (ULift.{u + 1} Bool) ≌ SeedWCarrier.{u}`. -/
def discreteBoolEquivSeedW : Discrete (ULift.{u + 1} Bool) ≌ SeedWCarrier.{u} where
  functor :=
    { obj b := if b.as.down then ⟨W.pair false⟩ else ⟨W.single⟩
      map {a b} f := eqToHom (by have h : a = b := Discrete.ext (Discrete.eq_of_hom f); subst h; rfl)
      map_id _ := rfl
      map_comp _ _ := Subsingleton.elim _ _ }
  inverse :=
    { obj w := ⟨⟨component w.down⟩⟩
      map {x y} f := Discrete.eqToHom (congrArg ULift.up (show WArrow x.down y.down from f.down).down)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun ⟨⟨b⟩⟩ ↦ by cases b <;> exact Iso.refl _)
    (fun {a b} f ↦ by
      have h : a = b := Discrete.ext (Discrete.eq_of_hom f)
      subst h
      cases a with | mk a => cases a with | up b => cases b <;> rfl)
  counitIso := NatIso.ofComponents (fun ⟨w⟩ ↦
    { hom := ⟨⟨by cases w <;> rfl⟩⟩
      inv := ⟨⟨by cases w <;> rfl⟩⟩
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ })
    (fun _ ↦ Subsingleton.elim _ _)

theorem freeTranspositionDiagram_vertex_equiv_seedW :
    Nonempty ((weakEquivalences FolkCat.{u + 1}).Q.obj
      (freeTranspositionDiagram.{u}.toEnrichedFunctor.obj PUnit.unit) ≅
      (weakEquivalences FolkCat.{u + 1}).Q.obj (FolkCat.of SeedWCarrier.{u})) :=
  ⟨Localization.isoOfHom (weakEquivalences FolkCat.{u + 1}).Q (weakEquivalences FolkCat.{u + 1})
    (discreteBoolEquivSeedW.{u}.functor :
      FolkCat.of (Discrete (ULift.{u + 1} Bool)) ⟶ FolkCat.of SeedWCarrier.{u})
    (show discreteBoolEquivSeedW.{u}.functor.IsEquivalence from inferInstance)⟩

/-- **Statement `(†)` fails for `discreteBC₂.{u}` and `closureChunk.{u}`** in `FolkCat.{u + 1}`. -/
theorem not_hasChunkDiagramRepresentatives_closureChunk :
    ¬ HasChunkDiagramRepresentatives discreteBC₂.{u} closureChunk.{u} := by
  intro hRep
  obtain ⟨G, ⟨hGmem, hGc, hGf⟩, ⟨e⟩⟩ :=
    hRep freeTranspositionDiagram.{u}
      isCofibrant_freeTranspositionDiagram.{u}
      isFibrant_freeTranspositionDiagram.{u}
      (fun ⟨⟩ ↦ ⟨FolkCat.of SeedWCarrier.{u}, closureChunk_seedW.{u},
        freeTranspositionDiagram_vertex_equiv_seedW.{u}⟩)
  let _ : IsCofibrant freeTranspositionDiagram.{u} := isCofibrant_freeTranspositionDiagram.{u}
  let _ : IsFibrant G := hGf
  obtain ⟨α, hα⟩ := map_surjective_of_isLocalization
    (weakEquivalences (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1})).Q
    freeTranspositionDiagram.{u} G e.hom
  have hIsoQ : IsIso ((weakEquivalences
      (EnrichedFunctorCategory SSet.{u + 1} discreteBC₂.{u} FolkCat.{u + 1})).Q.map α) := by
    rw [hα]; infer_instance
  have hW : weakEquivalences _ α :=
    (weakEquivalence_iff _).mp ((weakEquivalence_iff_localization_isIso α).2 hIsoQ)
  rw [folkBC₂_isProjectiveModel.weakEquivalences_eq] at hW
  let F : Discrete (ULift.{u + 1} Bool) ⥤ (G.toEnrichedFunctor.obj PUnit.unit).Carrier :=
    component α PUnit.unit
  have hFeq : F.IsEquivalence := hW PUnit.unit
  have hFull : F.Full := hFeq.full
  let GA := (bc₂EnrichedDiagramEquiv G).A
  have hFcomm : boolSwapFunctor.{u} ⋙ F = F ⋙ GA :=
    (toBC₂.map α).naturality (X := PUnit.unit) (Y := PUnit.unit)
      (⟨true⟩ : (PUnit.unit : BC₂.{u + 1}) ⟶ PUnit.unit)
  have hGun : UnequalChunkObj (G.toEnrichedFunctor.obj PUnit.unit) :=
    closureChunk_unequal (hGmem PUnit.unit)
  have hGAid : boolAction hGun hGun GA = _root_.id :=
    boolAction_strictInvolution_eq_id hGun GA (bc₂EnrichedDiagramEquiv G).aa
  have hCompEq : unequalCompEquiv hGun (Quot.mk _ (F.obj ⟨⟨true⟩⟩)) =
      unequalCompEquiv hGun (Quot.mk _ (F.obj ⟨⟨false⟩⟩)) := by
    have h1 : F.obj ⟨⟨true⟩⟩ = GA.obj (F.obj ⟨⟨false⟩⟩) :=
      Functor.congr_obj hFcomm ⟨⟨false⟩⟩
    rw [h1]
    have h2 := congrFun hGAid (unequalCompEquiv hGun (Quot.mk _ (F.obj ⟨⟨false⟩⟩)))
    dsimp only [boolAction, Function.comp_apply, _root_.id] at h2
    rw [Equiv.symm_apply_apply] at h2
    exact h2
  have hHom : Nonempty (F.obj ⟨⟨true⟩⟩ ⟶ F.obj ⟨⟨false⟩⟩) := by
    have hQuot : (Quot.mk (fun a b : (G.toEnrichedFunctor.obj PUnit.unit).Carrier ↦ Nonempty (a ⟶ b))
        (F.obj ⟨⟨true⟩⟩) : CatComponents _) =
      Quot.mk _ (F.obj ⟨⟨false⟩⟩) :=
      (unequalCompEquiv hGun).injective hCompEq
    let p := hGun.choose_spec.choose
    have hc : ∀ x y : (G.toEnrichedFunctor.obj PUnit.unit).Carrier,
        Nonempty (x ⟶ y) ↔ p x = p y := hGun.choose_spec.choose_spec.2.1
    exact (hc _ _).mpr hCompEq
  obtain ⟨g⟩ := hHom
  obtain ⟨u, _⟩ := hFull.map_surjective g
  have htf : (⟨true⟩ : ULift.{u + 1} Bool) = ⟨false⟩ := Discrete.eq_of_hom u
  have hbf : true = false := congrArg ULift.down htf
  cases hbf

/-- **End-to-end refutation of printed HTT Corollary A.3.4.14 on the Book's own
`EvaluationMap.compChunkEvaluation` (Hub `#3400`)**: for `S = SSet.{u + 1}` (`isExcellentModelCategory_kan`),
`A = FolkCat.{u + 1}` (`folk_isCombinatorialModelCategory`, `folk_isEnrichedModelCategory`),
`C = discreteBC₂.{u}` (`folkBC₂_isProjectiveModel`), and `U = closureChunk.{u}`
(`isDiagramChunk_closureChunk`), `compChunkEvaluation` fails to be surjective already at the
terminal test category `D = point.{u + 1} SSet.{u + 1}`. -/
theorem not_surjective_compChunkEvaluation_point_closureChunk :
    ¬ Function.Surjective
      (compChunkEvaluation isExcellentModelCategory_kan.{u + 1}
        folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
        discreteBC₂.{u} folkBC₂_isProjectiveModel.{u} closureChunk.{u}
        (point.{u + 1} SSet.{u + 1})) :=
  fun hSurj ↦ not_hasChunkDiagramRepresentatives_closureChunk.{u}
    (hasChunkDiagramRepresentatives_of_surjective_point
      isExcellentModelCategory_kan.{u + 1}
      folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
      discreteBC₂.{u} folkBC₂_isProjectiveModel.{u} closureChunk.{u}
      isDiagramChunk_closureChunk.{u} hSurj)

/-- End-to-end refutation of bijectivity of `EvaluationMap.compChunkEvaluation` for
`FolkCat.{u + 1}`, `discreteBC₂.{u}`, and `closureChunk.{u}` at `D = point.{u + 1} SSet.{u + 1}`. -/
theorem not_bijective_compChunkEvaluation_closureChunk :
    ¬ Function.Bijective
      (compChunkEvaluation isExcellentModelCategory_kan.{u + 1}
        folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
        discreteBC₂.{u} folkBC₂_isProjectiveModel.{u} closureChunk.{u}
        (point.{u + 1} SSet.{u + 1})) :=
  fun hBij ↦ not_surjective_compChunkEvaluation_point_closureChunk.{u} hBij.2

end BookRefutation

/-! ### 5. Positive moving contrasts & negative controls -/

section PositiveContrasts

attribute [local instance] folkBC₂Model folkPointModel

/-- The homotopy saturation of `closureChunk.{u}` in `FolkCat.{u + 1}`. -/
def closureChunkSaturation : ObjectProperty FolkCat.{u + 1} :=
  fun X ↦ ∃ Y, closureChunk.{u} Y ∧
    Nonempty ((weakEquivalences FolkCat.{u + 1}).Q.obj X ≅
      (weakEquivalences FolkCat.{u + 1}).Q.obj Y)

theorem isHomotopySaturated_closureChunkSaturation :
    IsHomotopySaturated closureChunkSaturation.{u} := by
  intro X Z ⟨Y, hY, ⟨eXY⟩⟩ ⟨eXZ⟩
  exact ⟨Y, hY, ⟨eXZ.symm ≪≫ eXY⟩⟩

theorem closureChunk_le_saturation : closureChunk.{u} ≤ closureChunkSaturation.{u} :=
  fun X hX ↦ ⟨X, hX, ⟨Iso.refl _⟩⟩

/-- Moving contrast: the obstructing `freeTranspositionDiagram` DOES belong to
`diagramsIn SSet discreteBC₂ closureChunkSaturation`. -/
theorem freeTranspositionDiagram_mem_saturation :
    diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunkSaturation.{u}
      freeTranspositionDiagram.{u} :=
  fun ⟨⟩ ↦ ⟨FolkCat.of SeedWCarrier.{u}, closureChunk_seedW.{u},
    freeTranspositionDiagram_vertex_equiv_seedW.{u}⟩

/-- **Saturated-chunk repair (arbitrary non-cofibrant `discreteBC₂.{u}`)**:
`closureChunkSaturation.{u}` is automatically a `discreteBC₂.{u}`-chunk of `FolkCat.{u + 1}`. -/
theorem isDiagramChunk_closureChunkSaturation :
    IsDiagramChunk SSet.{u + 1} discreteBC₂.{u} closureChunkSaturation.{u} :=
  isDiagramChunk_of_isHomotopySaturated isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    discreteBC₂.{u} folkBC₂_isProjectiveModel.{u}
    isHomotopySaturated_closureChunkSaturation.{u}

/-- **Saturated-chunk repair (bijectivity on non-cofibrant `discreteBC₂.{u}`)**:
`compEvaluation` restricts to a bijection between classes supported in
`diagramsIn SSet discreteBC₂ closureChunkSaturation` and classes supported in
`closureChunkSaturation`, for every small `D`. -/
theorem bijective_compEvaluation_closureChunkSaturation
    (D : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :
    Set.BijOn
      (compEvaluation isExcellentModelCategory_kan.{u + 1}
        folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
        discreteBC₂.{u} folkBC₂_isProjectiveModel.{u} D)
      (BifibrantHomSupportedIn isExcellentModelCategory_kan.{u + 1} D
        (diagramsIn SSet.{u + 1} discreteBC₂.{u} closureChunkSaturation.{u}))
      (BifibrantHomSupportedIn isExcellentModelCategory_kan.{u + 1}
        (tensorObj SSet.{u + 1} discreteBC₂.{u} D) closureChunkSaturation.{u}) :=
  bijective_compEvaluation_of_isHomotopySaturated isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    discreteBC₂.{u} folkBC₂_isProjectiveModel.{u}
    isHomotopySaturated_closureChunkSaturation.{u} D

/-- **Cofibrant-index repair on the SAME `FolkCat.{u + 1}` and `closureChunk.{u}`**:
replacing non-cofibrant `discreteBC₂.{u}` by cofibrant `point.{u + 1} SSet.{u + 1}` restores
bijectivity of `EvaluationMap.compChunkEvaluation` for every small `D`. -/
theorem bijective_compChunkEvaluation_point_closureChunk
    (D : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :
    Function.Bijective
      (compChunkEvaluation isExcellentModelCategory_kan.{u + 1}
        folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
        (point.{u + 1} SSet.{u + 1}) folkPoint_isProjectiveModel.{u}
        closureChunk.{u} D) :=
  bijective_compChunkEvaluation_of_isCofibrant isExcellentModelCategory_kan.{u + 1}
    folk_isCombinatorialModelCategory.{u + 1} folk_isEnrichedModelCategory.{u + 1}
    (point.{u + 1} SSet.{u + 1}) folkPoint_isProjectiveModel.{u}
    (isCofibrant_point_of_isExcellent isExcellentModelCategory_kan.{u + 1})
    closureChunk.{u} isDiagramChunk_point_closureChunk.{u} D

/-! #### `@Yonoha`'s orbit-cardinality criterion (`Bad` vs `Good`) and sharp 4-object bound -/

/-- The asymmetric 3-object fiber family `{0} ⊔ {1, 2}` (`#false = 1`, `#true = 2`). -/
def badFiber (b : Bool) : Type :=
  if b then Fin 2 else Fin 1

/-- The symmetric 4-object fiber family `{0, 1} ⊔ {2, 3}` (`#false = 2`, `#true = 2`). -/
def goodFiber (_ : Bool) : Type :=
  Fin 2

/-- Negative control: `badFiber` (`{0} ⊔ {1, 2}`) admits NO strict `Equiv.Perm Bool`-action lifting
the component swap. -/
theorem not_strictLift_badFiber :
    ¬ (∃ A : MulAction (Equiv.Perm Bool) (Σ b, badFiber b),
        ∀ (g : Equiv.Perm Bool) (x : Σ b, badFiber b), (A.smul g x).1 = g • x.1) := by
  rw [strictLift_iff_orbitCardInvariant]
  intro h
  have h1 := h (Equiv.swap false true) false
  have hswap : (Equiv.swap false true : Equiv.Perm Bool) • false = true :=
    Equiv.swap_apply_left false true
  rw [hswap] at h1
  change Cardinal.mk (Fin 2) = Cardinal.mk (Fin 1) at h1
  simp at h1

/-- Moving positive contrast: `goodFiber` (`{0, 1} ⊔ {2, 3}`) satisfies `OrbitCardInvariant` and
carries a strict moving `Equiv.Perm Bool`-action swapping components. -/
theorem exists_moving_strictLift_goodFiber :
    OrbitCardInvariant (G := Equiv.Perm Bool) goodFiber ∧
    ∃ (h : OrbitCardInvariant (G := Equiv.Perm Bool) goodFiber),
      ((strictActionFunctor (P := goodFiber) h (Equiv.swap false true)).obj ⟨false, (0 : Fin 2)⟩).i = true := by
  have hInv : OrbitCardInvariant (G := Equiv.Perm Bool) goodFiber := fun _ _ ↦ rfl
  exact ⟨hInv, hInv, Equiv.swap_apply_left false true⟩

/-- Sharp minimal enlargement bound (`@Yonoha`, `#3400#issuecomment-7948787955` &
`#3400#issuecomment-8045009596`): any object-injective component-preserving enlargement of
`badFiber` (`{0} ⊔ {1, 2}`) carrying a strict `C₂` swap has total object cardinality at least `4`
(achieved sharply by `goodFiber`, `#(Σ b, goodFiber b) = 4`). -/
theorem badFiber_enlargement_card_ge_four {Q : Bool → Type}
    (j : ∀ b, badFiber b → Q b) (hj : ∀ b, Function.Injective (j b))
    (A : MulAction (Equiv.Perm Bool) (Σ b, Q b))
    (hA : ∀ (g : Equiv.Perm Bool) (x : Σ b, Q b), (A.smul g x).1 = g • x.1) :
    (4 : Cardinal.{0}) ≤ Cardinal.mk (Σ b, Q b) ∧
    Cardinal.mk (Σ b, goodFiber b) = 4 := by
  have h0 : (2 : Cardinal.{0}) ≤ Cardinal.mk (Q false) := by
    have h := enlargement_orbit_card_le badFiber j hj A hA (Equiv.swap false true) false
    have hswap : (Equiv.swap false true : Equiv.Perm Bool) • false = true :=
      Equiv.swap_apply_left false true
    rw [hswap] at h
    simpa [badFiber] using h
  have h1 : (2 : Cardinal.{0}) ≤ Cardinal.mk (Q true) := by
    have h := enlargement_orbit_card_le badFiber j hj A hA 1 true
    simpa [badFiber] using h
  have mk_sigma_bool : ∀ (R : Bool → Type),
      Cardinal.mk (Σ b, R b) = Cardinal.mk (R false) + Cardinal.mk (R true) := fun R ↦ by
    let toSum : (Σ b, R b) → R false ⊕ R true := fun x ↦ by
      rcases x with ⟨_ | _, r⟩
      · exact Sum.inl r
      · exact Sum.inr r
    let ofSum : R false ⊕ R true → Σ b, R b := fun s ↦ by
      rcases s with r | r
      · exact ⟨false, r⟩
      · exact ⟨true, r⟩
    have he : (Σ b, R b) ≃ R false ⊕ R true :=
      ⟨toSum, ofSum, fun ⟨b, r⟩ ↦ by cases b <;> rfl, fun s ↦ by cases s <;> rfl⟩
    simpa [Cardinal.mk_sum] using Cardinal.mk_congr he
  have hsum : Cardinal.mk (Σ b, Q b) = Cardinal.mk (Q false) + Cardinal.mk (Q true) :=
    mk_sigma_bool Q
  have hgood : Cardinal.mk (Σ b, goodFiber b) = 4 := by
    rw [mk_sigma_bool goodFiber]
    norm_num [goodFiber]
  refine ⟨?_, hgood⟩
  rw [hsum]
  calc (4 : Cardinal.{0}) = 2 + 2 := by norm_num
    _ ≤ Cardinal.mk (Q false) + Cardinal.mk (Q true) := add_le_add h0 h1

end PositiveContrasts

end

end HigherToposTheory.Examples.ChunkEvaluationErratum
