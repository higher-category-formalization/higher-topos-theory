module

public import HigherToposTheory.Chapter3.EnrichedModel.RelativeWordParametric
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingModuleTensor
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)

set_option backward.isDefEq.respectTransparency false

/-- Add a tensor parameter to the left of a word with one new letter. -/
def tensorLetter (K L : V) (M : WalkingRightModule E) :
    (tensorModule K).obj ((letter E a b L).obj M) ⟶
      (letter E a b L).obj ((tensorModule K).obj M) :=
  tensorFree K (M.obj a ⊗ L) b ≫ (free E b).map (α_ K (M.obj a) L).inv

@[reassoc] theorem tensorLetter_natural (K L : V) {M N : WalkingRightModule E} (f : M ⟶ N) :
    (tensorModule K).map ((letter E a b L).map f) ≫ tensorLetter (a := a) (b := b) K L N =
      tensorLetter (a := a) (b := b) K L M ≫ (letter E a b L).map ((tensorModule K).map f) := by
  apply Hom.ext
  funext y
  dsimp [tensorLetter, letter, ev, free, tensorModule, tensorFree, tensorRight]
  monoidal

@[reassoc] theorem tensorLetter_inclusion (K : V) (M : WalkingRightModule E) :
    (tensorModule K).map ((letters i h).inclusion.app M) ≫ tensorLetter (a := a) (b := b) K T M =
      tensorLetter (a := a) (b := b) K S M ≫ (letters i h).inclusion.app ((tensorModule K).obj M) := by
  apply Hom.ext
  funext y
  dsimp [tensorLetter, letters, letter, ev, free, tensorModule, tensorFree, tensorRight, tensorObj]
  monoidal

@[reassoc] theorem tensorLetter_interpret (K : V) (M : WalkingRightModule E) :
    (tensorModule K).map ((letters i h).interpret.app M) =
      tensorLetter (a := a) (b := b) K S M ≫ (letters i h).interpret.app ((tensorModule K).obj M) := by
  apply Hom.ext
  funext y
  dsimp [tensorLetter, letters, letter, ev, free, tensorModule, tensorFree, tensorRight,
    tensorObj, extend]
  monoidal

/-- Evaluate a parameterized word by the given action on its target row. -/
def wordOps (K : V) {M : WalkingRightModule E} (m : Action (letters i h) M) :
    EvaluationOps (letters i h) (tensorModule K) M where
  fold {P} f := tensorLetter (a := a) (b := b) K T P ≫ (letters i h).full.map f ≫ m.act
  natural f g := by
    erw [tensorLetter_natural_assoc, ← Functor.map_comp_assoc]
    rfl
  restrict {P} g := by
    erw [tensorLetter_inclusion_assoc, ← (letters i h).inclusion.naturality_assoc,
      m.restrict, (letters i h).interpret.naturality, ← Category.assoc,
      ← tensorLetter_interpret]
    rfl

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

noncomputable abbrev row (x : X) : WalkingRightModule E :=
  result (L := letters i h) (representable E x)

noncomputable abbrev rowOld (x : X) : representable E x ⟶ row i h x :=
  leg (L := letters i h) (representable E x) 0

noncomputable abbrev rowAction (x : X) : Action (letters i h) (row i h x) :=
  resultAction (L := letters i h) (representable E x)

noncomputable def evaluateRow (x : X) {K : V} {M : WalkingRightModule E}
    (m : Action (letters i h) M) (f : K ⟶ M.obj x) :
    (tensorModule K).obj (row i h x) ⟶ M :=
  paramLift (wordOps i h K m) (extend f :
    (tensorModule K).obj (representable E x) ⟶ M)

@[reassoc] theorem rowOld_evaluateRow (x : X) {K : V} {M : WalkingRightModule E}
    (m : Action (letters i h) M) (f : K ⟶ M.obj x) :
    (tensorModule K).map (rowOld i h x) ≫ evaluateRow i h x m f =
      (extend f : (tensorModule K).obj (representable E x) ⟶ M) :=
  leg_paramLift (A := representable E x) (wordOps i h K m) (extend f) 0

@[reassoc] theorem rowAction_evaluateRow (x : X) {K : V} {M : WalkingRightModule E}
    (m : Action (letters i h) M) (f : K ⟶ M.obj x) :
    (tensorModule K).map (rowAction i h x).act ≫ evaluateRow i h x m f =
      (wordOps i h K m).fold (evaluateRow i h x m f) :=
  resultAct_paramLift (A := representable E x) (wordOps i h K m) (extend f)

theorem evaluateRow_unique (x : X) {K : V} {M : WalkingRightModule E}
    (m : Action (letters i h) M) (f : K ⟶ M.obj x)
    (g : (tensorModule K).obj (row i h x) ⟶ M)
    (old : (tensorModule K).map (rowOld i h x) ≫ g = extend f)
    (act : (tensorModule K).map (rowAction i h x).act ≫ g = (wordOps i h K m).fold g) :
    g = evaluateRow i h x m f :=
  paramLift_unique (A := representable E x) (wordOps i h K m) (extend f) g old act

end HigherToposTheory.EnrichedModel.WalkingRightModule
