module

public import HigherToposTheory.Chapter3.EnrichedModel.RelativeWordComparison
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordUniversal

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X Y : Type w} {E : EnrichedCategory V X} {D : EnrichedCategory V Y} {k : X → Y}
  (F : Over E D k) {a b : X} {S T : V} (i : S ⟶ T) (h : S ⟶ E.Hom a b)

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- Map the old outgoing factor of a word with one new letter. -/
def compareLetter (K : V) :
    restrict F ⋙ letter E a b K ⟶ letter D (k a) (k b) K ⋙ restrict F where
  app M :=
    { app y := (M.obj (k a) ⊗ K) ◁ F.map b y
      comm := fun y z => by
        dsimp [letter, restrict, restrictObj, free, freeObj, ev, tensorRight]
        erw [associator_naturality_right_assoc, associator_naturality_middle_assoc,
          Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← tensorHom_def]
        rw [← whiskerLeft_comp]
        exact congrArg (fun f => (α_ _ _ _).hom ≫ (M.obj (k a) ⊗ K) ◁ f) (F.comp b y z).symm
        }
  naturality M N f := by
    apply Hom.ext
    funext y
    dsimp [letter, restrict, free, ev, tensorRight]
    rw [whisker_exchange]

/-- The old functor transports both the full and restricted letters. -/
def compareLetters : CompareLetters (letters i h) (letters i (h ≫ F.map a b)) (restrict F) where
  restricted := compareLetter (a := a) (b := b) F S
  full := compareLetter (a := a) (b := b) F T
  incl M := by
    apply Hom.ext
    funext y
    dsimp [letters, compareLetter, restrict, restrictObj, free]
    rw [whisker_exchange]
    rfl
  interp M := by
    apply Hom.ext
    funext y
    dsimp [letters, compareLetter, extend, restrict, restrictObj, free]
    erw [← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
    rfl

variable [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

abbrev homComparison (x : X) (n : ℕ) :
    CompareStage (compareLetters F i h) (homStage i h x n)
      (homStage i (h ≫ F.map a b) (k x) n) :=
  compareStages (compareLetters F i h) (oldMap F x) n

abbrev rowComparison (x : X) : row i h x ⟶ restrictObj F (row i (h ≫ F.map a b) (k x)) :=
  compareResult (compareLetters F i h) (oldMap F x)

@[reassoc] theorem rowOld_rowComparison (x : X) :
    rowOld i h x ≫ rowComparison F i h x =
      oldMap F x ≫ (restrict F).map (rowOld i (h ≫ F.map a b) (k x)) :=
  leg_compareResult _ _ 0

@[reassoc] theorem bare_rowComparison (x : X) :
    bareAction (rowAction i h x) ≫ (rowComparison F i h x).app b =
      ((rowComparison F i h x).app a ▷ T) ≫
        bareAction (E := D) (rowAction i (h ≫ F.map a b) (k x)) := by
  have eq := congrArg (fun z : (letters i h).full.obj (row i h x) ⟶
    restrictObj F (row i (h ≫ F.map a b) (k x)) =>
      freeIn (E := E) b ((row i h x).obj a ⊗ T) ≫ z.app b)
    (compareResult_act (compareLetters F i h) (oldMap F x))
  dsimp [letters, compareLetters, compareLetter, restrict, letter, ev, free, tensorRight] at eq
  erw [reassoc_of% (freeIn_natural (b := b) ((rowComparison F i h x).app a ▷ T))] at eq
  have e : freeIn (E := E) b ((row i (h ≫ F.map a b) (k x)).obj (k a) ⊗ T) ≫
      ((row i (h ≫ F.map a b) (k x)).obj (k a) ⊗ T) ◁ F.map b b =
        freeIn (E := D) (k b) ((row i (h ≫ F.map a b) (k x)).obj (k a) ⊗ T) := by
    unfold freeIn
    rw [Category.assoc, ← whiskerLeft_comp, F.id]
  erw [reassoc_of% e] at eq
  exact (Category.assoc _ _ _).trans eq

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
