module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordEvaluation

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.RelativeWordStages

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u
variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type w} {E : EnrichedCategory V X}
  {a b : X} {S T : V} {i : S ⟶ T} {h : S ⟶ E.Hom a b}

set_option backward.isDefEq.respectTransparency false

def tensorParam {K L : V} (f : K ⟶ L) (N : WalkingRightModule E) :
    tensorObj K N ⟶ tensorObj L N where
  app y := f ▷ N.obj y
  comm y z := by
    dsimp [tensorObj]
    rw [associator_naturality_left_assoc, Category.assoc, whisker_exchange]

def tensorAssoc (K L : V) (N : WalkingRightModule E) :
    tensorObj (K ⊗ L) N ⟶ tensorObj K (tensorObj L N) where
  app y := (α_ K L (N.obj y)).hom
  comm y z := by dsimp [tensorObj]; monoidal

def tensorUnit (N : WalkingRightModule E) : tensorObj (𝟙_ V) N ⟶ N where
  app y := (λ_ (N.obj y)).hom
  comm y z := by dsimp [tensorObj]; monoidal

/-- A parameterized map commutes with appending a new generator. -/
def Linear {K : V} {M N : WalkingRightModule E}
    (m : Action (letters i h) M) (n : Action (letters i h) N) (f : tensorObj K M ⟶ N) : Prop :=
  (tensorModule K).map m.act ≫ f = (wordOps i h K n).fold f

namespace Linear

variable {K L : V} {M N P : WalkingRightModule E}
  {m : Action (letters i h) M} {n : Action (letters i h) N} {p : Action (letters i h) P}
  {f : tensorObj K N ⟶ P} {g : tensorObj L M ⟶ N}

theorem param {K' : V} (t : K' ⟶ K) (hf : Linear n p f) :
    Linear n p (tensorParam t N ≫ f) := by
  have eq : (tensorModule K').map n.act ≫ tensorParam t N =
      tensorParam t ((letter E a b T).obj N) ≫ (tensorModule K).map n.act := by
    apply Hom.ext
    funext y
    dsimp [tensorParam, tensorModule]
    exact whisker_exchange _ _
  have eq' : tensorParam t ((letter E a b T).obj N) ≫ tensorLetter (a := a) (b := b) K T N =
      tensorLetter (a := a) (b := b) K' T N ≫ (letter E a b T).map (tensorParam t N) := by
    apply Hom.ext
    funext y
    dsimp [tensorParam, tensorLetter, tensorFree, letter, free, ev, tensorRight]
    monoidal
  change (tensorModule K').map n.act ≫ tensorParam t N ≫ f =
    tensorLetter (a := a) (b := b) K' T N ≫ (letter E a b T).map (tensorParam t N ≫ f) ≫ p.act
  erw [reassoc_of% eq, hf, reassoc_of% eq', ← Functor.map_comp_assoc]

theorem comp (hf : Linear n p f) (hg : Linear m n g) :
    Linear m p (tensorAssoc K L M ≫ (tensorModule K).map g ≫ f) := by
  have eq : (tensorModule (K ⊗ L)).map m.act ≫ tensorAssoc K L M =
      tensorAssoc K L ((letter E a b T).obj M) ≫ (tensorModule K).map ((tensorModule L).map m.act) := by
    apply Hom.ext
    funext y
    dsimp [tensorAssoc, tensorModule]
    monoidal
  have eq' : tensorAssoc K L ((letter E a b T).obj M) ≫
      (tensorModule K).map (tensorLetter (a := a) (b := b) L T M) ≫
      tensorLetter (a := a) (b := b) K T (tensorObj L M) =
        tensorLetter (a := a) (b := b) (K ⊗ L) T M ≫ (letter E a b T).map (tensorAssoc K L M) := by
    apply Hom.ext
    funext y
    dsimp [tensorAssoc, tensorLetter, tensorFree, tensorModule, letter, free, ev, tensorRight, tensorObj]
    monoidal
  change (tensorModule (K ⊗ L)).map m.act ≫
      (tensorAssoc K L M ≫ (tensorModule K).map g ≫ f) =
    tensorLetter (a := a) (b := b) (K ⊗ L) T M ≫
      (letter E a b T).map (tensorAssoc K L M ≫ (tensorModule K).map g ≫ f) ≫ p.act
  change (tensorModule L).map m.act ≫ g =
    tensorLetter (a := a) (b := b) L T M ≫ (letter E a b T).map g ≫ n.act at hg
  change (tensorModule K).map n.act ≫ f =
    tensorLetter (a := a) (b := b) K T N ≫ (letter E a b T).map f ≫ p.act at hf
  erw [reassoc_of% eq, ← Functor.map_comp_assoc, hg]
  erw [Functor.map_comp_assoc (tensorModule K) (tensorLetter (a := a) (b := b) L T M),
    Functor.map_comp_assoc (tensorModule K) ((letter E a b T).map g), hf]
  erw [tensorLetter_natural_assoc, ← Functor.map_comp_assoc]
  erw [reassoc_of% eq', ← Functor.map_comp_assoc]

theorem unit (m : Action (letters i h) M) : Linear m m (tensorUnit M) := by
  have eq : (tensorModule (𝟙_ V)).map m.act ≫ tensorUnit M =
      tensorUnit ((letter E a b T).obj M) ≫ m.act := by
    apply Hom.ext
    funext y
    dsimp [tensorUnit, tensorModule]
    monoidal
  have eq' : tensorLetter (a := a) (b := b) (𝟙_ V) T M ≫
      (letter E a b T).map (tensorUnit M) = tensorUnit ((letter E a b T).obj M) := by
    apply Hom.ext
    funext y
    dsimp [tensorUnit, tensorLetter, tensorFree, letter, free, ev, tensorRight, tensorObj]
    monoidal
  change (tensorModule (𝟙_ V)).map m.act ≫ tensorUnit M =
    tensorLetter (a := a) (b := b) (𝟙_ V) T M ≫
      (letter E a b T).map (tensorUnit M) ≫ m.act
  erw [eq, reassoc_of% eq']

end Linear

end HigherToposTheory.EnrichedModel.WalkingRightModule
