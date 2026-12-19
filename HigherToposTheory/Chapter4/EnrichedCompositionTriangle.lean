module

public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter2.SimplicialWalkingArrow

/-!
# A simplicially enriched composition triangle

The three retained objects of the product of two enriched walking arrows
are `(0,0)`, `(1,0)` and `(1,1)`. The inclusion is full on enriched Homs.
An enriched functor from this triangle sends its long Hom to the enriched
composite of the two prescribed forward Hom maps.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory Opposite

universe u

namespace HigherToposTheory

noncomputable section

namespace EnrichedCompositionTriangle

/-- The objects on the directed path through the product of two arrows. -/
inductive Label : Type u
  | first | middle | last

open Label

/-- The ambient product of the two enriched walking arrows. -/
abbrev product (P Q : SSet.{u}) : SmallSimplicialCategory.{u} :=
  SimplicialCategoryProduct.obj (SimplicialWalkingArrow.asSCat P) (SimplicialWalkingArrow.asSCat Q)

/-- The ordered three corners of the two-arrow product. -/
@[expose] def corner (P Q : SSet.{u}) : Label.{u} → product P Q
  | first => (SimplicialWalkingArrow.source P, SimplicialWalkingArrow.source Q)
  | middle => (SimplicialWalkingArrow.target P, SimplicialWalkingArrow.source Q)
  | last => (SimplicialWalkingArrow.target P, SimplicialWalkingArrow.target Q)

/-- The enrichment pulled back along the three-corner inclusion. -/
@[expose, instance_reducible] def enrichment (P Q : SSet.{u}) : EnrichedCategory SSet.{u} Label.{u} where
  Hom x y := corner P Q x ⟶[SSet.{u}] corner P Q y
  id x := eId SSet.{u} (corner P Q x)
  comp x y z := eComp SSet.{u} (corner P Q x) (corner P Q y) (corner P Q z)
  id_comp x y := e_id_comp SSet.{u} (corner P Q x) (corner P Q y)
  comp_id x y := e_comp_id SSet.{u} (corner P Q x) (corner P Q y)
  assoc w x y z := e_assoc SSet.{u} (corner P Q w) (corner P Q x) (corner P Q y) (corner P Q z)

/-- The chosen three-object enriched category. -/
@[expose] def obj (P Q : SSet.{u}) : SmallSimplicialCategory.{u} :=
  letI := enrichment P Q
  EnrichedCat.of SSet.{u} Label.{u}

set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of the three corners is the identity on their enriched Homs. -/
@[expose] def incl (P Q : SSet.{u}) : obj P Q ⟶ product P Q where
  obj := corner P Q
  map _ _ := 𝟙 _
  map_id x := Category.comp_id _
  map_comp x y z := by
    let A := product P Q
    let x' : A := corner P Q x
    let y' : A := corner P Q y
    let z' : A := corner P Q z
    change eComp SSet x' y' z' ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet x' y' z'
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The three corners are distinct in the ambient product. -/
theorem incl_injective (P Q : SSet.{u}) : Function.Injective (incl P Q).obj := by
  change Function.Injective (corner P Q)
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private abbrev empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)

private def emptyDesc (Z : SSet.{u}) : empty ⟶ Z where
  app _ := ↾fun a ↦ a.property.elim
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun a ↦ a.property.elim

private def mappedObject {C : SmallSimplicialCategory.{u}} (a b c : C) : Label.{u} → C
  | first => a
  | middle => b
  | last => c

private def evaluationMap {P Q : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b c : C}
    (f : P ⟶ (a ⟶[SSet.{u}] b)) (g : Q ⟶ (b ⟶[SSet.{u}] c)) :
    ∀ x y : obj P Q, (x ⟶[SSet.{u}] y) ⟶ (mappedObject a b c x ⟶[SSet.{u}] mappedObject a b c y)
  | first, first => toUnit _ ≫ eId _ a
  | middle, middle => toUnit _ ≫ eId _ b
  | last, last => toUnit _ ≫ eId _ c
  | first, middle => fst _ _ ≫ f
  | middle, last => snd _ _ ≫ g
  | first, last => (f ⊗ₘ g) ≫ eComp SSet.{u} a b c
  | middle, first => fst _ _ ≫ emptyDesc _
  | last, first => fst _ _ ≫ emptyDesc _
  | last, middle => snd _ _ ≫ emptyDesc _

private theorem eval_id {P Q : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b c : C}
    (f : P ⟶ (a ⟶[SSet.{u}] b)) (g : Q ⟶ (b ⟶[SSet.{u}] c)) (x : obj P Q) :
    eId SSet.{u} x ≫ evaluationMap f g x x = eId SSet.{u} (mappedObject a b c x) := by
  cases x <;> simp only [evaluationMap, mappedObject, comp_toUnit_assoc, toUnit_unit, Category.id_comp]

private theorem id_comp_app {C : SmallSimplicialCategory.{u}} (a b : C)
    (d : SimplexCategoryᵒᵖ) (p : (a ⟶[SSet.{u}] b).obj d) :
    (eComp SSet.{u} a a b).app d ((eId SSet.{u} a).app d PUnit.unit, p) = p :=
  congrArg (fun k : (a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] b) ↦ k.app d p) (e_id_comp SSet.{u} a b)

private theorem comp_id_app {C : SmallSimplicialCategory.{u}} (a b : C)
    (d : SimplexCategoryᵒᵖ) (p : (a ⟶[SSet.{u}] b).obj d) :
    (eComp SSet.{u} a b b).app d (p, (eId SSet.{u} b).app d PUnit.unit) = p :=
  congrArg (fun k : (a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] b) ↦ k.app d p) (e_comp_id SSet.{u} a b)

/-- The two given Hom maps extend to the product triangle, with their
enriched composite on the long Hom. -/
def evaluate {P Q : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b c : C}
    (f : P ⟶ (a ⟶[SSet.{u}] b)) (g : Q ⟶ (b ⟶[SSet.{u}] c)) : obj P Q ⟶ C where
  obj := mappedObject a b c
  map := evaluationMap f g
  map_id := eval_id f g
  map_comp x y z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨r, s⟩, ⟨t, v⟩⟩
    cases x <;> cases y <;> cases z
    all_goals first
      | rfl
      | exact (show False from (r : empty.obj d).property).elim
      | exact (show False from (s : empty.obj d).property).elim
      | exact (show False from (t : empty.obj d).property).elim
      | exact (show False from (v : empty.obj d).property).elim
      | exact (id_comp_app (C := C) _ _ d _).symm
      | exact (comp_id_app (C := C) _ _ d _).symm

section evaluation

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

variable {P Q : SSet.{u}} {C : SmallSimplicialCategory.{u}} {a b c : C}
  (f : P ⟶ (a ⟶[SSet.{u}] b)) (g : Q ⟶ (b ⟶[SSet.{u}] c))

@[simp] theorem evaluate_first : (evaluate f g).obj first = a := by rw [evaluate]; rfl
@[simp] theorem evaluate_middle : (evaluate f g).obj middle = b := by rw [evaluate]; rfl
@[simp] theorem evaluate_last : (evaluate f g).obj last = c := by rw [evaluate]; rfl

/-- The first forward Hom is evaluated by the first prescribed map. -/
theorem evaluate_firstHom :
    homMap (evaluate f g) (evaluate_first f g) (evaluate_middle f g) =
      fst P (𝟙_ SSet.{u}) ≫ f := by
  change (evaluate f g).map first middle ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

/-- The second forward Hom is evaluated by the second prescribed map. -/
theorem evaluate_secondHom :
    homMap (evaluate f g) (evaluate_middle f g) (evaluate_last f g) =
      snd (𝟙_ SSet.{u}) Q ≫ g := by
  change (evaluate f g).map middle last ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

/-- On the long Hom the map is enriched composition. -/
theorem evaluate_longHom :
    homMap (evaluate f g) (evaluate_first f g) (evaluate_last f g) =
      (f ⊗ₘ g) ≫ eComp SSet.{u} a b c := by
  change (evaluate f g).map first last ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

end evaluation

end EnrichedCompositionTriangle

end

end HigherToposTheory
