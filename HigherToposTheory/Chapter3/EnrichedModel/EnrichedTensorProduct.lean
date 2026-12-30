module

public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The tensor product of enriched categories

[HTT Lemma A.3.5.14 and Theorem A.3.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914),
April 2017, printed p. 896, and the proofs of HTT Proposition A.3.6.16 and
Lemma A.3.6.17 (printed pp. 903–904) use the tensor product `C ⊗ D` of two
enriched categories over a braided monoidal category `V`. Its objects are pairs
and its Hom objects are `C(c, c') ⊗ D(d, d')`. Composition interchanges the two
middle factors with the braiding, using the middle-four interchange `tensorμ`.

Enriched functors act factorwise, so the construction is functorial in both
variables.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

universe w u o o' o₁ o₂ o₁' o₂'

namespace HigherToposTheory.EnrichedModel

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- The objects of the tensor product of two enriched categories: pairs of objects. -/
structure EnrichedTensor (C : Type o₁) (D : Type o₂) : Type (max o₁ o₂) where
  /-- The object of the first factor. -/
  fst : C
  /-- The object of the second factor. -/
  snd : D

namespace EnrichedTensor

variable (V)

section Axioms

omit [BraidedCategory V]

variable {C : Type o₁} [EnrichedCategory V C]

@[reassoc]
theorem eId_whiskerRight_eComp (X Y : C) :
    eId V X ▷ (X ⟶[V] Y) ≫ eComp V X X Y = (λ_ (X ⟶[V] Y)).hom := by
  rw [← cancel_epi (λ_ (X ⟶[V] Y)).inv, e_id_comp, Iso.inv_hom_id]

@[reassoc]
theorem whiskerLeft_eId_eComp (X Y : C) :
    (X ⟶[V] Y) ◁ eId V Y ≫ eComp V X Y Y = (ρ_ (X ⟶[V] Y)).hom := by
  rw [← cancel_epi (ρ_ (X ⟶[V] Y)).inv, e_comp_id, Iso.inv_hom_id]

end Axioms

variable (C : Type o₁) [EnrichedCategory V C] (D : Type o₂) [EnrichedCategory V D]

/-- The Hom objects `C(c, c') ⊗ D(d, d')` and the interchanged composition. -/
instance enrichedCategory : EnrichedCategory V (EnrichedTensor C D) where
  Hom X Y := (X.1 ⟶[V] Y.1) ⊗ (X.2 ⟶[V] Y.2)
  id X := (λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ eId V X.2)
  comp X Y Z := tensorμ _ _ _ _ ≫ (eComp V X.1 Y.1 Z.1 ⊗ₘ eComp V X.2 Y.2 Z.2)
  id_comp X Y := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom, eId_whiskerRight_eComp, eId_whiskerRight_eComp,
      ← tensor_left_unitality, Iso.inv_hom_id]
  comp_id X Y := by
    simp only [whiskerLeft_comp, Category.assoc]
    rw [tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom, whiskerLeft_eId_eComp, whiskerLeft_eId_eComp,
      ← tensor_right_unitality, Iso.inv_hom_id]
  assoc W X Y Z := by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, ← e_assoc', ← e_assoc',
      ← tensorHom_comp_tensorHom, tensor_associativity_assoc, Iso.inv_hom_id_assoc,
      tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]

variable {C D}

/-- The Hom objects of the tensor product. -/
theorem hom_def (X Y : EnrichedTensor C D) :
    (X ⟶[V] Y) = ((X.1 ⟶[V] Y.1) ⊗ (X.2 ⟶[V] Y.2)) := rfl

theorem eId_def (X : EnrichedTensor C D) :
    eId V X = (λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ eId V X.2) := rfl

theorem eComp_def (X Y Z : EnrichedTensor C D) :
    eComp V X Y Z = tensorμ _ _ _ _ ≫ (eComp V X.1 Y.1 Z.1 ⊗ₘ eComp V X.2 Y.2 Z.2) := rfl

variable {C' : Type o₁'} [EnrichedCategory V C'] {D' : Type o₂'} [EnrichedCategory V D']

/-- Two enriched functors act factorwise on the tensor product. -/
def map (F : EnrichedFunctor V C C') (G : EnrichedFunctor V D D') :
    EnrichedFunctor V (EnrichedTensor C D) (EnrichedTensor C' D') where
  obj X := ⟨F.obj X.1, G.obj X.2⟩
  map X Y := F.map X.1 Y.1 ⊗ₘ G.map X.2 Y.2
  map_id X := by
    change ((λ_ (𝟙_ V)).inv ≫ (eId V X.1 ⊗ₘ eId V X.2)) ≫ _ =
      (λ_ (𝟙_ V)).inv ≫ (eId V (F.obj X.1) ⊗ₘ eId V (G.obj X.2))
    rw [Category.assoc, tensorHom_comp_tensorHom, F.map_id, G.map_id]
  map_comp X Y Z := by
    change (tensorμ _ _ _ _ ≫ (eComp V X.1 Y.1 Z.1 ⊗ₘ eComp V X.2 Y.2 Z.2)) ≫ _ =
      _ ≫ tensorμ _ _ _ _ ≫ (eComp V _ _ _ ⊗ₘ eComp V _ _ _)
    rw [Category.assoc, tensorHom_comp_tensorHom, F.map_comp, G.map_comp,
      ← tensorHom_comp_tensorHom, tensorμ_natural_assoc]

@[simp]
theorem map_obj (F : EnrichedFunctor V C C') (G : EnrichedFunctor V D D')
    (X : EnrichedTensor C D) : (map V F G).obj X = ⟨F.obj X.1, G.obj X.2⟩ := rfl

theorem map_map (F : EnrichedFunctor V C C') (G : EnrichedFunctor V D D')
    (X Y : EnrichedTensor C D) : (map V F G).map X Y = F.map X.1 Y.1 ⊗ₘ G.map X.2 Y.2 := rfl

/-- The tensor product of identity functors is the identity functor. -/
theorem map_id : map V (EnrichedFunctor.id V C) (EnrichedFunctor.id V D) =
    EnrichedFunctor.id V (EnrichedTensor C D) := by
  refine EnrichedFunctor.ext V (h_obj := fun _ ↦ rfl) fun X Y ↦ ?_
  simp only [map_map, EnrichedFunctor.id_map]
  exact (Category.comp_id _).trans (id_tensorHom_id _ _)

variable {C'' : Type o} [EnrichedCategory V C''] {D'' : Type o'} [EnrichedCategory V D'']

/-- The tensor product of enriched functors is compatible with composition. -/
theorem map_comp (F : EnrichedFunctor V C C') (G : EnrichedFunctor V D D')
    (F' : EnrichedFunctor V C' C'') (G' : EnrichedFunctor V D' D'') :
    map V (F.comp V F') (G.comp V G') = (map V F G).comp V (map V F' G') := by
  refine EnrichedFunctor.ext V (h_obj := fun _ ↦ rfl) fun X Y ↦ ?_
  simp only [map_map, EnrichedFunctor.comp_map, map_obj, tensorHom_comp_tensorHom]
  exact Category.comp_id _

section Slices

omit [BraidedCategory V] in
@[reassoc]
theorem eId_tensorHom_eId_eComp (X : C) :
    (eId V X ⊗ₘ eId V X) ≫ eComp V X X X = (λ_ (𝟙_ V)).hom ≫ eId V X := by
  rw [tensorHom_def', Category.assoc, eId_whiskerRight_eComp, whiskerLeft_eId_eComp_aux]
where
  whiskerLeft_eId_eComp_aux : 𝟙_ V ◁ eId V X ≫ (λ_ (X ⟶[V] X)).hom =
      (λ_ (𝟙_ V)).hom ≫ eId V X := leftUnitor_naturality _

@[reassoc]
theorem leftUnitor_inv_tensorHom_tensorμ (A B : V) :
    ((λ_ A).inv ⊗ₘ (λ_ B).inv) ≫ tensorμ (𝟙_ V) A (𝟙_ V) B =
      (λ_ (A ⊗ B)).inv ≫ (λ_ (𝟙_ V)).inv ▷ (A ⊗ B) := by
  have hβ : (β_ A (𝟙_ V)).hom = (ρ_ A).hom ≫ (λ_ A).inv := by
    rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [tensorμ, hβ]
  monoidal

@[reassoc]
theorem rightUnitor_inv_tensorHom_tensorμ (A B : V) :
    ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ tensorμ A (𝟙_ V) B (𝟙_ V) =
      (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ (λ_ (𝟙_ V)).inv := by
  have hβ : (β_ (𝟙_ V) B).hom = (λ_ B).hom ≫ (ρ_ B).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [tensorμ, hβ]
  monoidal

/-- The slice `{c} ⊗ D ⟶ C ⊗ D` at an object of the first factor. -/
def inr (c : C) : EnrichedFunctor V D (EnrichedTensor C D) where
  obj d := ⟨c, d⟩
  map d d' := (λ_ _).inv ≫ (eId V c ⊗ₘ 𝟙 _)
  map_id d := by
    change eId V d ≫ (λ_ _).inv ≫ (eId V c ⊗ₘ 𝟙 _) = (λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ eId V d)
    rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  map_comp d d' d'' := by
    change eComp V d d' d'' ≫ (λ_ _).inv ≫ (eId V c ⊗ₘ 𝟙 _) =
      (((λ_ _).inv ≫ (eId V c ⊗ₘ 𝟙 _)) ⊗ₘ ((λ_ _).inv ≫ (eId V c ⊗ₘ 𝟙 _))) ≫
        tensorμ _ _ _ _ ≫ (eComp V c c c ⊗ₘ eComp V d d' d'')
    refine Eq.trans (b := (λ_ _).inv ≫ (eId V c ⊗ₘ eComp V d d' d'')) ?_ ?_
    · rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    · rw [← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural_assoc,
        leftUnitor_inv_tensorHom_tensorμ_assoc, tensorHom_comp_tensorHom,
        eId_tensorHom_eId_eComp, id_tensorHom_id, Category.id_comp, ← tensorHom_id,
        tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Category.id_comp]

/-- The slice `C ⊗ {d} ⟶ C ⊗ D` at an object of the second factor. -/
def inl (d : D) : EnrichedFunctor V C (EnrichedTensor C D) where
  obj c := ⟨c, d⟩
  map c c' := (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)
  map_id c := by
    change eId V c ≫ (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d) = (λ_ (𝟙_ V)).inv ≫ (eId V c ⊗ₘ eId V d)
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, unitors_inv_equal]
  map_comp c c' c'' := by
    change eComp V c c' c'' ≫ (ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d) =
      (((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ⊗ₘ ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d))) ≫
        tensorμ _ _ _ _ ≫ (eComp V c c' c'' ⊗ₘ eComp V d d d)
    refine Eq.trans (b := (ρ_ _).inv ≫ (eComp V c c' c'' ⊗ₘ eId V d)) ?_ ?_
    · rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    · rw [← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural_assoc,
        rightUnitor_inv_tensorHom_tensorμ_assoc, tensorHom_comp_tensorHom,
        eId_tensorHom_eId_eComp, id_tensorHom_id, Category.id_comp, ← id_tensorHom,
        tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Category.id_comp]

@[simp] theorem inr_obj (c : C) (d : D) : (inr V c).obj d = ⟨c, d⟩ := rfl

@[simp] theorem inl_obj (d : D) (c : C) : (inl V d).obj c = ⟨c, d⟩ := rfl

end Slices

end EnrichedTensor

end HigherToposTheory.EnrichedModel
