module

public import HigherToposTheory.Chapter5.FiniteProductExtension
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Data.Fintype.Card

/-!
# The nonempty surjective finite-product envelope subcategory

HTT Notation 5.5.9.4, April 2017, printed pp. 517–518 (PDF pp. 535–536).

Building directly on `HigherToposTheory.FiniteProductEnvelope` (`Env⁺(C)` from
`HigherToposTheory.Chapter5.FiniteProductExtension`), this module formalizes the full
ordinary-category apparatus of HTT Notation 5.5.9.4:

1. The non-full subcategory `Env(C) ⊆ Env⁺(C)` (`FiniteProductEnvelopeSubcategory`) whose objects
   are finite families `(J, {C_j}_{j ∈ J})` with `J` nonempty and whose morphisms are family maps
   `(f : J' → J, {C_{f(j')} → C'_{j'}})` with `f` surjective.
2. The faithful inclusion `inclusion : Env(C) ⥤ Env⁺(C)`, characterizing its essential image
   (`Nonempty X.Index`, excluding the empty-family terminal object) and its morphism image
   (`Function.Surjective (reindex f)`, showing `inclusion` is not full whenever `C` is nonempty,
   while vacuously full when `C` is empty).
3. The fully faithful singleton embedding `θ : C ⥤ Env(C)` factoring `FiniteProductEnvelope.theta`.
4. Finite products in `Env⁺(C)` and the essential-uniqueness isomorphism
   `G ≅ Env⁺(θ ⋙ G) ⋙ φ⁺_D` for any finite-product-preserving functor `G : Env⁺(C) ⥤ D`,
   together with the product-preserving left inverse `φ⁺_C : Env⁺(C) ⥤ C` and its restriction
   `φ_C : Env(C) ⥤ C` when `C` admits finite products.
5. Functoriality `Env⁺(F)`, `Env(F)`, and the diagram extensions `E⁺(F) = φ⁺_A ∘ Env⁺(F)`
   (identifying it with `FiniteProductEnvelope.extend`) and `E(F) = E⁺(F)|_{Env(C)}`.
6. Explicit equivalences with the standalone skeletal `Fin k`-indexed presentations
   `SkeletalEnvPlus C` and `SkeletalEnv C`, yielding `EssentiallySmall.{u}` for arbitrary index
   universes `w` (no formal comparison functor to `EnrichedProductReflection.Family` is
   constructed here).
7. Left Kan extensions `L = (φ_C)_! ∘ E` and `L⁺ = (φ⁺_C)_! ∘ E⁺`, the canonical isomorphism
   `θ* ∘ E ≅ id`, and the natural transformations `α : id ⟶ L` and `β : L ⟶ L⁺` (in particular for
   simplicial diagrams `C ⥤ SSet.{u}`; no formal comparison with the enriched `Diagram.L`,
   `Diagram.LPlus`, and `Diagram.beta` of Lemmas 5.5.9.6–5.5.9.7 is proved here).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe w u v u' v'

open CategoryTheory CategoryTheory.Limits Functor Opposite

namespace HigherToposTheory

/-- The subcategory `Env(C) ⊆ Env⁺(C)` of HTT Notation 5.5.9.4: objects are finite families
`(J, {C_j}_{j ∈ J})` with `J` nonempty, and morphisms have surjective reindexing functions. -/
structure FiniteProductEnvelopeSubcategory (C : Type u) [Category.{v} C] where
  /-- The underlying object of `Env⁺(C)`. -/
  toEnvelope : FiniteProductEnvelope.{w} C
  /-- The indexing set is nonempty. -/
  nonempty : Nonempty toEnvelope.Index

namespace FiniteProductEnvelopeSubcategory

section Basic

variable {C : Type u} [Category.{v} C]

/-- The finite, nonempty indexing type of an object of `Env(C)`. -/
abbrev Index (X : FiniteProductEnvelopeSubcategory.{w} C) : Type w :=
  X.toEnvelope.Index

instance (X : FiniteProductEnvelopeSubcategory.{w} C) : Finite X.Index :=
  inferInstanceAs (Finite X.toEnvelope.Index)

instance (X : FiniteProductEnvelopeSubcategory.{w} C) : Nonempty X.Index :=
  X.nonempty

/-- The object of `C` at a given index. -/
abbrev component (X : FiniteProductEnvelopeSubcategory.{w} C) (i : X.Index) : C :=
  X.toEnvelope.component i

/-- Construct an object of `Env(C)` from a finite nonempty indexed family. -/
abbrev ofFamily (I : Type w) [Finite I] [Nonempty I] (X : I → C) :
    FiniteProductEnvelopeSubcategory.{w} C :=
  ⟨FiniteProductEnvelope.ofFamily I X, ‹Nonempty I›⟩

@[simp]
theorem toEnvelope_ofFamily (I : Type w) [Finite I] [Nonempty I] (X : I → C) :
    (ofFamily I X).toEnvelope = FiniteProductEnvelope.ofFamily I X := rfl

/-- A morphism in `Env(C)` is a morphism in `Env⁺(C)` whose reindexing map is surjective. -/
@[ext]
structure Hom (X Y : FiniteProductEnvelopeSubcategory.{w} C) where
  /-- The underlying morphism in `Env⁺(C)`. -/
  toHom : X.toEnvelope ⟶ Y.toEnvelope
  /-- The reindexing map `Y.Index → X.Index` is surjective. -/
  surjective : Function.Surjective (FiniteProductEnvelope.reindex toHom)

@[simp]
theorem reindex_id (X : FiniteProductEnvelope.{w} C) :
    FiniteProductEnvelope.reindex (𝟙 X) = id := rfl

@[simp]
theorem reindex_comp {X Y Z : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    FiniteProductEnvelope.reindex (f ≫ g) =
      FiniteProductEnvelope.reindex f ∘ FiniteProductEnvelope.reindex g := rfl

@[simp]
theorem reindex_envelope_homMk {X Y : FiniteProductEnvelope.{w} C} (f : Y.Index → X.Index)
    (g : ∀ i, X.component (f i) ⟶ Y.component i) :
    FiniteProductEnvelope.reindex (FiniteProductEnvelope.homMk f g) = f := rfl

@[simp]
theorem componentMap_id (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    FiniteProductEnvelope.componentMap (𝟙 X) i = 𝟙 (X.component i) := rfl

@[simp]
theorem componentMap_comp {X Y Z : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Z.Index) :
    FiniteProductEnvelope.componentMap (f ≫ g) i =
      FiniteProductEnvelope.componentMap f (FiniteProductEnvelope.reindex g i) ≫
        FiniteProductEnvelope.componentMap g i := rfl

@[simp]
theorem componentMap_envelope_homMk {X Y : FiniteProductEnvelope.{w} C} (f : Y.Index → X.Index)
    (g : ∀ i, X.component (f i) ⟶ Y.component i) (i : Y.Index) :
    FiniteProductEnvelope.componentMap (FiniteProductEnvelope.homMk f g) i = g i := rfl

@[simp]
theorem reindex_projection (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    FiniteProductEnvelope.reindex (X.projection i) = fun _ ↦ i := rfl

@[simp]
theorem componentMap_projection (X : FiniteProductEnvelope.{w} C) (i : X.Index) (u : PUnit) :
    FiniteProductEnvelope.componentMap (X.projection i) u = 𝟙 (X.component i) := rfl

/-- Extensionality for morphisms in `Env⁺(C)` from their reindexing maps and component arrows. -/
theorem envelope_hom_ext {X Y : FiniteProductEnvelope.{w} C} {f g : X ⟶ Y}
    (hf : FiniteProductEnvelope.reindex f = FiniteProductEnvelope.reindex g)
    (hφ : ∀ i : Y.Index,
      FiniteProductEnvelope.componentMap f i =
        eqToHom (congrArg X.component (congrFun hf i)) ≫ FiniteProductEnvelope.componentMap g i) :
    f = g := by
  apply ObjectProperty.hom_ext
  apply Quiver.Hom.unop_inj
  refine FormalCoproduct.hom_ext hf ?_
  intro i
  have hi := congrArg Quiver.Hom.op (hφ i)
  change f.hom.unop.φ i =
    g.hom.unop.φ i ≫ (eqToHom (congrArg X.component (congrFun hf i))).op at hi
  rw [hi, Category.assoc]
  have hcancel : (eqToHom (congrArg X.component (congrFun hf i))).op ≫
      eqToHom (by rw [hf]) = 𝟙 _ := by
    rw [eqToHom_op, eqToHom_trans, eqToHom_refl]
  rw [hcancel]
  exact Category.comp_id _

instance category : Category.{max w v} (FiniteProductEnvelopeSubcategory.{w} C) where
  Hom := Hom
  id X := ⟨𝟙 X.toEnvelope, Function.surjective_id⟩
  comp f g := ⟨f.toHom ≫ g.toHom, f.surjective.comp g.surjective⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

@[simp]
theorem id_toHom (X : FiniteProductEnvelopeSubcategory.{w} C) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.toEnvelope := rfl

@[simp]
theorem comp_toHom {X Y Z : FiniteProductEnvelopeSubcategory.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The surjective index map `Y.Index → X.Index` of a morphism `X ⟶ Y` in `Env(C)`. -/
abbrev reindex {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : X ⟶ Y) : Y.Index → X.Index :=
  FiniteProductEnvelope.reindex f.toHom

/-- Every morphism in `Env(C)` has a surjective reindexing map. -/
theorem reindex_surjective {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : X ⟶ Y) :
    Function.Surjective (reindex f) :=
  f.surjective

/-- The component arrows `X.component (reindex f i) ⟶ Y.component i` of a morphism in `Env(C)`. -/
abbrev componentMap {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : X ⟶ Y) (i : Y.Index) :
    X.component (reindex f i) ⟶ Y.component i :=
  FiniteProductEnvelope.componentMap f.toHom i

/-- Construct a morphism in `Env(C)` from a surjective index map and component arrows. -/
def homMk {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : Y.Index → X.Index)
    (hf : Function.Surjective f) (g : ∀ i, X.component (f i) ⟶ Y.component i) : X ⟶ Y :=
  ⟨FiniteProductEnvelope.homMk f g, hf⟩

@[simp]
theorem reindex_homMk {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : Y.Index → X.Index)
    (hf : Function.Surjective f) (g : ∀ i, X.component (f i) ⟶ Y.component i) :
    reindex (homMk f hf g) = f := rfl

@[simp]
theorem componentMap_homMk {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : Y.Index → X.Index)
    (hf : Function.Surjective f) (g : ∀ i, X.component (f i) ⟶ Y.component i) (i : Y.Index) :
    componentMap (homMk f hf g) i = g i := rfl

/-- Construct an isomorphism in `Env(C)` from an isomorphism in `Env⁺(C)`. Every isomorphism in
`Env⁺(C)` between objects of `Env(C)` has a bijective, hence surjective, reindexing map. -/
def isoOfEnvelopeIso {X Y : FiniteProductEnvelopeSubcategory.{w} C}
    (e : X.toEnvelope ≅ Y.toEnvelope) : X ≅ Y where
  hom := ⟨e.hom, fun x ↦ ⟨FiniteProductEnvelope.reindex e.inv x, by
    change (FiniteProductEnvelope.reindex e.hom ∘ FiniteProductEnvelope.reindex e.inv) x = x
    rw [← reindex_comp, e.hom_inv_id, reindex_id]
    rfl⟩⟩
  inv := ⟨e.inv, fun y ↦ ⟨FiniteProductEnvelope.reindex e.hom y, by
    change (FiniteProductEnvelope.reindex e.inv ∘ FiniteProductEnvelope.reindex e.hom) y = y
    rw [← reindex_comp, e.inv_hom_id, reindex_id]
    rfl⟩⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- An isomorphism in `Env⁺(C)` induces a bijection between the underlying finite index types. -/
def indexEquivOfIso {X Y : FiniteProductEnvelope.{w} C} (e : X ≅ Y) : X.Index ≃ Y.Index where
  toFun := FiniteProductEnvelope.reindex e.inv
  invFun := FiniteProductEnvelope.reindex e.hom
  left_inv x := by
    change (FiniteProductEnvelope.reindex e.hom ∘ FiniteProductEnvelope.reindex e.inv) x = x
    rw [← reindex_comp, e.hom_inv_id, reindex_id]
    rfl
  right_inv y := by
    change (FiniteProductEnvelope.reindex e.inv ∘ FiniteProductEnvelope.reindex e.hom) y = y
    rw [← reindex_comp, e.inv_hom_id, reindex_id]
    rfl

end Basic

section InclusionAndTheta

variable (C : Type u) [Category.{v} C]

/-- The faithful subcategory inclusion `Env(C) ⥤ Env⁺(C)` of HTT Notation 5.5.9.4. -/
def inclusion : FiniteProductEnvelopeSubcategory.{w} C ⥤ FiniteProductEnvelope.{w} C where
  obj X := X.toEnvelope
  map f := f.toHom

instance : (inclusion.{w} C).Faithful where
  map_injective h := Hom.ext h

@[simp]
theorem inclusion_obj (X : FiniteProductEnvelopeSubcategory.{w} C) :
    (inclusion.{w} C).obj X = X.toEnvelope := rfl

@[simp]
theorem inclusion_map {X Y : FiniteProductEnvelopeSubcategory.{w} C} (f : X ⟶ Y) :
    (inclusion.{w} C).map f = f.toHom := rfl

/-- An object of `Env⁺(C)` belongs to the essential image of `inclusion : Env(C) ⥤ Env⁺(C)` if and
only if its indexing set is nonempty. -/
theorem mem_essImage_inclusion_iff (X : FiniteProductEnvelope.{w} C) :
    (inclusion.{w} C).essImage X ↔ Nonempty X.Index := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact Y.nonempty.map (indexEquivOfIso e)
  · intro h
    exact ⟨⟨X, h⟩, ⟨Iso.refl X⟩⟩

/-- A morphism in `Env⁺(C)` between objects of `Env(C)` lies in the image of
`inclusion : Env(C) ⥤ Env⁺(C)` if and only if its reindexing map is surjective. -/
theorem exists_map_inclusion_iff {X Y : FiniteProductEnvelopeSubcategory.{w} C}
    (f : (inclusion.{w} C).obj X ⟶ (inclusion.{w} C).obj Y) :
    (∃ g : X ⟶ Y, (inclusion.{w} C).map g = f) ↔
      Function.Surjective (FiniteProductEnvelope.reindex f) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.surjective
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

/-- The empty-index family `(∅, !)` in `Env⁺(C)`. -/
abbrev emptyFamily : FiniteProductEnvelope.{w} C :=
  FiniteProductEnvelope.ofFamily PEmpty.{w + 1} PEmpty.elim

/-- The empty-index family is a terminal object of `Env⁺(C)`. -/
def isTerminal_emptyFamily : IsTerminal (emptyFamily.{w} C) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ FiniteProductEnvelope.homMk PEmpty.elim (fun i ↦ PEmpty.elim i))
    (fun _ _ ↦ envelope_hom_ext (funext fun i ↦ PEmpty.elim i) (fun i ↦ PEmpty.elim i))

/-- The empty-index terminal object lies in `Env⁺(C)` but never in the essential image of
`inclusion : Env(C) ⥤ Env⁺(C)`. -/
theorem emptyFamily_not_mem_essImage_inclusion :
    ¬ (inclusion.{w} C).essImage (emptyFamily.{w} C) := by
  rw [mem_essImage_inclusion_iff]
  rintro ⟨i⟩
  exact PEmpty.elim i

/-- The fully faithful singleton embedding `θ : C ⥤ Env(C)` of HTT Notation 5.5.9.4 sending
`c ↦ (*, {c})`. -/
def theta : C ⥤ FiniteProductEnvelopeSubcategory.{w} C where
  obj c := ⟨(FiniteProductEnvelope.theta.{w} C).obj c, ⟨PUnit.unit⟩⟩
  map f := ⟨(FiniteProductEnvelope.theta.{w} C).map f, Function.surjective_id⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

/-- The singleton embedding `θ : C ⥤ Env(C)` factors `FiniteProductEnvelope.theta : C ⥤ Env⁺(C)`
through `inclusion : Env(C) ⥤ Env⁺(C)`. -/
theorem theta_comp_inclusion :
    theta.{w} C ⋙ inclusion.{w} C = FiniteProductEnvelope.theta.{w} C := rfl

/-- The singleton embedding `θ : C ⥤ Env(C)` is fully faithful (HTT Notation 5.5.9.4). -/
def fullyFaithfulTheta : (theta.{w} C).FullyFaithful where
  preimage f := FiniteProductEnvelope.fullyFaithfulTheta.{w}.preimage f.toHom
  map_preimage f := Hom.ext (FiniteProductEnvelope.fullyFaithfulTheta.{w}.map_preimage f.toHom)
  preimage_map f := FiniteProductEnvelope.fullyFaithfulTheta.{w}.preimage_map f

instance : (theta.{w} C).Full := (fullyFaithfulTheta.{w} C).full
instance : (theta.{w} C).Faithful := (fullyFaithfulTheta.{w} C).faithful

/-- For any chosen object `c : C`, the projection `(c, c) ⟶ (c)` in `Env⁺(C)` with constant
reindexing map `PUnit → ULift (Fin 2)` does not lie in `Env(C)`. -/
def nonSurjectiveProjection (c : C) :
    (inclusion.{w} C).obj (ofFamily (ULift.{w} (Fin 2)) (fun _ ↦ c)) ⟶
      (inclusion.{w} C).obj ((theta.{w} C).obj c) :=
  FiniteProductEnvelope.homMk (fun _ ↦ ULift.up (0 : Fin 2)) (fun _ ↦ 𝟙 c)

/-- The non-surjective projection `(c, c) ⟶ (c)` has no preimage under `inclusion : Env(C) ⥤ Env⁺(C)`. -/
theorem not_exists_map_nonSurjectiveProjection (c : C) :
    ¬ ∃ g : ofFamily (ULift.{w} (Fin 2)) (fun _ ↦ c) ⟶ (theta.{w} C).obj c,
      (inclusion.{w} C).map g = nonSurjectiveProjection.{w} C c := by
  rw [exists_map_inclusion_iff]
  intro hsurj
  obtain ⟨_, h01⟩ := hsurj (ULift.up (1 : Fin 2))
  have h : (0 : Fin 2) = 1 := congrArg ULift.down h01
  exact absurd h (by decide)

/-- Whenever `C` is nonempty, the subcategory inclusion `Env(C) ⥤ Env⁺(C)` is not full. -/
theorem not_full_inclusion_of_nonempty [Nonempty C] : ¬ (inclusion.{w} C).Full := by
  intro hfull
  obtain ⟨c⟩ := ‹Nonempty C›
  exact not_exists_map_nonSurjectiveProjection.{w} C c
    ⟨(inclusion.{w} C).preimage (nonSurjectiveProjection.{w} C c),
      (inclusion.{w} C).map_preimage _⟩

/-- When `C` is empty, `Env(C)` has no objects (since every object requires a nonempty index set). -/
theorem isEmpty_of_isEmpty [IsEmpty C] : IsEmpty (FiniteProductEnvelopeSubcategory.{w} C) :=
  ⟨fun X ↦ isEmptyElim (X.component (Classical.arbitrary X.Index))⟩

/-- Conversely, when `C` is empty, `inclusion : Env(C) ⥤ Env⁺(C)` is vacuously full. -/
theorem full_inclusion_of_isEmpty [IsEmpty C] : (inclusion.{w} C).Full :=
  haveI := isEmpty_of_isEmpty.{w} C
  { map_surjective := fun {X} ↦ isEmptyElim X }

end InclusionAndTheta

section FreeFiniteProducts

variable {C : Type u} [Category.{v} C]

/-- The explicit product fan of a finite family of objects in `Env⁺(C)` has indexing set the
dependent sum of the individual indexing sets. -/
def productFan {J : Type w} [Finite J] (D : J → FiniteProductEnvelope.{w} C) :
    Fan D :=
  Fan.mk
    (FiniteProductEnvelope.ofFamily (Σ j : J, (D j).Index) (fun p ↦ (D p.1).component p.2))
    (fun j ↦ FiniteProductEnvelope.homMk (fun i ↦ ⟨j, i⟩) (fun _ ↦ 𝟙 _))

/-- `productFan D` is a limit fan in `Env⁺(C)`. -/
def isLimitProductFan {J : Type w} [Finite J] (D : J → FiniteProductEnvelope.{w} C) :
    IsLimit (productFan D) :=
  Fan.IsLimit.mk (productFan D)
    (fun s ↦ FiniteProductEnvelope.homMk
      (X := s.pt)
      (Y := FiniteProductEnvelope.ofFamily (Σ j : J, (D j).Index) (fun p ↦ (D p.1).component p.2))
      (fun p ↦ FiniteProductEnvelope.reindex (s.proj p.1) p.2)
      (fun p ↦ FiniteProductEnvelope.componentMap (s.proj p.1) p.2))
    (fun s j ↦ envelope_hom_ext rfl (fun i ↦ by
      change FiniteProductEnvelope.componentMap (s.proj j) i ≫ 𝟙 _ = _
      simp))
    (fun s m hm ↦ by
      apply ObjectProperty.hom_ext
      apply Quiver.Hom.unop_inj
      have hcomp (j : J) :
          (FiniteProductEnvelope.inclusion.map (m ≫ (productFan D).proj j)).unop =
            (FiniteProductEnvelope.inclusion.map (s.proj j)).unop :=
        congrArg Quiver.Hom.unop (congrArg FiniteProductEnvelope.inclusion.map (hm j))
      have hre : (FiniteProductEnvelope.inclusion.map m).unop.f =
          fun p : Σ j : J, (D j).Index ↦ FiniteProductEnvelope.reindex (s.proj p.1) p.2 := by
        funext ⟨j, i⟩
        exact congrFun (congrArg FormalCoproduct.Hom.f (hcomp j)) i
      refine FormalCoproduct.hom_ext hre ?_
      rintro ⟨j, i⟩
      have hφ := (FormalCoproduct.hom_ext_iff _ _).mp (hcomp j) |>.2 i
      simpa [productFan, FiniteProductEnvelope.homMk] using hφ)

/-- Every finite family `X` in `Env⁺(C)` is itself the product of the singletons
`θ(X.component i)` with projections `X.projection i`. -/
def selfProductFan (X : FiniteProductEnvelope.{w} C) :
    Fan (fun i : X.Index ↦ (FiniteProductEnvelope.theta.{w} C).obj (X.component i)) :=
  Fan.mk X (fun i ↦ X.projection i)

/-- `selfProductFan X` is a limit fan in `Env⁺(C)`. -/
def isLimitSelfProductFan (X : FiniteProductEnvelope.{w} C) :
    IsLimit (selfProductFan X) :=
  Fan.IsLimit.mk (selfProductFan X)
    (fun s ↦ FiniteProductEnvelope.homMk
      (X := s.pt) (Y := X)
      (fun i ↦ FiniteProductEnvelope.reindex (s.proj i) PUnit.unit)
      (fun i ↦ FiniteProductEnvelope.componentMap (s.proj i) PUnit.unit))
    (fun s i ↦ envelope_hom_ext (funext fun ⟨⟩ ↦ rfl) (fun ⟨⟩ ↦ by
      change FiniteProductEnvelope.componentMap (s.proj i) PUnit.unit ≫ 𝟙 _ = _
      simp))
    (fun s m hm ↦ by
      apply ObjectProperty.hom_ext
      apply Quiver.Hom.unop_inj
      have hcomp (i : X.Index) :
          (FiniteProductEnvelope.inclusion.map (m ≫ X.projection i)).unop =
            (FiniteProductEnvelope.inclusion.map (s.proj i)).unop :=
        congrArg Quiver.Hom.unop (congrArg FiniteProductEnvelope.inclusion.map (hm i))
      have hre : (FiniteProductEnvelope.inclusion.map m).unop.f =
          fun i : X.Index ↦ FiniteProductEnvelope.reindex (s.proj i) PUnit.unit := by
        funext i
        exact congrFun (congrArg FormalCoproduct.Hom.f (hcomp i)) PUnit.unit
      refine FormalCoproduct.hom_ext hre ?_
      intro i
      have hφ := (FormalCoproduct.hom_ext_iff _ _).mp (hcomp i) |>.2 PUnit.unit
      change (𝟙 _ ≫ m.hom.unop.φ i) ≫ eqToHom (congrArg (unop s.pt.obj).obj (congrFun hre i)) =
        (s.proj i).hom.unop.φ PUnit.unit at hφ
      rw [Category.id_comp] at hφ
      exact hφ)

/-- `Env⁺(C)` admits all finite products (HTT Notation 5.5.9.4). -/
instance hasFiniteProducts_envelope (C : Type u) [Category.{v} C] :
    HasFiniteProducts (FiniteProductEnvelope.{w} C) where
  out n := by
    let e : Discrete (ULift.{w} (Fin n)) ≌ Discrete (Fin n) :=
      Discrete.equivalence Equiv.ulift
    have : HasLimitsOfShape (Discrete (ULift.{w} (Fin n))) (FiniteProductEnvelope.{w} C) :=
      { has_limit := fun K ↦
          have : HasLimit (Discrete.functor (K.obj ∘ Discrete.mk)) :=
            ⟨⟨⟨productFan (K.obj ∘ Discrete.mk), isLimitProductFan (K.obj ∘ Discrete.mk)⟩⟩⟩
          hasLimit_of_iso (Discrete.natIsoFunctor (F := K)).symm }
    exact hasLimitsOfShape_of_equivalence e

/-- Functoriality `Env⁺(F) : Env⁺(C) ⥤ Env⁺(D)` of the finite-product envelope. -/
def mapEnvelopePlus {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    FiniteProductEnvelope.{w} C ⥤ FiniteProductEnvelope.{w} D where
  obj X := FiniteProductEnvelope.ofFamily X.Index (fun i ↦ F.obj (X.component i))
  map {X Y} f := FiniteProductEnvelope.homMk
    (C := D)
    (X := FiniteProductEnvelope.ofFamily X.Index (fun i ↦ F.obj (X.component i)))
    (Y := FiniteProductEnvelope.ofFamily Y.Index (fun i ↦ F.obj (Y.component i)))
    (FiniteProductEnvelope.reindex (C := C) f)
    (fun i ↦ F.map (FiniteProductEnvelope.componentMap (C := C) f i))
  map_id X := envelope_hom_ext rfl (fun i ↦ by
    change F.map (𝟙 (X.component i)) = 𝟙 _ ≫ 𝟙 _
    simp)
  map_comp f g := envelope_hom_ext rfl (fun i ↦ by
    change F.map (FiniteProductEnvelope.componentMap (C := C) f _ ≫
        FiniteProductEnvelope.componentMap (C := C) g _) =
      𝟙 _ ≫ F.map _ ≫ F.map _
    rw [Category.id_comp, F.map_comp]
    rfl)

@[simp]
theorem mapEnvelopePlus_reindex {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {X Y : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) :
    FiniteProductEnvelope.reindex (C := D) ((mapEnvelopePlus.{w} F).map f) =
      FiniteProductEnvelope.reindex (C := C) f := rfl

@[simp]
theorem mapEnvelopePlus_componentMap {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {X Y : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) (i : Y.Index) :
    FiniteProductEnvelope.componentMap (C := D) ((mapEnvelopePlus.{w} F).map f) i =
      F.map (FiniteProductEnvelope.componentMap (C := C) f i) := rfl

/-- `Env⁺(F)` preserves finite products (it maps the explicit product fan to the explicit product
fan). -/
instance preservesFiniteProducts_mapEnvelopePlus {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    PreservesFiniteProducts (mapEnvelopePlus.{w} F) where
  preserves n := by
    let e : Discrete (ULift.{w} (Fin n)) ≌ Discrete (Fin n) :=
      Discrete.equivalence Equiv.ulift
    have : PreservesLimitsOfShape (Discrete (ULift.{w} (Fin n))) (mapEnvelopePlus.{w} F) :=
      { preservesLimit := fun {K} ↦
          preservesLimit_of_preserves_limit_cone
            ((IsLimit.postcomposeInvEquiv Discrete.natIsoFunctor _).symm
              (isLimitProductFan (K.obj ∘ Discrete.mk)))
            (by
              let isoD : Discrete.functor (fun j : ULift.{w} (Fin n) ↦
                  (mapEnvelopePlus.{w} F).obj (K.obj ⟨j⟩)) ≅ K ⋙ mapEnvelopePlus.{w} F :=
                Discrete.natIso (fun _ ↦ Iso.refl _)
              refine (IsLimit.postcomposeInvEquiv isoD _).toFun ?_
              exact IsLimit.ofIsoLimit
                (isLimitProductFan (fun j ↦ (mapEnvelopePlus.{w} F).obj (K.obj ⟨j⟩)))
                (Cone.ext (Iso.refl _) (fun ⟨j⟩ ↦ by
                  dsimp only [Cone.postcompose_obj_π, Functor.mapCone_π_app, Iso.refl_hom,
                    NatTrans.comp_app]
                  rw [Category.id_comp]
                  have h1 : isoD.inv.app ⟨j⟩ =
                      𝟙 ((mapEnvelopePlus.{w} F).obj (K.obj ⟨j⟩)) := by simp [isoD]
                  have h2 : Discrete.natIsoFunctor.inv.app ⟨j⟩ = 𝟙 (K.obj ⟨j⟩) := rfl
                  rw [h1, h2]
                  have hc1 : (productFan (K.obj ∘ Discrete.mk)).π.app ⟨j⟩ ≫ 𝟙 (K.obj ⟨j⟩) =
                      (productFan (K.obj ∘ Discrete.mk)).π.app ⟨j⟩ := Category.comp_id _
                  rw [hc1]
                  refine (?_ : (productFan fun j ↦ (mapEnvelopePlus.{w} F).obj (K.obj ⟨j⟩)).π.app ⟨j⟩ =
                    (mapEnvelopePlus.{w} F).map ((productFan (K.obj ∘ Discrete.mk)).π.app ⟨j⟩)).trans
                    (Category.comp_id _).symm
                  exact envelope_hom_ext rfl (fun i ↦ by
                    change 𝟙 _ = 𝟙 _ ≫ F.map (𝟙 _)
                    simp)))) }
    exact preservesLimitsOfShape_of_equiv e (mapEnvelopePlus.{w} F)

/-- Functoriality `Env(F) : Env(C) ⥤ Env(D)` on the nonempty surjective subcategory. -/
def mapEnvelope {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    FiniteProductEnvelopeSubcategory.{w} C ⥤ FiniteProductEnvelopeSubcategory.{w} D where
  obj X := ⟨(mapEnvelopePlus.{w} F).obj X.toEnvelope, X.nonempty⟩
  map f := ⟨(mapEnvelopePlus.{w} F).map f.toHom, f.surjective⟩
  map_id X := Hom.ext ((mapEnvelopePlus.{w} F).map_id X.toEnvelope)
  map_comp f g := Hom.ext ((mapEnvelopePlus.{w} F).map_comp f.toHom g.toHom)

theorem mapEnvelope_comp_inclusion {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    mapEnvelope.{w} F ⋙ inclusion.{w} D = inclusion.{w} C ⋙ mapEnvelopePlus.{w} F := rfl

noncomputable section

variable (C) [HasFiniteProducts C]

/-- The product-preserving left inverse `φ⁺_C : Env⁺(C) ⥤ C` of HTT Notation 5.5.9.4 sending
`(J, {C_j}_{j ∈ J}) ↦ ∏_{j ∈ J} C_j`, defined using only `[HasFiniteProducts C]`. -/
def phiPlus : FiniteProductEnvelope.{w} C ⥤ C where
  obj X := ∏ᶜ X.component
  map {X Y} f := Pi.lift fun j' ↦
    Pi.π X.component (FiniteProductEnvelope.reindex f j') ≫
      FiniteProductEnvelope.componentMap f j'
  map_id X := Pi.hom_ext _ _ fun i ↦ by simp
  map_comp {X Y Z} f g := Pi.hom_ext _ _ fun i ↦ by
    simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    rfl

/-- The restriction `φ_C = φ⁺_C|_{Env(C)} : Env(C) ⥤ C` of HTT Notation 5.5.9.4. -/
def phi : FiniteProductEnvelopeSubcategory.{w} C ⥤ C :=
  inclusion.{w} C ⋙ phiPlus.{w} C

@[reassoc (attr := simp)]
theorem phiPlus_map_π {X Y : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) (j' : Y.Index) :
    (phiPlus.{w} C).map f ≫ Pi.π Y.component j' =
      Pi.π X.component (FiniteProductEnvelope.reindex f j') ≫
        FiniteProductEnvelope.componentMap f j' :=
  Pi.lift_comp_π _ j'

/-- `φ⁺_C : Env⁺(C) ⥤ C` preserves finite products (HTT Notation 5.5.9.4). -/
instance preservesFiniteProducts_phiPlus : PreservesFiniteProducts (phiPlus.{w} C) where
  preserves n := by
    let e : Discrete (ULift.{w} (Fin n)) ≌ Discrete (Fin n) :=
      Discrete.equivalence Equiv.ulift
    have : PreservesLimitsOfShape (Discrete (ULift.{w} (Fin n))) (phiPlus.{w} C) :=
      { preservesLimit := fun {K} ↦
          preservesLimit_of_preserves_limit_cone
            ((IsLimit.postcomposeInvEquiv Discrete.natIsoFunctor _).symm
              (isLimitProductFan (K.obj ∘ Discrete.mk)))
            (by
              let F : ULift.{w} (Fin n) → FiniteProductEnvelope.{w} C := fun j ↦ K.obj ⟨j⟩
              let isoD : Discrete.functor (fun j ↦ (phiPlus.{w} C).obj (F j)) ≅
                  K ⋙ phiPlus.{w} C :=
                Discrete.natIso (fun _ ↦ Iso.refl _)
              refine (IsLimit.postcomposeInvEquiv isoD _).toFun ?_
              let c : Fan (fun j ↦ (phiPlus.{w} C).obj (F j)) :=
                Fan.mk ((phiPlus.{w} C).obj (productFan F).pt)
                  (fun j ↦ (phiPlus.{w} C).map ((productFan F).proj j))
              have hc : IsLimit c := Fan.IsLimit.mk c
                (fun s ↦ Pi.lift fun p : Σ j : ULift.{w} (Fin n), (F j).Index ↦
                  s.proj p.1 ≫ Pi.π (F p.1).component p.2)
                (fun s j ↦ Pi.hom_ext _ _ fun i ↦ by
                  change (Pi.lift _ ≫ (phiPlus.{w} C).map ((productFan F).proj j)) ≫
                    Pi.π (F j).component i = _
                  rw [Category.assoc, phiPlus_map_π]
                  simp [productFan])
                (fun s m hm ↦ Pi.hom_ext (f := (productFan F).pt.component) _ _ fun p ↦ by
                  rcases p with ⟨j, i⟩
                  have h := congrArg (fun u ↦ u ≫ Pi.π (F j).component i) (hm j)
                  change (m ≫ (phiPlus.{w} C).map ((productFan F).proj j)) ≫
                    Pi.π (F j).component i = _ at h
                  rw [Category.assoc, phiPlus_map_π] at h
                  have h' : m ≫ Pi.π (productFan F).pt.component ⟨j, i⟩ =
                      s.proj j ≫ Pi.π (F j).component i := by
                    simpa [productFan] using h
                  have hpi : (Pi.lift (f := (productFan F).pt.component)
                      (fun q : (productFan F).pt.Index ↦
                        s.proj q.1 ≫ Pi.π (F q.1).component q.2)) ≫
                      Pi.π (productFan F).pt.component ⟨j, i⟩ =
                      s.proj j ≫ Pi.π (F j).component i :=
                    Pi.lift_comp_π (f := (productFan F).pt.component) _ ⟨j, i⟩
                  exact h'.trans hpi.symm)
              exact IsLimit.ofIsoLimit hc (Cone.ext (Iso.refl _) (fun ⟨j⟩ ↦ by
                dsimp only [c, Cone.postcompose_obj_π, Functor.mapCone_π_app, Iso.refl_hom,
                  NatTrans.comp_app]
                rw [Category.id_comp]
                have h1 : isoD.inv.app ⟨j⟩ = 𝟙 ((phiPlus.{w} C).obj (F j)) := by simp [isoD]
                have h2 : Discrete.natIsoFunctor.inv.app ⟨j⟩ = 𝟙 (K.obj ⟨j⟩) := rfl
                rw [h1, h2]
                have hc1 : (productFan (K.obj ∘ Discrete.mk)).π.app ⟨j⟩ ≫ 𝟙 (K.obj ⟨j⟩) =
                    (productFan (K.obj ∘ Discrete.mk)).π.app ⟨j⟩ := Category.comp_id _
                rw [hc1]
                exact (Category.comp_id _).symm))) }
    exact preservesLimitsOfShape_of_equiv e (phiPlus.{w} C)

/-- `φ⁺_C` is a left inverse to the singleton embedding `θ : C ⥤ Env⁺(C)` up to canonical natural
isomorphism `θ ⋙ φ⁺_C ≅ 𝟭 C` (HTT Notation 5.5.9.4). -/
def thetaCompPhiPlusIso : FiniteProductEnvelope.theta.{w} C ⋙ phiPlus.{w} C ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun c ↦
      { hom := Pi.π ((FiniteProductEnvelope.theta.{w} C).obj c).component PUnit.unit
        inv := Pi.lift (f := ((FiniteProductEnvelope.theta.{w} C).obj c).component)
          (fun _ : PUnit.{w + 1} ↦ 𝟙 c)
        hom_inv_id := Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
        inv_hom_id := Pi.lift_comp_π _ PUnit.unit })
    (fun f ↦ by
      change (phiPlus.{w} C).map ((FiniteProductEnvelope.theta.{w} C).map f) ≫
        Pi.π _ PUnit.unit = _
      rw [phiPlus_map_π]
      rfl)

/-- `φ_C` is a left inverse to `θ : C ⥤ Env(C)` up to canonical natural isomorphism
`θ ⋙ φ_C ≅ 𝟭 C`. -/
def thetaCompPhiIso : theta.{w} C ⋙ phi.{w} C ≅ 𝟭 C :=
  thetaCompPhiPlusIso.{w} C

/-- Essential uniqueness for finite-product-preserving functors out of `Env⁺(C)`
(HTT Notation 5.5.9.4): any finite-product-preserving functor `G : Env⁺(C) ⥤ D` into a category
with finite products is canonically isomorphic to `Env⁺(θ ⋙ G) ⋙ φ⁺_D`. (The full equivalence
between product-preserving functors `Env⁺(C) ⥤ D` and `C ⥤ D` is not packaged here.) -/
def freeFiniteProductsIso {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [HasFiniteProducts D] (G : FiniteProductEnvelope.{w} C ⥤ D) [PreservesFiniteProducts G] :
    G ≅ mapEnvelopePlus.{w} (FiniteProductEnvelope.theta.{w} C ⋙ G) ⋙ phiPlus.{w} D := by
  haveI (X : FiniteProductEnvelope.{w} C) :
      PreservesLimitsOfShape (Discrete X.Index) G := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.Index
    exact preservesLimitsOfShape_of_equiv (Discrete.equivalence e.symm) G
  let fanOf (X : FiniteProductEnvelope.{w} C) :
      Fan (fun i : X.Index ↦ G.obj ((FiniteProductEnvelope.theta.{w} C).obj (X.component i))) :=
    Fan.mk (G.obj X) (fun i ↦ G.map (X.projection i))
  let isLimFanOf (X : FiniteProductEnvelope.{w} C) : IsLimit (fanOf X) := by
    let isoD : Discrete.functor (fun i : X.Index ↦
        (FiniteProductEnvelope.theta.{w} C).obj (X.component i)) ⋙ G ≅
      Discrete.functor (fun i : X.Index ↦
        G.obj ((FiniteProductEnvelope.theta.{w} C).obj (X.component i))) :=
      Discrete.natIso (fun _ ↦ Iso.refl _)
    refine IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv isoD _).symm (isLimitOfPreserves G (isLimitSelfProductFan X)))
      (Cone.ext (Iso.refl _) (fun ⟨i⟩ ↦ by simp [fanOf, selfProductFan, isoD]))
  let isoAt (X : FiniteProductEnvelope.{w} C) :
      G.obj X ≅ (mapEnvelopePlus.{w} (FiniteProductEnvelope.theta.{w} C ⋙ G) ⋙
        phiPlus.{w} D).obj X :=
    (isLimFanOf X).conePointUniqueUpToIso (limit.isLimit _)
  refine NatIso.ofComponents isoAt (fun {X Y} f ↦ ?_)
  refine Pi.hom_ext _ _ fun i ↦ ?_
  have hcomp (Z : FiniteProductEnvelope.{w} C) (j : Z.Index) :
      (isoAt Z).hom ≫ Pi.π _ j = G.map (Z.projection j) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (isLimFanOf Z) (limit.isLimit _) ⟨j⟩
  change (G.map f ≫ (isoAt Y).hom) ≫ Pi.π _ i =
    ((isoAt X).hom ≫ (phiPlus.{w} D).map ((mapEnvelopePlus.{w} _).map f)) ≫ Pi.π _ i
  rw [Category.assoc, Category.assoc, phiPlus_map_π, hcomp Y i, ← G.map_comp,
    FiniteProductEnvelope.comp_projection, G.map_comp]
  simpa [mapEnvelopePlus] using congrArg (· ≫ G.map ((FiniteProductEnvelope.theta.{w} C).map
    (FiniteProductEnvelope.componentMap f i))) (hcomp X (FiniteProductEnvelope.reindex f i)).symm

end

end FreeFiniteProducts

section DiagramExtensions

variable (C : Type u) [Category.{v} C] (A : Type u') [Category.{v'} A] [HasFiniteProducts A]

noncomputable section

/-- The finite-product diagram extension `E⁺(F) = φ⁺_A ∘ Env⁺(F)` of HTT Notation 5.5.9.4
(printed p. 518), sending `(J, {C_j}_{j ∈ J}) ↦ ∏_{j ∈ J} F(C_j)`. -/
def EPlusObj (F : C ⥤ A) : FiniteProductEnvelope.{w} C ⥤ A :=
  mapEnvelopePlus.{w} F ⋙ phiPlus.{w} A

/-- The coordinate projection of `E⁺(F)` at a finite family `X` and index `i : X.Index`. -/
abbrev ePlusProjection {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
    [HasFiniteProducts A] (F : C ⥤ A) (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    (EPlusObj.{w} C A F).obj X ⟶ F.obj (X.component i) :=
  Pi.π ((mapEnvelopePlus.{w} F).obj X).component i

/-- The functor `E⁺ : (C ⥤ A) ⥤ (Env⁺(C) ⥤ A)` of HTT Notation 5.5.9.4. -/
def EPlusFunctor : (C ⥤ A) ⥤ (FiniteProductEnvelope.{w} C ⥤ A) where
  obj := EPlusObj.{w} C A
  map {F G} η :=
    { app := fun X ↦ Limits.Pi.map (f := ((mapEnvelopePlus.{w} F).obj X).component)
        (g := ((mapEnvelopePlus.{w} G).obj X).component)
        (fun i : X.Index ↦ η.app (X.component i))
      naturality := fun {X Y} f ↦ Pi.hom_ext _ _ fun j' ↦ by
        change ((EPlusObj.{w} C A F).map f ≫ Limits.Pi.map _) ≫
            ePlusProjection G Y j' =
          (Limits.Pi.map _ ≫ (EPlusObj.{w} C A G).map f) ≫
            ePlusProjection G Y j'
        rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
        dsimp only [EPlusObj]
        rw [Functor.comp_map, phiPlus_map_π_assoc, Functor.comp_map, phiPlus_map_π,
          Limits.Pi.map_π_assoc]
        simp [mapEnvelopePlus, η.naturality] }
  map_id F := by
    apply NatTrans.ext
    funext X
    exact Pi.hom_ext (f := ((mapEnvelopePlus.{w} F).obj X).component) _ _ fun i ↦ by
      rw [Limits.Pi.map_π]
      simp only [NatTrans.id_app, Category.id_comp]
      exact Category.comp_id _
  map_comp {F G H} η θ := by
    apply NatTrans.ext
    funext X
    exact Pi.hom_ext (f := ((mapEnvelopePlus.{w} H).obj X).component) _ _ fun i ↦ by simp

/-- The restricted diagram extension `E(F) = E⁺(F)|_{Env(C)}` of HTT Notation 5.5.9.4. -/
def EObj (F : C ⥤ A) : FiniteProductEnvelopeSubcategory.{w} C ⥤ A :=
  inclusion.{w} C ⋙ EPlusObj.{w} C A F

/-- The functor `E : (C ⥤ A) ⥤ (Env(C) ⥤ A)` of HTT Notation 5.5.9.4. -/
def EFunctor : (C ⥤ A) ⥤ (FiniteProductEnvelopeSubcategory.{w} C ⥤ A) :=
  EPlusFunctor.{w} C A ⋙ (whiskeringLeft _ _ A).obj (inclusion.{w} C)

@[simp]
theorem EPlusFunctor_obj (F : C ⥤ A) :
    (EPlusFunctor.{w} C A).obj F = EPlusObj.{w} C A F := rfl

@[simp]
theorem EFunctor_obj (F : C ⥤ A) :
    (EFunctor.{w} C A).obj F = EObj.{w} C A F := rfl

/-- Restriction `θ* : (Env(C) ⥤ A) ⥤ (C ⥤ A)` along the singleton embedding `θ : C ⥤ Env(C)`. -/
abbrev restrict : (FiniteProductEnvelopeSubcategory.{w} C ⥤ A) ⥤ (C ⥤ A) :=
  (whiskeringLeft _ _ A).obj (theta.{w} C)

/-- The canonical natural isomorphism `θ* ∘ E ≅ id` of HTT Notation 5.5.9.4 (printed p. 518). -/
def thetaRestrictCompEIso : EFunctor.{w} C A ⋙ restrict.{w} C A ≅ 𝟭 (C ⥤ A) :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun c ↦
        { hom := ePlusProjection F ((FiniteProductEnvelope.theta.{w} C).obj c) PUnit.unit
          inv := Pi.lift (f := ((mapEnvelopePlus.{w} F).obj
            ((FiniteProductEnvelope.theta.{w} C).obj c)).component)
            (fun _ : PUnit.{w + 1} ↦ 𝟙 (F.obj c))
          hom_inv_id := Pi.hom_ext
            (f := ((mapEnvelopePlus.{w} F).obj ((FiniteProductEnvelope.theta.{w} C).obj c)).component)
            _ _ fun ⟨⟩ ↦ by
              rw [Category.assoc, Pi.lift_comp_π]
              exact (Category.comp_id _).trans (Category.id_comp _).symm
          inv_hom_id := Pi.lift_comp_π _ PUnit.unit })
      (fun {c d} f ↦ by
        change (phiPlus.{w} A).map ((mapEnvelopePlus.{w} F).map
          ((FiniteProductEnvelope.theta.{w} C).map f)) ≫
          ePlusProjection F ((FiniteProductEnvelope.theta.{w} C).obj d) PUnit.unit = _
        rw [phiPlus_map_π]
        rfl))
    (fun {F G} η ↦ by
      apply NatTrans.ext
      funext c
      change Limits.Pi.map (fun _ : PUnit.{w + 1} ↦ η.app c) ≫
        ePlusProjection G ((FiniteProductEnvelope.theta.{w} C).obj c) PUnit.unit = _
      exact Limits.Pi.map_π _ PUnit.unit)

/-- When `A` admits all `w`-small products (such as `A = SSet.{w}`), the diagram extension `E⁺`
defined via `φ⁺_A ∘ Env⁺(F)` is canonically isomorphic to `FiniteProductEnvelope.extend` from
HTT Remark 5.5.9.5 (`HigherToposTheory/Chapter5/FiniteProductExtension.lean`). -/
def EPlusFunctorIsoExtend [HasProducts.{w} A] :
    EPlusFunctor.{w} C A ≅ FiniteProductEnvelope.extend.{w} C A := by
  let isoObj (F : C ⥤ A) (X : FiniteProductEnvelope.{w} C) :
      ((EPlusFunctor.{w} C A).obj F).obj X ≅ ((FiniteProductEnvelope.extend.{w} C A).obj F).obj X :=
    (limit.isLimit (Discrete.functor ((mapEnvelopePlus.{w} F).obj X).component)).conePointUniqueUpToIso
      (limit.isLimit (Discrete.functor fun j : X.Index ↦ F.obj (X.component j)))
  have hiso_hom (F : C ⥤ A) (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
      (isoObj F X).hom ≫ FiniteProductEnvelope.productProjection F X i =
        ePlusProjection F X i :=
    IsLimit.conePointUniqueUpToIso_hom_comp
      (limit.isLimit (Discrete.functor ((mapEnvelopePlus.{w} F).obj X).component))
      (limit.isLimit (Discrete.functor fun j : X.Index ↦ F.obj (X.component j))) ⟨i⟩
  refine NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents (isoObj F) (fun {X Y} f ↦ ?_))
    (fun {F G} η ↦ ?_)
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    change (((EPlusFunctor.{w} C A).obj F).map f ≫ (isoObj F Y).hom) ≫
        FiniteProductEnvelope.productProjection F Y i =
      ((isoObj F X).hom ≫ ((FiniteProductEnvelope.extend.{w} C A).obj F).map f) ≫
        FiniteProductEnvelope.productProjection F Y i
    rw [Category.assoc, Category.assoc, hiso_hom F Y i,
      FiniteProductEnvelope.extend_map_projection, ← Category.assoc, hiso_hom F X]
    exact phiPlus_map_π A ((mapEnvelopePlus.{w} F).map f) i
  · ext X
    refine Pi.hom_ext _ _ fun i ↦ ?_
    change (((EPlusFunctor.{w} C A).map η).app X ≫ (isoObj G X).hom) ≫
        FiniteProductEnvelope.productProjection G X i =
      ((isoObj F X).hom ≫ ((FiniteProductEnvelope.extend.{w} C A).map η).app X) ≫
        FiniteProductEnvelope.productProjection G X i
    rw [Category.assoc, Category.assoc, hiso_hom G X i,
      FiniteProductEnvelope.extend_app_projection, ← Category.assoc, hiso_hom F X]
    exact Limits.Pi.map_π (fun j : X.Index ↦ η.app (X.component j)) i

end

end DiagramExtensions

section SkeletalEquivalence

variable (C : Type u) [Category.{v} C]

/-- The standalone skeletal `Fin k`-indexed presentation of `Env⁺(C)`, living in `Type u`.
(No formal comparison functor to `EnrichedProductReflection.Family` is defined here.) -/
structure SkeletalEnvPlus where
  /-- The cardinality `k` of the finite index set `Fin k`. -/
  size : ℕ
  /-- The `k`-tuple of objects of `C`. -/
  obj : Fin size → C

namespace SkeletalEnvPlus

variable {C}

/-- A morphism in `SkeletalEnvPlus C`: a reindexing map `Fin Y.size → Fin X.size` and component
arrows `X.obj (reindex i) ⟶ Y.obj i`. -/
structure Hom (X Y : SkeletalEnvPlus C) where
  reindex : Fin Y.size → Fin X.size
  componentMap : ∀ i : Fin Y.size, X.obj (reindex i) ⟶ Y.obj i

theorem Hom.ext {X Y : SkeletalEnvPlus C} {f g : Hom X Y} (h : f.reindex = g.reindex)
    (hc : ∀ i : Fin Y.size, f.componentMap i = eqToHom (congrArg X.obj (congrFun h i)) ≫ g.componentMap i) :
    f = g := by
  cases f with
  | mk rf cf =>
    cases g with
    | mk rg cg =>
      dsimp only at h
      subst h
      congr 1
      funext i
      simpa using hc i

instance category : Category.{v} (SkeletalEnvPlus C) where
  Hom := Hom
  id X := ⟨id, fun _ ↦ 𝟙 _⟩
  comp f g := ⟨f.reindex ∘ g.reindex, fun i ↦ f.componentMap (g.reindex i) ≫ g.componentMap i⟩
  id_comp f := Hom.ext rfl (fun i ↦ by simp)
  comp_id f := Hom.ext rfl (fun i ↦ by simp)
  assoc f g h := Hom.ext rfl (fun i ↦ by simp [Category.assoc])

end SkeletalEnvPlus

/-- The standalone skeletal `Fin k`-indexed presentation of `Env(C)` (`0 < size` and surjective
reindexing maps), living in `Type u`. (No formal comparison to
`EnrichedProductReflection.Family.envelopeNonempty` is defined here.) -/
structure SkeletalEnv where
  /-- The underlying skeletal finite family. -/
  toPlus : SkeletalEnvPlus C
  /-- The index set `Fin size` is nonempty. -/
  pos : 0 < toPlus.size

namespace SkeletalEnv

variable {C}

/-- A morphism in `SkeletalEnv C` is a morphism in `SkeletalEnvPlus C` with surjective reindexing
map. -/
@[ext]
structure Hom (X Y : SkeletalEnv C) where
  toHom : X.toPlus ⟶ Y.toPlus
  surjective : Function.Surjective toHom.reindex

instance category : Category.{v} (SkeletalEnv C) where
  Hom := Hom
  id X := ⟨𝟙 X.toPlus, Function.surjective_id⟩
  comp f g := ⟨f.toHom ≫ g.toHom, f.surjective.comp g.surjective⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- The subcategory inclusion `SkeletalEnv C ⥤ SkeletalEnvPlus C`. -/
def inclusion (C : Type u) [Category.{v} C] : SkeletalEnv C ⥤ SkeletalEnvPlus C where
  obj X := X.toPlus
  map f := f.toHom

end SkeletalEnv

/-- Embedding the skeletal `Fin k` model `SkeletalEnvPlus C` into `Env⁺(C)` via `ULift (Fin k)`. -/
def ofSkeletalPlus : SkeletalEnvPlus C ⥤ FiniteProductEnvelope.{w} C where
  obj X := FiniteProductEnvelope.ofFamily (ULift.{w} (Fin X.size)) (fun i ↦ X.obj i.down)
  map f := FiniteProductEnvelope.homMk (fun i ↦ ULift.up (f.reindex i.down))
    (fun i ↦ f.componentMap i.down)
  map_id X := envelope_hom_ext rfl (fun i ↦ by
    change 𝟙 (X.obj i.down) = 𝟙 _ ≫ 𝟙 _
    simp)
  map_comp f g := envelope_hom_ext rfl (fun i ↦ by
    change f.componentMap (g.reindex i.down) ≫ g.componentMap i.down =
      𝟙 _ ≫ f.componentMap (g.reindex i.down) ≫ g.componentMap i.down
    simp)

/-- Embedding the skeletal `Fin k` model `SkeletalEnv C` into `Env(C)` via `ULift (Fin k)`. -/
def ofSkeletal : SkeletalEnv C ⥤ FiniteProductEnvelopeSubcategory.{w} C where
  obj X := ⟨(ofSkeletalPlus.{w} C).obj X.toPlus, ⟨ULift.up ⟨0, X.pos⟩⟩⟩
  map f := ⟨(ofSkeletalPlus.{w} C).map f.toHom, fun ⟨i⟩ ↦ by
    obtain ⟨j, hj⟩ := f.surjective i
    exact ⟨ULift.up j, congrArg ULift.up hj⟩⟩
  map_id X := Hom.ext ((ofSkeletalPlus.{w} C).map_id X.toPlus)
  map_comp f g := Hom.ext ((ofSkeletalPlus.{w} C).map_comp f.toHom g.toHom)

theorem ofSkeletal_comp_inclusion :
    ofSkeletal.{w} C ⋙ inclusion.{w} C = SkeletalEnv.inclusion C ⋙ ofSkeletalPlus.{w} C := rfl

/-- `ofSkeletalPlus : SkeletalEnvPlus C ⥤ Env⁺(C)` is an equivalence of categories, showing that
the arbitrary-finite-set envelope `Env⁺(C)` is equivalent to the skeletal `Fin k` model. -/
noncomputable def skeletalEquivalencePlus :
    SkeletalEnvPlus C ≌ FiniteProductEnvelope.{w} C := by
  haveI : (ofSkeletalPlus.{w} C).Full :=
    { map_surjective := fun {X Y} f ↦
        ⟨⟨fun i ↦ (FiniteProductEnvelope.reindex f (ULift.up i)).down,
          fun i ↦ FiniteProductEnvelope.componentMap f (ULift.up i)⟩,
          envelope_hom_ext rfl (fun ⟨i⟩ ↦ by simp [ofSkeletalPlus])⟩ }
  haveI : (ofSkeletalPlus.{w} C).Faithful :=
    { map_injective := fun {X Y f g} h ↦ by
        have h' : (FiniteProductEnvelope.inclusion.map ((ofSkeletalPlus.{w} C).map f)).unop =
            (FiniteProductEnvelope.inclusion.map ((ofSkeletalPlus.{w} C).map g)).unop :=
          congrArg Quiver.Hom.unop (congrArg FiniteProductEnvelope.inclusion.map h)
        have hre : f.reindex = g.reindex := by
          funext i
          exact congrArg ULift.down (congrFun (congrArg FormalCoproduct.Hom.f h') (ULift.up i))
        cases f with
        | mk rf cf =>
          cases g with
          | mk rg cg =>
            dsimp only at hre
            subst hre
            refine SkeletalEnvPlus.Hom.ext rfl ?_
            intro i
            have hφ := (FormalCoproduct.hom_ext_iff _ _).mp h' |>.2 (ULift.up i)
            have hφ' : (cf i).op = (cg i).op := by
              simpa [ofSkeletalPlus, FiniteProductEnvelope.homMk] using hφ
            simpa using Quiver.Hom.op_inj hφ' }
  haveI : (ofSkeletalPlus.{w} C).EssSurj :=
    { mem_essImage := fun X ↦ by
        obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.Index
        refine ⟨⟨n, X.component ∘ e.symm⟩, ⟨?_⟩⟩
        exact (ObjectProperty.isoMk _ (FormalCoproduct.isoOfComponents
          (X := X.obj.unop)
          (Y := ((ofSkeletalPlus.{w} C).obj ⟨n, X.component ∘ e.symm⟩).obj.unop)
          (e.trans Equiv.ulift.symm)
          (fun i ↦ eqToIso (congrArg (fun j ↦ (unop X.obj).obj j)
            (e.symm_apply_apply i).symm))).op) }
  haveI : (ofSkeletalPlus.{w} C).IsEquivalence := {}
  exact (ofSkeletalPlus.{w} C).asEquivalence

/-- `ofSkeletal : SkeletalEnv C ⥤ Env(C)` is an equivalence of categories, showing that the
arbitrary-finite-set subcategory `Env(C)` is equivalent to the skeletal `Fin k` model with
`0 < k` and surjective reindexing maps. -/
noncomputable def skeletalEquivalence :
    SkeletalEnv C ≌ FiniteProductEnvelopeSubcategory.{w} C := by
  haveI : (ofSkeletal.{w} C).Full :=
    { map_surjective := fun {X Y} f ↦
        ⟨⟨⟨fun i ↦ (reindex f (ULift.up i)).down,
            fun i ↦ componentMap f (ULift.up i)⟩,
          fun i ↦ by
            obtain ⟨⟨j⟩, hj⟩ := f.surjective (ULift.up i)
            exact ⟨j, congrArg ULift.down hj⟩⟩,
          Hom.ext (envelope_hom_ext rfl (fun ⟨i⟩ ↦ by simp [ofSkeletal, ofSkeletalPlus]))⟩ }
  haveI : (ofSkeletal.{w} C).Faithful :=
    { map_injective := fun {X Y f g} h ↦
        SkeletalEnv.Hom.ext ((skeletalEquivalencePlus.{w} C).functor.map_injective
          (show (ofSkeletalPlus.{w} C).map f.toHom = (ofSkeletalPlus.{w} C).map g.toHom from
            congrArg Hom.toHom h)) }
  haveI : (ofSkeletal.{w} C).EssSurj :=
    { mem_essImage := fun X ↦ by
        obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X.Index
        have hpos : 0 < n := by
          obtain ⟨i⟩ := X.nonempty
          exact Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact (e i).elim0)
        refine ⟨⟨⟨n, X.component ∘ e.symm⟩, hpos⟩, ⟨isoOfEnvelopeIso ?_⟩⟩
        exact (ObjectProperty.isoMk _ (FormalCoproduct.isoOfComponents
          (X := X.toEnvelope.obj.unop)
          (Y := ((ofSkeletal.{w} C).obj ⟨⟨n, X.component ∘ e.symm⟩, hpos⟩).toEnvelope.obj.unop)
          (e.trans Equiv.ulift.symm)
          (fun i ↦ eqToIso (congrArg (fun j ↦ (unop X.toEnvelope.obj).obj j)
            (e.symm_apply_apply i).symm))).op) }
  haveI : (ofSkeletal.{w} C).IsEquivalence := {}
  exact (ofSkeletal.{w} C).asEquivalence

instance essentiallySmall_envelope [SmallCategory C] :
    EssentiallySmall.{u} (FiniteProductEnvelope.{w} C) :=
  EssentiallySmall.mk' (skeletalEquivalencePlus.{w} C).symm

instance essentiallySmall_subcategory [SmallCategory C] :
    EssentiallySmall.{u} (FiniteProductEnvelopeSubcategory.{w} C) :=
  EssentiallySmall.mk' (skeletalEquivalence.{w} C).symm

end SkeletalEquivalence

section LeftKanExtensions

variable (C : Type u) [SmallCategory C] [HasFiniteProducts C]
variable (A : Type u') [Category.{v'} A] [HasFiniteProducts A] [HasColimitsOfSize.{u, u} A]

noncomputable section

instance hasPointwiseLeftKanExtension_phiPlus (G : FiniteProductEnvelope.{w} C ⥤ A) :
    (phiPlus.{w} C).HasPointwiseLeftKanExtension G := fun c ↦ by
  have : HasColimitsOfShape (CostructuredArrow (phiPlus.{w} C) c) A :=
    HasColimitsOfShape.of_essentiallySmall A (CostructuredArrow (phiPlus.{w} C) c)
  infer_instance

instance hasPointwiseLeftKanExtension_phi (G : FiniteProductEnvelopeSubcategory.{w} C ⥤ A) :
    (phi.{w} C).HasPointwiseLeftKanExtension G := fun c ↦ by
  have : HasColimitsOfShape (CostructuredArrow (phi.{w} C) c) A :=
    HasColimitsOfShape.of_essentiallySmall A (CostructuredArrow (phi.{w} C) c)
  infer_instance

/-- The functor `L = (φ_C)_! ∘ E : (C ⥤ A) ⥤ (C ⥤ A)` of HTT Notation 5.5.9.4 (printed p. 518). -/
abbrev LFunctor : (C ⥤ A) ⥤ (C ⥤ A) :=
  EFunctor.{w} C A ⋙ (phi.{w} C).lan

/-- The functor `L⁺ = (φ⁺_C)_! ∘ E⁺ : (C ⥤ A) ⥤ (C ⥤ A)` of HTT Notation 5.5.9.4 (printed p. 518). -/
abbrev LPlusFunctor : (C ⥤ A) ⥤ (C ⥤ A) :=
  EPlusFunctor.{w} C A ⋙ (phiPlus.{w} C).lan

/-- The natural transformation `α : id ⟶ L` of HTT Notation 5.5.9.4 (printed p. 518), induced by
the canonical isomorphism `θ* ∘ E ≅ id` and the left Kan extension unit of `(φ_C)_!`. -/
def alphaNat : 𝟭 (C ⥤ A) ⟶ LFunctor.{w} C A where
  app F :=
    (thetaRestrictCompEIso.{w} C A).inv.app F ≫
      whiskerLeft (theta.{w} C) ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)) ≫
      (Functor.associator (theta.{w} C) (phi.{w} C) ((LFunctor.{w} C A).obj F)).inv ≫
      whiskerRight (thetaCompPhiIso.{w} C).hom ((LFunctor.{w} C A).obj F) ≫
      (Functor.leftUnitor ((LFunctor.{w} C A).obj F)).hom
  naturality {F G} η := by
    ext c
    have h1 := congrArg (fun τ ↦ τ.app c) ((thetaRestrictCompEIso.{w} C A).inv.naturality η)
    have h2 := congrArg (fun τ ↦ τ.app ((theta.{w} C).obj c))
      ((phi.{w} C).lanUnit.naturality ((EFunctor.{w} C A).map η))
    have h3 := ((LFunctor.{w} C A).map η).naturality ((thetaCompPhiIso.{w} C).hom.app c)
    dsimp only [LFunctor, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Functor.associator_inv_app,
      Functor.leftUnitor_hom_app, whiskeringLeft_obj_obj, whiskeringLeft_obj_map] at h1 h2 h3 ⊢
    simp only [Category.comp_id, Category.id_comp]
    calc
      η.app c ≫ ((thetaRestrictCompEIso.{w} C A).inv.app G).app c ≫
          ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G)).app ((theta.{w} C).obj c) ≫
          ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G)).map ((thetaCompPhiIso.{w} C).hom.app c)
        = (η.app c ≫ ((thetaRestrictCompEIso.{w} C A).inv.app G).app c) ≫
            ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G)).app ((theta.{w} C).obj c) ≫
            ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G)).map
              ((thetaCompPhiIso.{w} C).hom.app c) := by
          simp only [Category.assoc]
      _ = (((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
            ((EFunctor.{w} C A).map η).app ((theta.{w} C).obj c)) ≫
            ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G)).app ((theta.{w} C).obj c) ≫
            ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G)).map
              ((thetaCompPhiIso.{w} C).hom.app c) := by
          rw [h1]
      _ = ((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
            (((EFunctor.{w} C A).map η).app ((theta.{w} C).obj c) ≫
              ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G)).app ((theta.{w} C).obj c)) ≫
            ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G)).map
              ((thetaCompPhiIso.{w} C).hom.app c) := by
          simp only [Category.assoc]
      _ = ((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
            (((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app ((theta.{w} C).obj c) ≫
              ((phi.{w} C).lan.map ((EFunctor.{w} C A).map η)).app
                ((phi.{w} C).obj ((theta.{w} C).obj c))) ≫
            ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G)).map
              ((thetaCompPhiIso.{w} C).hom.app c) := by
          rw [h2]
      _ = ((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
            ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app ((theta.{w} C).obj c) ≫
            (((phi.{w} C).lan.map ((EFunctor.{w} C A).map η)).app
                ((phi.{w} C).obj ((theta.{w} C).obj c)) ≫
              ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G)).map
                ((thetaCompPhiIso.{w} C).hom.app c)) := by
          simp only [Category.assoc]
      _ = ((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
            ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app ((theta.{w} C).obj c) ≫
            ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj F)).map
              ((thetaCompPhiIso.{w} C).hom.app c) ≫
            ((phi.{w} C).lan.map ((EFunctor.{w} C A).map η)).app c := by
          rw [← h3]
      _ = _ := by
          simp only [Category.assoc]

/-- Componentwise formula for `α : F ⟶ L(F)` at an object `c : C`. -/
theorem alphaNat_app_app (F : C ⥤ A) (c : C) :
    ((alphaNat.{w} C A).app F).app c =
      ((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
        ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app ((theta.{w} C).obj c) ≫
        ((LFunctor.{w} C A).obj F).map ((thetaCompPhiIso.{w} C).hom.app c) := by
  simp [alphaNat, Category.id_comp]

/-- The natural transformation `β : L ⟶ L⁺` of HTT Notation 5.5.9.4 (printed p. 518), induced by
the subcategory inclusion `inclusion : Env(C) ⥤ Env⁺(C)`. -/
def betaNat : LFunctor.{w} C A ⟶ LPlusFunctor.{w} C A where
  app F :=
    Functor.descOfIsLeftKanExtension ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj F))
      ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F))
      ((LPlusFunctor.{w} C A).obj F)
      (whiskerLeft (inclusion.{w} C) ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj F)) ≫
        (Functor.associator (inclusion.{w} C) (phiPlus.{w} C) ((LPlusFunctor.{w} C A).obj F)).inv)
  naturality {F G} η := by
    refine Functor.hom_ext_of_isLeftKanExtension ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj F))
      ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)) _ _ ?_
    ext X
    have hL := congrArg (fun τ ↦ τ.app X)
      ((phi.{w} C).lanUnit.naturality ((EFunctor.{w} C A).map η))
    have hP := congrArg (fun τ ↦ τ.app X.toEnvelope)
      ((phiPlus.{w} C).lanUnit.naturality ((EPlusFunctor.{w} C A).map η))
    have hdescF := Functor.descOfIsLeftKanExtension_fac_app
      ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj F))
      ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F))
      ((LPlusFunctor.{w} C A).obj F)
      (whiskerLeft (inclusion.{w} C) ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj F)) ≫
        (Functor.associator (inclusion.{w} C) (phiPlus.{w} C) ((LPlusFunctor.{w} C A).obj F)).inv)
      X
    have hdescG := Functor.descOfIsLeftKanExtension_fac_app
      ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G))
      ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G))
      ((LPlusFunctor.{w} C A).obj G)
      (whiskerLeft (inclusion.{w} C) ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj G)) ≫
        (Functor.associator (inclusion.{w} C) (phiPlus.{w} C) ((LPlusFunctor.{w} C A).obj G)).inv)
      X
    dsimp only [LFunctor, LPlusFunctor, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
      Functor.id_map, NatTrans.comp_app, whiskerLeft_app, Functor.associator_inv_app,
      whiskeringLeft_obj_obj, whiskeringLeft_obj_map] at hL hP hdescF hdescG ⊢
    simp only [Category.comp_id] at hdescF hdescG
    calc
      ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app X ≫
          ((phi.{w} C).lan.map ((EFunctor.{w} C A).map η)).app ((phi.{w} C).obj X) ≫
          (Functor.descOfIsLeftKanExtension ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj G))
            ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G))
            ((phiPlus.{w} C).lan.obj ((EPlusFunctor.{w} C A).obj G)) _).app ((phi.{w} C).obj X)
        = (((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app X ≫
            ((phi.{w} C).lan.map ((EFunctor.{w} C A).map η)).app ((phi.{w} C).obj X)) ≫ _ := by
          rw [Category.assoc]
      _ = (((EFunctor.{w} C A).map η).app X ≫
            ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G)).app X) ≫ _ := by
          rw [← hL]
      _ = ((EFunctor.{w} C A).map η).app X ≫
            (((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj G)).app X ≫ _) := by
          rw [Category.assoc]
      _ = ((EFunctor.{w} C A).map η).app X ≫
            ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj G)).app X.toEnvelope := by
          rw [hdescG]
          rfl
      _ = ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj F)).app X.toEnvelope ≫
            ((phiPlus.{w} C).lan.map ((EPlusFunctor.{w} C A).map η)).app
              ((phiPlus.{w} C).obj X.toEnvelope) := hP
      _ = (((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app X ≫
            (Functor.descOfIsLeftKanExtension ((phi.{w} C).lan.obj ((EFunctor.{w} C A).obj F))
              ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F))
              ((phiPlus.{w} C).lan.obj ((EPlusFunctor.{w} C A).obj F)) _).app ((phi.{w} C).obj X)) ≫
            ((phiPlus.{w} C).lan.map ((EPlusFunctor.{w} C A).map η)).app
              ((phi.{w} C).obj X) := by
          change _ = (((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app X ≫ _) ≫
            ((phiPlus.{w} C).lan.map ((EPlusFunctor.{w} C A).map η)).app
              ((phiPlus.{w} C).obj X.toEnvelope)
          rw [hdescF]
          rfl
      _ = _ := by
          rw [Category.assoc]

/-- Defining universal property of `β_F : L(F) ⟶ L⁺(F)`: pulling back along `φ_C` and composing
with the Kan unit of `φ_C` recovers the Kan unit of `φ⁺_C` restricted along `inclusion`. -/
@[reassoc (attr := simp)]
theorem lanUnit_comp_betaNat_app (F : C ⥤ A) (X : FiniteProductEnvelopeSubcategory.{w} C) :
    ((phi.{w} C).lanUnit.app ((EFunctor.{w} C A).obj F)).app X ≫
        ((betaNat.{w} C A).app F).app ((phi.{w} C).obj X) =
      ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj F)).app X.toEnvelope := by
  simp [betaNat]

/-- Componentwise formula for the composite `(β ∘ α)_F : F ⟶ L⁺(F)` at `c : C`. -/
theorem alpha_comp_beta_app_app (F : C ⥤ A) (c : C) :
    ((alphaNat.{w} C A ≫ betaNat.{w} C A).app F).app c =
      ((thetaRestrictCompEIso.{w} C A).inv.app F).app c ≫
        ((phiPlus.{w} C).lanUnit.app ((EPlusFunctor.{w} C A).obj F)).app
          ((FiniteProductEnvelope.theta.{w} C).obj c) ≫
        ((LPlusFunctor.{w} C A).obj F).map ((thetaCompPhiPlusIso.{w} C).hom.app c) := by
  change ((alphaNat.{w} C A).app F).app c ≫ ((betaNat.{w} C A).app F).app c = _
  rw [alphaNat_app_app, Category.assoc, Category.assoc]
  have hnat := ((betaNat.{w} C A).app F).naturality ((thetaCompPhiIso.{w} C).hom.app c)
  change ((LFunctor.{w} C A).obj F).map ((thetaCompPhiIso.{w} C).hom.app c) ≫
      ((betaNat.{w} C A).app F).app c =
    ((betaNat.{w} C A).app F).app ((phi.{w} C).obj ((theta.{w} C).obj c)) ≫
      ((LPlusFunctor.{w} C A).obj F).map ((thetaCompPhiPlusIso.{w} C).hom.app c) at hnat
  rw [hnat, ← Category.assoc _ (((betaNat.{w} C A).app F).app _), lanUnit_comp_betaNat_app]
  rfl

/-- Simplicial specialization `E⁺ : (C ⥤ SSet.{u}) ⥤ (Env⁺(C) ⥤ SSet.{u})` matching HTT Notation
5.5.9.4. -/
abbrev simplicialEPlus : (C ⥤ SSet.{u}) ⥤ (FiniteProductEnvelope.{w} C ⥤ SSet.{u}) :=
  EPlusFunctor.{w} C SSet.{u}

/-- Simplicial specialization `E : (C ⥤ SSet.{u}) ⥤ (Env(C) ⥤ SSet.{u})` matching HTT Notation
5.5.9.4. -/
abbrev simplicialE : (C ⥤ SSet.{u}) ⥤ (FiniteProductEnvelopeSubcategory.{w} C ⥤ SSet.{u}) :=
  EFunctor.{w} C SSet.{u}

/-- Simplicial specialization `L : (C ⥤ SSet.{u}) ⥤ (C ⥤ SSet.{u})` matching HTT Notation
5.5.9.4. -/
abbrev simplicialL : (C ⥤ SSet.{u}) ⥤ (C ⥤ SSet.{u}) :=
  LFunctor.{w} C SSet.{u}

/-- Simplicial specialization `L⁺ : (C ⥤ SSet.{u}) ⥤ (C ⥤ SSet.{u})` matching HTT Notation
5.5.9.4. -/
abbrev simplicialLPlus : (C ⥤ SSet.{u}) ⥤ (C ⥤ SSet.{u}) :=
  LPlusFunctor.{w} C SSet.{u}

/-- Simplicial specialization `α : id ⟶ L` matching HTT Notation 5.5.9.4. -/
abbrev simplicialAlpha : 𝟭 (C ⥤ SSet.{u}) ⟶ simplicialL.{w} C :=
  alphaNat.{w} C SSet.{u}

/-- Simplicial specialization `β : L ⟶ L⁺` matching HTT Notation 5.5.9.4. -/
abbrev simplicialBeta : simplicialL.{w} C ⟶ simplicialLPlus.{w} C :=
  betaNat.{w} C SSet.{u}

end

end LeftKanExtensions

end FiniteProductEnvelopeSubcategory

end HigherToposTheory
