module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedDiagramLimits
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.ModelCategoryHomotopyLocalSmallness
public import HigherToposTheory.Chapter3.EnrichedModel.BifibrantFullSubcategories
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory

import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Chunks of a combinatorial enriched model category

[HTT Definition A.3.4.1 and Remark A.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903)
(April 9, 2017, printed p. 885).

Given an excellent model category `S` and a combinatorial `S`-enriched model category `A`,
a *chunk* of `A` is a full subcategory `U ⊆ A` satisfying two enriched functorial factorization
properties for finite index types `I`:
- `(a)` Finite collections `{φ_i : A ⟶ B_i}_{i ∈ I}` in `U` admit an `S`-enriched functorial
  factorization `A ⟶[p] Ā ⟶[q] ∏_{i ∈ I} B_i` of `∏_{i ∈ I} φ_i` with `p` a trivial cofibration,
  `q` a fibration, and `Ā ∈ U`.
- `(b)` Finite collections `{φ_i : B_i ⟶ A}_{i ∈ I}` in `U` admit an `S`-enriched functorial
  factorization `∐_{i ∈ I} B_i ⟶[p] Ā ⟶[q] A` of `∐_{i ∈ I} φ_i` with `p` a cofibration,
  `q` a trivial fibration, and `Ā ∈ U`.

We model finite collections `{φ_i}` and their factorizations directly as `S`-enriched ordinary
categories `ProductFan U I`, `ProductFactorization U I`, `CoproductCofan U I`, and
`CoproductFactorization U I` whose enriched Hom objects are the corresponding finite limits in `S`.
The functoriality clauses `(a)` and `(b)` are then sections in `EnrichedFunctor S` of the
forgetful `S`-enriched functors, and are proved equivalent to giving an `S`-enriched middle
object functor together with enriched-natural legs `p` and `q`.

The predicate `IsChunk S U` isolates the two clauses `(a)` and `(b)` directly on any monoidal
category `S` with finite limits and any `S`-enriched model category `A`, while `Chunk` packages
the full printed ambient context (`IsExcellentModelCategory S`,
`IsCombinatorialModelCategory A`, and `IsEnrichedModelCategory S A`, using
`isMonoidalModelCategory_of_isExcellent`). The bifibrant full subcategory `U° = A° ∩ U` reuses
`EnrichedModel.bifibrantPart` and `EnrichedModel.bifibrantFullSubcategory`, and equivalence of
chunks is equality of essential images in the homotopy category `hA` (proved independent of the
choice of localization functor). Taking `I = Empty` yields `S`-enriched functorial fibrant and
cofibrant replacements inside `U`, and connects nested equivalent chunks to
`EnrichedModel.bifibrantFullSubcategoryInclusion_weakEquivalence`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModelChunks

universe u w a h u' v'

section ExcellentMonoidal

private theorem exists_presheaf_reflection {B : Type u} [Category.{w} B]
    [IsLocallyPresentable.{w} B] :
    ∃ (K : Type w) (_ : SmallCategory K) (R : B ⥤ Kᵒᵖ ⥤ Type w), Nonempty (Reflective R) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} B
  let P := isCardinalPresentable B κ
  let K := SmallModel.{w} P.FullSubcategory
  let i : K ⥤ B := (equivSmallModel.{w} P.FullSubcategory).inverse ⋙ P.ι
  let R := Presheaf.restrictedShrinkYoneda.{w} i
  exact ⟨K, inferInstance, R, ⟨{
    L := shrinkYoneda.leftKanExtension i
    adj := Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.leftKanExtensionUnit i)
    toFull := inferInstance
    toFaithful := inferInstance }⟩⟩

private theorem isLeftAdjoint_of_reflector_comp {P : Type*} [Category* P]
    {B : Type*} [Category* B] {E : Type*} [Category* E]
    (R : B ⥤ P) [Reflective R] (F : B ⥤ E) (G : E ⥤ P)
    (b : reflector R ⋙ F ⊣ G) : F.IsLeftAdjoint := by
  let a := reflectorAdjunction R
  have hη (Y : E) : IsIso (a.unit.app (G.obj Y)) := by
    let η : G.obj Y ⟶ R.obj ((reflector R).obj (G.obj Y)) := a.unit.app (G.obj Y)
    have : IsIso ((reflector R).map η) := by
      have ht := a.left_triangle_components (G.obj Y)
      exact ⟨⟨a.counit.app _, ht, by
        apply (cancel_mono (a.counit.app _)).1
        rw [Category.assoc, show (reflector R).map η ≫ a.counit.app _ = 𝟙 _ from ht,
          Category.comp_id, Category.id_comp]⟩⟩
    have : IsIso ((reflector R ⋙ F).map η) :=
      inferInstanceAs (IsIso (F.map ((reflector R).map η)))
    let k := (b.homEquiv (R.obj ((reflector R).obj (G.obj Y))) Y)
      (inv ((reflector R ⋙ F).map η) ≫ (b.homEquiv (G.obj Y) Y).symm (𝟙 _))
    have hk : η ≫ k = 𝟙 _ := by
      dsimp only [k]
      rw [← b.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
    let : IsSplitMono η := ⟨⟨⟨k, hk⟩⟩⟩
    exact Functor.essImage.unit_isIso (mem_essImage_of_unit_isSplitMono (i := R) (A := G.obj Y))
  let eη : G ≅ (G ⋙ reflector R) ⋙ R :=
    NatIso.ofComponents (fun Y ↦ asIso (a.unit.app (G.obj Y)))
      (fun f ↦ a.unit.naturality (G.map f))
  let b' := b.ofNatIsoRight eη
  let e (X : B) (Y : E) : (F.obj X ⟶ Y) ≃ (X ⟶ (G ⋙ reflector R).obj Y) :=
    (Iso.homCongr (F.mapIso (asIso (a.counit.app X))).symm (Iso.refl Y)).trans
      ((b'.homEquiv (R.obj X) Y).trans (Functor.fullyFaithfulOfReflective R).homEquiv.symm)
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight e (fun X' X Y f g ↦ ?_)⟩⟩
  apply R.map_injective
  have he (Z : B) (d : F.obj Z ⟶ Y) :
      R.map (e Z Y d) = b'.homEquiv (R.obj Z) Y (F.map (a.counit.app Z) ≫ d) := by
    simp [e]
  rw [R.map_comp, he, he, ← b'.homEquiv_naturality_left]
  congr 1
  simp only [Functor.comp_map, ← Category.assoc, ← F.map_comp]
  congr 2
  exact (a.counit_naturality f).symm

private theorem isLeftAdjoint_of_preservesSmallColimits {B : Type u} [Category.{w} B]
    [IsLocallyPresentable.{w} B] (F : B ⥤ B) [PreservesColimitsOfSize.{w, w} F] :
    F.IsLeftAdjoint := by
  obtain ⟨K, _, R, ⟨_⟩⟩ := exists_presheaf_reflection.{u, w} (B := B)
  let L := reflector R ⋙ F
  have : L.IsLeftAdjoint := Presheaf.isLeftAdjoint_of_preservesColimits L
  exact isLeftAdjoint_of_reflector_comp R F L.rightAdjoint (Adjunction.ofIsLeftAdjoint L)

/-- Every excellent model category is a monoidal model category: presentability and preservation
of small colimits by both one-variable tensor functors supply right adjoints, and every object
(in particular the unit) is cofibrant. -/
theorem isMonoidalModelCategory_of_isExcellent {S : Type u} [Category.{w} S] [MonoidalCategory S]
    [SymmetricCategory S] [ModelCategory S] (hS : EnrichedModel.IsExcellentModelCategory S) :
    IsMonoidalModelCategory S where
  tensor := hS.isLeftQuillenBifunctor_tensor
  isCofibrant_unit := hS.allCofibrant (𝟙_ S)
  tensorLeft_isLeftAdjoint X := by
    let := hS.isLocallyPresentable
    let := hS.preservesColimits_tensorLeft X
    exact isLeftAdjoint_of_preservesSmallColimits (tensorLeft X)
  tensorRight_isLeftAdjoint X := by
    let := hS.isLocallyPresentable
    let := hS.preservesColimits_tensorRight X
    exact isLeftAdjoint_of_preservesSmallColimits (tensorRight X)

end ExcellentMonoidal

section WhiskeringHelpers

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A]

private theorem enrichedFunctor_congr_map {C D : Type*} [EnrichedCategory S C]
    [EnrichedCategory S D] {F G : EnrichedFunctor S C D} (h : F = G) (x y : C) :
    F.map x y = G.map x y ≫ eqToHom (by rw [h]) := by
  subst h
  simp

private theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv S f ≫ eHomWhiskerLeft S X g = eHomEquiv S (f ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, rightUnitor_inv_naturality_assoc,
    unitors_inv_equal, ← tensorHom_def_assoc]

private theorem eHomEquiv_comp_eHomWhiskerRight {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv S g ≫ eHomWhiskerRight S f Z = eHomEquiv S (f ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc]

private theorem eId_eHomWhiskerLeft {X Y : A} (f : X ⟶ Y) :
    eId S X ≫ eHomWhiskerLeft S X f = eHomEquiv S f := by
  rw [← eHomEquiv_id, eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp]

private theorem eId_eHomWhiskerRight {X Y : A} (f : X ⟶ Y) :
    eId S Y ≫ eHomWhiskerRight S f Y = eHomEquiv S f := by
  rw [← eHomEquiv_id, eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]

private theorem eComp_middle_tensor {W X Y Z : A} {K L : S}
    (a : K ⟶ (W ⟶[S] X)) (b : L ⟶ (Y ⟶[S] Z)) (f : X ⟶ Y) :
    (a ⊗ₘ (b ≫ eHomWhiskerRight S f Z)) ≫ eComp S W X Z =
      ((a ≫ eHomWhiskerLeft S W f) ⊗ₘ b) ≫ eComp S W Y Z := by
  calc
    (a ⊗ₘ (b ≫ eHomWhiskerRight S f Z)) ≫ eComp S W X Z
      = (a ⊗ₘ b) ≫ ((W ⟶[S] X) ◁ eHomWhiskerRight S f Z ≫ eComp S W X Z) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (a ⊗ₘ b) ≫ (eHomWhiskerLeft S W f ▷ (Y ⟶[S] Z) ≫ eComp S W Y Z) := by
          rw [EnrichedFunctorCategory.eComp_middle]
    _ = ((a ≫ eHomWhiskerLeft S W f) ⊗ₘ b) ≫ eComp S W Y Z := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private theorem eComp_post_tensor {W X Y Z : A} {K L : S}
    (a : K ⟶ (W ⟶[S] X)) (b : L ⟶ (X ⟶[S] Y)) (f : Y ⟶ Z) :
    (a ⊗ₘ b) ≫ eComp S W X Y ≫ eHomWhiskerLeft S W f =
      (a ⊗ₘ (b ≫ eHomWhiskerLeft S X f)) ≫ eComp S W X Z := by
  rw [eComp_eHomWhiskerLeft, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private theorem eComp_pre_tensor {W X Y Z : A} {K L : S}
    (a : K ⟶ (X ⟶[S] Y)) (b : L ⟶ (Y ⟶[S] Z)) (f : W ⟶ X) :
    (a ⊗ₘ b) ≫ eComp S X Y Z ≫ eHomWhiskerRight S f Z =
      ((a ≫ eHomWhiskerRight S f Y) ⊗ₘ b) ≫ eComp S W Y Z := by
  rw [eComp_eHomWhiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private theorem eId_comp_proj {X Y : A} {K L : S}
    (i : 𝟙_ S ⟶ K) (a : K ⟶ (X ⟶[S] X)) (b : L ⟶ (X ⟶[S] Y))
    (hi : i ≫ a = eId S X) :
    (λ_ L).inv ≫ (i ▷ L) ≫ (a ⊗ₘ b) ≫ eComp S X X Y = 𝟙 L ≫ b := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hi, Category.id_comp,
    tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

private theorem eComp_id_proj {X Y : A} {K L : S}
    (i : 𝟙_ S ⟶ L) (a : K ⟶ (X ⟶[S] Y)) (b : L ⟶ (Y ⟶[S] Y))
    (hi : i ≫ b = eId S Y) :
    (ρ_ K).inv ≫ (K ◁ i) ≫ (a ⊗ₘ b) ≫ eComp S X Y Y = 𝟙 K ≫ a := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hi, Category.id_comp,
    tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

private theorem eComp_assoc_proj {W X Y Z : A} {K L M N P : S}
    (a : K ⟶ (W ⟶[S] X)) (b : L ⟶ (X ⟶[S] Y)) (c : M ⟶ (Y ⟶[S] Z))
    (bc : N ⟶ (X ⟶[S] Z)) (ab : P ⟶ (W ⟶[S] Y))
    (mR : L ⊗ M ⟶ N) (mL : K ⊗ L ⟶ P)
    (hR : mR ≫ bc = (b ⊗ₘ c) ≫ eComp S X Y Z)
    (hL : mL ≫ ab = (a ⊗ₘ b) ≫ eComp S W X Y) :
    (α_ K L M).inv ≫ (mL ▷ M) ≫ (ab ⊗ₘ c) ≫ eComp S W Y Z =
      (K ◁ mR) ≫ (a ⊗ₘ bc) ≫ eComp S W X Z := by
  calc
    (α_ K L M).inv ≫ (mL ▷ M) ≫ (ab ⊗ₘ c) ≫ eComp S W Y Z
      = (α_ K L M).inv ≫ ((mL ≫ ab) ⊗ₘ c) ≫ eComp S W Y Z := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = (α_ K L M).inv ≫ (((a ⊗ₘ b) ≫ eComp S W X Y) ⊗ₘ c) ≫ eComp S W Y Z := by
          rw [hL]
    _ = (α_ K L M).inv ≫ ((a ⊗ₘ b) ⊗ₘ c) ≫ (eComp S W X Y ▷ (Y ⟶[S] Z)) ≫ eComp S W Y Z := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (a ⊗ₘ (b ⊗ₘ c)) ≫ (α_ _ _ _).inv ≫ (eComp S W X Y ▷ (Y ⟶[S] Z)) ≫ eComp S W Y Z := by
          rw [associator_inv_naturality_assoc]
    _ = (a ⊗ₘ (b ⊗ₘ c)) ≫ ((W ⟶[S] X) ◁ eComp S X Y Z) ≫ eComp S W X Z :=
          congrArg ((a ⊗ₘ (b ⊗ₘ c)) ≫ ·) (EnrichedCategory.assoc W X Y Z)
    _ = (a ⊗ₘ ((b ⊗ₘ c) ≫ eComp S X Y Z)) ≫ eComp S W X Z := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (a ⊗ₘ (mR ≫ bc)) ≫ eComp S W X Z := by
          rw [hR]
    _ = (K ◁ mR) ≫ (a ⊗ₘ bc) ≫ eComp S W X Z := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

private theorem family_comp_eqToHom {C : Type*} [Category* C] {I : Type*} {X : C}
    (f : I → C) (g : ∀ i, X ⟶ f i) {i i' : I} (h : i' = i) :
    g i' ≫ eqToHom (congrArg f h) = g i := by
  subst h
  simp

private theorem eqToHom_comp_family {C : Type*} [Category* C] {I : Type*} {X : C}
    (f : I → C) (g : ∀ i, f i ⟶ X) {i i' : I} (h : i = i') :
    eqToHom (congrArg f h) ≫ g i' = g i := by
  subst h
  simp

end WhiskeringHelpers

/-! ### Finite product fans and enriched product factorizations (HTT A.3.4.1(a)) -/

section ProductFans

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A]

/-- A finite collection `{φ_i : A ⟶ B_i}_{i ∈ I}` of morphisms in a full subcategory `U ⊆ A`,
as in HTT Definition A.3.4.1(a). -/
structure ProductFan (U : ObjectProperty A) (I : Type) where
  /-- The common source object `A ∈ U`. -/
  apex : A
  /-- Membership of `A` in `U`. -/
  apex_mem : U apex
  /-- The family of target objects `B_i ∈ U`. -/
  target : I → A
  /-- Membership of each `B_i` in `U`. -/
  target_mem : ∀ i, U (target i)
  /-- The family of morphisms `φ_i : A ⟶ B_i`. -/
  mor : ∀ i, apex ⟶ target i

namespace ProductFan

variable {U : ObjectProperty A} {I : Type}

/-- A morphism of finite collections `{φ_i : A ⟶ B_i} ⟶ {φ'_i : A' ⟶ B'_i}` consists of maps
on the apex and on each target commuting with the legs `φ_i`. -/
@[ext]
structure Hom (X Y : ProductFan U I) where
  /-- Map on the common source object. -/
  apexHom : X.apex ⟶ Y.apex
  /-- Maps on the target objects. -/
  targetHom : ∀ i, X.target i ⟶ Y.target i
  /-- Naturality with respect to each leg `φ_i`. -/
  w : ∀ i, X.mor i ≫ targetHom i = apexHom ≫ Y.mor i

instance : Category.{h} (ProductFan U I) where
  Hom := Hom
  id X := ⟨𝟙 X.apex, fun i ↦ 𝟙 (X.target i), fun i ↦ by simp⟩
  comp f g := ⟨f.apexHom ≫ g.apexHom, fun i ↦ f.targetHom i ≫ g.targetHom i,
    fun i ↦ by rw [← Category.assoc, f.w i, Category.assoc, g.w i, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (funext fun _ ↦ Category.assoc _ _ _)

variable [Fintype I]

/-- Left leg of the pullback defining the enriched Hom object of finite product fans. -/
def eHomLeft (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : ProductFan U I) :
    (X.apex ⟶[S] Y.apex) ⟶ ∏ᶜ (fun i : I ↦ X.apex ⟶[S] Y.target i) :=
  Pi.lift fun i ↦ eHomWhiskerLeft S X.apex (Y.mor i)

/-- Right leg of the pullback defining the enriched Hom object of finite product fans. -/
def eHomRight (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : ProductFan U I) :
    (∏ᶜ (fun i : I ↦ X.target i ⟶[S] Y.target i)) ⟶ ∏ᶜ (fun i : I ↦ X.apex ⟶[S] Y.target i) :=
  Pi.lift fun i ↦ Pi.π (fun i : I ↦ X.target i ⟶[S] Y.target i) i ≫
    eHomWhiskerRight S (X.mor i) (Y.target i)

/-- The `S`-enriched Hom object between two finite product fans in `U`, defined as the pullback
in `S` enforcing enriched naturality on every leg `φ_i`. -/
def eHom (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : ProductFan U I) : S :=
  pullback (eHomLeft S X Y) (eHomRight S X Y)

/-- Projection of the enriched Hom object of product fans to the apex mapping object. -/
def eHomApex (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : ProductFan U I) :
    eHom S X Y ⟶ (X.apex ⟶[S] Y.apex) :=
  pullback.fst (eHomLeft S X Y) (eHomRight S X Y)

/-- Projection of the enriched Hom object of product fans to the `i`-th target mapping object. -/
def eHomTarget (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : ProductFan U I) (i : I) :
    eHom S X Y ⟶ (X.target i ⟶[S] Y.target i) :=
  pullback.snd (eHomLeft S X Y) (eHomRight S X Y) ≫
    Pi.π (fun j : I ↦ X.target j ⟶[S] Y.target j) i

/-- The enriched naturality square satisfied by the projections of `ProductFan.eHom`. -/
@[reassoc]
theorem eHom_comm (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : ProductFan U I) (i : I) :
    eHomApex S X Y ≫ eHomWhiskerLeft S X.apex (Y.mor i) =
      eHomTarget S X Y i ≫ eHomWhiskerRight S (X.mor i) (Y.target i) := by
  have h := congrArg (· ≫ Pi.π (fun j : I ↦ X.apex ⟶[S] Y.target j) i)
    (pullback.condition (f := eHomLeft S X Y) (g := eHomRight S X Y))
  simpa only [eHomApex, eHomTarget, eHomLeft, eHomRight, Category.assoc, Pi.lift_comp_π] using h

/-- Universal property of `ProductFan.eHom`: construct a morphism in `S` into `eHom S X Y` from
its apex and target components commuting with each leg. -/
def eHomLift {K : S} {X Y : ProductFan U I}
    (f : K ⟶ (X.apex ⟶[S] Y.apex))
    (g : ∀ i, K ⟶ (X.target i ⟶[S] Y.target i))
    (h : ∀ i, f ≫ eHomWhiskerLeft S X.apex (Y.mor i) =
      g i ≫ eHomWhiskerRight S (X.mor i) (Y.target i)) :
    K ⟶ eHom S X Y :=
  pullback.lift f (Pi.lift g) (by
    apply Pi.hom_ext
    intro i
    simpa only [eHomLeft, eHomRight, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc] using h i)

@[reassoc (attr := simp)]
theorem eHomLift_apex {K : S} {X Y : ProductFan U I}
    (f : K ⟶ (X.apex ⟶[S] Y.apex))
    (g : ∀ i, K ⟶ (X.target i ⟶[S] Y.target i)) (h) :
    eHomLift f g h ≫ eHomApex S X Y = f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem eHomLift_target {K : S} {X Y : ProductFan U I}
    (f : K ⟶ (X.apex ⟶[S] Y.apex))
    (g : ∀ i, K ⟶ (X.target i ⟶[S] Y.target i)) (h) (i : I) :
    eHomLift f g h ≫ eHomTarget S X Y i = g i := by
  simp only [eHomLift, eHomTarget, pullback.lift_snd_assoc, Pi.lift_comp_π]

@[ext]
theorem eHom_ext {K : S} {X Y : ProductFan U I} {u v : K ⟶ eHom S X Y}
    (ha : u ≫ eHomApex S X Y = v ≫ eHomApex S X Y)
    (ht : ∀ i, u ≫ eHomTarget S X Y i = v ≫ eHomTarget S X Y i) :
    u = v :=
  pullback.hom_ext ha (by
    apply Pi.hom_ext
    intro i
    simpa only [eHomTarget, Category.assoc] using ht i)

/-- The `S`-enriched category structure on finite product fans in `U`. -/
instance enrichedCategory : EnrichedCategory S (ProductFan U I) where
  Hom X Y := eHom S X Y
  id X := eHomLift (eId S X.apex) (fun i ↦ eId S (X.target i)) fun i ↦ by
    rw [eId_eHomWhiskerLeft, eId_eHomWhiskerRight]
  comp X Y Z := eHomLift
    ((eHomApex S X Y ⊗ₘ eHomApex S Y Z) ≫ eComp S X.apex Y.apex Z.apex)
    (fun i ↦ (eHomTarget S X Y i ⊗ₘ eHomTarget S Y Z i) ≫
      eComp S (X.target i) (Y.target i) (Z.target i))
    fun i ↦ by
      rw [Category.assoc, eComp_post_tensor, eHom_comm, eComp_middle_tensor, eHom_comm,
        ← eComp_pre_tensor, Category.assoc]
  id_comp X Y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eId_comp_proj _ (eHomApex S X X) (eHomApex S X Y) (eHomLift_apex _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_target]
      exact eId_comp_proj _ (eHomTarget S X X i) (eHomTarget S X Y i) (eHomLift_target _ _ _ i)
  comp_id X Y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_id_proj _ (eHomApex S X Y) (eHomApex S Y Y) (eHomLift_apex _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_target]
      exact eComp_id_proj _ (eHomTarget S X Y i) (eHomTarget S Y Y i) (eHomLift_target _ _ _ i)
  assoc W X Y Z := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_assoc_proj (eHomApex S W X) (eHomApex S X Y) (eHomApex S Y Z)
        (eHomApex S X Z) (eHomApex S W Y) _ _ (eHomLift_apex _ _ _) (eHomLift_apex _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_target]
      exact eComp_assoc_proj (eHomTarget S W X i) (eHomTarget S X Y i) (eHomTarget S Y Z i)
        (eHomTarget S X Z i) (eHomTarget S W Y i) _ _
        (eHomLift_target _ _ _ i) (eHomLift_target _ _ _ i)

@[reassoc (attr := simp)]
theorem eId_apex (X : ProductFan U I) :
    eId S X ≫ eHomApex S X X = eId S X.apex := by
  dsimp [eId]
  exact eHomLift_apex _ _ _

@[reassoc (attr := simp)]
theorem eId_target (X : ProductFan U I) (i : I) :
    eId S X ≫ eHomTarget S X X i = eId S (X.target i) := by
  dsimp [eId]
  exact eHomLift_target _ _ _ i

@[reassoc (attr := simp)]
theorem eComp_apex (X Y Z : ProductFan U I) :
    eComp S X Y Z ≫ eHomApex S X Z =
      (eHomApex S X Y ⊗ₘ eHomApex S Y Z) ≫ eComp S X.apex Y.apex Z.apex := by
  dsimp [eComp]
  exact eHomLift_apex _ _ _

@[reassoc (attr := simp)]
theorem eComp_target (X Y Z : ProductFan U I) (i : I) :
    eComp S X Y Z ≫ eHomTarget S X Z i =
      (eHomTarget S X Y i ⊗ₘ eHomTarget S Y Z i) ≫
        eComp S (X.target i) (Y.target i) (Z.target i) := by
  dsimp [eComp]
  exact eHomLift_target _ _ _ i

/-- The `S`-enriched ordinary category structure on finite product fans in `U`. -/
instance enrichedOrdinaryCategory : EnrichedOrdinaryCategory S (ProductFan U I) where
  homEquiv {X Y} :=
    { toFun := fun f ↦ eHomLift (eHomEquiv S f.apexHom) (fun i ↦ eHomEquiv S (f.targetHom i))
        fun i ↦ by rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, f.w i]
      invFun := fun k ↦
        { apexHom := (eHomEquiv S).symm (k ≫ eHomApex S X Y)
          targetHom := fun i ↦ (eHomEquiv S).symm (k ≫ eHomTarget S X Y i)
          w := fun i ↦ (eHomEquiv S).injective (by
            rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, eHom_comm]) }
      left_inv := fun f ↦ Hom.ext (by simp) (funext fun i ↦ by simp)
      right_inv := fun k ↦ by apply eHom_ext <;> simp }
  homEquiv_id X := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_apex, eId_apex]
      exact eHomEquiv_id S X.apex
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_target, eId_target]
      exact eHomEquiv_id S (X.target i)
  homEquiv_comp f g := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_apex, eHomLift_apex, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S f.apexHom g.apexHom
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_target, eHomLift_target, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S (f.targetHom i) (g.targetHom i)

/-- Reindexing finite product fans along an equivalence of finite index types is an `S`-enriched
functor. -/
def reindex {J : Type} [Fintype J] (e : J ≃ I) :
    EnrichedFunctor S (ProductFan U J) (ProductFan U I) where
  obj X :=
    { apex := X.apex
      apex_mem := X.apex_mem
      target := fun i ↦ X.target (e.symm i)
      target_mem := fun i ↦ X.target_mem (e.symm i)
      mor := fun i ↦ X.mor (e.symm i) }
  map X Y := eHomLift (eHomApex S X Y) (fun i ↦ eHomTarget S X Y (e.symm i))
    fun i ↦ eHom_comm S X Y (e.symm i)
  map_id X := by
    apply eHom_ext <;> simp
  map_comp X Y Z := by
    apply eHom_ext
    · simp only [Category.assoc, eComp_apex, eHomLift_apex, tensorHom_comp_tensorHom_assoc]
    · intro i
      simp only [Category.assoc, eComp_target, eHomLift_target, tensorHom_comp_tensorHom_assoc]

end ProductFan

variable [ModelCategory A]

/-- A factorization `A ⟶[p] Ā ⟶[q] ∏_{i ∈ I} B_i` of the product map `∏_{i ∈ I} φ_i`
of a finite product fan in `U`, where `p` is a trivial cofibration, `q` is a fibration,
and `Ā ∈ U`, as in HTT Definition A.3.4.1(a). -/
structure ProductFactorization (U : ObjectProperty A) (I : Type) [Fintype I] where
  /-- The underlying finite collection `{φ_i : A ⟶ B_i}_{i ∈ I}` in `U`. -/
  fan : ProductFan U I
  /-- The intermediate object `Ā ∈ U`. -/
  mid : A
  /-- Membership of `Ā` in `U`. -/
  mid_mem : U mid
  /-- The trivial cofibration `p : A ⟶ Ā`. -/
  p : fan.apex ⟶ mid
  /-- The fibration `q : Ā ⟶ ∏_{i ∈ I} B_i`. -/
  q : mid ⟶ ∏ᶜ fan.target
  /-- `p` is a trivial cofibration in `A`. -/
  hp : trivialCofibrations A p
  /-- `q` is a fibration in `A`. -/
  hq : fibrations A q
  /-- `p ≫ q = ∏_{i ∈ I} φ_i`. -/
  fac : p ≫ q = Pi.lift fan.mor

namespace ProductFactorization

variable {U : ObjectProperty A} {I : Type} [Fintype I]

/-- The `i`-th component `Ā ⟶ B_i` of the fibration leg `q : Ā ⟶ ∏_{i ∈ I} B_i`. -/
abbrev qProj (x : ProductFactorization U I) (i : I) : x.mid ⟶ x.fan.target i :=
  x.q ≫ Pi.π x.fan.target i

@[reassoc (attr := simp)]
theorem p_comp_qProj (x : ProductFactorization U I) (i : I) :
    x.p ≫ x.qProj i = x.fan.mor i := by
  rw [qProj, ← Category.assoc, x.fac, Pi.lift_comp_π]

/-- A morphism of product factorizations is a commutative ladder on `A ⟶ Ā ⟶ ∏ B_i`. -/
@[ext]
structure Hom (x y : ProductFactorization U I) where
  /-- Map on the apex objects. -/
  apexHom : x.fan.apex ⟶ y.fan.apex
  /-- Map on the intermediate objects. -/
  midHom : x.mid ⟶ y.mid
  /-- Maps on the target objects. -/
  targetHom : ∀ i, x.fan.target i ⟶ y.fan.target i
  /-- Commutativity with the trivial cofibration leg `p`. -/
  w_p : x.p ≫ midHom = apexHom ≫ y.p
  /-- Commutativity with each component `q_i` of the fibration leg `q`. -/
  w_q : ∀ i, x.qProj i ≫ targetHom i = midHom ≫ y.qProj i

instance : Category.{h} (ProductFactorization U I) where
  Hom := Hom
  id x := ⟨𝟙 x.fan.apex, 𝟙 x.mid, fun i ↦ 𝟙 (x.fan.target i), by simp, fun i ↦ by simp⟩
  comp f g := ⟨f.apexHom ≫ g.apexHom, f.midHom ≫ g.midHom,
    fun i ↦ f.targetHom i ≫ g.targetHom i,
    by rw [← Category.assoc, f.w_p, Category.assoc, g.w_p, Category.assoc],
    fun i ↦ by rw [← Category.assoc, f.w_q i, Category.assoc, g.w_q i, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (funext fun _ ↦ Category.assoc _ _ _)

/-- Left leg of the pullback for the `q`-square in `S`. -/
def eHomQLeft (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) :
    (x.mid ⟶[S] y.mid) ⟶ ∏ᶜ (fun i : I ↦ x.mid ⟶[S] y.fan.target i) :=
  Pi.lift fun i ↦ eHomWhiskerLeft S x.mid (y.qProj i)

/-- Right leg of the pullback for the `q`-square in `S`. -/
def eHomQRight (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) :
    (∏ᶜ (fun i : I ↦ x.fan.target i ⟶[S] y.fan.target i)) ⟶
      ∏ᶜ (fun i : I ↦ x.mid ⟶[S] y.fan.target i) :=
  Pi.lift fun i ↦ Pi.π (fun j : I ↦ x.fan.target j ⟶[S] y.fan.target j) i ≫
    eHomWhiskerRight S (x.qProj i) (y.fan.target i)

/-- The `S`-enriched Hom object between two product factorizations. -/
def eHom (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) : S :=
  pullback
    (pullback.snd (eHomWhiskerLeft S x.fan.apex y.p) (eHomWhiskerRight S x.p y.mid))
    (pullback.fst (eHomQLeft S x y) (eHomQRight S x y))

/-- Projection of `ProductFactorization.eHom` to `A ⟶[S] A'`. -/
def eHomApex (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) :
    eHom S x y ⟶ (x.fan.apex ⟶[S] y.fan.apex) :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- Projection of `ProductFactorization.eHom` to `Ā ⟶[S] Ā'`. -/
def eHomMid (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) :
    eHom S x y ⟶ (x.mid ⟶[S] y.mid) :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- Projection of `ProductFactorization.eHom` to `B_i ⟶[S] B'_i`. -/
def eHomTarget (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) (i : I) :
    eHom S x y ⟶ (x.fan.target i ⟶[S] y.fan.target i) :=
  pullback.snd _ _ ≫ pullback.snd _ _ ≫ Pi.π (fun j : I ↦ x.fan.target j ⟶[S] y.fan.target j) i

private theorem eHomMid_eq_snd (x y : ProductFactorization U I) :
    eHomMid S x y =
      pullback.snd (pullback.snd (eHomWhiskerLeft S x.fan.apex y.p) (eHomWhiskerRight S x.p y.mid))
        (pullback.fst (eHomQLeft S x y) (eHomQRight S x y)) ≫
        pullback.fst (eHomQLeft S x y) (eHomQRight S x y) :=
  pullback.condition

@[reassoc]
theorem eHom_comm_p (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) :
    eHomApex S x y ≫ eHomWhiskerLeft S x.fan.apex y.p =
      eHomMid S x y ≫ eHomWhiskerRight S x.p y.mid := by
  dsimp only [eHomApex, eHomMid]
  rw [Category.assoc, Category.assoc,
    pullback.condition (f := eHomWhiskerLeft S x.fan.apex y.p) (g := eHomWhiskerRight S x.p y.mid)]

@[reassoc]
theorem eHom_comm_q (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : ProductFactorization U I) (i : I) :
    eHomMid S x y ≫ eHomWhiskerLeft S x.mid (y.qProj i) =
      eHomTarget S x y i ≫ eHomWhiskerRight S (x.qProj i) (y.fan.target i) := by
  rw [eHomMid_eq_snd]
  have h := congrArg (· ≫ Pi.π (fun j : I ↦ x.mid ⟶[S] y.fan.target j) i)
    (pullback.condition (f := eHomQLeft S x y) (g := eHomQRight S x y))
  have h' : pullback.fst (eHomQLeft S x y) (eHomQRight S x y) ≫
      eHomWhiskerLeft S x.mid (y.qProj i) =
      pullback.snd (eHomQLeft S x y) (eHomQRight S x y) ≫
        Pi.π (fun j : I ↦ x.fan.target j ⟶[S] y.fan.target j) i ≫
        eHomWhiskerRight S (x.qProj i) (y.fan.target i) := by
    simpa only [eHomQLeft, eHomQRight, Category.assoc, Pi.lift_comp_π] using h
  simpa only [eHomTarget, Category.assoc] using congrArg
    (pullback.snd (pullback.snd (eHomWhiskerLeft S x.fan.apex y.p) (eHomWhiskerRight S x.p y.mid))
      (pullback.fst (eHomQLeft S x y) (eHomQRight S x y)) ≫ ·) h'

/-- Universal property of `ProductFactorization.eHom`. -/
def eHomLift {K : S} {x y : ProductFactorization U I}
    (f : K ⟶ (x.fan.apex ⟶[S] y.fan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.fan.target i ⟶[S] y.fan.target i))
    (hp : f ≫ eHomWhiskerLeft S x.fan.apex y.p = m ≫ eHomWhiskerRight S x.p y.mid)
    (hq : ∀ i, m ≫ eHomWhiskerLeft S x.mid (y.qProj i) =
      g i ≫ eHomWhiskerRight S (x.qProj i) (y.fan.target i)) :
    K ⟶ eHom S x y :=
  pullback.lift
    (pullback.lift f m hp)
    (pullback.lift m (Pi.lift g) (by
      apply Pi.hom_ext
      intro i
      simpa only [eHomQLeft, eHomQRight, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
        using hq i))
    (by simp)

@[reassoc (attr := simp)]
theorem eHomLift_apex {K : S} {x y : ProductFactorization U I}
    (f : K ⟶ (x.fan.apex ⟶[S] y.fan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.fan.target i ⟶[S] y.fan.target i)) (hp hq) :
    eHomLift f m g hp hq ≫ eHomApex S x y = f := by
  simp [eHomLift, eHomApex]

@[reassoc (attr := simp)]
theorem eHomLift_mid {K : S} {x y : ProductFactorization U I}
    (f : K ⟶ (x.fan.apex ⟶[S] y.fan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.fan.target i ⟶[S] y.fan.target i)) (hp hq) :
    eHomLift f m g hp hq ≫ eHomMid S x y = m := by
  simp [eHomLift, eHomMid]

@[reassoc (attr := simp)]
theorem eHomLift_target {K : S} {x y : ProductFactorization U I}
    (f : K ⟶ (x.fan.apex ⟶[S] y.fan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.fan.target i ⟶[S] y.fan.target i)) (hp hq) (i : I) :
    eHomLift f m g hp hq ≫ eHomTarget S x y i = g i := by
  simp [eHomLift, eHomTarget]

@[ext]
theorem eHom_ext {K : S} {x y : ProductFactorization U I} {u v : K ⟶ eHom S x y}
    (ha : u ≫ eHomApex S x y = v ≫ eHomApex S x y)
    (hm : u ≫ eHomMid S x y = v ≫ eHomMid S x y)
    (ht : ∀ i, u ≫ eHomTarget S x y i = v ≫ eHomTarget S x y i) :
    u = v := by
  apply pullback.hom_ext
  · exact pullback.hom_ext (by simpa [eHomApex, Category.assoc] using ha)
      (by simpa [eHomMid, Category.assoc] using hm)
  · apply pullback.hom_ext
    · simpa [eHomMid_eq_snd, Category.assoc] using hm
    · apply Pi.hom_ext
      intro i
      simpa [eHomTarget, Category.assoc] using ht i

/-- The `S`-enriched category structure on product factorizations. -/
instance enrichedCategory : EnrichedCategory S (ProductFactorization U I) where
  Hom x y := eHom S x y
  id x := eHomLift (eId S x.fan.apex) (eId S x.mid) (fun i ↦ eId S (x.fan.target i))
    (by rw [eId_eHomWhiskerLeft, eId_eHomWhiskerRight])
    (fun i ↦ by rw [eId_eHomWhiskerLeft, eId_eHomWhiskerRight])
  comp x y z := eHomLift
    ((eHomApex S x y ⊗ₘ eHomApex S y z) ≫ eComp S x.fan.apex y.fan.apex z.fan.apex)
    ((eHomMid S x y ⊗ₘ eHomMid S y z) ≫ eComp S x.mid y.mid z.mid)
    (fun i ↦ (eHomTarget S x y i ⊗ₘ eHomTarget S y z i) ≫
      eComp S (x.fan.target i) (y.fan.target i) (z.fan.target i))
    (by
      rw [Category.assoc, eComp_post_tensor, eHom_comm_p, eComp_middle_tensor, eHom_comm_p,
        ← eComp_pre_tensor, Category.assoc])
    (fun i ↦ by
      rw [Category.assoc, eComp_post_tensor, eHom_comm_q, eComp_middle_tensor, eHom_comm_q,
        ← eComp_pre_tensor, Category.assoc])
  id_comp x y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eId_comp_proj _ (eHomApex S x x) (eHomApex S x y) (eHomLift_apex _ _ _ _ _)
    · simp only [Category.assoc, eHomLift_mid]
      exact eId_comp_proj _ (eHomMid S x x) (eHomMid S x y) (eHomLift_mid _ _ _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_target]
      exact eId_comp_proj _ (eHomTarget S x x i) (eHomTarget S x y i) (eHomLift_target _ _ _ _ _ i)
  comp_id x y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_id_proj _ (eHomApex S x y) (eHomApex S y y) (eHomLift_apex _ _ _ _ _)
    · simp only [Category.assoc, eHomLift_mid]
      exact eComp_id_proj _ (eHomMid S x y) (eHomMid S y y) (eHomLift_mid _ _ _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_target]
      exact eComp_id_proj _ (eHomTarget S x y i) (eHomTarget S y y i) (eHomLift_target _ _ _ _ _ i)
  assoc w x y z := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_assoc_proj (eHomApex S w x) (eHomApex S x y) (eHomApex S y z)
        (eHomApex S x z) (eHomApex S w y) _ _ (eHomLift_apex _ _ _ _ _) (eHomLift_apex _ _ _ _ _)
    · simp only [Category.assoc, eHomLift_mid]
      exact eComp_assoc_proj (eHomMid S w x) (eHomMid S x y) (eHomMid S y z)
        (eHomMid S x z) (eHomMid S w y) _ _ (eHomLift_mid _ _ _ _ _) (eHomLift_mid _ _ _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_target]
      exact eComp_assoc_proj (eHomTarget S w x i) (eHomTarget S x y i) (eHomTarget S y z i)
        (eHomTarget S x z i) (eHomTarget S w y i) _ _
        (eHomLift_target _ _ _ _ _ i) (eHomLift_target _ _ _ _ _ i)

@[reassoc (attr := simp)]
theorem eId_apex (x : ProductFactorization U I) :
    eId S x ≫ eHomApex S x x = eId S x.fan.apex := by
  dsimp [eId]
  exact eHomLift_apex _ _ _ _ _

@[reassoc (attr := simp)]
theorem eId_mid (x : ProductFactorization U I) :
    eId S x ≫ eHomMid S x x = eId S x.mid := by
  dsimp [eId]
  exact eHomLift_mid _ _ _ _ _

@[reassoc (attr := simp)]
theorem eId_target (x : ProductFactorization U I) (i : I) :
    eId S x ≫ eHomTarget S x x i = eId S (x.fan.target i) := by
  dsimp [eId]
  exact eHomLift_target _ _ _ _ _ i

@[reassoc (attr := simp)]
theorem eComp_apex (x y z : ProductFactorization U I) :
    eComp S x y z ≫ eHomApex S x z =
      (eHomApex S x y ⊗ₘ eHomApex S y z) ≫ eComp S x.fan.apex y.fan.apex z.fan.apex := by
  dsimp [eComp]
  exact eHomLift_apex _ _ _ _ _

@[reassoc (attr := simp)]
theorem eComp_mid (x y z : ProductFactorization U I) :
    eComp S x y z ≫ eHomMid S x z =
      (eHomMid S x y ⊗ₘ eHomMid S y z) ≫ eComp S x.mid y.mid z.mid := by
  dsimp [eComp]
  exact eHomLift_mid _ _ _ _ _

@[reassoc (attr := simp)]
theorem eComp_target (x y z : ProductFactorization U I) (i : I) :
    eComp S x y z ≫ eHomTarget S x z i =
      (eHomTarget S x y i ⊗ₘ eHomTarget S y z i) ≫
        eComp S (x.fan.target i) (y.fan.target i) (z.fan.target i) := by
  dsimp [eComp]
  exact eHomLift_target _ _ _ _ _ i

/-- The `S`-enriched ordinary category structure on product factorizations. -/
instance enrichedOrdinaryCategory : EnrichedOrdinaryCategory S (ProductFactorization U I) where
  homEquiv {x y} :=
    { toFun := fun f ↦ eHomLift (eHomEquiv S f.apexHom) (eHomEquiv S f.midHom)
        (fun i ↦ eHomEquiv S (f.targetHom i))
        (by rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, f.w_p])
        (fun i ↦ by rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, f.w_q i])
      invFun := fun k ↦
        { apexHom := (eHomEquiv S).symm (k ≫ eHomApex S x y)
          midHom := (eHomEquiv S).symm (k ≫ eHomMid S x y)
          targetHom := fun i ↦ (eHomEquiv S).symm (k ≫ eHomTarget S x y i)
          w_p := (eHomEquiv S).injective (by
            rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, eHom_comm_p])
          w_q := fun i ↦ (eHomEquiv S).injective (by
            rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, eHom_comm_q]) }
      left_inv := fun f ↦ Hom.ext (by simp) (by simp) (funext fun i ↦ by simp)
      right_inv := fun k ↦ by apply eHom_ext <;> simp }
  homEquiv_id x := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_apex, eId_apex]
      exact eHomEquiv_id S x.fan.apex
    · dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_mid, eId_mid]
      exact eHomEquiv_id S x.mid
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_target, eId_target]
      exact eHomEquiv_id S (x.fan.target i)
  homEquiv_comp f g := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_apex, eHomLift_apex, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S f.apexHom g.apexHom
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_mid, eHomLift_mid, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S f.midHom g.midHom
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_target, eHomLift_target, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S (f.targetHom i) (g.targetHom i)

variable (S U I)

/-- The forgetful `S`-enriched functor sending a product factorization `A ⟶ Ā ⟶ ∏ B_i` to its
underlying finite collection `{φ_i : A ⟶ B_i}`. -/
def forget : EnrichedFunctor S (ProductFactorization U I) (ProductFan U I) where
  obj x := x.fan
  map x y := ProductFan.eHomLift (eHomApex S x y) (eHomTarget S x y) fun i ↦ by
    rw [← x.p_comp_qProj i, ← y.p_comp_qProj i, eHomWhiskerLeft_comp, eHomWhiskerRight_comp,
      eHom_comm_p_assoc, ← eHom_whisker_exchange, eHom_comm_q_assoc]
  map_id x := by
    apply ProductFan.eHom_ext <;> simp
  map_comp x y z := by
    apply ProductFan.eHom_ext
    · simp only [Category.assoc, ProductFan.eComp_apex, ProductFan.eHomLift_apex, eComp_apex,
        tensorHom_comp_tensorHom_assoc]
    · intro i
      simp only [Category.assoc, ProductFan.eComp_target, ProductFan.eHomLift_target, eComp_target,
        tensorHom_comp_tensorHom_assoc]

@[reassoc (attr := simp)]
theorem forget_map_apex (x y : ProductFactorization U I) :
    (forget S U I).map x y ≫ ProductFan.eHomApex S x.fan y.fan = eHomApex S x y := by
  dsimp [forget]
  exact ProductFan.eHomLift_apex _ _ _

@[reassoc (attr := simp)]
theorem forget_map_target (x y : ProductFactorization U I) (i : I) :
    (forget S U I).map x y ≫ ProductFan.eHomTarget S x.fan y.fan i = eHomTarget S x y i := by
  dsimp [forget]
  exact ProductFan.eHomLift_target _ _ _ i

/-- The `S`-enriched functor extracting the intermediate object `Ā ∈ U` from a product
factorization. -/
def midForget : EnrichedFunctor S (ProductFactorization U I) U.FullSubcategory where
  obj x := ⟨x.mid, x.mid_mem⟩
  map x y := eHomMid S x y
  map_id x := eId_mid x
  map_comp x y z := eComp_mid x y z

end ProductFactorization

/-- Clause `(a)` of **HTT Definition A.3.4.1** for a fixed finite index type `I`: there exists an
`S`-enriched functorial factorization of finite product maps `A ⟶ ∏_{i ∈ I} B_i` inside `U` into
a trivial cofibration followed by a fibration. -/
def HasEnrichedProductFactorization (S : Type u) [Category.{w} S] [MonoidalCategory S]
    [HasFiniteLimits S] {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A]
    [ModelCategory A] (U : ObjectProperty A) (I : Type) [Fintype I] : Prop :=
  ∃ F : EnrichedFunctor S (ProductFan U I) (ProductFactorization U I),
    F.comp S (ProductFactorization.forget S U I) = EnrichedFunctor.id S (ProductFan U I)

omit [ModelCategory A] in
private theorem productFan_eqToHom_apex {U : ObjectProperty A} {I : Type} [Fintype I]
    {X X' Y Y' : ProductFan U I} (hX : X' = X) (hY : Y' = Y) :
    eqToHom (by rw [hX, hY]) ≫ ProductFan.eHomApex S X' Y' =
      ProductFan.eHomApex S X Y ≫ eqToHom (by rw [hX, hY]) := by
  subst hX; subst hY; simp

omit [ModelCategory A] in
private theorem productFan_eqToHom_target {U : ObjectProperty A} {I : Type} [Fintype I]
    {X X' Y Y' : ProductFan U I} (hX : X' = X) (hY : Y' = Y) (i : I) :
    eqToHom (by rw [hX, hY]) ≫ ProductFan.eHomTarget S X' Y' i =
      ProductFan.eHomTarget S X Y i ≫ eqToHom (by rw [hX, hY]) := by
  subst hX; subst hY; simp

private theorem productFactorization_fac_transport {U : ObjectProperty A} {I : Type} [Fintype I]
    (x : ProductFactorization U I) (φ : ProductFan U I) (h : x.fan = φ) :
    (eqToHom (congrArg ProductFan.apex h.symm) ≫ x.p) ≫
      (x.q ≫ eqToHom (congrArg (fun X : ProductFan U I ↦ ∏ᶜ X.target) h)) = Pi.lift φ.mor := by
  subst h
  simpa using x.fac

private theorem productFactorization_p_nat_transport {U : ObjectProperty A} {I : Type} [Fintype I]
    {x y : ProductFactorization U I} {φ ψ : ProductFan U I}
    (hx : x.fan = φ) (hy : y.fan = ψ)
    (k : (φ ⟶[S] ψ) ⟶ (x ⟶[S] y))
    (hka : k ≫ ProductFactorization.eHomApex S x y =
      ProductFan.eHomApex S φ ψ ≫ eqToHom (by rw [hx, hy])) :
    ProductFan.eHomApex S φ ψ ≫
        eHomWhiskerLeft S φ.apex (eqToHom (congrArg ProductFan.apex hy.symm) ≫ y.p) =
      (k ≫ ProductFactorization.eHomMid S x y) ≫
        eHomWhiskerRight S (eqToHom (congrArg ProductFan.apex hx.symm) ≫ x.p) y.mid := by
  subst hx; subst hy
  have hc := congrArg (k ≫ ·) (ProductFactorization.eHom_comm_p S x y)
  simpa only [← Category.assoc, hka, eqToHom_refl, Category.comp_id, Category.id_comp] using hc

private theorem productFactorization_q_nat_transport {U : ObjectProperty A} {I : Type} [Fintype I]
    {x y : ProductFactorization U I} {φ ψ : ProductFan U I}
    (hx : x.fan = φ) (hy : y.fan = ψ) (i : I)
    (k : (φ ⟶[S] ψ) ⟶ (x ⟶[S] y))
    (hkt : k ≫ ProductFactorization.eHomTarget S x y i =
      ProductFan.eHomTarget S φ ψ i ≫ eqToHom (by rw [hx, hy])) :
    (k ≫ ProductFactorization.eHomMid S x y) ≫
        eHomWhiskerLeft S x.mid
          ((y.q ≫ eqToHom (congrArg (fun X : ProductFan U I ↦ ∏ᶜ X.target) hy)) ≫
            Pi.π ψ.target i) =
      ProductFan.eHomTarget S φ ψ i ≫
        eHomWhiskerRight S
          ((x.q ≫ eqToHom (congrArg (fun X : ProductFan U I ↦ ∏ᶜ X.target) hx)) ≫
            Pi.π φ.target i) (ψ.target i) := by
  subst hx; subst hy
  have hc := congrArg (k ≫ ·) (ProductFactorization.eHom_comm_q S x y i)
  simpa only [← Category.assoc, hkt, eqToHom_refl, Category.comp_id, ProductFactorization.qProj]
    using hc

/-- Explicit `(mid, p, q)` characterization of clause `(a)` of HTT Definition A.3.4.1 for a fixed
finite index type `I`. -/
theorem hasEnrichedProductFactorization_iff (U : ObjectProperty A) (I : Type) [Fintype I] :
    HasEnrichedProductFactorization S U I ↔
      ∃ (mid : EnrichedFunctor S (ProductFan U I) U.FullSubcategory)
        (p : ∀ φ : ProductFan U I, φ.apex ⟶ (mid.obj φ).obj)
        (q : ∀ φ : ProductFan U I, (mid.obj φ).obj ⟶ ∏ᶜ φ.target),
        (∀ φ, trivialCofibrations A (p φ)) ∧
        (∀ φ, fibrations A (q φ)) ∧
        (∀ φ, p φ ≫ q φ = Pi.lift φ.mor) ∧
        (∀ φ ψ, ProductFan.eHomApex S φ ψ ≫ eHomWhiskerLeft S φ.apex (p ψ) =
          mid.map φ ψ ≫ eHomWhiskerRight S (p φ) (mid.obj ψ).obj) ∧
        (∀ φ ψ i, mid.map φ ψ ≫ eHomWhiskerLeft S (mid.obj φ).obj (q ψ ≫ Pi.π ψ.target i) =
          ProductFan.eHomTarget S φ ψ i ≫
            eHomWhiskerRight S (q φ ≫ Pi.π φ.target i) (ψ.target i)) := by
  constructor
  · rintro ⟨F, hF⟩
    have hobj (φ : ProductFan U I) : (F.obj φ).fan = φ :=
      congrArg (fun G : EnrichedFunctor S (ProductFan U I) (ProductFan U I) ↦ G.obj φ) hF
    have hmap (φ ψ : ProductFan U I) :
        F.map φ ψ ≫ (ProductFactorization.forget S U I).map (F.obj φ) (F.obj ψ) =
          eqToHom (by
            change (φ ⟶[S] ψ) = ((F.obj φ).fan ⟶[S] (F.obj ψ).fan)
            rw [hobj φ, hobj ψ]) := by
      have h := enrichedFunctor_congr_map hF φ ψ
      simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.id_map, Category.id_comp] using h
    have hmapApex (φ ψ : ProductFan U I) :
        F.map φ ψ ≫ ProductFactorization.eHomApex S (F.obj φ) (F.obj ψ) =
          ProductFan.eHomApex S φ ψ ≫ eqToHom (by rw [hobj φ, hobj ψ]) := by
      have h := congrArg (· ≫ ProductFan.eHomApex S (F.obj φ).fan (F.obj ψ).fan) (hmap φ ψ)
      rw [Category.assoc, ProductFactorization.forget_map_apex] at h
      exact h.trans (productFan_eqToHom_apex (hobj φ) (hobj ψ))
    have hmapTarget (φ ψ : ProductFan U I) (i : I) :
        F.map φ ψ ≫ ProductFactorization.eHomTarget S (F.obj φ) (F.obj ψ) i =
          ProductFan.eHomTarget S φ ψ i ≫ eqToHom (by rw [hobj φ, hobj ψ]) := by
      have h := congrArg (· ≫ ProductFan.eHomTarget S (F.obj φ).fan (F.obj ψ).fan i) (hmap φ ψ)
      rw [Category.assoc, ProductFactorization.forget_map_target] at h
      exact h.trans (productFan_eqToHom_target (hobj φ) (hobj ψ) i)
    let mid : EnrichedFunctor S (ProductFan U I) U.FullSubcategory :=
      { obj := fun φ ↦ ⟨(F.obj φ).mid, (F.obj φ).mid_mem⟩
        map := fun φ ψ ↦ F.map φ ψ ≫ ProductFactorization.eHomMid S (F.obj φ) (F.obj ψ)
        map_id := fun φ ↦ by
          rw [← Category.assoc, F.map_id, ProductFactorization.eId_mid]
          rfl
        map_comp := fun φ ψ χ ↦ by
          rw [← Category.assoc, F.map_comp, Category.assoc, ProductFactorization.eComp_mid,
            tensorHom_comp_tensorHom_assoc]
          rfl }
    let p (φ : ProductFan U I) : φ.apex ⟶ (mid.obj φ).obj :=
      eqToHom (congrArg ProductFan.apex (hobj φ).symm) ≫ (F.obj φ).p
    let q (φ : ProductFan U I) : (mid.obj φ).obj ⟶ ∏ᶜ φ.target :=
      (F.obj φ).q ≫ eqToHom (congrArg (fun X : ProductFan U I ↦ ∏ᶜ X.target) (hobj φ))
    refine ⟨mid, p, q,
      fun φ ↦ ((trivialCofibrations A).cancel_left_of_respectsIso _ _).2 (F.obj φ).hp,
      fun φ ↦ ((fibrations A).cancel_right_of_respectsIso _ _).2 (F.obj φ).hq,
      fun φ ↦ productFactorization_fac_transport (F.obj φ) φ (hobj φ),
      fun φ ψ ↦ productFactorization_p_nat_transport (hobj φ) (hobj ψ) (F.map φ ψ)
        (hmapApex φ ψ),
      fun φ ψ i ↦ productFactorization_q_nat_transport (hobj φ) (hobj ψ) i (F.map φ ψ)
        (hmapTarget φ ψ i)⟩
  · rintro ⟨mid, p, q, hp, hq, hfac, hpnat, hqnat⟩
    let F : EnrichedFunctor S (ProductFan U I) (ProductFactorization U I) :=
      { obj := fun φ ↦
          { fan := φ
            mid := (mid.obj φ).obj
            mid_mem := (mid.obj φ).property
            p := p φ
            q := q φ
            hp := hp φ
            hq := hq φ
            fac := hfac φ }
        map := fun φ ψ ↦ ProductFactorization.eHomLift
          (ProductFan.eHomApex S φ ψ) (mid.map φ ψ) (ProductFan.eHomTarget S φ ψ)
          (hpnat φ ψ) (hqnat φ ψ)
        map_id := fun φ ↦ by
          apply ProductFactorization.eHom_ext
          · simp
          · simp only [Category.assoc, ProductFactorization.eHomLift_mid,
              ProductFactorization.eId_mid]
            exact mid.map_id φ
          · intro i
            simp
        map_comp := fun φ ψ χ ↦ by
          apply ProductFactorization.eHom_ext
          · simp only [Category.assoc, ProductFactorization.eHomLift_apex,
              ProductFactorization.eComp_apex, ProductFan.eComp_apex,
              tensorHom_comp_tensorHom_assoc]
          · simp only [Category.assoc, ProductFactorization.eHomLift_mid,
              ProductFactorization.eComp_mid, tensorHom_comp_tensorHom_assoc]
            exact mid.map_comp φ ψ χ
          · intro i
            simp only [Category.assoc, ProductFactorization.eHomLift_target,
              ProductFactorization.eComp_target, ProductFan.eComp_target,
              tensorHom_comp_tensorHom_assoc] }
    refine ⟨F, EnrichedFunctor.ext _ (fun _ ↦ rfl) fun φ ψ ↦ ?_⟩
    rw [eqToHom_refl, Category.comp_id]
    change F.map φ ψ ≫ (ProductFactorization.forget S U I).map (F.obj φ) (F.obj ψ) = 𝟙 (φ ⟶[S] ψ)
    apply ProductFan.eHom_ext
    · change (F.map φ ψ ≫ (ProductFactorization.forget S U I).map (F.obj φ) (F.obj ψ)) ≫
          ProductFan.eHomApex S (F.obj φ).fan (F.obj ψ).fan =
        𝟙 (φ ⟶[S] ψ) ≫ ProductFan.eHomApex S φ ψ
      rw [Category.assoc, ProductFactorization.forget_map_apex, Category.id_comp]
      exact ProductFactorization.eHomLift_apex _ _ _ (hpnat φ ψ) (hqnat φ ψ)
    · intro i
      change (F.map φ ψ ≫ (ProductFactorization.forget S U I).map (F.obj φ) (F.obj ψ)) ≫
          ProductFan.eHomTarget S (F.obj φ).fan (F.obj ψ).fan i =
        𝟙 (φ ⟶[S] ψ) ≫ ProductFan.eHomTarget S φ ψ i
      rw [Category.assoc, ProductFactorization.forget_map_target, Category.id_comp]
      exact ProductFactorization.eHomLift_target _ _ _ (hpnat φ ψ) (hqnat φ ψ) i

private theorem productFan_q_nat_reindex {U : ObjectProperty A} {I J : Type}
    [Fintype I] [Fintype J] (e : J ≃ I) (φ ψ : ProductFan U J)
    (mid : EnrichedFunctor S (ProductFan U I) U.FullSubcategory)
    (q : ∀ χ : ProductFan U I, (mid.obj χ).obj ⟶ ∏ᶜ χ.target) (j : J)
    (hnat : (ProductFan.reindex (S := S) e).map φ ψ ≫
        mid.map ((ProductFan.reindex (S := S) e).obj φ) ((ProductFan.reindex (S := S) e).obj ψ) ≫
          eHomWhiskerLeft S (mid.obj ((ProductFan.reindex (S := S) e).obj φ)).obj
            (q ((ProductFan.reindex (S := S) e).obj ψ) ≫
              Pi.π ((ProductFan.reindex (S := S) e).obj ψ).target (e j)) =
      ProductFan.eHomTarget S φ ψ (e.symm (e j)) ≫
        eHomWhiskerRight S
          (q ((ProductFan.reindex (S := S) e).obj φ) ≫
            Pi.π ((ProductFan.reindex (S := S) e).obj φ).target (e j))
          (((ProductFan.reindex (S := S) e).obj ψ).target (e j))) :
    ((ProductFan.reindex (S := S) e).comp S mid).map φ ψ ≫
        eHomWhiskerLeft S (((ProductFan.reindex (S := S) e).comp S mid).obj φ).obj
          ((q ((ProductFan.reindex (S := S) e).obj ψ) ≫
            Pi.π ((ProductFan.reindex (S := S) e).obj ψ).target (e j)) ≫
            eqToHom (congrArg ψ.target (e.symm_apply_apply j))) =
      ProductFan.eHomTarget S φ ψ j ≫
        eHomWhiskerRight S
          ((q ((ProductFan.reindex (S := S) e).obj φ) ≫
            Pi.π ((ProductFan.reindex (S := S) e).obj φ).target (e j)) ≫
            eqToHom (congrArg φ.target (e.symm_apply_apply j))) (ψ.target j) := by
  let φ' := (ProductFan.reindex (S := S) e).obj φ
  let ψ' := (ProductFan.reindex (S := S) e).obj ψ
  have h1 : e.symm (e j) = j := e.symm_apply_apply j
  let qψ : (mid.obj ψ').obj ⟶ ψ.target (e.symm (e j)) :=
    q ψ' ≫ Pi.π ψ'.target (e j)
  let qφ : (mid.obj φ').obj ⟶ φ.target (e.symm (e j)) :=
    q φ' ≫ Pi.π φ'.target (e j)
  change ((ProductFan.reindex (S := S) e).map φ ψ ≫ mid.map φ' ψ') ≫
      eHomWhiskerLeft S (mid.obj φ').obj (qψ ≫ eqToHom (congrArg ψ.target h1)) =
    ProductFan.eHomTarget S φ ψ j ≫
      eHomWhiskerRight S (qφ ≫ eqToHom (congrArg φ.target h1)) (ψ.target j)
  have hnat' : (ProductFan.reindex (S := S) e).map φ ψ ≫
      mid.map φ' ψ' ≫ eHomWhiskerLeft S (mid.obj φ').obj qψ =
    ProductFan.eHomTarget S φ ψ (e.symm (e j)) ≫
      eHomWhiskerRight S qφ (ψ.target (e.symm (e j))) := hnat
  have hφ : ∀ {a b : J} (hab : a = b),
      ProductFan.eHomTarget S φ ψ a ≫
        eHomWhiskerLeft S (φ.target a) (eqToHom (congrArg ψ.target hab)) =
      ProductFan.eHomTarget S φ ψ b ≫
        eHomWhiskerRight S (eqToHom (congrArg φ.target hab)) (ψ.target b) := by
    intro a b hab
    subst hab
    simp
  rw [Category.assoc, eHomWhiskerLeft_comp, ← Category.assoc (mid.map φ' ψ'),
    ← Category.assoc ((ProductFan.reindex (S := S) e).map φ ψ), hnat', Category.assoc,
    ← eHom_whisker_exchange, ← Category.assoc, hφ h1, Category.assoc,
    eHomWhiskerRight_comp S qφ (eqToHom (congrArg φ.target h1)) (ψ.target j)]

/-- Reindexing along a bijection of finite index types preserves `HasEnrichedProductFactorization`. -/
theorem HasEnrichedProductFactorization.ofEquiv {U : ObjectProperty A} {I J : Type}
    [Fintype I] [Fintype J] (e : J ≃ I) (h : HasEnrichedProductFactorization S U I) :
    HasEnrichedProductFactorization S U J := by
  rw [hasEnrichedProductFactorization_iff] at h ⊢
  obtain ⟨mid, p, q, hp, hq, hfac, hpnat, hqnat⟩ := h
  let R := ProductFan.reindex (S := S) (U := U) e
  let piIso (φ : ProductFan U J) : ∏ᶜ (R.obj φ).target ≅ ∏ᶜ φ.target :=
    { hom := Pi.lift fun j ↦
        Pi.π (R.obj φ).target (e j) ≫ eqToHom (congrArg φ.target (e.symm_apply_apply j))
      inv := Pi.lift fun i ↦ Pi.π φ.target (e.symm i)
      hom_inv_id := by
        apply Pi.hom_ext
        intro i
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
        exact family_comp_eqToHom (R.obj φ).target (Pi.π (R.obj φ).target) (e.apply_symm_apply i)
      inv_hom_id := by
        apply Pi.hom_ext
        intro j
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.id_comp]
        exact family_comp_eqToHom φ.target (Pi.π φ.target) (e.symm_apply_apply j) }
  have hpi (φ : ProductFan U J) (j : J) :
      (piIso φ).hom ≫ Pi.π φ.target j =
        Pi.π (R.obj φ).target (e j) ≫ eqToHom (congrArg φ.target (e.symm_apply_apply j)) :=
    Pi.lift_comp_π _ j
  refine ⟨R.comp S mid, fun φ ↦ p (R.obj φ), fun φ ↦ q (R.obj φ) ≫ (piIso φ).hom,
    fun φ ↦ hp (R.obj φ),
    fun φ ↦ by
      have : IsIso (piIso φ).hom := Iso.isIso_hom (piIso φ)
      exact ((fibrations A).cancel_right_of_respectsIso _ _).2 (hq (R.obj φ)),
    fun φ ↦ by
      apply Pi.hom_ext
      intro j
      rw [Category.assoc, Category.assoc, hpi φ j, ← Category.assoc, ← Category.assoc,
        hfac (R.obj φ), Pi.lift_comp_π, Pi.lift_comp_π]
      exact family_comp_eqToHom φ.target φ.mor (e.symm_apply_apply j),
    ?_, ?_⟩
  · intro φ ψ
    have hnat := congrArg (R.map φ ψ ≫ ·) (hpnat (R.obj φ) (R.obj ψ))
    rw [← Category.assoc, ← Category.assoc] at hnat
    have hR : R.map φ ψ ≫ ProductFan.eHomApex S (R.obj φ) (R.obj ψ) =
        ProductFan.eHomApex S φ ψ := by
      dsimp only [R, ProductFan.reindex]
      exact ProductFan.eHomLift_apex _ _ _
    rw [hR] at hnat
    exact hnat
  · intro φ ψ j
    have hnat := congrArg (R.map φ ψ ≫ ·) (hqnat (R.obj φ) (R.obj ψ) (e j))
    rw [← Category.assoc, ← Category.assoc] at hnat
    have hR : R.map φ ψ ≫ ProductFan.eHomTarget S (R.obj φ) (R.obj ψ) (e j) =
        ProductFan.eHomTarget S φ ψ (e.symm (e j)) := by
      dsimp only [R, ProductFan.reindex]
      exact ProductFan.eHomLift_target _ _ _ (e j)
    rw [hR] at hnat
    rw [Category.assoc, hpi ψ j, Category.assoc, hpi φ j, ← Category.assoc (q (R.obj ψ)),
      ← Category.assoc (q (R.obj φ))]
    exact productFan_q_nat_reindex e φ ψ mid q j (by simpa only [Category.assoc] using hnat)

end ProductFans

/-! ### Finite coproduct cofans and enriched coproduct factorizations (HTT A.3.4.1(b)) -/

section CoproductCofans

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A]

/-- A finite collection `{φ_i : B_i ⟶ A}_{i ∈ I}` of morphisms in a full subcategory `U ⊆ A`,
as in HTT Definition A.3.4.1(b). -/
structure CoproductCofan (U : ObjectProperty A) (I : Type) where
  /-- The common target object `A ∈ U`. -/
  apex : A
  /-- Membership of `A` in `U`. -/
  apex_mem : U apex
  /-- The family of source objects `B_i ∈ U`. -/
  source : I → A
  /-- Membership of each `B_i` in `U`. -/
  source_mem : ∀ i, U (source i)
  /-- The family of morphisms `φ_i : B_i ⟶ A`. -/
  mor : ∀ i, source i ⟶ apex

namespace CoproductCofan

variable {U : ObjectProperty A} {I : Type}

/-- A morphism of finite collections `{φ_i : B_i ⟶ A} ⟶ {φ'_i : B'_i ⟶ A'}`. -/
@[ext]
structure Hom (X Y : CoproductCofan U I) where
  /-- Map on the common target object. -/
  apexHom : X.apex ⟶ Y.apex
  /-- Maps on the source objects. -/
  sourceHom : ∀ i, X.source i ⟶ Y.source i
  /-- Naturality with respect to each leg `φ_i`. -/
  w : ∀ i, X.mor i ≫ apexHom = sourceHom i ≫ Y.mor i

instance : Category.{h} (CoproductCofan U I) where
  Hom := Hom
  id X := ⟨𝟙 X.apex, fun i ↦ 𝟙 (X.source i), fun i ↦ by simp⟩
  comp f g := ⟨f.apexHom ≫ g.apexHom, fun i ↦ f.sourceHom i ≫ g.sourceHom i,
    fun i ↦ by rw [← Category.assoc, f.w i, Category.assoc, g.w i, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (funext fun _ ↦ Category.assoc _ _ _)

variable [Fintype I]

/-- Left leg of the pullback defining the enriched Hom object of finite coproduct cofans. -/
def eHomLeft (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : CoproductCofan U I) :
    (X.apex ⟶[S] Y.apex) ⟶ ∏ᶜ (fun i : I ↦ X.source i ⟶[S] Y.apex) :=
  Pi.lift fun i ↦ eHomWhiskerRight S (X.mor i) Y.apex

/-- Right leg of the pullback defining the enriched Hom object of finite coproduct cofans. -/
def eHomRight (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : CoproductCofan U I) :
    (∏ᶜ (fun i : I ↦ X.source i ⟶[S] Y.source i)) ⟶ ∏ᶜ (fun i : I ↦ X.source i ⟶[S] Y.apex) :=
  Pi.lift fun i ↦ Pi.π (fun j : I ↦ X.source j ⟶[S] Y.source j) i ≫
    eHomWhiskerLeft S (X.source i) (Y.mor i)

/-- The `S`-enriched Hom object between two finite coproduct cofans in `U`. -/
def eHom (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : CoproductCofan U I) : S :=
  pullback (eHomLeft S X Y) (eHomRight S X Y)

/-- Projection of `CoproductCofan.eHom` to `A ⟶[S] A'`. -/
def eHomApex (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : CoproductCofan U I) :
    eHom S X Y ⟶ (X.apex ⟶[S] Y.apex) :=
  pullback.fst (eHomLeft S X Y) (eHomRight S X Y)

/-- Projection of `CoproductCofan.eHom` to `B_i ⟶[S] B'_i`. -/
def eHomSource (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : CoproductCofan U I) (i : I) :
    eHom S X Y ⟶ (X.source i ⟶[S] Y.source i) :=
  pullback.snd (eHomLeft S X Y) (eHomRight S X Y) ≫
    Pi.π (fun j : I ↦ X.source j ⟶[S] Y.source j) i

@[reassoc]
theorem eHom_comm (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (X Y : CoproductCofan U I) (i : I) :
    eHomSource S X Y i ≫ eHomWhiskerLeft S (X.source i) (Y.mor i) =
      eHomApex S X Y ≫ eHomWhiskerRight S (X.mor i) Y.apex := by
  have h := congrArg (· ≫ Pi.π (fun j : I ↦ X.source j ⟶[S] Y.apex) i)
    (pullback.condition (f := eHomLeft S X Y) (g := eHomRight S X Y))
  simpa only [eHomApex, eHomSource, eHomLeft, eHomRight, Category.assoc, Pi.lift_comp_π] using h.symm

/-- Universal property of `CoproductCofan.eHom`. -/
def eHomLift {K : S} {X Y : CoproductCofan U I}
    (f : K ⟶ (X.apex ⟶[S] Y.apex))
    (g : ∀ i, K ⟶ (X.source i ⟶[S] Y.source i))
    (h : ∀ i, g i ≫ eHomWhiskerLeft S (X.source i) (Y.mor i) =
      f ≫ eHomWhiskerRight S (X.mor i) Y.apex) :
    K ⟶ eHom S X Y :=
  pullback.lift f (Pi.lift g) (by
    apply Pi.hom_ext
    intro i
    simpa only [eHomLeft, eHomRight, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
      using (h i).symm)

@[reassoc (attr := simp)]
theorem eHomLift_apex {K : S} {X Y : CoproductCofan U I}
    (f : K ⟶ (X.apex ⟶[S] Y.apex))
    (g : ∀ i, K ⟶ (X.source i ⟶[S] Y.source i)) (h) :
    eHomLift f g h ≫ eHomApex S X Y = f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem eHomLift_source {K : S} {X Y : CoproductCofan U I}
    (f : K ⟶ (X.apex ⟶[S] Y.apex))
    (g : ∀ i, K ⟶ (X.source i ⟶[S] Y.source i)) (h) (i : I) :
    eHomLift f g h ≫ eHomSource S X Y i = g i := by
  simp only [eHomLift, eHomSource, pullback.lift_snd_assoc, Pi.lift_comp_π]

@[ext]
theorem eHom_ext {K : S} {X Y : CoproductCofan U I} {u v : K ⟶ eHom S X Y}
    (ha : u ≫ eHomApex S X Y = v ≫ eHomApex S X Y)
    (hs : ∀ i, u ≫ eHomSource S X Y i = v ≫ eHomSource S X Y i) :
    u = v :=
  pullback.hom_ext ha (by
    apply Pi.hom_ext
    intro i
    simpa only [eHomSource, Category.assoc] using hs i)

/-- The `S`-enriched category structure on finite coproduct cofans in `U`. -/
instance enrichedCategory : EnrichedCategory S (CoproductCofan U I) where
  Hom X Y := eHom S X Y
  id X := eHomLift (eId S X.apex) (fun i ↦ eId S (X.source i)) fun i ↦ by
    rw [eId_eHomWhiskerLeft, eId_eHomWhiskerRight]
  comp X Y Z := eHomLift
    ((eHomApex S X Y ⊗ₘ eHomApex S Y Z) ≫ eComp S X.apex Y.apex Z.apex)
    (fun i ↦ (eHomSource S X Y i ⊗ₘ eHomSource S Y Z i) ≫
      eComp S (X.source i) (Y.source i) (Z.source i))
    fun i ↦ by
      rw [Category.assoc, eComp_post_tensor, eHom_comm, eComp_middle_tensor, eHom_comm,
        ← eComp_pre_tensor, Category.assoc]
  id_comp X Y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eId_comp_proj _ (eHomApex S X X) (eHomApex S X Y) (eHomLift_apex _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_source]
      exact eId_comp_proj _ (eHomSource S X X i) (eHomSource S X Y i) (eHomLift_source _ _ _ i)
  comp_id X Y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_id_proj _ (eHomApex S X Y) (eHomApex S Y Y) (eHomLift_apex _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_source]
      exact eComp_id_proj _ (eHomSource S X Y i) (eHomSource S Y Y i) (eHomLift_source _ _ _ i)
  assoc W X Y Z := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_assoc_proj (eHomApex S W X) (eHomApex S X Y) (eHomApex S Y Z)
        (eHomApex S X Z) (eHomApex S W Y) _ _ (eHomLift_apex _ _ _) (eHomLift_apex _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_source]
      exact eComp_assoc_proj (eHomSource S W X i) (eHomSource S X Y i) (eHomSource S Y Z i)
        (eHomSource S X Z i) (eHomSource S W Y i) _ _
        (eHomLift_source _ _ _ i) (eHomLift_source _ _ _ i)

@[reassoc (attr := simp)]
theorem eId_apex (X : CoproductCofan U I) :
    eId S X ≫ eHomApex S X X = eId S X.apex := by
  dsimp [eId]
  exact eHomLift_apex _ _ _

@[reassoc (attr := simp)]
theorem eId_source (X : CoproductCofan U I) (i : I) :
    eId S X ≫ eHomSource S X X i = eId S (X.source i) := by
  dsimp [eId]
  exact eHomLift_source _ _ _ i

@[reassoc (attr := simp)]
theorem eComp_apex (X Y Z : CoproductCofan U I) :
    eComp S X Y Z ≫ eHomApex S X Z =
      (eHomApex S X Y ⊗ₘ eHomApex S Y Z) ≫ eComp S X.apex Y.apex Z.apex := by
  dsimp [eComp]
  exact eHomLift_apex _ _ _

@[reassoc (attr := simp)]
theorem eComp_source (X Y Z : CoproductCofan U I) (i : I) :
    eComp S X Y Z ≫ eHomSource S X Z i =
      (eHomSource S X Y i ⊗ₘ eHomSource S Y Z i) ≫
        eComp S (X.source i) (Y.source i) (Z.source i) := by
  dsimp [eComp]
  exact eHomLift_source _ _ _ i

/-- The `S`-enriched ordinary category structure on finite coproduct cofans in `U`. -/
instance enrichedOrdinaryCategory : EnrichedOrdinaryCategory S (CoproductCofan U I) where
  homEquiv {X Y} :=
    { toFun := fun f ↦ eHomLift (eHomEquiv S f.apexHom) (fun i ↦ eHomEquiv S (f.sourceHom i))
        fun i ↦ by rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, f.w i]
      invFun := fun k ↦
        { apexHom := (eHomEquiv S).symm (k ≫ eHomApex S X Y)
          sourceHom := fun i ↦ (eHomEquiv S).symm (k ≫ eHomSource S X Y i)
          w := fun i ↦ (eHomEquiv S).injective (by
            rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, eHom_comm]) }
      left_inv := fun f ↦ Hom.ext (by simp) (funext fun i ↦ by simp)
      right_inv := fun k ↦ by apply eHom_ext <;> simp }
  homEquiv_id X := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_apex, eId_apex]
      exact eHomEquiv_id S X.apex
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_source, eId_source]
      exact eHomEquiv_id S (X.source i)
  homEquiv_comp f g := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_apex, eHomLift_apex, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S f.apexHom g.apexHom
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_source, eHomLift_source, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S (f.sourceHom i) (g.sourceHom i)

/-- Reindexing finite coproduct cofans along an equivalence of finite index types is an
`S`-enriched functor. -/
def reindex {J : Type} [Fintype J] (e : J ≃ I) :
    EnrichedFunctor S (CoproductCofan U J) (CoproductCofan U I) where
  obj X :=
    { apex := X.apex
      apex_mem := X.apex_mem
      source := fun i ↦ X.source (e.symm i)
      source_mem := fun i ↦ X.source_mem (e.symm i)
      mor := fun i ↦ X.mor (e.symm i) }
  map X Y := eHomLift (eHomApex S X Y) (fun i ↦ eHomSource S X Y (e.symm i))
    fun i ↦ eHom_comm S X Y (e.symm i)
  map_id X := by
    apply eHom_ext <;> simp
  map_comp X Y Z := by
    apply eHom_ext
    · simp only [Category.assoc, eComp_apex, eHomLift_apex, tensorHom_comp_tensorHom_assoc]
    · intro i
      simp only [Category.assoc, eComp_source, eHomLift_source, tensorHom_comp_tensorHom_assoc]

end CoproductCofan

variable [ModelCategory A]

/-- A factorization `∐_{i ∈ I} B_i ⟶[p] Ā ⟶[q] A` of the coproduct map `∐_{i ∈ I} φ_i`
of a finite coproduct cofan in `U`, where `p` is a cofibration, `q` is a trivial fibration,
and `Ā ∈ U`, as in HTT Definition A.3.4.1(b). -/
structure CoproductFactorization (U : ObjectProperty A) (I : Type) [Fintype I] where
  /-- The underlying finite collection `{φ_i : B_i ⟶ A}_{i ∈ I}` in `U`. -/
  cofan : CoproductCofan U I
  /-- The intermediate object `Ā ∈ U`. -/
  mid : A
  /-- Membership of `Ā` in `U`. -/
  mid_mem : U mid
  /-- The cofibration `p : ∐_{i ∈ I} B_i ⟶ Ā`. -/
  p : (∐ cofan.source) ⟶ mid
  /-- The trivial fibration `q : Ā ⟶ A`. -/
  q : mid ⟶ cofan.apex
  /-- `p` is a cofibration in `A`. -/
  hp : cofibrations A p
  /-- `q` is a trivial fibration in `A`. -/
  hq : trivialFibrations A q
  /-- `p ≫ q = ∐_{i ∈ I} φ_i`. -/
  fac : p ≫ q = Sigma.desc cofan.mor

namespace CoproductFactorization

variable {U : ObjectProperty A} {I : Type} [Fintype I]

/-- The `i`-th component `B_i ⟶ Ā` of the cofibration leg `p : ∐_{i ∈ I} B_i ⟶ Ā`. -/
abbrev pInj (x : CoproductFactorization U I) (i : I) : x.cofan.source i ⟶ x.mid :=
  Sigma.ι x.cofan.source i ≫ x.p

@[reassoc (attr := simp)]
theorem pInj_comp_q (x : CoproductFactorization U I) (i : I) :
    x.pInj i ≫ x.q = x.cofan.mor i := by
  rw [pInj, Category.assoc, x.fac, Sigma.ι_comp_desc]

/-- A morphism of coproduct factorizations is a commutative ladder on `∐ B_i ⟶ Ā ⟶ A`. -/
@[ext]
structure Hom (x y : CoproductFactorization U I) where
  /-- Map on the apex objects. -/
  apexHom : x.cofan.apex ⟶ y.cofan.apex
  /-- Map on the intermediate objects. -/
  midHom : x.mid ⟶ y.mid
  /-- Maps on the source objects. -/
  sourceHom : ∀ i, x.cofan.source i ⟶ y.cofan.source i
  /-- Commutativity with each component `p_i` of the cofibration leg `p`. -/
  w_p : ∀ i, x.pInj i ≫ midHom = sourceHom i ≫ y.pInj i
  /-- Commutativity with the trivial fibration leg `q`. -/
  w_q : x.q ≫ apexHom = midHom ≫ y.q

instance : Category.{h} (CoproductFactorization U I) where
  Hom := Hom
  id x := ⟨𝟙 x.cofan.apex, 𝟙 x.mid, fun i ↦ 𝟙 (x.cofan.source i), fun i ↦ by simp, by simp⟩
  comp f g := ⟨f.apexHom ≫ g.apexHom, f.midHom ≫ g.midHom,
    fun i ↦ f.sourceHom i ≫ g.sourceHom i,
    fun i ↦ by rw [← Category.assoc, f.w_p i, Category.assoc, g.w_p i, Category.assoc],
    by rw [← Category.assoc, f.w_q, Category.assoc, g.w_q, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (funext fun _ ↦ Category.assoc _ _ _)

/-- Left leg of the pullback for the `p`-square in `S`. -/
def eHomPLeft (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) :
    (x.mid ⟶[S] y.mid) ⟶ ∏ᶜ (fun i : I ↦ x.cofan.source i ⟶[S] y.mid) :=
  Pi.lift fun i ↦ eHomWhiskerRight S (x.pInj i) y.mid

/-- Right leg of the pullback for the `p`-square in `S`. -/
def eHomPRight (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) :
    (∏ᶜ (fun i : I ↦ x.cofan.source i ⟶[S] y.cofan.source i)) ⟶
      ∏ᶜ (fun i : I ↦ x.cofan.source i ⟶[S] y.mid) :=
  Pi.lift fun i ↦ Pi.π (fun j : I ↦ x.cofan.source j ⟶[S] y.cofan.source j) i ≫
    eHomWhiskerLeft S (x.cofan.source i) (y.pInj i)

/-- The `S`-enriched Hom object between two coproduct factorizations. -/
def eHom (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) : S :=
  pullback
    (pullback.fst (eHomWhiskerLeft S x.mid y.q) (eHomWhiskerRight S x.q y.cofan.apex))
    (pullback.fst (eHomPLeft S x y) (eHomPRight S x y))

/-- Projection of `CoproductFactorization.eHom` to `A ⟶[S] A'`. -/
def eHomApex (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) :
    eHom S x y ⟶ (x.cofan.apex ⟶[S] y.cofan.apex) :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- Projection of `CoproductFactorization.eHom` to `Ā ⟶[S] Ā'`. -/
def eHomMid (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) :
    eHom S x y ⟶ (x.mid ⟶[S] y.mid) :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- Projection of `CoproductFactorization.eHom` to `B_i ⟶[S] B'_i`. -/
def eHomSource (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) (i : I) :
    eHom S x y ⟶ (x.cofan.source i ⟶[S] y.cofan.source i) :=
  pullback.snd _ _ ≫ pullback.snd _ _ ≫ Pi.π (fun j : I ↦ x.cofan.source j ⟶[S] y.cofan.source j) i

private theorem eHomMid_eq_snd (x y : CoproductFactorization U I) :
    eHomMid S x y =
      pullback.snd (pullback.fst (eHomWhiskerLeft S x.mid y.q) (eHomWhiskerRight S x.q y.cofan.apex))
        (pullback.fst (eHomPLeft S x y) (eHomPRight S x y)) ≫
        pullback.fst (eHomPLeft S x y) (eHomPRight S x y) :=
  pullback.condition

@[reassoc]
theorem eHom_comm_q (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) :
    eHomMid S x y ≫ eHomWhiskerLeft S x.mid y.q =
      eHomApex S x y ≫ eHomWhiskerRight S x.q y.cofan.apex := by
  dsimp only [eHomMid, eHomApex]
  rw [Category.assoc, Category.assoc,
    pullback.condition (f := eHomWhiskerLeft S x.mid y.q) (g := eHomWhiskerRight S x.q y.cofan.apex)]

@[reassoc]
theorem eHom_comm_p (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    [EnrichedOrdinaryCategory S A] (x y : CoproductFactorization U I) (i : I) :
    eHomSource S x y i ≫ eHomWhiskerLeft S (x.cofan.source i) (y.pInj i) =
      eHomMid S x y ≫ eHomWhiskerRight S (x.pInj i) y.mid := by
  rw [eHomMid_eq_snd]
  have h := congrArg (· ≫ Pi.π (fun j : I ↦ x.cofan.source j ⟶[S] y.mid) i)
    (pullback.condition (f := eHomPLeft S x y) (g := eHomPRight S x y))
  have h' : pullback.snd (eHomPLeft S x y) (eHomPRight S x y) ≫
      Pi.π (fun j : I ↦ x.cofan.source j ⟶[S] y.cofan.source j) i ≫
      eHomWhiskerLeft S (x.cofan.source i) (y.pInj i) =
      pullback.fst (eHomPLeft S x y) (eHomPRight S x y) ≫
        eHomWhiskerRight S (x.pInj i) y.mid := by
    simpa only [eHomPLeft, eHomPRight, Category.assoc, Pi.lift_comp_π] using h.symm
  simpa only [eHomSource, Category.assoc] using congrArg
    (pullback.snd (pullback.fst (eHomWhiskerLeft S x.mid y.q) (eHomWhiskerRight S x.q y.cofan.apex))
      (pullback.fst (eHomPLeft S x y) (eHomPRight S x y)) ≫ ·) h'

/-- Universal property of `CoproductFactorization.eHom`. -/
def eHomLift {K : S} {x y : CoproductFactorization U I}
    (f : K ⟶ (x.cofan.apex ⟶[S] y.cofan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.cofan.source i ⟶[S] y.cofan.source i))
    (hp : ∀ i, g i ≫ eHomWhiskerLeft S (x.cofan.source i) (y.pInj i) =
      m ≫ eHomWhiskerRight S (x.pInj i) y.mid)
    (hq : m ≫ eHomWhiskerLeft S x.mid y.q = f ≫ eHomWhiskerRight S x.q y.cofan.apex) :
    K ⟶ eHom S x y :=
  pullback.lift
    (pullback.lift m f hq)
    (pullback.lift m (Pi.lift g) (by
      apply Pi.hom_ext
      intro i
      simpa only [eHomPLeft, eHomPRight, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
        using (hp i).symm))
    (by simp)

@[reassoc (attr := simp)]
theorem eHomLift_apex {K : S} {x y : CoproductFactorization U I}
    (f : K ⟶ (x.cofan.apex ⟶[S] y.cofan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.cofan.source i ⟶[S] y.cofan.source i)) (hp hq) :
    eHomLift f m g hp hq ≫ eHomApex S x y = f := by
  simp [eHomLift, eHomApex]

@[reassoc (attr := simp)]
theorem eHomLift_mid {K : S} {x y : CoproductFactorization U I}
    (f : K ⟶ (x.cofan.apex ⟶[S] y.cofan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.cofan.source i ⟶[S] y.cofan.source i)) (hp hq) :
    eHomLift f m g hp hq ≫ eHomMid S x y = m := by
  simp [eHomLift, eHomMid]

@[reassoc (attr := simp)]
theorem eHomLift_source {K : S} {x y : CoproductFactorization U I}
    (f : K ⟶ (x.cofan.apex ⟶[S] y.cofan.apex))
    (m : K ⟶ (x.mid ⟶[S] y.mid))
    (g : ∀ i, K ⟶ (x.cofan.source i ⟶[S] y.cofan.source i)) (hp hq) (i : I) :
    eHomLift f m g hp hq ≫ eHomSource S x y i = g i := by
  simp [eHomLift, eHomSource]

@[ext]
theorem eHom_ext {K : S} {x y : CoproductFactorization U I} {u v : K ⟶ eHom S x y}
    (ha : u ≫ eHomApex S x y = v ≫ eHomApex S x y)
    (hm : u ≫ eHomMid S x y = v ≫ eHomMid S x y)
    (hs : ∀ i, u ≫ eHomSource S x y i = v ≫ eHomSource S x y i) :
    u = v := by
  apply pullback.hom_ext
  · exact pullback.hom_ext (by simpa [eHomMid, Category.assoc] using hm)
      (by simpa [eHomApex, Category.assoc] using ha)
  · apply pullback.hom_ext
    · simpa [eHomMid_eq_snd, Category.assoc] using hm
    · apply Pi.hom_ext
      intro i
      simpa [eHomSource, Category.assoc] using hs i

/-- The `S`-enriched category structure on coproduct factorizations. -/
instance enrichedCategory : EnrichedCategory S (CoproductFactorization U I) where
  Hom x y := eHom S x y
  id x := eHomLift (eId S x.cofan.apex) (eId S x.mid) (fun i ↦ eId S (x.cofan.source i))
    (fun i ↦ by rw [eId_eHomWhiskerLeft, eId_eHomWhiskerRight])
    (by rw [eId_eHomWhiskerLeft, eId_eHomWhiskerRight])
  comp x y z := eHomLift
    ((eHomApex S x y ⊗ₘ eHomApex S y z) ≫ eComp S x.cofan.apex y.cofan.apex z.cofan.apex)
    ((eHomMid S x y ⊗ₘ eHomMid S y z) ≫ eComp S x.mid y.mid z.mid)
    (fun i ↦ (eHomSource S x y i ⊗ₘ eHomSource S y z i) ≫
      eComp S (x.cofan.source i) (y.cofan.source i) (z.cofan.source i))
    (fun i ↦ by
      rw [Category.assoc, eComp_post_tensor, eHom_comm_p, eComp_middle_tensor, eHom_comm_p,
        ← eComp_pre_tensor, Category.assoc])
    (by
      rw [Category.assoc, eComp_post_tensor, eHom_comm_q, eComp_middle_tensor, eHom_comm_q,
        ← eComp_pre_tensor, Category.assoc])
  id_comp x y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eId_comp_proj _ (eHomApex S x x) (eHomApex S x y) (eHomLift_apex _ _ _ _ _)
    · simp only [Category.assoc, eHomLift_mid]
      exact eId_comp_proj _ (eHomMid S x x) (eHomMid S x y) (eHomLift_mid _ _ _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_source]
      exact eId_comp_proj _ (eHomSource S x x i) (eHomSource S x y i) (eHomLift_source _ _ _ _ _ i)
  comp_id x y := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_id_proj _ (eHomApex S x y) (eHomApex S y y) (eHomLift_apex _ _ _ _ _)
    · simp only [Category.assoc, eHomLift_mid]
      exact eComp_id_proj _ (eHomMid S x y) (eHomMid S y y) (eHomLift_mid _ _ _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_source]
      exact eComp_id_proj _ (eHomSource S x y i) (eHomSource S y y i) (eHomLift_source _ _ _ _ _ i)
  assoc w x y z := by
    apply eHom_ext
    · simp only [Category.assoc, eHomLift_apex]
      exact eComp_assoc_proj (eHomApex S w x) (eHomApex S x y) (eHomApex S y z)
        (eHomApex S x z) (eHomApex S w y) _ _ (eHomLift_apex _ _ _ _ _) (eHomLift_apex _ _ _ _ _)
    · simp only [Category.assoc, eHomLift_mid]
      exact eComp_assoc_proj (eHomMid S w x) (eHomMid S x y) (eHomMid S y z)
        (eHomMid S x z) (eHomMid S w y) _ _ (eHomLift_mid _ _ _ _ _) (eHomLift_mid _ _ _ _ _)
    · intro i
      simp only [Category.assoc, eHomLift_source]
      exact eComp_assoc_proj (eHomSource S w x i) (eHomSource S x y i) (eHomSource S y z i)
        (eHomSource S x z i) (eHomSource S w y i) _ _
        (eHomLift_source _ _ _ _ _ i) (eHomLift_source _ _ _ _ _ i)

@[reassoc (attr := simp)]
theorem eId_apex (x : CoproductFactorization U I) :
    eId S x ≫ eHomApex S x x = eId S x.cofan.apex := by
  dsimp [eId]
  exact eHomLift_apex _ _ _ _ _

@[reassoc (attr := simp)]
theorem eId_mid (x : CoproductFactorization U I) :
    eId S x ≫ eHomMid S x x = eId S x.mid := by
  dsimp [eId]
  exact eHomLift_mid _ _ _ _ _

@[reassoc (attr := simp)]
theorem eId_source (x : CoproductFactorization U I) (i : I) :
    eId S x ≫ eHomSource S x x i = eId S (x.cofan.source i) := by
  dsimp [eId]
  exact eHomLift_source _ _ _ _ _ i

@[reassoc (attr := simp)]
theorem eComp_apex (x y z : CoproductFactorization U I) :
    eComp S x y z ≫ eHomApex S x z =
      (eHomApex S x y ⊗ₘ eHomApex S y z) ≫ eComp S x.cofan.apex y.cofan.apex z.cofan.apex := by
  dsimp [eComp]
  exact eHomLift_apex _ _ _ _ _

@[reassoc (attr := simp)]
theorem eComp_mid (x y z : CoproductFactorization U I) :
    eComp S x y z ≫ eHomMid S x z =
      (eHomMid S x y ⊗ₘ eHomMid S y z) ≫ eComp S x.mid y.mid z.mid := by
  dsimp [eComp]
  exact eHomLift_mid _ _ _ _ _

@[reassoc (attr := simp)]
theorem eComp_source (x y z : CoproductFactorization U I) (i : I) :
    eComp S x y z ≫ eHomSource S x z i =
      (eHomSource S x y i ⊗ₘ eHomSource S y z i) ≫
        eComp S (x.cofan.source i) (y.cofan.source i) (z.cofan.source i) := by
  dsimp [eComp]
  exact eHomLift_source _ _ _ _ _ i

/-- The `S`-enriched ordinary category structure on coproduct factorizations. -/
instance enrichedOrdinaryCategory : EnrichedOrdinaryCategory S (CoproductFactorization U I) where
  homEquiv {x y} :=
    { toFun := fun f ↦ eHomLift (eHomEquiv S f.apexHom) (eHomEquiv S f.midHom)
        (fun i ↦ eHomEquiv S (f.sourceHom i))
        (fun i ↦ by rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, f.w_p i])
        (by rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight, f.w_q])
      invFun := fun k ↦
        { apexHom := (eHomEquiv S).symm (k ≫ eHomApex S x y)
          midHom := (eHomEquiv S).symm (k ≫ eHomMid S x y)
          sourceHom := fun i ↦ (eHomEquiv S).symm (k ≫ eHomSource S x y i)
          w_p := fun i ↦ (eHomEquiv S).injective (by
            rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, eHom_comm_p])
          w_q := (eHomEquiv S).injective (by
            rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              Category.assoc, Category.assoc, eHom_comm_q]) }
      left_inv := fun f ↦ Hom.ext (by simp) (by simp) (funext fun i ↦ by simp)
      right_inv := fun k ↦ by apply eHom_ext <;> simp }
  homEquiv_id x := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_apex, eId_apex]
      exact eHomEquiv_id S x.cofan.apex
    · dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_mid, eId_mid]
      exact eHomEquiv_id S x.mid
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      rw [eHomLift_source, eId_source]
      exact eHomEquiv_id S (x.cofan.source i)
  homEquiv_comp f g := by
    apply eHom_ext
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_apex, eHomLift_apex, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S f.apexHom g.apexHom
    · dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_mid, eHomLift_mid, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S f.midHom g.midHom
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      simp only [Category.assoc, eComp_source, eHomLift_source, tensorHom_comp_tensorHom_assoc]
      exact eHomEquiv_comp S (f.sourceHom i) (g.sourceHom i)

variable (S U I)

/-- The forgetful `S`-enriched functor sending a coproduct factorization `∐ B_i ⟶ Ā ⟶ A` to its
underlying finite collection `{φ_i : B_i ⟶ A}`. -/
def forget : EnrichedFunctor S (CoproductFactorization U I) (CoproductCofan U I) where
  obj x := x.cofan
  map x y := CoproductCofan.eHomLift (eHomApex S x y) (eHomSource S x y) fun i ↦ by
    rw [← x.pInj_comp_q i, ← y.pInj_comp_q i, eHomWhiskerLeft_comp, eHomWhiskerRight_comp,
      eHom_comm_p_assoc, ← eHom_whisker_exchange, eHom_comm_q_assoc]
  map_id x := by
    apply CoproductCofan.eHom_ext <;> simp
  map_comp x y z := by
    apply CoproductCofan.eHom_ext
    · simp only [Category.assoc, CoproductCofan.eComp_apex, CoproductCofan.eHomLift_apex,
        eComp_apex, tensorHom_comp_tensorHom_assoc]
    · intro i
      simp only [Category.assoc, CoproductCofan.eComp_source, CoproductCofan.eHomLift_source,
        eComp_source, tensorHom_comp_tensorHom_assoc]

@[reassoc (attr := simp)]
theorem forget_map_apex (x y : CoproductFactorization U I) :
    (forget S U I).map x y ≫ CoproductCofan.eHomApex S x.cofan y.cofan = eHomApex S x y := by
  dsimp [forget]
  exact CoproductCofan.eHomLift_apex _ _ _

@[reassoc (attr := simp)]
theorem forget_map_source (x y : CoproductFactorization U I) (i : I) :
    (forget S U I).map x y ≫ CoproductCofan.eHomSource S x.cofan y.cofan i = eHomSource S x y i := by
  dsimp [forget]
  exact CoproductCofan.eHomLift_source _ _ _ i

/-- The `S`-enriched functor extracting the intermediate object `Ā ∈ U` from a coproduct
factorization. -/
def midForget : EnrichedFunctor S (CoproductFactorization U I) U.FullSubcategory where
  obj x := ⟨x.mid, x.mid_mem⟩
  map x y := eHomMid S x y
  map_id x := eId_mid x
  map_comp x y z := eComp_mid x y z

end CoproductFactorization

/-- Clause `(b)` of **HTT Definition A.3.4.1** for a fixed finite index type `I`: there exists an
`S`-enriched functorial factorization of finite coproduct maps `∐_{i ∈ I} B_i ⟶ A` inside `U`
into a cofibration followed by a trivial fibration. -/
def HasEnrichedCoproductFactorization (S : Type u) [Category.{w} S] [MonoidalCategory S]
    [HasFiniteLimits S] {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A]
    [ModelCategory A] (U : ObjectProperty A) (I : Type) [Fintype I] : Prop :=
  ∃ F : EnrichedFunctor S (CoproductCofan U I) (CoproductFactorization U I),
    F.comp S (CoproductFactorization.forget S U I) = EnrichedFunctor.id S (CoproductCofan U I)

omit [ModelCategory A] in
private theorem coproductCofan_eqToHom_apex {U : ObjectProperty A} {I : Type} [Fintype I]
    {X X' Y Y' : CoproductCofan U I} (hX : X' = X) (hY : Y' = Y) :
    eqToHom (by rw [hX, hY]) ≫ CoproductCofan.eHomApex S X' Y' =
      CoproductCofan.eHomApex S X Y ≫ eqToHom (by rw [hX, hY]) := by
  subst hX; subst hY; simp

omit [ModelCategory A] in
private theorem coproductCofan_eqToHom_source {U : ObjectProperty A} {I : Type} [Fintype I]
    {X X' Y Y' : CoproductCofan U I} (hX : X' = X) (hY : Y' = Y) (i : I) :
    eqToHom (by rw [hX, hY]) ≫ CoproductCofan.eHomSource S X' Y' i =
      CoproductCofan.eHomSource S X Y i ≫ eqToHom (by rw [hX, hY]) := by
  subst hX; subst hY; simp

private theorem coproductFactorization_fac_transport {U : ObjectProperty A} {I : Type} [Fintype I]
    (x : CoproductFactorization U I) (φ : CoproductCofan U I) (h : x.cofan = φ) :
    (eqToHom (congrArg (fun X : CoproductCofan U I ↦ ∐ X.source) h.symm) ≫ x.p) ≫
      (x.q ≫ eqToHom (congrArg CoproductCofan.apex h)) = Sigma.desc φ.mor := by
  subst h
  simpa using x.fac

private theorem coproductFactorization_p_nat_transport {U : ObjectProperty A} {I : Type} [Fintype I]
    {x y : CoproductFactorization U I} {φ ψ : CoproductCofan U I}
    (hx : x.cofan = φ) (hy : y.cofan = ψ) (i : I)
    (k : (φ ⟶[S] ψ) ⟶ (x ⟶[S] y))
    (hks : k ≫ CoproductFactorization.eHomSource S x y i =
      CoproductCofan.eHomSource S φ ψ i ≫ eqToHom (by rw [hx, hy])) :
    CoproductCofan.eHomSource S φ ψ i ≫
        eHomWhiskerLeft S (φ.source i)
          (Sigma.ι ψ.source i ≫
            (eqToHom (congrArg (fun X : CoproductCofan U I ↦ ∐ X.source) hy.symm) ≫ y.p)) =
      (k ≫ CoproductFactorization.eHomMid S x y) ≫
        eHomWhiskerRight S
          (Sigma.ι φ.source i ≫
            (eqToHom (congrArg (fun X : CoproductCofan U I ↦ ∐ X.source) hx.symm) ≫ x.p)) y.mid := by
  subst hx; subst hy
  have hc := congrArg (k ≫ ·) (CoproductFactorization.eHom_comm_p S x y i)
  simpa only [← Category.assoc, hks, eqToHom_refl, Category.comp_id, Category.id_comp,
    CoproductFactorization.pInj] using hc

private theorem coproductFactorization_q_nat_transport {U : ObjectProperty A} {I : Type} [Fintype I]
    {x y : CoproductFactorization U I} {φ ψ : CoproductCofan U I}
    (hx : x.cofan = φ) (hy : y.cofan = ψ)
    (k : (φ ⟶[S] ψ) ⟶ (x ⟶[S] y))
    (hka : k ≫ CoproductFactorization.eHomApex S x y =
      CoproductCofan.eHomApex S φ ψ ≫ eqToHom (by rw [hx, hy])) :
    (k ≫ CoproductFactorization.eHomMid S x y) ≫
        eHomWhiskerLeft S x.mid (y.q ≫ eqToHom (congrArg CoproductCofan.apex hy)) =
      CoproductCofan.eHomApex S φ ψ ≫
        eHomWhiskerRight S (x.q ≫ eqToHom (congrArg CoproductCofan.apex hx)) ψ.apex := by
  subst hx; subst hy
  have hc := congrArg (k ≫ ·) (CoproductFactorization.eHom_comm_q S x y)
  simpa only [← Category.assoc, hka, eqToHom_refl, Category.comp_id] using hc

/-- Explicit `(mid, p, q)` characterization of clause `(b)` of HTT Definition A.3.4.1 for a fixed
finite index type `I`. -/
theorem hasEnrichedCoproductFactorization_iff (U : ObjectProperty A) (I : Type) [Fintype I] :
    HasEnrichedCoproductFactorization S U I ↔
      ∃ (mid : EnrichedFunctor S (CoproductCofan U I) U.FullSubcategory)
        (p : ∀ φ : CoproductCofan U I, (∐ φ.source) ⟶ (mid.obj φ).obj)
        (q : ∀ φ : CoproductCofan U I, (mid.obj φ).obj ⟶ φ.apex),
        (∀ φ, cofibrations A (p φ)) ∧
        (∀ φ, trivialFibrations A (q φ)) ∧
        (∀ φ, p φ ≫ q φ = Sigma.desc φ.mor) ∧
        (∀ φ ψ i, CoproductCofan.eHomSource S φ ψ i ≫
          eHomWhiskerLeft S (φ.source i) (Sigma.ι ψ.source i ≫ p ψ) =
          mid.map φ ψ ≫ eHomWhiskerRight S (Sigma.ι φ.source i ≫ p φ) (mid.obj ψ).obj) ∧
        (∀ φ ψ, mid.map φ ψ ≫ eHomWhiskerLeft S (mid.obj φ).obj (q ψ) =
          CoproductCofan.eHomApex S φ ψ ≫ eHomWhiskerRight S (q φ) ψ.apex) := by
  constructor
  · rintro ⟨F, hF⟩
    have hobj (φ : CoproductCofan U I) : (F.obj φ).cofan = φ :=
      congrArg (fun G : EnrichedFunctor S (CoproductCofan U I) (CoproductCofan U I) ↦ G.obj φ) hF
    have hmap (φ ψ : CoproductCofan U I) :
        F.map φ ψ ≫ (CoproductFactorization.forget S U I).map (F.obj φ) (F.obj ψ) =
          eqToHom (by
            change (φ ⟶[S] ψ) = ((F.obj φ).cofan ⟶[S] (F.obj ψ).cofan)
            rw [hobj φ, hobj ψ]) := by
      have h := enrichedFunctor_congr_map hF φ ψ
      simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.id_map, Category.id_comp] using h
    have hmapApex (φ ψ : CoproductCofan U I) :
        F.map φ ψ ≫ CoproductFactorization.eHomApex S (F.obj φ) (F.obj ψ) =
          CoproductCofan.eHomApex S φ ψ ≫ eqToHom (by rw [hobj φ, hobj ψ]) := by
      have h := congrArg (· ≫ CoproductCofan.eHomApex S (F.obj φ).cofan (F.obj ψ).cofan) (hmap φ ψ)
      rw [Category.assoc, CoproductFactorization.forget_map_apex] at h
      exact h.trans (coproductCofan_eqToHom_apex (hobj φ) (hobj ψ))
    have hmapSource (φ ψ : CoproductCofan U I) (i : I) :
        F.map φ ψ ≫ CoproductFactorization.eHomSource S (F.obj φ) (F.obj ψ) i =
          CoproductCofan.eHomSource S φ ψ i ≫ eqToHom (by rw [hobj φ, hobj ψ]) := by
      have h := congrArg
        (· ≫ CoproductCofan.eHomSource S (F.obj φ).cofan (F.obj ψ).cofan i) (hmap φ ψ)
      rw [Category.assoc, CoproductFactorization.forget_map_source] at h
      exact h.trans (coproductCofan_eqToHom_source (hobj φ) (hobj ψ) i)
    let mid : EnrichedFunctor S (CoproductCofan U I) U.FullSubcategory :=
      { obj := fun φ ↦ ⟨(F.obj φ).mid, (F.obj φ).mid_mem⟩
        map := fun φ ψ ↦ F.map φ ψ ≫ CoproductFactorization.eHomMid S (F.obj φ) (F.obj ψ)
        map_id := fun φ ↦ by
          rw [← Category.assoc, F.map_id, CoproductFactorization.eId_mid]
          rfl
        map_comp := fun φ ψ χ ↦ by
          rw [← Category.assoc, F.map_comp, Category.assoc, CoproductFactorization.eComp_mid,
            tensorHom_comp_tensorHom_assoc]
          rfl }
    let p (φ : CoproductCofan U I) : (∐ φ.source) ⟶ (mid.obj φ).obj :=
      eqToHom (congrArg (fun X : CoproductCofan U I ↦ ∐ X.source) (hobj φ).symm) ≫ (F.obj φ).p
    let q (φ : CoproductCofan U I) : (mid.obj φ).obj ⟶ φ.apex :=
      (F.obj φ).q ≫ eqToHom (congrArg CoproductCofan.apex (hobj φ))
    refine ⟨mid, p, q,
      fun φ ↦ ((cofibrations A).cancel_left_of_respectsIso _ _).2 (F.obj φ).hp,
      fun φ ↦ ((trivialFibrations A).cancel_right_of_respectsIso _ _).2 (F.obj φ).hq,
      fun φ ↦ coproductFactorization_fac_transport (F.obj φ) φ (hobj φ),
      fun φ ψ i ↦ coproductFactorization_p_nat_transport (hobj φ) (hobj ψ) i (F.map φ ψ)
        (hmapSource φ ψ i),
      fun φ ψ ↦ coproductFactorization_q_nat_transport (hobj φ) (hobj ψ) (F.map φ ψ)
        (hmapApex φ ψ)⟩
  · rintro ⟨mid, p, q, hp, hq, hfac, hpnat, hqnat⟩
    let F : EnrichedFunctor S (CoproductCofan U I) (CoproductFactorization U I) :=
      { obj := fun φ ↦
          { cofan := φ
            mid := (mid.obj φ).obj
            mid_mem := (mid.obj φ).property
            p := p φ
            q := q φ
            hp := hp φ
            hq := hq φ
            fac := hfac φ }
        map := fun φ ψ ↦ CoproductFactorization.eHomLift
          (CoproductCofan.eHomApex S φ ψ) (mid.map φ ψ) (CoproductCofan.eHomSource S φ ψ)
          (hpnat φ ψ) (hqnat φ ψ)
        map_id := fun φ ↦ by
          apply CoproductFactorization.eHom_ext
          · simp
          · simp only [Category.assoc, CoproductFactorization.eHomLift_mid,
              CoproductFactorization.eId_mid]
            exact mid.map_id φ
          · intro i
            simp
        map_comp := fun φ ψ χ ↦ by
          apply CoproductFactorization.eHom_ext
          · simp only [Category.assoc, CoproductFactorization.eHomLift_apex,
              CoproductFactorization.eComp_apex, CoproductCofan.eComp_apex,
              tensorHom_comp_tensorHom_assoc]
          · simp only [Category.assoc, CoproductFactorization.eHomLift_mid,
              CoproductFactorization.eComp_mid, tensorHom_comp_tensorHom_assoc]
            exact mid.map_comp φ ψ χ
          · intro i
            simp only [Category.assoc, CoproductFactorization.eHomLift_source,
              CoproductFactorization.eComp_source, CoproductCofan.eComp_source,
              tensorHom_comp_tensorHom_assoc] }
    refine ⟨F, EnrichedFunctor.ext _ (fun _ ↦ rfl) fun φ ψ ↦ ?_⟩
    rw [eqToHom_refl, Category.comp_id]
    change F.map φ ψ ≫ (CoproductFactorization.forget S U I).map (F.obj φ) (F.obj ψ) = 𝟙 (φ ⟶[S] ψ)
    apply CoproductCofan.eHom_ext
    · change (F.map φ ψ ≫ (CoproductFactorization.forget S U I).map (F.obj φ) (F.obj ψ)) ≫
          CoproductCofan.eHomApex S (F.obj φ).cofan (F.obj ψ).cofan =
        𝟙 (φ ⟶[S] ψ) ≫ CoproductCofan.eHomApex S φ ψ
      rw [Category.assoc, CoproductFactorization.forget_map_apex, Category.id_comp]
      exact CoproductFactorization.eHomLift_apex _ _ _ (hpnat φ ψ) (hqnat φ ψ)
    · intro i
      change (F.map φ ψ ≫ (CoproductFactorization.forget S U I).map (F.obj φ) (F.obj ψ)) ≫
          CoproductCofan.eHomSource S (F.obj φ).cofan (F.obj ψ).cofan i =
        𝟙 (φ ⟶[S] ψ) ≫ CoproductCofan.eHomSource S φ ψ i
      rw [Category.assoc, CoproductFactorization.forget_map_source, Category.id_comp]
      exact CoproductFactorization.eHomLift_source _ _ _ (hpnat φ ψ) (hqnat φ ψ) i

private theorem coproductCofan_p_nat_reindex {U : ObjectProperty A} {I J : Type}
    [Fintype I] [Fintype J] (e : J ≃ I) (φ ψ : CoproductCofan U J)
    (mid : EnrichedFunctor S (CoproductCofan U I) U.FullSubcategory)
    (p : ∀ χ : CoproductCofan U I, (∐ χ.source) ⟶ (mid.obj χ).obj) (j : J)
    (hnat : CoproductCofan.eHomSource S φ ψ (e.symm (e j)) ≫
        eHomWhiskerLeft S (((CoproductCofan.reindex (S := S) e).obj φ).source (e j))
          (Sigma.ι ((CoproductCofan.reindex (S := S) e).obj ψ).source (e j) ≫
            p ((CoproductCofan.reindex (S := S) e).obj ψ)) =
      (CoproductCofan.reindex (S := S) e).map φ ψ ≫
        mid.map ((CoproductCofan.reindex (S := S) e).obj φ)
          ((CoproductCofan.reindex (S := S) e).obj ψ) ≫
          eHomWhiskerRight S
            (Sigma.ι ((CoproductCofan.reindex (S := S) e).obj φ).source (e j) ≫
              p ((CoproductCofan.reindex (S := S) e).obj φ))
            (mid.obj ((CoproductCofan.reindex (S := S) e).obj ψ)).obj) :
    CoproductCofan.eHomSource S φ ψ j ≫
        eHomWhiskerLeft S (φ.source j)
          (eqToHom (congrArg ψ.source (e.symm_apply_apply j).symm) ≫
            Sigma.ι ((CoproductCofan.reindex (S := S) e).obj ψ).source (e j) ≫
              p ((CoproductCofan.reindex (S := S) e).obj ψ)) =
      ((CoproductCofan.reindex (S := S) e).comp S mid).map φ ψ ≫
        eHomWhiskerRight S
          (eqToHom (congrArg φ.source (e.symm_apply_apply j).symm) ≫
            Sigma.ι ((CoproductCofan.reindex (S := S) e).obj φ).source (e j) ≫
              p ((CoproductCofan.reindex (S := S) e).obj φ))
          (((CoproductCofan.reindex (S := S) e).comp S mid).obj ψ).obj := by
  let φ' := (CoproductCofan.reindex (S := S) e).obj φ
  let ψ' := (CoproductCofan.reindex (S := S) e).obj ψ
  have h1 : j = e.symm (e j) := (e.symm_apply_apply j).symm
  let pψ : ψ.source (e.symm (e j)) ⟶ (mid.obj ψ').obj :=
    Sigma.ι ψ'.source (e j) ≫ p ψ'
  let pφ : φ.source (e.symm (e j)) ⟶ (mid.obj φ').obj :=
    Sigma.ι φ'.source (e j) ≫ p φ'
  change CoproductCofan.eHomSource S φ ψ j ≫
      eHomWhiskerLeft S (φ.source j) (eqToHom (congrArg ψ.source h1) ≫ pψ) =
    ((CoproductCofan.reindex (S := S) e).map φ ψ ≫ mid.map φ' ψ') ≫
      eHomWhiskerRight S (eqToHom (congrArg φ.source h1) ≫ pφ) (mid.obj ψ').obj
  have hnat' : CoproductCofan.eHomSource S φ ψ (e.symm (e j)) ≫
      eHomWhiskerLeft S (φ.source (e.symm (e j))) pψ =
    (CoproductCofan.reindex (S := S) e).map φ ψ ≫
      mid.map φ' ψ' ≫ eHomWhiskerRight S pφ (mid.obj ψ').obj := hnat
  have hφ : ∀ {a b : J} (hab : a = b),
      CoproductCofan.eHomSource S φ ψ a ≫
        eHomWhiskerLeft S (φ.source a) (eqToHom (congrArg ψ.source hab)) =
      CoproductCofan.eHomSource S φ ψ b ≫
        eHomWhiskerRight S (eqToHom (congrArg φ.source hab)) (ψ.source b) := by
    intro a b hab
    subst hab
    simp
  rw [eHomWhiskerLeft_comp, ← Category.assoc, hφ h1, Category.assoc,
    ← eHom_whisker_exchange, ← Category.assoc, hnat',
    eHomWhiskerRight_comp S (eqToHom (congrArg φ.source h1)) pφ (mid.obj ψ').obj,
    Category.assoc, Category.assoc, Category.assoc]

/-- Reindexing along a bijection of finite index types preserves
`HasEnrichedCoproductFactorization`. -/
theorem HasEnrichedCoproductFactorization.ofEquiv {U : ObjectProperty A} {I J : Type}
    [Fintype I] [Fintype J] (e : J ≃ I) (h : HasEnrichedCoproductFactorization S U I) :
    HasEnrichedCoproductFactorization S U J := by
  rw [hasEnrichedCoproductFactorization_iff] at h ⊢
  obtain ⟨mid, p, q, hp, hq, hfac, hpnat, hqnat⟩ := h
  let R := CoproductCofan.reindex (S := S) (U := U) e
  let sigIso (φ : CoproductCofan U J) : (∐ φ.source) ≅ ∐ (R.obj φ).source :=
    { hom := Sigma.desc fun j ↦
        eqToHom (congrArg φ.source (e.symm_apply_apply j).symm) ≫
          Sigma.ι (R.obj φ).source (e j)
      inv := Sigma.desc fun i ↦ Sigma.ι φ.source (e.symm i)
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
        exact eqToHom_comp_family φ.source (Sigma.ι φ.source) (e.symm_apply_apply j).symm
      inv_hom_id := by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
        exact eqToHom_comp_family (R.obj φ).source (Sigma.ι (R.obj φ).source)
          (e.apply_symm_apply i).symm }
  have hsig (φ : CoproductCofan U J) (j : J) :
      Sigma.ι φ.source j ≫ (sigIso φ).hom =
        eqToHom (congrArg φ.source (e.symm_apply_apply j).symm) ≫
          Sigma.ι (R.obj φ).source (e j) :=
    Sigma.ι_comp_desc _ j
  refine ⟨R.comp S mid, fun φ ↦ (sigIso φ).hom ≫ p (R.obj φ), fun φ ↦ q (R.obj φ),
    fun φ ↦ by
      have : IsIso (sigIso φ).hom := Iso.isIso_hom (sigIso φ)
      exact ((cofibrations A).cancel_left_of_respectsIso _ _).2 (hp (R.obj φ)),
    fun φ ↦ hq (R.obj φ),
    fun φ ↦ by
      apply Sigma.hom_ext
      intro j
      rw [← Category.assoc, ← Category.assoc, hsig φ j, Category.assoc, Category.assoc,
        hfac (R.obj φ), Sigma.ι_comp_desc, Sigma.ι_comp_desc]
      exact eqToHom_comp_family φ.source φ.mor (e.symm_apply_apply j).symm,
    ?_, ?_⟩
  · intro φ ψ j
    have hnat := congrArg (R.map φ ψ ≫ ·) (hpnat (R.obj φ) (R.obj ψ) (e j))
    rw [← Category.assoc, ← Category.assoc] at hnat
    have hR : R.map φ ψ ≫ CoproductCofan.eHomSource S (R.obj φ) (R.obj ψ) (e j) =
        CoproductCofan.eHomSource S φ ψ (e.symm (e j)) := by
      dsimp only [R, CoproductCofan.reindex]
      exact CoproductCofan.eHomLift_source _ _ _ (e j)
    rw [hR] at hnat
    rw [← Category.assoc (Sigma.ι ψ.source j), hsig ψ j, Category.assoc,
      ← Category.assoc (Sigma.ι φ.source j), hsig φ j, Category.assoc]
    exact coproductCofan_p_nat_reindex e φ ψ mid p j (by simpa only [Category.assoc] using hnat)
  · intro φ ψ
    have hnat := congrArg (R.map φ ψ ≫ ·) (hqnat (R.obj φ) (R.obj ψ))
    rw [← Category.assoc, ← Category.assoc] at hnat
    have hR : R.map φ ψ ≫ CoproductCofan.eHomApex S (R.obj φ) (R.obj ψ) =
        CoproductCofan.eHomApex S φ ψ := by
      dsimp only [R, CoproductCofan.reindex]
      exact CoproductCofan.eHomLift_apex _ _ _
    rw [hR] at hnat
    exact hnat

end CoproductCofans

/-! ### Chunks, `U°`, and equivalence of chunks (HTT Definition A.3.4.1) -/

section Definition

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- **HTT Definition A.3.4.1**, clauses `(a)` and `(b)`. A full subcategory `U ⊆ A` is a chunk
of `A` if every finite product fan in `U` admits an `S`-enriched functorial
`(trivial cofibration, fibration)` factorization with intermediate object in `U`, and every
finite coproduct cofan in `U` admits an `S`-enriched functorial
`(cofibration, trivial fibration)` factorization with intermediate object in `U`. -/
structure IsChunk (S : Type u) [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (U : ObjectProperty A) : Prop where
  /-- Clause `(a)`: enriched functorial factorization of finite product maps inside `U`. -/
  productFactorization : ∀ (I : Type) [Fintype I], HasEnrichedProductFactorization S U I
  /-- Clause `(b)`: enriched functorial factorization of finite coproduct maps inside `U`. -/
  coproductFactorization : ∀ (I : Type) [Fintype I], HasEnrichedCoproductFactorization S U I

/-- Testing the two clauses of `IsChunk` on `Fin n` for every `n : ℕ` is equivalent to testing
them on all finite index types `I`. -/
theorem isChunk_iff_fin (U : ObjectProperty A) :
    IsChunk S U ↔
      (∀ n : ℕ, HasEnrichedProductFactorization S U (Fin n)) ∧
      (∀ n : ℕ, HasEnrichedCoproductFactorization S U (Fin n)) := by
  constructor
  · intro h
    exact ⟨fun n ↦ h.productFactorization (Fin n), fun n ↦ h.coproductFactorization (Fin n)⟩
  · rintro ⟨hp, hq⟩
    refine ⟨fun I _ ↦ ?_, fun I _ ↦ ?_⟩
    · exact (hp (Fintype.card I)).ofEquiv (Fintype.equivFin I)
    · exact (hq (Fintype.card I)).ofEquiv (Fintype.equivFin I)

/-- The empty full subcategory is vacuously a chunk of any `S`-enriched model category. -/
theorem isChunk_bot : IsChunk S (⊥ : ObjectProperty A) where
  productFactorization _ _ :=
    ⟨{ obj := fun φ ↦ False.elim φ.apex_mem
       map := fun φ _ ↦ False.elim φ.apex_mem
       map_id := fun φ ↦ False.elim φ.apex_mem
       map_comp := fun φ _ _ ↦ False.elim φ.apex_mem },
      EnrichedFunctor.ext _ (fun φ ↦ False.elim φ.apex_mem) (fun φ _ ↦ False.elim φ.apex_mem)⟩
  coproductFactorization _ _ :=
    ⟨{ obj := fun φ ↦ False.elim φ.apex_mem
       map := fun φ _ ↦ False.elim φ.apex_mem
       map_id := fun φ ↦ False.elim φ.apex_mem
       map_comp := fun φ _ _ ↦ False.elim φ.apex_mem },
      EnrichedFunctor.ext _ (fun φ ↦ False.elim φ.apex_mem) (fun φ _ ↦ False.elim φ.apex_mem)⟩

/-- **HTT Definition A.3.4.1**: the full subcategory `U° = A° ∩ U` of fibrant-cofibrant objects
of `A` belonging to `U`, as an `ObjectProperty A`. Reuses `EnrichedModel.bifibrantPart`. -/
abbrev chunkBifibrantPart (U : ObjectProperty A) : ObjectProperty A :=
  EnrichedModel.bifibrantPart U

/-- **HTT Definition A.3.4.1**: the `S`-enriched full subcategory `U° = A° ∩ U ⊆ U`. Reuses
`EnrichedModel.bifibrantFullSubcategory`. -/
abbrev chunkBifibrantSubcategory (S : Type u) [Category.{w} S] [MonoidalCategory S]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (U : ObjectProperty A) : EnrichedCat.{w, u, a} S :=
  EnrichedModel.bifibrantFullSubcategory S U

/-- **HTT Definition A.3.4.1**: two full subcategories (in particular two chunks) `U, U' ⊆ A`
are *equivalent* if they have the same essential image in the homotopy category `hA`. -/
def EquivalentChunks {A : Type a} [Category.{h} A] [ModelCategory A]
    (U U' : ObjectProperty A) : Prop :=
  (U.ι ⋙ (weakEquivalences A).Q).essImage = (U'.ι ⋙ (weakEquivalences A).Q).essImage

theorem EquivalentChunks.refl {A : Type a} [Category.{h} A] [ModelCategory A]
    (U : ObjectProperty A) : EquivalentChunks U U :=
  rfl

theorem EquivalentChunks.symm {A : Type a} [Category.{h} A] [ModelCategory A]
    {U U' : ObjectProperty A} (h : EquivalentChunks U U') : EquivalentChunks U' U :=
  Eq.symm h

theorem EquivalentChunks.trans {A : Type a} [Category.{h} A] [ModelCategory A]
    {U U' U'' : ObjectProperty A} (h₁ : EquivalentChunks U U') (h₂ : EquivalentChunks U' U'') :
    EquivalentChunks U U'' :=
  Eq.trans h₁ h₂

/-- Pointwise characterization of equivalence of chunks in `(weakEquivalences A).Localization`. -/
theorem equivalentChunks_iff_forall {A : Type a} [Category.{h} A] [ModelCategory A]
    (U U' : ObjectProperty A) :
    EquivalentChunks U U' ↔
      (∀ X : A, U X → ∃ Y : A, U' Y ∧
        Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj X)) ∧
      (∀ X : A, U' X → ∃ Y : A, U Y ∧
        Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj X)) := by
  constructor
  · intro h
    constructor
    · intro X hX
      have hmem : (U.ι ⋙ (weakEquivalences A).Q).essImage ((weakEquivalences A).Q.obj X) :=
        ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩
      rw [h] at hmem
      obtain ⟨Y, ⟨e⟩⟩ := hmem
      exact ⟨Y.obj, Y.property, ⟨e⟩⟩
    · intro X hX
      have hmem : (U'.ι ⋙ (weakEquivalences A).Q).essImage ((weakEquivalences A).Q.obj X) :=
        ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩
      rw [← h] at hmem
      obtain ⟨Y, ⟨e⟩⟩ := hmem
      exact ⟨Y.obj, Y.property, ⟨e⟩⟩
  · rintro ⟨h₁, h₂⟩
    ext Z
    constructor
    · rintro ⟨X, ⟨e⟩⟩
      obtain ⟨Y, hY, ⟨e'⟩⟩ := h₁ X.obj X.property
      exact ⟨⟨Y, hY⟩, ⟨e' ≪≫ e⟩⟩
    · rintro ⟨X, ⟨e⟩⟩
      obtain ⟨Y, hY, ⟨e'⟩⟩ := h₂ X.obj X.property
      exact ⟨⟨Y, hY⟩, ⟨e' ≪≫ e⟩⟩

/-- Equivalence of chunks is independent of the choice of localization functor `L : A ⥤ H`
modeling the homotopy category `hA`. -/
theorem equivalentChunks_iff_of_isLocalization {A : Type a} [Category.{h} A] [ModelCategory A]
    {H : Type u'} [Category.{v'} H] (L : A ⥤ H) [L.IsLocalization (weakEquivalences A)]
    (U U' : ObjectProperty A) :
    EquivalentChunks U U' ↔ (U.ι ⋙ L).essImage = (U'.ι ⋙ L).essImage := by
  let E := Localization.uniq (weakEquivalences A).Q L (weakEquivalences A)
  let e : (weakEquivalences A).Q ⋙ E.functor ≅ L :=
    Localization.compUniqFunctor (weakEquivalences A).Q L (weakEquivalences A)
  have hmem (P : ObjectProperty A) (Z : (weakEquivalences A).Localization) :
      (P.ι ⋙ (weakEquivalences A).Q).essImage Z ↔ (P.ι ⋙ L).essImage (E.functor.obj Z) := by
    constructor
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨X, ⟨(e.app X.obj).symm ≪≫ E.functor.mapIso i⟩⟩
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨X, ⟨E.fullyFaithfulFunctor.preimageIso (e.app X.obj ≪≫ i)⟩⟩
  constructor
  · intro h
    ext W
    have hW : W ≅ E.functor.obj (E.inverse.obj W) := (E.counitIso.app W).symm
    constructor
    · rintro ⟨X, ⟨i⟩⟩
      have h1 : (U.ι ⋙ L).essImage (E.functor.obj (E.inverse.obj W)) := ⟨X, ⟨i ≪≫ hW⟩⟩
      have h2 : (U.ι ⋙ (weakEquivalences A).Q).essImage (E.inverse.obj W) := (hmem U _).2 h1
      rw [h] at h2
      obtain ⟨Y, ⟨j⟩⟩ := (hmem U' _).1 h2
      exact ⟨Y, ⟨j ≪≫ hW.symm⟩⟩
    · rintro ⟨X, ⟨i⟩⟩
      have h1 : (U'.ι ⋙ L).essImage (E.functor.obj (E.inverse.obj W)) := ⟨X, ⟨i ≪≫ hW⟩⟩
      have h2 : (U'.ι ⋙ (weakEquivalences A).Q).essImage (E.inverse.obj W) := (hmem U' _).2 h1
      rw [← h] at h2
      obtain ⟨Y, ⟨j⟩⟩ := (hmem U _).1 h2
      exact ⟨Y, ⟨j ≪≫ hW.symm⟩⟩
  · intro h
    ext Z
    rw [hmem U Z, hmem U' Z, h]

/-- **HTT Definition A.3.4.1** in its complete printed ambient context: a chunk of a
combinatorial `S`-enriched model category `A` over an excellent model category `S`. -/
structure Chunk (S : Type u) [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
    [ModelCategory S] (hS : EnrichedModel.IsExcellentModelCategory S)
    (A : Type a) [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hAcomb : IsCombinatorialModelCategory.{w} A)
    (hAenr : letI := isMonoidalModelCategory_of_isExcellent hS; IsEnrichedModelCategory S A) where
  /-- The underlying full subcategory `U ⊆ A`. -/
  subcategory : ObjectProperty A
  /-- Clauses `(a)` and `(b)` of HTT Definition A.3.4.1. -/
  isChunk : IsChunk S subcategory

namespace Chunk

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] {hS : EnrichedModel.IsExcellentModelCategory S}
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  {hAcomb : IsCombinatorialModelCategory.{w} A}
  {hAenr : letI := isMonoidalModelCategory_of_isExcellent hS; IsEnrichedModelCategory S A}

/-- The full subcategory `U° = A° ∩ U` of fibrant-cofibrant objects in a chunk `U`. -/
abbrev bifibrantPart (U : Chunk S hS A hAcomb hAenr) : ObjectProperty A :=
  chunkBifibrantPart U.subcategory

/-- The `S`-enriched full subcategory `U° = A° ∩ U ⊆ U` of a chunk `U`. -/
abbrev bifibrantSubcategory (U : Chunk S hS A hAcomb hAenr) : EnrichedCat.{w, u, a} S :=
  chunkBifibrantSubcategory S U.subcategory

/-- Two chunks of `A` are equivalent if they have the same essential image in `hA`. -/
def Equivalent (U U' : Chunk S hS A hAcomb hAenr) : Prop :=
  EquivalentChunks U.subcategory U'.subcategory

end Chunk

end Definition

/-! ### Empty-family replacements and connection to Remark A.3.4.3 -/

section EmptyFamilyReplacements

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasFiniteLimits S]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- Embedding `U.FullSubcategory` into `ProductFan U Empty` via the empty family of morphisms. -/
def emptyProductFanFunctor (U : ObjectProperty A) :
    EnrichedFunctor S U.FullSubcategory (ProductFan U Empty) where
  obj X := ⟨X.obj, X.property, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  map X Y := ProductFan.eHomLift (𝟙 (X.obj ⟶[S] Y.obj)) (fun i ↦ i.elim) (fun i ↦ i.elim)
  map_id X := by
    apply ProductFan.eHom_ext
    · rw [Category.assoc, ProductFan.eHomLift_apex, ProductFan.eId_apex]
      exact Category.comp_id (eId S X.obj)
    · intro i
      exact i.elim
  map_comp X Y Z := by
    apply ProductFan.eHom_ext
    · rw [Category.assoc, ProductFan.eHomLift_apex, Category.assoc, ProductFan.eComp_apex,
        tensorHom_comp_tensorHom_assoc, ProductFan.eHomLift_apex, ProductFan.eHomLift_apex]
      change eComp S X.obj Y.obj Z.obj ≫ 𝟙 (X.obj ⟶[S] Z.obj) =
        (𝟙 (X.obj ⟶[S] Y.obj) ⊗ₘ 𝟙 (Y.obj ⟶[S] Z.obj)) ≫ eComp S X.obj Y.obj Z.obj
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    · intro i
      exact i.elim

/-- Embedding `U.FullSubcategory` into `CoproductCofan U Empty` via the empty family of morphisms. -/
def emptyCoproductCofanFunctor (U : ObjectProperty A) :
    EnrichedFunctor S U.FullSubcategory (CoproductCofan U Empty) where
  obj X := ⟨X.obj, X.property, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim⟩
  map X Y := CoproductCofan.eHomLift (𝟙 (X.obj ⟶[S] Y.obj)) (fun i ↦ i.elim) (fun i ↦ i.elim)
  map_id X := by
    apply CoproductCofan.eHom_ext
    · rw [Category.assoc, CoproductCofan.eHomLift_apex, CoproductCofan.eId_apex]
      exact Category.comp_id (eId S X.obj)
    · intro i
      exact i.elim
  map_comp X Y Z := by
    apply CoproductCofan.eHom_ext
    · rw [Category.assoc, CoproductCofan.eHomLift_apex, Category.assoc, CoproductCofan.eComp_apex,
        tensorHom_comp_tensorHom_assoc, CoproductCofan.eHomLift_apex, CoproductCofan.eHomLift_apex]
      change eComp S X.obj Y.obj Z.obj ≫ 𝟙 (X.obj ⟶[S] Z.obj) =
        (𝟙 (X.obj ⟶[S] Y.obj) ⊗ₘ 𝟙 (Y.obj ⟶[S] Z.obj)) ≫ eComp S X.obj Y.obj Z.obj
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    · intro i
      exact i.elim

private theorem isFibrant_of_fibration_to_emptyProduct {X : A}
    (q : X ⟶ ∏ᶜ (Empty.elim : Empty → A)) (hq : fibrations A q) : IsFibrant X := by
  have hT : IsTerminal (∏ᶜ (Empty.elim : Empty → A)) :=
    IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i : Empty ↦ i.elim) fun _ _ ↦ by
      apply Pi.hom_ext; intro i; exact i.elim
  let e : (∏ᶜ (Empty.elim : Empty → A)) ≅ ⊤_ A := hT.uniqueUpToIso terminalIsTerminal
  have hq' : fibrations A (q ≫ e.hom) := ((fibrations A).cancel_right_of_respectsIso _ _).2 hq
  rw [Subsingleton.elim (q ≫ e.hom) (terminal.from X)] at hq'
  exact (fibration_iff _).2 hq'

private theorem isCofibrant_of_cofibration_from_emptyCoproduct {X : A}
    (p : (∐ (Empty.elim : Empty → A)) ⟶ X) (hp : cofibrations A p) : IsCofibrant X := by
  have hI : IsInitial (∐ (Empty.elim : Empty → A)) :=
    IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i : Empty ↦ i.elim) fun _ _ ↦ by
      apply Sigma.hom_ext; intro i; exact i.elim
  let e : ⊥_ A ≅ (∐ (Empty.elim : Empty → A)) := initialIsInitial.uniqueUpToIso hI
  have hp' : cofibrations A (e.hom ≫ p) := ((cofibrations A).cancel_left_of_respectsIso _ _).2 hp
  rw [Subsingleton.elim (e.hom ≫ p) (initial.to X)] at hp'
  exact (cofibration_iff _).2 hp'

/-- Taking `I = Empty` in clause `(a)` gives an `S`-enriched functorial fibrant replacement inside
any chunk `U` (HTT Remark A.3.4.2). -/
theorem IsChunk.exists_enrichedFibrantReplacement {U : ObjectProperty A} (hU : IsChunk S U) :
    ∃ (R : EnrichedFunctor S U.FullSubcategory U.FullSubcategory)
      (p : ∀ X : U.FullSubcategory, X.obj ⟶ (R.obj X).obj),
      (∀ X, trivialCofibrations A (p X)) ∧
      (∀ X, IsFibrant (R.obj X).obj) ∧
      (∀ X Y : U.FullSubcategory,
        eHomWhiskerLeft S X.obj (p Y) = R.map X Y ≫ eHomWhiskerRight S (p X) (R.obj Y).obj) := by
  obtain ⟨mid, p, q, hp, hq, _, hpnat, _⟩ :=
    (hasEnrichedProductFactorization_iff (S := S) U Empty).1 (hU.productFactorization Empty)
  let E := emptyProductFanFunctor (S := S) U
  let R : EnrichedFunctor S U.FullSubcategory U.FullSubcategory :=
    { obj := fun X ↦ mid.obj (E.obj X)
      map := fun X Y ↦ E.map X Y ≫ mid.map (E.obj X) (E.obj Y)
      map_id := fun X ↦ (E.comp S mid).map_id X
      map_comp := fun X Y Z ↦ (E.comp S mid).map_comp X Y Z }
  refine ⟨R, fun X ↦ p (E.obj X), fun X ↦ hp (E.obj X),
    fun X ↦ isFibrant_of_fibration_to_emptyProduct (q (E.obj X)) (hq (E.obj X)), fun X Y ↦ ?_⟩
  have hnat := congrArg (E.map X Y ≫ ·) (hpnat (E.obj X) (E.obj Y))
  rw [← Category.assoc, ← Category.assoc] at hnat
  have hE : E.map X Y ≫ ProductFan.eHomApex S (E.obj X) (E.obj Y) = 𝟙 (X.obj ⟶[S] Y.obj) := by
    dsimp only [E, emptyProductFanFunctor]
    exact ProductFan.eHomLift_apex _ _ _
  rw [hE] at hnat
  change 𝟙 (X.obj ⟶[S] Y.obj) ≫ eHomWhiskerLeft S X.obj (p (E.obj Y)) =
    R.map X Y ≫ eHomWhiskerRight S (p (E.obj X)) (R.obj Y).obj at hnat
  rw [Category.id_comp] at hnat
  exact hnat

/-- Taking `I = Empty` in clause `(b)` gives an `S`-enriched functorial cofibrant replacement
inside any chunk `U` (HTT Remark A.3.4.2). -/
theorem IsChunk.exists_enrichedCofibrantReplacement {U : ObjectProperty A} (hU : IsChunk S U) :
    ∃ (Q : EnrichedFunctor S U.FullSubcategory U.FullSubcategory)
      (q : ∀ X : U.FullSubcategory, (Q.obj X).obj ⟶ X.obj),
      (∀ X, trivialFibrations A (q X)) ∧
      (∀ X, IsCofibrant (Q.obj X).obj) ∧
      (∀ X Y : U.FullSubcategory,
        Q.map X Y ≫ eHomWhiskerLeft S (Q.obj X).obj (q Y) = eHomWhiskerRight S (q X) Y.obj) := by
  obtain ⟨mid, p, q, hp, hq, _, _, hqnat⟩ :=
    (hasEnrichedCoproductFactorization_iff (S := S) U Empty).1 (hU.coproductFactorization Empty)
  let E := emptyCoproductCofanFunctor (S := S) U
  let Q : EnrichedFunctor S U.FullSubcategory U.FullSubcategory :=
    { obj := fun X ↦ mid.obj (E.obj X)
      map := fun X Y ↦ E.map X Y ≫ mid.map (E.obj X) (E.obj Y)
      map_id := fun X ↦ (E.comp S mid).map_id X
      map_comp := fun X Y Z ↦ (E.comp S mid).map_comp X Y Z }
  refine ⟨Q, fun X ↦ q (E.obj X), fun X ↦ hq (E.obj X),
    fun X ↦ isCofibrant_of_cofibration_from_emptyCoproduct (p (E.obj X)) (hp (E.obj X)),
    fun X Y ↦ ?_⟩
  have hnat := congrArg (E.map X Y ≫ ·) (hqnat (E.obj X) (E.obj Y))
  rw [← Category.assoc, ← Category.assoc] at hnat
  have hE : E.map X Y ≫ CoproductCofan.eHomApex S (E.obj X) (E.obj Y) = 𝟙 (X.obj ⟶[S] Y.obj) := by
    dsimp only [E, emptyCoproductCofanFunctor]
    exact CoproductCofan.eHomLift_apex _ _ _
  rw [hE] at hnat
  change Q.map X Y ≫ eHomWhiskerLeft S (Q.obj X).obj (q (E.obj Y)) =
    𝟙 (X.obj ⟶[S] Y.obj) ≫ eHomWhiskerRight S (q (E.obj X)) Y.obj at hnat
  rw [Category.id_comp] at hnat
  exact hnat

/-- Pointwise fibrant replacement inside a chunk `U`. -/
theorem IsChunk.exists_fibrantReplacement {U : ObjectProperty A} (hU : IsChunk S U)
    {X : A} (hX : U X) :
    ∃ (Y : A) (j : X ⟶ Y), U Y ∧ IsFibrant Y ∧ trivialCofibrations A j := by
  obtain ⟨R, p, hp, hf, _⟩ := hU.exists_enrichedFibrantReplacement
  exact ⟨(R.obj ⟨X, hX⟩).obj, p ⟨X, hX⟩, (R.obj ⟨X, hX⟩).property, hf ⟨X, hX⟩, hp ⟨X, hX⟩⟩

/-- Pointwise cofibrant replacement inside a chunk `U`. -/
theorem IsChunk.exists_cofibrantReplacement {U : ObjectProperty A} (hU : IsChunk S U)
    {X : A} (hX : U X) :
    ∃ (Y : A) (p : Y ⟶ X), U Y ∧ IsCofibrant Y ∧ trivialFibrations A p := by
  obtain ⟨Q, q, hq, hc, _⟩ := hU.exists_enrichedCofibrantReplacement
  exact ⟨(Q.obj ⟨X, hX⟩).obj, q ⟨X, hX⟩, (Q.obj ⟨X, hX⟩).property, hc ⟨X, hX⟩, hq ⟨X, hX⟩⟩

/-- Nested equivalent chunks induce a weak equivalence of `S`-enriched categories on their
bifibrant full subcategories `U° ⊆ U'°`, connecting HTT Definition A.3.4.1 directly to
`EnrichedModel.bifibrantFullSubcategoryInclusion_weakEquivalence` (HTT Remark A.3.4.3). -/
theorem Chunk.bifibrantInclusion_weakEquivalence
    {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S] [ModelCategory S]
    {hS : EnrichedModel.IsExcellentModelCategory S}
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    {hAcomb : IsCombinatorialModelCategory.{w} A}
    {hAenr : letI := isMonoidalModelCategory_of_isExcellent hS; IsEnrichedModelCategory S A}
    {U U' : Chunk S hS A hAcomb hAenr}
    (hsub : U.subcategory ≤ U'.subcategory) (heq : U.Equivalent U') :
    letI := hS.weakEquivalences_isMonoidal
    EnrichedModel.enrichedWeakEquivalences S
      (EnrichedModel.bifibrantFullSubcategoryInclusion S hsub) := by
  let := hS.weakEquivalences_isMonoidal
  let := isMonoidalModelCategory_of_isExcellent hS
  let := hS.allCofibrant (𝟙_ S)
  let M : EnrichedModelTensors S A := hAenr.modelTensors hAenr.tensored.some
  exact EnrichedModel.bifibrantFullSubcategoryInclusion_weakEquivalence S M hsub
    ((equivalentChunks_iff_forall U.subcategory U'.subcategory).1 heq).2
    (fun _ hX ↦ U.isChunk.exists_cofibrantReplacement hX)
    (fun _ hX ↦ U.isChunk.exists_fibrantReplacement hX)

end EmptyFamilyReplacements

end HigherToposTheory.EnrichedModelChunks
