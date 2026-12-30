module

public import HigherToposTheory.Chapter3.EnrichedModel.ChunkReplacement

/-!
# The path category of a chunk

[HTT Notation A.3.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904),
April 9, 2017, printed p. 886, over an arbitrary monoidal base `V` with pullbacks and
binary products.

For a full subcategory `U` of a `V`-enriched ordinary category `A` with a model
structure, `ChunkPaths U` is the `V`-enriched category whose objects are the
fibrations `φ : X → B × C` with `X, B, C ∈ U°` and both components weak equivalences.
Its mapping object from `φ` to `φ'` is the object of maps of diagrams
`B ← X → C` to `B' ← X' → C'`: the limit of `Map(X, X')`, `Map(B, B')`, `Map(C, C')`
over `Map(X, B')` and `Map(X, C')`. The functors `π, π' : P(U) → U°` take the two
endpoints. The section `τ` is built from the enriched functorial factorization of
A.3.4.1(a) for two-element families, applied to the diagonal.

The small model `smallModel V B` of an enriched category `B` with a small set of objects
keeps all original mapping objects and has its objects in the universe of `V`'s
morphisms, so that it is an object of `Cat_S`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

universe w u a b d

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Small models -/

section SmallModel

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]
variable (B : Type a) [EnrichedCategory V B] [Small.{w} B]

/-- The enrichment of the shrunk object type, with the original mapping objects. -/
instance shrinkEnrichment : EnrichedCategory V (Shrink.{w} B) where
  Hom X Y := (equivShrink B).symm X ⟶[V] (equivShrink B).symm Y
  id X := eId V ((equivShrink B).symm X)
  comp X Y Z := eComp V ((equivShrink B).symm X) ((equivShrink B).symm Y) ((equivShrink B).symm Z)
  id_comp X Y := e_id_comp V ((equivShrink B).symm X) ((equivShrink B).symm Y)
  comp_id X Y := e_comp_id V ((equivShrink B).symm X) ((equivShrink B).symm Y)
  assoc W X Y Z := e_assoc V ((equivShrink B).symm W) ((equivShrink B).symm X)
    ((equivShrink B).symm Y) ((equivShrink B).symm Z)

/-- An enriched category with a small set of objects, as an object of `Cat_V`. It has
the original mapping objects. -/
abbrev smallModel : EnrichedCat.{w, u, w} V := EnrichedCat.of V (Shrink.{w} B)

/-- The original object of an object of the small model. -/
abbrev originalObject (X : smallModel V B) : B := (equivShrink B).symm X

/-- The comparison with the original enriched category, the identity on mapping objects. -/
def toOriginal : EnrichedFunctor V (smallModel V B) B where
  obj := originalObject V B
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp V (originalObject V B X) (originalObject V B Y) (originalObject V B Z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V (originalObject V B X) (originalObject V B Y) (originalObject V B Z)
    simp

variable {V B} {D : Type b} [EnrichedCategory V D]

/-- Transport an enriched hom map to equal target objects. -/
abbrev transportHom (F : EnrichedFunctor V B D) {X Y : B}
    {x y : D} (hx : F.obj X = x) (hy : F.obj Y = y) : (X ⟶[V] Y) ⟶ (x ⟶[V] y) :=
  F.map X Y ≫ eqToHom (by rw [hx, hy])

omit [Small.{w} B] in
theorem transportHom_id (F : EnrichedFunctor V B D) {X : B}
    {x : D} (hx : F.obj X = x) :
    eId V X ≫ transportHom F hx hx = eId V x := by
  subst x
  simp [F.map_id]

omit [Small.{w} B] in
theorem transportHom_comp (F : EnrichedFunctor V B D) {X Y Z : B}
    {x y z : D} (hx : F.obj X = x) (hy : F.obj Y = y) (hz : F.obj Z = z) :
    eComp V X Y Z ≫ transportHom F hx hz =
      (transportHom F hx hy ⊗ₘ transportHom F hy hz) ≫ eComp V x y z := by
  subst x y z
  simpa only [transportHom, eqToHom_refl, Category.comp_id] using F.map_comp X Y Z

omit [Small.{w} B] in
theorem transportHom_functorComp {E : Type d} [EnrichedCategory V E]
    (F : EnrichedFunctor V B D) (G : EnrichedFunctor V D E)
    {X Y : B} {p q : D} {x y : E}
    (hp : F.obj X = p) (hq : F.obj Y = q) (hx : G.obj p = x) (hy : G.obj q = y) :
    transportHom F hp hq ≫ transportHom G hx hy =
      transportHom (F.comp V G) ((congrArg G.obj hp).trans hx)
        ((congrArg G.obj hq).trans hy) := by
  subst p q x y
  simp [transportHom, EnrichedFunctor.comp]

variable [Small.{w} D]

/-- Transport an enriched functor to the small models. -/
def smallMap (F : EnrichedFunctor V B D) : smallModel V B ⟶ smallModel V D where
  obj X := equivShrink D (F.obj (originalObject V B X))
  map _ _ := transportHom F ((equivShrink D).symm_apply_apply _).symm
    ((equivShrink D).symm_apply_apply _).symm
  map_id _ := transportHom_id F _
  map_comp _ _ _ := transportHom_comp F _ _ _

attribute [local instance] enrichedCategory

omit [Small.{w} B] [Small.{w} D] in
/-- Composition in `Cat_V` is composition of enriched functors. -/
theorem enrichedCat_comp_eq {C D' E : EnrichedCat.{w, u, w} V} (f : C ⟶ D') (g : D' ⟶ E) :
    f ≫ g = EnrichedFunctor.comp V f g := rfl

omit [Small.{w} B] [Small.{w} D] in
theorem enrichedFunctor_comp_assoc {E : Type d} {E' : Type*} [EnrichedCategory V E]
    [EnrichedCategory V E'] (F : EnrichedFunctor V B D) (G : EnrichedFunctor V D E)
    (H : EnrichedFunctor V E E') : (F.comp V G).comp V H = F.comp V (G.comp V H) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    change ((F.map x y ≫ G.map _ _) ≫ H.map _ _) ≫ 𝟙 _ = F.map x y ≫ G.map _ _ ≫ H.map _ _
    rw [Category.comp_id, Category.assoc])

theorem smallMap_toOriginal (F : EnrichedFunctor V B D) :
    (smallMap F).comp V (toOriginal V D) = (toOriginal V B).comp V F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (equivShrink D).symm_apply_apply _) (fun x y ↦ ?_)
  change (_ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _ ≫ _
  rw [Category.comp_id, Category.id_comp]
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

theorem smallMap_comp {E : Type d} [EnrichedCategory V E] [Small.{w} E]
    (F : EnrichedFunctor V B D) (G : EnrichedFunctor V D E) :
    smallMap F ≫ smallMap G = smallMap (F.comp V G) := by
  refine EnrichedFunctor.ext _
    (fun X ↦ congrArg (fun x ↦ equivShrink E (G.obj x))
      ((equivShrink D).symm_apply_apply (F.obj (originalObject V B X)))) (fun X Y ↦ ?_)
  let hp := ((equivShrink D).symm_apply_apply (F.obj (originalObject V B X))).symm
  let hq := ((equivShrink D).symm_apply_apply (F.obj (originalObject V B Y))).symm
  let hx := ((equivShrink E).symm_apply_apply
    (G.obj (originalObject V D ((smallMap F).obj X)))).symm
  let hy := ((equivShrink E).symm_apply_apply
    (G.obj (originalObject V D ((smallMap F).obj Y)))).symm
  change (transportHom F hp hq ≫ transportHom G hx hy) ≫ eqToHom _ = _
  rw [transportHom_functorComp]
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _ ≫ eqToHom _
  rw [Category.assoc, eqToHom_trans]

theorem smallMap_id : smallMap (EnrichedFunctor.id V B) = 𝟙 (smallModel V B) := by
  refine EnrichedFunctor.ext _ (fun X ↦ (equivShrink B).apply_symm_apply X) (fun X Y ↦ ?_)
  change (𝟙 _ ≫ eqToHom _) ≫ eqToHom _ = 𝟙 _
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- Present an enriched functor to `D` as a morphism of `Cat_V` to the small model. -/
def shrinkTarget {C : EnrichedCat.{w, u, w} V} (F : EnrichedFunctor V C D) :
    C ⟶ smallModel V D where
  obj x := equivShrink D (F.obj x)
  map _ _ := transportHom F ((equivShrink D).symm_apply_apply _).symm
    ((equivShrink D).symm_apply_apply _).symm
  map_id _ := transportHom_id F _
  map_comp _ _ _ := transportHom_comp F _ _ _

@[simp]
theorem shrinkTarget_toOriginal {C : EnrichedCat.{w, u, w} V} (F : EnrichedFunctor V C D) :
    (shrinkTarget F).comp V (toOriginal V D) = F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (equivShrink D).symm_apply_apply _) (fun x y ↦ ?_)
  change (_ ≫ 𝟙 _) ≫ eqToHom _ = _
  rw [Category.comp_id]
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

@[simp]
theorem toOriginal_shrinkTarget {C : EnrichedCat.{w, u, w} V} (F : C ⟶ smallModel V D) :
    shrinkTarget (F.comp V (toOriginal V D)) = F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (equivShrink D).apply_symm_apply _) (fun x y ↦ ?_)
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Category.assoc]
  change ((F.map x y ≫ 𝟙 _) ≫ _) = _
  rw [Category.comp_id, eqToHom_trans, eqToHom_refl]
  exact Category.comp_id _

@[simp]
theorem shrinkTarget_comp_smallMap {C : EnrichedCat.{w, u, w} V} {E : Type d}
    [EnrichedCategory V E] [Small.{w} E]
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E) :
    shrinkTarget F ≫ smallMap G = shrinkTarget (F.comp V G) := by
  apply_fun fun f : C ⟶ smallModel V E ↦ f.comp V (toOriginal V E) using
    Function.LeftInverse.injective toOriginal_shrinkTarget
  dsimp only
  rw [enrichedCat_comp_eq, enrichedFunctor_comp_assoc]
  change (shrinkTarget F).comp V ((smallMap G).comp V (toOriginal V E)) =
    (shrinkTarget (F.comp V G)).comp V (toOriginal V E)
  rw [shrinkTarget_toOriginal, smallMap_toOriginal, ← enrichedFunctor_comp_assoc,
    shrinkTarget_toOriginal]

end SmallModel

/-! ### Spans and their objects of maps -/

section Spans

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

section Axioms

variable {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory V A]
  {ι : Type b} {H : ι → ι → V} (o : ι → A) (p : ∀ X Y, H X Y ⟶ (o X ⟶[V] o Y))

include p in
/-- Associativity of a composition that is compatible with a projection to `A`. -/
theorem proj_assoc (c : ∀ X Y Z, H X Y ⊗ H Y Z ⟶ H X Z)
    (hc : ∀ X Y Z, c X Y Z ≫ p X Z = (p X Y ⊗ₘ p Y Z) ≫ eComp V _ _ _) (W X Y Z : ι) :
    ((α_ _ _ _).inv ≫ c W X Y ▷ H Y Z ≫ c W Y Z) ≫ p W Z =
      (H W X ◁ c X Y Z ≫ c W X Z) ≫ p W Z := by
  simp only [Category.assoc, hc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hc, Category.id_comp,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hc, Category.id_comp]
  have h₁ : ((p W X ⊗ₘ p X Y) ≫ eComp V _ _ _) ⊗ₘ p Y Z =
      ((p W X ⊗ₘ p X Y) ⊗ₘ p Y Z) ≫ (eComp V _ _ _ ▷ _) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : p W X ⊗ₘ ((p X Y ⊗ₘ p Y Z) ≫ eComp V _ _ _) =
      (p W X ⊗ₘ (p X Y ⊗ₘ p Y Z)) ≫ (_ ◁ eComp V _ _ _) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₁, h₂, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc, e_assoc]

include p in
theorem proj_id_comp (c : ∀ X Y Z, H X Y ⊗ H Y Z ⟶ H X Z) (i : ∀ X, 𝟙_ V ⟶ H X X)
    (hc : ∀ X Y Z, c X Y Z ≫ p X Z = (p X Y ⊗ₘ p Y Z) ≫ eComp V _ _ _)
    (hi : ∀ X, i X ≫ p X X = eId V (o X)) (X Y : ι) :
    ((λ_ _).inv ≫ i X ▷ H X Y ≫ c X X Y) ≫ p X Y = 𝟙 _ ≫ p X Y := by
  simp only [Category.assoc, hc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hi, Category.id_comp, tensorHom_def',
    Category.assoc,
    ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

include p in
theorem proj_comp_id (c : ∀ X Y Z, H X Y ⊗ H Y Z ⟶ H X Z) (i : ∀ X, 𝟙_ V ⟶ H X X)
    (hc : ∀ X Y Z, c X Y Z ≫ p X Z = (p X Y ⊗ₘ p Y Z) ≫ eComp V _ _ _)
    (hi : ∀ X, i X ≫ p X X = eId V (o X)) (X Y : ι) :
    ((ρ_ _).inv ≫ H X Y ◁ i Y ≫ c X Y Y) ≫ p X Y = 𝟙 _ ≫ p X Y := by
  simp only [Category.assoc, hc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hi, Category.id_comp, tensorHom_def,
    Category.assoc,
    ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem eId_eHomWhiskerLeft {X Y : A} (f : X ⟶ Y) :
    eId V X ≫ eHomWhiskerLeft V X f = eHomEquiv V f := by
  have e := eHomEquiv_comp V (𝟙 X) f
  rw [Category.id_comp, eHomEquiv_id, tensorHom_def, Category.assoc, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc] at e
  exact e.symm

@[reassoc (attr := simp)]
theorem eId_eHomWhiskerRight {X Y : A} (f : X ⟶ Y) :
    eId V Y ≫ eHomWhiskerRight V f Y = eHomEquiv V f := by
  have e := eHomEquiv_comp V f (𝟙 Y)
  rw [Category.comp_id, eHomEquiv_id, tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc] at e
  exact e.symm

/-- Composition of naturality squares. -/
theorem compose_naturality {K L : V} {X Y Z X' Y' Z' : A}
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z')
    (a : K ⟶ (X ⟶[V] Y)) (b : L ⟶ (Y ⟶[V] Z))
    (a' : K ⟶ (X' ⟶[V] Y')) (b' : L ⟶ (Y' ⟶[V] Z'))
    (ha : a ≫ eHomWhiskerLeft V X g = a' ≫ eHomWhiskerRight V f Y')
    (hb : b ≫ eHomWhiskerLeft V Y k = b' ≫ eHomWhiskerRight V g Z') :
    (a ⊗ₘ b) ≫ eComp V X Y Z ≫ eHomWhiskerLeft V X k =
      (a' ⊗ₘ b') ≫ eComp V X' Y' Z' ≫ eHomWhiskerRight V f Z' := by
  have hm :
      (𝟙 _ ⊗ₘ eHomWhiskerRight V g Z') ≫ eComp V X Y Z' =
        (eHomWhiskerLeft V X g ⊗ₘ 𝟙 _) ≫ eComp V X Y' Z' := by
    rw [id_tensorHom, tensorHom_id, EnrichedFunctorCategory.eComp_middle]
  rw [eComp_eHomWhiskerLeft, eComp_eHomWhiskerRight, ← id_tensorHom,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id, hb, ← Category.comp_id a,
    ← tensorHom_comp_tensorHom_assoc, hm, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, ha]

end Axioms

variable [HasPullbacks V] [HasBinaryProducts V]

/-- Two arrows `B ← X → C` of `A` out of a common apex. -/
structure ChunkSpan (A : Type a) [Category.{w} A] where
  /-- The apex `X`. -/
  apex : A
  /-- The left endpoint `B`. -/
  left : A
  /-- The right endpoint `C`. -/
  right : A
  /-- The left leg. -/
  l : apex ⟶ left
  /-- The right leg. -/
  r : apex ⟶ right

namespace ChunkSpan

variable {V} {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory V A]

variable (V) in
/-- The two composites `Map(X, X') → Map(X, B')` and `Map(X, X') → Map(X, C')`. -/
def post (X Y : ChunkSpan A) :
    (X.apex ⟶[V] Y.apex) ⟶ (X.apex ⟶[V] Y.left) ⨯ (X.apex ⟶[V] Y.right) :=
  prod.lift (eHomWhiskerLeft V X.apex Y.l) (eHomWhiskerLeft V X.apex Y.r)

variable (V) in
/-- The composites `Map(B, B') → Map(X, B')` and `Map(C, C') → Map(X, C')`. -/
def pre (X Y : ChunkSpan A) :
    (X.left ⟶[V] Y.left) ⨯ (X.right ⟶[V] Y.right) ⟶
      (X.apex ⟶[V] Y.left) ⨯ (X.apex ⟶[V] Y.right) :=
  prod.map (eHomWhiskerRight V X.l Y.left) (eHomWhiskerRight V X.r Y.right)

variable (V) in
/-- The object of maps of diagrams from `B ← X → C` to `B' ← X' → C'`. -/
abbrev Hom (X Y : ChunkSpan A) : V := pullback (post V X Y) (pre V X Y)

variable (V) in
/-- The apex component of a map of spans. -/
abbrev apexMap (X Y : ChunkSpan A) : Hom V X Y ⟶ (X.apex ⟶[V] Y.apex) := pullback.fst _ _

variable (V) in
/-- The left component of a map of spans. -/
abbrev leftMap (X Y : ChunkSpan A) : Hom V X Y ⟶ (X.left ⟶[V] Y.left) :=
  pullback.snd _ _ ≫ prod.fst

variable (V) in
/-- The right component of a map of spans. -/
abbrev rightMap (X Y : ChunkSpan A) : Hom V X Y ⟶ (X.right ⟶[V] Y.right) :=
  pullback.snd _ _ ≫ prod.snd

@[reassoc]
theorem comm_left (X Y : ChunkSpan A) :
    apexMap V X Y ≫ eHomWhiskerLeft V X.apex Y.l =
      leftMap V X Y ≫ eHomWhiskerRight V X.l Y.left := by
  have h₁ : eHomWhiskerLeft V X.apex Y.l = post V X Y ≫ prod.fst := by simp [post]
  have h₂ : prod.fst ≫ eHomWhiskerRight V X.l Y.left = pre V X Y ≫ prod.fst := by
    simp [pre]
  rw [h₁, Category.assoc, h₂]
  exact pullback.condition_assoc _

@[reassoc]
theorem comm_right (X Y : ChunkSpan A) :
    apexMap V X Y ≫ eHomWhiskerLeft V X.apex Y.r =
      rightMap V X Y ≫ eHomWhiskerRight V X.r Y.right := by
  have h₁ : eHomWhiskerLeft V X.apex Y.r = post V X Y ≫ prod.snd := by simp [post]
  have h₂ : prod.snd ≫ eHomWhiskerRight V X.r Y.right = pre V X Y ≫ prod.snd := by
    simp [pre]
  rw [h₁, Category.assoc, h₂]
  exact pullback.condition_assoc _

theorem hom_ext {K : V} {X Y : ChunkSpan A} {f g : K ⟶ Hom V X Y}
    (ha : f ≫ apexMap V X Y = g ≫ apexMap V X Y)
    (hl : f ≫ leftMap V X Y = g ≫ leftMap V X Y)
    (hr : f ≫ rightMap V X Y = g ≫ rightMap V X Y) : f = g := by
  apply pullback.hom_ext ha
  apply prod.hom_ext <;> simpa only [Category.assoc]

/-- Assemble the three components of a parametrized map of spans. -/
def homLift {K : V} {X Y : ChunkSpan A}
    (a : K ⟶ (X.apex ⟶[V] Y.apex)) (l : K ⟶ (X.left ⟶[V] Y.left))
    (r : K ⟶ (X.right ⟶[V] Y.right))
    (hl : a ≫ eHomWhiskerLeft V X.apex Y.l = l ≫ eHomWhiskerRight V X.l Y.left)
    (hr : a ≫ eHomWhiskerLeft V X.apex Y.r = r ≫ eHomWhiskerRight V X.r Y.right) :
    K ⟶ Hom V X Y :=
  pullback.lift a (prod.lift l r) (by apply prod.hom_ext <;> simp [post, pre, hl, hr])

@[reassoc (attr := simp)]
theorem homLift_apex {K : V} {X Y : ChunkSpan A} (a : K ⟶ (X.apex ⟶[V] Y.apex))
    (l : K ⟶ (X.left ⟶[V] Y.left)) (r : K ⟶ (X.right ⟶[V] Y.right)) (hl hr) :
    homLift a l r hl hr ≫ apexMap V X Y = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem homLift_left {K : V} {X Y : ChunkSpan A} (a : K ⟶ (X.apex ⟶[V] Y.apex))
    (l : K ⟶ (X.left ⟶[V] Y.left)) (r : K ⟶ (X.right ⟶[V] Y.right)) (hl hr) :
    homLift a l r hl hr ≫ leftMap V X Y = l := by simp [homLift]

@[reassoc (attr := simp)]
theorem homLift_right {K : V} {X Y : ChunkSpan A} (a : K ⟶ (X.apex ⟶[V] Y.apex))
    (l : K ⟶ (X.left ⟶[V] Y.left)) (r : K ⟶ (X.right ⟶[V] Y.right)) (hl hr) :
    homLift a l r hl hr ≫ rightMap V X Y = r := by simp [homLift]

end ChunkSpan

variable {V} {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory V A]

namespace ChunkSpan

variable (V) in
/-- The identity map of spans. -/
def id (X : ChunkSpan A) : 𝟙_ V ⟶ Hom V X X :=
  homLift (eId V X.apex) (eId V X.left) (eId V X.right) (by simp) (by simp)

variable (V) in
/-- Composition of maps of spans, by composition of the three components. -/
def comp (X Y Z : ChunkSpan A) : Hom V X Y ⊗ Hom V Y Z ⟶ Hom V X Z :=
  homLift ((apexMap V X Y ⊗ₘ apexMap V Y Z) ≫ eComp V _ _ _)
    ((leftMap V X Y ⊗ₘ leftMap V Y Z) ≫ eComp V _ _ _)
    ((rightMap V X Y ⊗ₘ rightMap V Y Z) ≫ eComp V _ _ _)
    (by simpa only [Category.assoc] using
      compose_naturality V X.l Y.l Z.l _ _ _ _ (comm_left X Y) (comm_left Y Z))
    (by simpa only [Category.assoc] using
      compose_naturality V X.r Y.r Z.r _ _ _ _ (comm_right X Y) (comm_right Y Z))

@[reassoc (attr := simp)]
theorem comp_apex (X Y Z : ChunkSpan A) :
    comp V X Y Z ≫ apexMap V X Z = (apexMap V X Y ⊗ₘ apexMap V Y Z) ≫ eComp V _ _ _ :=
  homLift_apex ..

@[reassoc (attr := simp)]
theorem comp_left (X Y Z : ChunkSpan A) :
    comp V X Y Z ≫ leftMap V X Z = (leftMap V X Y ⊗ₘ leftMap V Y Z) ≫ eComp V _ _ _ :=
  homLift_left ..

@[reassoc (attr := simp)]
theorem comp_right (X Y Z : ChunkSpan A) :
    comp V X Y Z ≫ rightMap V X Z = (rightMap V X Y ⊗ₘ rightMap V Y Z) ≫ eComp V _ _ _ :=
  homLift_right ..

@[reassoc (attr := simp)]
theorem id_apex (X : ChunkSpan A) : id V X ≫ apexMap V X X = eId V X.apex := homLift_apex ..

@[reassoc (attr := simp)]
theorem id_left (X : ChunkSpan A) : id V X ≫ leftMap V X X = eId V X.left := homLift_left ..

@[reassoc (attr := simp)]
theorem id_right (X : ChunkSpan A) : id V X ≫ rightMap V X X = eId V X.right :=
  homLift_right ..

end ChunkSpan

/-- Spans of `A`, as a `V`-enriched category with the objects of maps of diagrams. -/
@[nolint unusedArguments]
abbrev ChunkSpans (V : Type u) [Category.{w} V] [MonoidalCategory V] (A : Type a)
    [Category.{w} A] [EnrichedOrdinaryCategory V A] := ChunkSpan A

open ChunkSpan in
instance : EnrichedCategory V (ChunkSpans V A) where
  Hom X Y := Hom V (A := A) X Y
  id X := id V (A := A) X
  comp X Y Z := comp V (A := A) X Y Z
  id_comp X Y := by
    apply hom_ext
    · exact proj_id_comp V ChunkSpan.apex (apexMap V) (comp V) (id V) comp_apex id_apex X Y
    · exact proj_id_comp V ChunkSpan.left (leftMap V) (comp V) (id V) comp_left id_left X Y
    · exact proj_id_comp V ChunkSpan.right (rightMap V) (comp V) (id V) comp_right id_right X Y
  comp_id X Y := by
    apply hom_ext
    · exact proj_comp_id V ChunkSpan.apex (apexMap V) (comp V) (id V) comp_apex id_apex X Y
    · exact proj_comp_id V ChunkSpan.left (leftMap V) (comp V) (id V) comp_left id_left X Y
    · exact proj_comp_id V ChunkSpan.right (rightMap V) (comp V) (id V) comp_right id_right X Y
  assoc W X Y Z := by
    apply hom_ext
    · exact proj_assoc V ChunkSpan.apex (apexMap V) (comp V) comp_apex W X Y Z
    · exact proj_assoc V ChunkSpan.left (leftMap V) (comp V) comp_left W X Y Z
    · exact proj_assoc V ChunkSpan.right (rightMap V) (comp V) comp_right W X Y Z

end Spans

/-! ### The path category `P(U)` of Notation A.3.4.7 -/

section Paths

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasPullbacks V] [HasBinaryProducts V]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]

/-- HTT Notation A.3.4.7 (i): the span is a fibration `X → B × C` between objects of `U°`
whose two components are weak equivalences. -/
def ChunkSpan.IsPath (U : ObjectProperty A) (X : ChunkSpan A) : Prop :=
  bifibrantPart U X.apex ∧ bifibrantPart U X.left ∧ bifibrantPart U X.right ∧
    WeakEquivalence X.l ∧ WeakEquivalence X.r ∧ Fibration (prod.lift X.l X.r)

variable (V) in
/-- **HTT Notation A.3.4.7.** The `V`-enriched category `P(U)` of fibrations
`φ : X → B × C` with `X, B, C ∈ U°` whose components are weak equivalences, with the
objects of maps of diagrams `B ← X → C` as mapping objects. -/
abbrev ChunkPaths (U : ObjectProperty A) := {X : ChunkSpans V A // ChunkSpan.IsPath U X}

variable {U : ObjectProperty A}

instance : EnrichedCategory V (ChunkPaths V U) where
  Hom X Y := X.val ⟶[V] Y.val
  id X := eId V X.val
  comp X Y Z := eComp V X.val Y.val Z.val
  id_comp X Y := e_id_comp V X.val Y.val
  comp_id X Y := e_comp_id V X.val Y.val
  assoc W X Y Z := e_assoc V W.val X.val Y.val Z.val


section
variable (X Y Z : ChunkPaths V U)

@[reassoc (attr := simp)]
theorem ChunkPaths.eComp_apexMap : eComp V X Y Z ≫ ChunkSpan.apexMap V X.val Z.val =
    (ChunkSpan.apexMap V X.val Y.val ⊗ₘ ChunkSpan.apexMap V Y.val Z.val) ≫ eComp V _ _ _ :=
  ChunkSpan.comp_apex _ _ _

@[reassoc (attr := simp)]
theorem ChunkPaths.eComp_leftMap : eComp V X Y Z ≫ ChunkSpan.leftMap V X.val Z.val =
    (ChunkSpan.leftMap V X.val Y.val ⊗ₘ ChunkSpan.leftMap V Y.val Z.val) ≫ eComp V _ _ _ :=
  ChunkSpan.comp_left _ _ _

@[reassoc (attr := simp)]
theorem ChunkPaths.eComp_rightMap : eComp V X Y Z ≫ ChunkSpan.rightMap V X.val Z.val =
    (ChunkSpan.rightMap V X.val Y.val ⊗ₘ ChunkSpan.rightMap V Y.val Z.val) ≫ eComp V _ _ _ :=
  ChunkSpan.comp_right _ _ _

@[reassoc (attr := simp)]
theorem ChunkPaths.eId_apexMap : eId V X ≫ ChunkSpan.apexMap V X.val X.val = eId V X.val.apex :=
  ChunkSpan.id_apex _

@[reassoc (attr := simp)]
theorem ChunkPaths.eId_leftMap : eId V X ≫ ChunkSpan.leftMap V X.val X.val = eId V X.val.left :=
  ChunkSpan.id_left _

@[reassoc (attr := simp)]
theorem ChunkPaths.eId_rightMap :
    eId V X ≫ ChunkSpan.rightMap V X.val X.val = eId V X.val.right :=
  ChunkSpan.id_right _

end

/-- The left endpoint of an object of `P(U)`, as an object of `U°`. -/
abbrev ChunkPaths.leftObj (X : ChunkPaths V U) : (bifibrantPart U).FullSubcategory :=
  ⟨X.val.left, X.property.2.1⟩

/-- The right endpoint of an object of `P(U)`, as an object of `U°`. -/
abbrev ChunkPaths.rightObj (X : ChunkPaths V U) : (bifibrantPart U).FullSubcategory :=
  ⟨X.val.right, X.property.2.2.1⟩

variable (V U) in
/-- The functor `π : P(U) → U°` of Notation A.3.4.7, `π(φ : X → B × C) = B`. -/
def pathLeft : EnrichedFunctor V (ChunkPaths V U) (bifibrantPart U).FullSubcategory where
  obj := ChunkPaths.leftObj
  map X Y := ChunkSpan.leftMap V X.val Y.val
  map_id X := ChunkSpan.id_left X.val
  map_comp X Y Z := ChunkSpan.comp_left X.val Y.val Z.val

variable (V U) in
/-- The functor `π' : P(U) → U°` of Notation A.3.4.7, `π'(φ : X → B × C) = C`. -/
def pathRight : EnrichedFunctor V (ChunkPaths V U) (bifibrantPart U).FullSubcategory where
  obj := ChunkPaths.rightObj
  map X Y := ChunkSpan.rightMap V X.val Y.val
  map_id X := ChunkSpan.id_right X.val
  map_comp X Y Z := ChunkSpan.comp_right X.val Y.val Z.val

instance [Small.{w} U.FullSubcategory] : Small.{w} (bifibrantPart U).FullSubcategory :=
  small_of_injective (f := fun X : (bifibrantPart U).FullSubcategory ↦
    (⟨X.obj, X.property.1⟩ : U.FullSubcategory))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg (·.obj) e))

instance [Small.{w} U.FullSubcategory] : Small.{w} (ChunkPaths V U) := by
  let Code := Σ X Y Z : U.FullSubcategory, (X.obj ⟶ Y.obj) × (X.obj ⟶ Z.obj)
  let encode (X : ChunkPaths V U) : Code :=
    ⟨⟨X.val.apex, X.property.1.1⟩, ⟨X.val.left, X.property.2.1.1⟩,
      ⟨X.val.right, X.property.2.2.1.1⟩, X.val.l, X.val.r⟩
  apply small_of_injective (f := encode)
  rintro ⟨⟨X, Y, Z, l, r⟩, hX⟩ ⟨⟨X', Y', Z', l', r'⟩, hX'⟩ e
  obtain ⟨h₁, e⟩ := Sigma.mk.inj_iff.mp e
  cases h₁
  obtain ⟨h₂, e⟩ := Sigma.mk.inj_iff.mp (eq_of_heq e)
  cases h₂
  obtain ⟨h₃, e⟩ := Sigma.mk.inj_iff.mp (eq_of_heq e)
  cases h₃
  obtain ⟨h₄, h₅⟩ := Prod.ext_iff.mp (eq_of_heq e)
  subst h₄ h₅
  rfl

end Paths

/-! ### The section `τ` -/

section Section

open EnrichedChunk
open scoped EnrichedChunk

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasLimitsOfSize.{0, 0} V]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory V A]

/-- The legs of an enriched functorial factorization are enriched natural. -/
theorem leg_naturality {J : Type} [SmallCategory J] {P : ObjectProperty A}
    {F G : EnrichedFunctor V (Families P J) A} (α : Leg V F G) (D E : Families P J) :
    F.map D E ≫ eHomWhiskerLeft V (F.obj D) (α.component V E) =
      G.map D E ≫ eHomWhiskerRight V (α.component V D) (G.obj E) := by
  have h := α.naturality D E
  have hD : eHomEquiv V (α.component V D) = α.app D := (eHomEquiv V).apply_symm_apply _
  have hE : eHomEquiv V (α.component V E) = α.app E := (eHomEquiv V).apply_symm_apply _
  have h₂ := congrArg (fun t ↦ (λ_ (D ⟶[V] E)).inv ≫ t) h
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom] at h₂
  erw [Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc,
    leftUnitor_inv_comp_tensorHom_assoc] at h₂
  simp only [eHomWhiskerLeft, eHomWhiskerRight, hD, hE]
  exact h₂

variable (V) in
/-- The constant family at an object of `U°`, with the identity on mapping objects. -/
def constFamily (U : ObjectProperty A) [ModelCategory A] (J : Type) [SmallCategory J] :
    EnrichedFunctor V (bifibrantPart U).FullSubcategory (Families U J) where
  obj x := ⟨(Functor.const J).obj x.obj, fun _ ↦ x.property.1⟩
  map x y := end_.lift (fun _ ↦ 𝟙 (x.obj ⟶[V] y.obj)) (fun i j f ↦ by simp)
  map_id x := by
    apply end_.hom_ext
    intro j
    change _ = Enriched.FunctorCategory.enrichedId V _ ≫ _
    simp only [Category.assoc, end_.lift_π, Enriched.FunctorCategory.enrichedId_π]
    exact Category.comp_id (eId V x.obj)
  map_comp x y z := by
    apply end_.hom_ext
    intro j
    simp only [Category.assoc]
    erw [Enriched.FunctorCategory.enrichedComp_π]
    simp only [end_.lift_π, tensorHom_comp_tensorHom_assoc]
    exact (Category.comp_id (eComp V x.obj y.obj z.obj)).trans
      (by erw [tensorHom_id, id_whiskerRight, Category.id_comp]; rfl)

@[reassoc (attr := simp)]
theorem constFamily_map_π (U : ObjectProperty A) [ModelCategory A] (J : Type) [SmallCategory J]
    (x y : (bifibrantPart U).FullSubcategory) (j : J) :
    (constFamily V U J).map x y ≫ (EnrichedChunk.evaluation V U j).map _ _ = 𝟙 _ := by
  dsimp only [constFamily, EnrichedChunk.evaluation]
  exact end_.lift_π _ _ j

end Section

/-! ### The section `τ` from the enriched factorization of the diagonal -/

section PathSection

open EnrichedChunk
open scoped EnrichedChunk

variable {A : Type a} [Category.{w} A]

/-- The product indexed by `Fin 2` is the binary product. -/
def piFinTwoIso [HasFiniteProducts A] (f : Fin 2 → A) : ∏ᶜ f ≅ f 0 ⨯ f 1 where
  hom := prod.lift (Pi.π f 0) (Pi.π f 1)
  inv := Pi.lift (Fin.cases (motive := fun i ↦ f 0 ⨯ f 1 ⟶ f i) prod.fst
    (Fin.cases (motive := fun i ↦ f 0 ⨯ f 1 ⟶ f i.succ) prod.snd (fun i ↦ i.elim0)))
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    fin_cases i
    · simp
    · simp only [Category.assoc, Category.id_comp]
      erw [Pi.lift_comp_π]
      exact prod.lift_snd (Pi.π f 0) (Pi.π f 1)
  inv_hom_id := by
    apply prod.hom_ext
    · simp
    · simp only [Category.assoc, prod.lift_snd, Category.id_comp]
      exact (Pi.lift_comp_π _ _).trans rfl

theorem prod_lift_eq_pi_lift [HasFiniteProducts A] {M : A} (f : Fin 2 → A)
    (g : ∀ i, M ⟶ f i) : prod.lift (g 0) (g 1) = Pi.lift g ≫ (piFinTwoIso f).hom := by
  apply prod.hom_ext <;> simp [piFinTwoIso]

variable [ModelCategory A]

/-- A fibration to a product indexed by `Fin 2` is a fibration to the binary product. -/
theorem fibration_prod_lift_of_pi {M : A} (f : Fin 2 → A) (g : ∀ i, M ⟶ f i)
    (h : fibrations A (Pi.lift g)) : Fibration (prod.lift (g 0) (g 1)) := by
  rw [fibration_iff, prod_lift_eq_pi_lift]
  exact MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ _)

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasLimitsOfSize.{0, 0} V]
  [EnrichedOrdinaryCategory V A] {U : ObjectProperty A}

/-- The apex of the factorization of the diagonal of `x`. -/
abbrev sectionApex (K : FanFactorization V U 2) (x : (bifibrantPart U).FullSubcategory) : A :=
  K.middle.obj ((constFamily V U (FanShape 2)).obj x)

/-- The two legs of the factorization of the diagonal of `x`. -/
abbrev sectionLeg (K : FanFactorization V U 2) (x : (bifibrantPart U).FullSubcategory)
    (i : Fin 2) : sectionApex K x ⟶ x.obj :=
  (K.right i).component V ((constFamily V U (FanShape 2)).obj x)

theorem isPath_section (K : FanFactorization V U 2) (x : (bifibrantPart U).FullSubcategory) :
    ChunkSpan.IsPath U ⟨sectionApex K x, x.obj, x.obj, sectionLeg K x 0, sectionLeg K x 1⟩ := by
  let D := (constFamily V U (FanShape 2)).obj x
  have : IsCofibrant x.obj := x.property.2.1
  have : IsFibrant x.obj := x.property.2.2
  have : IsCofibrant ((EnrichedChunk.evaluation V U WithInitial.star).obj D) := x.property.2.1
  have hj : trivialCofibrations A (K.left.component V D) := K.trivialCofibration D
  have : Cofibration (K.left.component V D) := (cofibration_iff _).2 hj.1
  have : WeakEquivalence (K.left.component V D) := (weakEquivalence_iff _).2 hj.2
  have : Fibration (prod.lift (sectionLeg K x 0) (sectionLeg K x 1)) :=
    fibration_prod_lift_of_pi (fun _ ↦ x.obj) (fun i ↦ sectionLeg K x i) (K.fibration D)
  have : IsFibrant (x.obj ⨯ x.obj) :=
    isFibrant_of_fibration (prod.fst : x.obj ⨯ x.obj ⟶ x.obj)
  have hw (i : Fin 2) : WeakEquivalence (sectionLeg K x i) := by
    have h := K.factors D i
    have h' : K.left.component V D ≫ sectionLeg K x i = 𝟙 x.obj := h
    have : WeakEquivalence (𝟙 x.obj) := (weakEquivalence_iff _).2 (MorphismProperty.id_mem _ _)
    exact weakEquivalence_of_precomp_of_fac h'
  refine ⟨⟨K.middle_mem D, isCofibrant_of_cofibration (K.left.component V D), ?_⟩, x.property,
    x.property, hw 0, hw 1, inferInstance⟩
  exact isFibrant_of_fibration (prod.lift (sectionLeg K x 0) (sectionLeg K x 1))

variable [HasPullbacks V] [HasBinaryProducts V]

/-- The object `τ(x)` of `P(U)`. -/
abbrev sectionObj (K : FanFactorization V U 2) (x : (bifibrantPart U).FullSubcategory) :
    ChunkPaths V U :=
  ⟨⟨sectionApex K x, x.obj, x.obj, sectionLeg K x 0, sectionLeg K x 1⟩, isPath_section K x⟩

omit [HasPullbacks V] [HasBinaryProducts V] in
theorem section_naturality (K : FanFactorization V U 2) (x y : (bifibrantPart U).FullSubcategory)
    (i : Fin 2) :
    ((constFamily V U (FanShape 2)).map x y ≫ K.middle.map _ _) ≫
        eHomWhiskerLeft V (sectionApex K x) (sectionLeg K y i) =
      𝟙 (x.obj ⟶[V] y.obj) ≫ eHomWhiskerRight V (sectionLeg K x i) y.obj := by
  rw [Category.assoc, leg_naturality, constFamily_map_π_assoc]
  exact (Category.id_comp _).symm

variable (V U) in
/-- **The section `τ : U° → P(U)` of Notation A.3.4.7.** It carries `x ∈ U°` to the
fibration `x̃ → x × x` of the chosen enriched functorial factorization (A.3.4.1(a))
of the diagonal, a trivial cofibration `x → x̃` followed by a fibration. -/
def pathSection (K : FanFactorization V U 2) :
    EnrichedFunctor V (bifibrantPart U).FullSubcategory (ChunkPaths V U) where
  obj := sectionObj K
  map x y := ChunkSpan.homLift ((constFamily V U (FanShape 2)).map x y ≫ K.middle.map _ _)
    (𝟙 _) (𝟙 _) (section_naturality K x y 0) (section_naturality K x y 1)
  map_id x := by
    apply ChunkSpan.hom_ext
    · rw [ChunkPaths.eId_apexMap, Category.assoc, ChunkSpan.homLift_apex, ← Category.assoc,
        (constFamily V U (FanShape 2)).map_id, K.middle.map_id]
    · rw [ChunkPaths.eId_leftMap, Category.assoc, ChunkSpan.homLift_left]
      exact Category.comp_id _
    · rw [ChunkPaths.eId_rightMap, Category.assoc, ChunkSpan.homLift_right]
      exact Category.comp_id _
  map_comp x y z := by
    apply ChunkSpan.hom_ext
    · rw [Category.assoc, Category.assoc, ChunkPaths.eComp_apexMap, ChunkSpan.homLift_apex,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.homLift_apex, ChunkSpan.homLift_apex,
        ← Category.assoc, (constFamily V U (FanShape 2)).map_comp, Category.assoc,
        K.middle.map_comp, ← tensorHom_comp_tensorHom_assoc]
    · rw [Category.assoc, Category.assoc, ChunkPaths.eComp_leftMap, ChunkSpan.homLift_left,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.homLift_left, ChunkSpan.homLift_left,
        Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      rfl
    · rw [Category.assoc, Category.assoc, ChunkPaths.eComp_rightMap, ChunkSpan.homLift_right,
        tensorHom_comp_tensorHom_assoc, ChunkSpan.homLift_right, ChunkSpan.homLift_right,
        Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      rfl

theorem pathSection_comp_pathLeft (K : FanFactorization V U 2) :
    (pathSection V U K).comp V (pathLeft V U) = EnrichedFunctor.id V _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    rw [eqToHom_refl, Category.comp_id]
    exact ChunkSpan.homLift_left (V := V) _ _ _ (section_naturality K x y 0)
      (section_naturality K x y 1))

theorem pathSection_comp_pathRight (K : FanFactorization V U 2) :
    (pathSection V U K).comp V (pathRight V U) = EnrichedFunctor.id V _ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
    rw [eqToHom_refl, Category.comp_id]
    exact ChunkSpan.homLift_right (V := V) _ _ _ (section_naturality K x y 0)
      (section_naturality K x y 1))

end PathSection

end

end HigherToposTheory.EnrichedModel
