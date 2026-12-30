module

public import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids

import all HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids

/-!
# Exact arbitrary-category characterization of 1-efficient groupoid objects (HTT Example 6.4.3.3)

Follow-up to `HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids` for
[HTT Example 6.4.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663)
(April 9, 2017 edition, printed p. 645, PDF p. 663):

> *If `D` is (the nerve of) an ordinary category, then giving a 1-efficient groupoid object `U_•` of
> `D` is equivalent to giving an object `U_0` of `D` and an equivalence relation `U_1` on `U_0`.*

`OrdinaryEfficientGroupoids.lean` proved that the extraction functor
`oneEfficientGroupoidToRelation D` is unconditionally fully faithful for every small category `D`,
and is an equivalence under a global `[HasPullbacks D]` hypothesis. However, in an arbitrary
ordinary category `D` without pullbacks, a bare `InternalEquivalenceRelation D` need not admit all
higher chain objects `U_n` (as shown in `Examples/EffectiveEquivalenceRelationsComplete.lean` for
finite sets of cardinality `≤ 16`), whereas `[HasPullbacks D]` is stronger than necessary (as shown
for nonempty finite sets, which lack pullbacks of disjoint point inclusions yet represent all chains
of `Bool × Bool ⇉ Bool`).

Following the finite-chain representability characterization formulated by `@Yonoha` in
[Hub #3698 comment 7976896065](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3698#issuecomment-7976896065)
and
[Hub #3698 comment 8030441069](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3698#issuecomment-8030441069)
(whose chain-restriction and gluing pullback lemmas `RelationChainRep.restrict` and
`RelationChainRep.isPullback_restrict` are adapted below to the Book's `InternalEquivalenceRelation`
and `IsNEfficientGroupoid 1` API):

## Main results (zero global `[HasPullbacks D]` hypothesis)

* `RelationChainRep E I` and `HasFiniteChainRepresentations E`: representability of the presheaf
  `W ↦ { a : Fin (n + 1) → (W ⟶ E.obj) // ∀ i j, Related E (a i) (a j) }` for every `n : ℕ`
  (automatic for `n = 0, 1` via `RelationChainRep.zero` and `RelationChainRep.one`, invariant under
  isomorphism via `hasFiniteChainRepresentations_of_iso`, and automatic whenever `[HasPullbacks D]`
  via `hasFiniteChainRepresentations_of_hasPullbacks`).
* `groupoidSimplicialObjectOfChainRep` and `isNEfficientGroupoid_one_of_chainRep`: reverse
  construction producing a 1-efficient groupoid object in `nerve D` from any
  `E : InternalEquivalenceRelation D` satisfying `HasFiniteChainRepresentations E`, proving every
  face square is a pullback directly via `RelationChainRep.isPullback_restrict` with no ambient
  `[HasPullbacks D]` hypothesis.
* `hasFiniteChainRepresentations_of_isNEfficientGroupoid_one` and
  `mem_essImage_oneEfficientGroupoidToRelation_iff`: for every small category `D`, the essential
  image of `oneEfficientGroupoidToRelation D` is **exactly** the class of internal equivalence
  relations satisfying `HasFiniteChainRepresentations`.
* `RepresentableInternalEquivalenceRelation D`, `oneEfficientGroupoidToRepresentableRelation`,
  `oneEfficientGroupoidRepresentableEquivalence`,
  `oneEfficientGroupoidRepresentableNerveComparison`, and
  `isCategoricalEquivalence_oneEfficientGroupoidRepresentableNerveComparison`: unconditional
  1-categorical equivalence and ∞-categorical (nerve) categorical equivalence between 1-efficient
  groupoid objects in `nerve D` and representable internal equivalence relations in `D`, valid for
  *every* small category `D` with zero limit hypotheses.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.EffectiveEquivalenceRelationsComplete

noncomputable section

/-! ### Finite-chain representability for an internal equivalence relation -/

/-- Two parallel morphisms `a b : W ⟶ E.obj` are related in `E` if they factor jointly through
`(E.fst, E.snd) : E.rel ⟶ E.obj × E.obj`. -/
@[expose] def Related {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) {W : D} (a b : W ⟶ E.obj) : Prop :=
  ∃ r : W ⟶ E.rel, r ≫ E.fst = a ∧ r ≫ E.snd = b

/-- Relatedness in `E` is stable under precomposition. -/
theorem related_precomp {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) {V W : D} (f : V ⟶ W) {a b : W ⟶ E.obj}
    (h : Related E a b) : Related E (f ≫ a) (f ≫ b) := by
  obtain ⟨r, h₁, h₂⟩ := h
  exact ⟨f ≫ r, by rw [Category.assoc, h₁], by rw [Category.assoc, h₂]⟩

/-- A representing object in `D` for the presheaf of `I`-indexed tuples of morphisms into `E.obj`
that are pairwise related in `E` (adapted from `@Yonoha` in Hub `#3698#issuecomment-8030441069`). -/
structure RelationChainRep {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) (I : Type) where
  /-- The representing object in `D`. -/
  pt : D
  /-- The universal `I`-indexed family of vertex projections into `E.obj`. -/
  leg : I → (pt ⟶ E.obj)
  /-- Every pair of vertex projections is related in `E`. -/
  rel : ∀ i j : I, Related E (leg i) (leg j)
  /-- The vertex projections are jointly monic. -/
  uniq : ∀ {W : D} (f g : W ⟶ pt), (∀ i : I, f ≫ leg i = g ≫ leg i) → f = g
  /-- Every pairwise-related `I`-tuple lifts along the vertex projections. -/
  existsLift : ∀ {W : D} (a : I → (W ⟶ E.obj)),
    (∀ i j : I, Related E (a i) (a j)) → ∃ f : W ⟶ pt, ∀ i : I, f ≫ leg i = a i

namespace RelationChainRep

/-- Degree `0` is always represented by `E.obj` with `𝟙 E.obj`. -/
@[expose] def zero {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) : RelationChainRep E (Fin 1) where
  pt := E.obj
  leg _ := 𝟙 E.obj
  rel _ _ := (E.isHomEquivalenceRelation.2 E.obj).refl (𝟙 E.obj)
  uniq f g hfg := by simpa using hfg 0
  existsLift a _ := ⟨a 0, fun i ↦ by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp⟩

/-- Degree `1` is always represented by `E.rel` with `(E.fst, E.snd)`. -/
@[expose] def one {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) : RelationChainRep E (Fin 2) where
  pt := E.rel
  leg i := if i = 0 then E.fst else E.snd
  rel i j := by
    fin_cases i <;> fin_cases j
    · exact (E.isHomEquivalenceRelation.2 E.rel).refl E.fst
    · exact ⟨𝟙 E.rel, Category.id_comp _, Category.id_comp _⟩
    · exact (E.isHomEquivalenceRelation.2 E.rel).symm
        ⟨𝟙 E.rel, Category.id_comp _, Category.id_comp _⟩
    · exact (E.isHomEquivalenceRelation.2 E.rel).refl E.snd
  uniq f g hfg :=
    E.isHomEquivalenceRelation.1.right_cancellation f g
      (by simpa using hfg 0) (by simpa using hfg 1)
  existsLift a ha := by
    obtain ⟨r, hr0, hr1⟩ := ha 0 1
    refine ⟨r, fun i ↦ ?_⟩
    fin_cases i
    · exact hr0
    · exact hr1

/-- Transport a chain representation along an isomorphism of internal equivalence relations. -/
@[expose] def ofIso {D : Type u} [Category.{v} D]
    {E F : InternalEquivalenceRelation D} (e : E ≅ F) {I : Type}
    (A : RelationChainRep E I) : RelationChainRep F I where
  pt := A.pt
  leg i := A.leg i ≫ e.hom.objHom
  rel i j := by
    obtain ⟨r, hr₁, hr₂⟩ := A.rel i j
    exact ⟨r ≫ e.hom.relHom,
      by rw [Category.assoc, e.hom.w_fst, ← Category.assoc, hr₁],
      by rw [Category.assoc, e.hom.w_snd, ← Category.assoc, hr₂]⟩
  uniq f g hfg := by
    apply A.uniq
    intro i
    have hi := congrArg (· ≫ e.inv.objHom) (hfg i)
    have hcomp : e.hom.objHom ≫ e.inv.objHom = 𝟙 E.obj :=
      congrArg InternalEquivalenceRelation.Hom.objHom e.hom_inv_id
    simpa only [Category.assoc, hcomp, Category.comp_id] using hi
  existsLift a ha := by
    have ha' : ∀ i j : I, Related E (a i ≫ e.inv.objHom) (a j ≫ e.inv.objHom) := by
      intro i j
      obtain ⟨r, hr₁, hr₂⟩ := ha i j
      exact ⟨r ≫ e.inv.relHom,
        by rw [Category.assoc, e.inv.w_fst, ← Category.assoc, hr₁],
        by rw [Category.assoc, e.inv.w_snd, ← Category.assoc, hr₂]⟩
    obtain ⟨f, hf⟩ := A.existsLift (fun i ↦ a i ≫ e.inv.objHom) ha'
    have hcomp : e.inv.objHom ≫ e.hom.objHom = 𝟙 F.obj :=
      congrArg InternalEquivalenceRelation.Hom.objHom e.inv_hom_id
    refine ⟨f, fun i ↦ ?_⟩
    rw [← Category.assoc, hf i, Category.assoc, hcomp, Category.comp_id]

/-- Reindexing morphism `A.pt ⟶ B.pt` induced by a map of index sets `f : J → I`. -/
def restrict {D : Type u} [Category.{v} D] {E : InternalEquivalenceRelation D}
    {I J : Type} (A : RelationChainRep E I) (B : RelationChainRep E J) (f : J → I) :
    A.pt ⟶ B.pt :=
  Classical.choose (B.existsLift (A.leg ∘ f) (fun i j ↦ A.rel (f i) (f j)))

/-- Reindexing commutes with the vertex projections. -/
@[reassoc]
theorem restrict_leg {D : Type u} [Category.{v} D] {E : InternalEquivalenceRelation D}
    {I J : Type} (A : RelationChainRep E I) (B : RelationChainRep E J) (f : J → I) (j : J) :
    restrict A B f ≫ B.leg j = A.leg (f j) :=
  Classical.choose_spec (B.existsLift (A.leg ∘ f) (fun i j ↦ A.rel (f i) (f j))) j

/-- Reindexing along `id` is the identity morphism. -/
theorem restrict_id {D : Type u} [Category.{v} D] {E : InternalEquivalenceRelation D}
    {I : Type} (A : RelationChainRep E I) : restrict A A id = 𝟙 A.pt := by
  apply A.uniq
  intro i
  simp [restrict_leg]

/-- Reindexing is contravariantly functorial. -/
theorem restrict_comp {D : Type u} [Category.{v} D] {E : InternalEquivalenceRelation D}
    {I J K : Type} (A : RelationChainRep E I) (B : RelationChainRep E J)
    (C : RelationChainRep E K) (f : J → I) (g : K → J) :
    restrict A B f ≫ restrict B C g = restrict A C (f ∘ g) := by
  apply C.uniq
  intro k
  simp [Category.assoc, restrict_leg]

section Glue

variable {D : Type u} [Category.{v} D] {E : InternalEquivalenceRelation D}
variable {I J K : Type} (A : RelationChainRep E I) (B : RelationChainRep E J)
  (C : RelationChainRep E K) (f : I → K) (g : J → K) (i₀ : I) (j₀ : J)
  (hf : Function.Injective f) (hg : Function.Injective g)
  (hfg : f i₀ = g j₀)
  (hcover : ∀ k : K, (∃ i : I, f i = k) ∨ (∃ j : J, g j = k))
  (hoverlap : ∀ i j, f i = g j → i = i₀ ∧ j = j₀)

private def glueTuple {W : D} (a : W ⟶ A.pt) (b : W ⟶ B.pt) (k : K) : W ⟶ E.obj := by
  classical
  exact if h : ∃ i : I, f i = k then a ≫ A.leg (Classical.choose h)
    else b ≫ B.leg (Classical.choose ((hcover k).resolve_left h))

include hf in
private theorem glueTuple_f {W : D} (a : W ⟶ A.pt) (b : W ⟶ B.pt) (i : I) :
    glueTuple A B f g hcover a b (f i) = a ≫ A.leg i := by
  classical
  unfold glueTuple
  have h : ∃ i' : I, f i' = f i := ⟨i, rfl⟩
  rw [dite_eq_left h, hf (Classical.choose_spec h)]

include hg hoverlap in
private theorem glueTuple_g {W : D} (a : W ⟶ A.pt) (b : W ⟶ B.pt)
    (hab : a ≫ A.leg i₀ = b ≫ B.leg j₀) (j : J) :
    glueTuple A B f g hcover a b (g j) = b ≫ B.leg j := by
  classical
  unfold glueTuple
  split
  · rename_i h
    obtain ⟨hi, hj⟩ := hoverlap (Classical.choose h) j (Classical.choose_spec h)
    rw [hi, hj, hab]
  · rename_i h
    have hh := (hcover (g j)).resolve_left h
    rw [hg (Classical.choose_spec hh)]

include hf hg hoverlap in
private theorem glueTuple_related {W : D} (a : W ⟶ A.pt) (b : W ⟶ B.pt)
    (hab : a ≫ A.leg i₀ = b ≫ B.leg j₀) (k l : K) :
    Related E (glueTuple A B f g hcover a b k) (glueTuple A B f g hcover a b l) := by
  rcases hcover k with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases hcover l with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · rw [glueTuple_f A B f g hf hcover a b, glueTuple_f A B f g hf hcover a b]
    exact related_precomp E a (A.rel i i')
  · rw [glueTuple_f A B f g hf hcover a b,
      glueTuple_g A B f g i₀ j₀ hg hcover hoverlap a b hab]
    apply (E.isHomEquivalenceRelation.2 W).trans (related_precomp E a (A.rel i i₀))
    rw [hab]
    exact related_precomp E b (B.rel j₀ j')
  · rw [glueTuple_g A B f g i₀ j₀ hg hcover hoverlap a b hab,
      glueTuple_f A B f g hf hcover a b]
    apply (E.isHomEquivalenceRelation.2 W).trans (related_precomp E b (B.rel j j₀))
    rw [← hab]
    exact related_precomp E a (A.rel i₀ i')
  · rw [glueTuple_g A B f g i₀ j₀ hg hcover hoverlap a b hab,
      glueTuple_g A B f g i₀ j₀ hg hcover hoverlap a b hab]
    exact related_precomp E b (B.rel j j')

include hf hg hfg hcover hoverlap in
/-- **Gluing pullback theorem (no ambient `[HasPullbacks D]`):** whenever two injective maps
`f : I → K`, `g : J → K` cover `K` with singleton overlap `f i₀ = g j₀`, the corresponding
restriction square of chain representations is a pullback in `D`. -/
theorem isPullback_restrict :
    IsPullback (restrict C A f) (restrict C B g) (A.leg i₀) (B.leg j₀) := by
  have hc : restrict C A f ≫ A.leg i₀ = restrict C B g ≫ B.leg j₀ := by
    simp [restrict_leg, hfg]
  let lift (q : PullbackCone (A.leg i₀) (B.leg j₀)) : q.pt ⟶ C.pt :=
    Classical.choose (C.existsLift (glueTuple A B f g hcover q.fst q.snd)
      (glueTuple_related A B f g i₀ j₀ hf hg hcover hoverlap q.fst q.snd q.condition))
  have hlift (q : PullbackCone (A.leg i₀) (B.leg j₀)) (k : K) :
      lift q ≫ C.leg k = glueTuple A B f g hcover q.fst q.snd k :=
    Classical.choose_spec (C.existsLift (glueTuple A B f g hcover q.fst q.snd)
      (glueTuple_related A B f g i₀ j₀ hf hg hcover hoverlap q.fst q.snd q.condition)) k
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hc lift ?_ ?_ ?_)
  · intro q
    apply A.uniq
    intro i
    rw [Category.assoc, restrict_leg, hlift, glueTuple_f A B f g hf hcover]
  · intro q
    apply B.uniq
    intro j
    rw [Category.assoc, restrict_leg, hlift,
      glueTuple_g A B f g i₀ j₀ hg hcover hoverlap _ _ q.condition]
  · intro q m hm₁ hm₂
    apply C.uniq
    intro k
    rcases hcover k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hlift, glueTuple_f A B f g hf hcover, ← hm₁, Category.assoc, restrict_leg]
    · rw [hlift, glueTuple_g A B f g i₀ j₀ hg hcover hoverlap _ _ q.condition,
        ← hm₂, Category.assoc, restrict_leg]

end Glue

end RelationChainRep

/-- Per-relation representability condition: for every finite ordinal `[n]`, the presheaf of
`(n + 1)`-tuples of pairwise `E`-related morphisms into `E.obj` is representable in `D`. -/
@[expose] def HasFiniteChainRepresentations {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) : Prop :=
  ∀ n : ℕ, Nonempty (RelationChainRep E (Fin (n + 1)))

/-- Degrees `0` and `1` are always represented by `E.obj` and `E.rel`, so
`HasFiniteChainRepresentations E` reduces to degrees `n ≥ 2`. -/
theorem hasFiniteChainRepresentations_iff_ge_two {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) :
    HasFiniteChainRepresentations E ↔
      ∀ n : ℕ, 2 ≤ n → Nonempty (RelationChainRep E (Fin (n + 1))) := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    match n with
    | 0 => exact ⟨RelationChainRep.zero E⟩
    | 1 => exact ⟨RelationChainRep.one E⟩
    | n + 2 => exact h (n + 2) (by omega)

/-- `HasFiniteChainRepresentations` is invariant under isomorphism of internal equivalence
relations. -/
theorem hasFiniteChainRepresentations_of_iso {D : Type u} [Category.{v} D]
    {E F : InternalEquivalenceRelation D} (e : E ≅ F)
    (hE : HasFiniteChainRepresentations E) : HasFiniteChainRepresentations F :=
  fun n ↦ ⟨(Classical.choice (hE n)).ofIso e⟩

/-- Every internal equivalence relation in a category with pullbacks satisfies
`HasFiniteChainRepresentations`. -/
theorem hasFiniteChainRepresentations_of_hasPullbacks {D : Type u} [Category.{v} D]
    [HasPullbacks D] (E : InternalEquivalenceRelation D) :
    HasFiniteChainRepresentations E := fun n ↦
  let h := iteratedRel_universal E n
  ⟨{ pt := iteratedRelObj E n
     leg := iteratedRelProj E n
     rel := h.1
     uniq := fun f g hfg ↦ h.2.1 f g hfg
     existsLift := fun a ha ↦ h.2.2 a ha }⟩

/-! ### Reverse construction without `[HasPullbacks D]` -/

/-- Normalized family of finite chain representations for `E`, choosing the literal `E.obj` at
degree `0` and `E.rel` at degree `1`. -/
@[expose] def canonicalChainRep {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) (hE : HasFiniteChainRepresentations E)
    (n : ℕ) : RelationChainRep E (Fin (n + 1)) :=
  match n with
  | 0 => RelationChainRep.zero E
  | 1 => RelationChainRep.one E
  | n + 2 => Classical.choice (hE (n + 2))

/-- **HTT Example 6.4.3.3 (reverse construction without `[HasPullbacks D]`):** constructs the
simplicial object in `D` associated to any internal equivalence relation `E` satisfying
`HasFiniteChainRepresentations E`, with literal degree `0` equal to `E.obj` and literal degree `1`
equal to `E.rel`. -/
@[expose] def groupoidSimplicialObjectOfChainRep {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) (hE : HasFiniteChainRepresentations E) :
    SimplicialObject D where
  obj n := (canonicalChainRep E hE n.unop.len).pt
  map {m n} θ :=
    RelationChainRep.restrict (canonicalChainRep E hE m.unop.len)
      (canonicalChainRep E hE n.unop.len) θ.unop.toOrderHom
  map_id n := RelationChainRep.restrict_id (canonicalChainRep E hE n.unop.len)
  map_comp f g :=
    (RelationChainRep.restrict_comp _ _ _ f.unop.toOrderHom g.unop.toOrderHom).symm

/-- Structure maps of `groupoidSimplicialObjectOfChainRep` commute with vertex projections. -/
theorem groupoidSimplicialObjectOfChainRep_map_leg {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) (hE : HasFiniteChainRepresentations E)
    {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    (groupoidSimplicialObjectOfChainRep E hE).map θ.op ≫ (canonicalChainRep E hE n).leg i =
      (canonicalChainRep E hE m).leg (θ.toOrderHom i) :=
  RelationChainRep.restrict_leg _ _ _ i

/-- The `d₁` face map of `groupoidSimplicialObjectOfChainRep E hE` is literally `E.fst`. -/
theorem groupoidSimplicialObjectOfChainRep_δ_one {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) (hE : HasFiniteChainRepresentations E) :
    (groupoidSimplicialObjectOfChainRep E hE).δ (1 : Fin 2) = E.fst := by
  have h := groupoidSimplicialObjectOfChainRep_map_leg E hE (SimplexCategory.δ (1 : Fin 2)) 0
  change (groupoidSimplicialObjectOfChainRep E hE).δ (1 : Fin 2) ≫ 𝟙 E.obj = E.fst at h
  exact (Category.comp_id _).symm.trans h

/-- The `d₀` face map of `groupoidSimplicialObjectOfChainRep E hE` is literally `E.snd`. -/
theorem groupoidSimplicialObjectOfChainRep_δ_zero {D : Type u} [Category.{v} D]
    (E : InternalEquivalenceRelation D) (hE : HasFiniteChainRepresentations E) :
    (groupoidSimplicialObjectOfChainRep E hE).δ (0 : Fin 2) = E.snd := by
  have h := groupoidSimplicialObjectOfChainRep_map_leg E hE (SimplexCategory.δ (0 : Fin 2)) 0
  change (groupoidSimplicialObjectOfChainRep E hE).δ (0 : Fin 2) ≫ 𝟙 E.obj = E.snd at h
  exact (Category.comp_id _).symm.trans h

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 6.4.3.3 (sufficiency without `[HasPullbacks D]`):** for any small category `D`
and any `E : InternalEquivalenceRelation D` satisfying `HasFiniteChainRepresentations E`,
`groupoidSimplicialObjectOfChainRep E hE` is a 1-efficient groupoid object of `nerve D`. -/
theorem isNEfficientGroupoid_one_of_chainRep {D : Type u} [SmallCategory D]
    (E : InternalEquivalenceRelation D) (hE : HasFiniteChainRepresentations E) :
    IsNEfficientGroupoid 1
      (ordinarySimplicialObjectToNerve (groupoidSimplicialObjectOfChainRep E hE)) := by
  let X := groupoidSimplicialObjectOfChainRep E hE
  refine ⟨?_, ?_⟩
  · intro n S T s hUnion hInter
    rw [isLimitDiagram_faceSquareDiagram_nerve_iff]
    have hs : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
    have ht : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
    have hS : S.Nonempty := ⟨s, hs⟩
    have hT : T.Nonempty := ⟨s, ht⟩
    have hs0 : ({s} : Finset (Fin (n + 1))).Nonempty := Finset.singleton_nonempty s
    have hU : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨s, Finset.mem_univ s⟩
    let fS := faceSubHom.{u} (Finset.subset_univ S) hS hU
    let fT := faceSubHom.{u} (Finset.subset_univ T) hT hU
    let gS := faceSubHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS
    let gT := faceSubHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT
    have hUcard : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by simp
    have hS0card : ({s} : Finset (Fin (n + 1))).card - 1 = 0 := by simp
    have hfS_eval (j : Fin ((S.card - 1) + 1)) :
        (fS.toOrderHom j).val = ((faceHom.{u} S hS).toOrderHom j).val := by
      have hcomp := congrArg (fun k : ⦋S.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
        (faceSubHom_comp_faceHom.{u} (Finset.subset_univ S) hS hU)
      rw [faceHom_univ] at hcomp
      exact (eqToHom_simplex_toOrderHom_val hUcard (fS.toOrderHom j)).symm.trans hcomp
    have hfT_eval (j : Fin ((T.card - 1) + 1)) :
        (fT.toOrderHom j).val = ((faceHom.{u} T hT).toOrderHom j).val := by
      have hcomp := congrArg (fun k : ⦋T.card - 1⦌ ⟶ ⦋n⦌ ↦ (k.toOrderHom j).val)
        (faceSubHom_comp_faceHom.{u} (Finset.subset_univ T) hT hU)
      rw [faceHom_univ] at hcomp
      exact (eqToHom_simplex_toOrderHom_val hUcard (fT.toOrderHom j)).symm.trans hcomp
    have hgS_eval : (faceHom.{u} S hS).toOrderHom (gS.toOrderHom ⟨0, by omega⟩) = s := by
      have hcomp := congrArg
        (fun k : ⦋({s} : Finset (Fin (n + 1))).card - 1⦌ ⟶ ⦋n⦌ ↦ k.toOrderHom ⟨0, by omega⟩)
        (faceSubHom_comp_faceHom.{u} (Finset.singleton_subset_iff.2 hs) hs0 hS)
      rw [faceHom_singleton] at hcomp
      exact hcomp
    have hgT_eval : (faceHom.{u} T hT).toOrderHom (gT.toOrderHom ⟨0, by omega⟩) = s := by
      have hcomp := congrArg
        (fun k : ⦋({s} : Finset (Fin (n + 1))).card - 1⦌ ⟶ ⦋n⦌ ↦ k.toOrderHom ⟨0, by omega⟩)
        (faceSubHom_comp_faceHom.{u} (Finset.singleton_subset_iff.2 ht) hs0 hT)
      rw [faceHom_singleton] at hcomp
      exact hcomp
    let i₀ : Fin ((S.card - 1) + 1) := gS.toOrderHom ⟨0, by omega⟩
    let j₀ : Fin ((T.card - 1) + 1) := gT.toOrderHom ⟨0, by omega⟩
    have hfS_inj : Function.Injective fS.toOrderHom := by
      intro a b hab
      apply (strictMono_faceHom.{u} S hS).injective
      apply Fin.ext
      rw [← hfS_eval a, ← hfS_eval b, hab]
    have hfT_inj : Function.Injective fT.toOrderHom := by
      intro a b hab
      apply (strictMono_faceHom.{u} T hT).injective
      apply Fin.ext
      rw [← hfT_eval a, ← hfT_eval b, hab]
    have hfg : fS.toOrderHom i₀ = fT.toOrderHom j₀ := by
      apply Fin.ext
      rw [hfS_eval i₀, hfT_eval j₀, hgS_eval, hgT_eval]
    have hcover : ∀ k : Fin (((Finset.univ : Finset (Fin (n + 1))).card - 1) + 1),
        (∃ i, fS.toOrderHom i = k) ∨ (∃ j, fT.toOrderHom j = k) := by
      intro k
      let k' : Fin (n + 1) := ⟨k.val, by omega⟩
      have hk : k' ∈ S ∪ T := hUnion.symm ▸ Finset.mem_univ k'
      rcases Finset.mem_union.1 hk with hkS | hkT
      · obtain ⟨i, hi⟩ := (range_faceHom.{u} S hS).symm.subset hkS
        exact Or.inl ⟨i, Fin.ext (by rw [hfS_eval i, hi])⟩
      · obtain ⟨j, hj⟩ := (range_faceHom.{u} T hT).symm.subset hkT
        exact Or.inr ⟨j, Fin.ext (by rw [hfT_eval j, hj])⟩
    have hoverlap : ∀ i j, fS.toOrderHom i = fT.toOrderHom j → i = i₀ ∧ j = j₀ := by
      intro i j hij
      have hval : (faceHom.{u} S hS).toOrderHom i = (faceHom.{u} T hT).toOrderHom j :=
        Fin.ext (by rw [← hfS_eval i, ← hfT_eval j, hij])
      have hmemS : (faceHom.{u} S hS).toOrderHom i ∈ S :=
        (range_faceHom.{u} S hS).subset ⟨i, rfl⟩
      have hmemT : (faceHom.{u} S hS).toOrderHom i ∈ T :=
        hval ▸ (range_faceHom.{u} T hT).subset ⟨j, rfl⟩
      have hEqS : (faceHom.{u} S hS).toOrderHom i = s :=
        Finset.mem_singleton.1 (hInter ▸ Finset.mem_inter.2 ⟨hmemS, hmemT⟩)
      exact ⟨(strictMono_faceHom.{u} S hS).injective (hEqS.trans hgS_eval.symm),
        (strictMono_faceHom.{u} T hT).injective (hval.symm.trans (hEqS.trans hgT_eval.symm))⟩
    have hPB := RelationChainRep.isPullback_restrict
      (canonicalChainRep E hE (S.card - 1))
      (canonicalChainRep E hE (T.card - 1))
      (canonicalChainRep E hE ((Finset.univ : Finset (Fin (n + 1))).card - 1))
      fS.toOrderHom fT.toOrderHom i₀ j₀ hfS_inj hfT_inj hfg hcover hoverlap
    let e0 : (canonicalChainRep E hE (({s} : Finset (Fin (n + 1))).card - 1)).pt ≅ E.obj :=
      eqToIso (congrArg (fun k ↦ (canonicalChainRep E hE k).pt) hS0card)
    have he0_leg : (canonicalChainRep E hE (({s} : Finset (Fin (n + 1))).card - 1)).leg
        ⟨0, by omega⟩ = e0.hom := by
      have hsub : ∀ (m : ℕ) (hm : m = 0) (k : Fin (m + 1)),
          (canonicalChainRep E hE m).leg k =
            (eqToIso (congrArg (fun t ↦ (canonicalChainRep E hE t).pt) hm)).hom := by
        rintro _ rfl k
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        rfl
      exact hsub _ hS0card ⟨0, by omega⟩
    exact hPB.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e0.symm
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
      (by
        simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
        apply (CategoryTheory.cancel_mono e0.hom).1
        rw [Category.assoc, e0.inv_hom_id, Category.comp_id, ← he0_leg]
        exact (groupoidSimplicialObjectOfChainRep_map_leg E hE gS ⟨0, by omega⟩).symm)
      (by
        simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
        apply (CategoryTheory.cancel_mono e0.hom).1
        rw [Category.assoc, e0.inv_hom_id, Category.comp_id, ← he0_leg]
        exact (groupoidSimplicialObjectOfChainRep_map_leg E hE gT ⟨0, by omega⟩).symm)
  · have h1 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    rw [h1, isTruncatedObject_groupoidPairVertex_nerve_iff]
    rw [groupoidSimplicialObjectOfChainRep_δ_one, groupoidSimplicialObjectOfChainRep_δ_zero]
    exact E.isHomEquivalenceRelation.1

/-! ### Necessity and exact essential-image characterization without `[HasPullbacks D]` -/

/-- **HTT Example 6.4.3.3 (necessity without `[HasPullbacks D]`):** the internal equivalence
relation extracted from any 1-efficient groupoid object `X` in `nerve D` satisfies
`HasFiniteChainRepresentations`, witnessed by the simplicial objects `X _⦋n⦌` and their vertex
projections. -/
theorem hasFiniteChainRepresentations_of_isNEfficientGroupoid_one {D : Type u} [SmallCategory D]
    (X : SimplicialObject D)
    (h : IsNEfficientGroupoid 1 (ordinarySimplicialObjectToNerve X)) :
    HasFiniteChainRepresentations ((oneEfficientGroupoidToRelation D).obj ⟨X, h⟩) := by
  intro n
  have hUniv := oneEfficientGroupoid_vertexProj_universal X h n
  have hRelX := (isHomEquivalenceRelation_of_isNEfficientGroupoid_one X h).2 (X _⦋n⦌)
  refine ⟨{
    pt := X _⦋n⦌
    leg := vertexProj X n
    rel := fun i j ↦ by
      rcases le_total i j with hij | hji
      · let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun t : Fin 2 ↦ if t = 0 then i else j, by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
        refine ⟨X.map e.op, ?_, ?_⟩
        · change X.map e.op ≫ X.δ (1 : Fin 2) = vertexProj X n i
          rw [show X.δ (1 : Fin 2) = vertexProj X 1 0 by
            dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
            map_comp_vertexProj]; rfl
        · change X.map e.op ≫ X.δ (0 : Fin 2) = vertexProj X n j
          rw [show X.δ (0 : Fin 2) = vertexProj X 1 1 by
            dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
            map_comp_vertexProj]; rfl
      · let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun t : Fin 2 ↦ if t = 0 then j else i, by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
        exact hRelX.symm ⟨X.map e.op,
          by rw [show X.δ (1 : Fin 2) = vertexProj X 1 0 by
              dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
              map_comp_vertexProj]; rfl,
          by rw [show X.δ (0 : Fin 2) = vertexProj X 1 1 by
              dsimp only [vertexProj, SimplicialObject.δ]; congr 2; decide,
              map_comp_vertexProj]; rfl⟩
    uniq := fun f g hfg ↦ hUniv.1 f g hfg
    existsLift := fun a ha ↦ hUniv.2 a ha }⟩

/-- **HTT Example 6.4.3.3 (exact essential image in an arbitrary small category `D`):** an
`InternalEquivalenceRelation D` lies in the essential image of `oneEfficientGroupoidToRelation D`
if and only if it satisfies `HasFiniteChainRepresentations`. -/
theorem mem_essImage_oneEfficientGroupoidToRelation_iff {D : Type u} [SmallCategory D]
    (E : InternalEquivalenceRelation D) :
    (oneEfficientGroupoidToRelation D).essImage E ↔ HasFiniteChainRepresentations E := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact hasFiniteChainRepresentations_of_iso e
      (hasFiniteChainRepresentations_of_isNEfficientGroupoid_one X.obj X.property)
  · intro hE
    refine ⟨⟨groupoidSimplicialObjectOfChainRep E hE,
      isNEfficientGroupoid_one_of_chainRep E hE⟩, ⟨?_⟩⟩
    exact
      { hom :=
          { objHom := 𝟙 E.obj
            relHom := 𝟙 E.rel
            w_fst := (Category.id_comp E.fst).trans ((Category.comp_id E.fst).symm.trans
              (congrArg (· ≫ 𝟙 E.obj) (groupoidSimplicialObjectOfChainRep_δ_one E hE).symm))
            w_snd := (Category.id_comp E.snd).trans ((Category.comp_id E.snd).symm.trans
              (congrArg (· ≫ 𝟙 E.obj) (groupoidSimplicialObjectOfChainRep_δ_zero E hE).symm)) }
        inv :=
          { objHom := 𝟙 E.obj
            relHom := 𝟙 E.rel
            w_fst := (congrArg (𝟙 E.rel ≫ ·) (groupoidSimplicialObjectOfChainRep_δ_one E hE)).trans
              ((Category.id_comp E.fst).trans (Category.comp_id E.fst).symm)
            w_snd := (congrArg (𝟙 E.rel ≫ ·) (groupoidSimplicialObjectOfChainRep_δ_zero E hE)).trans
              ((Category.id_comp E.snd).trans (Category.comp_id E.snd).symm) }
        hom_inv_id := InternalEquivalenceRelation.Hom.ext (Category.id_comp _)
        inv_hom_id := InternalEquivalenceRelation.Hom.ext (Category.id_comp _) }

/-! ### Exact arbitrary-category equivalences (1-categorical and ∞-categorical) -/

/-- The property on `InternalEquivalenceRelation D` selecting relations whose finite chains are
representable in `D`. -/
@[expose] def representableRelationProperty (D : Type u) [Category.{v} D] :
    ObjectProperty (InternalEquivalenceRelation D) :=
  fun E ↦ HasFiniteChainRepresentations E

/-- The full subcategory of `InternalEquivalenceRelation D` spanned by internal equivalence
relations with representable finite chains. -/
abbrev RepresentableInternalEquivalenceRelation (D : Type u) [Category.{v} D] :=
  (representableRelationProperty D).FullSubcategory

/-- Functor from 1-efficient groupoid objects in `D` to representable internal equivalence relations
in `D` (valid for *every* small category `D` with zero limit hypotheses). -/
def oneEfficientGroupoidToRepresentableRelation (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidObjectProperty D).FullSubcategory ⥤
      RepresentableInternalEquivalenceRelation D where
  obj X :=
    ⟨(oneEfficientGroupoidToRelation D).obj X,
      hasFiniteChainRepresentations_of_isNEfficientGroupoid_one X.obj X.property⟩
  map f := ObjectProperty.homMk ((oneEfficientGroupoidToRelation D).map f)
  map_id _ := InducedCategory.hom_ext (InternalEquivalenceRelation.Hom.ext rfl)
  map_comp _ _ := InducedCategory.hom_ext (InternalEquivalenceRelation.Hom.ext rfl)

/-- `oneEfficientGroupoidToRepresentableRelation D` is unconditionally fully faithful. -/
def oneEfficientGroupoidToRepresentableRelation_fullyFaithful (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidToRepresentableRelation D).FullyFaithful where
  preimage f := (oneEfficientGroupoidToRelation_fullyFaithful D).preimage f.hom
  map_preimage f :=
    InducedCategory.hom_ext ((oneEfficientGroupoidToRelation_fullyFaithful D).map_preimage f.hom)
  preimage_map f := (oneEfficientGroupoidToRelation_fullyFaithful D).preimage_map f

/-- **HTT Example 6.4.3.3 (arbitrary-category equivalence, zero `[HasPullbacks D]`):**
for *every* small category `D`, `oneEfficientGroupoidToRepresentableRelation D` is an equivalence
of categories. -/
instance oneEfficientGroupoidToRepresentableRelation_isEquivalence (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidToRepresentableRelation D).IsEquivalence := by
  have : (oneEfficientGroupoidToRepresentableRelation D).Full :=
    (oneEfficientGroupoidToRepresentableRelation_fullyFaithful D).full
  have : (oneEfficientGroupoidToRepresentableRelation D).Faithful :=
    (oneEfficientGroupoidToRepresentableRelation_fullyFaithful D).faithful
  have : (oneEfficientGroupoidToRepresentableRelation D).EssSurj := by
    refine ⟨fun E ↦ ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := (mem_essImage_oneEfficientGroupoidToRelation_iff E.obj).2 E.property
    exact ⟨X, ⟨ObjectProperty.isoMk _ e⟩⟩
  exact Functor.IsEquivalence.mk

/-- **HTT Example 6.4.3.3 (bundled arbitrary-category equivalence of categories):**
equivalence between 1-efficient groupoid objects in `D` and representable internal equivalence
relations in `D`, with zero limit assumptions on `D`. -/
def oneEfficientGroupoidRepresentableEquivalence (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidObjectProperty D).FullSubcategory ≌
      RepresentableInternalEquivalenceRelation D :=
  (oneEfficientGroupoidToRepresentableRelation D).asEquivalence

/-- **HTT Example 6.4.3.3 (∞-categorical / nerve comparison map without `[HasPullbacks D]`):**
maps the full subcomplex of 1-efficient groupoid objects in `simplicialObjectCategory (nerve D)` to
`nerve (RepresentableInternalEquivalenceRelation D)`. -/
def oneEfficientGroupoidRepresentableNerveComparison (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidSubcomplex D : SSet.{u}) ⟶
      nerve (RepresentableInternalEquivalenceRelation D) :=
  (oneEfficientGroupoidSubcomplexIso D).inv ≫
    nerveMap (oneEfficientGroupoidToRepresentableRelation D)

/-- **HTT Example 6.4.3.3 (arbitrary-category categorical equivalence on nerves):**
for *every* small category `D` (zero limit assumptions), the ∞-category of 1-efficient groupoid
objects in `nerve D` is categorically equivalent to the nerve of the category of representable
internal equivalence relations in `D`. -/
theorem isCategoricalEquivalence_oneEfficientGroupoidRepresentableNerveComparison
    (D : Type u) [SmallCategory D] :
    SimplicialMap.IsCategoricalEquivalence
      (oneEfficientGroupoidRepresentableNerveComparison D) := by
  dsimp only [oneEfficientGroupoidRepresentableNerveComparison]
  exact SimplicialMap.IsCategoricalEquivalence.comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
    (isCategoricalEquivalence_nerveMap_of_isEquivalence
      (oneEfficientGroupoidToRepresentableRelation D))

end

end HigherToposTheory.EffectiveEquivalenceRelationsComplete
