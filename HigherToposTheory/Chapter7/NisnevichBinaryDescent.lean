module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Binary descent with a nonmonic leg of a distinguished square

For a pullback square with legs `j : U ⟶ X` and `p : V ⟶ X`, suppose
`j` is monic. The diagonal of the actual self-overlap `V ×[X] V`
and its pullback to `U` form the family on which separatedness is tested.
Compatibility on `U ×[X] V` then implies the full binary matching
condition, even for a nonmonic `p`. The resulting bijection with
pairs of compatible sections is expressed by the actual pullback cone
for a presheaf of types.

This categorical prerequisite applies towards the Nisnevich distinguished
square argument for [HTT Remark 7.2.4.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767)
(April 2017, printed p. 749). Its separatedness and gluing hypotheses are
stated for the two actual covering families. Adapted from @Yonoha's
[verified handoff on Hub #3771](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3771#issuecomment-7976993217).
-/

@[expose] public section

namespace HigherToposTheory.NisnevichBinaryDescent

open CategoryTheory CategoryTheory.Limits Opposite
universe v u w
variable {C : Type u} [Category.{v} C] [HasPullbacks C] {U V X : C}
  (j : U ⟶ X) (p : V ⟶ X) (F : Cᵒᵖ ⥤ Type w)

/-- Restriction of a section of the presheaf along the specified morphism. -/
def restrict {X Y : C} (f : X ⟶ Y) (a : F.obj (op Y)) : F.obj (op X) := F.map f.op a

omit [HasPullbacks C] in
theorem restrict_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a : F.obj (op Z)) :
    restrict F f (restrict F g a) = restrict F (f ≫ g) a := by
  simp [restrict]

omit [HasPullbacks C] in
@[simp] theorem restrict_id {T : C} (a : F.obj (op T)) : restrict F (𝟙 T) a = a := by
  simp [restrict]

/-- The overlap of the two original covering legs. -/
noncomputable abbrev W := pullback j p
/-- The self-overlap of the second leg. -/
noncomputable abbrev R := pullback p p
noncomputable abbrev r₁ : R p ⟶ V := pullback.fst p p
noncomputable abbrev r₂ : R p ⟶ V := pullback.snd p p
/-- The actual diagonal into the self-overlap. -/
noncomputable abbrev δ : V ⟶ R p := pullback.lift (𝟙 V) (𝟙 V) (by simp)
/-- The part of the self-overlap lying over the first leg. -/
noncomputable abbrev S := pullback j (r₁ p ≫ p)
noncomputable abbrev sU : S j p ⟶ U := pullback.fst _ _
noncomputable abbrev sR : S j p ⟶ R p := pullback.snd _ _

/-- Joint separatedness for the actual diagonal V→V×ₓV and its U-part. -/
def DiagonalSeparated : Prop := ∀ a b : F.obj (op (R p)),
  restrict F (δ p) a = restrict F (δ p) b →
  restrict F (sR j p) a = restrict F (sR j p) b → a = b

/-- A compatible pair of sections agrees across the full self-overlap of
the second leg whenever the stated diagonal and overlap family separates. -/
theorem self_overlap (sep : DiagonalSeparated j p F)
    {u : F.obj (op U)} {v : F.obj (op V)}
    (matchUV : restrict F (pullback.fst j p) u = restrict F (pullback.snd j p) v) :
    restrict F (r₁ p) v = restrict F (r₂ p) v := by
  have h₁ : sU j p ≫ j = (sR j p ≫ r₁ p) ≫ p :=
    by rw [Category.assoc]; exact pullback.condition
  have h₂ : sU j p ≫ j = (sR j p ≫ r₂ p) ≫ p := by
    rw [h₁, Category.assoc, Category.assoc, pullback.condition]
  let k₁ : S j p ⟶ W j p := pullback.lift _ _ h₁
  let k₂ : S j p ⟶ W j p := pullback.lift _ _ h₂
  apply sep
  · simp [restrict_comp, δ, r₁, r₂]
  · have eq₁ := congrArg (restrict F k₁) matchUV
    have eq₂ := congrArg (restrict F k₂) matchUV
    simp only [restrict_comp] at eq₁ eq₂ ⊢
    have e₁ : restrict F (sU j p) u = restrict F (sR j p ≫ r₁ p) v := by
      simpa only [k₁, pullback.lift_fst, pullback.lift_snd] using eq₁
    have e₂ : restrict F (sU j p) u = restrict F (sR j p ≫ r₂ p) v := by
      simpa only [k₂, pullback.lift_fst, pullback.lift_snd] using eq₂
    exact e₁.symm.trans e₂

/-- The three nonredundant compatibility clauses of the binary family:
U/U, U/V, V/V. The missing V/U clause is the symmetry of U/V. -/
def Matching (u : F.obj (op U)) (v : F.obj (op V)) : Prop :=
  (∀ {T} (a b : T ⟶ U), a ≫ j = b ≫ j → restrict F a u = restrict F b u) ∧
  (∀ {T} (a : T ⟶ U) (b : T ⟶ V), a ≫ j = b ≫ p → restrict F a u = restrict F b v) ∧
  (∀ {T} (a b : T ⟶ V), a ≫ p = b ≫ p → restrict F a v = restrict F b v)

/-- The full binary matching equations reduce to the original cross-overlap
equation under the stated mono and separatedness hypotheses. -/
theorem matching_iff [Mono j] (sep : DiagonalSeparated j p F)
    (u : F.obj (op U)) (v : F.obj (op V)) :
    Matching j p F u v ↔
      restrict F (pullback.fst j p) u = restrict F (pullback.snd j p) v := by
  constructor
  · intro h
    exact h.2.1 _ _ pullback.condition
  · intro h
    have hs := self_overlap j p F sep h
    refine ⟨fun a b eq => ?_, fun a b eq => ?_, fun a b eq => ?_⟩
    · rw [(cancel_mono j).mp eq]
    · have hh := congrArg (restrict F (pullback.lift a b eq)) h
      simpa only [restrict_comp, pullback.lift_fst, pullback.lift_snd] using hh
    · have hh := congrArg (restrict F (pullback.lift a b eq)) hs
      simpa only [restrict_comp, r₁, r₂, pullback.lift_fst, pullback.lift_snd] using hh

/-- Unique gluing for every fully matching pair of sections. -/
def BinarySheaf : Prop := ∀ u v, Matching j p F u v →
  ∃! x : F.obj (op X), restrict F j x = u ∧ restrict F p x = v

/-- The literal pair of sections agreeing on the cross-overlap. -/
noncomputable abbrev Pair :=
  { uv : F.obj (op U) × F.obj (op V) //
      restrict F (pullback.fst j p) uv.1 = restrict F (pullback.snd j p) uv.2 }

/-- Restrict a global section along both original legs. -/
noncomputable def toPair (x : F.obj (op X)) : Pair j p F :=
  ⟨(restrict F j x, restrict F p x), by rw [restrict_comp, restrict_comp, pullback.condition]⟩

/-- Unique gluing gives a bijection from global sections to pairs agreeing on the cross-overlap. -/
theorem toPair_bijective [Mono j] (sep : DiagonalSeparated j p F) (cover : BinarySheaf j p F) :
    Function.Bijective (toPair j p F) := by
  constructor
  · intro a b e
    have gl := cover _ _ ((matching_iff j p F sep _ _).mpr (toPair j p F b).property)
    exact gl.unique ⟨congrArg (fun t : Pair j p F => t.val.1) e,
      congrArg (fun t : Pair j p F => t.val.2) e⟩ ⟨rfl, rfl⟩
  · intro t
    obtain ⟨a, ha, _⟩ := cover _ _ ((matching_iff j p F sep _ _).mpr t.property)
    exact ⟨a, Subtype.ext (Prod.ext ha.1 ha.2)⟩

/-- The canonical equivalence with pairs of compatible local sections. -/
noncomputable def sectionEquiv [Mono j] (sep : DiagonalSeparated j p F)
    (cover : BinarySheaf j p F) :
    F.obj (op X) ≃ Pair j p F :=
  Equiv.ofBijective _ (toPair_bijective j p F sep cover)

/-- The cone of restrictions into the original cross-overlap fibre product. -/
noncomputable def sectionCone : PullbackCone (F.map (pullback.fst j p).op)
    (F.map (pullback.snd j p).op) := PullbackCone.mk (F.map j.op) (F.map p.op) (by
      apply ConcreteCategory.hom_ext; intro x; exact (toPair j p F x).property)

/-- Under the two gluing and separatedness hypotheses the literal section
cone is a pullback cone in the category of types. -/
noncomputable def sectionConeIsLimit [Mono j] (sep : DiagonalSeparated j p F)
    (cover : BinarySheaf j p F) : IsLimit (sectionCone j p F) := by
  let E := sectionEquiv j p F sep cover
  let tPair (s : PullbackCone (F.map (pullback.fst j p).op) (F.map (pullback.snd j p).op))
      (x : s.pt) : Pair j p F :=
    ⟨(s.fst x, s.snd x), ConcreteCategory.congr_hom s.condition x⟩
  apply PullbackCone.IsLimit.mk _ (fun s => TypeCat.ofHom (fun x => E.symm (tPair s x)))
  · intro s; apply ConcreteCategory.hom_ext; intro x
    exact congrArg (fun q : Pair j p F => q.val.1) (E.apply_symm_apply (tPair s x))
  · intro s; apply ConcreteCategory.hom_ext; intro x
    exact congrArg (fun q : Pair j p F => q.val.2) (E.apply_symm_apply (tPair s x))
  · intro s m h₁ h₂; apply ConcreteCategory.hom_ext; intro x
    apply E.injective
    change E (m x) = E (E.symm (tPair s x))
    rw [E.apply_symm_apply]
    apply Subtype.ext; apply Prod.ext
    · exact ConcreteCategory.congr_hom h₁ x
    · exact ConcreteCategory.congr_hom h₂ x

end HigherToposTheory.NisnevichBinaryDescent
