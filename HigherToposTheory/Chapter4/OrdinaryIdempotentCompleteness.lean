module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Idempotent completeness of ordinary categories and of their nerves

HTT §4.4.5, the two paragraphs before Example 4.4.5.1 (April 9, 2017, printed p. 303,
[PDF p. 321](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)).

The first paragraph recalls the classical theory. If `Y` is a retract of `X` by `i : Y ⟶ X` and
`r : X ⟶ Y`, then `r ≫ i` (the composite `i ∘ r` of the source) is an idempotent of `X`, and it
determines `Y` up to canonical isomorphism, because `Y` is the equalizer and the coequalizer of
the identity of `X` and `r ≫ i`. So retracts of `X`, up to isomorphism, inject into the
idempotents of `X`. The category `C` is idempotent complete when every idempotent arises in this
way, and this holds when `C` has equalizers or coequalizers.

The second paragraph says that these ideas adapt to ∞-categories. The adapted notion is
`HigherToposTheory.IsIdempotentComplete`, condition (a) of Corollary 4.4.5.15: every idempotent
`Idem ⟶ C` is effective, that is, extends over `Idem⁺`. This file proves that for the nerve of
an ordinary category it is the classical notion, Mathlib's
`CategoryTheory.IsIdempotentComplete`.

## Main statements

* `Retract.idempotent`, `Retract.isLimitFork`, `Retract.isColimitCofork`: the idempotent of a
  retract, and the retract as the equalizer and the coequalizer of the identity and the
  idempotent.
* `Retract.isoOfIdempotentEq`, `Retract.eq_isoOfIdempotentEq`, `Retract.idempotent_eq_iff`: two
  retracts of `X` with the same idempotent are isomorphic by a unique isomorphism compatible with
  the sections, and it is compatible with the retractions.
* `isIdempotentComplete_iff_forall_exists_retract`: Mathlib's `IsIdempotentComplete` is the
  condition of the source.
* `isIdempotentComplete_of_hasEqualizers`, `isIdempotentComplete_of_hasCoequalizers`.
* `exists_nerveIdempotent_eq`, `isEffective_nerveIdempotent_iff`: every idempotent `Idem ⟶ N(A)`
  comes from an idempotent endomorphism of `A`, and it is effective exactly when that
  endomorphism is the idempotent of a retract.
* `isIdempotentComplete_nerve_iff`: `N(A)` is idempotent complete if and only if `A` is.
* `isIdempotentComplete_nerve_of_hasEqualizers`, `isIdempotentComplete_nerve_of_hasCoequalizers`.

The category `A` has objects in `Type u` and morphisms in `Type v`, with no relation between `u`
and `v`. Its nerve lies in `SSet.{max u v}`, and `Idem` and `Idem⁺` are taken in that universe.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)

namespace HigherToposTheory

/-! ### The classical theory -/

section Classical

variable {C : Type u} [Category.{v} C] {X Y : C}

/-- The idempotent `X ⟶ Y ⟶ X` of a retract `Y` of `X`, written `i ∘ r` in HTT §4.4.5. -/
abbrev _root_.CategoryTheory.Retract.idempotent (h : Retract Y X) : X ⟶ X := h.r ≫ h.i

/-- The composite `X ⟶ Y ⟶ X` of a retract is idempotent. -/
@[reassoc]
theorem _root_.CategoryTheory.Retract.idempotent_comp_idempotent (h : Retract Y X) :
    h.idempotent ≫ h.idempotent = h.idempotent := by
  simp [Retract.idempotent]

/-- A retract `Y` of `X` is the equalizer of the identity of `X` and its idempotent. -/
def _root_.CategoryTheory.Retract.isLimitFork (h : Retract Y X) :
    IsLimit (Fork.ofι (f := 𝟙 X) (g := h.idempotent) h.i (by simp [Retract.idempotent])) :=
  Fork.IsLimit.mk _ (fun s ↦ s.ι ≫ h.r)
    (fun s ↦ by
      have hs : s.ι ≫ h.r ≫ h.i = s.ι := by simpa using s.condition.symm
      simpa using hs)
    (fun s m hm ↦ by
      have hm' : m ≫ h.i = s.ι := hm
      change m = s.ι ≫ h.r
      rw [← hm', Category.assoc, h.retract]
      exact (Category.comp_id m).symm)

/-- A retract `Y` of `X` is the coequalizer of the identity of `X` and its idempotent. -/
def _root_.CategoryTheory.Retract.isColimitCofork (h : Retract Y X) :
    IsColimit (Cofork.ofπ (f := 𝟙 X) (g := h.idempotent) h.r (by simp [Retract.idempotent])) :=
  Cofork.IsColimit.mk _ (fun s ↦ h.i ≫ s.π)
    (fun s ↦ by
      have hs : h.r ≫ h.i ≫ s.π = s.π := by simpa using s.condition.symm
      simpa using hs)
    (fun s m hm ↦ by
      have hm' : h.r ≫ m = s.π := hm
      change m = h.i ≫ s.π
      rw [← hm', h.retract_assoc])

/-- Two retracts of `X` with the same idempotent are canonically isomorphic. -/
@[simps]
def _root_.CategoryTheory.Retract.isoOfIdempotentEq {Y' : C} (h : Retract Y X) (h' : Retract Y' X)
    (he : h.idempotent = h'.idempotent) : Y ≅ Y' where
  hom := h.i ≫ h'.r
  inv := h'.i ≫ h.r
  hom_inv_id := by
    have he' : h'.r ≫ h'.i = h.r ≫ h.i := he.symm
    rw [Category.assoc, reassoc_of% he']
    simp
  inv_hom_id := by
    have he' : h.r ≫ h.i = h'.r ≫ h'.i := he
    rw [Category.assoc, reassoc_of% he']
    simp

/-- The canonical isomorphism of two retracts with the same idempotent commutes with the
sections. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Retract.isoOfIdempotentEq_hom_i {Y' : C} (h : Retract Y X)
    (h' : Retract Y' X) (he : h.idempotent = h'.idempotent) :
    (h.isoOfIdempotentEq h' he).hom ≫ h'.i = h.i := by
  have he' : h'.r ≫ h'.i = h.r ≫ h.i := he.symm
  rw [Retract.isoOfIdempotentEq_hom, Category.assoc, he', h.retract_assoc]

/-- The canonical isomorphism of two retracts with the same idempotent commutes with the
retractions. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Retract.r_isoOfIdempotentEq_hom {Y' : C} (h : Retract Y X)
    (h' : Retract Y' X) (he : h.idempotent = h'.idempotent) :
    h.r ≫ (h.isoOfIdempotentEq h' he).hom = h'.r := by
  have he' : h.r ≫ h.i = h'.r ≫ h'.i := he
  rw [Retract.isoOfIdempotentEq_hom, reassoc_of% he', h'.retract, Category.comp_id]

/-- An isomorphism of retracts of `X` compatible with the sections is the canonical one. The
section of a retract is a monomorphism, so there is at most one. -/
theorem _root_.CategoryTheory.Retract.eq_isoOfIdempotentEq {Y' : C} (h : Retract Y X)
    (h' : Retract Y' X) (he : h.idempotent = h'.idempotent) (φ : Y ≅ Y')
    (hφ : φ.hom ≫ h'.i = h.i) : φ = h.isoOfIdempotentEq h' he := by
  ext
  have : φ.hom = (φ.hom ≫ h'.i) ≫ h'.r := by simp
  rw [this, hφ]
  rfl

/-- **HTT §4.4.5, first paragraph.** The idempotent of a retract determines the retract: two
retracts of `X` have the same idempotent if and only if they are isomorphic compatibly with the
sections and the retractions. So the isomorphism classes of retracts of `X` inject into the
idempotents of `X`. -/
theorem _root_.CategoryTheory.Retract.idempotent_eq_iff {Y' : C} (h : Retract Y X)
    (h' : Retract Y' X) :
    h.idempotent = h'.idempotent ↔ ∃ φ : Y ≅ Y', φ.hom ≫ h'.i = h.i ∧ h.r ≫ φ.hom = h'.r := by
  refine ⟨fun he ↦ ⟨h.isoOfIdempotentEq h' he, h.isoOfIdempotentEq_hom_i h' he,
    h.r_isoOfIdempotentEq_hom h' he⟩, ?_⟩
  rintro ⟨φ, hi, hr⟩
  change h.r ≫ h.i = h'.r ≫ h'.i
  rw [← hi, ← hr, Category.assoc]

/-- **HTT §4.4.5, first paragraph.** A category is idempotent complete, in the sense of Mathlib,
exactly when every idempotent endomorphism is the idempotent of a retract. -/
theorem isIdempotentComplete_iff_forall_exists_retract :
    CategoryTheory.IsIdempotentComplete C ↔
      ∀ (X : C) (e : X ⟶ X), e ≫ e = e → ∃ (Y : C) (h : Retract Y X), h.idempotent = e := by
  constructor
  · intro hC X e he
    obtain ⟨Y, i, r, hir, hri⟩ := hC.idempotents_split X e he
    exact ⟨Y, ⟨i, r, hir⟩, hri⟩
  · intro h
    refine ⟨fun X e he ↦ ?_⟩
    obtain ⟨Y, h, rfl⟩ := h X e he
    exact ⟨Y, h.i, h.r, h.retract, rfl⟩

/-- **HTT §4.4.5, first paragraph.** A category with equalizers is idempotent complete. -/
theorem isIdempotentComplete_of_hasEqualizers [HasEqualizers C] :
    CategoryTheory.IsIdempotentComplete C :=
  (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).2
    fun _ _ _ ↦ inferInstance

/-- **HTT §4.4.5, first paragraph.** A category with coequalizers is idempotent complete. -/
theorem isIdempotentComplete_of_hasCoequalizers [HasCoequalizers C] :
    CategoryTheory.IsIdempotentComplete C :=
  Idempotents.isIdempotentComplete_of_isIdempotentComplete_opposite
    (isIdempotentComplete_of_hasEqualizers (C := Cᵒᵖ))

end Classical

/-! ### Functors out of the walking idempotent and the walking retract -/

section Walking

variable {A : Type u} [Category.{v} A]

/-- The functor from the walking idempotent given by an idempotent endomorphism. -/
def walkingIdempotentFunctor {X : A} (e : X ⟶ X) (he : e ≫ e = e) :
    WalkingIdempotent.{max u v} ⥤ A where
  obj _ := X
  map f :=
    match (f : ULift.{max u v} WalkingIdempotentEnd) with
    | ⟨.identity⟩ => 𝟙 X
    | ⟨.idempotent⟩ => e
  map_id _ := rfl
  map_comp f g := by
    rcases f with ⟨_ | _⟩ <;> rcases g with ⟨_ | _⟩
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).symm
    · exact he.symm

@[simp]
theorem walkingIdempotentFunctor_map_idempotent {X : A} (e : X ⟶ X) (he : e ≫ e = e) :
    (walkingIdempotentFunctor e he).map (X := SingleObj.star _) (Y := SingleObj.star _)
      (ULift.up WalkingIdempotentEnd.idempotent) = e :=
  rfl

/-- The functor from the walking retract `R` of HTT Definition 4.4.5.2 given by a retract. -/
def walkingRetractFunctor {X Y : A} (h : Retract Y X) :
    @Functor WalkingRetract WalkingRetract.instCategory.{max u v} A _ where
  obj a :=
    match a with
    | .X => X
    | .Y => Y
  map {a b} f :=
    match a, b, f with
    | .X, .X, ⟨.identity⟩ => 𝟙 X
    | .X, .X, ⟨.idempotent⟩ => h.idempotent
    | .X, .Y, _ => h.r
    | .Y, .X, _ => h.i
    | .Y, .Y, _ => 𝟙 Y
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    · rcases f with ⟨_ | _⟩ <;> rcases g with ⟨_ | _⟩
      · exact (Category.id_comp _).symm
      · exact (Category.id_comp _).symm
      · exact (Category.comp_id _).symm
      · exact h.idempotent_comp_idempotent.symm
    · rcases f with ⟨_ | _⟩
      · exact (Category.id_comp _).symm
      · change h.r = (h.r ≫ h.i) ≫ h.r
        simp
    · rfl
    · exact (Category.comp_id _).symm
    · rcases g with ⟨_ | _⟩
      · exact (Category.comp_id _).symm
      · change h.i = h.i ≫ h.r ≫ h.i
        simp
    · exact h.retract.symm
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm

/-- The functor of a retract restricts on the walking idempotent to the functor of its
idempotent. -/
theorem idemInclusion_comp_walkingRetractFunctor {X Y : A} (h : Retract Y X) :
    WalkingRetract.idemInclusion.{max u v} ⋙ walkingRetractFunctor h =
      walkingIdempotentFunctor h.idempotent h.idempotent_comp_idempotent := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq ?_)
  rcases f with ⟨_ | _⟩ <;> rfl

end Walking

/-! ### Maps from nerves of categories with small sets of objects -/

section NerveMaps

variable {A : Type u} [Category.{v} A]

/-- Composition with a functor, as a map of nerves. Mathlib's `nerveMap` requires the two
categories to have objects in the same universe. Here the source has objects in `Type` and
morphisms in the universe of the nerve of the target. -/
def nerveMapOfSmall {B : Type} [Category.{max u v} B] (K : B ⥤ A) :
    (nerve B : SSet.{max u v}) ⟶ (nerve A : SSet.{max u v}) where
  app _ := TypeCat.ofHom fun σ ↦ σ ⋙ K
  naturality _ _ _ := rfl

@[simp]
theorem nerveMapOfSmall_app {B : Type} [Category.{max u v} B] (K : B ⥤ A) {n : ℕ}
    (σ : ComposableArrows B n) :
    (nerveMapOfSmall K).app (op ⦋n⦌) σ = σ ⋙ K :=
  rfl

theorem nerveMapOfSmall_comp {B B' : Type} [Category.{max u v} B] [Category.{max u v} B']
    (L : B ⥤ B') (K : B' ⥤ A) :
    nerveMapOfSmall (L ⋙ K) = nerveMap L ≫ nerveMapOfSmall K :=
  rfl

private def nerveAsSmallDown (B : Type) [Category.{w} B] :
    (nerve (AsSmall.{w} B) : SSet.{w}) ⟶ (nerve B : SSet.{w}) where
  app _ := TypeCat.ofHom fun σ ↦ σ ⋙ AsSmall.down
  naturality _ _ _ := rfl

private def nerveAsSmallUp (A : Type u) [Category.{v} A] :
    (nerve A : SSet.{max u v}) ⟶ (nerve (AsSmall.{max u v} A) : SSet.{max u v}) where
  app _ := TypeCat.ofHom fun σ ↦ σ ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- Every map from the nerve of a category with objects in `Type` to the nerve of a category is
composition with a functor. -/
theorem exists_nerveMapOfSmall_eq {B : Type} [Category.{max u v} B]
    (T : (nerve B : SSet.{max u v}) ⟶ (nerve A : SSet.{max u v})) :
    ∃ K : B ⥤ A, nerveMapOfSmall K = T := by
  let T' : nerve (AsSmall.{max u v} B) ⟶ nerve (AsSmall.{max u v} A) :=
    nerveAsSmallDown.{max u v} B ≫ T ≫ nerveAsSmallUp A
  let K' : AsSmall.{max u v} B ⥤ AsSmall.{max u v} A :=
    (nerveFunctor.preimage (X := Cat.of (AsSmall.{max u v} B))
      (Y := Cat.of (AsSmall.{max u v} A)) T').toFunctor
  have hK' : nerveMap K' = T' :=
    nerveFunctor.map_preimage (X := Cat.of (AsSmall.{max u v} B))
      (Y := Cat.of (AsSmall.{max u v} A)) T'
  refine ⟨AsSmall.up ⋙ K' ⋙ AsSmall.down, ?_⟩
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro σ
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hK' n) (σ ⋙ AsSmall.up)
  exact congrArg (fun τ : ComposableArrows (AsSmall.{max u v} A) n.unop.len ↦ τ ⋙ AsSmall.down) h

/-- A functor is determined by the map of nerves it induces. -/
theorem nerveMapOfSmall_injective {B : Type} [Category.{max u v} B] :
    Function.Injective (nerveMapOfSmall (A := A) (B := B)) := by
  intro K L h
  have h₁ : ∀ {a b : B} (f : a ⟶ b),
      ComposableArrows.mk₁ f ⋙ K = ComposableArrows.mk₁ f ⋙ L := fun f ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) (ComposableArrows.mk₁ f)
  refine CategoryTheory.Functor.ext (fun a ↦ Functor.congr_obj (h₁ (𝟙 a)) 0) (fun a b f ↦ ?_)
  have := Functor.congr_hom (h₁ f) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact this

end NerveMaps

/-! ### Idempotents and idempotent completeness of a nerve -/

section Nerve

variable {A : Type u} [Category.{v} A]

/-- The idempotent `Idem ⟶ N(A)` of an idempotent endomorphism of `A`. -/
def nerveIdempotent {X : A} (e : X ⟶ X) (he : e ≫ e = e) :
    Idempotent (nerve A : SSet.{max u v}) :=
  nerveMapOfSmall (walkingIdempotentFunctor e he)

/-- Every idempotent `Idem ⟶ N(A)` comes from an idempotent endomorphism of `A`. -/
theorem exists_nerveIdempotent_eq (F : Idempotent (nerve A : SSet.{max u v})) :
    ∃ (X : A) (e : X ⟶ X) (he : e ≫ e = e), nerveIdempotent e he = F := by
  obtain ⟨H, rfl⟩ := exists_nerveMapOfSmall_eq F
  let x₀ : WalkingIdempotent.{max u v} := SingleObj.star _
  let e : H.obj x₀ ⟶ H.obj x₀ := H.map (ULift.up WalkingIdempotentEnd.idempotent)
  have he : e ≫ e = e := by
    dsimp only [e]
    rw [← H.map_comp]
    rfl
  refine ⟨H.obj x₀, e, he, congrArg nerveMapOfSmall ?_⟩
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq ?_)
  rcases f with ⟨_ | _⟩
  · exact (H.map_id x₀).symm
  · rfl

/-- **HTT §4.4.5.** The idempotent `Idem ⟶ N(A)` of an idempotent endomorphism `e` of an
ordinary category is effective, that is, it extends over `Idem⁺`, exactly when `e` is the
idempotent of a retract. -/
theorem isEffective_nerveIdempotent_iff {X : A} (e : X ⟶ X) (he : e ≫ e = e) :
    (nerveIdempotent e he).IsEffective ↔ ∃ (Y : A) (h : Retract Y X), h.idempotent = e := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨K, rfl⟩ := exists_nerveMapOfSmall_eq G
    have hK : WalkingRetract.idemInclusion.{max u v} ⋙ K = walkingIdempotentFunctor e he :=
      nerveMapOfSmall_injective hG
    let x₀ : WalkingIdempotent.{max u v} := SingleObj.star _
    have hobj : K.obj .X = X := Functor.congr_obj hK x₀
    have hmap : K.map WalkingRetract.e = eqToHom hobj ≫ e ≫ eqToHom hobj.symm :=
      Functor.congr_hom hK (X := x₀) (Y := x₀) (ULift.up WalkingIdempotentEnd.idempotent)
    refine ⟨K.obj .Y, ⟨K.map WalkingRetract.i ≫ eqToHom hobj,
      eqToHom hobj.symm ≫ K.map WalkingRetract.r, ?_⟩, ?_⟩
    · rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← K.map_comp,
        WalkingRetract.i_comp_r, K.map_id]
    · change (eqToHom hobj.symm ≫ K.map WalkingRetract.r) ≫
        K.map WalkingRetract.i ≫ eqToHom hobj = e
      rw [Category.assoc, ← K.map_comp_assoc, WalkingRetract.r_comp_i, hmap]
      simp
  · rintro ⟨Y, h, rfl⟩
    refine ⟨nerveMapOfSmall (walkingRetractFunctor h), ?_⟩
    change nerveMap WalkingRetract.idemInclusion.{max u v} ≫ _ = _
    rw [← nerveMapOfSmall_comp, idemInclusion_comp_walkingRetractFunctor]
    rfl

/-- **HTT §4.4.5.** The nerve of an ordinary category is idempotent complete in the sense of
∞-categories if and only if the category is idempotent complete in the classical sense. -/
theorem isIdempotentComplete_nerve_iff :
    IsIdempotentComplete (nerve A : SSet.{max u v}) ↔ CategoryTheory.IsIdempotentComplete A := by
  rw [isIdempotentComplete_iff_forall_exists_retract]
  constructor
  · intro hA X e he
    exact (isEffective_nerveIdempotent_iff e he).1 (hA _)
  · intro hA F
    obtain ⟨X, e, he, rfl⟩ := exists_nerveIdempotent_eq F
    exact (isEffective_nerveIdempotent_iff e he).2 (hA X e he)

/-- The nerve of a category with equalizers is idempotent complete. -/
theorem isIdempotentComplete_nerve_of_hasEqualizers [HasEqualizers A] :
    IsIdempotentComplete (nerve A : SSet.{max u v}) :=
  isIdempotentComplete_nerve_iff.2 isIdempotentComplete_of_hasEqualizers

/-- The nerve of a category with coequalizers is idempotent complete. -/
theorem isIdempotentComplete_nerve_of_hasCoequalizers [HasCoequalizers A] :
    IsIdempotentComplete (nerve A : SSet.{max u v}) :=
  isIdempotentComplete_nerve_iff.2 isIdempotentComplete_of_hasCoequalizers

end Nerve

end HigherToposTheory
