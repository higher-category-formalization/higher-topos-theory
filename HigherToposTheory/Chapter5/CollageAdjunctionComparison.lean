module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.NatIso

/-!
# Comparing two adjunctions through a collage

A correspondence between `A` and `B` is given here by functors `s : A ⥤ M` and `t : B ⥤ M`, and the
morphisms from `s a` to `t b` are its mixed morphisms. Functors `f : A ⥤ B` and `g : B ⥤ A` which
represent the mixed morphisms on the two sides, via `l : s ⟶ f ⋙ t` and `r : g ⋙ s ⟶ t`, are
adjoint. We compare this adjunction with an adjunction `L ⊣ R` between categories `A'` and `B'`
along equivalences `k : A ⥤ A'` and `m : B ⥤ B'`. The input is a functor `Ψ : M ⥤ B'` which
restricts to `k ⋙ L` on `A` and to `m` on `B`, and which is bijective on mixed morphisms.

This is the formal part of HTT Remark 5.2.4.7 (April 2017, PDF p. 372): there `M` is the homotopy
category of a collage and `L ⊣ R` is the derived adjunction of a Quillen adjunction.
-/

@[expose] public section

open CategoryTheory Functor

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace HigherToposTheory.CollageComparison

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {M : Type u₃} [Category.{v₃} M] {A' : Type u₄} [Category.{v₄} A']
  {B' : Type u₅} [Category.{v₅} B']
  {s : A ⥤ M} {t : B ⥤ M} {f : A ⥤ B} {g : B ⥤ A}

/-- The transformation `l : s ⟶ f ⋙ t` exhibits `f` as representing the mixed morphisms out of the
objects of `A`. -/
def RepresentsLeft (l : s ⟶ f ⋙ t) : Prop :=
  ∀ (a : A) (b : B), Function.Bijective fun φ : f.obj a ⟶ b ↦ l.app a ≫ t.map φ

/-- The transformation `r : g ⋙ s ⟶ t` exhibits `g` as representing the mixed morphisms into the
objects of `B`. -/
def RepresentsRight (r : g ⋙ s ⟶ t) : Prop :=
  ∀ (a : A) (b : B), Function.Bijective fun φ : a ⟶ g.obj b ↦ s.map φ ≫ r.app b

section Adjunction

variable {l : s ⟶ f ⋙ t} {r : g ⋙ s ⟶ t} (hl : RepresentsLeft l) (hr : RepresentsRight r)

/-- Both sides of the bijection represent the same mixed morphisms. -/
noncomputable def mixedHomEquiv (a : A) (b : B) : (f.obj a ⟶ b) ≃ (a ⟶ g.obj b) :=
  (Equiv.ofBijective _ (hl a b)).trans (Equiv.ofBijective _ (hr a b)).symm

theorem mixedHomEquiv_eq_iff {a : A} {b : B} (φ : f.obj a ⟶ b) (ψ : a ⟶ g.obj b) :
    mixedHomEquiv hl hr a b φ = ψ ↔ l.app a ≫ t.map φ = s.map ψ ≫ r.app b :=
  (Equiv.symm_apply_eq (Equiv.ofBijective _ (hr a b)))

theorem mixedHomEquiv_spec {a : A} {b : B} (φ : f.obj a ⟶ b) :
    l.app a ≫ t.map φ = s.map (mixedHomEquiv hl hr a b φ) ≫ r.app b :=
  (mixedHomEquiv_eq_iff hl hr φ _).1 rfl

/-- The adjunction between two functors representing the same mixed morphisms. -/
noncomputable def adjunction : f ⊣ g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := mixedHomEquiv hl hr
      homEquiv_naturality_left_symm {a a' b} φ ψ := by
        rw [Equiv.symm_apply_eq, eq_comm, mixedHomEquiv_eq_iff, t.map_comp, ← Category.assoc]
        have hn := l.naturality φ
        dsimp only [Functor.comp_map] at hn
        rw [← hn, Category.assoc, mixedHomEquiv_spec hl hr, Equiv.apply_symm_apply, s.map_comp,
          Category.assoc]
      homEquiv_naturality_right {a b b'} φ ψ := by
        rw [mixedHomEquiv_eq_iff, t.map_comp, ← Category.assoc, mixedHomEquiv_spec hl hr,
          s.map_comp, Category.assoc, Category.assoc]
        exact congrArg _ (r.naturality ψ).symm }

@[simp]
theorem adjunction_homEquiv (a : A) (b : B) :
    (adjunction hl hr).homEquiv a b = mixedHomEquiv hl hr a b := by
  simp [adjunction]

/-- The adjunction is characterized by the equality of the two mixed morphisms. -/
theorem adjunction_homEquiv_eq_iff {a : A} {b : B} (φ : f.obj a ⟶ b) (ψ : a ⟶ g.obj b) :
    (adjunction hl hr).homEquiv a b φ = ψ ↔ l.app a ≫ t.map φ = s.map ψ ≫ r.app b := by
  rw [adjunction_homEquiv, mixedHomEquiv_eq_iff]

end Adjunction

theorem isIso_of_bijective_precomp {k : A ⥤ A'} [k.EssSurj] {X Y : A'} (p : X ⟶ Y)
    (h : ∀ a, Function.Bijective fun φ : Y ⟶ k.obj a ↦ p ≫ φ) : IsIso p := by
  have h' (Z : A') : Function.Bijective fun φ : Y ⟶ Z ↦ p ≫ φ := by
    let e := k.objObjPreimageIso Z
    have := h (k.objPreimage Z)
    refine ⟨fun φ ψ hφ ↦ ?_, fun φ ↦ ?_⟩
    · rw [← cancel_mono e.inv]
      exact this.1 (by simpa using congrArg (· ≫ e.inv) hφ)
    · obtain ⟨ψ, hψ⟩ := this.2 (φ ≫ e.inv)
      exact ⟨ψ ≫ e.hom, by simpa using congrArg (· ≫ e.hom) hψ⟩
  obtain ⟨q, hq⟩ := (h' X).2 (𝟙 X)
  exact ⟨q, hq, (h' Y).1 (by simpa using congrArg (· ≫ p) hq)⟩

theorem isIso_of_bijective_postcomp {k : A ⥤ A'} [k.EssSurj] {X Y : A'} (p : X ⟶ Y)
    (h : ∀ a, Function.Bijective fun φ : k.obj a ⟶ X ↦ φ ≫ p) : IsIso p := by
  have h' (Z : A') : Function.Bijective fun φ : Z ⟶ X ↦ φ ≫ p := by
    let e := k.objObjPreimageIso Z
    have := h (k.objPreimage Z)
    refine ⟨fun φ ψ hφ ↦ ?_, fun φ ↦ ?_⟩
    · rw [← cancel_epi e.hom]
      exact this.1 (by simpa using congrArg (e.hom ≫ ·) hφ)
    · obtain ⟨ψ, hψ⟩ := this.2 (e.hom ≫ φ)
      exact ⟨e.inv ≫ ψ, by simpa using congrArg (e.inv ≫ ·) hψ⟩
  obtain ⟨q, hq⟩ := (h' Y).2 (𝟙 Y)
  exact ⟨q, (h' X).1 (by simpa using congrArg (p ≫ ·) hq), hq⟩

section Comparison

variable {k : A ⥤ A'} {m : B ⥤ B'} {L : A' ⥤ B'} {R : B' ⥤ A'} {Ψ : M ⥤ B'}
  (σ : k ⋙ L ≅ s ⋙ Ψ) (τ : t ⋙ Ψ ≅ m)

/-- The comparison of `L` with a functor `f` which receives a transformation in the collage. -/
def leftTrans (l : s ⟶ f ⋙ t) : k ⋙ L ⟶ f ⋙ m where
  app a := σ.hom.app a ≫ Ψ.map (l.app a) ≫ τ.hom.app (f.obj a)
  naturality a a' φ := by
    have h₁ := σ.hom.naturality φ
    have h₂ := congrArg Ψ.map (l.naturality φ)
    have h₃ := τ.hom.naturality (f.map φ)
    dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃ ⊢
    rw [Ψ.map_comp, Ψ.map_comp] at h₂
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    simp only [Category.assoc]

/-- The transpose of the comparison of `R` with a functor `g` which has a transformation in the
collage. -/
def rightTransposed (r : g ⋙ s ⟶ t) (b : B) : L.obj (k.obj (g.obj b)) ⟶ m.obj b :=
  σ.hom.app (g.obj b) ≫ Ψ.map (r.app b) ≫ τ.hom.app b

theorem rightTransposed_naturality (r : g ⋙ s ⟶ t) {b b' : B} (φ : b ⟶ b') :
    L.map (k.map (g.map φ)) ≫ rightTransposed σ τ r b' = rightTransposed σ τ r b ≫ m.map φ := by
  have h₁ := σ.hom.naturality (g.map φ)
  have h₂ := congrArg Ψ.map (r.naturality φ)
  have h₃ := τ.hom.naturality φ
  dsimp only [Functor.comp_map, Functor.comp_obj, rightTransposed] at h₁ h₂ h₃ ⊢
  rw [Ψ.map_comp, Ψ.map_comp] at h₂
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- The comparison of `R` with `g`, transposed along the adjunction `L ⊣ R`. -/
def rightTrans (adj : L ⊣ R) (r : g ⋙ s ⟶ t) : g ⋙ k ⟶ m ⋙ R where
  app b := adj.homEquiv _ _ (rightTransposed σ τ r b)
  naturality b b' φ := by
    dsimp only [Functor.comp_map, Functor.comp_obj]
    rw [← adj.homEquiv_naturality_left, rightTransposed_naturality,
      adj.homEquiv_naturality_right]

variable (hΨ : ∀ (a : A) (b : B), Function.Bijective fun φ : s.obj a ⟶ t.obj b ↦ Ψ.map φ)

include hΨ in
theorem isIso_leftTrans [m.EssSurj] [m.Full] [m.Faithful] {l : s ⟶ f ⋙ t} (hl : RepresentsLeft l) :
    IsIso (leftTrans σ τ l) := by
  suffices ∀ a, IsIso ((leftTrans σ τ l).app a) from NatIso.isIso_of_isIso_app _
  intro a
  refine isIso_of_bijective_precomp (k := m) _ fun b ↦ ?_
  let e : (m.obj (f.obj a) ⟶ m.obj b) ≃ (L.obj (k.obj a) ⟶ m.obj b) :=
    ((Functor.FullyFaithful.ofFullyFaithful m).homEquiv.symm.trans
      ((Equiv.ofBijective _ (hl a b)).trans (Equiv.ofBijective _ (hΨ a b)))).trans
        ((σ.app a).symm.homCongr (τ.app b))
  convert! e.bijective using 1
  funext φ
  obtain ⟨φ, rfl⟩ := m.map_surjective φ
  have h : (Functor.FullyFaithful.ofFullyFaithful m).homEquiv.symm (m.map φ) = φ :=
    (Functor.FullyFaithful.ofFullyFaithful m).homEquiv.symm_apply_apply φ
  have h₃ := τ.hom.naturality φ
  dsimp only [Functor.comp_map] at h₃
  simp only [e, Equiv.trans_apply, h, Equiv.ofBijective_apply, Iso.homCongr_apply, leftTrans,
    Functor.map_comp, Category.assoc, ← h₃]
  rfl

include hΨ in
theorem isIso_rightTrans (adj : L ⊣ R) [k.EssSurj] [k.Full] [k.Faithful] {r : g ⋙ s ⟶ t}
    (hr : RepresentsRight r) : IsIso (rightTrans σ τ adj r) := by
  suffices ∀ b, IsIso ((rightTrans σ τ adj r).app b) from NatIso.isIso_of_isIso_app _
  intro b
  refine isIso_of_bijective_postcomp (k := k) _ fun a ↦ ?_
  let e : (k.obj a ⟶ k.obj (g.obj b)) ≃ (k.obj a ⟶ R.obj (m.obj b)) :=
    (((Functor.FullyFaithful.ofFullyFaithful k).homEquiv.symm.trans
      ((Equiv.ofBijective _ (hr a b)).trans (Equiv.ofBijective _ (hΨ a b)))).trans
        ((σ.app a).symm.homCongr (τ.app b))).trans (adj.homEquiv _ _)
  convert! e.bijective using 1
  funext φ
  obtain ⟨φ, rfl⟩ := k.map_surjective φ
  have h : (Functor.FullyFaithful.ofFullyFaithful k).homEquiv.symm (k.map φ) = φ :=
    (Functor.FullyFaithful.ofFullyFaithful k).homEquiv.symm_apply_apply φ
  have h₁ := σ.hom.naturality φ
  dsimp only [Functor.comp_map] at h₁
  simp only [e, Equiv.trans_apply, h, Equiv.ofBijective_apply, Iso.homCongr_apply, rightTrans,
    ← adj.homEquiv_naturality_left, rightTransposed, reassoc_of% h₁, Functor.map_comp,
    Category.assoc]
  rfl

/-- The two comparisons are compatible with the adjunctions: transposing along `f ⊣ g` and then
along the comparison of `R` is the same as transposing along `L ⊣ R`. -/
theorem homEquiv_leftTrans (adj : L ⊣ R) {l : s ⟶ f ⋙ t} {r : g ⋙ s ⟶ t}
    (hl : RepresentsLeft l) (hr : RepresentsRight r) {a : A} {b : B} (φ : f.obj a ⟶ b) :
    adj.homEquiv _ _ ((leftTrans σ τ l).app a ≫ m.map φ) =
      k.map ((adjunction hl hr).homEquiv a b φ) ≫ (rightTrans σ τ adj r).app b := by
  have h := congrArg Ψ.map (mixedHomEquiv_spec hl hr φ)
  have h₁ := σ.hom.naturality (mixedHomEquiv hl hr a b φ)
  have h₃ := τ.hom.naturality φ
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₃
  rw [Ψ.map_comp, Ψ.map_comp] at h
  rw [adjunction_homEquiv]
  dsimp only [rightTrans]
  refine Eq.trans ?_ (adj.homEquiv_naturality_left _ _)
  refine congrArg _ ?_
  simp only [leftTrans, rightTransposed, Category.assoc, ← h₃, reassoc_of% h₁, reassoc_of% h]

/-- The compatibility in `homEquiv_leftTrans` determines the adjunction `f ⊣ g`: for given
comparisons `α` of `L` with `f` and `β` of `R` with `g`, it holds for at most one adjunction. -/
theorem adjunction_eq_of_homEquiv_eq {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] {A' : Type u₄} [Category.{v₄} A'] {B' : Type u₅} [Category.{v₅} B']
    {f : A ⥤ B} {g : B ⥤ A} {k : A ⥤ A'} {m : B ⥤ B'} {L : A' ⥤ B'} {R : B' ⥤ A'}
    [k.Faithful] (adj : L ⊣ R) (α : k ⋙ L ⟶ f ⋙ m) (β : g ⋙ k ≅ m ⋙ R) {S T : f ⊣ g}
    (hS : ∀ a b (φ : f.obj a ⟶ b),
      adj.homEquiv _ _ (α.app a ≫ m.map φ) = k.map (S.homEquiv a b φ) ≫ β.hom.app b)
    (hT : ∀ a b (φ : f.obj a ⟶ b),
      adj.homEquiv _ _ (α.app a ≫ m.map φ) = k.map (T.homEquiv a b φ) ≫ β.hom.app b) : S = T := by
  apply Adjunction.ext
  apply NatTrans.ext
  funext a
  have h := k.map_injective ((cancel_mono (β.hom.app (f.obj a))).1
    ((hS a _ (𝟙 _)).symm.trans (hT a _ (𝟙 _))))
  rwa [S.homEquiv_id, T.homEquiv_id] at h

end Comparison

end HigherToposTheory.CollageComparison
