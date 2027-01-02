module

/-
Copyright (c) 2026 The lean-formalizations contributors
SPDX-License-Identifier: Apache-2.0
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/

public import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Collapse of an ordinary relative cone

The map that collapses the old base of a relative cone with an initial object
is bijective on Homs from that object to the cone complement. The ordinary
arrow-category gluing follows the method of Keima Akasaka's
[initial pushout computation](https://github.com/higher-category-formalization/lean-formalizations/blob/ff06146f3486b9c50945a6841cdd37d872c8be77/LeanFormalizations/Quasicategories/StraighteningInitialPushout.lean).
Here the initial object is in the old base, and normalization precomposes
with its unique arrow to each old label.
-/

public section

open CategoryTheory

namespace HigherToposTheory.OrdinalConeCollapse

universe u
noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
variable (F : C ⥤ D) (old : C → Prop) (r : D)
variable (pre : ∀ x, old x → (r ⟶ F.obj x))
variable (closed : ∀ {x y}, (x ⟶ y) → old y → old x)
variable (coherent : ∀ {x y} (f : x ⟶ y) (hx : old x) (hy : old y), pre x hx ≫ F.map f = pre y hy)

private def normalizedObject (x : C) : D := by
  classical
  exact if old x then r else F.obj x

private theorem normalizedObject_old {x : C} (hx : old x) : normalizedObject F old r x = r := by
  classical
  simp [normalizedObject, hx]

private theorem normalizedObject_new {x : C} (hx : ¬ old x) : normalizedObject F old r x = F.obj x := by
  classical
  simp [normalizedObject, hx]

private def normalizedMap {x y : C} (f : x ⟶ y) : normalizedObject F old r x ⟶ normalizedObject F old r y := by
  classical
  by_cases hy : old y
  · exact eqToHom (normalizedObject_old F old r (closed f hy)) ≫ eqToHom (normalizedObject_old F old r hy).symm
  · by_cases hx : old x
    · exact eqToHom (normalizedObject_old F old r hx) ≫ pre x hx ≫ F.map f ≫
        eqToHom (normalizedObject_new F old r hy).symm
    · exact eqToHom (normalizedObject_new F old r hx) ≫ F.map f ≫
        eqToHom (normalizedObject_new F old r hy).symm

set_option backward.isDefEq.respectTransparency false in
include coherent in
private def normalize : C ⥤ D where
  obj := normalizedObject F old r
  map := normalizedMap F old r pre closed
  map_id x := by
    classical
    by_cases h : old x <;> simp [normalizedMap, h]
  map_comp {x y z} f g := by
    classical
    by_cases hz : old z
    · have hy := closed g hz
      have hx := closed f hy
      simp [normalizedMap, hy, hz]
    · by_cases hy : old y
      · have hx := closed f hy
        simp [normalizedMap, hx, hy, hz, F.map_comp, reassoc_of% (coherent f hx hy)]
      · by_cases hx : old x <;>
          simp [normalizedMap, hx, hy, hz, F.map_comp]

private def normalization : normalize F old r pre closed coherent ⟶ F where
  app x := by
    classical
    by_cases h : old x
    · exact eqToHom (normalizedObject_old F old r h) ≫ pre x h
    · exact eqToHom (normalizedObject_new F old r h)
  naturality {x y} f := by
    classical
    by_cases hy : old y
    · have hx := closed f hy
      simp [normalize, normalizedMap, hx, hy, coherent f hx hy]
    · by_cases hx : old x <;> simp [normalize, normalizedMap, hx, hy]


open Limits

private def arrowFunctor {F G : C ⥤ D} (η : F ⟶ G) : C ⥤ Arrow D where
  obj x := Arrow.mk (η.app x)
  map f := Arrow.homMk (F.map f) (G.map f) (η.naturality f)
  map_id x := Arrow.hom_ext _ _ (F.map_id x) (G.map_id x)
  map_comp f g := Arrow.hom_ext _ _ (F.map_comp f g) (G.map_comp f g)

variable {A B E P Q : Cat.{u, u}}

private theorem bijective_of_retract_on_homs (q : P ⥤ Q) (s : Q ⥤ P)
    (η : q ⋙ s ⟶ 𝟭 P) {x y : P} [IsIso (η.app x)] [IsIso (η.app y)]
    (h : Function.Surjective ((s ⋙ q).map (X := q.obj x) (Y := q.obj y))) :
    Function.Bijective (q.map (X := x) (Y := y)) := by
  constructor
  · intro f g w
    apply (cancel_epi (η.app x)).mp
    have hf := η.naturality f
    have hg := η.naturality g
    change s.map (q.map f) ≫ η.app y = η.app x ≫ f at hf
    change s.map (q.map g) ≫ η.app y = η.app x ≫ g at hg
    rw [← hf, ← hg, w]
  · intro f
    obtain ⟨g, hg⟩ := h (q.map (η.app x) ≫ f ≫ inv (q.map (η.app y)))
    refine ⟨inv (η.app x) ≫ s.map g ≫ η.app y, ?_⟩
    change q.map (s.map g) = _ at hg
    rw [q.map_comp, q.map_comp, Functor.map_inv, hg]
    simp


set_option backward.isDefEq.respectTransparency false in
private theorem collapseHomBijective {T : Cat.{u, u}} {i : A ⟶ B} {j : A ⟶ E} {k : E ⟶ T}
    {b : B ⟶ P} {e : E ⟶ P} {b₀ : B ⟶ Q} {t₀ : T ⟶ Q} {q : P ⟶ Q}
    (hP : IsPushout i j b e) (hQ : IsPushout i (j ≫ k) b₀ t₀)
    (hqB : b ≫ q = b₀) (hqE : e ≫ q = k ≫ t₀)
    (dB : B ⥤ P) (dT : T ⥤ P) (τB : dB ⟶ b.toFunctor) (τE : k.toFunctor ⋙ dT ⟶ e.toFunctor)
    (compat : i.toFunctor ⋙ arrowFunctor τB = j.toFunctor ⋙ arrowFunctor τE)
    (postB : dB ⋙ q.toFunctor = b₀.toFunctor) (postT : dT ⋙ q.toFunctor = t₀.toFunctor)
    (x : E) (y : B) [IsIso (τE.app x)] [IsIso (τB.app y)] :
    Function.Bijective (q.toFunctor.map (X := e.toFunctor.obj x) (Y := b.toFunctor.obj y)) := by
  have hsquare : i ≫ dB.toCatHom = (j ≫ k) ≫ dT.toCatHom := Cat.ext
    (congrArg (fun H : A ⥤ Arrow P ↦ H ⋙ Arrow.leftFunc) compat)
  let s := hQ.desc dB.toCatHom dT.toCatHom hsquare
  have hsB : b₀ ≫ s = dB.toCatHom := hQ.inl_desc _ _ hsquare
  have hsT : t₀ ≫ s = dT.toCatHom := hQ.inr_desc _ _ hsquare
  have hsq : s ≫ q = 𝟙 Q := by
    apply hQ.hom_ext
    · rw [← Category.assoc, hsB, Category.comp_id]
      exact Cat.ext postB
    · rw [← Category.assoc, hsT, Category.comp_id]
      exact Cat.ext postT
  let u := arrowFunctor τB
  let v := arrowFunctor τE
  have hw : i ≫ u.toCatHom = j ≫ v.toCatHom := Cat.ext compat
  let H := (hP.desc u.toCatHom v.toCatHom hw).toFunctor
  have hB : b.toFunctor ⋙ H = u := congrArg Cat.Hom.toFunctor (hP.inl_desc u.toCatHom v.toCatHom hw)
  have hE : e.toFunctor ⋙ H = v := congrArg Cat.Hom.toFunctor (hP.inr_desc u.toCatHom v.toCatHom hw)
  have ext {M N : P ⥤ P} (e₁ : b.toFunctor ⋙ M = b.toFunctor ⋙ N)
      (e₂ : e.toFunctor ⋙ M = e.toFunctor ⋙ N) : M = N :=
    congrArg Cat.Hom.toFunctor (hP.hom_ext (Cat.ext e₁) (Cat.ext e₂))
  have hl : H ⋙ Arrow.leftFunc = (q ≫ s).toFunctor := by
    apply ext
    · change (b.toFunctor ⋙ H) ⋙ Arrow.leftFunc = (b ≫ q ≫ s).toFunctor
      rw [hB, ← Category.assoc, hqB, hsB]
      rfl
    · change (e.toFunctor ⋙ H) ⋙ Arrow.leftFunc = (e ≫ q ≫ s).toFunctor
      rw [hE, ← Category.assoc, hqE, Category.assoc, hsT]
      rfl
  have hr : H ⋙ Arrow.rightFunc = 𝟭 P := by
    apply ext
    · change (b.toFunctor ⋙ H) ⋙ Arrow.rightFunc = b.toFunctor
      rw [hB]
      rfl
    · change (e.toFunctor ⋙ H) ⋙ Arrow.rightFunc = e.toFunctor
      rw [hE]
      rfl
  let η : q.toFunctor ⋙ s.toFunctor ⟶ 𝟭 P :=
    eqToHom hl.symm ≫ Functor.whiskerLeft H Arrow.leftToRight ≫ eqToHom hr
  have isoApp (z : P) (hiso : IsIso (H.obj z).hom) : IsIso (η.app z) := by
    change IsIso ((eqToHom hl.symm).app z ≫ (H.obj z).hom ≫ (eqToHom hr).app z)
    infer_instance
  have isox : IsIso (η.app (e.toFunctor.obj x)) := by
    apply isoApp
    change IsIso ((e.toFunctor ⋙ H).obj x).hom
    rw [hE]
    exact ‹IsIso (τE.app x)›
  have isoy : IsIso (η.app (b.toFunctor.obj y)) := by
    apply isoApp
    change IsIso ((b.toFunctor ⋙ H).obj y).hom
    rw [hB]
    exact ‹IsIso (τB.app y)›
  apply bijective_of_retract_on_homs q.toFunctor s.toFunctor η
  change Function.Surjective ((s ≫ q).toFunctor.map)
  rw [hsq]
  exact fun f ↦ ⟨f, rfl⟩


private theorem functor_eq_of_components {F G : C ⥤ D} (τ : F ⟶ G)
    (h : ∀ x, F.obj x = G.obj x) (hs : ∀ x, τ.app x = eqToHom (h x)) : F = G := by
  let : ∀ x, IsIso (τ.app x) := fun x ↦ by rw [hs x]; infer_instance
  let : IsIso τ := NatIso.isIso_of_isIso_app τ
  exact Functor.ext_of_iso (asIso τ) h hs

private theorem arrowFunctor_eq {F G F' G' : C ⥤ D} (τ : F ⟶ G) (τ' : F' ⟶ G')
    (f : F = F') (g : G = G') (h : ∀ x, τ.app x ≍ τ'.app x) : arrowFunctor τ = arrowFunctor τ' := by
  subst F' G'
  congr 1
  exact NatTrans.ext (funext fun x ↦ eq_of_heq (h x))

set_option backward.isDefEq.respectTransparency false in
private theorem normalizePost {U : Type u} [SmallCategory U] (q : D ⥤ U)
    (h : ∀ x (_hx : old x), q.obj r = q.obj (F.obj x))
    (hq : ∀ x (hx : old x), q.map (pre x hx) = eqToHom (h x hx)) :
    normalize F old r pre closed coherent ⋙ q = F ⋙ q := by
  classical
  let a := Functor.whiskerRight (normalization F old r pre closed coherent) q
  have w (x : C) : (normalize F old r pre closed coherent ⋙ q).obj x = (F ⋙ q).obj x := by
    by_cases hx : old x
    · exact (congrArg q.obj (normalizedObject_old F old r hx)).trans (h x hx)
    · exact congrArg q.obj (normalizedObject_new F old r hx)
  apply functor_eq_of_components a w
  intro x
  change q.map ((normalization F old r pre closed coherent).app x) = _
  by_cases hx : old x
  · simp only [normalization, dite_eq_left hx, q.map_comp, hq]
    rw [eqToHom_map q (normalizedObject_old F old r hx), eqToHom_trans]
  · simp only [normalization, dite_eq_right hx]
    exact eqToHom_map q (normalizedObject_new F old r hx)

private theorem normalizeOnOld {U : Type u} [SmallCategory U] (i : U ⥤ C)
    (h : ∀ x, old (i.obj x)) : i ⋙ normalize F old r pre closed coherent = (Functor.const U).obj r := by
  let eqObj (x : U) := normalizedObject_old F old r (h x)
  refine CategoryTheory.Functor.ext eqObj fun x y f ↦ ?_
  change normalizedMap F old r pre closed (i.map f) = eqToHom (eqObj x) ≫ 𝟙 r ≫ eqToHom (eqObj y).symm
  classical
  simp only [normalizedMap, dite_eq_left (h y), Category.id_comp]

private def fromInitial {E P : Type u} [SmallCategory E] [SmallCategory P]
    (e : E ⥤ P) {r : E} (hr : IsInitial r) : (Functor.const E).obj (e.obj r) ⟶ e :=
  (coneOfDiagramInitial hr e).π

section InitialCollapse

variable {T : Cat.{u, u}} {i : A ⟶ B} {j : A ⟶ E} {k : E ⟶ T}
variable {b : B ⟶ P} {e : E ⟶ P} {b₀ : B ⟶ Q} {t₀ : T ⟶ Q} {q : P ⟶ Q}
variable (hP : IsPushout i j b e)

private abbrev oldObject (i : A ⟶ B) (x : B) := x ∈ Set.range i.toFunctor.obj

private def towardOld {r : E} (rInit : IsInitial r) (x : B) (hx : oldObject i x) :
    e.toFunctor.obj r ⟶ b.toFunctor.obj x :=
  let p := hx.choose
  let w := Functor.congr_obj (congrArg Cat.Hom.toFunctor hP.w).symm p
  e.toFunctor.map (rInit.to (j.toFunctor.obj p)) ≫ eqToHom (w.trans (congrArg b.toFunctor.obj hx.choose_spec))

private theorem towardOld_of_image {r : E} (rInit : IsInitial r) (ii : Function.Injective i.toFunctor.obj)
    (x : A) (hx : oldObject i (i.toFunctor.obj x)) :
    towardOld hP rInit _ hx = e.toFunctor.map (rInit.to (j.toFunctor.obj x)) ≫
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hP.w).symm x) := by
  have hp := ii hx.choose_spec
  have hm := congrArg (fun a : A ↦ Arrow.mk (e.toFunctor.map (rInit.to (j.toFunctor.obj a)))) hp
  rw [Arrow.mk_eq_mk_iff] at hm
  obtain ⟨hl, hr, hm⟩ := hm
  unfold towardOld
  dsimp only
  rw [hm]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem towardOld_natural {r : E} (rInit : IsInitial r) (ii : Function.Injective i.toFunctor.obj)
    (iFull : i.toFunctor.Full) {x y : B} (f : x ⟶ y) (hx : oldObject i x) (hy : oldObject i y) :
    towardOld hP rInit x hx ≫ b.toFunctor.map f = towardOld hP rInit y hy := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  let := iFull
  let g := i.toFunctor.preimage f
  have hg : i.toFunctor.map g = f := i.toFunctor.map_preimage f
  have he := Functor.congr_hom (congrArg Cat.Hom.toFunctor hP.w) g
  change b.toFunctor.map (i.toFunctor.map g) = eqToHom _ ≫ e.toFunctor.map (j.toFunctor.map g) ≫ eqToHom _ at he
  rw [towardOld_of_image hP rInit ii x, towardOld_of_image hP rInit ii y, ← hg, he]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← e.toFunctor.map_comp,
    rInit.hom_ext (rInit.to (j.toFunctor.obj x) ≫ j.toFunctor.map g) (rInit.to (j.toFunctor.obj y))]


include hP in
set_option backward.isDefEq.respectTransparency false in
/-- For an initial old base label, collapsing the old base to a point preserves
Homs from the image of that label to any object outside the old cone block. -/
theorem initialCollapseBijective (hQ : IsPushout i (j ≫ k) b₀ t₀)
    (hqB : b ≫ q = b₀) (hqE : e ≫ q = k ≫ t₀)
    (t : T) (ht : t₀.toFunctor = (Functor.const T).obj (t₀.toFunctor.obj t))
    (ii : Function.Injective i.toFunctor.obj) (iFull : i.toFunctor.Full)
    (closed : ∀ {x y}, (x ⟶ y) → y ∈ Set.range i.toFunctor.obj → x ∈ Set.range i.toFunctor.obj)
    {r : E} (rInit : IsInitial r) (a : B) (ha : a ∉ Set.range i.toFunctor.obj) :
    Function.Bijective (q.toFunctor.map (X := e.toFunctor.obj r) (Y := b.toFunctor.obj a)) := by
  let R := e.toFunctor.obj r
  let c := b.toFunctor
  let pre := towardOld hP rInit
  let coh := @towardOld_natural _ _ _ _ _ _ _ _ hP _ rInit ii iFull
  let dB := normalize c (oldObject i) R pre closed coh
  let dT := (Functor.const T).obj R
  let τB := normalization c (oldObject i) R pre closed coh
  let τE : k.toFunctor ⋙ dT ⟶ e.toFunctor := fromInitial e.toFunctor rInit
  have s₀ : (k ≫ t₀).toFunctor = (Functor.const E).obj (t₀.toFunctor.obj t) := by
    change k.toFunctor ⋙ t₀.toFunctor = _
    rw [ht]
    rfl
  have qE : e.toFunctor ⋙ q.toFunctor = (Functor.const E).obj (t₀.toFunctor.obj t) :=
    (congrArg Cat.Hom.toFunctor hqE).trans s₀
  have hr (x : B) (hx : oldObject i x) : q.toFunctor.obj R = q.toFunctor.obj (c.obj x) := by
    let z := j.toFunctor.obj hx.choose
    have hz : (e.toFunctor ⋙ q.toFunctor).obj r = (e.toFunctor ⋙ q.toFunctor).obj z :=
      (Functor.congr_obj qE r).trans (Functor.congr_obj qE z).symm
    have he : e.toFunctor.obj z = c.obj x :=
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor hP.w).symm hx.choose).trans (congrArg c.obj hx.choose_spec)
    exact hz.trans (congrArg q.toFunctor.obj he)
  have hpre (x : B) (hx : oldObject i x) : q.toFunctor.map (pre x hx) = eqToHom (hr x hx) := by
    unfold pre towardOld
    dsimp only
    rw [q.toFunctor.map_comp, eqToHom_map q.toFunctor]
    have he := Functor.congr_hom qE (rInit.to (j.toFunctor.obj hx.choose))
    change q.toFunctor.map (e.toFunctor.map _) = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ at he
    rw [he]
    simp only [Category.id_comp, eqToHom_trans]
  have postB : dB ⋙ q.toFunctor = b₀.toFunctor :=
    (normalizePost c (oldObject i) R pre closed coh q.toFunctor hr hpre).trans
      (congrArg Cat.Hom.toFunctor hqB)
  have postT : dT ⋙ q.toFunctor = t₀.toFunctor := by
    have hce : q.toFunctor.obj R = t₀.toFunctor.obj t := Functor.congr_obj qE r
    rw [ht]
    refine CategoryTheory.Functor.ext (fun _ ↦ hce) fun x y f ↦ ?_
    change q.toFunctor.map (𝟙 R) = eqToHom hce ≫ 𝟙 _ ≫ eqToHom hce.symm
    rw [q.toFunctor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  have compat : i.toFunctor ⋙ arrowFunctor τB = j.toFunctor ⋙ arrowFunctor τE := by
    change arrowFunctor (Functor.whiskerLeft i.toFunctor τB) = arrowFunctor (Functor.whiskerLeft j.toFunctor τE)
    apply arrowFunctor_eq
    · exact normalizeOnOld c (oldObject i) R pre closed coh i.toFunctor (fun x ↦ ⟨x, rfl⟩)
    · exact congrArg Cat.Hom.toFunctor hP.w
    · intro x
      have hx : oldObject i (i.toFunctor.obj x) := ⟨x, rfl⟩
      change (normalization c (oldObject i) R pre closed coh).app (i.toFunctor.obj x) ≍
        e.toFunctor.map (rInit.to (j.toFunctor.obj x))
      simp only [normalization, dite_eq_left hx, eqToHom_comp_heq_iff]
      change towardOld hP rInit (i.toFunctor.obj x) hx ≍ _
      rw [towardOld_of_image hP rInit ii x]
      exact comp_eqToHom_heq _ _
  have isor : IsIso (τE.app r) := by
    change IsIso (e.toFunctor.map (rInit.to r))
    rw [rInit.to_self, e.toFunctor.map_id]
    infer_instance
  have isoa : IsIso (τB.app a) := by
    change IsIso ((normalization c (oldObject i) R pre closed coh).app a)
    simp only [normalization, dite_eq_right ha]
    infer_instance
  exact collapseHomBijective hP hQ hqB hqE dB dT τB τE compat postB postT r a

end InitialCollapse

end
end HigherToposTheory.OrdinalConeCollapse
