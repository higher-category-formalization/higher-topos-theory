module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Parity of the dimension of mod 2 homology

An endomorphism `d` of a vector space over `ZMod 2` with `d ∘ d = 0` has the homology
`ker d / im d`, without any grading. `HasParity d a` says that the homology is finite-dimensional
and that its dimension has the class `a` in `ZMod 2`. In a short exact sequence the three
parities add up to zero (`HasParity.of_shortExact`). This file is linear algebra for
`Examples/FiniteLimitsNotIdempotentComplete.lean`.
-/

public section

namespace HigherToposTheory.ModTwoParity

noncomputable section

universe u

variable {A B C : Type u} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B]
  [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]

/-- The homology `ker d / im d` of an endomorphism `d` with `d ∘ d = 0`. -/
abbrev Homology (d : A →ₗ[ZMod 2] A) : Type u :=
  LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)

/-- The homology of `d` is finite-dimensional, and its dimension has the parity `a`. -/
@[expose] def HasParity (d : A →ₗ[ZMod 2] A) (a : ZMod 2) : Prop :=
  Module.Finite (ZMod 2) (Homology d) ∧ (Module.finrank (ZMod 2) (Homology d) : ZMod 2) = a

/-- The three dimensions in an exact triangle of vector spaces have even sum. -/
private theorem finrank_exact_triangle {f : A →ₗ[ZMod 2] B} {g : B →ₗ[ZMod 2] C}
    {h : C →ₗ[ZMod 2] A} (hfg : LinearMap.range f = LinearMap.ker g)
    (hgh : LinearMap.range g = LinearMap.ker h) (hhf : LinearMap.range h = LinearMap.ker f)
    [Module.Finite (ZMod 2) B] [Module.Finite (ZMod 2) C] :
    Module.Finite (ZMod 2) A ∧ (Module.finrank (ZMod 2) A : ZMod 2) =
      Module.finrank (ZMod 2) B + Module.finrank (ZMod 2) C := by
  have : Module.Finite (ZMod 2) (LinearMap.ker f) := hhf ▸ inferInstance
  have hA : Module.Finite (ZMod 2) A := by
    have : Module.Finite (ZMod 2) (A ⧸ LinearMap.ker f) :=
      Module.Finite.equiv f.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨hA, ?_⟩
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := h.finrank_range_add_finrank_ker
  rw [← hhf] at h₁
  rw [← hfg] at h₂
  rw [← hgh] at h₃
  rw [← h₁, ← h₂, ← h₃]
  push_cast
  have (x y z : ZMod 2) : x + y = z + x + (y + z) := by revert x y z; decide
  exact this _ _ _

/-- The map on homology induced by a chain map. -/
def homologyMap {d : A →ₗ[ZMod 2] A} {e : B →ₗ[ZMod 2] B} (f : A →ₗ[ZMod 2] B)
    (hf : ∀ a, f (d a) = e (f a)) : Homology d →ₗ[ZMod 2] Homology e :=
  Submodule.mapQ _ _ (f.restrict (p := LinearMap.ker d) (q := LinearMap.ker e) fun a ha ↦ by
    rw [LinearMap.mem_ker] at ha ⊢
    rw [← hf, ha, map_zero]) (by
      rintro ⟨_, _⟩ ⟨a, rfl⟩
      exact ⟨f a, (hf a).symm⟩)

variable {d : A →ₗ[ZMod 2] A} {e : B →ₗ[ZMod 2] B} {c : C →ₗ[ZMod 2] C}

/-- The class of a cycle. -/
abbrev cls (a : A) (ha : d a = 0) : Homology d := Submodule.Quotient.mk ⟨a, ha⟩

/-- A homology class vanishes if and only if its cycle is a boundary. -/
theorem cls_eq_zero_iff {a : A} {ha : d a = 0} : cls a ha = 0 ↔ ∃ b, d b = a :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cycles have the same class if and only if they differ by a boundary. -/
theorem cls_eq_iff {a a' : A} {ha : d a = 0} {ha' : d a' = 0} :
    cls a ha = cls a' ha' ↔ ∃ b, d b = a - a' :=
  Submodule.Quotient.eq _

/-- Every homology class is the class of a cycle. -/
theorem exists_cls (x : Homology d) : ∃ a ha, cls a ha = x := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨a, ha, rfl⟩

/-- The exact homology triangle of a short exact sequence of differential vector spaces. -/
private theorem exists_exact_triangle {i : A →ₗ[ZMod 2] B} {p : B →ₗ[ZMod 2] C}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : ∀ b, p b = 0 ↔ ∃ a, i a = b) (hid : ∀ a, i (d a) = e (i a))
    (hpe : ∀ b, p (e b) = c (p b)) (he : ∀ b, e (e b) = 0) :
    ∃ (f : Homology d →ₗ[ZMod 2] Homology e) (g : Homology e →ₗ[ZMod 2] Homology c)
      (h : Homology c →ₗ[ZMod 2] Homology d), LinearMap.range f = LinearMap.ker g ∧
        LinearMap.range g = LinearMap.ker h ∧ LinearMap.range h = LinearMap.ker f := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  replace hr (a : A) : r (i a) = a := LinearMap.congr_fun hr a
  replace hs (a : C) : p (s a) = a := LinearMap.congr_fun hs a
  have hpi (a : A) : p (i a) = 0 := (hip _).2 ⟨a, rfl⟩
  have key (z : B) (hz : p z = 0) : i (r z) = z := by
    obtain ⟨a, rfl⟩ := (hip _).1 hz
    rw [hr]
  let δ : Homology c →ₗ[ZMod 2] Homology d := Submodule.mapQ _ _
    (((r ∘ₗ e ∘ₗ s).domRestrict (LinearMap.ker c)).codRestrict (LinearMap.ker d) (by
      rintro ⟨z, hz⟩
      rw [LinearMap.mem_ker] at hz ⊢
      apply hi
      change i (d (r (e (s z)))) = i 0
      rw [hid, key _ (by rw [hpe, hs, hz]), he, map_zero])) (by
      rintro ⟨_, _⟩ ⟨z, rfl⟩
      -- `s (c z) - e (s z)` comes from `A`.
      refine ⟨r (s (c z) - e (s z)), hi ?_⟩
      change i (d (r _)) = i (r (e (s (c z))))
      rw [hid, key _ (by rw [map_sub, hs, hpe, hs, sub_self]), map_sub, he, sub_zero,
        key _ (by rw [hpe, hs, ← hs z, ← hpe, ← hpe, he, map_zero])])
  have hδ (z : C) (hz : c z = 0) (h) : δ (cls z hz) = cls (r (e (s z))) h := rfl
  refine ⟨homologyMap i hid, homologyMap p hpe, δ, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨b, hb, rfl⟩ := exists_cls x
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, rfl⟩ := exists_cls x
      rw [← hx]
      exact cls_eq_zero_iff.2 ⟨0, by rw [map_zero]; exact (hpi a).symm⟩
    · intro hx
      obtain ⟨z, hz⟩ := cls_eq_zero_iff.1 (show cls (p b) _ = 0 from hx)
      obtain ⟨a, ha⟩ := (hip (b - e (s z))).1 (by rw [map_sub, hpe, hs, hz, sub_self])
      refine ⟨cls a (hi ?_), cls_eq_iff.2 ⟨- s z, ?_⟩⟩
      · rw [hid, ha, map_sub, hb, he, sub_self, map_zero]
      · change _ = i a - b
        rw [ha, map_neg]
        abel
  · ext x
    obtain ⟨z, hz, rfl⟩ := exists_cls x
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨b, hb, rfl⟩ := exists_cls x
      rw [← hx]
      obtain ⟨a, ha⟩ := (hip (s (p b) - b)).1 (by rw [map_sub, hs, sub_self])
      refine cls_eq_zero_iff.2 ⟨a, hi ?_⟩
      change _ = i (r (e (s (p b))))
      rw [hid, ha, map_sub, hb, sub_zero, key]
      rw [hpe, hs, ← hpe, hb, map_zero]
    · intro hx
      obtain ⟨a, ha⟩ := cls_eq_zero_iff.1 (show cls (r (e (s z))) _ = 0 from hx)
      have h := congrArg i ha
      rw [hid, key _ (by rw [hpe, hs, hz])] at h
      refine ⟨cls (s z - i a) (by rw [map_sub, h, sub_self]), cls_eq_iff.2 ⟨0, ?_⟩⟩
      change _ = p (s z - i a) - z
      rw [map_sub, hs, hpi, sub_zero, sub_self, map_zero]
  · ext x
    obtain ⟨a, ha, rfl⟩ := exists_cls x
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨z, hz, rfl⟩ := exists_cls x
      rw [← hx]
      refine cls_eq_zero_iff.2 ⟨s z, ?_⟩
      exact (key _ (by rw [hpe, hs, hz])).symm
    · intro hx
      obtain ⟨b, hb⟩ := cls_eq_zero_iff.1 (show cls (i a) _ = 0 from hx)
      have hc : c (p b) = 0 := by rw [← hpe, hb, hpi]
      obtain ⟨a', ha'⟩ := (hip (s (p b) - b)).1 (by rw [map_sub, hs, sub_self])
      refine ⟨cls (p b) hc, cls_eq_iff.2 ⟨a', hi ?_⟩⟩
      rw [map_sub, hid, ha', map_sub, hb]
      change _ = i (r (e (s (p b)))) - i a
      rw [key _ (by rw [hpe, hs, hc])]

/-- In a short exact sequence of differential vector spaces, the parity of the homology of the
first term is the sum of the parities of the other two. -/
theorem HasParity.of_shortExact {i : A →ₗ[ZMod 2] B} {p : B →ₗ[ZMod 2] C}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : ∀ b, p b = 0 ↔ ∃ a, i a = b) (hid : ∀ a, i (d a) = e (i a))
    (hpe : ∀ b, p (e b) = c (p b)) (he : ∀ b, e (e b) = 0) {x y : ZMod 2}
    (hB : HasParity e x) (hC : HasParity c y) : HasParity d (x + y) := by
  obtain ⟨f, g, h, h₁, h₂, h₃⟩ := exists_exact_triangle hi hp hip hid hpe he
  obtain ⟨_, rfl⟩ := hB
  obtain ⟨_, rfl⟩ := hC
  exact finrank_exact_triangle h₁ h₂ h₃

/-- The homology of a product has the sum of the parities of the factors. -/
theorem HasParity.prodMap (hd : ∀ a, d (d a) = 0) (he : ∀ b, e (e b) = 0) {x y : ZMod 2}
    (hA : HasParity d x) (hB : HasParity e y) : HasParity (d.prodMap e) (x + y) := by
  obtain ⟨f, g, h, h₁, h₂, h₃⟩ := exists_exact_triangle (d := d) (e := d.prodMap e) (c := e)
    (i := LinearMap.inl (ZMod 2) A B) (p := LinearMap.snd (ZMod 2) A B) LinearMap.inl_injective
    LinearMap.snd_surjective (fun b ↦ ⟨fun hb ↦ ⟨b.1, Prod.ext rfl hb.symm⟩, by
      rintro ⟨a, rfl⟩
      rfl⟩) (fun a ↦ Prod.ext rfl (map_zero e).symm) (fun _ ↦ rfl)
      fun b ↦ Prod.ext (hd _) (he _)
  obtain ⟨_, rfl⟩ := hA
  obtain ⟨_, rfl⟩ := hB
  obtain ⟨hfin, h⟩ := finrank_exact_triangle h₂ h₃ h₁
  exact ⟨hfin, h.trans (add_comm _ _)⟩

/-- Let `q` be a chain map such that every element whose boundary lifts to a cycle lifts itself to
an element with this boundary. Then `q` is an isomorphism on homology. -/
theorem HasParity.iff_of_lift {q : B →ₗ[ZMod 2] C} (hq : ∀ b, q (e b) = c (q b))
    (h : ∀ x z, e z = 0 → q z = c x → ∃ b, q b = x ∧ e b = z) (a : ZMod 2) :
    HasParity e a ↔ HasParity c a := by
  let E : Homology e ≃ₗ[ZMod 2] Homology c := LinearEquiv.ofBijective (homologyMap q hq) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨z, hz, rfl⟩ := exists_cls x
      obtain ⟨y, hy⟩ := cls_eq_zero_iff.1 (show cls (q z) _ = 0 from hx)
      obtain ⟨b, -, hb⟩ := h y z hz hy.symm
      exact cls_eq_zero_iff.2 ⟨b, hb⟩
    · intro x
      obtain ⟨z, hz, rfl⟩ := exists_cls x
      obtain ⟨b, rfl, hb⟩ := h z 0 (map_zero _) ((map_zero _).trans hz.symm)
      exact ⟨cls b hb, rfl⟩)
  rw [HasParity, HasParity, E.finrank_eq, Module.Finite.equiv_iff E]

end

end HigherToposTheory.ModTwoParity
