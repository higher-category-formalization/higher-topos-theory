module

public import HigherToposTheory.Chapter7.WielandFiniteSite
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A disjoint cover of a finite continuous action by standard Wieland orbits

For the finite-site comparison in HTT Warning 7.2.2.31, a map from a standard
orbit onto the orbit of a point need not be injective. Its factorization
through the exact period of the point provides an orbit inclusion.
-/

public section

open CategoryTheory Limits Function FintypeCatDiscrete

namespace HigherToposTheory.WielandProfiniteSite

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

private theorem equivariant_apply {n : ℕ} {X : FiniteActions p}
    (f : (orbitActions p).obj ⟨n⟩ ⟶ X) (a : ℤ_[p]) (z : ZMod (p ^ n)) :
    f.hom.hom (PadicInt.toZModPow n a + z) = (X.obj.ρ (Multiplicative.ofAdd a)).asHom (f.hom.hom z) :=
  ConcreteCategory.congr_hom (f.hom.comm (Multiplicative.ofAdd a)) z

/-- Every equivariant map from a standard orbit factors through the actual
zero-translation projection to a smaller level and an injective equivariant
map. The smaller level may equal the original one. -/
theorem exists_injective_orbit_factor {X : FiniteActions p} {n : ℕ}
    (f : (orbitActions p).obj ⟨n⟩ ⟶ X) :
    ∃ (m : ℕ) (h : m ≤ n) (i : (orbitActions p).obj ⟨m⟩ ⟶ X),
      Injective i.hom.hom ∧ (orbitActions p).map (proj h) ≫ i = f := by
  let x := f.hom.hom (0 : ZMod (p ^ n))
  let s : X.obj.V → X.obj.V := (X.obj.ρ (Multiplicative.ofAdd (1 : ℤ_[p]))).asHom
  have iter (k : ℕ) : s^[k] x = f.hom.hom (k : ZMod (p ^ n)) := by
    induction k with
    | zero => rw [Nat.cast_zero]; rfl
    | succ k ih =>
      rw [iterate_succ_apply', ih]
      simpa only [map_one, Nat.cast_succ, add_comm] using (equivariant_apply p f 1 k).symm
  have per : IsPeriodicPt s (p ^ n) x := by
    change s^[p ^ n] x = x
    rw [iter, ZMod.natCast_self]
  obtain ⟨m, h, hm⟩ := (Nat.dvd_prime_pow hp.out).1 per.minimalPeriod_dvd
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let g (z : ZMod (p ^ m)) := s^[z.val] x
  have fac (z : ZMod (p ^ n)) : g ((proj (p := p) h).toFun z) = f.hom.hom z := by
    have hf := iter z.val
    rw [ZMod.natCast_zmod_val] at hf
    refine Eq.trans ?_ hf
    change s^[((proj (p := p) h).toFun z).val] x = s^[z.val] x
    have hz : (proj (p := p) h).toFun z = (z.val : ZMod (p ^ m)) := by
      rw [proj_toFun, ← map_natCast (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))), ZMod.natCast_zmod_val]
    rw [hz, ZMod.val_natCast, ← hm]
    exact iterate_mod_minimalPeriod_eq
  let i : (orbitActions p).obj ⟨m⟩ ⟶ X := ⟨{
    hom := FintypeCat.homMk g
    comm := fun a ↦ by
      ext z
      obtain ⟨w, rfl⟩ := surjective_hom (proj (p := p) h) z
      change g (PadicInt.toZModPow m a.toAdd + (proj h).toFun w) =
        (X.obj.ρ a).asHom (g ((proj h).toFun w))
      rw [← (proj (p := p) h).map_add_toZModPow, fac, fac]
      exact equivariant_apply p f a.toAdd w }⟩
  refine ⟨m, h, i, ?_, ?_⟩
  · intro a b hab
    apply ZMod.val_injective (p ^ m)
    exact iterate_injOn_Iio_minimalPeriod (by simpa only [Set.mem_Iio, hm] using a.val_lt)
      (by simpa only [Set.mem_Iio, hm] using b.val_lt) (show s^[a.val] x = s^[b.val] x from hab)
  · ext z
    exact fac z

/-- The image of an original orbit map is precisely the orbit of its value
at zero, as a subset of the underlying finite action. -/
theorem range_orbit_map {n : ℕ} {X : FiniteActions p} (f : (orbitActions p).obj ⟨n⟩ ⟶ X) :
    Set.range (fun z : ZMod (p ^ n) ↦ f.hom.hom z) =
      MulAction.orbit (Multiplicative ℤ_[p]) (f.hom.hom (0 : ZMod (p ^ n))) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Multiplicative.ofAdd (z.val : ℤ_[p]), ?_⟩
    change (X.obj.ρ (Multiplicative.ofAdd (z.val : ℤ_[p]))).asHom (f.hom.hom (0 : ZMod (p ^ n))) = f.hom.hom z
    simpa only [map_natCast, ZMod.natCast_zmod_val, add_zero] using
      (equivariant_apply p f (z.val : ℤ_[p]) 0).symm
  · rintro ⟨a, rfl⟩
    refine ⟨PadicInt.toZModPow n a.toAdd, ?_⟩
    change f.hom.hom _ = (X.obj.ρ a).asHom (f.hom.hom (0 : ZMod (p ^ n)))
    have he := equivariant_apply p f a.toAdd 0
    rw [add_zero] at he
    exact he

/-- A standard orbit embeds with image exactly the orbit through the named
point of a finite action. -/
theorem exists_injective_orbit_map (X : FiniteActions p) (x : X.obj.V) :
    ∃ (m : ℕ) (i : (orbitActions p).obj ⟨m⟩ ⟶ X),
      Injective i.hom.hom ∧ i.hom.hom (0 : ZMod (p ^ m)) = x := by
  obtain ⟨Y, f, hf⟩ := exists_orbit_map p X x
  obtain ⟨m, h, i, hi, hfac⟩ := exists_injective_orbit_factor p f
  have hh := congrArg (fun g : (orbitActions p).obj Y ⟶ X ↦ g.hom.hom (0 : ZMod (p ^ Y.level))) hfac
  change i.hom.hom ((proj (p := p) h).toFun 0) = _ at hh
  rw [proj_zero] at hh
  exact ⟨m, i, hi, hh.trans hf⟩

/-- The actual orbits of the underlying finite continuous action, on the chosen
small finite-action site. -/
abbrev finiteOrbitIndex (X : FiniteSite p) :=
  MulAction.orbitRel.Quotient (Multiplicative ℤ_[p]) ((finiteSiteEquiv p).functor.obj X).obj.V

/-- Each actual orbit in the small finite site is the range of an injective
map from one of the original standard orbits. -/
theorem exists_orbitInclusion_range (X : FiniteSite p) (c : finiteOrbitIndex p X) :
    ∃ (m : ℕ) (i : (orbitInclusion p).obj ⟨m⟩ ⟶ X),
      Injective ((finitePoints p).map i) ∧ Set.range ((finitePoints p).map i) = c.orbit := by
  induction c using Quotient.inductionOn with
  | h x =>
    let E := finiteSiteEquiv p
    obtain ⟨m, g, hg, hx⟩ := exists_injective_orbit_map p (E.functor.obj X) x
    let e := orbitComparison p ⟨m⟩
    let U := (Action.isContinuous FintypeCat.{0} (Multiplicative ℤ_[p])).ι ⋙
      forget (Action FintypeCat.{0} (Multiplicative ℤ_[p]))
    have hb : Bijective (U.map e.hom) := (U.mapIso e).toEquiv.bijective
    let i := E.functor.preimage (e.hom ≫ g)
    have hi : (finitePoints p).map i = U.map (e.hom ≫ g) := congrArg U.map (E.functor.map_preimage _)
    refine ⟨m, i, ?_, ?_⟩
    · rw [hi]
      exact hg.comp hb.injective
    · rw [hi]
      change Set.range ((fun z : ZMod (p ^ m) ↦ g.hom.hom z) ∘ (U.map e.hom)) = _
      rw [Set.range_comp, Set.range_eq_univ.mpr hb.surjective, Set.image_univ, range_orbit_map, hx]
      rfl

/-- The level of the standard orbit chosen for the specified orbit class. -/
def finiteOrbitLevel (X : FiniteSite p) (c : finiteOrbitIndex p X) : ℕ :=
  (exists_orbitInclusion_range p X c).choose

/-- The inclusion into the original finite-site object, indexed by an actual
orbit class. Its range is independent of the choice of parametrization. -/
def finiteOrbitι (X : FiniteSite p) (c : finiteOrbitIndex p X) :
    (orbitInclusion p).obj ⟨finiteOrbitLevel p X c⟩ ⟶ X :=
  (exists_orbitInclusion_range p X c).choose_spec.choose

theorem finiteOrbitι_injective (X : FiniteSite p) (c : finiteOrbitIndex p X) :
    Injective ((finitePoints p).map (finiteOrbitι p X c)) :=
  (exists_orbitInclusion_range p X c).choose_spec.choose_spec.1

theorem range_finiteOrbitι (X : FiniteSite p) (c : finiteOrbitIndex p X) :
    Set.range ((finitePoints p).map (finiteOrbitι p X c)) = c.orbit :=
  (exists_orbitInclusion_range p X c).choose_spec.choose_spec.2

instance (X : FiniteSite p) (c : finiteOrbitIndex p X) : Mono (finiteOrbitι p X c) :=
  (finitePoints p).mono_of_mono_map ((CategoryTheory.mono_iff_injective _).2 (finiteOrbitι_injective p X c))

/-- Every point is on the branch indexed by its own orbit class. -/
theorem finiteOrbitι_jointly_surjective (X : FiniteSite p) (x : (finitePoints p).obj X) :
    ∃ (c : finiteOrbitIndex p X) (z : (finitePoints p).obj _),
      (finitePoints p).map (finiteOrbitι p X c) z = x := by
  let c : finiteOrbitIndex p X := Quotient.mk (MulAction.orbitRel (Multiplicative ℤ_[p])
    ((finiteSiteEquiv p).functor.obj X).obj.V) x
  refine ⟨c, ?_⟩
  change x ∈ Set.range _
  rw [range_finiteOrbitι]
  exact MulAction.mem_orbit_self
    (show ((finiteSiteEquiv p).functor.obj X).obj.V from x)

/-- These original inclusions form a covering family, including the empty
family when the finite action has no points. -/
theorem finiteOrbitι_cover (X : FiniteSite p) :
    Sieve.ofArrows _ (finiteOrbitι p X) ∈ finiteTopology p X := by
  apply (mem_finiteTopology_iff p _).2
  intro x
  obtain ⟨c, z, hz⟩ := finiteOrbitι_jointly_surjective p X x
  exact ⟨_, _, Sieve.ofArrows_mk _ _ c, z, hz⟩

theorem disjoint_range_finiteOrbitι {X : FiniteSite p} {a b : finiteOrbitIndex p X} (h : a ≠ b) :
    Disjoint (Set.range ((finitePoints p).map (finiteOrbitι p X a)))
      (Set.range ((finitePoints p).map (finiteOrbitι p X b))) := by
  rw [range_finiteOrbitι, range_finiteOrbitι, Set.disjoint_left]
  intro x ha hb
  exact h ((MulAction.orbitRel.Quotient.mem_orbit.mp ha).symm.trans
    (MulAction.orbitRel.Quotient.mem_orbit.mp hb))

/-- A cone over two distinct branches has empty carrier, so the empty sieve
covers its source. This is the ordinary disjointness condition for descent. -/
theorem empty_cover_of_distinct_finiteOrbitι {X D : FiniteSite p} {a b : finiteOrbitIndex p X}
    (hab : a ≠ b) (u : D ⟶ _) (v : D ⟶ _)
    (h : u ≫ finiteOrbitι p X a = v ≫ finiteOrbitι p X b) : (⊥ : Sieve D) ∈ finiteTopology p D := by
  apply (mem_finiteTopology_iff p _).2
  intro z
  have eq := ConcreteCategory.congr_hom (congrArg (finitePoints p).map h) z
  rw [Functor.map_comp, Functor.map_comp] at eq
  exact False.elim (Set.disjoint_left.mp (disjoint_range_finiteOrbitι p hab)
    ⟨(finitePoints p).map u z, rfl⟩ ⟨(finitePoints p).map v z, eq.symm⟩)

end
end HigherToposTheory.WielandProfiniteSite
