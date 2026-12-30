module

import HigherToposTheory.Chapter1.EffectiveUnionLifting
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Types.Monomorphisms

/-! A Boolean row extends to the whole Boolean square by effective-union lifting.
Singletons detect proper subobjects, and the two choices of row give different
monomorphisms and lifting squares. -/

open CategoryTheory Limits

namespace HigherToposTheory.Examples.EffectiveUnionLifting

private theorem union_mono {U V W : Type} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g] :
    Mono (pushout.desc f g pullback.condition) :=
  Types.mono_of_isPushout_of_isPullback
    (IsPushout.of_hasPushout (pullback.fst f g) (pullback.snd f g))
    (IsPullback.of_hasPullback f g)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
    (fun _ _ _ _ h ↦ (mono_iff_injective g).mp inferInstance h)

private theorem point_detects {W : Type} (S : Subobject W) (hS : S ≠ ⊤) :
    ∃ (V : Type) (t : V ⟶ W) (_ : Mono t), Subsingleton V ∧ ¬ Subobject.mk t ≤ S := by
  classical
  have hmiss : ¬ Function.Surjective S.arrow := fun hs ↦
    hS ((Subobject.isIso_arrow_iff_eq_top S).mp
      ((isIso_iff_bijective S.arrow).mpr ⟨(mono_iff_injective _).mp inferInstance, hs⟩))
  obtain ⟨w, hw⟩ := not_forall.mp hmiss
  let t : PUnit ⟶ W := ↾fun _ ↦ w
  let : Mono t := (mono_iff_injective t).mpr fun _ _ _ ↦ Subsingleton.elim _ _
  refine ⟨PUnit, t, inferInstance, inferInstance, fun h ↦ hw ?_⟩
  exact ⟨Subobject.ofMkLE t S h PUnit.unit,
    types_congr_hom (Subobject.ofMkLE_arrow h) PUnit.unit⟩

private def projection : Bool × Bool ⟶ Bool := ↾Prod.fst

private theorem lifts_into_subsingleton {U V : Type} (f : U ⟶ V) [Mono f]
    (hV : Subsingleton V) : HasLiftingProperty f projection := by
  constructor
  intro u v sq
  by_cases hU : Nonempty U
  · obtain ⟨x₀⟩ := hU
    have comm := types_congr_hom sq.w x₀
    refine ⟨⟨↾fun _ ↦ u x₀, ?_, ?_⟩⟩
    · apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (fun y ↦ u y) ((mono_iff_injective f).mp inferInstance (hV.elim _ _))
    · apply ConcreteCategory.hom_ext
      intro y
      exact comm.trans (congrArg (fun z ↦ v z) (hV.elim _ _))
  · refine ⟨⟨↾fun y ↦ (v y, false), ?_, rfl⟩⟩
    apply ConcreteCategory.hom_ext
    exact fun x ↦ (hU ⟨x⟩).elim

private def row (side : Bool) : Bool ⟶ Bool × Bool := ↾fun a ↦ (a, side)

private instance rowMono (side : Bool) : Mono (row side) :=
  (mono_iff_injective _).mpr fun _ _ h ↦ congrArg Prod.fst h

private def upper (side : Bool) : Bool ⟶ Bool × Bool := ↾fun a ↦ (a, a ^^ side)

private def lower (side : Bool) : Bool × Bool ⟶ Bool :=
  ↾fun x ↦ if x.2 = side then x.1 else !x.1

/-- The lift agrees with the prescribed values on the chosen row. The square also
forces the first coordinate on the other row, which lies outside the given subobject. -/
private theorem rowExtension (side : Bool) :
    Subobject.mk (row side) < ⊤ ∧
      ∃ d : Bool × Bool ⟶ Bool × Bool,
        (∀ a, d (a, side) = (a, a ^^ side)) ∧
        (∀ a, (d (a, !side)).1 = !a) := by
  refine ⟨lt_of_le_of_ne le_top ?_, ?_⟩
  · intro h
    have hIso := (Subobject.isIso_iff_mk_eq_top _).mpr h
    obtain ⟨_, ha⟩ := ((isIso_iff_bijective _).mp hIso).2 (false, !side)
    have he : side = !side := congrArg Prod.snd ha
    cases side <;> contradiction
  · let sq : CommSq (upper side) (row side) projection (lower side) := ⟨by
      apply ConcreteCategory.hom_ext
      intro a
      change a = (if side = side then a else !a)
      simp⟩
    let : HasLiftingProperty (row side) projection :=
      hasLiftingProperty_mono_of_effectiveUnions Subsingleton projection
        union_mono point_detects lifts_into_subsingleton (row side)
    refine ⟨sq.lift, fun a ↦ types_congr_hom sq.fac_left a, ?_⟩
    intro a
    have h := types_congr_hom sq.fac_right (a, !side)
    change (sq.lift (a, !side)).1 = (if (!side) = side then a else !a) at h
    have hNe : (!side) ≠ side := by cases side <;> decide
    simpa only [ite_eq_right hNe] using h

end HigherToposTheory.Examples.EffectiveUnionLifting
