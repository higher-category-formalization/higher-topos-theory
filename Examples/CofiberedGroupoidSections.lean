module

import HigherToposTheory.Chapter2.CofiberedGroupoidSections
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! Witnesses for the converse of HTT Example 2.1.1.2 (HTT §2.1.1). Run with
`lake env lean -DwarningAsError=true Examples/CofiberedGroupoidSections.lean` after building
the Book.

* The constant functor from a point to `Fin 2` at `0` has groupoid fibers but is not cofibered
  in groupoids, so the statement that fibers are groupoids has no converse. It has no section
  over any undercategory, so evaluation at the identity is not essentially surjective and the
  comparison from the Grothendieck construction of the sections is not an equivalence. The
  hypothesis of `UnderSection.eval_isEquivalence` and `underSectionComparison_isEquivalence`
  cannot be dropped.
* The reduction `ℤ → ℤ/2`, as a functor of one-object categories, is cofibered in groupoids.
  Its fiber is a groupoid with a non-identity automorphism, given by `2`, and this automorphism
  extends to a non-identity automorphism of a section. Example 2.1.1.2 applies to the strict
  functor of sections, which closes the round trip for small categories. -/

open CategoryTheory Functor HigherToposTheory

namespace CofiberedGroupoidSectionsTests

/-! ### Groupoid fibers without lifts -/

/-- The constant functor at `0 : Fin 2` from the one-point category. -/
abbrev pointToZero : Discrete PUnit.{1} ⥤ Fin 2 := (Functor.const _).obj 0

/-- Every fiber of the constant functor is a groupoid. -/
theorem isGroupoid_fiber_pointToZero (d : Fin 2) : IsGroupoid (pointToZero.Fiber d) where
  all_isIso {a b} φ := by
    have : pointToZero.IsHomLift (𝟙 d) φ.1 := φ.2
    refine ⟨⟨⟨inv φ.1, inferInstance⟩, ?_, ?_⟩⟩
    · exact Subtype.ext (IsIso.hom_inv_id φ.1)
    · exact Subtype.ext (IsIso.inv_hom_id φ.1)

/-- The constant functor has no section over any undercategory: a section would send the
arrow to `1` to an object over `1`. -/
theorem isEmpty_underSection_pointToZero (d : Fin 2) : IsEmpty (UnderSection pointToZero d) where
  false G := by
    have h : (0 : Fin 2) = Fin.last 1 :=
      G.obj_eq (Under.mk (homOfLE (Fin.le_last d) : d ⟶ Fin.last 1))
    exact absurd h (by decide)

/-- The constant functor is not cofibered in groupoids. -/
theorem not_cofiberedInGroupoids_pointToZero : ¬ CofiberedInGroupoids pointToZero := by
  intro h
  obtain ⟨G, -⟩ := (UnderSection.eval_essSurj h 0).mem_essImage ⟨⟨⟨⟩⟩, rfl⟩
  exact (isEmpty_underSection_pointToZero 0).false G

/-- Without the hypothesis, the comparison from the Grothendieck construction of the sections
is not an equivalence: its source is empty and its target is not. -/
theorem not_essSurj_underSectionComparison_pointToZero :
    ¬ (underSectionComparison pointToZero).EssSurj := by
  intro h
  obtain ⟨X, -⟩ := h.mem_essImage ⟨⟨⟩⟩
  exact (isEmpty_underSection_pointToZero X.base).false X.fiber

/-! ### The reduction `ℤ → ℤ/2` -/

/-- Reduction modulo two as a homomorphism of multiplicative groups. -/
abbrev reduction : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  (Int.castAddHom (ZMod 2)).toMultiplicative

theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective x.toAdd
  exact ⟨Multiplicative.ofAdd n, congrArg Multiplicative.ofAdd hn⟩

/-- The functor of one-object categories given by reduction modulo two. -/
abbrev reductionFunctor : SingleObj (Multiplicative ℤ) ⥤ SingleObj (Multiplicative (ZMod 2)) :=
  SingleObj.mapHom _ _ reduction

/-- The reduction functor is cofibered in groupoids. The argument is the one for an arbitrary
surjective group homomorphism in `Chapter7/WielandCyclicInduction`, repeated here so that this
file imports only the module under test. -/
theorem cofiberedInGroupoids_reductionFunctor : CofiberedInGroupoids reductionFunctor := by
  constructor
  · intro x y m
    obtain ⟨g, hg⟩ := reduction_surjective m
    refine ⟨SingleObj.star _, g, rfl, ?_⟩
    simpa [SingleObj.mapHom] using hg
  · intro x y a z
    constructor
    · intro k₁ k₂ he
      have hcomp : a ≫ k₁ = a ≫ k₂ := congrArg (fun p => p.val.1) he
      rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at hcomp
      exact mul_right_cancel (G := Multiplicative ℤ) hcomp
    · rintro ⟨⟨g, h⟩, hh⟩
      let g' : Multiplicative ℤ := g
      let a' : Multiplicative ℤ := a
      let k : y ⟶ z := show Multiplicative ℤ from g' * a'⁻¹
      have hak : a ≫ k = g := by
        change g' * a'⁻¹ * a' = g'
        rw [mul_assoc, inv_mul_cancel, mul_one]
      have hfk : reductionFunctor.map k = h := by
        have h1 : reductionFunctor.map a ≫ reductionFunctor.map k =
            reductionFunctor.map a ≫ h := by
          rw [← Functor.map_comp, hak, hh]
        rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at h1
        exact mul_right_cancel (G := Multiplicative (ZMod 2)) h1
      exact ⟨k, Subtype.ext (Prod.ext hak hfk)⟩

/-- The object of the fiber. -/
abbrev fiberPoint : reductionFunctor.Fiber (SingleObj.star (Multiplicative (ZMod 2))) :=
  ⟨SingleObj.star _, rfl⟩

/-- The integer `2` is an automorphism of the fiber. -/
def two : fiberPoint ⟶ fiberPoint :=
  let t : SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ) :=
    show Multiplicative ℤ from Multiplicative.ofAdd (2 : ℤ)
  have h : reductionFunctor.map t = 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) := by
    change Multiplicative.ofAdd (((2 : ℤ) : ZMod 2)) = 1
    decide
  ⟨t, h ▸ (inferInstance : reductionFunctor.IsHomLift (reductionFunctor.map t) t)⟩

/-- The fiber is not a discrete groupoid. -/
theorem two_ne_id : two ≠ 𝟙 fiberPoint := by
  intro h
  have h' : (Multiplicative.ofAdd (2 : ℤ) : Multiplicative ℤ) = 1 := congrArg Subtype.val h
  exact absurd (Multiplicative.ofAdd.injective h') (by decide)

/-- Some section over the undercategory has a non-identity automorphism: sections form a
groupoid that is not discrete. -/
theorem exists_section_automorphism_ne_id :
    ∃ (G : UnderSection reductionFunctor (SingleObj.star (Multiplicative (ZMod 2))))
      (α : G ⟶ G), α ≠ 𝟙 G := by
  have hF := cofiberedInGroupoids_reductionFunctor
  have := UnderSection.eval_full hF (SingleObj.star (Multiplicative (ZMod 2)))
  obtain ⟨G, ⟨e⟩⟩ :=
    (UnderSection.eval_essSurj hF (SingleObj.star (Multiplicative (ZMod 2)))).mem_essImage fiberPoint
  obtain ⟨α, hα⟩ := (UnderSection.eval reductionFunctor (SingleObj.star _)).map_surjective
    (e.hom ≫ two ≫ e.inv)
  refine ⟨G, α, fun h ↦ two_ne_id ?_⟩
  rw [h, CategoryTheory.Functor.map_id] at hα
  have h₁ : e.inv ≫ (e.hom ≫ two ≫ e.inv) ≫ e.hom = two := by simp
  rw [← h₁, ← hα]
  simp

/-- For small categories, Example 2.1.1.2 applies to the strict functor of sections, whose
Grothendieck construction is equivalent to the given category over the base. -/
example : CofiberedInGroupoids (Grothendieck.forget
    (underSectionGroupoids cofiberedInGroupoids_reductionFunctor ⋙ Grpd.forgetToCat)) :=
  cofiberedInGroupoids_grothendieck_forget _

end CofiberedGroupoidSectionsTests
