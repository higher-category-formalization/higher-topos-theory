module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Relative coskeleta of Kan fibrations

Let `f : X ⟶ Y` be a map of simplicial sets and let `m` be a natural number. The relative
coskeleton of `f` is the pullback

`Z = Y ×_{cosk_m Y} cosk_m X`,

so that `f` factors as `X ⟶ Z ⟶ Y`. A `k`-simplex of `Z` is a `k`-simplex `y` of `Y` with a lift of
the `m`-skeleton of `y` to `X`. Hence `X ⟶ Z` is bijective on simplices of dimension at most `m`,
and `Z ⟶ Y` has the right lifting property against `∂Δ[k] ⟶ Δ[k]` for `k > m`. If `f` is a Kan
fibration, then so is `Z ⟶ Y` (`exists_relativeCoskeletonFactorization`).

This is one of the forms of the Moore-Postnikov factorization of a map of spaces, compare
[HTT Example 5.2.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391). It is used in
`Chapter7/SpacesConnectiveTruncatedFactorization.lean` to factor a map of spaces into an
`m`-connective map followed by an `(m - 1)`-truncated one.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y : SSet.{u}}

/-- The unit `X ⟶ cosk_m X` is bijective on simplices of dimension at most `m`. -/
private theorem isIso_coskAdj_unit_app_app (X : SSet.{u}) {m k : ℕ} (hk : k ≤ m) :
    IsIso (((coskAdj m).unit.app X).app (op ⦋k⦌)) := by
  have h : IsIso ((truncation m).map ((coskAdj m).unit.app X)) := by
    have e := (coskAdj m).left_triangle_components X
    have : IsIso ((truncation m).map ((coskAdj m).unit.app X) ≫
        (coskAdj m).counit.app ((truncation m).obj X)) := by
      rw [e]
      exact inferInstanceAs (IsIso (𝟙 ((truncation m).obj X)))
    exact IsIso.of_isIso_comp_right _ ((coskAdj m).counit.app ((truncation m).obj X))
  exact (NatTrans.isIso_iff_isIso_app _).1 h (op ⟨⦋k⦌, hk⟩)

/-- A map which is an isomorphism on simplices of dimension at most `m` has the left lifting
property against maps of `m`-coskeleta. -/
private theorem hasLiftingProperty_cosk_map {A B : SSet.{u}} (i : A ⟶ B) (f : X ⟶ Y) {m : ℕ}
    (hi : ∀ k ≤ m, IsIso (i.app (op ⦋k⦌))) : HasLiftingProperty i ((cosk m).map f) := by
  change HasLiftingProperty i ((Truncated.cosk m).map ((truncation m).map f))
  rw [← (coskAdj m).hasLiftingProperty_iff]
  have : IsIso ((truncation m).map i) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨⟨k⟩, hk⟩⟩
    exact hi k hk
  infer_instance

/-- A simplicial subset containing all simplices of dimension at most `m`. -/
private theorem isIso_subcomplex_ι_app {B : SSet.{u}} (A : B.Subcomplex) {k : ℕ}
    (h : A.obj (op ⦋k⦌) = Set.univ) : IsIso (A.ι.app (op ⦋k⦌)) := by
  rw [isIso_iff_bijective]
  exact ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, h ▸ Set.mem_univ b⟩, rfl⟩⟩

section Horns

variable {Z : SSet.{u}}

/-- Lifting horns along a map which is bijective on simplices of small dimension. -/
private theorem exists_horn_lift (g : X ⟶ Z) {n : ℕ}
    (hg : ∀ k ≤ n, Function.Bijective (g.app (op ⦋k⦌))) (i : Fin (n + 2))
    (a : (Λ[n + 1, i] : SSet.{u}) ⟶ Z) : ∃ a' : (Λ[n + 1, i] : SSet.{u}) ⟶ X, a' ≫ g = a := by
  have hb (k : ℕ) (hk : k ≤ n) :
      Function.Bijective fun x : (Δ[k] : SSet.{u}) ⟶ X ↦ x ≫ g := by
    have h : (fun x : (Δ[k] : SSet.{u}) ⟶ X ↦ x ≫ g) =
        SSet.yonedaEquiv.symm ∘ g.app (op ⦋k⦌) ∘ SSet.yonedaEquiv := by
      funext x
      apply SSet.yonedaEquiv.injective
      simp [SSet.yonedaEquiv_comp]
    rw [h]
    exact SSet.yonedaEquiv.symm.bijective.comp ((hg k hk).comp SSet.yonedaEquiv.bijective)
  choose x hx using fun (j : Fin (n + 2)) (hj : j ≠ i) ↦ (hb n le_rfl).2 (horn.ι i j hj ≫ a)
  have hc : horn.IsCompatible x := by
    obtain _ | n := n
    · trivial
    · have h := horn.IsCompatible.of_hom a
      rw [horn.isCompatible_iff] at h ⊢
      intro j k hj hk hjk
      apply (hb n (Nat.le_succ n)).1
      have e := h j k hj hk hjk
      simp only [← hx] at e
      simpa using e
  obtain ⟨a', ha'⟩ := hc.exists_desc
  refine ⟨a', horn.hom_ext' fun j hj ↦ ?_⟩
  rw [← Category.assoc, ha']
  exact hx j hj

end Horns

/-- **Relative coskeleta.** Let `f : X ⟶ Y` be a Kan fibration and let `m : ℕ`. Then `f` factors as
a map `g : X ⟶ Z` which is bijective on simplices of dimension at most `m`, followed by a Kan
fibration `p : Z ⟶ Y` with the right lifting property against `∂Δ[k] ⟶ Δ[k]` for `k > m`. -/
theorem exists_relativeCoskeletonFactorization (f : X ⟶ Y) [Fibration f] (m : ℕ) :
    ∃ (Z : SSet.{u}) (g : X ⟶ Z) (p : Z ⟶ Y), g ≫ p = f ∧ Fibration p ∧
      (∀ k ≤ m, Function.Bijective (g.app (op ⦋k⦌))) ∧
        ∀ k > m, HasLiftingProperty (boundary.{u} k).ι p := by
  let ηX := (coskAdj m).unit.app X
  let ηY := (coskAdj m).unit.app Y
  have w : f ≫ ηY = ηX ≫ (cosk m).map f := (coskAdj m).unit.naturality f
  let p := pullback.fst ηY ((cosk m).map f)
  let q := pullback.snd ηY ((cosk m).map f)
  let g : X ⟶ pullback ηY ((cosk m).map f) := pullback.lift f ηX w
  have hg : ∀ k ≤ m, Function.Bijective (g.app (op ⦋k⦌)) := by
    intro k hk
    rw [← isIso_iff_bijective]
    have hX := isIso_coskAdj_unit_app_app X hk
    have hY : IsIso (((evaluation _ _).obj (op ⦋k⦌)).map ηY) := isIso_coskAdj_unit_app_app Y hk
    have hq : IsIso (q.app (op ⦋k⦌)) :=
      ((IsPullback.of_hasPullback ηY ((cosk m).map f)).map
        ((evaluation _ _).obj (op ⦋k⦌))).isIso_snd_of_isIso
    have e : g.app (op ⦋k⦌) ≫ q.app (op ⦋k⦌) = ηX.app (op ⦋k⦌) :=
      congr_app (pullback.lift_snd f ηX w) (op ⦋k⦌)
    have : IsIso (g.app (op ⦋k⦌) ≫ q.app (op ⦋k⦌)) := e ▸ hX
    exact IsIso.of_isIso_comp_right _ (q.app (op ⦋k⦌))
  have hp {A B : SSet.{u}} (i : A ⟶ B) (hi : ∀ k ≤ m, IsIso (i.app (op ⦋k⦌))) :
      HasLiftingProperty i p :=
    have := hasLiftingProperty_cosk_map i f hi
    (IsPullback.of_hasPullback ηY ((cosk m).map f)).flip.hasLiftingProperty i
  refine ⟨_, g, p, pullback.lift_fst _ _ _, ?_, hg, fun k hk ↦ hp _ fun j hj ↦
    isIso_subcomplex_ι_app _ (boundary_obj_eq_univ j k (by omega))⟩
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  rcases Nat.lt_or_ge m n with hn | hn
  · exact hp _ fun j hj ↦ isIso_subcomplex_ι_app _ (horn_obj_eq_univ i j (by omega))
  · refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨a', rfl⟩ := exists_horn_lift g (fun k hk ↦ hg k (hk.trans hn)) i a
    have sq' : CommSq a' (horn (n + 1) i).ι f b :=
      ⟨by rw [← sq.w, Category.assoc, pullback.lift_fst]⟩
    obtain ⟨l⟩ := (inferInstance : sq'.HasLift).exists_lift
    refine ⟨⟨l.l ≫ g, by rw [← Category.assoc, l.fac_left], ?_⟩⟩
    rw [Category.assoc, pullback.lift_fst, l.fac_right]

end

end HigherToposTheory
