module

public import HigherToposTheory.Chapter2.CartesianInitialObjects
import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Cartesian boundary lifting at a fiber-initial vertex

This proves HTT Lemma 2.4.4.8. Pull back over the bottom simplex and use
Lemma 2.4.4.7 to obtain initiality in the total space of that pullback.
The positive-boundary criterion then supplies the lift.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (boundaryFirstVertex)

private theorem isInitial_map_iso {A B : SSet.{u}} (e : A ≅ B) {x : A _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial A x) :
    LeanFormalizations.Quasicategories.IsInitial B (e.hom.app (op ⦋0⦌) x) :=
  LeanFormalizations.Quasicategories.IsFinal.map_iso hx (SSet.opFunctor.mapIso e)

private theorem isInitial_firstStdSimplexVertex (n : ℕ) :
    LeanFormalizations.Quasicategories.IsInitial (Δ[n] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0) := by
  let e := stdSimplex.isoNerve.{u} n
  let first : ULift.{u} (Fin (n + 1)) := ⟨0⟩
  have h := (isInitial_nerve_iff_nonempty_isInitial first).2
    ⟨Limits.IsInitial.ofUniqueHom (fun a ↦ homOfLE (ULift.up_le.2 (Fin.zero_le a.down)))
      fun _ _ ↦ Subsingleton.elim _ _⟩
  have he : e.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm first :=
    ComposableArrows.ext₀ rfl
  have h' := isInitial_map_iso e.symm h
  rwa [← he, Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'

/-- Strong-initiality form of HTT Lemma 2.4.4.8. A positive boundary square
over a Cartesian fibration lifts if its first vertex is initial in the strict fiber. -/
theorem IsCartesianFibration.hasLift_boundary_of_isInitial_strictFiber {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) {n : ℕ}
    {f₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X} {g : (Δ[n + 1] : SSet.{u}) ⟶ S}
    (sq : CommSq f₀ ∂Δ[n + 1].ι p g)
    (hfiber : LeanFormalizations.Quasicategories.IsInitial _
      (strictFiberVertex p (f₀.app (op ⦋0⦌) (boundaryFirstVertex n)) rfl)) :
    sq.HasLift := by
  let q := pullback.snd p g
  let f₁ := pullback.lift f₀ ∂Δ[n + 1].ι sq.w
  let z := f₁.app (op ⦋0⦌) (boundaryFirstVertex n)
  let x := f₀.app (op ⦋0⦌) (boundaryFirstVertex n)
  have hz₁ : (pullback.fst p g).app (op ⦋0⦌) z = x :=
    ConcreteCategory.congr_hom (congr_app (pullback.lift_fst f₀ ∂Δ[n + 1].ι sq.w) (op ⦋0⦌)) _
  have hz₂ : q.app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 0 :=
    ConcreteCategory.congr_hom (congr_app (pullback.lift_snd f₀ ∂Δ[n + 1].ι sq.w) (op ⦋0⦌)) _
  let b : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := SSet.const (q.app (op ⦋0⦌) z)
  let b₀ : (Δ[0] : SSet.{u}) ⟶ S := SSet.const (p.app (op ⦋0⦌) x)
  have hbg : b ≫ g = b₀ := by
    change SSet.const (q.app (op ⦋0⦌) z) ≫ g = _
    rw [SSet.const_comp]
    exact congrArg SSet.const
      ((ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p) (g := g)) (op ⦋0⦌))
        z).symm.trans (congrArg (p.app (op ⦋0⦌)) hz₁))
  -- Pasting identifies the two strict fibers and their projections to `X`.
  have hpaste := ((IsPullback.of_hasPullback q b).flip.paste_vert
    (IsPullback.of_hasPullback p g).flip).flip
  rw [hbg] at hpaste
  let e := hpaste.isoPullback
  have he : e.hom.app (op ⦋0⦌) (strictFiberVertex q z rfl) = strictFiberVertex p x rfl := by
    simp only [strictFiberVertex, ← yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    apply pullback.hom_ext
    · simp only [Category.assoc, e, hpaste.isoPullback_hom_fst]
      rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.const_comp, hz₁]
    · simp only [Category.assoc, e, hpaste.isoPullback_hom_snd]
      rw [pullback.lift_snd, pullback.lift_snd]
  have h₁ := isInitial_map_iso e.symm hfiber
  rw [← he, Iso.symm_hom, Iso.hom_inv_id_app_apply] at h₁
  have hq : IsCartesianFibration q := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p g) hp
  have hz := hq.isInitial_of_isInitial_strictFiber z
    (hz₂ ▸ isInitial_firstStdSimplexVertex (n + 1)) h₁
  obtain ⟨l, hl⟩ := (LeanFormalizations.Quasicategories.isInitial_iff_boundary.1 hz) n f₁ rfl
  -- An endomorphism of a standard simplex is determined by its vertices,
  -- all of which lie on this positive-dimensional boundary.
  have hlq : l ≫ q = 𝟙 _ := by
    apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_of_surjective_vertices
      (∂Δ[n + 1]).ι
      (LeanFormalizations.Quasicategories.surjective_vertices_boundary_ι (Nat.succ_pos n))
    rw [← Category.assoc, hl, Category.comp_id]
    exact pullback.lift_snd f₀ ∂Δ[n + 1].ι sq.w
  refine CommSq.HasLift.mk' ⟨l ≫ pullback.fst p g, ?_, ?_⟩
  · rw [← Category.assoc, hl, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ g) hlq |>.trans (Category.id_comp _)

/-- HTT Lemma 2.4.4.8. Initiality of the first boundary vertex in its strict
fiber suffices for the lift over the given simplex. -/
theorem IsCartesianFibration.hasLift_boundary_of_isHInitial_strictFiber {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) {n : ℕ}
    {f₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ X} {g : (Δ[n + 1] : SSet.{u}) ⟶ S}
    (sq : CommSq f₀ ∂Δ[n + 1].ι p g)
    (hfiber : SimplicialMap.IsHInitial
      (strictFiberVertex p (f₀.app (op ⦋0⦌) (boundaryFirstVertex n)) rfl)) :
    sq.HasLift := by
  let := hp.innerFibration
  let x := f₀.app (op ⦋0⦌) (boundaryFirstVertex n)
  let := SSet.quasicategory_of_innerFibration
    (pullback.snd p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ S))
  exact hp.hasLift_boundary_of_isInitial_strictFiber sq
    ((SimplicialMap.isHInitial_iff_isInitial _).1 hfiber)

end HigherToposTheory

end
