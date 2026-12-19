module

public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import Mathlib.CategoryTheory.ShrinkYoneda
import HigherToposTheory.Chapter1.SimplicialNerve

/-!
# Small total spaces for the classifier of pointed spaces

Over a specified simplex of the nerve of small spaces, every vertex of the
corresponding pointed simplex is determined. With fixed object assignments,
the possible enriched functors form a small type because all enriched homs
are small. Thus pulling back pointed spaces over a degreewise small diagram
again gives a degreewise small simplicial set.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- A degreewise small simplicial set is isomorphic to the universe lift of
its degreewise shrinking. -/
def simplicialShrinkLiftIso (X : SSet.{u + 1}) [FunctorToTypes.Small.{u} X] :
    (SSet.uliftFunctor.{u + 1, u}).obj (FunctorToTypes.shrink.{u} X) ≅ X :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink (X.obj d)).symm).toIso) (by
    intro d e f
    ext x
    exact (Equiv.symm_apply_apply (equivShrink (X.obj e)) _))

private theorem small_of_fixed_objects {C : Type u} {D : Type v}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    {A : Type*} (f : A → EnrichedFunctor SSet.{u} C D) (hf : Function.Injective f)
    (h : ∀ a b x, (f a).obj x = (f b).obj x) : Small.{u} A := by
  classical
  by_cases hA : Nonempty A
  · let a₀ := Classical.choice hA
    let D' (x y : C) := ((x ⟶[SSet.{u}] y) ⟶ ((f a₀).obj x ⟶[SSet.{u}] (f a₀).obj y))
    let encode (a : A) : ∀ x y, D' x y := fun x y ↦
      (f a).map x y ≫ eqToHom (by rw [h a a₀ x, h a a₀ y])
    apply small_of_injective (f := encode)
    intro a b hab
    apply hf
    apply EnrichedFunctor.ext _ (h a b)
    intro x y
    apply (cancel_mono (eqToHom (show ((f b).obj x ⟶[SSet.{u}] (f b).obj y) =
      ((f a₀).obj x ⟶[SSet.{u}] (f a₀).obj y) by rw [h b a₀ x, h b a₀ y]))).1
    rw [Category.assoc, eqToHom_trans]
    exact congrFun (congrFun hab x) y
  · let : IsEmpty A := not_nonempty_iff.mp hA
    exact small_of_injective (f := fun _ : A ↦ PUnit.unit) (fun a _ _ ↦ isEmptyElim a)

private theorem small_pointJoinExtensions {D : Type v} [Category.{u} D] [SimplicialCategory D]
    (n : ℕ) (a : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve D)
    (b : (Δ[n] : SSet.{max u v}) ⟶ SimplicialNerve D) :
    Small.{u} {f : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[n] ⟶ SimplicialNerve D //
      simplicialJoinInl Δ[0] Δ[n] ≫ f = a ∧ simplicialJoinInr Δ[0] Δ[n] ≫ f = b} := by
  let J := simplicialJoinStdIso.{max u v} 0 n
  let extend (f : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[n] ⟶ SimplicialNerve D) :=
    simplicialNerveHomSimplexEquiv D (0 + n + 1) (J.inv ≫ f)
  refine small_of_fixed_objects (fun f ↦ extend f.val) ?_ ?_
  · intro f g e
    exact Subtype.ext ((cancel_epi J.inv).1 ((simplicialNerveHomSimplexEquiv D _).injective e))
  · intro f g x
    let l := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌
    let r := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌
    have hl (m : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[n] ⟶ SimplicialNerve D) :
        SSet.stdSimplex.map l ≫ J.inv ≫ m = simplicialJoinInl Δ[0] Δ[n] ≫ m := by
      rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]
    have hr (m : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[n] ⟶ SimplicialNerve D) :
        SSet.stdSimplex.map r ≫ J.inv ≫ m = simplicialJoinInr Δ[0] Δ[n] ≫ m := by
      rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
    have h₀ : (SimplicialThickening.functor l.toOrderHom.uliftMap).comp SSet.{u} (extend f.val) =
        (SimplicialThickening.functor l.toOrderHom.uliftMap).comp SSet.{u} (extend g.val) := by
      dsimp only [extend]
      rw [← simplicialNerveHomSimplexEquiv_naturality, ← simplicialNerveHomSimplexEquiv_naturality,
        hl, hl, f.property.1, g.property.1]
    have h₁ : (SimplicialThickening.functor r.toOrderHom.uliftMap).comp SSet.{u} (extend f.val) =
        (SimplicialThickening.functor r.toOrderHom.uliftMap).comp SSet.{u} (extend g.val) := by
      dsimp only [extend]
      rw [← simplicialNerveHomSimplexEquiv_naturality, ← simplicialNerveHomSimplexEquiv_naturality,
        hr, hr, f.property.2, g.property.2]
    obtain ⟨⟨x⟩⟩ := x
    refine Fin.cases ?_ (fun j ↦ ?_) x
    · have h := congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) h₀
      have he : l.toOrderHom 0 = 0 := by
        apply Fin.ext
        rw [AugmentedSimplexCategory.inl'_eval]
        rfl
      change (extend f.val).obj ⟨⟨l.toOrderHom 0⟩⟩ =
        (extend g.val).obj ⟨⟨l.toOrderHom 0⟩⟩ at h
      rwa [he] at h
    · let j' : Fin (n + 1) := j.cast (by simp)
      have h := congrArg (fun F ↦ F.obj ⟨⟨j'⟩⟩) h₁
      have he : r.toOrderHom j' = j.succ := by
        apply Fin.ext
        rw [AugmentedSimplexCategory.inr'_eval]
        change 1 + j.val = j.val + 1
        omega
      change (extend f.val).obj ⟨⟨r.toOrderHom j'⟩⟩ =
        (extend g.val).obj ⟨⟨r.toOrderHom j'⟩⟩ at h
      rwa [he] at h

set_option backward.isDefEq.respectTransparency false in
/-- Each degree of the actual pointed-spaces pullback over a small diagram
is small in the universe of the spaces being classified. -/
theorem small_pointedSpacesPullback_degree {B : SSet.{u + 1}} (b : B ⟶ spaces.{u})
    (d : SimplexCategoryᵒᵖ) [Small.{u} (B.obj d)] :
    Small.{u} ((pullback b pointedSpacesProjection).obj d) := by
  classical
  let n := d.unop.len
  let T := (Δ[n] : SSet.{u + 1})
  let D := spaces.{u}
  let a := onePointSpaceVertex.{u}
  let e : (T ⟶ pullback b pointedSpacesProjection) ≃ (pullback b pointedSpacesProjection).obj d :=
    SSet.yonedaEquiv
  let E (v : B.obj d) :=
    {f : simplicialJoin (Δ[0] : SSet.{u + 1}) T ⟶ D //
      simplicialJoinInl Δ[0] T ≫ f = a ∧
      simplicialJoinInr Δ[0] T ≫ f = SSet.yonedaEquiv.symm v ≫ b}
  let : ∀ v : B.obj d, Small.{u} (E v) :=
    fun v ↦ small_pointJoinExtensions n a (SSet.yonedaEquiv.symm v ≫ b)
  let encode (s : (pullback b pointedSpacesProjection).obj d) : Σ v, E v := by
    let g := e.symm s
    let t := g ≫ pullback.fst b pointedSpacesProjection
    let h := g ≫ pullback.snd b pointedSpacesProjection
    let f := simplicialUndercategoryHomEquiv a T h
    refine ⟨SSet.yonedaEquiv t, f.val, f.property, ?_⟩
    rw [Equiv.symm_apply_apply, ← simplicialUndercategoryProjection_homEquiv, Category.assoc,
      ← pullback.condition, ← Category.assoc]
  apply small_of_injective (f := encode)
  intro s t h
  apply e.symm.injective
  apply pullback.hom_ext
  · exact SSet.yonedaEquiv.injective (congrArg Sigma.fst h)
  · apply (simplicialUndercategoryHomEquiv a T).injective
    apply Subtype.ext
    exact congrArg (fun z : Σ v, E v ↦ z.2.val) h

end

end HigherToposTheory
