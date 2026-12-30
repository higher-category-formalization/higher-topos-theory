module

public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices

/-!
# Smallness of retract classes of printed presheaves

Helpers for the smallness step in the proof of
[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628)
(April 9, 2017, printed p. 610).

* `small_printedPresheaf_simplices_fixed_vertices`: simplices of `P(A)` with prescribed vertices
  form a small type;
* `small_printedPresheaf_endomorphisms`: endomorphisms of a presheaf in the homotopy category form
  a small type;
* `exists_small_representatives_of_retracts`: a collection of presheaves each of which is a retract
  of a member of a small family has a small set of representatives up to equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory.ColimitCompletion

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Maps into printed presheaves with prescribed vertices form a small type
whenever the given simplicial domain is degreewise small. -/
private theorem small_maps_to_printedPresheaves_fixed_vertices (A : SSet.{u})
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (v : K _⦋0⦌ → (printedPresheaves A) _⦋0⦌) :
    Small.{u} {f : K ⟶ printedPresheaves A // ∀ x, f.app (op ⦋0⦌) x = v x} := by
  let O := (SSet.uliftFunctor.{u+1,u}).obj A.op
  let : FunctorToTypes.Small.{u} O := fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u+1} _))
  let : FunctorToTypes.Small.{u} (O ⊗ K) := fun d ↦ inferInstanceAs (Small.{u} (O.obj d × K.obj d))
  let w : (O ⊗ K) _⦋0⦌ → spaces.{u} _⦋0⦌ :=
    fun (s, x) ↦ (evalAtVertex s spaces.{u}).app (op ⦋0⦌) (v x)
  let : Small.{u} _ := small_maps_to_spaces_fixed_vertices w
  let encode (f : {f : K ⟶ printedPresheaves A // ∀ x, f.app (op ⦋0⦌) x = v x}) :
      {g : O ⊗ K ⟶ spaces.{u} // ∀ x, g.app (op ⦋0⦌) x = w x} :=
    ⟨uncurry f.val, fun ⟨s, x⟩ ↦ by
      change (uncurry f.val).app (op ⦋0⦌) (s, x) = (evalAtVertex s spaces.{u}).app (op ⦋0⦌) (v x)
      rw [uncurry_app_vertex, f.property]⟩
  exact small_of_injective (f := encode) fun f g h ↦
    Subtype.ext (uncurry_injective (congrArg Subtype.val h))

set_option backward.isDefEq.respectTransparency false in
/-- Simplices of printed presheaves with prescribed vertices form a small type. -/
theorem small_printedPresheaf_simplices_fixed_vertices (A : SSet.{u})
    (d : SimplexCategoryᵒᵖ) (v : Fin (d.unop.len + 1) → (printedPresheaves A) _⦋0⦌) :
    Small.{u} {z : (printedPresheaves A).obj d //
      ∀ k, (printedPresheaves A).map (SimplexCategory.const ⦋0⦌ d.unop k).op z = v k} := by
  obtain ⟨⟨n⟩⟩ := d
  let T := (Δ[n] : SSet.{u+1})
  let : FunctorToTypes.Small.{u} T := fun d ↦
    small_of_injective (stdSimplex.objEquiv (n := ⦋n⦌) (m := d)).injective
  let w : T _⦋0⦌ → (printedPresheaves A) _⦋0⦌ := v ∘ stdSimplex.obj₀Equiv
  let := small_maps_to_printedPresheaves_fixed_vertices A w
  let encode (z : {z : (printedPresheaves A) _⦋n⦌ // ∀ k, vertexAtSimplex z k = v k}) :
      {f : T ⟶ printedPresheaves A // ∀ x, f.app (op ⦋0⦌) x = w x} :=
    ⟨SSet.yonedaEquiv.symm z.val, fun x ↦ by
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      change (SSet.yonedaEquiv.symm z.val).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)) = _
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
      simpa only [w, Function.comp_apply, Equiv.apply_symm_apply] using z.property k⟩
  exact small_of_injective (f := encode) fun a b h ↦
    Subtype.ext (SSet.yonedaEquiv.symm.injective (congrArg Subtype.val h))

set_option backward.isDefEq.respectTransparency false in
/-- Endomorphisms of a printed presheaf in the homotopy category form a small type. -/
theorem small_printedPresheaf_endomorphisms (A : SSet.{u})
    (Y : (printedPresheaves A) _⦋0⦌) : Small.{u} (HomotopyCategory.mk Y ⟶ HomotopyCategory.mk Y) := by
  let := small_printedPresheaf_simplices_fixed_vertices A (op ⦋1⦌) (fun _ ↦ Y)
  let f (e : (printedPresheaves A).Edge Y Y) :
      {z : (printedPresheaves A) _⦋1⦌ // ∀ k, vertexAtSimplex z k = Y} :=
    ⟨e.edge, fun k ↦ by
      fin_cases k
      · change (printedPresheaves A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = Y
        rw [← SimplexCategory.δ_one_eq_const]
        exact e.src_eq
      · change (printedPresheaves A).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = Y
        rw [← SimplexCategory.δ_zero_eq_const]
        exact e.tgt_eq⟩
  let : Small.{u} ((printedPresheaves A).Edge Y Y) :=
    small_of_injective (f := f) fun e e' h ↦ SSet.Edge.ext (congrArg Subtype.val h)
  exact small_of_surjective (f := HomotopyCategory.homMk) fun m ↦ exists_edge_of_homotopyCategory_hom m

/-- Two retracts of one object with the same idempotent are isomorphic. -/
def iso_of_same_retract_idempotent {C : Type*} [Category C] {X X' Y : C}
    (r : Retract X Y) (r' : Retract X' Y) (h : r.r ≫ r.i = r'.r ≫ r'.i) : X ≅ X' where
  hom := r.i ≫ r'.r
  inv := r'.i ≫ r.r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc r'.r, ← h]
    simp
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc r.r, h]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Let `Q` be a collection of printed presheaves each of which is a retract, in the homotopy
category, of a member of a small family. Then a small family in `Q` meets every isomorphism class
of `Q`. The index records a member of the family and a split idempotent on it. -/
theorem exists_small_representatives_of_retracts (A : SSet.{u}) {J : Type u}
    (Y : J → (printedPresheaves A) _⦋0⦌) (Q : (printedPresheaves A) _⦋0⦌ → Prop)
    (hQ : ∀ X, Q X → ∃ j, Nonempty (Retract (HomotopyCategory.mk X) (HomotopyCategory.mk (Y j)))) :
    ∃ (I : Type u) (V : I → (printedPresheaves A) _⦋0⦌), (∀ i, Q (V i)) ∧
      ∀ X, Q X → ∃ i, Nonempty (HomotopyCategory.mk (V i) ≅ HomotopyCategory.mk X) := by
  let P := printedPresheaves A
  let E (j : J) := {e : HomotopyCategory.mk (Y j) ⟶ HomotopyCategory.mk (Y j) //
    e ≫ e = e ∧ ∃ (X : P _⦋0⦌), Q X ∧
      ∃ r : Retract (HomotopyCategory.mk X) (HomotopyCategory.mk (Y j)), r.r ≫ r.i = e}
  let (j : J) : Small.{u} (E j) := by
    let := small_printedPresheaf_endomorphisms A (Y j)
    infer_instance
  let C := Σ j, E j
  have hSplit (e : C) := e.2.property.2
  choose V hV r hr using hSplit
  let b : Shrink.{u} C ≃ C := (equivShrink C).symm
  refine ⟨Shrink.{u} C, V ∘ b, fun i ↦ hV (b i), ?_⟩
  intro X hX
  obtain ⟨j, ⟨s⟩⟩ := hQ X hX
  have hIdem : (s.r ≫ s.i) ≫ (s.r ≫ s.i) = s.r ≫ s.i := by simp
  let i : C := ⟨j, s.r ≫ s.i, hIdem, X, hX, s, rfl⟩
  refine ⟨b.symm i, ?_⟩
  change Nonempty (HomotopyCategory.mk (V (b (b.symm i))) ≅ HomotopyCategory.mk X)
  rw [Equiv.apply_symm_apply]
  exact ⟨iso_of_same_retract_idempotent (r i) s (hr i)⟩

end

end HigherToposTheory.ColimitCompletion
