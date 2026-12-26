module

public import HigherToposTheory.Foundations.NaturalMonoidStructures
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Comparison of two group structures by a torsor

Let `M` be a monoid object and `N` a group object of a category `B` with finite products. This is a
criterion for `M ≅ N` in which `M` acts on a set of paths and `N` is given by differences of paths.

The example is the following. Let `v : 1 ⟶ x` be a point of an object of an ∞-topos. For an object
`T` let `P(T)` be the set of homotopy classes of paths from the constant map `T ⟶ 1 ⟶ x` to itself.
Loops act on `P(T)` by composition on one side (`r`), and the difference `δ f g` of two paths is
composition on the other side, so it does not change if a loop acts on `f` and `g`. The products of
differences are the multiplication of the Čech nerve of `v`.

- `exists_iso_isMonHom_of_torsor`: the criterion.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v v' u u'

namespace HigherToposTheory

variable {B : Type u} [Category.{v} B] [CartesianMonoidalCategory B] {M N : B} [MonObj M] [GrpObj N]
  {H : Type u'} [Category.{v'} H]

/-- **Comparison of group structures by a torsor.** For every `T` let `L T` be an object of `H` with
a morphism `o T : L T ⟶ P`. Suppose that the monoid of maps `T ⟶ M` acts on `L T` by `r`, and that
two morphisms `f g : L T ⟶ P` have a difference `δ f g : T ⟶ N` with `δ f g * j f = j g`, which does
not change under the action of `M`. If `a ↦ j (r a ≫ o T)` is bijective and natural in `T`, then `M`
and `N` are isomorphic as monoid objects. The isomorphism takes `a` to `j (o T) * j (r a ≫ o T)⁻¹`;
the inverse is there because the action and the differences multiply in opposite orders. -/
theorem exists_iso_isMonHom_of_torsor (L : B → H) {P : H} (o : ∀ T, L T ⟶ P)
    (r : ∀ {T}, (T ⟶ M) → (L T ⟶ L T))
    (hr : ∀ {T} (a b : T ⟶ M), r (a * b) = r a ≫ r b)
    (j : ∀ {T}, (L T ⟶ P) → (T ⟶ N))
    (ho : ∀ {T T'} (f : T' ⟶ T), j (o T') = f ≫ j (o T))
    (hj : ∀ {T T'} (f : T' ⟶ T) (a : T ⟶ M), j (r (f ≫ a) ≫ o T') = f ≫ j (r a ≫ o T))
    (hb : ∀ T, Function.Bijective fun a : T ⟶ M ↦ j (r a ≫ o T))
    (δ : ∀ {T}, (L T ⟶ P) → (L T ⟶ P) → (T ⟶ N))
    (hδ : ∀ {T} (a : T ⟶ M) (f g : L T ⟶ P), δ (r a ≫ f) (r a ≫ g) = δ f g)
    (hjδ : ∀ {T} (f g : L T ⟶ P), δ f g * j f = j g) :
    ∃ e : M ≅ N, IsMonHom e.hom ∧ ∀ {T} (a : T ⟶ M), a ≫ e.hom = j (o T) * (j (r a ≫ o T))⁻¹ := by
  have hbij (T : B) : Function.Bijective fun a : T ⟶ M ↦ j (o T) * (j (r a ≫ o T))⁻¹ :=
    ((Equiv.mulLeft (j (o T))).bijective.comp (Equiv.inv (T ⟶ N)).bijective).comp (hb T)
  let E : yoneda.obj M ≅ yoneda.obj N := NatIso.ofComponents
    (fun T ↦ (Equiv.ofBijective _ (hbij T.unop)).toIso) (by
      intro T T' f
      ext a
      change j (o T'.unop) * (j (r (f.unop ≫ a) ≫ o T'.unop))⁻¹ =
        f.unop ≫ (j (o T.unop) * (j (r a ≫ o T.unop))⁻¹)
      rw [hj, ho f.unop, MonObj.comp_mul, GrpObj.comp_inv])
  let e : M ≅ N := Yoneda.fullyFaithful.preimageIso E
  have he {T : B} (a : T ⟶ M) : a ≫ e.hom = j (o T) * (j (r a ≫ o T))⁻¹ :=
    ConcreteCategory.congr_hom
      (congr_app (Yoneda.fullyFaithful.map_preimage E.hom) (Opposite.op T)) a
  refine ⟨e, isMonHom_of_comp_mul e fun {T} a b ↦ ?_, he⟩
  have h : j (r (a * b) ≫ o T) = j (r b ≫ o T) * (j (o T))⁻¹ * j (r a ≫ o T) := by
    rw [← hjδ (r a ≫ o T) (r (a * b) ≫ o T), hr, Category.assoc, hδ,
      ← hjδ (o T) (r b ≫ o T), mul_inv_cancel_right]
  rw [he, he, he, h]
  simp [mul_assoc]

end HigherToposTheory
