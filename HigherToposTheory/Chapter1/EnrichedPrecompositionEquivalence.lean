module

public import LeanFormalizations.Quasicategories.EnrichedEquivalence

/-!
# Strict precomposition equivalences of enriched functors

An enriched functor with a bijective object map and isomorphisms on the Homs
induces an equivalence on the types of enriched functors out of its source
and target. The inverse identities hold as equalities of enriched functors.
This permits changing the ordinal shapes in the simplicial nerve comparison
for [HTT Theorem 2.2.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=90).
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory
open LeanFormalizations.Quasicategories.EnrichedEquivalence
  (FullyFaithful inverse inverseHom inverseHom_map)

universe u v w a b c

namespace HigherToposTheory.EnrichedFunctor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} {B : Type b} {C : Type c} {D : Type w}
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C] [EnrichedCategory V D]

private theorem homCongr_eqToHom {x y x' y' : B} (hx : x = x') (hy : y = y') :
    (Iso.eHomCongr V (eqToIso (C := ForgetEnrichment V B) hx)
      (eqToIso (C := ForgetEnrichment V B) hy)).hom = eqToHom (by rw [hx, hy]) := by
  subst x'
  subst y'
  exact congrArg (fun e ↦ e.hom) (Iso.eHomCongr_refl (C := ForgetEnrichment V B) V x y)

private theorem eqToHom_comp_map (F : CategoryTheory.EnrichedFunctor V A B)
    {x y x' y' : A} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy]) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (by rw [hx, hy]) := by
  subst x'
  subst y'
  simp

/-- Composition of enriched functors is associative across object universes. -/
theorem comp_assoc (F : CategoryTheory.EnrichedFunctor V A B)
    (G : CategoryTheory.EnrichedFunctor V B C) (H : CategoryTheory.EnrichedFunctor V C D) :
    (F.comp V G).comp V H = F.comp V (G.comp V H) := by
  refine CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  change ((F.map x y ≫ G.map (F.obj x) (F.obj y)) ≫
      H.map (G.obj (F.obj x)) (G.obj (F.obj y))) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.assoc]
  rfl

private theorem id_comp (F : CategoryTheory.EnrichedFunctor V A B) :
    (CategoryTheory.EnrichedFunctor.id V A).comp V F = F := by
  refine CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
  change (𝟙 _ ≫ F.map x y) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with a functor whose object function is the given equivalence and whose
enriched Hom maps are isomorphisms. The enriching category and all object universes are
independent. -/
noncomputable def precompEquiv (F : CategoryTheory.EnrichedFunctor V A B)
    (e : A ≃ B) (he : ∀ x, e x = F.obj x) (hF : FullyFaithful F) :
    CategoryTheory.EnrichedFunctor V B C ≃ CategoryTheory.EnrichedFunctor V A C := by
  let r (x : B) : x = F.obj (e.symm x) := (e.apply_symm_apply x).symm.trans (he (e.symm x))
  let G := inverse F hF e.symm (fun x ↦ eqToIso (r x))
  have hGF : G.comp V F = CategoryTheory.EnrichedFunctor.id V B := by
    refine CategoryTheory.EnrichedFunctor.ext V (fun x ↦ (r x).symm) fun x y ↦ ?_
    change (inverseHom F hF e.symm (fun z ↦ eqToIso (r z)) x y ≫
      F.map (e.symm x) (e.symm y)) ≫ eqToHom _ = 𝟙 _
    rw [inverseHom_map, homCongr_eqToHom, eqToHom_trans, eqToHom_refl]
  have h (x : A) : G.obj (F.obj x) = x := by
    change e.symm (F.obj x) = x
    rw [← he x, e.symm_apply_apply]
  have hFG : F.comp V G = CategoryTheory.EnrichedFunctor.id V A := by
    refine CategoryTheory.EnrichedFunctor.ext V h fun x y ↦ ?_
    let : IsIso (F.map x y) := hF x y
    apply (cancel_mono (F.map x y)).1
    change ((F.map x y ≫ G.map (F.obj x) (F.obj y)) ≫
      eqToHom (by rw [h x, h y])) ≫ F.map x y = 𝟙 _ ≫ F.map x y
    rw [Category.id_comp, Category.assoc, eqToHom_comp_map F (h x) (h y)]
    rw [Category.assoc]
    rw [← Category.assoc (G.map (F.obj x) (F.obj y))]
    change F.map x y ≫ (inverseHom F hF e.symm (fun z ↦ eqToIso (r z))
        (F.obj x) (F.obj y) ≫ F.map (e.symm (F.obj x)) (e.symm (F.obj y))) ≫ eqToHom _ =
      F.map x y
    erw [inverseHom_map, homCongr_eqToHom, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact
    { toFun := F.comp V
      invFun := G.comp V
      left_inv := fun K ↦ by rw [← comp_assoc, hGF, id_comp]
      right_inv := fun K ↦ by rw [← comp_assoc, hFG, id_comp] }

/-- The forward map is precomposition with the actual enriched functor. -/
@[simp]
theorem precompEquiv_apply (F : CategoryTheory.EnrichedFunctor V A B)
    (e : A ≃ B) (he : ∀ x, e x = F.obj x) (hF : FullyFaithful F)
    (K : CategoryTheory.EnrichedFunctor V B C) :
    precompEquiv F e he hF K = F.comp V K := by
  unfold precompEquiv
  rfl

end HigherToposTheory.EnrichedFunctor
