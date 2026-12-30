module

public import HigherToposTheory.Chapter1.EnrichedDiagramLimits
public import HigherToposTheory.Chapter1.EnrichedDiagramFree

/-!
# Enriched representables tensored with a fixed coefficient

The hom map is the transpose of enriched composition followed by the
tensor unit. This is the operation used for the two sides of a weighted
cell in the simplicially enriched small object argument.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category MonoidalCategory

universe u v a h c

namespace HigherToposTheory.EnrichedTensors

noncomputable section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory V D]
  {C : Type c} [EnrichedCategory V C] (T : EnrichedTensors V D) (I : C) (A : D)

/-- The enriched functor sending `x` to the tensor of `A` by the hom from `I` to `x`. -/
abbrev tensorRepresentable : EnrichedFunctor V C D where
  obj x := T.tensor A (I ⟶[V] x)
  map x y := (T.equiv A).symm (eComp V I x y ≫ T.unit A (I ⟶[V] y))
  map_id x := by
    apply (T.equiv A).injective
    rw [T.equiv_natural_parameter, Equiv.apply_symm_apply]
    rw [show T.equiv A (eId V (T.tensor A (I ⟶[V] x))) =
      (ρ_ (I ⟶[V] x)).hom ≫ T.unit A (I ⟶[V] x) by
        rw [T.equiv_apply, ← cancel_epi (ρ_ (I ⟶[V] x)).inv,
          Iso.inv_hom_id_assoc, tensorHom_def_assoc,
          ← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id]]
    rw [← cancel_epi (ρ_ (I ⟶[V] x)).inv]
    simp
  map_comp x y z := by
    apply (T.equiv A).injective
    rw [T.equiv_natural_parameter, T.equiv_comp]
    simp only [Equiv.apply_symm_apply]
    conv_rhs =>
      rw [show (eComp V I x y ≫ T.unit A (I ⟶[V] y)) ⊗ₘ
            (T.equiv A).symm (eComp V I y z ≫ T.unit A (I ⟶[V] z)) =
          eComp V I x y ▷ (y ⟶[V] z) ≫
            (T.unit A (I ⟶[V] y) ⊗ₘ
              (T.equiv A).symm (eComp V I y z ≫ T.unit A (I ⟶[V] z))) by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, id_comp], assoc]
    rw [← T.equiv_apply, Equiv.apply_symm_apply]
    rw [← e_assoc_assoc]

@[simp]
theorem tensorRepresentable_obj (x : C) :
    (T.tensorRepresentable I A).obj x = T.tensor A (I ⟶[V] x) := rfl

@[simp]
theorem equiv_tensorRepresentable_map (x y : C) :
    T.equiv A ((T.tensorRepresentable I A).map x y) =
      eComp V I x y ≫ T.unit A (I ⟶[V] y) :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- An ordinary coefficient map induces an enriched natural transformation. -/
theorem tensorRepresentable_coefficient_naturality {A B : D} (i : A ⟶ B) (x y : C) :
    (T.tensorRepresentable I A).map x y ≫
        eHomWhiskerLeft V _ (T.coefficientMap i (I ⟶[V] y)) =
      (T.tensorRepresentable I B).map x y ≫
        eHomWhiskerRight V (T.coefficientMap i (I ⟶[V] x)) _ := by
  apply (T.equiv A).injective
  rw [T.equiv_postcomp, equiv_tensorRepresentable_map, assoc, T.unit_coefficientMap,
    T.equiv_precomp, T.homEquiv_apply, T.unit_coefficientMap,
    tensorHom_def'_assoc, comp_whiskerRight_assoc, ← eComp_eHomWhiskerRight,
    ← tensorHom_def'_assoc]
  conv_rhs => rw [← assoc, ← T.equiv_apply, equiv_tensorRepresentable_map, assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation along an enriched functor is enriched natural in the represented object. -/
theorem tensorRepresentable_evaluation_naturality (F : EnrichedFunctor V C D) (x y : C) :
    (T.tensorRepresentable I (F.obj I)).map x y ≫
        eHomWhiskerLeft V _ ((T.homEquiv (F.obj I) _ _).symm (F.map I y)) =
      F.map x y ≫
        eHomWhiskerRight V ((T.homEquiv (F.obj I) _ _).symm (F.map I x)) _ := by
  apply (T.equiv (F.obj I)).injective
  rw [T.equiv_postcomp, equiv_tensorRepresentable_map, assoc, ← T.homEquiv_apply,
    Equiv.apply_symm_apply, T.equiv_precomp, Equiv.apply_symm_apply, F.map_comp]

end

end HigherToposTheory.EnrichedTensors
