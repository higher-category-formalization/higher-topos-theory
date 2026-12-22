module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.InfinityToposPoints

import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
import HigherToposTheory.Chapter7.LocallyHomotopyDimension

/-!
# Presheaves are hypercomplete, and `∞`-connective morphisms do not lift along localizations

For a small ∞-category `C`, every `∞`-connective morphism of the ∞-topos `P(C)` of presheaves of
spaces is an equivalence. This follows from [HTT Example
7.2.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738) and [HTT Corollary
7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740): `P(C)` is locally of homotopy
dimension `≤ 0`.

* `hypercompletion_presheaves_eq_top` and `IsNConnective.isIso_homMk_presheaves` are the two forms
  of this statement, and `hypercompletion_eq_top_of_iso_presheaves` is the form for ∞-categories
  isomorphic to `P(C)`, such as `PresheafAmbient.presheaves C`.

We apply it to [HTT Remark 6.5.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680): if
`L : X ⟶ Y` is a left exact localization of ∞-topoi, then every `n`-connective morphism of `Y` is
equivalent to `L f₀` for an `n`-connective morphism `f₀` of `X`. For finite `n` this is
`IsInfinityTopos.exists_isNConnective_map_areHomotopic`. The remark does not exclude `n = ∞`, and
then it fails for every ∞-topos `Y` which is not hypercomplete.

* `exists_isNConnective_top_forall_not_areHomotopic_map`: such a `Y` has an `∞`-connective morphism
  which is not equivalent to `L f₀` for any functor `L : X ⟶ Y` from a hypercomplete ∞-category `X`
  and any `∞`-connective morphism `f₀` of `X`. The case `X = P(C)` is
  `exists_isNConnective_top_forall_not_areHomotopic_map_presheaves`.
* `IsInfinityTopos.not_forall_exists_isNConnective_top_map_areHomotopic`: the statement of the
  remark for `n = ∞` and the given `Y` is false.

The reason is that `f₀` is an equivalence, so `L f₀` is an equivalence, but `Y` has an
`∞`-connective morphism which is not an equivalence. An ∞-topos which is not hypercomplete is in
`hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Presheaves -/

/-- **Whitehead's theorem for presheaves of spaces.** For a small ∞-category `C`, every
`∞`-connective morphism of `P(C)` is an equivalence. -/
theorem IsNConnective.isIso_homMk_presheaves {C : SSet.{u}} [C.Quasicategory]
    {F G : (presheaves C) _⦋0⦌} {f : Edge F G} (hf : IsNConnective ⊤ f) : IsIso (homMk f) :=
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  (isLocallyOfHomotopyDimensionLE_zero_presheaves C).isIso_homMk_of_isNConnective_top
    (isInfinityTopos_of_iso_presheaves (Iso.refl _)) hf

/-- **Presheaves of spaces are hypercomplete.** For a small ∞-category `C`, the ∞-topos `P(C)` is
hypercomplete. -/
theorem hypercompletion_presheaves_eq_top (C : SSet.{u}) [C.Quasicategory] :
    hypercompletion (presheaves C) = ⊤ :=
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  hypercompletion_eq_top_iff.2 fun _ hf ↦ IsNConnective.isIso_homMk_presheaves hf

/-- An isomorphism of ∞-topoi preserves `∞`-connective morphisms. -/
private theorem isNConnective_top_map_iso {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : ConnectivityAmbient X) (hY : ConnectivityAmbient Y) (e : X ≅ Y) {x y : X _⦋0⦌}
    {f : Edge x y} (hf : IsNConnective ⊤ f) : IsNConnective ⊤ (f.map e.hom) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hL : IsLeftExact e.hom := (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.hom))
  have hAdj : IsQuasicategoryLeftAdjoint e.hom e.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (e.hom_inv_id ▸ AreHomotopic.refl _)
      (e.inv_hom_id ▸ AreHomotopic.refl _)
  exact isNConnective_top_iff.2 fun m ↦ hX.isNConnective_map_of_isLeftExact hY hL
    (fun _ _ _ h ↦ hAdj.isEffectiveEpimorphism_map hL h) m (isNConnective_top_iff.1 hf m)

/-- An ∞-category isomorphic to `P(C)`, for a small ∞-category `C`, is hypercomplete. -/
theorem hypercompletion_eq_top_of_iso_presheaves {C : SSet.{u}} [C.Quasicategory]
    {X : SSet.{u + 1}} [X.Quasicategory] (i : presheaves C ≅ X) : hypercompletion X = ⊤ := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine hypercompletion_eq_top_iff.2 fun f hf ↦ ?_
  let s : Edge _ _ := Edge.mk' (SSet.yonedaEquiv f)
  have h : IsIso (homMk (s.map i.inv)) := (isNConnective_top_map_iso
    (isInfinityTopos_of_iso_presheaves i).connectivityAmbient
    (isInfinityTopos_of_iso_presheaves (Iso.refl _)).connectivityAmbient i.symm
      (f := s) hf).isIso_homMk_presheaves
  have h' : IsIso (homMk ((s.map i.inv).map i.hom)) :=
    Functor.map_isIso (mapHomotopyCategory i.hom) (homMk (s.map i.inv))
  exact isIso_homMk_of_edge_eq _ _
    (ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋1⦌)) s.edge) h'

private theorem quasicategory_presheafAmbient (C : SSet.{u}) :
    (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    (functorSimplicialSet_quasicategory _ _)

private def presheafAmbientIso (C : SSet.{u}) :
    presheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
  (uliftFunctorSelfIso.{u + 1} _).symm

/-! ### `∞`-connective morphisms and localizations -/

/-- Equivalent objects of `Fun(Δ¹, C)` are equivalences of `C` at the same time. -/
private theorem isIso_homMk_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) : IsIso (homMk f) ↔ IsIso (homMk g) := by
  let e : Edge _ _ := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have key {x y : C _⦋0⦌} (f : Edge x y) :
      (e.map (SSet.yonedaEquiv.symm f.edge)).edge = f.edge := by
    change (SSet.yonedaEquiv.symm f.edge).app _ (SSet.yonedaEquiv (𝟙 _)) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact ⟨fun hf ↦ isIso_homMk_of_edge_eq _ _ (key g) ((h.isIso_homMk_map_iff e).1
      (isIso_homMk_of_edge_eq _ _ (key f).symm hf)),
    fun hg ↦ isIso_homMk_of_edge_eq _ _ (key f) ((h.isIso_homMk_map_iff e).2
      (isIso_homMk_of_edge_eq _ _ (key g).symm hg))⟩

/-- **`∞`-connective morphisms which do not lift.** Let `Y` be an ∞-category which is not
hypercomplete. Then `Y` has an `∞`-connective morphism `f` with the following property: for every
functor `L : X ⟶ Y` from a hypercomplete ∞-category `X` and every `∞`-connective morphism `f₀` of
`X`, the morphisms `L f₀` and `f` are not equivalent in `Fun(Δ¹, Y)`. -/
theorem exists_isNConnective_top_forall_not_areHomotopic_map {Y : SSet.{u}} [Y.Quasicategory]
    (hY : hypercompletion Y ≠ ⊤) :
    ∃ (x y : Y _⦋0⦌) (f : Edge x y), IsNConnective ⊤ f ∧
      ∀ ⦃X : SSet.{u}⦄ [X.Quasicategory], hypercompletion X = ⊤ → ∀ (L : X ⟶ Y)
        ⦃x₀ y₀ : X _⦋0⦌⦄ (f₀ : Edge x₀ y₀), IsNConnective ⊤ f₀ →
          ¬ AreHomotopic (SSet.yonedaEquiv.symm (f₀.map L).edge : (Δ[1] : SSet.{u}) ⟶ Y)
            (SSet.yonedaEquiv.symm f.edge) := by
  rw [Ne, hypercompletion_eq_top_iff] at hY
  push Not at hY
  obtain ⟨f, hf, hf'⟩ := hY
  refine ⟨_, _, Edge.mk' (SSet.yonedaEquiv f), hf, fun X _ hX L x₀ y₀ f₀ hf₀ h ↦ hf' ?_⟩
  refine (isIso_homMk_iff_of_areHomotopic h).1 ?_
  have : IsIso (homMk f₀) := isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _)
    (hypercompletion_eq_top_iff.1 hX (SSet.yonedaEquiv.symm f₀.edge)
      ((isNConnective_iff_of_edge_eq (Equiv.apply_symm_apply _ _) _).2 hf₀))
  exact Functor.map_isIso (mapHomotopyCategory L) (homMk f₀)

/-- **HTT Remark 6.5.1.15 fails for `n = ∞`.** Let `Y` be an ∞-topos which is not hypercomplete.
Then `Y` has an `∞`-connective morphism `f` such that, for every presentation of `Y` as a left exact
localization `L : P(C) ⟶ Y`, `f` is not equivalent in `Fun(Δ¹, Y)` to `L f₀` for any `∞`-connective
morphism `f₀` of `P(C)`. The proof uses no property of the functor `L` and of the ∞-category `Y`,
except that `Y` is not hypercomplete. -/
theorem exists_isNConnective_top_forall_not_areHomotopic_map_presheaves {Y : SSet.{u + 1}}
    [Y.Quasicategory] (hY : hypercompletion Y ≠ ⊤) :
    ∃ (x y : Y _⦋0⦌) (f : Edge x y), IsNConnective ⊤ f ∧
      ∀ (C : SSet.{u}) [C.Quasicategory] (L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ Y)
        ⦃x₀ y₀ : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌⦄ (f₀ : Edge x₀ y₀),
        IsNConnective ⊤ f₀ →
          ¬ AreHomotopic (SSet.yonedaEquiv.symm (f₀.map L).edge : (Δ[1] : SSet.{u + 1}) ⟶ Y)
            (SSet.yonedaEquiv.symm f.edge) := by
  obtain ⟨x, y, f, hf, h⟩ := exists_isNConnective_top_forall_not_areHomotopic_map hY
  exact ⟨x, y, f, hf, fun C _ L _ _ f₀ hf₀ ↦
    let := quasicategory_presheafAmbient C
    h (hypercompletion_eq_top_of_iso_presheaves (presheafAmbientIso C)) L f₀ hf₀⟩

/-- **HTT Remark 6.5.1.15 fails for `n = ∞`.** For an ∞-topos `Y` which is not hypercomplete, the
statement of `IsInfinityTopos.exists_isNConnective_map_areHomotopic` with `∞` in place of the
integer `n` is false. -/
theorem IsInfinityTopos.not_forall_exists_isNConnective_top_map_areHomotopic {Y : SSet.{u + 1}}
    [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (hY' : hypercompletion Y ≠ ⊤) :
    ¬ ∀ ⦃X : SSet.{u + 1}⦄ [X.Quasicategory], IsInfinityTopos.{u, u + 1} X →
      ∀ ⦃L : X ⟶ Y⦄ ⦃R : Y ⟶ X⦄, IsQuasicategoryLeftAdjoint L R →
        SimplicialMap.IsFullyFaithful R → IsLeftExact L →
        ∀ ⦃x y : Y _⦋0⦌⦄ ⦃f : Edge x y⦄, IsNConnective ⊤ f →
          ∃ (x₀ y₀ : X _⦋0⦌) (f₀ : Edge x₀ y₀), IsNConnective ⊤ f₀ ∧
            AreHomotopic (SSet.yonedaEquiv.symm (f₀.map L).edge : (Δ[1] : SSet.{u + 1}) ⟶ Y)
              (SSet.yonedaEquiv.symm f.edge) := by
  intro H
  obtain ⟨x, y, f, hf, h⟩ := exists_isNConnective_top_forall_not_areHomotopic_map_presheaves hY'
  obtain ⟨C, _, L, R, hAdj, hR, hL, -⟩ := hY
  let := quasicategory_presheafAmbient C
  obtain ⟨x₀, y₀, f₀, hf₀, h₀⟩ := H
    (isInfinityTopos_of_iso_presheaves (presheafAmbientIso C)) hAdj hR hL hf
  exact h C L f₀ hf₀ h₀

end HigherToposTheory
