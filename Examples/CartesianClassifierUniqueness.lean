module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.DiscreteDiagrams

/-!
# Families of sets over a point

The map from a discrete simplicial set `A` to the point is a Cartesian fibration. HTT Remark
3.3.2.3 then says the following.

* For a small set `A`, the fibration is classified by a functor to `Cat_∞(κ)ᵒᵖ` if and only if `A`
  has fewer than `κ` elements.
* For a set `A` of the larger universe, it is classified by a functor to `Cat_∞ᵒᵖ` if and only if
  `A` is small. So the set of all small types gives a Cartesian fibration that no functor to
  `Cat_∞ᵒᵖ` classifies, and the condition on the fibers in statement (∗') is needed.
* Functors that classify `A` and `B` are homotopic only if `A` and `B` are in bijection.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.Examples

noncomputable section

/-- The discrete simplicial set on `A`. -/
abbrev discreteSet (A : Type u) : SSet.{u} := (SimplicialObject.const (Type u)).obj A

instance (A : Type u) : (discreteSet A).Quasicategory :=
  inferInstanceAs (discreteKan A).obj.Quasicategory

/-- The map from a discrete simplicial set to the point. -/
abbrev discreteToPoint (A : Type u) : discreteSet A ⟶ (Δ[0] : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.from _

private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const (X := X) y).app (op ⦋0⦌) x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- Homotopic maps to a discrete simplicial set are equal on vertices. -/
theorem app_eq_of_areHomotopic {X : SSet.{u}} {A : Type u} {f g : X ⟶ discreteSet A}
    (h : AreHomotopic f g) (x : X _⦋0⦌) : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x := by
  let : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  subst h₀ h₁
  let k : coherentIso.{u} ⟶ discreteSet A := lift (SSet.const x) (𝟙 _) ≫ H
  have hs := k.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op coherentIso.hom.edge
  have ht := k.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op coherentIso.hom.edge
  change k.app _ (coherentIso.δ 1 coherentIso.hom.edge) = _ at hs
  change k.app _ (coherentIso.δ 0 coherentIso.hom.edge) = _ at ht
  rw [coherentIso.hom.src_eq] at hs
  rw [coherentIso.hom.tgt_eq] at ht
  have hk (t : coherentIso.{u} _⦋0⦌) :
      k.app (op ⦋0⦌) t = (lift (𝟙 X) (SSet.const t) ≫ H).app (op ⦋0⦌) x :=
    congrArg (H.app (op ⦋0⦌)) (Prod.ext (const_app_zero x t) (const_app_zero t x).symm)
  exact (hk _).symm.trans ((hs.trans ht.symm).trans (hk _))

/-- A categorical equivalence to a discrete simplicial set is surjective on vertices. -/
theorem surjective_of_equivalence {Q : SSet.{u}} [Q.Quasicategory] {A : Type u}
    {f : Q ⟶ discreteSet A} (hf : SimplicialMap.IsCategoricalEquivalence f) :
    Function.Surjective (f.app (op ⦋0⦌)) := by
  obtain ⟨g, -, h⟩ :=
    (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact fun a ↦ ⟨g.app _ a,
    app_eq_of_areHomotopic ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h) a⟩

private def fiberIso (A : Type u) (s : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
    pullback (discreteToPoint A) s ≅ discreteSet A := by
  have : IsIso s := by
    rw [stdSimplex.isTerminalObj₀.hom_ext s (𝟙 _)]
    infer_instance
  exact asIso (pullback.fst _ _)

private theorem isCategoricalEquivalence_comp_iso {A B C : SSet.{u}} {f : A ⟶ B}
    (hf : SimplicialMap.IsCategoricalEquivalence f) (e : B ≅ C) :
    SimplicialMap.IsCategoricalEquivalence (f ≫ e.hom) :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    hf.categoricalEquivalences (categoricalEquivalences.of_isIso _))

/-- The family over the point given by a small set `A` is classified by a functor to `Cat_∞(κ)ᵒᵖ`
if and only if `A` has fewer than `κ` elements. -/
theorem exists_kappa_classifier_discrete_iff (A : Type v) (κ : Cardinal.{u}) :
    (∃ χ : (SSet.uliftFunctor.{v + 1, v}).obj Δ[0] ⟶ (ambientOppositeCatInfinityKappa.{v} κ : SSet),
      ClassifiesCartesianFibration (discreteToPoint A)
        (χ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι)) ↔ HasCardinalLT A κ := by
  rw [exists_classifiesCartesianFibration_kappa_iff
    (MarkedSSet.isCartesianFibration_toPoint _) κ]
  constructor
  · intro h
    obtain ⟨Q, _, hQ, f, hf⟩ := h (𝟙 _)
    exact hQ.vertices.of_surjective _
      (surjective_of_equivalence (isCategoricalEquivalence_comp_iso hf (fiberIso A _)))
  · exact fun h s ↦ ⟨discreteSet A, inferInstance, (isKappaSmall_const_iff A κ).2 h,
      (fiberIso A s).inv, .of_isIso _⟩

/-- The family over the point given by a set `A` of the larger universe is classified by a functor
to `Cat_∞ᵒᵖ` if and only if `A` is small. -/
theorem exists_classifier_discrete_iff (A : Type (v + 1)) :
    (∃ χ, ClassifiesLargeCartesianFibration.{v} (discreteToPoint A) χ) ↔ Small.{v} A := by
  rw [exists_classifiesLargeCartesianFibration_iff (MarkedSSet.isCartesianFibration_toPoint _)]
  constructor
  · intro h
    obtain ⟨Q, hQ, _, f, hf⟩ := h (𝟙 _)
    have := hQ (op ⦋0⦌)
    exact small_of_surjective (surjective_of_equivalence
      (isCategoricalEquivalence_comp_iso (.of_categoricalEquivalences _ hf) (fiberIso A _)))
  · exact fun h s ↦ ⟨discreteSet A, fun _ ↦ h, inferInstance, (fiberIso A s).inv,
      categoricalEquivalences.of_isIso _⟩

/-- No functor to `Cat_∞ᵒᵖ` classifies the family over the point given by the set of all small
types. -/
theorem not_exists_classifier_types :
    ¬ ∃ χ, ClassifiesLargeCartesianFibration.{v} (discreteToPoint (Type v)) χ :=
  fun h ↦ not_small_type.{v, v} ((exists_classifier_discrete_iff _).1 h)

/-- If homotopic functors classify the families over the point given by the sets `A` and `B`, then
`A` and `B` are in bijection. -/
theorem nonempty_equiv_of_areHomotopic {A B : Type (v + 1)}
    {χ₀ χ₁ : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}}
    (h₀ : ClassifiesLargeCartesianFibration (discreteToPoint A) χ₀)
    (h₁ : ClassifiesLargeCartesianFibration (discreteToPoint B) χ₁)
    (h : AreHomotopic χ₀ χ₁) : Nonempty (A ≃ B) := by
  obtain ⟨f, -, -, hf⟩ := h₀.2.trans ((h₁.of_areHomotopic h.symm).2.symm h₁.1
    (isCartesianFibration_ambientPullback _))
  obtain ⟨g, h₂, h₃⟩ :=
    (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact ⟨⟨f.app (op ⦋0⦌), g.app (op ⦋0⦌),
    app_eq_of_areHomotopic ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂),
    app_eq_of_areHomotopic ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₃)⟩⟩

end

end HigherToposTheory.Examples
