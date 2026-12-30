module

import HigherToposTheory.Chapter5.FreeCocompletionExistence
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Adjoining finite coproducts while keeping one of them

Let `A` be a small ∞-category and let `p` be a coproduct diagram in `A` with finitely many summands.
By HTT Proposition 5.3.6.2, applied to the collection of relations `{p}`, there is a fully faithful
functor `j` from `A` to an ∞-category with finite coproducts which carries `p` to a coproduct
diagram and is universal with this property (`exists_finiteCoproductCompletion`).

The relation is needed. When finite coproducts are adjoined to a poset without relations, no
coproduct diagram `p` survives whose coproduct `c` is not one of the summands
(`not_isColimitDiagram_comp`): the functor `x ↦ (c ≤ x)` to the poset `{⊥ < ⊤}` extends to the free
cocompletion, but does not carry `p` to a coproduct diagram. In `exists_relation_needed` the poset
consists of the subsets of a set with two elements, and `p` expresses the whole set as the
coproduct of its two points.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.FiniteCoproductCompletion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IndAmbient

/-- The finite discrete simplicial sets. -/
def finiteDiscrete : ObjectProperty SSet.{u} :=
  fun K ↦ ∃ I : Type u, Finite I ∧ Nonempty (K ≅ nerve (Discrete I))

/-- The finite discrete simplicial sets in the universe of the presheaves. -/
abbrev shapes : ObjectProperty SSet.{u + 1} := universeLiftShapes.{u, u + 1} finiteDiscrete.{u}

private theorem small_shapes (K : SSet.{u + 1}) (hK : shapes K) : FunctorToTypes.Small.{u} K := by
  obtain ⟨K', -, ⟨e⟩⟩ := hK
  have : FunctorToTypes.Small.{u} (lift.{u, u + 1}.obj K') :=
    fun _ ↦ small_of_injective ULift.down_injective
  exact fun n ↦ small_of_injective ((e ≪≫ Iso.refl _).app n).toEquiv.injective

/-- Finite coproducts can be adjoined to a small ∞-category `A` in such a way that a given
coproduct diagram `p` with finitely many summands remains one, and `A` remains a full
subcategory. -/
theorem exists_finiteCoproductCompletion {A : SSet.{u}} [A.Quasicategory] {K : SSet.{u}}
    (hK : finiteDiscrete K) {p : simplicialRightCone K ⟶ A} (hp : IsColimitDiagram p) :
    ∃ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ P),
      IsFreeCocompletion shapes {⟨_, liftCone.{u, u + 1} p⟩} j ∧
        SimplicialMap.IsFullyFaithful j ∧ IsColimitDiagram (liftCone.{u, u + 1} p ≫ j) := by
  let R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj A) :=
    {⟨_, liftCone.{u, u + 1} p⟩}
  have hR : ∀ x ∈ R, shapes x.1 := by
    rintro _ rfl
    exact ⟨K, hK, ⟨Iso.refl _⟩⟩
  have hcolim : ∀ x ∈ R, IsColimitDiagram x.2 := by
    rintro _ rfl
    exact (isColimitDiagram_liftCone_iff.{u, u + 1} p).2 hp
  obtain ⟨P, j, hj, -⟩ := exists_isFreeCocompletion (R := R) small_shapes hR
  exact ⟨P, j, hj, hj.isFullyFaithful hcolim small_shapes hR, hj.carriesToColimits _ rfl⟩

private theorem liftCone_map {K X Y : SSet.{u}} (q : simplicialRightCone K ⟶ X) (f : X ⟶ Y) :
    liftCone.{u, u + 1} (q ≫ f) = liftCone.{u, u + 1} q ≫ lift.{u, u + 1}.map f := by
  unfold liftCone
  rw [Functor.map_comp, Category.assoc]

private theorem hasColimits (Q : Type u) [CompleteLattice Q] : HasSmallColimits (nerve Q) :=
  hasSmallColimits_nerve_iff.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- Let `p` be a colimit diagram in a poset with apex `c`, such that `c` is not an object of the
diagram. If colimits are adjoined freely to the poset without relations, then `p` does not go to a
colimit diagram. -/
theorem not_isColimitDiagram_comp {U : Type u} [PartialOrder U] {K : SSet.{u}}
    (hK : finiteDiscrete K) (p : simplicialRightCone K ⟶ nerve U)
    (hc : ∀ k, ¬ rightConeApex p ≤ posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ p) k)
    {P : SSet.{u + 1}} {j : (SSet.uliftFunctor.{u + 1, u}).obj (nerve U) ⟶ P}
    (hj : IsFreeCocompletion shapes ∅ j) : ¬ IsColimitDiagram (liftCone.{u, u + 1} p ≫ j) := by
  intro h
  let := hj.quasicategory
  let Q := ULift.{u} Prop
  let G : U ⥤ Q := Monotone.functor (f := fun x ↦ ULift.up (rightConeApex p ≤ x))
    fun _ _ h h' ↦ h'.trans h
  let g : nerve U ⟶ nerve Q := nerveMap G
  let D := lift.{u, u + 1}.obj (nerve Q)
  let : D.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have hD : AdmitsColimitsIndexedBy shapes D :=
    AdmitsColimitsIndexedBy.universeLift.{u, u + 1} fun K _ d ↦ hasColimits Q K d
  obtain ⟨f, hf, hfg⟩ := hj.exists_extension hD (g := lift.{u, u + 1}.map g) fun _ _ h ↦ h.elim
  -- The extension shows that `g` carries `p` to a colimit diagram.
  have h₁ := (isColimitDiagram_comp_iff_of_areHomotopic hfg (liftCone.{u, u + 1} p)).1 (by
    rw [← Category.assoc]
    exact hf ⟨K, hK, ⟨Iso.refl _⟩⟩ _ h)
  rw [← liftCone_map, isColimitDiagram_liftCone_iff.{u, u + 1}] at h₁
  -- But `g` is `⊥` on the diagram and `⊤` on its apex.
  have h₂ : rightConeApex (p ≫ g) ≤ ULift.up False :=
    ((isColimitDiagram_nerve_iff (p ≫ g)).1 h₁).2 (by
      rintro _ ⟨k, rfl⟩
      exact hc k)
  exact h₂ (le_refl (rightConeApex p))

/-- Let `U` be the poset of the subsets of a set with two elements. It has a coproduct diagram `p`,
which is kept when finite coproducts are adjoined with the relation `p`, and which is lost when they
are adjoined without relations. -/
theorem exists_relation_needed :
    ∃ p : simplicialRightCone (nerve (Discrete (ULift.{u} Bool))) ⟶ nerve (Set (ULift.{u} Bool)),
      IsColimitDiagram p ∧
        (∃ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj _ ⟶ P),
          IsFreeCocompletion shapes {⟨_, liftCone.{u, u + 1} p⟩} j ∧
            SimplicialMap.IsFullyFaithful j ∧ IsColimitDiagram (liftCone.{u, u + 1} p ≫ j)) ∧
        ∀ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj _ ⟶ P),
          IsFreeCocompletion shapes ∅ j → ¬ IsColimitDiagram (liftCone.{u, u + 1} p ≫ j) := by
  let I := ULift.{u} Bool
  have hI : finiteDiscrete (nerve (Discrete I)) := ⟨I, inferInstance, ⟨Iso.refl _⟩⟩
  let F : Discrete I ⥤ Set I := Discrete.functor fun i ↦ {i}
  obtain ⟨p, hpF, hp⟩ := hasColimits (Set I) _ (nerveMap F)
  refine ⟨p, hp, ?_, fun P j hj ↦ not_isColimitDiagram_comp hI p (fun k hk ↦ ?_) hj⟩
  · exact exists_finiteCoproductCompletion hI hp
  · have hub := ((isColimitDiagram_nerve_iff p).1 hp).1
    have hF (x : (nerve (Discrete I)) _⦋0⦌) :
        posetNerveEval (simplicialJoinInl _ (Δ[0] : SSet.{u}) ≫ p) x = {(nerveEquiv x).as} :=
      congrArg (fun q : nerve (Discrete I) ⟶ nerve (Set I) ↦ posetNerveEval q x) hpF
    have hmem (i : I) : i = (nerveEquiv k).as := by
      have h₁ : ({i} : Set I) ⊆ rightConeApex p :=
        (hF (nerveEquiv.symm ⟨i⟩)).symm.trans_le (hub ⟨nerveEquiv.symm ⟨i⟩, rfl⟩)
      exact (hF k ▸ h₁.trans hk) rfl
    exact Bool.false_ne_true (congrArg ULift.down
      ((hmem (ULift.up false)).trans (hmem (ULift.up true)).symm))

end

end HigherToposTheory.Examples.FiniteCoproductCompletion
