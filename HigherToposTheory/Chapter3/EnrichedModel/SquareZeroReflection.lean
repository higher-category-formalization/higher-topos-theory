module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentTransfer

/-!
# The domain of invertibility in HTT Remark A.3.2.21

[HTT Remark A.3.2.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882) (April
2017, printed p. 864) asserts the converse to Lemma A.3.2.20 for a Quillen equivalence.
Definition A.3.2.12 presupposes that every object is cofibrant. The degree-zero projection
from the square-zero model to sets is a strong monoidal left Quillen equivalence into an
excellent model category. Its source satisfies (A1)–(A4) but contains a noncofibrant fold
object, as in the [source audit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3253#issuecomment-7909147750).
Thus all-object cofibrancy of the source cannot be inferred from those hypotheses.
The strict inversion pushout condition (∗) itself holds on both sides since all maps are
weak equivalences. The corresponding positive reflection result with source cofibrancy is
`HigherToposTheory.JoyalExcellentModelCategory.invertibilityHypothesis_of_monoidalLeftQuillenEquivalence`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.SquareZeroCofibrancy

noncomputable section

universe u

/-- The degree-zero projection from the square-zero model to sets. -/
abbrev degreeZeroProjection : Counterexample.{u} ⥤ Type u :=
  CategoryTheory.Prod.fst (Type u) Base.{u}

/-- The right adjoint to degree-zero projection inserts the terminal object in degree one. -/
abbrev withTerminalComponent : Type u ⥤ Counterexample.{u} :=
  CategoryTheory.Prod.sectL (Type u) (⊤_ Base.{u})

/-- A map into the terminal degree-one component is unique. -/
def degreeZeroProjectionAdjunction : degreeZeroProjection.{u} ⊣ withTerminalComponent.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ ↦
        { toFun := fun f ↦ (f, terminal.from X.2)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Prod.ext rfl (terminalIsTerminal.hom_ext _ _) }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ Prod.ext rfl (terminalIsTerminal.hom_ext _ _) }

/-- Degree-zero projection with the Cartesian unit and tensor comparison isomorphisms. -/
scoped instance degreeZeroProjectionMonoidal : degreeZeroProjection.{u}.Monoidal :=
  SquareZero.fstMonoidal

/-- Cofibrations are coordinatewise injections and every map is a weak equivalence. -/
theorem degreeZeroProjectionAdjunction_isQuillenAdjunction :
    IsQuillenAdjunction degreeZeroProjectionAdjunction.{u} := by
  have hc {X Y : Counterexample.{u}} (f : X ⟶ Y) (hf : Cofibration f) :
      Cofibration (degreeZeroProjection.map f) :=
    (type_cofibration_iff _).2 ((product_cofibration_iff f).1 hf).1
  exact ⟨fun _ _ f hf ↦ (cofibration_iff _).1 (hc f ((cofibration_iff f).2 hf)),
    fun _ _ f hf ↦ (mem_trivialCofibrations_iff _).2
      ⟨hc f ((mem_trivialCofibrations_iff f).1 hf).1, (weakEquivalence_iff _).2 trivial⟩⟩

/-- Both sides of the cofibrant–fibrant test hold because every map is a weak equivalence. -/
theorem degreeZeroProjection_weakEquivalenceCriterion :
    degreeZeroProjectionAdjunction_isQuillenAdjunction.{u}.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  exact ⟨fun _ ↦ (weakEquivalence_iff _).2 trivial, fun _ ↦ (weakEquivalence_iff _).2 trivial⟩

/-- **HTT Remark A.3.2.21, domain of (A5).** The degree-zero projection is a strong monoidal
left Quillen equivalence to an excellent target. Its source satisfies (A1)–(A4) and fails (A5). -/
theorem not_isExcellentModelCategory_of_monoidalLeftQuillenEquivalence :
    SatisfiesAxiomsOneToFour Counterexample.{u} ∧ IsExcellentModelCategory (Type u) ∧
      Nonempty degreeZeroProjection.{u}.Monoidal ∧
      (∃ h : IsQuillenAdjunction degreeZeroProjectionAdjunction.{u}, h.WeakEquivalenceCriterion) ∧
      ¬ IsExcellentModelCategory Counterexample.{u} :=
  ⟨satisfiesAxiomsOneToFour_counterexample, isExcellentModelCategory_type, ⟨inferInstance⟩,
    ⟨degreeZeroProjectionAdjunction_isQuillenAdjunction, degreeZeroProjection_weakEquivalenceCriterion⟩,
    fun h ↦ fold_not_cofibrant (h.allCofibrant foldObject)⟩

end

end HigherToposTheory.SquareZeroCofibrancy
