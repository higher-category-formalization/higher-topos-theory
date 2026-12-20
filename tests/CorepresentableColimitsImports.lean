module

import HigherToposTheory
import Examples.CorepresentableColimits

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial SSet.modelCategoryQuillen

namespace CorepresentableColimitsImports

set_option backward.isDefEq.respectTransparency false in
example :
    ∃ q : simplicialRightCone spaces.{0} ⟶ spaces.{0},
      (∃ x y : spaces.{0} _⦋0⦌,
        IsEmpty ((spaces.vertexEquiv ((simplicialRightConeDiagram.app spaces.{0} ≫ q).app
          (op ⦋0⦌) x)).obj _⦋0⦌) ∧
        Nonempty ((spaces.vertexEquiv ((simplicialRightConeDiagram.app spaces.{0} ≫ q).app
          (op ⦋0⦌) y)).obj _⦋0⦌)) ∧
      IsColimitDiagram q ∧ HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (spaces.vertexEquiv (colimitConeApex q)).obj) := by
  obtain ⟨q, hb, _, hq⟩ := CorepresentableColimitsExamples.identityColimit
  let p := pointedSpacesProjection.{0}
  let P := Over.mk p
  let x := spaces.ofKan onePointSpace.{0}
  have classified : LeftFibrationCovariantZigzag P (Over.mk (pointedColimitDiagramProjection q)) := by
    suffices h : ∀ b : spaces.{0} ⟶ spaces.{0}, b = 𝟙 _ →
        LeftFibrationCovariantZigzag P (Over.mk (pullback.snd p b)) from h _ hb
    intro b hb'
    subst b
    let e : Over.mk (pullback.snd p (𝟙 spaces.{0})) ≅ P :=
      Over.isoMk (asIso (pullback.fst p (𝟙 spaces.{0}))) (by
        change pullback.fst p (𝟙 spaces.{0}) ≫ p = pullback.snd p (𝟙 spaces.{0})
        rw [pullback.condition, Category.comp_id])
    have hp' : leftFibrations (pullback.snd p (𝟙 spaces.{0})) :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback p _) leftFibrations_pointedSpacesProjection
    exact Relation.EqvGen.rel _ _ ⟨leftFibrations_pointedSpacesProjection, hp', e.inv,
      covariantHEquivalences_of_rlp_monomorphisms e.inv (MorphismProperty.rlp_of_isIso _ _)⟩
  have corepresented : LeftFibrationCovariantZigzag P
      (Over.mk (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ spaces.{0}))) := by
    have hx : (SSet.const x : Δ[0] ⟶ spaces.{0}) = onePointSpaceVertex :=
      (SSet.yonedaEquiv_symm_zero x).symm.trans (spaces.yonedaEquiv_symm_ofKan onePointSpace)
    rw [hx]
    exact Relation.EqvGen.refl _
  refine ⟨q, ?_, hq, ?_⟩
  · rw [hb]
    exact CorepresentableColimitsExamples.identityNonconstant
  · let X := spaces.vertexEquiv (colimitConeApex q)
    let : (spaces.vertexEquiv (colimitConeApex q)).obj.KanComplex := X.property
    let : (Δ[0] : SSet.{0}).KanComplex :=
      (isFibrant_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{0})) stdSimplex.isTerminalObj₀).2 inferInstance
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1
        (isWeaklyContractible_colimitApex_of_corepresentable q hq P classified x corepresented))

example : List Lean.Name :=
  [``isWeaklyContractible_colimitApex_of_corepresentable_of_categoricalEquivalence,
    ``pointedSpacesPullback_zigzag_of_areHomotopic,
    ``coherentCovariantYonedaDiagramIso,
    ``coherentCovariantYonedaDiagram_vertex,
    ``coherentCovariantYonedaDiagram_zigzag,
    ``isWeaklyContractible_colimitApex_of_equivalent_coherentCovariantYoneda]

end CorepresentableColimitsImports
