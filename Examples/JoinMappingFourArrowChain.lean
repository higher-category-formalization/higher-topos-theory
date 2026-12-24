module

import HigherToposTheory.Chapter4.JoinMappingChainCompatibility
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
Non-trivial examples for HTT Remark 4.1.1.6 (`JoinMappingBridge`, `JoinMappingBridgeStructure`,
`JoinMappingFourArrowChain`, `JoinMappingBridgeCylinder`, `JoinMappingChainCompatibility`):

1. The first and last edges `firstEdge, lastEdge : Δ[1] ⟶ Δ[3]` exhibit a non-trivial
   quasicategory bridge `D = joinMappingBridge firstEdge lastEdge` with two distinct vertices,
   four geometric weak equivalences, and strict compatibility
   `joinMappingFourArrowIso firstEdge lastEdge = joinMappingHomotopyIso firstEdge lastEdge`.
2. Precomposing `firstEdge` and `lastEdge` with vertices `Δ[0] ⟶ Δ[1]` yields concrete
   simultaneous diagram-change naturality squares for all four arrows and the induced
   homotopy-category isomorphism.
3. Terminal discriminator: when `C = Δ[0]`, the projection `D ⟶ Δ[1]` is an isomorphism.
4. Explicit combinatorial obstructions: no cosimplicial map `SimplexCategory.rev ⋙ Q• ⟶ Δ•`
   and no cosimplicial map `Q• ⟶ SimplexCategory.rev ⋙ Q•` exist, certifying why the printed
   |N|_{Q•} is replaced by Sd(N).
-/

open CategoryTheory CategoryTheory.Limits SSet
open CartesianMonoidalCategory (snd)
open MonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory

namespace JoinMappingFourArrowChainExamples

noncomputable section

private def firstEdge : (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  HigherToposTheory.simplicialJoinInl Δ[1] Δ[1] ≫
    (HigherToposTheory.simplicialJoinStdIso 1 1).hom

private def lastEdge : (Δ[1] : SSet.{0}) ⟶ Δ[3] :=
  HigherToposTheory.simplicialJoinInr Δ[1] Δ[1] ≫
    (HigherToposTheory.simplicialJoinStdIso 1 1).hom

/-- The bridge `D = joinMappingBridge firstEdge lastEdge` is a quasicategory with two distinct
vertices `x ≠ y`, and all four arrows of the HTT 4.1.1.6 chain are geometric weak equivalences. -/
example :
    (joinMappingBridge firstEdge lastEdge).Quasicategory ∧
    joinMappingBridgeLeftVertex firstEdge lastEdge ≠
      joinMappingBridgeRightVertex firstEdge lastEdge ∧
    simplicialGeometricWeakEquivalences (joinMappingChainArrow1 firstEdge lastEdge) ∧
    simplicialGeometricWeakEquivalences (joinMappingChainArrow2 firstEdge lastEdge) ∧
    simplicialGeometricWeakEquivalences (joinMappingChainArrow3 firstEdge lastEdge) ∧
    simplicialGeometricWeakEquivalences (joinMappingChainArrow4 firstEdge lastEdge) :=
  ⟨quasicategory_joinMappingBridge firstEdge lastEdge,
    joinMappingBridgeLeftVertex_ne_rightVertex firstEdge lastEdge,
    joinMappingChainArrow1_geometricWeakEquivalence firstEdge lastEdge,
    joinMappingChainArrow2_geometricWeakEquivalence firstEdge lastEdge,
    joinMappingChainArrow3_geometricWeakEquivalence firstEdge lastEdge,
    joinMappingChainArrow4_geometricWeakEquivalence firstEdge lastEdge⟩

/-- The four-arrow chain isomorphism strictly equals the Lemma 4.1.1.5 / Remark 4.1.1.6 cylinder
isomorphism on `(firstEdge, lastEdge)`. -/
example :
    joinMappingFourArrowIso firstEdge lastEdge =
      joinMappingHomotopyIso firstEdge lastEdge :=
  joinMappingFourArrowIso_eq_joinMappingHomotopyIso firstEdge lastEdge

/-- Non-trivial simultaneous diagram change: restricting `firstEdge` to its initial vertex
`0 : Δ[0] ⟶ Δ[1]` and `lastEdge` to its terminal vertex `1 : Δ[0] ⟶ Δ[1]` inside `Δ[3]`
commutes strictly with all four chain arrows and with `joinMappingFourArrowIso`. -/
example :
    let a : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
    let b : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
    let p' : (Δ[0] : SSet.{0}) ⟶ Δ[3] := a ≫ firstEdge ≫ 𝟙 Δ[3]
    let q' : (Δ[0] : SSet.{0}) ⟶ Δ[3] := b ≫ lastEdge ≫ 𝟙 Δ[3]
    rightMappingRealization.{0}.map
        (joinLeftMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl) ≫
      joinMappingChainArrow1 p' q' =
        joinMappingChainArrow1 firstEdge lastEdge ≫
          joinLeftMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl ∧
    rightMappingRealization.{0}.map
        (joinLeftMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl) ≫
      joinMappingChainArrow2 p' q' =
        joinMappingChainArrow2 firstEdge lastEdge ≫
          joinMappingChainMiddleChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl ∧
    SSet.sd.{0}.map (joinRightMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl) ≫
      joinMappingChainArrow3 p' q' =
        joinMappingChainArrow3 firstEdge lastEdge ≫
          joinMappingChainMiddleChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl ∧
    SSet.sd.{0}.map (joinRightMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl) ≫
      joinMappingChainArrow4 p' q' =
        joinMappingChainArrow4 firstEdge lastEdge ≫
          joinRightMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl ∧
    classOf (X := kanJoinLeftMapping firstEdge lastEdge) (Y := kanJoinLeftMapping p' q')
        (joinLeftMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl) ≫
      (joinMappingFourArrowIso p' q').hom =
        (joinMappingFourArrowIso firstEdge lastEdge).hom ≫
          classOf (X := kanJoinRightMapping firstEdge lastEdge) (Y := kanJoinRightMapping p' q')
            (joinRightMappingChange firstEdge lastEdge a b (𝟙 Δ[3]) rfl rfl) :=
  ⟨joinMappingChainArrow1_naturality firstEdge lastEdge _ _ _ rfl rfl,
    joinMappingChainArrow2_naturality firstEdge lastEdge _ _ _ rfl rfl,
    joinMappingChainArrow3_naturality firstEdge lastEdge _ _ _ rfl rfl,
    joinMappingChainArrow4_naturality firstEdge lastEdge _ _ _ rfl rfl,
    joinMappingFourArrowIso_naturality firstEdge lastEdge _ _ _ rfl rfl⟩

/-- Non-vacuous terminal discriminator: over the terminal simplicial set `Δ[0]`, the bridge
projection `joinMappingBridgeProjection p q : D ⟶ Δ[1]` is an isomorphism. -/
example (p q : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    IsIso (joinMappingBridgeProjection p q) :=
  isIso_joinMappingBridgeProjection_of_isTerminal p q stdSimplex.isTerminalObj₀

/-- Combinatorial obstruction witnesses: there is no cosimplicial natural transformation
`SimplexCategory.rev ⋙ rightMappingCoherentWeight ⟶ stdSimplex.{0}` and no cosimplicial natural
transformation `rightMappingCoherentWeight ⟶ SimplexCategory.rev ⋙ rightMappingCoherentWeight`. -/
example :
    IsEmpty (SimplexCategory.rev ⋙
      rightMappingCoherentWeight coherentRealization.{0} coherentRealizationObjectsIso.{0} ⟶
      SSet.stdSimplex.{0}) ∧
    IsEmpty (rightMappingCoherentWeight coherentRealization.{0} coherentRealizationObjectsIso.{0} ⟶
      SimplexCategory.rev ⋙
        rightMappingCoherentWeight coherentRealization.{0} coherentRealizationObjectsIso.{0}) :=
  ⟨no_cosimplicial_rev_rightMappingWeight_to_stdSimplex.{0},
    no_cosimplicial_rightMappingWeight_to_rev.{0}⟩

end

end JoinMappingFourArrowChainExamples
