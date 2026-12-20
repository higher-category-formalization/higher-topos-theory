module

import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.CoherentCovariantYoneda
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
A two-object coherent nerve exercises the comparison on a covariant Hom
with both an empty and an inhabited value. Its actual pointed pullback
constructs a colimit cone to which the coherent Yoneda colimit theorem applies.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial SSet.modelCategoryQuillen

namespace CoherentCovariantYonedaExamples

noncomputable section

private abbrev B := discreteSimplicialCategory (Cat.of (Fin 2))

private theorem homKan (x y : B) : (x ⟶[SSet.{0}] y).KanComplex :=
  kanComplex_const ((show Fin 2 from x) ⟶ (show Fin 2 from y))

private abbrev K := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op

private abbrev a : B := (0 : Fin 2)

private abbrev F : K ⟶ spaces.{0} :=
  coherentCovariantYonedaDiagram (𝟙 K) a (fun x ↦ homKan x a)

private abbrev x : K _⦋0⦌ := coherentCovariantYonedaVertex a

set_option backward.isDefEq.respectTransparency false in
example :
    (∃ x y : K _⦋0⦌, IsEmpty ((spaces.vertexEquiv (F.app (op ⦋0⦌) x)).obj _⦋0⦌) ∧
      Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) y)).obj _⦋0⦌)) ∧
    ∃ q : simplicialRightCone K ⟶ spaces.{0}, simplicialRightConeDiagram.app K ≫ q = F ∧
      IsColimitDiagram q ∧ IsWeaklyContractible (spaces.vertexEquiv (colimitConeApex q)).obj := by
  let z : B := (1 : Fin 2)
  refine ⟨⟨coherentCovariantYonedaVertex z, x, ?_, ?_⟩, ?_⟩
  · unfold F
    rw [coherentCovariantYonedaDiagram_vertex]
    simp only [coherentCovariantYonedaVertex, NatTrans.id_app, ConcreteCategory.id_apply,
      Equiv.apply_symm_apply]
    exact ⟨fun f ↦ (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f)⟩
  · unfold F
    rw [coherentCovariantYonedaDiagram_vertex]
    simp only [x, coherentCovariantYonedaVertex, NatTrans.id_app, ConcreteCategory.id_apply,
      Equiv.apply_symm_apply]
    exact ⟨𝟙 (0 : Fin 2)⟩
  · let hKan (x y : coherentYonedaLift B) : (x ⟶[SSet.{1}] y).KanComplex :=
      (kanComplex_ulift_iff (x.down ⟶[SSet.{0}] y.down)).2 (homKan x.down y.down)
    let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
      @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{1} (coherentYonedaLift B)) _ _ hKan
    let : K.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    let U := simplicialUndercategory (SSet.const x : Δ[0] ⟶ K)
    let p := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ K)
    let e := coherentCovariantYonedaDiagramIso (𝟙 K) a (fun y ↦ homKan y a)
    let ep : pullback p (𝟙 K) ≅ U := asIso (pullback.fst p (𝟙 K))
    let totalIso := (Over.forget K).mapIso (e.symm) ≪≫ ep
    have hTotal : IsWeaklyContractible (pullback pointedSpacesProjection F) :=
      (isWeaklyContractible_iff_of_iso totalIso).2 (isWeaklyContractible_simplicialUndercategory_vertex x)
    let y := spaces.ofKan onePointSpace.{0}
    let L := SSet.uliftFunctor.{1, 0}
    let t : IsTerminal onePointSpace.{0}.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
    let w := (t.isTerminalObj L).uniqueUpToIso stdSimplex.isTerminalObj₀
    have hL : IsWeaklyContractible (L.obj onePointSpace.{0}.obj) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).2
        (show IsIso (toKanHomotopyCategory.map w.hom) from inferInstance)
    let m := liftedSpaceToPointedFiber onePointSpace.{0}
    have hm := simplicialGeometricWeakEquivalences_of_homotopyInverse
      (liftedSpaceToPointedFiber_inverse onePointSpace.{0})
    have hY := (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hm).1 hL
    let g := stdSimplex.isTerminalObj₀.from (pullback F pointedSpacesProjection) ≫ w.inv ≫ m
    have hg := simplicialGeometricWeakEquivalences_of_isWeaklyContractible g
      ((isWeaklyContractible_iff_of_iso (pullbackSymmetry F pointedSpacesProjection)).2 hTotal) hY
    obtain ⟨q, hqF, _, hq⟩ := exists_colimitDiagram_spaces_of_geometric_fibreMap F y g hg
    refine ⟨q, hqF, hq, isWeaklyContractible_colimitApex_of_equivalent_coherentCovariantYoneda
      homKan (𝟙 K) (.of_isIso _) a q hq ?_⟩
    rw [hqF]
    exact AreHomotopic.refl F

end

end CoherentCovariantYonedaExamples
