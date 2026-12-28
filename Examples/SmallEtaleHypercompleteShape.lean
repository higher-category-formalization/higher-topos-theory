module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.SmallEtaleHypercompleteShape
import HigherToposTheory.Chapter7.SkyscraperSheaves

/-! The Boolean flip on the actual étale site over `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SmallEtaleHypercompleteShape

open SmallEtaleLimitSite HoyoisFullDHI HoyoisTestSpaceNaturality PresheafToposProducts ToposShape

noncomputable section

private abbrev base : Scheme := Spec (.of ℤ)

private def flip : discreteKan Bool ⟶ discreteKan Bool :=
  discreteKanFunctor.map (TypeCat.ofHom Bool.not)

private theorem flip_ne_id :
    (spacesEdgeOfHom flip).edge ≠ (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge := by
  intro h
  have e : spacesEdgeOfHom flip = spacesEdgeOfHom (𝟙 (discreteKan Bool)) := Edge.ext h
  have hmap := congrArg spacesHom e
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hmap
  exact Bool.noConfusion
    (show true = false from congrArg (fun f ↦ f.hom.app (op ⦋0⦌) false) hmap)

/-- The Boolean flip differs from the identity on the original constant presheaf diagram over
`Spec ℤ`. Evaluation at the representative of the identity detects the difference. -/
theorem originalCoefficients_move :
    (testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge ≠
      (testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge := by
  intro h
  apply flip_ne_id
  let e := evalAtFinal (nerve (Site base)) (nerveEquiv.symm (⊤_ (Site base))) spaces.{0}
  have h' := congrArg (e.app (op ⦋1⦌)) h
  change (testPresheaf (Site base) ≫ e).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge =
    (testPresheaf (Site base) ≫ e).app (op ⦋1⦌) (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge at h'
  have he : testPresheaf (Site base) ≫ e = 𝟙 spaces.{0} :=
    testPresheaf_comp_evalAtFinal _
  rw [he] at h'
  exact h'

/-- The actual inverse image applies the named étale sheafification and hypercompletion to
the original Boolean flip edge. -/
theorem hypercompleteSections_flip :
    let A := fixedGlobalSectionsSiteData (topology base)
    (hypercompleteSections base).inverseImage.app (op ⦋1⦌) (spacesEdgeOfHom flip).edge =
      (A.a ≫ A.L).app (op ⦋1⦌)
        ((testPresheaf (Site base)).app (op ⦋1⦌) (spacesEdgeOfHom flip).edge) := by
  rw [hypercompleteSections_inverseImage]
  rfl

private def boolTest : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom flip).edge

private theorem boolTest_truncated (t : (Δ[1] : SSet.{1}) _⦋0⦌) :
    ∃ n : ℤ, IsTruncatedObject n (boolTest.app (op ⦋0⦌) t) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have h (i : Fin 2) :
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫ boolTest =
        SSet.yonedaEquiv.symm (spaces.ofKan (discreteKan Bool)) := by
    fin_cases i
    · exact (stdSimplex.δ_one_eq_const.symm ▸ (spacesEdgeOfHom flip).δ_one_yonedaEquiv_symm)
    · exact (stdSimplex.δ_zero_eq_const.symm ▸ (spacesEdgeOfHom flip).δ_zero_yonedaEquiv_symm)
  have hi := congrArg SSet.yonedaEquiv (h i)
  rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hi
  exact ⟨0, hi.symm ▸ isTruncatedObject_ofKan_discreteKan Bool⟩

/-- The bounded-to-ordinary map over `Spec ℤ` is invertible on a truncated test whose edge
is Boolean negation. The identity test has the same endpoints and a different edge. -/
theorem movingTruncatedComparison :
    boolTest ≠ SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
      IsIso ((mapHomotopyCategory (restrictProSpaceAlong boolTest)).map
        (boundedShapeToOrdinaryShape base)) := by
  refine ⟨fun h ↦ flip_ne_id (SSet.yonedaEquiv.symm.injective h), ?_⟩
  apply isIso_restrict_boundedShapeToOrdinaryShape
  exact boolTest_truncated

/-- The Boolean negation edge as a diagram in the finitely truncated test subcategory. -/
private def boolTruncatedTest :
    (Δ[1] : SSet.{1}) ⟶ (finitelyTruncatedObjects spaces.{0}).toSSet :=
  Subcomplex.lift boolTest (range_le_fullSubcategory_of_vertices _ _ boolTest_truncated)

private theorem boolTruncatedTest_ι :
    boolTruncatedTest ≫ (finitelyTruncatedObjects spaces.{0}).ι = boolTest :=
  Subcomplex.lift_ι _ _

private theorem restrict_boolTruncatedTest :
    restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι ≫
        opFunctor.map ((MonoidalClosed.pre boolTruncatedTest).app spaces.{0}) =
      restrictProSpaceAlong boolTest := by
  rw [← boolTruncatedTest_ι]
  unfold restrictProSpaceAlong
  rw [← Functor.map_comp, Category.assoc, MonoidalClosed.pre_map]
  rfl

/-- The chosen Postnikov diagram of the bounded étale shape of `Spec ℤ` gives a
limit cone on the Boolean flip. Its whole diagram and its literal apex restrict
to the original test arrow, and the named comparison to ordinary shape is invertible there. -/
theorem movingBoundedPostnikovPresentation :
    boolTruncatedTest ≫ (finitelyTruncatedObjects spaces.{0}).ι ≠
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
    let P := boundedShapeProtruncation base
    let r := opFunctor.map ((MonoidalClosed.pre boolTruncatedTest).app spaces.{0})
    IsLimitDiagram (P.cone ≫ r) ∧
      simplicialLeftConeDiagram.app P.index ≫ (P.cone ≫ r) =
        P.diagram ≫ (finitelyTruncatedObjects spaces.{0}).ι ≫ spacesToProSpaces ≫
          restrictProSpaceAlong boolTest ∧
      (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
        (restrictProSpaceAlong boolTest).app (op ⦋0⦌)
          (HypercoverInitiality.boundedProVertex (topology base) (⊤_ (Site base))) ∧
      IsIso ((mapHomotopyCategory r).map (boundedShapeProtruncationToOrdinaryShape base)) := by
  refine ⟨boolTruncatedTest_ι.symm ▸ movingTruncatedComparison.1, ?_⟩
  let P := boundedShapeProtruncation base
  let r := opFunctor.map ((MonoidalClosed.pre boolTruncatedTest).app spaces.{0})
  refine ⟨P.isLimitDiagram_pre boolTruncatedTest, ?_, ?_, ?_⟩
  · change simplicialLeftConeDiagram.app P.index ≫ (P.cone ≫ r) = _
    rw [← Category.assoc, P.cone_base]
    simp only [Category.assoc, r, restrict_boolTruncatedTest]
    rfl
  · change (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) = _
    rw [NatTrans.comp_app_apply, P.cone_apex]
    change (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{0}).ι ≫ r).app (op ⦋0⦌) _ = _
    rw [restrict_boolTruncatedTest]
  · let := isIso_boundedShapeProtruncationToOrdinaryShape base
    exact (mapHomotopyCategory r).map_isIso _

end

end HigherToposTheory.Examples.SmallEtaleHypercompleteShape
