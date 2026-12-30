module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechExistence
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.ColimitChoice
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CoskeletalComparison

import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechInduction
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Index
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.SuccessorRealization
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Induction using the original matching comparison

The Čech nerve here is formed on the actual adjunction edge. The successor
step takes the degreewise effective epimorphisms and the lower-degree
equivalences of that edge.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal SimplicialCoskeleton

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual original unit, viewed in the diagram category indexed by the
nerve of the opposite ordinary simplex category. -/
def MatchingAdjunction.raisedUnit {k : WithBot ℕ} {X : SSet.{u}} [X.Quasicategory]
    (R : MatchingAdjunction k X) (U : SimplicialObjectIn X) :
    let J := SimplexIndex.{u}
    let e := (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
    ((ihom J).obj X).Edge (functionSpaceVertexEquiv J X (e ≫ U))
      (functionSpaceVertexEquiv J X (e ≫ R.cosk U)) := by
  intro J e
  exact ((R.unitAt U).map ((pre e).app X)).ofEq
    (functionSpaceVertexEquiv_pre e U) (functionSpaceVertexEquiv_pre e (R.cosk U))

/-- The evaluated original unit in the indicated degree of the raised
ordinary index. This is the edge whose effective epimorphism and
equivalence properties are used in the successor step. -/
abbrev MatchingAdjunction.raisedComponent {k : WithBot ℕ} {X : SSet.{u}} [X.Quasicategory]
    (R : MatchingAdjunction k X) (U : SimplicialObjectIn X) (m : ℕ) :=
  (R.raisedUnit U).map (evalAtVertex (nerveVertex (op (AsSmall.up.obj ⦋m⦌))) X)


private theorem diagramEvaluation_const_eq_evalAtVertex {A X : SSet.{u}} (a : A _⦋0⦌) :
    diagramEvaluation (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) X = evalAtVertex a X := by
  let p : (Δ[0] : SSet.{u}) ⟶ A := SSet.const a
  let z := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have hv : p.app (op ⦋0⦌) z = a := by
    exact (by rw [SSet.yonedaEquiv_const] :
      SSet.yonedaEquiv p = a)
  have h : pointCotensorNatIso.hom.app X = evalAtVertex z X := by
    rw [← Category.id_comp (evalAtVertex z X), comp_evalAtVertex, uncurry_id_eq_ev,
      pointCotensorNatIso_hom_app]
  rw [diagramEvaluation, h, ParametrizedFatOvercategory.pre_eval, hv]

/-- Evaluation after changing the presentation of the index gives the
same edge simplex as evaluation in the original matching-map definition. -/
theorem MatchingAdjunction.raisedComponent_edge {k : WithBot ℕ} {X : SSet.{u}} [X.Quasicategory]
    (R : MatchingAdjunction k X) (U : SimplicialObjectIn X) (m : ℕ) :
    (R.raisedComponent U m).edge = (R.component U m).edge := by
  let e := (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  let a := nerveVertex (op (AsSmall.up.obj ⦋m⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)
  have ha : e.app (op ⦋0⦌) a = simplexDegreeVertex m := by
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  have h : (pre e).app X ≫ evalAtVertex a X =
      diagramEvaluation (SSet.const (simplexDegreeVertex.{u} m)) X := by
    rw [ParametrizedFatOvercategory.pre_eval, ha, diagramEvaluation_const_eq_evalAtVertex]
  change (evalAtVertex a X).app (op ⦋1⦌)
      (((pre e).app X).app (op ⦋1⦌) (R.unitAt U).edge) =
    (diagramEvaluation (SSet.const (simplexDegreeVertex.{u} m)) X).app (op ⦋1⦌) (R.unitAt U).edge
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) _

private theorem isIso_homMk_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    (f : X.Edge a b) (g : X.Edge a' b') (h : f.edge = g.edge)
    (hIso : IsIso (HomotopyCategory.homMk f)) : IsIso (HomotopyCategory.homMk g) := by
  have ha : a = a' := by rw [← f.src_eq, ← g.src_eq, h]
  have hb : b = b' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  subst a'
  subst b'
  have he : f = g := by cases f; cases g; cases h; rfl
  exact he ▸ hIso

private theorem cechColumn_augmentation_edge {X : SSet.{u}} (W : CechNerveIndex.{u} ⟶ X) (m : ℕ) :
    (cechColumn W ⦋m⦌).app (op ⦋1⦌) augmentationEdge =
      ((nerve.edgeMk ((AsSmall.up.map (zeroRowAugmentation ⦋m⦌)).op)).map W).edge := by
  simp only [cechColumn, NatTrans.comp_app, ConcreteCategory.comp_apply]
  congr 1
  exact ComposableArrows.ext₁ rfl rfl (by rfl)

/-- The original successor realization from the actual predecessor
coskeleton and the degreewise comparisons on its unit. -/
theorem hasFinalColimit_of_successor_matchingUnit {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost ((n + 1 : ℕ) : WithBot ℕ)) U)
    (hPrev : HasFinalColimit ((R (n : ℕ)).cosk U))
    (hEpi : ∀ m, IsEffectiveEpimorphism ((R (n : ℕ)).raisedComponent U m))
    (hLow : ∀ m, m < n + 1 → IsIso (HomotopyCategory.homMk ((R (n : ℕ)).raisedComponent U m))) :
    HasFinalColimit U := by
  let e := (nerveOpIso (AsSmall.{u} SimplexCategory)).hom
  let V := (R (n : ℕ)).cosk U
  let f := (R (n : ℕ)).raisedUnit U
  obtain ⟨Q, hQ, hColumns⟩ := exists_cechNerveOf_diagram hX f
  let W := cechOfDiagram Q
  have hZero : cechZeroRow W = e ≫ U := by
    dsimp only [W]
    rw [zeroRow_cechOfDiagram]
    have h := hQ.degree_zero
    rw [AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    change Q.app (op ⦋0⦌) (augmentedSimplexVertex 0) =
      functionSpaceVertexEquiv SimplexIndex.{u} X (e ≫ U) at h
    exact (congrArg (functionSpaceVertexEquiv SimplexIndex.{u} X).symm h).trans
      (Equiv.symm_apply_apply _ _)
  have hEmpty : emptyRowInclusion.{u} ≫ W = e ≫ V := by
    dsimp only [W]
    rw [emptyRow_cechOfDiagram, hQ.augmentation]
    exact Equiv.symm_apply_apply _ _
  have hW (m : SimplexCategory) : ∃ (a b : X _⦋0⦌) (f : X.Edge a b),
      IsCechNerveOf (cechColumn W m) f ∧ IsEffectiveEpimorphism f := by
    obtain ⟨m⟩ := m
    exact ⟨_, _, _, hColumns ⦋m⦌, hEpi m⟩
  have hL (m : ℕ) (hm : m < n + 1) : IsIso (HomotopyCategory.homMk
      ((nerve.edgeMk ((AsSmall.up.map (zeroRowAugmentation ⦋m⦌)).op)).map W)) :=
    isIso_homMk_of_edge_eq _ _ ((hColumns ⦋m⦌).2.symm.trans (cechColumn_augmentation_edge W m)) (hLow m hm)
  have hC : HasFinalColimit (emptyRowInclusion.{u} ≫ W) :=
    hEmpty.symm ▸ (hasFinalColimit_precomp_iff (isCofinal_of_isIso e) V).2 hPrev
  obtain ⟨s, hs⟩ := exists_semisimplicialColimitSection hCol
  apply (hasFinalColimit_precomp_iff (isCofinal_of_isIso e) U).1
  rw [← hZero]
  exact hasFinalColimit_cechZeroRow_of_diagonal s hs W (n + 1)
    (hZero.symm ▸ (isCoskeletal_iff_pointwiseRightKan _ _).2 hU) hL
    (hasFinalColimit_cechDiagonal W hW hC)


/-- The three matching assertions needed for the original successor step.
The edge in the last two assertions is the chosen adjunction unit with
its actual coskeleton as target. -/
structure SuccessorMatchingAssertions {X : SSet.{u}} [X.Quasicategory]
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X) : Prop where
  predecessor_hypercover : IsHypercover R ((R (n : ℕ)).cosk U)
  degreewise_effective : ∀ m, IsEffectiveEpimorphism ((R (n : ℕ)).raisedComponent U m)
  below_equivalence : ∀ m, m < n + 1 →
    IsIso (HomotopyCategory.homMk ((R (n : ℕ)).raisedComponent U m))

/-- The realization induction as a function of the successor matching
assertions. The finite matching comparison supplies the indicated input. -/
theorem hasFinalColimit_of_successorMatchingAssertions
    {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (R : ∀ k, MatchingAdjunction k X)
    (hStep : ∀ (n : ℕ) (U : SimplicialObjectIn X),
      IsPointwiseRightKan (diagramDegreeAtMost ((n + 1 : ℕ) : WithBot ℕ)) U →
      IsHypercover R U → SuccessorMatchingAssertions R n U)
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U) (hCover : IsHypercover R U) :
    HasFinalColimit U := by
  induction n generalizing U with
  | zero =>
    obtain ⟨V, ⟨hV, hReal⟩, hFinal⟩ :=
      exists_geometricRealization_of_zeroCoskeletal_hypercover R U hU hCover
    refine ⟨augmentedSimplicialObjectConeEquiv X V, (augmentedSimplicialObjectConeEquiv_inl V).trans hV,
      hReal, ?_⟩
    rw [augmentedSimplicialObjectConeEquiv_inr]
    exact (SimplicialMap.isHFinal_iff_isFinal _).2 hFinal
  | succ n ih =>
    let V := (R (n : ℕ)).cosk U
    have hV : IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) V :=
      (R (n : ℕ)).right.pointwise (functionSpaceVertexEquiv _ X (inclusion _ ≫ U))
    let h := hStep n U hU hCover
    exact hasFinalColimit_of_successor_matchingUnit hX hCol R n U hU
      (ih V hV h.predecessor_hypercover) h.degreewise_effective h.below_equivalence


/-- Express a final colimit of the original simplicial object as its
actual augmented geometric realization. -/
theorem HasFinalColimit.exists_geometricRealization {X : SSet.{u}} [X.Quasicategory]
    {U : SimplicialObjectIn X} (hU : HasFinalColimit U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) := by
  obtain ⟨c, hc, hLim, hFinal⟩ := hU
  let V := (augmentedSimplicialObjectConeEquiv X).symm c
  have hV : augmentedSimplicialObjectConeEquiv X V = c := Equiv.apply_symm_apply _ _
  refine ⟨V, ⟨?_, ?_⟩, ?_⟩
  · rw [← augmentedSimplicialObjectConeEquiv_inl, hV, hc]
  · rwa [hV]
  · rwa [← augmentedSimplicialObjectConeEquiv_inr, hV]

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
