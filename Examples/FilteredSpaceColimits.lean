module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.FilteredHFinal
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter7.EvaluatedLeftFibrationColimitCones
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits

/-!
The cofinal map selecting the terminal endpoint of the walking arrow
restricts the empty-to-point diagram to the point. The two endpoint
restrictions differ, and the comparison of colimit functors uses the
terminal endpoint on the full parameter simplicial set.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace FilteredSpaceColimitsExamples

noncomputable section

local instance smallSimplex (n : ℕ) : FunctorToTypes.Small.{0} (Δ[n] : SSet.{1}) :=
  fun _ ↦ small_of_injective (f := stdSimplex.objEquiv) stdSimplex.objEquiv.injective

private def emptyToUnit : (PEmpty : Type 0) ⟶ (PUnit : Type 0) := ↾fun _ ↦ PUnit.unit

private def emptyToPoint : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm
    (discreteSpaces.app (op ⦋1⦌) (ComposableArrows.mk₁ emptyToUnit))

private abbrev terminalEndpoint := SSet.stdSimplex.{1}.δ (0 : Fin 2)

private theorem terminalEndpoint_value :
    SSet.yonedaEquiv (terminalEndpoint ≫ emptyToPoint) = spaces.ofKan (discreteKan PUnit) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, emptyToPoint, Equiv.apply_symm_apply]
  have h : (nerve (Type 0)).δ 0 (ComposableArrows.mk₁ emptyToUnit) =
      nerveEquiv.symm (PUnit : Type 0) := ComposableArrows.ext₀ rfl
  exact ((discreteSpaces.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op _).symm).trans
    ((congrArg (fun a ↦ discreteSpaces.app (op ⦋0⦌) a) h).trans (discreteSpaces_vertex PUnit))

private theorem initialEndpoint_value :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint) = spaces.ofKan (discreteKan PEmpty) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, emptyToPoint, Equiv.apply_symm_apply]
  have h : (nerve (Type 0)).δ 1 (ComposableArrows.mk₁ emptyToUnit) =
      nerveEquiv.symm (PEmpty : Type 0) := ComposableArrows.ext₀ rfl
  exact ((discreteSpaces.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op _).symm).trans
    ((congrArg (fun a ↦ discreteSpaces.app (op ⦋0⦌) a) h).trans (discreteSpaces_vertex PEmpty))

private theorem walkingStagesDistinct :
    terminalEndpoint ≫ emptyToPoint ≠ stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint := by
  intro h
  have hv := terminalEndpoint_value.symm.trans
    ((congrArg SSet.yonedaEquiv h).trans initialEndpoint_value)
  have he := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hv
  change PUnit = PEmpty at he
  exact PEmpty.elim (he ▸ PUnit.unit)

example :
    ((pre terminalEndpoint).app spaces.{0}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ emptyToPoint) =
        SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan (discreteKan PUnit))) ∧
    AreHomotopic (spaceColimitFunctor (Δ[1] : SSet.{1}))
      ((pre terminalEndpoint).app spaces.{0} ≫ spaceColimitFunctor Δ[0]) := by
  refine ⟨?_, areHomotopic_spaceColimitFunctor_cofinal isCofinal_terminalEndpoint⟩
  rw [SSet.functionSpaceVertexEquiv_pre]
  apply congrArg (SSet.functionSpaceVertexEquiv _ _)
  exact SSet.yonedaEquiv.injective (terminalEndpoint_value.trans (SSet.yonedaEquiv_const _).symm)

private abbrev walking := (Δ[1] : SSet.{1})
private abbrev diagramSpace := (ihom walking).obj spaces.{0}

private def walkingFamily : FilteredSpaceColimitConeFamily (spaceColimitFunctor walking) :=
  FilteredSpaceColimitConeFamily.of_evaluatedDiagrams
    (isKappaFiltered_of_isHFinal Cardinal.isRegular_aleph0 _ isHFinal_stdSimplex_one)
    (𝟙 diagramSpace)
    (fun k ↦ (congrArg HigherToposTheory.IsLeftExact (Category.id_comp (evalAtVertex k spaces.{0}))).mpr
      (presheaves.isLeftExact_value walking k))
    ((congrArg (AreHomotopic (spaceColimitFunctor walking))
      (Category.id_comp (spaceColimitFunctor walking))).mpr (AreHomotopic.refl _))

private noncomputable abbrev walkerClassifier :=
  (β_ diagramSpace walking).hom ≫ uncurry (𝟙 diagramSpace)

private noncomputable abbrev walkerTotalProjection :=
  Limits.pullback.snd pointedSpacesProjection walkerClassifier

/-- The total pointed family of walking-arrow diagrams extends over the
whole parameter. Its geometric comparison restricts at the actual moving
empty-to-point diagram. -/
example :
    let q := spaceColimitConeFamily (𝟙 diagramSpace)
    let p' := Limits.pullback.snd pointedSpacesProjection (uncurry q)
    let d := functionSpaceVertexEquiv walking spaces.{0} emptyToPoint
    ∃ a, IsPullback a walkerTotalProjection p'
      (diagramSpace ◁ simplicialRightConeDiagram.app walking) ∧
      simplicialGeometricWeakEquivalences (Limits.pullback.fst
        (Limits.pullback.snd p' (parameterVertexInclusion (simplicialRightCone walking) d))
        (simplicialRightConeDiagram.app walking)) := by
  obtain ⟨a, ha, h⟩ := exists_pointedSpaceColimitConeFamily_extension (𝟙 diagramSpace)
    walkerTotalProjection (IsPullback.of_hasPullback pointedSpacesProjection walkerClassifier)
  exact ⟨a, ha, h _⟩

/-- Select the initial endpoint of the walking arrow. At the moving diagram
this selects the empty stage, while the other stage is a point. The actual
pointed total over the selected endpoint pulls back from the joined interval
that compares the two whole cone families. -/
example :
    let r : (Δ[0] : SSet.{1}) ⟶ walking := stdSimplex.δ (1 : Fin 2)
    let b := 𝟙 diagramSpace
    let b₀ := b ≫ (pre r).app spaces.{0}
    let c := (β_ diagramSpace (Δ[0] : SSet.{1})).hom ≫ uncurry b₀
    ∃ (q : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1}) ⟶
        functorSimplicialSet diagramSpace spaces.{0})
      (a : Limits.pullback pointedSpacesProjection c ⟶ Limits.pullback pointedSpacesProjection (uncurry q)),
      joinIntervalConeInclusion _ 0 ≫ q = spaceColimitConeFamily b₀ ∧
      joinIntervalConeInclusion _ 1 ≫ q = simplicialRightConeFunctor.map r ≫ spaceColimitConeFamily b ∧
      a ≫ Limits.pullback.fst pointedSpacesProjection (uncurry q) =
        Limits.pullback.fst pointedSpacesProjection c ∧
      IsPullback a (Limits.pullback.snd pointedSpacesProjection c)
        (Limits.pullback.snd pointedSpacesProjection (uncurry q))
        (diagramSpace ◁ HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{1}) (Δ[1] : SSet.{1})) ∧
      r ≫ emptyToPoint ≠ terminalEndpoint ≫ emptyToPoint := by
  intro r b b₀ c
  obtain ⟨q, h₀, h₁, a, ha, h⟩ := exists_pointedSpaceColimitConeFamily_reindex r b
    (Limits.pullback.snd pointedSpacesProjection c) (IsPullback.of_hasPullback pointedSpacesProjection c)
  exact ⟨q, a, h₀, h₁, ha, h, Ne.symm walkingStagesDistinct⟩

private abbrev valueParameter := diagramSpace ⊗ walking

private def walkingValueChange : walking ⟶
    functorSimplicialSet diagramSpace (functorSimplicialSet (Δ[0] : SSet.{1}) spaces.{0}) :=
  curry (curry (snd (Δ[0] : SSet.{1}) valueParameter ≫ walkerClassifier))

private theorem walkerClassifier_moving_value :
    let d := functionSpaceVertexEquiv walking spaces.{0} emptyToPoint
    lift (SSet.const d) (𝟙 walking) ≫ walkerClassifier = emptyToPoint := by
  intro d
  have h := HigherToposTheory.transposeFamily_apply (𝟙 diagramSpace) d
  rw [HigherToposTheory.transposeFamily, comp_evalAtVertex, uncurry_curry] at h
  change _ = (functionSpaceVertexEquiv walking spaces.{0}).symm d at h
  exact h.trans ((functionSpaceVertexEquiv walking spaces.{0}).symm_apply_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem walkingValueChange_endpoints_ne :
    stdSimplex.δ (1 : Fin 2) ≫ walkingValueChange ≠ terminalEndpoint ≫ walkingValueChange := by
  intro h
  let d := functionSpaceVertexEquiv walking spaces.{0} emptyToPoint
  let K := (Δ[0] : SSet.{1})
  let x : K ⟶ diagramSpace ⊗ K := lift (SSet.const d) (𝟙 K)
  let j : K ⟶ K ⊗ (diagramSpace ⊗ K) := lift (𝟙 K) x
  have hEval (i : Fin 2) : j ≫ uncurry (uncurry (stdSimplex.δ i ≫ walkingValueChange)) =
      stdSimplex.δ i ≫ emptyToPoint := by
    have hx : x ≫ (diagramSpace ◁ stdSimplex.δ i) =
        stdSimplex.δ i ≫ lift (SSet.const d) (𝟙 walking) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [x, SSet.comp_const]
    rw [uncurry_natural_left, uncurry_natural_left, walkingValueChange, uncurry_curry, uncurry_curry,
      whiskerLeft_snd_assoc, ← Category.assoc, ← Category.assoc, lift_snd, hx, Category.assoc]
    rw [walkerClassifier_moving_value]
  exact walkingStagesDistinct ((hEval 0).symm.trans
    ((congrArg (fun f ↦ j ≫ uncurry (uncurry f)) h.symm).trans (hEval 1)))

/-- The value change evaluates the varying walking-arrow diagram at each of
its vertices. Over the empty-to-point diagram the two actual values differ.
One pointed total over the whole parameter supplies the colimit transport. -/
example :
    let K := (Δ[0] : SSet.{1})
    let γ := walkingValueChange
    let b := (β_ valueParameter K).hom ≫ uncurry (uncurry γ)
    let p := Limits.pullback.snd pointedSpacesProjection b
    let q := spaceColimitConeFamily (uncurry γ)
    let p' := Limits.pullback.snd pointedSpacesProjection (uncurry q)
    let t := valueParameter ◁ simplicialRightConePoint.app K
    (functionSpaceVertexEquiv valueParameter spaces.{0}).symm (colimitConeApex q) =
      uncurry (γ ≫ (ihom diagramSpace).map (spaceColimitFunctor K)) ∧
    IsPullback (Limits.pullback.fst p' t ≫ Limits.pullback.fst pointedSpacesProjection (uncurry q))
      (Limits.pullback.snd p' t) pointedSpacesProjection
      (fst valueParameter (Δ[0] : SSet.{1}) ≫ uncurry (γ ≫ (ihom diagramSpace).map (spaceColimitFunctor K))) ∧
    (∃ a, IsPullback a p p' (valueParameter ◁ simplicialRightConeDiagram.app K)) ∧
    stdSimplex.δ (1 : Fin 2) ≫ γ ≠ terminalEndpoint ≫ γ := by
  intro K γ b p q p' t
  obtain ⟨hApex, hTotal, _, a, _, ha, _⟩ := exists_pointedSpaceColimitConeFamily_valueChange γ p
    (IsPullback.of_hasPullback pointedSpacesProjection b)
  exact ⟨hApex, hTotal, ⟨a, ha⟩, walkingValueChange_endpoints_ne⟩

set_option backward.isDefEq.respectTransparency false in
/-- The same nonidentity classifier edge gives the value leg of the
comparison triangle for the identity change of shape. -/
example :
    ∃ t : (Δ[2] : SSet.{1}) ⟶ functorSimplicialSet diagramSpace spaces.{0},
      stdSimplex.δ (2 : Fin 3) ≫ t = walkingValueChange ≫
        (ihom diagramSpace).map (spaceColimitFunctor (Δ[0] : SSet.{1})) ∧
      stdSimplex.δ (1 : Fin 2) ≫ walkingValueChange ≠ terminalEndpoint ≫ walkingValueChange := by
  let K := (Δ[0] : SSet.{1})
  let V := functorSimplicialSet K spaces.{0}
  let b := (functionSpaceVertexEquiv diagramSpace V).symm
    (SSet.yonedaEquiv (terminalEndpoint ≫ walkingValueChange))
  have hb : terminalEndpoint ≫ walkingValueChange = SSet.const
      (functionSpaceVertexEquiv diagramSpace V (b ≫ (pre (𝟙 K)).app spaces.{0})) := by
    rw [pre_id, NatTrans.id_app]
    change _ = SSet.const (functionSpaceVertexEquiv diagramSpace V (b ≫ 𝟙 V))
    rw [Category.comp_id]
    change _ = SSet.const (functionSpaceVertexEquiv diagramSpace V
      ((functionSpaceVertexEquiv diagramSpace V).symm _))
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨_, t, _, _, ht, _⟩ := exists_spaceColimitFunctor_laxReindex (𝟙 K) b walkingValueChange hb
  exact ⟨t, ht, walkingValueChange_endpoints_ne⟩

/-- Collapse the walking-arrow shape to a point while the classifier values
vary along the same moving parameter. The apex square retains both colimit
transports and is classified by the pointed total of the comparison. -/
example :
    let r : walking ⟶ (Δ[0] : SSet.{1}) := stdSimplex.isTerminalObj₀.from walking
    let γ := walkingValueChange
    let b := (β_ valueParameter walking).hom ≫ uncurry (uncurry γ ≫ (pre r).app spaces.{0})
    let p := Limits.pullback.snd pointedSpacesProjection b
    ∃ q : HigherToposTheory.simplicialJoin walking (Δ[1] : SSet.{1}) ⟶
        functorSimplicialSet valueParameter spaces.{0},
      let v := uncurry (HigherToposTheory.simplicialJoinInr walking (Δ[1] : SSet.{1}) ≫ q)
      let t := valueParameter ◁ HigherToposTheory.simplicialJoinInr walking (Δ[1] : SSet.{1})
      let p' := Limits.pullback.snd pointedSpacesProjection (uncurry q)
      (valueParameter ◁ stdSimplex.δ (1 : Fin 2)) ≫ v = fst valueParameter (Δ[0] : SSet.{1}) ≫
        uncurry (γ ≫ (ihom diagramSpace).map ((pre r).app spaces.{0} ≫ spaceColimitFunctor walking)) ∧
      (valueParameter ◁ stdSimplex.δ (0 : Fin 2)) ≫ v = fst valueParameter (Δ[0] : SSet.{1}) ≫
        uncurry (γ ≫ (ihom diagramSpace).map (spaceColimitFunctor (Δ[0] : SSet.{1}))) ∧
      IsPullback (Limits.pullback.fst p' t ≫ Limits.pullback.fst pointedSpacesProjection (uncurry q))
        (Limits.pullback.snd p' t) pointedSpacesProjection v ∧
      (∃ a, IsPullback a p p'
        (valueParameter ◁ HigherToposTheory.simplicialJoinInl walking (Δ[1] : SSet.{1}))) ∧
      stdSimplex.δ (1 : Fin 2) ≫ γ ≠ terminalEndpoint ≫ γ := by
  intro r γ b p
  obtain ⟨q, _, h₀, h₁, ht, a, _, ha⟩ := exists_pointedSpaceColimitConeFamily_shapeValueSquare r γ p
    (IsPullback.of_hasPullback pointedSpacesProjection b)
  exact ⟨q, h₀, h₁, ht, ⟨a, ha⟩, walkingValueChange_endpoints_ne⟩

private def twoStepDiagram : (Δ[2] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (discreteSpaces.app (op ⦋2⦌) (ComposableArrows.mk₂ emptyToUnit
    (↾fun _ : PUnit ↦ true : (PUnit : Type 0) ⟶ Bool)))

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the actual empty-to-point-to-two-point classifier along its
long face and then along a degeneracy. The two restriction maps on pointed
totals compose to the canonical map for the composite operator, and the
same square restricts the original classified input total. -/
example :
    let L := (Δ[0] : SSet.{1})
    let r : walking ⟶ L := stdSimplex.isTerminalObj₀.from walking
    let b : (Δ[2] : SSet.{1}) ⟶ functorSimplicialSet L spaces.{0} := curry (snd L Δ[2] ≫ twoStepDiagram)
    let i := stdSimplex.δ (1 : Fin 3)
    let j := stdSimplex.σ (0 : Fin 2)
    let b' := i ≫ b
    let b'' := j ≫ b'
    let h := Category.assoc j i b
    let c := (β_ (Δ[2] : SSet.{1}) walking).hom ≫ uncurry (b ≫ (pre r).app spaces.{0})
    let p := Limits.pullback.snd pointedSpacesProjection c
    pointedSpaceColimitReindexingTotalMap r b (j ≫ i) h =
      pointedSpaceColimitReindexingTotalMap r b' j rfl ≫ pointedSpaceColimitReindexingTotalMap r b i rfl ∧
    ∃ (a : Limits.pullback pointedSpacesProjection c ⟶ pointedSpaceColimitReindexingTotal r b)
      (a' : Limits.pullback p ((j ≫ i) ▷ walking) ⟶ pointedSpaceColimitReindexingTotal r b''),
      a' ≫ pointedSpaceColimitReindexingTotalMap r b (j ≫ i) h =
        Limits.pullback.fst p ((j ≫ i) ▷ walking) ≫ a ∧
      IsPullback a' (Limits.pullback.snd p ((j ≫ i) ▷ walking))
        (Limits.pullback.snd pointedSpacesProjection (uncurry (spaceColimitReindexingConeFamily r b'')))
        ((Δ[2] : SSet.{1}) ◁ HigherToposTheory.simplicialJoinInl walking (Δ[1] : SSet.{1})) := by
  intro L r b i j b' b'' h c p
  obtain ⟨a, _, ha⟩ := exists_pointedSpaceColimitReindexingConeFamily_source r b p
    (IsPullback.of_hasPullback pointedSpacesProjection c)
  obtain ⟨a', hComp, hPull⟩ :=
    exists_pointedSpaceColimitReindexingConeFamily_source_precompose r b (j ≫ i) h p a ha
  exact ⟨pointedSpaceColimitReindexingTotalMap_comp r b i rfl j rfl, a, a', hComp, hPull⟩

/-- The walking-arrow colimit gives the constant presheaf with that colimit as
its value. The very same universal cone evaluates on the moving empty-to-point
diagram, whose two stages are distinct. -/
example :
    HigherToposTheory.IsLeftExact (spaceColimitFunctor walking ≫
      (curry (snd walking spaces.{0}) : spaces.{0} ⟶ functorSimplicialSet walking spaces.{0})) ∧
    terminalEndpoint ≫ emptyToPoint ≠ stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint := by
  let : diagramSpace.Quasicategory := functorSimplicialSet_quasicategory _ _
  constructor
  · refine isLeftExact_presheaf_of_filteredSpaceColimitConeFamilies
      (FunctorFilteredColimits.admitsFiniteLimits_functor walking spaces.{0}
        admitsFiniteColimits_op_spaces) _ fun s ↦ ?_
    have h : (curry (snd walking spaces.{0}) : spaces.{0} ⟶
        functorSimplicialSet walking spaces.{0}) ≫ evalAtVertex s spaces.{0} = 𝟙 _ := by
      rw [← Category.id_comp (curry (snd walking spaces.{0})), comp_evalAtVertex,
        Category.id_comp, uncurry_curry, lift_snd]
    have heq := (Category.assoc (spaceColimitFunctor walking) (curry (snd walking spaces.{0}))
        (evalAtVertex s spaces.{0})).trans
      ((congrArg (spaceColimitFunctor walking ≫ ·) h).trans
        (Category.comp_id (spaceColimitFunctor walking)))
    exact heq.symm ▸ walkingFamily
  · exact walkingStagesDistinct

end

end FilteredSpaceColimitsExamples
