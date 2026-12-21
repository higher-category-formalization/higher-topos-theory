module

public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.RightExactInvariance
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# A moving apex in the comparison of colimit cones

The cone on a single vertex in the walking isomorphism moves its apex
from (0) to (1). The comparison uses that edge in its actual orientation.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev J := SSet.coherentIso.{0}

private instance walkingIsoKan : J.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
  (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
    SSet.coherentIso.rlp_terminal_from)

private def comparisonEdge : (Δ[1] : SSet.{0}) ⟶ J :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private def movingCone : simplicialJoin (Δ[0] : SSet.{0}) Δ[1] ⟶ J :=
  (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ comparisonEdge

private theorem movingCone_apex :
    simplicialJoinInr Δ[0] Δ[1] ≫ movingCone = comparisonEdge := by
  dsimp only [movingCone]
  rw [← Category.assoc, simplicialJoinStdIso_inr, ← Category.assoc]
  change (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
    SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ comparisonEdge = _
  rw [← Functor.map_comp, show _ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ from by decide]
  have hId := (SSet.stdSimplex.{0} : SimplexCategory ⥤ SSet.{0}).map_id ⦋1⦌
  exact (congrArg (· ≫ comparisonEdge) hId).trans (Category.id_comp _)

private theorem colimitDiagram_walkingIso {K : SSet.{0}} (q : simplicialRightCone K ⟶ J) :
    IsColimitDiagram q := by
  change IsInfinityColimit _ _
  rw [IsInfinityColimit, LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f _
  let d := simplicialJoinInl K Δ[0] ≫ q
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι
  let j := simplicialJoinBifunctor.map (𝟙 K ×ₘ i)
  let : Mono j := simplicialJoin_map_mono (𝟙 K) i
  let fJoin := simplicialUndercategoryHomEquiv d (∂Δ[n + 1]) f
  have sq : CommSq fJoin.val j (terminal.from J) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (coherentIso.rlp_terminal_from j inferInstance).sq_hasLift sq |>.exists_lift
  have hBase : simplicialJoinInl K Δ[n + 1] ≫ l.l = d := by
    have hi : simplicialJoinInl K (∂Δ[n + 1]) ≫ j = simplicialJoinInl K Δ[n + 1] := by
      exact (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 K) i).trans
        (Category.id_comp _)
    rw [← hi, Category.assoc, l.fac_left]
    exact fJoin.property
  let g := (simplicialUndercategoryHomEquiv d (Δ[n + 1] : SSet.{0})).symm ⟨l.l, hBase⟩
  refine ⟨g, (simplicialUndercategoryHomEquiv d _).injective (Subtype.ext ?_)⟩
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  exact l.fac_left

/-- The comparison on the actual apex is the walking isomorphism and its
endpoints are distinct. The comparison transports the colimit property to
the final cone. -/
private theorem universalColimitLocalization_movingApex :
    let q := movingCone
    (simplicialJoinInr (Δ[0] : SSet.{0}) Δ[1] ≫ q = comparisonEdge) ∧
      (stdSimplex.δ 1 ≫ simplicialJoinInr Δ[0] Δ[1] ≫ q ≠
        stdSimplex.δ 0 ≫ simplicialJoinInr Δ[0] Δ[1] ≫ q) ∧
      (simplicialJoinInl Δ[0] Δ[0] ≫ joinIntervalConeInclusion Δ[0] 0 ≫ q =
        simplicialJoinInl Δ[0] Δ[0] ≫ joinIntervalConeInclusion Δ[0] 1 ≫ q) ∧
      IsColimitDiagram (joinIntervalConeInclusion Δ[0] 1 ≫ q) := by
  let q := movingCone
  refine ⟨movingCone_apex, ?_, ?_, ?_⟩
  · intro h
    have hPoints := congrArg (fun t : (Δ[0] : SSet.{0}) ⟶ J ↦ SSet.yonedaEquiv t) h
    rw [movingCone_apex, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hPoints
    rw [comparisonEdge, Equiv.apply_symm_apply] at hPoints
    exact coherentIso_x₀_ne_x₁ (coherentIso.hom.src_eq.symm.trans
      (hPoints.trans coherentIso.hom.tgt_eq))
  · rw [← Category.assoc, ← Category.assoc, joinIntervalConeInclusion_base,
      joinIntervalConeInclusion_base]
  · have hApex : IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[1] ≫ q)))) := by
      rw [movingCone_apex, comparisonEdge, Equiv.apply_symm_apply]
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      exact ⟨coherentIso.invStructHom.ofEq rfl⟩
    exact (colimitCones_iff_of_apexEquivalence q hApex).1
      (colimitDiagram_walkingIso (joinIntervalConeInclusion Δ[0] 0 ≫ q))


private theorem extends_to_walkingIso {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ J) :
    ∃ g : B ⟶ J, i ≫ g = f := by
  have sq : CommSq f i (terminal.from J) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (coherentIso.rlp_terminal_from i inferInstance).sq_hasLift sq |>.exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem final_walkingIso (x : J _⦋0⦌) : LeanFormalizations.Quasicategories.IsFinal J x :=
  fun _ f _ ↦ extends_to_walkingIso _ f

private theorem limitDiagram_walkingIso {K : SSet.{0}} (q : simplicialLeftCone K ⟶ J) :
    IsLimitDiagram q := by
  change IsInfinityLimit _ _
  intro n f _
  let d := simplicialJoinInr Δ[0] K ≫ q
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι
  let j := simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)
  let : Mono j := simplicialJoin_map_mono i (𝟙 K)
  let fJoin := simplicialOvercategoryHomEquiv d (∂Δ[n + 1]) f
  obtain ⟨l, hl⟩ := extends_to_walkingIso j fJoin.val
  have hBase : simplicialJoinInr Δ[n + 1] K ≫ l = d := by
    have hIn : simplicialJoinInr (∂Δ[n + 1]) K ≫ j = simplicialJoinInr Δ[n + 1] K :=
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality i (𝟙 K)).trans (Category.id_comp _)
    rw [← hIn, Category.assoc, hl]
    exact fJoin.property
  let g := (simplicialOvercategoryHomEquiv d (Δ[n + 1] : SSet.{0})).symm ⟨l, hBase⟩
  refine ⟨g, (simplicialOvercategoryHomEquiv d _).injective (Subtype.ext ?_)⟩
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  exact hl

private theorem colimitExistence_walkingIso {K : SSet.{0}} (d : K ⟶ J) :
    ∃ x, IsInfinityColimit d x := by
  let i := simplicialJoinInl K (Δ[0] : SSet.{0})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inl K _
  obtain ⟨q, hq⟩ := extends_to_walkingIso i d
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨x, (isInfinityColimit_iff_isColimitDiagram d x).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact colimitDiagram_walkingIso q

private theorem pullbacks_walkingIso : IsCartesianFibration (arrowEndpoint J 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro d
  let i := simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨q, hq⟩ := extends_to_walkingIso i d
  let x := (simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨x, (isInfinityLimit_iff_isLimitDiagram d x).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact limitDiagram_walkingIso q

private def collapse : J ⟶ J := SSet.const SSet.coherentIso.x₀

private theorem collapse_categoricalEquivalence : SSet.categoricalEquivalences collapse := by
  have ht : SSet.categoricalEquivalences (terminal.from J) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from
  exact SSet.categoricalEquivalences.of_postcomp _ (terminal.from J) ht
    ((terminalIsTerminal.hom_ext (collapse ≫ terminal.from J) (terminal.from J)).symm ▸ ht)

private theorem collapse_fullyFaithful : SimplicialMap.IsFullyFaithful collapse :=
  ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ collapse_categoricalEquivalence)).1

private theorem collapse_leftExact : IsLeftExact collapse := by
  let : J.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op collapse _).2
    (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
      ((SSet.categoricalEquivalences_op_iff collapse).2 collapse_categoricalEquivalence))

private def collapseUnit : AdjunctionUnitTransformation collapse collapse where
  h := (SSet.coherentIso.homEquivVertices (J ⊗ (Δ[1] : SSet.{0}))).symm
    fun s ↦ if SSet.stdSimplex.obj₀Equiv s.2 = 0 then s.1.obj 0 else WalkingIso.zero
  h₀ := by
    apply (SSet.coherentIso.homEquivVertices J).injective
    funext s
    rw [SSet.coherentIso.homEquivVertices_comp_apply, Equiv.apply_symm_apply]
    rfl
  h₁ := by
    apply (SSet.coherentIso.homEquivVertices J).injective
    funext s
    rw [SSet.coherentIso.homEquivVertices_comp_apply, Equiv.apply_symm_apply]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := J)).isInitialObj (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _

private theorem collapse_adjunction : IsQuasicategoryLeftAdjoint collapse collapse := by
  let : J.op.Quasicategory := quasicategory_op
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨collapseUnit, ?_⟩
  intro x y
  let f := collapseUnit.mappingSpaceComparison x y
  have hTerminal (a b : J.op _⦋0⦌) :
      SSet.categoricalEquivalences
        (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace a b)) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (SSet.rlp_monomorphisms.symm ▸
        (LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial a b
          (LeanFormalizations.Quasicategories.isInitial_op_of_isFinal
            (final_walkingIso (opObjEquiv a)))))
  apply LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
  have hTarget := hTerminal (opObjEquiv.symm (collapse.app (op ⦋0⦌) y)) (opObjEquiv.symm x)
  have hSource := hTerminal (opObjEquiv.symm y) (opObjEquiv.symm (collapse.app (op ⦋0⦌) x))
  refine SSet.categoricalEquivalences.of_postcomp f _ hTarget ?_
  rwa [terminalIsTerminal.hom_ext (f ≫ terminal.from _) (terminal.from _)]

private theorem universal_walkingIso (K : SSet.{0}) : HasUniversalColimitsOfShape K J :=
  (hasUniversalColimitsOfShape_iff_cartesianTransformation pullbacks_walkingIso
    colimitExistence_walkingIso).2 fun α _ _ ↦ colimitDiagram_walkingIso (α ≫ arrowEndpoint J 0)

private def originalCone : simplicialRightCone (Δ[0] : SSet.{0}) ⟶ J :=
  joinIntervalConeInclusion Δ[0] 1 ≫ movingCone

private theorem originalCone_apex :
    simplicialJoinInr Δ[0] Δ[0] ≫ originalCone = SSet.const SSet.coherentIso.x₁ := by
  dsimp only [originalCone, joinIntervalConeInclusion]
  have hi : simplicialJoinInr Δ[0] Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr Δ[0] Δ[1] :=
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality _ _
  change simplicialJoinInr Δ[0] Δ[0] ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ movingCone = _
  rw [← Category.assoc, hi, Category.assoc, movingCone_apex]
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, comparisonEdge, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact SSet.coherentIso.hom.tgt_eq

/-- Both sides of the supplied reflective pair collapse to the first vertex.
The counit on the original moving cone carries its apex from the first
vertex after localization back to the second vertex of the original cone. -/
private theorem universalColimitLocalization_movingCounit :
    letI : J.op.Quasicategory := quasicategory_op
    collapse ≠ 𝟙 J ∧
      HasUniversalColimitsOfShape (Δ[0] : SSet.{0}) J ∧
      ∃ η : AdjunctionUnitTransformation (opFunctor.map collapse) (opFunctor.map collapse),
        η.IsUnit ∧
        let E := (originalCone ▷ (Δ[1] : SSet.{0})) ≫ η.opCounit.h
        SSet.ι₀ ≫ E = originalCone ≫ collapse ≫ collapse ∧
          SSet.ι₁ ≫ E = originalCone ∧
          (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.ι₀ ≫ E = SSet.const SSet.coherentIso.x₀) ∧
          (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.ι₁ ≫ E = SSet.const SSet.coherentIso.x₁) ∧
          (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.ι₀ ≫ E ≠
            simplicialJoinInr Δ[0] Δ[0] ≫ SSet.ι₁ ≫ E) ∧
          IsColimitDiagram originalCone := by
  let : J.op.Quasicategory := quasicategory_op
  have hDescent := collapse_adjunction.hasUniversalColimits_smallShapes_of_leftExact
    collapse_fullyFaithful collapse_leftExact
    (fun _ _ ↦ colimitExistence_walkingIso) (fun K ↦ universal_walkingIso K)
  have hAtPoint := hDescent (Δ[0] : SSet.{0})
  refine ⟨?_, hAtPoint, ?_⟩
  · intro h
    have hVertex := congrArg (fun f : J ⟶ J ↦ f.app (op ⦋0⦌) SSet.coherentIso.x₁) h
    exact coherentIso_x₀_ne_x₁ hVertex
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 collapse_adjunction.op
  let E := (originalCone ▷ (Δ[1] : SSet.{0})) ≫ η.opCounit.h
  have h₀ : SSet.ι₀ ≫ E = originalCone ≫ collapse ≫ collapse := by
    dsimp only [E]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀]
  have h₁ : SSet.ι₁ ≫ E = originalCone := by
    dsimp only [E]
    rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  have hApex₀ : simplicialJoinInr Δ[0] Δ[0] ≫ SSet.ι₀ ≫ E = SSet.const SSet.coherentIso.x₀ := by
    rw [h₀]
    simp only [collapse, SSet.comp_const]
  have hApex₁ : simplicialJoinInr Δ[0] Δ[0] ≫ SSet.ι₁ ≫ E = SSet.const SSet.coherentIso.x₁ := by
    rw [h₁]
    exact originalCone_apex
  refine ⟨η, hη, h₀, h₁, hApex₀, hApex₁, ?_, ?_⟩
  · rw [hApex₀, hApex₁]
    intro h
    exact coherentIso_x₀_ne_x₁
      ((SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _)))
  · let α := curry (snd (Δ[1] : SSet.{0}) (simplicialRightCone Δ[0]) ≫ originalCone)
    have hEnds (i : Fin 2) : α ≫ arrowEndpoint J i = originalCone := by
      dsimp only [α]
      rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_snd, Category.id_comp]
    have hCart : IsCartesianTransformation α := fun e ↦ limitDiagram_walkingIso (arrowCoherentSquare (e ≫ α))
    have hTarget : IsColimitDiagram (α ≫ arrowEndpoint J 1) := by
      rw [hEnds 1]
      exact (η.isColimitDiagram_comp_opCounit_iff hη collapse_fullyFaithful originalCone).1
        (colimitDiagram_walkingIso _)
    have hSource := (hasUniversalColimitsOfShape_iff_cartesianTransformation
      hAtPoint.1 colimitExistence_walkingIso).1 hAtPoint α hCart hTarget
    rwa [hEnds 0] at hSource

end

end HigherToposTheory.Examples
