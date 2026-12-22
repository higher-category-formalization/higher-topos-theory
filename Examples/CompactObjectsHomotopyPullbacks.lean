module

import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
The diagonal in the product of two walking isomorphisms has colimits
computed by its two original projections. Both legs of the diagram see the
nonconstant diagonal, and the mapping diagrams use the original source vertex.
Its two projections and the common image have compactness comparisons that
reduce to the actual base inclusions. The shape is small in universe zero,
the ambient categories and space values are in universe one, and the
cardinal is in universe two. The original colimit cone maps to a colimit
under the actual space-valued functor corepresented by the diagonal vertex.
-/

open CategoryTheory Limits MorphismProperty SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
attribute [local instance] simplicialGeometricModelCategory

noncomputable section

private abbrev Point := (Δ[0] : SSet.{1})
private abbrev I := coherentIso.{1}
private abbrev P := I ⨯ I
private abbrev a : P ⟶ I := prod.fst
private abbrev b : P ⟶ I := prod.snd
private abbrev p : I ⟶ Point := stdSimplex.isTerminalObj₀.from _
private abbrev diagonalMap : I ⟶ P := prod.lift (𝟙 I) (𝟙 I)

private local instance : Point.Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 Point) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private def terminalSlice {L D : SSet.{1}} (f : L ⟶ D) (hD : IsTerminal D) :
      IsTerminal (simplicialUndercategory f) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv f T).symm ⟨hD.from _, hD.hom_ext _ _⟩)
    (fun T _ ↦ (simplicialUndercategoryHomEquiv f T).injective
        (Subtype.ext (hD.hom_ext _ _)))

private theorem allPointConesColimit {K : SSet.{1}} (c : simplicialRightCone K ⟶ Point) :
    IsColimitDiagram c := by
  let d := simplicialJoinInl K Δ[0] ≫ c
  let v := (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩
  change IsInfinityColimit d v
  apply (isInfinityColimit_iff_trivialKanFibrations d v).2
  let h := terminalSlice d stdSimplex.isTerminalObj₀
  let r := simplicialUndercategoryProjection (SSet.const v : Point ⟶ simplicialUndercategory d)
  let : IsIso r := isIso_of_isTerminal (terminalSlice _ h) h r
  exact trivialKanFibrations.of_isIso r

private theorem collapseEquivalence : categoricalEquivalences p := by
  apply categoricalEquivalences.of_precomp coherentIso.sourceInclusion p
    coherentIso.categoricalEquivalence_sourceInclusion
  rw [stdSimplex.isTerminalObj₀.hom_ext (coherentIso.sourceInclusion ≫ p) (𝟙 _)]
  exact categoricalEquivalences.id_mem _

private theorem continuousCollapse {κ : Cardinal.{2}} (hκ : κ.IsRegular) :
    IsKappaContinuous p κ where
  domain := ⟨inferInstance, hκ, fun {K} _ f ↦ by
    have hp := coherentIso.rlp_terminal_from
    let r : I ⟶ ⊤_ SSet.{1} := terminal.from _
    let j := simplicialRightConeDiagram.app K
    have hj : Mono j := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color K (Δ[0] : SSet.{1})).mono_fst_of_mono
    let t : CommSq f j r (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    let : HasLiftingProperty j r := hp j hj
    exact ⟨t.lift, t.fac_left,
      (isColimitDiagram_comp_iff_of_categoricalEquivalences collapseEquivalence _).1
        (allPointConesColimit _)⟩⟩
  codomain := inferInstance
  preserves_colimit _ c _ := allPointConesColimit (c ≫ p)

private abbrev x : Point ⟶ P := coherentIso.sourceInclusion ≫ diagonalMap

private theorem compact_of_iso_projection {C : SSet.{1}} (z : Point ⟶ C)
    (hz : IsIso (simplicialUndercategoryProjection z)) (κ : Cardinal.{2}) :
    IsKappaCompact z κ := by
  intro K hK c _
  let j := simplicialRightConeDiagram.app K
  let E := corepresentingLeftFibration z c
  let : IsIso E.hom := (IsPullback.of_hasPullback (simplicialUndercategoryProjection z) c).isIso_snd_of_isIso
  let : IsIso (pullback.snd E.hom j) := (IsPullback.of_hasPullback E.hom j).isIso_snd_of_isIso
  let W := simplicialGeometricWeakEquivalences.{1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W (pullback.fst E.hom j)
  apply (W.postcomp_iff _ _ (W.of_isIso E.hom)).1
  rw [pullback.condition]
  exact W.comp_mem _ _ (W.of_isIso _) (simplicialGeometricWeakEquivalences_of_isWeaklyContractible j
    hK.isWeaklyContractible (isWeaklyContractible_simplicialRightCone K))

private theorem compactSource : IsKappaCompact coherentIso.sourceInclusion.{1} Cardinal.aleph0.{2} := by
  apply compact_of_iso_projection
  rw [coherentIso.sourceInclusion_eq_const]
  exact isIso_simplicialUndercategoryProjection_nerve_of_isInitial
    (IsInitial.ofUniqueHom (fun y : WalkingIso.{1} ↦ Codiscrete.iso WalkingIso.zero y |>.hom)
      (fun _ _ ↦ Subsingleton.elim _ _))

private theorem compactPoint (z : Point ⟶ Point) : IsKappaCompact z Cardinal.aleph0.{2} :=
  compact_of_iso_projection z
    (isIso_of_isTerminal (terminalSlice z stdSimplex.isTerminalObj₀) stdSimplex.isTerminalObj₀ _) _

example :
    ∃ c : simplicialRightCone I ⟶ P, simplicialRightConeDiagram.app I ≫ c = diagonalMap ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) ∧
      IsSmallKappaCompact.{1, 2, 0} x Cardinal.aleph0.{2} ∧
      IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x) ∧
      simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left ∧
      IsHomotopyPullback (CommSq.mk (congrArg Over.Hom.left
        (corepresentingLeftFibration_commSq (x := x)
          (c := simplicialRightConePoint.app I ≫ c) rfl rfl
          (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl rfl rfl
          (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
          (CommSq.mk (stdSimplex.isTerminalObj₀.hom_ext (a ≫ p) (b ≫ p)))).w)) := by
  let sq : IsPullback a b p p := IsPullback.of_hasBinaryProduct' I I |>.of_iso'
    (.refl _) (.refl _) (.refl _) (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)
    (by simp) (by simp) (terminal.hom_ext _ _)
    (terminal.hom_ext _ _)
  have hp : categoricalFibrations p := by
    let e := terminalIsTerminal.uniqueUpToIso (C := SSet.{1}) stdSimplex.isTerminalObj₀
    rw [← stdSimplex.isTerminalObj₀.hom_ext (terminal.from I ≫ e.hom) p]
    exact categoricalFibrations.comp_mem _ _
      ((quasicategory_iff_categoricalFibrations_terminal_from I).1 inferInstance)
      (categoricalFibrations.of_isIso _)
  let : InnerFibration b := ((quasicategoryIsofibrations_iff b).1
    (categoricalFibrations_le_quasicategoryIsofibrations b
      (categoricalFibrations.of_isPullback sq hp))).1
  let : P.Quasicategory := quasicategory_of_innerFibration b
  have h := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq).1
    (IsJoyalHomotopyCartesian.of_isPullback sq hp)
  have hκ : Cardinal.aleph0.{2}.IsRegular := Cardinal.isRegular_aleph0
  obtain ⟨ha, hb⟩ := h.kappaContinuous_projections sq.toCommSq
    (continuousCollapse hκ) (continuousCollapse hκ)
  have hI : IsKappaFiltered I Cardinal.aleph0.{2} :=
    (isKappaFiltered_iff_of_categoricalEquivalence collapseEquivalence).2 (by
      exact ⟨inferInstance, hκ, fun {_} _ _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩)
  let : FunctorToTypes.Small.{0} I := by
    intro d
    change Small.{0} (ComposableArrows WalkingIso.{1} d.unop.len)
    apply small_of_injective.{0}
      (f := fun (s : ComposableArrows WalkingIso.{1} d.unop.len) (i : Fin (d.unop.len + 1)) ↦
        WalkingIso.equivBool (s.obj i))
    intro s t e
    exact ComposableArrows.ext (fun i ↦ WalkingIso.equivBool.injective (congrFun e i))
      (by subsingleton)
  let hcart := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq.toCommSq).2 h
  let hcolimits : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{1, 2, 0}
      I Cardinal.aleph0.{2} :=
    fun hK f ↦ (continuousCollapse hκ).domain.exists_colimit hK f
  let hpreserves : PreservesSmallKappaFilteredColimits.{1, 2, 0} p Cardinal.aleph0.{2} :=
    fun hK d hd ↦ (continuousCollapse hκ).preserves_colimit hK d hd
  obtain ⟨existsColimit, compactObjects⟩ :=
    hcart.smallKappaFilteredColimits_and_compactObjects hκ hcolimits hcolimits hpreserves hpreserves
  obtain ⟨c, hc, hcol⟩ := existsColimit hI diagonalMap
  have compactA : IsKappaCompact (x ≫ a) Cardinal.aleph0.{2} := by
    have e : x ≫ a = coherentIso.sourceInclusion := by
      simp only [x, diagonalMap, a, Category.assoc, prod.lift_fst, Category.comp_id]
    rw [e]
    exact @compactSource
  have compactB : IsKappaCompact (x ≫ b) Cardinal.aleph0.{2} := by
    have e : x ≫ b = coherentIso.sourceInclusion := by
      simp only [x, diagonalMap, b, Category.assoc, prod.lift_snd, Category.comp_id]
    rw [e]
    exact @compactSource
  have smallCompact {z : Point ⟶ I} (hz : IsKappaCompact z Cardinal.aleph0.{2}) :
      IsSmallKappaCompact.{1, 2, 0} z Cardinal.aleph0.{2} :=
    fun hK d hd ↦ (isSmallKappaCompact_iff_isKappaCompact z _).2 hz hK d hd
  have smallCompactTarget : IsSmallKappaCompact.{1, 2, 0} ((x ≫ b) ≫ p) Cardinal.aleph0.{2} :=
    fun hK d hd ↦ (isSmallKappaCompact_iff_isKappaCompact _ _).2 (compactPoint _) hK d hd
  have compactX : IsSmallKappaCompact.{1, 2, 0} x Cardinal.aleph0.{2} :=
    compactObjects x (smallCompact compactA) (smallCompact compactB) smallCompactTarget
  have mappedColimit := compactX (K := I) hI c hcol
  exact ⟨c, hc, hcol, ha.preserves_colimit hI c hcol, hb.preserves_colimit hI c hcol,
    compactX, mappedColimit, (isColimitDiagram_corepresentingSpaces_iff x c).1 mappedColimit,
    hcart.corepresentingLeftFibrationAtVertex x c (simplicialRightConePoint.app I)⟩
