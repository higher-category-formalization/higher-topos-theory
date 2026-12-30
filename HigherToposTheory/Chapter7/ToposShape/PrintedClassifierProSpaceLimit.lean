module

public import HigherToposTheory.Chapter7.ToposShape.CompactClassifierCofinality
public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter4.DiagramModelStructureComparison
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.AccessibilityRankRecognition
import all HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.RTopPullbacks.SmallRexClosure
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# The pro-space limit of the printed classifier

The construction preceding [HTT Remark 7.1.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
uses the total of the left fibration classified by the pro-space functor.
The comparison here uses this total and its projection to spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_op quasicategory_ulift_iff)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}
private abbrev D := spaces.{u}.op
private instance : D.{u}.Quasicategory := quasicategory_op

private abbrev doubleOp := (opFunctorCompOpFunctorIso.app spaces.{u})
private abbrev ambientApex (F : spaces.{u} ⟶ spaces.{u}) : (printedPresheaves D) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ (U.map (doubleOp.hom ≫ F) ≫ spacesValueUniverseLift)

private abbrev ambientProjection (F : spaces.{u} ⟶ spaces.{u}) :=
  U.map (proSpaceClassifierProjection F ≫ doubleOp.inv)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_classifierToDensity (F : spaces.{u} ⟶ spaces.{u}) :
    ∃ m : U.obj (pullback pointedSpacesProjection F) ⟶ (printedYonedaDensityIndex D (ambientApex F)).op,
      m ≫ opFunctor.map (printedYonedaDensityProjection D (ambientApex F)) = ambientProjection F ∧
      categoricalEquivalences m := by
  let a := doubleOp.hom ≫ F
  let X := ambientApex F
  let π := pointedSpacesProjection.{u}
  let f := pullback.fst π F
  let p := proSpaceClassifierProjection F
  have sq : IsPullback f (p ≫ doubleOp.inv) π a :=
    (IsPullback.of_hasPullback π F).of_iso (Iso.refl _) (Iso.refl _) doubleOp.symm (Iso.refl _)
      (by simp [f]) (by rfl) (by simp) (by simp [a])
  let e : Over.mk (ambientProjection F) ≅ Over.mk (U.map (pullback.snd π a)) :=
    Over.isoMk (U.mapIso sq.isoPullback) (by
      change U.map sq.isoPullback.hom ≫ U.map (pullback.snd π a) = U.map (p ≫ doubleOp.inv)
      rw [← Functor.map_comp, sq.isoPullback_hom_snd])
  let e' := pointedSpacesValueUniverseLiftPullbackIso a
  have hX : printedPresheafMap D X = U.map a ≫ spacesValueUniverseLift :=
    Equiv.symm_apply_apply _ _
  have hz := IndDensityClassifierComparison.printedYonedaDensity_classifierComparison (A := D) X
  rw [hX] at hz
  obtain ⟨_, ⟨m, hm⟩⟩ := PresentableAdjointFunctor.covariantZigzag_exists_comparison hz
  let k := e.hom ≫ e'.hom ≫ m
  exact ⟨k.left, k.w, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso e.hom.left) (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso e'.hom.left) hm)⟩

private abbrev changeBase : (ihom spaces.{u}).obj spaces.{u} ⟶ (ihom D.op).obj spaces.{u} :=
  (MonoidalClosed.pre doubleOp.{u}.hom).app spaces.{u}

private abbrev ambientValueLift :=
  U.map changeBase.{u} ≫ presheavesValueLift D.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem ambientValueLift_corepresentable :
    AreHomotopic (U.map spacesCorepresentableFamily.{u} ≫ ambientValueLift)
      (printedYonedaEmbedding D.{u}) := by
  rw [← Category.assoc, ← Functor.map_comp]
  have hPre : (MonoidalClosed.pre doubleOp.inv).app spaces ≫ changeBase.{u} = 𝟙 _ := by
    change (MonoidalClosed.pre doubleOp.inv).app spaces ≫ (MonoidalClosed.pre doubleOp.hom).app spaces = _
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
    rfl
  have h : spacesCorepresentableFamily.{u} ≫ changeBase =
      locallySmallYonedaEmbedding D.{u} spacesOp_locallySmall := by
    unfold spacesCorepresentableFamily
    rw [Category.assoc, hPre]
    exact Category.comp_id _
  rw [h]
  exact isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding _ _

set_option backward.isDefEq.respectTransparency false in
private theorem exists_ambientClassifierCocone (F : spaces.{u} ⟶ spaces.{u}) :
    ∃ c : simplicialRightCone (U.obj (pullback pointedSpacesProjection F).op) ⟶ printedPresheaves D,
      AreHomotopic (simplicialRightConeDiagram.app _ ≫ c)
        (U.map (opFunctor.map (proSpaceClassifierProjection F) ≫ spacesCorepresentableFamily) ≫
          ambientValueLift) ∧
      IsColimitDiagram c ∧ colimitConeApex c = ambientApex F := by
  let E := pullback pointedSpacesProjection F
  let T := printedYonedaDensityIndex D (ambientApex F)
  let π := printedYonedaDensityProjection D (ambientApex F)
  obtain ⟨m, hproj, hm⟩ := exists_classifierToDensity F
  let n : U.obj E.op ⟶ T := opFunctor.map m ≫ (opFunctorCompOpFunctorIso.app T).hom
  have hn : categoricalEquivalences n := categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 hm) (categoricalEquivalences.of_isIso _)
  have hproj' : n ≫ π = U.map (opFunctor.map (proSpaceClassifierProjection F)) := by
    change opFunctor.map m ≫ (opFunctorCompOpFunctorIso.app T).hom ≫ π = _
    have hnat := opFunctorCompOpFunctorIso.hom.naturality π
    change opFunctor.map (opFunctor.map π) ≫ (opFunctorCompOpFunctorIso.app (U.obj D)).hom =
      (opFunctorCompOpFunctorIso.app T).hom ≫ π at hnat
    rw [← hnat, ← Category.assoc, ← Functor.map_comp, hproj]
    change U.map (opFunctor.map (proSpaceClassifierProjection F ≫ doubleOp.inv)) ≫
      (opFunctorCompOpFunctorIso.app (U.obj D)).hom = _
    change U.map (opFunctor.map (proSpaceClassifierProjection F ≫ doubleOp.inv)) ≫
      U.map (opFunctorCompOpFunctorIso.app D).hom = _
    rw [← U.map_comp]
    congr 1
  let q := printedYonedaDensityCone D (ambientApex F)
  refine ⟨simplicialRightConeFunctor.map n ≫ q, ?_, ?_, ?_⟩
  · have hnat := simplicialRightConeDiagram.naturality n
    change n ≫ simplicialRightConeDiagram.app T =
      simplicialRightConeDiagram.app (U.obj E.op) ≫ simplicialRightConeFunctor.map n at hnat
    rw [← Category.assoc, ← hnat, Category.assoc,
      printedYonedaDensityCone_diagram, ← Category.assoc, hproj', Functor.map_comp, Category.assoc]
    exact ambientValueLift_corepresentable.symm.comp_left _
  · exact (isColimitDiagram_restrict_iff
      (isCofinal_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences n hn)) q).1
      (isColimitDiagram_printedYonedaDensityCone D (ambientApex F))
  · change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
      (simplicialRightConeFunctor.map n ≫ q)) = _
    have hnat := (simplicialRightConePoint.naturality n).symm
    change simplicialRightConePoint.app (U.obj E.op) ≫ simplicialRightConeFunctor.map n =
      𝟙 (Δ[0] : SSet.{u + 2}) ≫ simplicialRightConePoint.app T at hnat
    rw [← Category.assoc, hnat, Category.id_comp, printedYonedaDensityCone_apex,
      SSet.yonedaEquiv_const]

private abbrev Functors := (ihom spaces.{u}).obj spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem ambientValueLift_vertex (F : spaces.{u} ⟶ spaces.{u}) :
    ambientValueLift.app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ _ F)) = ambientApex F := by
  change (presheavesValueLift D).app (op ⦋0⦌)
    (ULift.up (changeBase.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F))) = _
  rw [show changeBase.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F) =
    functionSpaceVertexEquiv _ _ (doubleOp.hom ≫ F) from functionSpaceVertexEquiv_pre _ _]
  unfold presheavesValueLift
  change ((ihom (U.obj D.op)).map spacesValueUniverseLift).app (op ⦋0⦌)
    ((simplicialULiftExpComparison D.op spaces.{u}).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv _ _ (doubleOp.hom ≫ F)))) = _
  rw [simplicialULiftExpComparison_vertex, functionSpaceVertexEquiv_post]

set_option backward.isDefEq.respectTransparency false in
private theorem ambientValueLift_isFullyFaithful :
    SimplicialMap.IsFullyFaithful ambientValueLift.{u} := by
  let C := (ihom D.op).obj spaces.{u}
  let : (U.obj Functors.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj C).Quasicategory :=
    (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)
  have hfac : presheavesValueLift D.{u} =
      (simplicialULiftExpComparison D.op spaces.{u} ≫
        (ihom (U.obj D.op)).map spacesValueUniverseLiftToEssSmall.{u}) ≫
        (ihom (U.obj D.op)).map essSmallSpaces.{u}.ι := by
    unfold presheavesValueLift
    rw [Category.assoc, ← Functor.map_comp, spacesValueUniverseLiftToEssSmall_ι]
  have h : SimplicialMap.IsFullyFaithful (presheavesValueLift D.{u}) := by
    rw [hfac]
    exact AccessibleLocalization.isFullyFaithful_comp
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        (categoricalEquivalences_presheavesValueLiftToEssSmall D))
      (FunctorAccessibility.isFullyFaithful_ihom_map_fullSubcategory _ _ _)
  let i : Functors.{u} ≅ C :=
    ⟨changeBase, (MonoidalClosed.pre doubleOp.inv).app spaces.{u}, by
      change (MonoidalClosed.pre doubleOp.hom).app spaces ≫
        (MonoidalClosed.pre doubleOp.inv).app spaces = _
      rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]
      rfl, by
      change (MonoidalClosed.pre doubleOp.inv).app spaces ≫
        (MonoidalClosed.pre doubleOp.hom).app spaces = _
      rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]
      rfl⟩
  let : IsIso changeBase.{u} := i.isIso_hom
  exact AccessibleLocalization.isFullyFaithful_comp
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (U.map changeBase))) h

set_option backward.isDefEq.respectTransparency false in
private theorem exists_nativeClassifierCocone (F : spaces.{u} ⟶ spaces.{u}) :
    ∃ c : simplicialRightCone (pullback pointedSpacesProjection F).op ⟶ Functors.{u},
      simplicialRightConeDiagram.app _ ≫ c =
        opFunctor.map (proSpaceClassifierProjection F) ≫ spacesCorepresentableFamily ∧
      IsColimitDiagram c ∧ colimitConeApex c = functionSpaceVertexEquiv _ _ F := by
  let K := (pullback pointedSpacesProjection F).op
  let d := opFunctor.map (proSpaceClassifierProjection F) ≫ spacesCorepresentableFamily
  let a := functionSpaceVertexEquiv _ _ F
  let V := ambientValueLift.{u}
  let : (U.obj Functors.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨c, hb, hc, ha⟩ := exists_ambientClassifierCocone F
  have hEss : ∀ x : (simplicialRightCone (U.obj K)) _⦋0⦌,
      essentialImageProperty V (HomotopyCategory.mk (c.app (op ⦋0⦌) x)) := by
    intro x
    rcases simplicialJoin_vertex_mem_range (U.obj K) (Δ[0] : SSet.{u + 2}) x with ⟨k, rfl⟩ | ⟨z, rfl⟩
    · change essentialImageProperty V (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (U.obj K) ≫ c).app (op ⦋0⦌) k))
      have hi : Nonempty (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app (U.obj K) ≫ c).app (op ⦋0⦌) k) ≅
          HomotopyCategory.mk ((U.map d ≫ V).app (op ⦋0⦌) k)) :=
        hb.nonempty_vertex_iso k
      obtain ⟨i⟩ := hi
      exact ⟨HomotopyCategory.mk ((U.map d).app (op ⦋0⦌) k),
        ⟨(eqToIso rfl) ≪≫ i.symm⟩⟩
    · have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst z
      change essentialImageProperty V (HomotopyCategory.mk
        ((simplicialRightConePoint.app (U.obj K) ≫ c).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _))))
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      change essentialImageProperty V (HomotopyCategory.mk (colimitConeApex c))
      rw [ha, ← ambientValueLift_vertex F]
      exact ⟨HomotopyCategory.mk (ULift.up a), ⟨eqToIso rfl⟩⟩
  obtain ⟨q, hq⟩ := PresentableAdjointFunctor.exists_homotopic_factor_of_essentialImage
    c V ambientValueLift_isFullyFaithful hEss
  have hqcol : IsColimitDiagram q := by
    apply ElementaryToposCartesianClosed.isColimitDiagram_of_fullyFaithful ambientValueLift_isFullyFaithful
    exact (isColimitDiagram_iff_of_areHomotopic hq).2 hc
  have hbq : AreHomotopic (simplicialRightConeDiagram.app (U.obj K) ≫ q) (U.map d) := by
    have h := hq.comp_left (simplicialRightConeDiagram.app (U.obj K))
    rw [← Category.assoc] at h
    exact areHomotopic_of_comp_fullyFaithful ambientValueLift_isFullyFaithful (h.trans hb)
  obtain ⟨r, hr, hqr, hra⟩ := RTopPullbacks.exists_homotopic_cone_same_apex_of_base_homotopy q hbq
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, u + 2}
  let s : simplicialRightCone K ⟶ Functors.{u} := ff.preimage ((uliftRightConeIso K).hom ≫ r)
  have hs : IndAmbient.liftCone.{u + 1, u + 2} s = r := by
    change (uliftRightConeIso K).inv ≫ U.map s = r
    rw [ff.map_preimage, Iso.inv_hom_id_assoc]
  have hsb : simplicialRightConeDiagram.app K ≫ s = d := by
    apply ff.map_injective
    change U.map (simplicialRightConeDiagram.app K ≫ s) = U.map d
    rw [← IndAmbient.liftCone_diagram, hs, hr]
  have hscol : IsColimitDiagram s := by
    apply (isColimitDiagram_ulift_iff s).1
    change IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} s)
    rw [hs]
    exact (isColimitDiagram_iff_of_areHomotopic hqr).1 hqcol
  have hsApex : colimitConeApex r = ULift.up (colimitConeApex s) := by
    rw [← hs]
    change SSet.yonedaEquiv (simplicialJoinInr (U.obj K) Δ[0] ≫ IndAmbient.liftCone s) = _
    rw [IndAmbient.liftCone_point]
    have h : simplicialJoinInr K Δ[0] ≫ s = SSet.const (colimitConeApex s) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    rw [h, IndAmbient.lift_const, SSet.yonedaEquiv_const]
  have hp : AreHomotopic
      ((SSet.const (colimitConeApex q) : (Δ[0] : SSet.{u + 2}) ⟶ U.obj Functors.{u}) ≫ V)
      (SSet.const (ULift.up a) ≫ V) := by
    have h := hq.comp_left (simplicialRightConePoint.app (U.obj K))
    rw [← Category.assoc] at h
    have point_eq {Y : SSet.{u + 2}} (b : simplicialRightCone (U.obj K) ⟶ Y) :
        simplicialRightConePoint.app (U.obj K) ≫ b = SSet.const (colimitConeApex b) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    rw [point_eq q, point_eq c, ha, ← ambientValueLift_vertex F, ← SSet.const_comp] at h
    exact h
  have hp' := areHomotopic_of_comp_fullyFaithful ambientValueLift_isFullyFaithful hp
  rw [← hra, hsApex, ← IndAmbient.lift_const, ← IndAmbient.lift_const] at hp'
  let e := LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋0⦌
  have h := hp'.comp_left e.hom
  change AreHomotopic (e.hom ≫ e.inv ≫ U.map (SSet.const (colimitConeApex s)))
    (e.hom ≫ e.inv ≫ U.map (SSet.const a)) at h
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at h
  have h' := (areHomotopic_of_uliftFunctor_map h).nonempty_vertex_iso
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
  simp only [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_const] at h'
  obtain ⟨i⟩ := h'
  obtain ⟨t, ht, hta, htcol⟩ := exists_colimit_with_apex_of_iso s hscol a i
  exact ⟨t, ht.trans hsb, htcol, (congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original classifier projection, followed by the representable embedding, has a
limit cone with the given pro-space as its exact apex. -/
theorem IsProSpace.exists_limitCone_printedClassifier {F : spaces.{u} ⟶ spaces.{u}}
    (hF : IsProSpace F) :
    ∃ q : simplicialLeftCone (pullback pointedSpacesProjection F) ⟶ proSpaces.{u},
      simplicialLeftConeDiagram.app _ ≫ q =
        proSpaceClassifierProjection F ≫ spacesToProSpaces ∧
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex _) = proVertex F hF := by
  let E := pullback pointedSpacesProjection F
  let p := proSpaceClassifierProjection F
  obtain ⟨c, hb, hc, ha⟩ := exists_nativeClassifierCocone F
  obtain ⟨q, hq, hqLim, hqApex⟩ :=
    exists_limitDiagram_of_corepresentableCocone (opFunctor.map p) c hb hc hF ha
  let e : E ⟶ E.op.op := (opFunctorCompOpFunctorIso.app E).inv
  have he : IsCofinal (opFunctor.map e) := isCofinal_of_isIso _
  refine ⟨simplicialLeftConeFunctor.map e ≫ q, ?_, ?_, ?_⟩
  · have hnat := simplicialLeftConeDiagram.naturality e
    change e ≫ simplicialLeftConeDiagram.app E.op.op =
      simplicialLeftConeDiagram.app E ≫ simplicialLeftConeFunctor.map e at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, hq]
    have h := opFunctorCompOpFunctorIso.inv.naturality p
    change p ≫ doubleOp.inv = e ≫ opFunctor.map (opFunctor.map p) at h
    rw [← Category.assoc, ← Category.assoc, ← h, Category.assoc p]
    change (p ≫ doubleOp.inv ≫ doubleOp.hom) ≫ spacesToProSpaces = p ≫ spacesToProSpaces
    rw [Iso.inv_hom_id, Category.comp_id]
  · exact (isLimitDiagram_restrict_iff_of_op_cofinal he q).1 hqLim
  · change q.app (op ⦋0⦌)
      ((simplicialLeftConeFunctor.map e).app (op ⦋0⦌) (simplicialLeftConeVertex E)) = _
    rw [simplicialLeftConeVertex_map e, hqApex]

open PresentableCorepresentability in
set_option backward.isDefEq.respectTransparency false in
/-- At any accessibility rank of the given pro-space, its literal compact classifier has a
small cofiltered model. Reindexing the original cone on that model keeps its exact apex and
gives its projections on the entire representable diagram. -/
theorem IsProSpace.exists_small_limitCone_printedClassifier {F : spaces.{u} ⟶ spaces.{u}}
    (hF : IsProSpace F) {κ : Cardinal.{u}} (hκ : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    ∃ (I : SSet.{u})
      (j : (SSet.uliftFunctor.{u + 1, u}).obj I ⟶ presentableCompactSlice (proSpaceClassifierProjection F) κ)
      (q : simplicialLeftCone (pullback pointedSpacesProjection F) ⟶ proSpaces.{u}),
      IsKappaFiltered I.op Cardinal.aleph0.{u} ∧ categoricalEquivalences j ∧
      let e := j ≫ pullback.fst (proSpaceClassifierProjection F) (presentableCompactSubcategory spaces.{u} κ).ι
      let r := simplicialLeftConeFunctor.map e ≫ q
      IsCofinal (opFunctor.map e) ∧
      simplicialLeftConeDiagram.app _ ≫ q = proSpaceClassifierProjection F ≫ spacesToProSpaces ∧
      IsLimitDiagram q ∧
      simplicialLeftConeDiagram.app _ ≫ r = (e ≫ proSpaceClassifierProjection F) ≫ spacesToProSpaces ∧
      IsLimitDiagram r ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex _) = proVertex F hF ∧
      r.app (op ⦋0⦌) (simplicialLeftConeVertex _) = proVertex F hF := by
  obtain ⟨I, j, hI, hj, he⟩ := exists_small_cofinal_op_compactProSpaceClassifier hF.isLeftExact hκ
  obtain ⟨q, hqb, hql, hqa⟩ := hF.exists_limitCone_printedClassifier
  let p := proSpaceClassifierProjection F
  let E := pullback pointedSpacesProjection F
  let e : (SSet.uliftFunctor.{u + 1, u}).obj I ⟶ E :=
    j ≫ pullback.fst p (presentableCompactSubcategory spaces.{u} κ).ι
  refine ⟨I, j, q, hI, hj, he, hqb, hql, ?_, (isLimitDiagram_restrict_iff_of_op_cofinal he q).1 hql,
    hqa, ?_⟩
  · have h := simplicialLeftConeDiagram.naturality e
    change e ≫ simplicialLeftConeDiagram.app E =
      simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e at h
    change simplicialLeftConeDiagram.app _ ≫ (simplicialLeftConeFunctor.map e ≫ q) = (e ≫ p) ≫ spacesToProSpaces
    rw [← Category.assoc, ← h, Category.assoc, hqb]
    exact (Category.assoc e p spacesToProSpaces).symm
  · change q.app (op ⦋0⦌) ((simplicialLeftConeFunctor.map e).app (op ⦋0⦌)
      (simplicialLeftConeVertex _)) = _
    rw [simplicialLeftConeVertex_map e, hqa]

end

end HigherToposTheory.ToposShape
