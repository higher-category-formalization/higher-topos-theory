module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointStage
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import all HigherToposTheory.Chapter7.BoundedHypercoverInitiality
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.HypercoverSpaceReindexing
import all HigherToposTheory.Chapter7.HypercoverCoefficientZigzag
import HigherToposTheory.Chapter5.HomotopyReflection
import all HigherToposTheory.Chapter1.EnrichedExponentialComparison
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-! The coherent fixed-coefficient comparison on the actual bounded source. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverInitiality HypercoverIndex CoherentHypercoverIndex HoyoisDegreeZero HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private theorem lift_curry_precomp {A H Z : SSet.{u}} (f : A ⊗ H ⟶ Z) :
    up.map (curry ((β_ H A).hom ≫ f)) ≫ simplicialULiftExpComparison H Z =
      curry ((β_ (up.obj H) (up.obj A)).hom ≫ Functor.LaxMonoidal.μ up A H ≫ up.map f) := by
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_curry, uncurry_curry,
    Functor.map_comp, ← Category.assoc, ← ulift_braiding_μ, Category.assoc]

private def liftStrictHomLabel (K : KanCat.{u}) :
    EnrichedFunctor SSet.{u+1} (NativeCoherentOpposite.O B) KanCat.{u+1} :=
  (liftOppositeKan.comp SSet.{u+1}
    (simplicialEnrichmentULiftMap (KanCat.{u}ᵒᵖ) (DerivedHypercoverColimit.coefficientLabel K))).comp
      SSet.{u+1} rawKanLift

set_option maxHeartbeats 500000 in
private theorem reverseStrictHomLabel_eq (K : KanCat.{u}) :
    reverseKanLabel (presheafLabel (B := B) K
      (fun x ↦ (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x K))) =
      liftStrictHomLabel K := by
  refine EnrichedFunctor.ext SSet.{u+1} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  let A : KanCat.{u} := x.unop
  let D : KanCat.{u} := y.unop
  change curry ((β_ _ _).hom ≫ (𝟙 _) ▷ _ ≫ eComp SSet.{u+1} (show B from D) (show B from A)
      (show B from K)) =
    (𝟙 _ ≫ up.map ((DerivedHypercoverColimit.coefficientLabel K).map (op A) (op D))) ≫
      simplicialULiftExpComparison _ _
  rw [id_whiskerRight, Category.id_comp, Category.id_comp, DerivedHypercoverColimit.coefficientLabel_map]
  exact (lift_curry_precomp (eComp SSet.{u} D A K)).symm

private abbrev E := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}
private abbrev O := SSet.opFunctor.{u+1}

private abbrev nOpp :=
  (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u+1} B)).hom

private abbrev dbl : (upIndex.obj spaces.{u}.op).op ⟶ upIndex.obj spaces.{u} :=
  upIndex.map (opFunctorCompOpFunctorIso.app spaces.{u}).hom

private theorem strictCovariantHom_op (K : KanCat.{u}) :
    SSet.opFunctor.map (strictCovariantHom K) ≫ (simplicialNerveOppositeIso KanCat.{u+1}).hom =
      dbl ≫ upIndex.map E.inv ≫ liftedSimplicialNerveMap
        (presheafLabel (B := B) K (fun x ↦ (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x K))) := by
  unfold strictCovariantHom
  rw [coherentCovariantYonedaDiagram_op]
  have h : SSet.opFunctor.map liftedKanOppositeIso.hom ≫
      (opFunctorCompOpFunctorIso.app _).hom =
        dbl ≫ upIndex.map E.inv ≫ (coherentYonedaLiftNerveIso B).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  rw [h, Category.assoc, Category.assoc, liftedRepresentableNerve]

set_option maxHeartbeats 500000 in
private theorem strictCovariantHom_eq_liftedLabel (K : KanCat.{u}) :
    strictCovariantHom K =
      upIndex.map (O.map E.inv ≫ nOpp) ≫ liftedSimplicialNerveMap (liftStrictHomLabel K) := by
  rw [← reverseStrictHomLabel_eq]
  let G := presheafLabel (B := B) K
    (fun x ↦ (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x K))
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  let s : (upIndex.obj spaces.{u}.op).op.obj d := opObjEquiv.symm t
  let e := simplicialNerveOppositeIso KanCat.{u+1}
  let z := E.inv.app d (opObjEquiv t.down)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (strictCovariantHom_op K) d) s
  change e.hom.app d (opObjEquiv.symm ((strictCovariantHom K).app d t)) =
      z.comp SSet.{u+1} G at h
  have h' := congrArg (fun w ↦ opObjEquiv (e.inv.app d w)) h
  rw [Iso.hom_inv_id_app_apply, Equiv.apply_symm_apply] at h'
  refine h'.trans ?_
  rw [inverseOppositeNerve_comp z G]
  rfl

private theorem liftStrictHomLabel_base (K : KanCat.{u}) :
    O.map E.inv ≫ nOpp ≫
      simplicialNerveFunctor.map (liftOppositeKan.comp SSet.{u+1}
        (simplicialEnrichmentULiftMap.{u,u+1} (KanCat.{u}ᵒᵖ) (DerivedHypercoverColimit.coefficientLabel K))) =
      DerivedHypercoverColimit.mapInto K ≫ E.inv := by
  let F := DerivedHypercoverColimit.coefficientLabel K
  let P := simplicialNerveEnrichmentULiftIso.{u,u+1} (KanCat.{u}ᵒᵖ)
  apply (cancel_mono E.hom).1
  change O.map E.inv ≫ nOpp ≫
      simplicialNerveFunctor.map (liftOppositeKan ≫ simplicialEnrichmentULiftMap.{u,u+1} (KanCat.{u}ᵒᵖ) F) ≫
      E.hom = (DerivedHypercoverColimit.mapInto K ≫ E.inv) ≫ E.hom
  rw [Category.assoc (DerivedHypercoverColimit.mapInto K) E.inv E.hom, E.inv_hom_id, Category.comp_id]
  have hN : simplicialNerveFunctor.map (simplicialEnrichmentULiftMap.{u,u+1} (KanCat.{u}ᵒᵖ) F) ≫
      E.hom = P.hom ≫ SimplicialNerve.map F := by
    exact simplicialNerveEnrichmentULiftIso_naturality.{u,u+1} (KanCat.{u}ᵒᵖ) F
  have hO := nerveLift_op.{u}
  calc
    _ = O.map E.inv ≫ (nOpp ≫ simplicialNerveFunctor.map liftOppositeKan ≫ P.hom) ≫
        SimplicialNerve.map F := by
      simp only [Functor.map_comp, Category.assoc, hN]
    _ = _ := by
      rw [hO, ← Category.assoc (O.map E.inv), ← O.map_comp_assoc, E.inv_hom_id, O.map_id,
        Category.id_comp]
      rfl

set_option maxHeartbeats 500000 in
private theorem strictCovariantHom_homotopic_lift_mapInto (K : KanCat.{u}) :
    AreHomotopic (strictCovariantHom K)
      (upIndex.map (DerivedHypercoverColimit.mapInto K) ≫ spacesValueUniverseLift.{u}) := by
  let F := liftOppositeKan.comp SSet.{u+1}
    (simplicialEnrichmentULiftMap.{u,u+1} (KanCat.{u}ᵒᵖ) (DerivedHypercoverColimit.coefficientLabel K))
  have hLift : liftedSimplicialNerveMap (liftStrictHomLabel K) =
      upIndex.map (simplicialNerveFunctor.map F) ≫ liftedSimplicialNerveMap rawKanLift.{u} := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    change s.down.comp SSet.{u+1} (F.comp SSet.{u+1} rawKanLift) =
      (s.down.comp SSet.{u+1} F).comp SSet.{u+1} rawKanLift
    exact (EnrichedFunctor.comp_assoc _ _ _).symm
  rw [strictCovariantHom_eq_liftedLabel, hLift, ← upIndex.map_comp_assoc, Category.assoc,
    liftStrictHomLabel_base K, upIndex.map_comp, Category.assoc, spacesValueUniverseLift]
  have h := areHomotopic_rawKanLift_kanValueUniverseLift.{u}.comp_left
    (upIndex.map (DerivedHypercoverColimit.mapInto K ≫ E.inv))
  simpa only [upIndex.map_comp, Category.assoc] using h

set_option maxHeartbeats 500000 in
/-- Compare the entire evaluated and completed coefficient diagrams on the same bounded index. -/
theorem boundedSourceBases_areHomotopic (K : KanCat.{u}) :
    AreHomotopic (colimitConeDiagram (liftedOriginalEvaluationCone J X K))
      (colimitConeDiagram (boundedSourceCone J X K)) := by
  let b := SSet.opFunctor.map (boundedToSpaces J X)
  let i := SSet.opFunctor.map (smallInclusion (HypercoverIndex.ObjectClass.split J X))
  let d := SSet.opFunctor.map (DerivedHypercoverColimit.toSpaces (A := (HypercoverIndex.ObjectClass.split J X)))
  let f := DerivedHypercoverColimit.mapInto K
  have h₀ := boundedEvaluation_homotopic_strictCovariantHom (J := J) (X := X) K
  have h₂ := (strictCovariantHom_homotopic_lift_mapInto K).comp_left (upIndex.map b)
  have h₃ : AreHomotopic (d ≫ f) (strictDiagram K) := by
    have h : AreHomotopic (HoyoisFullDHI.splitDerivedDiagram (J := J) (X := X) K)
        (strictDiagram K) := by
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact ⟨HoyoisFullDHI.splitCoefficientIso K⟩
    rw [HoyoisFullDHI.splitDerivedDiagram_eq] at h
    exact h
  have h₄ := ((h₃.comp_left i).uliftFunctor_map.{u+1,u+2}).comp_right
    spacesValueUniverseLift.{u}
  have hb : b = i ≫ d := Functor.map_comp _ _ _
  have hd : upIndex.map b ≫ (upIndex.map f ≫ spacesValueUniverseLift.{u}) =
      upIndex.map (i ≫ d ≫ f) ≫ spacesValueUniverseLift.{u} := by
    rw [← upIndex.map_comp_assoc, hb, Category.assoc]
  rw [hd] at h₂
  rw [boundedSourceCone_base]
  change AreHomotopic _ (upIndex.map i ≫ upIndex.map (strictDiagram K) ≫ spacesValueUniverseLift.{u})
  rw [← upIndex.map_comp_assoc]
  exact (h₀.trans h₂).trans h₄

/-- The comparison of the two bases can be used as a single equivalence edge. -/
theorem exists_boundedSourceComparison (K : KanCat.{u}) :
    ∃ e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X K)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X K))),
      IsIso (homMk e) := by
  have h := boundedSourceBases_areHomotopic (J := J) (X := X) K
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨i⟩ := h
  let I := upIndex.obj (BoundedMappingIndex J X)
  let Q := functorSimplicialSet I spaces.{u+1}
  have hQ : Q.Quasicategory := functorSimplicialSet_quasicategory I spaces.{u+1}
  obtain ⟨e, he⟩ := @exists_edge_of_homotopyCategory_hom Q hQ _ _ i.hom
  exact ⟨e, by rw [he]; infer_instance⟩

/-- The fixed-coefficient chart uses the original cone legs and reads the prescribed
extension of the raw coefficient map at the chosen hypercover. -/
theorem exists_pointedBoundedSourceChart (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (j : (BoundedMappingIndex J X) _⦋0⦌)
    (hj : (boundedSourceInclusion J X).app (op ⦋0⦌) (ULift.up j) = originalLiftedStage a)
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj)
    (hm : exInfinityUnit.app (colimit a.obj.left) ≫ m =
      (colimConstAdj.homEquiv a.obj.left K.obj).symm v) :
    ∃ (chart : BoundedSourceChart K a j)
      (g : (ihom (exInfinity.obj (colimit a.obj.left))).obj K.obj ⟶ (originalStage K j).obj),
      HasSimplicialHomotopyInverse g ∧
      Nonempty (SSet.Homotopy (up.map g ≫ chart.stage) (kanMapToOriginalSourceStage K a)) ∧
      Nonempty (Edge
        (chart.stage.app (op ⦋0⦌) (ULift.up (g.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m))))
        (originalComparisonStagePoint K a v)) := by
  obtain ⟨e, he⟩ := exists_boundedSourceComparison (J := J) (X := X) K
  exact exists_pointedBoundedSourceChart_of_comparison K a j hj e he v m hm

/-- A raw coefficient map extends across the actual Ex∞ unit of the
hypercover colimit. -/
theorem exists_originalCoefficientExtension (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (v : a.obj.left ⟶ constantCoefficient K.obj) :
    ∃ m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj,
      exInfinityUnit.app (colimit a.obj.left) ≫ m =
        (colimConstAdj.homEquiv a.obj.left K.obj).symm v := by
  let A := colimit a.obj.left
  let f : A ⟶ K.obj := (colimConstAdj.homEquiv a.obj.left K.obj).symm v
  let : K.obj.KanComplex := K.property
  let sq : CommSq f (exInfinityUnit.app A) (terminal.from K.obj)
      (terminal.from (exInfinity.obj A)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have hp := (SSet.modelCategoryQuillen.fibration_iff (terminal.from K.obj)).1 inferInstance
  have hj : HasLiftingProperty (exInfinityUnit.app A) (terminal.from K.obj) :=
    (anodyneExtensions_eq_llp_rlp ▸ anodyneExtensions_exInfinityUnit A) _ hp
  obtain ⟨fill⟩ := (hj.sq_hasLift sq).exists_lift
  exact ⟨fill.l, fill.fac_left⟩

/-- At a coded bounded hypercover, the raw coefficient map alone determines
the point to be read through the coherent source chart. -/
theorem exists_codedPointedBoundedSourceChart (K : KanCat.{u}) (b : BoundedSplitHypercover.Index J X)
    (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj) :
    let a := HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b
    let j := opObjEquiv.symm (boundedVertex J X b)
    ∃ (m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj)
      (chart : BoundedSourceChart K a j)
      (g : (ihom (exInfinity.obj (colimit a.obj.left))).obj K.obj ⟶ (originalStage K j).obj),
      exInfinityUnit.app (colimit a.obj.left) ≫ m =
        (colimConstAdj.homEquiv a.obj.left K.obj).symm v ∧
      HasSimplicialHomotopyInverse g ∧
      Nonempty (SSet.Homotopy (up.map g ≫ chart.stage) (kanMapToOriginalSourceStage K a)) ∧
      Nonempty (Edge
        (chart.stage.app (op ⦋0⦌) (ULift.up (g.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m))))
        (originalComparisonStagePoint K a v)) := by
  dsimp only
  obtain ⟨m, hm⟩ := exists_originalCoefficientExtension K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v
  obtain ⟨chart, g, hg, hh, hp⟩ := exists_pointedBoundedSourceChart K _
    _ (boundedSourceInclusion_codedVertex b) v m hm
  exact ⟨m, chart, g, hm, hg, hh, hp⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
