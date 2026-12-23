module

public import HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
public import HigherToposTheory.Chapter5.KappaClosed
import all HigherToposTheory.Chapter5.CompactPresheaves
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.CoproductColimits
import all HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import HigherToposTheory.Chapter5.IndDensityClassifierComparison

/-!
# Colimits of Yoneda diagrams in Ind-categories

For a κ-closed small source, each Ind-presheaf takes the opposites of
κ-small colimit cones to limits. The section criterion then recognizes
the Yoneda image of such a cone as a colimit in the literal Ind-category.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension
open IndUniversalProperty (commaToDensity isIso_commaToDensity)
open IndAmbient (lift liftCone liftCone_diagram shrinkLiftIso)
open IndDensityClassifierComparison (printedYonedaDensity_classifierComparison)

set_option backward.isDefEq.respectTransparency false in
private def oppositePointSliceIso {B : SSet.{u}} (x : B _⦋0⦌) :
    (simplicialOvercategory (SSet.const x : Δ[0] ⟶ B)).op ≅
      simplicialUndercategory (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ B.op) := by
  let p := (SSet.const x : Δ[0] ⟶ B)
  let k := (stdSimplex.opIso.{u} ⦋0⦌).symm
  have hk : k.hom ≫ opFunctor.map p = SSet.const (opObjEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    rw [show k.hom = (stdSimplex.opIso ⦋0⦌).inv from rfl, yonedaEquiv_map_op, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const]
  exact simplicialOvercategoryOpIso p ≪≫ (simplicialUndercategoryIsoOfIso k (opFunctor.map p)) ≪≫
    eqToIso (congrArg simplicialUndercategory hk)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositePointSliceIso_projection {B : SSet.{u}} (x : B _⦋0⦌) :
    (oppositePointSliceIso x).hom ≫
      simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ B.op) =
      opFunctor.map (simplicialOvercategoryProjection (SSet.const x)) := by
  let p := (SSet.const x : Δ[0] ⟶ B)
  let k := (stdSimplex.opIso.{u} ⦋0⦌).symm
  have hk : k.hom ≫ opFunctor.map p = SSet.const (opObjEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    rw [show k.hom = (stdSimplex.opIso ⦋0⦌).inv from rfl, yonedaEquiv_map_op, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const]
  have ht : eqToHom (congrArg simplicialUndercategory hk) ≫ simplicialUndercategoryProjection _ =
      simplicialUndercategoryProjection (k.hom ≫ opFunctor.map p) := by
    generalize k.hom ≫ opFunctor.map p = f at hk ⊢
    generalize SSet.const (opObjEquiv.symm x) = g at hk ⊢
    subst g
    simp
  simp only [oppositePointSliceIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [ht, simplicialUndercategoryIsoOfIso_projection]
  rw [simplicialUndercategoryProjection_homEquiv]
  dsimp only [simplicialOvercategoryOpIso]
  rw [Equiv.apply_symm_apply, bookSimplicialJoinOpIso_inv_inr_assoc, ← SSet.opFunctor.map_comp]
  exact congrArg SSet.opFunctor.map
    ((simplicialOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans (Category.id_comp _))

set_option backward.isDefEq.respectTransparency false in
private theorem classifier_of_indPointUnderRestriction {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (indObjects A κ).toSSet _⦋0⦌) :
    let p := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ (indObjects A κ).toSSet.op)
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd p (opFunctor.map (printedIndYoneda A hκ))))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap A x.val))) := by
  let B := (indObjects A κ).toSSet
  let j := printedIndYoneda A hκ
  let : B.op.Quasicategory := quasicategory_op
  let z := (SSet.const x : Δ[0] ⟶ B)
  let p := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ (indObjects A κ).toSSet.op)
  let a := simplicialOvercategoryProjection z
  let i := oppositePointSliceIso x
  let : opFunctor.{u+1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have hsquare : IsPullback (opFunctor.map (pullback.fst a j) ≫ i.hom)
      (opFunctor.map (pullback.snd a j)) p (opFunctor.map j) :=
    ((IsPullback.of_hasPullback a j).map opFunctor).of_iso
      (Iso.refl _) i (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by
        change opFunctor.map a ≫ 𝟙 _ = i.hom ≫ p
        rw [Category.comp_id]
        exact (oppositePointSliceIso_projection x).symm) (by simp)
  let e := hsquare.isoPullback
  let f := commaToDensity hκ x
  let : IsIso f := isIso_commaToDensity hκ x
  have hf : f ≫ printedYonedaDensityProjection A x.val = pullback.snd a j := by
    unfold f commaToDensity
    rw [linkPostcomp_projection, Category.comp_id]
  let m : Over.mk (pullback.snd p (opFunctor.map j)) ≅
      Over.mk (opFunctor.map (printedYonedaDensityProjection A x.val)) :=
    Over.isoMk (e.symm ≪≫ opFunctor.mapIso (asIso f)) (by
      change e.inv ≫ opFunctor.map f ≫ opFunctor.map _ = pullback.snd p (opFunctor.map j)
      rw [← Functor.map_comp, hf, IsPullback.isoPullback_inv_snd])
  have hSource : leftFibrations (pullback.snd p (opFunctor.map j)) :=
    leftFibrations.pullback_snd _ _ ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection _))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (LeftFibrationCovariantZigzag.of_iso m.symm hSource))
    (printedYonedaDensity_classifierComparison x.val)

private theorem isKappaSmall_op {K : SSet.{u}} {κ : Cardinal.{v}}
    (h : IsKappaSmall K κ) : IsKappaSmall K.op κ := by
  let f (x : K.op.N) : K.N := SSet.N.mk (opObjEquiv x.simplex)
    ((opObjEquiv_mem_nonDegenerate_iff _ _).2 x.nonDegenerate)
  apply HasCardinalLT.of_injective h f
  intro x y e
  have hdim := congrArg (fun z : K.N ↦ z.dim) e
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  change n = m at hdim
  subst m
  have hs := (SSet.N.ext_iff _ _).1 e
  exact congrArg (fun t : K.op.nonDegenerate n ↦ SSet.N.mk t.val t.property)
    (Subtype.ext (opObjEquiv.injective (SSet.S.ext_iff _ _ |>.1 hs)))

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_opIndYoneda_of_lifted {A K : SSet.{u}}
    {κ : Cardinal.{v}} (hA : IsKappaClosed A κ) (hK : IsKappaSmall K κ)
    (q : simplicialLeftCone K ⟶ A.op) (hq : IsLimitDiagram q) :
    letI := hA.quasicategory
    IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ (SSet.uliftFunctor.{u+1,u}).map q ≫
      opFunctor.map (printedIndYoneda A hA.isRegular)) := by
  let : A.Quasicategory := hA.quasicategory
  let B := (indObjects A κ).toSSet
  let j := opFunctor.map (printedIndYoneda A hA.isRegular)
  let : B.op.Quasicategory := quasicategory_op
  let H := simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj K)
  let i := simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K)
  let c : H ⟶ ((SSet.uliftFunctor.{u+1,u}).obj A).op := (printedYonedaLiftedConeIso K).inv ≫ (SSet.uliftFunctor.{u+1,u}).map q
  apply (isLimitDiagram_iff_representableSectionRestriction (c ≫ j)).2
  intro y
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective y
  let p := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ B.op)
  let b := pullback.snd p j
  let g := printedPresheafMap A x.val
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ B.op))
  have hZ := zigzag_pullback c (classifier_of_indPointUnderRestriction hA.isRegular x)
  have hcmp : LeftFibrationCovariantZigzag (Over.mk (pullback.snd p (c ≫ j)))
      (Over.mk (pullback.snd pointedSpacesProjection (c ≫ g))) := by
    let e := (Over.pullbackComp c j).app (Over.mk p)
    let e' := ((Over.pullbackComp c g).app (Over.mk pointedSpacesProjection)).symm
    have hpb := leftFibrations.pullback_snd b c (leftFibrations.pullback_snd p j hp)
    have hf := leftFibrations.pullback_snd pointedSpacesProjection (c ≫ g) leftFibrations_pointedSpacesProjection
    exact Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso e hpb)
      (Relation.EqvGen.trans _ _ _ hZ (LeftFibrationCovariantZigzag.of_iso e' hf))
  have hsmall := ((isIndObject_iff_preservesPrintedPresheafKappaSmallLimits_of_classifierComparison hA
    (printedYonedaDensity_classifierComparison x.val)).1
    ((mem_indObjects_obj_zero A κ x.val).1 x.property)) hK q hq
  exact (sectionRestriction_iff_baseChange hp (c ≫ j) i).2
    ((isLimitDiagram_iff_classifiedSectionRestriction (c ≫ g) _ hcmp).1 (by
      simpa only [c, Category.assoc] using hsmall))

set_option backward.isDefEq.respectTransparency false in
/-- A κ-small diagram of literal representables in Ind has a colimit.
The cone comes from the limiting image of the opposite of a chosen
colimit in the original small category. -/
theorem exists_colimit_on_lifted_indYoneda {A K : SSet.{u}}
    {κ : Cardinal.{v}} (hA : IsKappaClosed A κ) (hK : IsKappaSmall K κ) (p : K ⟶ A) :
    letI := hA.quasicategory
    ∃ c : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ (indObjects A κ).toSSet,
      simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K) ≫ c = (SSet.uliftFunctor.{u+1,u}).map p ≫ printedIndYoneda A hA.isRegular ∧
        IsColimitDiagram c := by
  let : A.Quasicategory := hA.quasicategory
  let B := (indObjects A κ).toSSet
  let j := printedIndYoneda A hA.isRegular
  let : B.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  obtain ⟨q, hq, hCol⟩ := hA.exists_colimitDiagram hK p
  let q' : simplicialLeftCone K.op ⟶ A.op := oppositeCoconeDiagram q
  let r : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj K.op) ⟶ B.op :=
    (printedYonedaLiftedConeIso K.op).inv ≫ (SSet.uliftFunctor.{u+1,u}).map q' ≫ opFunctor.map j
  have hLim : IsLimitDiagram r :=
    isLimitDiagram_opIndYoneda_of_lifted hA (isKappaSmall_op hK) q'
      ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hCol)
  let t := oppositeLimitConeDiagram r
  have ht : IsColimitDiagram t := (isLimitDiagram_iff_isColimitDiagram_opposite r).1 hLim
  let e : ((SSet.uliftFunctor.{u+1,u}).obj K) ≅ ((SSet.uliftFunctor.{u+1,u}).obj K.op).op := (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u+1,u}).obj K)).symm
  let a : B.op.op ≅ B := opFunctorCompOpFunctorIso.app B
  let c := simplicialRightConeFunctor.map e.hom ≫ (t ≫ a.hom)
  have hR : simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K.op) ≫ r = opFunctor.map ((SSet.uliftFunctor.{u+1,u}).map p ≫ j) := by
    have hq' : simplicialLeftConeDiagram.app K.op ≫ q' = opFunctor.map p :=
      (oppositeCoconeDiagram_restrict q).trans (congrArg (opFunctor.map ·) hq)
    change simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K.op) ≫
      (printedYonedaLiftedConeIso K.op).inv ≫ (SSet.uliftFunctor.{u+1,u}).map q' ≫ opFunctor.map j = _
    rw [← Category.assoc, ← Category.assoc, printedYonedaLiftedConeIso_diagram,
      ← Functor.map_comp, hq', Functor.map_comp]
    rfl
  have hT : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K.op).op ≫ t =
      (opFunctor ⋙ opFunctor).map ((SSet.uliftFunctor.{u+1,u}).map p ≫ j) := by
    unfold t oppositeLimitConeDiagram
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← Functor.map_comp, hR]
    rfl
  refine ⟨c, ?_, (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (t ≫ a.hom)).1
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso a.hom) t).2 ht)⟩
  change simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K) ≫ simplicialRightConeFunctor.map e.hom ≫ t ≫ a.hom = _
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app _), hT]
  change (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u+1,u}).obj K)).inv ≫
    (opFunctor ⋙ opFunctor).map ((SSet.uliftFunctor.{u+1,u}).map p ≫ j) ≫ (opFunctorCompOpFunctorIso.app B).hom = _
  have hNat : (opFunctor ⋙ opFunctor).map ((SSet.uliftFunctor.{u+1,u}).map p ≫ j) ≫
      (opFunctorCompOpFunctorIso.app B).hom =
      (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u+1,u}).obj K)).hom ≫
        ((SSet.uliftFunctor.{u+1,u}).map p ≫ j) :=
    opFunctorCompOpFunctorIso.hom.naturality _
  rw [hNat, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimit_on_small_indYoneda {A : SSet.{u}} {K : SSet.{u+1}}
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}} (hA : IsKappaClosed A κ)
    (hK : IsKappaSmall K κ) (p : K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    letI := hA.quasicategory
    ∃ c : simplicialRightCone K ⟶ (indObjects A κ).toSSet,
      simplicialRightConeDiagram.app K ≫ c = p ≫ printedIndYoneda A hA.isRegular ∧ IsColimitDiagram c := by
  let : A.Quasicategory := hA.quasicategory
  let B := (indObjects A κ).toSSet
  let j := printedIndYoneda A hA.isRegular
  let J := FunctorToTypes.shrink.{u} K
  let e := shrinkLiftIso.{u,u+1} K
  let f := (fullyFaithfulSSetULift.{u,u+1}).preimage (e.hom ≫ p)
  have hf : (SSet.uliftFunctor.{u+1,u}).map f = e.hom ≫ p := (fullyFaithfulSSetULift.{u,u+1}).map_preimage _
  have hJ : IsKappaSmall J κ :=
    (isKappaSmall_ulift_iff J κ).1 (hK.of_mono e.hom)
  obtain ⟨q, hq, hcol⟩ := exists_colimit_on_lifted_indYoneda hA hJ f
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ q, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) q).1 hcol⟩
  change simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv ≫ q = p ≫ j
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, hq, hf]
  change e.inv ≫ (e.hom ≫ p) ≫ j = p ≫ j
  rw [Category.assoc e.hom p j, Iso.inv_hom_id_assoc]

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
/-- The colimits needed to reflect a presheaf into Ind exist when the source
is κ-closed. Glue the κ-small Yoneda stage colimits along their filtered
nerve, using the literal diagram of small simplicial subsets. -/
theorem exists_colimit_on_indYoneda_of_kappaClosed {A : SSet.{u}} {K : SSet.{u+1}}
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}} (hA : IsKappaClosed A κ) (p : K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    letI := hA.quasicategory
    ∃ q : simplicialRightCone K ⟶ (indObjects A κ).toSSet,
      simplicialRightConeDiagram.app K ≫ q = p ≫ printedIndYoneda A hA.isRegular ∧ IsColimitDiagram q := by
  let : A.Quasicategory := hA.quasicategory
  let B := (indObjects A κ).toSSet
  let j := printedIndYoneda A hA.isRegular
  let d := p ≫ j
  let F := smallSimplicialSubsetDiagram K κ
  let N := nerve (SmallSimplicialSubsets K κ)
  have hstage (S : SmallSimplicialSubsets K κ) :
      ∃ c : simplicialRightCone S.val.toSSet ⟶ B,
        simplicialRightConeDiagram.app S.val.toSSet ≫ c = S.val.ι ≫ d ∧ IsColimitDiagram c := by
    let : FunctorToTypes.Small.{u} S.val.toSSet := fun n ↦
      small_of_injective (f := (Subtype.val : S.val.obj n → K.obj n)) Subtype.val_injective
    simpa only [d, Category.assoc] using exists_colimit_on_small_indYoneda hA S.property (S.val.ι ≫ p)
  choose q hq hqcol using hstage
  obtain ⟨r, hr, hcones⟩ := (extension_and_trivialKanFibrations F d q hq hqcol).1
  have hF := isKappaFiltered_smallSimplicialSubsets K hA.isRegular
  have hShared := (isKappaFiltered_iff_shared _ _).1 hF
  let : IsDirectedOrder (SmallSimplicialSubsets K κ) :=
    ⟨fun a b ↦ by
      have hset := hasCardinalLT_of_finite ({a, b} : Set (SmallSimplicialSubsets K κ))
        κ hA.isRegular.aleph0_le
      obtain ⟨k, hk⟩ := LeanFormalizations.Quasicategories.exists_upperBound_of_isKappaFiltered_nerve
        hShared ({a, b} : Set (SmallSimplicialSubsets K κ)) hset
      exact ⟨k, hk a (by simp), hk b (by simp)⟩⟩
  let G : SmallSimplicialSubsets K κ →o K.Subcomplex := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hLifts := (simplexLiftConditions_subcomplexDiagram_iff G).2
    (fun _ σ ↦ isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram G
      (iSup_smallSimplicialSubsets_eq_top K hA.isRegular) σ)
  have hj : IsRightAnodyne (nerveInclusion F) := isRightAnodyne_nerveInclusion F hLifts.1 hLifts.2
  let : FunctorToTypes.Small.{u} N := small_nerve_smallSimplicialSubsets K κ
  obtain ⟨c, hc, hcol⟩ := admitsSmallKappaFilteredColimits_ind κ hF (nerveInclusion F ≫ r)
  let z := (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r)).symm ⟨c, hc⟩
  have hz : SimplicialMap.IsHInitial z :=
    (isInfinityColimit_iff_isHInitial _ _).1
      ((isInfinityColimit_iff_isColimitDiagram _ _).2 (by rw [Equiv.apply_symm_apply]; exact hcol))
  have hst (S : SmallSimplicialSubsets K κ) : IsColimitDiagram (coneMap F S ≫ r) :=
    (hcones S).symm ▸ hqcol S
  obtain ⟨z', _, hz'⟩ := (exists_colimit_at_iff F d r hr hst hj
    ((simplicialUndercategoryProjection _).app (op ⦋0⦌) z)).2 ⟨z, rfl, hz⟩
  let q' := simplicialUndercategoryVertexEquiv d z'
  exact ⟨q'.val, q'.property, (isInfinityColimit_iff_isColimitDiagram _ _).1
    ((isInfinityColimit_iff_isHInitial _ _).2 hz')⟩

end

end HigherToposTheory
