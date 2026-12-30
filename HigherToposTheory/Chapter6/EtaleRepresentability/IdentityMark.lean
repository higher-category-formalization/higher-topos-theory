module

import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricAction
import all HigherToposTheory.Chapter6.EtaleRepresentability.TargetTransport
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalEvaluation
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter1.LocalizedKanMaps
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter7.SpacesConnectivityInduction
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import all HigherToposTheory.Chapter6.SquareCorners
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChosenPoint
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import all HigherToposTheory.Chapter6.SmallSheavesOnTopos
import all HigherToposTheory.Chapter6.EtaleRepresentability.ComparisonTransport
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open SliceClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false
open EnrichedCategory SiteSheaves
local notation "Q" => toKanHomotopyCategory
variable {X Y : SSet.{u+1}} (f : GeometricMorphism.{u,u+1} Y X)

/-- Keep the simplex of f and use the indices defining the two representables. -/
private def representedEdge : Edge (indexOf f.targetTopos) (indexOf f.sourceTopos) :=
  ⟨(morphismLTopEdge f).edge,
    (morphismLTopEdge f).src_eq.trans ((lTopVertex_eq_lTopVertexOf _).trans
      (representedIndex f.targetTopos).symm),
    (morphismLTopEdge f).tgt_eq.trans ((lTopVertex_eq_lTopVertexOf _).trans
      (representedIndex f.sourceTopos).symm)⟩

private abbrev preAction (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :
    Edge (actualValue f.sourceTopos v) (actualValue f.targetTopos v) :=
  ((opEdge (representedEdge f)).map shY).map (evalSh v)

private theorem preAction_edge (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :
    (preAction f v).edge = localPair.app (op ⦋1⦌)
      ((opEdge (morphismLTopEdge f)).edge, (LTop.{u} : SSet.{u+2}).σ 0 v) := by
  change (shY ≫ evalSh v).app (op ⦋1⦌) (opEdge (representedEdge f)).edge = _
  rw [shY_evalSh, ← evalCol, LTopRepresentableSheaves.family, comp_evalAtVertex, flipFamily,
    uncurry_curry, ← presheaves.const_app_eq_σ v (opEdge (morphismLTopEdge f)).edge]
  rfl

private theorem identity_pre (x y : LTopStrict.{u}) (g : x ⟶ y) :
    eId SSet.{u+2} y ≫ eHomWhiskerRight SSet.{u+2} g y = eHomEquiv SSet.{u+2} g := by
  have h := eHomEquiv_comp SSet.{u+2} g (𝟙 y)
  rw [Category.comp_id, eHomEquiv_id, tensorHom_def'] at h
  rw [eHomWhiskerRight, leftUnitor_inv_naturality_assoc]
  simpa only [Category.assoc, unitors_inv_equal] using h.symm


private abbrev preF :=
  eHomWhiskerRight SSet.{u+2}
    (LTopStrict.hom (X := LTopStrict.of f.targetTopos) (Y := LTopStrict.of f.sourceTopos)
      (.of_geometricMorphism f)) (LTopStrict.of f.sourceTopos)

private theorem identityPoint_preF :
    identityPoint f.sourceTopos ≫ preF f = lTopBasepointF f := by
  unfold identityPoint preF lTopBasepointF lTopHomPoint
  rw [SSet.const_comp]
  exact congrArg SSet.const (ConcreteCategory.congr_hom
    (congr_app (identity_pre _ _ (LTopStrict.hom (X := LTopStrict.of f.targetTopos)
      (Y := LTopStrict.of f.sourceTopos) (.of_geometricMorphism f))) (op ⦋0⦌)) PUnit.unit)

private theorem preComparison :
    liftAction (preAction f (lTopVertexOf f.sourceTopos)) ≫
      (valueComparison f.targetTopos (LTopStrict.of f.sourceTopos)
        (lTopVertex_eq_lTopVertexOf f.sourceTopos).symm).hom =
      (selfComparison f.sourceTopos).hom ≫ (Q).map (preF f) := by
  let w := lTopVertex (LTopStrict.of f.sourceTopos)
  refine viaJoint (hX := f.sourceTopos) (hZ := f.targetTopos)
    (lTopVertex_eq_lTopVertexOf f.sourceTopos).symm (lTopVertex_eq_lTopVertexOf f.sourceTopos).symm
    (preAction f _) (edgeULiftUp (paired (opEdge (morphismLTopEdge f)) (Edge.id w)))
    (preRS (morphismLTopEdge f) w) (preF f) ?_ (printed_pre _ _) (comparePre _ _)
  refine Eq.trans ?_ (plain_actual (preAction f _))
  rw [preAction_edge, ← lTopVertex_eq_lTopVertexOf]
  rfl



/-- The chosen vertex represents the enriched unit under the fixed comparison. -/
private theorem identityClass (hX : IsInfinityTopos.{u,u+1} X) :
    (Q).map (SSet.const (ULift.up (identityVertex hX)) :
      (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj
        (spaces.vertexEquiv (actualValue hX (lTopVertexOf hX))).obj) ≫
      (selfComparison hX).hom = (Q).map (identityPoint hX) := by
  let t := actualValue hX (lTopVertexOf hX)
  let z : (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj (spaces.vertexEquiv t).obj :=
    SSet.const (ULift.up (identityVertex hX))
  obtain ⟨p,hp,hm⟩ := (exists_identityMark hX).choose_spec t
  have hz : (Q).map z ≫ collapse t = 𝟙 _ := by
    unfold collapse
    rw [← Functor.map_comp, ← toKanHomotopyCategory.map_id]
    exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hp₀ : (Q).map z ≫ liftAction p = (Q).map z := by
    unfold liftAction
    rw [← Functor.map_comp, hp]
    apply congrArg toKanHomotopyCategory.map
    change z ≫ SSet.const (ULift.up (identityVertex hX)) = z
    rw [SSet.comp_const]
  change (Q).map z ≫ _ = _
  rw [← hp₀, Category.assoc, hm, ← Category.assoc, hz, Category.id_comp]


/-- HTT 6.3.5.25, p. 631. The point induced by f* is the image of the
identity at either end. Use the same comparison at (X,Y) for both actions. -/
private theorem identityAction
    (e : Edge (lTopVertexOf f.targetTopos) (lTopVertexOf f.sourceTopos))
    (he : SSet.yonedaEquiv.symm e.edge = f.lTopEdge) :
    (evalShπ₀ (lTopVertexOf f.sourceTopos)).map
      (contraY _ _ (homMk (representedEdge f))) (π₀.mk (identityVertex f.sourceTopos)) =
    mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex f.targetTopos)) := by
  rw [contraY_edge, evalShπ₀_map_homMk]
  refine (spacesπ₀_map_homMk (preAction f (lTopVertexOf f.sourceTopos))
    (π₀.mk (identityVertex f.sourceTopos))).trans ?_
  let v := lTopVertexOf f.sourceTopos
  let : (spaces.vertexEquiv (actualValue f.targetTopos v)).obj.KanComplex :=
    (spaces.vertexEquiv _).property
  rw [mapπ₀_mk, mapπ₀_mk]
  apply componentDown
  let k := valueComparison f.targetTopos (LTopStrict.of f.sourceTopos)
    (lTopVertex_eq_lTopVertexOf f.sourceTopos).symm
  apply (cancel_mono k.hom).1
  let U := f.targetTopos.connectivityAmbient.exists_isFinal.choose
  have post := (representedActions f U e he).2
  have pre := preComparison f
  have step {Z : SSet.{u+1}} (hZ : IsInfinityTopos.{u,u+1} Z)
      (a : Edge (actualValue hZ (lTopVertexOf hZ)) (actualValue f.targetTopos v))
      (m : (LTopStrict.of hZ ⟶[SSet.{u+2}] LTopStrict.of hZ) ⟶
        (LTopStrict.of f.targetTopos ⟶[SSet.{u+2}] LTopStrict.of f.sourceTopos))
      (ha : liftAction a ≫ k.hom = (selfComparison hZ).hom ≫ (Q).map m)
      (hm : identityPoint hZ ≫ m = lTopBasepointF f) :
      (Q).map (SSet.const (ULift.up ((spacesHom a).hom.app (op ⦋0⦌) (identityVertex hZ))) :
        (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj
          (spaces.vertexEquiv (actualValue f.targetTopos v)).obj) ≫ k.hom =
        (Q).map (lTopBasepointF f) := by
    have h := congrArg (fun b ↦ b ≫ (Q).map m) (identityClass hZ)
    rw [Category.assoc, ← ha, ← Functor.map_comp, hm, ← Category.assoc] at h
    unfold liftAction at h
    rw [← Functor.map_comp, SSet.const_comp] at h
    exact h
  exact (step _ _ _ pre (identityPoint_preF f)).trans
    (step _ _ _ post (identityPoint_postF f)).symm



end
end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk
open EtaleRepresentableUniversal

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)

/-- Read the identity in the chosen Yoneda coordinates, then postcompose
along the original geometric leg. -/
private theorem adjustedCoords
    (aX : mk₀ (lTopVertexOf hX) ≅ mk₀ (lTopVertexOf hX))
    (unit : encodeAt (indexOf hX) (lTopVertexOf hX)
      (eqToHom (congrArg mk₀ (representedIndex hX)) ≫ aX.hom) = π₀.mk (identityVertex hX))
    {a w v : L.{u} _⦋0⦌}
    (i : mk₀ (lTopVertexOf hX) ≅ mk₀ a) (d : Edge a w)
    (iY : mk₀ w ≅ mk₀ v) (e : Edge (lTopVertexOf hX) v)
    (hleg : i.hom ≫ homMk d ≫ iY.hom = homMk e) :
    let iX := eqToIso (congrArg mk₀ (representedIndex hX)) ≪≫ (aX ≪≫ i)
    (MarkDirect.components (rep hX)).map iY.hom
      ((MarkDirect.components (rep hX)).map (homMk d) (encode (indexOf hX) a iX.hom)) =
    (MarkDirect.components (rep hX)).map (homMk e)
      (MarkDirect.atVertex (rep hX) (lTopVertexOf hX) (π₀.mk (identityVertex hX))) := by
  intro iX
  let k := eqToHom (congrArg mk₀ (representedIndex hX)) ≫ aX.hom
  have hu : MarkDirect.atVertex (rep hX) (lTopVertexOf hX) (π₀.mk (identityVertex hX)) =
      encode (indexOf hX) (lTopVertexOf hX) k := by
    rw [← unit, ← read_encodeAt]
    exact coordCast (value_eq (rep hX).val (lTopVertexOf hX)) _
  rw [hu]
  refine (congrArg ((MarkDirect.components (rep hX)).map iY.hom)
    (encode_map iX.hom (homMk d))).trans ?_
  refine (encode_map _ iY.hom).trans ?_
  refine Eq.trans ?_ (encode_map k (homMk e)).symm
  apply congrArg (encode (indexOf hX) v)
  change ((_ ≫ aX.hom ≫ i.hom) ≫ _) ≫ _ = k ≫ _
  simp only [k, Category.assoc, hleg]
  rfl

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk
open EtaleRepresentableUniversal

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)

private theorem reindexClass {C : SSet.{u}} [C.Quasicategory]
    {a b c d : C _⦋0⦌} (p : a = b) (q : c = d)
    (e : Edge a c) (g : Edge b d) (h : e.edge = g.edge) :
    (eqToIso (congrArg mk₀ p)).hom ≫ homMk g ≫
      (eqToIso (congrArg mk₀ q)).inv = homMk e := by
  subst b
  subst d
  rw [Edge.ext h]
  simp

/-- Both expressions use the very same simplex of the geometric morphism. -/
private theorem unitCompatibility : IdentityPrePost.{u} := by
  intro X Y hX hY f e he
  have h : (representedEdge f).edge = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    exact (yonedaEquiv_symm_lTopEdge_eq f).trans he.symm
  rw [show (indexIso hX).hom ≫ homMk e ≫ (indexIso hY).inv =
    homMk (representedEdge f) from
      reindexClass (representedIndex hX) (representedIndex hY) (representedEdge f) e h]
  exact identityAction f e he


end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly.JointCone
open HigherToposTheory.EtaleSliceFunctor
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk
open EtaleRepresentableUniversal

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)

-- The projection part of exists_fixedSliceCone, for the supplied identification.
variable (T : X _⦋0⦌) (ht : IsFinal X T)
  (iX : mk₀ (lTopVertex (LTopStrict.of hX)) ≅
    mk₀ ((etaleSliceFamily.{u} ⟨X, hX⟩).app (op ⦋0⦌) (sliceBaseOpVertex T)))
  (legs : ∀ U : X _⦋0⦌,
    ∃ (j : mk₀ ((etaleSliceFamily.{u} ⟨X, hX⟩).app (op ⦋0⦌) (sliceBaseOpVertex U)) ≅
        mk₀ (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos)))
      (p : Edge (lTopVertex (LTopStrict.of hX))
        (lTopVertex (LTopStrict.of (sliceProjection hX U).sourceTopos))),
      p.edge = SSet.yonedaEquiv (sliceProjection hX U).lTopEdge ∧
      ∀ a : (sliceBase X).op.Edge (sliceBaseOpVertex T) (sliceBaseOpVertex U),
        iX.hom ≫
          (mapHomotopyCategory (etaleSliceFamily.{u} ⟨X, hX⟩)).map (homMk a) ≫ j.hom = homMk p)

private def IdentityMark (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (sliceAt hX T))
    (b : mk₀ (rep hX) ≅ mk₀ (rep hX)) : Prop :=
  ∀ {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌} (htX : IsFinal _ tX)
    (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌)
    (f : GeometricMorphism.{u,u+1} (catInfinity.vertexEquiv v.val).1 X)
    (e : Edge (lTopVertexOf hX) v)
    (iY : mk₀ (sliceAt f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v),
    i.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e →
    MarkNaturalityFor hX ht htX b v f e
      (MarkDirect.explicitEvaluation f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T) iY)


include legs

private theorem projectionAt (U : X _⦋0⦌) :
    let sx := (lTopVertex_eq_lTopVertexOf hX).symm
    let i : mk₀ (lTopVertexOf hX) ≅ mk₀ (sliceAt hX T) := eqToIso (congrArg mk₀ sx) ≪≫ iX
    ∃ j : mk₀ (sliceAt hX U) ≅ mk₀ (actualOver hX U),
      i.hom ≫ homMk (chosenLeg hX ht U) ≫ j.hom = homMk (actualProjection hX U) := by
  intro sx i
  obtain ⟨j, p, hp, hleg⟩ := legs U
  let sy := (lTopVertex_eq_lTopVertexOf (sliceProjection hX U).sourceTopos).symm
  refine ⟨j ≪≫ (eqToIso (congrArg mk₀ sy)).symm, ?_⟩
  apply reindexLeg sx sy (actualProjection hX U) (chosenLeg hX ht U) iX j
  have he : p = (actualProjection hX U).ofEq sx sy :=
    Edge.ext (hp.trans (actualProjection_edge hX U).symm)
  rw [← he]
  have eq := hleg (testArrow hX U ht).some
  rw [mapHomotopyCategory_map_homMk] at eq
  exact eq


omit legs in
private theorem markOfCoordinates
    (aX : mk₀ (lTopVertexOf hX) ≅ mk₀ (lTopVertexOf hX))
    (unit : encodeAt (indexOf hX) (lTopVertexOf hX)
      (eqToHom (congrArg mk₀ (representedIndex hX)) ≫ aX.hom) = π₀.mk (identityVertex hX))
    (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (sliceAt hX T))
    (b : mk₀ (rep hX) ≅ mk₀ (rep hX))
    (hb : (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T
      (eqToIso (congrArg mk₀ (representedIndex hX)) ≪≫ (aX ≪≫ i)).hom) :
    IdentityMark hX T ht i b := by
  let corrected := eqToIso (congrArg mk₀ (representedIndex hX)) ≪≫ (aX ≪≫ i)
  unfold IdentityMark
  intro tX htX v f e iY hleg
  unfold MarkNaturalityFor
  intro q
  apply (MarkDirect.atVertex (rep hX) v).injective
  rw [MarkDirect.explicitEvaluation_coord, MarkDirect.direct_coord,
    ← spacesπ₀_map_homMk]
  refine Eq.trans ?_ (MarkDirect.action_coord (rep hX) e (π₀.mk (identityVertex hX))).symm
  refine Eq.trans ?_ (adjustedCoords hX aX unit i (MarkDirect.sliceEdge T f) iY e hleg)
  exact congrArg (fun p ↦ (MarkDirect.components (rep hX)).map iY.hom
    ((MarkDirect.components (rep hX)).map (homMk (MarkDirect.sliceEdge T f)) p))
    (correctedSection_coord hX ht b corrected hb htX q)


omit legs in
private theorem correctLeg {C : Type*} [Category C] {x y t v : C}
    (a : x ≅ x) (b : y ≅ y) (i : x ≅ t) (j : v ≅ y) (k : t ⟶ v) (p : x ⟶ y)
    (comm : a.hom ≫ p = p ≫ b.hom) (leg : i.hom ≫ k ≫ j.hom = p) :
    (a ≪≫ i).hom ≫ k ≫ (j ≪≫ b.symm).hom = p := by
  change (a.hom ≫ i.hom) ≫ k ≫ j.hom ≫ b.inv = _
  rw [Category.assoc, ← Category.assoc k, ← Category.assoc i.hom, leg,
    ← Category.assoc, comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]


/-- HTT 6.3.5.25, pp. 630–631. Fix the correction before forming the
fiber. Its projection equations hold for every slice, and its mark uses
the evaluation homotopy specified by the target comparison. -/
private theorem adjustedConeMark
    (aX : mk₀ (lTopVertexOf hX) ≅ mk₀ (lTopVertexOf hX))
    (aOver : ∀ U, mk₀ (actualOver hX U) ≅ mk₀ (actualOver hX U))
    (comm : ∀ U, aX.hom ≫ homMk (actualProjection hX U) =
      homMk (actualProjection hX U) ≫ (aOver U).hom)
    (unit : encodeAt (indexOf hX) (lTopVertexOf hX)
      (eqToHom (congrArg mk₀ (representedIndex hX)) ≫ aX.hom) = π₀.mk (identityVertex hX)) :
    let sx := (lTopVertex_eq_lTopVertexOf hX).symm
    let i : mk₀ (lTopVertexOf hX) ≅ mk₀ (sliceAt hX T) := eqToIso (congrArg mk₀ sx) ≪≫ iX
    let corrected := eqToIso (congrArg mk₀ (representedIndex hX)) ≪≫ (aX ≪≫ i)
    ∃ b, GlobalAdjustment hX ht b ∧
      (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T corrected.hom ∧
      IdentityMark hX T ht i b := by
  intro sx i corrected
  obtain ⟨b, adj, hb⟩ := jointAdjustment_of_projection hX ht (aX ≪≫ i) (by
    intro U
    obtain ⟨j', leg⟩ := projectionAt hX T ht iX legs U
    exact ⟨j' ≪≫ (aOver U).symm, correctLeg aX (aOver U) i j' (homMk (chosenLeg hX ht U))
      (homMk (actualProjection hX U)) (comm U) leg⟩)
  exact ⟨b, adj, hb, markOfCoordinates hX T ht aX unit i b hb⟩


/-- Use one fixed correction at X, before the classifier chooses the slice object. -/
private theorem chosenIdentityMark :
    let sx := (lTopVertex_eq_lTopVertexOf hX).symm
    let i : mk₀ (lTopVertexOf hX) ≅ mk₀ (sliceAt hX T) := eqToIso (congrArg mk₀ sx) ≪≫ iX
    ∃ b, GlobalAdjustment hX ht b ∧
      IdentityMark hX T ht i b := by
  obtain ⟨comm, unit⟩ := decodeUnit_projection hX unitCompatibility
  obtain ⟨b, adj, _, h⟩ := adjustedConeMark hX T ht iX legs _ _ comm unit
  exact ⟨b, adj, h⟩


end
end HigherToposTheory.EtaleRepresentabilityAssembly.JointCone

end
