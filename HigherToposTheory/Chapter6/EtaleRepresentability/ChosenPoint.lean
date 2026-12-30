module

import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter6.EtaleRepresentability.ComparisonTransport
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricAction
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import all HigherToposTheory.Chapter7.SpacesConnectivityInduction
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import all HigherToposTheory.Chapter6.EtaleRepresentability.TargetTransport
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import all HigherToposTheory.Chapter6.SmallSheavesOnTopos
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves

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
open SliceClassification EtaleRepresentabilityClassifier
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk
variable {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}
  {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
  {T : X _⦋0⦌} (ht : IsFinal X T)
  {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
  (htX : IsFinal (largeSheaves.{u} X : SSet.{u+2}) tX)
  (b : mk₀ (rep hX) ≅ mk₀ (rep hX))
  (g : Edge (rep hX) (edgeTgt α))
  {η : Edge tX ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))}
  (hη : homMk (correctedSection hX ht htX b) ≫ homMk (g.map (lTopSheafRestriction hX)) = homMk η)
  (d : EtaleFiberData α hX tX η)
  (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌)
  (f : GeometricMorphism.{u,u+1} (catInfinity.vertexEquiv v.val).1 X)
  (e : Edge (lTopVertexOf hX) v)
  (H : SSet.Homotopy (lTopSheafRestriction f.sourceTopos ≫
    evalLargeSheaf (catInfinity.vertexEquiv v.val).1 (f.inverseImage.app (op ⦋0⦌) T))
    (lTopSheaves.{u}.ι ≫ evalAtVertex v spaces.{u+1}))

/-- The corrected identity mark for the particular homotopy used in the right paste. -/
private def MarkNaturalityFor : Prop :=
  let q := π₀.mk (HigherToposTheory.nonempty_vertex_of_isFinal_spaces (isFinal_evalLargeSheaf X T htX)).some
  spacesπ₀.map (homMk (homEdge H (rep hX)))
    (directAt f T (rep hX) ((evalLargeSheafπ₀ X T).map
      (homMk (correctedSection hX ht htX b)) q)) =
    mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex hX))

private theorem targetAction_natural
    (p : (evalLargeSheafπ₀ (catInfinity.vertexEquiv v.val).1
      (f.inverseImage.app (op ⦋0⦌) T)).obj
        (mk₀ ((lTopSheafRestriction f.sourceTopos).app (op ⦋0⦌) (rep hX)))) :
    spacesπ₀.map (homMk (homEdge H (edgeTgt α)))
      ((evalLargeSheafπ₀ (catInfinity.vertexEquiv v.val).1 (f.inverseImage.app (op ⦋0⦌) T)).map
        (homMk (g.map (lTopSheafRestriction f.sourceTopos))) p) =
    spacesπ₀.map (homMk ((g.map lTopSheaves.{u}.ι).map (evalAtVertex v spaces.{u+1})))
      (spacesπ₀.map (homMk (homEdge H (rep hX))) p) := by
  have nat := congrArg spacesπ₀.map (homEdge_naturality H g)
  rw [Functor.map_comp, Functor.map_comp] at nat
  exact ConcreteCategory.congr_hom nat p


include hη in
/-- HTT 6.3.5.25, p. 631. The bottom composite hits the original component
by naturality along the chosen representing edge g. -/
private theorem bottomOnTargetFor (tr : EtaleTransportData α f d)
    (y : (spaces.vertexEquiv ((evalAtVertex v spaces.{u+1}).app (op ⦋0⦌)
      (edgeTgt α).val)).obj _⦋0⦌)
    (hpoint : mapπ₀ (spacesHom ((g.map lTopSheaves.{u}.ι).map (evalAtVertex v spaces.{u+1}))).hom
      (mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex hX))) = π₀.mk y)
    (hn : MarkNaturalityFor hX ht htX b v f e H) :
    let ev := evalLargeSheaf (catInfinity.vertexEquiv v.val).1 (f.inverseImage.app (op ⦋0⦌) T)
    ∀ pt, mapπ₀ (spacesHom (homEdge H (edgeTgt α))).hom
      (mapπ₀ (spacesHom (tr.botComp.map ev)).hom pt) = π₀.mk y := by
  intro ev pt
  let q := π₀.mk (HigherToposTheory.nonempty_vertex_of_isFinal_spaces (isFinal_evalLargeSheaf X T htX)).some
  have h := tr.bottomAtFinal htX ht q pt
  rw [← hη, Functor.map_comp] at h
  refine Eq.trans ?_ hpoint
  unfold MarkNaturalityFor at hn
  rw [← spacesπ₀_map_homMk, ← spacesπ₀_map_homMk, ← hn, ← spacesπ₀_map_homMk]
  refine Eq.trans ?_ (targetAction_natural hX g v f H _)
  rw [← directAt_natural]
  exact congrArg (fun a ↦ spacesπ₀.map (homMk (homEdge H (edgeTgt α))) a) h


include hη in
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

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
  {T : X _⦋0⦌} (ht : IsFinal X T)

private theorem jointLegComponents
    (i : mk₀ (indexOf hX) ≅ mk₀ (sliceAt hX T))
    (b : mk₀ (rep hX) ≅ mk₀ (rep hX))
    (hb : (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T i.hom)
    (U : X _⦋0⦌) (j : mk₀ (sliceAt hX U) ≅ mk₀ (overIndex hX U))
    (hj : i.hom ≫ homMk (chosenLeg hX ht U) ≫ j.hom = homMk (projectionInL hX U))
    (s : mk₀ (overRep hX U) ≅ mk₀ (overRep hX U))
    (hs : (sliceYoneda hX U).homEquiv s.hom = encodeR hX _ U j.inv) :
    (R hX U).map (homMk (directProjection hX U)) ((sliceYoneda hX U).homEquiv s.hom) =
      (specialize U (testArrow hX U ht).some).app ((res hX).obj (mk₀ (rep hX)))
        ((R hX T).map b.hom (atIdentity hX T ht)) := by
  have hleg : homMk (projectionInL hX U) ≫ j.inv = i.hom ≫ homMk (chosenLeg hX ht U) := by
    erw [← hj, Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id]
  have hb' : (R hX T).map b.hom (atIdentity hX T ht) = encodeR hX _ T i.hom := by
    exact ((terminalYoneda hX ht).homEquiv_eq b.hom).symm.trans hb
  have hc := encodeR_comp hX (homMk (projectionInL hX U)) j.inv
  rw [projectionInL_map, hleg] at hc
  exact (congrArg ((R hX U).map (homMk (directProjection hX U))) hs).trans
    (hc.symm.trans ((encodeR_post hX i.hom (testArrow hX U ht).some).trans
      (congrArg ((specialize U (testArrow hX U ht).some).app
        ((res hX).obj (mk₀ (rep hX)))) hb'.symm)))

private theorem jointLeg
    (i : mk₀ (indexOf hX) ≅ mk₀ (sliceAt hX T))
    (b : mk₀ (rep hX) ≅ mk₀ (rep hX))
    (hb : (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T i.hom)
    (U : X _⦋0⦌) (j : mk₀ (sliceAt hX U) ≅ mk₀ (overIndex hX U))
    (hj : i.hom ≫ homMk (chosenLeg hX ht U) ≫ j.hom = homMk (projectionInL hX U)) :
    ∃ s : mk₀ (overRep hX U) ≅ mk₀ (overRep hX U),
      s.hom ≫ homMk (directProjection hX U) = specializationArrow hX U ht ≫ b.hom := by
  obtain ⟨s, hs⟩ := adjustChoice hX (sliceYoneda hX U) j.symm
  refine ⟨s, ?_⟩
  let Z := sliceYoneda hX U
  let N := Functor.whiskerLeft (res hX) (specialize U (testArrow hX U ht).some)
  have hN : Z.homEquiv (specializationArrow hX U ht) =
      N.app (mk₀ (rep hX)) (atIdentity hX T ht) := Z.homEquiv.apply_symm_apply _
  apply Z.homEquiv.injective
  rw [Z.homEquiv_comp, Z.homEquiv_comp, hN]
  have hn := ConcreteCategory.congr_hom (N.naturality b.hom) (atIdentity hX T ht)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  refine Eq.trans ?_ hn
  exact jointLegComponents hX ht i b hb U j hj s hs

/- Keep the terminal equation when passing from YonedaTransport's
adjustChoice to the simultaneous adjustment of all the projection legs. -/
private theorem jointAdjustment_of_legs
    (i : mk₀ (indexOf hX) ≅ mk₀ (sliceAt hX T))
    (legs : ∀ U : X _⦋0⦌, ∃ j : mk₀ (sliceAt hX U) ≅ mk₀ (overIndex hX U),
      i.hom ≫ homMk (chosenLeg hX ht U) ≫ j.hom = homMk (projectionInL hX U)) :
    ∃ b, GlobalAdjustment hX ht b ∧
      (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T i.hom := by
  obtain ⟨b, hb⟩ := adjustChoice hX (terminalYoneda hX ht) i
  refine ⟨b, fun U ↦ ?_, hb⟩
  obtain ⟨j, hj⟩ := legs U
  exact jointLeg hX ht i b hb U j hj

private theorem jointAdjustment_of_projection
    (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (sliceAt hX T))
    (legs : ∀ U : X _⦋0⦌, ∃ j : mk₀ (sliceAt hX U) ≅ mk₀ (actualOver hX U),
      i.hom ≫ homMk (chosenLeg hX ht U) ≫ j.hom = homMk (actualProjection hX U)) :
    let iX := eqToIso (congrArg mk₀ (representedIndex hX)) ≪≫ i
    ∃ b, GlobalAdjustment hX ht b ∧
      (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T iX.hom := by
  intro iX
  refine jointAdjustment_of_legs hX ht (eqToIso (congrArg mk₀ (representedIndex hX)) ≪≫ i) ?_
  intro U
  obtain ⟨j, hj⟩ := legs U
  let e := representedIndex (isInfinityTopos_simplicialOvercategory hX U)
  refine ⟨j ≪≫ (eqToIso (congrArg mk₀ e)).symm, ?_⟩
  exact reindexLeg (representedIndex hX) e (projectionInL hX U) (chosenLeg hX ht U) i j hj

private theorem coordCast {s t : spaces.{u+1} _⦋0⦌} (e : s = t) (p : MarkDirect.pts s) :
    Equiv.cast (congrArg MarkDirect.pts e) p =
      spacesπ₀.map (eqToHom (congrArg mk₀ e)) p := by
  subst t
  rw [eqToHom_refl, spacesπ₀.map_id]
  rfl

/-- Read the actual corrected section on the terminal slice, before
any choice of homotopy identifying that slice with X. -/
private theorem correctedSection_coord (b : mk₀ (rep hX) ≅ mk₀ (rep hX))
    (iX : mk₀ (indexOf hX) ≅ mk₀ (sliceAt hX T))
    (hb : (terminalYoneda hX ht).homEquiv b.hom = encodeR hX _ T iX.hom)
    {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
    (htX : IsFinal _ tX) (q : (evalLargeSheafπ₀ X T).obj (mk₀ tX)) :
    MarkDirect.coord hX T (rep hX)
      ((evalLargeSheafπ₀ X T).map (homMk (correctedSection hX ht htX b)) q) =
        encode (indexOf hX) (sliceAt hX T) iX.hom := by
  rw [correctedAtFinal, hb, ← read_encodeR]
  exact coordCast (MarkDirect.restriction_eq hX T (rep hX)) _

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
open SliceClassification (homEdge)

private theorem encode_map {x y z : L.{u} _⦋0⦌} (a : mk₀ x ⟶ mk₀ y)
    (k : mk₀ y ⟶ mk₀ z) :
    (MarkDirect.components (objY x)).map k (encode x y a) = encode x z (a ≫ k) := by
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom k
  unfold MarkDirect.components
  rw [Functor.comp_map, mapHomotopyCategory_map_homMk]
  exact (encode_post a e).symm

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)

/-- The component obtained by encoding the change of representing index. -/
private def encodedMark :=
  encodeAt (indexOf hX) (lTopVertexOf hX) (eqToHom (congrArg mk₀ (representedIndex hX)))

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

variable {X Y : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)

private abbrev indexIso :=
  eqToIso (congrArg mk₀ (representedIndex hX))

/-- HTT 6.3.5.25, pp. 630–631. Decode the fixed identity component,
returning from the representing index to the literal vertex of X. -/
private def decodeUnit : mk₀ (lTopVertexOf hX) ⟶ mk₀ (lTopVertexOf hX) :=
  (indexIso hX).inv ≫
    (encodeAt (indexOf hX) (lTopVertexOf hX)).symm (π₀.mk (identityVertex hX))

private theorem encode_decodeUnit :
    encodeAt (indexOf hX) (lTopVertexOf hX) ((indexIso hX).hom ≫ decodeUnit hX) =
      π₀.mk (identityVertex hX) := by
  unfold decodeUnit
  rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

private theorem encode_decodeUnit_post (f : GeometricMorphism.{u,u+1} Y X)
    {v : L.{u} _⦋0⦌} (e : Edge (lTopVertexOf hX) v) :
    encodeAt (indexOf hX) v ((indexIso hX).hom ≫ decodeUnit hX ≫ homMk e) =
      mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex hX)) := by
  rw [← Category.assoc, encodeAt_post, encode_decodeUnit]
  exact spacesπ₀_map_homMk (acted f e) _

/-- The pointwise comparison supplied by IdentityAction. -/
private def IdentityPrePost : Prop :=
  ∀ {X Y : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
    (hY : IsInfinityTopos.{u,u+1} Y) (f : GeometricMorphism.{u,u+1} Y X)
    (e : Edge (lTopVertexOf hX) (lTopVertexOf hY)),
    SSet.yonedaEquiv.symm e.edge = f.lTopEdge →
    (evalShπ₀ (lTopVertexOf hY)).map
      (contraY (indexOf hX) (indexOf hY)
        ((indexIso hX).hom ≫ homMk e ≫ (indexIso hY).inv)) (π₀.mk (identityVertex hY)) =
      mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex hX))

private theorem decodeUnit_comm (h : IdentityPrePost.{u})
    (hY : IsInfinityTopos.{u,u+1} Y) (f : GeometricMorphism.{u,u+1} Y X)
    (e : Edge (lTopVertexOf hX) (lTopVertexOf hY))
    (he : SSet.yonedaEquiv.symm e.edge = f.lTopEdge) :
    decodeUnit hX ≫ homMk e = homMk e ≫ decodeUnit hY := by
  apply (cancel_epi (indexIso hX).hom).mp
  apply (encodeAt (indexOf hX) (lTopVertexOf hY)).injective
  refine (encode_decodeUnit_post hX f e).trans ((h hX hY f e he).symm.trans ?_)
  rw [← encode_decodeUnit hY, ← encodeAt_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]


/-- Hit the encoded change of index by acting on the fixed identity.
Commutation with that very edge turns the right inverse into a left inverse. -/
private theorem decodeUnit_isIso (h : IdentityPrePost.{u}) : IsIso (decodeUnit hX) := by
  obtain ⟨U, _⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨y, hy⟩ := π₀.mk_surjective (encodedMark hX)
  obtain ⟨f, s, hs, hit⟩ := fixedIdentityAtVertex hX U hX (lTopVertexOf hX)
    (lTopVertex_eq_lTopVertexOf hX).symm y
  have right : decodeUnit hX ≫ homMk s = 𝟙 _ := by
    apply (cancel_epi (indexIso hX).hom).mp
    rw [Category.comp_id]
    apply (encodeAt (indexOf hX) (lTopVertexOf hX)).injective
    exact (encode_decodeUnit_post hX f s).trans (hit.trans hy)
  exact ⟨homMk s, right, (decodeUnit_comm hX h hX f s hs).symm.trans right⟩

private def decodeUnitIso (h : IdentityPrePost.{u}) :
    mk₀ (lTopVertexOf hX) ≅ mk₀ (lTopVertexOf hX) :=
  letI := decodeUnit_isIso hX h
  asIso (decodeUnit hX)

/-- The two inputs for the chosen slice legs, with the original projection simplex. -/
private theorem decodeUnit_projection (h : IdentityPrePost.{u}) :
    let aX := decodeUnitIso hX h
    let aOver := fun U ↦ decodeUnitIso (isInfinityTopos_simplicialOvercategory hX U) h
    (∀ U, aX.hom ≫ homMk (actualProjection hX U) =
      homMk (actualProjection hX U) ≫ (aOver U).hom) ∧
    encodeAt (indexOf hX) (lTopVertexOf hX)
      (eqToHom (congrArg mk₀ (representedIndex hX)) ≫ aX.hom) = π₀.mk (identityVertex hX) := by
  refine ⟨fun U ↦ ?_, encode_decodeUnit hX⟩
  exact decodeUnit_comm hX h (isInfinityTopos_simplicialOvercategory hX U)
    (sliceProjection hX U) (actualProjection hX U)
    (by rw [actualProjection_edge, Equiv.symm_apply_apply])

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
