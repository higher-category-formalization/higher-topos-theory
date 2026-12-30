module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresentableRepresentability.Ambient
import all HigherToposTheory.Chapter5.PresentableRepresentability.Ambient
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointMappingSmallness
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointValueModels
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.SmallKanValue
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory PresentableRepresentability
open LeanFormalizations.Quasicategories
  (uliftPointOvercategoryIso uliftPointOvercategoryIso_projection leftJoinExtensions_transport_projection
    leftJoinExtensionsPostcomp_projection quasicategory_ulift_iff rightFibrations_ulift)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresentableAdjointFunctor

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful functor compares the original point overcategory
with the pullback of the point overcategory of its image. -/
theorem fullyFaithful_pointOverComparison {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : C ⟶ D) (hj : SimplicialMap.IsFullyFaithful j) (y : C _⦋0⦌) :
    ∃ m : Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) ⟶
      Over.mk (pullback.snd
        (simplicialOvercategoryProjection (SSet.const (j.app (op ⦋0⦌) y) : Δ[0] ⟶ D)) j),
        SimplicialMap.IsCategoricalEquivalence m.left := by
  let r : (Δ[0] : SSet.{v}) ⟶ C := SSet.const y
  let r' : (Δ[0] : SSet.{v}) ⟶ D := SSet.const (j.app (op ⦋0⦌) y)
  let h : 𝟙 _ ≫ r ≫ j = r' := (Category.id_comp _).trans (SSet.const_comp y j)
  let p := simplicialOvercategoryProjection r
  let q := simplicialOvercategoryProjection r'
  let s := pullback.snd q j
  let k := simplicialOvercategoryChange r (𝟙 _) j h
  let m := pullback.lift k p (simplicialOvercategoryChange_projection r (𝟙 _) j h)
  have hm : m ≫ s = p := pullback.lift_snd _ _ _
  have hp : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection _
  have hq : IsRightFibration q := isRightFibration_simplicialOvercategoryProjection _
  have hs : IsRightFibration s := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 hq))
  refine ⟨Over.homMk m hm, ?_⟩
  change SimplicialMap.IsCategoricalEquivalence m
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers m s
    (hm.symm ▸ ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1)
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge s).1 hs).1
  · intro e _
    exact (isCartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCartesianEdge_of_rightFibrations _
        ((isRightFibration_iff_rightFibrations _).1 hs) _)
  · intro x
    let a : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
    let kx := simplicialOvercategoryFiberChange r (𝟙 _) j h a
    let d := simplicialOvercategoryFiberCongr (r := r') rfl (SSet.const_comp x j)
    let e := pullbackLeftPullbackSndIso q j a ≪≫ d
    have w := simplicialOvercategoryFiberChange_congr_rightMappingSpaceMap j h
      (x := x) (y := y) rfl rfl
    have hw : kx ≫ d.hom = HigherToposTheory.rightMappingSpaceMap j x y := by
      calc
        _ = (simplicialOvercategoryFiberCongr (r := r) rfl (z := a) rfl).hom ≫
            HigherToposTheory.rightMappingSpaceMap j x y := w
        _ = _ := by
          change (𝟙 _) ≫ HigherToposTheory.rightMappingSpaceMap j x y = _
          exact Category.id_comp _
    let z := baseChangeMap (r := m) (q := s) (p := m ≫ s) rfl a
    let c : pullback (m ≫ s) a ≅ pullback p a :=
      pullback.congrHom hm rfl
    have hzF : z ≫ pullback.fst s a = pullback.fst (m ≫ s) a ≫ m :=
      baseChangeMap_fst rfl a
    have hzS : z ≫ pullback.snd s a = pullback.snd (m ≫ s) a :=
      baseChangeMap_snd rfl a
    have hcF : c.hom ≫ pullback.fst p a = pullback.fst (m ≫ s) a := by
      simp only [c, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
    have hcS : c.hom ≫ pullback.snd p a = pullback.snd (m ≫ s) a := by
      simp only [c, pullback.congrHom_hom, pullback.map, pullback.lift_snd, Category.comp_id]
    have hz : z ≫ (pullbackLeftPullbackSndIso q j a).hom = c.hom ≫ kx := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
          ← Category.assoc z, hzF, Category.assoc, simplicialOvercategoryFiberChange_fst,
          ← Category.assoc c.hom, hcF]
        exact congrArg (pullback.fst (m ≫ s) a ≫ ·) (pullback.lift_fst _ _ _)
      · rw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_snd,
          hzS, simplicialOvercategoryFiberChange_snd, hcS]
    have he : z ≫ e.hom = c.hom ≫ HigherToposTheory.rightMappingSpaceMap j x y := by
      rw [Iso.trans_hom, ← Category.assoc, hz, Category.assoc, hw]
    have hwd := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap j).1 hj x y
    let : (HigherToposTheory.rightMappingSpace x y).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    let : (HigherToposTheory.rightMappingSpace (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    have ht := (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hwd
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalences.of_postcomp z e.hom (categoricalEquivalences.of_isIso _)
    exact he.symm ▸ categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ht


set_option linter.checkUnivs false in
private abbrev Q := SSet.uliftFunctor.{(max (u+1) w)+1,max (u+1) w}
private abbrev V := SSet.uliftFunctor.{(max (u+1) w)+1,u+2}

private abbrev AmbientLift := PresheafAmbient.ambientLift.{u,w}

set_option backward.isDefEq.respectTransparency false in
private noncomputable def liftPointOverIso {B : SSet.{u+1}} (y : B _⦋0⦌) :
    Over.mk (AmbientLift.map (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B))) ≅
      Over.mk (simplicialOvercategoryProjection (SSet.const (ULift.up y) :
        (Δ[0] : SSet.{max (u+1) w}) ⟶ AmbientLift.obj B)) := by
  let p : (Δ[0] : SSet.{u+1}) ⟶ B := SSet.const y
  let p' : (Δ[0] : SSet.{max (u+1) w}) ⟶ AmbientLift.obj B := SSet.const (ULift.up y)
  let e := AmbientLift.mapIso (simplicialOvercategoryIsoShared p) ≪≫
    uliftPointOvercategoryIso.{u+1,w} y ≪≫ (simplicialOvercategoryIsoShared p').symm
  refine Over.isoMk e ?_
  change e.hom ≫ simplicialOvercategoryProjection p' =
    AmbientLift.map (simplicialOvercategoryProjection p)
  have hp' := (simplicialOvercategoryIsoShared p').inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection p').symm
  simp only [e, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.symm_hom]
  rw [hp', uliftPointOvercategoryIso_projection, ← AmbientLift.map_comp,
    simplicialOvercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem ambientLift_pointOverComparison {B Ω E : SSet.{u+1}} (y : B _⦋0⦌)
    {π : E ⟶ Ω} (b : B ⟶ Ω)
    (m : Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)) ⟶
      Over.mk (pullback.snd π b)) (hm : SimplicialMap.IsCategoricalEquivalence m.left) :
    ∃ n : Over.mk (simplicialOvercategoryProjection
        (SSet.const (ULift.up y) : Δ[0] ⟶ AmbientLift.{u,w}.obj B)) ⟶
      Over.mk (pullback.snd (AmbientLift.map π) (AmbientLift.map b)),
      SimplicialMap.IsCategoricalEquivalence n.left := by
  let L := AmbientLift.{u,w}
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L AmbientLift PresheafAmbient.ambientLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let sq := (IsPullback.of_hasPullback π b).map L
  let d : Over.mk (L.map (pullback.snd π b)) ≅ Over.mk (pullback.snd (L.map π) (L.map b)) :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  let e := liftPointOverIso.{u,w} y
  refine ⟨e.inv ≫ (Over.post L).map m ≫ d.hom, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change categoricalEquivalences (e.inv.left ≫ L.map m.left ≫ d.hom.left)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hm.categoricalEquivalences)
      (categoricalEquivalences.of_isIso _))

set_option backward.isDefEq.respectTransparency false in
/-- The literal right classifier uses spaces of size `u` in any common
ambient universe. It is constructed on the original base by reindexing the
classifier in the small-source presheaf presentation. -/
theorem ambient_presentable_represented_pointOver_label
    {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) (y : D _⦋0⦌) :
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
    let π := SSet.opFunctor.map (PresheafAmbient.ambientLift.{u,w}.map pointedSpacesProjection.{u})
    ∃ a : D.op ⟶ PresheafAmbient.ambientLift.{u,w}.obj spaces.{u},
      (∃ n : Over.mk p ⟶ Over.mk (pullback.snd π (pointRightLabel a)),
        SimplicialMap.IsCategoricalEquivalence n.left) ∧
      AreHomotopic ((SSet.uliftFunctor.{(max (u+1) w)+1,max (u+1) w}).map a ≫
        ambientSmallSpacesInclusion.{u,w})
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm y : D.op _⦋0⦌)) := by
  obtain ⟨A, hA, _, G, _, hG, _⟩ := hD.hasAccessiblePresheafLocalization
  let P := printedPresheaves A
  let L := AmbientLift.{u,w}
  let : (L.obj P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let z : P _⦋0⦌ := (G.app (op ⦋0⦌) y).down
  have hz : (ULift.up z : (L.obj P) _⦋0⦌) = G.app (op ⦋0⦌) y := ULift.up_down _
  have hSmall (x : (ClassifierBaseLift.obj P.op) _⦋0⦌) :
      essentialImageProperty spacesValueUniverseLift.{u}
        (SSet.HomotopyCategory.mk ((printedCovariantYonedaRestriction
          (SSet.opObjEquiv.symm z : P.op _⦋0⦌)).app (op ⦋0⦌) x)) := by
    let X := SSet.opObjEquiv x.down
    have hX : (ULift.up (SSet.opObjEquiv.symm X) : (ClassifierBaseLift.obj P.op) _⦋0⦌) = x :=
      ULift.down_injective (Equiv.symm_apply_apply _ _)
    have hs : IsEssentiallySmallSpace.{u} (HigherToposTheory.rightMappingSpace X z) :=
      ⟨_, small_printedPresheafRightMappingSpace A _ _, kanComplex_simplicialOvercategoryFiber _ _,
        𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩
    simpa only [hX] using essentialImage_smallKanValue _ (pointOver_label_value_essentiallySmall z X hs)
  obtain ⟨a, ha⟩ := exists_small_label_of_essentialImage _ hSmall
  let π := SSet.opFunctor.map pointedSpacesProjection.{u}
  let q := simplicialOvercategoryProjection (SSet.const (G.app (op ⦋0⦌) y) : Δ[0] ⟶ L.obj P)
  let b := L.map (pointRightLabel a)
  obtain ⟨m, hm⟩ := originalPointOverComparison z a ha
    (fun f hf ↦ original_classifier_reflection.{u+1,u+2} f hf)
  obtain ⟨m', hm'⟩ := ambientLift_pointOverComparison.{u,w} z (pointRightLabel a) m hm
  have H : ∃ m' : Over.mk q ⟶ Over.mk (pullback.snd (L.map π) b),
      SimplicialMap.IsCategoricalEquivalence m'.left := by
    simpa only [hz] using ⟨m', hm'⟩
  obtain ⟨m', hm'⟩ := H
  obtain ⟨n, hn⟩ := fullyFaithful_pointOverComparison G hG y
  have hq : IsRightFibration q := isRightFibration_simplicialOvercategoryProjection _
  have hπ : IsRightFibration (L.map π) := (isRightFibration_iff_rightFibrations _).2
    (rightFibrations_ulift ((LeanFormalizations.Quasicategories.leftFibrations_iff_op_rightFibrations _).1
      leftFibrations_pointedSpacesProjection))
  have classFib {S : SSet.{max (u+1) w}} (c : S ⟶ L.obj spaces.{u}.op) :
      IsRightFibration (pullback.snd (L.map π) c) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1 hπ))
  let n' := restrictClassifyingComparison (IsPullback.of_hasPullback q G) m'
  have hn' := categoricalEquivalence_restrictClassifyingComparison (IsPullback.of_hasPullback q G) m'
    (quasicategoryIsofibrations_of_isRightFibration hq)
    (quasicategoryIsofibrations_of_isRightFibration (classFib b)) hm'
  let O := SSet.opFunctor
  let g : D.op ⟶ (L.obj P).op := O.map G
  let a' := g ≫ L.map a
  have hLabel : pointRightLabel a' = G ≫ b := by
    rw [pointRightLabel_comp G (L.map a)]
    rfl
  refine ⟨a', ?_, ?_⟩
  · let Q' (c : D ⟶ (L.obj spaces.{u}).op) := Over.mk (pullback.snd (O.map (L.map pointedSpacesProjection.{u})) c)
    have hComp : ∃ k : Over.mk (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)) ⟶
        Q' (G ≫ b), SimplicialMap.IsCategoricalEquivalence k.left := ⟨n ≫ n', hn.comp hn'⟩
    exact (congrArg (fun c ↦ ∃ k : Over.mk (simplicialOvercategoryProjection
      (SSet.const y : Δ[0] ⟶ D)) ⟶ Q' c, SimplicialMap.IsCategoricalEquivalence k.left) hLabel).mpr hComp
  · let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
    let : P.op.Quasicategory := HigherToposTheory.quasicategory_op
    let : (L.obj P).op.Quasicategory := HigherToposTheory.quasicategory_op
    have hg : SimplicialMap.IsFullyFaithful g :=
      (SimplicialMap.isFullyFaithful_iff_geometric g).2 (isIso_op_enrichedMap hG)
    let z' : P.op _⦋0⦌ := SSet.opObjEquiv.symm z
    have hgz : g.app (op ⦋0⦌) (SSet.opObjEquiv.symm y) = ULift.up z' := by
      change ULift.up ((G.app (op ⦋0⦌) y).down) = ULift.up z
      rfl
    have hYoneda := fullyFaithful_covariantYonedaRestriction g hg (SSet.opObjEquiv.symm y)
    rw [hgz] at hYoneda
    have hLift := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq.{u+2,(max (u+1) w)+1}
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha))
    have hSmallLabel := (hLift.comp_right ambientSpacesValueLift.{u+1,w}).comp_left
      (classifierDomainIso.{u+1,w} P.op).hom
    have hModel := hSmallLabel.trans (printedCovariantYonedaRestriction_ambientValueLift.{u+1,w} z').symm
    have h := (hModel.comp_left (Q.{u,w}.map g)).trans hYoneda.symm
    change AreHomotopic (Q.{u,w}.map (g ≫ L.map a) ≫
      (classifierDomainIso.{u+1,w} spaces.{u}).hom ≫ V.{u,w}.map spacesValueUniverseLift.{u} ≫
        ambientSpacesValueLift.{u+1,w}) _
    rw [Functor.map_comp, Category.assoc, ← Category.assoc (Q.{u,w}.map (L.map a)),
      classifierDomainIso_naturality]
    simpa only [Category.assoc, Functor.map_comp] using h

/-- The actual point overcategory and its literal small-space classifier. -/
theorem ambient_presentable_pointOver_label
    {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) (y : D _⦋0⦌) :
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
    let π := PresheafAmbient.ambientLift.{u,w}.map (SSet.opFunctor.map pointedSpacesProjection.{u})
    ∃ b : D ⟶ PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}.op,
      ∃ n : Over.mk p ⟶ Over.mk (pullback.snd π b),
        SimplicialMap.IsCategoricalEquivalence n.left := by
  obtain ⟨a, ha, _⟩ := ambient_presentable_represented_pointOver_label hD y
  exact ⟨pointRightLabel a, ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the fixed small-space label along any original functor. This
compares its literal classifier with the original point-overcategory pullback. -/
theorem ambient_presentable_pointOver_classifier
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) (F : C ⟶ D) (y : D _⦋0⦌) :
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
    let π := PresheafAmbient.ambientLift.{u,w}.map (SSet.opFunctor.map pointedSpacesProjection.{u})
    ∃ b : D ⟶ PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}.op,
      ∃ n : Over.mk (pullback.snd p F) ⟶ Over.mk (pullback.snd π (F ≫ b)),
        SimplicialMap.IsCategoricalEquivalence n.left := by
  obtain ⟨b, n, hn⟩ := ambient_presentable_pointOver_label hD y
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
  let π := PresheafAmbient.ambientLift.{u,w}.map (SSet.opFunctor.map pointedSpacesProjection.{u})
  have hp : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection _
  have hπ : LeanFormalizations.Quasicategories.rightFibrations π :=
    rightFibrations_ulift ((LeanFormalizations.Quasicategories.leftFibrations_iff_op_rightFibrations _).1
      leftFibrations_pointedSpacesProjection)
  have hClass : IsRightFibration (pullback.snd π b) :=
    (isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _) hπ)
  let sq := IsPullback.of_hasPullback p F
  exact ⟨b, restrictClassifyingComparison sq n,
    categoricalEquivalence_restrictClassifyingComparison sq n
      (quasicategoryIsofibrations_of_isRightFibration hp)
      (quasicategoryIsofibrations_of_isRightFibration hClass) hn⟩


/-- The same comparison with the opposite of the literal lifted pointed
projection, as used by the right-representability assembly. -/
theorem ambient_presentable_pointOver_classifier_op
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) (F : C ⟶ D) (y : D _⦋0⦌) :
    let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
    let π := SSet.opFunctor.map
      (PresheafAmbient.ambientLift.{u,w}.map pointedSpacesProjection.{u})
    ∃ b : D ⟶ (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}).op,
      ∃ n : Over.mk (pullback.snd p F) ⟶ Over.mk (pullback.snd π (F ≫ b)),
        SimplicialMap.IsCategoricalEquivalence n.left :=
  ambient_presentable_pointOver_classifier hD F y

end HigherToposTheory.PresentableAdjointFunctor
