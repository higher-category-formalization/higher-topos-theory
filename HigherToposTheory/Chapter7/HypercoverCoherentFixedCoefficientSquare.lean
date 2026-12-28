module

public import HigherToposTheory.Chapter7.HypercoverJointFixedCospanReadback
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointNaturality
public import HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedStrictSource
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import all HigherToposTheory.Chapter7.HypercoverJointFixedCospanReadback
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

/-!
# The coherent fixed coefficient chart square

Both endpoints are restrictions of the same completed Hom comparison. Its
native path uses the literal factor of the original coefficient unit.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HypercoverIndex CoherentHypercoverIndex HypercoverExInfinity
  LocalModelStructure HoyoisLocalizedComparison SliceClassification StrictHypercoverMapping
  HypercompletePresentation

universe u v

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

private theorem liftMapping_compClass {T : SSet.{u + 1}} {p q r : T ⟶ spaces.{u}}
    {A : SSet.Homotopy p q} {B : SSet.Homotopy q r} {H : SSet.Homotopy p r}
    (h : natTransHom A ≫ natTransHom B = natTransHom H) :
    natTransHom (liftMappingHomotopy A) ≫ natTransHom (liftMappingHomotopy B) =
      natTransHom (liftMappingHomotopy H) := by
  let F := homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u}) ⋙
    mapHomotopyCategory (liftedFunctorMap T)
  have hh := congrArg F.map h
  rw [Functor.map_comp] at hh
  change (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans A) ≫
    (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans B) =
    (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans H) at hh
  rw [map_liftedNatTrans, map_liftedNatTrans, map_liftedNatTrans] at hh
  apply (cancel_epi (eqToHom (liftedFunctorMap_obj p))).1
  apply (cancel_mono (eqToHom (liftedFunctorMap_obj r).symm)).1
  simpa [Category.assoc] using hh

private theorem liftMapping_reflects_class {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    {H H' : SSet.Homotopy p q}
    (h : natTransHom (liftMappingHomotopy H) = natTransHom (liftMappingHomotopy H')) :
    natTransHom H = natTransHom H' := by
  let : (UL.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (UL.obj ((ihom T).obj spaces.{u})).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (UL.obj T)).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} T spaces.{u}) :=
    isIso_simplicialULiftExpComparison _ _
  have hf : SimplicialMap.IsFullyFaithful (liftedFunctorMap T) :=
    fullyFaithful_comp _ _ (fullyFaithful_of_categorical _ (categoricalEquivalences.of_isIso _))
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map spacesValueUniverseLift_isFullyFaithful)
  let := hf.ordinary.some.faithful
  let : (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})).IsEquivalence :=
    (homotopyCategoryULiftEquivalence ((ihom T).obj spaces.{u})).isEquivalence_inverse
  apply (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})).map_injective
  apply (mapHomotopyCategory (liftedFunctorMap T)).map_injective
  change (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans H) =
    (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans H')
  rw [map_liftedNatTrans, map_liftedNatTrans, h]


section NativePath

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev nativeHomDiagram (v : (presheaves (nerve C)) _⦋0⦌) :=
  smallMappingDiagram (locallySmallPresheaves C) (boundedPresheafProjectionOp J X) (SSet.const v)

private def boundedNativeHomPath (e : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)) :
    SSet.Homotopy (nativeHomDiagram J X (edgeSource e)) (nativeHomDiagram J X (edgeTarget e)) :=
  simplicialHomotopyOfCylinder (smallMappingDiagram (locallySmallPresheaves C)
    (fst (BoundedMappingIndex J X) Δ[1] ≫ boundedPresheafProjectionOp J X)
    (snd (BoundedMappingIndex J X) Δ[1] ≫ e))
    (by
      rw [smallMappingDiagram_pre, SSet.ι₀_fst_assoc, ← Category.assoc, SSet.ι₀_snd, SSet.const_comp])
    (by
      rw [smallMappingDiagram_pre, SSet.ι₁_fst_assoc, ← Category.assoc, SSet.ι₁_snd, SSet.const_comp])

private theorem nativeHomDiagram_obj (v : (presheaves (nerve C)) _⦋0⦌) :
    (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).obj (HomotopyCategory.mk v) =
      functorHomotopyObj (nativeHomDiagram J X v) := by
  rw [mapHomotopyCategory_obj_mk]
  apply congrArg HomotopyCategory.mk
  apply SSet.yonedaEquiv.symm.injective
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry
    (fst (BoundedMappingIndex J X) (Δ[0] : SSet.{u + 1}) ≫ nativeHomDiagram J X v)))
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    boundedNativeCoefficientFunctor, ← curry_natural_left]
  apply congrArg curry
  rw [nativeHomDiagram, smallMappingDiagram_pre, smallMappingDiagram_pre,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc, CartesianMonoidalCategory.whiskerLeft_snd,
    SSet.comp_const, SSet.comp_const]

/-- The bounded small-Hom cylinder of an actual presheaf edge has the class of its image
under the mounted native coefficient functor. -/
private theorem boundedNativeHomPath_class (e : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)) :
    natTransHom (boundedNativeHomPath J X e) =
      eqToHom (nativeHomDiagram_obj J X (edgeSource e)).symm ≫
        (mapHomotopyCategory (boundedNativeCoefficientFunctor J X)).map (homMk (vertexEdge e)) ≫
        eqToHom (nativeHomDiagram_obj J X (edgeTarget e)) := by
  rw [mapHomotopyCategory_map_homMk]
  symm
  apply eqToHom_homMk_eqToHom
  change (boundedNativeCoefficientFunctor J X).app (op ⦋1⦌) (SSet.yonedaEquiv e) =
    SSet.yonedaEquiv (curry (boundedNativeHomPath J X e).h)
  rw [← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [boundedNativeCoefficientFunctor, ← curry_natural_left]
  apply congrArg curry
  rw [smallMappingDiagram_pre, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    CartesianMonoidalCategory.whiskerLeft_snd]
  rfl

/-- The native side of the completed product comparison follows the very edge obtained by
applying the completed chart to the given strict coefficient map. -/
private theorem completedCoefficientPath_native_cylinder {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    (homotopyPostcomp (rawNativeHom C)
      (liftedBoundedCompletedHomPath C J X (completedCoefficientPath C J X f))).h =
    (liftMappingHomotopy
      (boundedNativeHomPath J X ((completedPresheafEdge C f).val ≫
        raisedCompletedPresheafHomChart C))).h := by
  change ((liftedCylinderIso _).inv ≫
      UL.map (boundedCompletedHomPair C J X (fst (BoundedMappingIndex J X) Δ[1])
        ((snd (BoundedMappingIndex J X) Δ[1]) ≫ (completedPresheafEdge C f).val))) ≫
      rawNativeHom C = _
  rw [Category.assoc, boundedCompletedHom_nativeEndpoint, Category.assoc]
  rfl


end NativePath

section FixedChartEdge

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)

private theorem completedChartEdge_source :
    edgeSource ((completedPresheafEdge C f).val ≫ raisedCompletedPresheafHomChart C) =
      chartedCoefficientVertex C P := by
  change (raisedCompletedPresheafHomChart C).app (op ⦋0⦌) _ = _
  apply congrArg ((raisedCompletedPresheafHomChart C).app (op ⦋0⦌))
  have h := (coherentNerveVertexEquiv _).injective
    ((completedPresheafEdge C f).property.1.trans
      ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply P).symm)
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ (completedPresheafEdge C f).val) =
    completedCoefficientVertex C P at h
  rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
  exact h

private theorem completedChartEdge_target :
    edgeTarget ((completedPresheafEdge C f).val ≫ raisedCompletedPresheafHomChart C) =
      chartedCoefficientVertex C Q := by
  change (raisedCompletedPresheafHomChart C).app (op ⦋0⦌) _ = _
  apply congrArg ((raisedCompletedPresheafHomChart C).app (op ⦋0⦌))
  have h := (coherentNerveVertexEquiv _).injective
    ((completedPresheafEdge C f).property.2.trans
      ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply Q).symm)
  change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ (completedPresheafEdge C f).val) =
    completedCoefficientVertex C Q at h
  rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
  exact h

private def fixedChartCoefficientPath :
    SSet.Homotopy (fixedChartNativeDiagram C J X P) (fixedChartNativeDiagram C J X Q) :=
  let H := boundedNativeHomPath J X ((completedPresheafEdge C f).val ≫ raisedCompletedPresheafHomChart C)
  simplicialHomotopyOfCylinder H.h
    (H.h₀.trans (congrArg (nativeHomDiagram J X) (completedChartEdge_source f)))
    (H.h₁.trans (congrArg (nativeHomDiagram J X) (completedChartEdge_target f)))

end FixedChartEdge

private theorem transport_chart_square {D : Type*} [Category* D]
    {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : D}
    (s : A₀ ≅ B₀) (t : A₁ ≅ B₁) (h₀ : C₀ = D₀) (h₁ : C₁ = D₁)
    (raw : A₀ ⟶ A₁) (native : C₀ ⟶ C₁)
    (left : A₀ ⟶ C₀) (right : A₁ ⟶ C₁)
    (square : raw ≫ right = left ≫ native) :
    s.inv ≫ raw ≫ t.hom ≫ (t.inv ≫ right ≫ eqToHom h₁) =
      (s.inv ≫ left ≫ eqToHom h₀) ≫ eqToHom h₀.symm ≫ native ≫ eqToHom h₁ := by
  simp only [Iso.hom_inv_id_assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← Category.assoc raw, square, Category.assoc]

section CoherentMap

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private def fixedCoherentCompletedHomLiftedClass (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (fixedEndpointChoiceChange C J X P).hom ≫ fixedCompletedHomLiftedClass C J X P

private theorem fixedCoherentCompletedHomLiftedClass_eq (P : Cᵒᵖ ⥤ SSet.{u}) :
    fixedCoherentCompletedHomLiftedClass C J X P =
      (fixedCompletedHomEndpointIso C J X P).inv ≫
        natTransHom (fixedCompletedPresheafHomComparison C J X P) ≫
          eqToHom (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X P)) := by
  simp only [fixedCoherentCompletedHomLiftedClass, fixedEndpointChoiceChange, Iso.trans_hom,
    Iso.symm_hom, fixedCompletedHomLiftedClass, Category.assoc, Iso.hom_inv_id_assoc]

/-- The small coherent map uses the same strict and native diagrams as the original map.
Its comparison class changes by the specified source automorphism. -/
private def fixedCoherentCompletedHomMap (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (exists_natTransHom_eq ((fixedEndpointChoiceChangeIso C J X P).hom ≫
    natTransHom (fixedCompletedHomMap C J X P))).choose

private theorem fixedCoherentCompletedHomMap_class (P : Cᵒᵖ ⥤ SSet.{u}) :
    natTransHom (fixedCoherentCompletedHomMap C J X P) =
      (fixedEndpointChoiceChangeIso C J X P).hom ≫ natTransHom (fixedCompletedHomMap C J X P) :=
  (exists_natTransHom_eq _).choose_spec

private theorem fixedCoherentCompletedHomMap_lift (P : Cᵒᵖ ⥤ SSet.{u}) :
    natTransHom (liftMappingHomotopy (fixedCoherentCompletedHomMap C J X P)) =
      fixedCoherentCompletedHomLiftedClass C J X P := by
  rw [← liftMapping_compClass (fixedCoherentCompletedHomMap_class C J X P).symm,
    fixedEndpointChoiceChangeCylinder_lift, fixedCompletedHomMap_class]
  rfl

variable (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

/-- With one coherent endpoint assignment, the original coefficient cylinder
pastes to the two actual native chart legs. -/
private theorem fixedCoherentReplacementChartSquare
    (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)
    (hf : fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj) :
    let P := constantCoefficient K.obj
    let Q := localCoefficient M dM K.obj
    let unit := fixedInjectiveUnit I dI K
    let native₁ := natTransHom (boundedCompletedNativePath C J X (completedCoefficientPath C J X unit))
    let native₂ := natTransHom (boundedCompletedNativePath C J X (completedCoefficientPath C J X f))
    natTransHom (liftMappingHomotopy (originalCoefficientAt J X M dM K)) ≫
        natTransHom (liftMappingHomotopy (fixedCoherentCompletedHomMap C J X Q)) =
      natTransHom (liftMappingHomotopy (fixedCoherentCompletedHomMap C J X P)) ≫
        eqToHom (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X P)).symm ≫
          (native₁ ≫ native₂) ≫
            eqToHom (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X Q)) := by
  dsimp only
  rw [fixedCoherentCompletedHomMap_lift, fixedCoherentCompletedHomMap_lift,
    fixedCoherentCompletedHomLiftedClass_eq, fixedCoherentCompletedHomLiftedClass_eq,
    fixedOriginalCoefficientCylinder_coherent C J X M I dM dI K f hf]
  let first := boundedCompletedHomComparison_naturality_chart C J X
    (completedCoefficientPath C J X (fixedInjectiveUnit I dI K))
  let second := boundedCompletedHomComparison_naturality_chart C J X (completedCoefficientPath C J X f)
  have h := transport_chart_square
    (fixedCompletedHomEndpointIso C J X (constantCoefficient K.obj))
    (fixedCompletedHomEndpointIso C J X (localCoefficient M dM K.obj))
    (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X (constantCoefficient K.obj)))
    (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X (localCoefficient M dM K.obj)))
    _ _ _ _
    ((CommSq.mk first).horiz_comp (CommSq.mk second)).w
  simp only [Category.assoc] at h ⊢
  exact h

end CoherentMap

section SmallSquare

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private theorem chartClass_of_cylinder_eq {T Y : SSet.{v}} {a b a' b' : T ⟶ Y}
    (H : SSet.Homotopy a b) (H' : SSet.Homotopy a' b')
    (ha : a = a') (hb : b = b') (h : H.h = H'.h) :
    natTransHom H' = eqToHom (congrArg functorHomotopyObj ha).symm ≫
      natTransHom H ≫ eqToHom (congrArg functorHomotopyObj hb) := by
  subst a' b'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using (natTransHom_congr h).symm

private theorem liftMapping_cylinder_congr {T : SSet.{u + 1}} {a b a' b' : T ⟶ spaces.{u}}
    (H : SSet.Homotopy a b) (H' : SSet.Homotopy a' b') (h : H.h = H'.h) :
    (liftMappingHomotopy H).h = (liftMappingHomotopy H').h :=
  congrArg (fun k ↦ (liftedCylinderIso T).inv ≫ UL.map k ≫ spacesValueUniverseLift.{u}) h

private theorem boundedCompletedNativePath_h
    {p q : BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)}
    (H : SSet.Homotopy p q) :
    (boundedCompletedNativePath C J X H).h =
      (homotopyPostcomp (rawNativeHom C) (liftedBoundedCompletedHomPath C J X H)).h := rfl

private theorem chartPathCylinder_h {T Y : SSet.{v}} {a b : T ⟶ Y}
    (k : T ⊗ (Δ[1] : SSet.{v}) ⟶ Y) (ha : SSet.ι₀ ≫ k = a) (hb : SSet.ι₁ ≫ k = b) :
    (simplicialHomotopyOfCylinder k ha hb).h = k := rfl

private theorem fixedChartCoefficientPath_h {P Q : Cᵒᵖ ⥤ SSet.{u}} (g : P ⟶ Q) :
    (boundedNativeHomPath J X ((completedPresheafEdge C g).val ≫
      raisedCompletedPresheafHomChart C)).h = (fixedChartCoefficientPath J X g).h := by
  let H := boundedNativeHomPath J X ((completedPresheafEdge C g).val ≫ raisedCompletedPresheafHomChart C)
  exact (chartPathCylinder_h H.h
    (H.h₀.trans (congrArg (nativeHomDiagram J X) (completedChartEdge_source g)))
    (H.h₁.trans (congrArg (nativeHomDiagram J X) (completedChartEdge_target g)))).symm

private theorem fixedChartCoefficientPath_lift_h {P Q : Cᵒᵖ ⥤ SSet.{u}} (g : P ⟶ Q) :
    (boundedCompletedNativePath C J X (completedCoefficientPath C J X g)).h =
      (liftMappingHomotopy (fixedChartCoefficientPath J X g)).h :=
  (boundedCompletedNativePath_h J X (completedCoefficientPath C J X g)).trans
    ((completedCoefficientPath_native_cylinder J X g).trans
      (liftMapping_cylinder_congr _ _ (fixedChartCoefficientPath_h J X g)))

private theorem fixedChartCoefficientPath_lift_class {P Q : Cᵒᵖ ⥤ SSet.{u}} (g : P ⟶ Q) :
    natTransHom (liftMappingHomotopy (fixedChartCoefficientPath J X g)) =
      eqToHom (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X P)).symm ≫
        natTransHom (boundedCompletedNativePath C J X (completedCoefficientPath C J X g)) ≫
          eqToHom (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X Q)) :=
  chartClass_of_cylinder_eq (boundedCompletedNativePath C J X (completedCoefficientPath C J X g))
    (liftMappingHomotopy (fixedChartCoefficientPath J X g))
    (fixedChartNativeDiagram_lift C J X P) (fixedChartNativeDiagram_lift C J X Q)
    (fixedChartCoefficientPath_lift_h J X g)

variable (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

/-- The original coefficient cylinder and both chart legs commute in the small
diagram category with the coherent comparisons at its two endpoints. -/
private theorem fixedCoherentReplacementSmallChartSquare
    (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)
    (hf : fixedInjectiveUnit I dI K ≫ f = coefficientUnit M dM K.obj) :
    natTransHom (originalCoefficientAt J X M dM K) ≫
        natTransHom (fixedCoherentCompletedHomMap C J X (localCoefficient M dM K.obj)) =
      natTransHom (fixedCoherentCompletedHomMap C J X (constantCoefficient K.obj)) ≫
        natTransHom (fixedChartCoefficientPath J X (fixedInjectiveUnit I dI K)) ≫
          natTransHom (fixedChartCoefficientPath J X f) := by
  let s := fixedCoherentCompletedHomMap C J X (constantCoefficient K.obj)
  let t := fixedCoherentCompletedHomMap C J X (localCoefficient M dM K.obj)
  let p := fixedChartCoefficientPath J X (fixedInjectiveUnit I dI K)
  let q := fixedChartCoefficientPath J X f
  obtain ⟨A, hA⟩ := exists_natTransHom_eq (natTransHom (originalCoefficientAt J X M dM K) ≫ natTransHom t)
  obtain ⟨B, hB⟩ := exists_natTransHom_eq (natTransHom s ≫ natTransHom p)
  obtain ⟨D, hD⟩ := exists_natTransHom_eq (natTransHom B ≫ natTransHom q)
  change natTransHom (originalCoefficientAt J X M dM K) ≫ natTransHom t =
    natTransHom s ≫ natTransHom p ≫ natTransHom q
  rw [← Category.assoc, ← hA, ← hB, ← hD]
  apply liftMapping_reflects_class
  rw [← liftMapping_compClass hA.symm, ← liftMapping_compClass hD.symm, ← liftMapping_compClass hB.symm]
  dsimp only [p, q]
  rw [fixedChartCoefficientPath_lift_class, fixedChartCoefficientPath_lift_class]
  have h := fixedCoherentReplacementChartSquare C J X M I dM dI K f hf
  dsimp only at h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h ⊢
  exact h


end SmallSquare

section DiagramClass

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)

local notation "W" => boundedNativeCoefficientFunctor J X
local notation "G" => mapHomotopyCategory W
local notation "F" => raisedCompletedPresheafHomChart C
local notation "E" => Subtype.val (completedPresheafEdge C f) ≫ F
local notation "O" => fun v ↦ CategoryTheory.Functor.obj G (HomotopyCategory.mk v)

private theorem fixedChartCoefficientPath_class_on_edge :
    natTransHom (fixedChartCoefficientPath J X f) =
      eqToHom ((nativeHomDiagram_obj J X (chartedCoefficientVertex C P)).symm.trans
        (congrArg O (completedChartEdge_source f).symm)) ≫
        (G).map (homMk (vertexEdge E)) ≫
      eqToHom ((congrArg O (completedChartEdge_target f)).trans
        (nativeHomDiagram_obj J X (chartedCoefficientVertex C Q))) := by
  let H := boundedNativeHomPath J X E
  have hp := congrArg (nativeHomDiagram J X) (completedChartEdge_source f)
  have hq := congrArg (nativeHomDiagram J X) (completedChartEdge_target f)
  rw [chartClass_of_cylinder_eq H (fixedChartCoefficientPath J X f) hp hq
    (fixedChartCoefficientPath_h J X f), boundedNativeHomPath_class]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end DiagramClass

section ActualFixedSquare

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)

local notation "A" => constantCoefficient (C := C) K.obj
local notation "R" => injectiveFixedTest I dI K
local notation "T" => localCoefficient M dM K.obj
local notation "unit" => fixedInjectiveUnit I dI K
local notation "bridge" => fixedReplacementSourceChartBridge J X I dI K rfl
local notation "factor" => fixedReplacementChartFactor J X M I dM dI K f

private theorem jointFixedSourceBridge_class :
    bridge = natTransHom (fixedCompletedHomMap C J X A) ≫
      natTransHom (fixedChartCoefficientPath J X unit) ≫
      eqToHom (nativeHomDiagram_obj J X (chartedCoefficientVertex C R)).symm := by
  rw [fixedChartCoefficientPath_class_on_edge]
  unfold fixedReplacementSourceChartBridge
  dsimp only
  simp only [Category.assoc, eqToHom_trans]
  rfl

private theorem jointFixedFactor_class :
    factor =
      eqToHom (nativeHomDiagram_obj J X (chartedCoefficientVertex C R)) ≫
        natTransHom (fixedChartCoefficientPath J X f) := by
  rw [fixedChartCoefficientPath_class_on_edge]
  unfold fixedReplacementChartFactor
  dsimp only
  simp only [eqToHom_trans_assoc]
  rfl

/-- The literal coefficient cylinder commutes with the same endpoint changes
and both chart legs of its displayed factorization. -/
public theorem jointFixedOriginalChartSquare (hf : unit ≫ f = coefficientUnit M dM K.obj) :
    natTransHom (originalCoefficientAt J X M dM K) ≫
        (fixedEndpointChoiceChangeIso C J X T).hom ≫
        natTransHom (fixedCompletedHomMap C J X T) =
      (fixedEndpointChoiceChangeIso C J X A).hom ≫ bridge ≫ factor := by
  rw [jointFixedSourceBridge_class, jointFixedFactor_class]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h := fixedCoherentReplacementSmallChartSquare J X M I dM dI K f hf
  simpa only [fixedCoherentCompletedHomMap_class, Category.assoc] using h

end ActualFixedSquare

end
end HigherToposTheory.HoyoisTestSpaceNaturality
