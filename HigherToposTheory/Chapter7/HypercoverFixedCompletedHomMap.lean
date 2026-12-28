module

public import HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
public import HigherToposTheory.Chapter7.HypercoverFixedCospanReadback
public import HigherToposTheory.Chapter7.HypercoverMappingSpaces
import all HigherToposTheory.Chapter7.HypercoverMappingSpaces
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter1.CoherentRealizationUniverseLift
import all HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
public import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve

/-!
# The fixed completed Hom comparison on the bounded split index

Read the strict end of the completed Hom comparison as the represented Hom
into the literal coefficient. Descend the class of this comparison to the
small native Hom on the same bounded split index.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open DerivedHypercoverColimit EnrichedFunctorCategory HypercoverExInfinity
  HoyoisLocalizedComparison CoherentHypercoverIndex HypercoverIndex LocalModelStructure
  NativeCoherentOpposite HypercoverInitiality SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] diagramSimplicialEnrichment
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev liftedFunctorMap (T : SSet.{u + 1}) :=
  simplicialULiftExpComparison.{u + 1, u + 2} T spaces.{u} ≫
    (ihom (UL.obj T)).map spacesValueUniverseLift.{u}

private theorem liftedFunctorMap_obj {T : SSet.{u + 1}} (p : T ⟶ spaces.{u}) :
    (mapHomotopyCategory (liftedFunctorMap T)).obj
      (HomotopyCategory.mk (ULift.up (functionSpaceVertexEquiv _ _ p))) =
      functorHomotopyObj (UL.map p ≫ spacesValueUniverseLift.{u}) := by
  rw [mapHomotopyCategory_obj_mk]
  apply congrArg HomotopyCategory.mk
  change ((ihom (UL.obj T)).map spacesValueUniverseLift.{u}).app (op ⦋0⦌)
      ((simplicialULiftExpComparison T spaces.{u}).app (op ⦋0⦌)
        (ULift.up (functionSpaceVertexEquiv _ _ p))) = _
  rw [simplicialULiftExpComparison_vertex]
  exact functionSpaceVertexEquiv_post _ _

private abbrev liftedNatTrans {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy p q) :=
  (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})).map (natTransHom H)

private theorem exists_lowerMappingTransformation {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy (UL.map p ≫ spacesValueUniverseLift.{u})
      (UL.map q ≫ spacesValueUniverseLift.{u})) :
    ∃ L : SSet.Homotopy p q,
      (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans L) =
        eqToHom (liftedFunctorMap_obj p) ≫ natTransHom H ≫ eqToHom (liftedFunctorMap_obj q).symm := by
  let : (UL.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (UL.obj ((ihom T).obj spaces.{u})).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (UL.obj T)).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} T spaces.{u}) :=
    isIso_simplicialULiftExpComparison _ _
  have hf : SimplicialMap.IsFullyFaithful (liftedFunctorMap T) :=
    fullyFaithful_comp _ _ (fullyFaithful_of_categorical _ (categoricalEquivalences.of_isIso _))
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map spacesValueUniverseLift_isFullyFaithful)
  let ff := Classical.choice hf.ordinary
  let m := eqToHom (liftedFunctorMap_obj p) ≫ natTransHom H ≫ eqToHom (liftedFunctorMap_obj q).symm
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage m)
  let e' := edgeULiftDown e
  let φ : functorHomotopyObj p ⟶ functorHomotopyObj q := HomotopyCategory.homMk e'
  obtain ⟨L, hL⟩ := exists_natTransHom_eq φ
  refine ⟨L, ?_⟩
  change (mapHomotopyCategory (liftedFunctorMap T)).map
    ((homotopyCategoryULiftUp ((ihom T).obj spaces.{u})).map (natTransHom L)) = m
  rw [hL, show φ = HomotopyCategory.homMk (edgeULiftDown e) from rfl,
    homotopyCategoryULiftUp_map]
  have hu : edgeULiftUp (edgeULiftDown e) = e := Edge.ext rfl
  rw [hu, he]
  exact ff.map_preimage m

private def lowerMappingTransformation {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy (UL.map p ≫ spacesValueUniverseLift.{u})
      (UL.map q ≫ spacesValueUniverseLift.{u})) : SSet.Homotopy p q :=
  (exists_lowerMappingTransformation H).choose


public def liftMappingHomotopy {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy p q) :
    SSet.Homotopy
      ((SSet.uliftFunctor.{u + 2, u + 1}).map p ≫ spacesValueUniverseLift.{u})
      ((SSet.uliftFunctor.{u + 2, u + 1}).map q ≫ spacesValueUniverseLift.{u}) :=
  liftedHomotopy (UL.map H.h ≫ spacesValueUniverseLift.{u})
    (by rw [← UL.map_comp_assoc]; exact congrArg (fun f ↦ UL.map f ≫ _) H.h₀)
    (by rw [← UL.map_comp_assoc]; exact congrArg (fun f ↦ UL.map f ≫ _) H.h₁)

private theorem map_liftedNatTrans {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy p q) :
    (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans H) =
      eqToHom (liftedFunctorMap_obj p) ≫ natTransHom (liftMappingHomotopy H) ≫
        eqToHom (liftedFunctorMap_obj q).symm := by
  change (mapHomotopyCategory (liftedFunctorMap T)).map
    ((homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})).map (homMk (natTransEdge H))) = _
  rw [homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
  symm
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  change (SSet.yonedaEquiv (curry (liftMappingHomotopy H).h)) =
    (liftedFunctorMap T).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (curry H.h)))
  have hY : SSet.yonedaEquiv ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ UL.map (curry H.h)) =
      ULift.up (SSet.yonedaEquiv (curry H.h)) := rfl
  rw [← hY, ← SSet.yonedaEquiv_comp]
  refine congrArg (SSet.yonedaEquiv : ((Δ[1] : SSet.{u + 2}) ⟶ (ihom (UL.obj T)).obj spaces.{u + 1}) ≃ _) ?_
  apply uncurry_injective
  rw [uncurry_curry, liftedFunctorMap, Category.assoc,
    uncurry_natural_left, ← Category.assoc (UL.map (curry H.h)), uncurry_natural_right,
    uncurry_map_simplicialULiftExpComparison,
    uncurry_curry]
  have e : (liftedCylinderIso T).inv =
      (UL.obj T) ◁ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        Functor.LaxMonoidal.μ UL T (Δ[1] : SSet.{u + 1}) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x⟩, ⟨y⟩⟩
    change ULift.up (x, ULift.up y) = (Functor.LaxMonoidal.μ UL T (Δ[1] : SSet.{u + 1})).app n
      (ULift.up x, ULift.up (ULift.up y))
    exact (uliftFunctor_μ_app.{u + 2, u + 1} (X := T) (Y := (Δ[1] : SSet.{u + 1}))
      n (ULift.up x) (ULift.up (ULift.up y))).symm
  change (liftedCylinderIso T).inv ≫ UL.map H.h ≫ spacesValueUniverseLift.{u} = _
  rw [e, Category.assoc, Category.assoc]

private theorem liftMapping_lowerMapping {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy (UL.map p ≫ spacesValueUniverseLift.{u})
      (UL.map q ≫ spacesValueUniverseLift.{u})) :
    natTransHom (liftMappingHomotopy (lowerMappingTransformation H)) = natTransHom H := by
  have h := (exists_lowerMappingTransformation H).choose_spec
  rw [← show lowerMappingTransformation H = (exists_lowerMappingTransformation H).choose from rfl,
    map_liftedNatTrans] at h
  exact (cancel_mono (eqToHom (liftedFunctorMap_obj q).symm)).1
    ((cancel_epi (eqToHom (liftedFunctorMap_obj p))).1 h)

section RepresentedMapping

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev CompletedPresheaves (C : Type u) [SmallCategory C] :=
  Completed.{u} (Cᵒᵖ ⥤ SSet.{u})

private def completedProjectionOp :
    EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ (CompletedPresheaves C)ᵒᵖ :=
  enrichedOppositeFunctor (enrichedFunctorTransport exInfinity (forgetAugmentation (A := ObjectClass.split J X)))

/-- The represented enriched Hom on the actual completion of the strict
simplicial presheaves, restricted to the original completed refinements. -/
private def completedRepresentedMapping (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X))ᵒᵖ KanCat.{u} :=
  StrictDiagram.kanValued
    (completedProjectionOp.comp _
      (representedHomEnriched (V := SSet.{u}) (op (show CompletedPresheaves C from P))))
    (fun a ↦ kan_hom (D := Cᵒᵖ ⥤ SSet.{u}) a.unop.obj.left P)

/-- The represented action after completion is precisely the original completed
mapping diagram. This equality contains the action on every refinement simplex. -/
private theorem completedRepresentedMapping_eq (P : Cᵒᵖ ⥤ SSet.{u}) :
    completedRepresentedMapping (J := J) (X := X) P = mappingDiagram (A := ObjectClass.split J X) P := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  let U : Index (ObjectClass.split J X) := b.unop
  let V : Index (ObjectClass.split J X) := a.unop
  let A := simplicialPresheafMappingSpace V.obj.left P
  let B := simplicialPresheafMappingSpace U.obj.left V.obj.left
  let r := HypercoverIndex.inclusion U V
  let m := eComp SSet.{u} U.obj.left V.obj.left P
  apply uncurry_injective
  rw [show a = op (complete V) from rfl, show b = op (complete U) from rfl, mappingDiagram_action]
  change uncurry (exInfinity.map r ≫ curry
    ((β_ (exInfinity.obj A) (exInfinity.obj B)).hom ≫
      Functor.LaxMonoidal.μ exInfinity B A ≫ exInfinity.map m)) =
    Functor.LaxMonoidal.μ exInfinity A _ ≫
      exInfinity.map ((A ◁ r) ≫ (β_ A B).hom ≫ m)
  rw [uncurry_natural_left, uncurry_curry, Functor.map_comp, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_right_assoc]
  let : exInfinity.{u}.Braided := Functor.Braided.ofChosenFiniteProducts _
  rw [Functor.LaxBraided.braided_assoc]

end RepresentedMapping

private abbrev V := SSet.{u + 1}
private abbrev L := SSet.uliftFunctor.{u + 1, u}

/-- Compatibility of nerve reversal with lifting the hom universe, applied below to
completed presheaves. The proof uses the ordinal reversal identities from the
corepresentable left-fibration comparison. -/
private theorem nerveLiftOpposite (B : Type (u + 1)) [Category.{u} B] [SimplicialCategory B] :
    (reversedNerveIso (simplicialEnrichmentULift.{u, u + 1} B)).hom ≫
      simplicialNerveFunctor.map (liftOpposite B) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} Bᵒᵖ).hom =
    opFunctor.map (simplicialNerveEnrichmentULiftIso.{u, u + 1} B).hom ≫
      (simplicialNerveOppositeIso B).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let y := opObjEquiv x
  let z := nerveSimplexEquiv.{u, u + 1} B d y
  let l := uliftOrdinalEnrichedFunctor.{u, u + 1} d.unop.len
  let r := revForward.{u + 1} d.unop
  let r' := revForward.{u} d.unop
  let T := cosimplicialThickening.{u}.obj d.unop
  change nerveSimplexEquiv.{u, u + 1} Bᵒᵖ d
      ((r.comp V (enrichedOppositeFunctor y)).comp V (liftOpposite B)) =
    r'.comp SSet.{u} (enrichedOppositeFunctor z)
  apply (enrichedFunctorTransportEquiv L fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport L (nerveSimplexEquiv Bᵒᵖ d _) =
    enrichedFunctorTransport L (r'.comp SSet.{u} (enrichedOppositeFunctor z))
  have hz : enrichedFunctorTransport L z = l.comp V y := nerveSimplexEquiv_transport B d y
  have ho :
      enrichedOppositeFunctor (l.comp V y) = (enrichedOppositeFunctor l).comp V
        (enrichedOppositeFunctor y) := rfl
  rw [nerveSimplexEquiv_transport, enrichedFunctorTransport_comp, liftEnrichedFunctor_op, hz, ho]
  have h := liftOrdinalEnrichedFunctor_reverse.{u} d.unop
  have hh := congrArg (fun a ↦ (a.comp V (enrichedOppositeFunctor y)).comp V (liftOpposite B)) h
  simpa only [EnrichedFunctor.comp_assoc] using hh

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev R := NativeCoherentOpposite.O (raisedCompletedPresheaves C)

private abbrev liftCompletedOpposite : R C ⟶
    simplicialEnrichmentULift.{u, u + 1} ((CompletedPresheaves C)ᵒᵖ) :=
  liftOpposite (CompletedPresheaves C)

private abbrev liftedCompletedProjectionOp :
    BoundedMappingIndex J X ⟶ simplicialNerveFunctor.obj
      (simplicialEnrichmentULift.{u, u + 1} ((CompletedPresheaves C)ᵒᵖ)) :=
  boundedInclusionOp J X ≫ (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))).hom ≫
    SimplicialNerve.map (completedProjectionOp (J := J) (X := X)) ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} ((CompletedPresheaves C)ᵒᵖ)).inv

private theorem boundedRaisedHomProjection_liftOpposite :
    boundedRaisedHomProjection C J X ≫ simplicialNerveFunctor.map (liftCompletedOpposite C) =
      liftedCompletedProjectionOp C J X := by
  let e := simplicialNerveEnrichmentULiftIso.{u, u + 1} ((CompletedPresheaves C)ᵒᵖ)
  have hN : (reversedNerveIso (raisedCompletedPresheaves C)).hom ≫
      simplicialNerveFunctor.map (liftCompletedOpposite C) ≫ e.hom =
    opFunctor.map (raisedPresheafNerveIso C).hom ≫
      (simplicialNerveOppositeIso (CompletedPresheaves C)).hom :=
    nerveLiftOpposite (CompletedPresheaves C)
  apply (cancel_mono e.hom).1
  rw [boundedRaisedHomProjection, Category.assoc, Category.assoc, hN, ← opFunctor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  have hO : opFunctor.map (SimplicialNerve.map (enrichedFunctorTransport exInfinity
      (forgetAugmentation (A := ObjectClass.split J X)))) ≫ (simplicialNerveOppositeIso (CompletedPresheaves C)).hom =
      (simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))).hom ≫ SimplicialNerve.map completedProjectionOp := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    rfl
  rw [hO]
  simp only [e, Iso.inv_hom_id, Category.comp_id]

private def rawCompletedRepresented (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (CompletedPresheaves C)ᵒᵖ KanCat.{u} :=
  StrictDiagram.kanValued
    (representedHomEnriched (V := SSet.{u}) (op (show CompletedPresheaves C from P))) fun a ↦
      kan_hom a.unop P

private abbrev raisedRawRepresented (P : Cᵒᵖ ⥤ SSet.{u}) :
    simplicialEnrichmentULift.{u, u + 1} ((CompletedPresheaves C)ᵒᵖ) ⟶
      simplicialEnrichmentULift.{u, u + 1} KanCat.{u} :=
  simplicialEnrichmentULiftMap ((CompletedPresheaves C)ᵒᵖ) (rawCompletedRepresented C P)

private def raisedCompletedRepresented (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor V (R C) KanCat.{u + 1} :=
  ((liftCompletedOpposite C).comp V (raisedRawRepresented C P)).comp V rawKanLift

private abbrev fixedOppositeVertex (P : Cᵒᵖ ⥤ SSet.{u}) :
    NativeCoherentOpposite.O (R C) :=
  op (op (show raisedCompletedPresheaves C from P))

private def fixedProductLabel (P : Cᵒᵖ ⥤ SSet.{u}) :
    EnrichedFunctor V (R C) KanCat.{u + 1} :=
  (SimplicialCategoryProduct.pair
    (constantLabel (R C) (NativeCoherentOpposite.O (R C)) (fixedOppositeVertex C P))
    (𝟙 (R C))).comp _
    (coherentTwoVariableHom (R C) (fun x y ↦ raisedCompletedPresheaves_kan C y.unop x.unop))

private theorem fixedProductLabel_eq (P : Cᵒᵖ ⥤ SSet.{u}) :
    fixedProductLabel C P = raisedCompletedRepresented C P := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  let p : R C := (fixedOppositeVertex C P).unop
  let E : V := (x ⟶[V] y)
  apply uncurry_injective
  change uncurry ((lift (CartesianMonoidalCategory.toUnit E ≫ eId V (fixedOppositeVertex C P))
    (𝟙 E)) ≫ curry (homAction (B := R C)
      (fixedOppositeVertex C P, x) (fixedOppositeVertex C P, y))) =
    uncurry (𝟙 _ ≫ L.map (curry (eComp SSet.{u}
      (op (show CompletedPresheaves C from P))
      (op (show CompletedPresheaves C from x.unop))
      (op (show CompletedPresheaves C from y.unop)))) ≫ simplicialULiftExpComparison _ _)
  simp only [Category.id_comp]
  rw [uncurry_natural_left, uncurry_curry, uncurry_map_simplicialULiftExpComparison, uncurry_curry]
  change _ = eComp V.{u} (C := TransportEnrichment L.{u} (CompletedPresheaves C)ᵒᵖ)
    (op (show CompletedPresheaves C from P))
    (op (show CompletedPresheaves C from x.unop))
    (op (show CompletedPresheaves C from y.unop))
  rw [← liftComposition_op]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f⟩
  change cmp (B := R C) (idAt p d) (cmp (B := R C) h f) = cmp (B := R C) h f
  exact id_cmp _

private abbrev fixedOppositeNerveVertex (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (coherentNerveVertexEquiv (NativeCoherentOpposite.O (R C))).symm (fixedOppositeVertex C P)

private theorem fixedCoefficientLabel_reverse (P : Cᵒᵖ ⥤ SSet.{u}) :
    (SSet.const (completedCoefficientVertex C P) : BoundedMappingIndex J X ⟶ _) ≫
      dualCoefficientLabel C ≫ (reversedNerveIso (R C)).hom =
    SSet.const (fixedOppositeNerveVertex C P) := by
  rw [SSet.const_comp]
  apply congrArg SSet.const
  apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O (R C))).injective
  rw [fixedOppositeNerveVertex, Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  change op (op ((completedCoefficientVertex C P).obj ⟨⟨0⟩⟩)) = op (op P)
  rw [← coherentNerveVertexEquiv_eval, completedCoefficientVertex, Equiv.apply_symm_apply]

private theorem fixedPairingRepresented (P : Cᵒᵖ ⥤ SSet.{u}) :
    UL.map (boundedCompletedHomPair C J X (𝟙 _) (SSet.const (completedCoefficientVertex C P))) ≫
      oppositeStrictPairing C =
    UL.map (boundedRaisedHomProjection C J X) ≫ liftedSimplicialNerveMap (fixedProductLabel C P) := by
  let g := boundedRaisedHomProjection C J X
  let v := fixedOppositeNerveVertex C P
  let A := NativeCoherentOpposite.O (R C)
  let B := R C
  let F := coherentTwoVariableHom B (fun x y ↦ raisedCompletedPresheaves_kan C y.unop x.unop)
  rw [oppositeStrictPairing, strictNervePairing, map_nerveHomDiagram,
    ← Category.assoc, boundedCompletedHomPair, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd, Category.id_comp, Category.assoc, fixedCoefficientLabel_reverse]
  change nerveHomDiagram _ (SSet.const v) g = _
  let S := simplicialNerveFunctor.obj B
  have h : nerveHomDiagram (fun x y : B ↦ raisedCompletedPresheaves_kan C y.unop x.unop)
      (SSet.const v : S ⟶ _) (𝟙 S) = liftedSimplicialNerveMap (fixedProductLabel C P) := by
    rw [fixedProductLabel, ← liftedProductNerveLabel_atSource F (fixedOppositeVertex C P)]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨σ⟩
    change (SimplicialCategoryProduct.pair ((SSet.const v : S ⟶ _).app n σ) σ).comp _ F =
      (liftedProductNerveLabel F).app n (ULift.up ((SSet.const v : S ⟶ _).app n σ), ULift.up σ)
    rw [liftedProductNerveLabel_simplex]
  rw [← h, map_nerveHomDiagram, SSet.comp_const, Category.comp_id]

private abbrev kanNerveLiftIso := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}

private theorem raisedCompletedRepresented_base (P : Cᵒᵖ ⥤ SSet.{u}) :
    boundedRaisedHomProjection C J X ≫ simplicialNerveFunctor.map
      ((liftCompletedOpposite C).comp V (raisedRawRepresented C P)) =
    boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P ≫ kanNerveLiftIso.inv := by
  apply (cancel_mono kanNerveLiftIso.hom).1
  change boundedRaisedHomProjection C J X ≫ simplicialNerveFunctor.map
      (liftCompletedOpposite C ≫ simplicialEnrichmentULiftMap ((CompletedPresheaves C)ᵒᵖ)
        (rawCompletedRepresented C P)) ≫ kanNerveLiftIso.hom = _
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (boundedRaisedHomProjection_liftOpposite C J X)]
  have hN := simplicialNerveEnrichmentULiftIso_naturality.{u, u + 1}
    ((CompletedPresheaves C)ᵒᵖ) (rawCompletedRepresented C P)
  change simplicialNerveFunctor.map (raisedRawRepresented C P) ≫ kanNerveLiftIso.hom =
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} ((CompletedPresheaves C)ᵒᵖ)).hom ≫
      SimplicialNerve.map (rawCompletedRepresented C P) at hN
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [hN, Iso.inv_hom_id_assoc]
  let F := completedProjectionOp (J := J) (X := X)
  let H := rawCompletedRepresented C P
  have hF : SimplicialNerve.map F ≫ SimplicialNerve.map H =
      SimplicialNerve.map (completedRepresentedMapping (J := J) (X := X) P) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    exact EnrichedFunctor.comp_assoc σ F H
  rw [hF, completedRepresentedMapping_eq, mappingSpaces]
  rfl

/-- The raised strict endpoint of the constructed comparison is the value lift of the
literal bounded mapping diagram, using the same action on every refinement simplex. -/
private theorem fixedCompletedHomStrictEndpoint (P : Cᵒᵖ ⥤ SSet.{u}) :
    AreHomotopic (UL.map (boundedCompletedHomPair C J X (𝟙 _)
      (SSet.const (completedCoefficientVertex C P))) ≫ oppositeStrictPairing C)
      (UL.map (boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P) ≫ spacesValueUniverseLift.{u}) := by
  rw [fixedPairingRepresented, fixedProductLabel_eq]
  let g := boundedRaisedHomProjection C J X
  let F := (liftCompletedOpposite C).comp V (raisedRawRepresented C P)
  have h : liftedSimplicialNerveMap (raisedCompletedRepresented C P) =
      UL.map (simplicialNerveFunctor.map F) ≫ liftedSimplicialNerveMap rawKanLift := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    exact (EnrichedFunctor.comp_assoc σ.down F rawKanLift).symm
  rw [h, ← UL.map_comp_assoc, raisedCompletedRepresented_base]
  have h' := areHomotopic_rawKanLift_kanValueUniverseLift.{u}.comp_left
    (UL.map (boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P ≫ kanNerveLiftIso.inv))
  simpa only [spacesValueUniverseLift, Functor.map_comp, Category.assoc] using h'

private theorem fixedChartNativeDiagram_lift (P : Cᵒᵖ ⥤ SSet.{u}) :
    UL.map (smallMappingDiagram (locallySmallPresheaves C)
      (𝟙 _ ≫ boundedPresheafProjectionOp J X)
      (SSet.const (completedCoefficientVertex C P) ≫ raisedCompletedPresheafHomChart C)) ≫
        spacesValueUniverseLift.{u} =
    UL.map (fixedChartNativeDiagram C J X P) ≫ spacesValueUniverseLift.{u} := by
  simp only [fixedChartNativeDiagram, chartedCoefficientVertex, Category.id_comp, SSet.const_comp]

/-- The chosen comparison class at the raised strict and native ends. -/
public def fixedCompletedHomLiftedClass (P : Cᵒᵖ ⥤ SSet.{u}) :
    functorHomotopyObj ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P) ≫
        spacesValueUniverseLift.{u}) ⟶
      functorHomotopyObj ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (fixedChartNativeDiagram C J X P) ≫ spacesValueUniverseLift.{u}) :=
  ((fixedCompletedHomStrictEndpoint C J X P).some).inv ≫
    natTransHom (fixedCompletedPresheafHomComparison C J X P) ≫
      eqToHom (congrArg functorHomotopyObj (fixedChartNativeDiagram_lift C J X P))

private def fixedCompletedHomLiftedMap (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (exists_natTransHom_eq (fixedCompletedHomLiftedClass C J X P)).choose

/-- The actual strict-to-native comparison in the original small universe, at the fixed
strict coefficient. Its class lifts to the comparison of the completed presheaf chart. -/
public def fixedCompletedHomMap (P : Cᵒᵖ ⥤ SSet.{u}) :
    SSet.Homotopy (boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P)
      (fixedChartNativeDiagram C J X P) :=
  lowerMappingTransformation (fixedCompletedHomLiftedMap C J X P)

/-- Lifting the small comparison recovers the particular whole-diagram class. -/
public theorem fixedCompletedHomMap_class (P : Cᵒᵖ ⥤ SSet.{u}) :
    natTransHom (liftMappingHomotopy (fixedCompletedHomMap C J X P)) =
      fixedCompletedHomLiftedClass C J X P :=
  (liftMapping_lowerMapping (fixedCompletedHomLiftedMap C J X P)).trans
    (exists_natTransHom_eq (fixedCompletedHomLiftedClass C J X P)).choose_spec

end
end HigherToposTheory.HoyoisTestSpaceNaturality
