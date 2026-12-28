module

public import HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda

/-!
# The bounded completed presheaf Hom comparison

Restrict the comparison on the product of completed presheaf categories
to the original bounded refinements and a coherent coefficient family.
The native end is the small Yoneda pairing through the completed chart.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.HypercoverInitiality
open HigherToposTheory.SliceClassification
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private abbrev UL := SSet.uliftFunctor.{u + 2, u + 1}

private theorem lift_uncurry {T A B Z : SSet.{v}}
    (a : T ⟶ A) (b : T ⟶ B) (f : B ⟶ (ihom A).obj Z) :
    lift a (b ≫ f) ≫ uncurry (𝟙 ((ihom A).obj Z)) = lift a b ≫ uncurry f := by
  rw [uncurry_id_eq_ev, uncurry_eq f, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft]

private theorem lift_smallMappingDiagram {D T : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (p : T ⟶ D.op) (q : T ⟶ D) :
    AreHomotopic (UL.map (smallMappingDiagram hD p q) ≫ spacesValueUniverseLift.{u})
      (mappingSpaceDiagram (q ≫ (opFunctorCompOpFunctorIso.app D).inv) p) := by
  let : D.op.Quasicategory := quasicategory_op
  let B := D.op.op
  let : B.Quasicategory := quasicategory_op
  let : (UL.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let S := spaces.{u}
  let j := locallySmallYonedaEmbedding D.op (oppositeLocallySmall hD)
  let e : D ⟶ B := (opFunctorCompOpFunctorIso.app D).inv
  let v := q ≫ e
  let β := spacesValueUniverseLift.{u}
  let j' := UL.map j ≫ presheavesValueLift D.op
  let : (printedPresheaves D.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D.op (oppositeLocallySmall hD)
  change AreHomotopic j' (printedYonedaEmbedding D.op) at h
  have h' := (AreHomotopic.lift (AreHomotopic.refl (UL.map v)) (h.comp_left (UL.map p))).comp_right
    (uncurry (𝟙 ((ihom (UL.obj B)).obj spaces.{u + 1})))
  have hleft : lift (UL.map v) (UL.map p ≫ j') ≫
      uncurry (𝟙 ((ihom (UL.obj B)).obj spaces.{u + 1})) =
      UL.map (smallMappingDiagram hD p q) ≫ β := by
    rw [show j' = UL.map j ≫ presheavesValueLift D.op from rfl, ← UL.map_comp_assoc,
      lift_uncurry, presheavesValueLift, uncurry_natural_right]
    have hExp := uncurry_map_simplicialULiftExpComparison
      (X := B) (Y := S) (𝟙 ((ihom B).obj S))
    rw [UL.map_id, Category.id_comp] at hExp
    rw [hExp, ← Category.assoc, ← Category.assoc, Functor.Monoidal.lift_μ,
      ← UL.map_comp, smallMappingDiagram]
  have hright : lift (UL.map v) (UL.map p ≫ printedYonedaEmbedding D.op) ≫
      uncurry (𝟙 ((ihom (UL.obj B)).obj spaces.{u + 1})) = mappingSpaceDiagram v p := by
    rw [lift_uncurry, printedYonedaEmbedding, uncurry_curry, ← Category.assoc,
      Functor.Monoidal.lift_μ, printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram]
    exact congrArg₂ mappingSpaceDiagram (CartesianMonoidalCategory.lift_fst _ _)
      (CartesianMonoidalCategory.lift_snd _ _)
  rwa [hleft, hright] at h'

private abbrev smallPairing {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) :=
  smallMappingDiagram hD (fst D.op D) (snd D.op D)

private abbrev printedPairing (D : SSet.{u + 1}) :=
  mappingSpaceDiagram (snd D.op D ≫ (opFunctorCompOpFunctorIso.app D).inv) (fst D.op D)

private def pairingComparison {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) :
    SSet.Homotopy (UL.map (smallPairing hD) ≫ spacesValueUniverseLift.{u}) (printedPairing D) :=
  (lift_smallMappingDiagram hD (fst D.op D) (snd D.op D)).exists_homotopy.choose

private theorem pairingComparison_isIso {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (k : (UL.obj (D.op ⊗ D)) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (homEdge (pairingComparison hD) k)) :=
  (lift_smallMappingDiagram hD (fst D.op D) (snd D.op D)).exists_homotopy.choose_spec k

private def restrictPairingComparison {D T : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (p : T ⟶ D.op) (q : T ⟶ D) :
    SSet.Homotopy (UL.map (smallMappingDiagram hD p q) ≫ spacesValueUniverseLift.{u})
      (mappingSpaceDiagram (q ≫ (opFunctorCompOpFunctorIso.app D).inv) p) := by
  have h₀ : UL.map (lift p q) ≫ (UL.map (smallPairing hD) ≫ spacesValueUniverseLift.{u}) =
      UL.map (smallMappingDiagram hD p q) ≫ spacesValueUniverseLift.{u} := by
    rw [← Category.assoc, ← UL.map_comp, smallPairing, smallMappingDiagram_pre,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  have h₁ : UL.map (lift p q) ≫ printedPairing D =
      mappingSpaceDiagram (q ≫ (opFunctorCompOpFunctorIso.app D).inv) p := by
    rw [printedPairing, map_mappingSpaceDiagram, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  let H := homotopyPrecomp (UL.map (lift p q)) (pairingComparison hD)
  exact simplicialHomotopyOfCylinder H.h (H.h₀.trans h₀) (H.h₁.trans h₁)

private theorem restrictPairingComparison_isIso {D T : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (p : T ⟶ D.op) (q : T ⟶ D)
    (k : (UL.obj T) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (homEdge (restrictPairingComparison hD p q) k)) := by
  let H := homotopyPrecomp (UL.map (lift p q)) (pairingComparison hD)
  have h := pairingComparison_isIso hD ((UL.map (lift p q)).app (op ⦋0⦌) k)
  have hH : IsIso (HomotopyCategory.homMk (homEdge H k)) := by
    dsimp only [H]
    rwa [homEdge_homotopyPrecomp]
  refine isIso_homMk_of_edge_eq _ (homEdge H k) ?_ hH
  apply SSet.yonedaEquiv.symm.injective
  simp only [homEdge_yoneda]

private theorem natTransHom_isIso_iff {T Y : SSet.{v}} [Y.Quasicategory] {p q : T ⟶ Y}
    (H : SSet.Homotopy p q) :
    IsIso (natTransHom H) ↔ ∀ k, IsIso (homMk (homEdge H k)) := by
  let : ((ihom T).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (functorSimplicialSet T Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine ⟨?_, ?_⟩
  · intro h k
    let ev := evalAtVertex k Y
    have hIso : IsIso (homMk ((natTransEdge H).map ev)) :=
      (mapHomotopyCategory ev).map_isIso (natTransHom H)
    refine isIso_homMk_of_edge_eq _ _ ?_ hIso
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex k Y = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  · intro h
    exact isIso_homMk_of_edge_eq _ ((functorSimplicialSetEdgeEquiv p q).symm H) rfl
      (isIso_homMk_of_homEdge H h)

private abbrev N := simplicialNerveFunctor.{u}
private abbrev U := SSet.uliftFunctor.{u + 1, u}
private abbrev singReal := cgRealizationEnrichmentFunctor.{u} ⋙ cgSingularEnrichmentFunctor.{u}

private theorem geom_coherentCounit (A : SmallSimplicialCategory.{u})
    [∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex]
    (x y : coherentRealization.obj (N.obj A)) :
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app A).map x y) := by
  have h := (SimplicialFunctor.isGeometricEquivalence_iff _).1
    (coherentNerveCounit_isGeometricEquivalence A)
  exact PresentableRepresentability.geometric_of_localized_iso _
    (((SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1 h.1) x y)

private theorem nerveHomDiagram_areHomotopic_of_geometric {A B : SmallSimplicialCategory.{u}}
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (F : A ⟶ B) (hF : ∀ x y : A, simplicialGeometricWeakEquivalences (F.map x y))
    {T : SSet.{u}} (p : T ⟶ (N.obj A).op) (q : T ⟶ N.obj A) :
    AreHomotopic (nerveHomDiagram hA (p ≫ (reversedNerveIso A).hom) q)
      (nerveHomDiagram hB
        ((p ≫ (reversedNerveIso A).hom) ≫ N.map (NativeCoherentOpposite.opHom F))
        (q ≫ N.map F)) := by
  let b := lift (p ≫ (reversedNerveIso A).hom) q ≫
    nerveProductPair (NativeCoherentOpposite.O A) A
  rw [nerveHomDiagram_comp _ _ _ F F (pulledTwoVariableHom hB F) rfl]
  exact (areHomotopic_twoVariableHom hA hB F hF).comp_left (U.map b)

/-- The printed two-variable Hom on a coherent nerve and its strict two-variable Hom
agree over the entire product. Both comparisons use the actual counit of coherent realization. -/
private theorem printedHom_areHomotopic_strictNerveHom (A : SmallSimplicialCategory.{u})
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex) :
    AreHomotopic (printedYonedaMap (N.obj A))
      (nerveHomDiagram hA
        (fst (N.obj A).op (N.obj A) ≫ (reversedNerveIso A).hom)
        (snd (N.obj A).op (N.obj A))) := by
  let Z := N.obj A
  let B := realizationSingularCategory Z
  let E := singReal.obj A
  let c := coherentRealizationAdjunction.counit.app A
  let j : B ⟶ E := singReal.map c
  let i : A ⟶ E := cgEnrichmentAdjunction.unit.app A
  let t := realizationSingularNerveUnit Z
  let p := fst Z.op Z
  let q := snd Z.op Z
  let hE (x y : E) : (x ⟶[SSet.{u}] y).KanComplex :=
    singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj A) x y
  let : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex := hA
  have hj (x y : B) : simplicialGeometricWeakEquivalences (j.map x y) :=
    PresentableRepresentability.singularEnrichment_geom c x y (geom_coherentCounit A x y)
  have hi (x y : A) : simplicialGeometricWeakEquivalences (i.map x y) :=
    cgGeometricRealization_unit_weakEquivalence _
  have ht : t ≫ N.map j = N.map i := by
    change topUnit Z ≫ N.map (singReal.map c) = _
    have hn : rsUnit Z ≫ j = c ≫ i :=
      (cgEnrichmentAdjunction.unit.naturality c).symm
    rw [topologicalUnit_eq, Category.assoc, ← N.map_comp, hn, N.map_comp, ← Category.assoc]
    exact congrArg (· ≫ N.map i)
      (coherentRealizationAdjunction.right_triangle_components A) |>.trans (Category.id_comp _)
  have hleft := nerveHomDiagram_areHomotopic_of_geometric (rsKan Z) hE j hj
    (p ≫ opFunctor.map t) (q ≫ t)
  have hright := nerveHomDiagram_areHomotopic_of_geometric hA hE i hi p q
  have hp : ((p ≫ opFunctor.map t) ≫ (reversedNerveIso B).hom) ≫
      N.map (NativeCoherentOpposite.opHom j) =
      (p ≫ (reversedNerveIso A).hom) ≫ N.map (NativeCoherentOpposite.opHom i) := by
    simp only [Category.assoc]
    rw [← reverseNerve_naturality j, ← opFunctor.map_comp_assoc, ht, reverseNerve_naturality i]
  have hq : (q ≫ t) ≫ N.map j = q ≫ N.map i := by rw [Category.assoc, ht]
  rw [hp, hq] at hleft
  have he : printedYonedaMap Z =
      nerveHomDiagram (rsKan Z) ((p ≫ opFunctor.map t) ≫ (reversedNerveIso B).hom) (q ≫ t) := by
    rw [printedYonedaMap_eq_mappingSpaceDiagram, mappingSpaceDiagram]
    simp only [Category.assoc, oppositeNerveUnit, t, B]
    rfl
  rw [he]
  exact hleft.trans hright.symm

private abbrev strictNervePairing (A : SmallSimplicialCategory.{u})
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex) :=
  nerveHomDiagram hA
    (fst (N.obj A).op (N.obj A) ≫ (reversedNerveIso A).hom)
    (snd (N.obj A).op (N.obj A))

private def strictNerveChartAction {A : SmallSimplicialCategory.{u}} {D : SSet.{u}}
    (f : N.obj A ⟶ D) :
    SSet.Homotopy (printedYonedaMap (N.obj A))
      (U.map (opFunctor.map f ⊗ₘ f) ≫ printedYonedaMap D) :=
  simplicialHomotopyOfCylinder (printedYonedaMapNaturalityPrism f)
    (printedYonedaMapNaturalityPrism_ι₀ f) (printedYonedaMapNaturalityPrism_ι₁ f)

/-- The strict Hom comparison for a chart of a locally Kan simplicial category. Its class is
the strict nerve comparison followed by the printed Yoneda action of the chart itself. -/
private def strictNerveChartHomClass (A : SmallSimplicialCategory.{u})
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex) {D : SSet.{u}} (f : N.obj A ⟶ D) :
    functorHomotopyObj (strictNervePairing A hA) ⟶
      functorHomotopyObj (U.map (opFunctor.map f ⊗ₘ f) ≫ printedYonedaMap D) :=
  ((printedHom_areHomotopic_strictNerveHom A hA).some).inv ≫
    natTransHom (strictNerveChartAction f)

open HypercoverExInfinity LocalModelStructure SliceClassification

attribute [local instance] diagramSimplicialEnrichment

variable (C : Type u) [SmallCategory C]

private theorem raisedCompletedPresheaves_kan (x y : raisedCompletedPresheaves C) :
    (x ⟶[SSet.{u + 1}] y).KanComplex :=
  (kanComplex_ulift_iff _).2 (kan_hom (D := Cᵒᵖ ⥤ SSet.{u}) x y)

private abbrev oppositeChart :
    simplicialNerveFunctor.obj (NativeCoherentOpposite.O (raisedCompletedPresheaves C)) ⟶
      (presheaves (nerve C)).op :=
  (reversedNerveIso (raisedCompletedPresheaves C)).inv ≫
    opFunctor.map (raisedCompletedPresheafHomChart C)

private abbrev oppositeChartSource :=
  simplicialNerveFunctor.obj (NativeCoherentOpposite.O (raisedCompletedPresheaves C))

private abbrev oppositeChartPair := (oppositeChartSource C).op ⊗ oppositeChartSource C

private abbrev chartPairSource := snd (oppositeChartSource C).op (oppositeChartSource C) ≫ oppositeChart C

private abbrev chartPairCoefficient :=
  fst (oppositeChartSource C).op (oppositeChartSource C) ≫ opFunctor.map (oppositeChart C) ≫
    (opFunctorCompOpFunctorIso.app (presheaves (nerve C))).hom

private def chartSmallHom :=
  smallMappingDiagram (locallySmallPresheaves C) (chartPairSource C) (chartPairCoefficient C)

private theorem chartPairCoefficient_doubleOp :
    chartPairCoefficient C ≫ (opFunctorCompOpFunctorIso.app (presheaves (nerve C))).inv =
      fst (oppositeChartSource C).op (oppositeChartSource C) ≫ opFunctor.map (oppositeChart C) := by
  simp only [chartPairCoefficient, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem chartPairPrinted_eq :
    mappingSpaceDiagram (chartPairCoefficient C ≫
      (opFunctorCompOpFunctorIso.app (presheaves (nerve C))).inv) (chartPairSource C) =
      UL.map (opFunctor.map (oppositeChart C) ⊗ₘ oppositeChart C) ≫
        printedYonedaMap (presheaves (nerve C)).op := by
  rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram,
    chartPairCoefficient_doubleOp, CartesianMonoidalCategory.tensorHom_fst,
    CartesianMonoidalCategory.tensorHom_snd]

private def chartSmallHomToPrinted :
    SSet.Homotopy (UL.map (chartSmallHom C) ≫ spacesValueUniverseLift.{u})
      (UL.map (opFunctor.map (oppositeChart C) ⊗ₘ oppositeChart C) ≫
        printedYonedaMap (presheaves (nerve C)).op) :=
  let h := restrictPairingComparison (locallySmallPresheaves C)
    (chartPairSource C) (chartPairCoefficient C)
  simplicialHomotopyOfCylinder h.h h.h₀ (h.h₁.trans (chartPairPrinted_eq C))

private theorem chartSmallHomToPrinted_isIso :
    IsIso (natTransHom (chartSmallHomToPrinted C)) := by
  apply (natTransHom_isIso_iff _).2
  intro k
  refine isIso_homMk_of_edge_eq _ _ ?_
    (restrictPairingComparison_isIso (locallySmallPresheaves C)
      (chartPairSource C) (chartPairCoefficient C) k)
  apply SSet.yonedaEquiv.symm.injective
  simp only [homEdge_yoneda]
  rfl

private abbrev oppositeStrictPairing := strictNervePairing
  (NativeCoherentOpposite.O (raisedCompletedPresheaves C)) (fun P Q ↦
    raisedCompletedPresheaves_kan C Q.unop P.unop)

/-- The class of the chart comparison with the original small presheaf Hom, viewed in the
larger universe. The middle arrow is induced by the chart and the last isomorphism comes from
the single whole-product lift of the small Yoneda pairing. -/
private def completedPresheafSmallHomClass :
    functorHomotopyObj (oppositeStrictPairing C) ⟶
      functorHomotopyObj (UL.map (chartSmallHom C) ≫ spacesValueUniverseLift.{u}) :=
  strictNerveChartHomClass _ _ (oppositeChart C) ≫
    (by
      letI := chartSmallHomToPrinted_isIso C
      exact (asIso (natTransHom (chartSmallHomToPrinted C))).inv)

/-- A coherent representative of the exact class comparing strict completed Hom to native
small Hom. It is defined before fixing a coefficient or restricting the refinement nerve. -/
private def completedPresheafSmallHomComparison :
    SSet.Homotopy (oppositeStrictPairing C) (UL.map (chartSmallHom C) ≫ spacesValueUniverseLift.{u}) :=
  (exists_natTransHom_eq (completedPresheafSmallHomClass C)).choose

private theorem completedPresheafSmallHomComparison_class :
    natTransHom (completedPresheafSmallHomComparison C) = completedPresheafSmallHomClass C :=
  (exists_natTransHom_eq (completedPresheafSmallHomClass C)).choose_spec

open DerivedHypercoverColimit CoherentHypercoverIndex HypercoverIndex

variable (J : GrothendieckTopology C) (X : C)

private def boundedRaisedHomProjection :
    BoundedMappingIndex J X ⟶ oppositeChartSource C :=
  opFunctor.map (smallInclusion (ObjectClass.split J X) ≫
    SimplicialNerve.map (enrichedFunctorTransport exInfinity (forgetAugmentation (A := ObjectClass.split J X))) ≫
      (raisedPresheafNerveIso C).inv) ≫
    (reversedNerveIso (raisedCompletedPresheaves C)).hom

private theorem boundedRaisedHomProjection_chart :
    boundedRaisedHomProjection C J X ≫ oppositeChart C = boundedPresheafProjectionOp J X := by
  simp only [boundedRaisedHomProjection, oppositeChart, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← opFunctor.map_comp, boundedPresheafProjectionOp]
  apply congrArg opFunctor.map
  rw [raisedCompletedPresheafHomChart, completedPresheafProjection_eq_homChart]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private def dualCoefficientLabel :
    simplicialNerveFunctor.obj (raisedCompletedPresheaves C) ⟶ (oppositeChartSource C).op :=
  (opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj (raisedCompletedPresheaves C))).inv ≫
    opFunctor.map (reversedNerveIso (raisedCompletedPresheaves C)).hom

private theorem dualCoefficientLabel_chart :
    dualCoefficientLabel C ≫ opFunctor.map (oppositeChart C) ≫
      (opFunctorCompOpFunctorIso.app (presheaves (nerve C))).hom =
      raisedCompletedPresheafHomChart C := by
  have h := opFunctorCompOpFunctorIso.hom.naturality (raisedCompletedPresheafHomChart C)
  change opFunctor.map (opFunctor.map (raisedCompletedPresheafHomChart C)) ≫
    (opFunctorCompOpFunctorIso.app (presheaves (nerve C))).hom =
    (opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj (raisedCompletedPresheaves C))).hom ≫
      raisedCompletedPresheafHomChart C at h
  rw [dualCoefficientLabel, Category.assoc, ← opFunctor.map_comp_assoc, oppositeChart,
    Iso.hom_inv_id_assoc, h, Iso.inv_hom_id_assoc]

private def boundedCompletedHomPair {T : SSet.{u + 1}} (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    T ⟶ oppositeChartPair C :=
  lift (q ≫ dualCoefficientLabel C) (r ≫ boundedRaisedHomProjection C J X)

private theorem boundedCompletedHomPair_chart {T : SSet.{u + 1}}
    (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    boundedCompletedHomPair C J X r q ≫ chartSmallHom C =
      smallMappingDiagram (locallySmallPresheaves C) (r ≫ boundedPresheafProjectionOp J X)
        (q ≫ raisedCompletedPresheafHomChart C) := by
  rw [chartSmallHom, smallMappingDiagram_pre]
  congr 1
  · rw [boundedCompletedHomPair, chartPairSource, CartesianMonoidalCategory.lift_snd_assoc,
      Category.assoc, boundedRaisedHomProjection_chart]
  · rw [boundedCompletedHomPair, chartPairCoefficient, CartesianMonoidalCategory.lift_fst_assoc,
      Category.assoc q, dualCoefficientLabel_chart]

/-- Restriction of the actual Hom comparison to completed refinements and any coherent
coefficient family. The target is the native small pairing with the exact original projection. -/
private def boundedCompletedHomComparison {T : SSet.{u + 1}} (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    SSet.Homotopy
      (UL.map (boundedCompletedHomPair C J X r q) ≫ oppositeStrictPairing C)
      (UL.map (smallMappingDiagram (locallySmallPresheaves C)
        (r ≫ boundedPresheafProjectionOp J X) (q ≫ raisedCompletedPresheafHomChart C)) ≫
          spacesValueUniverseLift.{u}) := by
  let H := homotopyPrecomp (UL.map (boundedCompletedHomPair C J X r q))
    (completedPresheafSmallHomComparison C)
  refine simplicialHomotopyOfCylinder H.h H.h₀ (H.h₁.trans ?_)
  rw [← Category.assoc, ← UL.map_comp, boundedCompletedHomPair_chart]

/-- The bounded class is the restriction of the one class on the whole completed product. -/
private theorem boundedCompletedHomComparison_class {T : SSet.{u + 1}}
    (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    natTransHom (boundedCompletedHomComparison C J X r q) =
      natTransWhiskerLeft (UL.map (boundedCompletedHomPair C J X r q)) rfl
        (by rw [← Category.assoc, ← UL.map_comp, boundedCompletedHomPair_chart])
        (completedPresheafSmallHomClass C) := by
  rw [← completedPresheafSmallHomComparison_class]
  exact (natTransWhiskerLeft_natTransHom _ _ _ _ _ rfl).symm

/-- On the entire bounded index the strict completed chart compares to the actual small Hom
with the same fixed coefficient in the objectwise Ex∞ chart. -/
def fixedCompletedPresheafHomComparison (P : Cᵒᵖ ⥤ SSet.{u}) :=
  boundedCompletedHomComparison C J X (𝟙 _) (SSet.const (completedCoefficientVertex C P))

end
end HigherToposTheory.HoyoisTestSpaceNaturality
