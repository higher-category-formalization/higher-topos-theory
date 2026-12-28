module

public import HigherToposTheory.Chapter7.BoundedHypercoverDerivedColimit
public import HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter7.BoundedHypercoverProSpace
import all HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Source transport for the bounded hypercover shape comparison

The source map in [Hoyois, *Higher Galois Theory*, Proposition 5.1](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13)
applies the constant presheaf functor to both Hom arguments and then precomposes
with the completed colimit leg of the original hypercover. The construction uses
the whole product of the bounded opposite index with the category of test spaces.
-/

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false

private abbrev UL := SSet.uliftFunctor.{u + 2, u + 1}

section PrintedPairing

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

private def composeMappingClasses {T Y : SSet.{v}} [Y.Quasicategory] {f g h : T ⟶ Y}
    (A : SSet.Homotopy f g) (B : SSet.Homotopy g h) : SSet.Homotopy f h :=
  (exists_natTransHom_eq (natTransHom A ≫ natTransHom B)).choose

private theorem composeMappingClasses_class {T Y : SSet.{v}} [Y.Quasicategory] {f g h : T ⟶ Y}
    (A : SSet.Homotopy f g) (B : SSet.Homotopy g h) :
    natTransHom (composeMappingClasses A B) = natTransHom A ≫ natTransHom B :=
  (exists_natTransHom_eq (natTransHom A ≫ natTransHom B)).choose_spec

private theorem composeMappingClasses_component {T Y : SSet.{v}} [Y.Quasicategory] {f g h : T ⟶ Y}
    (A : SSet.Homotopy f g) (B : SSet.Homotopy g h) (k : T _⦋0⦌) :
    HomotopyCategory.homMk (homEdge A k) ≫ HomotopyCategory.homMk (homEdge B k) =
      HomotopyCategory.homMk (homEdge (composeMappingClasses A B) k) :=
  homMk_homEdge_comp_of_natTransHom_comp (composeMappingClasses_class A B).symm k

private def invertMappingClass {T Y : SSet.{v}} [Y.Quasicategory] {f g : T ⟶ Y}
    (H : SSet.Homotopy f g) (h : IsIso (natTransHom H)) : SSet.Homotopy g f :=
  (exists_natTransHom_eq (inv (natTransHom H))).choose

private theorem invertMappingClass_class {T Y : SSet.{v}} [Y.Quasicategory] {f g : T ⟶ Y}
    (H : SSet.Homotopy f g) (h : IsIso (natTransHom H)) :
    natTransHom (invertMappingClass H h) = inv (natTransHom H) :=
  (exists_natTransHom_eq (inv (natTransHom H))).choose_spec

private theorem lowerMappingTransformation_isIso {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy (UL.map p ≫ spacesValueUniverseLift.{u})
      (UL.map q ≫ spacesValueUniverseLift.{u})) (h : ∀ k, IsIso (homMk (homEdge H k))) :
    ∀ k, IsIso (homMk (homEdge (lowerMappingTransformation H) k)) := by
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
  let := ff.full
  let := ff.faithful
  let L := lowerMappingTransformation H
  have hH := (natTransHom_isIso_iff H).2 h
  have hL : IsIso ((mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans L)) := by
    change IsIso ((mapHomotopyCategory (liftedFunctorMap T)).map
      (liftedNatTrans (exists_lowerMappingTransformation H).choose))
    rw [(exists_lowerMappingTransformation H).choose_spec]
    infer_instance
  let : IsIso (liftedNatTrans L) :=
    isIso_of_reflects_iso (liftedNatTrans L) (mapHomotopyCategory (liftedFunctorMap T))
  let : (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})).IsEquivalence :=
    (homotopyCategoryULiftEquivalence ((ihom T).obj spaces.{u})).isEquivalence_inverse
  exact (natTransHom_isIso_iff L).1
    (isIso_of_reflects_iso (natTransHom L) (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})))

private def printedMappingAction {A B T : SSet.{v}} (f : A ⟶ B)
    (p : T ⟶ A.op) (q : T ⟶ A) :
    SSet.Homotopy (mappingSpaceDiagram p q)
      (mappingSpaceDiagram (p ≫ opFunctor.map f) (q ≫ f)) := by
  let h := nerveHomTransformation (realizationSingularFunctor f)
    (realizationSingularCategory_kanComplex A) (realizationSingularCategory_kanComplex B)
    (p ≫ oppositeNerveUnit A) (q ≫ realizationSingularNerveUnit A)
  refine liftedHomotopy h (nerveHomTransformation_source _ _ _ _ _) ?_
  refine (nerveHomTransformation_target _ _ _ _ _).trans ?_
  rw [mappingSpaceDiagram, Category.assoc, Category.assoc, ← oppositeNerveUnit_naturality,
    ← realizationSingularNerveUnit_naturality]
  simp only [Category.assoc]

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "N" => simplicialNerveFunctor
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

private theorem isIso_realizationNerve_mapping {A : SSet.{v}} [A.Quasicategory]
    (x y : A _⦋0⦌) :
    IsIso ((Q).map (RMMap (realizationSingularNerveUnit A) x y)) := by
  let : ((N).obj (realizationSingularCategory A)).Quasicategory :=
    topologicalNerve_quasicategory _
  let U := realizationSingularNerveUnit A
  have hf : SimplicialMap.IsFullyFaithful U := by
    let : ((𝟭 SSet).obj A).Quasicategory := inferInstanceAs A.Quasicategory
    let : ((topologicalCoherentRealization ⋙ topologicalNerveFunctor).obj A).Quasicategory :=
      inferInstanceAs ((N).obj (realizationSingularCategory A)).Quasicategory
    exact categoricalEquivalences.fullyFaithful
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
  have hh :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap U).1
      hf x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (U.app (op ⦋0⦌) x) (U.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact Localization.inverts _ simplicialGeometricWeakEquivalences _
    ((geometricEquivalence_iff_homotopyInverse _).2 hh)

/-- The enriched Hom action and postcomposition by the realized edge recover,
in the geometric localization, the original right-mapping-space operation. -/
private theorem isIso_printedMap_postcompose {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] (f : A ⟶ B) (x y : A _⦋0⦌) {z : B _⦋0⦌}
    (e : Edge (f.app (op ⦋0⦌) y) z)
    (h : IsIso ((Q).map (RMMap f x y ≫ rightMappingSpacePostcompose (f.app (op ⦋0⦌) x) e))) :
    let j := realizationSingularNerveUnit A
    let k := realizationSingularNerveUnit B
    let F := realizationSingularFunctor f
    let a := j.app (op ⦋0⦌) x
    let b := j.app (op ⦋0⦌) y
    let a' := k.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)
    let b' := k.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)
    let ha : ((N).map F).app (op ⦋0⦌) a = a' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (realizationSingularNerveUnit_naturality f) _) x).symm
    let hb : ((N).map F).app (op ⦋0⦌) b = b' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (realizationSingularNerveUnit_naturality f) _) y).symm
    IsIso ((Q).map (homMap F
      ((coherentNerveVertexEquiv_naturality F a).symm.trans (congrArg _ ha))
      ((coherentNerveVertexEquiv_naturality F b).symm.trans (congrArg _ hb)) ≫
        enrichedHomPostcompose (coherentNerveVertexEquiv _ a') (coherentNerveEdgePoint (e.map k)))) := by
  dsimp only
  let F := realizationSingularFunctor f
  let j := realizationSingularNerveUnit A
  let k := realizationSingularNerveUnit B
  let a := j.app (op ⦋0⦌) x
  let b := j.app (op ⦋0⦌) y
  let a' := k.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)
  let b' := k.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)
  let c' := k.app (op ⦋0⦌) z
  let : ((N).obj (realizationSingularCategory B)).Quasicategory := topologicalNerve_quasicategory _
  let eqA : ((N).map F).app (op ⦋0⦌) a = a' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (realizationSingularNerveUnit_naturality f) _) x).symm
  let eqB : ((N).map F).app (op ⦋0⦌) b = b' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (realizationSingularNerveUnit_naturality f) _) y).symm
  let Cmp {T : SSet.{v}} (u v : ((N).obj (realizationSingularCategory T)) _⦋0⦌) :=
    coherentNerveRightMappingToHom u v
  let m := homMap F
    ((coherentNerveVertexEquiv_naturality F a).symm.trans (congrArg _ eqA))
    ((coherentNerveVertexEquiv_naturality F b).symm.trans (congrArg _ eqB))
  let q := enrichedHomPostcompose (coherentNerveVertexEquiv _ a') (coherentNerveEdgePoint (e.map k))
  change IsIso ((Q).map (m ≫ q))
  let d := RMMap k (f.app (op ⦋0⦌) x) z
  let c := rightMappingSpacePostcompose a' (e.map k)
  let l := RMMap f x y ≫ rightMappingSpacePostcompose (f.app (op ⦋0⦌) x) e
  have hk : (Q).map l ≫ (Q).map d = (Q).map (RMMap (f ≫ k) x y) ≫ (Q).map c := by
    have hn : (Q).map (RMMap k (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) ≫ (Q).map c =
        (Q).map (rightMappingSpacePostcompose (f.app (op ⦋0⦌) x) e) ≫ (Q).map d :=
      geometric_postcompose_naturality k _ e
    rw [show l = _ from rfl, Functor.map_comp, Category.assoc, ← hn, ← Category.assoc,
      ← Functor.map_comp, ← rightMappingSpaceMap_comp]
  have hT : ∀ (T : SSet.{v}) (u v : ((N).obj (realizationSingularCategory T)) _⦋0⦌),
      IsIso (Cmp u v) := by
    intro T u v
    let : (coherentNerveVertexEquiv _ u ⟶[SSet.{v}] coherentNerveVertexEquiv _ v).KanComplex :=
      realizationSingularCategory_kanComplex T _ _
    exact isIso_coherentNerveRightMappingToHom _ _
  let := hT A a b
  let := hT B a' c'
  let := isIso_realizationNerve_mapping (A := A) x y
  let := isIso_realizationNerve_mapping (A := B) (f.app (op ⦋0⦌) x) z
  have hcalc : (Q).map (RMMap (f ≫ k) x y) ≫ (Q).map c ≫ Cmp a' c' =
      (Q).map (RMMap j x y) ≫ Cmp a b ≫ (Q).map (m ≫ q) := by
    have hnat : f ≫ k = j ≫ (N).map F := realizationSingularNerveUnit_naturality f
    have hm {g l : A ⟶ (N).obj (realizationSingularCategory B)} (hgl : g = l) :
        RMMap g x y = RMMap l x y ≫ eqToHom (by rw [hgl]) := by
      subst l
      simp
    rw [hm hnat, rightMappingSpaceMap_comp, Functor.map_comp, Functor.map_comp,
      eqToHom_map]
    simp only [Category.assoc]
    congr 1
    have hh : ∀ {i j : ((N).obj (realizationSingularCategory B)) _⦋0⦌}
        (hi : ((N).map F).app (op ⦋0⦌) a = i) (hj : ((N).map F).app (op ⦋0⦌) b = j)
        (d : Edge j c'),
        (Q).map (RMMap ((N).map F) a b) ≫
          eqToHom (congrArg (Q).obj (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace hi hj)) ≫
          (Q).map (rightMappingSpacePostcompose i d) ≫ Cmp i c' =
        Cmp a b ≫ (Q).map ((homMap F
          ((coherentNerveVertexEquiv_naturality F a).symm.trans (congrArg _ hi))
          ((coherentNerveVertexEquiv_naturality F b).symm.trans (congrArg _ hj))) ≫
          enrichedHomPostcompose (coherentNerveVertexEquiv _ i) (coherentNerveEdgePoint d)) := by
      intro i j hi hj d
      subst i j
      simp only [eqToHom_refl, Category.id_comp]
      rw [show Cmp _ _ = coherentNerveRightMappingToHom _ _ from rfl,
        coherentNerveRightMappingToHom_postcompose, ← Category.assoc,
        coherentNerveRightMappingToHom_naturality, Category.assoc, Functor.map_comp]
    exact hh eqA eqB (e.map k)
  let : IsIso ((Q).map (RMMap j x y)) := isIso_realizationNerve_mapping (A := A) x y
  let : IsIso ((Q).map d) := isIso_realizationNerve_mapping (A := B) (f.app (op ⦋0⦌) x) z
  have hc : IsIso (((Q).map l ≫ (Q).map d) ≫ Cmp a' c') :=
    IsIso.comp_isIso' (IsIso.comp_isIso' h inferInstance) inferInstance
  rwa [hk, Category.assoc, hcalc, isIso_comp_left_iff, isIso_comp_left_iff] at hc


private theorem homEdge_liftedHomotopy_edge {T : SSet.{v}} {Y : SSet.{v + 1}}
    (h : (SSet.uliftFunctor.{v + 1, v}).obj (T ⊗ Δ[1]) ⟶ Y)
    {a b : (SSet.uliftFunctor.{v + 1, v}).obj T ⟶ Y}
    (h₀ : (SSet.uliftFunctor.{v + 1, v}).map (coherentCylinderEndpoint T 0) ≫ h = a)
    (h₁ : (SSet.uliftFunctor.{v + 1, v}).map (coherentCylinderEndpoint T 1) ≫ h = b)
    (k : T _⦋0⦌) :
    (SliceClassification.homEdge (liftedHomotopy h h₀ h₁) (ULift.up k)).edge =
      h.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _)))) := by
  have hh := SliceClassification.homEdge_yoneda (liftedHomotopy h h₀ h₁) (ULift.up k)
  apply_fun (SSet.yonedaEquiv : ((Δ[1] : SSet.{v + 1}) ⟶ Y) ≃ _) at hh
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at hh
  exact hh

private theorem printedAction_postcompose_isIso {A B T : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] (f : A ⟶ B) (p : T ⟶ A.op) (q : T ⟶ A) (k : T _⦋0⦌)
    {z : B _⦋0⦌} (e : Edge (f.app (op ⦋0⦌) (q.app (op ⦋0⦌) k)) z)
    (h : IsIso ((Q).map (RMMap f (opObjEquiv (p.app (op ⦋0⦌) k)) (q.app (op ⦋0⦌) k) ≫
      rightMappingSpacePostcompose (f.app (op ⦋0⦌) (opObjEquiv (p.app (op ⦋0⦌) k))) e)))
    {s t u : spaces.{v} _⦋0⦌} (a : Edge s t) (b : Edge t u)
    (ha : a.edge = (SliceClassification.homEdge (printedMappingAction f p q) (ULift.up k)).edge)
    (hb : b.edge = (mappingSpaceDiagram
      (SSet.const (opObjEquiv.symm (f.app (op ⦋0⦌) (opObjEquiv (p.app (op ⦋0⦌) k)))))
      (SSet.yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})))) ) : IsIso (homMk a ≫ homMk b) := by
  let x := opObjEquiv (p.app (op ⦋0⦌) k)
  let y := q.app (op ⦋0⦌) k
  let j := realizationSingularNerveUnit A
  let j' := realizationSingularNerveUnit B
  let F := realizationSingularFunctor f
  let x₁ := j.app (op ⦋0⦌) x
  let y₁ := j.app (op ⦋0⦌) y
  let x₂ := j'.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)
  let y₂ := j'.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)
  let z₂ := j'.app (op ⦋0⦌) z
  let vA := coherentNerveVertexEquiv (realizationSingularCategory A)
  let vB := coherentNerveVertexEquiv (realizationSingularCategory B)
  let eqA : ((N).map F).app (op ⦋0⦌) x₁ = x₂ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (realizationSingularNerveUnit_naturality f) _) x).symm
  let eqB : ((N).map F).app (op ⦋0⦌) y₁ = y₂ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (realizationSingularNerveUnit_naturality f) _) y).symm
  let hx : F.obj (vA x₁) = vB x₂ :=
    (coherentNerveVertexEquiv_naturality F x₁).symm.trans (congrArg _ eqA)
  let hy : F.obj (vA y₁) = vB y₂ :=
    (coherentNerveVertexEquiv_naturality F y₁).symm.trans (congrArg _ eqB)
  let E := markedNerveEdge (e.map j')
  let m₁ : (⟨vA x₁ ⟶[SSet.{v}] vA y₁, realizationSingularCategory_kanComplex A _ _⟩ : KanCat.{v}) ⟶
      ⟨vB x₂ ⟶[SSet.{v}] vB y₂, realizationSingularCategory_kanComplex B _ _⟩ :=
    ObjectProperty.homMk (homMap F hx hy)
  let m₂ : (⟨vB x₂ ⟶[SSet.{v}] vB y₂, realizationSingularCategory_kanComplex B _ _⟩ : KanCat.{v}) ⟶
      ⟨vB x₂ ⟶[SSet.{v}] vB z₂, realizationSingularCategory_kanComplex B _ _⟩ :=
    ObjectProperty.homMk (enrichedHomPostcompose (vB x₂) (coherentNerveEdgePoint (e.map j')))
  refine isIso_homMk_comp_of_edge_eq a b (spacesEdgeOfHom m₁) (spacesEdgeOfHom m₂) ?_ ?_ ?_
  · rw [ha, printedMappingAction, homEdge_liftedHomotopy_edge]
    refine (nerveHomTransformation_edge _ _ _ _ _ k (vA x₁) (vA y₁) ?_ ?_).trans ?_
    · have hx' : vA x₁ = printedYonedaObject x := printedYonedaObject_unit x
      rw [hx']
      exact (congrArg ((oppositeNerveUnit A).app (op ⦋0⦌))
        (Equiv.symm_apply_apply opObjEquiv (p.app (op ⦋0⦌) k)).symm).trans (oppositeNerveUnit_vertex x)
    · exact (vA.symm_apply_apply y₁).symm
    · exact spacesEdgeOfHom_homMap _ _ _ _ _
  · rw [hb, mappingSpaceDiagram, SSet.const_comp]
    have hv : (oppositeNerveUnit B).app (op ⦋0⦌) (opObjEquiv.symm (f.app (op ⦋0⦌) x)) =
        (coherentNerveVertexEquiv _).symm (op (vB x₂)) := by
      rw [show vB x₂ = printedYonedaObject (f.app (op ⦋0⦌) x) from printedYonedaObject_unit _]
      exact oppositeNerveUnit_vertex _
    rw [hv]
    have he : E.val = SSet.yonedaEquiv.symm e.edge ≫ j' := by
      change SSet.yonedaEquiv.symm (e.map j').edge = _
      exact (SSet.yonedaEquiv_symm_comp e.edge j').symm
    rw [← he]
    exact nerveHomDiagram_edge_postcompose (realizationSingularCategory_kanComplex B)
      (a := vB x₂) E (coherentNerveEdgePoint (e.map j')) (Equiv.apply_symm_apply _ _).symm
  · rw [← homMk_spacesEdgeOfHom_comp]
    exact isIso_homMk_spacesEdgeOfHom _ (hasHomotopyInverse_of_isIso_map _
      (isIso_printedMap_postcompose f x y e h))

end PrintedPairing

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev stageOp :=
  fst (BoundedMappingIndex J X) spaces.{u} ≫ opFunctor.map (boundedToSpaces J X)

private abbrev constantStageOp :=
  fst (BoundedMappingIndex J X) spaces.{u} ≫ opFunctor.map (boundedToSpaces J X ≫ testPresheaf C)

private theorem boundedMappingDiagram_uncurry {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) :
    uncurry (boundedMappingDiagram J X) =
      smallMappingDiagram isLocallySmallQuasicategory_spaces (stageOp J X)
        (snd (BoundedMappingIndex J X) spaces.{u}) := by
  let I := BoundedMappingIndex J X
  let S := spaces.{u}
  let e : S ⟶ S.op.op := (opFunctorCompOpFunctorIso.app S).inv
  let f := opFunctor.map (boundedToSpaces J X)
  let q := snd I S ≫ e
  let p := fst I S ≫ f
  let j := locallySmallYonedaEmbedding S.op ToposShape.spacesOp_locallySmall
  rw [boundedMappingDiagram, transposeFamily, uncurry_curry, boundedCorepresentables,
    spacesCorepresentableFamily, ToposShape.spacesCorepresentableFamily, ← Category.assoc,
    uncurry_pre_app, uncurry_natural_left]
  have he : (β_ I S).hom ≫ e ▷ I ≫ S.op.op ◁ f = lift q p := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [q]
    · simp [p]
  change (β_ I S).hom ≫ e ▷ I ≫ S.op.op ◁ f ≫ uncurry j =
    lift q (p ≫ j) ≫ uncurry (𝟙 ((ihom S.op.op).obj S))
  rw [← Category.assoc, ← Category.assoc, Category.assoc ((β_ I S).hom) (e ▷ I), he]
  exact (lift_uncurry q p j).symm

private abbrev testInOppositePresheaves :=
  coefficient J X ≫ (opFunctorCompOpFunctorIso.app (presheaves (nerve C))).inv

private abbrev printedStage := mappingSpaceDiagram (testInOppositePresheaves J X) (constantStageOp J X)
private abbrev printedBounded :=
  mappingSpaceDiagram (snd (BoundedMappingIndex J X) spaces.{u} ≫
    (opFunctorCompOpFunctorIso.app spaces.{u}).inv) (stageOp J X)

private def printedBoundedConstantAction : SSet.Homotopy (printedBounded J X) (printedStage J X) := by
  let t := snd (BoundedMappingIndex J X) spaces.{u}
  let eS := (opFunctorCompOpFunctorIso.app spaces.{u}).inv
  let G := testPresheaf C
  have ht : (t ≫ eS) ≫ opFunctor.map (opFunctor.map G) = testInOppositePresheaves J X := by
    rw [Category.assoc, testInOppositePresheaves, coefficient, Category.assoc]
    exact congrArg (t ≫ ·) (opFunctorCompOpFunctorIso.inv.naturality G).symm
  have hp : stageOp J X ≫ opFunctor.map G = constantStageOp J X := by
    rw [stageOp, constantStageOp, Functor.map_comp, Category.assoc]
  let H := printedMappingAction (opFunctor.map G) (t ≫ eS) (stageOp J X)
  exact simplicialHomotopyOfCylinder H.h H.h₀ (H.h₁.trans (congrArg₂ mappingSpaceDiagram ht hp))

private def changeSource {T Y : SSet.{u + 2}} {p q r : T ⟶ Y} (e : p = q)
    (H : SSet.Homotopy p r) : SSet.Homotopy q r :=
  e ▸ H

private abbrev boundedPrintedSourceIdentification :
    UL.map (smallMappingDiagram isLocallySmallQuasicategory_spaces (stageOp J X)
      (snd (BoundedMappingIndex J X) spaces.{u})) ≫ spacesValueUniverseLift.{u} =
    UL.map (uncurry (boundedMappingDiagram J X)) ≫ spacesValueUniverseLift.{u} :=
  congrArg (fun t ↦ UL.map t ≫ spacesValueUniverseLift.{u}) (boundedMappingDiagram_uncurry J X).symm

private def printedSourceComparison :
    SSet.Homotopy (UL.map (uncurry (boundedMappingDiagram J X)) ≫ spacesValueUniverseLift.{u})
      (printedBounded J X) :=
  changeSource (boundedPrintedSourceIdentification J X)
    (restrictPairingComparison isLocallySmallQuasicategory_spaces (stageOp J X)
      (snd (BoundedMappingIndex J X) spaces.{u}))

private abbrev printedIntrinsic := mappingSpaceDiagram (testInOppositePresheaves J X) (projection J X)

private def printedCompletedCylinder := mappingSpaceDiagram
  (fst (testIndex J X) (Δ[1] : SSet.{u + 1}) ≫ testInOppositePresheaves J X)
  (fst (BoundedMappingIndex J X) spaces.{u} ▷ _ ≫
    oppositeReversedCylinder (boundedCompletedColimitHomotopy J X).h)

private def printedCompletedPrecomposition :
    SSet.Homotopy (printedStage J X) (printedIntrinsic J X) := by
  refine liftedHomotopy (printedCompletedCylinder J X) ?_ ?_
  · rw [printedCompletedCylinder, map_mappingSpaceDiagram]
    apply congrArg₂ mappingSpaceDiagram
    · rw [coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    · rw [reassoc_of% endpoint_whisker (fst (BoundedMappingIndex J X) spaces.{u}) 0,
        oppositeReversedCylinder_zero]
      exact congrArg (fun f ↦ fst (BoundedMappingIndex J X) spaces.{u} ≫ opFunctor.map f)
        (boundedCompletedColimitHomotopy J X).h₁
  · rw [printedCompletedCylinder, map_mappingSpaceDiagram]
    apply congrArg₂ mappingSpaceDiagram
    · rw [coherentCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    · rw [reassoc_of% endpoint_whisker (fst (BoundedMappingIndex J X) spaces.{u}) 1,
        oppositeReversedCylinder_one]
      exact congrArg (fun f ↦ fst (BoundedMappingIndex J X) spaces.{u} ≫ opFunctor.map f)
        (boundedCompletedColimitHomotopy J X).h₀

private theorem printedCompletedPrecomposition_edge (k : (testIndex J X) _⦋0⦌) :
    (homEdge (printedCompletedPrecomposition J X) (ULift.up k)).edge =
      (mappingSpaceDiagram
        (SSet.const ((testInOppositePresheaves J X).app (op ⦋0⦌) k))
        (opEdgeMap (SSet.yonedaEquiv.symm (homEdge (boundedCompletedColimitHomotopy J X)
          (opObjEquiv k.1)).edge))).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) := by
  rw [printedCompletedPrecomposition, homEdge_liftedHomotopy_edge]
  let r : (Δ[1] : SSet.{u + 1}) ⟶ testIndex J X ⊗ Δ[1] := lift (SSet.const k) (𝟙 _)
  let H := boundedCompletedColimitHomotopy J X
  let p := fst (BoundedMappingIndex J X) spaces.{u}
  let a := fst (testIndex J X) (Δ[1] : SSet.{u + 1}) ≫ testInOppositePresheaves J X
  let b := p ▷ (Δ[1] : SSet.{u + 1}) ≫ oppositeReversedCylinder H.h
  have ha : r ≫ a = SSet.const ((testInOppositePresheaves J X).app (op ⦋0⦌) k) := by
    rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
  have hb : r ≫ b = opEdgeMap (SSet.yonedaEquiv.symm (homEdge H (opObjEquiv k.1)).edge) := by
    rw [homEdge_yoneda, ← oppositeReversedCylinder_edge, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rfl
  have hh := (map_mappingSpaceDiagram r a b).trans (congrArg₂ mappingSpaceDiagram ha hb)
  exact congrArg (fun f ↦ f.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _)))) hh

private theorem printedBoundedComposite_isIso
    (k : (testIndex J X) _⦋0⦌) :
    IsIso (homMk (homEdge (printedBoundedConstantAction J X) (ULift.up k)) ≫
      homMk (homEdge (printedCompletedPrecomposition J X) (ULift.up k))) := by
  let t := snd (BoundedMappingIndex J X) spaces.{u}
  let eS := (opFunctorCompOpFunctorIso.app spaces.{u}).inv
  let f := opFunctor.map (testPresheaf C)
  let e := opEdge (homEdge (boundedCompletedColimitHomotopy J X) (opObjEquiv k.1))
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  have hQ : IsIso (toSimplicialGeometricHomotopyCategory.map
      (pointwiseUnitComparison (testPresheaf C) (homEdge (boundedCompletedColimitHomotopy J X)
        (opObjEquiv k.1)) k.2)) :=
    Localization.inverts _ simplicialGeometricWeakEquivalences _
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
        (boundedCompletedLeg_isPointwiseUnit J X (opObjEquiv k.1) k.2))
  refine printedAction_postcompose_isIso f (t ≫ eS) (stageOp J X) k e ?_ _ _ ?_ ?_
  · exact hQ
  · apply SSet.yonedaEquiv.symm.injective
    simp only [homEdge_yoneda]
    rfl
  · rw [printedCompletedPrecomposition_edge]
    rfl


private theorem changeSource_isIso {T Y : SSet.{u + 2}} {p q r : T ⟶ Y} (e : p = q)
    (H : SSet.Homotopy p r) (k : T _⦋0⦌) (h : IsIso (homMk (homEdge H k))) :
    IsIso (homMk (homEdge (changeSource e H) k)) := by
  subst q
  exact h

private theorem printedSourceComparison_isIso (k : (UL.obj (testIndex J X)) _⦋0⦌) :
    IsIso (homMk (homEdge (printedSourceComparison J X) k)) :=
  changeSource_isIso (boundedPrintedSourceIdentification J X) _ k
    (restrictPairingComparison_isIso isLocallySmallQuasicategory_spaces (stageOp J X)
      (snd (BoundedMappingIndex J X) spaces.{u}) k)

private abbrev printedTargetComparison :=
  restrictPairingComparison (locallySmallPresheaves C) (projection J X) (coefficient J X)

private theorem printedTargetComparison_class_isIso :
    IsIso (natTransHom (printedTargetComparison J X)) :=
  (natTransHom_isIso_iff _).2 (restrictPairingComparison_isIso _ _ _)

private def printedTargetComparisonInverse :
    SSet.Homotopy (printedIntrinsic J X)
      (UL.map (smallIntrinsicSource J X) ≫ spacesValueUniverseLift.{u}) :=
  invertMappingClass (printedTargetComparison J X) (printedTargetComparison_class_isIso J X)

private theorem printedTargetComparisonInverse_isIso (k : (UL.obj (testIndex J X)) _⦋0⦌) :
    IsIso (homMk (homEdge (printedTargetComparisonInverse J X) k)) := by
  let := printedTargetComparison_class_isIso J X
  apply (natTransHom_isIso_iff _).1 ?_ k
  rw [printedTargetComparisonInverse, invertMappingClass_class]
  infer_instance

private def liftedBoundedSourceTransport :
    SSet.Homotopy (UL.map (uncurry (boundedMappingDiagram J X)) ≫ spacesValueUniverseLift.{u})
      (UL.map (smallIntrinsicSource J X) ≫ spacesValueUniverseLift.{u}) :=
  let H := composeMappingClasses (printedBoundedConstantAction J X) (printedCompletedPrecomposition J X)
  let H' := composeMappingClasses (printedSourceComparison J X) H
  composeMappingClasses H' (printedTargetComparisonInverse J X)

private theorem liftedBoundedSourceTransport_isIso
    (k : (UL.obj (testIndex J X)) _⦋0⦌) :
    IsIso (homMk (homEdge (liftedBoundedSourceTransport J X) k)) := by
  obtain ⟨k, rfl⟩ := ULift.up_surjective k
  unfold liftedBoundedSourceTransport
  rw [← composeMappingClasses_component, ← composeMappingClasses_component,
    ← composeMappingClasses_component]
  exact IsIso.comp_isIso'
    (IsIso.comp_isIso' (printedSourceComparison_isIso J X _) (printedBoundedComposite_isIso J X _))
    (printedTargetComparisonInverse_isIso J X _)

/-- The native bounded transport obtained by applying the constant functor on
the printed Hom, precomposing by the actual completed-colimit cylinder, and
descending this composite to the original small endpoints. -/
public def boundedSourceTransportViaPrintedPairing :
    SSet.Homotopy (uncurry (boundedMappingDiagram J X)) (smallIntrinsicSource J X) :=
  lowerMappingTransformation (liftedBoundedSourceTransport J X)

/-- The actual source transport has invertible components on the whole product of
the bounded index and test spaces. -/
public theorem boundedSourceTransportViaPrintedPairing_isIso_actual
    (k : (BoundedMappingIndex J X ⊗ spaces.{u}) _⦋0⦌) :
    IsIso (homMk (homEdge (boundedSourceTransportViaPrintedPairing J X) k)) :=
  lowerMappingTransformation_isIso _ (liftedBoundedSourceTransport_isIso J X) k

/-- The source map in the homotopy category of diagrams on the whole
product is the class of the actual printed-pairing transport. -/
public def boundedSourceTransportIso :
    functorHomotopyObj (uncurry (boundedMappingDiagram J X)) ≅
      functorHomotopyObj (smallIntrinsicSource J X) :=
  let H := boundedSourceTransportViaPrintedPairing J X
  letI := (natTransHom_isIso_iff H).2 (boundedSourceTransportViaPrintedPairing_isIso_actual J X)
  asIso (natTransHom H)

@[simp] public theorem boundedSourceTransportIso_hom :
    (boundedSourceTransportIso J X).hom =
      natTransHom (boundedSourceTransportViaPrintedPairing J X) := by
  unfold boundedSourceTransportIso
  rfl

/-- The original bounded opposite index with the test variable fixed at a Kan complex. -/
public def boundedSourceTestSlice (K : KanCat.{u}) :
    BoundedMappingIndex J X ⟶ BoundedMappingIndex J X ⊗ spaces.{u} :=
  lift (𝟙 _) (SSet.const (spaces.ofKan K))

/-- At a fixed test space the isomorphism is represented by the restriction
of the actual source transport to the whole bounded opposite index. -/
public def fixedBoundedSourceTransportIso (K : KanCat.{u}) :
    functorHomotopyObj (boundedSourceTestSlice J X K ≫ uncurry (boundedMappingDiagram J X)) ≅
      functorHomotopyObj (boundedSourceTestSlice J X K ≫ smallIntrinsicSource J X) :=
  let H := homotopyPrecomp (boundedSourceTestSlice J X K) (boundedSourceTransportViaPrintedPairing J X)
  letI := (natTransHom_isIso_iff H).2 fun k ↦ by
    rw [homEdge_homotopyPrecomp]
    exact boundedSourceTransportViaPrintedPairing_isIso_actual J X _
  asIso (natTransHom H)

@[simp] public theorem fixedBoundedSourceTransportIso_hom (K : KanCat.{u}) :
    (fixedBoundedSourceTransportIso J X K).hom =
      natTransHom (homotopyPrecomp (boundedSourceTestSlice J X K)
        (boundedSourceTransportViaPrintedPairing J X)) := by
  unfold fixedBoundedSourceTransportIso
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality
