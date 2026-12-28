module

public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter7.BoundedHypercoverReflectorFinality
public import HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusSheaf
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import HigherToposTheory.Chapter7.ConnectedPointedObjects
import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.PresheafHomotopyDimension

/-!
# The augmentation on the bounded hypercover diagram

[Hoyois, *Higher Galois Theory*, Proposition 5.1](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13)
uses the augmentation to the original representable. Its opposite acts on the bounded
hypercover variable of the locally small mapping diagram. The other variable is the
actual named localized coefficient on all test spaces.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping FilteredDiagonalBaseChange
open HypercoverFiniteRefinement
open PresheafToposProducts PresheafToposCotensors SliceClassification

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

local notation "Sheaves" J => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hypersheaves" J => SSet.Subcomplex.toSSet (hypercompletion (Sheaves J))

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C}
  (hX : IsTerminal X)

/-- The original representable in the contravariant presheaf variable. -/
public abbrev boundedAugmentationBaseOp (X : C) : (presheaves (nerve C)).op _⦋0⦌ :=
  opObjEquiv.symm (printedYonedaVertex (nerveEquiv.symm X))

private theorem isInitial_constantDiagram {I D : SSet.{u}} [D.Quasicategory]
    {x : D _⦋0⦌} (hx : IsInitial D x) :
    IsInitial ((ihom I).obj D) (functionSpaceVertexEquiv I D (SSet.const x)) := by
  apply isInitial_functor_of_pointwise
  intro i
  rw [evalAtVertex_app_functionSpaceVertexEquiv]
  simpa using hx

private def homotopyFromInitial {I D : SSet.{u}} [D.Quasicategory]
    {x : D _⦋0⦌} (hx : IsInitial D x) (F : I ⟶ D) :
    SSet.Homotopy (SSet.const x) F := by
  letI : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  let hi := isInitial_constantDiagram (I := I) hx
  let ht := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory.some
  exact functorSimplicialSetEdgeEquiv _ _
    (exists_edge_of_homotopyCategory_hom (ht.to (HomotopyCategory.mk
      (functionSpaceVertexEquiv I D F)))).choose

include hX in
private theorem boundedAugmentationBaseOp_isInitial : IsInitial (presheaves (nerve C)).op
    (boundedAugmentationBaseOp X) := by
  have hn : IsFinal (nerve C) (nerveEquiv.symm X : (nerve C) _⦋0⦌) :=
    (isFinal_nerve_iff_nonempty_isTerminal X).2 ⟨hX⟩
  exact (isFinal_iff_isInitial_op _).1 (isFinal_printedYonedaVertex hn)

/-- A coherent augmentation to the original representable. Its opposite is chosen from the
initial constant diagram, since the base is terminal. -/
public def boundedPresheafAugmentation :
    SSet.Homotopy (SSet.const (boundedAugmentationBaseOp X))
      (boundedPresheafProjectionOp J X) :=
  letI : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  homotopyFromInitial (boundedAugmentationBaseOp_isInitial hX) (boundedPresheafProjectionOp J X)

/-- Any presentation of the augmentation with these endpoints has the same class
on the whole bounded index. -/
public theorem boundedPresheafAugmentation_unique
    (H : SSet.Homotopy (SSet.const (boundedAugmentationBaseOp X))
      (boundedPresheafProjectionOp J X)) :
    HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) =
      HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv _ _).symm
        (boundedPresheafAugmentation J hX)) := by
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  let : ((ihom (BoundedMappingIndex J X)).obj (presheaves (nerve C)).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let hi := isInitial_constantDiagram (I := BoundedMappingIndex J X) (boundedAugmentationBaseOp_isInitial hX)
  exact ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory.some.hom_ext _ _

/-- The opposite projection at each vertex is the completed presheaf of the original
strict stage. -/
public theorem boundedPresheafProjectionOp_vertex (i : (BoundedMappingIndex J X) _⦋0⦌) :
    (boundedPresheafProjectionOp J X).app (op ⦋0⦌) i = opObjEquiv.symm
      (completedHypercoverPresheaf (originalStage J X (opObjEquiv i)).obj.left) := by
  exact congrArg opObjEquiv.symm (boundedCompletedPresheafProjection_vertex J X (opObjEquiv i))

/-- At an original bounded vertex the coherent augmentation is the opposite of the
completed strict augmentation after passage from the printed Yoneda model of the base
to the completed representable. The final equality transports along the actual projection chart. -/
public theorem boundedPresheafAugmentation_component (i : (BoundedMappingIndex J X) _⦋0⦌) :
    ∃ c : HomotopyCategory.mk
        ((SSet.const (X := BoundedMappingIndex J X) (boundedAugmentationBaseOp X)).app (op ⦋0⦌) i) ⟶
        HomotopyCategory.mk (opObjEquiv.symm (completedHypercoverPresheaf (representableSSet X))),
      homMk (homEdge (boundedPresheafAugmentation J hX) i) =
        c ≫ homMk (opEdge (completedHypercoverAugmentation
          (originalStage J X (opObjEquiv i)).obj.hom)) ≫
          eqToHom (congrArg HomotopyCategory.mk (boundedPresheafProjectionOp_vertex J i).symm) := by
  let : (presheaves (nerve C)).op.Quasicategory := quasicategory_op
  have hi : IsInitial (presheaves (nerve C)).op
      ((SSet.const (X := BoundedMappingIndex J X) (boundedAugmentationBaseOp X)).app (op ⦋0⦌) i) := by
    rw [const_app_zero_apply]
    exact boundedAugmentationBaseOp_isInitial hX
  let h := ((SimplicialMap.isHInitial_iff_isInitial _).2 hi).isInitial_homotopyCategory.some
  exact ⟨h.to _, h.hom_ext _ _⟩

variable (a : presheaves (nerve C) ⟶ (Sheaves J)) (L : (Sheaves J) ⟶ (Hypersheaves J))

private abbrev localizedTest :=
  coefficient J X ≫ a ≫ L ≫ (hypercompletion (Sheaves J)).ι ≫
    (SiteSheaves.sheavesOnSite (nerveTopology J)).ι

/-- The constant-in-hypercovers end of the augmentation, expressed by the intrinsic Hom from
the original representable into the named localized coefficient. -/
public def intrinsicAugmentationSource : (BoundedMappingIndex J X ⊗ spaces.{u}) ⟶ spaces.{u} :=
  smallMappingDiagram (locallySmallPresheaves C)
    (SSet.const (boundedAugmentationBaseOp X)) (localizedTest J (X := X) a L)

/-- Apply the same small Yoneda pairing to the augmentation in the contravariant variable.
Both variables are maps on the entire product, so this also transports mixed simplices. -/
public def intrinsicAugmentationCylinder : (BoundedMappingIndex J X ⊗ spaces.{u}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  smallMappingDiagram (locallySmallPresheaves C)
    (fst (BoundedMappingIndex J X) spaces.{u} ▷ _ ≫
      (boundedPresheafAugmentation J hX).h)
    (fst ((BoundedMappingIndex J X ⊗ spaces.{u})) _ ≫ localizedTest J (X := X) a L)

public theorem intrinsicAugmentationCylinder_source :
    SSet.ι₀ ≫ intrinsicAugmentationCylinder J hX a L = intrinsicAugmentationSource J (X := X) a L := by
  rw [intrinsicAugmentationCylinder, smallMappingDiagram_pre, SSet.ι₀_comp_assoc,
    (boundedPresheafAugmentation J hX).h₀, SSet.ι₀, CartesianMonoidalCategory.lift_fst_assoc,
    SSet.comp_const, Category.id_comp]
  rfl

public theorem intrinsicAugmentationCylinder_target :
    SSet.ι₁ ≫ intrinsicAugmentationCylinder J hX a L = smallIntrinsicLocalized J X a L := by
  rw [intrinsicAugmentationCylinder, smallMappingDiagram_pre, SSet.ι₁_comp_assoc,
    (boundedPresheafAugmentation J hX).h₁]
  simp only [SSet.ι₁, CartesianMonoidalCategory.lift_fst_assoc]
  rfl

/-- The full coherent augmentation into the named localized coefficient. -/
public def intrinsicAugmentation :
    SSet.Homotopy (intrinsicAugmentationSource J (X := X) a L) (smallIntrinsicLocalized J X a L) :=
  simplicialHomotopyOfCylinder (intrinsicAugmentationCylinder J hX a L)
    (intrinsicAugmentationCylinder_source J hX a L) (intrinsicAugmentationCylinder_target J hX a L)

private theorem smallMappingDiagram_valueLift {D T : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (p : T ⟶ D.op) (q : T ⟶ D) :
    AreHomotopic
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (smallMappingDiagram hD p q) ≫
        spacesValueUniverseLift.{u})
      (mappingSpaceDiagram (q ≫ (opFunctorCompOpFunctorIso.app D).inv) p) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : D.op.Quasicategory := quasicategory_op
  let j := locallySmallYonedaEmbedding D.op (oppositeLocallySmall hD)
  let q' := q ≫ (opFunctorCompOpFunctorIso.app D).inv
  have hj : IsLocallySmallYonedaEmbedding D.op j :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D.op (oppositeLocallySmall hD)
  let E := (ihom D.op.op).obj spaces.{u}
  let r := U.map (lift q' p) ≫ inv (Functor.LaxMonoidal.μ U D.op.op D.op)
  have hr : r ≫ Functor.LaxMonoidal.μ U D.op.op D.op = U.map (lift q' p) := by
    simp [r]
  have hp :
      U.map (lift q' (p ≫ j) ≫ uncurry (𝟙 E)) ≫ spacesValueUniverseLift.{u} =
        r ≫ uncurry (U.map j ≫ presheavesValueLift D.op) := by
    unfold presheavesValueLift
    erw [← Category.assoc (U.map j), uncurry_natural_right,
      uncurry_map_simplicialULiftExpComparison]
    simp only [Category.assoc]
    erw [reassoc_of% hr, ← Functor.map_comp_assoc]
  change AreHomotopic (U.map (lift q' (p ≫ j) ≫ uncurry (𝟙 E)) ≫ spacesValueUniverseLift.{u}) _
  rw [hp]
  have hc := areHomotopic_uncurry (show AreHomotopic _ _ from hj)
  refine (hc.comp_left r).trans ?_
  have he : r ≫ uncurry (printedYonedaEmbedding D.op) = mappingSpaceDiagram q' p := by
    unfold printedYonedaEmbedding
    rw [uncurry_curry, ← Category.assoc, hr, printedYonedaMap_eq_mappingSpaceDiagram,
      map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst]
    erw [CartesianMonoidalCategory.lift_snd]
  rw [he]
  exact AreHomotopic.refl _

private theorem constantSmallMapping_corep {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (x : D _⦋0⦌) :
    IsCorepresentedInSmallSpaces x
      (smallMappingDiagram hD (SSet.const (opObjEquiv.symm x)) (𝟙 D)) := by
  have h := smallMappingDiagram_valueLift hD (SSet.const (opObjEquiv.symm x)) (𝟙 D)
  have he : printedCovariantYonedaRestriction x =
      mappingSpaceDiagram ((𝟙 D) ≫ (opFunctorCompOpFunctorIso.app D).inv)
        (SSet.const (opObjEquiv.symm x)) := by
    rw [printedCovariantYonedaRestriction, printedYonedaMap_eq_mappingSpaceDiagram,
      map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    erw [CartesianMonoidalCategory.lift_snd]
  unfold IsCorepresentedInSmallSpaces
  rw [he]
  exact h

private theorem smallMapping_at_representable {C : SSet.{u}} (c : C _⦋0⦌) :
    AreHomotopic
      (smallMappingDiagram (isLocallySmallQuasicategory_printedPresheaves C)
        (SSet.const (opObjEquiv.symm (printedYonedaVertex c))) (𝟙 (presheaves C)))
      (evalAtFinal C c spaces.{u}) := by
  apply areHomotopic_of_uliftFunctor_map
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  apply ColimitCompletion.areHomotopic_of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
  exact (constantSmallMapping_corep (isLocallySmallQuasicategory_printedPresheaves C)
    (printedYonedaVertex c)).trans (isCorepresentedInSmallSpaces_evalAtVertex c).symm

variable (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

/-- The named global sections of the localized test, pulled back to the bounded product. -/
public abbrev boundedAugmentationSource : BoundedMappingIndex J X ⊗ spaces.{u} ⟶ spaces.{u} :=
  let π := namedGlobalSections J hX a L ha hL haLex hLLex
  uncurry ((π.inverseImage ≫ π.pushforward) ≫
    diagonalFunctor (BoundedMappingIndex J X) spaces.{u})

/-- The augmentation goes from the named hypercomplete shape, constant in the bounded index,
to the mapping spaces into the actual localized coefficient. -/
public abbrev BoundedAugmentationTransport :=
  SSet.Homotopy
    (boundedAugmentationSource J hX a L ha hL haLex hLLex)
    (smallIntrinsicLocalized J X a L)

/-- The source diagram of the intrinsic augmentation computes native global sections of the
named coefficients coherently over the entire product. -/
public theorem intrinsicAugmentationSource_evaluation :
    AreHomotopic
      (boundedAugmentationSource J hX a L ha hL haLex hLLex)
      (intrinsicAugmentationSource J (X := X) a L) := by
  have h := ((smallMapping_at_representable (nerveEquiv.symm X : (nerve C) _⦋0⦌)).symm).comp_left
    (localizedTest J (X := X) a L)
  have hr : boundedAugmentationSource J hX a L ha hL haLex hLLex =
      localizedTest J (X := X) a L ≫ evalAtFinal (nerve C) (nerveEquiv.symm X) spaces.{u} := by
    unfold boundedAugmentationSource
    dsimp only
    rw [uncurry_natural_left, diagonalFunctor, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
    unfold localizedTest coefficient
    rw [namedShapeFunctor_eq_testPresheaf]
    simp only [Category.assoc]
  rw [hr]
  rw [smallMappingDiagram_pre, SSet.comp_const, Category.comp_id] at h
  exact h

private theorem exists_pointwiseIsoHomotopy {I D : SSet.{u}} [D.Quasicategory]
    {f g : I ⟶ D} (h : AreHomotopic f g) :
    ∃ H : SSet.Homotopy f g, ∀ i, IsIso (HomotopyCategory.homMk (homEdge H i)) := by
  let : (functorSimplicialSet I D).Quasicategory := functorSimplicialSet_quasicategory I D
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  obtain ⟨edge, he⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let H := functorSimplicialSetEdgeEquiv f g edge
  refine ⟨H, fun i ↦ ?_⟩
  have hi : IsIso ((mapHomotopyCategory (evalAtVertex i D)).map (HomotopyCategory.homMk edge)) := by
    rw [he]
    infer_instance
  rw [mapHomotopyCategory_map_homMk] at hi
  refine isIso_homMk_of_edge_eq _ _ ?_ hi
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex]
  rfl

/-- The arrow of the whole functor diagram represented by an augmentation homotopy. -/
public abbrev augmentationClass {I D : SSet.{u}} {f g : I ⟶ D} (H : SSet.Homotopy f g) :
    HomotopyCategory.mk (functionSpaceVertexEquiv I D f) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv I D g) :=
  HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv f g).symm H)

private theorem exists_augmentationComposite {I D : SSet.{u}} [D.Quasicategory]
    {f g h : I ⟶ D} (E : SSet.Homotopy f g) (A : SSet.Homotopy g h) :
    ∃ H : SSet.Homotopy f h, augmentationClass E ≫ augmentationClass A = augmentationClass H ∧
      ∀ i, HomotopyCategory.homMk (homEdge E i) ≫ HomotopyCategory.homMk (homEdge A i) =
        HomotopyCategory.homMk (homEdge H i) := by
  let : (functorSimplicialSet I D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨edge, he⟩ := exists_homMk_eq (augmentationClass E ≫ augmentationClass A)
  obtain ⟨H, rfl⟩ := (functorSimplicialSetEdgeEquiv f h).symm.surjective edge
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he.symm
  exact ⟨H, he.symm, nonempty_compStruct_homEdge t⟩

/-- The native source is identified with the intrinsic representable source and then mapped
by the augmentation on the entire bounded index times test spaces. The class equation
identifies this composite in the homotopy category of the whole product diagram. -/
private theorem exists_boundedAugmentationTransport :
    ∃ H : BoundedAugmentationTransport J hX a L ha hL haLex hLLex,
      ∃ E : SSet.Homotopy
        (boundedAugmentationSource J hX a L ha hL haLex hLLex)
        (intrinsicAugmentationSource J (X := X) a L),
        (∀ i, IsIso (HomotopyCategory.homMk (homEdge E i))) ∧
        augmentationClass E ≫ augmentationClass (intrinsicAugmentation J hX a L) =
          augmentationClass H ∧
        ∀ i, HomotopyCategory.homMk (homEdge E i) ≫
          HomotopyCategory.homMk (homEdge (intrinsicAugmentation J hX a L) i) =
            HomotopyCategory.homMk (homEdge H i) := by
  obtain ⟨E, hE⟩ := exists_pointwiseIsoHomotopy
    (intrinsicAugmentationSource_evaluation J hX a L ha hL haLex hLLex)
  obtain ⟨H, hClass, hComponent⟩ := exists_augmentationComposite E (intrinsicAugmentation J hX a L)
  exact ⟨H, E, hE, hClass, hComponent⟩

/-- The coherent augmentation on the actual bounded index and all test spaces. The comparison
with the strict colimit of each hypercover takes place after this cylinder. -/
public def boundedAugmentationTransport :
    BoundedAugmentationTransport J hX a L ha hL haLex hLLex :=
  (exists_boundedAugmentationTransport J hX a L ha hL haLex hLLex).choose

/-- The chosen arrow is the composite through the intrinsic augmentation as a morphism of
diagrams on the entire product. -/
public theorem boundedAugmentationTransport_class :
    ∃ E : SSet.Homotopy
      (boundedAugmentationSource J hX a L ha hL haLex hLLex)
      (intrinsicAugmentationSource J (X := X) a L),
      (∀ i, IsIso (homMk (homEdge E i))) ∧
      augmentationClass E ≫ augmentationClass (intrinsicAugmentation J hX a L) =
        augmentationClass (boundedAugmentationTransport J hX a L ha hL haLex hLLex) := by
  obtain ⟨E, hE, hClass, _⟩ :=
    (exists_boundedAugmentationTransport J hX a L ha hL haLex hLLex).choose_spec
  exact ⟨E, hE, hClass⟩

private theorem isEquivalenceEdge_smallMapping_of_adjoint
    {P D : SSet.{u + 1}} [P.Quasicategory] [D.Quasicategory]
    (hP : IsLocallySmallQuasicategory.{u, u + 1} P)
    {l : P ⟶ D} {r : D ⟶ P} (h : IsQuasicategoryLeftAdjoint l r)
    (p : (Δ[1] : SSet.{u + 1}) ⟶ P.op) (z : D _⦋0⦌)
    (hp : IsEquivalenceEdge (p ≫ opFunctor.map l)) :
    IsEquivalenceEdge (smallMappingDiagram hP p (SSet.const z ≫ r)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let f := smallMappingDiagram hP p (SSet.const z ≫ r)
  let : P.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  let z' : D.op _⦋0⦌ := opObjEquiv.symm z
  let w : (Δ[1] : SSet.{u + 1}) ⟶ D.op.op := SSet.const (opObjEquiv.symm z')
  have ha := η.areHomotopic_mappingSpaceDiagram hη w p
  have hn : (SSet.const z ≫ r) ≫ (opFunctorCompOpFunctorIso.app P).inv =
      w ≫ opFunctor.map (opFunctor.map r) := by
    have hn' : (opFunctorCompOpFunctorIso.app D).inv ≫ opFunctor.map (opFunctor.map r) =
        r ≫ (opFunctorCompOpFunctorIso.app P).inv :=
      opFunctorCompOpFunctorIso.inv.naturality r
    rw [Category.assoc, ← hn', ← Category.assoc, SSet.const_comp]
    rfl
  have hb := smallMappingDiagram_valueLift hP p (SSet.const z ≫ r)
  erw [hn] at hb
  have hc := hb.trans ha
  let ρ := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
  let g : D.op ⟶ D.op.op ⊗ D.op := lift (SSet.const (opObjEquiv.symm z')) (𝟙 _)
  have hright : mappingSpaceDiagram w (p ≫ opFunctor.map l) =
      U.map (p ≫ opFunctor.map l) ≫ U.map g ≫ printedYonedaMap D.op := by
    rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram, map_mappingSpaceDiagram]
    unfold g
    erw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
      SSet.comp_const, Category.comp_id]
  have he : IsEquivalenceEdge (ρ ≫ (U.map f ≫ spacesValueUniverseLift.{u})) := by
    let e := Edge.mk' (SSet.yonedaEquiv ρ)
    have hcomp (G : U.obj (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u + 1}) :
        IsEquivalenceEdge (ρ ≫ G) ↔ IsIso (homMk (e.map G)) :=
      ⟨isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp ρ G),
        isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp ρ G).symm⟩
    apply (hcomp _).2
    apply (hc.isIso_homMk_map_iff e).2
    apply (hcomp _).1
    rw [hright, ← Category.assoc ρ]
    exact LocalModelStructure.isEquivalenceEdge_comp _ _ (isEquivalenceEdge_uliftEdge hp)
  apply isEquivalenceEdge_of_ulift f
  rw [uliftStdMapEquiv_apply]
  let e := Edge.mk' (SSet.yonedaEquiv (ρ ≫ U.map f))
  change IsIso (homMk e)
  have he' : IsIso (homMk (e.map spacesValueUniverseLift.{u})) :=
    isIso_homMk_of_edge_eq _ _ (by rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl) he
  obtain ⟨hfull⟩ := spacesValueUniverseLift_isFullyFaithful.{u}.ordinary
  have : IsIso ((mapHomotopyCategory spacesValueUniverseLift.{u}).map (homMk e)) := he'
  exact hfull.isIso_of_isIso_map _

include ha hL haLex hLLex in
/-- Once the named localization sends the projected hypercovers to final objects, the intrinsic
augmentation is pointwise invertible. This applies the adjunction to the actual augmentation
component with the coefficient fixed at its value on the other coordinate. -/
private theorem intrinsicAugmentation_isIso :
    ∀ k, IsIso (homMk (homEdge (intrinsicAugmentation J hX a L) k)) := by
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).Quasicategory := fullSubcategory_quasicategory _
  let : (Hypersheaves J).op.Quasicategory := quasicategory_op
  have hfinal (i : (BoundedMappingIndex J X) _⦋0⦌) :
      IsInitial (Hypersheaves J).op
        ((boundedPresheafProjectionOp J X ≫ opFunctor.map (a ≫ L)).app (op ⦋0⦌) i) :=
    boundedProjectedHypercoversAreFinal J X hX ha hL haLex hLLex i
  let r := (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  have hadj : IsQuasicategoryLeftAdjoint (a ≫ L) r :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ ha hL
  intro k
  let i := (fst (BoundedMappingIndex J X) spaces.{u}).app (op ⦋0⦌) k
  let z := (coefficient J X ≫ a ≫ L).app (op ⦋0⦌) k
  let H := boundedPresheafAugmentation J hX
  let p := lift (SSet.const i) (𝟙 _) ≫ H.h
  have hb : IsInitial (Hypersheaves J).op
      ((opFunctor.map (a ≫ L)).app (op ⦋0⦌) (boundedAugmentationBaseOp X)) := by
    have hn : IsFinal (nerve C) (nerveEquiv.symm X : (nerve C) _⦋0⦌) :=
      (isFinal_nerve_iff_nonempty_isTerminal X).2 ⟨hX⟩
    exact (isFinal_iff_isInitial_op _).1
      (hLLex.isFinal_image (haLex.isFinal_image (isFinal_printedYonedaVertex hn)))
  have hp : IsEquivalenceEdge (p ≫ opFunctor.map (a ≫ L)) := by
    let e := (homEdge H i).map (opFunctor.map (a ≫ L))
    have hi : IsIso (homMk e) := isIso_of_isInitial
      ((SimplicialMap.isHInitial_iff_isInitial _).2 hb).isInitial_homotopyCategory.some
      ((SimplicialMap.isHInitial_iff_isInitial _).2 (hfinal i)).isInitial_homotopyCategory.some _
    apply isIso_homMk_of_edge_eq e _ _ hi
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Edge.mk'_edge]
    exact (Equiv.symm_apply_apply _ _).symm
  have he := isEquivalenceEdge_smallMapping_of_adjoint (locallySmallPresheaves C) hadj p z hp
  apply isIso_homMk_of_edge_eq _ _ _ he
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.mk'_edge, Equiv.symm_apply_apply, homEdge_yoneda]
  change smallMappingDiagram _ p (SSet.const z ≫ r) =
    lift (SSet.const k) (𝟙 _) ≫ intrinsicAugmentationCylinder J hX a L
  rw [intrinsicAugmentationCylinder, smallMappingDiagram_pre,
    ← Category.assoc (lift _ _) (_ ▷ _), CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp, CartesianMonoidalCategory.lift_fst_assoc]
  congr 1
  rw [SSet.const_comp]
  rfl

/-- Each component of the actual augmentation becomes invertible under the two named
reflectors. This uses finality of the actual bounded projection. -/
public theorem boundedAugmentationTransport_isIso (k : (BoundedMappingIndex J X ⊗ spaces.{u}) _⦋0⦌) :
    IsIso (homMk (homEdge (boundedAugmentationTransport J hX a L ha hL haLex hLLex) k)) := by
  obtain ⟨E, hE, _, hComp⟩ :=
    (exists_boundedAugmentationTransport J hX a L ha hL haLex hLLex).choose_spec
  change IsIso (homMk (homEdge
    (exists_boundedAugmentationTransport J hX a L ha hL haLex hLLex).choose k))
  rw [← hComp]
  have := hE k
  have := intrinsicAugmentation_isIso J hX a L ha hL haLex hLLex k
  infer_instance

/-- The class of the actual augmentation is an isomorphism on the whole bounded product. -/
public theorem boundedAugmentationTransport_class_isIso :
    IsIso (augmentationClass (boundedAugmentationTransport J hX a L ha hL haLex hLLex)) :=
  isIso_homMk_of_homEdge _ (boundedAugmentationTransport_isIso J hX a L ha hL haLex hLLex)

end

end HigherToposTheory.HoyoisTestSpaceNaturality
