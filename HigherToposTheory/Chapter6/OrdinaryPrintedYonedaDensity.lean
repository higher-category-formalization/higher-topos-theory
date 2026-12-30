module

public import HigherToposTheory.Chapter6.OrdinaryPresheafDensityNaturality
public import HigherToposTheory.Chapter7.OrdinaryTruncatedPresheaves
public import HigherToposTheory.Chapter5.DiagramsIntoTruncated
public import HigherToposTheory.Chapter6.SlicePresentability

import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter6.SlicePresentability

/-!
# Comparison of ordinary discrete density and printed Yoneda

The natural path-component comparison of strict diagrams of ordinary
presheaves gives a coherent equivalence to the actual printed Yoneda
diagram, with its induced ordinary source coordinates. This is a
prerequisite for [HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017). The comparison is through the actual
ordinary coordinate equivalence, so the source functor is transported with
its action on all arrows.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.OrdinaryPresheafDensity

open OrdinaryTruncatedPresheaves OrdinarySieveComparison

noncomputable section

variable {D J : Type u} [SmallCategory D] [SmallCategory J]

/-- A natural isomorphism between the path-component diagrams of zero-truncated
presheaves lifts to a natural isomorphism between the actual homotopy-category diagrams. -/
def isoOfComponents {K : Type*} [Category* K]
    (a b : K ⥤ (printedPresheaves (nerve D)).HomotopyCategory)
    (ha : ∀ x, IsTruncatedObject 0 (HomotopyCategory.objEquiv (a.obj x)))
    (hb : ∀ x, IsTruncatedObject 0 (HomotopyCategory.objEquiv (b.obj x)))
    (e : a ⋙ presheafπ₀ D ≅ b ⋙ presheafπ₀ D) : a ≅ b := by
  let T := truncatedObjectProperty 0 (printedPresheaves (nerve D))
  let a' := ObjectProperty.lift T a ha
  let b' := ObjectProperty.lift T b hb
  let i : a' ⋙ components D ≅ b' ⋙ components D := e
  let k : a' ≅ b' := ((componentsFullyFaithful D).whiskeringRight K).preimageIso i
  exact Functor.isoWhiskerRight k T.ι

/-- Natural isomorphisms into a diagram of zero-truncated objects lift to
coherent equivalences of the actual simplicial diagrams. -/
theorem areHomotopic_of_homotopyNatIso {K C : SSet.{u}} [C.Quasicategory]
    (a b : K ⟶ C) (hb : ∀ x, IsTruncatedObject 0 (b.app (op ⦋0⦌) x))
    (i : mapHomotopyCategory a ≅ mapHomotopyCategory b) : AreHomotopic a b := by
  obtain ⟨e, he⟩ := exists_edge_functionSpace_of_natural a b hb
    (fun x ↦ i.hom.app (HomotopyCategory.mk x)) (by
      intro x y g
      have h := i.hom.naturality (homMk g)
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
      exact h)
  have : IsIso (homMk e) := (PointwiseIsomorphisms.isIso_homMk_iff e).2 (fun x ↦ by
    have hi : IsIso (homMk (functionSpaceEdgeValue e x)) := by
      rw [he x]
      exact (i.app (HomotopyCategory.mk x)).isIso_hom
    exact isIso_homMk_of_edge_eq _ _ (functionSpaceEdgeValue_edge e x) hi)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq a b).2 (Quotient.sound ⟨asIso (homMk e)⟩)

/-- The actual lifted ordinary nerve comparison is an equivalence of categories. -/
instance liftedNerveHomotopyFunctor_isEquivalence :
    (liftedNerveHomotopyFunctor (J := J)).IsEquivalence := by
  have : (AsSmall.up : J ⥤ AsSmall.{u+1} J).IsEquivalence := AsSmall.equiv.isEquivalence_functor
  have : (mapHomotopyCategory (nerveAsSmallIso J).inv).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  change (AsSmall.up ⋙ toNerveHomotopyCategory (AsSmall.{u+1} J) ⋙
    mapHomotopyCategory (nerveAsSmallIso J).inv).IsEquivalence
  infer_instance

/-- The functor sending an ordinary object to its vertex and an ordinary
morphism to its edge class in the nerve. -/
@[expose] def ordinaryNerveHomotopyFunctor : J ⥤ (nerve J).HomotopyCategory where
  obj a := HomotopyCategory.mk (nerveVertex a)
  map f := homMk (nerve.edgeMk f)
  map_id a := by exact (toNerveHomotopyCategory J).map_id a
  map_comp f g := by exact (toNerveHomotopyCategory J).map_comp f g

instance ordinaryNerveHomotopyFunctor_isEquivalence :
    (ordinaryNerveHomotopyFunctor (J := J)).IsEquivalence := by
  change (toNerveHomotopyCategory J).IsEquivalence
  infer_instance

variable (G : J ⥤ D)

/-- The actual printed Yoneda diagram indexed by an ordinary functor. -/
@[expose] def printedYonedaFamily :
    L.obj (nerve J) ⟶ printedPresheaves (nerve D) :=
  L.map (nerveMap G) ≫ printedYonedaEmbedding (nerve D)

/-- The ordinary source coordinates of that diagram. -/
@[expose] def ordinarySourceCoordinates : J ⥤ D :=
  G ⋙ ordinaryNerveHomotopyFunctor ⋙ coordinates D

/-- Its ordinary diagram of representables after the natural coordinate comparison. -/
@[expose] def ordinaryYonedaFamily : J ⥤ (Dᵒᵖ ⥤ Type u) :=
  ordinarySourceCoordinates G ⋙ yoneda

private theorem liftedNerveEdge_eq {a b : J} (f : a ⟶ b) :
    (liftedNerveEdge f).edge = ULift.up (ComposableArrows.mk₁ f) := by
  apply ULift.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  change f = 𝟙 _ ≫ f ≫ 𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id f)).symm

theorem printedYonedaFamily_vertex (a : J) :
    (printedYonedaFamily G).app (op ⦋0⦌) (ULift.up (nerveVertex a)) =
      printedYonedaVertex (nerveVertex (G.obj a)) := by
  change (printedYonedaEmbedding (nerve D)).app (op ⦋0⦌)
    (ULift.up ((nerveMap G).app (op ⦋0⦌) (nerveVertex a))) = _
  exact congrArg (fun v ↦ (printedYonedaEmbedding (nerve D)).app (op ⦋0⦌) (ULift.up v))
    (ComposableArrows.ext₀ rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerveHomotopyFunctor_naturality :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (L.map (nerveMap G)) =
      G ⋙ ordinaryNerveHomotopyFunctor ⋙ homotopyCategoryULiftUp.{u + 1} (nerve D) := by
  have ho (a : J) : (liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (L.map (nerveMap G))).obj a =
      (G ⋙ ordinaryNerveHomotopyFunctor ⋙ homotopyCategoryULiftUp.{u + 1} (nerve D)).obj a := by
    change HomotopyCategory.mk (X := L.obj (nerve D)) (ULift.up (nerveVertex a ⋙ G)) =
      HomotopyCategory.mk (ULift.up (nerveVertex (G.obj a)))
    exact congrArg (fun v : ComposableArrows D 0 ↦ HomotopyCategory.mk (X := L.obj (nerve D)) (ULift.up v))
      (ComposableArrows.ext₀ rfl)
  refine CategoryTheory.Functor.ext ho (fun a b f ↦ ?_)
  have hv (a : J) : (L.map (nerveMap G)).app (op ⦋0⦌) (ULift.up (nerveVertex a)) =
      ULift.up (nerveVertex (G.obj a)) := by
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl
  have he : ((liftedNerveEdge f).map (L.map (nerveMap G))).ofEq (hv a) (hv b) =
      edgeULiftUp (nerve.edgeMk (G.map f)) := by
    apply Edge.ext
    change (L.map (nerveMap G)).app (op ⦋1⦌) (liftedNerveEdge f).edge = _
    rw [liftedNerveEdge_eq]
    exact congrArg ULift.up
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  change homMk ((liftedNerveEdge f).map (L.map (nerveMap G))) =
    eqToHom (ho a) ≫ (homotopyCategoryULiftUp.{u + 1} (nerve D)).map
      (homMk (nerve.edgeMk (G.map f))) ≫ eqToHom (ho b).symm
  rw [homotopyCategoryULiftUp_map, ← he, homMk_ofEq]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem printedYonedaFamily_homotopyCategory :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (printedYonedaFamily G) =
      G ⋙ ordinaryNerveHomotopyFunctor ⋙ homotopyYoneda (nerve D) := by
  have hm : mapHomotopyCategory (printedYonedaFamily G) =
      mapHomotopyCategory (L.map (nerveMap G)) ⋙
        mapHomotopyCategory (printedYonedaEmbedding (nerve D)) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  rw [hm, ← CategoryTheory.Functor.assoc, liftedNerveHomotopyFunctor_naturality]
  rfl

/-- The path components of the actual printed Yoneda diagram, naturally in
every index morphism, are the ordinary representables with the actual coordinates. -/
def printedYonedaFamilyComponentsNatIso :
    (liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (printedYonedaFamily G)) ⋙ presheafπ₀ D ≅
      ordinaryYonedaFamily G := by
  rw [printedYonedaFamily_homotopyCategory]
  exact Functor.isoWhiskerLeft (G ⋙ ordinaryNerveHomotopyFunctor)
    (coordinateNatIso D)

theorem printedYonedaFamily_vertex_isTruncated
    (v : (L.obj (nerve J)) _⦋0⦌) :
    IsTruncatedObject 0 ((printedYonedaFamily G).app (op ⦋0⦌) v) := by
  obtain ⟨a, ha⟩ := nerveVertex_surjective v.down
  have hv : v = ULift.up (nerveVertex a) := ULift.ext ha.symm
  subst v
  rw [printedYonedaFamily_vertex]
  exact isTruncatedObject_printedYonedaVertex_nerve D (nerveVertex (G.obj a))

/-- A native strict family of ordinary presheaves has zero-truncated values. -/
theorem strictFamily_vertex_isTruncated (H : J ⥤ Dᵒᵖ ⥤ Type u)
    (v : (L.obj (nerve J)) _⦋0⦌) :
    IsTruncatedObject 0 ((strictFamily H).app (op ⦋0⦌) v) := by
  obtain ⟨a, ha⟩ := nerveVertex_surjective v.down
  have hv : v = ULift.up (nerveVertex a) := ULift.ext ha.symm
  subst v
  rw [strictFamily_vertex]
  exact isTruncatedObject_discretePresheaf (H.obj a)

/-- A natural component isomorphism on a lifted ordinary nerve gives a
coherent equivalence of the native zero-truncated presheaf diagrams. -/
theorem areHomotopic_of_liftedComponentsIso
    (a b : L.obj (nerve J) ⟶ printedPresheaves (nerve D))
    (ha : ∀ v, IsTruncatedObject 0 (a.app (op ⦋0⦌) v))
    (hb : ∀ v, IsTruncatedObject 0 (b.app (op ⦋0⦌) v))
    (i : (liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory a) ⋙ presheafπ₀ D ≅
      (liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory b) ⋙ presheafπ₀ D) : AreHomotopic a b := by
  let E := liftedNerveHomotopyFunctor (J := J)
  let A := mapHomotopyCategory a ⋙ presheafπ₀ D
  let B := mapHomotopyCategory b ⋙ presheafπ₀ D
  let FF := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft J _ (Dᵒᵖ ⥤ Type u)).obj E)
  let e : A ≅ B := FF.preimageIso i
  apply areHomotopic_of_homotopyNatIso a b hb
  exact isoOfComponents (mapHomotopyCategory a) (mapHomotopyCategory b)
    (fun x ↦ ha (HomotopyCategory.objEquiv x))
    (fun x ↦ hb (HomotopyCategory.objEquiv x)) e

/-- The strict discrete ordinary representable diagram with the actual
coordinates is equivalent to the printed Yoneda diagram, including its maps. -/
theorem strictFamily_ordinaryYoneda_areHomotopic :
    AreHomotopic (strictFamily (ordinaryYonedaFamily G)) (printedYonedaFamily G) := by
  apply areHomotopic_of_liftedComponentsIso _ _
    (strictFamily_vertex_isTruncated _) (printedYonedaFamily_vertex_isTruncated G)
  rw [← strictFamilyHomotopy_eq]
  exact strictFamilyComponentsNatIso (ordinaryYonedaFamily G) ≪≫
    (printedYonedaFamilyComponentsNatIso G).symm

/-- Ordinary natural isomorphisms give coherent equivalences of their actual
strict discrete presheaf diagrams. -/
theorem strictFamily_areHomotopic_of_iso {H H' : J ⥤ Dᵒᵖ ⥤ Type u} (i : H ≅ H') :
    AreHomotopic (strictFamily H) (strictFamily H') := by
  apply areHomotopic_of_liftedComponentsIso _ _
    (strictFamily_vertex_isTruncated _) (strictFamily_vertex_isTruncated _)
  rw [← strictFamilyHomotopy_eq, ← strictFamilyHomotopy_eq]
  exact strictFamilyComponentsNatIso H ≪≫ i ≪≫ (strictFamilyComponentsNatIso H').symm

/-- The actual coordinate equivalence, composed with the original ordinary
nerve equivalence. -/
def sourceCoordinateEquivalence (D : Type u) [SmallCategory D] : D ≌ D :=
  (ordinaryNerveHomotopyFunctor (J := D)).asEquivalence.trans (coordinateEquivalence D)

variable (P : Dᵒᵖ ⥤ Type u)

/-- The actual ordinary source functor for the printed Yoneda density diagram,
obtained using the inverse of the coordinate equivalence. -/
def densityPrintedSource : P.Elementsᵒᵖ ⥤ D :=
  elementSource P ⋙ (sourceCoordinateEquivalence D).inverse

/-- The underlying ordinary representable diagrams match naturally after
the inverse coordinate equivalence. -/
def densityPrintedOrdinaryIso :
    ordinaryYonedaFamily (densityPrintedSource P) ≅ elementSource P ⋙ yoneda := by
  let E := sourceCoordinateEquivalence D
  unfold ordinaryYonedaFamily ordinarySourceCoordinates densityPrintedSource
  rw [← coordinateEquivalence_functor]
  change (((elementSource P ⋙ E.inverse) ⋙ E.functor) ⋙ yoneda) ≅ _
  exact Functor.isoWhiskerRight
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (elementSource P) E.counitIso ≪≫
      Functor.rightUnitor (elementSource P)) yoneda

/-- Any ordinary source diagram identified naturally with the element-source
coordinates yields an equivalent literal printed Yoneda diagram. -/
theorem densityCone_base_areHomotopic_printed_of_iso
    (G : P.Elementsᵒᵖ ⥤ D)
    (i : ordinaryYonedaFamily G ≅ elementSource P ⋙ yoneda) :
    AreHomotopic (simplicialRightConeDiagram.app (ElementsIndex P) ≫ densityCone P)
      (printedYonedaFamily G) := by
  rw [densityCone_base_diagram]
  change AreHomotopic (strictFamily (elementSource P ⋙ yoneda)) _
  exact (strictFamily_areHomotopic_of_iso i.symm).trans
    (strictFamily_ordinaryYoneda_areHomotopic G)

/-- The entire base of the actual native ordinary density cone is equivalent
to an actual printed Yoneda diagram on the same lifted element index. -/
theorem densityCone_base_areHomotopic_printed :
    AreHomotopic (simplicialRightConeDiagram.app (ElementsIndex P) ≫ densityCone P)
      (printedYonedaFamily (densityPrintedSource P)) :=
  densityCone_base_areHomotopic_printed_of_iso P _ (densityPrintedOrdinaryIso P)

/-- The colimit cone can be transported to any such literal printed Yoneda
base, preserving its equivalence class as a cone. -/
theorem exists_printedYoneda_densityCone_of_iso
    (G : P.Elementsᵒᵖ ⥤ D)
    (i : ordinaryYonedaFamily G ≅ elementSource P ⋙ yoneda) :
    ∃ q : simplicialRightCone (ElementsIndex P) ⟶ printedPresheaves (nerve D),
      simplicialRightConeDiagram.app (ElementsIndex P) ≫ q = printedYonedaFamily G ∧
      IsColimitDiagram q ∧ AreHomotopic (densityCone P) q := by
  obtain ⟨q, hq, hEq⟩ := exists_homotopic_cone_of_base_homotopy (densityCone P)
    (densityCone_base_areHomotopic_printed_of_iso P G i)
  exact ⟨q, hq, (isColimitDiagram_iff_of_areHomotopic hEq).1 (isColimitDiagram_densityCone P), hEq⟩

/-- There exists an actual colimit cone with the literal printed Yoneda base,
equivalent to the native ordinary density cone. -/
theorem exists_printedYoneda_densityCone :
    ∃ q : simplicialRightCone (ElementsIndex P) ⟶ printedPresheaves (nerve D),
      simplicialRightConeDiagram.app (ElementsIndex P) ≫ q =
        printedYonedaFamily (densityPrintedSource P) ∧
      IsColimitDiagram q ∧ AreHomotopic (densityCone P) q :=
  exists_printedYoneda_densityCone_of_iso P _ (densityPrintedOrdinaryIso P)

/-- The printed Yoneda colimit has the discrete presheaf as its apex, up to
the actual equivalence of presheaves in their homotopy category. -/
theorem exists_printedYoneda_densityCone_apex :
    ∃ q : simplicialRightCone (ElementsIndex P) ⟶ printedPresheaves (nerve D),
      simplicialRightConeDiagram.app (ElementsIndex P) ≫ q =
        printedYonedaFamily (densityPrintedSource P) ∧ IsColimitDiagram q ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅
        HomotopyCategory.mk (discretePresheaf P)) := by
  obtain ⟨q, hq, hc, he⟩ := exists_printedYoneda_densityCone P
  refine ⟨q, hq, hc, ?_⟩
  obtain ⟨i⟩ := nonempty_iso_homotopyCategory_of_areHomotopic he.symm
    (simplicialRightConeVertex (ElementsIndex P))
  have hi : HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk (colimitConeApex (densityCone P)) := i
  exact ⟨hi ≪≫ eqToIso (congrArg HomotopyCategory.mk (densityCone_apex P))⟩

end

end HigherToposTheory.OrdinaryPresheafDensity
