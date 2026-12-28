module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CoherentComponentTransitions
public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import Mathlib.CategoryTheory.Enriched.HomCongr
import all LeanFormalizations.Quasicategories.FunctionSpaceVertices
import all HigherToposTheory.Chapter6.PullbackStableSaturationRepresentedComponents

/-! The universe increase of the original coefficient diagram is natural on
components, with the Kan coordinate that also transports the actual cone legs.
The Kan coordinate calculation is the one used in the original rectified source
transport, isolated here from its applications to bounded colimits. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisDegreeZero

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section

open PullbackStableSaturation HoyoisLocalizedComparison

private abbrev up := SSet.uliftFunctor.{u + 1, u}
private abbrev upIndex := SSet.uliftFunctor.{u + 2, u + 1}

private theorem spacesLeg_transport {x y x' y' : spaces.{u} _⦋0⦌}
    (p : Edge x y) (p' : Edge x' y') (hx : x = x') (hy : y = y')
    (h : p.edge = p'.edge) :
    (spacesHom p).hom ≫ eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hy) =
      eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hx) ≫ (spacesHom p').hom := by
  subst x' y'
  obtain rfl : p = p' := Edge.ext h
  simp

private theorem kanHomPoint {A B : KanCat.{u}} (f : A ⟶ B) :
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f) = functionSpaceVertexEquiv _ _ f.hom := by
  have h : eHomEquiv SSet.{u} f = curry' f.hom := by
    apply uncurry_injective
    rw [curry', uncurry_curry]
    ext n x
    rfl
  rw [h]
  rfl

private def rawLiftHom {A B : KanCat.{u}} (f : A ⟶ B) :
    rawKanLift.obj A ⟶ rawKanLift.obj B :=
  ObjectProperty.homMk (show (rawKanLift.obj A).obj ⟶ (rawKanLift.obj B).obj from up.map f.hom)

private theorem kanValueUniverseLift_mapPoint {A B : KanCat.{u}} (f : A ⟶ B) :
    kanHomOfVertex ((kanValueUniverseLift.map A B).app (op ⦋0⦌)
      (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)))) =
    (liftKanObjIso A).inv ≫ rawLiftHom f ≫ (liftKanObjIso B).hom := by
  apply (eHomEquiv SSet.{u + 1}).injective
  apply (SSet.unitHomEquiv _).injective
  simp only [kanHomOfVertex, Equiv.apply_symm_apply, kanHomPoint]
  change ((simplicialULiftExpComparison A.obj B.obj ≫
    (Iso.eHomCongr SSet.{u + 1} (liftKanObjIso A) (liftKanObjIso B)).hom).app
      (op ⦋0⦌)) (ULift.up (functionSpaceVertexEquiv _ _ f.hom)) =
    functionSpaceVertexEquiv _ _ ((liftKanObjIso A).inv.hom ≫
      up.map f.hom ≫ (liftKanObjIso B).hom.hom)
  simp only [NatTrans.comp_app, types_comp_apply, simplicialULiftExpComparison_vertex, Iso.eHomCongr_hom,
    kanPre, kanPost]
  erw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_post, Category.assoc]

/-- Enlarging an edge acts by the actual lifted Kan map under the two
chosen universe charts. -/
private theorem spacesValueUniverseLift_edge {A B : KanCat.{u}} (f : A ⟶ B) :
    spacesValueUniverseLift.{u}.app (op ⦋1⦌) (ULift.up (spacesEdgeOfHom f).edge) =
      (spacesEdgeOfHom ((liftKanObjIso A).inv ≫
        rawLiftHom f ≫ (liftKanObjIso B).hom)).edge := by
  let D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let z : (A ⟶[SSet.{u}] B) _⦋0⦌ := SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)
  let e := (coherentNerveEdgeEquiv (C := D) A B).symm (ULift.up z)
  have he : E.hom.app (op ⦋1⦌) (SSet.yonedaEquiv e.val) = (spacesEdgeOfHom f).edge := by
    have h := congrArg SSet.yonedaEquiv (ordinaryIntervalEdge_lift f)
    rw [SSet.yonedaEquiv_comp, ordinaryIntervalEdge, Equiv.apply_symm_apply] at h
    exact h
  change (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
    (ULift.up (E.inv.app (op ⦋1⦌) (spacesEdgeOfHom f).edge)) = _
  rw [← he, Iso.hom_inv_id_app_apply, liftedSimplicialNerveMap_edge]
  rw [show coherentNerveEdgeEquiv (C := D) A B e = ULift.up z from Equiv.apply_symm_apply _ _]
  rw [kanValueUniverseLift_mapPoint]

private def liftVertex (x : spaces.{u} _⦋0⦌) :=
  spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up x)

private theorem liftVertex_value (x : spaces.{u} _⦋0⦌) :
    (spaces.vertexEquiv (liftVertex x)).obj = (liftKanObj (spaces.vertexEquiv x)).obj :=
  (congrArg (fun y ↦ (spaces.vertexEquiv y).obj)
    (spacesValueUniverseLift_vertex (ULift.up x))).trans
      (congrArg (fun A : KanCat.{u+1} ↦ A.obj) (spaces.vertexEquiv_ofKan _))

private def liftVertexIso (x : spaces.{u} _⦋0⦌) :
    up.obj (spaces.vertexEquiv x).obj ≅ (spaces.vertexEquiv (liftVertex x)).obj :=
  (ObjectProperty.ι _).mapIso (liftKanObjIso (spaces.vertexEquiv x)) ≪≫
    eqToIso (liftVertex_value x).symm

private def liftedEdge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    Edge (liftVertex x) (liftVertex y) :=
  let e' : Edge (X := upIndex.obj spaces.{u}) (ULift.up x) (ULift.up y) :=
    Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  e'.map spacesValueUniverseLift.{u}

set_option maxHeartbeats 500000 in
private theorem liftVertexIso_edge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    up.map (spacesHom e).hom ≫ (liftVertexIso y).hom =
      (liftVertexIso x).hom ≫
        (spacesHom (liftedEdge e)).hom := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ : ∃ f : A ⟶ B, e = spacesEdgeOfHom f :=
    ⟨_, (spacesEdgeOfHom_spacesHom e).symm⟩
  let g := (liftKanObjIso A).inv ≫ rawLiftHom f ≫ (liftKanObjIso B).hom
  have hx := spacesValueUniverseLift_vertex (ULift.up (spaces.ofKan A))
  have hy := spacesValueUniverseLift_vertex (ULift.up (spaces.ofKan B))
  rw [spaces.vertexEquiv_ofKan] at hx hy
  have h := spacesLeg_transport (liftedEdge (spacesEdgeOfHom f)) (spacesEdgeOfHom g)
    hx hy (spacesValueUniverseLift_edge f)
  rw [spacesHom_spacesEdgeOfHom] at h ⊢
  let A' := liftKanObj A
  let B' := liftKanObj B
  let a₀ : (spaces.vertexEquiv (liftVertex (spaces.ofKan A))).obj ⟶ A'.obj :=
    eqToHom (liftVertex_value (spaces.ofKan A))
  let b₀ : (spaces.vertexEquiv (liftVertex (spaces.ofKan B))).obj ⟶ B'.obj :=
    eqToHom (liftVertex_value (spaces.ofKan B))
  let b₁ : B'.obj ⟶ (spaces.vertexEquiv (liftVertex (spaces.ofKan B))).obj :=
    eqToHom (liftVertex_value (spaces.ofKan B)).symm
  change up.map f.hom ≫ (liftKanObjIso B).hom.hom ≫ b₁ =
    ((liftKanObjIso A).hom.hom ≫ eqToHom (liftVertex_value (spaces.ofKan A)).symm) ≫ _
  have hh : (spacesHom (liftedEdge (spacesEdgeOfHom f))).hom ≫ b₀ = a₀ ≫ g.hom := h
  let : IsIso b₀ := by dsimp [b₀]; infer_instance
  apply (cancel_mono b₀).1
  simp only [Category.assoc, hh]
  have hB : b₁ ≫ b₀ = 𝟙 _ := by
    dsimp [b₁, b₀]
    simp
  have hA : eqToHom (liftVertex_value (spaces.ofKan A)).symm ≫ a₀ = 𝟙 _ := by
    dsimp [a₀]
    simp
  rw [hB, Category.comp_id, ← Category.assoc _ a₀, hA]
  erw [Category.id_comp]
  change up.map f.hom ≫ (liftKanObjIso B).hom.hom = (liftKanObjIso A).hom.hom ≫ g.hom
  have hC : (liftKanObjIso A).hom.hom ≫ (liftKanObjIso A).inv.hom = 𝟙 _ :=
    congrArg (fun k ↦ k.hom) (liftKanObjIso A).hom_inv_id
  change _ = (liftKanObjIso A).hom.hom ≫
    ((liftKanObjIso A).inv.hom ≫ up.map f.hom) ≫ (liftKanObjIso B).hom.hom
  rw [← Category.assoc, ← Category.assoc, hC, Category.id_comp]


private def componentLiftEquiv (x : spaces.{u} _⦋0⦌) :
    ULift.{u + 1} (π₀ (spaces.vertexEquiv x).obj) ≃
      π₀ (spaces.vertexEquiv (liftVertex x)).obj :=
  Equiv.ulift.trans <| (uliftComponentEquiv _).trans ((π₀Functor.mapIso (liftVertexIso x)).toEquiv)

private theorem componentLiftEquiv_natural {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (c : π₀ (spaces.vertexEquiv x).obj) :
    componentLiftEquiv y (ULift.up (mapπ₀ (spacesHom e).hom c)) =
      mapπ₀ (spacesHom (liftedEdge e)).hom (componentLiftEquiv x (ULift.up c)) := by
  obtain ⟨p, rfl⟩ := π₀.mk_surjective c
  change mapπ₀ (liftVertexIso y).hom
      (π₀.mk (ULift.up ((spacesHom e).hom.app (op ⦋0⦌) p))) =
    mapπ₀ (spacesHom (liftedEdge e)).hom (mapπ₀ (liftVertexIso x).hom (π₀.mk (ULift.up p)))
  rw [← mapπ₀_comp_apply]
  change mapπ₀ ((SSet.uliftFunctor.{u + 1, u}).map (spacesHom e).hom ≫
      (liftVertexIso y).hom) (π₀.mk (ULift.up p)) = _
  rw [liftVertexIso_edge e, mapπ₀_comp_apply]

/-- The actual universe increase of spaces commutes with simplicial components. -/
public def spacesComponentsLiftIso :
    spacesπ₀.{u} ⋙ CategoryTheory.uliftFunctor.{u + 1, u} ≅
      homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙
        mapHomotopyCategory spacesValueUniverseLift.{u} ⋙ spacesπ₀.{u + 1} :=
  Truncated.HomotopyCategory.mkNatIso (fun x => (componentLiftEquiv x).toIso) (by
    intro x y e
    let d := Edge.ofTruncated (X := spaces.{u}) e
    change (spacesπ₀.{u} ⋙ CategoryTheory.uliftFunctor.{u + 1, u}).map (HomotopyCategory.homMk d) ≫
        (componentLiftEquiv y).toIso.hom =
      (componentLiftEquiv x).toIso.hom ≫
        (homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙
          mapHomotopyCategory spacesValueUniverseLift.{u} ⋙ spacesπ₀.{u + 1}).map
            (HomotopyCategory.homMk d)
    simp only [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
    apply ConcreteCategory.hom_ext
    rintro ⟨c⟩
    change componentLiftEquiv y (ULift.up (spacesπ₀.map (HomotopyCategory.homMk d) c)) =
      spacesπ₀.map (HomotopyCategory.homMk (liftedEdge d)) (componentLiftEquiv x (ULift.up c))
    rw [spacesπ₀_map_homMk, spacesπ₀_map_homMk]
    exact componentLiftEquiv_natural d c)

private theorem mapHomotopyCategory_comp_ULiftUp {A B : SSet.{u + 1}} (f : A ⟶ B) :
    homotopyCategoryULiftUp.{u + 2} A ⋙
        mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map f) =
      mapHomotopyCategory f ⋙ homotopyCategoryULiftUp.{u + 2} B := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ => rfl) ?_
  intro x y e
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Functor.comp_map]
  let d := Edge.ofTruncated (X := A) e
  change (mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).map
      ((homotopyCategoryULiftUp.{u + 2} A).map (HomotopyCategory.homMk d)) =
    (homotopyCategoryULiftUp.{u + 2} B).map ((mapHomotopyCategory f).map (HomotopyCategory.homMk d))
  rw [homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, homotopyCategoryULiftUp_map]
  rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

open HypercoverIndex

/-- The ordinary literal stage functor with its actual universe-lifted index. -/
public abbrev liftedLiteralComponentStageFunctor :=
  literalComponentStageFunctor (J := J) (X := X) ⋙
    homotopyCategoryULiftUp.{u + 2} (comparisonIndex J X)

public instance liftedLiteralComponentStageFunctor_isEquivalence :
    (liftedLiteralComponentStageFunctor (J := J) (X := X)).IsEquivalence := by
  let : (homotopyCategoryULiftUp.{u + 2} (comparisonIndex J X)).IsEquivalence :=
    (homotopyCategoryULiftEquivalence.{u + 2} (comparisonIndex J X)).symm.isEquivalence_functor
  infer_instance

/-- The degree-zero chart is natural on the actual universe-lifted diagram. -/
public def liftedMappingComponentsIso (P : Cᵒᵖ ⥤ SSet.{u}) :
    (literalComponentStageFunctor (J := J) (X := X) ⋙ mapHomotopyCategory (mappingSpaces P) ⋙ spacesπ₀.{u}) ⋙
        CategoryTheory.uliftFunctor.{u + 1, u} ≅
      liftedLiteralComponentStageFunctor (J := J) (X := X) ⋙ mapHomotopyCategory
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (mappingSpaces P) ≫
          spacesValueUniverseLift.{u}) ⋙ spacesπ₀.{u + 1} :=
  Functor.isoWhiskerLeft (literalComponentStageFunctor (J := J) (X := X) ⋙ mapHomotopyCategory (mappingSpaces P))
    spacesComponentsLiftIso ≪≫ eqToIso (by
      let F := mappingSpaces (A := ObjectClass.split J X) P
      let E := literalComponentStageFunctor (J := J) (X := X)
      let L := SSet.uliftFunctor.{u + 2, u + 1}
      change
        ((E ⋙ mapHomotopyCategory F) ⋙ homotopyCategoryULiftUp.{u + 2} spaces.{u}) ⋙
          (mapHomotopyCategory spacesValueUniverseLift.{u} ⋙ spacesπ₀.{u + 1}) =
        (E ⋙ homotopyCategoryULiftUp.{u + 2} (comparisonIndex J X)) ⋙
          (mapHomotopyCategory (L.map F ≫ spacesValueUniverseLift.{u}) ⋙ spacesπ₀.{u + 1})
      have h := congrArg (fun Q => (E ⋙ Q) ⋙
        (mapHomotopyCategory spacesValueUniverseLift.{u} ⋙ spacesπ₀.{u + 1}))
        (mapHomotopyCategory_comp_ULiftUp F).symm
      exact h.trans (by
        change (E ⋙ homotopyCategoryULiftUp.{u + 2} (comparisonIndex J X)) ⋙
            ((mapHomotopyCategory (L.map F) ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}) ⋙
              spacesπ₀.{u + 1}) = _
        rw [← mapHomotopyCategory_comp]))

end

end HigherToposTheory.HoyoisDegreeZero
