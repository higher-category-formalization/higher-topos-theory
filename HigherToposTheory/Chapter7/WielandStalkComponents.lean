module

public import HigherToposTheory.Chapter7.WielandSpaceStalk
public import HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter7.WielandExactPoint

/-!
# Components of the space-valued stalk and the ordinary Wieland point

The original projection tower computes the ordinary point on the presheaf of
value components. We compare its cocone with the actual filtered colimit in spaces.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open CategoryTheory.GrothendieckTopology.Point
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.OrdinaryPresheafDensity
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

local instance : InitiallySmall.{0} ℕᵒᵖ := initiallySmall_of_essentiallySmall _
private instance : TowerIndex.Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance

private abbrev U := SSet.uliftFunctor.{1,0}

private theorem ho_comp {X Y Z : SSet.{1}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

/-- The lifted tower induces the original ordinary index functor used by the Book's
`presheafπ₀`, including on all projection arrows. -/
private theorem towerIndex_comp :
    liftedNerveHomotopyFunctor (J := ℕ) ⋙ mapHomotopyCategory (spaceStalkTower p) =
      projectionTowerOp p ⋙ indexFunctor (WielandObj p) := by
  let I := WielandObj p
  let G := projectionTowerOp p
  have hid : liftedNerveHomotopyFunctor (J := Iᵒᵖ) =
      ordinaryNerveHomotopyFunctor ⋙ homotopyCategoryULiftUp.{1} (nerve Iᵒᵖ) := by
    have h := liftedNerveHomotopyFunctor_naturality (𝟭 Iᵒᵖ)
    have hn : nerveMap (𝟭 Iᵒᵖ) = 𝟙 (nerve Iᵒᵖ) := nerveFunctor.map_id (Cat.of Iᵒᵖ)
    have hu : OrdinaryPresheafDensity.L.map (nerveMap (𝟭 Iᵒᵖ)) = 𝟙 (U.obj (nerve Iᵒᵖ)) :=
      (congrArg U.map hn).trans (U.map_id _)
    simpa only [hu, CategoryTheory.Functor.id_comp, CategoryTheory.Functor.comp_id,
      show mapHomotopyCategory (𝟙 (U.obj (nerve Iᵒᵖ))) = 𝟭 _ from congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)] using h
  have hindex : indexFunctor I = liftedNerveHomotopyFunctor (J := Iᵒᵖ) ⋙
      mapHomotopyCategory (U.map (nerveOpIso I).hom) := by
    change AsSmall.up ⋙ toNerveHomotopyCategory _ ⋙ mapHomotopyCategory
      ((nerveAsSmallIso Iᵒᵖ).inv ≫ U.map (nerveOpIso I).hom) = _
    rw [ho_comp]
    rfl
  change _ ⋙ mapHomotopyCategory (U.map (nerveMap G ≫ (nerveOpIso I).hom)) = G ⋙ indexFunctor I
  rw [Functor.map_comp, ho_comp, ← CategoryTheory.Functor.assoc, liftedNerveHomotopyFunctor_naturality,
    ← hid, hindex]
  rfl

private abbrev Ambient (p : ℕ) [Fact p.Prime] := presheaves (nerve (WielandObj p))

private abbrev baseDiagram (F : (Ambient p) _⦋0⦌) := spaceStalkTower p ≫ diagramOf F

private abbrev ambientRestriction :=
  (MonoidalClosed.pre (spaceStalkTower p)).app spaces.{0}

private abbrev chosenConeVertex (F : (Ambient p) _⦋0⦌) :=
  (spaceColimitDiagramSection TowerIndex).app (op ⦋0⦌) ((ambientRestriction p).app (op ⦋0⦌) F)

private abbrev chosenCone (F : (Ambient p) _⦋0⦌) :=
  diagramOf (chosenConeVertex p F).val

private theorem chosenCone_base (F : (Ambient p) _⦋0⦌) :
    colimitConeDiagram (chosenCone p F) = baseDiagram p F := by
  have h := (colimitFunctorFromSection_vertex (spaceColimitDiagramSection_restriction TowerIndex)
    ((ambientRestriction p).app (op ⦋0⦌) F)).1
  rw [diagramVertexEquiv_eq, diagramVertexEquiv_eq] at h
  refine h.trans ?_
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply, baseDiagram, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]

private theorem chosenCone_colimit (F : (Ambient p) _⦋0⦌) : IsColimitDiagram (chosenCone p F) := by
  have h := (mem_colimitDiagrams_vertex _).1 (chosenConeVertex p F).property
  rwa [diagramVertexEquiv_eq] at h

/-- The ordinary diagram of components of the base of the chosen cone, reindexed on the
original levels, is exactly the tower of the ordinary presheaf of value components. -/
private theorem componentDiagram_eq (F : (Ambient p) _⦋0⦌) :
    liftedNerveHomotopyFunctor (J := ℕ) ⋙ (mapHomotopyCategory (colimitConeDiagram (chosenCone p F)) ⋙ spacesπ₀) =
      projectionTowerOp p ⋙ (presheafπ₀ (WielandObj p)).obj (.mk F) := by
  rw [chosenCone_base, baseDiagram, ho_comp]
  rw [CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc liftedNerveHomotopyFunctor,
    towerIndex_comp]
  rfl

private abbrev ordinaryComponents (F : (Ambient p) _⦋0⦌) :=
  (presheafπ₀ (WielandObj p)).obj (.mk F)

private abbrev stalkOnPresheaves := ambientRestriction p ≫ spaceColimitFunctor TowerIndex

private theorem apex_eq (F : (Ambient p) _⦋0⦌) :
    colimitConeApex (chosenCone p F) = (stalkOnPresheaves p).app (op ⦋0⦌) F := by
  have h := (colimitFunctorFromSection_vertex (spaceColimitDiagramSection_restriction TowerIndex)
    ((ambientRestriction p).app (op ⦋0⦌) F)).2.2
  rw [diagramVertexEquiv_eq, colimitFunctorFromSection_spaceColimitDiagramSection] at h
  exact h.symm

private abbrev rawCocone (F : (Ambient p) _⦋0⦌) :=
  (spaceComponentsCocone (chosenCone p F)).whisker (liftedNerveHomotopyFunctor (J := ℕ))

/-- A level's map into the components of the space-valued stalk. The legs come
from the chosen space colimit cone at the original projection stages. -/
def stalkComponentCocone (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    Cocone (projectionTowerOp p ⋙ (presheafπ₀ (WielandObj p)).obj (.mk F)) :=
  ((Cocone.precompose (eqToHom (componentDiagram_eq p F).symm)).obj (rawCocone p F)).extend
    (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (apex_eq p F))))

/-- The space-valued stalk computes the ordinary colimit of the original value
components with its own specified cocone. -/
def isColimit_stalkComponentCocone (F : (presheaves (nerve (WielandObj p))) _⦋0⦌) :
    IsColimit (stalkComponentCocone p F) := by
  let r := (isColimit_spaceComponentsCocone (chosenCone_colimit p F)).whiskerEquivalence
    (liftedNerveHomotopyFunctor (J := ℕ)).asEquivalence
  let c := (IsColimit.precomposeHomEquiv (eqToIso (componentDiagram_eq p F).symm) _).symm r
  exact c.extendIso (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (apex_eq p F))))

private abbrev pointCocone (F : (Ambient p) _⦋0⦌) :=
  (presheafFiberOfIsCofilteredCocone.{0} (wielandProjectionTower p)
    (wielandProjectionTower_cover p) (ordinaryComponents p F)).whisker (opOp ℕ)

private def pointIsColimit (F : (Ambient p) _⦋0⦌) : IsColimit (pointCocone p F) :=
  (Functor.Final.isColimitWhiskerEquiv (opOp ℕ) _).symm
    (isColimitPresheafFiberOfIsCofilteredCocone.{0} (wielandProjectionTower p)
      (wielandProjectionTower_cover p) (ordinaryComponents p F))

/-- On an orbit sheaf, the path components of its space-valued stalk agree with the
prior ordinary point fiber of its presheaf of value components. -/
def spaceStalkPointIso (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) :
    spacesπ₀.obj (.mk ((spaceStalk p).app (op ⦋0⦌) F)) ≅
      (wielandProjectionPoint p).presheafFiber.obj ((presheafπ₀ (WielandObj p)).obj (.mk F.val)) :=
  (isColimit_stalkComponentCocone p F.val).coconePointUniqueUpToIso (pointIsColimit p F.val)

/-- The original stage inclusion on path components, at level `n` of an orbit sheaf. -/
def spaceStalkStageι (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) (n : ℕ) :
    ((presheafπ₀ (WielandObj p)).obj (.mk F.val)).obj (op ⟨n⟩) ⟶
      spacesπ₀.obj (.mk ((spaceStalk p).app (op ⦋0⦌) F)) :=
  (stalkComponentCocone p F.val).ι.app n

/-- Restricting a component to a later stage preserves its image in the stalk. -/
theorem spaceStalkStageι_comp (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) {i j : ℕ} (g : i ⟶ j) :
    (projectionTowerOp p ⋙ (presheafπ₀ (WielandObj p)).obj (.mk F.val)).map g ≫ spaceStalkStageι p F j =
      spaceStalkStageι p F i ≫ 𝟙 _ :=
  (stalkComponentCocone p F.val).ι.naturality g

/-- The component cocone on sheaves, with the stalk and its stage inclusions
specified in its presentation. -/
@[expose] def spaceStalkCocone (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) :
    Cocone (projectionTowerOp p ⋙ (presheafπ₀ (WielandObj p)).obj (.mk F.val)) where
  pt := spacesπ₀.obj (.mk ((spaceStalk p).app (op ⦋0⦌) F))
  ι := { app := spaceStalkStageι p F
         naturality := fun _ _ g ↦ spaceStalkStageι_comp p F g }

/-- The stage inclusions jointly exhibit the space-stalk components as a colimit. -/
def isColimit_spaceStalkCocone (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) :
    IsColimit (spaceStalkCocone p F) :=
  isColimit_stalkComponentCocone p F.val

/-- The comparison takes each specified component inclusion to the original inclusion
in the cofiltered point's fiber. -/
@[reassoc] theorem spaceStalkPointIso_ι (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) (n : ℕ) :
    spaceStalkStageι p F n ≫ (spaceStalkPointIso p F).hom =
      toPresheafFiberOfIsCofiltered.{0} (wielandProjectionTower p) (wielandProjectionTower_cover p)
        (op n) ((presheafπ₀ (WielandObj p)).obj (.mk F.val)) :=
  (isColimit_stalkComponentCocone p F.val).comp_coconePointUniqueUpToIso_hom (pointIsColimit p F.val) n

private abbrev stageVertex (n : ℕ) : TowerIndex _⦋0⦌ := ULift.up (nerveVertex n)
private abbrev originalVertex (n : ℕ) := HomotopyCategory.objEquiv ((indexFunctor (WielandObj p)).obj (op ⟨n⟩))

private theorem stageVertex_eq (n : ℕ) :
    (spaceStalkTower p).app (op ⦋0⦌) (stageVertex n) = originalVertex p n :=
  congrArg HomotopyCategory.objEquiv (congrArg (fun h ↦ h.obj n) (towerIndex_comp p))

private theorem stage_eq (F : (Ambient p) _⦋0⦌) (n : ℕ) :
    (colimitConeDiagram (chosenCone p F)).app (op ⦋0⦌) (stageVertex n) =
      (diagramOf F).app (op ⦋0⦌) (originalVertex p n) := by
  rw [chosenCone_base]
  exact congrArg ((diagramOf F).app (op ⦋0⦌)) (stageVertex_eq p n)

private abbrev componentLegEdge (F : (Ambient p) _⦋0⦌) (n : ℕ) :=
  (colimitConeLeg (chosenCone p F) (stageVertex n)).ofEq (stage_eq p F n) (apex_eq p F)

private theorem stageι_eq (F : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌) (n : ℕ) :
    spaceStalkStageι p F n = spacesπ₀.map (homMk (componentLegEdge p F.val n)) := by
  change ((eqToHom (componentDiagram_eq p F.val).symm).app n ≫
    spacesπ₀.map (homMk (colimitConeLeg (chosenCone p F.val) (stageVertex n)))) ≫
    spacesπ₀.map (eqToHom _) = _
  rw [eqToHom_app, componentLegEdge, HigherToposTheory.homMk_ofEq, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map, Category.assoc]

/-- Transport a commutative square of edge classes along identities of its four
underlying simplices. Endpoints are recovered from the faces of those simplices. -/
private theorem square_of_edge_eq {X : SSet.{1}}
    {a b c d a' b' c' d' : X _⦋0⦌}
    {l : Edge a b} {r : Edge c d} {t : Edge a c} {s : Edge b d}
    {l' : Edge a' b'} {r' : Edge c' d'} {t' : Edge a' c'} {s' : Edge b' d'}
    (h : homMk l ≫ homMk s = homMk t ≫ homMk r)
    (hl : l.edge = l'.edge) (hr : r.edge = r'.edge) (ht : t.edge = t'.edge) (hs : s.edge = s'.edge) : homMk l' ≫ homMk s' = homMk t' ≫ homMk r' := by
  obtain rfl : a = a' := l.src_eq.symm.trans ((congrArg _ hl).trans l'.src_eq)
  obtain rfl : b = b' := l.tgt_eq.symm.trans ((congrArg _ hl).trans l'.tgt_eq)
  obtain rfl : c = c' := r.src_eq.symm.trans ((congrArg _ hr).trans r'.src_eq)
  obtain rfl : d = d' := r.tgt_eq.symm.trans ((congrArg _ hr).trans r'.tgt_eq)
  simpa only [Edge.ext hl, Edge.ext hr, Edge.ext ht, Edge.ext hs] using h

/-- For every original sheaf edge, its stalk map carries a component included at level
`n` to the component obtained by applying that edge at level `n`. -/
@[reassoc] theorem spaceStalkStageι_naturality {F G : (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌}
    (f : Edge F G) (n : ℕ) :
    spaceStalkStageι p F n ≫ spacesπ₀.map (homMk (f.map (spaceStalk p))) =
      ((presheafπ₀ (WielandObj p)).map (homMk (f.map (wielandInfinitySheaves p).ι))).app (op ⟨n⟩) ≫
        spaceStalkStageι p G n := by
  let g := f.map (wielandInfinitySheaves p).ι
  let S := spaceColimitDiagramSection TowerIndex
  let H := ambientRestriction p ≫ S ≫ (colimitDiagrams TowerIndex spaces).ι
  let inc := simplicialJoinInl TowerIndex (Δ[0] : SSet.{1})
  let i := stageVertex n
  let apex := SSet.yonedaEquiv (simplicialJoinInr TowerIndex (Δ[0] : SSet.{1}))
  let φ := diagramEdge (g.map H)
  have hbase : H ≫ (MonoidalClosed.pre inc).app spaces = ambientRestriction p := by
    change (_ ≫ _ ≫ _) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← FunctorFilteredColimits.colimitDiagramRestriction_eq,
      spaceColimitDiagramSection_restriction]
    exact Category.comp_id _
  have hstage : H ≫ evalAtVertex (inc.app (op ⦋0⦌) i) spaces = evalAtVertex (originalVertex p n) spaces := by
    rw [← evalAtVertex_pre inc i, ← Category.assoc, hbase]
    exact (evalAtVertex_pre (spaceStalkTower p) i).trans (congrArg (fun v ↦ evalAtVertex v spaces) (stageVertex_eq p n))
  have hapex : H ≫ evalAtVertex apex spaces = stalkOnPresheaves p := by
    have hv : apex = FunctorFilteredColimits.coneApex TowerIndex := by
      change (simplicialJoinInr TowerIndex Δ[0]).app _ _ = (simplicialJoinInr TowerIndex Δ[0]).app _ _
      congr 1
      exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hv]
    have h := colimitFunctorFromSection_spaceColimitDiagramSection TowerIndex
    rw [FunctorFilteredColimits.colimitFunctor_eq_apex] at h
    simp only [H, S, Category.assoc, stalkOnPresheaves, h]
  rw [stageι_eq, stageι_eq]
  change _ ≫ _ = spacesπ₀.map (valueHom (homMk g) (originalVertex p n)) ≫ _
  rw [valueHom_homMk, ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg spacesπ₀.map
  refine square_of_edge_eq (l' := componentLegEdge p F.val n) (r' := componentLegEdge p G.val n)
    (t' := functionSpaceEdgeValue (diagramEdge g) (originalVertex p n)) (s' := f.map (spaceStalk p))
    (functionSpaceEdgeValue_naturality φ (rightConeEdge i)) rfl rfl ?_ ?_
  · rw [functionSpaceEdgeValue_edge, functionSpaceEdgeValue_edge]
    exact congrArg (fun h ↦ h.app (op ⦋1⦌) g.edge) hstage
  · rw [functionSpaceEdgeValue_edge]
    exact congrArg (fun h ↦ h.app (op ⦋1⦌) g.edge) hapex

/-- The comparison between space-stalk components and the original ordinary point is
natural for morphisms in the actual orbit-sheaf homotopy category. -/
def spaceStalkPointNatIso :
    mapHomotopyCategory (spaceStalk p) ⋙ spacesπ₀ ≅
      mapHomotopyCategory (wielandInfinitySheaves p).ι ⋙ presheafπ₀ (WielandObj p) ⋙
        (wielandProjectionPoint p).presheafFiber :=
  NatIso.ofComponents (fun F ↦ spaceStalkPointIso p (HomotopyCategory.objEquiv F)) (by
    intro F G g
    obtain ⟨f, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    apply (isColimit_stalkComponentCocone p _).hom_ext
    intro n
    change spaceStalkStageι p _ n ≫ spacesπ₀.map (homMk (f.map (spaceStalk p))) ≫ _ =
      spaceStalkStageι p _ n ≫ (spaceStalkPointIso p _).hom ≫ _
    rw [spaceStalkStageι_naturality_assoc, spaceStalkPointIso_ι, spaceStalkPointIso_ι_assoc]
    exact (toPresheafFiberOfIsCofiltered_naturality.{0} (wielandProjectionTower p)
      (wielandProjectionTower_cover p) ((presheafπ₀ _).map (homMk (f.map (wielandInfinitySheaves p).ι))) (op n)).symm)

end
end HigherToposTheory.WielandProfiniteSite
