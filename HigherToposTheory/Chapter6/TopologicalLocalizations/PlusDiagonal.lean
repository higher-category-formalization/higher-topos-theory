module

public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.SheafPlusUniversalProperty
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

/-!
# HTT Remark 6.2.2.15: the diagonal map of the plus construction
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

local notation "RS" => realizationSingularCategory
local notation "N" => simplicialNerveFunctor
local notation "O" => NativeCoherentOpposite.O
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk

namespace PlusDiagonalAux

/-! ### Section 1: mapping-space edges as maps of Kan mapping spaces -/

variable {A : SSet.{v}}

/-- The Kan mapping space `Map_A(a, b)` of the realization–singular category, as a Kan complex. -/
abbrev kanHom (a b : A _⦋0⦌) : KanCat.{v} :=
  ⟨printedYonedaObject a ⟶[SSet.{v}] printedYonedaObject b,
    realizationSingularCategory_kanComplex A _ _⟩

/-- Postcomposition with a vertex of a mapping space. -/
def postcomposeVertex {B : SmallSimplicialCategory.{v}} (a : B) {b₀ b₁ : B}
    (w : 𝟙_ SSet.{v} ⟶ (b₀ ⟶[SSet.{v}] b₁)) : (a ⟶[SSet.{v}] b₀) ⟶ (a ⟶[SSet.{v}] b₁) :=
  (ρ_ _).inv ≫ _ ◁ w ≫ eComp SSet.{v} a b₀ b₁

theorem mappingSpaceDiagram_const_edge (a : A _⦋0⦌) {b₀ b₁ : A _⦋0⦌} (e : Edge b₀ b₁) :
    (mappingSpaceDiagram (K := (Δ[1] : SSet.{v})) (SSet.const (opObjEquiv.symm a))
        (SSet.yonedaEquiv.symm e.edge)).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _))) =
      (spacesEdgeOfHom (X := kanHom a b₀) (Y := kanHom a b₁)
        (ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint e)))).edge := by
  have h₁ : (SSet.const (opObjEquiv.symm a) : (Δ[1] : SSet.{v}) ⟶ A.op) ≫ oppositeNerveUnit A =
      SSet.const ((coherentNerveVertexEquiv (O (RS A))).symm (op (printedYonedaObject a))) := by
    rw [SSet.const_comp, oppositeNerveUnit_vertex]
  rw [mappingSpaceDiagram, h₁]
  exact nerveHomDiagram_edge_postcompose (realizationSingularCategory_kanComplex A)
    (realizationSingularNerveEdge e) (singularEdgePoint e)
    (coherentNerveEdgeEquiv_realizationSingularNerveEdge e)

private theorem uliftFunctor_map_lift {T B C : SSet.{v}} (a : T ⟶ B) (b : T ⟶ C) :
    (SSet.uliftFunctor.{v + 1, v}).map (lift a b) =
      lift ((SSet.uliftFunctor.{v + 1, v}).map a) ((SSet.uliftFunctor.{v + 1, v}).map b) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} B C := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  apply Prod.ext
  · exact (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} B C) d)
        ⟨ULift.up (a.app d s.down), ULift.up (b.app d s.down)⟩)).symm
  · exact (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} B C) d)
        ⟨ULift.up (a.app d s.down), ULift.up (b.app d s.down)⟩)).symm

/-- `Map(f, z)` is postcomposition with the opposite edge in the mapping spaces of `Xᵒᵖ`. -/
theorem representedEdge_eq {X : SSet.{v}} (z : X _⦋0⦌) {x y : X _⦋0⦌} (e : Edge x y) :
    LocalEquivalences.representedEdge z (SSet.yonedaEquiv.symm e.edge) =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (X := kanHom (A := X.op) (opObjEquiv.symm z) (opObjEquiv.symm y))
        (Y := kanHom (A := X.op) (opObjEquiv.symm z) (opObjEquiv.symm x))
        (ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint (opEdge e))))).edge := by
  have hop : SSet.yonedaEquiv.symm (opEdge e).edge = edgeOp (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, edgeOp, yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]
    rfl
  have hm : mappingSpaceDiagram (K := (Δ[1] : SSet.{v}))
      (SSet.const (opObjEquiv.symm (opObjEquiv.symm z))) (SSet.yonedaEquiv.symm (opEdge e).edge) =
      (SSet.uliftFunctor.{v + 1, v}).map (lift (SSet.const (opObjEquiv.symm (opObjEquiv.symm z)))
        (SSet.yonedaEquiv.symm (opEdge e).edge)) ≫ printedYonedaMap X.op := by
    rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  have h : LocalEquivalences.representedEdge z (SSet.yonedaEquiv.symm e.edge) =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ mappingSpaceDiagram (K := (Δ[1] : SSet.{v}))
        (SSet.const (opObjEquiv.symm (opObjEquiv.symm z)))
          (SSet.yonedaEquiv.symm (opEdge e).edge) := by
    rw [hm, hop, LocalEquivalences.representedEdge, LocalEquivalences.representedBy,
      comp_evalAtVertex,
      printedYonedaEmbedding, uncurry_curry, uliftFunctor_map_lift]
    simp only [← Category.assoc]
    rfl
  rw [h]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact mappingSpaceDiagram_const_edge _ (opEdge e)

theorem mappingSpaceDiagram_edge_const {b₀ b₁ : A _⦋0⦌} (e : Edge b₀ b₁) (z : A _⦋0⦌) :
    (mappingSpaceDiagram (K := (Δ[1] : SSet.{v})) (opEdgeMap (SSet.yonedaEquiv.symm e.edge))
        (SSet.const z)).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _))) =
      (spacesEdgeOfHom (X := kanHom b₁ z) (Y := kanHom b₀ z)
        (ObjectProperty.homMk (precomposeVertex (singularEdgePoint e) _))).edge := by
  let r := realizationSingularNerveEdge e
  have h₁ : opEdgeMap (SSet.yonedaEquiv.symm e.edge) ≫ oppositeNerveUnit A = r.op.val := by
    rw [oppositeNerveUnit, ← Category.assoc, ← opEdgeMap_comp]
    rfl
  have h₂ : (SSet.const z : (Δ[1] : SSet.{v}) ⟶ A) ≫ realizationSingularNerveUnit A =
      SSet.const ((coherentNerveVertexEquiv (RS A)).symm (printedYonedaObject z)) := by
    rw [SSet.const_comp, realizationSingularNerveUnit_vertex]
  rw [mappingSpaceDiagram, h₁, h₂]
  exact nerveHomDiagram_edge_precompose (realizationSingularCategory_kanComplex A) _ r.op
    (singularEdgePoint e)
    ((coherentNerveEdgeEquiv_op r).trans (coherentNerveEdgeEquiv_realizationSingularNerveEdge e))

/-- `Map(x, g)` is precomposition with the opposite edge in the mapping spaces of `Xᵒᵖ`. -/
theorem corepresentedEdge_eq {X : SSet.{v}} (x : X _⦋0⦌) {a b : X _⦋0⦌} (g : Edge a b) :
    (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map
        (SSet.yonedaEquiv.symm g.edge) ≫ printedCovariantYonedaRestriction x =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (X := kanHom (A := X.op) (opObjEquiv.symm a) (opObjEquiv.symm x))
        (Y := kanHom (A := X.op) (opObjEquiv.symm b) (opObjEquiv.symm x))
        (ObjectProperty.homMk (precomposeVertex (singularEdgePoint (opEdge g)) _))).edge := by
  have hop : SSet.yonedaEquiv.symm g.edge ≫ (opFunctorCompOpFunctorIso.app X).inv =
      opEdgeMap (SSet.yonedaEquiv.symm (opEdge g).edge) := by
    apply SSet.yonedaEquiv.injective
    rw [opEdgeMap, yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  have hm : (SSet.uliftFunctor.{v + 1, v}).map (SSet.yonedaEquiv.symm g.edge) ≫
      printedCovariantYonedaRestriction x =
      mappingSpaceDiagram (K := (Δ[1] : SSet.{v}))
        (opEdgeMap (SSet.yonedaEquiv.symm (opEdge g).edge))
        (SSet.const (opObjEquiv.symm x)) := by
    rw [← hop, printedCovariantYonedaRestriction, ← Functor.map_comp_assoc,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, printedYonedaMap_eq_mappingSpaceDiagram,
      map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst]
    rfl
  rw [hm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact mappingSpaceDiagram_edge_const (opEdge g) _

/-! ### Section 2: transport from the coherent realization to Kan mapping spaces -/

/-- Postcomposition with a vertex is natural for simplicial functors. -/
theorem map_postcomposeVertex {B B' : SmallSimplicialCategory.{v}} (F : B ⟶ B') (a : B) {b c : B}
    (w : 𝟙_ SSet.{v} ⟶ (b ⟶[SSet.{v}] c)) :
    postcomposeVertex a w ≫ F.map a c =
      F.map a b ≫ postcomposeVertex (F.obj a) (w ≫ F.map b c) := by
  rw [postcomposeVertex, postcomposeVertex, Category.assoc, Category.assoc, F.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, rightUnitor_inv_naturality_assoc,
    tensorHom_def_assoc, whisker_exchange_assoc]

/-- In the enriched homotopy category, postcomposition with a vertex of a mapping space is
postcomposition with its homotopy class. -/
theorem map_postcomposeVertex_eq {B : SmallSimplicialCategory.{v}} (a : B) {b c : B}
    (w : 𝟙_ SSet.{v} ⟶ (b ⟶[SSet.{v}] c)) :
    (Q).map (postcomposeVertex a w) =
      homotopyHomPostcompose (C := simplicialGeometricHomotopyEnrichment B) a
        (Functor.LaxMonoidal.ε Q ≫ (Q).map w) := by
  change _ = (ρ_ _).inv ≫ _ ◁ (Functor.LaxMonoidal.ε Q ≫ (Q).map w) ≫
    Functor.LaxMonoidal.μ Q _ _ ≫ (Q).map (eComp SSet.{v} a b c)
  rw [postcomposeVertex, Functor.map_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc]

variable {M : SSet.{v}}

/-- The unit of the realization–singular adjunction on a mapping space. -/
abbrev unitHom (a b : M _⦋0⦌) :=
  (realizationSingularUnit M).map (RightMappingComparison.vertex R rv a)
    (RightMappingComparison.vertex R rv b)

theorem isIso_map_unitHom (a b : M _⦋0⦌) : IsIso ((Q).map (unitHom a b)) :=
  isIso_realizationSingularUnit_map M _ _

theorem unitHom_postcompose (a : M _⦋0⦌) {b c : M _⦋0⦌} (e : Edge b c) :
    (Q).map (unitHom a b) ≫
        (Q).map (postcomposeVertex (printedYonedaObject a) (singularEdgePoint e)) =
      postHom (ForgetEnrichment.of H (vtx M a))
          (ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)) ≫ (Q).map (unitHom a c) := by
  have hs := map_postcomposeVertex (realizationSingularUnit M)
    (RightMappingComparison.vertex R rv a)
    (realizedEdgePoint e)
  have hq := congrArg (Q).map hs
  rw [Functor.map_comp, Functor.map_comp, map_postcomposeVertex_eq] at hq
  rw [homotopyEnrichmentEdge_eq_realizedEdgePoint.{v} e]
  exact hq.symm

theorem unitHom_precompose {a b : M _⦋0⦌} (e : Edge a b) (c : M _⦋0⦌) :
    (Q).map (unitHom b c) ≫
        (Q).map (precomposeVertex (singularEdgePoint e) (printedYonedaObject c)) =
      preHom (ForgetEnrichment.homOf H (homotopyEnrichmentEdge e))
          (ForgetEnrichment.of H (vtx M c)) ≫ (Q).map (unitHom a c) := by
  have hs := map_precomposeVertex (realizationSingularUnit M) (realizedEdgePoint e)
    (RightMappingComparison.vertex R rv c)
  have hq := congrArg (Q).map hs
  rw [Functor.map_comp, Functor.map_comp, map_precomposeVertex_eq] at hq
  rw [homotopyEnrichmentEdge_eq_realizedEdgePoint.{v} e]
  exact hq.symm

theorem unitHom_homMap (F : M ⟶ M) (a b : M _⦋0⦌) :
    (Q).map (unitHom a b) ≫ (Q).map (homMap (realizationSingularFunctor F)
        (realizationSingularFunctor_obj F a) (realizationSingularFunctor_obj F b)) =
      homotopyHomMap F (x := a) (y := b) rfl rfl ≫
        (Q).map (unitHom (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)) := by
  have h := homMap_comp (realizationSingularUnit_naturality F)
    (a := RightMappingComparison.vertex R rv a) (b := RightMappingComparison.vertex R rv b) rfl rfl
    (realizationSingularFunctor_obj F _) (realizationSingularFunctor_obj F b)
    (realizationSingularFunctor_obj F _) (realizationSingularFunctor_obj F b)
  have h' := homMap_comp (F := (R).map F) (G := realizationSingularUnit M) rfl
    (a := RightMappingComparison.vertex R rv a) (b := RightMappingComparison.vertex R rv b)
    (RightMappingComparison.vertex_map R rv F _) (RightMappingComparison.vertex_map R rv F b)
    rfl rfl
    (realizationSingularFunctor_obj F _) (realizationSingularFunctor_obj F b)
  have e := h.trans h'.symm
  simp only [homMap, eqToHom_refl, Category.comp_id] at e
  refine ((Q).map_comp _ _).symm.trans (Eq.trans ?_ ((Q).map_comp _ _))
  exact congrArg (Q).map e

/-- Maps of Kan complexes with the same image in `H` give the same morphism of `spaces`. -/
theorem homMk_spacesEdgeOfHom_eq_of_map_eq {X Y : KanCat.{v}} {f g : X ⟶ Y}
    (h : (Q).map f.hom = (Q).map g.hom) :
    ho (spacesEdgeOfHom f) = ho (spacesEdgeOfHom g) := by
  let : Y.obj.KanComplex := Y.property
  let W := simplicialGeometricWeakEquivalences.{v}
  let K := toKanHomotopyCategory.{v}
  have hK := Localization.inverts K W
  let e := Localization.fac K hK Q
  have hfg : K.map f.hom = K.map g.hom := by
    rw [← NatIso.naturality_1 e f.hom, ← NatIso.naturality_1 e g.hom]
    simp only [Functor.comp_map, h]
  obtain ⟨Hm⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy f.hom g.hom).1 hfg
  let P : KanCat.{v} := KanCat.of ((ihom (Δ[1] : SSet.{v})).obj Y.obj)
  let ev (i : Fin 2) : P ⟶ Y := ObjectProperty.homMk (arrowEndpoint Y.obj i)
  let c : Y ⟶ P := ObjectProperty.homMk (curry (CartesianMonoidalCategory.snd _ _))
  have hc (i : Fin 2) : c ≫ ev i = 𝟙 Y := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj i = 𝟙 _
    rw [curry_arrowEndpoint, LeanFormalizations.Quasicategories.leftCylinderEndpoint,
      CartesianMonoidalCategory.lift_snd]
  have hc' (i : Fin 2) : ho (spacesEdgeOfHom c) ≫ ho (spacesEdgeOfHom (ev i)) = 𝟙 _ := by
    rw [← homMk_spacesEdgeOfHom_comp, hc, homMk_spacesEdgeOfHom_id]
  have := isIso_homMk_spacesEdgeOfHom (ev 0)
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (LeanFormalizations.Quasicategories.rlp_monomorphisms_sourceEndpoint Y.obj))
  have hev : ho (spacesEdgeOfHom (ev 0)) = ho (spacesEdgeOfHom (ev 1)) := by
    have h0 : ho (spacesEdgeOfHom c) = inv (ho (spacesEdgeOfHom (ev 0))) :=
      (cancel_mono (ho (spacesEdgeOfHom (ev 0)))).1 ((hc' 0).trans (IsIso.inv_hom_id _).symm)
    have h₁ := hc' 1
    rw [h0, IsIso.inv_comp_eq, Category.comp_id] at h₁
    exact h₁.symm
  let γ : X ⟶ P := ObjectProperty.homMk (curry ((β_ _ _).hom ≫ Hm.h))
  have hγ₀ : γ ≫ ev 0 = f := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj 0 = _
    rw [curry_arrowEndpoint]
    exact Hm.h₀
  have hγ₁ : γ ≫ ev 1 = g := by
    refine ObjectProperty.hom_ext _ ?_
    change curry _ ≫ arrowEndpoint Y.obj 1 = _
    rw [curry_arrowEndpoint]
    exact Hm.h₁
  rw [← hγ₀, ← hγ₁, homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp, hev]

/-! ### Section 3: the two triangles in the enriched homotopy category -/

private abbrev hMapV {D : SSet.{v}} (f : M ⟶ D) (x y : M _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

set_option backward.isDefEq.respectTransparency false in
private theorem postHom_map {D : SSet.{v}} (f : M ⟶ D) (z : M _⦋0⦌) {x y : M _⦋0⦌} (e : Edge x y) :
    postHom (eVertex M z) (eEdge e) ≫ hMapV f z y =
      hMapV f z x ≫ postHom (eVertex D (f.app (op ⦋0⦌) z)) (eEdge (e.map f)) := by
  unfold eEdge
  rw [← homotopyEnrichmentEdge_map]
  simp only [hMapV, homotopyHomMap_normalize]
  let F := SimplicialMap.homotopyEnrichedFunctor f
  have aux {a b c : SimplicialMap.homotopyEnrichment M}
      {a' b' c' : SimplicialMap.homotopyEnrichment D}
      (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c')
      (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
      postHom (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫
        (F.map a c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hc)) =
      (F.map a b ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hb)) ≫
        postHom (ForgetEnrichment.of H a') (ForgetEnrichment.homOf H
          (p ≫ (F.map b c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) hb hc)))) := by
    subst a' b' c'
    have h := LeanFormalizations.Quasicategories.EnrichedEquivalence.map_postcomp F
      (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p)
    change postHom (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫ F.map a c =
      F.map a b ≫ postHom (ForgetEnrichment.of H (F.obj a)) (ForgetEnrichment.homOf H
        (p ≫ F.map b c)) at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  exact aux (RightMappingComparison.vertex_map _ _ f z) (RightMappingComparison.vertex_map _ _ f x)
    (RightMappingComparison.vertex_map _ _ f y) (homotopyEnrichmentEdge e)

private theorem eEdge_comp_of_homMk {a b c : M _⦋0⦌} {e : Edge a b} {d : Edge b c} {k : Edge a c}
    (h : ho e ≫ ho d = ho k) : eEdge e ≫ eEdge d = eEdge k := by
  rw [eEdge_eq e, eEdge_eq d, eEdge_eq k]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp_assoc, h]

variable (F : M ⟶ M) (W : M ⊗ (Δ[1] : SSet.{v}) ⟶ M)
  (hW₀ : lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ W = F)
  (hW₁ : lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ W = 𝟙 M)
  (u : ∀ a : M _⦋0⦌, Edge (F.app (op ⦋0⦌) a) a)
  (hu : ∀ a : M _⦋0⦌, lift (SSet.const a) (𝟙 (Δ[1] : SSet.{v})) ≫ W =
    SSet.yonedaEquiv.symm (u a).edge)

set_option backward.isDefEq.respectTransparency false in
include hW₀ hW₁ hu in
/-- Naturality of the reversed unit on enriched Homs. -/
private theorem unit_naturality (a b : M _⦋0⦌) :
    hMapV F a b ≫ postHom (eVertex M (F.app (op ⦋0⦌) a)) (eEdge (u b)) =
      preHom (eEdge (u a)) (eVertex M b) := by
  have h := homotopyEnrichment_cylinder_naturality W F (𝟙 M) a b hW₀ hW₁ (u a) (u b) (hu a) (hu b)
  change hMapV F a b ≫ postHom (eVertex M (F.app (op ⦋0⦌) a)) (eEdge (u b)) =
    hMapV (𝟙 M) a b ≫ preHom (eEdge (u a)) (eVertex M b) at h
  rw [show hMapV (𝟙 M) a b = 𝟙 _ from hMap_id a b, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
include hW₀ hW₁ hu in
private theorem enriched_triangle₁ {G U V : M _⦋0⦌} (i : Edge V U) (x : Edge (F.app (op ⦋0⦌) U) V)
    (h₁ : ho (i.map F) ≫ ho x = ho (u V)) :
    postHom (eVertex M G) (eEdge i) ≫ hMapV F G U ≫
        postHom (eVertex M (F.app (op ⦋0⦌) G)) (eEdge x) =
      preHom (eEdge (u G)) (eVertex M V) := by
  rw [← Category.assoc, postHom_map, Category.assoc, ← eHomWhiskerLeft_comp,
    eEdge_comp_of_homMk h₁, unit_naturality F W hW₀ hW₁ u hu]

set_option backward.isDefEq.respectTransparency false in
include hW₀ hW₁ hu in
private theorem enriched_triangle₂ {G U V : M _⦋0⦌} (i : Edge V U) (x : Edge (F.app (op ⦋0⦌) U) V)
    (h₂ : ho x ≫ ho i = ho (u U)) :
    (hMapV F G U ≫ postHom (eVertex M (F.app (op ⦋0⦌) G)) (eEdge x)) ≫
        postHom (eVertex M (F.app (op ⦋0⦌) G)) (eEdge i) =
      preHom (eEdge (u G)) (eVertex M U) := by
  rw [Category.assoc, ← eHomWhiskerLeft_comp, eEdge_comp_of_homMk h₂,
    unit_naturality F W hW₀ hW₁ u hu]

/-! ### Section 4: the two triangles of Kan mapping spaces -/

/-- The diagonal map `Map(G, U) ⟶ Map(F G, F U) ⟶ Map(F G, V)` of Kan mapping spaces. -/
abbrev diagonalMap {G U V : M _⦋0⦌} (x : Edge (F.app (op ⦋0⦌) U) V) :
    (printedYonedaObject G ⟶[SSet.{v}] printedYonedaObject U) ⟶
      (printedYonedaObject (F.app (op ⦋0⦌) G) ⟶[SSet.{v}] printedYonedaObject V) :=
  homMap (realizationSingularFunctor F) (realizationSingularFunctor_obj F G)
      (realizationSingularFunctor_obj F U) ≫ postcomposeVertex _ (singularEdgePoint x)

set_option backward.isDefEq.respectTransparency false in
include hW₀ hW₁ hu in
private theorem kan_triangle₁ {G U V : M _⦋0⦌} (i : Edge V U) (x : Edge (F.app (op ⦋0⦌) U) V)
    (h₁ : ho (i.map F) ≫ ho x = ho (u V)) :
    (Q).map (postcomposeVertex (printedYonedaObject G) (singularEdgePoint i) ≫ diagonalMap F x) =
      (Q).map (precomposeVertex (singularEdgePoint (u G)) (printedYonedaObject V)) := by
  have := isIso_map_unitHom G V
  refine (cancel_epi ((Q).map (unitHom G V))).1 ?_
  rw [unitHom_precompose, ← enriched_triangle₁ F W hW₀ hW₁ u hu i x h₁, Functor.map_comp,
    Functor.map_comp, ← Category.assoc, unitHom_postcompose, Category.assoc, ← Category.assoc
      ((Q).map (unitHom G U)), unitHom_homMap, Category.assoc, unitHom_postcompose]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
include hW₀ hW₁ hu in
private theorem kan_triangle₂ {G U V : M _⦋0⦌} (i : Edge V U) (x : Edge (F.app (op ⦋0⦌) U) V)
    (h₂ : ho x ≫ ho i = ho (u U)) :
    (Q).map (diagonalMap (G := G) F x ≫
        postcomposeVertex (printedYonedaObject (F.app (op ⦋0⦌) G)) (singularEdgePoint i)) =
      (Q).map (precomposeVertex (singularEdgePoint (u G)) (printedYonedaObject U)) := by
  have := isIso_map_unitHom G U
  refine (cancel_epi ((Q).map (unitHom G U))).1 ?_
  rw [unitHom_precompose, ← enriched_triangle₂ F W hW₀ hW₁ u hu i x h₂, Functor.map_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (unitHom_homMap F G U), reassoc_of% (unitHom_postcompose (F.app (op ⦋0⦌) G) x),
    unitHom_postcompose]

end PlusDiagonalAux

/-! ### Section 5: HTT Remark 6.2.2.15 for an endofunctor with a unit -/

open PlusDiagonalAux in
/-- **The diagonal maps of HTT Remark 6.2.2.15, abstractly.** Let `η : 𝟙 ⟶ F` be a natural
transformation of endofunctors of `X`, let `i : U ⟶ V` and `x : V ⟶ F U` be edges with
`F i ∘ x ≃ η_V` and `x ∘ i ≃ η_U`. Then for every object `G` the map
`φ : Map(U, G) ⟶ Map(F U, F G) ⟶ Map(V, F G)` (apply `F`, precompose with `x`) satisfies
`φ ∘ i^* ≃ (η_G)_*` and `i^* ∘ φ ≃ (η_G)_*`, as 2-simplices of `𝒮`. -/
theorem exists_diagonal_triangles {X : SSet.{v}} (F : X ⟶ X) (η : SSet.Homotopy (𝟙 X) F)
    {U V : X _⦋0⦌} (i : Edge U V) (x : Edge V (F.app (op ⦋0⦌) U))
    (h₁ : ho x ≫ ho (i.map F) = ho (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy V))
    (h₂ : ho i ≫ ho x = ho (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy U))
    (G : X _⦋0⦌) :
    ∃ (φ : (Δ[1] : SSet.{v + 1}) ⟶ spaces.{v})
      (σ₁ σ₂ : (Δ[2] : SSet.{v + 1}) ⟶ spaces.{v}),
      stdSimplex.δ 2 ≫ σ₁ = LocalEquivalences.representedEdge G (SSet.yonedaEquiv.symm i.edge) ∧
      stdSimplex.δ 0 ≫ σ₁ = φ ∧
      stdSimplex.δ 1 ≫ σ₁ = (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map
        (SSet.yonedaEquiv.symm
          (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy G).edge) ≫
          printedCovariantYonedaRestriction V ∧
      stdSimplex.δ 2 ≫ σ₂ = φ ∧
      stdSimplex.δ 0 ≫ σ₂ = LocalEquivalences.representedEdge (F.app (op ⦋0⦌) G)
        (SSet.yonedaEquiv.symm i.edge) ∧
      stdSimplex.δ 1 ≫ σ₂ = (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map
        (SSet.yonedaEquiv.symm
          (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy G).edge) ≫
          printedCovariantYonedaRestriction U := by
  let c (z : X _⦋0⦌) : Edge z (F.app (op ⦋0⦌) z) :=
    Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy z
  -- The reversed cylinder on `Xᵒᵖ`, from `Fᵒᵖ` to the identity.
  let F' : X.op ⟶ X.op := opFunctor.map F
  let W' : X.op ⊗ (Δ[1] : SSet.{v}) ⟶ X.op := oppositeReversedCylinder η.h
  have hW₀ : lift (𝟙 X.op) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ W' = F' := by
    have h := oppositeReversedCylinder_zero η.h
    have e : coherentCylinderEndpoint X 1 = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint]
    rw [e, η.h₁] at h
    exact h
  have hW₁ : lift (𝟙 X.op) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ W' = 𝟙 X.op := by
    have h := oppositeReversedCylinder_one η.h
    have e : coherentCylinderEndpoint X 0 = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [coherentCylinderEndpoint]
    rw [e, η.h₀, opFunctor.map_id] at h
    exact h
  let u (a : X.op _⦋0⦌) : Edge (F'.app (op ⦋0⦌) a) a := opEdge (c (opObjEquiv a))
  have hop {a b : X _⦋0⦌} (e : Edge a b) :
      opEdgeMap (SSet.yonedaEquiv.symm e.edge) = SSet.yonedaEquiv.symm (opEdge e).edge := by
    apply SSet.yonedaEquiv.injective
    rw [opEdgeMap, yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hu (a : X.op _⦋0⦌) :
      lift (SSet.const a) (𝟙 (Δ[1] : SSet.{v})) ≫ W' = SSet.yonedaEquiv.symm (u a).edge := by
    refine (oppositeReversedCylinder_edge η.h (opObjEquiv a)).trans ?_
    rw [← simplicialHomotopy_component_yoneda]
    exact hop _
  have hflip {a b : X _⦋0⦌} (e : Edge a b) : edgeToOpFlip e = opEdge e := Edge.ext rfl
  have hopho {a b d : X _⦋0⦌} {e : Edge a b} {f : Edge b d} {g : Edge a d}
      (h : ho e ≫ ho f = ho g) : ho (opEdge f) ≫ ho (opEdge e) = ho (opEdge g) := by
    have h' := congrArg (opToOpHomotopy X).map (congrArg Quiver.Hom.op h)
    rw [op_comp, Functor.map_comp, opToOpHomotopy_map_homMk, opToOpHomotopy_map_homMk,
      opToOpHomotopy_map_homMk, hflip, hflip, hflip] at h'
    exact h'
  let i' : Edge (opObjEquiv.symm V) (opObjEquiv.symm U) := opEdge i
  let x' : Edge (F'.app (op ⦋0⦌) (opObjEquiv.symm U)) (opObjEquiv.symm V) := opEdge x
  have h₁' : ho (i'.map F') ≫ ho x' = ho (u (opObjEquiv.symm V)) := by
    have e : i'.map F' = opEdge (i.map F) := Edge.ext rfl
    rw [e]
    exact hopho h₁
  have h₂' : ho x' ≫ ho i' = ho (u (opObjEquiv.symm U)) := hopho h₂
  let G' : X.op _⦋0⦌ := opObjEquiv.symm G
  have k₁ := kan_triangle₁ F' W' hW₀ hW₁ u hu (G := G') i' x' h₁'
  have k₂ := kan_triangle₂ F' W' hW₀ hW₁ u hu (G := G') i' x' h₂'
  let A₁ : kanHom G' (opObjEquiv.symm V) ⟶ kanHom G' (opObjEquiv.symm U) :=
    ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint i'))
  let Φ : kanHom G' (opObjEquiv.symm U) ⟶ kanHom (F'.app (op ⦋0⦌) G') (opObjEquiv.symm V) :=
    ObjectProperty.homMk (diagonalMap F' x')
  let B₁ : kanHom G' (opObjEquiv.symm V) ⟶ kanHom (F'.app (op ⦋0⦌) G') (opObjEquiv.symm V) :=
    ObjectProperty.homMk (precomposeVertex (singularEdgePoint (u G')) _)
  let A₂ : kanHom (F'.app (op ⦋0⦌) G') (opObjEquiv.symm V) ⟶
      kanHom (F'.app (op ⦋0⦌) G') (opObjEquiv.symm U) :=
    ObjectProperty.homMk (postcomposeVertex _ (singularEdgePoint i'))
  let B₂ : kanHom G' (opObjEquiv.symm U) ⟶ kanHom (F'.app (op ⦋0⦌) G') (opObjEquiv.symm U) :=
    ObjectProperty.homMk (precomposeVertex (singularEdgePoint (u G')) _)
  have t₁ : ho (spacesEdgeOfHom A₁) ≫ ho (spacesEdgeOfHom Φ) = ho (spacesEdgeOfHom B₁) := by
    rw [← homMk_spacesEdgeOfHom_comp]
    exact homMk_spacesEdgeOfHom_eq_of_map_eq k₁
  have t₂ : ho (spacesEdgeOfHom Φ) ≫ ho (spacesEdgeOfHom A₂) = ho (spacesEdgeOfHom B₂) := by
    rw [← homMk_spacesEdgeOfHom_comp]
    exact homMk_spacesEdgeOfHom_eq_of_map_eq k₂
  obtain ⟨s₁⟩ := exists_compStruct_of_homMk_comp_eq t₁
  obtain ⟨s₂⟩ := exists_compStruct_of_homMk_comp_eq t₂
  have face {a b : spaces.{v} _⦋0⦌} {e : Edge a b} (j : Fin 3) (σ : spaces.{v} _⦋2⦌)
      (h : spaces.{v}.δ j σ = e.edge) :
      stdSimplex.δ j ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm e.edge := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  refine ⟨SSet.yonedaEquiv.symm (spacesEdgeOfHom Φ).edge, SSet.yonedaEquiv.symm s₁.simplex,
    SSet.yonedaEquiv.symm s₂.simplex, ?_, face 0 _ s₁.d₀, ?_, face 2 _ s₂.d₂, ?_, ?_⟩
  · rw [face 2 _ s₁.d₂, representedEdge_eq]
  · rw [face 1 _ s₁.d₁, corepresentedEdge_eq]
    rfl
  · rw [face 0 _ s₂.d₀, representedEdge_eq]
    rfl
  · rw [face 1 _ s₂.d₁, corepresentedEdge_eq]
    rfl


/-! ### Section 6: the plus unit as a homotopy -/

namespace PlusDiagonalAux

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_edge_end {A B : SSet.{v}} {f : A ⟶ B} {b : (Δ[0] : SSet.{v}) ⟶ Δ[1]}
    {k : (Δ[1] : SSet.{v}) ⟶ (ihom A).obj B} (hk : b ≫ k = SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv A B f)) {ι : A ⟶ A ⊗ (Δ[1] : SSet.{v})}
    (hι : A ◁ b = fst A (Δ[0] : SSet.{v}) ≫ ι) : ι ≫ uncurry k = f := by
  have h := congrArg uncurry hk
  rw [uncurry_natural_left, hι, uncurry_functionSpaceVertex, Category.assoc] at h
  have h' := congrArg (lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  simpa using h'

/-- The simplicial homotopy `f ⇒ g` named by an edge of the function space `Fun(A, B)`. -/
def edgeHomotopy {A B : SSet.{v}} {f g : A ⟶ B}
    (e : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g)) :
    SSet.Homotopy f g :=
  homotopyOfCylinder (uncurry (SSet.yonedaEquiv.symm e.edge))
  (by
    refine uncurry_edge_end ?_ (whiskerLeft_source A)
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.src_eq)
  (by
    refine uncurry_edge_end ?_ (whiskerLeft_target A)
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e.tgt_eq)

private theorem evalFunctionEdge_eq {A B : SSet.{v}} {f g : A ⟶ B}
    (e : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g)) (a : A _⦋0⦌) :
    CoveringSievePlus.evalFunctionEdge a e =
      Edge.ofSimplicialObjectHomotopy (edgeHomotopy e).toSimplicialObjectHomotopy a := by
  have : CoveringSievePlus.homotopyFunctionEdge (edgeHomotopy e) = e := by
    apply Edge.ext
    change SSet.yonedaEquiv (curry (uncurry _)) = _
    rw [curry_uncurry, Equiv.apply_symm_apply]
  rw [← CoveringSievePlus.evalFunctionEdge_homotopy, this]

theorem edgeTarget_edge {X : SSet.{v}} {a b : X _⦋0⦌} (e : Edge a b) :
    edgeTarget (SSet.yonedaEquiv.symm e.edge) = b := by
  have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = b := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  refine Eq.trans ?_ h
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

end PlusDiagonalAux

/-! ### Section 7: HTT Remark 6.2.2.15 for the plus construction -/

section Plus

variable {C : SSet.{v}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- A covering monomorphism `i : U ⟶ j(C)` as an edge of `P(C)`. -/
abbrev coveringEdge (i : (Δ[1] : SSet.{v + 1}) ⟶ presheaves C) :
    Edge (edgeSource i) (edgeTarget i) :=
  Edge.mk (SSet.yonedaEquiv i) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const])

/-- **The filler of HTT Remark 6.2.2.15.** For each covering monomorphism `i : U ⟶ j(C)` there is
`x : j(C) ⟶ U†` with `i† ∘ x ≃ u_{j(C)}` and `x ∘ i ≃ u_U` in the homotopy category of `P(C)`.
(In the printed remark, `x` is the point of `U†(C)` named by the identity of `U`.) -/
@[expose] def PlusFiller : Prop :=
  ∀ i ∈ coveringMonos J,
    ∃ x : Edge (edgeTarget i) ((CoveringSievePlus.plus J).app (op ⦋0⦌) (edgeSource i)),
      ho x ≫ ho ((coveringEdge i).map (CoveringSievePlus.plus J)) =
          ho (CoveringSievePlus.plusUnitAt J (edgeTarget i)) ∧
        ho (coveringEdge i) ≫ ho x = ho (CoveringSievePlus.plusUnitAt J (edgeSource i))

variable {J}

/-- **HTT Remark 6.2.2.15 from the filler.** Given the filler `x : j(C) ⟶ U†`, the composite
`φ : Map(U, G) ⟶ Map(U†, G†) ⟶ Map(j(C), G†)` satisfies `φ ∘ i^* ≃ (u_G)_*` and
`i^* ∘ φ ≃ (u_G)_*`. -/
theorem exists_plusDiagonal_of_plusFiller (hF : PlusFiller J) (G : (presheaves C) _⦋0⦌)
    (i : (Δ[1] : SSet.{v + 1}) ⟶ presheaves C) (hi : i ∈ coveringMonos J) :
    ∃ (φ : (Δ[1] : SSet.{v + 2}) ⟶ spaces.{v + 1})
      (σ₁ σ₂ : (Δ[2] : SSet.{v + 2}) ⟶ spaces.{v + 1}),
      stdSimplex.δ 2 ≫ σ₁ = LocalEquivalences.representedEdge G i ∧
      stdSimplex.δ 0 ≫ σ₁ = φ ∧
      stdSimplex.δ 1 ≫ σ₁ = (uliftStdIso.{v + 1, v + 2} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 2, v + 1}).map
          (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge) ≫
          printedCovariantYonedaRestriction (edgeTarget i) ∧
      stdSimplex.δ 2 ≫ σ₂ = φ ∧
      stdSimplex.δ 0 ≫ σ₂ = LocalEquivalences.representedEdge
        (edgeTarget (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge)) i ∧
      stdSimplex.δ 1 ≫ σ₂ = (uliftStdIso.{v + 1, v + 2} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 2, v + 1}).map
          (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J G).edge) ≫
          printedCovariantYonedaRestriction (edgeSource i) := by
  obtain ⟨x, h₁, h₂⟩ := hF i hi
  let η := PlusDiagonalAux.edgeHomotopy (CoveringSievePlus.plusUnit J)
  have hη (a : (presheaves C) _⦋0⦌) : CoveringSievePlus.plusUnitAt J a =
      Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy a :=
    PlusDiagonalAux.evalFunctionEdge_eq _ a
  simp only [hη] at h₁ h₂
  have := exists_diagonal_triangles (CoveringSievePlus.plus J) η (coveringEdge i) x h₁ h₂ G
  rw [show SSet.yonedaEquiv.symm (coveringEdge i).edge = i from Equiv.symm_apply_apply _ _]
    at this
  rw [hη, PlusDiagonalAux.edgeTarget_edge]
  exact this

end Plus

end

end HigherToposTheory
