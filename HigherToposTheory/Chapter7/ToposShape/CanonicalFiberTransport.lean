module

public import HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.LeftAdjointUniqueness
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import all HigherToposTheory.Chapter7.ToposShape.ShapeFunctor

/-!
# Canonical fiber comparisons for the universal fibration over `RTopᵒᵖ`

To prove that the coherent shape functor `RTop_{/𝒮} ⟶ Pro(𝒮)` agrees naturally on homotopy
categories with `shapeFunctor` and `shapeFunctorRTop` (HTT Remark 7.1.6.6), we strengthen
`ambientUniversalEdgePullback_areHomotopic` (`HigherToposTheory.Chapter6.UniversalCartesianTransport`)
so that the categorical equivalences on the two endpoint fibers are the fixed canonical maps
`ambientUniversalFiberComparison` rather than edge-dependent existentials.

This follows from the functoriality (identity and pasting laws) of
`coherentMarkedUnstraighteningPullbackIso`, proved directly from the universal property of
`Adjunction.rightAdjointUniq` and the pushout description of relative cones.

* `coherentMarkedUnstraighteningPullbackIso_id`: the base-change isomorphism along an identity
  square is `pullback.fst`.
* `coherentMarkedUnstraighteningPullbackIso_comp`: pasting two base-change isomorphisms along
  composable base maps `p : T ⟶ S`, `q : S ⟶ R` agrees with the base-change isomorphism along
  `p ≫ q`.
* `ambientUniversalEdgePullback_areHomotopic_canonical`: along any edge `e` of
  `ambientOppositeCatInfinity`, the pullback functor associated to `ambientUniversalProjection`
  intertwines `ambientUniversalFiberComparison` at the two endpoints with the universe lift of
  `ambientOppositeEdgeFunctor e`.
* `rTopFiberComparison`: the canonical categorical equivalence from `(vertexCarrier x.1)↑` to the
  strict fiber of `rTopUniversalProjection` over `opObjEquiv.symm x`.
* `areHomotopic_rTopFiberComparison_edgePullback` and
  `areHomotopic_rTopFiberComparison_edgePushout`: naturality of `rTopFiberComparison` with respect
  to associated right (pushforward) and left (inverse image) functors along any edge of `RTop`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-! ### Functoriality of `coherentMarkedUnstraighteningPullbackIso` -/

section PullbackIsoCoherence

set_option backward.isDefEq.respectTransparency false

private theorem adj_homEquiv_symm_comp_rightAdjointUniq
    {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₁ ≅ L₂)
    {X : C} {G : D} (f : X ⟶ R₁.obj G) :
    (adj₂.homEquiv X G).symm (f ≫ (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).hom.app G) =
      e.inv.app X ≫ (adj₁.homEquiv X G).symm f := by
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc,
    Adjunction.rightAdjointUniq_hom_app_counit]
  have hc : (adj₁.ofNatIsoLeft e).counit.app G = e.inv.app (R₁.obj G) ≫ adj₁.counit.app G := by
    simp [Adjunction.ofNatIsoLeft]
  rw [hc, e.inv.naturality_assoc, ← Adjunction.homEquiv_counit]

private theorem adj_comp_homEquiv_symm
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {X : C} {G : E} (m : X ⟶ R₁.obj (R₂.obj G)) :
    adj₂.homEquiv (L₁.obj X) G (((adj₁.comp adj₂).homEquiv X G).symm m) =
      (adj₁.homEquiv X (R₂.obj G)).symm m := by
  simp only [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit, Adjunction.comp_counit_app,
    CategoryTheory.Functor.comp_map, CategoryTheory.Functor.map_comp]
  have hc := adj₂.unit_naturality (adj₁.counit.app (R₂.obj G))
  dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj] at hc
  rw [← Category.assoc, adj₂.unit_naturality (L₁.map m), Category.assoc,
    ← Category.assoc (adj₂.unit.app _), hc,
    Category.assoc, adj₂.right_triangle_components, Category.comp_id]

private theorem adj_comp_homEquiv_symm_eq
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {X : C} {G : E} (m : X ⟶ R₁.obj (R₂.obj G)) :
    ((adj₁.comp adj₂).homEquiv X G).symm m =
      (adj₂.homEquiv (L₁.obj X) G).symm ((adj₁.homEquiv X (R₂.obj G)).symm m) := by
  apply (adj₂.homEquiv (L₁.obj X) G).injective
  rw [Equiv.apply_symm_apply]
  exact adj_comp_homEquiv_symm adj₁ adj₂ m

private theorem coherentMarkedUnstraighteningPullbackIso_eq
    {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (i : B ⟶ D)
    (φ : coherentRealization.obj T ⟶ B) (ψ : coherentRealization.obj S ⟶ D)
    (h : coherentRealization.map p ≫ ψ = φ ≫ i) :
    coherentMarkedUnstraighteningPullbackIso p i φ ψ h =
      Adjunction.rightAdjointUniq
        (((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).comp
          (coherentMarkedStraighteningAdjunction ψ)).ofNatIsoLeft
          (coherentMarkedStraighteningSourceChange p ψ ≪≫
            eqToIso (congrArg coherentMarkedStraighteningFunctor h) ≪≫
            coherentMarkedStraighteningTargetChange φ i))
        ((coherentMarkedStraighteningAdjunction φ).comp
          (MarkedSimplicialPresheafDiagram.extendAdjunction i)) := rfl

private theorem eqToIso_coherentMarkedStraightening_inv_hom
    {T : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    {k₁ k₂ : coherentRealization.obj T ⟶ D} (h : k₁ = k₂) (X : MarkedSSetOver T) :
    ((eqToIso (congrArg coherentMarkedStraighteningFunctor h)).inv.app X).hom =
      eqToHom (congrArg (fun k : coherentRealization.obj T ⟶ D ↦
        (coherentStraighteningFunctor k).obj (Over.mk X.hom.hom)) h.symm) := by
  subst h
  simp only [eqToIso_refl, Iso.refl_inv, NatTrans.id_app, eqToHom_refl]
  rfl

private theorem extendAdjunction_homEquiv_hom {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    (F : MarkedSimplicialPresheafDiagram B) (G : MarkedSimplicialPresheafDiagram D)
    (a : (MarkedSimplicialPresheafDiagram.extend i).obj F ⟶ G) :
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F G a).hom =
      (SimplicialPresheafDiagram.extendAdjunction i).homEquiv F.diagram G.diagram a.hom := rfl

private theorem markedTargetChange_inv_hom {S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (X : MarkedSSetOver S) :
    ((coherentMarkedStraighteningTargetChange φ i).inv.app X).hom =
      targetComparison φ i (Over.mk X.hom.hom) := rfl

private theorem markedSourceChange_inv_hom {T S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) (X : MarkedSSetOver T) :
    ((coherentMarkedStraighteningSourceChange p φ).inv.app X).hom =
      (coherentStraighteningSourceChange p φ).inv.app (Over.mk X.hom.hom) := rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coherentMarkedUnstraighteningPullbackIso_hom_transpose
    {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (i : B ⟶ D)
    (φ : coherentRealization.obj T ⟶ B) (ψ : coherentRealization.obj S ⟶ D)
    (h : coherentRealization.map p ≫ ψ = φ ≫ i)
    {X : MarkedSSetOver T} {G : MarkedSimplicialPresheafDiagram D}
    (f : X ⟶ (Over.pullback (MarkedSSet.sharp.map p)).obj
      ((coherentMarkedUnstraighteningFunctor ψ).obj G)) :
    (((coherentMarkedStraighteningAdjunction φ).homEquiv X
        ((MarkedSimplicialPresheafDiagram.restrict i).obj G)).symm
      (f ≫ (coherentMarkedUnstraighteningPullbackIso p i φ ψ h).hom.app G)).hom =
      targetUnit φ i (Over.mk X.hom.hom) ≫
        (SimplicialPresheafDiagram.restrict i).map
          (eqToHom (congrArg (fun k : coherentRealization.obj T ⟶ D ↦
              (coherentStraighteningFunctor k).obj (Over.mk X.hom.hom)) h.symm) ≫
            (coherentStraighteningSourceChange p ψ).inv.app (Over.mk X.hom.hom) ≫
            (((coherentMarkedStraighteningAdjunction ψ).homEquiv
              ((Over.map (MarkedSSet.sharp.map p)).obj X) G).symm
              (((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X _).symm f)).hom) := by
  let adj₁ := (Over.mapPullbackAdj (MarkedSSet.sharp.map p)).comp
    (coherentMarkedStraighteningAdjunction ψ)
  let adj₂ := (coherentMarkedStraighteningAdjunction φ).comp
    (MarkedSimplicialPresheafDiagram.extendAdjunction i)
  let e : Over.map (MarkedSSet.sharp.map p) ⋙ coherentMarkedStraighteningFunctor ψ ≅
      coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.extend i :=
    coherentMarkedStraighteningSourceChange p ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor h) ≪≫
      coherentMarkedStraighteningTargetChange φ i
  rw [coherentMarkedUnstraighteningPullbackIso_eq]
  have h1 := adj_homEquiv_symm_comp_rightAdjointUniq adj₁ adj₂ e f
  have h2 := congrArg (fun a ↦ ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv
      ((coherentMarkedStraighteningFunctor φ).obj X) G a).hom) h1
  have hL : ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv
      ((coherentMarkedStraighteningFunctor φ).obj X) G
      ((adj₂.homEquiv X G).symm
        (f ≫ (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).hom.app G))).hom =
      (((coherentMarkedStraighteningAdjunction φ).homEquiv X
        ((MarkedSimplicialPresheafDiagram.restrict i).obj G)).symm
        (f ≫ (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).hom.app G)).hom :=
    congrArg MarkedSimplicialPresheafDiagram.Hom.hom
      (adj_comp_homEquiv_symm (coherentMarkedStraighteningAdjunction φ)
        (MarkedSimplicialPresheafDiagram.extendAdjunction i) _)
  rw [hL] at h2
  refine h2.trans ?_
  rw [extendAdjunction_homEquiv_hom]
  have hInv : (e.inv.app X).hom =
      targetComparison φ i (Over.mk X.hom.hom) ≫
        eqToHom (congrArg (fun k : coherentRealization.obj T ⟶ D ↦
          (coherentStraighteningFunctor k).obj (Over.mk X.hom.hom)) h.symm) ≫
        ((coherentStraighteningSourceChange p ψ).inv.app (Over.mk X.hom.hom)) := by
    have hEinv : e.inv.app X =
        (coherentMarkedStraighteningTargetChange φ i).inv.app X ≫
          (eqToIso (congrArg coherentMarkedStraighteningFunctor h)).inv.app X ≫
          (coherentMarkedStraighteningSourceChange p ψ).inv.app X := by
      dsimp only [e]
      simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc]
    rw [hEinv]
    change ((coherentMarkedStraighteningTargetChange φ i).inv.app X).hom ≫
      (((eqToIso (congrArg coherentMarkedStraighteningFunctor h)).inv.app X).hom ≫
      ((coherentMarkedStraighteningSourceChange p ψ).inv.app X).hom) = _
    rw [markedTargetChange_inv_hom, eqToIso_coherentMarkedStraightening_inv_hom h X,
      markedSourceChange_inv_hom]
  have hCompHom : (e.inv.app X ≫ (adj₁.homEquiv X G).symm f).hom =
      (e.inv.app X).hom ≫ ((adj₁.homEquiv X G).symm f).hom := rfl
  rw [hCompHom, hInv, adj_comp_homEquiv_symm_eq (Over.mapPullbackAdj (MarkedSSet.sharp.map p))
    (coherentMarkedStraighteningAdjunction ψ) f, Category.assoc]
  refine (targetComparison_naturality_right φ i (Over.mk X.hom.hom) G.diagram _).trans ?_
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [targetHomEquiv_component, SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.restrict_component, targetUnit_component, Category.assoc]

private theorem eqToHom_diagramFromLeg_component {X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    {a b : coherentRealization.obj X ⟶ B} (e : a = b) (x : B) :
    SimplicialPresheafDiagram.component (eqToHom (congrArg diagramFromLeg e)) x =
      homMap (isoFromLeg e).hom
        (congrArg (fun k : B ⟶ coneFromLeg b ↦ k.obj x) (isoFromLeg_inr e))
        (congrArg (fun k ↦ k.obj (coherentConeVertex X)) (isoFromLeg_inl e)) :=
  diagramFromLeg_component_eqToHom e x

private theorem coherentStraighteningSourceChange_inv_component
    {T S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) (P : Over T) (x : B) :
    SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p φ).inv.app P) x =
      homMap (coherentRelativeConeSourceChange p φ P.hom).inv
        (congrArg (fun k : B ⟶ coherentRelativeCone (P.hom ≫ p) φ ↦ k.obj x)
          (isoFromLeg_inr (composeLeg p φ P).symm))
        (congrArg (fun k ↦ k.obj (coherentConeVertex P.left))
          (isoFromLeg_inl (composeLeg p φ P).symm)) :=
  diagramFromLeg_component_eqToHom (composeLeg p φ P).symm x

private theorem eqToHom_coherentStraighteningFunctor_component
    {T : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    {k₁ k₂ : coherentRealization.obj T ⟶ B} (hk : k₁ = k₂) (P : Over T) (x : B) :
    SimplicialPresheafDiagram.component
      (eqToHom (congrArg (fun k : coherentRealization.obj T ⟶ B ↦
        (coherentStraighteningFunctor k).obj P) hk)) x =
      homMap (isoFromLeg (congrArg (coherentRealization.map P.hom ≫ ·) hk)).hom
        (congrArg (fun k : B ⟶ coneFromLeg (coherentRealization.map P.hom ≫ k₂) ↦ k.obj x)
          (isoFromLeg_inr (congrArg (coherentRealization.map P.hom ≫ ·) hk)))
        (congrArg (fun k ↦ k.obj (coherentConeVertex P.left))
          (isoFromLeg_inl (congrArg (coherentRealization.map P.hom ≫ ·) hk))) := by
  subst hk
  rw [eqToHom_refl, SimplicialPresheafDiagram.component_id]
  change 𝟙 _ = homMap (EnrichedFunctor.id SSet.{u} _) rfl rfl
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coherentMarkedUnstraighteningPullbackIso_hom_component
    {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (i : B ⟶ D)
    (φ : coherentRealization.obj T ⟶ B) (ψ : coherentRealization.obj S ⟶ D)
    (h : coherentRealization.map p ≫ ψ = φ ≫ i)
    {X : MarkedSSetOver T} {G : MarkedSimplicialPresheafDiagram D}
    (f : X ⟶ (Over.pullback (MarkedSSet.sharp.map p)).obj
      ((coherentMarkedUnstraighteningFunctor ψ).obj G))
    (x : B) :
    SimplicialPresheafDiagram.component
      ((((coherentMarkedStraighteningAdjunction φ).homEquiv X
          ((MarkedSimplicialPresheafDiagram.restrict i).obj G)).symm
        (f ≫ (coherentMarkedUnstraighteningPullbackIso p i φ ψ h).hom.app G)).hom) x =
      homMap
        (coneTargetMap φ i X.hom.hom ≫
          (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm)).hom ≫
          (coherentRelativeConeSourceChange p ψ X.hom.hom).inv)
        (by
          have h1 := coneTargetMap_old φ i X.hom.hom x
          have h2 : ((isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm)).hom).obj
              ((coherentRelativeConeBase X.hom.hom (φ ≫ i)).obj (i.obj x)) =
              (pushout.inr (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
                (coherentRealization.map p ≫ ψ))).obj (i.obj x) :=
            congrArg (fun k : D ⟶ coneFromLeg (coherentRealization.map X.hom.hom ≫
                (coherentRealization.map p ≫ ψ)) ↦ k.obj (i.obj x))
              (isoFromLeg_inr (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm))
          have h3 : ((coherentRelativeConeSourceChange p ψ X.hom.hom).inv).obj
              ((pushout.inr (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
                (coherentRealization.map p ≫ ψ))).obj (i.obj x)) =
              (coherentRelativeConeBase (X.hom.hom ≫ p) ψ).obj (i.obj x) :=
            congrArg (fun k : D ⟶ coherentRelativeCone (X.hom.hom ≫ p) ψ ↦ k.obj (i.obj x))
              (isoFromLeg_inr (composeLeg p ψ (Over.mk X.hom.hom)).symm)
          change ((coherentRelativeConeSourceChange p ψ X.hom.hom).inv).obj
            (((isoFromLeg _).hom).obj ((coneTargetMap φ i X.hom.hom).obj _)) = _
          rw [h1, h2, h3]; rfl)
        (by
          have h1 := coneTargetMap_vertex φ i X.hom.hom
          have h2 : ((isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm)).hom).obj
              (coherentRelativeConeApex X.hom.hom (φ ≫ i)) =
              (pushout.inl (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
                (coherentRealization.map p ≫ ψ))).obj (coherentConeVertex X.left.obj) :=
            congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
              (isoFromLeg_inl (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm))
          have h3 : ((coherentRelativeConeSourceChange p ψ X.hom.hom).inv).obj
              ((pushout.inl (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
                (coherentRealization.map p ≫ ψ))).obj (coherentConeVertex X.left.obj)) =
              coherentRelativeConeApex (X.hom.hom ≫ p) ψ :=
            congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
              (isoFromLeg_inl (composeLeg p ψ (Over.mk X.hom.hom)).symm)
          change ((coherentRelativeConeSourceChange p ψ X.hom.hom).inv).obj
            (((isoFromLeg _).hom).obj ((coneTargetMap φ i X.hom.hom).obj _)) = _
          rw [h1, h2, h3]; rfl) ≫
      SimplicialPresheafDiagram.component
        ((((coherentMarkedStraighteningAdjunction ψ).homEquiv
          ((Over.map (MarkedSSet.sharp.map p)).obj X) G).symm
          (((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X _).symm f)).hom) (i.obj x) := by
  rw [coherentMarkedUnstraighteningPullbackIso_hom_transpose p i φ ψ h f,
    SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.restrict_component,
    SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
    targetUnit_component, eqToHom_coherentStraighteningFunctor_component h.symm,
    coherentStraighteningSourceChange_inv_component]
  simp only [← Category.assoc]
  congr 1
  let F₁ := coneTargetMap φ i X.hom.hom
  let F₂ := (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm)).hom
  let F₃ := (coherentRelativeConeSourceChange p ψ X.hom.hom).inv
  have h12_a : (F₁ ≫ F₂).obj ((coherentRelativeConeBase X.hom.hom φ).obj x) =
      (pushout.inr (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
        (coherentRealization.map p ≫ ψ))).obj (i.obj x) := by
    change F₂.obj (F₁.obj _) = _
    rw [coneTargetMap_old]
    exact congrArg (fun k : D ⟶ coneFromLeg (coherentRealization.map X.hom.hom ≫
      (coherentRealization.map p ≫ ψ)) ↦ k.obj (i.obj x))
      (isoFromLeg_inr (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm))
  have h12_b : (F₁ ≫ F₂).obj (coherentRelativeConeApex X.hom.hom φ) =
      (pushout.inl (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
        (coherentRealization.map p ≫ ψ))).obj (coherentConeVertex X.left.obj) := by
    change F₂.obj (F₁.obj _) = _
    rw [coneTargetMap_vertex]
    exact congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
      (isoFromLeg_inl (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm))
  have h12 := homMap_comp (F := F₁) (G := F₂) (H := F₁ ≫ F₂) rfl
    (coneTargetMap_old φ i X.hom.hom x) (coneTargetMap_vertex φ i X.hom.hom)
    (congrArg (fun k : D ⟶ coneFromLeg (coherentRealization.map X.hom.hom ≫
      (coherentRealization.map p ≫ ψ)) ↦ k.obj (i.obj x))
      (isoFromLeg_inr (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm)))
    (congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
      (isoFromLeg_inl (congrArg (coherentRealization.map X.hom.hom ≫ ·) h.symm)))
    h12_a h12_b
  have h3_a : F₃.obj ((pushout.inr (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
        (coherentRealization.map p ≫ ψ))).obj (i.obj x)) =
      (coherentRelativeConeBase (X.hom.hom ≫ p) ψ).obj (i.obj x) :=
    congrArg (fun k : D ⟶ coherentRelativeCone (X.hom.hom ≫ p) ψ ↦ k.obj (i.obj x))
      (isoFromLeg_inr (composeLeg p ψ (Over.mk X.hom.hom)).symm)
  have h3_b : F₃.obj ((pushout.inl (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
        (coherentRealization.map p ≫ ψ))).obj (coherentConeVertex X.left.obj)) =
      coherentRelativeConeApex (X.hom.hom ≫ p) ψ :=
    congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
      (isoFromLeg_inl (composeLeg p ψ (Over.mk X.hom.hom)).symm)
  have h123 := homMap_comp (F := F₁ ≫ F₂) (G := F₃) (H := (F₁ ≫ F₂) ≫ F₃) rfl
    h12_a h12_b h3_a h3_b
    (by change F₃.obj ((F₁ ≫ F₂).obj _) = _; rw [h12_a, h3_a])
    (by change F₃.obj ((F₁ ≫ F₂).obj _) = _; rw [h12_b, h3_b])
  change (homMap F₁ _ _ ≫ homMap F₂ _ _) ≫ homMap F₃ _ _ = homMap ((F₁ ≫ F₂) ≫ F₃) _ _
  rw [h12, h123]

/-- The canonical projection `pb_{𝟙 T} Y ⟶ Y` in `MarkedSSetOver`. -/
@[expose] def pullbackIdOver (T : SSet.{u}) (Y : MarkedSSetOver T) :
    (Over.pullback (MarkedSSet.sharp.map (𝟙 T))).obj Y ⟶ Y :=
  Over.homMk (pullback.fst Y.hom (MarkedSSet.sharp.map (𝟙 T)))
    (pullback.condition.trans (by
      change pullback.snd Y.hom (MarkedSSet.sharp.map (𝟙 T)) ≫ MarkedSSet.sharp.map (𝟙 T) =
        pullback.snd Y.hom (MarkedSSet.sharp.map (𝟙 T))
      rw [CategoryTheory.Functor.map_id, Category.comp_id]))

private theorem coherentRelativeConeSourceChange_inv_inl
    {X T S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) (r : X ⟶ T) :
    pushout.inl (oldLeg X) (coherentRealization.map r ≫ coherentRealization.map p ≫ φ) ≫
      (coherentRelativeConeSourceChange p φ r).inv =
    pushout.inl (oldLeg X) (coherentRealization.map (r ≫ p) ≫ φ) :=
  isoFromLeg_inl (composeLeg p φ (Over.mk r)).symm

private theorem coherentRelativeConeSourceChange_inv_base
    {X T S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) (r : X ⟶ T) :
    coherentRelativeConeBase r (coherentRealization.map p ≫ φ) ≫
      (coherentRelativeConeSourceChange p φ r).inv =
    coherentRelativeConeBase (r ≫ p) φ :=
  isoFromLeg_inr (composeLeg p φ (Over.mk r)).symm

private theorem restrictId_action_eq {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) (x y : B) :
    ((MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G).diagram.presheaf.action x y =
      G.diagram.presheaf.action x y := by
  change ((SimplicialPresheafDiagram.restrict (𝟙 B)).obj G.diagram).presheaf.action x y = _
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
  change (𝟙 (x ⟶[SSet.{u}] y)) ▷ G.diagram.presheaf.value y ≫ G.diagram.presheaf.action x y = _
  rw [id_whiskerRight, Category.id_comp]

private def restrictIdHom {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) :
    (MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G ⟶ G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := ((MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G).diagram.presheaf)
    (Q := G.diagram.presheaf)
    (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact restrictId_action_eq G x y)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := ((MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G).diagram.presheaf)
        (Q := G.diagram.presheaf) (fun _ ↦ 𝟙 _) _) x ∈ G.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

private def restrictIdInv {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) :
    G ⟶ (MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := G.diagram.presheaf)
    (Q := ((MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G).diagram.presheaf)
    (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact (restrictId_action_eq G x y).symm)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := G.diagram.presheaf)
        (Q := ((MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G).diagram.presheaf)
        (fun _ ↦ 𝟙 _) _) x ∈ G.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

/-- Strict isomorphism `(restrict (𝟙 B)).obj G ≅ G` with identity components. -/
def restrictIdIso {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) :
    (MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G ≅ G where
  hom := restrictIdHom G
  inv := restrictIdInv G
  hom_inv_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component ((restrictIdHom G).hom ≫ (restrictIdInv G).hom) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    have h1 : SimplicialPresheafDiagram.component (restrictIdHom G).hom x = 𝟙 _ := by
      dsimp only [restrictIdHom]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    have h2 : SimplicialPresheafDiagram.component (restrictIdInv G).hom x = 𝟙 _ := by
      dsimp only [restrictIdInv]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    rw [h1, h2, Category.id_comp]; rfl
  inv_hom_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component ((restrictIdInv G).hom ≫ (restrictIdHom G).hom) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    have h1 : SimplicialPresheafDiagram.component (restrictIdInv G).hom x = 𝟙 _ := by
      dsimp only [restrictIdInv]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    have h2 : SimplicialPresheafDiagram.component (restrictIdHom G).hom x = 𝟙 _ := by
      dsimp only [restrictIdHom]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    rw [h1, h2, Category.id_comp]; rfl

private theorem restrictIdIso_hom_component {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) (x : B) :
    SimplicialPresheafDiagram.component (restrictIdIso G).hom.hom x =
      𝟙 (G.diagram.presheaf.value x) := by
  dsimp only [restrictIdIso, restrictIdHom]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrictIdIso_inv_component {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) (x : B) :
    SimplicialPresheafDiagram.component (restrictIdIso G).inv.hom x =
      𝟙 (G.diagram.presheaf.value x) := by
  dsimp only [restrictIdIso, restrictIdInv]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem component_eqToHom_marked {B : SmallSimplicialCategory.{u}}
    {P Q : MarkedSimplicialPresheafDiagram B} (h : P = Q) (x : B) :
    SimplicialPresheafDiagram.component (eqToHom h).hom x =
      eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B ↦ R.diagram.presheaf.value x) h) := by
  subst h
  simp only [eqToHom_refl]
  exact SimplicialPresheafDiagram.component_id P.diagram x

private theorem restrictComp_action_eq {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) (G : MarkedSimplicialPresheafDiagram D) (x y : B) :
    ((MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G).diagram.presheaf.action x y =
      ((MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict j).obj G)).diagram.presheaf.action x y := by
  change ((SimplicialPresheafDiagram.restrict (i ≫ j)).obj G.diagram).presheaf.action x y =
    ((SimplicialPresheafDiagram.restrict i).obj
      ((SimplicialPresheafDiagram.restrict j).obj G.diagram)).presheaf.action x y
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
    SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
    SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
  change (i ≫ j).map x y ▷ G.diagram.presheaf.value (j.obj (i.obj y)) ≫
      G.diagram.presheaf.action (j.obj (i.obj x)) (j.obj (i.obj y)) =
    i.map x y ▷ G.diagram.presheaf.value (j.obj (i.obj y)) ≫
      j.map (i.obj x) (i.obj y) ▷ G.diagram.presheaf.value (j.obj (i.obj y)) ≫
      G.diagram.presheaf.action (j.obj (i.obj x)) (j.obj (i.obj y))
  rw [← comp_whiskerRight_assoc]
  rfl

private def restrictCompHom {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) (G : MarkedSimplicialPresheafDiagram D) :
    (MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G ⟶
      (MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict j).obj G) where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G).diagram.presheaf)
    (Q := ((MarkedSimplicialPresheafDiagram.restrict i).obj
      ((MarkedSimplicialPresheafDiagram.restrict j).obj G)).diagram.presheaf)
    (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact restrictComp_action_eq i j G x y)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G).diagram.presheaf)
        (Q := ((MarkedSimplicialPresheafDiagram.restrict i).obj
          ((MarkedSimplicialPresheafDiagram.restrict j).obj G)).diagram.presheaf)
        (fun _ ↦ 𝟙 _) _) x ∈ G.marked (j.obj (i.obj x))
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

private def restrictCompInv {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) (G : MarkedSimplicialPresheafDiagram D) :
    (MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict j).obj G) ⟶
      (MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (P := ((MarkedSimplicialPresheafDiagram.restrict i).obj
      ((MarkedSimplicialPresheafDiagram.restrict j).obj G)).diagram.presheaf)
    (Q := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G).diagram.presheaf)
    (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact (restrictComp_action_eq i j G x y).symm)
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := ((MarkedSimplicialPresheafDiagram.restrict i).obj
          ((MarkedSimplicialPresheafDiagram.restrict j).obj G)).diagram.presheaf)
        (Q := ((MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G).diagram.presheaf)
        (fun _ ↦ 𝟙 _) _) x ∈ G.marked ((i ≫ j).obj x)
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he

/-- Strict isomorphism `(restrict (i ≫ j)).obj G ≅ (restrict i).obj ((restrict j).obj G)`
with identity components. -/
def restrictCompIso {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) (G : MarkedSimplicialPresheafDiagram D) :
    (MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G ≅
      (MarkedSimplicialPresheafDiagram.restrict i).obj
        ((MarkedSimplicialPresheafDiagram.restrict j).obj G) where
  hom := restrictCompHom i j G
  inv := restrictCompInv i j G
  hom_inv_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component
      ((restrictCompHom i j G).hom ≫ (restrictCompInv i j G).hom) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    have h1 : SimplicialPresheafDiagram.component (restrictCompHom i j G).hom x = 𝟙 _ := by
      dsimp only [restrictCompHom]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    have h2 : SimplicialPresheafDiagram.component (restrictCompInv i j G).hom x = 𝟙 _ := by
      dsimp only [restrictCompInv]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    rw [h1, h2, Category.id_comp]; rfl
  inv_hom_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component
      ((restrictCompInv i j G).hom ≫ (restrictCompHom i j G).hom) x =
      SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    have h1 : SimplicialPresheafDiagram.component (restrictCompInv i j G).hom x = 𝟙 _ := by
      dsimp only [restrictCompInv]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    have h2 : SimplicialPresheafDiagram.component (restrictCompHom i j G).hom x = 𝟙 _ := by
      dsimp only [restrictCompHom]
      exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
    rw [h1, h2, Category.id_comp]; rfl

private theorem restrictCompIso_hom_component {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) (G : MarkedSimplicialPresheafDiagram D) (x : B) :
    SimplicialPresheafDiagram.component (restrictCompIso i j G).hom.hom x =
      𝟙 (G.diagram.presheaf.value (j.obj (i.obj x))) := by
  dsimp only [restrictCompIso, restrictCompHom]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrictCompIso_inv_component {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) (G : MarkedSimplicialPresheafDiagram D) (x : B) :
    SimplicialPresheafDiagram.component (restrictCompIso i j G).inv.hom x =
      𝟙 (G.diagram.presheaf.value (j.obj (i.obj x))) := by
  dsimp only [restrictCompIso, restrictCompInv]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Identity law for `coherentMarkedUnstraighteningPullbackIso`.** Pulling back along an
identity square agrees with the canonical projection `pullback.fst`. -/
theorem coherentMarkedUnstraighteningPullbackIso_id
    {T : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj T ⟶ B)
    (h : coherentRealization.map (𝟙 T) ≫ φ = φ ≫ 𝟙 B)
    (G : MarkedSimplicialPresheafDiagram B) :
    (coherentMarkedUnstraighteningPullbackIso (𝟙 T) (𝟙 B) φ φ h).hom.app G ≫
      (coherentMarkedUnstraighteningFunctor φ).map (restrictIdIso G).hom =
      pullbackIdOver T ((coherentMarkedUnstraighteningFunctor φ).obj G) := by
  let Y := (coherentMarkedUnstraighteningFunctor φ).obj G
  let X := (Over.pullback (MarkedSSet.sharp.map (𝟙 T))).obj Y
  apply ((coherentMarkedStraighteningAdjunction φ).homEquiv X G).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  change SimplicialPresheafDiagram.component
    ((((coherentMarkedStraighteningAdjunction φ).homEquiv X
      ((MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj G)).symm
        ((coherentMarkedUnstraighteningPullbackIso (𝟙 T) (𝟙 B) φ φ h).hom.app G)).hom ≫
      (restrictIdIso G).hom.hom) x = _
  have hL := coherentMarkedUnstraighteningPullbackIso_hom_component (𝟙 T) (𝟙 B) φ φ h (𝟙 X) x
  rw [Category.id_comp] at hL
  rw [SimplicialPresheafDiagram.component_comp, hL, restrictIdIso_hom_component]
  refine (Category.comp_id _).trans ?_
  let m : (Over.map (MarkedSSet.sharp.map (𝟙 T))).obj X ⟶ Y :=
    ((Over.mapPullbackAdj (MarkedSSet.sharp.map (𝟙 T))).homEquiv X Y).symm (𝟙 X)
  let idCast : X ⟶ (Over.map (MarkedSSet.sharp.map (𝟙 T))).obj X :=
    Over.homMk (𝟙 X.left) (by
      apply MarkedSSet.hom_ext
      change (𝟙 X.left.obj) ≫ X.hom.hom ≫ 𝟙 T = X.hom.hom
      rw [Category.id_comp, Category.comp_id])
  have hm : idCast ≫ m = pullbackIdOver T Y := by
    apply Over.OverMorphism.ext
    change 𝟙 X.left ≫ pullback.fst Y.hom (MarkedSSet.sharp.map (𝟙 T)) =
      pullback.fst Y.hom (MarkedSSet.sharp.map (𝟙 T))
    exact Category.id_comp _
  have hR : ((coherentMarkedStraighteningAdjunction φ).homEquiv X G).symm (pullbackIdOver T Y) =
      (coherentMarkedStraighteningFunctor φ).map idCast ≫
        ((coherentMarkedStraighteningAdjunction φ).homEquiv _ G).symm m := by
    rw [← hm, Adjunction.homEquiv_naturality_left_symm]
  rw [hR]
  let idCastOver : Over.mk X.hom.hom ⟶ Over.mk (X.hom.hom ≫ 𝟙 T) :=
    Over.homMk (𝟙 X.left.obj) (by simp)
  have hMapIdCast : ((coherentMarkedStraighteningFunctor φ).map idCast).hom =
      (coherentStraighteningFunctor φ).map idCastOver := rfl
  change _ = SimplicialPresheafDiagram.component
    (((coherentMarkedStraighteningFunctor φ).map idCast).hom ≫
      (((coherentMarkedStraighteningAdjunction φ).homEquiv _ G).symm m).hom) x
  rw [hMapIdCast, SimplicialPresheafDiagram.component_comp,
    coherentStraighteningFunctor_map_component]
  congr 1
  congr 1
  apply pushout.hom_ext
  · change (coneFree X.hom.hom φ ≫ coneTargetMap φ (𝟙 B) X.hom.hom) ≫
      (isoFromLeg _).hom ≫ (coherentRelativeConeSourceChange (𝟙 T) φ X.hom.hom).inv =
      pushout.inl _ _ ≫ coherentRelativeConeMap (𝟙 X.left.obj) _ φ
    rw [coneTargetMap_free, ← Category.assoc, isoFromLeg_inl,
      coherentRelativeConeSourceChange_inv_inl, coherentRelativeConeMap_coneLeg]
    have hId : coherentRealization.map (simplicialJoinBifunctor.map
        (𝟙 X.left.obj ×ₘ 𝟙 (Δ[0] : SSet.{u}))) = 𝟙 _ := by
      change coherentRealization.map (simplicialJoinBifunctor.map (𝟙 (X.left.obj, (Δ[0] : SSet.{u})))) = 𝟙 _
      rw [simplicialJoinBifunctor.map_id, coherentRealization.map_id]
    rw [hId, Category.id_comp]
  · change (coherentRelativeConeBase X.hom.hom φ ≫ coneTargetMap φ (𝟙 B) X.hom.hom) ≫
      (isoFromLeg _).hom ≫ (coherentRelativeConeSourceChange (𝟙 T) φ X.hom.hom).inv =
      coherentRelativeConeBase X.hom.hom φ ≫ coherentRelativeConeMap (𝟙 X.left.obj) _ φ
    rw [coneTargetMap_base, Category.id_comp, ← Category.assoc, isoFromLeg_inr,
      coherentRelativeConeSourceChange_inv_base, coherentRelativeConeMap_base]

/-- The canonical pasting morphism `pb_{p ≫ q} Y ⟶ pb_p (pb_q Y)` in `MarkedSSetOver`. -/
@[expose] def pullbackCompOver {T S R : SSet.{u}} (p : T ⟶ S) (q : S ⟶ R)
    (Y : MarkedSSetOver R) :
    (Over.pullback (MarkedSSet.sharp.map (p ≫ q))).obj Y ⟶
      (Over.pullback (MarkedSSet.sharp.map p)).obj
        ((Over.pullback (MarkedSSet.sharp.map q)).obj Y) :=
  Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst Y.hom (MarkedSSet.sharp.map (p ≫ q)))
        (pullback.snd Y.hom (MarkedSSet.sharp.map (p ≫ q)) ≫ MarkedSSet.sharp.map p)
        (by rw [pullback.condition, Category.assoc, ← Functor.map_comp]))
      (pullback.snd Y.hom (MarkedSSet.sharp.map (p ≫ q)))
      (pullback.lift_snd _ _ _))
    (pullback.lift_snd _ _ _)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Pasting law for `coherentMarkedUnstraighteningPullbackIso`.** Iterated base change along
`p : T ⟶ S` and `q : S ⟶ R` coincides with direct base change along `p ≫ q`. -/
theorem coherentMarkedUnstraighteningPullbackIso_comp
    {T S R : SSet.{u}} {B C D : SmallSimplicialCategory.{u}}
    (p : T ⟶ S) (q : S ⟶ R) (i : B ⟶ C) (j : C ⟶ D)
    (φ : coherentRealization.obj T ⟶ B)
    (χ : coherentRealization.obj S ⟶ C)
    (ψ : coherentRealization.obj R ⟶ D)
    (h₁ : coherentRealization.map p ≫ χ = φ ≫ i)
    (h₂ : coherentRealization.map q ≫ ψ = χ ≫ j)
    (h₁₂ : coherentRealization.map (p ≫ q) ≫ ψ = φ ≫ (i ≫ j))
    (G : MarkedSimplicialPresheafDiagram D) :
    pullbackCompOver p q ((coherentMarkedUnstraighteningFunctor ψ).obj G) ≫
      (Over.pullback (MarkedSSet.sharp.map p)).map
        ((coherentMarkedUnstraighteningPullbackIso q j χ ψ h₂).hom.app G) ≫
      (coherentMarkedUnstraighteningPullbackIso p i φ χ h₁).hom.app
        ((MarkedSimplicialPresheafDiagram.restrict j).obj G) =
      (coherentMarkedUnstraighteningPullbackIso (p ≫ q) (i ≫ j) φ ψ h₁₂).hom.app G ≫
        (coherentMarkedUnstraighteningFunctor φ).map (restrictCompIso i j G).hom := by
  let Y := (coherentMarkedUnstraighteningFunctor ψ).obj G
  let X := (Over.pullback (MarkedSSet.sharp.map (p ≫ q))).obj Y
  apply ((coherentMarkedStraighteningAdjunction φ).homEquiv X
    ((MarkedSimplicialPresheafDiagram.restrict i).obj
      ((MarkedSimplicialPresheafDiagram.restrict j).obj G))).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  change _ = SimplicialPresheafDiagram.component
    ((((coherentMarkedStraighteningAdjunction φ).homEquiv X
      ((MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G)).symm
        ((coherentMarkedUnstraighteningPullbackIso (p ≫ q) (i ≫ j) φ ψ h₁₂).hom.app G)).hom ≫
      (restrictCompIso i j G).hom.hom) x
  have hRHS := coherentMarkedUnstraighteningPullbackIso_hom_component (p ≫ q) (i ≫ j) φ ψ h₁₂ (𝟙 X) x
  rw [Category.id_comp] at hRHS
  rw [SimplicialPresheafDiagram.component_comp, hRHS, restrictCompIso_hom_component]
  refine Eq.trans ?_ (Category.comp_id _).symm
  let f₁ := pullbackCompOver p q Y ≫
    (Over.pullback (MarkedSSet.sharp.map p)).map
      ((coherentMarkedUnstraighteningPullbackIso q j χ ψ h₂).hom.app G)
  have hLHS1 := coherentMarkedUnstraighteningPullbackIso_hom_component p i φ χ h₁ f₁ x
  change SimplicialPresheafDiagram.component
    ((((coherentMarkedStraighteningAdjunction φ).homEquiv X _).symm
      (f₁ ≫ (coherentMarkedUnstraighteningPullbackIso p i φ χ h₁).hom.app _)).hom) x = _
  rw [hLHS1]
  have hf₁ : ((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X
      ((coherentMarkedUnstraighteningFunctor χ).obj
        ((MarkedSimplicialPresheafDiagram.restrict j).obj G))).symm f₁ =
      ((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X
        ((Over.pullback (MarkedSSet.sharp.map q)).obj Y)).symm (pullbackCompOver p q Y) ≫
        (coherentMarkedUnstraighteningPullbackIso q j χ ψ h₂).hom.app G := by
    dsimp only [f₁]
    rw [Adjunction.homEquiv_naturality_right_symm]
  rw [hf₁]
  let f₂ := ((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv X _).symm (pullbackCompOver p q Y)
  have hLHS2 := coherentMarkedUnstraighteningPullbackIso_hom_component q j χ ψ h₂ f₂ (i.obj x)
  rw [hLHS2, ← Category.assoc]
  -- Compare the underlying morphisms into `Y`: both are `pullback.fst Y.hom (sharp (p ≫ q))`.
  let Xpq : MarkedSSetOver R := (Over.map (MarkedSSet.sharp.map (p ≫ q))).obj X
  let Xp_q : MarkedSSetOver R :=
    (Over.map (MarkedSSet.sharp.map q)).obj ((Over.map (MarkedSSet.sharp.map p)).obj X)
  let eAssoc : Xp_q ⟶ Xpq := Over.homMk (𝟙 X.left) (by
    change 𝟙 X.left ≫ X.hom ≫ MarkedSSet.sharp.map (p ≫ q) =
      (X.hom ≫ MarkedSSet.sharp.map p) ≫ MarkedSSet.sharp.map q
    rw [Category.id_comp, Functor.map_comp, Category.assoc])
  have hmEq : ((Over.mapPullbackAdj (MarkedSSet.sharp.map q)).homEquiv _ Y).symm f₂ =
      eAssoc ≫ ((Over.mapPullbackAdj (MarkedSSet.sharp.map (p ≫ q))).homEquiv X Y).symm (𝟙 X) := by
    apply Over.OverMorphism.ext
    change (pullback.lift (pullback.lift (pullback.fst _ _) _ _) _ _ ≫ pullback.fst _ _) ≫
      pullback.fst _ _ = 𝟙 X.left ≫ pullback.fst _ _
    rw [pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  rw [hmEq, Adjunction.homEquiv_naturality_left_symm]
  let eAssocOver : Over.mk ((X.hom.hom ≫ p) ≫ q) ⟶ Over.mk (X.hom.hom ≫ (p ≫ q)) :=
    Over.homMk (𝟙 X.left.obj) (by simp)
  have hMapEAssoc : ((coherentMarkedStraighteningFunctor ψ).map eAssoc).hom =
      (coherentStraighteningFunctor ψ).map eAssocOver := rfl
  change _ ≫ SimplicialPresheafDiagram.component
      (((coherentMarkedStraighteningFunctor ψ).map eAssoc).hom ≫
        (((coherentMarkedStraighteningAdjunction ψ).homEquiv Xpq G).symm _).hom) (j.obj (i.obj x)) = _
  rw [hMapEAssoc, SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component,
    ← Category.assoc]
  congr 1
  let A₁ := coneTargetMap φ i X.hom.hom ≫
    (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h₁.symm)).hom ≫
    (coherentRelativeConeSourceChange p χ X.hom.hom).inv
  let A₂ := coneTargetMap χ j (X.hom.hom ≫ p) ≫
    (isoFromLeg (congrArg (coherentRealization.map (X.hom.hom ≫ p) ≫ ·) h₂.symm)).hom ≫
    (coherentRelativeConeSourceChange q ψ (X.hom.hom ≫ p)).inv
  let A₃ := coherentRelativeConeMap (𝟙 X.left.obj)
    (show 𝟙 X.left.obj ≫ X.hom.hom ≫ (p ≫ q) = (X.hom.hom ≫ p) ≫ q by
      rw [Category.id_comp, Category.assoc]) ψ
  have hA1_a : A₁.obj ((coherentRelativeConeBase X.hom.hom φ).obj x) =
      (coherentRelativeConeBase (X.hom.hom ≫ p) χ).obj (i.obj x) := by
    change (coherentRelativeConeSourceChange p χ X.hom.hom).inv.obj
      ((isoFromLeg _).hom.obj ((coneTargetMap φ i X.hom.hom).obj _)) = _
    rw [coneTargetMap_old]
    have ha : (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h₁.symm)).hom.obj
        ((coherentRelativeConeBase X.hom.hom (φ ≫ i)).obj (i.obj x)) =
        (pushout.inr (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
          (coherentRealization.map p ≫ χ))).obj (i.obj x) :=
      congrArg (fun k : C ⟶ coneFromLeg (coherentRealization.map X.hom.hom ≫
        (coherentRealization.map p ≫ χ)) ↦ k.obj (i.obj x))
        (isoFromLeg_inr (congrArg (coherentRealization.map X.hom.hom ≫ ·) h₁.symm))
    have hb : (coherentRelativeConeSourceChange p χ X.hom.hom).inv.obj
        ((pushout.inr (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
          (coherentRealization.map p ≫ χ))).obj (i.obj x)) =
        (coherentRelativeConeBase (X.hom.hom ≫ p) χ).obj (i.obj x) :=
      congrArg (fun k : C ⟶ coherentRelativeCone (X.hom.hom ≫ p) χ ↦ k.obj (i.obj x))
        (isoFromLeg_inr (composeLeg p χ (Over.mk X.hom.hom)).symm)
    rw [ha, hb]
  have hA1_b : A₁.obj (coherentRelativeConeApex X.hom.hom φ) =
      coherentRelativeConeApex (X.hom.hom ≫ p) χ := by
    change (coherentRelativeConeSourceChange p χ X.hom.hom).inv.obj
      ((isoFromLeg _).hom.obj ((coneTargetMap φ i X.hom.hom).obj _)) = _
    rw [coneTargetMap_vertex]
    have ha : (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h₁.symm)).hom.obj
        (coherentRelativeConeApex X.hom.hom (φ ≫ i)) =
        (pushout.inl (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
          (coherentRealization.map p ≫ χ))).obj (coherentConeVertex X.left.obj) :=
      congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
        (isoFromLeg_inl (congrArg (coherentRealization.map X.hom.hom ≫ ·) h₁.symm))
    have hb : (coherentRelativeConeSourceChange p χ X.hom.hom).inv.obj
        ((pushout.inl (oldLeg X.left.obj) (coherentRealization.map X.hom.hom ≫
          (coherentRealization.map p ≫ χ))).obj (coherentConeVertex X.left.obj)) =
        coherentRelativeConeApex (X.hom.hom ≫ p) χ :=
      congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
        (isoFromLeg_inl (composeLeg p χ (Over.mk X.hom.hom)).symm)
    rw [ha, hb]
  have hA2_a : A₂.obj ((coherentRelativeConeBase (X.hom.hom ≫ p) χ).obj (i.obj x)) =
      (coherentRelativeConeBase ((X.hom.hom ≫ p) ≫ q) ψ).obj (j.obj (i.obj x)) := by
    change (coherentRelativeConeSourceChange q ψ (X.hom.hom ≫ p)).inv.obj
      ((isoFromLeg _).hom.obj ((coneTargetMap χ j (X.hom.hom ≫ p)).obj _)) = _
    rw [coneTargetMap_old]
    have hc : (isoFromLeg (congrArg (coherentRealization.map (X.hom.hom ≫ p) ≫ ·) h₂.symm)).hom.obj
        ((coherentRelativeConeBase (X.hom.hom ≫ p) (χ ≫ j)).obj (j.obj (i.obj x))) =
        (pushout.inr (oldLeg X.left.obj) (coherentRealization.map (X.hom.hom ≫ p) ≫
          (coherentRealization.map q ≫ ψ))).obj (j.obj (i.obj x)) :=
      congrArg (fun k : D ⟶ coneFromLeg (coherentRealization.map (X.hom.hom ≫ p) ≫
        (coherentRealization.map q ≫ ψ)) ↦ k.obj (j.obj (i.obj x)))
        (isoFromLeg_inr (congrArg (coherentRealization.map (X.hom.hom ≫ p) ≫ ·) h₂.symm))
    have hd : (coherentRelativeConeSourceChange q ψ (X.hom.hom ≫ p)).inv.obj
        ((pushout.inr (oldLeg X.left.obj) (coherentRealization.map (X.hom.hom ≫ p) ≫
          (coherentRealization.map q ≫ ψ))).obj (j.obj (i.obj x))) =
        (coherentRelativeConeBase ((X.hom.hom ≫ p) ≫ q) ψ).obj (j.obj (i.obj x)) :=
      congrArg (fun k : D ⟶ coherentRelativeCone ((X.hom.hom ≫ p) ≫ q) ψ ↦ k.obj (j.obj (i.obj x)))
        (isoFromLeg_inr (composeLeg q ψ (Over.mk (X.hom.hom ≫ p))).symm)
    rw [hc, hd]
  have hA2_b : A₂.obj (coherentRelativeConeApex (X.hom.hom ≫ p) χ) =
      coherentRelativeConeApex ((X.hom.hom ≫ p) ≫ q) ψ := by
    change (coherentRelativeConeSourceChange q ψ (X.hom.hom ≫ p)).inv.obj
      ((isoFromLeg _).hom.obj ((coneTargetMap χ j (X.hom.hom ≫ p)).obj _)) = _
    rw [coneTargetMap_vertex]
    have hc : (isoFromLeg (congrArg (coherentRealization.map (X.hom.hom ≫ p) ≫ ·) h₂.symm)).hom.obj
        (coherentRelativeConeApex (X.hom.hom ≫ p) (χ ≫ j)) =
        (pushout.inl (oldLeg X.left.obj) (coherentRealization.map (X.hom.hom ≫ p) ≫
          (coherentRealization.map q ≫ ψ))).obj (coherentConeVertex X.left.obj) :=
      congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
        (isoFromLeg_inl (congrArg (coherentRealization.map (X.hom.hom ≫ p) ≫ ·) h₂.symm))
    have hd : (coherentRelativeConeSourceChange q ψ (X.hom.hom ≫ p)).inv.obj
        ((pushout.inl (oldLeg X.left.obj) (coherentRealization.map (X.hom.hom ≫ p) ≫
          (coherentRealization.map q ≫ ψ))).obj (coherentConeVertex X.left.obj)) =
        coherentRelativeConeApex ((X.hom.hom ≫ p) ≫ q) ψ :=
      congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
        (isoFromLeg_inl (composeLeg q ψ (Over.mk (X.hom.hom ≫ p))).symm)
    rw [hc, hd]
  have hA12_a : (A₁ ≫ A₂).obj ((coherentRelativeConeBase X.hom.hom φ).obj x) =
      (coherentRelativeConeBase ((X.hom.hom ≫ p) ≫ q) ψ).obj (j.obj (i.obj x)) := by
    change A₂.obj (A₁.obj _) = _; rw [hA1_a, hA2_a]
  have hA12_b : (A₁ ≫ A₂).obj (coherentRelativeConeApex X.hom.hom φ) =
      coherentRelativeConeApex ((X.hom.hom ≫ p) ≫ q) ψ := by
    change A₂.obj (A₁.obj _) = _; rw [hA1_b, hA2_b]
  have hA3_a : A₃.obj ((coherentRelativeConeBase ((X.hom.hom ≫ p) ≫ q) ψ).obj (j.obj (i.obj x))) =
      (coherentRelativeConeBase (X.hom.hom ≫ (p ≫ q)) ψ).obj (j.obj (i.obj x)) :=
    congrArg (fun k : D ⟶ coherentRelativeCone (X.hom.hom ≫ (p ≫ q)) ψ ↦ k.obj (j.obj (i.obj x)))
      (coherentRelativeConeMap_base (𝟙 X.left.obj) _ ψ)
  have hA3_b : A₃.obj (coherentRelativeConeApex ((X.hom.hom ≫ p) ≫ q) ψ) =
      coherentRelativeConeApex (X.hom.hom ≫ (p ≫ q)) ψ :=
    coherentRelativeConeMap_apex ψ (𝟙 X.left.obj) _
  have h12 := homMap_comp (F := A₁) (G := A₂) (H := A₁ ≫ A₂) rfl hA1_a hA1_b hA2_a hA2_b
    hA12_a hA12_b
  have h123 := homMap_comp (F := A₁ ≫ A₂) (G := A₃) (H := (A₁ ≫ A₂) ≫ A₃) rfl
    hA12_a hA12_b hA3_a hA3_b
    (by change A₃.obj ((A₁ ≫ A₂).obj _) = _; rw [hA12_a, hA3_a])
    (by change A₃.obj ((A₁ ≫ A₂).obj _) = _; rw [hA12_b, hA3_b])
  change (homMap A₁ hA1_a hA1_b ≫ homMap A₂ hA2_a hA2_b) ≫ homMap A₃ hA3_a hA3_b = _
  rw [h12, h123]
  congr 1
  apply pushout.hom_ext
  · dsimp only [A₁, A₂, A₃]
    simp only [← Category.assoc]
    rw [coneTargetMap_free, isoFromLeg_inl, coherentRelativeConeSourceChange_inv_inl,
      coneTargetMap_free, isoFromLeg_inl, coherentRelativeConeSourceChange_inv_inl,
      coherentRelativeConeMap_coneLeg]
    have hId : coherentRealization.map (simplicialJoinBifunctor.map
        (𝟙 X.left.obj ×ₘ 𝟙 (Δ[0] : SSet.{u}))) = 𝟙 _ := by
      change coherentRealization.map (simplicialJoinBifunctor.map (𝟙 (X.left.obj, (Δ[0] : SSet.{u})))) = 𝟙 _
      rw [simplicialJoinBifunctor.map_id, coherentRealization.map_id]
    rw [hId, Category.id_comp, coneTargetMap_free, isoFromLeg_inl,
      coherentRelativeConeSourceChange_inv_inl]
  · have h1 : coherentRelativeConeBase X.hom.hom φ ≫ A₁ =
        i ≫ coherentRelativeConeBase (X.hom.hom ≫ p) χ := by
      dsimp only [A₁]
      rw [← Category.assoc, coneTargetMap_base, Category.assoc,
        ← Category.assoc (coherentRelativeConeBase X.hom.hom (φ ≫ i)), isoFromLeg_inr]
      exact congrArg (i ≫ ·) (coherentRelativeConeSourceChange_inv_base p χ X.hom.hom)
    have h2 : coherentRelativeConeBase (X.hom.hom ≫ p) χ ≫ A₂ =
        j ≫ coherentRelativeConeBase ((X.hom.hom ≫ p) ≫ q) ψ := by
      dsimp only [A₂]
      rw [← Category.assoc, coneTargetMap_base, Category.assoc j,
        ← Category.assoc (coherentRelativeConeBase (X.hom.hom ≫ p) (χ ≫ j)), isoFromLeg_inr]
      exact congrArg (j ≫ ·) (coherentRelativeConeSourceChange_inv_base q ψ (X.hom.hom ≫ p))
    have h3 : coherentRelativeConeBase X.hom.hom φ ≫
        (coneTargetMap φ (i ≫ j) X.hom.hom ≫
          (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) h₁₂.symm)).hom ≫
          (coherentRelativeConeSourceChange (p ≫ q) ψ X.hom.hom).inv) =
        (i ≫ j) ≫ coherentRelativeConeBase (X.hom.hom ≫ p ≫ q) ψ := by
      rw [← Category.assoc (coherentRelativeConeBase X.hom.hom φ), coneTargetMap_base,
        Category.assoc (i ≫ j),
        ← Category.assoc (coherentRelativeConeBase X.hom.hom (φ ≫ i ≫ j)), isoFromLeg_inr]
      exact congrArg ((i ≫ j) ≫ ·) (coherentRelativeConeSourceChange_inv_base (p ≫ q) ψ X.hom.hom)
    calc
      coherentRelativeConeBase X.hom.hom φ ≫ (A₁ ≫ A₂) ≫ A₃
        = ((coherentRelativeConeBase X.hom.hom φ ≫ A₁) ≫ A₂) ≫ A₃ := by
          simp only [Category.assoc]
      _ = i ≫ (coherentRelativeConeBase (X.hom.hom ≫ p) χ ≫ A₂) ≫ A₃ := by
          rw [h1]; simp only [Category.assoc]
      _ = (i ≫ j) ≫ coherentRelativeConeBase ((X.hom.hom ≫ p) ≫ q) ψ ≫ A₃ := by
          rw [h2]; simp only [Category.assoc]
      _ = (i ≫ j) ≫ coherentRelativeConeBase (X.hom.hom ≫ p ≫ q) ψ := by
          dsimp only [A₃]; rw [coherentRelativeConeMap_base]
      _ = _ := h3.symm

end PullbackIsoCoherence

/-! ### Canonical fiber transport for `ambientUniversalProjection` -/

section AmbientCanonicalTransport

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Strengthened ambient universal edge transport.** Along any edge `e` of
`ambientOppositeCatInfinity.{u}`, the pullback functor `g` associated to
`IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e` intertwines the fixed
canonical fiber comparisons `ambientUniversalFiberComparison` at the two endpoints with the
universe lift of `ambientOppositeEdgeFunctor e`. -/
theorem ambientUniversalEdgePullback_areHomotopic_canonical
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (g : pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 1) ⟶
      pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e).IsAssociatedRight g) :
    AreHomotopic
      (ambientUniversalFiberComparison.{u} (edgeEndpointPoint e 1) ≫ g)
      ((SSet.uliftFunctor.{u + 1, u}).map (ambientOppositeEdgeFunctor e) ≫
        ambientUniversalFiberComparison.{u} (edgeEndpointPoint e 0)) := by
  let S := ambientOppositeCatInfinity.{u}
  let B := ambientOppositeQuasicategories.{u}
  let ψ := coherentRealizationAdjunction.counit.app B
  let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 1})
  let B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u + 1})
  let I₁ := cosimplicialThickening.{u + 1}.obj ⦋1⦌
  let eI : B₁ ≅ I₁ := coherentRealizationStdSimplexIso.app ⦋1⦌
  let label_e := coherentRealization.map e ≫ ψ
  let E : I₁ ⟶ B := SSet.yonedaEquiv e
  have hLabelE : eI.hom ≫ E = label_e := by
    have h0 := label_edge_eq_thickening e
    change eI.inv ≫ label_e = E at h0
    rw [← h0, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let M₀ := ambientMarkedValue (op C)
  let M₁ := ambientMarkedValue (op D)
  let F := ambientOppositeEdgeFunctor e
  have : M₀.obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have : M₁.obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let Fmark : M₁ ⟶ M₀ := naturalOverPointMap ((SSet.uliftFunctor.{u + 1, u}).map F)
  let G := (MarkedSimplicialPresheafDiagram.restrict label_e).obj ambientMarkedEvaluation.{u}
  have hResEq : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
      ((MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u}) = G := by
    change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ E)).obj ambientMarkedEvaluation.{u} = G
    rw [hLabelE]
  let β : constMarkedDiagram B₁ M₁ ⟶ G :=
    ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e)) ≫
      eqToHom hResEq
  let t : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from _
  let eConstNat := coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t) (𝟙 B₁)
    straighteningPointIdentity (Category.id_comp _).symm
  let eConst : (Over.pullback (MarkedSSet.sharp.map t)).obj
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
        (markedPointConstantDiagram M₁)) ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj (constMarkedDiagram B₁ M₁) :=
    eConstNat.app (markedPointConstantDiagram M₁)
  let UM₁ := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
    (markedPointConstantDiagram M₁)
  let prodToPb (M : MarkedSSet.{u + 1}) :
      MarkedSSetOver.mk (M ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) (snd _ _) ⟶
        (Over.pullback (MarkedSSet.sharp.map t)).obj
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
            (markedPointConstantDiagram M)) :=
    Over.homMk
      (pullback.lift (fst _ _ ≫ markedPointUnitComparison M) (snd _ _)
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
      (pullback.lift_snd _ _ _)
  let ePull : (Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u} ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj G :=
    (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
      (Category.id_comp label_e).symm).app ambientMarkedEvaluation.{u}
  let H_marked : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) (snd _ _) ⟶
      (Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u} :=
    prodToPb M₁ ≫ eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv
  let eForget := forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u}
  let H : M₁.obj ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback ambientUniversalProjection.{u}.hom e :=
    H_marked.left.hom ≫ eForget.hom.left
  have hHover : H ≫ pullback.snd ambientUniversalProjection.{u}.hom e = snd M₁.obj (Δ[1] : SSet.{u + 1}) := by
    dsimp only [H]
    rw [Category.assoc]
    have hw1 : eForget.hom.left ≫ pullback.snd ambientUniversalProjection.{u}.hom e =
        ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u}).hom.hom :=
      Over.w eForget.hom
    rw [hw1]
    exact congrArg MarkedSSet.Hom.hom (Over.w H_marked)
  have hp_e : IsCartesianFibration (pullback.snd ambientUniversalProjection.{u}.hom e) :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom e)
      isCartesianFibration_ambientUniversalProjection
  have hHcart : ∀ x : M₁.obj _⦋0⦌,
      IsCartesianEdge (pullback.snd ambientUniversalProjection.{u}.hom e)
        (IntervalCorrespondence.intervalEdge x ≫ H) := by
    intro x
    let ix : MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) ⟶ M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) :=
      { hom := IntervalCorrespondence.intervalEdge x
        map_mem := fun {a} _ ↦ by
          change (a ≫ IntervalCorrespondence.intervalEdge x ≫ fst _ _ ∈ M₁.marked) ∧ True
          refine ⟨?_, trivial⟩
          have hf : IntervalCorrespondence.intervalEdge x ≫ fst M₁.obj (Δ[1] : SSet.{u + 1}) =
              SSet.const x := lift_fst _ _
          rw [hf, SSet.comp_const]
          exact M₁.const_mem x }
    have hMark : IntervalCorrespondence.intervalEdge x ≫ H_marked.left.hom ∈
        ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u}).left.marked := by
      simpa only [Category.id_comp, MarkedSSet.comp_hom] using
        (ix ≫ H_marked.left).map_mem (e := 𝟙 (Δ[1] : SSet.{u + 1})) trivial
    have hMarkAmb : (IntervalCorrespondence.intervalEdge x ≫ H) ≫
        pullback.fst ambientUniversalProjection.{u}.hom e ∈
          ambientMarkedUniversalProjection.{u}.left.marked := by
      have hfst : eForget.hom.left ≫ pullback.fst ambientUniversalProjection.{u}.hom e =
          (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom :=
        IsPullback.isoPullback_hom_fst _
      dsimp only [H]
      rw [Category.assoc, Category.assoc, hfst, ← Category.assoc]
      exact (pullback.fst ambientMarkedUniversalProjection.{u}.hom
        (MarkedSSet.sharp.map e)).map_mem hMark
    have hMarkNat : (IntervalCorrespondence.intervalEdge x ≫ H) ≫
        pullback.fst ambientUniversalProjection.{u}.hom e ∈
          (MarkedSSet.natural ambientUniversalProjection.{u}.hom
            isCartesianFibration_ambientUniversalProjection).marked := by
      have hEq : ambientMarkedUniversalProjection.{u}.left =
          MarkedSSet.natural ambientUniversalProjection.{u}.hom
            isCartesianFibration_ambientUniversalProjection :=
        ambientMarkedUniversalProjection_eq_natural.{u}
      have hMem : ∀ {M N : MarkedSSet.{u + 1}} (h : M = N)
          {k : (Δ[1] : SSet.{u + 1}) ⟶ M.obj},
          k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
        rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
      simpa only [eqToHom_refl, Category.comp_id] using hMem hEq hMarkAmb
    exact isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom e) _ hMarkNat
  let e1 := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e 1
  let e0 := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e 0
  let u₁ : M₁.obj ⟶ pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 1) :=
    pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H)
      (stdSimplex.isTerminalObj₀.from M₁.obj)
      (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e1.hom
  let w₀ : M₁.obj ⟶ pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e 0) :=
    pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H)
      (stdSimplex.isTerminalObj₀.from M₁.obj)
      (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom
  obtain ⟨G', hG'⟩ := hg
  let H' : M₁.obj ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback ambientUniversalProjection.{u}.hom e :=
    (u₁ ▷ (Δ[1] : SSet.{u + 1})) ≫ G'.hom
  have hOver' : H' ≫ pullback.snd ambientUniversalProjection.{u}.hom e = snd M₁.obj (Δ[1] : SSet.{u + 1}) := by
    dsimp only [H']
    rw [Category.assoc]
    exact (congrArg ((u₁ ▷ (Δ[1] : SSet.{u + 1})) ≫ ·) G'.over).trans (whiskerRight_snd _ _)
  have hTarget : IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H =
      IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H' := by
    have hFace : IntervalCorrespondence.intervalFace M₁.obj 1 ≫ (u₁ ▷ (Δ[1] : SSet.{u + 1})) =
        u₁ ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hRHS : IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H' =
        u₁ ≫ (IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e).targetInclusion := by
      dsimp only [H']
      rw [← Category.assoc, hFace, Category.assoc]
      exact congrArg (u₁ ≫ ·) G'.atTarget
    rw [hRHS]
    dsimp only [u₁]
    rw [Category.assoc]
    change _ = pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H) _ _ ≫
      e1.hom ≫ e1.inv ≫ pullback.fst _ _
    rw [e1.hom_inv_id_assoc, pullback.lift_fst]
  have hCart' : ∀ x : M₁.obj _⦋0⦌,
      IsCartesianEdge (pullback.snd ambientUniversalProjection.{u}.hom e)
        (IntervalCorrespondence.intervalEdge x ≫ H') := by
    intro x
    dsimp only [H']
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (u₁ ▷ (Δ[1] : SSet.{u + 1})) =
        IntervalCorrespondence.intervalEdge (u₁.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [← Category.assoc, hEdge]
    exact hG' (u₁.app (op ⦋0⦌) x)
  have hFib := areHomotopic_of_cartesian_cylinders hp_e H H' hHover hOver' hTarget hHcart hCart'
  have hEqH' : pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H')
      (stdSimplex.isTerminalObj₀.from M₁.obj)
      (by rw [Category.assoc, hOver', lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      u₁ ≫ g := by
    have hFace0 : IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H' =
        u₁ ≫ g ≫ (IntervalCorrespondence.ofEdge ambientUniversalProjection.{u}.hom e).sourceInclusion := by
      dsimp only [H']
      have hFace : IntervalCorrespondence.intervalFace M₁.obj 0 ≫ (u₁ ▷ (Δ[1] : SSet.{u + 1})) =
          u₁ ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← Category.assoc, hFace, Category.assoc]
      exact congrArg (u₁ ≫ ·) G'.atSource
    have hL : pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H')
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hOver', lift_snd]; exact (SSet.comp_const _ _).symm) =
        u₁ ≫ g ≫ e0.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hFace0]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL]
    simp only [Category.assoc, e0.inv_hom_id, Category.comp_id]
  have hHomU1g : AreHomotopic (u₁ ≫ g) w₀ :=
    hEqH' ▸ (hFib.comp_right e0.hom).symm
  -- Now evaluate `H` at `pt i` and use the pasting and identity laws to identify `u₁` and `w₀`
  -- directly with `ambientUniversalFiberComparison`!
  let pt (i : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) :=
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pb (i : Fin 2) := Over.pullback (MarkedSSet.sharp.map (pt i))
  let ePtUnstr (i : Fin 2) :=
    coherentMarkedUnstraighteningPullbackIso (pt i) (coherentRealization.map (pt i))
      straighteningPointIdentity (𝟙 B₁) (Category.id_comp _).symm
  have hPtT (i : Fin 2) : pt i ≫ t = 𝟙 (Δ[0] : SSet.{u + 1}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPtC (i : Fin 2) : coherentRealization.map (pt i) ≫ coherentRealization.map t = 𝟙 B₀ := by
    rw [← coherentRealization.map_comp, hPtT i, coherentRealization.map_id]
  let resConstIso (i : Fin 2) (M : MarkedSSet.{u + 1}) :
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj
        (constMarkedDiagram B₁ M) ≅ markedPointConstantDiagram M :=
    (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
      (markedPointConstantDiagram M)).symm ≪≫
    eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      (markedPointConstantDiagram M)) (hPtC i)) ≪≫
    restrictIdIso (markedPointConstantDiagram M)
  have hPtE (i : Fin 2) : pt i ≫ e = edgeEndpointPoint e i :=
    SSet.const_comp (stdSimplex.obj₀Equiv.symm i) e
  have hLabPt (i : Fin 2) : coherentRealization.map (pt i) ≫ label_e =
      coherentRealization.map (edgeEndpointPoint e i) ≫ ψ := by
    dsimp only [label_e]
    rw [← Category.assoc, ← coherentRealization.map_comp, hPtE i]
  let resFIso (i : Fin 2) :
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj G ≅
      (MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)).obj ambientMarkedEvaluation.{u} :=
    (restrictCompIso (coherentRealization.map (pt i)) label_e ambientMarkedEvaluation.{u}).symm ≪≫
    eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      ambientMarkedEvaluation.{u}) (hLabPt i))
  have hDirect (i : Fin 2) :
      let F_dir := (MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)).obj ambientMarkedEvaluation.{u}
      (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e i).hom) ≫
        (ambientUniversalFiberIso (edgeEndpointPoint e i)).hom =
      (markedPointUnitComparison M₁).hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          ((resConstIso i M₁).inv ≫
            (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
            (resFIso i).hom ≫
            (pointDiagramIsoConst F_dir).hom ≫
            pointConstant.map (eqToHom (by
              change F_dir.value straighteningPointObject = _
              change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
                straighteningPointObject) = _
              rw [label_point_obj (edgeEndpointPoint e i)])))).left.hom := by
    intro F_dir
    -- Step 1: By the identity and pasting laws, `Φ i = 𝟙`!
    let projPtT : (Over.pullback (MarkedSSet.sharp.map (pt i ≫ t))).obj UM₁ ⟶ UM₁ :=
      Over.homMk (pullback.fst UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    have hPtId : pullbackCompOver (pt i) t UM₁ ≫
        (pb i).map eConst.hom ≫
        ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom =
        projPtT := by
      have hPaste := coherentMarkedUnstraighteningPullbackIso_comp (pt i) t
        (coherentRealization.map (pt i)) (coherentRealization.map t)
        straighteningPointIdentity (𝟙 B₁) straighteningPointIdentity
        (Category.id_comp _).symm (Category.id_comp _).symm
        (by rw [coherentRealization.map_comp, Category.assoc, Category.comp_id, Category.id_comp])
        (markedPointConstantDiagram M₁)
      have hGen : ∀ (q : (Δ[0] : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1})) (hq : q = 𝟙 _)
          (j : B₀ ⟶ B₀) (hj : j = 𝟙 B₀)
          (hc : coherentRealization.map q ≫ straighteningPointIdentity =
            straighteningPointIdentity ≫ j),
          (coherentMarkedUnstraighteningPullbackIso q j straighteningPointIdentity
            straighteningPointIdentity hc).hom.app (markedPointConstantDiagram M₁) ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            (eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj
              (markedPointConstantDiagram M₁)) hj) ≫
              (restrictIdIso (markedPointConstantDiagram M₁)).hom) =
          Over.homMk (pullback.fst UM₁.hom (MarkedSSet.sharp.map q))
            (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
        rintro _ rfl _ rfl hc
        rw [eqToHom_refl, Category.id_comp]
        exact coherentMarkedUnstraighteningPullbackIso_id straighteningPointIdentity hc
          (markedPointConstantDiagram M₁)
      have hId := hGen (pt i ≫ t) (hPtT i)
        (coherentRealization.map (pt i) ≫ coherentRealization.map t) (hPtC i)
        (by rw [coherentRealization.map_comp, Category.assoc, Category.comp_id, Category.id_comp])
      have hComp := congrArg (· ≫ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (resConstIso i M₁).hom) hPaste
      simp only [Category.assoc] at hComp
      refine hComp.trans ?_
      have hMC := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp
        (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
          (markedPointConstantDiagram M₁)).hom (resConstIso i M₁).hom
      have hCancel : (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
          (markedPointConstantDiagram M₁)).hom ≫ (resConstIso i M₁).hom =
          eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj
            (markedPointConstantDiagram M₁)) (hPtC i)) ≫
            (restrictIdIso (markedPointConstantDiagram M₁)).hom := by
        dsimp only [resConstIso]
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.hom_inv_id_assoc]
      rw [← hMC, hCancel]
      exact hId
    -- Step 2: By the pasting law for `pt i` and `e`, `pbComp ≫ pb(pt i)(ePull) ≫ ePtUnstr i = eDirect`!
    let eDirect : (Over.pullback (MarkedSSet.sharp.map (edgeEndpointPoint e i))).obj
        ambientMarkedUniversalProjection.{u} ≅
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F_dir :=
      (coherentMarkedUnstraighteningPullbackIso (edgeEndpointPoint e i)
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)
        straighteningPointIdentity ψ (Category.id_comp _).symm).app ambientMarkedEvaluation.{u}
    let pbPtCast : (Over.pullback (MarkedSSet.sharp.map (edgeEndpointPoint e i))).obj
        ambientMarkedUniversalProjection.{u} ≅
        (Over.pullback (MarkedSSet.sharp.map (pt i ≫ e))).obj
          ambientMarkedUniversalProjection.{u} :=
      eqToIso (congrArg (fun r ↦ (Over.pullback (MarkedSSet.sharp.map r)).obj
        ambientMarkedUniversalProjection.{u}) (hPtE i).symm)
    have hPasteE : pbPtCast.hom ≫ pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u} ≫
        (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom =
        eDirect.hom := by
      have hP := coherentMarkedUnstraighteningPullbackIso_comp (pt i) e
        (coherentRealization.map (pt i)) label_e
        straighteningPointIdentity (𝟙 B₁) ψ
        (Category.id_comp _).symm (Category.id_comp _).symm
        (by dsimp only [label_e]; rw [coherentRealization.map_comp, Category.assoc, Category.id_comp])
        ambientMarkedEvaluation.{u}
      have hP2 := congrArg (pbPtCast.hom ≫ · ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom) hP
      simp only [Category.assoc] at hP2
      refine hP2.trans ?_
      have hMC := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp
        (restrictCompIso (coherentRealization.map (pt i)) label_e
          ambientMarkedEvaluation.{u}).hom (resFIso i).hom
      have hCancel : (restrictCompIso (coherentRealization.map (pt i)) label_e
          ambientMarkedEvaluation.{u}).hom ≫ (resFIso i).hom =
          eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
            ambientMarkedEvaluation.{u}) (hLabPt i)) := by
        dsimp only [resFIso]
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.hom_inv_id_assoc]
      rw [← hMC, hCancel]
      have hGenE : ∀ (q₁ q₂ : (Δ[0] : SSet.{u + 1}) ⟶ S) (hq : q₁ = q₂)
          (j₁ j₂ : B₀ ⟶ B) (hj : j₁ = j₂)
          (hc₁ : coherentRealization.map q₁ ≫ ψ = straighteningPointIdentity ≫ j₁)
          (hc₂ : coherentRealization.map q₂ ≫ ψ = straighteningPointIdentity ≫ j₂),
          eqToHom (congrArg (fun r ↦ (Over.pullback (MarkedSSet.sharp.map r)).obj
            ambientMarkedUniversalProjection.{u}) hq.symm) ≫
          (coherentMarkedUnstraighteningPullbackIso q₁ j₁
            straighteningPointIdentity ψ hc₁).hom.app ambientMarkedEvaluation.{u} ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
              ambientMarkedEvaluation.{u}) hj)) =
          (coherentMarkedUnstraighteningPullbackIso q₂ j₂
            straighteningPointIdentity ψ hc₂).hom.app ambientMarkedEvaluation.{u} := by
        rintro q₁ _ rfl j₁ _ rfl hc₁ hc₂
        simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      exact hGenE (pt i ≫ e) (edgeEndpointPoint e i) (hPtE i)
        (coherentRealization.map (pt i) ≫ label_e)
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)
        (hLabPt i) _ (Category.id_comp _).symm
    -- Step 3: Pull back `H_marked` along `sharp (pt i)` and compare via `hPtId` and `hPasteE`!
    let faceM : MarkedSSetOver.mk M₁ (stdSimplex.isTerminalObj₀.from M₁.obj) ⟶
        (pb i).obj (MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1})) (snd _ _)) :=
      Over.homMk
        (pullback.lift
          (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)))
          (MarkedSSet.isTerminalSharpPoint.from M₁)
          (lift_snd _ _))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    let pbMap : MarkedSSetOver.mk M₁ (stdSimplex.isTerminalObj₀.from M₁.obj) ⟶
        (Over.pullback (MarkedSSet.sharp.map (pt i ≫ t))).obj UM₁ :=
      Over.homMk
        (pullback.lift (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.from M₁)
          (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    have hPbMap : pbMap ≫ pullbackCompOver (pt i) t UM₁ = faceM ≫ (pb i).map (prodToPb M₁) := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · have hL : (pbMap ≫ pullbackCompOver (pt i) t UM₁).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
              markedPointUnitComparison M₁ := by
            have h1 : (pullbackCompOver (pt i) t UM₁).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) ≫
                pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
                pullback.fst UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) := by
              dsimp only [pullbackCompOver, Over.homMk_left]
              erw [pullback.lift_fst_assoc, pullback.lift_fst]
            have h2 : pbMap.left ≫ pullback.fst UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) =
                markedPointUnitComparison M₁ := pullback.lift_fst _ _ _
            simpa only [Over.comp_left, Category.assoc] using
              (congrArg (pbMap.left ≫ ·) h1).trans h2
          have hR : (faceM ≫ (pb i).map (prodToPb M₁)).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
              markedPointUnitComparison M₁ := by
            have h1 : ((pb i).map (prodToPb M₁)).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) =
                pullback.fst _ (MarkedSSet.sharp.map (pt i)) ≫ (prodToPb M₁).left :=
              pullback.lift_fst _ _ _
            have h2 : (prodToPb M₁).left ≫ pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
                fst _ _ ≫ markedPointUnitComparison M₁ :=
              pullback.lift_fst _ _ _
            have h3 : faceM.left ≫ pullback.fst _ (MarkedSSet.sharp.map (pt i)) =
                lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) :=
              pullback.lift_fst _ _ _
            have h4 : lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) ≫
                fst _ _ ≫ markedPointUnitComparison M₁ = markedPointUnitComparison M₁ := by
              rw [lift_fst_assoc, Category.id_comp]
            rw [Over.comp_left, Category.assoc, ← Category.assoc ((pb i).map (prodToPb M₁)).left,
              h1, Category.assoc, h2, ← Category.assoc faceM.left, h3]
            exact h4
          simpa only [Category.assoc] using hL.trans hR.symm
        · have hL : (pbMap ≫ pullbackCompOver (pt i) t UM₁).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.snd UM₁.hom (MarkedSSet.sharp.map t) =
              MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i) := by
            have h1 : (pullbackCompOver (pt i) t UM₁).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) ≫
                pullback.snd UM₁.hom (MarkedSSet.sharp.map t) =
                pullback.snd UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) ≫ MarkedSSet.sharp.map (pt i) := by
              dsimp only [pullbackCompOver, Over.homMk_left]
              erw [pullback.lift_fst_assoc, pullback.lift_snd]
            have h2 : pbMap.left ≫ pullback.snd UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) ≫
                MarkedSSet.sharp.map (pt i) =
                MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i) :=
              pullback.lift_snd_assoc _ _ _ _
            simpa only [Over.comp_left, Category.assoc] using
              (congrArg (pbMap.left ≫ ·) h1).trans h2
          have hR : (faceM ≫ (pb i).map (prodToPb M₁)).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.snd UM₁.hom (MarkedSSet.sharp.map t) =
              MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i) := by
            have h1 : ((pb i).map (prodToPb M₁)).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) =
                pullback.fst _ (MarkedSSet.sharp.map (pt i)) ≫ (prodToPb M₁).left :=
              pullback.lift_fst _ _ _
            have h2 : (prodToPb M₁).left ≫ pullback.snd UM₁.hom (MarkedSSet.sharp.map t) = snd _ _ :=
              pullback.lift_snd _ _ _
            have h3 : faceM.left ≫ pullback.fst _ (MarkedSSet.sharp.map (pt i)) =
                lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) :=
              pullback.lift_fst _ _ _
            rw [Over.comp_left, Category.assoc, ← Category.assoc ((pb i).map (prodToPb M₁)).left,
              h1, Category.assoc, h2, ← Category.assoc faceM.left, h3, lift_snd]
          simpa only [Category.assoc] using hL.trans hR.symm
      · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
    have hNatβ : (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫
        ((ePtUnstr i).app G).hom =
        ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) :=
      (ePtUnstr i).hom.naturality β
    have hUnit : pbMap ≫ projPtT =
        Over.homMk (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
      apply Over.OverMorphism.ext
      change pullback.lift (markedPointUnitComparison M₁) _ _ ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
    have hPulledDirect :
        faceM ≫ (pb i).map H_marked ≫ (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom =
        Over.homMk (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((resConstIso i M₁).inv ≫
              (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
              (resFIso i).hom) := by
      have hPullCancel : (pb i).map ePull.inv ≫ (pb i).map ePull.hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hResCancel :
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).inv =
          𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      calc
        faceM ≫ (pb i).map H_marked ≫ (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom
          = (faceM ≫ (pb i).map (prodToPb M₁)) ≫ (pb i).map eConst.hom ≫
              ((pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫
                ((ePtUnstr i).app G).hom) ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom := by
            simp only [H_marked, CategoryTheory.Functor.map_comp, Category.assoc]
            rw [← Category.assoc ((pb i).map ePull.inv), hPullCancel, Category.id_comp]
        _ = pbMap ≫ (pullbackCompOver (pt i) t UM₁ ≫ (pb i).map eConst.hom ≫
              ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom) ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom := by
            rw [← hPbMap, hNatβ]; simp only [Category.assoc]
        _ = (pbMap ≫ (pullbackCompOver (pt i) t UM₁ ≫ (pb i).map eConst.hom ≫
              ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom)) ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).inv ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom := by
            simp only [Category.assoc]
            rw [← Category.assoc ((coherentMarkedUnstraighteningFunctor _).map (resConstIso i M₁).hom),
              hResCancel, Category.id_comp]
        _ = _ := by
            rw [hPtId, hUnit]
            simp only [CategoryTheory.Functor.map_comp]
    -- Step 4: Match the underlying simplicial map of `faceM ≫ (pb i).map H_marked` with
    -- `(pullback.lift (intervalFace i ≫ H) ... ≫ e_i.hom)` composed with `forgetMarkedPullbackIso.inv`
    -- and `pbPtCast.hom ≫ pullbackCompOver (pt i) e`!
    let eForgetDirect := forgetMarkedPullbackIso (edgeEndpointPoint e i)
      ambientMarkedUniversalProjection.{u}
    have hCastFst : pbPtCast.hom.left.hom ≫
        (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map (pt i ≫ e))).hom =
        (pullback.fst ambientMarkedUniversalProjection.{u}.hom
          (MarkedSSet.sharp.map (edgeEndpointPoint e i))).hom := by
      have hGenFst : ∀ {q₁ q₂ : (Δ[0] : SSet.{u + 1}) ⟶ S} (hq : q₁ = q₂),
          (eqToIso (congrArg (fun r ↦ (Over.pullback (MarkedSSet.sharp.map r)).obj
            ambientMarkedUniversalProjection.{u}) hq)).hom.left.hom ≫
          (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map q₂)).hom =
          (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map q₁)).hom := by
        rintro q₁ _ rfl; simp
      exact hGenFst (hPtE i).symm
    have hLiftMatch :
        (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
          (stdSimplex.isTerminalObj₀.from M₁.obj)
          (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e i).hom) ≫
          eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
          (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left.hom =
        (faceM ≫ (pb i).map H_marked).left.hom := by
      let qE := ((Over.pullback (MarkedSSet.sharp.map e)).obj
        ambientMarkedUniversalProjection.{u}).hom
      apply ((IsPullback.of_hasPullback qE (MarkedSSet.sharp.map (pt i))).map
        MarkedSSet.forget).hom_ext
      · apply ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u}.hom
          (MarkedSSet.sharp.map e)).map MarkedSSet.forget).hom_ext
        · have hL1 : (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left.hom ≫
              (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom ≫
              (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom =
              (pullback.fst ambientMarkedUniversalProjection.{u}.hom
                (MarkedSSet.sharp.map (pt i ≫ e))).hom := by
            have hM : (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left ≫
                pullback.fst qE (MarkedSSet.sharp.map (pt i)) ≫
                pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e) =
                pullback.fst ambientMarkedUniversalProjection.{u}.hom
                  (MarkedSSet.sharp.map (pt i ≫ e)) := by
              dsimp only [pullbackCompOver]
              erw [pullback.lift_fst_assoc, pullback.lift_fst]
            simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom hM
          have hL2 : eForgetDirect.inv.left ≫
              (pullback.fst ambientMarkedUniversalProjection.{u}.hom
                (MarkedSSet.sharp.map (edgeEndpointPoint e i))).hom =
              pullback.fst ambientUniversalProjection.{u}.hom (edgeEndpointPoint e i) :=
            IsPullback.isoPullback_inv_fst _
          have hL3 : (SimplicialCorrespondence.edgeEndpointFiberIso
              ambientUniversalProjection.{u}.hom e i).hom ≫
              pullback.fst ambientUniversalProjection.{u}.hom (edgeEndpointPoint e i) =
              pullback.fst (pullback.snd ambientUniversalProjection.{u}.hom e) (pt i) ≫
              pullback.fst ambientUniversalProjection.{u}.hom e :=
            SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst
              ambientUniversalProjection.{u}.hom e i
          have hL4 : eForget.hom.left ≫ pullback.fst ambientUniversalProjection.{u}.hom e =
              (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom :=
            IsPullback.isoPullback_hom_fst _
          simp only [MarkedSSet.forget_map, Category.assoc]
          erw [hL1, hCastFst, hL2, hL3, pullback.lift_fst_assoc]
          dsimp only [H]
          rw [Category.assoc, Category.assoc, hL4]
          have hR1 : (faceM ≫ (pb i).map H_marked).left ≫
              pullback.fst qE (MarkedSSet.sharp.map (pt i)) =
              lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) ≫
                H_marked.left := by
            simp only [faceM, pb, Over.comp_left, Over.homMk_left, Over.pullback_map_left,
              Category.assoc]
            erw [pullback.lift_fst, pullback.lift_fst_assoc]
          have hFaceEq : IntervalCorrespondence.intervalFace M₁.obj i =
              (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫
                MarkedSSet.sharp.map (pt i))).hom := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, SSet.comp_const, pt]
          have hR2 := congrArg (fun m ↦ (m ≫ pullback.fst ambientMarkedUniversalProjection.{u}.hom
            (MarkedSSet.sharp.map e)).hom) hR1
          simp only [MarkedSSet.comp_hom, Category.assoc] at hR2
          have hR3 : (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫
              MarkedSSet.sharp.map (pt i))).hom ≫ H_marked.left.hom ≫
              (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom =
              IntervalCorrespondence.intervalFace M₁.obj i ≫ H_marked.left.hom ≫
              (pullback.fst ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom :=
            congrArg (· ≫ _) hFaceEq.symm
          exact (hR2.trans hR3).symm
        · have hSnd : ∀ (m : M₁.obj ⟶ ((pb i).obj ((Over.pullback (MarkedSSet.sharp.map e)).obj
              ambientMarkedUniversalProjection.{u})).left.obj),
              m ≫ (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom ≫
                (pullback.snd ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map e)).hom =
              stdSimplex.isTerminalObj₀.from M₁.obj ≫ pt i := by
            intro m
            have hC := congrArg MarkedSSet.Hom.hom (pullback.condition (f := qE) (g := MarkedSSet.sharp.map (pt i)))
            simp only [MarkedSSet.comp_hom] at hC
            change m ≫ (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom ≫ qE.hom = _
            rw [hC, ← Category.assoc]
            exact congrArg (· ≫ pt i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          have hL := hSnd ((pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
            (stdSimplex.isTerminalObj₀.from M₁.obj)
            (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
            (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e i).hom) ≫
            eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
            (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left.hom)
          have hR := hSnd (faceM ≫ (pb i).map H_marked).left.hom
          simpa only [MarkedSSet.forget_map, Category.assoc] using hL.trans hR.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    -- Combine Step 2, Step 3, and Step 4!
    have hPost : (ambientUniversalFiberIso (edgeEndpointPoint e i)).hom =
        eForgetDirect.inv.left ≫ eDirect.hom.left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫
              pointConstant.map (eqToHom (by
                change F_dir.value straighteningPointObject = _
                change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
                  straighteningPointObject) = _
                rw [label_point_obj (edgeEndpointPoint e i)])))).left.hom := by
      simp only [ambientUniversalFiberIso, ambientMarkedUniversalFiberIso, eForgetDirect, eDirect,
        Iso.trans_hom, Iso.symm_hom, Over.forget_map, MarkedSSet.forget_map, Functor.mapIso_hom,
        Over.comp_left, MarkedSSet.comp_hom, CategoryTheory.Functor.map_comp]
      rfl
    have hPasteE_hom := congrArg (fun m : (Over.pullback (MarkedSSet.sharp.map (edgeEndpointPoint e i))).obj
        ambientMarkedUniversalProjection.{u} ⟶
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F_dir ↦ m.left.hom) hPasteE
    rw [hPost, ← Category.assoc _ eForgetDirect.inv.left, ← hPasteE_hom]
    simp only [Over.comp_left, MarkedSSet.comp_hom, Category.assoc]
    let w_lift : M₁.obj ⟶ pullback ambientUniversalProjection.{u}.hom (edgeEndpointPoint e i) :=
      pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u}.hom e i).hom
    have hMatch' : w_lift ≫ eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
        (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left.hom =
        faceM.left.hom ≫ ((pb i).map H_marked).left.hom := by
      simpa only [w_lift, Over.comp_left, MarkedSSet.comp_hom, Category.assoc] using hLiftMatch
    have hP := congrArg (fun m ↦ m.left.hom) hPulledDirect
    simp only [Over.comp_left, MarkedSSet.comp_hom, Over.homMk_left] at hP
    have hP' : faceM.left.hom ≫ ((pb i).map H_marked).left.hom ≫
        ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom =
        (markedPointUnitComparison M₁).hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          ((resConstIso i M₁).inv ≫
            (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
            (resFIso i).hom)).left.hom := by
      simpa only [Category.assoc] using hP
    have hPtVal : F_dir.value straighteningPointObject =
        ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories
          (SSet.yonedaEquiv (edgeEndpointPoint e i))) := by
      change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
        straighteningPointObject) = _
      rw [label_point_obj (edgeEndpointPoint e i)]
    rw [← Category.assoc (pullback.lift _ _ _)]
    change w_lift ≫ _ = _
    calc
      w_lift ≫
          eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
          (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left.hom ≫
          ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom
        = (w_lift ≫
            eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
            (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u}).left.hom) ≫
          (((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
            ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom) ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom := by
          simp only [Category.assoc]
      _ = (faceM.left.hom ≫ ((pb i).map H_marked).left.hom ≫
            ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
            ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom) ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom := by
          rw [hMatch']; simp only [Category.assoc]
      _ = (markedPointUnitComparison M₁).hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((resConstIso i M₁).inv ≫
              (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
              (resFIso i).hom)).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom := by
          rw [hP', Category.assoc]
      _ = _ := by
          congr 1
          have hMapComp :
              ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                ((resConstIso i M₁).inv ≫
                  (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
                  (resFIso i).hom)).left.hom ≫
              ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                ((pointDiagramIsoConst F_dir).hom ≫
                  pointConstant.map (eqToHom hPtVal))).left.hom =
              ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                (((resConstIso i M₁).inv ≫
                  (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
                  (resFIso i).hom) ≫
                  (pointDiagramIsoConst F_dir).hom ≫
                  pointConstant.map (eqToHom hPtVal))).left.hom := by
            rw [(coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp
              ((resConstIso i M₁).inv ≫
                (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
                (resFIso i).hom)
              ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))]
            rfl
          simpa only [Category.assoc] using hMapComp
  -- Compute the diagram map at `i = 1` and `i = 0`!
  have hPtObj (i : Fin 2) :
      (eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject)) =
        if i = 0 then coherentIntervalSource else coherentIntervalTarget := by
    have hj : (eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject)).as.down = i := by
      have hObj := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
        ((coherentRealization.map (pt i)).obj straighteningPointObject)
      have h0 : (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 1}))
          (stdSimplex.obj₀Equiv.symm 0) = straighteningPointObject :=
        pointObject_unique _
      have hPtV : (coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u + 1}))
          ((coherentRealization.map (pt i)).obj straighteningPointObject) =
          stdSimplex.obj₀Equiv.symm i := by
        rw [← h0]
        change (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 1}) ≫
          (coherentRealization ⋙ simplicialCategoryObjects).map (pt i) ≫
          coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u + 1})) _ = _
        rw [← Category.assoc, ← coherentRealizationObjectsIso.inv.naturality (pt i),
          Category.assoc, coherentRealizationObjectsIso.inv_hom_id_app]
        rfl
      rw [hPtV] at hObj
      exact SimplexCategory.congr_toOrderHom_apply (stdSimplex.objEquiv.symm.injective hObj.symm) 0
    generalize eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject) = j at hj ⊢
    cases j with
    | mk a =>
      cases a with
      | up d =>
        dsimp only at hj; subst hj
        fin_cases d <;> rfl
  -- Helper: evaluate `(resConstIso i M₁).inv ≫ (restrict (pt i)).map β ≫ eqToHom hF_eq ≫ (pointDiagramIsoConst _).hom ≫ pointConstant.map (eqToHom _)`
  -- at `straighteningPointObject`!
  have hCompRes (i : Fin 2) :
      SimplicialPresheafDiagram.component (resConstIso i M₁).inv.hom
        straighteningPointObject = 𝟙 M₁.obj := by
    let e₁ := (restrictIdIso (markedPointConstantDiagram M₁)).inv
    let e₂ := eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      (markedPointConstantDiagram M₁)) (hPtC i).symm)
    let e₃ := (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
      (markedPointConstantDiagram M₁)).hom
    have hInv : (resConstIso i M₁).inv = (e₁ ≫ e₂) ≫ e₃ := rfl
    rw [hInv]
    change SimplicialPresheafDiagram.component ((e₁.hom ≫ e₂.hom) ≫ e₃.hom)
      straighteningPointObject = 𝟙 M₁.obj
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
    have h1 : SimplicialPresheafDiagram.component e₁.hom straighteningPointObject = 𝟙 M₁.obj :=
      restrictIdIso_inv_component _ _
    have h2 : SimplicialPresheafDiagram.component e₂.hom straighteningPointObject = 𝟙 M₁.obj :=
      (component_eqToHom_marked _ _).trans (eqToHom_refl M₁.obj _)
    have h3 : SimplicialPresheafDiagram.component e₃.hom straighteningPointObject = 𝟙 M₁.obj :=
      restrictCompIso_hom_component _ _ _ _
    rw [h1, h2, h3]
    exact (congrArg (· ≫ 𝟙 M₁.obj) (Category.id_comp _)).trans (Category.id_comp _)
  have hCompF (i : Fin 2) :
      SimplicialPresheafDiagram.component (resFIso i).hom.hom straighteningPointObject =
        eqToHom (by
          change (ambientMarkedValue ((coherentRealization.map (pt i) ≫ label_e).obj
              straighteningPointObject)).obj =
            (ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
              straighteningPointObject)).obj
          rw [hLabPt i]) := by
    let e₁ := (restrictCompIso (coherentRealization.map (pt i)) label_e ambientMarkedEvaluation.{u}).inv
    let e₂ := eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      ambientMarkedEvaluation.{u}) (hLabPt i))
    have hHom : (resFIso i).hom = e₁ ≫ e₂ := rfl
    rw [hHom]
    change SimplicialPresheafDiagram.component (e₁.hom ≫ e₂.hom) straighteningPointObject = _
    rw [SimplicialPresheafDiagram.component_comp]
    have h1 : SimplicialPresheafDiagram.component e₁.hom straighteningPointObject =
        𝟙 (ambientMarkedValue ((coherentRealization.map (pt i) ≫ label_e).obj
          straighteningPointObject)).obj :=
      restrictCompIso_inv_component _ _ _ _
    rw [h1, component_eqToHom_marked]
    exact Category.id_comp _
  have hResComp {P Q : MarkedSimplicialPresheafDiagram B₁} (h : P = Q) (i : Fin 2) :
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map
          (eqToHom h)).hom straighteningPointObject =
        eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B₁ ↦
          R.diagram.presheaf.value ((coherentRealization.map (pt i)).obj straighteningPointObject)) h) := by
    subst h
    simp only [eqToHom_refl]
    exact SimplicialPresheafDiagram.component_id _ _
  have hPointComp {P Q : MarkedSimplicialPresheafDiagram B₀} (h : P = Q) :
      SimplicialPresheafDiagram.component (eqToHom h).hom straighteningPointObject =
        eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B₀ ↦
          R.diagram.presheaf.value straighteningPointObject) h) := by
    subst h
    simp only [eqToHom_refl]
    exact SimplicialPresheafDiagram.component_id _ _
  have hDiagIsoComp (P : MarkedSimplicialPresheafDiagram B₀) :
      SimplicialPresheafDiagram.component (pointDiagramIsoConst P).hom.hom
        straighteningPointObject = 𝟙 _ := by
    change SimplicialPresheafDiagram.component
      (pointEvaluationAssemble (𝟙 (P.value straighteningPointObject))).hom
      straighteningPointObject = 𝟙 _
    rw [pointEvaluationAssemble_component]
    simp [pointEvaluationMap]
    rfl
  -- At `i = 1`: `u₁ = ambientUniversalFiberComparison (edgeEndpointPoint e 1)`!
  have hM₁Eq : M₁ = ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv (edgeEndpointPoint e 1))) := rfl
  have hM₀Eq : M₀ = ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv (edgeEndpointPoint e 0))) := rfl
  have hu₁Eq : u₁ = ambientUniversalFiberComparison.{u} (edgeEndpointPoint e 1) := by
    have hD1 := hDirect 1
    dsimp only at hD1
    have hVal1 : ((MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e 1) ≫ ψ)).obj
        ambientMarkedEvaluation.{u}).value straighteningPointObject = M₁ := by
      change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e 1) ≫ ψ).obj
        straighteningPointObject) = M₁
      rw [label_point_obj (edgeEndpointPoint e 1)]
    have hMapEq : ((resConstIso 1 M₁).inv ≫
        (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map β ≫
        (resFIso 1).hom ≫
        (pointDiagramIsoConst _).hom ≫
        pointConstant.map (eqToHom hVal1)) =
        markedPointConstantDiagramMap (𝟙 M₁) := by
      apply (pointEvaluationEquiv _ _).symm.injective
      apply MarkedSSet.hom_ext
      have hForgetMap : ∀ {P Q : MarkedSimplicialPresheafDiagram B₀} (f : P ⟶ Q),
          MarkedSimplicialPresheafDiagram.forget.map f = f.hom := fun _ ↦ rfl
      have hCompHom : ∀ {P Q R : MarkedSimplicialPresheafDiagram B₀} (f : P ⟶ Q) (g : Q ⟶ R),
          (f ≫ g).hom = f.hom ≫ g.hom := fun _ _ ↦ rfl
      have hPC1 : SimplicialPresheafDiagram.component (pointConstant.map (eqToHom hVal1)).hom
          straighteningPointObject = eqToHom (congrArg MarkedSSet.obj hVal1) :=
        (pointConstantMap_component (eqToHom hVal1) straighteningPointObject).trans
          (eqToHom_markedSSet_hom hVal1)
      change SimplicialPresheafDiagram.component _ straighteningPointObject =
        SimplicialPresheafDiagram.component (markedPointConstantDiagramMap (𝟙 M₁)).hom
          straighteningPointObject
      rw [pointConstantMap_component]
      dsimp only [β]
      rw [(MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map_comp,
        hForgetMap, hCompHom, hCompHom, hCompHom, hCompHom, hCompHom]
      simp only [SimplicialPresheafDiagram.component_comp, hCompRes 1, hResComp hResEq 1,
        hCompF 1, hDiagIsoComp, hPC1, Category.id_comp]
      have h1 : eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject) =
          coherentIntervalTarget := by rw [hPtObj 1]; rfl
      have hStep := edgeThickeningDiagramHom_component_target e
      have hTgt : SimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map
              (edgeThickeningDiagramHom e))).hom) straighteningPointObject =
          eqToHom (by
            change M₁.obj = (ambientMarkedValue (E.obj (eI.hom.obj
              ((coherentRealization.map (pt 1)).obj straighteningPointObject)))).obj
            rw [h1]
            have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
            rw [← ht]
            change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
              (SSet.yonedaEquiv (edgeEndpointPoint e 1)))).obj = _
            rw [edgeEndpointPoint_one e]; rfl) := by
        change SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
          (eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject)) = _
        have hGen : ∀ (z : I₁) (hz : z = coherentIntervalTarget),
            SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
              eqToHom (by
                rw [hz]
                change M₁.obj = (ambientMarkedValue (E.obj coherentIntervalTarget)).obj
                have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u}) e
                rw [← ht]
                change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
                  (SSet.yonedaEquiv (edgeEndpointPoint e 1)))).obj = _
                rw [edgeEndpointPoint_one e]; rfl) := by
          rintro _ rfl
          exact (congrArg MarkedSSet.Hom.hom hStep).trans (eqToHom_markedSSet_hom _)
        exact hGen _ h1
      rw [hTgt]
      simp only [eqToHom_trans, eqToHom_refl]
      exact Category.id_comp _
    rw [hMapEq] at hD1
    have hIdU : ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (markedPointConstantDiagramMap (𝟙 M₁))).left.hom = 𝟙 _ := by
      have h1 : markedPointConstantDiagramMap (𝟙 M₁) = 𝟙 _ := pointConstant.map_id M₁
      rw [h1, CategoryTheory.Functor.map_id]; rfl
    rw [hIdU] at hD1
    have hD1' : u₁ ≫ (ambientUniversalFiberIso (edgeEndpointPoint e 1)).hom =
        (markedPointUnitComparison M₁).hom :=
      hD1.trans (Category.comp_id _)
    have hFinal := congrArg (· ≫ (ambientUniversalFiberIso (edgeEndpointPoint e 1)).inv) hD1'
    simpa only [ambientUniversalFiberComparison, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] using hFinal
  -- At `i = 0`: `w₀ = F↑ ≫ ambientUniversalFiberComparison (edgeEndpointPoint e 0)`!
  have hw₀Eq : w₀ = (SSet.uliftFunctor.{u + 1, u}).map F ≫
      ambientUniversalFiberComparison.{u} (edgeEndpointPoint e 0) := by
    have hD0 := hDirect 0
    dsimp only at hD0
    have hVal0 : ((MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e 0) ≫ ψ)).obj
        ambientMarkedEvaluation.{u}).value straighteningPointObject = M₀ := by
      change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e 0) ≫ ψ).obj
        straighteningPointObject) = M₀
      rw [label_point_obj (edgeEndpointPoint e 0)]
    have hMapEq : ((resConstIso 0 M₁).inv ≫
        (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map β ≫
        (resFIso 0).hom ≫
        (pointDiagramIsoConst _).hom ≫
        pointConstant.map (eqToHom hVal0)) =
        markedPointConstantDiagramMap Fmark := by
      apply (pointEvaluationEquiv _ _).symm.injective
      apply MarkedSSet.hom_ext
      have hForgetMap : ∀ {P Q : MarkedSimplicialPresheafDiagram B₀} (f : P ⟶ Q),
          MarkedSimplicialPresheafDiagram.forget.map f = f.hom := fun _ ↦ rfl
      have hCompHom : ∀ {P Q R : MarkedSimplicialPresheafDiagram B₀} (f : P ⟶ Q) (g : Q ⟶ R),
          (f ≫ g).hom = f.hom ≫ g.hom := fun _ _ ↦ rfl
      have hPC0 : SimplicialPresheafDiagram.component (pointConstant.map (eqToHom hVal0)).hom
          straighteningPointObject = eqToHom (congrArg MarkedSSet.obj hVal0) :=
        (pointConstantMap_component (eqToHom hVal0) straighteningPointObject).trans
          (eqToHom_markedSSet_hom hVal0)
      change SimplicialPresheafDiagram.component _ straighteningPointObject =
        SimplicialPresheafDiagram.component (markedPointConstantDiagramMap Fmark).hom
          straighteningPointObject
      rw [pointConstantMap_component]
      dsimp only [β]
      rw [(MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map_comp,
        hForgetMap, hCompHom, hCompHom, hCompHom, hCompHom, hCompHom]
      simp only [SimplicialPresheafDiagram.component_comp, hCompRes 0, hResComp hResEq 0,
        hCompF 0, hDiagIsoComp, hPC0, Category.id_comp]
      have h0pt : eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject) =
          coherentIntervalSource := by rw [hPtObj 0]; rfl
      have hStep := edgeThickeningDiagramHom_component_source e
      have hSrc : SimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map
              (edgeThickeningDiagramHom e))).hom) straighteningPointObject =
          Fmark.hom ≫ eqToHom (by
            change M₀.obj = (ambientMarkedValue (E.obj (eI.hom.obj
              ((coherentRealization.map (pt 0)).obj straighteningPointObject)))).obj
            rw [h0pt]
            have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
            rw [← hs]
            change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
              (SSet.yonedaEquiv (edgeEndpointPoint e 0)))).obj = _
            rw [edgeEndpointPoint_zero e]; rfl) := by
        change SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
          (eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject)) = _
        have hGen : ∀ (z : I₁) (hz : z = coherentIntervalSource),
            SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
              Fmark.hom ≫ eqToHom (by
                rw [hz]
                change M₀.obj = (ambientMarkedValue (E.obj coherentIntervalSource)).obj
                have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u}) e
                rw [← hs]
                change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
                  (SSet.yonedaEquiv (edgeEndpointPoint e 0)))).obj = _
                rw [edgeEndpointPoint_zero e]; rfl) := by
          rintro _ rfl
          exact (congrArg MarkedSSet.Hom.hom hStep).trans
            (by rw [MarkedSSet.comp_hom, eqToHom_markedSSet_hom])
        exact hGen _ h0pt
      rw [hSrc]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact Category.id_comp _
    rw [hMapEq] at hD0
    have hNat := congrArg MarkedSSet.Hom.hom (markedPointUnitComparison_naturality Fmark)
    simp only [MarkedSSet.comp_hom] at hNat
    have hU : (markedPointUnstraighteningFunctor.map Fmark).hom =
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (markedPointConstantDiagramMap Fmark)).left.hom := rfl
    rw [← hU, ← hNat] at hD0
    have hFinal := congrArg (· ≫ (ambientUniversalFiberIso (edgeEndpointPoint e 0)).inv) hD0
    simpa only [w₀, ambientUniversalFiberComparison, Fmark, naturalOverPointMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id] using hFinal
  rw [hu₁Eq, hw₀Eq] at hHomU1g
  exact hHomU1g

end AmbientCanonicalTransport

/-! ### Canonical fiber comparisons for `rTopUniversalProjection` -/

section RTopCanonicalTransport

/-- Strict isomorphism identifying the fiber of `rTopUniversalProjection` over `opObjEquiv.symm x`
with the fiber of `ambientUniversalProjection` over its image in `ambientOppositeCatInfinity`. -/
def rTopFiberToAmbientIso (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    pullback rTopUniversalProjection.{u} (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x)) ≅
      pullback ambientUniversalProjection.{u + 1}.hom
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x) ≫ rTopOpToAmbient.{u}) :=
  ((IsPullback.of_hasPullback rTopUniversalProjection.{u}
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x))).paste_horiz
      (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom
        rTopOpToAmbient.{u})).isoPullback

private theorem coherentNerveVertexEquiv_rTopOp (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x) ≫
        rTopOpToAmbient.{u})) =
      op (catInfinity.vertexEquiv.{u + 1} x.1) := by
  have h1 : SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x) ≫
      rTopOpToAmbient.{u}) =
      catInfinity.oppositeIso.{u + 1}.hom.app (op ⦋0⦌) (opObjEquiv.symm x.1) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [h1]
  exact catInfinity.oppositeIso_vertex.{u + 1} x.1

/-- Canonical categorical equivalence from `(vertexCarrier x.1)↑` to the strict fiber of
`rTopUniversalProjection` over `opObjEquiv.symm x`. -/
def rTopFiberComparison (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexCarrier x.1) ⟶
      pullback rTopUniversalProjection.{u}
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x)) :=
  eqToHom (by
    change (SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv.{u + 1} x.1).1 = _
    rw [coherentNerveVertexEquiv_rTopOp x]; rfl) ≫
  ambientUniversalFiberComparison.{u + 1}
    (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x) ≫ rTopOpToAmbient.{u}) ≫
  (rTopFiberToAmbientIso x).inv

/-- `rTopFiberComparison x` is a categorical equivalence for every vertex `x` of `RTop`. -/
theorem categoricalEquivalences_rTopFiberComparison (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    SSet.categoricalEquivalences (rTopFiberComparison x) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_ambientUniversalFiberComparison.{u + 1} _)
      (SSet.categoricalEquivalences.of_isIso _))

/-- At `x = spacesRTopVertex`, `rTopFiberComparison` agrees with `rTopSpacesFiberComparison`. -/
theorem rTopFiberComparison_spaces :
    eqToHom (congrArg (SSet.uliftFunctor.{u + 2, u + 1}).obj vertexCarrier_spacesRTopVertex.symm) ≫
      rTopFiberComparison spacesRTopVertex.{u} = rTopSpacesFiberComparison.{u} := by
  unfold rTopFiberComparison rTopSpacesFiberComparison rTopFiberToAmbientIso
    rTopSpacesFiberToAmbientIso
  rw [← Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Strict equality identifying `ambientOppositeEdgeFunctor` on the opposite of a `catInfinity` edge
for `F : C.1 ⟶ D.1` with `F` up to endpoint casts. -/
private theorem ambientOppositeEdgeFunctor_eq {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    let e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (catInfinityEdgeOf F) ≫
        catInfinity.oppositeIso.{u + 1}.hom
    ∃ (hSrc : ambientOppositeEdgeSource e' = D) (hTgt : ambientOppositeEdgeTarget e' = C),
      eqToHom (congrArg Subtype.val hTgt).symm ≫ ambientOppositeEdgeFunctor e' ≫
        eqToHom (congrArg Subtype.val hSrc) = F := by
  intro e'
  let e := catInfinityEdgeOf F
  let n : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from C) D :=
    (catInfinity.edgeEquiv C D).symm F
  have hY : SSet.yonedaEquiv e' =
      catInfinity.oppositeIso.{u + 1}.hom.app (op ⦋1⦌) (opObjEquiv.symm (SSet.yonedaEquiv e)) := by
    dsimp only [e']
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso e
  let G : NativeCoherentOpposite.O (cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶
      ambientOppositeQuasicategories.{u + 1} := enrichedOppositeFunctor (SSet.yonedaEquiv e)
  have hE' : SSet.yonedaEquiv e' = NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌ ≫ G := by
    rw [hY]; rfl
  have h₀ : (SSet.yonedaEquiv e').obj coherentIntervalSource = op D := by
    rw [hE']; exact congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2)
  have h₁ : (SSet.yonedaEquiv e').obj coherentIntervalTarget = op C := by
    rw [hE']; exact congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1)
  let n' : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C) :=
    ⟨e', (coherentNerveEdge_source e').trans h₀, (coherentNerveEdge_target e').trans h₁⟩
  have hSrc : ambientOppositeEdgeSource e' = D :=
    congrArg unop ((congrArg (fun p ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv p)) (edgeEndpointPoint_zero e')).trans n'.property.1)
  have hTgt : ambientOppositeEdgeTarget e' = C :=
    congrArg unop ((congrArg (fun p ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv p)) (edgeEndpointPoint_one e')).trans n'.property.2)
  have hn : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op D) (op C) n' =
      coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u + 1}) C D n := by
    rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
    congr 1
    have r₀ : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj coherentIntervalSource =
        op coherentIntervalTarget := rfl
    have r₁ : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj coherentIntervalTarget =
        op coherentIntervalSource := rfl
    have hComp := RightMappingComparison.homMap_comp
      (F := NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌) (G := G)
      (H := SSet.yonedaEquiv e') hE'.symm
      r₀ r₁
      (show G.obj (op coherentIntervalTarget) = op D from
        congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2))
      (show G.obj (op coherentIntervalSource) = op C from
        congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1))
      h₀ h₁
    change _ ≫ RightMappingComparison.homMap (SSet.yonedaEquiv e') _ _ = _
    rw [← hComp, ← Category.assoc]
    have hPath : coherentIntervalPathIso.{u + 2}.hom ≫
        RightMappingComparison.homMap (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌) r₀ r₁ =
        coherentIntervalPathIso.{u + 2}.hom := by
      let := intervalPathSubsingleton.{u + 2}
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    refine (congrArg (· ≫ _) hPath).trans ?_
    rfl
  refine ⟨hSrc, hTgt, ?_⟩
  have hGen : ∀ {X Y : SmallQuasicategory.{u + 1}}
      (m : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op X) (op Y))
      (hX : ambientOppositeEdgeSource m.val = X) (hY : ambientOppositeEdgeTarget m.val = Y),
      eqToHom (congrArg Subtype.val hY).symm ≫ ambientOppositeEdgeFunctor m.val ≫
        eqToHom (congrArg Subtype.val hX) =
      catInfinity.homVertexEquiv Y X
        (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op X) (op Y) m) := by
    rintro X Y ⟨k, hk⟩ hX hY
    dsimp only at hX hY
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [hGen n' hSrc hTgt, hn]
  exact (catInfinity.edgeEquiv C D).apply_symm_apply F

private theorem eqToHom_pullback_congr {E B : SSet.{u}} (π : E ⟶ B)
    {p q : (Δ[0] : SSet.{u}) ⟶ B} (hpq : p = q) :
    eqToHom (congrArg (fun r : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback π r) hpq) ≫
      pullback.fst π q = pullback.fst π p := by
  subst hpq; simp

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Canonical edge transport for `rTopUniversalProjection` (right adjoint / pushforward).**
For every edge `e₀ : Edge x y` in `RTop`, let `e : Δ¹ ⟶ RTopᵒᵖ` be the opposite edge
`opEdge e₀`. Any associated right functor `g` of `IntervalCorrespondence.ofEdge
rTopUniversalProjection e` intertwines the fixed canonical fiber comparisons `rTopFiberComparison x`
and `rTopFiberComparison y` with `(edgePushforward e₀)↑`. -/
theorem areHomotopic_rTopFiberComparison_edgePullback
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e₀ : Edge x y)
    (g : pullback rTopUniversalProjection.{u} (edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge e₀).edge) 1) ⟶
      pullback rTopUniversalProjection.{u} (edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge e₀).edge) 0))
    (hg : (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u}
      (SSet.yonedaEquiv.symm (opEdge e₀).edge)).IsAssociatedRight g) :
    let e := SSet.yonedaEquiv.symm (opEdge e₀).edge
    have hPt1 : edgeEndpointPoint e 1 = SSet.const (opObjEquiv.symm x) := by
      apply SSet.yonedaEquiv.injective
      rw [edgeEndpointPoint_one, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const]
      exact (opEdge e₀).tgt_eq
    have hPt0 : edgeEndpointPoint e 0 = SSet.const (opObjEquiv.symm y) := by
      apply SSet.yonedaEquiv.injective
      rw [edgeEndpointPoint_zero, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const]
      exact (opEdge e₀).src_eq
    AreHomotopic
      (rTopFiberComparison x ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫ g ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) ≫ rTopFiberComparison y) := by
  intro e hPt1 hPt0
  have heEq : e = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm e₀.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply opObjEquiv.injective
    have h1 := opObjEquiv_yonedaEquiv_opIso (SSet.yonedaEquiv.symm e₀.edge)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    change opObjEquiv (opObjEquiv.symm e₀.edge) = e₀.edge
    exact Equiv.apply_symm_apply _ _
  let eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    e ≫ rTopOpToAmbient.{u}
  let hp := isCartesianFibration_rTopUniversalProjection.{u}
  have : InnerFibration rTopUniversalProjection.{u} := hp.innerFibration
  have : InnerFibration ambientUniversalProjection.{u + 1}.hom :=
    isCartesianFibration_ambientUniversalProjection.{u + 1}.innerFibration
  let M := IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e
  let N := IntervalCorrespondence.ofEdge ambientUniversalProjection.{u + 1}.hom eAmb
  have hM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hp
  have hN : IsCartesianFibration N.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ eAmb)
      isCartesianFibration_ambientUniversalProjection.{u + 1}
  have hE0_eq : edgeEndpointPoint e 0 ≫ rTopOpToAmbient.{u} = edgeEndpointPoint eAmb 0 := by
    rw [edgeEndpointPoint_zero, edgeEndpointPoint_zero, Category.assoc]
  have hE1_eq : edgeEndpointPoint e 1 ≫ rTopOpToAmbient.{u} = edgeEndpointPoint eAmb 1 := by
    rw [edgeEndpointPoint_one, edgeEndpointPoint_one, Category.assoc]
  let pbTot := (IsPullback.of_hasPullback rTopUniversalProjection.{u} e).paste_horiz
    (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u})
  let eTot : M.total ≅ N.total := pbTot.isoPullback
  have pb1 : IsPullback
      (pullback.fst rTopUniversalProjection.{u} (edgeEndpointPoint e 1) ≫
        pullback.fst ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u})
      (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 1))
      ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb 1) := by
    rw [← hE1_eq]
    exact (IsPullback.of_hasPullback rTopUniversalProjection.{u} (edgeEndpointPoint e 1)).paste_horiz
      (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u})
  have pb0 : IsPullback
      (pullback.fst rTopUniversalProjection.{u} (edgeEndpointPoint e 0) ≫
        pullback.fst ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u})
      (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 0))
      ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb 0) := by
    rw [← hE0_eq]
    exact (IsPullback.of_hasPullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0)).paste_horiz
      (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u})
  let e1 : pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 1) ≅
      pullback ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb 1) := pb1.isoPullback
  let e0 : pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0) ≅
      pullback ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb 0) := pb0.isoPullback
  -- Transport `g` along `e1, e0` to an associated right functor `gN` of `N`.
  obtain ⟨gN, hgN⟩ := N.exists_isAssociatedRight hN
  let gM : pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 1) ⟶
      pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0) :=
    e1.hom ≫ gN ≫ e0.inv
  have hOver : eTot.hom ≫ N.projection = M.projection := pbTot.isoPullback_hom_snd
  have hSrc : M.sourceInclusion ≫ eTot.hom = e0.hom ≫ N.sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbTot.isoPullback_hom_fst]
      have h0 : (SimplicialCorrespondence.edgeEndpointFiberIso rTopUniversalProjection.{u} e 0).inv ≫
          pullback.fst (pullback.snd rTopUniversalProjection.{u} e) _ ≫
            pullback.fst rTopUniversalProjection.{u} e =
          pullback.fst rTopUniversalProjection.{u} (edgeEndpointPoint e 0) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have h1 : (SimplicialCorrespondence.edgeEndpointFiberIso
            ambientUniversalProjection.{u + 1}.hom eAmb 0).inv ≫
          pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb) _ ≫
            pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb =
          pullback.fst ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb 0) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      change (SimplicialCorrespondence.edgeEndpointFiberIso rTopUniversalProjection.{u} e 0).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        e0.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso
            ambientUniversalProjection.{u + 1}.hom eAmb 0).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _
      rw [← Category.assoc (pullback.fst _ _), ← Category.assoc _ _ (pullback.fst _ _), h0, h1]
      exact pb0.isoPullback_hom_fst.symm
    · rw [Category.assoc, pbTot.isoPullback_hom_snd]
      change (SimplicialCorrespondence.edgeEndpointFiberIso rTopUniversalProjection.{u} e 0).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _ =
        e0.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso
            ambientUniversalProjection.{u + 1}.hom eAmb 0).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _
      rw [pullback.condition, pullback.condition]
      simp only [← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hTgt : M.targetInclusion ≫ eTot.hom = e1.hom ≫ N.targetInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbTot.isoPullback_hom_fst]
      have h0 : (SimplicialCorrespondence.edgeEndpointFiberIso rTopUniversalProjection.{u} e 1).inv ≫
          pullback.fst (pullback.snd rTopUniversalProjection.{u} e) _ ≫
            pullback.fst rTopUniversalProjection.{u} e =
          pullback.fst rTopUniversalProjection.{u} (edgeEndpointPoint e 1) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have h1 : (SimplicialCorrespondence.edgeEndpointFiberIso
            ambientUniversalProjection.{u + 1}.hom eAmb 1).inv ≫
          pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb) _ ≫
            pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb =
          pullback.fst ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb 1) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      change (SimplicialCorrespondence.edgeEndpointFiberIso rTopUniversalProjection.{u} e 1).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        e1.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso
            ambientUniversalProjection.{u + 1}.hom eAmb 1).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _
      rw [← Category.assoc (pullback.fst _ _), ← Category.assoc _ _ (pullback.fst _ _), h0, h1]
      exact pb1.isoPullback_hom_fst.symm
    · rw [Category.assoc, pbTot.isoPullback_hom_snd]
      change (SimplicialCorrespondence.edgeEndpointFiberIso rTopUniversalProjection.{u} e 1).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _ =
        e1.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso
            ambientUniversalProjection.{u + 1}.hom eAmb 1).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _
      rw [pullback.condition, pullback.condition]
      simp only [← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hSrcInv : N.sourceInclusion ≫ eTot.inv = e0.inv ≫ M.sourceInclusion := by
    apply (cancel_mono eTot.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hSrc,
      Iso.inv_hom_id_assoc]
  have hTgtInv : N.targetInclusion ≫ eTot.inv = e1.inv ≫ M.targetInclusion := by
    apply (cancel_mono eTot.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hTgt,
      Iso.inv_hom_id_assoc]
  have hgM : M.IsAssociatedRight gM := by
    obtain ⟨G, hG⟩ := hgN
    refine ⟨⟨(e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv, ?_, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, show eTot.inv ≫ M.projection = N.projection from by
        rw [← hOver, Iso.inv_hom_id_assoc], G.over, whiskerRight_snd]
    · have hFace0 : IntervalCorrespondence.intervalFace _ 0 ≫ e1.hom ▷ Δ[1] =
          e1.hom ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      calc
        IntervalCorrespondence.intervalFace _ 0 ≫ (e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv
          = (IntervalCorrespondence.intervalFace _ 0 ≫ e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv :=
            (Category.assoc _ _ _).symm
        _ = e1.hom ≫ (IntervalCorrespondence.intervalFace _ 0 ≫ G.hom) ≫ eTot.inv := by
            rw [hFace0, Category.assoc, Category.assoc]
        _ = e1.hom ≫ gN ≫ (N.sourceInclusion ≫ eTot.inv) := by
            rw [G.atSource]; simp only [Category.assoc]
        _ = gM ≫ M.sourceInclusion := by
            rw [hSrcInv]; simp only [gM, Category.assoc]
    · have hFace1 : IntervalCorrespondence.intervalFace _ 1 ≫ e1.hom ▷ Δ[1] =
          e1.hom ≫ IntervalCorrespondence.intervalFace _ 1 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      calc
        IntervalCorrespondence.intervalFace _ 1 ≫ (e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv
          = (IntervalCorrespondence.intervalFace _ 1 ≫ e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv :=
            (Category.assoc _ _ _).symm
        _ = e1.hom ≫ (IntervalCorrespondence.intervalFace _ 1 ≫ G.hom) ≫ eTot.inv := by
            rw [hFace1, Category.assoc, Category.assoc]
        _ = e1.hom ≫ (N.targetInclusion ≫ eTot.inv) := by
            rw [G.atTarget]
        _ = M.targetInclusion := by
            rw [hTgtInv, Iso.hom_inv_id_assoc]
    · intro v
      have hv : IntervalCorrespondence.intervalEdge v ≫ (e1.hom ▷ Δ[1]) =
          IntervalCorrespondence.intervalEdge (e1.hom.app (op ⦋0⦌) v) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, ← Category.assoc, hv, Category.assoc]
      have hIsoPb : IsPullback eTot.hom M.projection N.projection (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hOver⟩
      exact (hN.isCartesianEdge_iff_of_isPullback hIsoPb _).2 (by
        simpa [Category.assoc] using hG (e1.hom.app (op ⦋0⦌) v))
  have : (pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 0))
  have : (pullback rTopUniversalProjection.{u}
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y))).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd rTopUniversalProjection.{u}
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y)))
  have hgEq : AreHomotopic gM g := M.areHomotopic_of_isAssociatedRight hM hgM hg
  -- Identify `eAmb` with the opposite of `catInfinityEdgeOf (edgePushforward e₀)`!
  let A : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv.{u + 1} x.1
  let B : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv.{u + 1} y.1
  have hCatEdge : SSet.yonedaEquiv.symm e₀.edge ≫ rTop.{u}.ι =
      catInfinityEdgeOf (C := A) (D := B) (edgePushforward e₀) := by
    have h1 : SSet.yonedaEquiv.symm e₀.edge ≫ rTop.{u}.ι = SSet.yonedaEquiv.symm e₀.edge.1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [h1]
    exact edge_eq e₀
  have heAmb_eq : eAmb = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (catInfinityEdgeOf (C := A) (D := B) (edgePushforward e₀)) ≫
      catInfinity.oppositeIso.{u + 1}.hom := by
    dsimp only [eAmb, rTopOpToAmbient]
    rw [heEq, Category.assoc, ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp,
      hCatEdge]
  obtain ⟨hSrc, hTgt, hAmbFun⟩ := ambientOppositeEdgeFunctor_eq (C := A) (D := B) (edgePushforward e₀)
  -- Apply `ambientUniversalEdgePullback_areHomotopic_canonical` to `eAmb` and `gN`!
  have hAmb := ambientUniversalEdgePullback_areHomotopic_canonical.{u + 1} eAmb gN hgN
  have hPtAmb0 : edgeEndpointPoint eAmb 0 =
      SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y) ≫ rTopOpToAmbient.{u} := by
    rw [← hPt0]; exact hE0_eq.symm
  have hPtAmb1 : SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x) ≫ rTopOpToAmbient.{u} =
      edgeEndpointPoint eAmb 1 := by
    rw [← hPt1]; exact hE1_eq
  -- Relate `e1, e0` to `rTopFiberToAmbientIso x` and `rTopFiberToAmbientIso y` via `hPt1, hPt0`!
  have hE1 : (rTopFiberToAmbientIso x).inv ≫
      eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫ e1.hom =
      eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb1) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pb1.isoPullback_hom_fst,
        ← Category.assoc _ (pullback.fst rTopUniversalProjection.{u} _),
        eqToHom_pullback_congr rTopUniversalProjection.{u} hPt1.symm,
        eqToHom_pullback_congr ambientUniversalProjection.{u + 1}.hom hPtAmb1]
      have hInv : (rTopFiberToAmbientIso x).inv ≫
          pullback.fst rTopUniversalProjection.{u}
            (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x)) ≫
          pullback.fst ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u} =
          pullback.fst ambientUniversalProjection.{u + 1}.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x) ≫ rTopOpToAmbient.{u}) := by
        rw [← (IsPullback.of_hasPullback rTopUniversalProjection.{u}
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x))
          |>.paste_horiz (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom
            rTopOpToAmbient.{u})).isoPullback_hom_fst]
        exact (rTopFiberToAmbientIso x).inv_hom_id_assoc _
      exact hInv
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hE0 : e0.inv ≫ eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0) =
      eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
        (rTopFiberToAmbientIso y).inv := by
    rw [Iso.eq_comp_inv]
    apply pullback.hom_ext
    · have hFstY : (rTopFiberToAmbientIso y).hom ≫
          pullback.fst ambientUniversalProjection.{u + 1}.hom
            (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y) ≫ rTopOpToAmbient.{u}) =
          pullback.fst rTopUniversalProjection.{u}
            (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y)) ≫
          pullback.fst ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u} :=
        (IsPullback.of_hasPullback rTopUniversalProjection.{u}
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y))
          |>.paste_horiz (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom
            rTopOpToAmbient.{u})).isoPullback_hom_fst
      rw [Category.assoc, Category.assoc, hFstY,
        ← Category.assoc (eqToHom _) (pullback.fst rTopUniversalProjection.{u} _),
        eqToHom_pullback_congr rTopUniversalProjection.{u} hPt0,
        eqToHom_pullback_congr ambientUniversalProjection.{u + 1}.hom hPtAmb0]
      rw [← pb0.isoPullback_hom_fst, Iso.inv_hom_id_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Transport `ambientUniversalFiberComparison` along the equality of base points `hPt1, hPt0`!
  have hCompCast : ∀ {p q : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
      (hpq : p = q),
      ambientUniversalFiberComparison.{u + 1} p ≫
        eqToHom (congrArg (fun r ↦ pullback ambientUniversalProjection.{u + 1}.hom r) hpq) =
      eqToHom (congrArg (fun r ↦ (ambientMarkedValue (coherentNerveVertexEquiv
        ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv r))).obj) hpq) ≫
        ambientUniversalFiberComparison.{u + 1} q := by
    rintro p _ rfl; simp
  -- Transport `hAmb` across `heAmb_eq`, `hAmbFun`, `hE1`, `hE0`, and `hgEq`!
  have hPushLift : (SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) =
      eqToHom (by
        change (SSet.uliftFunctor.{u + 2, u + 1}).obj A.1 =
          (SSet.uliftFunctor.{u + 2, u + 1}).obj (ambientOppositeEdgeTarget eAmb).1
        rw [heAmb_eq, hTgt]) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor eAmb) ≫
      eqToHom (by
        change (SSet.uliftFunctor.{u + 2, u + 1}).obj (ambientOppositeEdgeSource eAmb).1 =
          (SSet.uliftFunctor.{u + 2, u + 1}).obj B.1
        rw [heAmb_eq, hSrc]) := by
    have hGen : ∀ (k : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (hk : k = (stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (catInfinityEdgeOf (C := A) (D := B) (edgePushforward e₀)) ≫
          catInfinity.oppositeIso.{u + 1}.hom),
        (SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) =
        eqToHom (by rw [hk, hTgt]) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor k) ≫
          eqToHom (by rw [hk, hSrc]) := by
      rintro _ rfl
      have hMapEqToHom : ∀ {P Q : SSet.{u + 1}} (hPQ : P = Q),
          (SSet.uliftFunctor.{u + 2, u + 1}).map (eqToHom hPQ) =
            eqToHom (congrArg (SSet.uliftFunctor.{u + 2, u + 1}).obj hPQ) := by
        rintro P _ rfl; simp
      calc
        (SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀)
          = (SSet.uliftFunctor.{u + 2, u + 1}).map
              (eqToHom (congrArg Subtype.val hTgt).symm ≫
                ambientOppositeEdgeFunctor _ ≫ eqToHom (congrArg Subtype.val hSrc)) := by
            rw [hAmbFun]
        _ = _ := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              hMapEqToHom, hMapEqToHom]
    exact hGen eAmb heAmb_eq
  -- Assemble the chain of equalities and homotopies!
  have hDom1 : (SSet.uliftFunctor.{u + 2, u + 1}).obj A.1 =
      (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (edgeEndpointPoint eAmb 1)))).obj := by
    change (SSet.uliftFunctor.{u + 2, u + 1}).obj A.1 =
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (ambientOppositeEdgeTarget eAmb).1
    rw [heAmb_eq, hTgt]
  have hStep1 :
      rTopFiberComparison x ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
        gM ≫ eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0) =
      eqToHom hDom1 ≫
      (ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gN) ≫
      eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
        (rTopFiberToAmbientIso y).inv := by
    dsimp only [rTopFiberComparison, gM]
    have hL : (rTopFiberToAmbientIso x).inv ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
        e1.hom ≫ gN ≫ e0.inv ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0) =
        eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb1) ≫
        gN ≫ eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
        (rTopFiberToAmbientIso y).inv := by
      calc
        (rTopFiberToAmbientIso x).inv ≫
            eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
            e1.hom ≫ gN ≫ e0.inv ≫
            eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0)
          = ((rTopFiberToAmbientIso x).inv ≫
              eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
              e1.hom) ≫ gN ≫
            (e0.inv ≫ eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0)) := by
            simp only [Category.assoc]
        _ = eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb1) ≫
            gN ≫ eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
            (rTopFiberToAmbientIso y).inv := by
            rw [hE1, hE0]
    simp only [Category.assoc]
    rw [hL, ← Category.assoc (ambientUniversalFiberComparison.{u + 1} _), hCompCast hPtAmb1]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans]
  have hStep2 :
      eqToHom hDom1 ≫
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor eAmb) ≫
        ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0)) ≫
      eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
        (rTopFiberToAmbientIso y).inv =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) ≫ rTopFiberComparison y := by
    rw [hPushLift]
    dsimp only [rTopFiberComparison]
    simp only [Category.assoc]
    rw [← Category.assoc (ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0)),
      hCompCast hPtAmb0]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans]
  have hMain : AreHomotopic
      (rTopFiberComparison x ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
        gM ≫ eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) ≫ rTopFiberComparison y) := by
    have h := (hAmb.comp_left (eqToHom hDom1)).comp_right
      (eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
        (rTopFiberToAmbientIso y).inv)
    have h' : AreHomotopic
        (eqToHom hDom1 ≫ (ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 1) ≫ gN) ≫
          eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
            (rTopFiberToAmbientIso y).inv)
        (eqToHom hDom1 ≫ ((SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor eAmb) ≫
          ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0)) ≫
          eqToHom (congrArg (fun p ↦ pullback ambientUniversalProjection.{u + 1}.hom p) hPtAmb0) ≫
            (rTopFiberToAmbientIso y).inv) := by
      simpa only [Category.assoc] using h
    rw [← hStep1, hStep2] at h'
    exact h'
  have hComp : AreHomotopic
      (rTopFiberComparison x ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
        gM ≫ eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0))
      (rTopFiberComparison x ≫
        eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt1.symm) ≫
        g ≫ eqToHom (congrArg (fun p ↦ pullback rTopUniversalProjection.{u} p) hPt0)) :=
    ((hgEq.comp_right _).comp_left _).comp_left _
  exact hComp.symm.trans hMain

/-- **Canonical edge transport for `rTopUniversalProjection` (left adjoint / inverse image).**
For every edge `e₀ : Edge x y` in `RTop`, any geometric morphism `p` whose pushforward is homotopic
to `edgePushforward e₀`, and any associated left functor `f` of the opposite edge of
`rTopUniversalProjection`, `rTopFiberComparison` intertwines `p.inverseImage↑` with `f`. -/
theorem areHomotopic_rTopFiberComparison_edgePushout
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e₀ : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (hp : AreHomotopic p.pushforward (edgePushforward e₀))
    (f : pullback rTopUniversalProjection.{u} (edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge e₀).edge) 0) ⟶
      pullback rTopUniversalProjection.{u} (edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge e₀).edge) 1))
    (hf : (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u}
      (SSet.yonedaEquiv.symm (opEdge e₀).edge)).IsAssociatedLeft f) :
    let e := SSet.yonedaEquiv.symm (opEdge e₀).edge
    have hPt1 : edgeEndpointPoint e 1 = SSet.const (opObjEquiv.symm x) := by
      apply SSet.yonedaEquiv.injective
      rw [edgeEndpointPoint_one, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const]
      exact (opEdge e₀).tgt_eq
    have hPt0 : edgeEndpointPoint e 0 = SSet.const (opObjEquiv.symm y) := by
      apply SSet.yonedaEquiv.injective
      rw [edgeEndpointPoint_zero, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        SSet.yonedaEquiv_const]
      exact (opEdge e₀).src_eq
    AreHomotopic
      (rTopFiberComparison y ≫
        eqToHom (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt0.symm) ≫ f ≫
        eqToHom (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt1))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map p.inverseImage ≫ rTopFiberComparison x) := by
  intro e hPt1 hPt0
  let hpCart := isCartesianFibration_rTopUniversalProjection.{u}
  let hpCo := isCocartesianFibration_rTopUniversalProjection.{u}
  have : InnerFibration rTopUniversalProjection.{u} := hpCart.innerFibration
  let M := IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e
  have hMCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hpCart
  have hMCo : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hpCo
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hMCart
  have : (vertexCarrier x.1).Quasicategory := vertexCarrier_quasicategory x.1
  have : (vertexCarrier y.1).Quasicategory := vertexCarrier_quasicategory y.1
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexCarrier x.1)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexCarrier y.1)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 0))
  have : (pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 1))
  have : (pullback rTopUniversalProjection.{u}
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x))).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd rTopUniversalProjection.{u}
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x)))
  have : (pullback rTopUniversalProjection.{u}
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y))).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd rTopUniversalProjection.{u}
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm y)))
  let c0 := eqToIso (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt0)
  let c1 := eqToIso (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt1)
  let f' := c0.inv ≫ f ≫ c1.hom
  let g' := c1.inv ≫ g ≫ c0.hom
  -- `f ⊣ g` from the bicartesian correspondence `M`, hence `f' ⊣ g'`.
  have hadjFG : IsQuasicategoryLeftAdjoint f g :=
    ⟨⟨M, inferInstance, inferInstance, hMCart, hMCo⟩, hf, hg⟩
  have hadjF'G' : IsQuasicategoryLeftAdjoint f' g' := by
    have h1 : IsQuasicategoryLeftAdjoint c0.inv c0.hom :=
      isQuasicategoryLeftAdjoint_of_iso c0.symm
    have h2 : IsQuasicategoryLeftAdjoint c1.hom c1.inv :=
      isQuasicategoryLeftAdjoint_of_iso c1
    have h3 : IsQuasicategoryLeftAdjoint (c0.inv ≫ f) (g ≫ c0.hom) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ h1 hadjFG
    simpa only [f', g', Category.assoc] using isQuasicategoryLeftAdjoint_comp _ _ _ _ h3 h2
  -- Get homotopy inverses `vx, vy` to `rTopFiberComparison x, rTopFiberComparison y`.
  obtain ⟨vx, hvx1, hvx2⟩ := (categoricalEquivalences_iff_exists_inverse
    (rTopFiberComparison x)).1 (categoricalEquivalences_rTopFiberComparison x)
  obtain ⟨vy, hvy1, hvy2⟩ := (categoricalEquivalences_iff_exists_inverse
    (rTopFiberComparison y)).1 (categoricalEquivalences_rTopFiberComparison y)
  have hvx1' : AreHomotopic (rTopFiberComparison x ≫ vx) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvx1
  have hvx2' : AreHomotopic (vx ≫ rTopFiberComparison x) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvx2
  have hvy1' : AreHomotopic (rTopFiberComparison y ≫ vy) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvy1
  have hvy2' : AreHomotopic (vy ≫ rTopFiberComparison y) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvy2
  -- Both `rTopFiberComparison y ≫ f' ≫ vx` and `p.inverseImage↑` are left adjoint to `p.pushforward↑`!
  have hadjL1 : IsQuasicategoryLeftAdjoint (rTopFiberComparison y ≫ f' ≫ vx)
      (rTopFiberComparison x ≫ g' ≫ vy) := by
    have hCy : IsQuasicategoryLeftAdjoint (rTopFiberComparison y) vy :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id hvy1' hvy2'
    have hVx : IsQuasicategoryLeftAdjoint vx (rTopFiberComparison x) :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id hvx2' hvx1'
    have hMid : IsQuasicategoryLeftAdjoint (rTopFiberComparison y ≫ f') (g' ≫ vy) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hCy hadjF'G'
    simpa only [Category.assoc] using isQuasicategoryLeftAdjoint_comp _ _ _ _ hMid hVx
  have hRightHom : AreHomotopic (rTopFiberComparison x ≫ g' ≫ vy)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map p.pushforward) := by
    have hR := areHomotopic_rTopFiberComparison_edgePullback e₀ g hg
    have hR1 : AreHomotopic (rTopFiberComparison x ≫ g' ≫ vy)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) ≫ rTopFiberComparison y ≫ vy) := by
      change AreHomotopic (rTopFiberComparison x ≫
        (eqToHom (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt1.symm) ≫ g ≫
        eqToHom (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt0)) ≫ vy) _
      simpa only [Category.assoc] using hR.comp_right vy
    have hR2 : AreHomotopic
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀) ≫ rTopFiberComparison y ≫ vy)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀)) := by
      simpa only [Category.comp_id] using hvy1'.comp_left _
    have hR3 : AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgePushforward e₀))
        ((SSet.uliftFunctor.{u + 2, u + 1}).map p.pushforward) :=
      (areHomotopic_uliftFunctor_map hp).symm
    exact hR1.trans (hR2.trans hR3)
  have hadjL1' : IsQuasicategoryLeftAdjoint (rTopFiberComparison y ≫ f' ≫ vx)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map p.pushforward) :=
    hadjL1.of_areHomotopic_right hRightHom
  have hUniq : AreHomotopic (rTopFiberComparison y ≫ f' ≫ vx)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map p.inverseImage) :=
    hadjL1'.areHomotopic_leftAdjoint p.adjunction.ulift
  have hPost := hUniq.comp_right (rTopFiberComparison x)
  have hCancel : AreHomotopic ((rTopFiberComparison y ≫ f' ≫ vx) ≫ rTopFiberComparison x)
      (rTopFiberComparison y ≫ f') := by
    have h1 := (hvx2'.comp_left f').comp_left (rTopFiberComparison y)
    simpa only [Category.assoc, Category.comp_id] using h1
  exact hCancel.symm.trans hPost

end RTopCanonicalTransport

end

end HigherToposTheory.ToposShape
