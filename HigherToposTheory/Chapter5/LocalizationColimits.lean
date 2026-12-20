module

public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.Localizations

import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.Localizations
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Colimits in a localization

[HTT Remark 5.2.7.5, April 9, 2017, printed p. 367](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=385).
Given a localization `L ⊣ G`, the image under `L` of a colimit cone on `q ≫ G` is colimiting.
The counit compares its restriction with `q`. Extending that equivalence to the cone gives a
colimit cone whose restriction is strictly `q`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHomMap)
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder
  isEquivalenceCylinder_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "𝓗" => SimplicialGeometricHomotopyCategory
local notation "ho" => SSet.HomotopyCategory.homMk
local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

variable {K C D : SSet.{u}} {L : C ⟶ D} {G : D ⟶ C}

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_enrichedUnit {A B : Type u} [EnrichedCategory 𝓗 A] [EnrichedCategory 𝓗 B]
    {F : EnrichedFunctor 𝓗 A B} {R : EnrichedFunctor 𝓗 B A}
    (adj : HomotopyEnrichedAdjunction F R) (hF : ∀ a b, IsIso (F.map a b)) (b : A) :
    IsIso (ForgetEnrichment.homOf 𝓗 (adj.unit b)) := by
  apply isIso_of_yoneda_map_bijective
  intro a
  let a' := ForgetEnrichment.to 𝓗 a
  let U := homotopyHomPostcompose a' (adj.unit b)
  have : IsIso U := by
    dsimp only [U]
    rw [adj.naturality, Category.assoc]
    let := hF a' b
    let := adj.isIso_homMap a' (F.obj b)
    infer_instance
  -- Apply the tensor-unit points functor to the enriched postcomposition isomorphism.
  let e := (Iso.refl (𝟙_ 𝓗)).homCongr (asIso U)
  convert e.bijective using 1
  funext f
  change eHomEquiv 𝓗 (f ≫ ForgetEnrichment.homOf 𝓗 (adj.unit b)) =
    𝟙 _ ≫ eHomEquiv 𝓗 f ≫ U
  rw [Category.id_comp, eHomEquiv_comp]
  dsimp only [U, homotopyHomPostcompose, eHomWhiskerLeft]
  rw [unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_op_enrichedMap (hG : SimplicialMap.IsFullyFaithful G)
    (a b : SimplicialMap.homotopyEnrichment D.op) :
    IsIso ((SimplicialMap.homotopyEnrichedFunctor (opFunctor.map G)).map a b) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective D.op a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective D.op b
  obtain ⟨x, rfl⟩ := (opObjEquiv (X := D)).symm.surjective x
  obtain ⟨y, rfl⟩ := (opObjEquiv (X := D)).symm.surjective y
  have : IsIso (homotopyHomMap G (x := y) (y := x) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory G).1 hG y x
  have hc : IsIso ((geometricHomOppositeIso y x).hom ≫ homotopyHomMap G rfl rfl) :=
    inferInstance
  let m := homotopyHomMap (opFunctor.map G) (x := opObjEquiv.symm x) (y := opObjEquiv.symm y)
    (x' := opObjEquiv.symm (G.app _ x)) (y' := opObjEquiv.symm (G.app _ y)) rfl rfl
  let j := (geometricHomOppositeIso (G.app _ y) (G.app _ x)).hom
  have hmj : m ≫ j = (geometricHomOppositeIso y x).hom ≫ homotopyHomMap G rfl rfl :=
    geometricHomOppositeIso_naturality G y x
  have : IsIso (m ≫ j) := hmj.symm ▸ hc
  have hMap := IsIso.of_isIso_comp_right m j
  dsimp only [m] at hMap
  unfold homotopyHomMap realizedHomMap LeanFormalizations.Quasicategories.RightMappingComparison.homMap at hMap
  rwa [Functor.map_comp, isIso_comp_right_iff] at hMap

private theorem isIso_of_enrichedEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y)
    (h : IsIso (ForgetEnrichment.homOf 𝓗 (homotopyEnrichmentEdge e))) : IsIso (ho e) := by
  let F := hoToForgetEnrichment X
  let ff : F.FullyFaithful :=
    (Cat.equivOfIso (coherentRealizationComponentsIso.app X).symm).fullyFaithfulFunctor.comp
      (SimplicialFunctor.geometricComponentComparisonFullyFaithful (coherentRealization.obj X))
  let f := SSet.yonedaEquiv.symm e.edge
  have hx : f.app _ (iv 0) = x := edgeYoneda_source e
  have hy : f.app _ (iv 1) = y := edgeYoneda_target e
  have aux (f : (Δ[1] : SSet.{u}) ⟶ X) {a b : X _⦋0⦌} (e' : Edge a b)
      (ha : f.app _ (iv 0) = a) (hb : f.app _ (iv 1) = b)
      (he : SSet.yonedaEquiv.symm e'.edge = f)
      (hi : IsIso (ForgetEnrichment.homOf 𝓗 (homotopyEnrichmentEdge e'))) : IsIso (ho e') := by
    subst a b
    have he' : e' = edgeOfSimplicialMap f := Edge.ext
      ((Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv he))
    subst e'
    have raw : homotopyEnrichmentEdge (edgeOfSimplicialMap f) =
        SimplicialMap.homotopyEnrichmentEdge f := by
      rw [homotopyEnrichmentEdge_formula, SimplicialMap.homotopyEnrichmentEdge_eq f geometricIntervalPoint]
      have compare (g : (Δ[1] : SSet.{u}) ⟶ X) (hg : g = f)
          (ha : g.app _ (iv 0) = f.app _ (iv 0)) (hb : g.app _ (iv 1) = f.app _ (iv 1)) :
          geometricIntervalEdgePoint g ha hb = geometricIntervalPoint ≫ homotopyHomMap f rfl rfl := by
        subst g
        rfl
      exact compare _ (Equiv.symm_apply_apply _ _) _ _
    rw [raw, hoToForgetEnrichment_homMk_edge, isIso_comp_left_iff, isIso_comp_right_iff] at hi
    exact ff.isIso_of_isIso_map _
  exact aux f e hx hy rfl h

private def reverseCylinder {A B : SSet.{u}} (h : A.op ⊗ (Δ[1] : SSet.{u}) ⟶ B.op) :
    A ⊗ (Δ[1] : SSet.{u}) ⟶ B :=
  (opFunctorCompOpFunctorIso.inv.app A ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
    (Functor.Monoidal.μIso opFunctor A.op Δ[1]).hom ≫ opFunctor.map h ≫
      opFunctorCompOpFunctorIso.hom.app B

private theorem reverseCylinder_zero {A B : SSet.{u}} (h : A.op ⊗ (Δ[1] : SSet.{u}) ⟶ B.op) :
    ι₀ ≫ reverseCylinder h =
      opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map (ι₁ ≫ h) ≫
        opFunctorCompOpFunctorIso.hom.app B := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem reverseCylinder_one {A B : SSet.{u}} (h : A.op ⊗ (Δ[1] : SSet.{u}) ⟶ B.op) :
    ι₁ ≫ reverseCylinder h =
      opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map (ι₀ ≫ h) ≫
        opFunctorCompOpFunctorIso.hom.app B := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The counit in the original simplicial sets obtained from a unit of the opposite adjunction. -/
def AdjunctionUnitTransformation.opCounit
    (η : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map L)) :
    SSet.Homotopy (G ≫ L) (𝟙 D) where
  h := reverseCylinder η.h
  h₀ := by
    change ι₀ ≫ reverseCylinder η.h = G ≫ L
    rw [reverseCylinder_zero, η.h₁, ← opFunctor.map_comp]
    change opFunctorCompOpFunctorIso.inv.app D ≫
      (opFunctor ⋙ opFunctor).map (G ≫ L) ≫ opFunctorCompOpFunctorIso.hom.app D = G ≫ L
    rw [opFunctorCompOpFunctorIso.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app,
      Category.id_comp, Functor.id_map]
  h₁ := by
    change ι₁ ≫ reverseCylinder η.h = 𝟙 D
    rw [reverseCylinder_one, η.h₀, opFunctor.map_id]
    calc
      _ = opFunctorCompOpFunctorIso.inv.app D ≫ opFunctorCompOpFunctorIso.hom.app D := by
        exact congrArg (opFunctorCompOpFunctorIso.inv.app D ≫ ·) (Category.id_comp _)
      _ = 𝟙 D := opFunctorCompOpFunctorIso.inv_hom_id_app D
  rel := ((SSet.Subcomplex.isInitialBot (X := D)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private theorem isIso_of_isIso_opEdge {X : SSet.{u}} [X.Quasicategory] [X.op.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) (h : IsIso (ho (opEdge e))) : IsIso (ho e) := by
  obtain ⟨invData⟩ := (isIso_homMk_iff_nonempty_invStruct (opEdge e)).1 h
  let inverse : Edge y x := Edge.mk (opObjEquiv invData.inv.edge)
    (by simp [δ_opObjEquiv, invData.inv.tgt_eq]) (by simp [δ_opObjEquiv, invData.inv.src_eq])
  have hi : opEdge inverse = invData.inv := Edge.ext (Equiv.symm_apply_apply _ _)
  apply (isIso_homMk_iff_nonempty_invStruct e).2
  exact ⟨⟨inverse, unopTriangle (by simpa only [hi, opEdge_id] using invData.invHomId),
    unopTriangle (by simpa only [hi, opEdge_id] using invData.homInvId)⟩⟩

/-- Whiskering the counit of a fully faithful right adjoint along any diagram gives
an equivalence in the actual functor quasicategory. -/
theorem AdjunctionUnitTransformation.isEquivalenceCylinder_whisker_opCounit
    [C.Quasicategory] [D.Quasicategory]
    (η : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map L))
    (hη : let _ : D.op.Quasicategory := quasicategory_op; η.IsUnit)
    (hG : SimplicialMap.IsFullyFaithful G) (q : K ⟶ D) :
    IsEquivalenceCylinder ((q ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  apply (isEquivalenceCylinder_iff _).2
  intro k
  let d := q.app (op ⦋0⦌) k
  let e := Edge.mk' (cylinderEdge ((q ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h) k)
  have he : (opEdge e).edge = (η.component (opObjEquiv.symm d)).edge := by
    have hComponent := congrArg SSet.yonedaEquiv (η.component_yoneda (opObjEquiv.symm d))
    rw [Equiv.apply_symm_apply] at hComponent
    rw [hComponent, opEdge_edge]
    change opObjEquiv.symm (cylinderEdge ((q ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h) k) = _
    rw [cylinderEdge, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
    let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let c := (SSet.const (opObjEquiv.symm d) : (Δ[1] : SSet.{u}) ⟶ D.op).app (op ⦋1⦌) s
    change opObjEquiv.symm (opObjEquiv (η.h.app (op ⦋1⦌)
        (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) =
      η.h.app (op ⦋1⦌) (c, s)
    rw [Equiv.symm_apply_apply]
    apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ η.h.app (op ⦋1⦌) (c, t))
    apply stdSimplex.ext
    intro j
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    exact Fin.rev_rev j
  have hi : IsIso (ho (η.component (opObjEquiv.symm d))) := by
    apply isIso_of_enrichedEdge
    have hi := isIso_enrichedUnit (η.homotopyEnrichedAdjunction hη) (isIso_op_enrichedMap hG)
      (SimplicialMap.homotopyEnrichmentVertex D.op (opObjEquiv.symm d))
    rw [AdjunctionUnitTransformation.homotopyEnrichedAdjunction_unit,
      enrichedComponent_vertex] at hi
    have transport {A : Type u} [EnrichedCategory 𝓗 A] {a b b' : A} (hb : b = b')
        (p : 𝟙_ 𝓗 ⟶ (a ⟶[𝓗] b))
        (h : IsIso (ForgetEnrichment.homOf 𝓗
          (p ≫ eqToHom (congrArg (fun z : A ↦ a ⟶[𝓗] z) hb)))) :
        IsIso (ForgetEnrichment.homOf 𝓗 p) := by
      subst b'
      simpa using h
    exact transport (unitTargetVertex (f := opFunctor.map G) (g := opFunctor.map L) _).symm _ hi
  apply isIso_of_isIso_opEdge e
  have hinv := ((isIso_homMk_iff_nonempty_invStruct _).1 hi).some
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨hinv.ofEq he.symm⟩

/-- The literal image of a chosen colimit cone on `q ≫ G` is colimiting. The counit of the
specified adjunction extends to an equivalence of this image with a colimit cone on `q`. -/
theorem IsQuasicategoryLeftAdjoint.localizationColimit
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (q : K ⟶ D) (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hp : simplicialJoinInl K Δ[0] ≫ pBar = q ≫ G) (hc : IsColimitDiagram pBar) :
    IsColimitDiagram (pBar ≫ L) ∧
      ∃ (η : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map L)),
        let _ : D.op.Quasicategory := by
          obtain ⟨M, _, _⟩ := hAdj.op
          exact M.sourceQuasicategory
        η.IsUnit ∧
        ∃ E : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D,
          IsEquivalenceCylinder E ∧ ι₀ ≫ E = pBar ≫ L ∧
          (simplicialJoinInl K Δ[0] ▷ (Δ[1] : SSet.{u})) ≫ E =
            (q ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h ∧
          simplicialJoinInl K Δ[0] ≫ (ι₁ ≫ E) = q ∧ IsColimitDiagram (ι₁ ≫ E) := by
  let : C.Quasicategory := by obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let : D.Quasicategory := by obtain ⟨M, _, _⟩ := hAdj; exact M.targetQuasicategory
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hImage := hAdj.isColimitDiagram_comp pBar hc
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono i := mono_rightConeInclusion K
  let ε := (q ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hEnd₀ : ι₀ ≫ ε = i ≫ (pBar ≫ L) := by
    dsimp only [ε]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀, ← Category.assoc, ← hp, Category.assoc]
  have hEnd₁ : ι₁ ≫ ε = q := by
    simp only [ε, SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  have hEquiv := η.isEquivalenceCylinder_whisker_opCounit hη hG q
  obtain ⟨E, hE₀, hEbase, hEinv⟩ := exists_equivalenceCylinder_extension_of_mono i (pBar ≫ L) ε
    hEnd₀ ((isIso_homMk_iff_nonempty_invStruct _).1 hEquiv)
  let : ((ihom (simplicialJoin K (Δ[0] : SSet.{u}))).obj D).Quasicategory := inferInstance
  have hE : IsEquivalenceCylinder E := (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hIso := functionSpaceIsoClass_eq_of_cylinder E fun t ↦
    (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff E).1 hE t)
  rw [hE₀] at hIso
  let : InnerFibration (stdSimplex.isTerminalObj₀.from D) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have hColimit := (isRelativeColimitDiagram_stdSimplexZero_iff (ι₁ ≫ E)).1
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq (stdSimplex.isTerminalObj₀.from D)
      hIso).1 ((isRelativeColimitDiagram_stdSimplexZero_iff (pBar ≫ L)).2 hImage))
  refine ⟨hImage, η, hη, E, hE, hE₀, hEbase, ?_, hColimit⟩
  change i ≫ ι₁ ≫ E = q
  rw [← SSet.ι₁_comp_assoc, hEbase, hEnd₁]

/-- A localization inherits colimits of any specified simplicial shape. -/
theorem IsLocalizationFunctor.hasColimitsOfShape (hL : IsLocalizationFunctor L)
    (hC : ∀ p : K ⟶ C, ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ pBar = p ∧ IsColimitDiagram pBar) (q : K ⟶ D) :
    ∃ qBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl K Δ[0] ≫ qBar = q ∧ IsColimitDiagram qBar := by
  obtain ⟨G, hAdj, hG⟩ := hL
  obtain ⟨pBar, hp, hc⟩ := hC (q ≫ G)
  obtain ⟨_, _, _, E, _, _, _, hq, hColimit⟩ := hAdj.localizationColimit hG q pBar hp hc
  exact ⟨ι₁ ≫ E, hq, hColimit⟩

end

end HigherToposTheory
