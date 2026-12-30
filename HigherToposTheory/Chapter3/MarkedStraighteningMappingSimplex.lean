module

public import HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
public import HigherToposTheory.Chapter3.MarkedStraighteningRestriction
public import HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes
import HigherToposTheory.Chapter2.Bifibrations
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial MonoidalCategory

public section

set_option backward.isDefEq.respectTransparency false

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

variable {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1))

private abbrev vertexMap := cartesianMappingSimplexVertexMap.{u} i

private abbrev value := D.obj (op i)

private def fiberInclusion : value D i ⟶ cartesianMappingSimplex D :=
  (cartesianMappingSimplexVertexFiberIso D i).inv ≫
    pullback.fst (cartesianMappingSimplexProjection D) (vertexMap i)

private theorem fiberInclusion_map_mem_iff (e : (Δ[1] : SSet.{u}) ⟶ value D i) :
    e ≫ fiberInclusion D i ∈ (markedCartesianMappingSimplex D).marked ↔
      e ∈ (flat.obj (value D i)).marked := by
  let t := SSet.yonedaEquiv e
  have h : SSet.yonedaEquiv (e ≫ fiberInclusion D i) =
      ⟨SimplexCategory.const ⦋1⦌ ⦋n⦌ i, t⟩ := by
    rw [SSet.yonedaEquiv_comp]
    exact cartesianMappingSimplexVertexFiberIso_inv_fst_app D i (op ⦋1⦌) t
  rw [← SSet.yonedaEquiv.symm_apply_apply (e ≫ fiberInclusion D i), h]
  have ht : t ∈ (value D i).degenerate 1 ↔ e ∈ (flat.obj (value D i)).marked := by
    rw [← isDegenerateEdge_iff_mem_degenerate e, mem_flat_marked_iff]
    exact exists_congr fun _ ↦ eq_comm
  exact (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D
    (SimplexCategory.const ⦋1⦌ ⦋n⦌ i) t).trans ht

private def markedFiberInclusion : flat.obj (value D i) ⟶ markedCartesianMappingSimplex D :=
  (flatHomEquiv _ _).symm (fiberInclusion D i)

private theorem fiberInclusion_isPullback :
    IsPullback (fiberInclusion D i)
      (straighteningToPoint (value D i)) (cartesianMappingSimplexProjection D) (vertexMap i) := by
  let e := cartesianMappingSimplexVertexFiberIso D i
  have h : e.inv ≫ pullback.snd (cartesianMappingSimplexProjection D) (vertexMap i) =
      straighteningToPoint (value D i) := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm rfl h
  rw [← h, fiberInclusion, Category.assoc, pullback.condition, Category.assoc]

private theorem markedFiberInclusion_isPullback :
    IsPullback (markedFiberInclusion D i) (pointProbe.obj (flat.obj (value D i))).hom
      (markedCartesianMappingSimplexOver D).hom (sharp.map (vertexMap i)) := by
  let h := fiberInclusion_isPullback D i
  have w : markedFiberInclusion D i ≫ (markedCartesianMappingSimplexOver D).hom =
      (pointProbe.obj (flat.obj (value D i))).hom ≫ sharp.map (vertexMap i) := MarkedSSet.hom_ext h.w
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  have hs := congrArg MarkedSSet.Hom.hom s.condition
  let k : s.pt ⟶ flat.obj (value D i) :=
    ⟨h.lift s.fst.hom s.snd.hom hs, fun {e} he ↦ by
      apply (fiberInclusion_map_mem_iff D i _).1
      rw [Category.assoc, h.lift_fst]
      exact s.fst.map_mem he⟩
  refine ⟨k, MarkedSSet.hom_ext (h.lift_fst _ _ _), MarkedSSet.hom_ext (h.lift_snd _ _ _), ?_⟩
  intro m hm₁ hm₂
  exact MarkedSSet.hom_ext (h.hom_ext
    ((congrArg MarkedSSet.Hom.hom hm₁).trans (h.lift_fst _ _ _).symm)
    ((congrArg MarkedSSet.Hom.hom hm₂).trans (h.lift_snd _ _ _).symm))

/-- The strict marked fiber of the literal mapping simplex is its original
diagram value with the minimal marking. -/
def markedCartesianMappingSimplexVertexFiberIso :
    pointProbe.obj (flat.obj (D.obj (op i))) ≅
      (Over.pullback (sharp.map (cartesianMappingSimplexVertexMap.{u} i))).obj
        (markedCartesianMappingSimplexOver D) :=
  let h := markedFiberInclusion_isPullback D i
  Over.isoMk h.isoPullback h.isoPullback_hom_snd

/-- The literal comparison map of HTT Lemma 3.2.3.3. It is induced by the
strict marked fiber inclusion and the original adjunction. -/
def markedCartesianMappingSimplexStraighteningComparison :
    markedPointStraighteningFunctor.obj (flat.obj (D.obj (op i))) ⟶
      ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))).obj
        (markedCartesianMappingSimplexOver D)).value
        ((coherentRealization.map (cartesianMappingSimplexVertexMap.{u} i)).obj straighteningPointObject) := by
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let X := markedCartesianMappingSimplexOver D
  let s := cartesianMappingSimplexVertexMap.{u} i
  let e := markedCartesianMappingSimplexVertexFiberIso D i
  let F := coherentMarkedStraighteningFunctor straighteningPointIdentity
  let l := coherentRealization.map s ≫ φ
  let q := coherentMarkedStraighteningPullbackComparison s φ X
  have hl : l.obj straighteningPointObject = (coherentRealization.map s).obj straighteningPointObject := by
    change (coherentRealization.map s ≫ 𝟙 _).obj _ = _
    rw [Category.comp_id]
  exact pointStraighteningIso.inv.app _ ≫ pointEval.map (F.map e.hom) ≫
    pointEval.map q ≫ eqToHom (restrict_value l _ _ |>.trans
      (congrArg (((coherentMarkedStraighteningFunctor φ).obj X).value) hl))

private def restrictIdentityIso (B : SmallSimplicialCategory.{u}) :
    restrict (𝟙 B) ≅ 𝟭 (MarkedSimplicialPresheafDiagram B) := by
  let component (F : MarkedSimplicialPresheafDiagram B) :
      (restrict (𝟙 B)).obj F ≅ F := by
    have ha (x y : B) : ((restrict (𝟙 B)).obj F).diagram.presheaf.action x y =
        F.diagram.presheaf.action x y := by
      change ((SimplicialPresheafDiagram.restrict (𝟙 B)).obj F.diagram).presheaf.action x y = _
      rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
      change (𝟙 (x ⟶[SSet.{u}] y)) ▷ _ ≫ F.diagram.presheaf.action x y = _
      simp
    let m : (restrict (𝟙 B)).obj F ⟶ F :=
      ⟨SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
          rw [ha]
          simp),
        fun x e he ↦ by
          change e ≫ SimplicialPresheaf.Transformation.mapValue
            (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
          rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
          change e ≫ 𝟙 (F.diagram.presheaf.value x) ∈ F.marked x
          exact (Category.comp_id (show Δ[1] ⟶ F.diagram.presheaf.value x from e)).symm ▸ he⟩
    let r : F ⟶ (restrict (𝟙 B)).obj F :=
      ⟨SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
          rw [ha]
          simp),
        fun x e he ↦ by
          change e ≫ SimplicialPresheaf.Transformation.mapValue
            (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
          rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
          change e ≫ 𝟙 (F.diagram.presheaf.value x) ∈ F.marked x
          exact (Category.comp_id (show Δ[1] ⟶ F.diagram.presheaf.value x from e)).symm ▸ he⟩
    refine ⟨m, r, ?_, ?_⟩
    · apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      change SimplicialPresheafDiagram.component (m.hom ≫ r.hom) x =
        SimplicialPresheafDiagram.component (𝟙 ((restrict (𝟙 B)).obj F).diagram) x
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
      simp [m, r, SimplicialPresheaf.Transformation.mapValue_ofAction]
    · apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      change SimplicialPresheafDiagram.component (r.hom ≫ m.hom) x =
        SimplicialPresheafDiagram.component (𝟙 F.diagram) x
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
      simp [m, r, SimplicialPresheaf.Transformation.mapValue_ofAction]
  refine NatIso.ofComponents component fun {F G} f ↦ ?_
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  change SimplicialPresheafDiagram.component (((restrict (𝟙 B)).map f).hom ≫
    (component G).hom.hom) x =
    SimplicialPresheafDiagram.component ((component F).hom.hom ≫ f.hom) x
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
  change SimplicialPresheafDiagram.component ((SimplicialPresheafDiagram.restrict (𝟙 B)).map f.hom) x ≫
    SimplicialPresheafDiagram.component (component G).hom.hom x =
    SimplicialPresheafDiagram.component (component F).hom.hom x ≫
      SimplicialPresheafDiagram.component f.hom x
  rw [SimplicialPresheafDiagram.restrict_component]
  change SimplicialPresheafDiagram.component f.hom x ≫ _ =
    _ ≫ SimplicialPresheafDiagram.component f.hom x
  simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  change SimplicialPresheafDiagram.component f.hom x ≫ 𝟙 (G.diagram.presheaf.value x) =
    𝟙 (F.diagram.presheaf.value x) ≫ SimplicialPresheafDiagram.component f.hom x
  rw [Category.comp_id, Category.id_comp]

private theorem isIso_coherentMarkedStraighteningPullbackComparison_id
    {S : SSet.{u}} (X : MarkedSSetOver S) :
    IsIso (coherentMarkedStraighteningPullbackComparison (𝟙 S) (𝟙 _) X) := by
  let l := coherentRealization.map (𝟙 S) ≫ 𝟙 (coherentRealization.obj S)
  have hl : l = 𝟙 _ := by
    change coherentRealization.map (𝟙 S) ≫ _ = _
    simp
  let : (restrict l).IsEquivalence := by
    rw [hl]
    exact Functor.isEquivalence_of_iso (restrictIdentityIso _).symm
  let : (Over.pullback (sharp.map (𝟙 S))).IsEquivalence := by
    rw [CategoryTheory.Functor.map_id]
    exact Functor.isEquivalence_of_iso Over.pullbackId.symm
  have : IsIso ((Over.mapPullbackAdj (sharp.map (𝟙 S))).counit.app X) := inferInstance
  unfold coherentMarkedStraighteningPullbackComparison
  rw [Adjunction.homEquiv_unit]
  infer_instance

/-- The literal comparison of Lemma 3.2.3.3 is an isomorphism in dimension zero. -/
theorem isIso_markedCartesianMappingSimplexStraighteningComparison_zero
    (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (i : Fin 1) :
    IsIso (markedCartesianMappingSimplexStraighteningComparison D i) := by
  let v := cartesianMappingSimplexVertexMap.{u} i
  have hv : v = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (coherentMarkedStraighteningPullbackComparison v (𝟙 _)
    (markedCartesianMappingSimplexOver D)) :=
    hv.symm ▸ isIso_coherentMarkedStraighteningPullbackComparison_id (markedCartesianMappingSimplexOver D)
  unfold markedCartesianMappingSimplexStraighteningComparison
  infer_instance

/-- Evaluating the restriction comparison gives the same weak-equivalence
test as the literal comparison after identifying its point and label. -/
theorem absoluteCartesianEquivalences_markedMappingSimplexComparison_iff :
    absoluteCartesianEquivalences (markedCartesianMappingSimplexStraighteningComparison D i) ↔
      absoluteCartesianEquivalences
        ((MarkedSimplicialPresheafDiagram.evaluate straighteningPointObject).map
          ((coherentMarkedStraighteningFunctor straighteningPointIdentity).map
            (markedCartesianMappingSimplexVertexFiberIso D i).hom ≫
            coherentMarkedStraighteningPullbackComparison (cartesianMappingSimplexVertexMap.{u} i)
              (𝟙 _) (markedCartesianMappingSimplexOver D))) := by
  unfold markedCartesianMappingSimplexStraighteningComparison
  let m := (coherentMarkedStraighteningFunctor straighteningPointIdentity).map
    (markedCartesianMappingSimplexVertexFiberIso D i).hom
  let f := coherentMarkedStraighteningPullbackComparison (cartesianMappingSimplexVertexMap.{u} i)
    (𝟙 _) (markedCartesianMappingSimplexOver D)
  let j := pointStraighteningIso.inv.app (flat.obj (D.obj (op i)))
  let W := absoluteCartesianEquivalences.{u}
  change W (j ≫ pointEval.map m ≫ pointEval.map f ≫ eqToHom _) ↔ W (pointEval.map (m ≫ f))
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc (pointEval.map m), ← Category.assoc j]
  let hasIso (A : MarkedSSet.{u}) {C : MarkedSSet.{u}} (g : A ⟶ C) [IsIso g] : W g :=
    isCartesianEquivalence_of_isIso (overPointFunctor.map g)
  constructor
  · intro h
    exact W.of_precomp j _ (hasIso _ j) (W.of_postcomp _ _ (hasIso _ (eqToHom _)) h)
  · intro h
    exact W.comp_mem _ _ (W.comp_mem _ _ (hasIso _ j) h) (hasIso _ (eqToHom _))

end

end HigherToposTheory
