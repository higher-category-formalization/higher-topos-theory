module

public import HigherToposTheory.Chapter3.MarkedStraighteningFibers
public import HigherToposTheory.Chapter3.MarkedStraighteningMappingSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningMappingSimplex
import all HigherToposTheory.Chapter3.MarkingEnlargement

open CategoryTheory Limits Opposite SSet MorphismProperty HomotopicalAlgebra
open scoped Simplicial

public section

set_option backward.isDefEq.respectTransparency false

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

private theorem flatToNatural_absoluteCartesianEquivalences {A : SSet.{u}}
    (p : A ⟶ (Δ[0] : SSet.{u})) (hp : IsCartesianFibration p) :
    absoluteCartesianEquivalences ((flatHomEquiv A (natural p hp)).symm (𝟙 A)) := by
  let E : Set ((Δ[1] : SSet.{u}) ⟶ A) := (flat.obj A).marked
  let E' := (natural p hp).marked
  have hE : E ⊆ E' := by
    intro e he
    have hm := ((flatHomEquiv A (natural p hp)).symm (𝟙 A)).map_mem he
    change e ≫ 𝟙 A ∈ E' at hm
    rwa [Category.comp_id] at hm
  let j := markingInclusionOverPoint A (flat.obj A).const_mem hE
  have h : IsCartesianEquivalence j := ((markingInclusionOverPoint_trivialCofibration_iff A
    (flat.obj A).const_mem hE).2 (fun Q _ f _ e he ↦ by
      let : A.Quasicategory := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).2
        hp.innerFibration
      obtain ⟨a⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 ((markedOverPoint_iff_isIso hp e).1 he)
      exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨(a.map f).ofEq (by
        rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp])⟩)).2
  have h' := (absoluteCartesianEquivalences_iff_overPoint j).2 h
  have eq : j.left = (flatHomEquiv A (natural p hp)).symm (𝟙 _) := hom_ext rfl
  exact eq ▸ h'

private theorem absoluteCartesianEquivalences_flat_toNatural_iff {A C : SSet.{u}}
    {q : C ⟶ (Δ[0] : SSet.{u})} (hq : IsCartesianFibration q)
    (f : flat.obj A ⟶ natural q hq) :
    absoluteCartesianEquivalences f ↔ categoricalEquivalences f.hom := by
  let j := (flatHomEquiv C (natural q hq)).symm (𝟙 C)
  have eq : flat.map f.hom ≫ j = f := MarkedSSet.hom_ext (Category.comp_id _)
  have hj := flatToNatural_absoluteCartesianEquivalences q hq
  constructor
  · intro hf
    have hw := absoluteCartesianEquivalences.of_postcomp (flat.map f.hom) j hj (eq.symm ▸ hf)
    have h' : IsCartesianEquivalence (flatOverPointMap f.hom) :=
      (absoluteCartesianEquivalences_iff_overPoint (flatOverPointMap f.hom)).1 hw
    exact ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((isCartesianEquivalence_flatOverPointMap_iff f.hom).1 h'))
  · intro hf
    exact eq ▸ absoluteCartesianEquivalences.comp_mem _ _
      (absoluteCartesianEquivalences_flat_map f.hom hf) hj

/-- A map from a literal marked mapping simplex into a naturally marked
Cartesian fibration is a Cartesian equivalence if its strict marked vertex
maps are absolute Cartesian equivalences. -/
theorem isCartesianEquivalence_of_markedMappingSimplexVertexFibers
    {n : ℕ} {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}}
    {p : X ⟶ (Δ[n] : SSet.{u})} (hp : IsCartesianFibration p)
    (f : markedCartesianMappingSimplexOver D ⟶ MarkedSSetOver.mk (natural p hp) p)
    (hf : ∀ i : Fin (n + 1), absoluteCartesianEquivalences
      (((Over.pullback (sharp.map (cartesianMappingSimplexVertexMap.{u} i))).map f).left)) :
    IsCartesianEquivalence f := by
  let g := f.left.hom
  let w : g ≫ p = cartesianMappingSimplexProjection D := congrArg MarkedSSet.Hom.hom (Over.w f)
  have h : IsCartesianMappingSimplexQuasiEquivalence D p g := by
    refine ⟨(isCartesianFibration_iff_shared p).1 hp, w,
      fun e he ↦ (mem_natural_marked_iff hp _).1 (f.left.map_mem he), ?_⟩
    intro i
    let s := cartesianMappingSimplexVertexMap.{u} i
    let P := Over.pullback (sharp.map s)
    let e := markedCartesianMappingSimplexVertexFiberIso D i
    let d := naturalVertexFiberIso s p hp
    let k := e.hom ≫ P.map f ≫ d.inv
    have he : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    have hd : IsIso d.inv.left := (Over.forget _).map_isIso d.inv
    have hK : absoluteCartesianEquivalences k.left := by
      change absoluteCartesianEquivalences (e.hom.left ≫ (P.map f).left ≫ d.inv.left)
      exact absoluteCartesianEquivalences.comp_mem _ _ (absolute_mem_of_iso e.hom.left)
        (absoluteCartesianEquivalences.comp_mem _ _ (hf i) (absolute_mem_of_iso d.inv.left))
    have hk : k.left.hom = cartesianMappingSimplexFiberComparison D p g w i := by
      apply pullback.hom_ext
      · let pb := markedFiberInclusion_isPullback D i
        let bq := isPullback_naturalHom_of_isPullback (IsPullback.of_hasPullback p s) hp
        have hl : e.hom.left ≫ pullback.fst _ (sharp.map s) = markedFiberInclusion D i :=
          pb.isoPullback_hom_fst
        have hr : d.inv.left ≫ naturalBaseChangeMap (IsPullback.of_hasPullback p s) hp =
            pullback.fst _ (sharp.map s) := bq.isoPullback_inv_fst
        have hm : (P.map f).left ≫ pullback.fst _ (sharp.map s) =
            pullback.fst _ (sharp.map s) ≫ f.left := pullback.lift_fst _ _ _
        have h : k.left ≫ naturalBaseChangeMap (IsPullback.of_hasPullback p s) hp =
            markedFiberInclusion D i ≫ f.left := by
          change (e.hom.left ≫ (P.map f).left ≫ d.inv.left) ≫ _ = _
          rw [Category.assoc, Category.assoc, hr, hm, ← Category.assoc, hl]
        exact (congrArg MarkedSSet.Hom.hom h).trans
          (cartesianMappingSimplexFiberComparison_fst D p g w i).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hk]
    exact (absoluteCartesianEquivalences_flat_toNatural_iff
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p s) hp) k.left).1 hK
  have eq : markedCartesianMappingSimplexComparison h = f :=
    Over.OverMorphism.ext (MarkedSSet.hom_ext rfl)
  exact eq ▸ isCartesianEquivalence_markedCartesianMappingSimplexComparison h

private theorem pointAdjunction_homEquiv (M : MarkedSSet.{u}) {F : MarkedSimplicialPresheafDiagram Point.{u}}
    (f : (coherentMarkedStraighteningFunctor straighteningPointIdentity).obj (pointProbe.obj M) ⟶ F) :
    originalMarkedPointStraighteningAdjunction.homEquiv M (pointEval.obj F)
      (pointStraighteningIso.inv.app M ≫ pointEval.map f) =
    ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv _ F f).left ≫
      pointUnstraighteningIso.hom.app F := by
  let co := coherentMarkedStraighteningAdjunction straighteningPointIdentity.{u}
  let pt := pointProbeEquivalence.{u}.toAdjunction
  let ev := pointEval.{u}.asEquivalence.toAdjunction
  have h : ev.homEquiv _ _ (pointEval.map f) = f ≫ ev.unit.app F := by
    rw [Adjunction.homEquiv_unit]
    exact (ev.unit.naturality f).symm
  unfold originalMarkedPointStraighteningAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoLeft_apply,
    Iso.hom_inv_id_app_assoc, Adjunction.comp_homEquiv]
  change (pt.comp co).homEquiv _ _ (ev.homEquiv _ _ (pointEval.map f)) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  calc
    _ = (pt.comp co).homEquiv M _ (f ≫ ev.unit.app F) :=
      congrArg ((pt.comp co).homEquiv M _) h
    _ = _ := by
      rw [Adjunction.comp_homEquiv]
      change pt.homEquiv _ _ (co.homEquiv _ _ (f ≫ ev.unit.app F)) = _
      rw [co.homEquiv_naturality_right]
      change ((co.homEquiv _ _ f) ≫ (coherentMarkedUnstraighteningFunctor _).map
        (ev.unit.app F)).left = _
      rw [Over.comp_left]
      simp [pointUnstraighteningIso, ev]
      rfl

set_option maxHeartbeats 1500000 in
private theorem pointAdjunction_absoluteCartesianEquivalences_iff
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (M : MarkedSSet.{u}) {F : MarkedSimplicialPresheafDiagram Point.{u}}
    (hF : IsFibrant (pointEval.obj F))
    (f : (coherentMarkedStraighteningFunctor straighteningPointIdentity).obj (pointProbe.obj M) ⟶ F) :
    absoluteCartesianEquivalences
      ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv _ F f).left ↔
    absoluteCartesianEquivalences (pointEval.map f) := by
  let t := pointStraighteningIso.inv.app M ≫ pointEval.map f
  let r := originalMarkedPointStraighteningAdjunction.homEquiv M (pointEval.obj F) t
  let s := (coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv _ F f
  have eq : r = s.left ≫ pointUnstraighteningIso.hom.app F := pointAdjunction_homEquiv M f
  let := hF
  let := point_isCofibrant hC M
  have test := markedPointStraightening_isQuillenEquivalence hC hW M (pointEval.obj F) r
  rw [Equiv.symm_apply_apply] at test
  simp only [weakEquivalence_iff, hW] at test
  let W := absoluteCartesianEquivalences.{u}
  have hR : W s.left ↔ W r := by
    rw [eq]
    let h := absolute_mem_of_iso (pointUnstraighteningIso.hom.app F)
    exact ⟨fun hs ↦ W.comp_mem _ _ hs h, fun hr ↦ W.of_postcomp _ _ h hr⟩
  have hT : W t ↔ W (pointEval.map f) := by
    let h := absolute_mem_of_iso (pointStraighteningIso.inv.app M)
    exact ⟨fun ht ↦ W.of_precomp _ _ h ht, fun hf ↦ W.comp_mem _ _ h hf⟩
  exact hR.trans (test.trans hT)

private theorem isCartesianEquivalence_of_markedMappingSimplexVertexFibers_fibrant
    {n : ℕ} {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {Y : MarkedSSetOver (Δ[n] : SSet.{u})}
    (hY : IsCartesianFibrant Y) (f : markedCartesianMappingSimplexOver D ⟶ Y)
    (hf : ∀ i : Fin (n + 1), absoluteCartesianEquivalences
      (((Over.pullback (sharp.map (cartesianMappingSimplexVertexMap.{u} i))).map f).left)) :
    IsCartesianEquivalence f := by
  obtain ⟨Z, q, hq, ⟨e⟩⟩ := (isCartesianFibrant_iff_exists_iso_natural Y).1 hY
  apply (cartesianEquivalences _).of_postcomp f e.hom (isCartesianEquivalence_of_isIso _)
  apply isCartesianEquivalence_of_markedMappingSimplexVertexFibers hq
  intro i
  let P := Over.pullback (sharp.map (cartesianMappingSimplexVertexMap.{u} i)) ⋙ Over.forget _
  change absoluteCartesianEquivalences (P.map (f ≫ e.hom))
  rw [CategoryTheory.Functor.map_comp]
  exact absoluteCartesianEquivalences.comp_mem _ _ (hf i) (absolute_mem_of_iso (P.map e.hom))

set_option maxHeartbeats 2200000 in
/-- If the strict fiber comparisons of HTT Lemma 3.2.3.3 are weak
equivalences, the actual transpose of a pointwise weak equivalence out of
a straightened marked mapping simplex is a Cartesian equivalence. -/
theorem isCartesianEquivalence_transpose_of_markedMappingSimplex
    [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {F : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
    (f : (coherentMarkedStraighteningFunctor (𝟙 _)).obj (markedCartesianMappingSimplexOver D) ⟶ F)
    (hF : IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj F))
    (hFV : ∀ b, IsFibrant (F.value b))
    (hf : ∀ b, absoluteCartesianEquivalences (component f b))
    (hComp : ∀ i : Fin (n + 1), absoluteCartesianEquivalences
      (markedCartesianMappingSimplexStraighteningComparison D i)) :
    IsCartesianEquivalence ((coherentMarkedStraighteningAdjunction (𝟙 _)).homEquiv _ F f) := by
  let X := markedCartesianMappingSimplexOver D
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let φ₀ := straighteningPointIdentity.{u}
  let S₀ := coherentMarkedStraighteningFunctor φ₀
  let adj₀ := coherentMarkedStraighteningAdjunction φ₀
  let g := (coherentMarkedStraighteningAdjunction φ).homEquiv X F f
  apply isCartesianEquivalence_of_markedMappingSimplexVertexFibers_fibrant hF
  intro i
  let s := cartesianMappingSimplexVertexMap.{u} i
  let r := restrict (coherentRealization.map s ≫ φ)
  let b := (coherentRealization.map s ≫ φ).obj straighteningPointObject
  let e := markedCartesianMappingSimplexVertexFiberIso D i
  let j := (coherentMarkedUnstraighteningRestriction s φ).hom.app F
  let q := coherentMarkedStraighteningPullbackComparison s φ X
  let a := (S₀.map e.hom ≫ q) ≫ r.map f
  have haF : IsFibrant (pointEval.obj (r.obj F)) := by
    change IsFibrant ((r.obj F).value straighteningPointObject)
    rw [restrict_value]
    exact hFV b
  have haf : absoluteCartesianEquivalences (pointEval.map (r.map f)) :=
    (iff_of_square absoluteCartesianEquivalences
      (absolute_mem_of_iso ((restrictionEvaluationIso (coherentRealization.map s ≫ φ)
        straighteningPointObject).app _).hom)
      (absolute_mem_of_iso ((restrictionEvaluationIso (coherentRealization.map s ≫ φ)
        straighteningPointObject).app _).hom)
      ((restrictionEvaluationIso (coherentRealization.map s ≫ φ)
        straighteningPointObject).hom.naturality f)).2 (hf b)
  have ha : absoluteCartesianEquivalences (pointEval.map a) := by
    change absoluteCartesianEquivalences (pointEval.map ((S₀.map e.hom ≫ q) ≫ r.map f))
    rw [CategoryTheory.Functor.map_comp]
    exact absoluteCartesianEquivalences.comp_mem _ _
      ((absoluteCartesianEquivalences_markedMappingSimplexComparison_iff D i).1 (hComp i)) haf
  let t := adj₀.homEquiv _ _ a
  have ht : absoluteCartesianEquivalences t.left :=
    (pointAdjunction_absoluteCartesianEquivalences_iff hC hW _ haF a).2 ha
  have eq : t = e.hom ≫ (Over.pullback (sharp.map s)).map g ≫ j := by
    change adj₀.homEquiv _ _ ((S₀.map e.hom ≫ q) ≫ r.map f) = _
    rw [Category.assoc, adj₀.homEquiv_naturality_left, ← Category.assoc]
    exact congrArg (e.hom ≫ ·)
      (coherentMarkedStraighteningPullbackComparison_homEquiv s φ X F f).symm
  have hi : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have hj : IsIso j.left := (Over.forget _).map_isIso j
  have h' := congrArg Over.Hom.left eq
  rw [Over.comp_left, Over.comp_left] at h'
  exact absoluteCartesianEquivalences.of_postcomp _ j.left (absolute_mem_of_iso j.left)
    (absoluteCartesianEquivalences.of_precomp e.hom.left _ (absolute_mem_of_iso e.hom.left)
      (h' ▸ ht))

end

end HigherToposTheory
