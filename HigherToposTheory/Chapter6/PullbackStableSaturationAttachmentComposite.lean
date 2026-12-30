module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
public import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits

/-!
# Saturation of the actual attachment sequences

The nerve of each closed segment has a cone from its first vertex.
It gives a diagram in the literal undercategory of the starting object.
That diagram inherits the supplied colimit cones at limit stages. This
lets strong saturation apply to the actual composites in an attachment
round and then to the outer tower.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open scoped CategoryTheory.Prod

universe u w

namespace HigherToposTheory.PullbackStableSaturation
open ContinuousOrdinalDiagrams LocalEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false


variable {J : Type u} [LinearOrder J] [OrderBot J]

private abbrev ClosedStage (j : J) := Set.Iic j

private def firstStageObject (j : J) : ClosedStage j := ⟨⊥, bot_le⟩

private def includeAtBottom (j : J) :
    Join (ULift.{u} (Fin 1)) (ClosedStage j) ⥤ ClosedStage j :=
  Join.mkFunctor ((Functor.const (ULift.{u} (Fin 1))).obj (firstStageObject j)) (𝟭 _)
    { app := fun y ↦ homOfLE (show firstStageObject j ≤ y.2 from bot_le)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def bottomCone (j : J) :
    simplicialLeftCone (nerve (ClosedStage j)) ⟶ nerve (ClosedStage j) :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve (ClosedStage j))) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫ nerveMap (includeAtBottom j)

private theorem bottomCone_base (j : J) :
    simplicialLeftConeDiagram.app (nerve (ClosedStage j)) ≫ bottomCone j = 𝟙 _ := by
  let K := nerve (ClosedStage j)
  let P := (Δ[0] : SSet.{u})
  let v := (stdSimplex.isoNerve.{u} 0).hom
  let M := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (v ×ₘ 𝟙 K)
  let e := (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u} (Fin 1)) (ClosedStage j)).inv
  let F := nerveMap (includeAtBottom j)
  have h : simplicialJoinInr P K ≫ M = simplicialJoinInr (nerve (ULift.{u} (Fin 1))) K :=
    (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality v (𝟙 K)).trans (Category.id_comp _)
  change simplicialJoinInr P K ≫ M ≫ e ≫ F = _
  calc
    _ = (simplicialJoinInr P K ≫ M) ≫ e ≫ F := (Category.assoc _ _ _).symm
    _ = simplicialJoinInr (nerve (ULift.{u} (Fin 1))) K ≫ e ≫ F := congrArg (· ≫ e ≫ F) h
    _ = nerveMap (Join.inclRight (ULift.{u} (Fin 1)) (ClosedStage j)) ≫ F :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F) (LeanFormalizations.Quasicategories.nerveJoinIso_inr _ _))
    _ = _ := rfl

private theorem bottomCone_apex (j : J) :
    simplicialLeftConePoint.app (nerve (ClosedStage j)) ≫ bottomCone j =
      stagePoint (⊥ : J) ≫ nerveMap (closedInclusion (bot_le : (⊥ : J) ≤ j)) := by
  let K := nerve (ClosedStage j)
  let P := (Δ[0] : SSet.{u})
  let v := (stdSimplex.isoNerve.{u} 0).hom
  let M := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (v ×ₘ 𝟙 K)
  let e := (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u} (Fin 1)) (ClosedStage j)).inv
  let F := nerveMap (includeAtBottom j)
  have h : simplicialJoinInl P K ≫ M =
      v ≫ simplicialJoinInl (nerve (ULift.{u} (Fin 1))) K :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality v (𝟙 K)
  change simplicialJoinInl P K ≫ M ≫ e ≫ F = _
  calc
    _ = (simplicialJoinInl P K ≫ M) ≫ e ≫ F := (Category.assoc _ _ _).symm
    _ = (v ≫ simplicialJoinInl (nerve (ULift.{u} (Fin 1))) K) ≫ e ≫ F :=
      congrArg (· ≫ e ≫ F) h
    _ = v ≫ nerveMap (Join.inclLeft (ULift.{u} (Fin 1)) (ClosedStage j)) ≫ F := by
      rw [Category.assoc, ← Category.assoc (simplicialJoinInl _ _)]
      exact congrArg (fun k ↦ v ≫ k ≫ F)
        (LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _)
    _ = _ := by
      rw [stagePoint_eq_const, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rfl

private def toUnderInitialStage {C : SSet.{u}} (x : C _⦋0⦌) (j : J)
    (D : nerve (ClosedStage j) ⟶ C)
    (hD : restrict (bot_le : (⊥ : J) ≤ j) D = SSet.const x) :
    nerve (ClosedStage j) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x) :=
  (simplicialUndercategoryHomEquiv (SSet.const x) _).symm
    ⟨bottomCone j ≫ D, by
      change simplicialLeftConePoint.app (nerve (ClosedStage j)) ≫ bottomCone j ≫ D = _
      rw [← Category.assoc, bottomCone_apex, Category.assoc,
        show nerveMap (closedInclusion (bot_le : (⊥ : J) ≤ j)) ≫ D = _ from hD, SSet.comp_const]⟩

private theorem toUnderInitialStage_projection {C : SSet.{u}} (x : C _⦋0⦌) (j : J)
    (D : nerve (ClosedStage j) ⟶ C) (hD : restrict (bot_le : (⊥ : J) ≤ j) D = SSet.const x) :
    toUnderInitialStage x j D hD ≫ simplicialUndercategoryProjection (SSet.const x) = D := by
  rw [simplicialUndercategoryProjection_homEquiv, toUnderInitialStage, Equiv.apply_symm_apply]
  change simplicialLeftConeDiagram.app _ ≫ bottomCone j ≫ D = _
  rw [← Category.assoc, bottomCone_base, Category.id_comp]

private theorem bottomCone_edge (j : J) (i : ClosedStage j) :
    (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (nerveEquiv.symm i)) ≫ bottomCone j =
    stagePath i.val ≫ nerveMap (closedInclusion i.property) := by
  let K := nerve (ClosedStage j)
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (nerveEquiv.symm i)
  let M := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ v)
  let E := (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv
  let e := E ≫ M ≫ bottomCone j
  have hf : stdSimplex.δ (1 : Fin 2) ≫ E = simplicialJoinInl Δ[0] Δ[0] :=
    (Iso.comp_inv_eq _).2 LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
  have hg : stdSimplex.δ (0 : Fin 2) ≫ E = simplicialJoinInr Δ[0] Δ[0] :=
    (Iso.comp_inv_eq _).2 LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
  have hs : stdSimplex.δ (1 : Fin 2) ≫ e =
      SSet.const (nerveEquiv.symm (firstStageObject j)) := by
    have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ M = simplicialJoinInl Δ[0] K :=
      (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 _) v).trans (Category.id_comp _)
    calc
      _ = ((stdSimplex.δ 1 ≫ E) ≫ M) ≫ bottomCone j := by
        simp only [e, Category.assoc]
      _ = simplicialJoinInl Δ[0] K ≫ bottomCone j :=
        congrArg (· ≫ bottomCone j) ((congrArg (· ≫ M) hf).trans h)
      _ = _ := by
        change simplicialLeftConePoint.app K ≫ bottomCone j = _
        rw [bottomCone_apex, stagePoint_eq_const, SSet.const_comp]
        rfl
  have ht : stdSimplex.δ (0 : Fin 2) ≫ e = v := by
    have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ M = v ≫ simplicialJoinInr Δ[0] K :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _) v
    calc
      _ = ((stdSimplex.δ 0 ≫ E) ≫ M) ≫ bottomCone j := by
        simp only [e, Category.assoc]
      _ = (v ≫ simplicialJoinInr Δ[0] K) ≫ bottomCone j :=
        congrArg (· ≫ bottomCone j) ((congrArg (· ≫ M) hg).trans h)
      _ = _ := by
        change (v ≫ simplicialLeftConeDiagram.app K) ≫ bottomCone j = _
        rw [Category.assoc, bottomCone_base]
        exact Category.comp_id _
  change e = stagePath i.val ≫ nerveMap (closedInclusion i.property)
  apply SSet.yonedaEquiv.injective

  have hs' := congrArg SSet.yonedaEquiv hs
  have ht' := congrArg SSet.yonedaEquiv ht
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hs'
  rw [stdSimplex.yonedaEquiv_δ_comp, show v = SSet.const (nerveEquiv.symm i) from rfl,
    SSet.yonedaEquiv_const] at ht'
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases k
  · exact CategoryTheory.Functor.congr_obj hs' 0
  · exact CategoryTheory.Functor.congr_obj ht' 0

private theorem toUnderInitialStage_vertex {C : SSet.{u}} (x : C _⦋0⦌) (j : J)
    (D : nerve (ClosedStage j) ⟶ C) (hD : restrict (bot_le : (⊥ : J) ≤ j) D = SSet.const x)
    (i : ClosedStage j) :
    undercategoryEdge ((toUnderInitialStage x j D hD).app (op ⦋0⦌) (nerveEquiv.symm i)) =
      stagePath i.val ≫ restrict i.property D := by
  let v : (Δ[0] : SSet.{u}) ⟶ nerve (ClosedStage j) := SSet.const (nerveEquiv.symm i)
  have he : SSet.yonedaEquiv.symm ((toUnderInitialStage x j D hD).app (op ⦋0⦌)
      (nerveEquiv.symm i)) = v ≫ toUnderInitialStage x j D hD := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    rfl
  rw [undercategoryEdge, simplicialUndercategoryVertexEquiv_apply_val, he,
    simplicialUndercategoryHomEquiv_naturality, toUnderInitialStage, Equiv.apply_symm_apply]
  change (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ v) ≫ bottomCone j ≫ D = _
  rw [← Category.assoc, ← Category.assoc, Category.assoc (HigherToposTheory.simplicialJoinStdIso 0 0).inv,
    show v = SSet.const (nerveEquiv.symm i) from rfl, bottomCone_edge, Category.assoc]
  rfl

private theorem strictStageNerve_weaklyContractible (j : J) (hj : (⊥ : J) < j) :
    IsWeaklyContractible (nerve (Set.Iio j)) :=
  isWeaklyContractible_nerve_of_isInitial (c := (⟨⊥, hj⟩ : Set.Iio j))
    (IsInitial.ofUniqueHom (fun _ ↦ homOfLE bot_le) (fun _ _ ↦ Subsingleton.elim _ _))

private theorem stagePrefix_mem_of_saturated [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    [Small.{w} J] {C : SSet.{u}} [C.Quasicategory] {T : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hT : IsStronglySaturated.{u,w} T) (hInit : HasInitialObject C) (x : C _⦋0⦌)
    (D : nerve (Set.Iic (⊤ : J)) ⟶ C)
    (hD : restrict bot_le D = SSet.const x)
    (hStep : ∀ (j : J) (hj : j < ⊤),
      successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫ restrict (Order.succ_le_of_lt hj) D ∈ T)
    (hLimit : ∀ j : J, Order.IsSuccLimit j →
      IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top D)) (j : J) :
    stagePath j ≫ restrict le_top D ∈ T := by
  refine SuccOrder.limitRecOn (motive := fun j ↦ stagePath j ≫ restrict le_top D ∈ T) j ?_ ?_ ?_
  · intro i hi
    have h : i = ⊥ := isMin_iff_eq_bot.1 hi
    subst i
    rw [hD, SSet.comp_const]
    exact identity_mem hT hInit x
  · intro i hi ih
    have hTop : i < (⊤ : J) := lt_of_le_of_ne le_top (fun e ↦ hi (e.symm ▸ isMax_top))
    have hnext := hStep i hTop
    rw [successorEdge_eq_segmentEdge] at hnext
    obtain ⟨t, ht₂, ht₀, ht₁⟩ :=
      exists_segment_triangle (bot_le : (⊥ : J) ≤ i) (Order.le_succ i)
        (restrict (Order.succ_le_of_lt hTop) D)
    rw [restrict_restrict] at ht₂
    change segmentEdge (bot_le : (⊥ : J) ≤ Order.succ i) ≫
      restrict (Order.succ_le_of_lt hTop) D ∈ T
    rw [← ht₁]
    exact (hT.twoOfThree t).1 (ht₂.symm ▸ ih) (ht₀.symm ▸ hnext)
  · intro i hi ih
    let K := nerve (Set.Iio i)
    let d := restrict (show i ≤ (⊤ : J) from le_top) D
    have hFirst : restrict (bot_le : (⊥ : J) ≤ i) d = SSet.const x := by
      rw [show d = restrict (show i ≤ (⊤ : J) from le_top) D from rfl, restrict_restrict, hD]
    let ud := toUnderInitialStage x i d hFirst
    let q := (prefixCone i).hom ≫ ud
    have hq : IsColimitDiagram q := by
      apply (isColimitDiagram_iff_comp_of_isLeftFibration _
        (isLeftFibration_simplicialUndercategoryProjection _) (strictStageNerve_weaklyContractible i hi.bot_lt) q).2
      rw [show q = (prefixCone i).hom ≫ ud from rfl, Category.assoc, toUnderInitialStage_projection]
      exact hLimit i hi
    have hVertices (k : K _⦋0⦌) :
        undercategoryEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) ∈ T := by
      obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective k
      have he : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm v) =
          ud.app (op ⦋0⦌) (nerveEquiv.symm (⟨v.val, v.property.le⟩ : ClosedStage i)) := by
        change ((simplicialRightConeDiagram.app K ≫ (prefixCone i).hom) ≫ ud).app (op ⦋0⦌)
          (nerveEquiv.symm v) = _
        rw [prefixCone_base]
        rfl
      rw [he, show ud = toUnderInitialStage x i d hFirst from rfl, toUnderInitialStage_vertex]
      rw [show d = restrict (show i ≤ (⊤ : J) from le_top) D from rfl, restrict_restrict]
      exact ih v.val v.property
    have hh := hT.undercategory_colimit hInit (ContinuousOrdinalDiagrams.small_nerve (Set.Iio i)) q hq hVertices
    have he : q.app (op ⦋0⦌) (simplicialRightConeVertex K) =
        ud.app (op ⦋0⦌) (nerveEquiv.symm (⟨i, le_rfl⟩ : ClosedStage i)) := by
      let v : (nerve (ClosedStage i)) _⦋0⦌ := nerveEquiv.symm ⟨i, le_rfl⟩
      have hv : SSet.yonedaEquiv (stagePoint i) = v := by
        rw [stagePoint_eq_const]
        exact SSet.yonedaEquiv_const _
      calc
        _ = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q) :=
          (SSet.yonedaEquiv_comp _ _).symm
        _ = SSet.yonedaEquiv (stagePoint i ≫ ud) :=
          congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm
        _ = ud.app (op ⦋0⦌) v :=
          (SSet.yonedaEquiv_comp _ _).trans (congrArg (ud.app (op ⦋0⦌) ·) hv)
    rw [he, show ud = toUnderInitialStage x i d hFirst from rfl, toUnderInitialStage_vertex,
      restrict_refl] at hh
    exact hh

/-- The actual composite of one attachment round belongs to every strongly
saturated class containing its input edges. -/
theorem SmallFamilyAttachmentRound.terminalEdge_mem
    {C : SSet.{u}} [C.Quasicategory] {I : Type u} {x : C _⦋0⦌}
    {f a : I → ((Δ[1] : SSet.{u}) ⟶ C)} {T : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : SmallFamilyAttachmentRound.{u,w} x f a)
    (hT : IsStronglySaturated.{u,w} T) (hInit : HasInitialObject C)
    (h : ∀ i, f i ∈ T) : R.terminalEdge ∈ T := by
  let := R.order
  let := R.first
  let := R.last
  let := R.next
  let := R.wellFounded
  let := R.small
  have hh := stagePrefix_mem_of_saturated hT hInit x R.round.diagram R.round.initial ?_
    R.round.continuous (⊤ : R.stages)
  · simpa only [SmallFamilyAttachmentRound.terminalEdge, AttachmentRound.terminalEdge, restrict_refl] using hh
  · intro j hj
    obtain ⟨A, hA, hf, ha, _⟩ := R.round.successor j hj
    have hOrig : arrowAt A (stdSimplex.obj₀Equiv.symm 0) ∈ T :=
      hf.symm ▸ h (R.index ⟨j, not_isMax_iff.2 ⟨_, hj⟩⟩)
    exact ha ▸ hT.pushout hA hOrig

/-- The literal edge from the first stage of a tower to its terminal stage. -/
def LocalAttachmentTower.terminalEdge {C : SSet.{u}} {I : Type u} [OrderTop J] [SuccOrder J]
    {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    (D : LocalAttachmentTower.{u,w} (J := J) s x) : (Δ[1] : SSet.{u}) ⟶ C :=
  stagePath (⊤ : J) ≫ D.diagram

/-- The terminal edge of the original tower lies in every strongly saturated
class containing its attaching family. Both levels use their actual colimit
cocones in the undercategory of the corresponding initial object. -/
theorem LocalAttachmentTower.terminalEdge_mem
    {C : SSet.{u}} [C.Quasicategory] {I : Type u} [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    [Small.{w} J] {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    {T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (D : LocalAttachmentTower.{u,w} (J := J) s x)
    (hT : IsStronglySaturated.{u,w} T) (hInit : HasInitialObject C)
    (h : ∀ i, s i ∈ T) : D.terminalEdge ∈ T := by
  have hh := stagePrefix_mem_of_saturated hT hInit x D.diagram D.initial ?_ D.continuous (⊤ : J)
  · simpa only [LocalAttachmentTower.terminalEdge, restrict_refl] using hh
  · intro j hj
    obtain ⟨_, _, R, hR⟩ := D.successor j hj
    exact hR ▸ R.terminalEdge_mem hT hInit (fun _ ↦ h _)

theorem LocalAttachmentTower.terminalEdge_source {C : SSet.{u}} {I : Type u} [OrderTop J] [SuccOrder J]
    {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    (D : LocalAttachmentTower.{u,w} (J := J) s x) :
    stdSimplex.δ (1 : Fin 2) ≫ D.terminalEdge = SSet.const x := by
  rw [LocalAttachmentTower.terminalEdge, stagePath_source, D.initial, SSet.comp_const]

theorem LocalAttachmentTower.terminalEdge_target {C : SSet.{u}} {I : Type u} [OrderTop J] [SuccOrder J]
    {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    (D : LocalAttachmentTower.{u,w} (J := J) s x) :
    stdSimplex.δ (0 : Fin 2) ≫ D.terminalEdge = stagePoint (⊤ : J) ≫ D.diagram := by
  rw [LocalAttachmentTower.terminalEdge, ← Category.assoc, stagePath_target]

/-- The actual composite of the tower is a local equivalence for a class
containing the original attaching family. -/
theorem LocalAttachmentTower.terminalEdge_isLocalEquivalence
    {C : SSet.{u}} [C.Quasicategory] {I : Type u} [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    [Small.{w} J] {s : I → ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    {T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (D : LocalAttachmentTower.{u,w} (J := J) s x)
    (hInit : HasInitialObject C)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    (h : ∀ i, s i ∈ T) : IsLocalEquivalence T D.terminalEdge :=
  D.terminalEdge_mem (isStronglySaturated_isLocalEquivalence hColim T) hInit
    (fun i _ hz ↦ hz (s i) (h i))

end

end HigherToposTheory.PullbackStableSaturation
