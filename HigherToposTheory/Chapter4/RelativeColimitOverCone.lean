module

public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import all HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter5.ConeCylinderComparison
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import all LeanFormalizations.Quasicategories.StraighteningInnerAnodyne

/-!
# Relative colimits over a specified base cone

HTT Corollary 4.3.1.11 (April 2017, printed pp. 266–267, PDF pp. 284–285).
The endpoint diagram is transported to the strict fiber at the specified apex.
The terminal endpoint of the cylinder yields an inner-anodyne joined pushout
which glues its fiber colimit to the original coCartesian cylinder.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (leftCylinderEndpoint simplicialJoinAssociator simplicialJoinInl_comp_associator
    simplicialJoinMapInl_comp_associator simplicialJoinMapInr_comp_associator
    rightAnodyneExtensions_terminalCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)
local notation "Cone[" K "]" => simplicialJoin K P
local notation "inlC[" K "]" => simplicialJoinInl K P
local notation "apex[" K "]" => simplicialJoinInr K P
local notation "sharedJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sharedJoinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "sharedJoinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sharedJoinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private theorem leftCylinderEndpoint_naturality {A B : SSet.{u}}
    (i : Fin 2) (f : A ⟶ B) :
    leftCylinderEndpoint i A ≫ I ◁ f = f ≫ leftCylinderEndpoint i B := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]

private theorem coneCylinderComparison_endpoint (K : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i (Cone[K]) ≫ coneCylinderComparison I K =
      simplicialJoinBifunctor.map (leftCylinderEndpoint i K ×ₘ 𝟙 P) := by
  let v : P ⟶ I := SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i)
  let a (A : SSet.{u}) : A ⟶ P ⊗ A := lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A)
  have ha (A : SSet.{u}) : leftCylinderEndpoint i A = a A ≫ (v ▷ A) := by
    dsimp only [a]
    rw [lift_whiskerRight, leftCylinderEndpoint]
    have h : stdSimplex.isTerminalObj₀.from A ≫ v =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      dsimp only [v]
      exact (congrArg (_ ≫ ·) (SSet.yonedaEquiv_symm_zero _)).trans (SSet.comp_const _ _)
    rw [h]
  let e : P ⊗ K ≅ K :=
    { hom := snd P K
      inv := a K
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [a]
      inv_hom_id := lift_snd _ _ }
  let : IsIso (snd P K) := e.isIso_hom
  have hw : a (Cone[K]) ≫ coneCylinderComparison P K =
      simplicialJoinBifunctor.map (a K ×ₘ 𝟙 P) := by
    let : IsIso (snd P K ×ₘ 𝟙 P) := (CategoryTheory.isIso_prod_iff _ _).2
      ⟨inferInstance, inferInstance⟩
    have : IsIso (simplicialJoinBifunctor.map (snd P K ×ₘ 𝟙 P)) :=
      Functor.map_isIso _ _
    apply (cancel_mono (simplicialJoinBifunctor.map (snd P K ×ₘ 𝟙 P))).1
    rw [Category.assoc, coneCylinderComparison_snd, ← Functor.map_comp, prod_comp,
      Category.id_comp]
    dsimp only [a]
    rw [lift_snd, lift_snd, ← prod_id]
    exact (simplicialJoinBifunctor.map_id _).symm
  rw [ha, Category.assoc, coneCylinderComparison_naturality_left, ← Category.assoc,
    hw, ← Functor.map_comp, prod_comp, Category.id_comp, ha]

/-- Fold the two apexes of an iterated right cone to a single apex. -/
private def foldCone (K : SSet.{u}) : Cone[Cone[K]] ⟶ Cone[K] :=
  (simplicialJoinAssociator K P P).hom ≫
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (Cone[P]))

private theorem foldCone_inl (K : SSet.{u}) :
    inlC[Cone[K]] ≫ foldCone K = 𝟙 (Cone[K]) := by
  change sharedJoinInl (sharedJoin K P) P ≫ (simplicialJoinAssociator K P P).hom ≫
    sharedJoinMap (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (sharedJoin P P)) =
      𝟙 (sharedJoin K P)
  rw [← Category.assoc, simplicialJoinInl_comp_associator]
  rw [← Functor.map_comp, prod_comp, Category.id_comp]
  rw [stdSimplex.isTerminalObj₀.hom_ext (sharedJoinInl P P ≫ _) (𝟙 P), ← prod_id]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem foldCone_join_inl (K : SSet.{u}) :
    simplicialJoinBifunctor.map (inlC[K] ×ₘ 𝟙 P) ≫ foldCone K = 𝟙 (Cone[K]) := by
  change sharedJoinMap (sharedJoinInl K P ×ₘ 𝟙 P) ≫ (simplicialJoinAssociator K P P).hom ≫
    sharedJoinMap (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (sharedJoin P P)) =
      𝟙 (sharedJoin K P)
  rw [← Category.assoc, simplicialJoinMapInl_comp_associator]
  rw [← Functor.map_comp, prod_comp, Category.id_comp]
  rw [stdSimplex.isTerminalObj₀.hom_ext (sharedJoinInr P P ≫ _) (𝟙 P), ← prod_id]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem foldCone_join_apex (K : SSet.{u}) :
    simplicialJoinBifunctor.map (apex[K] ×ₘ 𝟙 P) ≫ foldCone K =
      stdSimplex.isTerminalObj₀.from (Cone[P]) ≫ apex[K] := by
  change sharedJoinMap (sharedJoinInr K P ×ₘ 𝟙 P) ≫ (simplicialJoinAssociator K P P).hom ≫
    sharedJoinMap (𝟙 K ×ₘ stdSimplex.isTerminalObj₀.from (sharedJoin P P)) =
      stdSimplex.isTerminalObj₀.from (sharedJoin P P) ≫ sharedJoinInr K P
  rw [← Category.assoc, simplicialJoinMapInr_comp_associator,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem foldCone_apex (K : SSet.{u}) :
    apex[Cone[K]] ≫ foldCone K = apex[K] := by
  rw [← show apex[P] ≫ simplicialJoinBifunctor.map (apex[K] ×ₘ 𝟙 P) = apex[Cone[K]] from by
    rw [simplicialJoinInr_naturality, Category.id_comp], Category.assoc, foldCone_join_apex,
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (apex[P] ≫ stdSimplex.isTerminalObj₀.from (Cone[P])) (𝟙 P), Category.id_comp]

private def collapseCylinderCone (K : SSet.{u}) : Cone[I ⊗ K] ⟶ Cone[K] :=
  simplicialJoinBifunctor.map (coneCylinderCollapse K ×ₘ 𝟙 P) ≫ foldCone K

private theorem collapseCylinderCone_inl (K : SSet.{u}) :
    inlC[I ⊗ K] ≫ collapseCylinderCone K = coneCylinderCollapse K := by
  rw [collapseCylinderCone, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, foldCone_inl, Category.comp_id]

private theorem collapseCylinderCone_initial (K : SSet.{u}) :
    simplicialJoinBifunctor.map (leftCylinderEndpoint 0 K ×ₘ 𝟙 P) ≫
      collapseCylinderCone K = 𝟙 (Cone[K]) := by
  rw [collapseCylinderCone, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
    leftCylinderEndpoint_zero_coneCylinderCollapse, foldCone_join_inl]

private theorem collapseCylinderCone_terminal (K : SSet.{u}) :
    simplicialJoinBifunctor.map (leftCylinderEndpoint 1 K ×ₘ 𝟙 P) ≫
      collapseCylinderCone K = stdSimplex.isTerminalObj₀.from (Cone[K]) ≫ apex[K] := by
  rw [collapseCylinderCone, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
    leftCylinderEndpoint_one_coneCylinderCollapse]
  have h : (stdSimplex.isTerminalObj₀.from K ≫ apex[K] ×ₘ 𝟙 P) =
      (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 P) ≫ (apex[K] ×ₘ 𝟙 P) := by
    rw [prod_comp, Category.id_comp]
  rw [h, Functor.map_comp, Category.assoc, foldCone_join_apex, ← Category.assoc]
  exact congrArg (· ≫ apex[K]) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem terminalEndpoint_rightAnodyne (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.rightAnodyneExtensions (leftCylinderEndpoint 1 K) := by
  rw [← ι₁_braiding_eq_leftCylinderEndpoint]
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  exact MorphismProperty.comp_mem _ _ _
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalCylinderEndpoint K)
    (MorphismProperty.of_isIso _ _)

private theorem isRelativeColimitDiagram_of_preservedFiberColimit {K X S : SSet.{u}}
    [S.Quasicategory] {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (hpreserves : ∀ e : I ⟶ S,
      ∃ t : RelativeColimitEdgeTransport.Transport p e (𝟙 (RelativeColimitEdgeTransport.endpointFiber p e 1)),
        ∀ c : Cone[K] ⟶ RelativeColimitEdgeTransport.endpointFiber p e 1,
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram))
    {s : P ⟶ S} (c : Cone[K] ⟶ pullback p s) (hc : IsColimitDiagram c) :
    IsRelativeColimitDiagram p (c ≫ pullback.fst p s) := by
  have hshared := (isCocartesianFibration_iff_shared p).1 hp
  have hloc : IsLocallyCocartesianFibration p := ⟨(innerFibration_iff p).2 hshared.1, fun e ↦
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p e) hshared)⟩
  apply (RelativeColimitEdgeTransport.isRelativeColimitDiagram_iff_isColimitDiagram_pushforward
    hloc c).2
  intro e he t
  obtain ⟨t', ht'⟩ := hpreserves e
  have hc' : IsColimitDiagram (RelativeColimitEdgeTransport.sourceDiagramOfEdge p c he) := by
    subst s
    simpa [RelativeColimitEdgeTransport.sourceDiagramOfEdge] using hc
  let a := RelativeColimitEdgeTransport.sourceDiagramOfEdge p c he
  let r : RelativeColimitEdgeTransport.Transport p e a := Category.comp_id a ▸ t.precomp a
  let r' : RelativeColimitEdgeTransport.Transport p e a := Category.comp_id a ▸ t'.precomp a
  have hr : r.diagram = a ≫ t.diagram := by
    simp [r, RelativeColimitEdgeTransport.Transport.diagram,
      RelativeColimitEdgeTransport.Transport.precomp, Category.assoc]
  have hr' : r'.diagram = a ≫ t'.diagram := by
    simp [r', RelativeColimitEdgeTransport.Transport.diagram,
      RelativeColimitEdgeTransport.Transport.precomp, Category.assoc]
  change IsColimitDiagram (a ≫ t.diagram)
  rw [← hr]
  exact (r'.isColimitDiagram_iff hloc r).1 (hr'.symm ▸ ht' a hc')

open LeanFormalizations.Quasicategories.Straightening
  (rightConeJoinPushout rightConeJoinComparison innerAnodyneExtensions_rightConeJoinComparison)

private theorem isCocartesianEdge_const_of_fibration {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} [InnerFibration p] (x : X _⦋0⦌) :
    IsCocartesianEdge p (SSet.const x) := by
  exact (isCocartesianEdge_iff_shared p _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 4.3.1.11.** When strict fibers admit colimits of a fixed
shape and coCartesian pushforward preserves them, every specified base cone
admits a relatively colimiting lift extending the original diagram. -/
theorem exists_relativeColimitDiagram_over_cone {K X S : SSet.{u}}
    [S.Quasicategory] {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (hfibers : ∀ (s : P ⟶ S) (a : K ⟶ pullback p s),
      ∃ c : Cone[K] ⟶ pullback p s, inlC[K] ≫ c = a ∧ IsColimitDiagram c)
    (hpreserves : ∀ e : I ⟶ S,
      ∃ t : RelativeColimitEdgeTransport.Transport p e (𝟙 (RelativeColimitEdgeTransport.endpointFiber p e 1)),
        ∀ c : Cone[K] ⟶ RelativeColimitEdgeTransport.endpointFiber p e 1,
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram))
    (a : K ⟶ X) (f : Cone[K] ⟶ S) (w : a ≫ p = inlC[K] ≫ f) :
    ∃ c : Cone[K] ⟶ X, inlC[K] ≫ c = a ∧ c ≫ p = f ∧ IsRelativeColimitDiagram p c := by
  let : InnerFibration p := (innerFibration_iff p).2 ((isCocartesianFibration_iff_shared p).1 hp).1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let s := apex[K] ≫ f
  let F : I ⊗ K ⟶ S := coneCylinderCollapse K ≫ f
  have hF₀ : leftCylinderEndpoint 0 K ≫ F = a ≫ p := by
    dsimp only [F]
    rw [← Category.assoc, leftCylinderEndpoint_zero_coneCylinderCollapse]
    exact w.symm
  obtain ⟨H, hH₀, hHp, hHc⟩ :=
    MarkedSSet.exists_cocartesian_lift_leftCylinder hp a F (by
      rw [← hF₀, leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const])
  have hH₀' : leftCylinderEndpoint 0 K ≫ H = a := by
    unfold leftCylinderEndpoint
    rwa [stdSimplex.δ_one_eq_const, SSet.comp_const] at hH₀
  let i₁ := leftCylinderEndpoint 1 K
  have hK : (i₁ ≫ H) ≫ p = stdSimplex.isTerminalObj₀.from K ≫ s := by
    rw [Category.assoc, hHp]
    dsimp only [F, i₁]
    rw [← Category.assoc,
      leftCylinderEndpoint_one_coneCylinderCollapse, Category.assoc]
  let a₁ : K ⟶ pullback p s := pullback.lift (i₁ ≫ H) (stdSimplex.isTerminalObj₀.from K) hK
  obtain ⟨c₁, hc₁, hc₁col⟩ := hfibers s a₁
  let c : Cone[K] ⟶ X := c₁ ≫ pullback.fst p s
  have hc : inlC[K] ≫ c = i₁ ≫ H := by
    dsimp only [c]
    rw [← Category.assoc, hc₁, pullback.lift_fst]
  have hcp : c ≫ p = stdSimplex.isTerminalObj₀.from (Cone[K]) ≫ s := by
    dsimp only [c]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hcCol : IsRelativeColimitDiagram p c :=
    isRelativeColimitDiagram_of_preservedFiberColimit hp hpreserves c₁ hc₁col
  let L : rightConeJoinPushout i₁ ⟶ X := pushout.desc c H hc
  let B : Cone[I ⊗ K] ⟶ S := collapseCylinderCone K ≫ f
  let j := rightConeJoinComparison i₁
  have hj₀ : pushout.inl (sharedJoinInl K P) i₁ ≫ j =
      sharedJoinMap (i₁ ×ₘ 𝟙 P) := pushout.inl_desc _ _ _
  have hj₁ : pushout.inr (sharedJoinInl K P) i₁ ≫ j =
      sharedJoinInl (I ⊗ K) P := pushout.inr_desc _ _ _
  have hL : L ≫ p = j ≫ B := by
    apply pushout.hom_ext
    · have hB : simplicialJoinBifunctor.map (i₁ ×ₘ 𝟙 P) ≫ B = c ≫ p := by
        dsimp only [B, i₁]
        rw [← Category.assoc, collapseCylinderCone_terminal, Category.assoc, hcp]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ p) (pushout.inl_desc c H hc))).trans
        (hB.symm.trans ((congrArg (· ≫ B) hj₀).symm.trans (Category.assoc _ _ _)))
    · have hB : inlC[I ⊗ K] ≫ B = H ≫ p := by
        dsimp only [B]
        rw [← Category.assoc, collapseCylinderCone_inl, hHp]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ p) (pushout.inr_desc c H hc))).trans
        (hB.symm.trans ((congrArg (· ≫ B) hj₁).symm.trans (Category.assoc _ _ _)))
  let sq : CommSq L j p B := ⟨hL⟩
  obtain ⟨l⟩ := ((innerAnodyneExtensions_rightConeJoinComparison i₁
    (terminalEndpoint_rightAnodyne K)) p ((innerFibration_iff p).1 inferInstance)
      |>.sq_hasLift sq).exists_lift
  let J : I ⊗ Cone[K] ⟶ X := coneCylinderComparison I K ≫ l.l
  have hJbase : (I ◁ inlC[K]) ≫ J = H := by
    calc (I ◁ inlC[K]) ≫ J = inlC[I ⊗ K] ≫ l.l :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ l.l) (whiskerLeft_simplicialJoinInl_coneCylinderComparison I K))
      _ = pushout.inr (sharedJoinInl K P) i₁ ≫ L :=
        (congrArg (· ≫ l.l) hj₁).symm.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) l.fac_left))
      _ = H := pushout.inr_desc c H hc
  have hJapex : (I ◁ apex[K]) ≫ J = snd I P ≫ (apex[I ⊗ K] ≫ l.l) := by
    dsimp only [J]
    rw [← Category.assoc, whiskerLeft_simplicialJoinInr_coneCylinderComparison,
      Category.assoc]
  have hJapexBase : apex[I ⊗ K] ≫ l.l ≫ p = s := by
    rw [l.fac_right, show B = collapseCylinderCone K ≫ f from rfl, ← Category.assoc]
    have h : apex[I ⊗ K] ≫ collapseCylinderCone K = apex[K] := by
      rw [collapseCylinderCone, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, foldCone_apex]
    rw [h]
  have hJc : ∀ x : (Cone[K]) _⦋0⦌,
      IsCocartesianEdge p (lift (𝟙 I) (SSet.const x) ≫ J) := by
    intro x
    rcases simplicialJoin_vertex_mem_range K P x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [← SSet.const_comp, ← lift_whiskerLeft_assoc, hJbase]
      exact hHc v
    · rw [← SSet.const_comp, ← lift_whiskerLeft_assoc, hJapex, lift_snd_assoc, SSet.const_comp]
      exact isCocartesianEdge_const_of_fibration _
  have hJdeg : ∃ v : S _⦋0⦌,
      lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I ≫ apex[K]) ≫ J ≫ p = SSet.const v := by
    refine ⟨SSet.yonedaEquiv s, ?_⟩
    rw [← lift_whiskerLeft_assoc]
    simp only [reassoc_of% hJapex, lift_snd_assoc, hJapexBase]
    have hs := SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv s)
    rw [Equiv.symm_apply_apply] at hs
    exact (congrArg (_ ≫ ·) hs).trans (SSet.comp_const _ _)
  have hJ₁ : leftCylinderEndpoint 1 (Cone[K]) ≫ J = c := by
    calc leftCylinderEndpoint 1 (Cone[K]) ≫ J =
        simplicialJoinBifunctor.map (i₁ ×ₘ 𝟙 P) ≫ l.l :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ l.l) (coneCylinderComparison_endpoint K 1))
      _ = pushout.inl (sharedJoinInl K P) i₁ ≫ L :=
        (congrArg (· ≫ l.l) hj₀).symm.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) l.fac_left))
      _ = c := pushout.inl_desc c H hc
  refine ⟨leftCylinderEndpoint 0 (Cone[K]) ≫ J, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← leftCylinderEndpoint_naturality, Category.assoc, hJbase, hH₀']
  · calc (leftCylinderEndpoint 0 (Cone[K]) ≫ J) ≫ p =
          simplicialJoinBifunctor.map (leftCylinderEndpoint 0 K ×ₘ 𝟙 P) ≫ B :=
        (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (· ≫ l.l ≫ p) (coneCylinderComparison_endpoint K 0)).trans
            (congrArg (_ ≫ ·) l.fac_right)))
      _ = f := by
        dsimp only [B]
        rw [← Category.assoc, collapseCylinderCone_initial, Category.id_comp]
  · apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
      p J hJc hJdeg).2
    have htime : leftCylinderEndpoint 1 (Cone[K]) =
          lift (stdSimplex.isTerminalObj₀.from (Cone[K]) ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 (Cone[K])) := by
      simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← htime, hJ₁]
    exact hcCol

end

end HigherToposTheory
