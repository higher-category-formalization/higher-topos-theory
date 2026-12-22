module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter1.CoherentRealizationHoms
import all HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import all HigherToposTheory.Chapter1.SimplicialOrdinaryAction
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.LocalizationColimits
import LeanFormalizations.Quasicategories.CategoricalInverses
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# The functor-category universal property of localization

[HTT Proposition 5.2.7.12, printed pp. 368–369](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=386).

For a localization `L : C ⟶ D` with right adjoint `R`, the literal precomposition map
factors through the full subcategory on the functors inverting every edge inverted by `L`.
The two comparison cylinders are obtained by whiskering the adjunction counit and unit.
The counit is a pointwise equivalence because `R` is fully faithful. The left functor
inverts each unit component, so the unit gives a pointwise equivalence after evaluation
at each inverting functor. The existing full-subcategory comparison reflects these
equivalences after corestriction. The printed proof instead uses right Kan extensions.

The same comparison applies when `L` has a strict section `R` and a transformation
`L ≫ R ⟶ 𝟙` inverted by `L`, so that `R` is a left adjoint of `L`. This case is used for HTT
Warning 5.2.7.3.

The endofunctor form uses the corestriction to the full subcategory on the essential
image, with its actual adjunction to the inclusion as in HTT Proposition 5.2.7.4(2).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option autoImplicit false

universe u

namespace HigherToposTheory
open EquivalenceCylinderBoundaryReduction
noncomputable section

private abbrev Fn (A K : SSet.{u}) := (ihom A).obj K

/-- A functor inverts the edges inverted by the specified localization map. -/
@[expose] def InvertsLocalizationEdges {C D K : SSet.{u}} (L : C ⟶ D) (F : C ⟶ K) : Prop :=
  ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y),
    IsIso (HomotopyCategory.homMk (e.map L)) → IsIso (HomotopyCategory.homMk (e.map F))

/-- The full subcategory on the actual functors that invert the edges inverted by `L`. -/
abbrev localizationInvertingFunctors {C D : SSet.{u}} (L : C ⟶ D) (K : SSet.{u}) :
    ((ihom C).obj K).Subcomplex :=
  fullSubcategory ((ihom C).obj K) fun F ↦
    InvertsLocalizationEdges L ((functionSpaceVertexEquiv C K).symm (HomotopyCategory.objEquiv F))

private theorem inverts_precomposition {C D K : SSet.{u}} (L : C ⟶ D) (F : D ⟶ K) :
    InvertsLocalizationEdges L (L ≫ F) := by
  intro x y e he
  change IsIso ((mapHomotopyCategory F).map (HomotopyCategory.homMk (e.map L)))
  infer_instance

/-- Precomposition with the original map, with codomain restricted to the inverting functors. -/
def localizationPrecomposition {C D : SSet.{u}} (L : C ⟶ D) (K : SSet.{u}) :
    (ihom D).obj K ⟶ (localizationInvertingFunctors L K : SSet.{u}) :=
  Subcomplex.lift ((pre L).app K) (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv D K).surjective z
    change InvertsLocalizationEdges L
      ((functionSpaceVertexEquiv C K).symm (((pre L).app K).app _ _))
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact inverts_precomposition L F)

@[reassoc (attr := simp)]
theorem localizationPrecomposition_ι {C D : SSet.{u}} (L : C ⟶ D) (K : SSet.{u}) :
    localizationPrecomposition L K ≫ (localizationInvertingFunctors L K).ι = (pre L).app K :=
  Subcomplex.lift_ι _ _

/-- Restrict an inverting functor along the given right adjoint. -/
def localizationRestriction {C D : SSet.{u}} (L : C ⟶ D) (R : D ⟶ C) (K : SSet.{u}) :
    (localizationInvertingFunctors L K : SSet.{u}) ⟶ (ihom D).obj K :=
  (localizationInvertingFunctors L K).ι ≫ (pre R).app K

private theorem uncurry_const_vertex {A K T : SSet.{u}} (F : A ⟶ K) :
    uncurry (SSet.const (functionSpaceVertexEquiv A K F) : T ⟶ Fn A K) = fst A T ≫ F := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀
  have h : (SSet.const (functionSpaceVertexEquiv A K F) : T ⟶ Fn A K) =
      (SSet.stdSimplex.isTerminalObj₀.from T) ≫ e.inv ≫ curry' F := by
    have hc : (SSet.const (functionSpaceVertexEquiv A K F) : T ⟶ Fn A K) =
        SSet.stdSimplex.isTerminalObj₀.from T ≫
          SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A K F) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hc]
    simp [functionSpaceVertexEquiv, e]
  rw [h, uncurry_natural_left, uncurry_natural_left, curry', uncurry_curry]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, CartesianMonoidalCategory.fst_def A T, show
    SSet.stdSimplex.isTerminalObj₀.from T ≫ e.inv =
      CartesianMonoidalCategory.isTerminalTensorUnit.from T from
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _]
  rw [Category.assoc]

/-- Whisker a cylinder on the indexing simplicial set with the universal evaluation. -/
private def whiskerIndex {A B I K : SSet.{u}} (H : A ⊗ I ⟶ B) :
    Fn B K ⊗ I ⟶ Fn A K :=
  curry (lift
    (lift (fst A (Fn B K ⊗ I)) (snd A (Fn B K ⊗ I) ≫ snd (Fn B K) I) ≫ H)
    (snd A (Fn B K ⊗ I) ≫ fst (Fn B K) I) ≫ (ihom.ev B).app K)

private theorem whiskerIndex_change {A B I K T : SSet.{u}} (H : A ⊗ I ⟶ B)
    (p : T ⟶ Fn B K) (q : T ⟶ I) :
    uncurry (lift p q ≫ whiskerIndex H) =
      lift (lift (fst A T) (snd A T ≫ q) ≫ H) (snd A T ≫ p) ≫ (ihom.ev B).app K := by
  rw [whiskerIndex, uncurry_natural_left, uncurry_curry]
  have h : A ◁ lift p q ≫
      lift (lift (fst A (Fn B K ⊗ I)) (snd A (Fn B K ⊗ I) ≫ snd (Fn B K) I) ≫ H)
        (snd A (Fn B K ⊗ I) ≫ fst (Fn B K) I) =
      lift (lift (fst A T) (snd A T ≫ q) ≫ H) (snd A T ≫ p) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, ← Category.assoc _ _ H,
        CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc,
        CartesianMonoidalCategory.lift_snd]
    · simp
  rw [← Category.assoc, h]

private theorem whiskerIndex_atFunctor {A B I K : SSet.{u}} (H : A ⊗ I ⟶ B) (F : B ⟶ K) :
    vertexEvaluation (functionSpaceVertexEquiv B K F) (whiskerIndex H) = curry (H ≫ F) := by
  apply uncurry_injective
  rw [vertexEvaluation, whiskerIndex_change, uncurry_curry]
  calc
    _ = lift H (snd A I) ≫ uncurry (SSet.const (functionSpaceVertexEquiv B K F)) := by
      rw [uncurry_eq, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft]
      simp [SSet.comp_const]
    _ = _ := by rw [uncurry_const_vertex, CartesianMonoidalCategory.lift_fst_assoc]

private theorem whiskerIndex_atEndpoint {A B I K : SSet.{u}} (H : A ⊗ I ⟶ B)
    (i : I _⦋0⦌) :
    lift (𝟙 (Fn B K)) (SSet.const i) ≫ whiskerIndex H =
      (pre (lift (𝟙 A) (SSet.const i) ≫ H)).app K := by
  apply uncurry_injective
  rw [whiskerIndex_change, uncurry_pre]
  have h : lift (fst A (Fn B K)) (snd A (Fn B K) ≫ SSet.const i) =
      fst A (Fn B K) ≫ lift (𝟙 A) (SSet.const i) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc]
  congr 1

open SSet.HomotopyCategory (homMk homMk_comp_homMk mk)

private theorem isIso_homMk_iff_same_edge {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) : IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  obtain ⟨s, hx, hy⟩ := e
  subst x y
  rfl

private theorem isEquivalenceCylinder_of_map {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {T : SSet.{u}} (H : T ⊗ Δ[1] ⟶ A) (q : A ⟶ B) (hq : SimplicialMap.IsFullyFaithful q)
    (h : IsEquivalenceCylinder (H ≫ q)) : IsEquivalenceCylinder H := by
  obtain ⟨ff⟩ := hq.ordinary
  let := ff.full
  let := ff.faithful
  rw [isEquivalenceCylinder_iff] at h ⊢
  intro x
  let e := Edge.mk' (cylinderEdge H x)
  have he : (e.map q).edge = cylinderEdge (H ≫ q) x := by
    rw [Edge.map_edge, Edge.mk'_edge, cylinderEdge, cylinderEdge, ← Category.assoc,
      ← SSet.yonedaEquiv_comp]
  have : IsIso ((mapHomotopyCategory q).map (homMk e)) := by
    change IsIso (homMk (e.map q))
    apply (isIso_homMk_iff_same_edge (e.map q)).1
    rw [he]
    exact h x
  exact isIso_of_reflects_iso (homMk e) (mapHomotopyCategory q)

private theorem cylinder_endpoint_vertex {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) (i : Fin 2) :
    ((ihom A).obj B).δ i (SSet.yonedaEquiv (curry H)) =
      functionSpaceVertexEquiv A B (lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  have hconst : stdSimplex.δ i =
      (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i.rev) : Δ[0] ⟶ Δ[1]) := by
    fin_cases i
    · exact stdSimplex.δ_zero_eq_const
    · exact stdSimplex.δ_one_eq_const
  rw [SSet.yonedaEquiv_symm_zero, uncurry_const_vertex, hconst, ← Category.assoc]
  congr 1

private theorem isoClass_of_equivalenceCylinder {A B : SSet.{u}} {F G : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G)
    (hH : IsEquivalenceCylinder H) :
    functionSpaceIsoClass F = functionSpaceIsoClass G := by
  let e := Edge.mk' (SSet.yonedaEquiv (curry H))
  have h := cylinder_endpoint_vertex H
  apply Quotient.sound
  have hs : _ = functionSpaceVertexEquiv A B F := (h 1).trans (congrArg _ h₀)
  have ht : _ = functionSpaceVertexEquiv A B G := (h 0).trans (congrArg _ h₁)
  exact ⟨eqToIso (congrArg mk hs.symm) ≪≫ @asIso _ _ _ _ (homMk e) hH ≪≫
    eqToIso (congrArg mk ht)⟩

private theorem equivalenceCylinder_whiskerIndex {A B K : SSet.{u}} [K.Quasicategory]
    {H : A ⊗ Δ[1] ⟶ B} (h : ∀ F : B ⟶ K, IsEquivalenceCylinder (H ≫ F)) :
    IsEquivalenceCylinder (whiskerIndex (K := K) H) := by
  rw [isEquivalenceCylinder_iff]
  intro z
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv B K).surjective z
  change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
    (vertexEvaluation (functionSpaceVertexEquiv B K F) (whiskerIndex H)))))
  rw [whiskerIndex_atFunctor]
  exact h F

private theorem equivalenceCylinder_postcomp {A B K : SSet.{u}}
    {H : A ⊗ Δ[1] ⟶ B} (h : IsEquivalenceCylinder H) (F : B ⟶ K) :
    IsEquivalenceCylinder (H ≫ F) := by
  unfold IsEquivalenceCylinder at h ⊢
  let e := Edge.mk' (SSet.yonedaEquiv (curry H))
  have : IsIso (homMk (e.map ((ihom A).map F))) :=
    (mapHomotopyCategory ((ihom A).map F)).map_isIso (homMk e)
  have he : (e.map ((ihom A).map F)).edge = SSet.yonedaEquiv (curry (H ≫ F)) := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← curry_natural_right]
  rw [← he]
  exact (isIso_homMk_iff_same_edge _).2 this

/-- A cylinder into an ambient quasicategory whose two ends land in a full subcategory
restricts to that literal subcategory. -/
private theorem cylinder_range_le_fullSubcategory {T V : SSet.{u}}
    (P : ObjectProperty V.HomotopyCategory) (H : T ⊗ Δ[1] ⟶ V)
    (h₀ : Subcomplex.range (ι₀ ≫ H) ≤ fullSubcategory V P)
    (h₁ : Subcomplex.range (ι₁ ≫ H) ≤ fullSubcategory V P) :
    Subcomplex.range H ≤ fullSubcategory V P := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨x, i⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · exact (mem_fullSubcategory_obj_zero P _).1 (h₀ _ ⟨x, rfl⟩)
  · exact (mem_fullSubcategory_obj_zero P _).1 (h₁ _ ⟨x, rfl⟩)

private theorem localizationPrecomposition_comparison_of_cylinders
    {C D K : SSet.{u}} [K.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (η : SSet.Homotopy (𝟙 C) (L ≫ R)) (ε : D ⊗ Δ[1] ⟶ D)
    (hε₀ : ι₀ ≫ ε = R ≫ L) (hε₁ : ι₁ ≫ ε = 𝟙 D)
    (hη : ∀ x, IsIso (homMk ((AdjunctionUnitTransformation.component η x).map L)))
    (hε : IsEquivalenceCylinder ε) :
    AreHomotopic (localizationPrecomposition L K ≫ localizationRestriction L R K) (𝟙 _) ∧
      AreHomotopic (localizationRestriction L R K ≫ localizationPrecomposition L K) (𝟙 _) := by
  let T := localizationInvertingFunctors L K
  let : (T : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := localizationPrecomposition L K
  let r := localizationRestriction L R K
  have hp : p ≫ T.ι = (pre L).app K := localizationPrecomposition_ι L K
  have hηF (F : C ⟶ K) (hF : InvertsLocalizationEdges L F) :
      IsEquivalenceCylinder (η.h ≫ F) := by
    rw [isEquivalenceCylinder_iff]
    intro x
    have h := hF (AdjunctionUnitTransformation.component η x) (hη x)
    have he : ((AdjunctionUnitTransformation.component η x).map F).edge =
        cylinderEdge (η.h ≫ F) x := by
      rw [Edge.map_edge, cylinderEdge, ← Category.assoc]
      have he := AdjunctionUnitTransformation.component_yoneda η x
      change _ = SSet.yonedaEquiv ((IntervalCorrespondence.intervalEdge x ≫ η.h) ≫ F)
      rw [← he, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← he]
    exact (isIso_homMk_iff_same_edge _).2 h
  let H := T.ι ▷ Δ[1] ≫ whiskerIndex (K := K) η.h
  have h₀ : ι₀ ≫ H = T.ι := by
    dsimp only [H]
    rw [← Category.assoc, SSet.ι₀_comp T.ι, Category.assoc]
    change T.ι ≫ (lift (𝟙 (Fn C K)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      whiskerIndex η.h) = _
    rw [whiskerIndex_atEndpoint]
    change T.ι ≫ (pre (ι₀ ≫ η.h)).app K = _
    rw [η.h₀, pre_id]
    exact Category.comp_id _
  have h₁ : ι₁ ≫ H = (r ≫ p) ≫ T.ι := by
    dsimp only [H]
    rw [← Category.assoc, SSet.ι₁_comp T.ι, Category.assoc]
    change T.ι ≫ (lift (𝟙 (Fn C K)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      whiskerIndex η.h) = _
    rw [whiskerIndex_atEndpoint]
    change T.ι ≫ (pre (ι₁ ≫ η.h)).app K = _
    rw [η.h₁, pre_map]
    rw [Category.assoc, hp]
    rfl
  have hRange : Subcomplex.range H ≤ T :=
    cylinder_range_le_fullSubcategory _ H
      (h₀ ▸ le_of_eq (Subfunctor.range_ι T))
      (h₁ ▸ (Subfunctor.range_comp_le _ _).trans (le_of_eq (Subfunctor.range_ι T)))
  let W := Subcomplex.lift H hRange
  have hW : W ≫ T.ι = H := Subcomplex.lift_ι _ _
  have hWT : IsEquivalenceCylinder W := by
    apply isEquivalenceCylinder_of_map W T.ι (isFullyFaithful_fullSubcategory_ι _)
    rw [hW, isEquivalenceCylinder_iff]
    intro z
    let F := (functionSpaceVertexEquiv C K).symm z.val
    have hz : functionSpaceVertexEquiv C K F = z.val := Equiv.apply_symm_apply _ _
    have hF : InvertsLocalizationEdges L F := (mem_fullSubcategory_obj_zero _ _).1 z.property
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (vertexEvaluation z H))))
    dsimp only [H]
    rw [vertexEvaluation_whiskerRight]
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (vertexEvaluation z.val (whiskerIndex η.h)))))
    rw [← hz, whiskerIndex_atFunctor]
    exact hηF F hF
  have hW₀ : ι₀ ≫ W = 𝟙 _ := (cancel_mono T.ι).1 (by rw [Category.assoc, hW, h₀, Category.id_comp])
  have hW₁ : ι₁ ≫ W = r ≫ p := (cancel_mono T.ι).1 (by rw [Category.assoc, hW, h₁])
  let V := whiskerIndex (K := K) ε
  have hV : IsEquivalenceCylinder V :=
    equivalenceCylinder_whiskerIndex (fun F ↦ equivalenceCylinder_postcomp hε F)
  have hV₀ : ι₀ ≫ V = p ≫ r := by
    change lift (𝟙 (Fn D K)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ whiskerIndex ε = _
    rw [whiskerIndex_atEndpoint]
    change (pre (ι₀ ≫ ε)).app K = _
    rw [hε₀, pre_map]
    change _ = p ≫ T.ι ≫ (pre R).app K
    rw [← Category.assoc, hp]
    rfl
  have hV₁ : ι₁ ≫ V = 𝟙 _ := by
    change lift (𝟙 (Fn D K)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ whiskerIndex ε = _
    rw [whiskerIndex_atEndpoint]
    change (pre (ι₁ ≫ ε)).app K = _
    rw [hε₁, pre_id]
    rfl
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, areHomotopic_iff_functionSpaceIsoClass_eq]
  exact ⟨isoClass_of_equivalenceCylinder V hV₀ hV₁ hV,
    (isoClass_of_equivalenceCylinder W hW₀ hW₁ hWT).symm⟩

open LeanFormalizations.Quasicategories.SimplicialComponents (ComponentCategory of)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom vertex)

local notation "HG" => SimplicialGeometricHomotopyCategory
local notation "QG" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

-- Transfer the actual universal Hom comparison of the unit to ordinary arrows.
private def pointOrdinary {X : SSet.{u}} (x y : X _⦋0⦌) :
    (𝟙_ HG ⟶ (vtx X x ⟶[HG] vtx X y)) ≃ (mk x ⟶ mk y) :=
  (simplicialGeometricUnitPointEquiv _).symm.trans (localizedCoherentHomEquiv QG x y)

private theorem pointOrdinary_map {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌}
    (p : 𝟙_ HG ⟶ (vtx X x ⟶[HG] vtx X y)) :
    pointOrdinary _ _ (p ≫ homotopyHomMap f rfl rfl) =
      (mapHomotopyCategory f).map (pointOrdinary x y p) := by
  obtain ⟨q, rfl⟩ := (simplicialGeometricUnitPointEquiv _).surjective p
  have h : simplicialGeometricUnitPointEquiv _ (q ≫ homotopyHomMap f rfl rfl) =
      simplicialGeometricUnitPointEquiv _ q ≫ homotopyHomMap f rfl rfl := by
    simp [simplicialGeometricUnitPointEquiv]
  rw [← h]
  simp only [pointOrdinary, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact localizedCoherentHomEquiv_naturality QG f x y q

private abbrev cv {X : SSet.{u}} (x : X _⦋0⦌) : ↑(coherentRealization.obj X) :=
  vertex coherentRealization coherentRealizationObjectsIso x

private def componentToOrdinary {X : SSet.{u}} (x y : X _⦋0⦌) :
    (of (cv x) ⟶ of (cv y)) ≃ (mk x ⟶ mk y) :=
  ((Cat.equivOfIso (coherentRealizationComponentsIso.app X)).fullyFaithfulFunctor.homEquiv).trans
    (Iso.homCongr (eqToIso (coherentRealizationComponentsIso_vertex x))
      (eqToIso (coherentRealizationComponentsIso_vertex y)))

private theorem pointOrdinary_of_component {X : SSet.{u}} {x y : X _⦋0⦌}
    (p : of (cv x) ⟶ of (cv y)) :
    pointOrdinary x y (SimplicialFunctor.geometricHomEquiv _ _ p) = componentToOrdinary x y p := by
  simp [pointOrdinary, localizedCoherentHomEquiv, coherentHomEquiv, componentToOrdinary,
    SimplicialFunctor.geometricHomEquiv, SimplicialFunctor.localizedHomEquiv]
  exact congrArg _ ((SimplicialComponents.homEquiv (cv x) (cv y)).symm_apply_apply p)

private theorem point_precompose {E : Type u} [EnrichedCategory HG E] {a b c : E}
    (p : 𝟙_ HG ⟶ (a ⟶[HG] b)) (q : 𝟙_ HG ⟶ (b ⟶[HG] c)) :
    q ≫ homotopyHomPrecompose p c = (λ_ _).inv ≫ (p ⊗ₘ q) ≫ eComp HG a b c := by
  change q ≫ ((λ_ (b ⟶[HG] c)).inv ≫ p ▷ (b ⟶[HG] c) ≫ eComp HG a b c) = _
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem pointOrdinary_precompose {X : SSet.{u}} {x y z : X _⦋0⦌}
    (p : 𝟙_ HG ⟶ (vtx X x ⟶[HG] vtx X y)) (q : 𝟙_ HG ⟶ (vtx X y ⟶[HG] vtx X z)) :
    pointOrdinary x z (q ≫ homotopyHomPrecompose p (vtx X z)) =
      pointOrdinary x y p ≫ pointOrdinary y z q := by
  obtain ⟨a, rfl⟩ := (SimplicialFunctor.geometricHomEquiv (cv x) (cv y)).surjective p
  obtain ⟨b, rfl⟩ := (SimplicialFunctor.geometricHomEquiv (cv y) (cv z)).surjective q
  have h :
      SimplicialFunctor.geometricHomEquiv _ _ b ≫
        homotopyHomPrecompose (SimplicialFunctor.geometricHomEquiv _ _ a) (vtx X z) =
      SimplicialFunctor.geometricHomEquiv (cv x) (cv z) (a ≫ b) := by
    rw [SimplicialFunctor.geometricHomEquiv_comp]
    exact point_precompose (E := SimplicialMap.homotopyEnrichment X)
      (a := vtx X x) (b := vtx X y) (c := vtx X z) _ _
  rw [h, pointOrdinary_of_component, pointOrdinary_of_component, pointOrdinary_of_component]
  dsimp [componentToOrdinary, Functor.FullyFaithful.homEquiv, Iso.homCongr]
  simp [Functor.map_comp]

private theorem homMk_transport {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    {e : X.Edge x y} {e' : X.Edge x' y'} (hx : x' = x) (hy : y' = y) (he : e'.edge = e.edge) :
    eqToHom (congrArg mk hx.symm) ≫ homMk e' ≫ eqToHom (congrArg mk hy) = homMk e := by
  subst x' y'
  rw [show e' = e from Edge.ext he]
  simp

private theorem pointOrdinary_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    pointOrdinary x y (homotopyEnrichmentEdge e) = homMk e := by
  let a : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let b : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let u : (Δ[1] : SSet.{u}).Edge a b :=
    Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const])
  have hpoint : geometricIntervalPoint = (pointOrdinary a b).symm (homMk u) :=
    (isTerminal_geometricIntervalHom 0 1 (by decide)).hom_ext _ _
  have hmap (f : (Δ[1] : SSet.{u}) ⟶ X) {x' y' : X _⦋0⦌}
      (ha : f.app (op ⦋0⦌) a = x') (hb : f.app (op ⦋0⦌) b = y') :
      pointOrdinary x' y' (geometricIntervalEdgePoint f ha hb) =
        eqToHom (congrArg mk ha.symm) ≫ homMk (u.map f) ≫ eqToHom (congrArg mk hb) := by
    subst x' y'
    unfold geometricIntervalEdgePoint
    rw [hpoint, pointOrdinary_map, Equiv.apply_symm_apply, mapHomotopyCategory_map_homMk]
    simp
  rw [homotopyEnrichmentEdge_formula, hmap]
  apply homMk_transport (edgeYoneda_source e) (edgeYoneda_target e)
  rw [Edge.map_edge, show u.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from rfl,
    ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

private def ordinaryUnit {C D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) :
    𝟭 C.HomotopyCategory ⟶ mapHomotopyCategory L ⋙ mapHomotopyCategory R :=
  SSet.Truncated.HomotopyCategory.mkNatTrans (fun x ↦ homMk (η.component x)) (by
    intro x y e
    let e' : C.Edge x y := Edge.mk e.edge e.src_eq e.tgt_eq
    let h := η.toSimplicialObjectHomotopy
    change homMk e' ≫ homMk (η.component y) =
      homMk (η.component x) ≫ homMk ((e'.map L).map R)
    have he : e'.map (L ≫ R) = (e'.map L).map R := rfl
    rw [← he]
    change homMk e' ≫ homMk (Edge.ofSimplicialObjectHomotopy h y) =
      homMk (Edge.ofSimplicialObjectHomotopy h x) ≫ homMk (e'.map (L ≫ R))
    have hid : e'.map (𝟙 C) = e' := by ext; rfl
    rw [← hid]
    exact (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy h e')).trans
      (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' h e')).symm)

private theorem ordinaryUnit_app {C D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) (x : C _⦋0⦌) :
    (ordinaryUnit η).app (mk x) = homMk (η.component x) := rfl

private theorem bijective_ordinaryUnit {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (x : C.HomotopyCategory) (y : D.HomotopyCategory) :
    Function.Bijective (fun f : (mapHomotopyCategory L).obj x ⟶ y ↦
      (ordinaryUnit η).app x ≫ (mapHomotopyCategory R).map f) := by
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      let h := η.geometricHomMap x y
      have : IsIso h := η.isIso_geometricHomMap hη x y
      let h' : (𝟙_ HG ⟶ _) ≃ (𝟙_ HG ⟶ _) :=
        ⟨(· ≫ h), (· ≫ inv h), by intro p; simp, by intro p; simp⟩
      let E := (pointOrdinary (L.app (op ⦋0⦌) x) y).symm.trans
        (h'.trans (pointOrdinary x (R.app (op ⦋0⦌) y)))
      have he (f : mk (L.app (op ⦋0⦌) x) ⟶ mk y) :
          E f = (ordinaryUnit η).app (mk x) ≫ (mapHomotopyCategory R).map f := by
        change pointOrdinary x (R.app (op ⦋0⦌) y)
          ((pointOrdinary (L.app (op ⦋0⦌) x) y).symm f ≫ η.geometricHomMap x y) = _
        rw [AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc,
          pointOrdinary_precompose, pointOrdinary_map, Equiv.apply_symm_apply, pointOrdinary_edge]
        rfl
      have hE := E.bijective
      rw [funext he] at hE
      exact hE

private def ordinaryUnitHomEquiv {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (x : C.HomotopyCategory) (y : D.HomotopyCategory) :
    ((mapHomotopyCategory L).obj x ⟶ y) ≃ (x ⟶ (mapHomotopyCategory R).obj y) :=
  Equiv.ofBijective _ (bijective_ordinaryUnit η hη x y)

private def ordinaryAdjunction {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit) :
    mapHomotopyCategory L ⊣ mapHomotopyCategory R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ordinaryUnitHomEquiv η hη
      homEquiv_naturality_left_symm := by
        intro x' x y f g
        apply (ordinaryUnitHomEquiv η hη x' y).injective
        rw [Equiv.apply_symm_apply]
        change f ≫ g = (ordinaryUnit η).app x' ≫
          (mapHomotopyCategory R).map ((mapHomotopyCategory L).map f ≫
            (ordinaryUnitHomEquiv η hη x y).symm g)
        have hg := (ordinaryUnitHomEquiv η hη x y).apply_symm_apply g
        change (ordinaryUnit η).app x ≫
          (mapHomotopyCategory R).map ((ordinaryUnitHomEquiv η hη x y).symm g) = g at hg
        have hn := (ordinaryUnit η).naturality f
        change f ≫ (ordinaryUnit η).app x = (ordinaryUnit η).app x' ≫
          (mapHomotopyCategory R).map ((mapHomotopyCategory L).map f) at hn
        rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc, hg]
      homEquiv_naturality_right := by
        intro x y y' f g
        change (ordinaryUnit η).app x ≫ (mapHomotopyCategory R).map (f ≫ g) =
          ((ordinaryUnit η).app x ≫ (mapHomotopyCategory R).map f) ≫ (mapHomotopyCategory R).map g
        rw [Functor.map_comp, Category.assoc] }

private theorem ordinaryAdjunction_unit_app {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (x : C _⦋0⦌) : (ordinaryAdjunction η hη).unit.app (mk x) = homMk (η.component x) := by
  change (ordinaryUnit η).app (mk x) ≫ (mapHomotopyCategory R).map (𝟙 _) =
    (ordinaryUnit η).app (mk x)
  rw [(mapHomotopyCategory R).map_id]
  exact Category.comp_id _

private theorem unit_inverted_by_localization {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (hR : SimplicialMap.IsFullyFaithful R) (x : C _⦋0⦌) :
    IsIso (homMk ((η.component x).map L)) := by
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let a := ordinaryAdjunction η hη
  have : IsIso ((Functor.whiskerRight a.unit (mapHomotopyCategory L)).app (mk x)) := inferInstance
  change IsIso ((mapHomotopyCategory L).map (homMk (η.component x)))
  rw [← ordinaryAdjunction_unit_app η hη]
  exact this

/-- For the supplied localization adjunction, precomposition with the actual right adjoint
is a coherent inverse on the full subcategory of inverting functors. -/
theorem localizationPrecomposition_comparison
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [K.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    AreHomotopic (localizationPrecomposition L K ≫ localizationRestriction L R K) (𝟙 _) ∧
      AreHomotopic (localizationRestriction L R K ≫ localizationPrecomposition L K) (𝟙 _) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj.op
  have hε : IsEquivalenceCylinder ηop.opCounit.h := by
    simpa only [id_whiskerRight, Category.id_comp] using
      ηop.isEquivalenceCylinder_whisker_opCounit hηop hR (𝟙 D)
  exact localizationPrecomposition_comparison_of_cylinders η
    ηop.opCounit.h ηop.opCounit.h₀ ηop.opCounit.h₁ (unit_inverted_by_localization η hη hR) hε

/-- HTT Proposition 5.2.7.12. Precomposition with the specified localization is an
equivalence onto the literal full subcategory of functors inverting its inverted edges. -/
theorem localizationPrecomposition_isCategoricalEquivalence_of_rightAdjoint
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [K.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    SimplicialMap.IsCategoricalEquivalence (localizationPrecomposition L K) := by
  let : (localizationInvertingFunctors L K : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨h₁, h₂⟩ := localizationPrecomposition_comparison (K := K) adj hR
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨localizationRestriction L R K,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂⟩

/-- Precomposition with a localization is an equivalence onto the full subcategory of
functors that invert its inverted edges. -/
theorem IsLocalizationFunctor.precomposition_isCategoricalEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hL : IsLocalizationFunctor L) (K : SSet.{u}) [K.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (localizationPrecomposition L K) := by
  obtain ⟨R, adj, hR⟩ := hL
  exact localizationPrecomposition_isCategoricalEquivalence_of_rightAdjoint adj hR

/-- Let `R` be a strict section of `L` and `η` a natural transformation from `L ≫ R` to the
identity whose components are inverted by `L`. Then precomposition with `L` is an equivalence
onto the full subcategory of functors that invert the edges inverted by `L`. Here `R` is a fully
faithful left adjoint of `L`, so `L` need not have a right adjoint. -/
theorem localizationPrecomposition_isCategoricalEquivalence_of_section
    {C D K : SSet.{u}} [K.Quasicategory] {L : C ⟶ D} {R : D ⟶ C} (hR : R ≫ L = 𝟙 D)
    (η : SSet.Homotopy (L ≫ R) (𝟙 C))
    (hη : ∀ x, IsIso (homMk
      ((Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x).map L))) :
    SimplicialMap.IsCategoricalEquivalence (localizationPrecomposition L K) := by
  let T := localizationInvertingFunctors L K
  let : (T : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := localizationPrecomposition L K
  let r := localizationRestriction L R K
  have hp : p ≫ T.ι = (pre L).app K := localizationPrecomposition_ι L K
  have hpr : p ≫ r = 𝟙 _ := by
    change p ≫ T.ι ≫ (pre R).app K = _
    rw [← Category.assoc, hp]
    have h := congr_app (pre_map R L) K
    rw [hR, pre_id] at h
    exact h.symm
  let H := T.ι ▷ Δ[1] ≫ whiskerIndex (K := K) η.h
  have h₀ : ι₀ ≫ H = (r ≫ p) ≫ T.ι := by
    dsimp only [H]
    rw [← Category.assoc, SSet.ι₀_comp T.ι, Category.assoc]
    change T.ι ≫ (lift (𝟙 (Fn C K)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      whiskerIndex η.h) = _
    rw [whiskerIndex_atEndpoint]
    change T.ι ≫ (pre (ι₀ ≫ η.h)).app K = _
    rw [η.h₀, pre_map, Category.assoc, hp]
    rfl
  have h₁ : ι₁ ≫ H = T.ι := by
    dsimp only [H]
    rw [← Category.assoc, SSet.ι₁_comp T.ι, Category.assoc]
    change T.ι ≫ (lift (𝟙 (Fn C K)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      whiskerIndex η.h) = _
    rw [whiskerIndex_atEndpoint]
    change T.ι ≫ (pre (ι₁ ≫ η.h)).app K = _
    rw [η.h₁, pre_id]
    exact Category.comp_id _
  have hRange : Subcomplex.range H ≤ T :=
    cylinder_range_le_fullSubcategory _ H
      (h₀ ▸ (Subfunctor.range_comp_le _ _).trans (le_of_eq (Subfunctor.range_ι T)))
      (h₁ ▸ le_of_eq (Subfunctor.range_ι T))
  let W := Subcomplex.lift H hRange
  have hW : W ≫ T.ι = H := Subcomplex.lift_ι _ _
  have hWT : IsEquivalenceCylinder W := by
    apply isEquivalenceCylinder_of_map W T.ι (isFullyFaithful_fullSubcategory_ι _)
    rw [hW, isEquivalenceCylinder_iff]
    intro z
    let F := (functionSpaceVertexEquiv C K).symm z.val
    have hz : functionSpaceVertexEquiv C K F = z.val := Equiv.apply_symm_apply _ _
    have hF : InvertsLocalizationEdges L F := (mem_fullSubcategory_obj_zero _ _).1 z.property
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (vertexEvaluation z H))))
    dsimp only [H]
    rw [vertexEvaluation_whiskerRight]
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (vertexEvaluation z.val (whiskerIndex η.h)))))
    rw [← hz, whiskerIndex_atFunctor]
    change IsEquivalenceCylinder (η.h ≫ F)
    rw [isEquivalenceCylinder_iff]
    intro x
    let e := Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x
    have he : (e.map F).edge = cylinderEdge (η.h ≫ F) x := by
      rw [Edge.map_edge, cylinderEdge, ← Category.assoc]
      change _ = SSet.yonedaEquiv ((IntervalCorrespondence.intervalEdge x ≫ η.h) ≫ F)
      rw [← simplicialHomotopy_component_yoneda η x, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
    rw [← he]
    exact (isIso_homMk_iff_same_edge _).2 (hF e (hη x))
  have hW₀ : ι₀ ≫ W = r ≫ p := (cancel_mono T.ι).1 (by rw [Category.assoc, hW, h₀])
  have hW₁ : ι₁ ≫ W = 𝟙 _ := (cancel_mono T.ι).1 (by rw [Category.assoc, hW, h₁, Category.id_comp])
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨r,
    congrArg functionSpaceIsoClass hpr, isoClass_of_equivalenceCylinder W hW₀ hW₁ hWT⟩

/-- If precomposition with `L` is an equivalence onto the functors inverting the edges inverted
by `L`, then the precomposition map into the entire functor quasicategory is fully faithful. -/
theorem precomposition_isFullyFaithful_of_isCategoricalEquivalence
    {C D K : SSet.{u}} [K.Quasicategory] {L : C ⟶ D}
    (h : SimplicialMap.IsCategoricalEquivalence (localizationPrecomposition L K)) :
    SimplicialMap.IsFullyFaithful ((pre L).app K) := by
  let i := (localizationInvertingFunctors L K).ι
  let p := localizationPrecomposition L K
  have hp := ((SimplicialMap.isGeometricEquivalence_iff p).1 h).1
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  rw [← localizationPrecomposition_ι, SimplicialMap.isFullyFaithful_iff QG]
  intro x y
  change IsIso (homotopyHomMap (p ≫ i) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp p i (p ≫ i) rfl rfl rfl rfl rfl rfl rfl]
  have : IsIso (homotopyHomMap p (x := x) (y := y) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff QG p).1 hp x y
  have : IsIso (homotopyHomMap i (x := p.app _ x) (y := p.app _ y) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff QG i).1 hi _ _
  infer_instance

/-- The original precomposition map into the entire functor quasicategory is fully faithful. -/
theorem IsLocalizationFunctor.precomposition_isFullyFaithful
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hL : IsLocalizationFunctor L) (K : SSet.{u}) [K.Quasicategory] :
    SimplicialMap.IsFullyFaithful ((pre L).app K) :=
  precomposition_isFullyFaithful_of_isCategoricalEquivalence
    (hL.precomposition_isCategoricalEquivalence K)

private theorem exists_equivalenceCylinder_of_homotopic {A B : SSet.{u}} [B.Quasicategory]
    {F G : A ⟶ B} (h : AreHomotopic F G) :
    ∃ H : A ⊗ Δ[1] ⟶ B, ι₀ ≫ H = F ∧ ι₁ ≫ H = G ∧ IsEquivalenceCylinder H := by
  obtain ⟨s, h₀, h₁, hs⟩ := (areHomotopic_iff_exists_equivalenceEdge F G).1 h
  change (Fn A B) _⦋1⦌ at s
  change (Fn A B).δ 1 s = _ at h₀
  change (Fn A B).δ 0 s = _ at h₁
  let H := uncurry (SSet.yonedaEquiv.symm s)
  have he : SSet.yonedaEquiv (curry H) = s := by
    dsimp only [H]
    rw [curry_uncurry, Equiv.apply_symm_apply]
  have hF : ι₀ ≫ H = F := by
    apply (functionSpaceVertexEquiv A B).injective
    have hn := cylinder_endpoint_vertex H 1
    rw [he, h₀, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hn
    exact hn.symm
  have hG : ι₁ ≫ H = G := by
    apply (functionSpaceVertexEquiv A B).injective
    have hn := cylinder_endpoint_vertex H 0
    rw [he, h₁, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hn
    exact hn.symm
  refine ⟨H, hF, hG, ?_⟩
  unfold IsEquivalenceCylinder
  rwa [he]

private theorem invertsLocalizationEdges_of_homotopic {C D K : SSet.{u}} [K.Quasicategory]
    {L : C ⟶ D} {F G : C ⟶ K} (hF : InvertsLocalizationEdges L F) (h : AreHomotopic F G) :
    InvertsLocalizationEdges L G := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  let T := η.toSimplicialObjectHomotopy
  have hpoint (x : C _⦋0⦌) : IsIso (homMk (Edge.ofSimplicialObjectHomotopy T x)) := by
    apply (isIso_homMk_iff_same_edge _).1
    have he : (Edge.ofSimplicialObjectHomotopy T x).edge = cylinderEdge H x := by
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda η, cylinderEdge, Equiv.symm_apply_apply]
      rfl
    rw [he]
    exact (isEquivalenceCylinder_iff H).1 hH x
  intro x y e he
  have := hF e he
  have := hpoint x
  have := hpoint y
  have hn := (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy T e)).trans
    (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' T e)).symm
  have hcomp : IsIso (homMk (Edge.ofSimplicialObjectHomotopy T x) ≫ homMk (e.map G)) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_left (homMk (Edge.ofSimplicialObjectHomotopy T x)) (homMk (e.map G))

/-- If precomposition with `L` is an equivalence onto the functors inverting the edges inverted
by `L`, then these functors form the essential image of the original precomposition functor. -/
theorem mem_essImage_precomposition_iff_of_isCategoricalEquivalence
    {C D K : SSet.{u}} [K.Quasicategory] {L : C ⟶ D}
    (h : SimplicialMap.IsCategoricalEquivalence (localizationPrecomposition L K)) (F : C ⟶ K) :
    (mapHomotopyCategory ((pre L).app K)).essImage (mk (functionSpaceVertexEquiv C K F)) ↔
      InvertsLocalizationEdges L F := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    let g := (functionSpaceVertexEquiv D K).symm (HomotopyCategory.objEquiv G)
    have hG : functionSpaceVertexEquiv D K g = HomotopyCategory.objEquiv G := Equiv.apply_symm_apply _ _
    apply invertsLocalizationEdges_of_homotopic (inverts_precomposition L g)
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    apply Quotient.sound
    have h : (mapHomotopyCategory ((pre L).app K)).obj G =
        mk (functionSpaceVertexEquiv C K (L ≫ g)) := by
      rw [← functionSpaceVertexEquiv_pre, hG]
      rfl
    exact ⟨eqToIso h.symm ≪≫ e⟩
  · intro hF
    let T := localizationInvertingFunctors L K
    let p := localizationPrecomposition L K
    let z : (T : SSet.{u}) _⦋0⦌ := ⟨functionSpaceVertexEquiv C K F,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change InvertsLocalizationEdges L ((functionSpaceVertexEquiv C K).symm
          (functionSpaceVertexEquiv C K F))
        rwa [Equiv.symm_apply_apply])⟩
    have hs : (mapHomotopyCategory p).EssSurj :=
      ((SimplicialMap.isGeometricEquivalence_iff p).1 h).2
    let := hs
    obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory p) (mk z)
    refine ⟨G, ⟨?_⟩⟩
    have h : (mapHomotopyCategory T.ι).obj ((mapHomotopyCategory p).obj G) =
        (mapHomotopyCategory ((pre L).app K)).obj G := by
      induction G using HomotopyCategory.rec with
      | mk g =>
        change mk ((T.ι.app _ (p.app _ g))) = mk (((pre L).app K).app _ g)
        rw [← localizationPrecomposition_ι]
        rfl
    exact eqToIso h.symm ≪≫ (mapHomotopyCategory T.ι).mapIso e

/-- The essential image of the original precomposition functor consists exactly of the
functors that invert every edge inverted by the localization. -/
theorem IsLocalizationFunctor.mem_essImage_precomposition_iff
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [K.Quasicategory]
    {L : C ⟶ D} (hL : IsLocalizationFunctor L) (F : C ⟶ K) :
    (mapHomotopyCategory ((pre L).app K)).essImage (mk (functionSpaceVertexEquiv C K F)) ↔
      InvertsLocalizationEdges L F :=
  mem_essImage_precomposition_iff_of_isCategoricalEquivalence
    (hL.precomposition_isCategoricalEquivalence K) F

private theorem invertsLocalizationCorestriction_iff {C K : SSet.{u}} [C.Quasicategory]
    (L : C ⟶ C) (F : C ⟶ K) :
    InvertsLocalizationEdges (toEssentialImage L) F ↔ InvertsLocalizationEdges L F := by
  let i := (essentialImageSubcategory L).ι
  let q := toEssentialImage L
  have hf : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hf.ordinary
  let := ff.full
  let := ff.faithful
  have h (x y : C _⦋0⦌) (e : C.Edge x y) :
      IsIso (homMk (e.map L)) ↔ IsIso (homMk (e.map q)) := by
    have hi : IsIso (homMk (e.map L)) ↔ IsIso (homMk (e.map (q ≫ i))) :=
      Iff.of_eq (congrArg (fun f : C ⟶ C ↦ IsIso (homMk (e.map f))) (toEssentialImage_ι L).symm)
    refine hi.trans ?_
    change IsIso ((mapHomotopyCategory i).map (homMk (e.map q))) ↔ _
    exact ⟨fun h ↦ isIso_of_reflects_iso _ (mapHomotopyCategory i),
      fun h ↦ (mapHomotopyCategory i).map_isIso _⟩
  exact ⟨fun hF _ _ e he ↦ hF e ((h _ _ e).1 he), fun hF _ _ e he ↦ hF e ((h _ _ e).2 he)⟩

/-- Corestricting an endofunctor to its essential image preserves the literal full
subcategory of functors inverting its inverted edges. -/
theorem localizationInvertingFunctors_corestriction {C : SSet.{u}} [C.Quasicategory]
    (L : C ⟶ C) (K : SSet.{u}) :
    localizationInvertingFunctors (toEssentialImage L) K =
      localizationInvertingFunctors L K := by
  unfold localizationInvertingFunctors
  congr 1
  funext F
  exact propext (invertsLocalizationCorestriction_iff L _)

/-- The printed endofunctor formulation. An adjunction between the actual
corestriction and the inclusion of the literal essential image supplies the
localization data for the original endofunctor. -/
theorem localizationEndofunctor_universalProperty
    {C K : SSet.{u}} [C.Quasicategory] [K.Quasicategory] (L : C ⟶ C)
    (adj : IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι) :
    SimplicialMap.IsFullyFaithful ((pre (toEssentialImage L)).app K) ∧
      ∀ F : C ⟶ K, (mapHomotopyCategory ((pre (toEssentialImage L)).app K)).essImage
        (mk (functionSpaceVertexEquiv C K F)) ↔ InvertsLocalizationEdges L F := by
  let : (essentialImageSubcategory L : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h := isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ adj
  exact ⟨h.precomposition_isFullyFaithful K, fun F ↦
    (h.mem_essImage_precomposition_iff F).trans (invertsLocalizationCorestriction_iff L F)⟩

end
end HigherToposTheory
