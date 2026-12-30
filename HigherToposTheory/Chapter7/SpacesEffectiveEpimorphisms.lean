module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CocartesianLeftKanExtension
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms

/-!
# Effective epimorphisms in the ∞-category of spaces

Formalization of [HTT Corollary 7.2.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741)
(April 9, 2017, PDF p. 741, printed p. 723):

* **Edges and underlying maps** (`spacesHom_spacesEdge`, `spacesEdge_spacesHom`,
  `spacesπ₀_map_spacesEdge`): the edges `spacesEdge f` of maps `f : X ⟶ Y` of Kan complexes and the
  underlying maps `spacesHom e` of edges are inverse to each other, and the path component functor
  `spacesπ₀ : spaces.{u}.HomotopyCategory ⥤ Type u` sends the class of `spacesEdge f` to `π₀(f)`.
* **Existence of Čech nerves in `spaces.{u}`** (`exists_isCechNerveOf_spaces`): every edge of
  `spaces.{u}` admits a Čech nerve, built as a pointwise right Kan extension along
  `truncatedAugmentedSimplexIndex 0 ↪ augmentedSimplicialObjectIndex` from small limits in
  `spaces.{u}`.
* **Connected-component Kan subcomplexes** (`componentSubcomplex`,
  `isTruncatedKanMap_neg_one_componentSubcomplex_ι`): for any Kan complex `Y` and any subset
  `S : Set (SSet.π₀ Y)`, the union of the connected components in `S` is a Kan subcomplex (reusing
  `LeanFormalizations.Quasicategories.componentSubcomplex` per Hub #3087 Item 77b and `@Yonoha`'s
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3087#issuecomment-7946875951`)
  whose inclusion into `Y` is a Kan fibration with empty or contractible fibers, hence
  `(-1)`-truncated.
* **HTT Corollary 7.2.1.15** (`isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀`,
  `isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀`): a map `f : X ⟶ Y` of Kan complexes is an
  effective epimorphism in `spaces.{u}` if and only if `SSet.mapπ₀ f : SSet.π₀ X → SSet.π₀ Y` is
  surjective.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible rightMappingSpace
  simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor simplicialJoinStdIso
  componentSubcomplex componentSubcomplex_fibration componentSubcomplex_kanComplex
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: `spacesEdge` and underlying maps -/

/-- The map underlying the edge `spacesEdge f` is `f`. -/
theorem spacesHom_spacesEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spacesHom (spacesEdge f) = (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y) := by
  rw [spacesEdge_eq_spacesEdgeOfHom]
  exact spacesHom_spacesEdgeOfHom _

/-- Every edge of `spaces` between two Kan complexes is the edge `spacesEdge` of its underlying
map. -/
theorem spacesEdge_spacesHom {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (e : SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y))) :
    spacesEdge (X := X) (Y := Y) (spacesHom e).hom = e :=
  (spacesEdge_eq_spacesEdgeOfHom _).trans (spacesEdgeOfHom_spacesHom e)

private theorem spacesEdge_spacesHom_ofEq {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y) :
    let X := spaces.vertexEquiv x
    let Y := spaces.vertexEquiv y
    let : X.obj.KanComplex := X.property
    let : Y.obj.KanComplex := Y.property
    spacesEdge (X := X.obj) (Y := Y.obj) (spacesHom e).hom =
      e.ofEq (spaces.ofKan_vertexEquiv x).symm (spaces.ofKan_vertexEquiv y).symm := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  exact (spacesEdge_spacesHom (X := X.obj) (Y := Y.obj) e).trans (SSet.Edge.ext rfl)

/-- On the class of the edge `spacesEdge f` the functor `spacesπ₀` is the function `π₀(f)`. -/
theorem spacesπ₀_map_spacesEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spacesπ₀.map (HomotopyCategory.homMk (spacesEdge f)) = TypeCat.ofHom (SSet.mapπ₀ f) := by
  have h : spacesπ₀.map (HomotopyCategory.homMk (spacesEdge f)) =
      TypeCat.ofHom (SSet.mapπ₀ (spacesHom (spacesEdge f)).hom) := by
    ext c
    exact spacesπ₀_map_homMk _ c
  rw [h, spacesHom_spacesEdge]
  rfl

/-! ### Section 2: Existence of Čech nerves in `spaces.{u}` -/

private theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := by
  intro d
  change Small.{u} ((nerve (AsSmall.{u + 1} SimplexCategory)).obj (op (SimplexCategory.rev.obj d.unop)))
  let e : ComposableArrows (AsSmall.{u + 1} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun := fun F ↦ F ⋙ AsSmall.down
      invFun := fun G ↦ G ⋙ AsSmall.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact small_of_injective e.injective

private theorem small_augmentedSimplicialObjectIndex :
    FunctorToTypes.Small.{u} (augmentedSimplicialObjectIndex.{u + 1}) := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{u + 1} AugmentedSimplexCategory)ᵒᵖ d.unop.len)
  let e : ComposableArrows (AsSmall.{u + 1} AugmentedSimplexCategory)ᵒᵖ d.unop.len ≃
      ComposableArrows AugmentedSimplexCategoryᵒᵖ d.unop.len :=
    { toFun := fun F ↦ F ⋙ AsSmall.down.op
      invFun := fun G ↦ G ⋙ AsSmall.up.op
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact small_of_injective e.injective

private theorem small_simplicialUndercategory_vertex {B : SSet.{u + 1}}
    [hB : FunctorToTypes.Small.{u} B] (s : (Δ[0] : SSet.{u + 1}) ⟶ B) :
    FunctorToTypes.Small.{u} (simplicialUndercategory s) := by
  intro d
  let e := (SSet.yonedaEquiv (X := simplicialUndercategory s) (n := d.unop)).symm.trans
    (simplicialUndercategoryHomEquiv s (Δ[d.unop.len] : SSet.{u + 1}))
  let j := simplicialJoinStdIso.{u + 1} 0 d.unop.len
  let := hB (op ⦋0 + d.unop.len + 1⦌)
  change Small.{u} ((simplicialUndercategory s).obj (op d.unop))
  apply small_of_injective (f := fun x ↦ SSet.yonedaEquiv (j.inv ≫ (e x).val))
  intro x y h
  exact e.injective (Subtype.ext ((cancel_epi j.inv).1 (SSet.yonedaEquiv.injective h)))

private theorem small_rightCommaLink {B : SSet.{u + 1}} [FunctorToTypes.Small.{u} B]
    (P : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :
    FunctorToTypes.Small.{u} (PointwiseKanExtension.rightCommaLink P x) := by
  let s := SSet.yonedaEquiv.symm x
  let := small_simplicialUndercategory_vertex s
  intro d
  exact small_of_injective ((mono_iff_injective
    ((pullback.fst (simplicialUndercategoryProjection s) (fullSubcategory B P).ι).app d)).1
    inferInstance)

/-- Every edge of `spaces.{u}` admits a Čech nerve `W : AugmentedSimplicialObjectIn spaces.{u}`. -/
theorem exists_isCechNerveOf_spaces {c d : spaces.{u} _⦋0⦌} (e : SSet.Edge c d) :
    ∃ W : AugmentedSimplicialObjectIn spaces.{u}, IsCechNerveOf W e := by
  let i : (Δ[1] : SSet.{u + 1}) ⟶ (truncatedAugmentedSimplexIndex.{u + 1} 0 : SSet.{u + 1}) :=
    truncatedAugmentationEdgeMap
  have hMono : Mono i := by
    have hComp : i ≫ (truncatedAugmentedSimplexIndex.{u + 1} 0).ι = augmentationEdgeMap :=
      Subcomplex.lift_ι _ _
    have : Mono (i ≫ (truncatedAugmentedSimplexIndex.{u + 1} 0).ι) := by
      rw [hComp]
      exact mono_augmentationEdgeMap
    exact mono_of_mono i (truncatedAugmentedSimplexIndex.{u + 1} 0).ι
  have hEpi : Epi i := epi_truncatedAugmentationEdgeMap
  have hIso : IsIso i := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective (i.app n)).1 inferInstance,
      (epi_iff_surjective (i.app n)).1 inferInstance⟩
  let F₀ : (truncatedAugmentedSimplexIndex.{u + 1} 0 : SSet.{u + 1}) ⟶ spaces.{u} :=
    inv i ≫ SSet.yonedaEquiv.symm e.edge
  let : (augmentedSimplicialObjectIndex.{u + 1}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u + 1} AugmentedSimplexCategory)ᵒᵖ).Quasicategory
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from spaces.{u}) :=
    (quasicategory_iff_innerFibration spaces.{u}).1 inferInstance
  have hp : SSet.categoricalFibrations (terminal.from spaces.{u}) :=
    (SSet.quasicategory_iff_categoricalFibrations_terminal_from spaces.{u}).1 inferInstance
  have hBase : F₀ ≫ terminal.from spaces.{u} =
      (fullSubcategory (augmentedSimplicialObjectIndex.{u + 1})
        (truncatedAugmentedSimplexProperty.{u + 1} 0)).ι ≫
      terminal.from (augmentedSimplicialObjectIndex.{u + 1}) :=
    terminal.hom_ext _ _
  let : FunctorToTypes.Small.{u} (augmentedSimplicialObjectIndex.{u + 1}) :=
    small_augmentedSimplicialObjectIndex
  have hLim : PointwiseKanExtension.HasRelativeCommaLimits
      (truncatedAugmentedSimplexProperty.{u + 1} 0) F₀ (terminal.from spaces.{u})
      (terminal.from (augmentedSimplicialObjectIndex.{u + 1})) := by
    intro x
    let : FunctorToTypes.Small.{u}
        (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u + 1} 0) x) :=
      small_rightCommaLink _ x
    obtain ⟨q, hqBase, _, hqLim⟩ := exists_limitDiagram_spaces
      (PointwiseKanExtension.coLinkProjection (fullSubcategory (augmentedSimplicialObjectIndex.{u + 1})
        (truncatedAugmentedSimplexProperty.{u + 1} 0)).ι (SSet.yonedaEquiv.symm x) ≫ F₀)
    refine ⟨q, hqBase, terminal.hom_ext _ _, ?_⟩
    have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u + 1})) :=
      IsTerminal.ofUniqueHom
        (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
          SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
        (fun X m ↦ by
          apply SSet.opEquivalence.inverse.map_injective
          have h1 : (SSet.opEquivalence.inverse.obj (SSet.opFunctor.obj (⊤_ SSet.{u + 1}))) ≅
              ⊤_ SSet.{u + 1} :=
            SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u + 1})
          exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
    have hCol : IsColimitDiagram (oppositeLimitConeDiagram q) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hqLim
    have hRelShared : HigherToposTheory.IsRelativeColimitDiagram
        (SSet.opFunctor.map (terminal.from spaces.{u})) (oppositeLimitConeDiagram q) :=
      (isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm _ _).2 hCol
    exact (PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp
      (SSet.opFunctor.map (terminal.from spaces.{u})) (oppositeLimitConeDiagram q)).2
      ((isRelativeColimitDiagram_iff_shared _ _).1 hRelShared)
  obtain ⟨W, hW⟩ := (PointwiseKanExtension.exists_pointwiseRelativeRightKanExtension_iff
    (truncatedAugmentedSimplexProperty.{u + 1} 0) F₀ (terminal.from spaces.{u})
    (terminal.from (augmentedSimplicialObjectIndex.{u + 1})) hp hBase).2 hLim
  have hCech : IsCechNerve W := by
    rw [isCechNerve_iff_isPointwiseRightKan,
      isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension]
    have hEq := hW.prefix_eq
    simpa only [hEq] using hW
  have hAug : W.app (op ⦋1⦌) augmentationEdge = e.edge := by
    have h1 : (truncatedAugmentedSimplexIndex.{u + 1} 0).ι ≫ W = F₀ := hW.prefix_eq
    have h2 : i ≫ (truncatedAugmentedSimplexIndex.{u + 1} 0).ι ≫ W = SSet.yonedaEquiv.symm e.edge := by
      rw [h1]
      dsimp only [F₀]
      rw [IsIso.hom_inv_id_assoc]
    have h3 : i ≫ (truncatedAugmentedSimplexIndex.{u + 1} 0).ι = augmentationEdgeMap :=
      Subcomplex.lift_ι _ _
    rw [← Category.assoc, h3] at h2
    have h4 := congrArg SSet.yonedaEquiv h2
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h4
  exact ⟨W, hCech, hAug⟩

/-! ### Section 3: Connected-component Kan subcomplexes -/

/-- For a simplicial set `Y` and a subset `S : Set (SSet.π₀ Y)`, the subcomplex of `Y` spanned by
all simplices whose vertices lie in connected components belonging to `S`. -/
abbrev componentSubcomplex (Y : SSet.{u}) (S : Set (SSet.π₀ Y)) : Y.Subcomplex :=
  LeanFormalizations.Quasicategories.componentSubcomplex (· ∈ S)

/-- The inclusion `componentSubcomplex Z S ↪ Z` is a Kan fibration. -/
instance componentSubcomplex_fibration (Z : SSet.{u}) (S : Set (SSet.π₀ Z)) :
    Fibration (componentSubcomplex Z S).ι :=
  LeanFormalizations.Quasicategories.componentSubcomplex_fibration (· ∈ S)

/-- `componentSubcomplex Y S` is a Kan complex whenever `Y` is a Kan complex. -/
instance componentSubcomplex_kanComplex (Y : SSet.{u}) [Y.KanComplex] (S : Set (SSet.π₀ Y)) :
    (componentSubcomplex Y S : SSet.{u}).KanComplex :=
  LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex (· ∈ S)

/-- The pullback of a Kan fibration along a vertex `y : Δ[0] ⟶ Y` is a Kan complex. -/
private theorem kanComplex_fiber_of_fibration {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (y : Y _⦋0⦌) :
    (pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := by
  have : Fibration (pullback.snd p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.pullback_snd _ _ ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact isFibrant_of_fibration (pullback.snd p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))

/-- The inclusion `componentSubcomplex Y S ↪ Y` is `(-1)`-truncated as a map of Kan complexes. -/
theorem isTruncatedKanMap_neg_one_componentSubcomplex_ι (Y : SSet.{u}) [Y.KanComplex]
    (S : Set (SSet.π₀ Y)) :
    IsTruncatedKanMap (-1) (componentSubcomplex Y S).ι := by
  rw [isTruncatedKanMap_iff_of_fibration (-1) (componentSubcomplex Y S).ι]
  intro y
  let F := pullback (componentSubcomplex Y S).ι (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  let : F.KanComplex := kanComplex_fiber_of_fibration (componentSubcomplex Y S).ι y
  by_cases hy : SSet.π₀.mk y ∈ S
  · have hyMem : y ∈ (componentSubcomplex Y S).obj (op ⦋0⦌) :=
      (mem_componentSubcomplex_obj_zero (· ∈ S) y).2 hy
    let iso : F ≅ (Δ[0] : SSet.{u}) :=
      { hom := pullback.snd _ _
        inv := pullback.lift (SSet.const ⟨y, hyMem⟩) (𝟙 (Δ[0] : SSet.{u})) (by
          rw [Category.id_comp]; exact SSet.const_comp _ _)
        hom_inv_id := by
          apply pullback.hom_ext
          · apply (cancel_mono (componentSubcomplex Y S).ι).1
            rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, SSet.const_comp,
              Category.id_comp]
            exact (pullback.condition (f := (componentSubcomplex Y S).ι)
              (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))).symm
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          rw [pullback.lift_snd] }
    let : IsIso iso.hom := Iso.isIso_hom iso
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso iso.hom) (-1)).2
      (isHomotopyTruncated_stdSimplex_zero (-1))
  · have : IsEmpty (F _⦋0⦌) := by
      refine ⟨fun w ↦ hy ?_⟩
      let x := (pullback.fst (componentSubcomplex Y S).ι
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).app (op ⦋0⦌) w
      have hCond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := (componentSubcomplex Y S).ι)
          (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y))) (op ⦋0⦌)) w
      have hEq : x.val = y := by
        refine hCond.trans ?_
        change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
        have hc0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext r; fin_cases r; rfl
        rw [hc0, op_id, CategoryTheory.Functor.map_id]; rfl
      exact hEq ▸ (mem_componentSubcomplex_obj_zero (· ∈ S) x.val).1 x.property
    exact isHomotopyTruncated_of_isEmpty (by decide : (-1 : ℤ) ≤ -1)

/-! ### Section 4: `(-1)`-truncated `π₀`-surjective maps of Kan complexes are equivalences -/

/-- Along any Kan fibration `p : X ⟶ Y`, lifting a vertex over one endpoint of an edge in `Y`
yields a vertex over the other endpoint. -/
private theorem exists_vertex_lift_of_edge_endpoint {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    {a b : Y _⦋0⦌} (e : Y.Edge a b) (k : Fin 2)
    (u : X _⦋0⦌) (hu : p.app (op ⦋0⦌) u = Y.δ k.rev e.edge) :
    ∃ u' : X _⦋0⦌, p.app (op ⦋0⦌) u' = Y.δ k e.edge := by
  have sq : CommSq (SSet.const u : (Λ[1, k] : SSet.{u}) ⟶ X) Λ[1, k].ι p
      (SSet.yonedaEquiv.symm e.edge) := by
    refine ⟨?_⟩
    rw [SSet.const_comp, hu]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    have hConst : stdSimplex.objEquiv s.val = SimplexCategory.const d.unop ⦋1⦌ k := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext t
      obtain ⟨j, hjk, hjNotMem⟩ := (SSet.mem_horn_iff_notMem_range s.val k).1 s.property
      have hValNe : (stdSimplex.objEquiv s.val).toOrderHom t ≠ j := fun hEq ↦
        hjNotMem ⟨t, hEq⟩
      change (stdSimplex.objEquiv s.val).toOrderHom t = k
      have hlt : ((stdSimplex.objEquiv s.val).toOrderHom t : ℕ) < 2 :=
        ((stdSimplex.objEquiv s.val).toOrderHom t).isLt
      fin_cases k <;> fin_cases j <;> simp_all
      · apply Fin.ext; omega
      · apply Fin.ext; omega
    have hNat : (SSet.yonedaEquiv.symm e.edge).app d s.val =
        Y.map (stdSimplex.objEquiv s.val).op e.edge :=
      (SSet.stdSimplex.map_objEquiv_op_apply e.edge s.val).symm
    change Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (Y.δ k.rev e.edge) =
      (SSet.yonedaEquiv.symm e.edge).app d s.val
    rw [hNat, hConst]
    change (Y.map (SimplexCategory.δ k.rev).op ≫
      Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) e.edge =
      Y.map (SimplexCategory.const d.unop ⦋1⦌ k).op e.edge
    rw [← Y.map_comp, ← op_comp]
    refine congrArg (fun (φ : d.unop ⟶ ⦋1⦌) ↦ Y.map φ.op e.edge) ?_
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    fin_cases k <;> rfl
  obtain ⟨l⟩ := (HasLiftingProperty.sq_hasLift sq).exists_lift
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k.rev
  refine ⟨l.l.app (op ⦋0⦌) v, ?_⟩
  have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_right (op ⦋0⦌)) v
  refine hFac.trans ?_
  have hNat := ConcreteCategory.congr_hom
    ((SSet.yonedaEquiv.symm e.edge).naturality (SimplexCategory.δ k).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
      ((Δ[1] : SSet.{u}).map (SimplexCategory.δ k).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
    Y.δ k (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) at hNat
  have hStd : (Δ[1] : SSet.{u}).map (SimplexCategory.δ k).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = v := by
    apply stdSimplex.obj₀Equiv.injective
    fin_cases k <;> rfl
  rw [hStd, Equiv.apply_symm_apply] at hNat
  exact hNat

/-- For any Kan fibration `p : X ⟶ Y`, the property of lying in the image of `p₀ : X₀ → Y₀` is
invariant along connected components of `Y`. -/
private theorem exists_vertex_lift_of_piZero_eq {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    {y₁ y₂ : Y _⦋0⦌} (h : SSet.π₀.mk y₁ = SSet.π₀.mk y₂) (u : X _⦋0⦌)
    (hu : p.app (op ⦋0⦌) u = y₁) :
    ∃ u' : X _⦋0⦌, p.app (op ⦋0⦌) u' = y₂ := by
  have hEqv : Relation.EqvGen SSet.π₀Rel y₁ y₂ := (SSet.π₀.mk_eq_mk_iff y₁ y₂).1 h
  have hIff : ∀ {a b : Y _⦋0⦌}, Relation.EqvGen SSet.π₀Rel a b →
      ((∃ x : X _⦋0⦌, p.app (op ⦋0⦌) x = a) ↔ (∃ x : X _⦋0⦌, p.app (op ⦋0⦌) x = b)) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | rel a b hab =>
      obtain ⟨e⟩ := hab
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨x', hx'⟩ := exists_vertex_lift_of_edge_endpoint p e (0 : Fin 2) x
          (hx.trans e.src_eq.symm)
        exact ⟨x', hx'.trans e.tgt_eq⟩
      · rintro ⟨x, hx⟩
        obtain ⟨x', hx'⟩ := exists_vertex_lift_of_edge_endpoint p e (1 : Fin 2) x
          (hx.trans e.tgt_eq.symm)
        exact ⟨x', hx'.trans e.src_eq⟩
  exact (hIff hEqv).1 ⟨u, hu⟩

/-- Any `(-1)`-truncated map of Kan complexes `g : X ⟶ Y` that is surjective on `π₀` is
`(-2)`-truncated (and hence a simplicial homotopy equivalence). -/
theorem isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] {g : X ⟶ Y}
    (hMono : IsTruncatedKanMap (-1) g) (hSurj : Function.Surjective (SSet.mapπ₀ g)) :
    IsTruncatedKanMap (-2) g := by
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty g
  let : R.obj.KanComplex := R.kanComplex_obj
  rw [isTruncatedKanMap_iff_exists]
  refine ⟨R, fun y ↦ ?_⟩
  have hNeg1 : IsHomotopyTruncated (-1) (pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) :=
    hMono R y
  let F := pullback R.p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  let : F.KanComplex := kanComplex_fiber_of_fibration R.p y
  have hNonempty : Nonempty (F _⦋0⦌) := by
    obtain ⟨cx, hcx⟩ := hSurj (SSet.π₀.mk y)
    induction cx with
    | mk x =>
      have hSame : SSet.π₀.mk (R.p.app (op ⦋0⦌) (R.i.app (op ⦋0⦌) x)) = SSet.π₀.mk y := by
        have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app R.fac (op ⦋0⦌)) x
        exact (congrArg SSet.π₀.mk hFac).trans hcx
      obtain ⟨x', hx'⟩ := exists_vertex_lift_of_piZero_eq R.p hSame (R.i.app (op ⦋0⦌) x) rfl
      let ptF : (Δ[0] : SSet.{u}) ⟶ F :=
        pullback.lift (SSet.const x') (𝟙 (Δ[0] : SSet.{u})) (by
          rw [Category.id_comp, SSet.const_comp, hx'])
      exact ⟨SSet.yonedaEquiv ptF⟩
  rcases isHomotopyTruncated_neg_one_iff.1 hNeg1 with hEmpty | hContr
  · exact ((nonempty_isInitial_iff_isEmpty.1 hEmpty).false hNonempty.some).elim
  · exact isHomotopyTruncated_neg_two_iff.2 hContr

/-! ### Section 5: Overcategory edges, colimit criterion, and HTT Corollary 7.2.1.15 -/

private theorem tensorHomOf_δ_id (k : Fin 2) :
    AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (Fin.castSucc k) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  fin_cases k <;> fin_cases i <;> rfl

private theorem overcategoryVertex_ofEq {C : SSet.{u}} {a a' d : C _⦋0⦌}
    (f : SSet.Edge a d) (ha : a = a') :
    overcategoryVertex (f.ofEq ha rfl) = overcategoryVertex f := by
  subst ha
  rfl

/-- A 2-simplex `CompStruct h g f` in `C` produces an edge `overcategoryVertex f → overcategoryVertex g`
in `C_{/d}`. -/
private theorem nonempty_overcategory_edge_of_compStruct {C : SSet.{u}}
    {a b d : C _⦋0⦌} {h : SSet.Edge a b} {g : SSet.Edge b d} {f : SSet.Edge a d}
    (c : SSet.Edge.CompStruct h g f) :
    Nonempty (SSet.Edge (overcategoryVertex f) (overcategoryVertex g)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let j := simplicialJoinStdIso.{u} 1 0
  let q : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    j.hom ≫ SSet.yonedaEquiv.symm c.simplex
  have hInr : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ q = p := by
    dsimp only [q, j]
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    have hLast : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) =
        AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
    rw [← hLast, op_comp, CategoryTheory.Functor.map_comp]
    change C.δ 0 (C.δ 0 c.simplex) = d
    rw [c.d₀, g.tgt_eq]
  let u : (simplicialOvercategory p) _⦋1⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨q, hInr⟩)
  have hFace (k : Fin 2) (m : SSet.Edge (C.δ 1 (C.δ (Fin.castSucc k) c.simplex)) d)
      (hm : C.δ (Fin.castSucc k) c.simplex = m.edge) :
      (simplicialOvercategory p).δ k u = overcategoryVertex m := by
    apply (simplicialOvercategoryVertexEquiv p).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val]
    have hδ : SSet.yonedaEquiv.symm ((simplicialOvercategory p).δ k u) =
        stdSimplex.δ k ≫ (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨q, hInr⟩ := by
      apply SSet.yonedaEquiv.injective
      dsimp only [u]
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hδ, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    dsimp only [q, j]
    rw [← Category.assoc]
    have hComm :
        simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso.{u} 1 0).hom =
        (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ (Fin.castSucc k) := by
      have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ k) (𝟙 ⦋0⦌)
      rw [tensorHomOf_δ_id k, CategoryTheory.Functor.map_id] at hStd
      exact hStd
    rw [hComm, Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hm
  have hSrc : (simplicialOvercategory p).δ 1 u = overcategoryVertex f := by
    have hSrcEq : a = C.δ 1 (C.δ (Fin.castSucc (1 : Fin 2)) c.simplex) := by
      change a = C.δ 1 (C.δ (1 : Fin 3) c.simplex)
      rw [c.d₁, f.src_eq]
    have h1 := hFace 1 (f.ofEq hSrcEq rfl) c.d₁
    exact h1.trans (overcategoryVertex_ofEq f hSrcEq)
  have hTgt : (simplicialOvercategory p).δ 0 u = overcategoryVertex g := by
    have hTgtEq : b = C.δ 1 (C.δ (Fin.castSucc (0 : Fin 2)) c.simplex) := by
      change b = C.δ 1 (C.δ (0 : Fin 3) c.simplex)
      rw [c.d₀, g.src_eq]
    have h0 := hFace 0 (g.ofEq hTgtEq rfl) c.d₀
    exact h0.trans (overcategoryVertex_ofEq g hTgtEq)
  exact ⟨SSet.Edge.mk u hSrc hTgt⟩

/-- An edge `overcategoryVertex f → overcategoryVertex g` in `C_{/d}` projects to a 2-simplex
`CompStruct h g f` in `C`. -/
private theorem exists_compStruct_of_overcategory_edge {C : SSet.{u}}
    {a b d : C _⦋0⦌} {f : SSet.Edge a d} {g : SSet.Edge b d}
    (u : SSet.Edge (overcategoryVertex f) (overcategoryVertex g)) :
    ∃ h : SSet.Edge a b, Nonempty (SSet.Edge.CompStruct h g f) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let q := (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm u.edge)).val
  let σ : C _⦋2⦌ := SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 1 0).inv ≫ q)
  have hFace (k : Fin 2) :
      C.δ (Fin.castSucc k) σ =
        SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
          (simplicialOvercategoryVertexEquiv p ((simplicialOvercategory p).δ k u.edge)).val) := by
    dsimp only [σ]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hComm :
        stdSimplex.δ (Fin.castSucc k) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hStd := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ k) (𝟙 ⦋0⦌)
      rw [tensorHomOf_δ_id k, CategoryTheory.Functor.map_id] at hStd
      change stdSimplex.map (SimplexCategory.δ (Fin.castSucc k)) =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ k) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso.{u} (0 + 1) 0).hom
      rw [hStd, Iso.inv_hom_id_assoc]
    rw [hComm, Category.assoc]
    congr 2
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    have hδ : SSet.yonedaEquiv.symm ((simplicialOvercategory p).δ k u.edge) =
        stdSimplex.δ k ≫ SSet.yonedaEquiv.symm u.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [hδ, simplicialOvercategoryHomEquiv_naturality]
  have hd1 : C.δ 1 σ = f.edge := by
    have h := hFace 1
    change C.δ (1 : Fin 3) σ = _ at h
    rw [u.src_eq, simplicialOvercategoryVertexEquiv_overcategoryVertex] at h
    rw [h, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hd0 : C.δ 0 σ = g.edge := by
    have h := hFace 0
    change C.δ (0 : Fin 3) σ = _ at h
    rw [u.tgt_eq, simplicialOvercategoryVertexEquiv_overcategoryVertex] at h
    rw [h, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  let h : SSet.Edge a b := SSet.Edge.mk (C.δ 2 σ)
    (by
      have hSimp : (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) =
          (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      change (C.map (SimplexCategory.δ (2 : Fin 3)).op ≫
        C.map (SimplexCategory.δ (1 : Fin 2)).op) σ = a
      rw [← C.map_comp, ← op_comp, hSimp, op_comp, C.map_comp]
      change C.δ 1 (C.δ 1 σ) = a
      rw [hd1, f.src_eq])
    (by
      have hSimp : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) =
          (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      change (C.map (SimplexCategory.δ (2 : Fin 3)).op ≫
        C.map (SimplexCategory.δ (0 : Fin 2)).op) σ = b
      rw [← C.map_comp, ← op_comp, hSimp, op_comp, C.map_comp]
      change C.δ 1 (C.δ 0 σ) = b
      rw [hd0, g.src_eq])
  exact ⟨h, ⟨⟨σ, rfl, hd0, hd1⟩⟩⟩

private theorem isIso_homMk_of_edge_eq_local {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    (e : SSet.Edge a b) (e' : SSet.Edge a' b') (h : e.edge = e'.edge)
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk e') := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst ha; subst hb
  have heq : e = e' := SSet.Edge.ext h
  exact heq ▸ he

/-- If `Ψ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` has inner cone `ψ₀` a colimit diagram and apex edge `apexEdge Ψ` an
equivalence edge, then its outer cone `ψ₁` is also a colimit diagram. -/
private theorem isColimitDiagram_outer_of_isEquivalenceEdge_apexEdge {K C : SSet.{u}}
    [C.Quasicategory]
    {Ψ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (h₀ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ))
    (hEq : IsEquivalenceEdge (CechTruncation.apexEdge Ψ)) :
    IsColimitDiagram
      (simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ) := by
  let a : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
      simplicialJoin K (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinAssociator K (Δ[0] : SSet.{u}) Δ[0]
  have a₁ : simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ a.hom =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator K Δ[0] Δ[0]
  have a₂ : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator K Δ[0] Δ[0]
  have a₃ : simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinInr K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K Δ[0] Δ[0]
  let ψ₀ := simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ
  let ψ₁ := simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ
  let d := simplicialJoinInl K Δ[0] ≫ ψ₀
  have hd₁ : simplicialJoinInl K Δ[0] ≫ ψ₁ = d := by
    dsimp only [ψ₁, d, ψ₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  let Θ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫ a.inv ≫ Ψ
  have hinl : simplicialJoinInl K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫ a.inv =
      simplicialJoinInl K Δ[0] ≫ simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] := by
    rw [Iso.comp_inv_eq, Category.assoc, a₁, simplicialJoinInl_naturality, Category.id_comp]
  have hΘl : simplicialJoinInl K Δ[1] ≫ Θ = d := by
    dsimp only [Θ, d, ψ₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc, hinl,
      Category.assoc]
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    have hInl := LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl.{u} 0 0
    change stdSimplex.δ (1 : Fin 2) =
      LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom
    rw [hInl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    have hInr := LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 0
    change stdSimplex.δ (0 : Fin 2) =
      LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom
    rw [hInr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
  have hΘ₀ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Θ = ψ₀ := by
    dsimp only [Θ, ψ₀]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, hδ1, ← a₁,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hΘ₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Θ = ψ₁ := by
    dsimp only [Θ, ψ₁]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, hδ0, ← a₂,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hΘr : simplicialJoinInr K Δ[1] ≫ Θ = CechTruncation.apexEdge Ψ := by
    dsimp only [Θ, CechTruncation.apexEdge]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← a₃, Category.assoc,
      Iso.hom_inv_id_assoc]
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let θ := (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨Θ, hΘl⟩
  let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨ψ₀, rfl⟩
  let c₁ := (simplicialUndercategoryVertexEquiv d).symm ⟨ψ₁, hd₁⟩
  have hend (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d)
      (hi : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ Θ = f) :
      (simplicialUndercategory d).δ i (SSet.yonedaEquiv θ) =
        (simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv d Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hi
  let eθ : SSet.Edge c₀ c₁ := SSet.Edge.mk (SSet.yonedaEquiv θ)
    (hend 1 ψ₀ rfl hΘ₀) (hend 0 ψ₁ hd₁ hΘ₁)
  have hProjEdge : (eθ.map (simplicialUndercategoryProjection d)).edge =
      SSet.yonedaEquiv (CechTruncation.apexEdge Ψ) := by
    change (simplicialUndercategoryProjection d).app (op ⦋1⦌) (SSet.yonedaEquiv θ) = _
    rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact congrArg SSet.yonedaEquiv hΘr
  have hIsoProj : IsIso (SSet.HomotopyCategory.homMk
      (eθ.map (simplicialUndercategoryProjection d))) :=
    isIso_homMk_of_edge_eq_local
      (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Ψ)))
      (eθ.map (simplicialUndercategoryProjection d)) hProjEdge.symm hEq
  have hIsoθ : IsIso (SSet.HomotopyCategory.homMk eθ) :=
    isIso_homMk_of_isLeftFibration (simplicialUndercategoryProjection d)
      (isLeftFibration_simplicialUndercategoryProjection d) eθ hIsoProj
  have hIsoObj : HomotopyCategory.mk c₀ ≅ HomotopyCategory.mk c₁ :=
    asIso (SSet.HomotopyCategory.homMk eθ)
  have hInit0 : IsInitial (simplicialUndercategory d) c₀ := by
    have hc0Val : (simplicialUndercategoryVertexEquiv d c₀).val = ψ₀ :=
      congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply _)
    exact (isInfinityColimit_iff_isColimitDiagram d c₀).2 (hc0Val.symm ▸ h₀)
  have hInit1 : IsInitial (simplicialUndercategory d) c₁ :=
    (SimplicialMap.isHInitial_iff_isInitial c₁).1
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso hIsoObj).1
        ((SimplicialMap.isHInitial_iff_isInitial c₀).2 hInit0))
  have hc1Val : (simplicialUndercategoryVertexEquiv d c₁).val = ψ₁ :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply _)
  have hCol1 := (isInfinityColimit_iff_isColimitDiagram d c₁).1 hInit1
  rwa [hc1Val] at hCol1

private theorem isTruncatedMorphism_ofEq {C : SSet.{u}} [C.Quasicategory] (n : ℤ)
    {a b a' b' : C _⦋0⦌} (e : SSet.Edge a b) (ha : a = a') (hb : b = b')
    (he : IsTruncatedMorphism n e) :
    IsTruncatedMorphism n (e.ofEq ha hb) := by
  subst ha; subst hb
  exact he

/-- **HTT Corollary 7.2.1.15.** A map `f : X ⟶ Y` of Kan complexes is an effective epimorphism in
the ∞-category of spaces `spaces.{u}` if and only if the induced map `SSet.mapπ₀ f : SSet.π₀ X →
SSet.π₀ Y` on connected components is surjective. -/
theorem isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    IsEffectiveEpimorphism (spacesEdge f) ↔ Function.Surjective (SSet.mapπ₀ f) := by
  let x : spaces.{u} _⦋0⦌ := spaces.ofKan (KanCat.of X)
  let y : spaces.{u} _⦋0⦌ := spaces.ofKan (KanCat.of Y)
  let e : SSet.Edge x y := spacesEdge f
  obtain ⟨W, hW⟩ := exists_isCechNerveOf_spaces e
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
  obtain ⟨ψ, hψBase, hψColim⟩ := exists_colimitDiagram_spaces W.forget
  have hOutBase :
      simplicialJoinInl (simplexCategoryNerve.{u + 1}).op Δ[0] ≫
        augmentedSimplicialObjectConeEquiv spaces.{u} W =
      simplicialJoinInl (simplexCategoryNerve.{u + 1}).op Δ[0] ≫ ψ := by
    have hψBase' : simplicialJoinInl (simplexCategoryNerve.{u + 1}).op Δ[0] ≫ ψ = W.forget :=
      hψBase
    rw [hψBase']
    exact augmentedSimplicialObjectConeEquiv_inl W
  obtain ⟨Φ₀, hΦIn, hΦOut₀⟩ :=
    CechTruncation.exists_of_isColimitDiagram hψColim
      (augmentedSimplicialObjectConeEquiv spaces.{u} W) hOutBase
  let Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u + 1}).op (Δ[0] : SSet.{u + 1}))
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := Φ₀
  have hΦOut :
      simplicialJoinBifunctor.map (simplicialJoinInl (simplexCategoryNerve.{u + 1}).op Δ[0] ×ₘ
        𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv spaces.{u} W := hΦOut₀
  have hΦColim : IsColimitDiagram
      (simplicialJoinInl (simplicialJoin (simplexCategoryNerve.{u + 1}).op Δ[0]) Δ[0] ≫ Φ) :=
    hΦIn.symm ▸ hψColim
  have hUnivSimp : HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 1}).op spaces.{u} :=
    spaces_hasSmallUniversalColimits_original (simplexCategoryNerve.{u + 1}).op
  have hColimSimp : ∀ d : (simplexCategoryNerve.{u + 1}).op ⟶ spaces.{u},
      ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hqBase, hqCol⟩ := exists_colimitDiagram_spaces d
    let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩
    have hcVal : (simplicialUndercategoryVertexEquiv d c).val = q :=
      congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply _)
    exact ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 (hcVal.symm ▸ hqCol)⟩
  obtain ⟨hApexTrunc, hApexUniv⟩ :=
    CechTruncation.isTruncation_of_isCechNerveOf hUnivSimp hColimSimp hW hΦColim hΦOut
  obtain ⟨hyEq, hBase0⟩ :=
    CechTruncation.base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW hΦOut
  have hEffIff : IsEffectiveEpimorphism e ↔
      IsEquivalenceEdge (CechTruncation.apexEdge Φ) := by
    rw [hW.isEffectiveEpimorphism_iff, isSimplicialResolution_iff_isGeometricRealization]
    constructor
    · intro hRes
      have hOutCol : IsColimitDiagram
          (simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Φ) := by
        rw [hΦOut]
        exact hRes.2
      exact CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram hΦColim hOutCol
    · intro hEq
      have hOutCol := isColimitDiagram_outer_of_isEquivalenceEdge_apexEdge hΦColim hEq
      rw [hΦOut] at hOutCol
      exact ⟨rfl, hOutCol⟩
  rw [hEffIff]
  let p₀ : SSet.Edge (spaces.{u}.δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
      (CechTruncation.target Φ) := CechTruncation.apexEdgeToTarget Φ
  constructor
  · intro hEq
    let S : Set (SSet.π₀ Y) := Set.range (SSet.mapπ₀ f)
    let YS : SSet.{u} := componentSubcomplex Y S
    let ι : YS ⟶ Y := (componentSubcomplex Y S).ι
    obtain ⟨f', hfFac⟩ := (factors_componentSubcomplex_iff (· ∈ S) f).2 fun v ↦
      ⟨SSet.π₀.mk v, SSet.mapπ₀_mk f v⟩
    let q : SSet.Edge (spaces.ofKan (KanCat.of YS)) (CechTruncation.target Φ) :=
      (spacesEdge ι).ofEq rfl hyEq
    have hqTrunc : IsTruncatedObject (-1) (overcategoryVertex q) := by
      rw [← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
      exact isTruncatedMorphism_ofEq (-1) (spacesEdge ι) rfl hyEq
        ((isTruncatedMorphism_spacesEdge_iff (-1) ι).2
          (isTruncatedKanMap_neg_one_componentSubcomplex_ι Y S))
    have hComp : Nonempty (SSet.Edge.CompStruct (spacesEdge f') q (e.ofEq rfl hyEq)) := by
      let f'K : KanCat.of X ⟶ KanCat.of YS := ObjectProperty.homMk f'
      let ιK : KanCat.of YS ⟶ KanCat.of Y := ObjectProperty.homMk ι
      let fK : KanCat.of X ⟶ KanCat.of Y := ObjectProperty.homMk f
      have hFacK : f'K ≫ ιK = fK := InducedCategory.hom_ext hfFac
      obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f'K ιK fK).2 hFacK
      let d := c.map (ordinaryToSimplicialNerve KanCat.{u})
      have hd2 : (spaces.{u}).δ 2 d.simplex = (spacesEdge f').edge := by
        rw [d.d₂, spacesEdge_eq_spacesEdgeOfHom]; rfl
      have hd0 : (spaces.{u}).δ 0 d.simplex = q.edge := by
        rw [d.d₀, show q.edge = (spacesEdge ι).edge from rfl, spacesEdge_eq_spacesEdgeOfHom]; rfl
      have hd1 : (spaces.{u}).δ 1 d.simplex = (e.ofEq rfl hyEq).edge := by
        rw [d.d₁, show (e.ofEq rfl hyEq).edge = (spacesEdge f).edge from rfl,
          spacesEdge_eq_spacesEdgeOfHom]; rfl
      exact ⟨⟨d.simplex, hd2, hd0, hd1⟩⟩
    obtain ⟨cComp⟩ := hComp
    have hBaseToQ : Nonempty (SSet.Edge (CechTruncation.base Φ (CechTruncation.degreeVertex 0))
        (overcategoryVertex q)) := by
      rw [hBase0]
      exact nonempty_overcategory_edge_of_compStruct cComp
    obtain ⟨uApex⟩ := (hApexUniv hqTrunc).2 hBaseToQ
    rw [CechTruncation.apex_eq_overcategoryVertex] at uApex
    obtain ⟨hApex, ⟨cApex⟩⟩ := exists_compStruct_of_overcategory_edge uApex
    have hPiApex (v) := (congrFun (mapπ₀_spacesHom_comp cApex) v).symm.trans
      (SSet.mapπ₀_comp_apply _ _ v)
    have hIsoP₀ : IsIso (HomotopyCategory.homMk p₀) :=
      isIso_homMk_of_edge_eq_local
        (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) p₀ rfl hEq
    have hBijective : Function.Bijective (SSet.mapπ₀ (spacesHom p₀).hom) := by
      have h := (isIso_iff_bijective _).1
        (CategoryTheory.Functor.map_isIso spacesπ₀ (HomotopyCategory.homMk p₀))
      rwa [show ⇑(spacesπ₀.map (HomotopyCategory.homMk p₀)) = SSet.mapπ₀ (spacesHom p₀).hom from
        funext (spacesπ₀_map_homMk p₀)] at h
    intro z
    have hMapQ : ∃ w : SSet.π₀ YS, SSet.mapπ₀ ι w = z := by
      have hGen : ∀ (t : spaces.{u} _⦋0⦌) (ht : y = t)
          (p' : SSet.Edge (spaces.{u}.δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) t)
          (hA' : SSet.Edge (spaces.{u}.δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
            (spaces.ofKan (KanCat.of YS))),
          Function.Bijective (SSet.mapπ₀ (spacesHom p').hom) →
          SSet.mapπ₀ (spacesHom p').hom =
            SSet.mapπ₀ (spacesHom ((spacesEdge ι).ofEq rfl ht)).hom ∘
              SSet.mapπ₀ (spacesHom hA').hom →
          ∃ w : SSet.π₀ YS, SSet.mapπ₀ ι w = z := by
        rintro _ rfl p' hA' hBij hPi
        obtain ⟨v, hv⟩ := hBij.2 z
        refine ⟨SSet.mapπ₀ (spacesHom hA').hom v, ?_⟩
        have hEqQ : (spacesHom ((spacesEdge ι).ofEq rfl rfl)).hom = ι :=
          congrArg (·.hom) (spacesHom_spacesEdge ι)
        rw [← hEqQ]
        exact (congrFun hPi.symm v).trans hv
      exact hGen (CechTruncation.target Φ) hyEq p₀ hApex hBijective (funext hPiApex)
    exact (componentSubcomplex_mem_range_mapπ₀_iff (· ∈ S) z).1 hMapQ
  · intro hSurj
    obtain ⟨uBase⟩ := CechTruncation.nonempty_edge_base_apex Φ (CechTruncation.degreeVertex 0)
    rw [hBase0, CechTruncation.apex_eq_overcategoryVertex] at uBase
    obtain ⟨hBase, ⟨cBase⟩⟩ := exists_compStruct_of_overcategory_edge uBase
    have hPiBase (v) := (congrFun (mapπ₀_spacesHom_comp cBase) v).symm.trans
      (SSet.mapπ₀_comp_apply _ _ v)
    have hSurjP₀ : Function.Surjective (SSet.mapπ₀ (spacesHom p₀).hom) := by
      have hSurjE : Function.Surjective (SSet.mapπ₀ (spacesHom (e.ofEq rfl hyEq)).hom) := by
        have hGen : ∀ (t : spaces.{u} _⦋0⦌) (ht : y = t),
            Function.Surjective (SSet.mapπ₀ (spacesHom (e.ofEq rfl ht)).hom) := by
          rintro _ rfl
          change Function.Surjective (SSet.mapπ₀ (spacesHom (spacesEdge f)).hom)
          rwa [spacesHom_spacesEdge]
        exact hGen (CechTruncation.target Φ) hyEq
      intro z
      obtain ⟨w, hw⟩ := hSurjE z
      refine ⟨SSet.mapπ₀ (spacesHom hBase).hom w, ?_⟩
      exact (hPiBase w).symm.trans hw
    let V : KanCat.{u} :=
      spaces.vertexEquiv (spaces.{u}.δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
    let : V.obj.KanComplex := V.property
    let T : KanCat.{u} := spaces.vertexEquiv (CechTruncation.target Φ)
    let : T.obj.KanComplex := T.property
    let g : V.obj ⟶ T.obj := (spacesHom p₀).hom
    have hp₀Eq : spacesEdge (X := V.obj) (Y := T.obj) g =
        p₀.ofEq (spaces.ofKan_vertexEquiv _).symm (spaces.ofKan_vertexEquiv _).symm :=
      spacesEdge_spacesHom_ofEq p₀
    have hMonoP₀ : IsTruncatedMorphism (-1) p₀ := by
      rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
        ← CechTruncation.apex_eq_overcategoryVertex]
      exact hApexTrunc
    have hMonoG : IsTruncatedKanMap (-1) g := by
      rw [← isTruncatedMorphism_spacesEdge_iff (-1) g, hp₀Eq]
      exact isTruncatedMorphism_ofEq (-1) p₀
        (spaces.ofKan_vertexEquiv _).symm (spaces.ofKan_vertexEquiv _).symm hMonoP₀
    have hNeg2G : IsTruncatedKanMap (-2) g :=
      isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀ hMonoG hSurjP₀
    have hIsoG : IsIso (HomotopyCategory.homMk (spacesEdge (X := V.obj) (Y := T.obj) g)) :=
      (isTruncatedMorphism_neg_two_iff_isIso (spacesEdge (X := V.obj) (Y := T.obj) g)).1
        ((isTruncatedMorphism_spacesEdge_iff (-2) g).2 hNeg2G)
    rw [hp₀Eq] at hIsoG
    exact isIso_homMk_of_edge_eq_local
      (p₀.ofEq (spaces.ofKan_vertexEquiv _).symm (spaces.ofKan_vertexEquiv _).symm)
      (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) rfl hIsoG

/-- **HTT Corollary 7.2.1.15 (edge formulation).** An arbitrary edge `e : SSet.Edge x y` of
`spaces.{u}` is an effective epimorphism if and only if its underlying map `spacesHom e`
induces a surjection on `π₀`. -/
theorem isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀
    {x y : spaces.{u} _⦋0⦌} (e : SSet.Edge x y) :
    IsEffectiveEpimorphism e ↔ Function.Surjective (SSet.mapπ₀ (spacesHom e).hom) := by
  let X := spaces.vertexEquiv x
  let Y := spaces.vertexEquiv y
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  have hEq : spacesEdge (X := X.obj) (Y := Y.obj) (spacesHom e).hom =
      e.ofEq (spaces.ofKan_vertexEquiv x).symm (spaces.ofKan_vertexEquiv y).symm :=
    spacesEdge_spacesHom_ofEq e
  have hMain := isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀
    (X := X.obj) (Y := Y.obj) (spacesHom e).hom
  rw [hEq] at hMain
  have hTr : ∀ (x' y' : spaces.{u} _⦋0⦌) (hx' : spaces.ofKan X = x')
      (hy' : spaces.ofKan Y = y') (e' : SSet.Edge x' y'),
      IsEffectiveEpimorphism (e'.ofEq hx'.symm hy'.symm) ↔ IsEffectiveEpimorphism e' := by
    rintro _ _ rfl rfl e'
    exact Iff.rfl
  exact (hTr x y (spaces.ofKan_vertexEquiv x) (spaces.ofKan_vertexEquiv y) e).symm.trans hMain

end
end HigherToposTheory
