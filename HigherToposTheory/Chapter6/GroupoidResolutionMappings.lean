module

public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter4.PointwiseKanExtensionAdjunction
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
public import LeanFormalizations.Quasicategories.RightFibrationLocalizedTransport

/-!
# Maps out of generated groupoid resolutions

[HTT Lemma 6.1.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=576)
(April 2017, printed p. 558).
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace GroupoidResolution

open PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (color endpoint inl_color pure_left rightConeApex isFinal_rightConeApex
    quasicategory_simplicialJoin)

set_option backward.isDefEq.respectTransparency false

private abbrev cone (K : SSet.{u}) : SSet.{u} := simplicialJoin K Δ[0]

private def baseVertices (K : SSet.{u}) : ObjectProperty (cone K).HomotopyCategory :=
  fun x ↦ (color K Δ[0]).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x) =
    SSet.stdSimplex.obj₀Equiv.symm 0

private def baseInclusion (K : SSet.{u}) :
    K ⟶ (fullSubcategory (cone K) (baseVertices K) : SSet.{u}) :=
  Subcomplex.lift (simplicialJoinInl K Δ[0]) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ≫
      color K Δ[0]).app (op ⦋0⦌) v = _
    rw [inl_color]
    rfl)

private theorem baseInclusion_ι (K : SSet.{u}) :
    baseInclusion K ≫ (fullSubcategory (cone K) (baseVertices K)).ι =
      simplicialJoinInl K Δ[0] :=
  Subcomplex.lift_ι _ _

private theorem stdSimplexOne_hom_ext_vertices {T : SSet.{u}} {a b : T ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ x : T _⦋0⦌, a.app (op ⦋0⦌) x = b.app (op ⦋0⦌) x) : a = b := by
  ext d x
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  let v := SimplexCategory.const ⦋0⦌ d.unop i
  have hv := h (T.map v.op x)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hv
  have he := congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom 0) hv
  exact he

private theorem baseInclusion_isIso (K : SSet.{u}) : IsIso (baseInclusion K) := by
  let I := fullSubcategory (cone K) (baseVertices K)
  have hc : I.ι ≫ color K Δ[0] = endpoint (I : SSet.{u}) 0 := by
    apply stdSimplexOne_hom_ext_vertices
    intro v
    exact (mem_fullSubcategory_obj_zero _ _).1 v.property
  obtain ⟨r, hr⟩ := pure_left I.ι hc
  have hr' : I.ι = r ≫ simplicialJoinInl K Δ[0] := hr
  let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_inl K Δ[0]
  refine ⟨⟨r, (cancel_mono (simplicialJoinInl K Δ[0])).1 ?_, (cancel_mono I.ι).1 ?_⟩⟩
  · rw [Category.assoc, ← hr', baseInclusion_ι, Category.id_comp]
  · rw [Category.assoc, baseInclusion_ι, ← hr', Category.id_comp]

private theorem coneApexPoint_eq_inr (K : SSet.{u}) :
    SSet.yonedaEquiv.symm (rightConeApex K) = simplicialJoinInr K Δ[0] := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← Category.id_comp (simplicialJoinInr K (Δ[0] : SSet.{u})),
    SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  rw [h]
  rfl

private theorem baseVertices_or_apex (K : SSet.{u}) (x : (cone K) _⦋0⦌) :
    baseVertices K (SSet.HomotopyCategory.mk x) ∨ x = rightConeApex K := by
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) x with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · left
    change (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ≫
      color K Δ[0]).app (op ⦋0⦌) v = _
    rw [inl_color]
    rfl
  · right
    rw [show v = stdSimplex.obj₀Equiv.symm 0 from stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)]
    rfl

private abbrev apexComma (K : SSet.{u}) := commaLink (baseVertices K) (rightConeApex K)

private def coneToApexComma (K : SSet.{u}) : K ⟶ apexComma K := by
  let t := SSet.yonedaEquiv.symm (rightConeApex K)
  have ht : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ 𝟙 (cone K) = t :=
    (Category.comp_id _).trans (coneApexPoint_eq_inr K).symm
  let f : K ⟶ simplicialOvercategory t :=
    (simplicialOvercategoryHomEquiv t K).symm ⟨𝟙 _, ht⟩
  have hf : f ≫ simplicialOvercategoryProjection t = simplicialJoinInl K Δ[0] := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [f]
    rw [Equiv.apply_symm_apply, Category.comp_id]
  exact pullback.lift f (baseInclusion K) (hf.trans (baseInclusion_ι K).symm)

private theorem coneToApexComma_evaluation (K : SSet.{u}) :
    simplicialJoinBifunctor.map (coneToApexComma K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (baseVertices K) (𝟙 (cone K)) (rightConeApex K) = 𝟙 (cone K) := by
  let t : (Δ[0] : SSet.{u}) ⟶ cone K := SSet.yonedaEquiv.symm (rightConeApex K)
  let i := (fullSubcategory (cone K) (baseVertices K)).ι
  change simplicialJoinBifunctor.map (coneToApexComma K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    ((simplicialOvercategoryHomEquiv t (relativeLink i t) (pullback.fst _ _)).val ≫
      𝟙 (cone K)) = 𝟙 (cone K)
  rw [Category.comp_id, ← simplicialOvercategoryHomEquiv_naturality]
  unfold coneToApexComma
  rw [pullback.lift_fst]
  have ht : simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ 𝟙 (cone K) = t :=
    (Category.comp_id _).trans (coneApexPoint_eq_inr K).symm
  exact congrArg Subtype.val ((simplicialOvercategoryHomEquiv t K).apply_symm_apply ⟨𝟙 _, ht⟩)

private theorem isCofinal_coneToApexComma (K : SSet.{u}) :
    IsCofinal (coneToApexComma K) := by
  let t : (Δ[0] : SSet.{u}) ⟶ cone K := SSet.yonedaEquiv.symm (rightConeApex K)
  let i := (fullSubcategory (cone K) (baseVertices K)).ι
  have hp : trivialKanFibrations (simplicialOvercategoryProjection t) := by
    dsimp only [t]
    rw [SSet.yonedaEquiv_symm_zero]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1
      (isFinal_rightConeApex K)
  have hq : trivialKanFibrations (linkProjection i t) :=
    trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hLift : (MorphismProperty.monomorphisms SSet.{u}).rlp (linkProjection i t) := by
    rw [SSet.rlp_monomorphisms]
    exact hq
  apply (isCofinal_comp_iff_of_isCategoricalEquivalence _
    (.of_rlp_monomorphisms hLift)).1
  have hsec : coneToApexComma K ≫ linkProjection i t = baseInclusion K := by
    unfold coneToApexComma
    exact pullback.lift_snd _ _ _
  rw [hsec]
  let : IsIso (baseInclusion K) := baseInclusion_isIso K
  exact isCofinal_of_isIso _

private theorem cone_isPointwise {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (q : cone K ⟶ C) (hq : IsColimitDiagram q) :
    IsPointwiseRelativeLeftKanExtension (baseVertices K)
      ((fullSubcategory (cone K) (baseVertices K)).ι ≫ q)
      (terminal.from C) (terminal.from (cone K)) q := by
  let : (cone K).Quasicategory := quasicategory_simplicialJoin _ _
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  refine ⟨rfl, terminal.hom_ext _ _, fun x ↦ ?_⟩
  rcases baseVertices_or_apex K x with hx | rfl
  · apply isRelativeColimitDiagram_inducedCommaCone_of_included
    have hv : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ :=
      SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_zero _)
    simpa only [vertexAt, hv, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using hx
  · rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    apply (isColimitDiagram_restrict_iff (isCofinal_coneToApexComma K) _).2
    have he : simplicialJoinBifunctor.map (coneToApexComma K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        inducedCommaCone (baseVertices K) q (rightConeApex K) = q := by
      have h := congrArg (· ≫ q) (coneToApexComma_evaluation K)
      simp only [inducedCommaCone, Category.comp_id, Category.id_comp, Category.assoc] at h
      exact h
    exact he.symm ▸ hq

open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open FullInclusionKanExtension (terminalSectionSpaceIso)

private theorem rightMappingSpaceMap_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x y : A _⦋0⦌) :
    rightMappingSpaceMap (f ≫ g) x y =
      rightMappingSpaceMap f x y ≫
        rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have h₁ := rightMappingSpaceMap_homEquiv (f ≫ g) x y (𝟙 _)
  have h₂ := rightMappingSpaceMap_homEquiv f x y (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  rw [h₁]
  change _ = (rightMappingSpaceHomEquiv _ (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
    (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))
    (rightMappingSpaceMap f x y ≫ rightMappingSpaceMap g
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val
  rw [rightMappingSpaceMap_homEquiv, h₂, Category.assoc]

private theorem trivialKanFibrations_rightMappingSpaceMap_of_iso {A B : SSet.{u}} (e : A ≅ B)
    (x y : A _⦋0⦌) : trivialKanFibrations (rightMappingSpaceMap e.hom x y) := by
  let : IsIso (rightMappingSpaceMap e.hom x y) := isIso_rightMappingSpaceMap_of_iso e x y
  exact MorphismProperty.of_isIso _ _

private theorem absolute_restriction {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (x y : B ⟶ C)
    (hx : IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ x)
      (terminal.from C) (terminal.from B) x) :
    trivialKanFibrations (rightMappingSpaceMap ((pre (fullSubcategory B P).ι).app C)
      (functionSpaceVertexEquiv B C x) (functionSpaceVertexEquiv B C y)) := by
  let T := (⊤_ SSet.{u})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let p := terminal.from C
  let g := terminal.from B
  let i := (fullSubcategory B P).ι
  let E := terminalSectionSpaceIso (D := C) g
  let E' := terminalSectionSpaceIso (D := C) (i ≫ g)
  let r := sectionSpaceRestriction i p g
  let s := (pre i).app C
  let a := functionSpaceVertexEquiv B C x
  let b := functionSpaceVertexEquiv B C y
  let a' := E.inv.app (op ⦋0⦌) a
  let b' := E.inv.app (op ⦋0⦌) b
  have ha : E.hom.app (op ⦋0⦌) a' = a := by simp [a']
  have hb : E.hom.app (op ⦋0⦌) b' = b := by simp [b']
  have hA : (strictSectionVertexEquiv p g a').val = x := by
    apply (functionSpaceVertexEquiv B C).injective
    exact (strictSectionVertex_projection p g a').trans ha
  have hRel : IsPointwiseRelativeLeftKanExtension P
      (i ≫ (strictSectionVertexEquiv p g a').val) p g (strictSectionVertexEquiv p g a').val := by
    rwa [hA]
  have h := trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise P p g
    ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance) a' b' hRel
  have hsq : E.hom ≫ s = r ≫ E'.hom := (pullback.lift_fst _ _ _).symm
  have hcomp : trivialKanFibrations (rightMappingSpaceMap (E.hom ≫ s) a' b') := by
    rw [hsq, rightMappingSpaceMap_comp]
    exact trivialKanFibrations.comp_mem _ _ h (trivialKanFibrations_rightMappingSpaceMap_of_iso E' _ _)
  rw [rightMappingSpaceMap_comp] at hcomp
  let : IsIso (rightMappingSpaceMap E.hom a' b') := isIso_rightMappingSpaceMap_of_iso E _ _
  have hS := (trivialKanFibrations.cancel_left_of_respectsIso (rightMappingSpaceMap E.hom a' b') _).1 hcomp
  change trivialKanFibrations (rightMappingSpaceMap s
    (E.hom.app (op ⦋0⦌) a') (E.hom.app (op ⦋0⦌) b')) at hS
  rwa [ha, hb] at hS

private def diagramPreIso {A B : SSet.{u}} (e : A ≅ B) (C : SSet.{u}) :
    (ihom B).obj C ≅ (ihom A).obj C where
  hom := (pre e.hom).app C
  inv := (pre e.inv).app C
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl

private theorem cone_restriction {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    (q w : cone K ⟶ C) (hq : IsColimitDiagram q) :
    trivialKanFibrations (rightMappingSpaceMap ((pre (simplicialJoinInl K Δ[0])).app C)
      (functionSpaceVertexEquiv _ C q) (functionSpaceVertexEquiv _ C w)) := by
  let : (cone K).Quasicategory := quasicategory_simplicialJoin _ _
  let : IsIso (baseInclusion K) := baseInclusion_isIso K
  let E := diagramPreIso (asIso (baseInclusion K)) C
  let i := (fullSubcategory (cone K) (baseVertices K)).ι
  have h : (pre (simplicialJoinInl K Δ[0])).app C = (pre i).app C ≫ E.hom := by
    change _ = (pre i).app C ≫ (pre (baseInclusion K)).app C
    rw [← NatTrans.comp_app, ← pre_map, baseInclusion_ι]
  rw [h, rightMappingSpaceMap_comp]
  exact trivialKanFibrations.comp_mem _ _
    (absolute_restriction (baseVertices K) q w (cone_isPointwise q hq))
    (trivialKanFibrations_rightMappingSpaceMap_of_iso E _ _)

/-- Restriction forgets the original augmentation. -/
def forgetMap (C : SSet.{u}) :
    augmentedSimplicialObjectCategory C ⟶ simplicialObjectCategory C :=
  (pre simplicialObjectAugmentationInclusion).app C

/-- Restriction on the actual mapping space out of a simplicial resolution is
a trivial Kan fibration, with an arbitrary augmented target. -/
theorem trivialKanFibrations_forgetMap {C : SSet.{u}} [C.Quasicategory]
    (q w : AugmentedSimplicialObjectIn C)
    (hq : IsColimitDiagram (augmentedSimplicialObjectConeEquiv C q)) :
    trivialKanFibrations (rightMappingSpaceMap (forgetMap C)
      (functionSpaceVertexEquiv _ C q) (functionSpaceVertexEquiv _ C w)) := by
  let K := (simplexCategoryNerve.{u}).op
  let E := diagramPreIso simplicialObjectAugmentationIso.{u} C
  let r := (pre (simplicialJoinInl K Δ[0])).app C
  have h : forgetMap C = E.hom ≫ r := by
    change (pre simplicialObjectAugmentationInclusion).app C =
      (pre simplicialObjectAugmentationIso.hom).app C ≫ (pre (simplicialJoinInl K Δ[0])).app C
    rw [← NatTrans.comp_app, ← pre_map, simplicialObjectAugmentationIso_inl]
  rw [h, rightMappingSpaceMap_comp]
  refine trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_rightMappingSpaceMap_of_iso E _ _) ?_
  change trivialKanFibrations (rightMappingSpaceMap r
    (((pre simplicialObjectAugmentationIso.hom).app C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ C q))
    (((pre simplicialObjectAugmentationIso.hom).app C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ C w)))
  rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
  let : simplexCategoryNerve.{u}.Quasicategory := by
    unfold simplexCategoryNerve
    infer_instance
  let : K.Quasicategory := quasicategory_op
  rw [augmentedSimplicialObjectConeEquiv_apply] at hq
  exact cone_restriction _ _ hq

open LeanFormalizations.Quasicategories
  (KanHomotopyCategory toKanHomotopyCategory edgeVertexFiberInclusion
    leftAnodyneExtensions_edgeVertexFiberInclusion_initial
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    isIso_toKanHomotopyCategory_map_iff_of_kan hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rightFibrations leftAnodyneExtensions_le_anodyneExtensions
    edgeVertexFiberInclusion_fst edgeVertexFiberInclusion_fst_assoc edgeVertexFiberInclusion_snd)

/-- The right fibration whose vertex fibers are the mapping spaces into the chosen object. -/
abbrev mappingProjection {A : SSet.{u}} (w : A _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ A)

/-- The mapping-space projection is a right fibration. -/
theorem mappingProjection_rightFibrations {A : SSet.{u}} [A.Quasicategory]
    (w : A _⦋0⦌) : rightFibrations (mappingProjection w) :=
  (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)

private theorem isIso_initialMappingFiberInclusion {A : SSet.{u}} [A.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ A) (w : A _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 1)) :=
  isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyneExtensions_edgeVertexFiberInclusion_initial
        (mappingProjection w) (mappingProjection_rightFibrations w) f))

/-- Precomposition by the supplied edge in the homotopy category of spaces.
The two legs are the original inclusions of its terminal and initial
mapping-space fibers into the strict pullback over the edge. -/
@[no_expose] def precomposition {A : SSet.{u}} [A.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ A)
    (w : A _⦋0⦌) :
    toKanHomotopyCategory.obj (pullback (mappingProjection w) (stdSimplex.δ (0 : Fin 2) ≫ f)) ⟶
      toKanHomotopyCategory.obj (pullback (mappingProjection w) (stdSimplex.δ (1 : Fin 2) ≫ f)) :=
  let : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 1)) :=
    isIso_initialMappingFiberInclusion f w
  toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 0) ≫
    inv (toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 1))

private theorem precomposition_initial_inclusion {A : SSet.{u}} [A.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ A) (w : A _⦋0⦌) :
    precomposition f w ≫ toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 1) =
      toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 0) := by
  let : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 1)) :=
    isIso_initialMappingFiberInclusion f w
  simp only [precomposition, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The comparison with canonical right-fibration transport commutes at the
two specified endpoints of the original edge. -/
theorem precomposition_transport_triangle {A : SSet.{u}} [A.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ A) (w : A _⦋0⦌) :
    let p := mappingProjection w
    let hp := mappingProjection_rightFibrations w
    let comparison (i : Fin 2) : KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ i ≫ f) ⟶
        toKanHomotopyCategory.obj (pullback p (stdSimplex.δ i ≫ f)) :=
      KanHomotopyCategory.classOf (LeanFormalizations.Quasicategories.kanReplacementUnit.app _)
    comparison 0 ≫ precomposition f w = KanHomotopyCategory.reverseEdgeTransport p hp f ≫ comparison 1 := by
  let p := mappingProjection w
  let hp := mappingProjection_rightFibrations w
  let j := toKanHomotopyCategory.map (edgeVertexFiberInclusion p f 1)
  let : IsIso j := isIso_initialMappingFiberInclusion f w
  let c (i : Fin 2) : KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ i ≫ f) ⟶
      toKanHomotopyCategory.obj (pullback p (stdSimplex.δ i ≫ f)) :=
    KanHomotopyCategory.classOf (LeanFormalizations.Quasicategories.kanReplacementUnit.app _)
  change c 0 ≫ precomposition f w = KanHomotopyCategory.reverseEdgeTransport p hp f ≫ c 1
  apply (cancel_mono j).1
  have h := KanHomotopyCategory.reverseEdgeTransport_localized_triangle p hp f
  rw [KanHomotopyCategory.localizedEdgeVertexInclusion_eq_map,
    KanHomotopyCategory.localizedEdgeVertexInclusion_eq_map] at h
  rw [Category.assoc, Category.assoc]
  change c 0 ≫ (precomposition f w ≫ _) =
    KanHomotopyCategory.reverseEdgeTransport p hp f ≫ (c 1 ≫ _)
  rw [precomposition_initial_inclusion]
  exact h.symm

/-- Identity precomposition is invertible, as seen on the actual edge
pullback by collapsing the constant edge to its vertex. -/
theorem isIso_precomposition_const {A : SSet.{u}} [A.Quasicategory] (x w : A _⦋0⦌) :
    IsIso (precomposition (SSet.const x : (Δ[1] : SSet.{u}) ⟶ A) w) := by
  let p := mappingProjection w
  let f : (Δ[1] : SSet.{u}) ⟶ A := SSet.const x
  let t : (Δ[0] : SSet.{u}) ⟶ A := SSet.const x
  let d := SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let c : pullback p f ⟶ pullback p t :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ d) (by
      rw [Category.assoc, SSet.comp_const, pullback.condition])
  let e (i : Fin 2) : pullback p (stdSimplex.δ i ≫ f) ≅ pullback p t :=
    pullback.congrHom rfl (SSet.comp_const _ _)
  have h (i : Fin 2) : edgeVertexFiberInclusion p f i ≫ c = (e i).hom := by
    apply pullback.hom_ext
    · simp [e, c, t, f, Category.assoc, SSet.comp_const]
    · simp only [Category.assoc, c, pullback.lift_snd]
      rw [← Category.assoc (edgeVertexFiberInclusion p f i), edgeVertexFiberInclusion_snd,
        Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.δ i ≫ d) (𝟙 _), Category.comp_id]
      simp [e, t, f, SSet.comp_const]
  let j (i : Fin 2) := toKanHomotopyCategory.map (edgeVertexFiberInclusion p f i)
  let c' := toKanHomotopyCategory.map c
  have hIso (i : Fin 2) : IsIso (j i ≫ c') := by
    dsimp only [j, c']
    rw [← CategoryTheory.Functor.map_comp, h]
    infer_instance
  let : IsIso (j 1) := isIso_initialMappingFiberInclusion f w
  let : IsIso c' := (isIso_comp_left_iff (j 1) c').1 (hIso 1)
  let : IsIso (j 0) := (isIso_comp_right_iff (j 0) c').1 (hIso 0)
  change IsIso (j 0 ≫ inv (j 1))
  infer_instance

private def mapOvercategory {A B : SSet.{u}} (F : A ⟶ B) (w : A _⦋0⦌) :
    simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u}) ⟶ A) ⟶
      simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u}) ⟶ B) :=
  simplicialOvercategoryChange _ (𝟙 _) F (by rw [Category.id_comp, SSet.const_comp])

private theorem mapOvercategory_projection {A B : SSet.{u}} (F : A ⟶ B) (w : A _⦋0⦌) :
    mapOvercategory F w ≫ mappingProjection (F.app (op ⦋0⦌) w) =
      mappingProjection w ≫ F :=
  simplicialOvercategoryChange_projection _ _ _ _

private def mapMappingPullback {A B T : SSet.{u}} (F : A ⟶ B) (w : A _⦋0⦌)
    (t : T ⟶ A) (t' : T ⟶ B) (h : t ≫ F = t') :
    pullback (mappingProjection w) t ⟶ pullback (mappingProjection (F.app (op ⦋0⦌) w)) t' :=
  pullback.lift (pullback.fst _ _ ≫ mapOvercategory F w) (pullback.snd _ _) (by
    rw [Category.assoc, mapOvercategory_projection, ← Category.assoc, pullback.condition,
      Category.assoc, h])

private theorem mapMappingPullback_point {A B : SSet.{u}} (F : A ⟶ B) (x w : A _⦋0⦌) :
    mapMappingPullback F w (SSet.const x) (SSet.const (F.app (op ⦋0⦌) x)) (SSet.const_comp x F) =
      rightMappingSpaceMap F x w := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, mapMappingPullback,
    pullback.lift_fst, mapOvercategory, simplicialOvercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  have h := rightMappingSpaceMap_homEquiv F x w (𝟙 _)
  rw [Category.id_comp] at h
  rw [h, rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, Category.id_comp]

private theorem mapMappingPullback_inclusion {A B : SSet.{u}} (F : A ⟶ B) (w : A _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    edgeVertexFiberInclusion (mappingProjection w) f i ≫ mapMappingPullback F w f (f ≫ F) rfl =
      mapMappingPullback F w (stdSimplex.δ i ≫ f) (stdSimplex.δ i ≫ (f ≫ F))
        (Category.assoc _ _ _) ≫ edgeVertexFiberInclusion
          (mappingProjection (F.app (op ⦋0⦌) w)) (f ≫ F) i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, mapMappingPullback, pullback.lift_fst,
      edgeVertexFiberInclusion_fst, edgeVertexFiberInclusion_fst_assoc]
  · simp only [Category.assoc, mapMappingPullback, pullback.lift_snd,
      edgeVertexFiberInclusion_snd, pullback.lift_snd_assoc]

private theorem precomposition_naturality {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) (w : A _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ A) :
    let m (i : Fin 2) := toKanHomotopyCategory.map
      (mapMappingPullback F w (stdSimplex.δ i ≫ f) (stdSimplex.δ i ≫ (f ≫ F))
        (Category.assoc _ _ _))
    precomposition f w ≫ m 1 = m 0 ≫ precomposition (f ≫ F) (F.app (op ⦋0⦌) w) := by
  dsimp only
  let p := mappingProjection w
  let q := mappingProjection (F.app (op ⦋0⦌) w)
  let H := toKanHomotopyCategory.{u}
  let J (i : Fin 2) := H.map (edgeVertexFiberInclusion p f i)
  let J' (i : Fin 2) := H.map (edgeVertexFiberInclusion q (f ≫ F) i)
  let m (i : Fin 2) := H.map
    (mapMappingPullback F w (stdSimplex.δ i ≫ f) (stdSimplex.δ i ≫ (f ≫ F))
      (Category.assoc _ _ _))
  let z := H.map (mapMappingPullback F w f (f ≫ F) rfl)
  have hs (i : Fin 2) : J i ≫ z = m i ≫ J' i := by
    dsimp [J, J', z, m, H, p, q]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, mapMappingPullback_inclusion]
  let : IsIso (J' 1) := isIso_initialMappingFiberInclusion (f ≫ F) _
  change precomposition f w ≫ m 1 = m 0 ≫ precomposition (f ≫ F) _
  apply (cancel_mono (J' 1)).1
  rw [Category.assoc, Category.assoc, ← hs 1, ← Category.assoc, precomposition_initial_inclusion,
    precomposition_initial_inclusion, hs 0]

private theorem mapMappingPullback_isIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) (w : A _⦋0⦌) (t : (Δ[0] : SSet.{u}) ⟶ A) (t' : (Δ[0] : SSet.{u}) ⟶ B)
    (h : t ≫ F = t')
    (ht : trivialKanFibrations (rightMappingSpaceMap F (SSet.yonedaEquiv t) w)) :
    IsIso (toKanHomotopyCategory.map (mapMappingPullback F w t t' h)) := by
  obtain ⟨x, rfl⟩ : ∃ x : A _⦋0⦌, SSet.const x = t := by
    refine ⟨SSet.yonedaEquiv t, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_const]
  have hx' : t' = SSet.const (F.app (op ⦋0⦌) x) := h.symm.trans (SSet.const_comp _ _)
  cases hx'
  rw [mapMappingPullback_point]
  rw [SSet.yonedaEquiv_const] at ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  let : (rightMappingSpace x w).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let : (rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) w)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht)

private theorem precomposition_isIso_iff_of_restriction {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B) (w : A _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ A)
    (h : ∀ i : Fin 2, trivialKanFibrations
      (rightMappingSpaceMap F (SSet.yonedaEquiv (stdSimplex.δ i ≫ f)) w)) :
    IsIso (precomposition f w) ↔
      IsIso (precomposition (f ≫ F) (F.app (op ⦋0⦌) w)) := by
  let m (i : Fin 2) := toKanHomotopyCategory.map
    (mapMappingPullback F w (stdSimplex.δ i ≫ f) (stdSimplex.δ i ≫ (f ≫ F))
      (Category.assoc _ _ _))
  let : IsIso (m 0) := mapMappingPullback_isIso F w _ _ _ (h 0)
  let : IsIso (m 1) := mapMappingPullback_isIso F w _ _ _ (h 1)
  have q := precomposition_naturality F w f
  change precomposition f w ≫ m 1 = m 0 ≫ _ at q
  rw [← isIso_comp_right_iff (precomposition f w) (m 1), q, isIso_comp_left_iff]

/-- An augmented simplicial object whose actual augmentation cone is a colimit. -/
def IsResolution {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) : Prop :=
  IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V)

/-- A resolution whose underlying simplicial object is a groupoid. -/
def IsGroupoidResolution {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) : Prop :=
  IsResolution V ∧ IsGroupoidObject V.forget


/-- The full subcategory of augmented simplicial objects selected by the
colimit condition on their original cones. -/
def resolutionObjects (C : SSet.{u}) : ObjectProperty (augmentedSimplicialObjectCategory C).HomotopyCategory :=
  fun x ↦ IsResolution ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex C).symm
    (SSet.HomotopyCategory.objEquiv x))

instance quasicategory_resolutionCategory (C : SSet.{u}) [C.Quasicategory] :
    (fullSubcategory _ (resolutionObjects C) : SSet.{u}).Quasicategory :=
  fullSubcategory_quasicategory (resolutionObjects C)

/-- The subcategory inclusion preserves precomposition in the source
universal property, since all its right mapping-space maps are isomorphisms. -/
theorem precomposition_isIso_iff_in_resolutionCategory {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ fullSubcategory _ (resolutionObjects C))
    (w : (fullSubcategory _ (resolutionObjects C) : SSet.{u}) _⦋0⦌) :
    let i := (fullSubcategory _ (resolutionObjects C)).ι
    IsIso (precomposition f w) ↔ IsIso (precomposition (f ≫ i) (i.app (op ⦋0⦌) w)) := by
  dsimp only
  apply precomposition_isIso_iff_of_restriction
  intro k
  let i := (fullSubcategory _ (resolutionObjects C)).ι
  let x := SSet.yonedaEquiv (stdSimplex.δ k ≫ f)
  let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap i x w) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι (resolutionObjects C) x w
  exact (trivialKanFibrations.arrow_mk_iso_iff (rightMappingSpaceMapArrowIso i x w)).2
    (MorphismProperty.of_isIso _ _)

/-- Evaluate the original natural transformation at the indicated coface.
The coface zero evaluates at the target, and the coface one at the source. -/
def endpointDiagram {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C) (i : Fin 2) :
    AugmentedSimplicialObjectIn C :=
  (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C).symm
    (SSet.yonedaEquiv (stdSimplex.δ i ≫ f))

/-- The supplied natural transformation exhibits a generated groupoid
resolution if its target is a groupoid resolution and precomposition is an
equivalence into every groupoid resolution. -/
structure ExhibitsGroupoidResolution {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C) : Prop where
  source : IsResolution (endpointDiagram f 1)
  target : IsGroupoidResolution (endpointDiagram f 0)
  universal : ∀ W : AugmentedSimplicialObjectIn C, IsGroupoidResolution W →
    IsIso (precomposition f (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C W))

/-- Existence of colimits of simplicial objects, expressed using the
original augmented index and its ordinary restriction. Presentability supplies
this colimit existence condition in the statement of HTT Lemma 6.1.4.5. -/
def HasSimplicialRealizations (C : SSet.{u}) : Prop :=
  ∀ U : SimplicialObjectIn C, ∃ W : AugmentedSimplicialObjectIn C, IsGeometricRealization U W

private theorem endpointDefinition {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C) (i : Fin 2) :
    functionSpaceVertexEquiv augmentedSimplicialObjectIndex C (endpointDiagram f i) =
      SSet.yonedaEquiv (stdSimplex.δ i ≫ f) :=
  Equiv.apply_symm_apply _ _

/-- The comparison for one augmented groupoid object uses a realization
of that object's own ordinary restriction. -/
theorem ExhibitsGroupoidResolution.isIso_precomposition_of_realization
    {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C}
    (hf : ExhibitsGroupoidResolution f)
    (W W' : AugmentedSimplicialObjectIn C) (hW : IsGroupoidObject W.forget)
    (hW' : IsGeometricRealization W.forget W') :
    IsIso (precomposition f (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C W)) := by
  let r := forgetMap C
  have hgroupoid : IsGroupoidResolution W' := by
    refine ⟨hW'.2, ?_⟩
    rw [hW'.1]
    exact hW
  let vertex (J : AugmentedSimplicialObjectIn C) :=
    functionSpaceVertexEquiv augmentedSimplicialObjectIndex C J
  have hsource : ∀ i : Fin 2, IsResolution (endpointDiagram f i) := by
    intro i
    fin_cases i
    · exact hf.target.1
    · exact hf.source
  have hrestrict (J : AugmentedSimplicialObjectIn C) (i : Fin 2) :
      trivialKanFibrations (rightMappingSpaceMap r (SSet.yonedaEquiv (stdSimplex.δ i ≫ f)) (vertex J)) := by
    rw [← endpointDefinition f i]
    exact trivialKanFibrations_forgetMap (endpointDiagram f i) J (hsource i)
  have htarget : r.app (op ⦋0⦌) (vertex W') = r.app (op ⦋0⦌) (vertex W) := by
    change (((pre simplicialObjectAugmentationInclusion).app C).app (op ⦋0⦌))
        (functionSpaceVertexEquiv _ C W') =
      (((pre simplicialObjectAugmentationInclusion).app C).app (op ⦋0⦌))
        (functionSpaceVertexEquiv _ C W)
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
    apply congrArg (functionSpaceVertexEquiv _ C)
    simpa only [AugmentedSimplicialObjectIn.forget_eq] using hW'.1
  have h := (precomposition_isIso_iff_of_restriction r (vertex W') f (hrestrict W')).1
    (hf.universal W' hgroupoid)
  rw [htarget] at h
  exact (precomposition_isIso_iff_of_restriction r (vertex W) f (hrestrict W)).2 h

/-- **HTT Lemma 6.1.4.5.** Precomposition by the supplied map of resolutions
is a homotopy equivalence on mapping spaces into every augmented object
whose original ordinary restriction is a groupoid. -/
theorem ExhibitsGroupoidResolution.isIso_precomposition {C : SSet.{u}} [C.Quasicategory]
    (hC : HasSimplicialRealizations C)
    {f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C}
    (hf : ExhibitsGroupoidResolution f)
    (W : AugmentedSimplicialObjectIn C) (hW : IsGroupoidObject W.forget) :
    IsIso (precomposition f (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C W)) := by
  obtain ⟨W', hW'⟩ := hC W.forget
  exact hf.isIso_precomposition_of_realization W W' hW hW'

end GroupoidResolution

end

end HigherToposTheory
