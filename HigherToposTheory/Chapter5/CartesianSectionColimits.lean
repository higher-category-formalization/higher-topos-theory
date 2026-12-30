module

public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter4.FiberwiseColimitExtensions
public import HigherToposTheory.Chapter4.RelativeSectionFatUndercategory

import HigherToposTheory.Chapter2.FiberInitialSections
import all HigherToposTheory.Chapter2.FiberInitialSections
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.UndercategoryVertexChange
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiberNaturality
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryFiber
import all HigherToposTheory.Chapter4.FiberwiseColimitExtensions
import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Colimits of sections of a Cartesian fibration

[HTT Proposition 5.1.2.2, April 2017, printed pp. 318–319](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=336).
Use the fiberwise fat cones of Proposition 4.2.2.7 on the constant family
of diagram shapes. Compare their literal restrictions to the strict
fibers, then apply initiality in the space of sections and uniqueness
of initial vertices in the cone categories.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open ParametrizedFatUndercategory

noncomputable section

variable {K A B S X : SSet.{u}} (q : X ⟶ S)

private abbrev point := (Δ[0] : SSet.{u})
private abbrev Sections := sectionSpace q (𝟙 S)
private abbrev family (f : A ⟶ Sections q) := (overSectionHomEquiv (Over.mk q) A).symm f

private abbrev atVertex (A : SSet.{u}) (s : point.{u} ⟶ S) : A ⟶ A ⊗ S :=
  lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ s)

private theorem eval_family_fst (f : A ⟶ Sections q) (s : S _⦋0⦌) :
    f ≫ strictFiberSectionEvaluation q s ≫ pullback.fst q (SSet.const s) =
      atVertex A (SSet.const s) ≫ (family q f).left := by
  rw [comp_strictFiberSectionEvaluation_fst]
  change _ = atVertex A (SSet.const s) ≫
    (β_ A S).hom ≫ (sectionSpaceHomEquiv q (𝟙 S) A f).val
  rw [← Category.assoc]
  congr 1

private theorem vertexDiagram_family (f : A ⟶ Sections q) (s : S _⦋0⦌) :
    (constantShapeVertexIso A (SSet.const s)).inv ≫ vertexDiagram (family q f) s =
      f ≫ strictFiberSectionEvaluation q s := by
  apply pullback.hom_ext
  · change _ ≫ ((Over.pullback (SSet.const s : point ⟶ S)).map (family q f)).left ≫
      pullback.fst q (SSet.const s) = (_ ≫ _) ≫ pullback.fst q (SSet.const s)
    rw [Category.assoc, eval_family_fst]
    have h := Over.pullback_map_left (SSet.const s : point ⟶ S) (constantShape A S)
      (k := family q f)
    have hf : ((Over.pullback (SSet.const s : point ⟶ S)).map (family q f)).left ≫
        pullback.fst q (SSet.const s) =
          pullback.fst (constantShape A S).hom (SSet.const s) ≫ (family q f).left :=
      (congrArg (· ≫ pullback.fst q (SSet.const s)) h).trans (pullback.lift_fst _ _ _)
    rw [hf]
    simp only [constantShapeVertexIso, pullback.lift_fst_assoc, atVertex]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

open RelativeFatJoin in
private theorem constantFatJoin_baseChange (K A : SSet.{u}) (s : point.{u} ⟶ S) :
    let L := constantShape K S
    let R := constantShape A S
    let F := Over.pullback s
    (RelativeFatJoin.baseChangeIso L R s).hom.left ≫ pullback.fst (RelativeFatJoin.obj L R).hom s ≫
        (constantFatJoinIso K A S).hom.left =
      (RelativeFatJoin.terminalIso (F.obj L) (F.obj R) stdSimplex.isTerminalObj₀).hom ≫
        fatJoin.map (constantShapeVertexIso K s).hom (constantShapeVertexIso A s).hom ≫
        atVertex (fatJoin K A) s := by
  dsimp only
  have leftLeg := congrArg (·.left) (inl_baseChangeIso (constantShape K S) (constantShape A S) s)
  have rightLeg := congrArg (·.left) (inr_baseChangeIso (constantShape K S) (constantShape A S) s)
  have leftProd := congrArg (·.left) (inl_constantFatJoinIso_hom K A S)
  have rightProd := congrArg (·.left) (inr_constantFatJoinIso_hom K A S)
  have midProd := congrArg (·.left) (middle_constantFatJoinHom K A S)
  simp only [Over.comp_left, inlOver_left, inrOver_left] at leftLeg rightLeg
  simp only [Over.comp_left, inlOver_left, inrOver_left, constantShapeMap_left] at leftProd rightProd
  simp only [Over.comp_left, middleOver_left, constantShapeMap_left,
    cylinderOverToProduct, Over.homMk_left] at midProd
  change middle _ _ ≫ (constantFatJoinIso K A S).hom.left = _ at midProd
  apply CartesianMonoidalCategory.hom_ext
  · apply RelativeFatJoin.hom_ext
    · simp only [Category.assoc, reassoc_of% leftLeg, Over.pullback_map_left,
        pullback.lift_fst_assoc, inlOver_left, reassoc_of% leftProd, whiskerRight_fst,
        inl_terminalIso_assoc, fatJoin.inl_map, atVertex, lift_fst,
        Category.comp_id, constantShapeVertexIso]
    · simp only [Category.assoc, middle_baseChangeIso_assoc, Over.pullback_map_left,
        pullback.lift_fst_assoc, middleOver_left]
      simp only [reassoc_of% midProd, whiskerRight_fst, middle_terminalIso_assoc,
        fatJoin.cylinder_map, atVertex, lift_fst, Category.comp_id]
      suffices h : (cylinderBaseChangeIso (constantShape K S) (constantShape A S) s).hom ≫
          pullback.fst (cylinderOver (constantShape K S) (constantShape A S)).hom s ≫
            (cylinderProductIso K A S).hom ≫ fst ((K ⊗ A) ⊗ Δ[1]) S =
          (pairsTerminalIso ((Over.pullback s).obj (constantShape K S))
            ((Over.pullback s).obj (constantShape A S)) stdSimplex.isTerminalObj₀).hom ▷ Δ[1] ≫
              (((constantShapeVertexIso K s).hom ⊗ₘ (constantShapeVertexIso A s).hom) ▷ Δ[1]) from
        by simpa only [Category.assoc] using congrArg (· ≫ fatJoinCylinder K A) h
      have hcy := cylinderBaseChangeIso_fst (constantShape K S) (constantShape A S) s
      change _ ≫ pullback.fst (cylinderProjection (constantShape K S) (constantShape A S)) s = _ at hcy
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates, constantShapeVertexIso,
            reassoc_of% hcy, pairsTerminalIso, pairsToProduct]
          exact congrArg (fst _ _ ≫ ·) (pairsBaseChangeIso_fst_first_assoc _ _ _ _)
        · simp [cylinderProductIso, swapMiddleIso, pairOverIso, pairCoordinates, constantShapeVertexIso,
            reassoc_of% hcy, pairsTerminalIso, pairsToProduct]
          exact congrArg (fst _ _ ≫ ·) (pairsBaseChangeIso_fst_second_assoc _ _ _ _)
      · simp [cylinderProductIso, swapMiddleIso, reassoc_of% hcy]
    · simp only [Category.assoc, reassoc_of% rightLeg, Over.pullback_map_left,
        pullback.lift_fst_assoc, inrOver_left, reassoc_of% rightProd, whiskerRight_fst,
        inr_terminalIso_assoc, fatJoin.inr_map, atVertex, lift_fst,
        Category.comp_id, constantShapeVertexIso]
  · have w := Over.w (constantFatJoinIso K A S).hom
    change _ ≫ snd (fatJoin K A) S = (RelativeFatJoin.obj _ _).hom at w
    simp only [Category.assoc, w, pullback.condition, atVertex, lift_snd]
    simp only [← Category.assoc _ _ s]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)

set_option maxHeartbeats 500000 in
open RelativeFatJoin in
private theorem restrictExtension_family (f : fatJoin K point ⟶ Sections q)
    (z : (constantShape point S).left _⦋0⦌) :
    let s := (constantShape point S).hom.app (op ⦋0⦌) z
    restrictExtension ((constantFatJoinIso K point S).hom ≫ family q f) z =
      fatJoin.map (constantShapeVertexIso K (SSet.const s)).hom (𝟙 point) ≫
        f ≫ strictFiberSectionEvaluation q s := by
  dsimp only
  let s := (constantShape point S).hom.app (op ⦋0⦌) z
  let t : point ⟶ S := SSet.const s
  let L := constantShape K S
  let R := constantShape point S
  let F := Over.pullback t
  let T := Over.mk (stdSimplex.isTerminalObj₀.from (point : SSet.{u}))
  let e := RelativeFatJoin.terminalIso (F.obj L) T stdSimplex.isTerminalObj₀
  have hpt : (vertexLift z).left ≫ (constantShapeVertexIso point t).hom = 𝟙 point :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply pullback.hom_ext
  · change (e.inv ≫ (mapRight (F.obj L) T (vertexLift z)).left ≫
      (RelativeFatJoin.baseChangeIso L R t).hom.left ≫
      ((Over.pullback t).map ((constantFatJoinIso K point S).hom ≫ family q f)).left) ≫
        pullback.fst (Over.mk q).hom t = _
    have hp := Over.pullback_map_left t (RelativeFatJoin.obj L R)
      (k := (constantFatJoinIso K point S).hom ≫ family q f)
    have hb := constantFatJoin_baseChange K point t
    dsimp only at hb
    have hpFst : ((Over.pullback t).map ((constantFatJoinIso K point S).hom ≫ family q f)).left ≫
        pullback.fst (Over.mk q).hom t =
          pullback.fst (RelativeFatJoin.obj L R).hom t ≫
            ((constantFatJoinIso K point S).hom ≫ family q f).left :=
      (congrArg (· ≫ pullback.fst (Over.mk q).hom t) hp).trans (pullback.lift_fst _ _ _)
    simp only [Category.assoc]
    erw [hpFst]
    simp only [Over.comp_left]
    change (RelativeFatJoin.baseChangeIso L R t).hom.left ≫ pullback.fst (RelativeFatJoin.obj L R).hom t ≫
      (constantFatJoinIso K point S).hom.left = _ at hb
    rw [reassoc_of% hb]
    have hm := mapRight_terminalIso stdSimplex.isTerminalObj₀ (F.obj L) (vertexLift z)
    rw [reassoc_of% hm, e.inv_hom_id_assoc]
    rw [← fatJoin.map_comp_assoc, Category.id_comp, hpt]
    exact congrArg (fatJoin.map (constantShapeVertexIso K t).hom (𝟙 point) ≫ ·)
      (eval_family_fst q f s).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev relativeDiagram (p : K ⟶ Sections q) := family q p

/-- The fat undercategory of the original diagram in the section space
represents sections of its relative fat undercategory. -/
def cartesianSectionFatUndercategoryIso (p : K ⟶ sectionSpace q (𝟙 S)) :
    fatUndercategory p ≅ sectionSpace
      (obj ((overSectionHomEquiv (Over.mk q) K).symm p)).hom (𝟙 S) :=
  relativeSectionFatUndercategoryIso (Over.mk q) p

/-- The section comparison transposes the original extension on every simplicial parameter. -/
theorem cartesianSectionFatUndercategoryIso_family (p : K ⟶ sectionSpace q (𝟙 S))
    (a : A ⟶ fatUndercategory p) :
    extend ((overSectionHomEquiv (Over.mk q) K).symm p)
      ((overSectionHomEquiv _ A).symm (a ≫ (cartesianSectionFatUndercategoryIso q p).hom)) =
      (constantFatJoinIso K A S).hom ≫
        (overSectionHomEquiv (Over.mk q) (fatJoin K A)).symm (fatUndercategoryHomEquiv p A a).val :=
  relativeSectionFatUndercategoryIso_family (Over.mk q) p a

private def pointSection (p : K ⟶ Sections q) (a : point ⟶ fatUndercategory p) :
    Over.mk (𝟙 S) ⟶ obj (relativeDiagram q p) :=
  (Over.homMk (lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)) (lift_snd _ _) :
    Over.mk (𝟙 S) ⟶ constantShape point S) ≫ relativeConeHomEquiv (Over.mk q) p point a

private theorem relativeConeHomEquiv_point (p : K ⟶ Sections q) (a : point ⟶ fatUndercategory p) :
    relativeConeHomEquiv (Over.mk q) p point a =
      (Over.homMk (snd point S) (Category.comp_id _) :
        constantShape point S ⟶ Over.mk (𝟙 S)) ≫ pointSection q p a := by
  apply Over.OverMorphism.ext
  change _ = snd point S ≫ lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) ≫
    (relativeConeHomEquiv (Over.mk q) p point a).left
  have h : snd point S ≫ lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  rw [← Category.assoc, h, Category.id_comp]

private theorem cartesianSectionFatUndercategoryIso_vertex (p : K ⟶ Sections q)
    (a : point ⟶ fatUndercategory p) :
    (cartesianSectionFatUndercategoryIso q p).hom.app (op ⦋0⦌) (SSet.yonedaEquiv a) =
      sectionVertex (obj (relativeDiagram q p)).hom (pointSection q p a).left (Over.w _) := by
  rw [← SSet.yonedaEquiv_comp]
  rw [show a ≫ (cartesianSectionFatUndercategoryIso q p).hom =
      overSectionHomEquiv _ point (relativeConeHomEquiv (Over.mk q) p point a) from
    relativeSectionFatUndercategoryIso_hom_apply (Over.mk q) p a]
  unfold sectionVertex
  congr 1
  change overSectionHomEquiv _ point (relativeConeHomEquiv (Over.mk q) p point a) = _
  apply (sectionSpaceHomEquiv _ _ _).injective
  change (sectionSpaceHomEquiv _ _ _) ((sectionSpaceHomEquiv _ _ _).symm _) =
    (sectionSpaceHomEquiv _ _ _) ((sectionSpaceHomEquiv _ _ _).symm _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Subtype.ext
  change (β_ S point).hom ≫ (relativeConeHomEquiv (Over.mk q) p point a).left =
    fst S point ≫ (pointSection q p a).left
  rw [relativeConeHomEquiv_point]
  change (β_ S point).hom ≫ snd point S ≫ _ = _
  rw [← Category.assoc, braiding_hom_snd]

/-- For an ordinary cone family, the same comparison uses the literal
thin-to-fat join map on its original simplicial parameter. -/
theorem cartesianSectionUndercategoryComparison_family (p : K ⟶ sectionSpace q (𝟙 S))
    (a : A ⟶ simplicialUndercategory p) :
    extend ((overSectionHomEquiv (Over.mk q) K).symm p)
      ((overSectionHomEquiv _ A).symm
        (a ≫ fatUndercategoryComparison p ≫ (cartesianSectionFatUndercategoryIso q p).hom)) =
      (constantFatJoinIso K A S).hom ≫ (overSectionHomEquiv (Over.mk q) (fatJoin K A)).symm
        (fatJoinComparison K A ≫ (simplicialUndercategoryHomEquiv p A a).val) := by
  rw [← Category.assoc, cartesianSectionFatUndercategoryIso_family,
    fatUndercategoryHomEquiv_comparison]

/-- The apex of the original fat cone is the image of its relative section
under the free-endpoint projection. -/
theorem cartesianSectionFatUndercategoryIso_apex (p : K ⟶ sectionSpace q (𝟙 S))
    (a : A ⟶ fatUndercategory p) :
    (overSectionHomEquiv _ A).symm (a ≫ (cartesianSectionFatUndercategoryIso q p).hom) ≫
        projection ((overSectionHomEquiv (Over.mk q) K).symm p) =
      (overSectionHomEquiv (Over.mk q) A).symm (a ≫ fatUndercategoryProjection p) := by
  exact relativeSectionFatUndercategoryIso_apex (Over.mk q) p a

private abbrev fatConeEval (p : K ⟶ Sections q) (a : point ⟶ fatUndercategory p)
    (s : S _⦋0⦌) :=
  SSet.yonedaEquiv (a ≫ fatUndercategoryPostcomp p (strictFiberSectionEvaluation q s))

private theorem relativeConeExtension_iff_fatConeEval (p : K ⟶ Sections q)
    (a : point ⟶ fatUndercategory p) (z : (constantShape point S).left _⦋0⦌) :
    let d := homEquiv (relativeDiagram q p) _ (relativeConeHomEquiv (Over.mk q) p point a)
    let s := (constantShape point S).hom.app (op ⦋0⦌) z
    SimplicialMap.IsHInitial ((fatUndercategorySimplexEquiv (vertexDiagram (relativeDiagram q p) s)
      ⦋0⦌).symm ⟨restrictExtension d.val z,
        fatJoinInl_restrictExtension _ _ d.property z⟩) ↔
      SimplicialMap.IsHInitial (fatConeEval q p a s) := by
  dsimp only
  let s := (constantShape point S).hom.app (op ⦋0⦌) z
  let t : point ⟶ S := SSet.const s
  let d := homEquiv (relativeDiagram q p) _ (relativeConeHomEquiv (Over.mk q) p point a)
  let F := pullback q t
  let eK := constantShapeVertexIso K t
  have hd : eK.hom ≫ (p ≫ strictFiberSectionEvaluation q s) ≫ (Iso.refl F).hom =
      vertexDiagram (relativeDiagram q p) s := by
    rw [Iso.refl_hom, Category.comp_id, ← vertexDiagram_family q p s]
    exact eK.hom_inv_id_assoc _
  let e := fatUndercategoryIsoOfDiagramIso (p ≫ strictFiberSectionEvaluation q s) eK (Iso.refl F) hd
  let c := fatConeEval q p a s
  have hcone : (fatUndercategorySimplexEquiv (vertexDiagram (relativeDiagram q p) s) ⦋0⦌).symm
      ⟨restrictExtension d.val z, fatJoinInl_restrictExtension _ _ d.property z⟩ =
      e.hom.app (op ⦋0⦌) c := by
    apply (fatUndercategorySimplexEquiv (vertexDiagram (relativeDiagram q p) s) ⦋0⦌).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change restrictExtension d.val z =
      (fatUndercategorySimplexEquiv _ ⦋0⦌
        (e.hom.app (op ⦋0⦌) (SSet.yonedaEquiv
          (a ≫ fatUndercategoryPostcomp p (strictFiberSectionEvaluation q s))))).val
    rw [← SSet.yonedaEquiv_comp, ← fatUndercategoryHomEquiv_stdSimplex]
    change restrictExtension d.val z =
      (fatUndercategoryHomEquiv _ point
        ((a ≫ fatUndercategoryPostcomp p (strictFiberSectionEvaluation q s)) ≫
          fatUndercategoryChange _ (constantShapeVertexIso K t).hom (𝟙 F) _)).val
    rw [fatUndercategoryHomEquiv_change, Category.comp_id, fatUndercategoryHomEquiv_postcomp]
    dsimp only [d]
    rw [homEquiv_apply_val, extend_relativeConeHomEquiv]
    exact restrictExtension_family q _ z
  rw [hcone]
  exact SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) c

private theorem forall_constantPoint {P : S _⦋0⦌ → Prop} :
    (∀ z : (constantShape (point : SSet.{u}) S).left _⦋0⦌,
      P ((constantShape (point : SSet.{u}) S).hom.app (op ⦋0⦌) z)) ↔ ∀ s, P s := by
  refine ⟨fun h s ↦ ?_, fun h z ↦ h _⟩
  let j : S ⟶ point ⊗ S := lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)
  have hj := ConcreteCategory.congr_hom (congr_app (lift_snd
    (stdSimplex.isTerminalObj₀.from S) (𝟙 S)) (op ⦋0⦌)) s
  change (constantShape point S).hom.app (op ⦋0⦌) (j.app (op ⦋0⦌) s) = s at hj
  exact hj ▸ h (j.app (op ⦋0⦌) s)

private theorem fiberwise_fatCone_iff (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (a : point ⟶ fatUndercategory p) :
    (∀ s : S _⦋0⦌, IsFiberInitial (obj (relativeDiagram q p)).hom
      ((pointSection q p a).left.app (op ⦋0⦌) s)) ↔
      ∀ s : S _⦋0⦌, SimplicialMap.IsHInitial (fatConeEval q p a s) := by
  -- Reindex the vertex conditions along the projection of the point parameter.
  refine (forall_constantPoint.symm.trans ?_).trans forall_constantPoint
  have h₁ := isFiberwiseColimitExtension_iff hq (relativeConeHomEquiv (Over.mk q) p point a)
  have he : ∀ z : (constantShape point S).left _⦋0⦌,
      (relativeConeHomEquiv (Over.mk q) p point a).left.app (op ⦋0⦌) z =
        (pointSection q p a).left.app (op ⦋0⦌) ((constantShape point S).hom.app (op ⦋0⦌) z) := by
    intro z
    rw [relativeConeHomEquiv_point]
    rfl
  refine (forall_congr' fun z ↦ ?_).trans (h₁.symm.trans ?_)
  · rw [he]
  · exact forall_congr' (relativeConeExtension_iff_fatConeEval q p a)

private theorem quasicategory_sections (hq : IsCartesianFibration q) : (Sections q).Quasicategory := by
  let : InnerFibration q := hq.innerFibration
  exact quasicategory_of_innerFibration
    (pullback.snd ((ihom S).map q) (functionSpaceDiagramPoint (𝟙 S)))

private theorem quasicategory_strictFiber (hq : IsCartesianFibration q) (s : S _⦋0⦌) :
    (pullback q (SSet.const s : point ⟶ S)).Quasicategory := by
  let : InnerFibration q := hq.innerFibration
  exact quasicategory_of_innerFibration (pullback.snd q (SSet.const s : point ⟶ S))

private theorem colimit_iff_fatComparison (p : K ⟶ Sections q) [ (Sections q).Quasicategory ]
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ SimplicialMap.IsHInitial
      ((fatUndercategoryComparison p).app (op ⦋0⦌) c) :=
  (isInfinityColimit_iff_isHInitial p c).trans (isHInitial_fatUndercategoryComparison_iff p c).symm

private theorem colimit_eval_iff_fatComparison (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (c : (simplicialUndercategory p) _⦋0⦌) (s : S _⦋0⦌) :
    IsColimitDiagram ((simplicialUndercategoryVertexEquiv p c).val ≫ strictFiberSectionEvaluation q s) ↔
      SimplicialMap.IsHInitial (fatConeEval q p
        (SSet.yonedaEquiv.symm ((fatUndercategoryComparison p).app (op ⦋0⦌) c)) s) := by
  let f := strictFiberSectionEvaluation q s
  let c' := (simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c
  let : (pullback q (SSet.const s : point ⟶ S)).Quasicategory := quasicategory_strictFiber q hq s
  have h := ConcreteCategory.congr_hom
    (congr_app (fatUndercategoryComparison_postcomp p f) (op ⦋0⦌)) c
  change (fatUndercategoryPostcomp p f).app (op ⦋0⦌) ((fatUndercategoryComparison p).app (op ⦋0⦌) c) =
    (fatUndercategoryComparison (p ≫ f)).app (op ⦋0⦌) c' at h
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
  change IsColimitDiagram (_ ≫ f) ↔ SimplicialMap.IsHInitial
    ((fatUndercategoryPostcomp p f).app (op ⦋0⦌) ((fatUndercategoryComparison p).app (op ⦋0⦌) c))
  rw [h]
  refine Iff.trans ?_ ((isInfinityColimit_iff_isHInitial (p ≫ f) c').trans
    (isHInitial_fatUndercategoryComparison_iff (p ≫ f) c').symm)
  have hc := isInfinityColimit_iff_isColimitDiagram (p ≫ f) c'
  rw [simplicialUndercategoryVertexEquiv_postcomp p f c] at hc
  exact hc.symm

private theorem constantShape_isCocartesian (K S : SSet.{u}) [K.Quasicategory] :
    IsCocartesianFibration (constantShape K S).hom := by
  -- Apply the same product pullback argument after taking opposites.
  change IsCartesianFibration (SSet.opFunctor.map (snd K S))
  let : K.op.Quasicategory := quasicategory_op
  have pb := SSet.opEquivalence.{u}.functor.map_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct K S) stdSimplex.isTerminalObj₀)
  apply isCartesianFibration_of_isPullback pb
  let e := (stdSimplex.isTerminalObj₀.isTerminalObj SSet.opEquivalence.{u}.functor _).uniqueUpToIso
    stdSimplex.isTerminalObj₀
  let F := SSet.opEquivalence.{u}.functor
  let f := F.map (stdSimplex.isTerminalObj₀.from K)
  have hterm : f ≫ e.hom = stdSimplex.isTerminalObj₀.from K.op :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hcomp : f = stdSimplex.isTerminalObj₀.from K.op ≫ e.inv := by
    calc
      f = (f ≫ e.hom) ≫ e.inv :=
        ((Category.assoc f e.hom e.inv).trans
          ((congrArg (f ≫ ·) e.hom_inv_id).trans (Category.comp_id f))).symm
      _ = _ := congrArg (fun g : F.obj K ⟶ Δ[0] ↦ g ≫ e.inv) hterm
  change IsCartesianFibration f
  rw [hcomp]
  exact isCartesianFibration_comp (MarkedSSet.isCartesianFibration_toPoint K.op)
    (isCartesianFibration_of_isIso _)

private theorem vertexDiagram_hasColimit (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ c : (simplicialUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ c) (s : S _⦋0⦌) :
    ∃ c : (simplicialUndercategory (vertexDiagram (relativeDiagram q p) s)) _⦋0⦌,
      IsInfinityColimit _ c := by
  let d := vertexDiagram (relativeDiagram q p) s
  let : (((Over.pullback (SSet.const s : point ⟶ S)).obj (Over.mk q)).left).Quasicategory :=
    quasicategory_strictFiber q hq s
  let e := constantShapeVertexIso K (SSet.const s)
  let : (pullback q (SSet.const s : point ⟶ S)).Quasicategory := quasicategory_strictFiber q hq s
  have hc := isCofinal_of_isIso e.inv
  have he := (isCofinal_iff_isRightAnodyne_of_mono e.inv).1 hc
  have htriv := trivialKanFibrations_simplicialUndercategoryRestrict e.inv he d
  apply (exists_isInitial_iff_of_trivialKanFibrations htriv).2
  rw [vertexDiagram_family q p s]
  exact h s

private theorem hInitial_fatCone_iff (hq : IsCartesianFibration q) [K.Quasicategory]
    (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ c : (simplicialUndercategory (vertexDiagram (relativeDiagram q p) s)) _⦋0⦌,
      IsInfinityColimit _ c) (a : point ⟶ fatUndercategory p) :
    SimplicialMap.IsHInitial (SSet.yonedaEquiv a) ↔
      ∀ s : S _⦋0⦌, SimplicialMap.IsHInitial (fatConeEval q p a s) := by
  let e := cartesianSectionFatUndercategoryIso q p
  let P := (obj (relativeDiagram q p)).hom
  let b := pointSection q p a
  have hP : IsCartesianFibration P :=
    isCartesianFibration_structureMap (constantShape_isCocartesian K S) (relativeDiagram q p) hq
  rw [← SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom), cartesianSectionFatUndercategoryIso_vertex]
  exact (hP.isHInitial_sectionVertex_iff (exists_isHInitial_vertexFiber hq h) b.left (Over.w b)).trans
    ((exists_factor_fiberInitial_iff P b.left).trans (fiberwise_fatCone_iff q hq p a))

private theorem exists_fiberwise_fatCone (hq : IsCartesianFibration q) [K.Quasicategory]
    (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ c : (simplicialUndercategory (vertexDiagram (relativeDiagram q p) s)) _⦋0⦌,
      IsInfinityColimit _ c) :
    ∃ a : point ⟶ fatUndercategory p, ∀ s : S _⦋0⦌, SimplicialMap.IsHInitial (fatConeEval q p a s) := by
  let d := relativeDiagram q p
  obtain ⟨⟨c⟩, -, -⟩ := exists_fiberwiseColimitExtension (constantShape_isCocartesian K S) hq h
  let b := (homEquiv d (Over.mk (𝟙 S))).symm c.val
  have hb : ∀ s : S _⦋0⦌, IsFiberInitial (obj d).hom (b.left.app (op ⦋0⦌) s) :=
    (isFiberwiseColimitExtension_iff hq b).1 (by simpa only [b, Equiv.apply_symm_apply] using c.property)
  let k : constantShape point S ⟶ Over.mk (𝟙 S) :=
    Over.homMk (snd point S) (Category.comp_id _)
  let a := (relativeConeHomEquiv (Over.mk q) p point).symm (k ≫ b)
  refine ⟨a, (fiberwise_fatCone_iff q hq p a).1 ?_⟩
  have ha : pointSection q p a = b := by
    unfold pointSection
    dsimp only [a]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hk : (Over.homMk (lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)) (lift_snd _ _) :
        Over.mk (𝟙 S) ⟶ constantShape point S) ≫ k = 𝟙 _ :=
      Over.OverMorphism.ext (lift_snd _ _)
    rw [hk, Category.id_comp]
  simpa only [ha] using hb

private theorem eval_colimit_of_fatInitial (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (a : point ⟶ fatUndercategory p) (ha : SimplicialMap.IsHInitial (SSet.yonedaEquiv a))
    (he : ∀ s : S _⦋0⦌, SimplicialMap.IsHInitial (fatConeEval q p a s))
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) (s : S _⦋0⦌) :
    IsColimitDiagram ((simplicialUndercategoryVertexEquiv p c).val ≫ strictFiberSectionEvaluation q s) := by
  let : (Sections q).Quasicategory := quasicategory_sections q hq
  let : (pullback q (SSet.const s : point ⟶ S)).Quasicategory := quasicategory_strictFiber q hq s
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  let f := strictFiberSectionEvaluation q s
  let : (fatUndercategory (p ≫ f)).Quasicategory := quasicategory_fatUndercategory (p ≫ f)
  let v := (fatUndercategoryComparison p).app (op ⦋0⦌) c
  have hv := (colimit_iff_fatComparison q p c).1 hc
  refine (colimit_eval_iff_fatComparison q hq p c s).2 ?_
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (SimplicialMap.isHInitial_iff_isInitial _).2
    ((isInitial_app_iff_of_isInitial (fatUndercategoryPostcomp p f)
      ((SimplicialMap.isHInitial_iff_isInitial _).1 ha)
      ((SimplicialMap.isHInitial_iff_isInitial v).1 hv)).1
        ((SimplicialMap.isHInitial_iff_isInitial _).1 (he s)))

private theorem sectionColimits_of_quasicategory (hq : IsCartesianFibration q) [K.Quasicategory]
    (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ c : (simplicialUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ c) :
    (∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit _ c) ∧
      ∀ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c ↔
        ∀ s : S _⦋0⦌, IsColimitDiagram
          ((simplicialUndercategoryVertexEquiv p c).val ≫ strictFiberSectionEvaluation q s) := by
  let : (Sections q).Quasicategory := quasicategory_sections q hq
  have hf := vertexDiagram_hasColimit q hq p h
  obtain ⟨a, he⟩ := exists_fiberwise_fatCone q hq p hf
  have ha := (hInitial_fatCone_iff q hq p hf a).2 he
  obtain ⟨c, hc⟩ := (exists_isHInitial_simplicialUndercategory_iff p).2 ⟨_, ha⟩
  refine ⟨⟨c, (isInfinityColimit_iff_isHInitial _ _).2 hc⟩, fun v ↦ ⟨?_, ?_⟩⟩
  · exact eval_colimit_of_fatInitial q hq p a ha he v
  · intro hv
    exact (colimit_iff_fatComparison q p v).2 (by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
        ((fatUndercategoryComparison p).app (op ⦋0⦌) v)]
      exact (hInitial_fatCone_iff q hq p hf _).2
        fun s ↦ (colimit_eval_iff_fatComparison q hq p v s).1 (hv s))

private theorem sectionColimits_restrict {L : SSet.{u}} (hq : IsCartesianFibration q)
    (p : K ⟶ Sections q) {i : L ⟶ K} (hr : IsRightAnodyne i)
    (hEx : ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c)
    (hIff : ∀ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c ↔
      ∀ s : S _⦋0⦌, IsColimitDiagram
        ((simplicialUndercategoryVertexEquiv p c).val ≫ strictFiberSectionEvaluation q s)) :
    (∃ c : (simplicialUndercategory (i ≫ p)) _⦋0⦌, IsInfinityColimit _ c) ∧
      ∀ c : (simplicialUndercategory (i ≫ p)) _⦋0⦌, IsInfinityColimit (i ≫ p) c ↔
        ∀ s : S _⦋0⦌, IsColimitDiagram
          ((simplicialUndercategoryVertexEquiv (i ≫ p) c).val ≫ strictFiberSectionEvaluation q s) := by
  let : (Sections q).Quasicategory := quasicategory_sections q hq
  have hi := isCofinal_of_isRightAnodyne hr
  let r := simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 _) (by rw [Category.comp_id])
  have ht : trivialKanFibrations r := trivialKanFibrations_simplicialUndercategoryRestrict i hr p
  obtain ⟨sec, hsec⟩ := exists_section_of_trivialKanFibrations ht
  refine ⟨(exists_isInitial_iff_of_trivialKanFibrations ht).1 hEx, fun c ↦ ?_⟩
  let v := sec.app (op ⦋0⦌) c
  have hv : r.app (op ⦋0⦌) v = c :=
    ConcreteCategory.congr_hom (congr_app hsec (op ⦋0⦌)) c
  have heq : (simplicialUndercategoryVertexEquiv (i ≫ p) c).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 point) ≫ (simplicialUndercategoryVertexEquiv p v).val := by
    rw [← hv, simplicialUndercategoryVertexEquiv_change, Category.comp_id]
  have hcv : IsInfinityColimit p v ↔ IsInfinityColimit (i ≫ p) c := by
    simpa only [IsInfinityColimit, hv] using isInitial_iff_of_trivialKanFibrations ht v
  rw [← hcv, hIff v]
  apply forall_congr'
  intro s
  let : (pullback q (SSet.const s : point ⟶ S)).Quasicategory := quasicategory_strictFiber q hq s
  rw [heq, Category.assoc]
  exact isColimitDiagram_restrict_iff hi _

private theorem sectionColimits (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ c : (simplicialUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ c) :
    (∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit _ c) ∧
      ∀ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c ↔
        ∀ s : S _⦋0⦌, IsColimitDiagram
          ((simplicialUndercategoryVertexEquiv p c).val ≫ strictFiberSectionEvaluation q s) := by
  let : (Sections q).Quasicategory := quasicategory_sections q hq
  let F := factorizationData innerAnodyneExtensions innerFibrations p
  let : InnerFibration F.p := ⟨F.hp⟩
  let : F.Z.Quasicategory := quasicategory_of_innerFibration F.p
  let : Mono F.i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ F.hi)
  have hi := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions F.hi)
  have hr := (isCofinal_iff_isRightAnodyne_of_mono F.i).1 hi
  have hF (s : S _⦋0⦌) : ∃ c : (simplicialUndercategory (F.p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ c := by
    let : (pullback q (SSet.const s : point ⟶ S)).Quasicategory := quasicategory_strictFiber q hq s
    apply (exists_isInitial_iff_of_trivialKanFibrations
      (trivialKanFibrations_simplicialUndercategoryRestrict F.i hr
        (F.p ≫ strictFiberSectionEvaluation q s))).2
    rw [← Category.assoc, F.fac]
    exact h s
  obtain ⟨hEx, hIff⟩ := sectionColimits_of_quasicategory q hq F.p hF
  rw [← F.fac]
  exact sectionColimits_restrict q hq F.p hr hEx hIff

/-- **HTT Proposition 5.1.2.2(1).** If every evaluated diagram admits a colimit,
the original section diagram has a strictly extending cone whose literal
evaluations are colimit diagrams. The cone is also a colimit in the section space. -/
theorem IsCartesianFibration.exists_colimitDiagram_sectionSpace
    (hq : IsCartesianFibration q) (p : K ⟶ sectionSpace q (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ c : (simplicialUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ c) :
    ∃ c : simplicialRightCone K ⟶ sectionSpace q (𝟙 S),
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ strictFiberSectionEvaluation q s) := by
  obtain ⟨⟨c, hc⟩, hIff⟩ := sectionColimits q hq p h
  exact ⟨_, (simplicialUndercategoryVertexEquiv p c).property,
    (isInfinityColimit_iff_isColimitDiagram p c).1 hc, (hIff c).1 hc⟩

/-- **HTT Proposition 5.1.2.2(2).** An original cone is colimiting exactly
when postcomposition with every strict-fiber evaluation is colimiting. -/
theorem IsCartesianFibration.isColimitDiagram_sectionSpace_iff
    (hq : IsCartesianFibration q) (c : simplicialRightCone K ⟶ sectionSpace q (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ v : (simplicialUndercategory
      ((simplicialRightConeDiagram.app K ≫ c) ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ v) :
    IsColimitDiagram c ↔ ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ strictFiberSectionEvaluation q s) := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let a := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hc : (simplicialUndercategoryVertexEquiv p a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  simpa only [isInfinityColimit_iff_isColimitDiagram, hc] using (sectionColimits q hq p h).2 a

private theorem thinFiberColimits (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ v : (fatUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      SimplicialMap.IsHInitial v) (s : S _⦋0⦌) :
    ∃ v : (simplicialUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ v := by
  let : (pullback q (SSet.const s : point ⟶ S)).Quasicategory := quasicategory_strictFiber q hq s
  obtain ⟨v, hv⟩ := (exists_isHInitial_simplicialUndercategory_iff _).2 (h s)
  exact ⟨v, (isInfinityColimit_iff_isHInitial _ v).2 hv⟩

private theorem fatConeInitial_iff (hq : IsCartesianFibration q) (p : K ⟶ Sections q)
    (h : ∀ s : S _⦋0⦌, ∃ v : (simplicialUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      IsInfinityColimit _ v) (a : (fatUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial a ↔ ∀ s : S _⦋0⦌,
      SimplicialMap.IsHInitial (fatConeEval q p (SSet.yonedaEquiv.symm a) s) := by
  let : (Sections q).Quasicategory := quasicategory_sections q hq
  let F := mapHomotopyCategory (fatUndercategoryComparison p)
  let : F.IsEquivalence :=
    (isCategoricalEquivalence_fatUndercategoryComparison p).isEquivalence_mapHomotopyCategory
  let v := HomotopyCategory.objEquiv (F.objPreimage (HomotopyCategory.mk a))
  let b := (fatUndercategoryComparison p).app (op ⦋0⦌) v
  have hv : HomotopyCategory.mk v = F.objPreimage (HomotopyCategory.mk a) :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  let e : HomotopyCategory.mk b ≅ HomotopyCategory.mk a :=
    eqToIso (congrArg F.obj hv) ≪≫ F.objObjPreimageIso (HomotopyCategory.mk a)
  calc
    SimplicialMap.IsHInitial a ↔ SimplicialMap.IsHInitial b :=
      (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).symm
    _ ↔ IsInfinityColimit p v := (colimit_iff_fatComparison q p v).symm
    _ ↔ ∀ s, IsColimitDiagram
        ((simplicialUndercategoryVertexEquiv p v).val ≫ strictFiberSectionEvaluation q s) :=
      (sectionColimits q hq p h).2 v
    _ ↔ _ := forall_congr' fun s ↦ (colimit_eval_iff_fatComparison q hq p v s).trans (by
      simp only [fatConeEval, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact SimplicialMap.isHInitial_iff_of_homotopyCategoryIso
        ((mapHomotopyCategory (fatUndercategoryPostcomp p (strictFiberSectionEvaluation q s))).mapIso e))

/-- **HTT Proposition 5.1.2.2(2), fat cone form.** The supplied fat cone
is colimiting exactly when its literal postcomposition in each strict fiber
is colimiting. The two tests use the vertices represented by those very maps. -/
theorem IsCartesianFibration.isHInitial_fatCone_sectionSpace_iff
    (hq : IsCartesianFibration q) (p : K ⟶ sectionSpace q (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ v : (fatUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      SimplicialMap.IsHInitial v)
    (c : fatJoin K (Δ[0] : SSet.{u}) ⟶ sectionSpace q (𝟙 S))
    (hc : fatJoinInl K Δ[0] ≫ c = p) :
    SimplicialMap.IsHInitial ((fatUndercategoryVertexEquiv p).symm ⟨c, hc⟩) ↔
      ∀ s : S _⦋0⦌,
        let f := strictFiberSectionEvaluation q s
        SimplicialMap.IsHInitial ((fatUndercategoryVertexEquiv (p ≫ f)).symm
          ⟨c ≫ f, by rw [← Category.assoc, hc]⟩) := by
  let a := (fatUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  refine (fatConeInitial_iff q hq p (thinFiberColimits q hq p h) a).trans (forall_congr' fun s ↦ ?_)
  have he : fatConeEval q p (SSet.yonedaEquiv.symm a) s =
      (fatUndercategoryVertexEquiv (p ≫ strictFiberSectionEvaluation q s)).symm
        ⟨c ≫ strictFiberSectionEvaluation q s, by rw [← Category.assoc, hc]⟩ := by
    simp only [fatConeEval, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (fatUndercategoryVertexEquiv (p ≫ strictFiberSectionEvaluation q s)).injective
    apply Subtype.ext
    rw [fatUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply]
    simp only [Equiv.apply_symm_apply]
  rw [he]

/-- **HTT Proposition 5.1.2.2(1), fat cone form.** If each strict-fiber
diagram has an initial fat cone, the original diagram has a strictly extending
initial fat cone whose literal evaluations are initial fat cones. -/
theorem IsCartesianFibration.exists_isHInitial_fatCone_sectionSpace
    (hq : IsCartesianFibration q) (p : K ⟶ sectionSpace q (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ v : (fatUndercategory (p ≫ strictFiberSectionEvaluation q s)) _⦋0⦌,
      SimplicialMap.IsHInitial v) :
    ∃ (c : fatJoin K (Δ[0] : SSet.{u}) ⟶ sectionSpace q (𝟙 S)) (hc : fatJoinInl K Δ[0] ≫ c = p),
      SimplicialMap.IsHInitial ((fatUndercategoryVertexEquiv p).symm ⟨c, hc⟩) ∧
      ∀ s : S _⦋0⦌,
        let f := strictFiberSectionEvaluation q s
        SimplicialMap.IsHInitial ((fatUndercategoryVertexEquiv (p ≫ f)).symm
          ⟨c ≫ f, by rw [← Category.assoc, hc]⟩) := by
  let : (Sections q).Quasicategory := quasicategory_sections q hq
  obtain ⟨v, hv⟩ := (sectionColimits q hq p (thinFiberColimits q hq p h)).1
  let c := fatJoinComparison K Δ[0] ≫ (simplicialUndercategoryVertexEquiv p v).val
  have hc : fatJoinInl K Δ[0] ≫ c = p := by
    dsimp only [c]
    rw [fatJoinInl_comparison_assoc]
    exact (simplicialUndercategoryVertexEquiv p v).property
  have ha : (fatUndercategoryVertexEquiv p).symm ⟨c, hc⟩ =
      (fatUndercategoryComparison p).app (op ⦋0⦌) v := by
    apply (fatUndercategoryVertexEquiv p).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, fatUndercategoryVertexEquiv_comparison]
  have hinit : SimplicialMap.IsHInitial ((fatUndercategoryVertexEquiv p).symm ⟨c, hc⟩) :=
    ha ▸ (colimit_iff_fatComparison q p v).1 hv
  exact ⟨c, hc, hinit, (hq.isHInitial_fatCone_sectionSpace_iff q p h c hc).1 hinit⟩


end

end HigherToposTheory
