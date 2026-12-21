module

public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Retract

import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Retracts of colimit cones

[HTT Lemma 5.1.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=347).
The restriction maps into a representable right fibration are natural in
both shapes. Their classes in the Kan homotopy category carry the
retraction diagram to a retract of an isomorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private theorem sectionRestrictTo_rlp {X C A B : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) {g : B ⟶ C} {g' : A ⟶ C} (j : A ⟶ B)
    (hj : rightAnodyneExtensions j) (h : j ≫ g = g') :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestrictTo π j h) := by
  subst g'
  rw [sectionSpaceRestrictTo_rfl]
  let q := Functor.PullbackObjObj.ofHasPullback internalHom j π
  obtain ⟨_, _, _, sq⟩ := isPullback_sectionSpaceRestriction j π g q
  exact ((monomorphisms SSet.{u}).rlp).of_isPullback sq
    (rlp_monomorphisms_internalHomComparison_of_rightAnodyne hj hπ q)

private theorem rightAnodyne_whiskerLeft (A : SSet.{u}) {T U : SSet.{u}}
    {f : T ⟶ U} (hf : rightAnodyneExtensions f) : rightAnodyneExtensions (A ◁ f) :=
  rightAnodyneExtensions_cartesianPushoutProduct hf
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet) (initial.to A) f initialIsInitial)

private def sectionsInKanHomotopy {X C : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) : (Over C)ᵒᵖ ⥤ KanHomotopyCategory.{u} where
  obj A := ⟨sectionSpace π A.unop.hom, sectionSpace_kanComplex_of_rightFibration π hπ A.unop.hom⟩
  map f := KanHomotopyCategory.classOf (sectionSpaceRestrictTo π f.unop.left (Over.w f.unop))
  map_id A := by
    refine (congrArg KanHomotopyCategory.classOf (sectionSpaceRestrictTo_congr π
      (show (𝟙 A).unop.left = 𝟙 A.unop.left from rfl) _ (Category.id_comp _))).trans ?_
    rw [sectionSpaceRestrictTo_id, KanHomotopyCategory.classOf_id]
  map_comp f g := by
    rw [← KanHomotopyCategory.classOf_comp, sectionSpaceRestrictTo_comp]
    rfl

private theorem sectionsInKanHomotopy_isIso {X C : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) {A B : Over C} (f : A ⟶ B)
    (hf : rightAnodyneExtensions f.left) : IsIso ((sectionsInKanHomotopy π hπ).map f.op) :=
  (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (sectionRestrictTo_rlp π hπ f.left hf (Over.w f)))

/-- The section functor turns a square of original shape maps into the
corresponding square of restriction maps. -/
private def restrictionArrows {X C : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) : (Arrow (Over C))ᵒᵖ ⥤ Arrow KanHomotopyCategory.{u} where
  obj A := Arrow.mk ((sectionsInKanHomotopy π hπ).map A.unop.hom.op)
  map f := Arrow.homMk ((sectionsInKanHomotopy π hπ).map f.unop.right.op)
    ((sectionsInKanHomotopy π hπ).map f.unop.left.op) (by
      change (sectionsInKanHomotopy π hπ).map f.unop.right.op ≫
        (sectionsInKanHomotopy π hπ).map _ =
        (sectionsInKanHomotopy π hπ).map _ ≫
          (sectionsInKanHomotopy π hπ).map f.unop.left.op
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, f.unop.w])
  map_id A := by
    apply Arrow.hom_ext
    · exact (sectionsInKanHomotopy π hπ).map_id (op A.unop.right)
    · exact (sectionsInKanHomotopy π hπ).map_id (op A.unop.left)
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (sectionsInKanHomotopy π hπ).map_comp f.unop.right.op g.unop.right.op
    · exact (sectionsInKanHomotopy π hπ).map_comp f.unop.left.op g.unop.left.op

private theorem restrictionArrows_isIso {X C : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) {A B : Arrow (Over C)} (f : A ⟶ B)
    (h₁ : rightAnodyneExtensions f.left.left) (h₂ : rightAnodyneExtensions f.right.left) :
    IsIso ((restrictionArrows π hπ).map f.op) := by
  let : IsIso ((restrictionArrows π hπ).map f.op).left :=
    sectionsInKanHomotopy_isIso π hπ f.right h₂
  let : IsIso ((restrictionArrows π hπ).map f.op).right :=
    sectionsInKanHomotopy_isIso π hπ f.left h₁
  exact Arrow.isIso_of_isIso_left_of_isIso_right _

/-- Over a parameter subshape, keep both actual diagram shapes in the base. -/
private def parameterShapes {A B T C : SSet.{u}} (i : A ⟶ B) (σ : B ⊗ T ⟶ C) :
    Over T ⥤ Arrow (Over C) where
  obj W := Arrow.mk (Over.homMk (i ▷ W.left) rfl :
    Over.mk ((i ▷ W.left) ≫ B ◁ W.hom ≫ σ) ⟶ Over.mk (B ◁ W.hom ≫ σ))
  map {W Z} f := Arrow.homMk
    (Over.homMk (A ◁ f.left) (by
      change A ◁ f.left ≫ (i ▷ Z.left) ≫ B ◁ Z.hom ≫ σ = (i ▷ W.left) ≫ B ◁ W.hom ≫ σ
      rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp_assoc, Over.w]))
    (Over.homMk (B ◁ f.left) (by
      change B ◁ f.left ≫ B ◁ Z.hom ≫ σ = B ◁ W.hom ≫ σ
      rw [← whiskerLeft_comp_assoc, Over.w]))
    (by
      apply Over.OverMorphism.ext
      exact (whisker_exchange i f.left).symm)
  map_id W := by
    apply Arrow.hom_ext <;> apply Over.OverMorphism.ext <;> apply whiskerLeft_id
  map_comp f g := by
    apply Arrow.hom_ext <;> apply Over.OverMorphism.ext <;> apply whiskerLeft_comp

private def parameterRestrictions {X C A B T : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) (i : A ⟶ B) (σ : B ⊗ T ⟶ C) :
    (Over T)ᵒᵖ ⥤ Arrow KanHomotopyCategory.{u} :=
  (parameterShapes i σ).op ⋙ restrictionArrows π hπ

private theorem parameterRestrictions_isIso {X C A B T : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) (i : A ⟶ B) (σ : B ⊗ T ⟶ C)
    {W Z : Over T} (f : W ⟶ Z) (hf : rightAnodyneExtensions f.left) :
    IsIso ((parameterRestrictions π hπ i σ).map f.op) :=
  restrictionArrows_isIso π hπ ((parameterShapes i σ).map f)
    (rightAnodyne_whiskerLeft A hf) (rightAnodyne_whiskerLeft B hf)

private def nativeShapeArrow {A B C : SSet.{u}} (i : A ⟶ B) (p : B ⟶ C) :
    Arrow (Over C) :=
  Arrow.mk (Over.homMk i rfl : Over.mk (i ≫ p) ⟶ Over.mk p)

/-- The projections to the original shapes whenever the diagram is constant
in the parameter coordinate. -/
private def forgetParameter {A B T C : SSet.{u}} (i : A ⟶ B) (σ : B ⊗ T ⟶ C)
    (p : B ⟶ C) (W : Over T) (h : B ◁ W.hom ≫ σ = fst B W.left ≫ p) :
    (parameterShapes i σ).obj W ⟶ nativeShapeArrow i p :=
  Arrow.homMk
    (Over.homMk (fst A W.left) (by
      change fst A W.left ≫ i ≫ p = (i ▷ W.left) ≫ B ◁ W.hom ≫ σ
      rw [h, whiskerRight_fst_assoc]))
    (Over.homMk (fst B W.left) h.symm)
    (by apply Over.OverMorphism.ext; exact (whiskerRight_fst i W.left).symm)

private theorem forgetParameter_naturality {A B T C : SSet.{u}} {i : A ⟶ B}
    {σ : B ⊗ T ⟶ C} {p : B ⟶ C} {W Z : Over T} (f : W ⟶ Z)
    (hW : B ◁ W.hom ≫ σ = fst B W.left ≫ p)
    (hZ : B ◁ Z.hom ≫ σ = fst B Z.left ≫ p) :
    (parameterShapes i σ).map f ≫ forgetParameter i σ p Z hZ =
      forgetParameter i σ p W hW := by
  apply Arrow.hom_ext <;> apply Over.OverMorphism.ext <;> apply whiskerLeft_fst

private theorem isIso_fst_point (A : SSet.{u}) : IsIso (fst A (Δ[0] : SSet.{u})) := by
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso
    (isTerminalTensorUnit (C := SSet.{u}))
  rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
  change IsIso (A ◁ e.hom ≫ (ρ_ A).hom)
  infer_instance

private def simplexVertex {n : ℕ} (k : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.const (stdSimplex.obj₀Equiv.symm k)

private def triangleVertex (k : Fin 3) : Over (Δ[2] : SSet.{u}) :=
  Over.mk (simplexVertex k)

private def triangleEdge (d : Fin 3) : Over (Δ[2] : SSet.{u}) :=
  Over.mk (stdSimplex.δ d)

private def triangleBody : Over (Δ[2] : SSet.{u}) :=
  Over.mk (𝟙 (Δ[2] : SSet.{u}))

private theorem edgeVertex_comp (d : Fin 3) (k : Fin 2) :
    simplexVertex k ≫ stdSimplex.δ d = simplexVertex (d.succAbove k) := by
  fin_cases d <;> fin_cases k <;> rfl

private def vertexToEdge (d : Fin 3) (k : Fin 2) :
    triangleVertex.{u} (d.succAbove k) ⟶ triangleEdge d :=
  Over.homMk (simplexVertex k) (edgeVertex_comp d k)

private def vertexToBody (k : Fin 3) : triangleVertex.{u} k ⟶ triangleBody :=
  Over.homMk (simplexVertex k) (Category.comp_id _)

private def edgeToBody (d : Fin 3) : triangleEdge.{u} d ⟶ triangleBody :=
  Over.homMk (stdSimplex.δ d) (Category.comp_id _)

private theorem vertexToEdge_comp_edgeToBody (d : Fin 3) (k : Fin 2) :
    vertexToEdge.{u} d k ≫ edgeToBody d = vertexToBody (d.succAbove k) :=
  Over.OverMorphism.ext (edgeVertex_comp d k)

private theorem terminalVertex_rightAnodyne (n : ℕ) :
    rightAnodyneExtensions (simplexVertex.{u} (Fin.last n)) :=
  (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last n)

private theorem constantVertex_of_longEdge {B C : SSet.{u}} {σ : B ⊗ Δ[2] ⟶ C}
    {p : B ⟶ C}
    (hp : B ◁ (stdSimplex.δ (1 : Fin 3)) ≫ σ = fst B Δ[1] ≫ p) (k : Fin 2) :
    B ◁ simplexVertex ((1 : Fin 3).succAbove k) ≫ σ = fst B Δ[0] ≫ p := by
  rw [← edgeVertex_comp, whiskerLeft_comp, Category.assoc, hp, whiskerLeft_fst_assoc]

private def constantParameterMap {X C A B T : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) (i : A ⟶ B) (σ : B ⊗ T ⟶ C) (p : B ⟶ C)
    (W : Over T) (hW : B ◁ W.hom ≫ σ = fst B W.left ≫ p) :
    (restrictionArrows π hπ).obj (op (nativeShapeArrow i p)) ⟶
      (parameterRestrictions π hπ i σ).obj (op W) :=
  (restrictionArrows π hπ).map (forgetParameter i σ p W hW).op

private theorem constantParameterMap_naturality {X C A B T : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) {i : A ⟶ B} {σ : B ⊗ T ⟶ C} {p : B ⟶ C}
    {W Z : Over T} (f : W ⟶ Z)
    (hW : B ◁ W.hom ≫ σ = fst B W.left ≫ p)
    (hZ : B ◁ Z.hom ≫ σ = fst B Z.left ≫ p) :
    constantParameterMap π hπ i σ p Z hZ ≫ (parameterRestrictions π hπ i σ).map f.op =
      constantParameterMap π hπ i σ p W hW := by
  change (restrictionArrows π hπ).map (forgetParameter i σ p Z hZ).op ≫
      (restrictionArrows π hπ).map ((parameterShapes i σ).map f).op =
    (restrictionArrows π hπ).map (forgetParameter i σ p W hW).op
  rw [← Functor.map_comp, ← op_comp, forgetParameter_naturality _ hW hZ]

private theorem constantParameterMap_isIso {X C A B T : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) {i : A ⟶ B} {σ : B ⊗ T ⟶ C} {p : B ⟶ C}
    (v : (Δ[0] : SSet.{u}) ⟶ T)
    (h : B ◁ v ≫ σ = fst B Δ[0] ≫ p) :
    IsIso (constantParameterMap π hπ i σ p (Over.mk v) h) := by
  let := isIso_fst_point A
  let := isIso_fst_point B
  exact restrictionArrows_isIso π hπ (forgetParameter i σ p (Over.mk v) h)
    (llp_of_isIso _ (fst A Δ[0])) (llp_of_isIso _ (fst B Δ[0]))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction makes the cone-to-base arrow at `p` a retract of the arrow
at `q`. The inclusion follows the 12 edge backwards on the parameter.
The retraction follows the 01 edge. The constant 02 edge gives their composite. -/
private def restrictionRetractOfTriangle {X C A B : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) (i : A ⟶ B) (p q : B ⟶ C) (σ : B ⊗ Δ[2] ⟶ C)
    (hq : B ◁ simplexVertex (1 : Fin 3) ≫ σ = fst B Δ[0] ≫ q)
    (hp : B ◁ (stdSimplex.δ (1 : Fin 3)) ≫ σ = fst B Δ[1] ≫ p) :
    Retract ((restrictionArrows π hπ).obj (op (nativeShapeArrow i p)))
      ((restrictionArrows π hπ).obj (op (nativeShapeArrow i q))) := by
  let F := parameterRestrictions π hπ i σ
  let fromEdge (d : Fin 3) := F.map (edgeToBody d).op
  let atEndpoint (d : Fin 3) (k : Fin 2) := F.map (vertexToEdge d k).op
  let atVertex (k : Fin 3) := F.map (vertexToBody k).op
  have faces (d : Fin 3) (k : Fin 2) :
      fromEdge d ≫ atEndpoint d k = atVertex (d.succAbove k) := by
    dsimp only [fromEdge, atEndpoint, atVertex]
    rw [← F.map_comp, ← op_comp, vertexToEdge_comp_edgeToBody]
  have terminal (d : Fin 3) : IsIso (atEndpoint d 1) :=
    parameterRestrictions_isIso π hπ i σ (vertexToEdge d 1) (terminalVertex_rightAnodyne 1)
  letI : IsIso (atEndpoint 0 1) := terminal 0
  letI : IsIso (atEndpoint 1 1) := terminal 1
  letI : IsIso (atEndpoint 2 1) := terminal 2
  letI : IsIso (atVertex 2) :=
    parameterRestrictions_isIso π hπ i σ (vertexToBody 2) (terminalVertex_rightAnodyne 2)
  let P (k : Fin 2) := constantParameterMap π hπ i σ p
    (triangleVertex ((1 : Fin 3).succAbove k)) (constantVertex_of_longEdge hp k)
  let Q := constantParameterMap π hπ i σ q (triangleVertex 1) hq
  let E := constantParameterMap π hπ i σ p (triangleEdge 1) hp
  letI : IsIso (P 0) := constantParameterMap_isIso π hπ _ _
  letI : IsIso Q := constantParameterMap_isIso π hπ _ _
  have edge02 (k : Fin 2) : E ≫ atEndpoint 1 k = P k :=
    constantParameterMap_naturality π hπ (vertexToEdge 1 k) _ _
  have h12₂ : fromEdge 0 ≫ atEndpoint 0 1 = atVertex 2 := faces 0 1
  have h01₁ : fromEdge 2 ≫ atEndpoint 2 1 = atVertex 1 := faces 2 1
  have h02₂ : fromEdge 1 ≫ atEndpoint 1 1 = atVertex 2 := faces 1 1
  have h02₀ : fromEdge 1 ≫ atEndpoint 1 0 = atVertex 0 := faces 1 0
  have edge12 : inv (atEndpoint 0 1) ≫ atEndpoint 0 0 =
      inv (atVertex 2) ≫ atVertex 1 := by
    apply (IsIso.eq_inv_comp (atVertex 2)).2
    rw [← h12₂, Category.assoc, IsIso.hom_inv_id_assoc]
    exact faces 0 0
  have across01 : atVertex 1 ≫ inv (atEndpoint 2 1) ≫ atEndpoint 2 0 = atVertex 0 := by
    rw [← h01₁, Category.assoc, IsIso.hom_inv_id_assoc]
    exact faces 2 0
  have across02 : P 1 ≫ inv (atVertex 2) ≫ atVertex 0 = P 0 := by
    have hE : P 1 ≫ inv (atVertex 2) ≫ fromEdge 1 = E := by
      apply (cancel_mono (atEndpoint 1 1)).1
      rw [Category.assoc, Category.assoc, h02₂, IsIso.inv_hom_id, Category.comp_id,
        edge02 1]
    rw [← h02₀, ← Category.assoc (inv (atVertex 2)), ← Category.assoc, hE,
      edge02 0]
  refine ⟨P 1 ≫ inv (atEndpoint 0 1) ≫ atEndpoint 0 0 ≫ inv Q,
    Q ≫ inv (atEndpoint 2 1) ≫ atEndpoint 2 0 ≫ inv (P 0), ?_⟩
  have path : P 1 ≫ inv (atEndpoint 0 1) ≫ atEndpoint 0 0 ≫
      inv (atEndpoint 2 1) ≫ atEndpoint 2 0 = P 0 := by
    calc
      _ = P 1 ≫ (inv (atEndpoint 0 1) ≫ atEndpoint 0 0) ≫
          inv (atEndpoint 2 1) ≫ atEndpoint 2 0 := by simp only [Category.assoc]
      _ = P 1 ≫ inv (atVertex 2) ≫ atVertex 0 := by
        rw [edge12, Category.assoc, across01]
      _ = P 0 := across02
  calc
    _ = (P 1 ≫ inv (atEndpoint 0 1) ≫ atEndpoint 0 0 ≫
        inv (atEndpoint 2 1) ≫ atEndpoint 2 0) ≫ inv (P 0) := by
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = _ := by rw [path, IsIso.hom_inv_id]

private theorem homotopyInverse_of_retractTriangle {X C A B : SSet.{u}} (π : X ⟶ C)
    (hπ : rightFibrations π) (i : A ⟶ B) (p q : B ⟶ C) (σ : B ⊗ Δ[2] ⟶ C)
    (hq : B ◁ simplexVertex (1 : Fin 3) ≫ σ = fst B Δ[0] ≫ q)
    (hp : B ◁ (stdSimplex.δ (1 : Fin 3)) ≫ σ = fst B Δ[1] ≫ p)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction i π q)) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i π p) := by
  let k (b : B ⟶ C) := (restrictionArrows π hπ).obj (op (nativeShapeArrow i b))
  have comparison (b : B ⟶ C) : IsIso (k b).hom ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i π b) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).trans
      (hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff π i rfl)
  apply (comparison p).1
  exact MorphismProperty.of_retract (P := isomorphisms _)
    (restrictionRetractOfTriangle π hπ i p q σ hq hp) ((comparison q).2 h)

/-- HTT Lemma 5.1.6.3 in the literal retract-triangle presentation.
The triangle has middle vertex `q` and restricts to the constant `p` on 02.
The simplicial product has its parameter on the right. -/
theorem isColimitDiagram_of_retractTriangle {K C : SSet.{u}} [C.Quasicategory]
    {p q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (σ : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ C)
    (hq : _ ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) ≫ σ = fst _ Δ[0] ≫ q)
    (hp : _ ◁ (stdSimplex.δ (1 : Fin 3)) ≫ σ = fst _ Δ[1] ≫ p)
    (hcol : IsColimitDiagram q) : IsColimitDiagram p := by
  apply (isColimitDiagram_iff_representableSectionRestriction p).2
  intro y
  let v : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
  have hπ := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection v)
  exact homotopyInverse_of_retractTriangle _ hπ _ p q σ hq hp
    ((isColimitDiagram_iff_representableSectionRestriction q).1 hcol y)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_triangle_of_homotopyRetract {Y : SSet.{u}} [Y.Quasicategory]
    {x y : Y _⦋0⦌} (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y)) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ Y, simplexVertex 1 ≫ τ = SSet.const y ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.const x := by
  let F := toEdgeHomotopyCategory Y
  obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective (F.map h.i)
  obtain ⟨r, hr⟩ := Truncated.HomotopyCategory₂.homMk_surjective (F.map h.r)
  have comp : Truncated.HomotopyCategory₂.homMk e ≫ Truncated.HomotopyCategory₂.homMk r =
      Truncated.HomotopyCategory₂.homMk (Edge.id x).toTruncated := by
    rw [he, hr, ← F.map_comp, h.retract, F.map_id]
    exact (Truncated.HomotopyCategory₂.homMk_id _).symm
  let t := Edge.CompStruct.ofTruncated (Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac comp)
  let τ : (Δ[2] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm t.simplex
  refine ⟨τ, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    have hv : simplexVertex.{u} 1 = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
      calc
        _ = simplexVertex.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
          (edgeVertex_comp 2 1).symm
        _ = _ := by rw [stdSimplex.δ_zero_eq_const]; rfl
    rw [hv, Category.assoc, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, t.d₂, SSet.yonedaEquiv_const]
    exact e.tgt_eq
  · apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₁,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
    rfl

/-- HTT Lemma 5.1.6.3. A retract of a colimit diagram in the functor
quasicategory on the original right-cone shape is a colimit diagram. -/
theorem isColimitDiagram_of_functorRetract {K C : SSet.{u}} [C.Quasicategory]
    {p q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C}
    (h : Nonempty (Retract
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ p))
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ q))))
    (hcol : IsColimitDiagram q) : IsColimitDiagram p := by
  obtain ⟨h⟩ := h
  obtain ⟨τ, hq, hp⟩ := exists_triangle_of_homotopyRetract h
  let B := simplicialJoin K (Δ[0] : SSet.{u})
  have hconstant (b : B ⟶ C) (T : SSet.{u}) :
      uncurry (SSet.const (functionSpaceVertexEquiv B C b) : T ⟶ (ihom B).obj C) =
        fst B T ≫ b := by
    have hpt : functionSpaceDiagramPoint b = SSet.const (functionSpaceVertexEquiv B C b) :=
      SSet.yonedaEquiv_symm_zero _
    simpa only [hpt, SSet.comp_const] using uncurry_functionSpaceDiagramPoint b T
  refine isColimitDiagram_of_retractTriangle (uncurry τ) ?_ ?_ hcol
  · change B ◁ simplexVertex (1 : Fin 3) ≫ uncurry τ = fst B Δ[0] ≫ q
    rw [← uncurry_natural_left, hq]
    exact hconstant q Δ[0]
  · rw [← uncurry_natural_left, hp]
    exact hconstant p Δ[1]

end

end HigherToposTheory
