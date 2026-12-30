module

import HigherToposTheory.Chapter4.OvercategoryFiberSections
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import HigherToposTheory.Chapter2.HomotopicMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial CategoryTheory.Prod

namespace Examples.OvercategoryFiberSections

noncomputable section

private abbrev W := coherentIso.{0}
private instance : W.KanComplex := coherentIso_kanComplex

private def diagram : (Δ[1] : SSet.{0}) ⟶ W :=
  (coherentIso.homEquivVertices _).symm fun z =>
    if stdSimplex.obj₀Equiv z = 0 then WalkingIso.zero else WalkingIso.one

private def endpoint (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The natural comparison carries evaluation at the first endpoint of a nonconstant
diagram to the corresponding restriction of sections. -/
theorem overcategoryFiberSections_restrict_moving :
    endpoint 0 ≫ diagram ≠ endpoint 1 ≫ diagram ∧
    (let x := coherentIso.x₀
     let p := endpoint 0 ≫ diagram
     let h : endpoint 0 ≫ diagram ≫ 𝟙 W = p := by simp [p]
     classOf (X := kanOvercategoryApexFiber diagram x) (Y := kanOvercategoryApexFiber p x)
        (overcategoryApexFiberChange diagram x (endpoint 0) (𝟙 W) h) ≫
          (overcategoryFiberSectionsIso p x).hom =
       (overcategoryFiberSectionsIso diagram x).hom ≫ classOf
        (X := kanJoinRightMapping (SSet.const x) diagram)
        (Y := kanJoinRightMapping (SSet.const x) p)
        (joinRightMappingChange (SSet.const x) diagram (𝟙 Δ[0]) (endpoint 0) (𝟙 W)
          (by simp) h)) := by
  constructor
  · intro h
    have ht := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ W ↦
      coherentIso.homEquivVertices _ f (stdSimplex.obj₀Equiv.symm 0)) h
    rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply] at ht
    change coherentIso.homEquivVertices _ diagram (stdSimplex.obj₀Equiv.symm 0) =
      coherentIso.homEquivVertices _ diagram (stdSimplex.obj₀Equiv.symm 1) at ht
    simp only [diagram, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at ht
    have h01 : WalkingIso.zero = WalkingIso.one := by simpa using ht
    exact Bool.noConfusion (congrArg WalkingIso.equivBool h01)
  · exact overcategoryFiberSectionsIso_change diagram _ (endpoint 0) (𝟙 W) (by simp)

private abbrev pt : KanHomotopyCategory.{0} := ⟨Δ[0], kanComplex_standardPoint⟩
private abbrev a := WalkingParallelPair.zero
private abbrev b := WalkingParallelPair.one
private def leftArrow : a ⟶ b := WalkingParallelPairHom.left
private def rightArrow : a ⟶ b := WalkingParallelPairHom.right

private abbrev vertex {C : Type} [SmallCategory C] (x : C) : (nerve C) _⦋0⦌ :=
  nerveEquiv.symm x

private abbrev point {C : Type} [SmallCategory C] (x : C) : (Δ[0] : SSet) ⟶ nerve C :=
  SSet.const (vertex x)

private def cone {C : Type} [SmallCategory C] {x y : C} (f : x ⟶ y) :
    (Δ[0] : SSet) ⟶ ordinaryNerveRightMappingSpace x y :=
  SSet.yonedaEquiv.symm ((ordinaryNerveRightMappingVertexEquiv x y).symm f)

private abbrev cones {C : Type} [SmallCategory C] (x y : C) :=
  kanOvercategoryApexFiber (point y) (vertex x)

private def coneClass {C : Type} [SmallCategory C] {x y : C} (f : x ⟶ y) :
    pt ⟶ cones x y :=
  classOf (X := pt) (Y := cones x y) (cone f)

-- A homotopy would give an edge in the constant simplicial set of ordinary arrows.
private theorem distinct : coneClass leftArrow ≠ coneClass rightArrow := by
  intro h
  obtain ⟨H⟩ := (classOf_eq_iff_homotopy (X := pt) (Y := cones a b) _ _).mp h
  let e := ordinaryNerveRightMappingIso a b
  have eq : cone leftArrow ≫ e.hom = cone rightArrow ≫ e.hom := by
    refine (congrArg (· ≫ e.hom) H.h₀.symm).trans (Eq.trans ?_ (congrArg (· ≫ e.hom) H.h₁))
    rw [Category.assoc, Category.assoc]
    let k := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) (𝟙 Δ[1])
    have h0 : stdSimplex.δ 1 ≫ k = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [k, stdSimplex.δ_one_eq_const]
    have h1 : stdSimplex.δ 0 ≫ k = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [k, stdSimplex.δ_zero_eq_const]
    rw [← h0, ← h1, Category.assoc, Category.assoc]
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ _) =
      SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ _)
    rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality]
    rfl
  have he := (cancel_mono e.hom).1 eq
  have hne : WalkingParallelPairHom.left = WalkingParallelPairHom.right :=
    ((ordinaryNerveRightMappingVertexEquiv a b).symm.injective
      (SSet.yonedaEquiv.symm.injective he))
  cases hne

/-- The two parallel arrows give different components even after comparison
with sections of the representable left fibration. -/
theorem parallel_cones_distinct :
    coneClass leftArrow ≠ coneClass rightArrow ∧
    coneClass leftArrow ≫ (overcategoryFiberSectionsIso (point b) (vertex a)).hom ≠
      coneClass rightArrow ≫ (overcategoryFiberSectionsIso (point b) (vertex a)).hom :=
  ⟨distinct, fun h ↦ distinct ((cancel_mono _).1 h)⟩

private abbrev i : Fin 2 := 0
private abbrev j : Fin 2 := 1
private def arrow : i ⟶ j := homOfLE (by decide)

private abbrev sections {C : Type} [SmallCategory C] (x y : C) :=
  kanJoinRightMapping (point x) (point y)

-- Read the walking arrow as a section by putting the parameter on the right.
private def walkingSection : (Δ[0] : SSet) ⟶ joinRightMapping (point i) (point j) := by
  let t := simplicialOvercategoryFiberHomEquiv (point j) (point i) Δ[0] (cone arrow)
  refine (joinRightMappingHomEquiv (point i) (point j) Δ[0]).symm
    ⟨HigherToposTheory.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ snd Δ[0] Δ[0]) ≫ t.val, ?_, ?_⟩
  · rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
      t.property.1, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]
  · rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
      t.property.2]

-- There is only one cone component over the walking arrow.
private theorem walking_image :
    coneClass arrow ≫ (overcategoryFiberSectionsIso (point j) (vertex i)).hom =
      classOf (X := pt) (Y := sections i j) walkingSection := by
  apply (cancel_mono (overcategoryFiberSectionsIso (point j) (vertex i)).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨g, hg⟩ := Quot.mk_surjective
    (classOf (X := pt) (Y := sections i j) walkingSection ≫
      (overcategoryFiberSectionsIso (point j) (vertex i)).inv)
  rw [← hg]
  apply congrArg (classOf (X := pt) (Y := cones i j))
  apply SSet.yonedaEquiv.injective
  apply (ordinaryNerveRightMappingVertexEquiv i j).injective
  exact Subsingleton.elim _ _

variable {C : Type} [SmallCategory C] (F : Fin 2 ⥤ C)

private theorem point_map (k : Fin 2) :
    𝟙 Δ[0] ≫ point k ≫ nerveMap F = point (F.obj k) := by
  rw [Category.id_comp, point, SSet.const_comp, point, vertex, vertex]
  exact congrArg SSet.const (nerveMap_app_mk₀ F k)

private def sectionClass : pt ⟶ sections (F.obj i) (F.obj j) :=
  classOf (X := pt) (Y := sections (F.obj i) (F.obj j))
    (walkingSection ≫ joinRightMappingChange (point i) (point j) (𝟙 _) (𝟙 _) (nerveMap F)
      (point_map F i) (point_map F j))

-- In standard simplex coordinates the cone is the one-arrow chain.
private theorem cone_map :
    (simplicialOvercategoryFiberHomEquiv (point (F.obj j)) (point (F.obj i)) Δ[0]
      (cone (F.map arrow))).val =
    (simplicialOvercategoryFiberHomEquiv (point j) (point i) Δ[0] (cone arrow)).val ≫
      nerveMap F := by
  apply (cancel_epi (HigherToposTheory.simplicialJoinStdIso 0 0).inv).1
  rw [← Category.assoc (HigherToposTheory.simplicialJoinStdIso 0 0).inv _ (nerveMap F)]
  change (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv (SSet.const (vertex (F.obj j)))
        (SSet.const (vertex (F.obj i))) Δ[0] _).val = _
  rw [← rightMappingSpaceStdSimplexEquiv_val, ← rightMappingSpaceStdSimplexEquiv_val]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, cone, cone, ordinaryNerveRightMappingVertexEquiv_symm_edge,
    ordinaryNerveRightMappingVertexEquiv_symm_edge, nerveMap_app_mk₁]

-- Evaluate the actual fiber comparison on that cone before changing parameters.
private theorem join_map :
    cone (F.map arrow) ≫ (overcategoryFiberJoinIso (point (F.obj j)) (vertex (F.obj i))).hom =
    (cone arrow ≫ (overcategoryFiberJoinIso (point j) (vertex i)).hom) ≫
      joinLeftMappingChange (point i) (point j) (𝟙 _) (𝟙 _) (nerveMap F)
        (point_map F i) (point_map F j) := by
  apply (joinLeftMappingHomEquiv (point (F.obj i)) (point (F.obj j)) Δ[0]).injective
  apply Subtype.ext
  rw [joinLeftMappingHomEquiv_change, joinLeftMappingHomEquiv_overcategoryFiberJoinIso,
    joinLeftMappingHomEquiv_overcategoryFiberJoinIso, cone_map]
  simp only [Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
  rw [show HigherToposTheory.simplicialJoinBifunctor.map (𝟙 _ ×ₘ 𝟙 _) = 𝟙 _ from
    HigherToposTheory.simplicialJoinBifunctor.map_id (_, _), Category.id_comp]

private theorem image :
    coneClass (F.map arrow) ≫
      (overcategoryFiberSectionsIso (point (F.obj j)) (vertex (F.obj i))).hom =
      sectionClass F := by
  have hw := walking_image
  simp only [overcategoryFiberSectionsIso_eq, Iso.trans_hom, kanClassIso_hom,
    coneClass, ← Category.assoc] at hw ⊢
  rw [← classOf_comp (Y := cones (F.obj i) (F.obj j)), join_map,
    classOf_comp (Y := kanJoinLeftMapping (point i) (point j)), Category.assoc,
    joinMappingHomotopyIso_naturality, ← Category.assoc,
    classOf_comp (Y := cones i j), hw]
  rfl

/-- Both cones land in the sections obtained by pushing the walking section
along the respective parallel arrows. -/
theorem parallel_cones_sections :
    coneClass leftArrow ≫ (overcategoryFiberSectionsIso (point b) (vertex a)).hom =
      sectionClass (ComposableArrows.mk₁ leftArrow) ∧
    coneClass rightArrow ≫ (overcategoryFiberSectionsIso (point b) (vertex a)).hom =
      sectionClass (ComposableArrows.mk₁ rightArrow) :=
  ⟨image (ComposableArrows.mk₁ leftArrow), image (ComposableArrows.mk₁ rightArrow)⟩

end

end Examples.OvercategoryFiberSections
