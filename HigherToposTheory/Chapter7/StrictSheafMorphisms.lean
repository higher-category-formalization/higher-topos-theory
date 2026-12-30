module

public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter7.SheafStalks
import HigherToposTheory.Chapter7.SpacesPointClasses
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Morphisms of sheaves of spaces from maps of simplicial sheaves

Let `F` and `F'` be simplicial sheaves on a space `X` whose values are Kan complexes. They define
objects of `Shv(X)`, see `Chapter7/StrictSheavesOfSpace.lean`. We show that a map `τ : F ⟶ F'` of
simplicial presheaves defines a morphism of `Shv(X)`.

* `exists_edge_sheafOfDiagram_of_natTrans`: the morphism of `Shv(X)`. It is an equivalence on the
  sections over every open subset `V` for which `F(V) ⟶ F'(V)` is a homotopy equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Arrows

variable {C : Type u} [SmallCategory C] {F F' : C ⥤ SSet.{u}} (τ : F ⟶ F')

/-- A natural transformation of functors on `C` as a functor on `C × [1]`. -/
private def transfDiagram : C × ULift.{u} (Fin 2) ⥤ SSet.{u} :=
  CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj
    ((show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
      ComposableArrows.mk₁ τ)

private theorem prodIntervalIncl_zero_transfDiagram : prodIntervalIncl C 0 ⋙ transfDiagram τ = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun c d f ↦ by
    change (((ComposableArrows.mk₁ τ).map (𝟙 0)).app c ≫ F.map f) = 𝟙 _ ≫ F.map f ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

private theorem prodIntervalIncl_one_transfDiagram : prodIntervalIncl C 1 ⋙ transfDiagram τ = F' :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun c d f ↦ by
    change (((ComposableArrows.mk₁ τ).map (𝟙 1)).app c ≫ F'.map f) = 𝟙 _ ≫ F'.map f ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

private theorem transfDiagram_map_prodIntervalArrow (c : C) :
    (transfDiagram τ).map (prodIntervalArrow c) = τ.app c := by
  change τ.app c ≫ F'.map (𝟙 c) = τ.app c
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem transfDiagram_kanComplex (hF : ∀ c, (F.obj c).KanComplex)
    (hF' : ∀ c, (F'.obj c).KanComplex) : ∀ a, ((transfDiagram τ).obj a).KanComplex := by
  rintro ⟨c, ⟨i⟩⟩
  fin_cases i
  · exact hF c
  · exact hF' c

private theorem strictKanDiagramNerve_eq_of_eq {G G' : C ⥤ SSet.{u}} (h : G = G')
    (hG : ∀ a, (G.obj a).KanComplex) (hG' : ∀ a, (G'.obj a).KanComplex) :
    strictKanDiagramNerve G hG = strictKanDiagramNerve G' hG' := by
  subst h
  rfl

end Arrows

variable {X : Type u} [TopologicalSpace X] {F F' : (Opens X)ᵒᵖ ⥤ SSet.{u}}

/-- **Morphisms of `Shv(X)` from maps of simplicial sheaves.** Let `F` and `F'` be presheaves of Kan
complexes on `X` which satisfy the sheaf condition, and let `τ : F ⟶ F'` be a natural
transformation. It defines a morphism of `Shv(X)`, which is an equivalence on the sections over
every open subset `V` for which `F(V) ⟶ F'(V)` is a homotopy equivalence. -/
theorem exists_edge_sheafOfDiagram_of_natTrans (hF : ∀ V, (F.obj V).KanComplex)
    (hF' : ∀ V, (F'.obj V).KanComplex) (hs : IsSheaf (strictPresheafDiagramOfSpace F hF))
    (hs' : IsSheaf (strictPresheafDiagramOfSpace F' hF')) (τ : F ⟶ F') :
    ∃ f : Edge (sheafOfDiagram _ hs) (sheafOfDiagram _ hs'), ∀ V : Opens (ULift.{u + 1} X),
      HasSimplicialHomotopyInverse
        (τ.app (op ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V))) →
      IsIso (homMk (sheafValueMap f V)) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let K := transfDiagram τ
  have hK := transfDiagram_kanComplex τ hF hF'
  let H : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (nerveOpLiftIso φ).hom ▷ Δ[1] ≫ strictKanArrowDiagram K hK
  have h₀ : ι₀ ≫ H = strictPresheafDiagramOfSpace F hF := by
    rw [SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
    exact congrArg (_ ≫ ·) (strictKanDiagramNerve_eq_of_eq (prodIntervalIncl_zero_transfDiagram τ)
      _ _)
  have h₁ : ι₁ ≫ H = strictPresheafDiagramOfSpace F' hF' := by
    rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
    exact congrArg (_ ≫ ·) (strictKanDiagramNerve_eq_of_eq (prodIntervalIncl_one_transfDiagram τ)
      _ _)
  let : ((ihom (nerve (Opens (ULift.{u + 1} X))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let ι := (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι
  let e : Edge (ι.app (op ⦋0⦌) (sheafOfDiagram _ hs)) (ι.app (op ⦋0⦌) (sheafOfDiagram _ hs')) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      ((cylinder_endpoint_vertex H 1).trans (congrArg (functionSpaceVertexEquiv _ _) h₀))
      ((cylinder_endpoint_vertex H 0).trans (congrArg (functionSpaceVertexEquiv _ _) h₁))
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
    (sheafObjects (ULift.{u + 1} X) spaces.{u})).ordinary
  obtain ⟨g, hg⟩ := ff.map_surjective (X := HomotopyCategory.mk (sheafOfDiagram _ hs))
    (Y := HomotopyCategory.mk (sheafOfDiagram _ hs')) (homMk e)
  obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  refine ⟨f, fun V hV ↦ ?_⟩
  let ev := evalAtVertex (posetOpVertex V) spaces.{u}
  have h₂ : homMk (f.map (ι ≫ ev)) = homMk (e.map ev) :=
    congrArg (mapHomotopyCategory ev).map hg
  have h₃ : (e.map ev).edge = (spacesEdgeOfHom
      ((strictKanDiagram K hK).map (prodIntervalArrow (op (φ V))))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← lift_vertex_strictKanArrowDiagram, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    refine (congrArg (· ≫ ev) (Equiv.symm_apply_apply _ _)).trans ((comp_evalAtVertex _ _).trans ?_)
    rw [uncurry_curry, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rfl
  have h₄ : IsIso (homMk (f.map (ι ≫ ev))) := by
    rw [h₂]
    refine isIso_homMk_of_edge_eq _ _ h₃.symm (isIso_homMk_spacesEdgeOfHom _ ?_)
    change HasSimplicialHomotopyInverse (K.map _)
    rwa [transfDiagram_map_prodIntervalArrow]
  exact isIso_homMk_of_edge_eq _ _ rfl h₄

end

end HigherToposTheory
