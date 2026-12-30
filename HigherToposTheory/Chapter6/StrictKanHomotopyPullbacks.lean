module

public import HigherToposTheory.Chapter3.RelativeNerveFunctoriality
public import HigherToposTheory.Chapter4.StrictKanLimitCones
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter6.LTopLimits
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Homotopy pullbacks of strict diagrams of Kan complexes

A strict diagram of Kan complexes gives a cone in the ∞-category `spaces`.

- `isLimitDiagram_strictKanCone_iff_of_natTrans`: a natural transformation whose components are
  homotopy equivalences does not change whether this cone is a limit cone.
- `isLimitDiagram_strictKanCone_square_of_homotopyPullback`: a strict commutative square, one of
  whose maps to the lower right corner is a Kan fibration, gives a limit cone if the map from the
  upper left corner to the strict pullback is a homotopy equivalence.

The second statement follows from the first and from the case of a strict pullback square along a
Kan fibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C] {K : SSet.{u}}

private theorem relativeNerveZigzag {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex)
    (hη : ∀ c, HasSimplicialHomotopyInverse (η.app c)) :
    LeftFibrationCovariantZigzag (Over.mk (relativeNerveProjection F))
      (Over.mk (relativeNerveProjection G)) := by
  refine .of_vertexFibres (Over.homMk (relativeNerveMap η) (relativeNerveMap_projection η))
    (leftFibrations_relativeNerveProjection F hF) (leftFibrations_relativeNerveProjection G hG)
    fun v ↦ ?_
  obtain ⟨c, rfl⟩ : ∃ c : C, v = SSet.const (nerveEquiv.symm c) := by
    let x : ComposableArrows C 0 := SSet.yonedaEquiv v
    refine ⟨nerveEquiv x, SSet.yonedaEquiv.injective ?_⟩
    have h : (nerveEquiv.symm (nerveEquiv x) : (nerve C) _⦋0⦌) = SSet.yonedaEquiv v :=
      nerveEquiv.symm_apply_apply x
    exact h.symm.trans (SSet.yonedaEquiv_const (X := nerve C) (nerveEquiv.symm (nerveEquiv x))).symm
  have h : (relativeNerveFiberIso F c).inv ≫ ((Over.pullback
        (SSet.const (nerveEquiv.symm c) : (Δ[0] : SSet.{u}) ⟶ nerve C)).map
      (Over.homMk (U := Over.mk (relativeNerveProjection F))
        (V := Over.mk (relativeNerveProjection G)) (relativeNerveMap η)
        (relativeNerveMap_projection η))).left = η.app c ≫ (relativeNerveFiberIso G c).inv := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ relativeNerveMap η)
        (isPullback_relativeNerveFiber F c).isoPullback_hom_fst).trans ?_)
      exact (relativeNerveFiberInclusion_naturality η c).symm.trans ((congrArg (η.app c ≫ ·)
        (isPullback_relativeNerveFiber G c).isoPullback_hom_fst).symm.trans
          (Category.assoc _ _ _).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h' := (Iso.inv_comp_eq _).1 h
  rw [h']
  have := simplicialGeometricWeakEquivalences_of_homotopyInverse (hη c)
  exact (MorphismProperty.cancel_left_of_respectsIso simplicialGeometricWeakEquivalences _ _).2
    ((MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences _ _).2 this)

/-- Whether the cone in `spaces` of a strict diagram of Kan complexes is a limit cone does not
change under a natural transformation whose components are homotopy equivalences. -/
theorem isLimitDiagram_strictKanCone_iff_of_natTrans (κ : simplicialLeftCone K ⟶ nerve C)
    {F G : C ⥤ SSet.{u}} (η : F ⟶ G) (hF : ∀ c, (F.obj c).KanComplex)
    (hG : ∀ c, (G.obj c).KanComplex) (hη : ∀ c, HasSimplicialHomotopyInverse (η.app c)) :
    IsLimitDiagram (strictKanCone κ F hF) ↔ IsLimitDiagram (strictKanCone κ G hG) := by
  rw [isLimitDiagram_strictKanCone_iff, isLimitDiagram_strictKanCone_iff]
  exact (relativeNerveZigzag η hF hG hη).sectionRestriction_iff κ _

/-- The components of the comparison of a square with the strict pullback. -/
private def squareComparisonApp (H G : SquarePoset.{u} ⥤ SSet.{u})
    (c₀₀ : H.obj ⟨(0, 0)⟩ ⟶ G.obj ⟨(0, 0)⟩) (c₁₀ : H.obj ⟨(1, 0)⟩ ⟶ G.obj ⟨(1, 0)⟩)
    (c₀₁ : H.obj ⟨(0, 1)⟩ ⟶ G.obj ⟨(0, 1)⟩) (c₁₁ : H.obj ⟨(1, 1)⟩ ⟶ G.obj ⟨(1, 1)⟩)
    (a : SquarePoset.{u}) : H.obj a ⟶ G.obj a :=
  match a with
  | ⟨(0, 0)⟩ => c₀₀
  | ⟨(1, 0)⟩ => c₁₀
  | ⟨(0, 1)⟩ => c₀₁
  | ⟨(1, 1)⟩ => c₁₁

/-- **Homotopy pullbacks of Kan complexes are limits in spaces.** A strict commutative square of Kan
complexes, in which `g₁` is a Kan fibration, gives a limit cone in `spaces` if the map from the
upper left corner to the strict pullback is a homotopy equivalence. -/
theorem isLimitDiagram_strictKanCone_square_of_homotopyPullback (H : SquarePoset.{u} ⥤ SSet.{u})
    (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hg : Fibration (H.map g₁)) (c : H.obj ⟨(0, 0)⟩ ⟶ pullback (H.map g₁) (H.map g₂))
    (hc : HasSimplicialHomotopyInverse c) (h₁ : c ≫ pullback.fst _ _ = H.map f₁)
    (h₂ : c ≫ pullback.snd _ _ = H.map f₂) :
    IsLimitDiagram (strictKanCone squareConeChart.{u} H hH) := by
  let f := H.map g₁
  let g := H.map g₂
  have := hH ⟨(1, 0)⟩
  have := hH ⟨(0, 1)⟩
  have := hH ⟨(1, 1)⟩
  have : Fibration f := hg
  have : Fibration (pullback.snd f g) := kanFibration_pullback_snd f g
  have : (pullback f g).KanComplex := isFibrant_of_fibration (pullback.snd f g)
  let G := strictSquareDiagram (pullback.fst f g) (pullback.snd f g) f g pullback.condition
  have hG : ∀ a, (G.obj a).KanComplex := strictSquareDiagram_kanComplex _ _ _ _ _
  let app := squareComparisonApp H G c (𝟙 _) (𝟙 _) (𝟙 _)
  have e₁ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) :
      app ⟨(0, 0)⟩ ≫ G.map h = H.map h ≫ app ⟨(1, 0)⟩ := by
    obtain rfl : h = f₁ := Subsingleton.elim _ _
    refine (congrArg (c ≫ ·) (strictSquareDiagram_map₁ _ _ _ _ _ _)).trans ?_
    exact h₁.trans (Category.comp_id _).symm
  have e₂ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩) :
      app ⟨(0, 0)⟩ ≫ G.map h = H.map h ≫ app ⟨(0, 1)⟩ := by
    obtain rfl : h = f₂ := Subsingleton.elim _ _
    refine (congrArg (c ≫ ·) (strictSquareDiagram_map₂ _ _ _ _ _ _)).trans ?_
    exact h₂.trans (Category.comp_id _).symm
  have e₃ (h : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
      app ⟨(1, 0)⟩ ≫ G.map h = H.map h ≫ app ⟨(1, 1)⟩ := by
    obtain rfl : h = g₁ := Subsingleton.elim _ _
    refine (Category.id_comp _).trans ((strictSquareDiagram_map₃ _ _ _ _ _ _).trans ?_)
    exact (Category.comp_id _).symm
  have e₄ (h : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
      app ⟨(0, 1)⟩ ≫ G.map h = H.map h ≫ app ⟨(1, 1)⟩ := by
    obtain rfl : h = g₂ := Subsingleton.elim _ _
    refine (Category.id_comp _).trans ((strictSquareDiagram_map₄ _ _ _ _ _ _).trans ?_)
    exact (Category.comp_id _).symm
  have eid (a : SquarePoset.{u}) (h : a ⟶ a) : app a ≫ G.map h = H.map h ≫ app a := by
    rw [Subsingleton.elim h (𝟙 a), G.map_id, H.map_id, Category.comp_id, Category.id_comp]
  have e₅ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
      app ⟨(0, 0)⟩ ≫ G.map h = H.map h ≫ app ⟨(1, 1)⟩ := by
    rw [Subsingleton.elim h (f₁ ≫ g₁), G.map_comp, H.map_comp, reassoc_of% e₁ f₁, e₃ g₁,
      Category.assoc]
  let η : H ⟶ G :=
    { app := app
      naturality := by
        intro a b h
        symm
        rcases a with ⟨⟨a₁, a₂⟩⟩
        rcases b with ⟨⟨b₁, b₂⟩⟩
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
          first
          | exact (not_le_squarePoset (by decide) (leOfHom h)).elim
          | exact eid _ h
          | exact e₁ h
          | exact e₂ h
          | exact e₃ h
          | exact e₄ h
          | exact e₅ h }
  refine (isLimitDiagram_strictKanCone_iff_of_natTrans _ η hH hG ?_).2
    (isLimitDiagram_strictKanCone_square G hG f₁ f₂ g₁ g₂ ?_ (.inl ?_))
  · rintro ⟨⟨a₁, a₂⟩⟩
    fin_cases a₁ <;> fin_cases a₂
    · exact hc
    all_goals exact hasSimplicialHomotopyInverse_of_isIso (𝟙 _)
  · rw [strictSquareDiagram_map₁, strictSquareDiagram_map₂, strictSquareDiagram_map₃,
      strictSquareDiagram_map₄]
    exact .of_hasPullback f g
  · rw [strictSquareDiagram_map₃]
    exact hg

end

end HigherToposTheory
