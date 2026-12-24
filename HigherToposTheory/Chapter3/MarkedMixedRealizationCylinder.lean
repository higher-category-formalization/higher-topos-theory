module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationReedy
public import LeanFormalizations.CompleteSegalSpaces.NativeRowwiseKanEquivalences
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MorphismProperty MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)

/-- The relative cylinder is formed in actual simplicial spaces and
retains the other endpoint as a map from the original source. -/
def rowwiseMappingCylinder : SimplicialObject SSet.{u} :=
  pushout (verticalIntervalEndpoint X 1) f

/-- The source enters at the zero endpoint of the vertical interval. -/
def rowwiseMappingCylinderIn : X ⟶ rowwiseMappingCylinder f :=
  verticalIntervalEndpoint X 0 ≫ pushout.inl _ _

/-- The target enters by the original pushout coprojection. -/
def rowwiseMappingCylinderTarget : Y ⟶ rowwiseMappingCylinder f :=
  pushout.inr _ _

/-- The original map is recovered by retracting the interval onto the target. -/
def rowwiseMappingCylinderOut : rowwiseMappingCylinder f ⟶ Y :=
  pushout.desc (verticalIntervalProjection X ≫ f) (𝟙 Y) (by
    simp only [verticalIntervalEndpoint_projection_assoc, Category.comp_id])

@[reassoc]
theorem rowwiseMappingCylinderIn_out :
    rowwiseMappingCylinderIn f ≫ rowwiseMappingCylinderOut f = f := by
  change verticalIntervalEndpoint X 0 ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = f
  simp only [pushout.inl_desc, verticalIntervalEndpoint_projection_assoc]

@[reassoc]
theorem rowwiseMappingCylinderTarget_out :
    rowwiseMappingCylinderTarget f ≫ rowwiseMappingCylinderOut f = 𝟙 Y :=
  pushout.inr_desc _ _ _

/-- Target inclusion is rowwise anodyne by the actual pushout square. -/
theorem anodyneExtensions_rowwiseMappingCylinderTarget (d : SimplexCategoryᵒᵖ) :
    SSet.anodyneExtensions ((rowwiseMappingCylinderTarget f).app d) := by
  apply SSet.anodyneExtensions.of_isPushout
    (((CategoryTheory.evaluation _ SSet.{u}).obj d).map_isPushout
      (IsPushout.of_hasPushout (verticalIntervalEndpoint X 1) f)).flip
  change SSet.anodyneExtensions (SSet.ι₁ (X := X.obj d))
  exact rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions_terminalCylinderEndpoint (X.obj d))

/-- The source is monic even when the original map identifies simplices:
the zero endpoints are disjoint from the ones attached to the target. -/
theorem mono_rowwiseMappingCylinderIn_app (d : SimplexCategoryᵒᵖ) :
    Mono ((rowwiseMappingCylinderIn f).app d) := by
  classical
  apply (NatTrans.mono_iff_mono_app _).2
  intro e
  apply (mono_iff_injective _).2
  intro x x' h
  let E := ((CategoryTheory.evaluation _ SSet.{u}).obj d) ⋙
    ((CategoryTheory.evaluation _ (Type u)).obj e)
  let q := IsPushout.of_hasPushout (verticalIntervalEndpoint X 1) f
  let s := q.map E
  let z (b : Fin 2) : (Δ[1] : SSet.{u}).obj e := SSet.stdSimplex.const 1 b e
  have hz (b : Fin 2) (y : E.obj X) : E.map (verticalIntervalEndpoint X b) y =
      ((y, z b) : E.obj (verticalIntervalCylinder X)) := by
    rfl
  let l : E.obj (verticalIntervalCylinder X) ⟶ Option ((X.obj d).obj e) :=
    ↾fun (x, t) ↦ if t = z 0 then some x else none
  let r : E.obj Y ⟶ Option ((X.obj d).obj e) := ↾fun _ ↦ none
  have hw : E.map (verticalIntervalEndpoint X 1) ≫ l = E.map f ≫ r := by
    apply ConcreteCategory.hom_ext
    intro y
    change l (E.map (verticalIntervalEndpoint X 1) y) = none
    rw [hz]
    have hne : z 1 ≠ z 0 := by
      intro hz
      have hh := congrArg (fun t : (Δ[1] : SSet.{u}).obj e ↦ (SSet.stdSimplex.objEquiv t).toOrderHom 0) hz
      change (1 : Fin 2) = 0 at hh
      exact (by decide : (1 : Fin 2) ≠ 0) hh
    simp [l, hne]
  let p := s.desc l r hw
  have hl : E.map (pushout.inl (verticalIntervalEndpoint X 1) f) ≫ p = l :=
    s.inl_desc l r hw
  have hv : E.map (rowwiseMappingCylinderIn f) ≫ p =
      (↾some : E.obj X ⟶ Option ((X.obj d).obj e)) := by
    change E.map (verticalIntervalEndpoint X 0 ≫ pushout.inl _ _) ≫ p = _
    rw [E.map_comp, Category.assoc, hl]
    apply ConcreteCategory.hom_ext
    intro y
    change l (E.map (verticalIntervalEndpoint X 0) y) = some y
    rw [hz]
    simp [l]
  have hh := congrArg p h
  exact Option.some.inj ((ConcreteCategory.congr_hom hv x).symm.trans (hh.trans (ConcreteCategory.congr_hom hv x')))

/-- A rowwise geometric equivalence factors through two rowwise
Kan-anodyne maps into its original mapping cylinder. -/
theorem anodyneExtensions_rowwiseMappingCylinderIn
    (hf : ∀ d, simplicialGeometricWeakEquivalences (f.app d)) (d : SimplexCategoryᵒᵖ) :
    SSet.anodyneExtensions ((rowwiseMappingCylinderIn f).app d) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let j := (rowwiseMappingCylinderTarget f).app d
  let p := (rowwiseMappingCylinderOut f).app d
  let i := (rowwiseMappingCylinderIn f).app d
  have h₀ : j ≫ p = 𝟙 (Y.obj d) := NatTrans.congr_app (rowwiseMappingCylinderTarget_out f) d
  have h₁ : i ≫ p = f.app d := NatTrans.congr_app (rowwiseMappingCylinderIn_out f) d
  have hj : W j := ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
    (anodyneExtensions_rowwiseMappingCylinderTarget f d)).2
  have hid : W (𝟙 (Y.obj d)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
  have hp : W p := W.of_precomp j p hj (h₀.symm ▸ hid)
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
    ⟨mono_rowwiseMappingCylinderIn_app f d, W.of_postcomp i p hp (h₁.symm ▸ hf d)⟩

end

end HigherToposTheory
