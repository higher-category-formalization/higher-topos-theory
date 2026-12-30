module

public import HigherToposTheory.Chapter6.PresheafConnectivityDetection
public import HigherToposTheory.Chapter6.PresheafConeDetection
public import HigherToposTheory.Chapter6.RelativePairEquality
import all HigherToposTheory.Chapter6.PresheafConeDetection
import all HigherToposTheory.Chapter6.RelativePairCone
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Pointwise detection of connectivity (HTT Lemma 6.5.3.10, printed p. 679)

For a relative zero-type, detect equality of arrows via existence of a map
of two-point cones to its subterminal diagonal. On mapping spaces this is
joint injectivity on components. Applied to the relative truncation tests
for the sphere evaluations, this detects connectivity at the original index.
-/

public section
open CategoryTheory Opposite SSet
open scoped Simplicial
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

universe u
namespace HigherToposTheory.presheaves
noncomputable section
open RelativePairCone (pair)
open GroupoidResolution (edgeToMappingVertex rightMappingComponentsEquiv
  rightMappingComponentsEquiv_edgeToMappingVertex)

private theorem nonempty_edge_change {K D E : SSet.{u}} (p : K ⟶ D) (F : D ⟶ E)
    {q : K ⟶ E} (h : p ≫ F = q) (v w : (simplicialOvercategory p) _⦋0⦌) :
    let m := simplicialOvercategoryChange p (𝟙 K) F ((Category.id_comp _).trans h)
    let m' := simplicialOvercategoryChange p (𝟙 K) F (Category.id_comp _)
    Nonempty (Edge (m.app (op ⦋0⦌) v) (m.app (op ⦋0⦌) w)) →
      Nonempty (Edge (m'.app (op ⦋0⦌) v) (m'.app (op ⦋0⦌) w)) := by
  subst q
  exact id

private theorem component_map {D E : SSet.{u}} (F : D ⟶ E) {v w : D _⦋0⦌} (f : Edge v w) :
    mapπ₀ (rightMappingSpaceMap F v w) (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex f))) =
      π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex (f.map F))) := by
  rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp]
  apply congrArg π₀.mk
  apply congrArg SSet.yonedaEquiv
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceMap_homEquiv, edgeToMappingVertex, edgeToMappingVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [GroupoidResolution.joinEdge, Category.assoc, SSet.yonedaEquiv_symm_comp, Edge.map_edge]

variable {C : SSet.{u}} (b : (presheaves C) _⦋0⦌)
local notation "D" => simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)

/-- Pointwise equality in the homotopy categories suffices when the target
is a relative zero-type. -/
theorem homMk_eq_of_evaluation {v w : D _⦋0⦌} (hw : IsTruncatedObject 0 w) (f g : Edge v w)
    (h : ∀ x : C _⦋0⦌, let F := pointSliceMap (evaluation x) b
      homMk (f.map F) = homMk (g.map F)) : homMk f = homMk g := by
  let := quasicategory_simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
  apply (RelativePairCone.homMk_eq_iff f g).2
  apply (nonempty_edge_pair_iff w (RelativePairCone.subterminal_pair_id hw)).2
  intro x
  let F := pointSliceMap (evaluation x) b
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  apply nonempty_edge_change (SSet.const w) F (SSet.const_comp w F)
  change Nonempty (Edge ((RelativePairCone.map F w).app _ (pair f g))
    ((RelativePairCone.map F w).app _ (pair (Edge.id w) (Edge.id w))))
  rw [RelativePairCone.map_pair, RelativePairCone.map_pair, Edge.map_id]
  exact (RelativePairCone.homMk_eq_iff _ _).1 (h x)

/-- Joint injectivity for the actual induced maps on right mapping spaces. -/
theorem component_eq_of_evaluation (v w : D _⦋0⦌) (hw : IsTruncatedObject 0 w)
    (s t : π₀ (rightMappingSpace v w))
    (h : ∀ x : C _⦋0⦌, let m := rightMappingSpaceMap (pointSliceMap (evaluation x) b) v w
      mapπ₀ m s = mapπ₀ m t) : s = t := by
  let := quasicategory_simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
  have rep (r : π₀ (rightMappingSpace v w)) :
      ∃ f : Edge v w, r = π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex f)) := by
    obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (rightMappingComponentsEquiv v w r)
    change Edge v w at f
    refine ⟨f, (rightMappingComponentsEquiv v w).injective ?_⟩
    exact hf.symm.trans (rightMappingComponentsEquiv_edgeToMappingVertex f).symm
  obtain ⟨f, rfl⟩ := rep s
  obtain ⟨g, rfl⟩ := rep t
  apply (rightMappingComponentsEquiv v w).injective
  rw [rightMappingComponentsEquiv_edgeToMappingVertex, rightMappingComponentsEquiv_edgeToMappingVertex]
  apply homMk_eq_of_evaluation b hw
  intro x
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  have hx := h x
  dsimp only at hx ⊢
  rw [component_map, component_map] at hx
  rw [← rightMappingComponentsEquiv_edgeToMappingVertex,
    ← rightMappingComponentsEquiv_edgeToMappingVertex, hx]

/-- Objectwise-to-presheaf step of HTT 6.5.3.10, including bottom and infinity. -/
theorem isNConnective_of_evaluation {a b : (presheaves C) _⦋0⦌} (f : Edge a b)
    (n : WithBot (WithTop ℕ)) (h : ∀ x, IsNConnective n (f.map (evaluation x))) :
    IsNConnective n f :=
  isNConnective_of_evaluation_of_components f (component_eq_of_evaluation a) n h

end
end HigherToposTheory.presheaves
