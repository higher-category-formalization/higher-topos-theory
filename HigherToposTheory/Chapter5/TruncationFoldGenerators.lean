module

public import HigherToposTheory.Chapter5.TruncationFoldFamily

import Mathlib.Logic.Small.Set

/-! Reduction from coherent fold families to small generating families of original arrows. -/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory
namespace TruncationReflection

noncomputable section

/-- A colimit presentation of a class of arrows by a small family, computed in the
original arrow quasicategory. -/
structure SmallArrowColimitGenerators {C : SSet.{u}} (S₀ S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    Prop where
  small : Small.{w} ↥S₀
  subset : S₀ ⊆ S
  presents {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : f ∈ S) :
    ∃ (K : SSet.{u}) (_ : FunctorToTypes.Small.{w} K)
      (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      IsColimitDiagram q ∧
      (∀ x : K _⦋0⦌, edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S₀) ∧
      edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) = f

/-- A small family of colimit-generating vertices gives original arrow-colimit generators
for the coherent fold family. The supplied presentations retain the original apex vertices. -/
theorem smallArrowColimitGenerators_of_foldFamily {K C : SSet.{u}} [C.Quasicategory]
    (F : ConstantColimitFold K (functorSimplicialSet C C)
      ((functorSimplicialSetVertexEquiv C C).symm (𝟙 C)))
    (h : ∀ x : C _⦋0⦌, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = SSet.const x ∧ IsColimitDiagram q)
    (hC : ∀ (J : SSet.{u}), FunctorToTypes.Small.{w} J → ∀ (d : J ⟶ C),
      ∃ r : simplicialRightCone J ⟶ C,
        simplicialRightConeDiagram.app J ≫ r = d ∧ IsColimitDiagram r)
    {G : Type w} (g : G → C _⦋0⦌)
    (hgen : ∀ x : C _⦋0⦌, ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J)
      (r : simplicialRightCone J ⟶ C), IsColimitDiagram r ∧
      r.app (op ⦋0⦌) (simplicialRightConeVertex J) = x ∧
      (∀ j : J _⦋0⦌, ((simplicialRightConeDiagram.app J ≫ r).app (op ⦋0⦌) j) ∈ Set.range g)) :
    SmallArrowColimitGenerators.{u,w}
      (Set.range (fun a ↦ edgeOfArrowVertex ((F.arrowFamily).app (op ⦋0⦌) (g a))))
      (Set.range (fun x ↦ edgeOfArrowVertex ((F.arrowFamily).app (op ⦋0⦌) x))) := by
  refine ⟨inferInstance, fun _ ⟨a, ha⟩ ↦ ⟨g a, ha⟩, ?_⟩
  intro f hf
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨J, hJ, r, hr, hrx, hrgen⟩ := hgen x
  refine ⟨J, hJ, r ≫ F.arrowFamily, F.arrowFamily_preserves_colimit h (hC J hJ) r hr, ?_, ?_⟩
  · intro j
    obtain ⟨a, ha⟩ := hrgen j
    exact ⟨a, congrArg (fun v ↦ edgeOfArrowVertex ((F.arrowFamily).app (op ⦋0⦌) v)) ha⟩
  · exact congrArg (fun v ↦ edgeOfArrowVertex ((F.arrowFamily).app (op ⦋0⦌) v)) hrx

/-- The small family and the class it generates by original arrow colimits have the same
local objects. -/
theorem isLocal_iff_isLocal_of_smallArrowColimitGenerators {C : SSet.{u}} [C.Quasicategory]
    {S₀ S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    (hS : SmallArrowColimitGenerators.{u,w} S₀ S) (z : C _⦋0⦌) :
    LocalEquivalences.IsLocal S z ↔ LocalEquivalences.IsLocal S₀ z := by
  constructor
  · rw [LocalEquivalences.isLocal_iff_nativePrecomposition,
      LocalEquivalences.isLocal_iff_nativePrecomposition]
    exact fun h f hf ↦ h f (hS.subset hf)
  · intro hz
    apply (LocalEquivalences.isLocal_iff_nativePrecomposition S z).2
    intro f hf
    obtain ⟨K, hK, q, hq, hBase, rfl⟩ := hS.presents hf
    have hs := LocalEquivalences.isStronglySaturated_nativeLocalEquivalences hC S₀
    exact (hs.colimit hK hq (fun x w hw ↦ hw _ (hBase x))) z
      ((LocalEquivalences.isLocal_iff_nativePrecomposition S₀ z).1 hz)

end

end TruncationReflection
end HigherToposTheory
