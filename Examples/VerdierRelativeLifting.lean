module

import HigherToposTheory.Chapter7.VerdierRelativeLifting
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.Isofibrations

/-!
# A moving DHI Proposition 5.6 square

The coefficient map selects vertex zero in the coherent interval, and the supplied family is
its actual forward edge. The original (K) is the source vertex inclusion. The terminal
endpoint has label one over the identity of the represented object. Thus every split
refinement on the trivial topology still needs the relative homotopy.
-/


open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory.HypercoverFiniteRefinement HigherToposTheory.StrictLocalLifting
open HigherToposTheory.LocalModelStructure
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.VerdierRelativeLifting.MovingExample

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (X : C)

abbrev point := (Δ[0] : SSet.{u})
abbrev interval := (Δ[1] : SSet.{u})
abbrev walk := coherentIso.{u}
abbrev firstVertex : point ⟶ interval := stdSimplex.δ 1
abbrev forward : interval ⟶ walk := SSet.yonedaEquiv.symm coherentIso.hom.edge
abbrev chosenVertex : point ⟶ walk := SSet.const coherentIso.x₀

abbrev F : Cᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj point
abbrev G : Cᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj walk
abbrev f : (F : Cᵒᵖ ⥤ SSet.{u}) ⟶ G := (Functor.const _).map chosenVertex
abbrev U := representableSSet X

/-- The family fixes the source of the coherent interval. -/
def topFamily : presheafTensor (U X) point ⟶ F where
  app T := snd ((U X).obj T) point
  naturality T V g := by
    change (U X).map g ▷ point ≫ snd ((U X).obj V) point = snd ((U X).obj T) point ≫ 𝟙 point
    simp

/-- The actual supplied family moves to the other coherent vertex. -/
def bottomFamily : presheafTensor (U X) interval ⟶ G where
  app T := snd ((U X).obj T) interval ≫ forward
  naturality T V g := by
    change (U X).map g ▷ interval ≫ snd ((U X).obj V) interval ≫ forward =
      (snd ((U X).obj T) interval ≫ forward) ≫ 𝟙 walk
    simp

theorem inputSquare :
    topFamily X ≫ f = presheafTensorMapRight (U X) firstVertex ≫ bottomFamily X := by
  ext T : 2
  change snd ((U X).obj T) point ≫ chosenVertex =
    ((U X).obj T ◁ firstVertex) ≫ snd ((U X).obj T) interval ≫ forward
  simp only [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]

theorem coefficientLocalEquivalence (J : GrothendieckTopology C) :
    IsLocalEquivalence J (f : (F : Cᵒᵖ ⥤ SSet.{u}) ⟶ G) := by
  apply diagramWeakEquivalences_le_localEquivalences J
  intro T
  change simplicialGeometricWeakEquivalences chosenVertex
  exact simplicialGeometricWeakEquivalences_of_isWeaklyContractible chosenVertex
    (isWeaklyContractible_stdSimplex ⦋0⦌) coherentIso_isWeaklyContractible

/-- The strict lower equation is impossible even after refinement in the trivial topology.
The source at degree zero is nonempty because the refinement is locally acyclic. -/
theorem no_strict_bottom {W : Cᵒᵖ ⥤ SSet.{u}} (q r : W ⟶ U X)
    (hq : StrictLocalAcyclic (⊥ : GrothendieckTopology C) q)
    (ℓ : presheafTensor W interval ⟶ F) :
    ℓ ≫ f ≠ presheafTensorMapLeft r interval ≫ bottomFamily X := by
  let v : point ⟶ (U X).obj (op X) := SSet.yonedaEquiv.symm (𝟙 X)
  let e : (∂Δ[0] : SSet.{u}) ⟶ W.obj (op X) :=
    (SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot :
      IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).to _
  obtain ⟨S, hS, hl⟩ := (locallyLift_iff_exists (⊥ : GrothendieckTopology C) _ q).1 (hq 0)
    X e v SSet.boundary.hom_ext₀
  rw [GrothendieckTopology.bot_covering] at hS
  obtain ⟨l, _, _⟩ := hl (𝟙 X) (by simp [hS])
  let x := SSet.yonedaEquiv l
  let z : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  intro h
  have eq := congrArg (fun k : presheafTensor W interval ⟶ G ↦
    (k.app (op X)).app (op ⦋0⦌) ⟨x, z⟩) h
  change coherentIso.x₀ = forward.app (op ⦋0⦌) z at eq
  have hz : forward.app (op ⦋0⦌) z = coherentIso.x₁ := by
    have hEnd : stdSimplex.δ (0 : Fin 2) ≫ forward = SSet.const coherentIso.x₁ := by
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm,
        coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
    exact congrArg (fun k : point ⟶ walk ↦ k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEnd
  exact coherentIso_x₀_ne_x₁ (eq.trans hz)

/-- The split refinement has genuinely distinct homotopy endpoints and an exactly fixed side. -/
theorem exists_movingHomotopy :
    ∃ (W : Cᵒᵖ ⥤ SSet.{u}) (q r : W ⟶ U X)
      (ℓ : presheafTensor W interval ⟶ F)
      (H : presheafTensor W (relativeCylinder firstVertex) ⟶ G),
      IsSplitHypercover (⊥ : GrothendieckTopology C) q ∧ r = q ∧
      presheafTensorMapRight W firstVertex ≫ ℓ = presheafTensorMapLeft r point ≫ topFamily X ∧
      presheafTensorMapRight W (initialEnd firstVertex) ≫ H = ℓ ≫ f ∧
      presheafTensorMapRight W (terminalEnd firstVertex) ≫ H =
        presheafTensorMapLeft r interval ≫ bottomFamily X ∧
      presheafTensorMapRight W (fixedSide firstVertex) ≫ H =
        presheafTensorMapLeft r point ≫ topFamily X ≫ f ∧
      presheafTensorMapRight W (initialEnd firstVertex) ≫ H ≠
        presheafTensorMapRight W (terminalEnd firstVertex) ≫ H := by
  obtain ⟨W, q, r, ℓ, H, hq, hr, hℓ, h₀, h₁, hK⟩ :=
    exists_split_refinement_relativeLift (⊥ : GrothendieckTopology C) (𝟙 (U X))
      StrictLocalAcyclic.id f (coefficientLocalEquivalence _)
      (fun _ ↦ LeanFormalizations.Quasicategories.kanComplex_standardPoint)
      (fun _ ↦ coherentIso_kanComplex) firstVertex (topFamily X) (bottomFamily X) (inputSquare X)
  refine ⟨W, q, r, ℓ, H, hq, by simpa using hr, hℓ, h₀, h₁, hK, ?_⟩
  rw [h₀, h₁]
  exact no_strict_bottom X q r hq.1.1 ℓ

end
end HigherToposTheory.VerdierRelativeLifting.MovingExample
