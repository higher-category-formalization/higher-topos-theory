module

import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter1.DiscreteSpaces
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Functoriality laws and equivalence preservation on homotopy groups of spaces

This file witnesses the identity law, the composition law, and equivalence preservation for induced
maps on homotopy groups in the ∞-topos `spaces.{u}`:

- `spaces_homotopyGroupMap_id`: for any space `x`, the map induced on `πₙ(x)` by `Edge.id x` is
  `homMk (idArrowOverId x t)` in `ArrowsOver (Edge.id x)`, `𝟙 _` in `Fun(Δ¹, spaces)`, and
  `𝟙 _` in the slice over `x` up to the canonical pullback coherence isomorphism `P.idIso t`.
- `spaces_homotopyGroupMap_comp`: for any 2-simplex `α : Edge.CompStruct f g h` in `spaces.{u}`,
  the induced maps on `πₙ` compose compatibly in `ArrowsOverTriangle α` and in the slice over `x`.
- `spaces_boolSwap_homotopyGroupMap_involution`: a concrete non-identity automorphism of the
  discrete two-point Kan complex (`ULift Bool`) induces an involution `A ≫ A = 𝟙 _` on `πₙ` in
  `Fun(Δ¹, spaces)` and a basepoint-preserving isomorphism `πₙ(x) ≅ f^* πₙ(x)` in the slice over
  `x`.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.HomotopyGroupMapLaws

noncomputable section

/-- Identity law on homotopy groups in `spaces.{u}`. -/
theorem spaces_homotopyGroupMap_id (x : spaces.{u} _⦋0⦌) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    haveI := isInfinityTopos_spaces.{u}.quasicategory_ambient
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t)
      (c : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ spaces.{u})
      (hc : simplicialJoinInr _ _ ≫ c = SSet.const x) (hlim : IsLimitDiagram c)
      (σ : Edge (cotensorEvaluation c hc k) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (ht : IsTruncatedObject 0 t)
      (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge)),
      IsSphereHomotopyGroup n k b ∧
        cotensorComponentsMap (Edge.id x)
            isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc hc hlim k hσ σ
            ht =
          homMk (idArrowOverId x t) ∧
        ArrowsOver.arrowMap (Edge.id x)
            (cotensorComponentsMap (Edge.id x)
              isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc hc hlim k hσ σ
              ht) = 𝟙 _ ∧
        cotensorComponentsPullbackMap (Edge.id x)
            isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration P hc hc hlim k hσ σ
            ht ≫ (P.idIso t).hom = 𝟙 _ := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  have hC := isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration
  obtain ⟨t, b, hb⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup x n k
  have ht := IsSphereHomotopyGroup.isTruncatedObject hb
  obtain ⟨c, κ, hκ, hlim, σ, hσ, hb₀⟩ := hb
  obtain ⟨P⟩ := nonempty_slicePullback hC (Edge.id x)
  exact ⟨t, b, c, hκ.inr_comp_target, hlim, σ, hσ, ht, P,
    ⟨c, κ, hκ, hlim, σ, hσ, hb₀⟩,
    cotensorComponentsMap_id hC _ hlim k hσ ht,
    ArrowsOver.arrowMap_cotensorComponentsMap_id hC _ hlim k hσ ht,
    cotensorComponentsPullbackMap_id hC P _ hlim k hσ ht⟩

/-- Composition law on homotopy groups in `spaces.{u}`. -/
theorem spaces_homotopyGroupMap_comp {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    haveI := isInfinityTopos_spaces.{u}.quasicategory_ambient
    ∃ (t₀ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (t₁ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (t₂ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (c₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ spaces.{u})
      (c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ spaces.{u})
      (c₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ spaces.{u})
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
      (hc₂ : simplicialJoinInr _ _ ≫ c₂ = SSet.const z)
      (hlim₁ : IsLimitDiagram c₁) (hlim₂ : IsLimitDiagram c₂)
      (σ₀ : Edge (cotensorEvaluation c₀ hc₀ k) t₀)
      (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
      (σ₁ : Edge (cotensorEvaluation c₁ hc₁ k) t₁)
      (hσ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
      (ht₁ : IsTruncatedObject 0 t₁)
      (σ₂ : Edge (cotensorEvaluation c₂ hc₂ k) t₂) (ht₂ : IsTruncatedObject 0 t₂),
      ArrowsOverTriangle.map₀₁ α
          (cotensorComponentsMap f
            isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁ k hσ₀
            σ₁ ht₁) ≫
        ArrowsOverTriangle.map₁₂ α
          (cotensorComponentsMap g
            isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc₁ hc₂ hlim₂ k hσ₁
            σ₂ ht₂) =
        ArrowsOverTriangle.map₀₂ α
          (cotensorComponentsMap h
            isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc₀ hc₂ hlim₂ k hσ₀
            σ₂ ht₂) := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  have hC := isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration
  obtain ⟨t₀, b₀, hb₀⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup x n k
  obtain ⟨t₁, b₁, hb₁⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup y n k
  obtain ⟨t₂, b₂, hb₂⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup z n k
  have ht₁ := IsSphereHomotopyGroup.isTruncatedObject hb₁
  have ht₂ := IsSphereHomotopyGroup.isTruncatedObject hb₂
  obtain ⟨c₀, κ₀, h₀, hlim₀, σ₀, hσ₀, -⟩ := hb₀
  obtain ⟨c₁, κ₁, h₁, hlim₁, σ₁, hσ₁, -⟩ := hb₁
  obtain ⟨c₂, κ₂, h₂, hlim₂, σ₂, -, -⟩ := hb₂
  exact ⟨t₀, t₁, t₂, c₀, c₁, c₂, h₀.inr_comp_target, h₁.inr_comp_target, h₂.inr_comp_target,
    hlim₁, hlim₂, σ₀, hσ₀, σ₁, hσ₁, ht₁, σ₂, ht₂,
    cotensorComponentsMap_comp_law α hC _ _ _ hlim₀ hlim₁ hlim₂ k hσ₀ hσ₁ ht₁ σ₂ ht₂⟩

/-- The discrete two-point Kan complex on `ULift.{u} Bool`. -/
abbrev twoPointKan : KanCat.{u} :=
  discreteKanFunctor.obj (ULift.{u} Bool)

/-- The non-identity swap involution on `twoPointKan`. -/
def boolSwap : twoPointKan.{u} ⟶ twoPointKan.{u} :=
  discreteKanFunctor.map (TypeCat.ofHom (fun b : ULift.{u} Bool ↦ ULift.up.{u} (!b.down)))

theorem boolSwap_ne_id : boolSwap.{u} ≠ 𝟙 twoPointKan.{u} := by
  intro h
  have h0 : (boolSwap.{u}.hom.app (op ⦋0⦌)) (ULift.up.{u} true) =
      ((𝟙 twoPointKan.{u} : twoPointKan.{u} ⟶ twoPointKan.{u}).hom.app (op ⦋0⦌))
        (ULift.up.{u} true) :=
    congrArg (fun f : twoPointKan.{u} ⟶ twoPointKan.{u} ↦
      (f.hom.app (op ⦋0⦌)) (ULift.up.{u} true)) h
  exact Bool.false_ne_true (congrArg ULift.down h0)

theorem boolSwap_comp_boolSwap : boolSwap.{u} ≫ boolSwap.{u} = 𝟙 twoPointKan.{u} := by
  rw [boolSwap, ← discreteKanFunctor.map_comp, ← discreteKanFunctor.map_id]
  congr 1
  ext b
  cases b with
  | up b => cases b <;> rfl

/-- The swap involution as a morphism in `spaces.{u}`. -/
def boolSwapEdge : Edge (spaces.ofKan twoPointKan.{u}) (spaces.ofKan twoPointKan.{u}) :=
  spacesEdgeOfHom boolSwap.{u}

/-- The swap involution is an equivalence in `spaces.{u}` with square equal to the identity. -/
theorem isIso_boolSwapEdge :
    haveI := isInfinityTopos_spaces.{u}.quasicategory_ambient
    IsIso (homMk boolSwapEdge.{u}) ∧
      homMk boolSwapEdge.{u} ≫ homMk boolSwapEdge.{u} = homMk (Edge.id (spaces.ofKan twoPointKan.{u})) := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  have hsq : homMk boolSwapEdge.{u} ≫ homMk boolSwapEdge.{u} = 𝟙 _ := by
    rw [boolSwapEdge, ← homMk_spacesEdgeOfHom_comp, boolSwap_comp_boolSwap, homMk_spacesEdgeOfHom_id]
  exact ⟨⟨⟨homMk boolSwapEdge.{u}, hsq, hsq⟩⟩, hsq.trans (HomotopyCategory.homMk_id _).symm⟩

/-- **Concrete moving witness.** The non-identity involution `boolSwap` on the two-point discrete
Kan complex induces an involution `A ≫ A = 𝟙 _` on `πₙ` in `HomotopyCategory (Fun(Δ¹, spaces))`
and a basepoint-preserving isomorphism `πₙ(x) ≅ f^* πₙ(x)` in `HomotopyCategory (spaces_{/x})`. -/
theorem spaces_boolSwap_homotopyGroupMap_involution (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    haveI := isInfinityTopos_spaces.{u}.quasicategory_ambient
    let x := spaces.ofKan twoPointKan.{u}
    let f := boolSwapEdge.{u}
    ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t)
      (c : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ spaces.{u})
      (hc : simplicialJoinInr _ _ ≫ c = SSet.const x) (hlim : IsLimitDiagram c)
      (σ : Edge (cotensorEvaluation c hc k) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
      (ht : IsTruncatedObject 0 t)
      (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm f.edge)),
      IsSphereHomotopyGroup n k b ∧
        ArrowsOver.arrowMap f
            (cotensorComponentsMap f
              isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc hc hlim k hσ σ
              ht) ≫
          ArrowsOver.arrowMap f
            (cotensorComponentsMap f
              isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration hc hc hlim k hσ σ
              ht) = 𝟙 _ ∧
        IsIso (cotensorComponentsPullbackMap f
          isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration P hc hc hlim k hσ σ
          ht) ∧
        homMk b ≫ cotensorComponentsPullbackMap f
            isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration P hc hc hlim k hσ σ
            ht =
          P.factorOverEdge (homMk (identityArrowSquare f)) ≫
            homotopyCategoryMap P.functor (homMk b) := by
  have := isInfinityTopos_spaces.{u}.quasicategory_ambient
  have hC := isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration
  let x := spaces.ofKan twoPointKan.{u}
  let f := boolSwapEdge.{u}
  obtain ⟨hf_iso, hff⟩ := isIso_boolSwapEdge.{u}
  obtain ⟨α⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hff
  obtain ⟨t, b, hb⟩ := isInfinityTopos_spaces.{u}.exists_isSphereHomotopyGroup x n k
  have ht := IsSphereHomotopyGroup.isTruncatedObject hb
  obtain ⟨c, κ, hκ, hlim, σ, hσ, hb₀⟩ := hb
  obtain ⟨P⟩ := nonempty_slicePullback hC f
  refine ⟨t, b, c, hκ.inr_comp_target, hlim, σ, hσ, ht, P,
    ⟨c, κ, hκ, hlim, σ, hσ, hb₀⟩, ?_, ?_, ?_⟩
  · rw [ArrowsOver.arrowMap_cotensorComponentsMap_comp α hC _ _ _ hlim hlim hlim k hσ hσ ht σ ht,
      ArrowsOver.arrowMap_cotensorComponentsMap_id hC _ hlim k hσ ht]
  · exact isIso_cotensorComponentsPullbackMap f hf_iso hC P _ _ hlim hlim k hσ ht hσ ht
  · exact cotensorComponentsPullbackMap_basePoint f hC P _ _ hlim hlim k hσ σ ht hκ hκ hb₀ hb₀

end

end HigherToposTheory.Examples.HomotopyGroupMapLaws
