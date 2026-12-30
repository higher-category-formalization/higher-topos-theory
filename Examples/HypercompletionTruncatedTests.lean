module

import HigherToposTheory.Chapter7.ToposShape.HypercompletionTruncatedTests
import HigherToposTheory.Chapter7.ToposShape.SheafShape
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.ClosedBaseChange
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter7.SpacesPointClasses
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# The hypercompletion of the pseudosphere on truncated coefficients

A moving test of `ToposShape.isIso_unit_map_pushforward` and
`ToposShape.isIso_restrict_truncatedObjects_shapeClass` ([HTT Example
7.1.6.9(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733)), following the sketch on
Hub #4084.

Let `Z` be the infinite pseudosphere, so that the hypercompletion of `X = Shv(Z)` is a proper full
subcategory (`hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`). Let `q` be the global sections
morphism, `F = q^*` and `G = q_*` on homotopy categories, and let `L` be a left adjoint of the
inclusion `i` of the hypercompletion, with unit `η`. The comparison
`τ : G F ⟶ G i L F` is the whiskering of the ordinary unit of `η`. Its value at a space `K` is the
class of the edge `q_*(η_{q^* K})`, which is the value of the morphism of shapes
(`ToposShape.exists_shapeClass_eq_homMk`).

Take `K = {0, 1}`, discrete, and the two points `a₀, a₁ : * ⟶ K` and the transposition `σ` of `K`.
Their transposes `s₀, s₁ : * ⟶ G F K` are distinct global sections of the constant sheaf, and
`σ` exchanges them. We check that `τ_K` is an equivalence, that `s₀ τ_K ≠ s₁ τ_K`, and that `σ`
exchanges these sections of `G i L F K`, through the naturality of `τ`. Distinctness of `s₀` and
`s₁` is detected by the stalk at a point of level `0`: by uniqueness of geometric morphisms to `𝒮`,
the composite of `q^*` and of the stalk functor is homotopic to the identity, so `F` is faithful.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.HypercompletionTruncatedTests

noncomputable section

open ToposShape

/-- The infinite pseudosphere. -/
abbrev Z : Type (u + 1) := ULift.{u + 1} (ULift.{u} PseudoSphere)

/-- The ∞-topos of sheaves on the pseudosphere. -/
abbrev X : SSet.{u + 1} := (sheavesOfSpace Z.{u} spaces.{u} : SSet.{u + 1})

/-- The global sections geometric morphism of `Shv(Z)`. -/
abbrev q : GeometricMorphism.{u, u + 1} X.{u} spaces.{u} := globalSectionsMorphism Z.{u}

theorem isInfinityTopos_X : IsInfinityTopos.{u, u + 1} X.{u} := isInfinityTopos_sheavesOfSpace _

instance : (hypercompletion X.{u} : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _

/-- **A proper hypercompletion with truncated tests.** The hypercompletion of `Shv(Z)` is a proper
full subcategory, it has a left adjoint `L` and, for every left adjoint and every `n`, the morphism
of shapes becomes an equivalence on the `n`-truncated spaces. -/
theorem hypercompletion_ne_top_and_isIso_truncated :
    hypercompletion X.{u} ≠ ⊤ ∧
      ∃ L : X.{u} ⟶ (hypercompletion X.{u} : SSet.{u + 1}),
        ∃ hL : IsQuasicategoryLeftAdjoint L (hypercompletionInclusion X.{u}), ∀ n : ℤ,
        IsIso ((mapHomotopyCategory ((pre (truncatedObjects n spaces.{u}).ι).app spaces.{u})).map
          (shapeClass (hypercompletionMorphism isInfinityTopos_X hL) q
            ((hypercompletionMorphism isInfinityTopos_X hL).comp q))) := by
  refine ⟨hypercompletion_sheavesOfSpace_pseudoSphere_ne_top, ?_⟩
  obtain ⟨L, hL⟩ := isInfinityTopos_X.isReflectiveSubcategory_hypercompleteObjects
  exact ⟨L, hL, isIso_restrict_truncatedObjects_shapeClass q isInfinityTopos_X hL⟩

/-- The point of level `0` of the pseudosphere. -/
abbrev x₀ : Z.{u} := ⟨⟨⟨0, true⟩⟩⟩

/-- **The constant sheaf functor is faithful on homotopy categories.** The stalk of a constant
sheaf at `x₀` gives it back. -/
theorem map_injective_inverseImage {A B : spaces.{u} _⦋0⦌} {a b : mk A ⟶ mk B}
    (h : (mapHomotopyCategory q.inverseImage).map a = (mapHomotopyCategory q.inverseImage).map b) :
    a = b := by
  let r := pointOfSpace x₀.{u}
  have hh : AreHomotopic (q.inverseImage ≫ r.inverseImage) (𝟙 spaces.{u}) :=
    areHomotopic_inverseImage (r.comp q)
      (ProperGeometricMorphisms.identityGeometricMorphism isInfinityTopos_spaces)
  obtain ⟨φ⟩ := hh.nonempty_mapHomotopyCategory_iso
  have hcomp (c : mk A ⟶ mk B) : (mapHomotopyCategory (q.inverseImage ≫ r.inverseImage)).map c =
      (mapHomotopyCategory r.inverseImage).map ((mapHomotopyCategory q.inverseImage).map c) := by
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom c
    rfl
  have key (c : mk A ⟶ mk B) :
      (mapHomotopyCategory (q.inverseImage ≫ r.inverseImage)).map c ≫ φ.hom.app (mk B) =
        φ.hom.app (mk A) ≫ c := by
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom c
    exact φ.hom.naturality (homMk e)
  have h' := congrArg (mapHomotopyCategory r.inverseImage).map h
  rw [← hcomp, ← hcomp] at h'
  exact (cancel_epi (φ.app (mk A)).hom).1 ((key a).symm.trans ((congrArg (· ≫ _) h').trans (key b)))

/-! ### Maps of discrete spaces

Adapted from `Examples/MapsToDiscreteObjects`. -/

/-- A function as a morphism of discrete spaces. -/
abbrev discreteEdge {A B : Type u} (φ : A ⟶ B) :
    Edge (spaces.ofKan (discreteKan A)) (spaces.ofKan (discreteKan B)) :=
  spacesEdgeOfHom (discreteKanFunctor.map φ)

theorem homMk_discreteEdge_comp {A B C : Type u} (φ : A ⟶ B) (ψ : B ⟶ C) :
    homMk (discreteEdge φ) ≫ homMk (discreteEdge ψ) = homMk (discreteEdge (φ ≫ ψ)) :=
  (homMk_spacesEdgeOfHom_comp (discreteKanFunctor.map φ) (discreteKanFunctor.map ψ)).symm

/-- Functions with the same class in the homotopy category are equal. -/
theorem eq_of_homMk_discreteEdge_eq {A B : Type u} {φ ψ : A ⟶ B}
    (h : homMk (discreteEdge φ) = homMk (discreteEdge ψ)) : φ = ψ := by
  ext a
  have hπ := congrFun (mapπ₀_spacesHom_eq_of_homMk_eq h)
    (π₀.mk (show (discreteKan A).obj _⦋0⦌ from a))
  have key (φ : A ⟶ B) : π₀DiscreteKanEquiv B (mapπ₀ (spacesHom (discreteEdge φ)).hom
      (π₀.mk (show (discreteKan A).obj _⦋0⦌ from a))) = φ a :=
    congrArg (fun f : discreteKan A ⟶ discreteKan B ↦ π₀DiscreteKanEquiv B (mapπ₀ f.hom
      (π₀.mk (show (discreteKan A).obj _⦋0⦌ from a))))
        (spacesHom_spacesEdgeOfHom (discreteKanFunctor.map φ))
  exact (key φ).symm.trans ((congrArg _ hπ).trans (key ψ))

/-- The discrete space with one point. -/
abbrev P : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Unit))

/-- The discrete space with two points. -/
abbrev K : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))

/-- The point `b` of `K`. -/
abbrev pt (b : Bool) : mk P.{u} ⟶ mk K.{u} := homMk (discreteEdge (↾fun _ ↦ ⟨b⟩))

/-- The transposition of `K`. -/
abbrev σ : mk K.{u} ⟶ mk K.{u} := homMk (discreteEdge (↾fun b : ULift.{u} Bool ↦ ⟨!b.down⟩))

theorem pt_ne : pt.{u} false ≠ pt true := by
  intro h
  have := congrArg ULift.down (ConcreteCategory.congr_hom (eq_of_homMk_discreteEdge_eq h) ⟨()⟩)
  exact Bool.false_ne_true this

theorem pt_comp_σ (b : Bool) : pt.{u} b ≫ σ = pt (!b) := by
  rw [homMk_discreteEdge_comp]
  rfl

variable {L : X.{u} ⟶ (hypercompletion X.{u} : SSet.{u + 1})}
  (η : AdjunctionUnitTransformation L (hypercompletionInclusion X.{u})) (hη : η.IsUnit)
  (ηq : AdjunctionUnitTransformation q.{u}.inverseImage q.pushforward) (hηq : ηq.IsUnit)

/-- `F = q^*` on homotopy categories. -/
abbrev F := mapHomotopyCategory q.{u}.inverseImage

/-- `G = q_*` on homotopy categories. -/
abbrev G := mapHomotopyCategory q.{u}.pushforward

/-- The comparison `G F ⟶ G i L F` given by the unit `η`. -/
abbrev τ : F.{u} ⋙ G ⟶ F ⋙ (mapHomotopyCategory L ⋙
    mapHomotopyCategory (hypercompletionInclusion X.{u})) ⋙ G :=
  Functor.whiskerLeft F (Functor.whiskerRight (ordinaryUnit η) G)

/-- The components of `τ` are the values `q_*(η_{q^* K})` of the morphism of shapes. -/
theorem τ_app (A : spaces.{u} _⦋0⦌) :
    (τ η).app (mk A) = homMk ((η.component (q.inverseImage.app (op ⦋0⦌) A)).map q.pushforward) :=
  rfl

/-- The section of `G F K` transposed to the point `b` of `K`. -/
abbrev s (b : Bool) : mk P.{u} ⟶ (F ⋙ G).obj (mk K.{u}) :=
  (ordinaryAdjunction ηq hηq).homEquiv _ _ (F.map (pt b))

include hηq in
theorem s_ne : s ηq hηq false ≠ s ηq hηq true := fun h ↦
  pt_ne (map_injective_inverseImage ((Adjunction.homEquiv _ _ _).injective h))

theorem s_comp_σ (b : Bool) : s ηq hηq b ≫ (F ⋙ G).map σ = s ηq hηq (!b) := by
  change _ ≫ G.map (F.map σ) = _
  rw [← Adjunction.homEquiv_naturality_right, ← F.map_comp, pt_comp_σ]

include hη in
/-- The comparison at `K` is an equivalence. -/
theorem isIso_τ_app_K : IsIso ((τ η).app (mk K.{u})) :=
  isIso_unit_map_pushforward q isInfinityTopos_X η hη (isTruncatedObject_ofKan_discreteKan _)

include hη in
/-- **The moving test.** After the comparison `τ_K : G F K ⟶ G i L F K`, the two sections `s₀`
and `s₁` remain distinct, and the transposition `σ` still exchanges them. -/
theorem moving_test (b : Bool) :
    s ηq hηq false ≫ (τ η).app (mk K) ≠ s ηq hηq true ≫ (τ η).app (mk K) ∧
      (s ηq hηq b ≫ (τ η).app (mk K)) ≫
          (F ⋙ (mapHomotopyCategory L ⋙ mapHomotopyCategory (hypercompletionInclusion X.{u})) ⋙
            G).map σ =
        s ηq hηq (!b) ≫ (τ η).app (mk K) := by
  have := isIso_τ_app_K η hη
  refine ⟨fun h ↦ s_ne ηq hηq ((cancel_mono _).1 h), ?_⟩
  rw [Category.assoc, ← (τ η).naturality σ, ← Category.assoc, s_comp_σ]

end

end HigherToposTheory.Examples.HypercompletionTruncatedTests
