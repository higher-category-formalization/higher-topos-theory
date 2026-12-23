module

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.LocalSurjectivityOnSections

/-!
# Local surjectivity on sections for skyscraper sheaves

1. Let `φ : A → B` be a function and let `x` be a point of a space `X`. It induces a morphism `g`
   from the skyscraper sheaf at `x` with values `A` to the one with values `B`. The components of
   the sections of the target near `x` are the elements of `B`. Those which come from the source,
   on any neighborhood of `x`, are the values of `φ`. So if `g` is an effective epimorphism, then
   `φ` is surjective.
2. In particular the morphism for a map from a point to a set with two elements is not an effective
   epimorphism, and the component of the second element is not locally in its image. So the
   conclusion of `IsEffectiveEpimorphism.exists_restriction_mem_range` can fail for a morphism that
   is not an effective epimorphism.
3. The statement on sphere cotensors, `exists_restriction_mem_range_constantSpheres`, applies to the
   morphism from a skyscraper sheaf to a final sheaf in all degrees `j ≥ 1`, because the homotopy
   groups of a discrete space are trivial in these degrees. The morphism does not have to be
   connective.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Opposite
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocalSurjectivityOnSections

variable {X : Type (u + 1)} [TopologicalSpace X] {A B : Type u}

/-- The morphism `g` of skyscraper sheaves is given by the function `φ`. -/
def Induces (x : X) (φ : A → B) (g : Edge (skyscraperSheaf x A) (skyscraperSheaf x B)) : Prop :=
  ∀ (V : Opens X) (hx : x ∈ V) (c : π₀ (sheafSections (skyscraperSheaf x A) V)),
    skyscraperSectionsEquiv x B V (mapπ₀ (sheafSectionsMap g V) c) ⟨hx⟩ =
      φ (skyscraperSectionsEquiv x A V c ⟨hx⟩)

/-- Every function induces a morphism of skyscraper sheaves. -/
theorem exists_induces (x : X) (φ : A → B) : ∃ g, Induces x φ g :=
  exists_edge_skyscraperSheaf (skyscraperSheaf x A) x B
    (fun V hx c ↦ φ (skyscraperSectionsEquiv x A V c ⟨hx⟩)) fun _ _ h hx c ↦
      congrArg φ (skyscraperSectionsEquiv_restriction x A h c ⟨hx⟩)

/-- If the constant section `b` is in the image of `g` near `x`, then `b` is a value of `φ`. -/
theorem mem_range_of_local {x : X} {φ : A → B} {g} (hg : Induces x φ g) (b : B)
    (h : ∃ (W : Opens X) (hW : W ≤ ⊤), x ∈ W ∧
      mapπ₀ (sheafSectionsRestriction (skyscraperSheaf x B) hW)
        ((skyscraperSectionsEquiv x B ⊤).symm fun _ ↦ b) ∈
          Set.range (mapπ₀ (sheafSectionsMap g W))) : b ∈ Set.range φ := by
  obtain ⟨W, hW, hxW, d, hd⟩ := h
  refine ⟨_, (hg W hxW d).symm.trans ?_⟩
  rw [hd, skyscraperSectionsEquiv_restriction, Equiv.apply_symm_apply]

/-- 1. An effective epimorphism of skyscraper sheaves is given by a surjective function. -/
theorem surjective_of_isEffectiveEpimorphism {x : X} {φ : A → B} {g} (hg : Induces x φ g)
    (h : IsEffectiveEpimorphism g) : Function.Surjective φ := fun b ↦
  mem_range_of_local hg b (h.exists_restriction_mem_range trivial _)

/-- 2. A morphism of skyscraper sheaves which is not an effective epimorphism, and a component of
the global sections of its target which is not in its image near the point. -/
example (x : X) : ∃ (g : Edge (skyscraperSheaf x PUnit.{u + 1})
    (skyscraperSheaf x (ULift.{u} Bool))) (c : π₀ (sheafSections (skyscraperSheaf x _) ⊤)),
      ¬ IsEffectiveEpimorphism g ∧ ¬ ∃ (W : Opens X) (hW : W ≤ ⊤), x ∈ W ∧
        mapπ₀ (sheafSectionsRestriction _ hW) c ∈ Set.range (mapπ₀ (sheafSectionsMap g W)) := by
  obtain ⟨g, hg⟩ := exists_induces x fun _ : PUnit.{u + 1} ↦ ULift.up.{u} true
  have hb : ULift.up false ∉ Set.range fun _ : PUnit.{u + 1} ↦ ULift.up.{u} true := by simp
  exact ⟨g, _, fun h ↦ hb (surjective_of_isEffectiveEpimorphism hg h _),
    fun h ↦ hb (mem_range_of_local hg _ h)⟩

/-- The homotopy groups in degrees `j ≥ 1` of a morphism from a skyscraper sheaf to a final sheaf
are trivial, since the sections are discrete. -/
theorem hasTrivialHomotopyGroup_skyscraperSheaf (x : X) (A : Type u)
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge (skyscraperSheaf x A) t) {j : ℕ} (hj : 1 ≤ j) :
    HasTrivialHomotopyGroup (overcategoryVertex f) j := by
  refine hasTrivialHomotopyGroup_overcategoryVertex_of_local_boundary_fillers ht f
    fun V g y hy ↦ ⟨V, le_rfl, hy, ?_⟩
  have : (sheafSections (skyscraperSheaf x A) V).KanComplex :=
    (spaces.vertexEquiv (sheafValue (skyscraperSheaf x A) V)).property
  have h : IsHomotopyTruncated 0 (sheafSections (skyscraperSheaf x A) V) := by
    refine (isTruncatedObject_spaces_iff 0 _).1 ?_
    rw [spaces.ofKan_vertexEquiv, sheafValue_skyscraperSheaf]
    exact isTruncatedObject_ofKan_discreteKan _
  exact h.exists_simplex_extension (j + 1) (by omega) _

/-- 3. Let `f` be a morphism from a skyscraper sheaf to a final sheaf `t` and `j ≥ 1`. In the slice
over `t` there are a limit cone on some diagram of shape `∂Δ[j + 1]` and a morphism of sheaves `s`
from the skyscraper sheaf to the source of the cone point, such that `s` is locally surjective on
the components of the sections. In the proof the limit cone is the cotensor of `f` by `∂Δ[j + 1]`,
and `s` is given by the constant spheres, but the statement does not record this. The morphism `f`
need not be connective: if `A` is empty, then the skyscraper sheaf has no sections near `x`. -/
example (x : X) (A : Type u)
    {t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : Edge (skyscraperSheaf x A) t) {j : ℕ} (hj : 1 ≤ j) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[j + 1] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶
          (sheavesOfSpace X spaces.{u} : SSet.{u + 1})))
      (s : Edge ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (overcategoryVertex f))
        ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
          (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))), IsLimitDiagram q ∧
      ∀ (V : Opens X) (y : X), y ∈ V → ∀ c : π₀ (sheafSections _ V),
        ∃ (W : Opens X) (hWV : W ≤ V), y ∈ W ∧ mapπ₀ (sheafSectionsRestriction _ hWV) c ∈
          Set.range (mapπ₀ (sheafSectionsMap s W)) := by
  let := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))
  have hv := hasTrivialHomotopyGroup_skyscraperSheaf x A ht f hj
  obtain ⟨q, κ, hq, hlim, hκ⟩ := hv.exists_isConstantConeMorphism
  exact ⟨q, _, hlim, fun V y hy c ↦
    hv.exists_restriction_mem_range_constantSpheres hq hlim hκ hy c⟩

end HigherToposTheory.Examples.LocalSurjectivityOnSections
