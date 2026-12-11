module

public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The relative undercategory comparison

Given `i : A ⟶ B`, `p : B ⟶ X` and `q : X ⟶ S`, the comparison in HTT
Proposition 2.1.2.1 (April 9, 2017, printed p. 60, PDF p. 78) takes an extension
of `p` to its restriction along `i` and its composite with `q`. The two maps
into the base of the pullback agree on every simplicial probe.

For the corresponding construction in the companion join-extension model,
see [Keima Akasaka's relative undercategories](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/UndercategoryRelativeComparison.lean).
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Restrict a diagram and change its ambient simplicial set. -/
def simplicialUndercategoryChange {A B X S : SSet.{u}} (p : B ⟶ X) {r : A ⟶ S}
    (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    simplicialUndercategory p ⟶ simplicialUndercategory r := by
  let U := simplicialUndercategory p
  let z := simplicialUndercategoryHomEquiv p U (𝟙 U)
  refine (simplicialUndercategoryHomEquiv r U).symm
    ⟨simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫ z.val ≫ q, ?_⟩
  calc
    _ = i ≫ (simplicialJoinInl B U ≫ z.val) ≫ q := by
      rw [← Category.assoc, simplicialJoinInl_naturality]
      simp only [Category.assoc]
    _ = r := by rw [z.property, h]

/-- On an arbitrary simplicial probe, the induced map acts on the actual
join extension by restriction in the diagram factor and postcomposition. -/
theorem simplicialUndercategoryHomEquiv_change {A B X S Y : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r)
    (x : Y ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv r Y (x ≫ simplicialUndercategoryChange p i q h)).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Y) ≫
        (simplicialUndercategoryHomEquiv p Y x).val ≫ q := by
  let U := simplicialUndercategory p
  let z := simplicialUndercategoryHomEquiv p U (𝟙 U)
  have hc : (simplicialUndercategoryHomEquiv r U (simplicialUndercategoryChange p i q h)).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 U) ≫ z.val ≫ q := by
    unfold simplicialUndercategoryChange
    rw [Equiv.apply_symm_apply]
  have hx := simplicialUndercategoryHomEquiv_naturality p x (𝟙 U)
  rw [Category.comp_id] at hx
  rw [simplicialUndercategoryHomEquiv_naturality, hc, hx]
  simp only [z, U, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
    Category.id_comp, Category.comp_id]

/-- The pullback in the undercategory assertion of HTT Proposition 2.1.2.1. -/
abbrev relativeSimplicialUndercategory {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) : SSet.{u} :=
  pullback
    (simplicialUndercategoryChange (r := i ≫ p ≫ q) (i ≫ p) (𝟙 A) q (by simp))
    (simplicialUndercategoryChange (r := i ≫ p ≫ q) (p ≫ q) i (𝟙 S) (by simp))

/-- The comparison induced by restriction and ambient postcomposition. -/
def simplicialUndercategoryRelativeComparison {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialUndercategory p ⟶ relativeSimplicialUndercategory i p q := by
  refine pullback.lift
    (simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp))
    (simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp)) ?_
  apply (simplicialUndercategoryHomEquiv (i ≫ p ≫ q) (simplicialUndercategory p)).injective
  apply Subtype.ext
  let U := simplicialUndercategory p
  have changeIdentity {C T : SSet.{u}} {r : C ⟶ T} (j : C ⟶ B) (v : X ⟶ T)
      (h : j ≫ p ≫ v = r) :
      (simplicialUndercategoryHomEquiv r U (simplicialUndercategoryChange p j v h)).val =
        simplicialJoinBifunctor.map (j ×ₘ 𝟙 U) ≫
          (simplicialUndercategoryHomEquiv p U (𝟙 U)).val ≫ v := by
    simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_change p j v h (𝟙 U)
  simp only [simplicialUndercategoryHomEquiv_change]
  rw [changeIdentity (r := i ≫ p) i (𝟙 X) (by simp),
    changeIdentity (r := p ≫ q) (𝟙 B) q (by simp)]
  simp only [U, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
    Category.id_comp, Category.comp_id]

/-- The first pullback leg restricts the diagram and fixes the ambient simplicial set. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryRelativeComparison_fst {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialUndercategoryRelativeComparison i p q ≫ pullback.fst _ _ =
      simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 X) (by simp) := by
  unfold simplicialUndercategoryRelativeComparison
  simp only [pullback.lift_fst]

/-- The second pullback leg postcomposes in the ambient simplicial set and fixes the diagram shape. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryRelativeComparison_snd {A B X S : SSet.{u}}
    (i : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialUndercategoryRelativeComparison i p q ≫ pullback.snd _ _ =
      simplicialUndercategoryChange (r := p ≫ q) p (𝟙 B) q (by simp) := by
  unfold simplicialUndercategoryRelativeComparison
  simp only [pullback.lift_snd]

end

end HigherToposTheory
