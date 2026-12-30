module

import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for HTT Propositions 5.5.6.28 and 6.3.1.9

1. **Pullback to a slice commutes with truncation.** For a space `y`, the projection
   `π_! : spaces_{/y} ⟶ spaces` has a right adjoint `π^*`, and `π^*` is the inverse image of a
   geometric morphism `spaces_{/y} ⟶ spaces`. For every `k ≥ -2`, `π^*` carries `k`-truncated
   spaces to `k`-truncated objects of the slice, and `τ≤k ∘ π^* ≃ τ≤k π^* ∘ τ≤k`. The
   equivalence can be taken to be the canonical one, compatible with the truncation units.
2. **Uniqueness of truncation.** Applied to the identity geometric morphism of `spaces`, the
   comparison shows that any two `k`-truncation reflections of `spaces` are equivalent, by a
   unique comparison compatible with their units, which is an isomorphism.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.GeometricMorphismTruncation

noncomputable section

local instance : spaces.{0}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient

/-- The slice of `spaces` over a space `y`. -/
abbrev Slice (y : spaces.{0} _⦋0⦌) : SSet.{1} :=
  simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- The slice of an ∞-topos is an ∞-topos. -/
theorem isInfinityTopos_slice (y : spaces.{0} _⦋0⦌) : IsInfinityTopos.{0, 1} (Slice y) :=
  isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces y

local instance (y : spaces.{0} _⦋0⦌) : (Slice y).Quasicategory :=
  (isInfinityTopos_slice y).quasicategory_ambient

/-! ### Pullback to a slice -/

/-- The étale geometric morphism `spaces_{/y} ⟶ spaces`. Its inverse image is the right adjoint
`π^*` of the projection `π_! : spaces_{/y} ⟶ spaces`. -/
theorem exists_sliceGeometricMorphism (y : spaces.{0} _⦋0⦌) :
    ∃ φ : GeometricMorphism.{0, 1} (Slice y) spaces.{0},
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) φ.inverseImage := by
  obtain ⟨g, h, hπ, hg, -, hgh⟩ := isInfinityTopos_spaces.exists_rightAdjoints_slice y
  exact ⟨{ sourceTopos := isInfinityTopos_slice y
           targetTopos := isInfinityTopos_spaces
           pushforward := h
           inverseImage := g
           adjunction := hgh
           leftExact := hg }, hπ⟩

/-- Pullback `π^* : spaces ⟶ spaces_{/y}` along `y ⟶ *` commutes with `k`-truncation, for every
`k ≥ -2`. It carries `k`-truncated spaces and `k`-truncated maps of spaces to `k`-truncated
objects and morphisms of the slice. -/
example (y : spaces.{0} _⦋0⦌) {k : ℤ} (hk : -2 ≤ k) :
    ∃ g : spaces.{0} ⟶ Slice y,
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) g ∧
      ∃ hg : ∀ x, IsTruncatedObject k x → IsTruncatedObject k (g.app _ x),
        (∀ {a b : spaces.{0} _⦋0⦌} (e : Edge a b), IsTruncatedMorphism k e →
          IsTruncatedMorphism k (e.map g)) ∧
        ∃ (R : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1}))
          (RS : Slice y ⟶ (truncatedObjects k (Slice y) : SSet.{1})),
          IsQuasicategoryLeftAdjoint R (truncatedObjects k spaces.{0}).ι ∧
          IsQuasicategoryLeftAdjoint RS (truncatedObjects k (Slice y)).ι ∧
          AreHomotopic (g ≫ RS) (R ≫ truncatedObjectsMap g k hg) := by
  obtain ⟨φ, hπ⟩ := exists_sliceGeometricMorphism y
  obtain ⟨RS, R, hRS, hR, h⟩ := φ.exists_truncation_inverseImage hk
  exact ⟨φ.inverseImage, hπ, φ.isTruncatedObject_inverseImage k,
    fun e he ↦ φ.isTruncatedMorphism_inverseImage k e he, R, RS, hR, hRS, h⟩

/-- Pullback `π^* : spaces ⟶ spaces_{/y}` commutes with `k`-truncation canonically, for every
`k ≥ -2`. There are truncation reflections `R` and `RS` with units `u` and `uS`, and a unique
morphism `RS ∘ π^* ⟶ τ≤k π^* ∘ R` of `ho Fun(spaces, τ≤k spaces_{/y})` such that the unit of
`spaces_{/y}` at `π^*`, followed by `φ`, is `π^*` applied to `u`. This morphism is an
isomorphism. -/
example (y : spaces.{0} _⦋0⦌) {k : ℤ} (hk : -2 ≤ k) :
    ∃ (g : spaces.{0} ⟶ Slice y) (_ : IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection _) g) (hg : IsLeftExact g)
      (R : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1}))
      (RS : Slice y ⟶ (truncatedObjects k (Slice y) : SSet.{1}))
      (u : AdjunctionUnitTransformation R (truncatedObjects k spaces.{0}).ι)
      (uS : AdjunctionUnitTransformation RS (truncatedObjects k (Slice y)).ι),
      u.IsUnit ∧ uS.IsUnit ∧
        ∃! φ : functorHomotopyObj (g ≫ RS) ⟶ functorHomotopyObj (R ≫ truncatedObjectsMap g k
            (hg.preservesTruncatedObjects
              (IsInfinityTopos.admitsFiniteColimits_op isInfinityTopos_spaces) k)),
          (natTransHom (uS.along g) ≫
              natTransWhiskerRight (truncatedObjects k (Slice y)).ι rfl rfl φ =
            natTransWhiskerRight g (Category.id_comp _) (truncation_comp_ι_eq g _ R)
              (natTransHom u)) ∧ IsIso φ := by
  obtain ⟨φ, hπ⟩ := exists_sliceGeometricMorphism y
  obtain ⟨RS, R, uS, u, huS, hu, h⟩ := φ.exists_truncationComparison_inverseImage hk
  exact ⟨φ.inverseImage, hπ, φ.leftExact, R, RS, u, uS, hu, huS, h⟩

/-! ### Uniqueness of truncation -/

/-- The identity geometric morphism of `spaces`. -/
def identity : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 _
  inverseImage := 𝟙 _
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{0})
  leftExact := isLeftExact_of_isIso (𝟙 _)

/-- Any two `k`-truncation reflections of `spaces` are equivalent. -/
example {k : ℤ} {R R' : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k spaces.{0}).ι)
    (hR' : IsQuasicategoryLeftAdjoint R' (truncatedObjects k spaces.{0}).ι) :
    AreHomotopic R R' := by
  have h := identity.areHomotopic_truncation_inverseImage hR hR'
  have hid : truncatedObjectsMap identity.inverseImage k
      (identity.isTruncatedObject_inverseImage k) = 𝟙 _ :=
    (cancel_mono (truncatedObjects k spaces.{0}).ι).1 (by
      rw [truncatedObjectsMap_ι]
      rfl)
  rw [hid, Category.comp_id] at h
  exact h

/-- Any two `k`-truncation reflections `R` and `R'` of `spaces`, with units `u` and `u'`, have a
unique comparison `R' ⟶ R` in `ho Fun(spaces, τ≤k spaces)` compatible with the units, and it is
an isomorphism. Here `R'` and `R` appear as `𝟙 ≫ R'` and `R ≫ τ≤k 𝟙`. -/
example {k : ℤ} {R R' : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1})}
    {u : AdjunctionUnitTransformation R (truncatedObjects k spaces.{0}).ι} (hu : u.IsUnit)
    {u' : AdjunctionUnitTransformation R' (truncatedObjects k spaces.{0}).ι} (hu' : u'.IsUnit) :
    ∃! φ : functorHomotopyObj (identity.inverseImage ≫ R') ⟶
        functorHomotopyObj (R ≫ truncatedObjectsMap identity.inverseImage k
          (identity.isTruncatedObject_inverseImage k)),
      (natTransHom (u'.along identity.inverseImage) ≫
          natTransWhiskerRight (truncatedObjects k spaces.{0}).ι rfl rfl φ =
        natTransWhiskerRight identity.inverseImage (Category.id_comp _)
          (truncation_comp_ι_eq identity.inverseImage _ R) (natTransHom u)) ∧ IsIso φ :=
  identity.existsUnique_truncationComparison_inverseImage hu' hu

end

end HigherToposTheoryExamples.GeometricMorphismTruncation
