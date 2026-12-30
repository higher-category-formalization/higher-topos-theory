module

public import HigherToposTheory.Chapter7.ToposShape.SheafShape
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# ∞-topoi of trivial shape

[HTT Definition 7.1.6.11 and Remark
7.1.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733).

* `HasTrivialShape X`: the shape `q_* q^*` of the ∞-topos `X` is equivalent to the identity functor
  of `𝒮`. The equivalence is arbitrary.
* `hasTrivialShape_iff_areHomotopic`: the condition can be tested on any geometric morphism
  `q : X ⟶ 𝒮`, because `q` is unique up to homotopy.
* `hasTrivialShape_iff_nonempty_toposShape_iso`: the same condition in the ∞-category `Pro(𝒮)`.
* `unitShapeMap q η`: the morphism `Sh(X) ⟶ id` in `Pro(𝒮)` given by a unit `η : id ⟶ q_* q^*`. It
  is the only morphism with this source and target, because the identity functor is a final object
  of `Pro(𝒮)`.
* `hasTrivialShape_tfae`: for any `q` and any unit `η`, the ∞-topos `X` has trivial shape if and
  only if `η` is an equivalence, and if and only if `q^*` is fully faithful.
* `hasTrivialShape_of_isCategoricalEquivalence`: ∞-topoi equivalent to `𝒮` have trivial shape.
* `hasTrivialShape_sheavesOfSpace_iff`: for `X = Shv(T)` this is `HasTrivialSheafShape T`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

variable {X : SSet.{u + 1}}

/-- **HTT Definition 7.1.6.11.** An ∞-topos `X` has trivial shape if its shape is equivalent to the
identity functor of `𝒮`. The shape is `q_* q^*` for a geometric morphism `q` from `X` to `𝒮`. All
choices of `q` give the same condition by `hasTrivialShape_iff_areHomotopic`. -/
@[expose] def HasTrivialShape (X : SSet.{u + 1}) : Prop :=
  ∃ q : GeometricMorphism.{u, u + 1} X spaces.{u},
    AreHomotopic (q.inverseImage ≫ q.pushforward) (𝟙 spaces.{u})

/-- Trivial shape can be tested on any geometric morphism from `X` to `𝒮`. -/
theorem hasTrivialShape_iff_areHomotopic (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    HasTrivialShape X ↔ AreHomotopic (q.inverseImage ≫ q.pushforward) (𝟙 spaces.{u}) := by
  refine ⟨fun ⟨q', h⟩ ↦ ?_, fun h ↦ ⟨q, h⟩⟩
  exact (((areHomotopic_inverseImage q q').comp_right q.pushforward).trans
    ((areHomotopic_pushforward q q').comp_left q'.inverseImage)).trans h

/-- The ∞-topos `X` has trivial shape if and only if its shape is equivalent to the identity functor
as an object of `Pro(𝒮)`. -/
theorem hasTrivialShape_iff_nonempty_toposShape_iso
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    HasTrivialShape X ↔ Nonempty (HomotopyCategory.mk (toposShape q) ≅
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id)) := by
  have := q.sourceTopos.quasicategory_ambient
  rw [hasTrivialShape_iff_areHomotopic q, nonempty_toposShape_iso_id_iff,
    q.adjunction.isFullyFaithful_iff_areHomotopic_id]

/-- **HTT Remark 7.1.6.12.** The morphism `Sh(X) ⟶ id` in the homotopy category of `Pro(𝒮)` which is
given by a unit `id ⟶ q_* q^*`. It goes in the other direction because `Pro(𝒮)` is a full
subcategory of the opposite of `Fun(𝒮, 𝒮)`. -/
@[expose] def unitShapeMap [X.Quasicategory] (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation q.inverseImage q.pushforward) :
    HomotopyCategory.mk (toposShape q) ⟶
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id) :=
  proHomEquiv isProSpace_id (isProSpace_shapeFunctor q) (unitClass η)

/-- There is exactly one morphism from a pro-space to the identity functor in the homotopy category
of `Pro(𝒮)`. -/
theorem nonempty_unique_hom_proVertex_id (x : proSpaces.{u} _⦋0⦌) :
    Nonempty (Unique (HomotopyCategory.mk x ⟶
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id))) :=
  nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal x isFinal_proVertex_id)

/-- **HTT Remark 7.1.6.12.** Let `q` be any geometric morphism from `X` to `𝒮` and let `η` be any
unit `id ⟶ q_* q^*`. The following conditions are equivalent.

1. The ∞-topos `X` has trivial shape.
2. The morphism `Sh(X) ⟶ id` of pro-spaces given by `η` is an equivalence.
3. The transformation `η` is an equivalence in `Fun(𝒮, 𝒮)`.
4. The map `K ⟶ q_* q^* K` given by `η` is an equivalence for every space `K`.
5. The functor `q^*` is fully faithful. -/
theorem hasTrivialShape_tfae [X.Quasicategory] (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation q.inverseImage q.pushforward) (hη : η.IsUnit) :
    [HasTrivialShape X, IsIso (unitShapeMap q η), IsIso (unitClass η),
      ∀ K : spaces.{u} _⦋0⦌, IsIso (HomotopyCategory.homMk (η.component K)),
      SimplicialMap.IsFullyFaithful q.inverseImage].TFAE := by
  tfae_have 1 → 5 := fun h ↦ (nonempty_toposShape_iso_id_iff q).1
    ((hasTrivialShape_iff_nonempty_toposShape_iso q).1 h)
  tfae_have 5 → 3 := isIso_unitClass_of_isFullyFaithful η hη
  tfae_have 3 ↔ 2 := (isIso_proHomEquiv_iff _ _ _).symm
  tfae_have 2 → 1 := fun _ ↦ (hasTrivialShape_iff_nonempty_toposShape_iso q).2
    ⟨asIso (unitShapeMap q η)⟩
  tfae_have 4 ↔ 5 := (η.isFullyFaithful_iff_isIso_component hη).symm
  tfae_finish

/-- **HTT Remark 7.1.6.12.** The ∞-topos `X` has trivial shape if and only if the pullback functor
`q^*` is fully faithful, for any geometric morphism `q` from `X` to `𝒮`. -/
theorem hasTrivialShape_iff_isFullyFaithful (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    HasTrivialShape X ↔ SimplicialMap.IsFullyFaithful q.inverseImage :=
  (hasTrivialShape_iff_nonempty_toposShape_iso q).trans (nonempty_toposShape_iso_id_iff q)

/-- If some geometric morphism from `X` to `𝒮` is an equivalence of ∞-categories, then `X` has
trivial shape. -/
theorem hasTrivialShape_of_isCategoricalEquivalence
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (h : SimplicialMap.IsCategoricalEquivalence q.pushforward) : HasTrivialShape X := by
  have := q.sourceTopos.quasicategory_ambient
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 h.categoricalEquivalences
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  have hg := isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁
  exact (hasTrivialShape_iff_isFullyFaithful q).2 (isFullyFaithful_of_common_rightAdjoint hg
    q.adjunction (hg.isFullyFaithful_iff_areHomotopic_id.2 h₂))

/-- The ∞-topos of sheaves of spaces on `T` has trivial shape if and only if the constant sheaf
functor is fully faithful, that is, if and only if `HasTrivialSheafShape T` holds. -/
theorem hasTrivialShape_sheavesOfSpace_iff (T : Type (u + 1)) [TopologicalSpace T] [Small.{u} T] :
    HasTrivialShape (sheavesOfSpace T spaces.{u} : SSet.{u + 1}) ↔ HasTrivialSheafShape T :=
  (hasTrivialShape_iff_isFullyFaithful (globalSectionsMorphism T)).trans
    (hasTrivialSheafShape_iff_isFullyFaithful T).symm

end

end HigherToposTheory.ToposShape
