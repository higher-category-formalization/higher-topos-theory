module

public import HigherToposTheory.Chapter6.InverseImageFunctors
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.ToposShape.TrivialShape

import HigherToposTheory.Chapter6.FinalInfinityTopos

/-!
# Intrinsic shape of an ∞-topos (HTT Definition 7.1.6.3)

Unconditional formalization of
[HTT Definition 7.1.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732)
(April 9, 2017, printed p. 714) by combining the relative shape construction of
`HigherToposTheory.Chapter7.ToposShape.ShapeMorphism` with the existence and essential uniqueness
of geometric morphisms to `spaces.{u}` from HTT Proposition 6.3.4.1
(`HigherToposTheory.Chapter6.FinalInfinityTopos`).

## Main declarations

* `IsInfinityTopos.toSpacesGeometricMorphism`: canonical geometric morphism `X ⟶ spaces.{u}`
  associated to `hX : IsInfinityTopos.{u, u + 1} X`, unique up to homotopy on both inverse images
  and direct images (`areHomotopic_toSpacesGeometricMorphism_inverseImage`,
  `areHomotopic_toSpacesGeometricMorphism_pushforward`).
* `IsInfinityTopos.shapeEndofunctor`, `IsInfinityTopos.isProSpace_shapeEndofunctor`: the accessible
  left exact endofunctor `spaces.{u} ⟶ spaces.{u}` given by `q^* ≫ q_*`.
* `IsInfinityTopos.intrinsicShape`, `IsInfinityTopos.intrinsicShapeIso`: the choice-free object
  `Sh(X) : ToposShape.proSpaces.{u} _⦋0⦌` and its canonical isomorphism in
  `(proSpaces.{u}).HomotopyCategory` to `ToposShape.toposShape q` for every geometric morphism
  `q : X ⟶ spaces.{u}`.
* `ToposShape.intrinsicShapeMap`: choice-free induced morphism
  `HomotopyCategory.mk hY.intrinsicShape ⟶ HomotopyCategory.mk hX.intrinsicShape` associated to any
  geometric morphism `f : Y ⟶ X`, together with compatibility with `ToposShape.shapeMap`,
  functoriality on identities and compositions, and invertibility on shape equivalences and
  equivalences of ∞-topoi (`ToposShape.intrinsicShapeIsoOfCategoricalEquivalence`).
* `ToposShape.spacesIntrinsicShapeIso`, `ToposShape.hasTrivialShape_iff_intrinsicShapeIso`,
  `ToposShape.hasTrivialShape_iff_intrinsicShapeIso_spaces`: identification of the intrinsic shape
  of `spaces.{u}` with the final pro-space `proVertex (𝟙 spaces.{u}) isProSpace_id` and
  characterizations of `ToposShape.HasTrivialShape X` directly in terms of `hX.intrinsicShape`.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace IsInfinityTopos

variable {X : SSet.{u + 1}}

/-! ### Canonical geometric morphism to `spaces` and homotopy uniqueness -/

/-- **HTT Definition 7.1.6.3 / Proposition 6.3.4.1.** Canonical geometric morphism
`X ⟶ spaces.{u}` attached to an ∞-topos `X`. -/
def toSpacesGeometricMorphism (hX : IsInfinityTopos.{u, u + 1} X) :
    GeometricMorphism.{u, u + 1} X spaces.{u} :=
  hX.nonempty_geometricMorphism_to_spaces.some

/-- The inverse image of `hX.toSpacesGeometricMorphism` is homotopic to the inverse image of every
geometric morphism `q : X ⟶ spaces.{u}`. -/
theorem areHomotopic_toSpacesGeometricMorphism_inverseImage
    (hX : IsInfinityTopos.{u, u + 1} X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic hX.toSpacesGeometricMorphism.inverseImage q.inverseImage :=
  areHomotopic_inverseImage_to_spaces hX.toSpacesGeometricMorphism q

/-- The direct image of `hX.toSpacesGeometricMorphism` is homotopic to the direct image of every
geometric morphism `q : X ⟶ spaces.{u}`. -/
theorem areHomotopic_toSpacesGeometricMorphism_pushforward
    (hX : IsInfinityTopos.{u, u + 1} X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic hX.toSpacesGeometricMorphism.pushforward q.pushforward :=
  areHomotopic_pushforward_to_spaces hX.toSpacesGeometricMorphism q

/-- The inverse image of `hX.toSpacesGeometricMorphism` is homotopic to every inverse image functor
`spaces.{u} ⟶ X`. -/
theorem areHomotopic_toSpacesGeometricMorphism_of_isInverseImageFunctor
    (hX : IsInfinityTopos.{u, u + 1} X) {f : spaces.{u} ⟶ X}
    (hf : IsInverseImageFunctor f) :
    AreHomotopic hX.toSpacesGeometricMorphism.inverseImage f :=
  hX.areHomotopic_of_isInverseImageFunctor_from_spaces
    (IsInverseImageFunctor.of_geometricMorphism hX.toSpacesGeometricMorphism) hf

/-- The direct image of `hX.toSpacesGeometricMorphism` is homotopic to every functor
`g : X ⟶ spaces.{u}` admitting a left-exact quasicategorical left adjoint `F : spaces.{u} ⟶ X`. -/
theorem areHomotopic_toSpacesGeometricMorphism_of_leftAdjoint
    (hX : IsInfinityTopos.{u, u + 1} X) {F : spaces.{u} ⟶ X} {g : X ⟶ spaces.{u}}
    (hadj : IsQuasicategoryLeftAdjoint F g) (hlex : IsLeftExact F) :
    AreHomotopic hX.toSpacesGeometricMorphism.pushforward g :=
  hX.areHomotopic_toSpacesGeometricMorphism_pushforward
    ⟨hX, isInfinityTopos_spaces.{u}, g, F, hadj, hlex⟩

/-! ### Choice-free shape endofunctor and intrinsic Pro-space `Sh(X)` -/

/-- **HTT Definition 7.1.6.3.** The underlying shape endofunctor `spaces.{u} ⟶ spaces.{u}` of an
∞-topos `X`, defined as the composite `q^* ≫ q_*` for `q = hX.toSpacesGeometricMorphism`. -/
@[expose] def shapeEndofunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    spaces.{u} ⟶ spaces.{u} :=
  hX.toSpacesGeometricMorphism.inverseImage ≫ hX.toSpacesGeometricMorphism.pushforward

/-- **HTT Definition 7.1.6.3.** The shape endofunctor of every ∞-topos is accessible and left
exact. -/
theorem isProSpace_shapeEndofunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    ToposShape.IsProSpace hX.shapeEndofunctor :=
  ToposShape.isProSpace_shapeFunctor hX.toSpacesGeometricMorphism

/-- The shape endofunctor of an ∞-topos is left exact. -/
theorem isLeftExact_shapeEndofunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    IsLeftExact hX.shapeEndofunctor :=
  hX.isProSpace_shapeEndofunctor.isLeftExact

/-- The shape endofunctor of an ∞-topos is accessible. -/
theorem isAccessibleFunctor_shapeEndofunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    ToposShape.IsAccessibleFunctor.{u} hX.shapeEndofunctor :=
  hX.isProSpace_shapeEndofunctor.isAccessible

/-- For every geometric morphism `q : X ⟶ spaces.{u}`, `hX.shapeEndofunctor` is homotopic to
`q.inverseImage ≫ q.pushforward`. -/
theorem areHomotopic_shapeEndofunctor (hX : IsInfinityTopos.{u, u + 1} X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic hX.shapeEndofunctor (q.inverseImage ≫ q.pushforward) :=
  ((hX.areHomotopic_toSpacesGeometricMorphism_inverseImage q).comp_right
    hX.toSpacesGeometricMorphism.pushforward).trans
    ((hX.areHomotopic_toSpacesGeometricMorphism_pushforward q).comp_left q.inverseImage)

/-- **HTT Definition 7.1.6.3.** The intrinsic shape `Sh(X) ∈ Pro(𝒮)` of an ∞-topos `X`, defined
without choosing an auxiliary geometric morphism to `spaces.{u}`. -/
@[expose] def intrinsicShape (hX : IsInfinityTopos.{u, u + 1} X) :
    ToposShape.proSpaces.{u} _⦋0⦌ :=
  ToposShape.toposShape hX.toSpacesGeometricMorphism

/-- `hX.intrinsicShape` is the vertex of `Pro(𝒮)` associated to `hX.shapeEndofunctor`. -/
theorem intrinsicShape_eq_proVertex (hX : IsInfinityTopos.{u, u + 1} X) :
    hX.intrinsicShape = ToposShape.proVertex hX.shapeEndofunctor hX.isProSpace_shapeEndofunctor :=
  rfl

/-- Canonical isomorphism in `(proSpaces.{u}).HomotopyCategory` between `hX.intrinsicShape` and
`ToposShape.toposShape q` for any geometric morphism `q : X ⟶ spaces.{u}`. -/
@[expose] def intrinsicShapeIso (hX : IsInfinityTopos.{u, u + 1} X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    HomotopyCategory.mk hX.intrinsicShape ≅
      HomotopyCategory.mk (ToposShape.toposShape q) :=
  ToposShape.shapeIso hX.toSpacesGeometricMorphism q

@[simp]
theorem intrinsicShapeIso_toSpacesGeometricMorphism (hX : IsInfinityTopos.{u, u + 1} X) :
    hX.intrinsicShapeIso hX.toSpacesGeometricMorphism = Iso.refl _ := by
  ext
  rw [intrinsicShapeIso, ToposShape.shapeIso_hom]
  exact ToposShape.shapeMap_id hX.toSpacesGeometricMorphism (AreHomotopic.refl (𝟙 X))

/-- Coherence of `intrinsicShapeIso` with `ToposShape.shapeIso` across two choices of geometric
morphism to `spaces.{u}`. -/
theorem intrinsicShapeIso_trans_shapeIso (hX : IsInfinityTopos.{u, u + 1} X)
    (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    hX.intrinsicShapeIso q ≪≫ ToposShape.shapeIso q q' = hX.intrinsicShapeIso q' := by
  unfold intrinsicShapeIso intrinsicShape
  ext
  rw [Iso.trans_hom, ToposShape.shapeIso_hom, ToposShape.shapeIso_hom, ToposShape.shapeIso_hom,
    ToposShape.shapeMap_comp]
  exact ToposShape.shapeMap_congr q' hX.toSpacesGeometricMorphism
    (ToposShape.identityMorphism hX) (by
      change AreHomotopic (𝟙 X ≫ 𝟙 X) (𝟙 X)
      rw [Category.id_comp]
      exact AreHomotopic.refl (𝟙 X))

/-- **Unconditional existence and canonical uniqueness of `Sh(X)` (HTT Definition 7.1.6.3).**
Every ∞-topos `X` admits a geometric morphism to `spaces.{u}` and a pro-space
`S : proSpaces.{u} _⦋0⦌` isomorphic in `(proSpaces.{u}).HomotopyCategory` to `toposShape q` for
every geometric morphism `q : X ⟶ spaces.{u}`. -/
theorem exists_proSpace_iso_forall_geometricMorphism (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ S : ToposShape.proSpaces.{u} _⦋0⦌,
      Nonempty (GeometricMorphism.{u, u + 1} X spaces.{u}) ∧
      ∀ q : GeometricMorphism.{u, u + 1} X spaces.{u},
        Nonempty (HomotopyCategory.mk S ≅ HomotopyCategory.mk (ToposShape.toposShape q)) :=
  ⟨hX.intrinsicShape, ⟨hX.toSpacesGeometricMorphism⟩, fun q ↦ ⟨hX.intrinsicShapeIso q⟩⟩

end IsInfinityTopos

namespace ToposShape

variable {X Y Z : SSet.{u + 1}}

/-! ### Choice-free induced shape morphism, functoriality, and equivalence invariance -/

/-- Choice-free shape morphism `Sh(Y) ⟶ Sh(X)` in `(proSpaces.{u}).HomotopyCategory` induced by a
geometric morphism `f : Y ⟶ X` between ∞-topoi. -/
@[expose] def intrinsicShapeMap
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X) :
    HomotopyCategory.mk hY.intrinsicShape ⟶ HomotopyCategory.mk hX.intrinsicShape :=
  shapeMap f hX.toSpacesGeometricMorphism hY.toSpacesGeometricMorphism

/-- Compatibility of `intrinsicShapeMap` with `shapeMap` for arbitrary choices of geometric
morphisms `qX : X ⟶ spaces.{u}` and `qY : Y ⟶ spaces.{u}`. -/
@[reassoc]
theorem intrinsicShapeIso_hom_comp_shapeMap
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    (hY.intrinsicShapeIso qY).hom ≫ shapeMap f qX qY =
      intrinsicShapeMap hY hX f ≫ (hX.intrinsicShapeIso qX).hom :=
  shapeIso_hom_comp_shapeMap f hX.toSpacesGeometricMorphism qX hY.toSpacesGeometricMorphism qY

/-- Expression of `intrinsicShapeMap` by conjugating `shapeMap` with `intrinsicShapeIso`. -/
theorem intrinsicShapeMap_eq_comp_shapeMap
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    intrinsicShapeMap hY hX f =
      (hY.intrinsicShapeIso qY).hom ≫ shapeMap f qX qY ≫ (hX.intrinsicShapeIso qX).inv := by
  rw [← Category.assoc, intrinsicShapeIso_hom_comp_shapeMap, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Homotopic inverse images induce the same `intrinsicShapeMap`. -/
theorem intrinsicShapeMap_congr
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : GeometricMorphism.{u, u + 1} Y X}
    (h : AreHomotopic f.inverseImage g.inverseImage) :
    intrinsicShapeMap hY hX f = intrinsicShapeMap hY hX g :=
  shapeMap_congr hX.toSpacesGeometricMorphism hY.toSpacesGeometricMorphism g h

/-- Homotopic direct images induce the same `intrinsicShapeMap`. -/
theorem intrinsicShapeMap_congr_pushforward
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : GeometricMorphism.{u, u + 1} Y X}
    (h : AreHomotopic f.pushforward g.pushforward) :
    intrinsicShapeMap hY hX f = intrinsicShapeMap hY hX g :=
  intrinsicShapeMap_congr hY hX ((f.areHomotopic_pushforward_iff_inverseImage g).1 h)

/-- Any endomorphism `f : X ⟶ X` whose inverse image is homotopic to `𝟙 X` induces the identity on
`hX.intrinsicShape`. -/
theorem intrinsicShapeMap_id_of_areHomotopic
    (hX : IsInfinityTopos.{u, u + 1} X) {f : GeometricMorphism.{u, u + 1} X X}
    (hf : AreHomotopic f.inverseImage (𝟙 X)) :
    intrinsicShapeMap hX hX f = 𝟙 _ :=
  shapeMap_id hX.toSpacesGeometricMorphism hf

@[simp]
theorem intrinsicShapeMap_identityMorphism (hX : IsInfinityTopos.{u, u + 1} X) :
    intrinsicShapeMap hX hX (identityMorphism hX) = 𝟙 _ :=
  intrinsicShapeMap_id_of_areHomotopic hX (AreHomotopic.refl _)

/-- Covariant composition law for `intrinsicShapeMap`. -/
@[reassoc]
theorem intrinsicShapeMap_comp
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (hX : IsInfinityTopos.{u, u + 1} X)
    (g : GeometricMorphism.{u, u + 1} Z Y)
    (f : GeometricMorphism.{u, u + 1} Y X) :
    intrinsicShapeMap hZ hY g ≫ intrinsicShapeMap hY hX f =
      intrinsicShapeMap hZ hX (g.comp f) :=
  shapeMap_comp f g hX.toSpacesGeometricMorphism hY.toSpacesGeometricMorphism
    hZ.toSpacesGeometricMorphism

/-- Choice-free shape equivalence predicate on a geometric morphism `f : Y ⟶ X`, without supplying
an auxiliary geometric morphism `X ⟶ spaces.{u}`. -/
@[expose] def IsIntrinsicShapeEquivalence (f : GeometricMorphism.{u, u + 1} Y X) : Prop :=
  IsIso (intrinsicShapeMap f.sourceTopos f.targetTopos f)

theorem isIntrinsicShapeEquivalence_iff_isIso
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X) :
    IsIntrinsicShapeEquivalence f ↔ IsIso (intrinsicShapeMap hY hX f) := by
  obtain rfl : hY = f.sourceTopos := Subsingleton.elim _ _
  obtain rfl : hX = f.targetTopos := Subsingleton.elim _ _
  rfl

/-- `IsShapeEquivalence f q` for any `q : X ⟶ spaces.{u}` is equivalent to the choice-free
condition `IsIso (intrinsicShapeMap hY hX f)`. -/
theorem isIso_intrinsicShapeMap_iff_isShapeEquivalence
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsIso (intrinsicShapeMap hY hX f) ↔ IsShapeEquivalence f q :=
  (isShapeEquivalence_iff f q hX.toSpacesGeometricMorphism
    hY.toSpacesGeometricMorphism).symm

theorem isShapeEquivalence_iff_isIntrinsicShapeEquivalence
    (f : GeometricMorphism.{u, u + 1} Y X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsShapeEquivalence f q ↔ IsIntrinsicShapeEquivalence f :=
  (isIso_intrinsicShapeMap_iff_isShapeEquivalence f.sourceTopos f.targetTopos f q).symm

/-- Every shape equivalence induces an isomorphism on intrinsic shapes. -/
theorem isIso_intrinsicShapeMap_of_isShapeEquivalence
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    {q : GeometricMorphism.{u, u + 1} X spaces.{u}}
    (hf : IsShapeEquivalence f q) :
    IsIso (intrinsicShapeMap hY hX f) :=
  (isIso_intrinsicShapeMap_iff_isShapeEquivalence hY hX f q).2 hf

/-- A geometric morphism with fully faithful inverse image induces an isomorphism on intrinsic
shapes. -/
theorem isIso_intrinsicShapeMap_of_isFullyFaithful
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (hf : SimplicialMap.IsFullyFaithful f.inverseImage) :
    IsIso (intrinsicShapeMap hY hX f) :=
  isIso_intrinsicShapeMap_of_isShapeEquivalence hY hX f
    (isShapeEquivalence_of_isFullyFaithful f hX.toSpacesGeometricMorphism hf)

/-- A geometric morphism whose inverse image is a categorical equivalence induces an isomorphism on
intrinsic shapes. -/
theorem isIso_intrinsicShapeMap_of_categoricalEquivalences_inverseImage
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (hf : categoricalEquivalences f.inverseImage) :
    IsIso (intrinsicShapeMap hY hX f) :=
  isIso_intrinsicShapeMap_of_isShapeEquivalence hY hX f
    (isShapeEquivalence_of_categoricalEquivalences f hX.toSpacesGeometricMorphism hf)

/-- A geometric morphism whose direct image is a categorical equivalence induces an isomorphism on
intrinsic shapes. -/
theorem isIso_intrinsicShapeMap_of_categoricalEquivalences_pushforward
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    (f : GeometricMorphism.{u, u + 1} Y X)
    (hf : categoricalEquivalences f.pushforward) :
    IsIso (intrinsicShapeMap hY hX f) := by
  have : X.Quasicategory := f.leftExact.1
  have : Y.Quasicategory := f.leftExact.2.1
  obtain ⟨φ, hφ_push, hφ₁, hφ₂⟩ := exists_geometricMorphism_of_equivalence hY hX hf
  have hInvEq : categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse φ.inverseImage).2
      ⟨f.pushforward,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hφ₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hφ₁⟩
  have hEqMap : intrinsicShapeMap hY hX f = intrinsicShapeMap hY hX φ :=
    intrinsicShapeMap_congr_pushforward hY hX (hφ_push ▸ AreHomotopic.refl _)
  rw [hEqMap]
  exact isIso_intrinsicShapeMap_of_categoricalEquivalences_inverseImage hY hX φ hInvEq

/-- Categorically equivalent ∞-topoi have isomorphic intrinsic shapes in
`(proSpaces.{u}).HomotopyCategory`. -/
def intrinsicShapeIsoOfCategoricalEquivalence
    (hY : IsInfinityTopos.{u, u + 1} Y) (hX : IsInfinityTopos.{u, u + 1} X)
    {e : Y ⟶ X} (he : categoricalEquivalences e) :
    HomotopyCategory.mk hY.intrinsicShape ≅ HomotopyCategory.mk hX.intrinsicShape := by
  let φ : GeometricMorphism.{u, u + 1} Y X :=
    (exists_geometricMorphism_of_equivalence hY hX he).choose
  have hφ : φ.pushforward = e :=
    (exists_geometricMorphism_of_equivalence hY hX he).choose_spec.1
  have : IsIso (intrinsicShapeMap hY hX φ) :=
    isIso_intrinsicShapeMap_of_categoricalEquivalences_pushforward hY hX φ (hφ ▸ he)
  exact asIso (intrinsicShapeMap hY hX φ)

/-! ### Intrinsic shape of `spaces` and choice-free `HasTrivialShape` characterizations -/

/-- For the identity geometric morphism on `spaces.{u}`, `toposShape` agrees on the nose with the
final pro-space `proVertex (𝟙 spaces.{u}) isProSpace_id`. -/
theorem toposShape_identityMorphism_spaces :
    toposShape (identityMorphism isInfinityTopos_spaces.{u}) =
      proVertex (𝟙 spaces.{u}) isProSpace_id := by
  change proVertex (𝟙 spaces.{u} ≫ 𝟙 spaces.{u})
      (isProSpace_shapeFunctor (identityMorphism isInfinityTopos_spaces.{u})) =
    proVertex (𝟙 spaces.{u}) isProSpace_id
  have hid : (𝟙 spaces.{u} ≫ 𝟙 spaces.{u}) = 𝟙 spaces.{u} := Category.id_comp _
  exact @Eq.rec _ (𝟙 spaces.{u} ≫ 𝟙 spaces.{u})
    (fun F _ ↦ ∀ hF : IsProSpace F, proVertex F hF = proVertex (𝟙 spaces.{u}) isProSpace_id)
    (fun _ ↦ rfl) (𝟙 spaces.{u}) hid _

/-- Canonical isomorphism in `(proSpaces.{u}).HomotopyCategory` identifying the intrinsic shape of
`spaces.{u}` with the final pro-space `proVertex (𝟙 spaces.{u}) isProSpace_id`. -/
@[expose] def spacesIntrinsicShapeIso :
    HomotopyCategory.mk isInfinityTopos_spaces.{u}.intrinsicShape ≅
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id) :=
  isInfinityTopos_spaces.{u}.intrinsicShapeIso (identityMorphism isInfinityTopos_spaces.{u}) ≪≫
    eqToIso (congrArg HomotopyCategory.mk toposShape_identityMorphism_spaces)

/-- The intrinsic shape of `spaces.{u}` is a final object of `proSpaces.{u}`. -/
theorem isFinal_intrinsicShape_spaces :
    IsFinal proSpaces.{u} isInfinityTopos_spaces.{u}.intrinsicShape :=
  isFinal_of_nonempty_iso isFinal_proVertex_id.{u} ⟨spacesIntrinsicShapeIso.{u}.symm⟩

/-- The ∞-topos `spaces.{u}` has trivial shape. -/
theorem hasTrivialShape_spaces : HasTrivialShape spaces.{u} :=
  ⟨identityMorphism isInfinityTopos_spaces.{u}, by
    change AreHomotopic (𝟙 spaces.{u} ≫ 𝟙 spaces.{u}) (𝟙 spaces.{u})
    rw [Category.id_comp]
    exact AreHomotopic.refl _⟩

/-- Choice-free characterization of `HasTrivialShape X` directly via `hX.intrinsicShape` and the
identity pro-space `proVertex (𝟙 spaces.{u}) isProSpace_id`. -/
theorem hasTrivialShape_iff_intrinsicShapeIso (hX : IsInfinityTopos.{u, u + 1} X) :
    HasTrivialShape X ↔
      Nonempty (HomotopyCategory.mk hX.intrinsicShape ≅
        HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id)) :=
  hasTrivialShape_iff_nonempty_toposShape_iso hX.toSpacesGeometricMorphism

/-- Choice-free characterization of `HasTrivialShape X` by isomorphism of `hX.intrinsicShape` with
the intrinsic shape of `spaces.{u}`. -/
theorem hasTrivialShape_iff_intrinsicShapeIso_spaces (hX : IsInfinityTopos.{u, u + 1} X) :
    HasTrivialShape X ↔
      Nonempty (HomotopyCategory.mk hX.intrinsicShape ≅
        HomotopyCategory.mk isInfinityTopos_spaces.{u}.intrinsicShape) :=
  (hasTrivialShape_iff_intrinsicShapeIso hX).trans
    ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ spacesIntrinsicShapeIso.{u}.symm⟩,
     fun ⟨e⟩ ↦ ⟨e ≪≫ spacesIntrinsicShapeIso.{u}⟩⟩

/-- Choice-free characterization of `HasTrivialShape X` by homotopy of `hX.shapeEndofunctor` to
`𝟙 spaces.{u}`. -/
theorem hasTrivialShape_iff_areHomotopic_shapeEndofunctor (hX : IsInfinityTopos.{u, u + 1} X) :
    HasTrivialShape X ↔ AreHomotopic hX.shapeEndofunctor (𝟙 spaces.{u}) :=
  hasTrivialShape_iff_areHomotopic hX.toSpacesGeometricMorphism

/-- Choice-free characterization of `HasTrivialShape X` by full faithfulness of the canonical
inverse image functor `spaces.{u} ⟶ X`. -/
theorem hasTrivialShape_iff_isFullyFaithful_toSpacesGeometricMorphism
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasTrivialShape X ↔
      SimplicialMap.IsFullyFaithful hX.toSpacesGeometricMorphism.inverseImage :=
  hasTrivialShape_iff_isFullyFaithful hX.toSpacesGeometricMorphism

/-- Choice-free characterization of `HasTrivialShape X` by `hX.toSpacesGeometricMorphism` being an
intrinsic shape equivalence. -/
theorem hasTrivialShape_iff_isIntrinsicShapeEquivalence_toSpacesGeometricMorphism
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasTrivialShape X ↔ IsIntrinsicShapeEquivalence hX.toSpacesGeometricMorphism := by
  rw [hasTrivialShape_iff_isFullyFaithful_toSpacesGeometricMorphism hX,
    ← isShapeEquivalence_identityMorphism_iff hX.toSpacesGeometricMorphism,
    isShapeEquivalence_iff_isIntrinsicShapeEquivalence]

/-- Choice-free characterization of `HasTrivialShape X` by `hX.intrinsicShape` being a final object
of `proSpaces.{u}` (HTT Remark 7.1.6.12). -/
theorem hasTrivialShape_iff_isFinal_intrinsicShape
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasTrivialShape X ↔ IsFinal proSpaces.{u} hX.intrinsicShape :=
  (hasTrivialShape_iff_intrinsicShapeIso hX).trans
    ⟨fun ⟨e⟩ ↦ isFinal_of_nonempty_iso isFinal_proVertex_id.{u} ⟨e.symm⟩,
     fun hFin ↦ nonempty_iso_of_isFinal hFin isFinal_proVertex_id.{u}⟩

end ToposShape

end

end HigherToposTheory
