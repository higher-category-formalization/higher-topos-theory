module

public import HigherToposTheory.Chapter7.ToposShape.ShapeMorphism
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Shape equivalences

[HTT Remarks 7.1.6.5 and 7.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732).

* `shapeIso`: the shape of an ∞-topos does not depend on the choice of the geometric morphism to `𝒮`
  and of its inverse image, up to a canonical equivalence. The morphisms of shapes are compatible
  with these equivalences (`shapeIso_hom_comp_shapeMap`).
* `IsShapeEquivalence p q`: the geometric morphism `p` induces an equivalence of shapes. The choice
  of the geometric morphism `q` to `𝒮` does not matter (`isShapeEquivalence_iff`).
* `isShapeEquivalence_of_isFullyFaithful`: if `p^*` is fully faithful, then `p` is a shape
  equivalence. In particular equivalences of ∞-topoi are shape equivalences.
* `nonempty_toposShape_iso_id_iff`: the shape of `X` is equivalent to the final pro-space if and
  only if the inverse image `𝒮 ⟶ X` is fully faithful.
* `isShapeEquivalence_identityMorphism_iff`: this holds if and only if the geometric morphism from
  `X` to `𝒮` is a shape equivalence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

variable {X Y Z : SSet.{u + 1}}

private theorem isQuasicategoryLeftAdjoint_id (hX : IsInfinityTopos.{u, u + 1} X) :
    IsQuasicategoryLeftAdjoint (𝟙 X) (𝟙 X) := by
  have : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  exact isQuasicategoryLeftAdjoint_of_iso (Iso.refl X)

private theorem isLeftExact_id (hX : IsInfinityTopos.{u, u + 1} X) : IsLeftExact (𝟙 X) := by
  have : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  exact isLeftExact_of_isIso _

private theorem isFullyFaithful_id (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (𝟙 X) := by
  have : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  exact (isQuasicategoryLeftAdjoint_id hX).isFullyFaithful_iff_areHomotopic_id.2
    (Category.id_comp (𝟙 X) ▸ .refl _)

private theorem areHomotopic_of_eq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) : AreHomotopic f g :=
  h ▸ .refl _

/-- The identity geometric morphism of an ∞-topos. -/
@[expose] def identityMorphism (hX : IsInfinityTopos.{u, u + 1} X) :
    GeometricMorphism.{u, u + 1} X X where
  sourceTopos := hX
  targetTopos := hX
  pushforward := 𝟙 X
  inverseImage := 𝟙 X
  adjunction := by exact isQuasicategoryLeftAdjoint_id hX
  leftExact := by exact isLeftExact_id hX

/-- **HTT Remark 7.1.6.6.** The shape does not depend on the choice of the geometric morphism to
`𝒮` and of its inverse image: the shapes for two choices are canonically equivalent. -/
def shapeIso (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    HomotopyCategory.mk (toposShape q) ≅ HomotopyCategory.mk (toposShape q') where
  hom := shapeMap (identityMorphism q.sourceTopos) q' q
  inv := shapeMap (identityMorphism q.sourceTopos) q q'
  hom_inv_id := (shapeMap_comp _ _ _ _ _).trans
    (shapeMap_id q (areHomotopic_of_eq (Category.id_comp _)))
  inv_hom_id := (shapeMap_comp _ _ _ _ _).trans
    (shapeMap_id q' (areHomotopic_of_eq (Category.id_comp _)))

/-- `shapeIso q q'` is the morphism of shapes of the identity, for the choices `q'` and `q`. -/
theorem shapeIso_hom (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    (shapeIso q q').hom = shapeMap (identityMorphism q.sourceTopos) q' q := by rfl

/-- The inverse of `shapeIso q q'` is the morphism of shapes of the identity, for the choices `q`
and `q'`. -/
theorem shapeIso_inv (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    (shapeIso q q').inv = shapeMap (identityMorphism q.sourceTopos) q q' := by rfl

variable (p : GeometricMorphism.{u, u + 1} Y X)

/-- The morphisms of shapes for different choices of the geometric morphisms to `𝒮` correspond to
each other under the canonical equivalences `shapeIso`. -/
theorem shapeIso_hom_comp_shapeMap (qX qX' : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY qY' : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    (shapeIso qY qY').hom ≫ shapeMap p qX' qY' = shapeMap p qX qY ≫ (shapeIso qX qX').hom := by
  refine (shapeMap_comp p (identityMorphism qY.sourceTopos) qX' qY' qY).trans (Eq.trans ?_
    (shapeMap_comp (identityMorphism qX.sourceTopos) p qX' qX qY).symm)
  exact shapeMap_congr _ _ _ (areHomotopic_of_eq
    ((Category.comp_id p.inverseImage).trans (Category.id_comp p.inverseImage).symm))

/-- **Shape equivalences (HTT Remark 7.1.6.5).** A geometric morphism `p : Y ⟶ X` is a shape
equivalence if it induces an equivalence `Sh(Y) ⟶ Sh(X)`. Here `q` is a geometric morphism from `X`
to `𝒮`; the condition does not depend on it by `isShapeEquivalence_iff`. -/
@[expose] def IsShapeEquivalence (q : GeometricMorphism.{u, u + 1} X spaces.{u}) : Prop :=
  IsIso (shapeMap p q (p.comp q))

/-- A geometric morphism is a shape equivalence if and only if it induces an equivalence of shapes
for one, or for every, choice of the geometric morphisms to `𝒮`. -/
theorem isShapeEquivalence_iff (q qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    IsShapeEquivalence p q ↔ IsIso (shapeMap p qX qY) := by
  have h := shapeIso_hom_comp_shapeMap p q qX (p.comp q) qY
  rw [IsShapeEquivalence]
  constructor
  · intro h'
    have : IsIso ((shapeIso (p.comp q) qY).hom ≫ shapeMap p qX qY) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left (shapeIso (p.comp q) qY).hom _
  · intro h'
    have : IsIso (shapeMap p q (p.comp q) ≫ (shapeIso q qX).hom) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (shapeIso q qX).hom

/-- If the inverse image `p^*` is fully faithful, then `p` is a shape equivalence. -/
theorem isShapeEquivalence_of_isFullyFaithful (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) : IsShapeEquivalence p q := by
  have := p.targetTopos.quasicategory_ambient
  have := p.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
  have h₁ : IsIso (unitClass η) := isIso_unitClass_of_isFullyFaithful η hη hp
  refine (isIso_shapeMap_iff p q (p.comp q)).2 ?_
  rw [shapeClass_eq_unit p q η hη]
  have h₂ := Functor.map_isIso (mapHomotopyCategory ((ihom X).map q.pushforward)) (unitClass η)
  exact Functor.map_isIso (mapHomotopyCategory ((pre q.inverseImage).app spaces.{u})) _

/-- An equivalence of ∞-topoi is a shape equivalence. -/
theorem isShapeEquivalence_of_categoricalEquivalences
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hp : categoricalEquivalences p.inverseImage) : IsShapeEquivalence p q := by
  have := p.targetTopos.quasicategory_ambient
  have := p.sourceTopos.quasicategory_ambient
  exact isShapeEquivalence_of_isFullyFaithful p q
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hp)).1

/-- Composites of shape equivalences are shape equivalences. -/
theorem IsShapeEquivalence.comp {p : GeometricMorphism.{u, u + 1} Y X}
    {p' : GeometricMorphism.{u, u + 1} Z Y} {q : GeometricMorphism.{u, u + 1} X spaces.{u}}
    {q' : GeometricMorphism.{u, u + 1} Y spaces.{u}}
    (hp' : IsShapeEquivalence p' q') (hp : IsShapeEquivalence p q) :
    IsShapeEquivalence (p'.comp p) q := by
  have h' := (isShapeEquivalence_iff p' q' (p.comp q) (p'.comp (p.comp q))).1 hp'
  rw [IsShapeEquivalence] at hp
  refine (isShapeEquivalence_iff (p'.comp p) q q (p'.comp (p.comp q))).2 ?_
  rw [← shapeMap_comp p p' q (p.comp q)]
  infer_instance

/-! ### Trivial shape -/

/-- The shape of `X` is equivalent to the final pro-space, the identity functor, if and only if the
inverse image `𝒮 ⟶ X` is fully faithful. The equivalence may be arbitrary. -/
theorem nonempty_toposShape_iso_id_iff (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty (HomotopyCategory.mk (toposShape q) ≅
      HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id)) ↔
      SimplicialMap.IsFullyFaithful q.inverseImage := by
  have := q.sourceTopos.quasicategory_ambient
  rw [q.adjunction.isFullyFaithful_iff_areHomotopic_id, toposShape, nonempty_proVertex_iso_iff,
    ← areHomotopic_iff_nonempty_iso]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- A geometric morphism `q : X ⟶ 𝒮` is a shape equivalence if and only if `q^*` is fully
faithful, that is, if and only if `X` has trivial shape. -/
theorem isShapeEquivalence_identityMorphism_iff (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsShapeEquivalence q (identityMorphism q.targetTopos) ↔
      SimplicialMap.IsFullyFaithful q.inverseImage := by
  refine ⟨fun h ↦ ?_, isShapeEquivalence_of_isFullyFaithful q _⟩
  refine (nonempty_toposShape_iso_id_iff q).1 ?_
  have h' := (isShapeEquivalence_iff q (identityMorphism q.targetTopos)
    (identityMorphism q.targetTopos) q).1 h
  have h₁ := (nonempty_toposShape_iso_id_iff (identityMorphism q.targetTopos)).2
    (isFullyFaithful_id q.targetTopos)
  exact ⟨asIso (shapeMap q (identityMorphism q.targetTopos) q) ≪≫ h₁.some⟩

/-- Trivial shape in terms of adjoint functors, without a chosen geometric morphism. -/
theorem exists_toposShape_iso_id_iff (hX : IsInfinityTopos.{u, u + 1} X) :
    (∃ q : GeometricMorphism.{u, u + 1} X spaces.{u},
      Nonempty (HomotopyCategory.mk (toposShape q) ≅
        HomotopyCategory.mk (proVertex (𝟙 spaces.{u}) isProSpace_id))) ↔
      ∃ (F : spaces.{u} ⟶ X) (G : X ⟶ spaces.{u}), IsQuasicategoryLeftAdjoint F G ∧
        IsLeftExact F ∧ SimplicialMap.IsFullyFaithful F :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨_, _, q.adjunction, q.leftExact, (nonempty_toposShape_iso_id_iff q).1 hq⟩,
    fun ⟨F, G, h, hF, hF'⟩ ↦
      ⟨⟨hX, isInfinityTopos_spaces, G, F, h, hF⟩, (nonempty_toposShape_iso_id_iff _).2 hF'⟩⟩

end

end HigherToposTheory.ToposShape
