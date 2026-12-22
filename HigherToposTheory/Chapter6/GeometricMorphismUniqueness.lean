module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.LeftAdjointSpaces
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Direct and inverse images determine each other

[HTT Remarks 6.3.1.2 and 6.3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=618)
(April 9, 2017, printed p. 600).

`GeometricMorphism X Y` retains a direct image `f_* : X ⟶ Y` together with a left exact left adjoint
`f^* : Y ⟶ X`. In the source only `f_*` is given, so a functor `f : X ⟶ Y` is a geometric morphism
in the sense of the source if and only if `∃ φ : GeometricMorphism X Y, φ.pushforward = f`.

**Remark 6.3.1.2.** Let `φ` be a geometric morphism.

* `φ.InverseImageSpace` is the space of left adjoints of `φ.pushforward` with unit data. Its
  vertices carry exactly the inverse images of geometric morphisms with direct image `φ.pushforward`
  (`GeometricMorphism.exists_inverseImageSpace_functor_eq_iff`): all left adjoints of
  `φ.pushforward` are left exact. It is a contractible Kan complex
  (`GeometricMorphism.kanComplex_inverseImageSpace`,
  `GeometricMorphism.isWeaklyContractible_inverseImageSpace`).
* `φ.PushforwardSpace` is the space of right adjoints of `φ.inverseImage` with unit data, and has
  the corresponding properties.
* Two geometric morphisms have equivalent direct images if and only if they have equivalent inverse
  images (`GeometricMorphism.areHomotopic_pushforward_iff_inverseImage`).

**Remark 6.3.1.3.**

* An equivalence of ∞-topoi is a geometric morphism, and its inverse image is a homotopy inverse
  (`exists_geometricMorphism_of_equivalence`).
* Let `f` and `g` be homotopic. Then `f` is a geometric morphism if and only if `g` is
  (`exists_pushforward_eq_iff_of_areHomotopic`), because `f` and `g` have the same left adjoints
  (`AreHomotopic.isQuasicategoryLeftAdjoint_iff_right`). The corresponding statement for inverse
  images is `exists_inverseImage_eq_iff_of_areHomotopic`.

The ∞-categories of geometric morphisms and of their left adjoints (HTT Definition 6.3.1.10) and the
antiequivalence between them (HTT Remark 6.3.1.11) are treated separately.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-! ### Invariance of adjunctions and of left exactness -/

/-- Homotopic functors have the same left adjoints. -/
theorem AreHomotopic.isQuasicategoryLeftAdjoint_iff_right {C D : SSet.{w}} [C.Quasicategory]
    [D.Quasicategory] {g g' : D ⟶ C} (h : AreHomotopic g g') (f : C ⟶ D) :
    IsQuasicategoryLeftAdjoint f g ↔ IsQuasicategoryLeftAdjoint f g' :=
  ⟨fun hf ↦ hf.of_areHomotopic_right h, fun hf ↦ hf.of_areHomotopic_right h.symm⟩

/-- Homotopic functors have the same right adjoints. -/
theorem AreHomotopic.isQuasicategoryLeftAdjoint_iff_left {C D : SSet.{w}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} (h : AreHomotopic f f') (g : D ⟶ C) :
    IsQuasicategoryLeftAdjoint f g ↔ IsQuasicategoryLeftAdjoint f' g :=
  ⟨fun hf ↦ hf.of_areHomotopic_left h, fun hf ↦ hf.of_areHomotopic_left h.symm⟩

/-- If one left adjoint of a functor is left exact, then all its left adjoints are. -/
theorem IsLeftExact.of_commonRightAdjoint {C D : SSet.{w}} {f f' : C ⟶ D} {g : D ⟶ C}
    (hf : IsLeftExact f) (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' g) : IsLeftExact f' := by
  have : C.Quasicategory := hf.1
  have : D.Quasicategory := hf.2.1
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op f' _).2 (((isKappaLeftExact_iff_op f _).1
    hf).of_functionSpaceIsoClass_eq ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (h.op.areHomotopic_rightAdjoint h'.op)))

/-- An equivalence of ∞-categories is left exact. -/
private theorem isLeftExact_of_equivalence {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : categoricalEquivalences f) : IsLeftExact f := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op f _).2 (isKappaRightExact_of_categoricalEquivalence
    Cardinal.isRegular_aleph0 ((categoricalEquivalences_op_iff f).2 hf))

/-- An ∞-topos is an ∞-category. -/
private theorem quasicategory_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, _, _, hL, _⟩ := hX
  exact hL.2.1

/-! ### HTT Remark 6.3.1.2 -/

namespace GeometricMorphism

variable {X Y : SSet.{max (u + 1) v}}

/-- The geometric morphism with the same direct image and another left adjoint as its inverse
image. -/
@[expose] def replaceInverseImage (φ : GeometricMorphism.{u, v} X Y) (f : Y ⟶ X)
    (hf : IsQuasicategoryLeftAdjoint f φ.pushforward) : GeometricMorphism.{u, v} X Y where
  sourceTopos := φ.sourceTopos
  targetTopos := φ.targetTopos
  pushforward := φ.pushforward
  inverseImage := f
  adjunction := hf
  leftExact := φ.leftExact.of_commonRightAdjoint φ.adjunction hf

/-- The geometric morphism with the same inverse image and another right adjoint as its direct
image. -/
@[expose] def replacePushforward (φ : GeometricMorphism.{u, v} X Y) (g : X ⟶ Y)
    (hg : IsQuasicategoryLeftAdjoint φ.inverseImage g) : GeometricMorphism.{u, v} X Y where
  sourceTopos := φ.sourceTopos
  targetTopos := φ.targetTopos
  pushforward := g
  inverseImage := φ.inverseImage
  adjunction := hg
  leftExact := φ.leftExact

/-- The space of left adjoints of the direct image, with unit data. -/
@[expose] noncomputable def InverseImageSpace (φ : GeometricMorphism.{u, v} X Y) :
    SSet.{max (u + 1) v} :=
  have : Y.Quasicategory := φ.leftExact.1
  LeftAdjointSpace φ.pushforward ⟨φ.inverseImage, φ.adjunction⟩

/-- The space of right adjoints of the inverse image, with unit data. -/
@[expose] noncomputable def PushforwardSpace (φ : GeometricMorphism.{u, v} X Y) :
    SSet.{max (u + 1) v} :=
  have : Y.Quasicategory := φ.leftExact.1
  RightAdjointSpace φ.inverseImage ⟨φ.pushforward, φ.adjunction⟩

/-- The left adjoint of `φ.pushforward` at a vertex of `φ.InverseImageSpace`. -/
@[expose] noncomputable def InverseImageSpace.functor {φ : GeometricMorphism.{u, v} X Y}
    (p : φ.InverseImageSpace _⦋0⦌) : Y ⟶ X :=
  have : Y.Quasicategory := φ.leftExact.1
  LeftAdjointSpace.functor (hg := ⟨φ.inverseImage, φ.adjunction⟩) p

/-- The right adjoint of `φ.inverseImage` at a vertex of `φ.PushforwardSpace`. -/
@[expose] noncomputable def PushforwardSpace.functor {φ : GeometricMorphism.{u, v} X Y}
    (p : φ.PushforwardSpace _⦋0⦌) : X ⟶ Y :=
  have : Y.Quasicategory := φ.leftExact.1
  RightAdjointSpace.functor (hf := ⟨φ.pushforward, φ.adjunction⟩) p

variable (φ : GeometricMorphism.{u, v} X Y)

/-- The functors at the vertices of `φ.InverseImageSpace` are exactly the inverse images of the
geometric morphisms with direct image `φ.pushforward`. -/
theorem exists_inverseImageSpace_functor_eq_iff (f : Y ⟶ X) :
    (∃ p : φ.InverseImageSpace _⦋0⦌, InverseImageSpace.functor p = f) ↔
      ∃ ψ : GeometricMorphism.{u, v} X Y,
        ψ.pushforward = φ.pushforward ∧ ψ.inverseImage = f := by
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  refine (LeftAdjointSpace.exists_functor_eq_iff ⟨φ.inverseImage, φ.adjunction⟩ f).trans
    ⟨fun h ↦ ⟨φ.replaceInverseImage f h, rfl, rfl⟩, ?_⟩
  rintro ⟨ψ, h, rfl⟩
  exact h ▸ ψ.adjunction

/-- The functors at the vertices of `φ.PushforwardSpace` are exactly the direct images of the
geometric morphisms with inverse image `φ.inverseImage`. -/
theorem exists_pushforwardSpace_functor_eq_iff (g : X ⟶ Y) :
    (∃ p : φ.PushforwardSpace _⦋0⦌, PushforwardSpace.functor p = g) ↔
      ∃ ψ : GeometricMorphism.{u, v} X Y,
        ψ.inverseImage = φ.inverseImage ∧ ψ.pushforward = g := by
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  refine (RightAdjointSpace.exists_functor_eq_iff ⟨φ.pushforward, φ.adjunction⟩ g).trans
    ⟨fun h ↦ ⟨φ.replacePushforward g h, rfl, rfl⟩, ?_⟩
  rintro ⟨ψ, h, rfl⟩
  exact h ▸ ψ.adjunction

/-- The space of inverse images of a geometric morphism is a Kan complex. -/
theorem kanComplex_inverseImageSpace : φ.InverseImageSpace.KanComplex :=
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  kanComplex_leftAdjointSpace _

/-- **HTT Remark 6.3.1.2.** The direct image determines the inverse image up to contractible
ambiguity. -/
theorem isWeaklyContractible_inverseImageSpace : IsWeaklyContractible φ.InverseImageSpace :=
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  isWeaklyContractible_leftAdjointSpace _

/-- The space of direct images of a geometric morphism is a Kan complex. -/
theorem kanComplex_pushforwardSpace : φ.PushforwardSpace.KanComplex :=
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  kanComplex_rightAdjointSpace _

/-- **HTT Remark 6.3.1.2.** The inverse image determines the direct image up to contractible
ambiguity. -/
theorem isWeaklyContractible_pushforwardSpace : IsWeaklyContractible φ.PushforwardSpace :=
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  isWeaklyContractible_rightAdjointSpace _

/-- **HTT Remark 6.3.1.2.** Two geometric morphisms have equivalent direct images if and only if
they have equivalent inverse images. -/
theorem areHomotopic_pushforward_iff_inverseImage (φ ψ : GeometricMorphism.{u, v} X Y) :
    AreHomotopic φ.pushforward ψ.pushforward ↔ AreHomotopic φ.inverseImage ψ.inverseImage := by
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  exact ⟨fun h ↦ (φ.adjunction.of_areHomotopic_right h).areHomotopic_of_commonRightAdjoint
      ψ.adjunction,
    fun h ↦ (φ.adjunction.of_areHomotopic_left h).areHomotopic_rightAdjoint ψ.adjunction⟩

end GeometricMorphism

/-! ### HTT Remark 6.3.1.3 -/

section

variable {X Y : SSet.{max (u + 1) v}}

/-- **HTT Remark 6.3.1.3, first half.** An equivalence of ∞-topoi is a geometric morphism. Its
inverse image is a homotopy inverse. -/
theorem exists_geometricMorphism_of_equivalence (hX : IsInfinityTopos.{u, v} X)
    (hY : IsInfinityTopos.{u, v} Y) {e : X ⟶ Y} (he : categoricalEquivalences e) :
    ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = e ∧
      AreHomotopic (e ≫ φ.inverseImage) (𝟙 X) ∧ AreHomotopic (φ.inverseImage ≫ e) (𝟙 Y) := by
  have := quasicategory_of_isInfinityTopos hX
  have := quasicategory_of_isInfinityTopos hY
  obtain ⟨s, h, h'⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h
  have hs' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h'
  exact ⟨⟨hX, hY, e, s, isQuasicategoryLeftAdjoint_of_areHomotopic_id hs' hs,
    isLeftExact_of_equivalence ((categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h', h⟩)⟩,
    rfl, hs, hs'⟩

/-- **HTT Remark 6.3.1.3, second half.** Let `f` and `g` be homotopic functors. Then `f` is a
geometric morphism if and only if `g` is a geometric morphism. -/
theorem exists_pushforward_eq_iff_of_areHomotopic {f g : X ⟶ Y} (h : AreHomotopic f g) :
    (∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = f) ↔
      ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = g := by
  suffices key : ∀ {f g : X ⟶ Y}, AreHomotopic f g →
      (∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = f) →
        ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = g from ⟨key h, key h.symm⟩
  rintro f g h ⟨φ, rfl⟩
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  exact ⟨φ.replacePushforward g ((h.isQuasicategoryLeftAdjoint_iff_right _).1 φ.adjunction), rfl⟩

/-- The analogue of HTT Remark 6.3.1.3 for inverse images: let `f` and `g` be homotopic functors.
Then `f` is the inverse image of a geometric morphism if and only if `g` is. -/
theorem exists_inverseImage_eq_iff_of_areHomotopic {f g : Y ⟶ X} (h : AreHomotopic f g) :
    (∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = f) ↔
      ∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = g := by
  suffices key : ∀ {f g : Y ⟶ X}, AreHomotopic f g →
      (∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = f) →
        ∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = g from ⟨key h, key h.symm⟩
  rintro f g h ⟨φ, rfl⟩
  have : Y.Quasicategory := φ.leftExact.1
  have : X.Quasicategory := φ.leftExact.2.1
  exact ⟨φ.replaceInverseImage g ((h.isQuasicategoryLeftAdjoint_iff_left _).1 φ.adjunction), rfl⟩

end

end HigherToposTheory
