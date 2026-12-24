module

public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
public import HigherToposTheory.Chapter6.ToposAdjointFunctors
public import HigherToposTheory.Chapter7.ClosedComplementSubtopos

import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter5.RightAdjointUniqueness
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# The ∞-categories of geometric morphisms and their left adjoints

[HTT Definition 6.3.1.10 and Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)
(April 9, 2017, printed p. 602).

For ∞-topoi `X` and `Y`:

* **Definition 6.3.1.10.**
  * `funGeometricMorphisms X Y` is the full subcategory `Fun_*(X, Y)` of `Fun(X, Y)` spanned by
    geometric morphisms `f_* : X ⟶ Y` (functors admitting a left exact left adjoint).
  * `funInverseImages Y X` is the full subcategory `Fun^*(Y, X)` of `Fun(Y, X)` spanned by their
    left adjoints `f^* : Y ⟶ X` (equivalently, left exact functors admitting a right adjoint, or
    left exact small-colimit-preserving functors by the adjoint functor theorem for ∞-topoi).
  Both are quasicategories (`quasicategory_funGeometricMorphisms`,
  `quasicategory_funInverseImages`), with fully faithful inclusions into the functor quasicategories,
  vertices characterized against `GeometricMorphism`, and edges identified with simplicial
  homotopies (`funGeometricMorphismsEdgeEquiv`, `funInverseImagesEdgeEquiv`).

* **Remark 6.3.1.11.**
  Restricting the coherent simplicial set of paired adjunctions `Paired Y X` from
  [HTT Proposition 5.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=378) to
  `funInverseImages Y X` produces the exact same subcomplex `pairedGeometricMorphisms X Y` as
  restricting along `(funGeometricMorphisms X Y).op`: at every vertex `(f^*, f_*)` of `Paired Y X`,
  `f^*` is a left exact left adjoint if and only if `f_*` is a geometric morphism (using
  `GeometricMorphism.replacePushforward` and `GeometricMorphism.replaceInverseImage`).
  Consequently, both endpoint projections
  ```
  funInverseImages Y X  <~--  pairedGeometricMorphisms X Y  --~>  (funGeometricMorphisms X Y).op
  ```
  are pullbacks of the trivial Kan fibrations `leftEndpoint Y X` and `rightEndpoint Y X`, hence
  trivial Kan fibrations themselves. Their section spaces are contractible Kan complexes
  (`trivialKanFibrations_geometricMorphismLeftComparisonSections`,
  `trivialKanFibrations_geometricMorphismRightComparisonSections`), and any two sections induce
  homotopic categorical equivalences (`areHomotopic_of_sections_pairedGeometricMorphismsLeft`,
  `areHomotopic_of_sections_pairedGeometricMorphismsRight`). This gives the canonical
  antiequivalences in both directions (`exists_funInverseImages_antiequivalence`,
  `exists_funGeometricMorphisms_antiequivalence`), compatible with the Proposition 5.2.6.2
  antiequivalence (`exists_adjointFunctorEquivalence_restricts_geometricMorphisms`) and able to
  match any prescribed geometric morphism strictly on vertices
  (`exists_funInverseImages_antiequivalence_at`,
  `exists_funGeometricMorphisms_antiequivalence_at`).

* **Comparison with `ClosedComplementSubtopos.geometricMorphisms`.**
  For ∞-topoi `X` and `Y`, `funGeometricMorphisms X Y` coincides strictly as a subcomplex of
  `Fun(X, Y)` with the general full subcategory `ClosedComplementSubtopos.geometricMorphisms X Y`
  (`funGeometricMorphisms_eq_geometricMorphisms`, with canonical isomorphism
  `funGeometricMorphismsIsoClosedComplement`), so the Remark 6.3.1.11 antiequivalence applies
  directly to `ClosedComplementSubtopos.geometricMorphisms X Y`
  (`exists_funInverseImages_antiequivalence_closedComplement`,
  `exists_closedComplementGeometricMorphisms_antiequivalence`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Helper lemmas -/

private theorem quasicategory_of_isInfinityTopos {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, _, _, hL, _⟩ := hX
  exact hL.2.1

private theorem categoricalEquivalences_of_trivialKanFibrations {A B : SSet.{w}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : SSet.categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hf

private theorem exists_section_of_trivialKan {A B : SSet.{w}} {p : A ⟶ B}
    (hp : trivialKanFibrations p) : ∃ s : B ⟶ A, s ≫ p = 𝟙 B := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  let i : (⊥ : B.Subcomplex).toSSet ⟶ B := (⊥ : B.Subcomplex).ι
  have := hp i inferInstance
  have sq : CommSq (Subcomplex.isInitialBot.to A) i p (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

private theorem areHomotopic_of_sections_of_trivialKanFibrations {A B C : SSet.{w}}
    [C.Quasicategory] {p : A ⟶ B} (hp : trivialKanFibrations p) (q : A ⟶ C)
    {s₁ s₂ : B ⟶ A} (hs₁ : s₁ ≫ p = 𝟙 B) (hs₂ : s₂ ≫ p = 𝟙 B) :
    AreHomotopic (s₁ ≫ q) (s₂ ≫ q) := by
  let J := SSet.coherentIso.{w}
  have := coherentIso_kanComplex.{w}
  let i₀ : B ⟶ B ⊗ J := lift (𝟙 B) (SSet.const SSet.coherentIso.x₀)
  let i₁ : B ⟶ B ⊗ J := lift (𝟙 B) (SSet.const SSet.coherentIso.x₁)
  let i : B ⨿ B ⟶ B ⊗ J := coprod.desc i₀ i₁
  have hi : Mono i := mono_coprod_desc_const_endpoints B J coherentIso_x₀_ne_x₁
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  have := hp i hi
  have sq : CommSq (coprod.desc s₁ s₂) i p (fst B J) := ⟨by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, hs₁, coprod.inl_desc_assoc, lift_fst]
    · rw [coprod.inr_desc_assoc, hs₂, coprod.inr_desc_assoc, lift_fst]⟩
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ (s₁ ≫ q) (s₂ ≫ q)).2
      ⟨sq.lift ≫ q, ?_, ?_⟩
  · have h0 := congrArg (coprod.inl ≫ ·) sq.fac_left
    simp only [i, coprod.inl_desc_assoc, coprod.inl_desc] at h0
    rw [← Category.assoc, h0]
  · have h1 := congrArg (coprod.inr ≫ ·) sq.fac_left
    simp only [i, coprod.inr_desc_assoc, coprod.inr_desc] at h1
    rw [← Category.assoc, h1]

private theorem sectionSpace_trivialKanFibrations {A B : SSet.{w}} {p : A ⟶ B}
    (hp : trivialKanFibrations p) :
    trivialKanFibrations
      (pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint (𝟙 B))) := by
  apply trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp ⊢
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction B) i p).1
    (hp ((tensorLeft B).map i) (inferInstance : Mono ((tensorLeft B).map i)))

/-! ### HTT Definition 6.3.1.10: `Fun_*(X, Y)` and `Fun^*(Y, X)` -/

section Definition63110

variable {X Y : SSet.{max (u + 1) v}}

set_option linter.checkUnivs false in
/-- **[HTT Definition 6.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620).**
For ∞-topoi `X` and `Y`, `funGeometricMorphisms X Y` is the full subcategory `Fun_*(X, Y)` of
`Fun(X, Y)` spanned by geometric morphisms `f_* : X ⟶ Y`. -/
abbrev funGeometricMorphisms (X Y : SSet.{max (u + 1) v}) :
    (functorSimplicialSet X Y).Subcomplex :=
  fullSubcategory (functorSimplicialSet X Y) fun x ↦
    ∃ φ : GeometricMorphism.{u, v} X Y,
      φ.pushforward = functorSimplicialSetVertexEquiv X Y (HomotopyCategory.objEquiv x)

set_option linter.checkUnivs false in
/-- **[HTT Definition 6.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620).**
For ∞-topoi `X` and `Y`, `funInverseImages Y X` is the full subcategory `Fun^*(Y, X)` of
`Fun(Y, X)` spanned by the left adjoints `f^* : Y ⟶ X` of geometric morphisms from `X` to `Y`. -/
abbrev funInverseImages (Y X : SSet.{max (u + 1) v}) :
    (functorSimplicialSet Y X).Subcomplex :=
  fullSubcategory (functorSimplicialSet Y X) fun x ↦
    ∃ φ : GeometricMorphism.{u, v} X Y,
      φ.inverseImage = functorSimplicialSetVertexEquiv Y X (HomotopyCategory.objEquiv x)

/-- `Fun_*(X, Y)` is a quasicategory whenever `Y` is a quasicategory. -/
theorem quasicategory_funGeometricMorphisms (X Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    (funGeometricMorphisms.{u, v} X Y : SSet).Quasicategory := by
  let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  exact fullSubcategory_quasicategory _

/-- `Fun^*(Y, X)` is a quasicategory whenever `X` is a quasicategory. -/
theorem quasicategory_funInverseImages (Y X : SSet.{max (u + 1) v}) [X.Quasicategory] :
    (funInverseImages.{u, v} Y X : SSet).Quasicategory := by
  let : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory Y X
  exact fullSubcategory_quasicategory _

/-- For ∞-topoi `X` and `Y`, `Fun_*(X, Y)` is an ∞-category (quasicategory). -/
theorem IsInfinityTopos.quasicategory_funGeometricMorphisms
    (X : SSet.{max (u + 1) v}) {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y) :
    (funGeometricMorphisms.{u, v} X Y : SSet).Quasicategory := by
  have := quasicategory_of_isInfinityTopos hY
  exact HigherToposTheory.quasicategory_funGeometricMorphisms X Y

/-- For ∞-topoi `X` and `Y`, `Fun^*(Y, X)` is an ∞-category (quasicategory). -/
theorem IsInfinityTopos.quasicategory_funInverseImages
    (Y : SSet.{max (u + 1) v}) {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    (funInverseImages.{u, v} Y X : SSet).Quasicategory := by
  have := quasicategory_of_isInfinityTopos hX
  exact HigherToposTheory.quasicategory_funInverseImages Y X

/-- The inclusion `Fun_*(X, Y) ↪ Fun(X, Y)` is fully faithful. -/
theorem isFullyFaithful_funGeometricMorphisms_ι (X Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    SimplicialMap.IsFullyFaithful (funGeometricMorphisms.{u, v} X Y).ι := by
  let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  exact isFullyFaithful_fullSubcategory_ι _

/-- The inclusion `Fun^*(Y, X) ↪ Fun(Y, X)` is fully faithful. -/
theorem isFullyFaithful_funInverseImages_ι (Y X : SSet.{max (u + 1) v}) [X.Quasicategory] :
    SimplicialMap.IsFullyFaithful (funInverseImages.{u, v} Y X).ι := by
  let : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory Y X
  exact isFullyFaithful_fullSubcategory_ι _

/-- A vertex of `Fun(X, Y)` belongs to `Fun_*(X, Y)` if and only if its functor is the pushforward
of a geometric morphism from `X` to `Y`. -/
theorem mem_funGeometricMorphisms_obj_zero_iff (x : (functorSimplicialSet X Y) _⦋0⦌) :
    x ∈ (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) ↔
      ∃ φ : GeometricMorphism.{u, v} X Y,
        φ.pushforward = functorSimplicialSetVertexEquiv X Y x :=
  mem_fullSubcategory_obj_zero _ x

/-- A functor `f : X ⟶ Y` gives a vertex of `Fun_*(X, Y)` if and only if it is the direct image
of a geometric morphism. -/
theorem mem_funGeometricMorphisms_symm_iff (f : X ⟶ Y) :
    (functorSimplicialSetVertexEquiv X Y).symm f ∈
        (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) ↔
      ∃ φ : GeometricMorphism.{u, v} X Y, φ.pushforward = f := by
  rw [mem_funGeometricMorphisms_obj_zero_iff, Equiv.apply_symm_apply]

/-- For ∞-topoi `X` and `Y`, a functor `f : X ⟶ Y` gives a vertex of `Fun_*(X, Y)` if and only if
it admits a left exact left adjoint. -/
theorem mem_funGeometricMorphisms_symm_iff_exists_leftExact_leftAdjoint
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) (f : X ⟶ Y) :
    (functorSimplicialSetVertexEquiv X Y).symm f ∈
        (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) ↔
      ∃ g : Y ⟶ X, IsQuasicategoryLeftAdjoint g f ∧ IsLeftExact g := by
  rw [mem_funGeometricMorphisms_symm_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩
  · rintro ⟨g, hadj, hlex⟩
    exact ⟨⟨hX, hY, f, g, hadj, hlex⟩, rfl⟩

/-- For ∞-topoi `X` and `Y`, `funGeometricMorphisms X Y` coincides strictly with
`ClosedComplementSubtopos.geometricMorphisms X Y` as subcomplexes of `Fun(X, Y)`. -/
theorem funGeometricMorphisms_eq_geometricMorphisms
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    funGeometricMorphisms.{u, v} X Y = ClosedComplementSubtopos.geometricMorphisms X Y := by
  ext d x
  refine forall_congr' fun w ↦ ⟨?_, fun ⟨g, hadj, hlex⟩ ↦ ⟨⟨hX, hY, _, g, hadj, hlex⟩, rfl⟩⟩
  rintro ⟨φ, hφ⟩
  have h := φ.adjunction
  rw [hφ] at h
  exact ⟨φ.inverseImage, h, φ.leftExact⟩

/-- The canonical isomorphism between `funGeometricMorphisms X Y` and
`ClosedComplementSubtopos.geometricMorphisms X Y` for ∞-topoi `X` and `Y`. -/
@[expose]
def funGeometricMorphismsIsoClosedComplement
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    (funGeometricMorphisms.{u, v} X Y : SSet) ≅
      (ClosedComplementSubtopos.geometricMorphisms X Y : SSet) where
  hom := Subcomplex.homOfLE (X := functorSimplicialSet X Y)
    (funGeometricMorphisms_eq_geometricMorphisms hX hY).le
  inv := Subcomplex.homOfLE (X := functorSimplicialSet X Y)
    (funGeometricMorphisms_eq_geometricMorphisms hX hY).ge
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl

@[reassoc (attr := simp)]
theorem funGeometricMorphismsIsoClosedComplement_hom_ι
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    (funGeometricMorphismsIsoClosedComplement hX hY).hom ≫
        (ClosedComplementSubtopos.geometricMorphisms X Y).ι =
      (funGeometricMorphisms.{u, v} X Y).ι :=
  Subcomplex.homOfLE_ι (X := functorSimplicialSet X Y)
    (funGeometricMorphisms_eq_geometricMorphisms hX hY).le

@[reassoc (attr := simp)]
theorem funGeometricMorphismsIsoClosedComplement_inv_ι
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    (funGeometricMorphismsIsoClosedComplement hX hY).inv ≫
        (funGeometricMorphisms.{u, v} X Y).ι =
      (ClosedComplementSubtopos.geometricMorphisms X Y).ι :=
  Subcomplex.homOfLE_ι (X := functorSimplicialSet X Y)
    (funGeometricMorphisms_eq_geometricMorphisms hX hY).ge

/-- A vertex of `Fun(Y, X)` belongs to `Fun^*(Y, X)` if and only if its functor is the inverse
image of a geometric morphism from `X` to `Y`. -/
theorem mem_funInverseImages_obj_zero_iff (x : (functorSimplicialSet Y X) _⦋0⦌) :
    x ∈ (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) ↔
      ∃ φ : GeometricMorphism.{u, v} X Y,
        φ.inverseImage = functorSimplicialSetVertexEquiv Y X x :=
  mem_fullSubcategory_obj_zero _ x

/-- A functor `g : Y ⟶ X` gives a vertex of `Fun^*(Y, X)` if and only if it is the inverse image
of a geometric morphism. -/
theorem mem_funInverseImages_symm_iff (g : Y ⟶ X) :
    (functorSimplicialSetVertexEquiv Y X).symm g ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) ↔
      ∃ φ : GeometricMorphism.{u, v} X Y, φ.inverseImage = g := by
  rw [mem_funInverseImages_obj_zero_iff, Equiv.apply_symm_apply]

/-- For ∞-topoi `X` and `Y`, a functor `g : Y ⟶ X` gives a vertex of `Fun^*(Y, X)` if and only if
it is left exact and admits a right adjoint. -/
theorem mem_funInverseImages_symm_iff_exists_rightAdjoint_and_isLeftExact
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) (g : Y ⟶ X) :
    (functorSimplicialSetVertexEquiv Y X).symm g ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) ↔
      (∃ f : X ⟶ Y, IsQuasicategoryLeftAdjoint g f) ∧ IsLeftExact g := by
  rw [mem_funInverseImages_symm_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨φ.pushforward, φ.adjunction⟩, φ.leftExact⟩
  · rintro ⟨⟨f, hadj⟩, hlex⟩
    exact ⟨⟨hX, hY, f, g, hadj, hlex⟩, rfl⟩

/-- For ∞-topoi `X` and `Y`, a functor `g : Y ⟶ X` gives a vertex of `Fun^*(Y, X)` if and only if
it preserves small colimits and is left exact (by the adjoint functor theorem for ∞-topoi). -/
theorem mem_funInverseImages_symm_iff_preservesSmallColimits_and_isLeftExact
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) (g : Y ⟶ X) :
    (functorSimplicialSetVertexEquiv Y X).symm g ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) ↔
      PreservesSmallColimits.{u} g ∧ IsLeftExact g := by
  rw [mem_funInverseImages_symm_iff_exists_rightAdjoint_and_isLeftExact hX hY g]
  constructor
  · rintro ⟨⟨f, hadj⟩, hlex⟩
    exact ⟨fun {_} _ c hc ↦ hadj.isColimitDiagram_comp c hc, hlex⟩
  · rintro ⟨hcolim, hlex⟩
    exact ⟨hY.exists_rightAdjoint hX hcolim, hlex⟩

/-- Membership in `Fun_*(X, Y)` is invariant under homotopy of functors (HTT Remark 6.3.1.3). -/
theorem mem_funGeometricMorphisms_iff_of_areHomotopic {f g : X ⟶ Y} (h : AreHomotopic f g) :
    (functorSimplicialSetVertexEquiv X Y).symm f ∈
        (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) ↔
      (functorSimplicialSetVertexEquiv X Y).symm g ∈
        (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) := by
  rw [mem_funGeometricMorphisms_symm_iff, mem_funGeometricMorphisms_symm_iff]
  exact exists_pushforward_eq_iff_of_areHomotopic h

/-- Membership in `Fun^*(Y, X)` is invariant under homotopy of functors. -/
theorem mem_funInverseImages_iff_of_areHomotopic {f g : Y ⟶ X} (h : AreHomotopic f g) :
    (functorSimplicialSetVertexEquiv Y X).symm f ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) ↔
      (functorSimplicialSetVertexEquiv Y X).symm g ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) := by
  rw [mem_funInverseImages_symm_iff, mem_funInverseImages_symm_iff]
  exact exists_inverseImage_eq_iff_of_areHomotopic h

/-- The vertex of `Fun_*(X, Y)` corresponding to a geometric morphism `φ`. -/
@[expose]
def GeometricMorphism.pushforwardVertex (φ : GeometricMorphism.{u, v} X Y) :
    (funGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌ :=
  ⟨(functorSimplicialSetVertexEquiv X Y).symm φ.pushforward,
    (mem_funGeometricMorphisms_symm_iff φ.pushforward).2 ⟨φ, rfl⟩⟩

/-- The vertex of `Fun^*(Y, X)` corresponding to the inverse image of a geometric morphism `φ`. -/
@[expose]
def GeometricMorphism.inverseImageVertex (φ : GeometricMorphism.{u, v} X Y) :
    (funInverseImages.{u, v} Y X : SSet) _⦋0⦌ :=
  ⟨(functorSimplicialSetVertexEquiv Y X).symm φ.inverseImage,
    (mem_funInverseImages_symm_iff φ.inverseImage).2 ⟨φ, rfl⟩⟩

@[simp]
theorem GeometricMorphism.pushforwardVertex_val (φ : GeometricMorphism.{u, v} X Y) :
    functorSimplicialSetVertexEquiv X Y φ.pushforwardVertex.val = φ.pushforward :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem GeometricMorphism.inverseImageVertex_val (φ : GeometricMorphism.{u, v} X Y) :
    functorSimplicialSetVertexEquiv Y X φ.inverseImageVertex.val = φ.inverseImage :=
  Equiv.apply_symm_apply _ _

/-- Edges in a full subcomplex of `Fun(A, B)` correspond bijectively to edges in `Fun(A, B)`
between the underlying vertices, hence to simplicial homotopies between the underlying functors. -/
private def fullSubcategoryEdgeEquiv {C : SSet.{w}} (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet) _⦋0⦌) :
    SSet.Edge x y ≃ SSet.Edge x.val y.val where
  toFun e := e.map (fullSubcategory C P).ι
  invFun e := SSet.Edge.mk
    ⟨e.edge, (mem_fullSubcategory_obj P e.edge).2 fun v ↦ by
      generalize hv₀ : v.toOrderHom 0 = k
      fin_cases k
      · have hv : v = SimplexCategory.δ (1 : Fin 2) := by
          ext i
          fin_cases i
          simpa [SimplexCategory.δ] using congrArg Fin.val hv₀
        rw [hv]
        have hsrc : C.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x.val := e.src_eq
        rw [hsrc]
        exact (mem_fullSubcategory_obj_zero P x.val).1 x.property
      · have hv : v = SimplexCategory.δ (0 : Fin 2) := by
          ext i
          fin_cases i
          simpa [SimplexCategory.δ] using congrArg Fin.val hv₀
        rw [hv]
        have htgt : C.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y.val := e.tgt_eq
        rw [htgt]
        exact (mem_fullSubcategory_obj_zero P y.val).1 y.property⟩
    (Subtype.ext e.src_eq)
    (Subtype.ext e.tgt_eq)
  left_inv e := SSet.Edge.ext (Subtype.ext rfl)
  right_inv e := SSet.Edge.ext rfl

/-- Edges in `Fun_*(X, Y)` between two geometric morphisms correspond bijectively to simplicial
homotopies (natural transformations) between their pushforward functors. -/
def funGeometricMorphismsEdgeEquiv (f g : (funGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌) :
    SSet.Edge f g ≃
      SSet.Homotopy (functorSimplicialSetVertexEquiv X Y f.val)
        (functorSimplicialSetVertexEquiv X Y g.val) :=
  (fullSubcategoryEdgeEquiv _ f g).trans
    ((Equiv.cast (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])).trans
      (functorSimplicialSetEdgeEquiv (functorSimplicialSetVertexEquiv X Y f.val)
        (functorSimplicialSetVertexEquiv X Y g.val)))

/-- Edges in `Fun^*(Y, X)` between two inverse image functors correspond bijectively to simplicial
homotopies (natural transformations) between them. -/
def funInverseImagesEdgeEquiv (f g : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌) :
    SSet.Edge f g ≃
      SSet.Homotopy (functorSimplicialSetVertexEquiv Y X f.val)
        (functorSimplicialSetVertexEquiv Y X g.val) :=
  (fullSubcategoryEdgeEquiv _ f g).trans
    ((Equiv.cast (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])).trans
      (functorSimplicialSetEdgeEquiv (functorSimplicialSetVertexEquiv Y X f.val)
        (functorSimplicialSetVertexEquiv Y X g.val)))

/-- Edges in `Fun_*(X, Y)` between `φ.pushforwardVertex` and `ψ.pushforwardVertex` correspond
bijectively to simplicial homotopies `φ.pushforward ⟶ ψ.pushforward`. -/
def GeometricMorphism.pushforwardEdgeEquiv (φ ψ : GeometricMorphism.{u, v} X Y) :
    SSet.Edge φ.pushforwardVertex ψ.pushforwardVertex ≃
      SSet.Homotopy φ.pushforward ψ.pushforward :=
  (fullSubcategoryEdgeEquiv _ φ.pushforwardVertex ψ.pushforwardVertex).trans
    (functorSimplicialSetEdgeEquiv φ.pushforward ψ.pushforward)

/-- Edges in `Fun^*(Y, X)` between `φ.inverseImageVertex` and `ψ.inverseImageVertex` correspond
bijectively to simplicial homotopies `φ.inverseImage ⟶ ψ.inverseImage`. -/
def GeometricMorphism.inverseImageEdgeEquiv (φ ψ : GeometricMorphism.{u, v} X Y) :
    SSet.Edge φ.inverseImageVertex ψ.inverseImageVertex ≃
      SSet.Homotopy φ.inverseImage ψ.inverseImage :=
  (fullSubcategoryEdgeEquiv _ φ.inverseImageVertex ψ.inverseImageVertex).trans
    (functorSimplicialSetEdgeEquiv φ.inverseImage ψ.inverseImage)

/-- Every geometric morphism is a right adjoint, so `Fun_*(X, Y) ⊆ Fun^R(X, Y)`. -/
theorem funGeometricMorphisms_le_funRight (X Y : SSet.{max (u + 1) v}) :
    funGeometricMorphisms.{u, v} X Y ≤ FunRight X Y := by
  intro d x hx v
  obtain ⟨φ, hφ⟩ := hx v
  exact ⟨φ.inverseImage, hφ ▸ φ.adjunction⟩

/-- Every inverse image of a geometric morphism is a left adjoint, so `Fun^*(Y, X) ⊆ Fun^L(Y, X)`. -/
theorem funInverseImages_le_funLeft (Y X : SSet.{max (u + 1) v}) :
    funInverseImages.{u, v} Y X ≤ FunLeft Y X := by
  intro d x hx v
  obtain ⟨φ, hφ⟩ := hx v
  exact ⟨φ.pushforward, hφ ▸ φ.adjunction⟩

/-- The full subcategory inclusion `Fun_*(X, Y) ↪ Fun^R(X, Y)`. -/
@[expose]
def funGeometricMorphismsToFunRight (X Y : SSet.{max (u + 1) v}) :
    (funGeometricMorphisms.{u, v} X Y : SSet) ⟶ (FunRight X Y : SSet) :=
  Subcomplex.homOfLE (funGeometricMorphisms_le_funRight X Y)

/-- The full subcategory inclusion `Fun^*(Y, X) ↪ Fun^L(Y, X)`. -/
@[expose]
def funInverseImagesToFunLeft (Y X : SSet.{max (u + 1) v}) :
    (funInverseImages.{u, v} Y X : SSet) ⟶ (FunLeft Y X : SSet) :=
  Subcomplex.homOfLE (funInverseImages_le_funLeft Y X)

@[reassoc (attr := simp)]
theorem funGeometricMorphismsToFunRight_ι (X Y : SSet.{max (u + 1) v}) :
    funGeometricMorphismsToFunRight.{u, v} X Y ≫ (FunRight X Y).ι =
      (funGeometricMorphisms.{u, v} X Y).ι :=
  Subcomplex.homOfLE_ι (funGeometricMorphisms_le_funRight.{u, v} X Y)

@[reassoc (attr := simp)]
theorem funInverseImagesToFunLeft_ι (Y X : SSet.{max (u + 1) v}) :
    funInverseImagesToFunLeft.{u, v} Y X ≫ (FunLeft Y X).ι =
      (funInverseImages.{u, v} Y X).ι :=
  Subcomplex.homOfLE_ι (funInverseImages_le_funLeft.{u, v} Y X)

@[simp]
theorem funGeometricMorphismsToFunRight_app_val (X Y : SSet.{max (u + 1) v})
    {d : SimplexCategoryᵒᵖ} (x : (funGeometricMorphisms.{u, v} X Y : SSet).obj d) :
    ((funGeometricMorphismsToFunRight.{u, v} X Y).app d x).val = x.val := rfl

@[simp]
theorem funInverseImagesToFunLeft_app_val (Y X : SSet.{max (u + 1) v})
    {d : SimplexCategoryᵒᵖ} (x : (funInverseImages.{u, v} Y X : SSet).obj d) :
    ((funInverseImagesToFunLeft.{u, v} Y X).app d x).val = x.val := rfl

instance (X Y : SSet.{max (u + 1) v}) : Mono (funGeometricMorphismsToFunRight.{u, v} X Y) :=
  mono_of_mono_fac (funGeometricMorphismsToFunRight_ι X Y)

instance (Y X : SSet.{max (u + 1) v}) : Mono (funInverseImagesToFunLeft.{u, v} Y X) :=
  mono_of_mono_fac (funInverseImagesToFunLeft_ι Y X)

end Definition63110

/-! ### HTT Remark 6.3.1.11: Canonical antiequivalence between `Fun_*(X, Y)` and `Fun^*(Y, X)` -/

section Remark63111

variable {X Y : SSet.{max (u + 1) v}}

/-- At every vertex of `Paired C D`, the left endpoint functor is left adjoint to the right
endpoint functor. -/
private theorem paired_vertex_adjoint {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    (p : (Paired C D) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app (op ⦋0⦌) p).val)
      (functorSimplicialSetVertexEquiv D C
        (SSet.opObjEquiv ((rightEndpoint C D).app (op ⦋0⦌) p)).val) := by
  have h := Families.adjoint_at p.property (𝟙 Pt)
  rwa [leftAt_id, rightAt_id] at h

/-- Every adjoint pair `f ⊣ g` arises as the endpoints of a vertex of `Paired C D`. -/
private theorem exists_paired_vertex_endpoints {C D : SSet.{w}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    ∃ p : (Paired C D) _⦋0⦌,
      functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app (op ⦋0⦌) p).val = f ∧
        functorSimplicialSetVertexEquiv D C
          (SSet.opObjEquiv ((rightEndpoint C D).app (op ⦋0⦌) p)).val = g := by
  obtain ⟨p, hpl, hpr⟩ := lift_adjoint_pair h
  refine ⟨p, ?_, ?_⟩
  · calc
      _ = functorSimplicialSetVertexEquiv C D
          (SSet.yonedaEquiv (p.val.left ≫ (FunLeft C D).ι)) := rfl
      _ = f := by rw [hpl, vert_embed]
  · change functorSimplicialSetVertexEquiv D C
      (SSet.opObjEquiv (SSet.yonedaEquiv p.val.right)).val = g
    rw [hpr, rightPoint_vertex]
    calc
      _ = functorSimplicialSetVertexEquiv D C
          (SSet.yonedaEquiv (rightPointUnop h ≫ (FunRight D C).ι)) := rfl
      _ = g := by rw [rightPointUnop_inclusion, vert_embed]

/-- On any vertex `p` of `Paired Y X`, the left endpoint belongs to `Fun^*(Y, X)` if and only if
the right endpoint belongs to `Fun_*(X, Y)`. -/
private theorem mem_funInverseImages_iff_mem_funGeometricMorphisms_paired_vertex
    [X.Quasicategory] [Y.Quasicategory] (p : (Paired Y X) _⦋0⦌) :
    ((leftEndpoint Y X).app (op ⦋0⦌) p).val ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) ↔
      (SSet.opObjEquiv ((rightEndpoint Y X).app (op ⦋0⦌) p)).val ∈
        (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) := by
  rw [mem_funInverseImages_obj_zero_iff, mem_funGeometricMorphisms_obj_zero_iff]
  have hadj := paired_vertex_adjoint p
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.replacePushforward _ (hφ ▸ hadj), rfl⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.replaceInverseImage _ (hφ ▸ hadj), rfl⟩

set_option linter.checkUnivs false in
/-- The subcomplex of `Paired Y X` spanned by paired geometric morphisms: simplices whose left
endpoints lie in `Fun^*(Y, X)` (equivalently, whose right endpoints lie in `Fun_*(X, Y)ᵒᵖ`). -/
@[expose]
def pairedGeometricMorphisms (X Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    (Paired Y X).Subcomplex where
  obj d := { p | ((leftEndpoint Y X).app d p).val ∈ (funInverseImages.{u, v} Y X).obj d }
  map {d e} f p hp := by
    change ((leftEndpoint Y X).app e ((Paired Y X).map f p)).val ∈
      (funInverseImages.{u, v} Y X).obj e
    have hnat : ((leftEndpoint Y X).app e ((Paired Y X).map f p)).val =
        (functorSimplicialSet Y X).map f ((leftEndpoint Y X).app d p).val :=
      congrArg Subtype.val ((leftEndpoint Y X).naturality_apply f p)
    rw [hnat]
    exact (funInverseImages.{u, v} Y X).map f hp

/-- A simplex of `Paired Y X` lies in `pairedGeometricMorphisms X Y` if and only if its left
endpoint lies in `Fun^*(Y, X)`. -/
theorem mem_pairedGeometricMorphisms_iff_leftEndpoint [Y.Quasicategory]
    {d : SimplexCategoryᵒᵖ} (p : (Paired Y X).obj d) :
    p ∈ (pairedGeometricMorphisms.{u, v} X Y).obj d ↔
      ((leftEndpoint Y X).app d p).val ∈ (funInverseImages.{u, v} Y X).obj d :=
  Iff.rfl

/-- A simplex of `Paired Y X` lies in `pairedGeometricMorphisms X Y` if and only if its right
endpoint lies in `Fun_*(X, Y)ᵒᵖ`. -/
theorem mem_pairedGeometricMorphisms_iff_rightEndpoint [X.Quasicategory] [Y.Quasicategory]
    {d : SimplexCategoryᵒᵖ} (p : (Paired Y X).obj d) :
    p ∈ (pairedGeometricMorphisms.{u, v} X Y).obj d ↔
      (SSet.opObjEquiv ((rightEndpoint Y X).app d p)).val ∈
        (funGeometricMorphisms.{u, v} X Y).obj d := by
  obtain ⟨d⟩ := d
  change ((leftEndpoint Y X).app (op d) p).val ∈ (funInverseImages.{u, v} Y X).obj (op d) ↔ _
  rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  have hrev_inv : ∀ (v : ⦋0⦌ ⟶ d), SimplexCategory.rev.map (SimplexCategory.rev.map v) = v := by
    intro v
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
      change ((v.toOrderHom i.rev.rev).rev).rev = v.toOrderHom i
      rw [Fin.rev_rev, Fin.rev_rev]))
  have hleft (v : ⦋0⦌ ⟶ d) :
      (functorSimplicialSet Y X).map v.op ((leftEndpoint Y X).app (op d) p).val =
        ((leftEndpoint Y X).app (op ⦋0⦌) ((Paired Y X).map v.op p)).val := by
    have hnat := (leftEndpoint Y X).naturality_apply v.op p
    exact (congrArg Subtype.val hnat).symm
  have hright (v : ⦋0⦌ ⟶ d) :
      (functorSimplicialSet X Y).map v.op (SSet.opObjEquiv ((rightEndpoint Y X).app (op d) p)).val =
        (SSet.opObjEquiv ((rightEndpoint Y X).app (op ⦋0⦌)
          ((Paired Y X).map (SimplexCategory.rev.map v).op p))).val := by
    have hnat : (rightEndpoint Y X).app (op ⦋0⦌)
        ((Paired Y X).map (SimplexCategory.rev.map v).op p) =
      ((FunRight X Y : SSet).op).map (SimplexCategory.rev.map v).op
        ((rightEndpoint Y X).app (op d) p) :=
      (rightEndpoint Y X).naturality_apply (SimplexCategory.rev.map v).op p
    have hop : ((FunRight X Y : SSet).op).map (SimplexCategory.rev.map v).op
        ((rightEndpoint Y X).app (op d) p) =
      SSet.opObjEquiv.symm ((FunRight X Y : SSet).map v.op
        (SSet.opObjEquiv ((rightEndpoint Y X).app (op d) p))) := by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (FunRight X Y : SSet).map (SimplexCategory.rev.map (SimplexCategory.rev.map v)).op
        (SSet.opObjEquiv ((rightEndpoint Y X).app (op d) p)) = _
      rw [hrev_inv v]
    rw [hop] at hnat
    have hnat' := congrArg (fun z : ((FunRight X Y : SSet).op).obj (op ⦋0⦌) ↦
      (SSet.opObjEquiv z).val) hnat
    rw [Equiv.apply_symm_apply] at hnat'
    exact hnat'.symm
  constructor
  · intro hp v
    have hmem : ((leftEndpoint Y X).app (op ⦋0⦌)
        ((Paired Y X).map (SimplexCategory.rev.map v).op p)).val ∈
        (funInverseImages.{u, v} Y X).obj (op ⦋0⦌) := by
      rw [← hleft (SimplexCategory.rev.map v)]
      exact (mem_fullSubcategory_obj_zero _ _).2 (hp (SimplexCategory.rev.map v))
    have hrmem := (mem_funInverseImages_iff_mem_funGeometricMorphisms_paired_vertex _).1 hmem
    rw [hright v]
    exact (mem_fullSubcategory_obj_zero _ _).1 hrmem
  · intro hp v
    have hrmem : (SSet.opObjEquiv ((rightEndpoint Y X).app (op ⦋0⦌)
        ((Paired Y X).map v.op p))).val ∈
        (funGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) := by
      have hrv := hright (SimplexCategory.rev.map v)
      rw [hrev_inv v] at hrv
      rw [← hrv]
      exact (mem_fullSubcategory_obj_zero _ _).2 (hp (SimplexCategory.rev.map v))
    have hlmem := (mem_funInverseImages_iff_mem_funGeometricMorphisms_paired_vertex _).2 hrmem
    rw [hleft v]
    exact (mem_fullSubcategory_obj_zero _ _).1 hlmem

/-- The left endpoint projection `pairedGeometricMorphisms X Y ⟶ Fun^*(Y, X)`. -/
@[expose]
def pairedGeometricMorphismsLeft (X Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    (pairedGeometricMorphisms.{u, v} X Y : SSet) ⟶ (funInverseImages.{u, v} Y X : SSet) :=
  Subcomplex.lift ((pairedGeometricMorphisms.{u, v} X Y).ι ≫ leftEndpoint Y X ≫ (FunLeft Y X).ι)
    (by
      rintro d _ ⟨p, rfl⟩
      exact p.property)

/-- The right endpoint projection `pairedGeometricMorphisms X Y ⟶ Fun_*(X, Y)ᵒᵖ`. -/
@[expose]
def pairedGeometricMorphismsRight (X Y : SSet.{max (u + 1) v})
    [X.Quasicategory] [Y.Quasicategory] :
    (pairedGeometricMorphisms.{u, v} X Y : SSet) ⟶
      (funGeometricMorphisms.{u, v} X Y : SSet).op where
  app d := ↾fun p ↦ SSet.opObjEquiv.symm
    ⟨(SSet.opObjEquiv ((rightEndpoint Y X).app d p.val)).val,
      (mem_pairedGeometricMorphisms_iff_rightEndpoint p.val).1 p.property⟩
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    have hnat := (rightEndpoint Y X).naturality_apply f p.val
    exact congrArg (fun z : ((FunRight X Y : SSet).op).obj e ↦ (SSet.opObjEquiv z).val) hnat

@[reassoc]
theorem pairedGeometricMorphismsLeft_comm (X Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    pairedGeometricMorphismsLeft.{u, v} X Y ≫ funInverseImagesToFunLeft.{u, v} Y X =
      (pairedGeometricMorphisms.{u, v} X Y).ι ≫ leftEndpoint Y X := by
  apply (cancel_mono (FunLeft Y X).ι).1
  rw [Category.assoc, funInverseImagesToFunLeft_ι, pairedGeometricMorphismsLeft, Subcomplex.lift_ι,
    Category.assoc]

@[reassoc]
theorem pairedGeometricMorphismsRight_comm (X Y : SSet.{max (u + 1) v})
    [X.Quasicategory] [Y.Quasicategory] :
    pairedGeometricMorphismsRight.{u, v} X Y ≫
        SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y) =
      (pairedGeometricMorphisms.{u, v} X Y).ι ≫ rightEndpoint Y X := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro p
  apply SSet.opObjEquiv.injective
  rfl

/-- `pairedGeometricMorphisms X Y` is the pullback of `leftEndpoint Y X` along
`Fun^*(Y, X) ↪ Fun^L(Y, X)`. -/
theorem isPullback_pairedGeometricMorphismsLeft (X Y : SSet.{max (u + 1) v}) [Y.Quasicategory] :
    IsPullback (pairedGeometricMorphisms.{u, v} X Y).ι
      (pairedGeometricMorphismsLeft.{u, v} X Y)
      (leftEndpoint Y X) (funInverseImagesToFunLeft.{u, v} Y X) := by
  have hrange (s : PullbackCone (leftEndpoint Y X) (funInverseImagesToFunLeft.{u, v} Y X)) :
      Subcomplex.range s.fst ≤ pairedGeometricMorphisms.{u, v} X Y := by
    rintro d _ ⟨x, rfl⟩
    rw [mem_pairedGeometricMorphisms_iff_leftEndpoint]
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
    change (leftEndpoint Y X).app d (s.fst.app d x) =
      (funInverseImagesToFunLeft.{u, v} Y X).app d (s.snd.app d x) at hc
    rw [hc, funInverseImagesToFunLeft_app_val]
    exact (s.snd.app d x).property
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (pairedGeometricMorphismsLeft_comm.{u, v} X Y).symm
    (fun s ↦ Subcomplex.lift s.fst (hrange s))
    (fun s ↦ Subcomplex.lift_ι s.fst (hrange s))
    (fun s ↦ (cancel_mono (funInverseImagesToFunLeft.{u, v} Y X)).1 (by
      rw [Category.assoc, pairedGeometricMorphismsLeft_comm, ← Category.assoc,
        Subcomplex.lift_ι s.fst (hrange s), s.condition]))
    (fun s m hm _ ↦ (cancel_mono (pairedGeometricMorphisms.{u, v} X Y).ι).1
      (hm.trans (Subcomplex.lift_ι s.fst (hrange s)).symm)))

/-- `pairedGeometricMorphisms X Y` is the pullback of `rightEndpoint Y X` along
`Fun_*(X, Y)ᵒᵖ ↪ Fun^R(X, Y)ᵒᵖ`. -/
theorem isPullback_pairedGeometricMorphismsRight (X Y : SSet.{max (u + 1) v})
    [X.Quasicategory] [Y.Quasicategory] :
    IsPullback (pairedGeometricMorphisms.{u, v} X Y).ι
      (pairedGeometricMorphismsRight.{u, v} X Y)
      (rightEndpoint Y X) (SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y)) := by
  have : Mono (SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y)) :=
    inferInstanceAs (Mono (SSet.opEquivalence.functor.map _))
  have hrange (s : PullbackCone (rightEndpoint Y X)
      (SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y))) :
      Subcomplex.range s.fst ≤ pairedGeometricMorphisms.{u, v} X Y := by
    rintro d _ ⟨x, rfl⟩
    rw [mem_pairedGeometricMorphisms_iff_rightEndpoint]
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
    change (rightEndpoint Y X).app d (s.fst.app d x) =
      (SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y)).app d (s.snd.app d x)
      at hc
    rw [hc]
    exact (SSet.opObjEquiv (s.snd.app d x)).property
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (pairedGeometricMorphismsRight_comm.{u, v} X Y).symm
    (fun s ↦ Subcomplex.lift s.fst (hrange s))
    (fun s ↦ Subcomplex.lift_ι s.fst (hrange s))
    (fun s ↦ (cancel_mono (SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y))).1 (by
      rw [Category.assoc, pairedGeometricMorphismsRight_comm, ← Category.assoc,
        Subcomplex.lift_ι s.fst (hrange s), s.condition]))
    (fun s m hm _ ↦ (cancel_mono (pairedGeometricMorphisms.{u, v} X Y).ι).1
      (hm.trans (Subcomplex.lift_ι s.fst (hrange s)).symm)))

/-- The left endpoint projection `pairedGeometricMorphisms X Y ⟶ Fun^*(Y, X)` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_pairedGeometricMorphismsLeft (X Y : SSet.{max (u + 1) v})
    [X.Quasicategory] [Y.Quasicategory] :
    trivialKanFibrations (pairedGeometricMorphismsLeft.{u, v} X Y) := by
  have hp : trivialKanFibrations (leftEndpoint Y X) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact TwistedAttachment.endpointFibrations.1
  exact trivialKanFibrations.of_isPullback (isPullback_pairedGeometricMorphismsLeft X Y) hp

/-- The right endpoint projection `pairedGeometricMorphisms X Y ⟶ Fun_*(X, Y)ᵒᵖ` is a trivial Kan
fibration. -/
theorem trivialKanFibrations_pairedGeometricMorphismsRight (X Y : SSet.{max (u + 1) v})
    [X.Quasicategory] [Y.Quasicategory] :
    trivialKanFibrations (pairedGeometricMorphismsRight.{u, v} X Y) := by
  have hp : trivialKanFibrations (rightEndpoint Y X) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact TwistedAttachment.endpointFibrations.2
  exact trivialKanFibrations.of_isPullback (isPullback_pairedGeometricMorphismsRight X Y) hp

/-- The space of sections of `pairedGeometricMorphismsLeft X Y` has a trivial Kan fibration to the
point (hence is a contractible Kan complex). -/
theorem trivialKanFibrations_geometricMorphismLeftComparisonSections
    (X Y : SSet.{max (u + 1) v}) [X.Quasicategory] [Y.Quasicategory] :
    trivialKanFibrations
      (pullback.snd ((ihom (funInverseImages.{u, v} Y X : SSet)).map
          (pairedGeometricMorphismsLeft.{u, v} X Y))
        (functionSpaceDiagramPoint (𝟙 (funInverseImages.{u, v} Y X : SSet)))) :=
  sectionSpace_trivialKanFibrations (trivialKanFibrations_pairedGeometricMorphismsLeft X Y)

/-- The space of sections of `pairedGeometricMorphismsRight X Y` has a trivial Kan fibration to the
point (hence is a contractible Kan complex). -/
theorem trivialKanFibrations_geometricMorphismRightComparisonSections
    (X Y : SSet.{max (u + 1) v}) [X.Quasicategory] [Y.Quasicategory] :
    trivialKanFibrations
      (pullback.snd ((ihom (funGeometricMorphisms.{u, v} X Y : SSet).op).map
          (pairedGeometricMorphismsRight.{u, v} X Y))
        (functionSpaceDiagramPoint (𝟙 (funGeometricMorphisms.{u, v} X Y : SSet).op))) :=
  sectionSpace_trivialKanFibrations (trivialKanFibrations_pairedGeometricMorphismsRight X Y)

/-- Any section of `pairedGeometricMorphismsLeft X Y` induces a categorical equivalence
`Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ` identifying each inverse image with a right adjoint. -/
theorem categoricalEquivalences_of_section_pairedGeometricMorphismsLeft
    [X.Quasicategory] [Y.Quasicategory]
    {s : (funInverseImages.{u, v} Y X : SSet) ⟶ (pairedGeometricMorphisms.{u, v} X Y : SSet)}
    (hs : s ≫ pairedGeometricMorphismsLeft.{u, v} X Y = 𝟙 _) :
    SSet.categoricalEquivalences (s ≫ pairedGeometricMorphismsRight.{u, v} X Y) ∧
      ∀ v : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val)
          (functorSimplicialSetVertexEquiv X Y
            (SSet.opObjEquiv ((s ≫ pairedGeometricMorphismsRight.{u, v} X Y).app (op ⦋0⦌) v)).val) := by
  have hl := categoricalEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_pairedGeometricMorphismsLeft.{u, v} X Y)
  have hr := categoricalEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_pairedGeometricMorphismsRight.{u, v} X Y)
  have hsEq : SSet.categoricalEquivalences s :=
    SSet.categoricalEquivalences.of_postcomp s (pairedGeometricMorphismsLeft.{u, v} X Y) hl
      (hs.symm ▸ SSet.categoricalEquivalences.id_mem _)
  refine ⟨SSet.categoricalEquivalences.comp_mem s (pairedGeometricMorphismsRight.{u, v} X Y) hsEq hr,
    fun v ↦ ?_⟩
  have hadj := paired_vertex_adjoint (s.app (op ⦋0⦌) v).val
  have hvl : ((leftEndpoint Y X).app (op ⦋0⦌) (s.app (op ⦋0⦌) v).val).val = v.val := by
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) v
    exact congrArg Subtype.val hv
  rw [hvl] at hadj
  exact hadj

/-- Any section of `pairedGeometricMorphismsRight X Y` induces a categorical equivalence
`Fun_*(X, Y) ⟶ Fun^*(Y, X)ᵒᵖ` identifying each geometric morphism with a left exact left adjoint. -/
theorem categoricalEquivalences_of_section_pairedGeometricMorphismsRight
    [X.Quasicategory] [Y.Quasicategory]
    {t : (funGeometricMorphisms.{u, v} X Y : SSet).op ⟶
      (pairedGeometricMorphisms.{u, v} X Y : SSet)}
    (ht : t ≫ pairedGeometricMorphismsRight.{u, v} X Y = 𝟙 _) :
    let G : (funGeometricMorphisms.{u, v} X Y : SSet) ⟶ (funInverseImages.{u, v} Y X : SSet).op :=
      (SSet.opFunctorCompOpFunctorIso.inv.app _) ≫
        SSet.opFunctor.map (t ≫ pairedGeometricMorphismsLeft.{u, v} X Y)
    SSet.categoricalEquivalences G ∧
      ∀ v : (funGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X (SSet.opObjEquiv (G.app (op ⦋0⦌) v)).val)
          (functorSimplicialSetVertexEquiv X Y v.val) := by
  intro G
  have hl := categoricalEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_pairedGeometricMorphismsLeft.{u, v} X Y)
  have hr := categoricalEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_pairedGeometricMorphismsRight.{u, v} X Y)
  have htEq : SSet.categoricalEquivalences t :=
    SSet.categoricalEquivalences.of_postcomp t (pairedGeometricMorphismsRight.{u, v} X Y) hr
      (ht.symm ▸ SSet.categoricalEquivalences.id_mem _)
  have hopEq : SSet.categoricalEquivalences
      (SSet.opFunctor.map (t ≫ pairedGeometricMorphismsLeft.{u, v} X Y)) :=
    (SSet.categoricalEquivalences_op_iff _).2
      (SSet.categoricalEquivalences.comp_mem _ _ htEq hl)
  refine ⟨SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _) hopEq, fun v ↦ ?_⟩
  let p := t.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)
  have hadj := paired_vertex_adjoint p.val
  have hvr : (SSet.opObjEquiv ((rightEndpoint Y X).app (op ⦋0⦌) p.val)).val = v.val := by
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) (SSet.opObjEquiv.symm v)
    have hv' := congrArg (fun z : ((funGeometricMorphisms.{u, v} X Y : SSet).op).obj (op ⦋0⦌) ↦
      (SSet.opObjEquiv z).val) hv
    simpa [p, pairedGeometricMorphismsRight] using hv'
  rw [hvr] at hadj
  exact hadj

/-- Canonicality of the antiequivalence `Fun^*(Y, X) ≃ Fun_*(X, Y)ᵒᵖ`: any two sections of
`pairedGeometricMorphismsLeft X Y` induce homotopic categorical equivalences. -/
theorem areHomotopic_of_sections_pairedGeometricMorphismsLeft
    [X.Quasicategory] [Y.Quasicategory]
    {s₁ s₂ : (funInverseImages.{u, v} Y X : SSet) ⟶ (pairedGeometricMorphisms.{u, v} X Y : SSet)}
    (hs₁ : s₁ ≫ pairedGeometricMorphismsLeft.{u, v} X Y = 𝟙 _)
    (hs₂ : s₂ ≫ pairedGeometricMorphismsLeft.{u, v} X Y = 𝟙 _) :
    AreHomotopic (s₁ ≫ pairedGeometricMorphismsRight.{u, v} X Y)
      (s₂ ≫ pairedGeometricMorphismsRight.{u, v} X Y) := by
  have : (funGeometricMorphisms.{u, v} X Y : SSet).Quasicategory :=
    quasicategory_funGeometricMorphisms X Y
  have : (funGeometricMorphisms.{u, v} X Y : SSet).op.Quasicategory := quasicategory_op
  exact areHomotopic_of_sections_of_trivialKanFibrations
    (trivialKanFibrations_pairedGeometricMorphismsLeft X Y)
    (pairedGeometricMorphismsRight X Y) hs₁ hs₂

/-- Canonicality of the antiequivalence `Fun_*(X, Y) ≃ Fun^*(Y, X)ᵒᵖ`: any two sections of
`pairedGeometricMorphismsRight X Y` induce homotopic categorical equivalences. -/
theorem areHomotopic_of_sections_pairedGeometricMorphismsRight
    [X.Quasicategory] [Y.Quasicategory]
    {t₁ t₂ : (funGeometricMorphisms.{u, v} X Y : SSet).op ⟶
      (pairedGeometricMorphisms.{u, v} X Y : SSet)}
    (ht₁ : t₁ ≫ pairedGeometricMorphismsRight.{u, v} X Y = 𝟙 _)
    (ht₂ : t₂ ≫ pairedGeometricMorphismsRight.{u, v} X Y = 𝟙 _) :
    AreHomotopic (t₁ ≫ pairedGeometricMorphismsLeft.{u, v} X Y)
      (t₂ ≫ pairedGeometricMorphismsLeft.{u, v} X Y) := by
  have : (funInverseImages.{u, v} Y X : SSet).Quasicategory :=
    quasicategory_funInverseImages Y X
  exact areHomotopic_of_sections_of_trivialKanFibrations
    (trivialKanFibrations_pairedGeometricMorphismsRight X Y)
    (pairedGeometricMorphismsLeft X Y) ht₁ ht₂

/-- **[HTT Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620).**
For ∞-topoi `X` and `Y`, there is a categorical equivalence
`Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ` sending each inverse image functor `f^*` to a right adjoint
geometric morphism `f_*`. -/
theorem exists_funInverseImages_antiequivalence
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    ∃ F : (funInverseImages.{u, v} Y X : SSet) ⟶ (funGeometricMorphisms.{u, v} X Y : SSet).op,
      SSet.categoricalEquivalences F ∧
      ∀ v : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val)
          (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (F.app (op ⦋0⦌) v)).val) := by
  have := quasicategory_of_isInfinityTopos hX
  have := quasicategory_of_isInfinityTopos hY
  obtain ⟨s, hs⟩ := exists_section_of_trivialKan
    (trivialKanFibrations_pairedGeometricMorphismsLeft.{u, v} X Y)
  exact ⟨s ≫ pairedGeometricMorphismsRight.{u, v} X Y,
    categoricalEquivalences_of_section_pairedGeometricMorphismsLeft hs⟩

/-- **[HTT Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620).**
For ∞-topoi `X` and `Y`, there is a categorical equivalence
`Fun_*(X, Y) ⟶ Fun^*(Y, X)ᵒᵖ` sending each geometric morphism `f_*` to a left exact left adjoint
`f^*`. -/
theorem exists_funGeometricMorphisms_antiequivalence
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    ∃ G : (funGeometricMorphisms.{u, v} X Y : SSet) ⟶ (funInverseImages.{u, v} Y X : SSet).op,
      SSet.categoricalEquivalences G ∧
      ∀ v : (funGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X (SSet.opObjEquiv (G.app (op ⦋0⦌) v)).val)
          (functorSimplicialSetVertexEquiv X Y v.val) := by
  have := quasicategory_of_isInfinityTopos hX
  have := quasicategory_of_isInfinityTopos hY
  obtain ⟨t, ht⟩ := exists_section_of_trivialKan
    (trivialKanFibrations_pairedGeometricMorphismsRight.{u, v} X Y)
  exact ⟨(SSet.opFunctorCompOpFunctorIso.inv.app _) ≫
      SSet.opFunctor.map (t ≫ pairedGeometricMorphismsLeft.{u, v} X Y),
    categoricalEquivalences_of_section_pairedGeometricMorphismsRight ht⟩

/-- **[HTT Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)**
applied directly to `ClosedComplementSubtopos.geometricMorphisms X Y`: for ∞-topoi `X` and `Y`,
there is a categorical equivalence
`Fun^*(Y, X) ⟶ (ClosedComplementSubtopos.geometricMorphisms X Y)ᵒᵖ` sending each inverse image
functor `f^*` to a right adjoint geometric morphism `f_*`. -/
theorem exists_funInverseImages_antiequivalence_closedComplement
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    ∃ F : (funInverseImages.{u, v} Y X : SSet) ⟶
        (ClosedComplementSubtopos.geometricMorphisms X Y : SSet).op,
      SSet.categoricalEquivalences F ∧
      ∀ v : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val)
          (ClosedComplementSubtopos.functorOfVertex (SSet.opObjEquiv (F.app (op ⦋0⦌) v)).val) := by
  obtain ⟨F, hF, hadj⟩ := exists_funInverseImages_antiequivalence hX hY
  let e := funGeometricMorphismsIsoClosedComplement hX hY
  refine ⟨F ≫ SSet.opFunctor.map e.hom,
    SSet.categoricalEquivalences.comp_mem _ _ hF
      ((SSet.categoricalEquivalences_op_iff e.hom).2 (SSet.categoricalEquivalences.of_isIso e.hom)),
    fun v ↦ ?_⟩
  exact hadj v

/-- **[HTT Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)**
applied directly to `ClosedComplementSubtopos.geometricMorphisms X Y`: for ∞-topoi `X` and `Y`,
there is a categorical equivalence
`ClosedComplementSubtopos.geometricMorphisms X Y ⟶ Fun^*(Y, X)ᵒᵖ` sending each geometric morphism
`f_*` to a left exact left adjoint `f^*`. -/
theorem exists_closedComplementGeometricMorphisms_antiequivalence
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    ∃ G : (ClosedComplementSubtopos.geometricMorphisms X Y : SSet) ⟶
        (funInverseImages.{u, v} Y X : SSet).op,
      SSet.categoricalEquivalences G ∧
      ∀ v : (ClosedComplementSubtopos.geometricMorphisms X Y : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X (SSet.opObjEquiv (G.app (op ⦋0⦌) v)).val)
          (ClosedComplementSubtopos.functorOfVertex v.val) := by
  obtain ⟨G, hG, hadj⟩ := exists_funGeometricMorphisms_antiequivalence hX hY
  let e := funGeometricMorphismsIsoClosedComplement hX hY
  refine ⟨e.inv ≫ G,
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e.inv) hG,
    fun v ↦ ?_⟩
  exact hadj (e.inv.app (op ⦋0⦌) v)

/-- **[HTT Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620), restriction
from Proposition 5.2.6.2 (every section).** For every section `s` of `leftEndpoint Y X`, the
induced canonical antiequivalence `s ≫ rightEndpoint Y X : Fun^L(Y, X) ⟶ Fun^R(X, Y)ᵒᵖ` of HTT
Proposition 5.2.6.2 restricts to a categorical equivalence `Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ`
identifying each inverse image functor with a right adjoint. -/
theorem adjointFunctorEquivalence_of_section_restricts_geometricMorphisms
    [X.Quasicategory] [Y.Quasicategory]
    {s : (FunLeft Y X : SSet) ⟶ Paired Y X}
    (hs : s ≫ leftEndpoint Y X = 𝟙 _) :
    ∃ F_geom : (funInverseImages.{u, v} Y X : SSet) ⟶
        (funGeometricMorphisms.{u, v} X Y : SSet).op,
      SSet.categoricalEquivalences F_geom ∧
      F_geom ≫ SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y) =
        funInverseImagesToFunLeft.{u, v} Y X ≫ (s ≫ rightEndpoint Y X) ∧
      ∀ v : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val)
          (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (F_geom.app (op ⦋0⦌) v)).val) := by
  let s_geom : (funInverseImages.{u, v} Y X : SSet) ⟶
      (pairedGeometricMorphisms.{u, v} X Y : SSet) :=
    Subcomplex.lift (funInverseImagesToFunLeft.{u, v} Y X ≫ s) (by
      rintro d _ ⟨x, rfl⟩
      change ((leftEndpoint Y X).app d
        (s.app d ((funInverseImagesToFunLeft.{u, v} Y X).app d x))).val ∈
          (funInverseImages.{u, v} Y X).obj d
      have hsec := ConcreteCategory.congr_hom (NatTrans.congr_app hs d)
        ((funInverseImagesToFunLeft.{u, v} Y X).app d x)
      change (leftEndpoint Y X).app d
        (s.app d ((funInverseImagesToFunLeft.{u, v} Y X).app d x)) =
        (funInverseImagesToFunLeft.{u, v} Y X).app d x at hsec
      rw [hsec]
      exact x.property)
  have hs_geom_ι : s_geom ≫ (pairedGeometricMorphisms.{u, v} X Y).ι =
      funInverseImagesToFunLeft Y X ≫ s := Subcomplex.lift_ι _ _
  have hs_geom : s_geom ≫ pairedGeometricMorphismsLeft.{u, v} X Y = 𝟙 _ := by
    apply (cancel_mono (funInverseImagesToFunLeft.{u, v} Y X)).1
    rw [Category.id_comp, Category.assoc, pairedGeometricMorphismsLeft_comm,
      ← Category.assoc, hs_geom_ι, Category.assoc, hs, Category.comp_id]
  obtain ⟨hFgeom, hadj⟩ := categoricalEquivalences_of_section_pairedGeometricMorphismsLeft hs_geom
  refine ⟨s_geom ≫ pairedGeometricMorphismsRight X Y, hFgeom, ?_, hadj⟩
  rw [Category.assoc, pairedGeometricMorphismsRight_comm, ← Category.assoc, hs_geom_ι,
    Category.assoc]

/-- **[HTT Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620), restriction
from Proposition 5.2.6.2.** The canonical antiequivalence
`Fun^L(Y, X) ⟶ Fun^R(X, Y)ᵒᵖ` of HTT Proposition 5.2.6.2 restricts to a categorical equivalence
`Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ` identifying each inverse image functor with a right adjoint. -/
theorem exists_adjointFunctorEquivalence_restricts_geometricMorphisms
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    ∃ (F : (FunLeft Y X : SSet) ⟶ (FunRight X Y : SSet).op)
      (F_geom : (funInverseImages.{u, v} Y X : SSet) ⟶
        (funGeometricMorphisms.{u, v} X Y : SSet).op),
      SSet.categoricalEquivalences F ∧
      SSet.categoricalEquivalences F_geom ∧
      F_geom ≫ SSet.opFunctor.map (funGeometricMorphismsToFunRight.{u, v} X Y) =
        funInverseImagesToFunLeft.{u, v} Y X ≫ F ∧
      ∀ v : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val)
          (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (F_geom.app (op ⦋0⦌) v)).val) := by
  have := quasicategory_of_isInfinityTopos hX
  have := quasicategory_of_isInfinityTopos hY
  let B := (⊥ : (FunLeft Y X : SSet).Subcomplex)
  obtain ⟨s, hs, _, hF⟩ := TwistedAttachment.relativeComparison B.ι
    (Subcomplex.isInitialBot.to (Paired Y X)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨F_geom, hFgeom, hcomm, hadj⟩ :=
    adjointFunctorEquivalence_of_section_restricts_geometricMorphisms.{u, v} hs
  exact ⟨s ≫ rightEndpoint Y X, F_geom, hF, hFgeom, hcomm, hadj⟩

/-- Given a geometric morphism `φ : X ⟶ Y`, there is an antiequivalence
`Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ` sending `φ.inverseImageVertex` strictly to `φ.pushforwardVertex`. -/
theorem exists_funInverseImages_antiequivalence_at (φ : GeometricMorphism.{u, v} X Y) :
    ∃ F : (funInverseImages.{u, v} Y X : SSet) ⟶ (funGeometricMorphisms.{u, v} X Y : SSet).op,
      SSet.categoricalEquivalences F ∧
      F.app (op ⦋0⦌) φ.inverseImageVertex = SSet.opObjEquiv.symm φ.pushforwardVertex ∧
      ∀ v : (funInverseImages.{u, v} Y X : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X v.val)
          (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (F.app (op ⦋0⦌) v)).val) := by
  have := quasicategory_of_isInfinityTopos φ.sourceTopos
  have := quasicategory_of_isInfinityTopos φ.targetTopos
  obtain ⟨p, hpl, hpr⟩ := exists_paired_vertex_endpoints φ.adjunction
  have hpMem : p ∈ (pairedGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) :=
    (mem_funInverseImages_obj_zero_iff _).2 ⟨φ, hpl.symm⟩
  let p' : (pairedGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌ := ⟨p, hpMem⟩
  have hpLeft : (pairedGeometricMorphismsLeft.{u, v} X Y).app (op ⦋0⦌) p' =
      φ.inverseImageVertex := by
    apply Subtype.ext
    apply (functorSimplicialSetVertexEquiv Y X).injective
    rw [GeometricMorphism.inverseImageVertex_val]
    exact hpl
  have hpRight : (pairedGeometricMorphismsRight.{u, v} X Y).app (op ⦋0⦌) p' =
      SSet.opObjEquiv.symm φ.pushforwardVertex := by
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    apply (functorSimplicialSetVertexEquiv X Y).injective
    rw [Equiv.apply_symm_apply, GeometricMorphism.pushforwardVertex_val]
    exact hpr
  let pt : (Δ[0] : SSet.{max (u + 1) v}) ⟶ (funInverseImages.{u, v} Y X : SSet) :=
    SSet.const φ.inverseImageVertex
  have hMono : Mono pt := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro a b _
    exact SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
  have htriv := trivialKanFibrations_pairedGeometricMorphismsLeft.{u, v} X Y
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have := htriv pt hMono
  have sq : CommSq (SSet.const p') pt (pairedGeometricMorphismsLeft.{u, v} X Y) (𝟙 _) := ⟨by
    rw [Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    exact hpLeft⟩
  obtain ⟨hF, hadj⟩ := categoricalEquivalences_of_section_pairedGeometricMorphismsLeft sq.fac_right
  refine ⟨sq.lift ≫ pairedGeometricMorphismsRight.{u, v} X Y, hF, ?_, hadj⟩
  have hval : sq.lift.app (op ⦋0⦌) φ.inverseImageVertex = p' := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  change (pairedGeometricMorphismsRight.{u, v} X Y).app (op ⦋0⦌)
    (sq.lift.app (op ⦋0⦌) φ.inverseImageVertex) = _
  rw [hval, hpRight]

/-- Given a geometric morphism `φ : X ⟶ Y`, there is an antiequivalence
`Fun_*(X, Y) ⟶ Fun^*(Y, X)ᵒᵖ` sending `φ.pushforwardVertex` strictly to `φ.inverseImageVertex`. -/
theorem exists_funGeometricMorphisms_antiequivalence_at (φ : GeometricMorphism.{u, v} X Y) :
    ∃ G : (funGeometricMorphisms.{u, v} X Y : SSet) ⟶ (funInverseImages.{u, v} Y X : SSet).op,
      SSet.categoricalEquivalences G ∧
      G.app (op ⦋0⦌) φ.pushforwardVertex = SSet.opObjEquiv.symm φ.inverseImageVertex ∧
      ∀ v : (funGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌,
        IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv Y X (SSet.opObjEquiv (G.app (op ⦋0⦌) v)).val)
          (functorSimplicialSetVertexEquiv X Y v.val) := by
  have := quasicategory_of_isInfinityTopos φ.sourceTopos
  have := quasicategory_of_isInfinityTopos φ.targetTopos
  obtain ⟨p, hpl, hpr⟩ := exists_paired_vertex_endpoints φ.adjunction
  have hpMem : p ∈ (pairedGeometricMorphisms.{u, v} X Y).obj (op ⦋0⦌) :=
    (mem_funInverseImages_obj_zero_iff _).2 ⟨φ, hpl.symm⟩
  let p' : (pairedGeometricMorphisms.{u, v} X Y : SSet) _⦋0⦌ := ⟨p, hpMem⟩
  have hpLeft : (pairedGeometricMorphismsLeft.{u, v} X Y).app (op ⦋0⦌) p' =
      φ.inverseImageVertex := by
    apply Subtype.ext
    apply (functorSimplicialSetVertexEquiv Y X).injective
    rw [GeometricMorphism.inverseImageVertex_val]
    exact hpl
  have hpRight : (pairedGeometricMorphismsRight.{u, v} X Y).app (op ⦋0⦌) p' =
      SSet.opObjEquiv.symm φ.pushforwardVertex := by
    apply SSet.opObjEquiv.injective
    apply Subtype.ext
    apply (functorSimplicialSetVertexEquiv X Y).injective
    rw [Equiv.apply_symm_apply, GeometricMorphism.pushforwardVertex_val]
    exact hpr
  let pt : (Δ[0] : SSet.{max (u + 1) v}) ⟶ (funGeometricMorphisms.{u, v} X Y : SSet).op :=
    SSet.const (SSet.opObjEquiv.symm φ.pushforwardVertex)
  have hMono : Mono pt := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro a b _
    exact SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
  have htriv := trivialKanFibrations_pairedGeometricMorphismsRight.{u, v} X Y
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have := htriv pt hMono
  have sq : CommSq (SSet.const p') pt (pairedGeometricMorphismsRight.{u, v} X Y) (𝟙 _) := ⟨by
    rw [Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    exact hpRight⟩
  obtain ⟨hG, hadj⟩ := categoricalEquivalences_of_section_pairedGeometricMorphismsRight sq.fac_right
  refine ⟨(SSet.opFunctorCompOpFunctorIso.inv.app _) ≫
      SSet.opFunctor.map (sq.lift ≫ pairedGeometricMorphismsLeft.{u, v} X Y), hG, ?_, hadj⟩
  have hval : sq.lift.app (op ⦋0⦌) (SSet.opObjEquiv.symm φ.pushforwardVertex) = p' := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (pairedGeometricMorphismsLeft.{u, v} X Y).app (op ⦋0⦌)
    (sq.lift.app (op ⦋0⦌) (SSet.opObjEquiv.symm φ.pushforwardVertex)) = φ.inverseImageVertex
  rw [hval, hpLeft]

end Remark63111

end

end HigherToposTheory
