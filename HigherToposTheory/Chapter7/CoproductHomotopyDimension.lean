module

public import HigherToposTheory.Chapter6.CoproductDiagramLegs
public import HigherToposTheory.Chapter7.GeometricMorphismClasses
public import HigherToposTheory.Chapter7.ProductHomotopyDimension

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import HigherToposTheory.Chapter7.PointedGroupObjects
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Homotopy dimension of a coproduct of ∞-topoi

[HTT Remark 7.2.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736): a coproduct `X` in
the ∞-category `RTop` of ∞-topoi `X_α` has homotopy dimension at most `n` if and only if every `X_α`
does (`IsCoproductDiagram.hasHomotopyDimensionLE_iff`). The coproduct is given by an arbitrary
coproduct diagram in `rTop`, the subcategory of the ∞-category of large ∞-categories from
[HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619): the objects are
the ∞-topoi and the morphisms are the functors with a left exact left adjoint. The degree `n = -1`
and the empty family are included.

The proof compares `X` with the product `∏ X_α` of the underlying ∞-categories
(`IsCoproductDiagram.exists_equivalence_pi`), for which the statement is
`IsInfinityTopos.hasHomotopyDimensionLE_pi_iff`. The source gives no
argument; the expected one is the antiequivalence of `RTop` and `LTop` with
[HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621). The
comparison only needs the homotopy categories, where the antiequivalence is explicit: a homotopy
class of geometric morphisms is a homotopy class of direct images, and also a homotopy class of
inverse images, with composition reversed. By the adjoint functor theorem, an inverse image `Y ⟶ X`
is a left exact functor which preserves small colimits. Both conditions and homotopy are tested on
the components of a functor to a product. So the product `∏ X_α` with its projections has the
universal property of `X` in the homotopy category.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Invariance under equivalence -/

/-- A functor which preserves connectivity and has a homotopy left inverse detects the bound on the
homotopy dimension. -/
private theorem hasHomotopyDimensionLE_of_leftInverse {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} Y X) {s : Y ⟶ X}
    (hs : AreHomotopic (φ.inverseImage ≫ s) (𝟙 X)) {t : X _⦋0⦌} {n : WithBot ℕ}
    (h : HasHomotopyDimensionLE Y (φ.inverseImage.app (op ⦋0⦌) t) n) :
    HasHomotopyDimensionLE X t n := by
  have := φ.targetTopos.quasicategory_carrier
  have := φ.sourceTopos.quasicategory_carrier
  intro x f hf
  have hf' : IsNConnective (n.map fun k : ℕ ↦ (k : WithTop ℕ)) (f.map φ.inverseImage) := by
    cases n with
    | bot => exact isNConnective_bot _
    | coe n =>
      exact φ.targetTopos.connectivityAmbient.isNConnective_map_of_isLeftExact
        φ.sourceTopos.connectivityAmbient φ.leftExact
        (fun _ _ _ hg ↦ φ.adjunction.isEffectiveEpimorphism_map φ.leftExact hg) n hf
  obtain ⟨e⟩ := h _ _ hf'
  obtain ⟨i⟩ := hs.nonempty_iso_app t
  obtain ⟨j⟩ := hs.nonempty_iso_app x
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom (i.inv ≫ homMk (e.map s) ≫ j.hom)
  exact ⟨g⟩

/-- **The homotopy dimension is invariant under equivalences of ∞-topoi.** -/
theorem hasHomotopyDimensionLE_iff_of_categoricalEquivalences {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) {e : X ⟶ Y}
    (he : categoricalEquivalences e) {t : X _⦋0⦌} (ht : IsFinal X t) {t' : Y _⦋0⦌}
    (ht' : IsFinal Y t') (n : WithBot ℕ) :
    HasHomotopyDimensionLE X t n ↔ HasHomotopyDimensionLE Y t' n := by
  have := hX.quasicategory_carrier
  have := hY.quasicategory_carrier
  obtain ⟨φ, rfl, h₁, h₂⟩ := exists_geometricMorphism_of_equivalence hX hY he
  have hφ : categoricalEquivalences φ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse _).2 ⟨φ.pushforward,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
  obtain ⟨ψ, hψ, h₃, h₄⟩ := exists_geometricMorphism_of_equivalence hY hX hφ
  have hfin {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
      (hf : categoricalEquivalences f) {t : X _⦋0⦌} (ht : IsFinal X t) :
      IsFinal Y (f.app (op ⦋0⦌) t) :=
    (isFinal_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf) t).2 ht
  have hψ' : categoricalEquivalences ψ.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse _).2 ⟨φ.inverseImage,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₄,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₃⟩
  exact ⟨fun h ↦ hasHomotopyDimensionLE_of_leftInverse φ h₂
      ((hasHomotopyDimensionLE_iff_of_isFinal ht (hfin hφ ht') n).1 h),
    fun h ↦ hasHomotopyDimensionLE_of_leftInverse ψ h₄
      ((hasHomotopyDimensionLE_iff_of_isFinal ht' (hfin hψ' ht) n).1 h)⟩

/-! ### The product of ∞-topoi in the homotopy category of `LTop` -/

/-- Two functors to a product are homotopic if and only if their components are. -/
theorem areHomotopic_pi_iff {ι : Type u} {K : SSet.{u}} {X : ι → SSet.{u}}
    (hX : ∀ i, (X i).Quasicategory) {f g : K ⟶ ∏ᶜ X} :
    AreHomotopic f g ↔ ∀ i, AreHomotopic (f ≫ Pi.π X i) (g ≫ Pi.π X i) := by
  have := quasicategory_pi_of_factors hX
  refine ⟨fun h i ↦ h.comp_right _, fun h ↦ ?_⟩
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  have key {C : SSet.{u}} [C.Quasicategory] (f g : K ⟶ C) :=
    areHomotopic_iff_exists_contractibleKanCylinder_hom coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁ f g
  choose H h₀ h₁ using fun i ↦ (key _ _).1 (h i)
  refine (key f g).2 ⟨Pi.lift H, ?_, ?_⟩ <;>
    refine Pi.hom_ext _ _ fun i ↦ ?_
  · rw [Category.assoc, Pi.lift_comp_π, h₀]
  · rw [Category.assoc, Pi.lift_comp_π, h₁]

section Product

variable {ι : Type (u + 1)} [Small.{u} ι] {Y : ι → SSet.{u + 1}}

/-- **The product in the homotopy category of `LTop`, existence.** A family of geometric morphisms
`Y i → X` gives a geometric morphism `∏ Y i → X`. Its inverse image has the inverse images of the
family as components. -/
theorem exists_geometricMorphism_pi (hY : ∀ i, IsInfinityTopos.{u, u + 1} (Y i))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (φ : ∀ i, GeometricMorphism.{u, u + 1} (Y i) X) :
    ∃ ψ : GeometricMorphism.{u, u + 1} (∏ᶜ Y) X,
      ∀ i, ψ.inverseImage ≫ Pi.π Y i = (φ i).inverseImage := by
  have hF := (isLeftExact_and_preservesColimits_pi_iff hX hY
    (Pi.lift fun i ↦ (φ i).inverseImage)).2 fun i ↦ by
      rw [Pi.lift_comp_π]
      exact ⟨(φ i).leftExact, fun K _ c hc ↦ (φ i).adjunction.isColimitDiagram_comp c hc⟩
  obtain ⟨g, hg⟩ := hX.exists_rightAdjoint (isInfinityTopos_pi hY) fun {K} _ c hc ↦ hF.2 K c hc
  exact ⟨⟨isInfinityTopos_pi hY, hX, g, _, hg, hF.1⟩, fun i ↦ Pi.lift_comp_π _ _⟩

/-- An ∞-topos `X` with geometric morphisms `Y i → X` which is a coproduct in the homotopy category
of `RTop` is equivalent to the product of the ∞-categories `Y i`. -/
private theorem exists_equivalence_pi_of_universal (hY : ∀ i, IsInfinityTopos.{u, u + 1} (Y i))
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (φ : ∀ i, GeometricMorphism.{u, u + 1} (Y i) X)
    (hE : ∀ {Z : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Z →
      ∀ χ : ∀ i, GeometricMorphism.{u, u + 1} (Y i) Z, ∃ ψ : GeometricMorphism.{u, u + 1} X Z,
        ∀ i, AreHomotopic (χ i).pushforward ((φ i).pushforward ≫ ψ.pushforward))
    (hU : ∀ {Z : SSet.{u + 1}} (ψ ψ' : GeometricMorphism.{u, u + 1} X Z),
      (∀ i, AreHomotopic ((φ i).pushforward ≫ ψ.pushforward)
        ((φ i).pushforward ≫ ψ'.pushforward)) → AreHomotopic ψ.pushforward ψ'.pushforward) :
    ∃ ψ : GeometricMorphism.{u, u + 1} X (∏ᶜ Y), categoricalEquivalences ψ.pushforward ∧
      ∀ i, AreHomotopic (ψ.inverseImage ≫ (φ i).inverseImage) (Pi.π Y i) := by
  have hP := isInfinityTopos_pi hY
  have hQ i := (hY i).quasicategory_carrier
  have := hX.quasicategory_carrier
  have := hP.quasicategory_carrier
  choose t ht using fun i ↦ (hY i).connectivityAmbient.exists_isFinal
  let j (i : ι) := productGeometricMorphism hY ht i
  obtain ⟨ψ, hψ⟩ := hE hP j
  obtain ⟨χ, hχ⟩ := exists_geometricMorphism_pi hY hX φ
  have hinv (i : ι) : AreHomotopic (ψ.inverseImage ≫ (φ i).inverseImage) (Pi.π Y i) :=
    ((GeometricMorphism.areHomotopic_pushforward_iff_inverseImage (j i) ((φ i).comp ψ)).1
      (hψ i)).symm
  -- The composite `∏ Y i → X → ∏ Y i` is the identity on components.
  have h₁ : AreHomotopic (χ.comp ψ).pushforward (identityGeometricMorphism hP).pushforward := by
    refine (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage _ _).2
      ((areHomotopic_pi_iff hQ).2 fun i ↦ ?_)
    change AreHomotopic ((ψ.inverseImage ≫ χ.inverseImage) ≫ _) (𝟙 _ ≫ _)
    rw [Category.assoc, hχ, Category.id_comp]
    exact hinv i
  -- The composite `X → ∏ Y i → X` is the identity after composition with the legs.
  have hleg (i : ι) : AreHomotopic ((j i).comp χ).pushforward (φ i).pushforward := by
    refine (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage _ _).2 ?_
    change AreHomotopic (χ.inverseImage ≫ Pi.π Y i) _
    rw [hχ]
    exact .refl _
  have h₂ : AreHomotopic (ψ.comp χ).pushforward (identityGeometricMorphism hX).pushforward := by
    refine hU _ _ fun i ↦ ?_
    change AreHomotopic (_ ≫ ψ.pushforward ≫ χ.pushforward) (_ ≫ 𝟙 X)
    rw [Category.comp_id, ← Category.assoc]
    exact ((hψ i).symm.comp_right _).trans (hleg i)
  exact ⟨ψ, (categoricalEquivalences_iff_exists_inverse _).2 ⟨χ.pushforward,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩, hinv⟩

end Product

/-! ### Coproduct diagrams in `RTop` -/

namespace IsCoproductDiagram

variable {A : Type (u + 2)}
  {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 2}) ⟶ rTop.{u}}

private theorem exists_vertexCarrier_eq {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌, vertexCarrier w.1 = Z :=
  ⟨toposVertex hZ, congrArg Subtype.val ((catInfinity.vertexEquiv.{u + 1}).apply_symm_apply
    (toSmallQuasicategory hZ))⟩

/-- **The universal property of a coproduct in `RTop`, existence.** A family of geometric morphisms
from the summands to an ∞-topos `Z` is given, up to homotopy, by a geometric morphism from the
coproduct. -/
theorem exists_geometricMorphism (hq : IsCoproductDiagram q) {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (φ : ∀ a : A, GeometricMorphism.{u, u + 1}
      (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)).1) Z) :
    ∃ ψ : GeometricMorphism.{u, u + 1} (vertexCarrier (colimitConeApex q).1) Z,
      ∀ a, AreHomotopic (φ a).pushforward
        (edgePushforward (colimitConeLeg q (discreteVertex a)) ≫ ψ.pushforward) := by
  obtain ⟨w, rfl⟩ := exists_vertexCarrier_eq hZ
  choose e he using fun a ↦ exists_edgePushforward_eq (φ a)
  obtain ⟨χ, hχ⟩ := hq.exists_leg_comp fun a ↦ homMk (e a)
  obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨ψ, hψ⟩ := exists_geometricMorphism_edgePushforward f
  refine ⟨ψ, fun a ↦ ?_⟩
  rw [hψ, ← he]
  exact (homMk_comp_homMk_rTop_iff _ _ _).1 (hχ a)

/-- **The universal property of a coproduct in `RTop`, uniqueness.** Two geometric morphisms from
the coproduct are homotopic if their composites with all summand inclusions are. -/
theorem areHomotopic_pushforward (hq : IsCoproductDiagram q) {Z : SSet.{u + 1}}
    {ψ ψ' : GeometricMorphism.{u, u + 1} (vertexCarrier (colimitConeApex q).1) Z}
    (h : ∀ a : A, AreHomotopic
      (edgePushforward (colimitConeLeg q (discreteVertex a)) ≫ ψ.pushforward)
      (edgePushforward (colimitConeLeg q (discreteVertex a)) ≫ ψ'.pushforward)) :
    AreHomotopic ψ.pushforward ψ'.pushforward := by
  obtain ⟨w, rfl⟩ := exists_vertexCarrier_eq ψ.targetTopos
  obtain ⟨e, he⟩ := exists_edgePushforward_eq ψ
  obtain ⟨e', he'⟩ := exists_edgePushforward_eq ψ'
  rw [← he, ← he']
  refine (homMk_eq_homMk_rTop_iff e e').1 (hq.hom_ext fun a ↦ ?_)
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (colimitConeLeg q (discreteVertex a)) ≫ homMk e')
  rw [← hg]
  refine (homMk_comp_homMk_rTop_iff _ _ _).2
    (((homMk_comp_homMk_rTop_iff _ _ _).1 hg.symm).trans ?_)
  rw [he, he']
  exact (h a).symm

/-- **A coproduct in `RTop` is the product of the underlying ∞-categories.** Let `X` be the cone
point of a small coproduct diagram in `RTop` with values `X_a`. There is a geometric morphism from
`X` to the product of the ∞-categories `X_a` which is an equivalence, and the composite of its
inverse image with the inverse image of the leg at `a` is homotopic to the projection to `X_a`. The
index set is replaced by an equivalent set `ι` in the universe of the ∞-topoi. -/
theorem exists_equivalence_pi (hq : IsCoproductDiagram q) {ι : Type (u + 1)} [Small.{u} ι]
    (σ : ι ≃ A)
    (φ : ∀ i, GeometricMorphism.{u, u + 1}
      (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i))).1)
      (vertexCarrier (colimitConeApex q).1))
    (hφ : ∀ i, (φ i).pushforward = edgePushforward (colimitConeLeg q (discreteVertex (σ i)))) :
    ∃ ψ : GeometricMorphism.{u, u + 1} (vertexCarrier (colimitConeApex q).1)
        (∏ᶜ fun i ↦ vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i))).1),
      categoricalEquivalences ψ.pushforward ∧
        ∀ i, AreHomotopic (ψ.inverseImage ≫ (φ i).inverseImage) (Pi.π _ i) := by
  refine exists_equivalence_pi_of_universal (fun i ↦ isInfinityTopos_of_mem_rTop _)
    (isInfinityTopos_of_mem_rTop _) φ (fun {Z} hZ χ ↦ ?_) fun {Z} ψ ψ' h ↦ ?_
  · have hχ (a : A) : ∃ χ' : GeometricMorphism.{u, u + 1}
        (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)).1) Z,
          ∀ i (h : σ i = a), h ▸ χ i = χ' := by
      obtain ⟨i, rfl⟩ := σ.surjective a
      exact ⟨χ i, fun k hk ↦ by obtain rfl := σ.injective hk; rfl⟩
    choose χ' hχ' using hχ
    obtain ⟨ψ, hψ⟩ := hq.exists_geometricMorphism hZ χ'
    refine ⟨ψ, fun i ↦ ?_⟩
    rw [hφ, show χ i = χ' (σ i) from hχ' _ i rfl]
    exact hψ _
  · refine hq.areHomotopic_pushforward fun a ↦ ?_
    obtain ⟨i, rfl⟩ := σ.surjective a
    simpa only [hφ] using h i

/-- **HTT Remark 7.2.1.5**, for an arbitrary diagram. Let `X` be the cone point of a small coproduct
diagram in `RTop` with values `X_a`. Then `X` has homotopy dimension at most `n` if and only if
every `X_a` does, for every `n ≥ -1`. The dimensions are tested at arbitrary final objects. -/
theorem hasHomotopyDimensionLE_vertexCarrier_iff [Small.{u} A] (hq : IsCoproductDiagram q)
    {t : (vertexCarrier (colimitConeApex q).1) _⦋0⦌} (ht : IsFinal _ t)
    {s : ∀ a : A,
      (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)).1) _⦋0⦌}
    (hs : ∀ a, IsFinal _ (s a)) (n : WithBot ℕ) :
    HasHomotopyDimensionLE (vertexCarrier (colimitConeApex q).1) t n ↔
      ∀ a, HasHomotopyDimensionLE
        (vertexCarrier ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a)).1) (s a) n := by
  let ι : Type (u + 1) := ULift.{u + 1} (Shrink.{u} A)
  let σ : ι ≃ A := Equiv.ulift.trans (equivShrink A).symm
  choose φ hφ using fun i : ι ↦
    exists_geometricMorphism_edgePushforward (colimitConeLeg q (discreteVertex (σ i)))
  obtain ⟨ψ, hψ, -⟩ := hq.exists_equivalence_pi σ φ hφ
  obtain ⟨y, hy⟩ := exists_pi_simplex fun i : ι ↦ s (σ i)
  have hY (i : ι) := isInfinityTopos_of_mem_rTop
    ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex (σ i)))
  have hy' : IsFinal _ y := (isFinal_pi_iff y).2 fun i ↦ (hy i).symm ▸ hs (σ i)
  rw [hasHomotopyDimensionLE_iff_of_categoricalEquivalences ψ.sourceTopos ψ.targetTopos hψ ht hy',
    IsInfinityTopos.hasHomotopyDimensionLE_pi_iff hY, ← σ.forall_congr_right]
  simp only [hy]

private theorem hasHomotopyDimensionLE_congr {v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hv : v = toposVertex hX) {t : X _⦋0⦌} (ht : IsFinal X t) :
    ∃ t' : (vertexCarrier v.1) _⦋0⦌, IsFinal _ t' ∧ ∀ n : WithBot ℕ,
      (HasHomotopyDimensionLE (vertexCarrier v.1) t' n ↔ HasHomotopyDimensionLE X t n) := by
  have h : X = vertexCarrier v.1 := by
    rw [hv]
    exact (congrArg Subtype.val ((catInfinity.vertexEquiv.{u + 1}).apply_symm_apply
      (toSmallQuasicategory hX))).symm
  clear hv
  subst h
  exact ⟨t, ht, fun _ ↦ Iff.rfl⟩

/-- **HTT Remark 7.2.1.5.** Let `X` be a coproduct in the ∞-category `RTop` of a small family of
∞-topoi `X_a`: there is a coproduct diagram in `RTop` on the family `X_a` with cone point `X`. Then
`X` has homotopy dimension at most `n` if and only if every `X_a` has homotopy dimension at most
`n`, for every `n ≥ -1`. The empty family is included. The final objects are arbitrary. -/
theorem hasHomotopyDimensionLE_iff [Small.{u} A] {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {Y : A → SSet.{u + 1}}
    (hY : ∀ a, IsInfinityTopos.{u, u + 1} (Y a)) (hq : IsCoproductDiagram q)
    (hq₀ : colimitConeDiagram q = discreteDiagram fun a ↦ toposVertex (hY a))
    (hq₁ : colimitConeApex q = toposVertex hX) {t : X _⦋0⦌} (ht : IsFinal X t)
    {s : ∀ a, (Y a) _⦋0⦌} (hs : ∀ a, IsFinal (Y a) (s a)) (n : WithBot ℕ) :
    HasHomotopyDimensionLE X t n ↔ ∀ a, HasHomotopyDimensionLE (Y a) (s a) n := by
  obtain ⟨t', ht', h⟩ := hasHomotopyDimensionLE_congr hX hq₁ ht
  have hv (a : A) : (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex a) =
      toposVertex (hY a) := by
    rw [hq₀]
    exact discreteDiagram_app_zero _ a
  choose s' hs' h' using fun a ↦ hasHomotopyDimensionLE_congr (hY a) (hv a) (hs a)
  rw [← h, hq.hasHomotopyDimensionLE_vertexCarrier_iff ht' hs']
  exact forall_congr' fun a ↦ h' a n

end IsCoproductDiagram

end

end HigherToposTheory
