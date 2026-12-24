module

public import HigherToposTheory.Chapter6.SphereCotensorGroupObjects
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Foundations.GroupObjectDescent
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The group structure on the homotopy groups of an object of an ∞-topos

Let `x` be an object of an ∞-topos `X`. For `n > 0` the homotopy group `πₙ(x)` is a group object of
the category `Disc(X_{/x})` of discrete objects of the slice, and it is commutative for `n > 1`.
This is in the text after
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) (April 9, 2017,
printed pp. 658-659).

- `IsInfinityTopos.existsUnique_grpObj_zeroTruncation`: if `e` is a group object of the homotopy
  category of an ∞-topos and `τ : e ⟶ t` is a `0`-truncation, then `t` has exactly one structure of
  a group object for which `τ` is a homomorphism.
- `IsInfinityTopos.existsUnique_grpObj_sphereHomotopyGroup`: the case of a truncation `τ` from
  `x ^ Sⁿ ⟶ x`, which is a group object by `sphereEvaluationGrpObj`.
- `sphereEvaluationHom_mul_comp`: the multiplication on the maps to `t` which come from
  `πₙ(Map(y, x), d)`.
- `IsConstantConeMorphism.homMk_basePoint_eq`: the base point `b` of `πₙ(x)` is the unit.
- `IsInfinityTopos.isCommMonObj_sphereHomotopyGroup`: the group is commutative for `n > 1`.
- `IsSphereHomotopyGroup.exists_grpObj` and
  `IsSphereHomotopyGroup.exists_grpObj_discreteObjectsCategory`: the group structure on every
  homotopy group `(t, b)` in the sense of HTT Definition 6.5.1.1, in the homotopy category of the
  slice and in `Disc(X_{/x})`.

The group structure on `t` is determined by the truncation `τ`. The pair `(t, b)` alone does not
determine it, because `(t, b)` can have automorphisms which are not homomorphisms.

The `0`-truncation `τ` is `1`-connective. The `1`-connective morphisms are stable under products,
because they are stable under base change and composition, and precomposition with a `1`-connective
morphism is bijective on maps to discrete objects. So the multiplication descends from `e ⊗ e` to
`t ⊗ t` (`IsInfinityTopos.bijective_tensorHom_zeroTruncation_comp`). This uses only the case of the
products `t ⊗ t` and `(t ⊗ t) ⊗ t`; HTT Lemma 6.5.1.2 is not proved here.

HTT defines the multiplication by the comultiplication of the sphere. This gives the same
multiplication, see `HigherToposTheory.Chapter7.SphereComultiplication`.

The homotopy groups of a morphism `f : x ⟶ y` are those of the object `f` of the ∞-topos `X_{/y}`,
so the results apply to them. The transport to the slice over `x` is not treated.

The finite products are a parameter `[CartesianMonoidalCategory _]`. They exist by
`IsInfinityTopos.hasFiniteProducts_homotopyCategory` and
`IsInfinityTopos.hasFiniteProducts_discreteObjectsCategory`.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Finite products in the homotopy category -/

section Products

variable {C : SSet.{u}}

/-- Finite products in the homotopy category. A product of `n`-truncated objects is
`n`-truncated. -/
private theorem exists_isLimit_fan (hC : ConnectivityAmbient C) {A : Type u} [Finite A]
    (z : A → C _⦋0⦌) :
    ∃ (p : C _⦋0⦌) (π : ∀ a, HomotopyCategory.mk p ⟶ HomotopyCategory.mk (z a)),
      Nonempty (IsLimit (Fan.mk _ π)) ∧
        ∀ n, (∀ a, IsTruncatedObject n (z a)) → IsTruncatedObject n p := by
  have := hC.quasicategory
  obtain ⟨q, hq, hlim⟩ := hC.exists_isProductDiagram z
  have hz (a : A) : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a) = z a := by
    rw [hq, discreteDiagram_app_zero]
  obtain rfl : (fun a ↦ (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) = z :=
    funext hz
  refine ⟨limitConeApex q, fun a ↦ homMk (limitConeLeg q (discreteVertex a)),
    hlim.nonempty_isLimit_fan, fun n hn ↦ hlim.isTruncatedObject fun v ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, discreteVertex a = v :=
    ⟨(nerveEquiv v).as, ComposableArrows.ext₀ rfl⟩
  exact hn a

/-- The homotopy category of an ∞-topos has finite products. -/
theorem IsInfinityTopos.hasFiniteProducts_homotopyCategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasFiniteProducts X.HomotopyCategory := by
  have (A : Type (u + 1)) [Finite A] : HasLimitsOfShape (Discrete A) X.HomotopyCategory := by
    refine ⟨fun F ↦ ?_⟩
    obtain ⟨p, π, ⟨h⟩, -⟩ := exists_isLimit_fan hX.connectivityAmbient
      fun a ↦ HomotopyCategory.objEquiv (F.obj ⟨a⟩)
    have : HasLimit (Discrete.functor (F.obj ∘ Discrete.mk)) := ⟨⟨⟨_, h⟩⟩⟩
    exact hasLimit_of_iso Discrete.natIsoFunctor.symm
  exact ⟨fun n ↦ hasLimitsOfShape_of_equivalence
    (Discrete.equivalence (Equiv.ulift.{u + 1} (α := Fin n)))⟩

variable [CartesianMonoidalCategory C.HomotopyCategory]

private theorem isTruncatedObject_tensor (hC : ConnectivityAmbient C) {n : ℤ}
    {Y Z : C.HomotopyCategory} (hY : truncatedObjectProperty n C Y)
    (hZ : truncatedObjectProperty n C Z) : truncatedObjectProperty n C (Y ⊗ Z) := by
  have := hC.quasicategory
  induction Y using HomotopyCategory.rec with | mk y => ?_
  induction Z using HomotopyCategory.rec with | mk z => ?_
  obtain ⟨p, π, ⟨h⟩, hp⟩ := exists_isLimit_fan hC
    (fun a : ULift.{u} Bool ↦ bif a.down then y else z)
  let f : HomotopyCategory.mk p ⟶ HomotopyCategory.mk y ⊗ HomotopyCategory.mk z :=
    lift (π ⟨true⟩) (π ⟨false⟩)
  let g : HomotopyCategory.mk y ⊗ HomotopyCategory.mk z ⟶ HomotopyCategory.mk p :=
    Fan.IsLimit.lift h fun a ↦ match a with
      | ⟨true⟩ => fst _ _
      | ⟨false⟩ => snd _ _
  have hg₁ : g ≫ π ⟨true⟩ = fst _ _ := Fan.IsLimit.fac h _ _
  have hg₂ : g ≫ π ⟨false⟩ = snd _ _ := Fan.IsLimit.fac h _ _
  have i : HomotopyCategory.mk p ≅ HomotopyCategory.mk y ⊗ HomotopyCategory.mk z := by
    refine ⟨f, g, Fan.IsLimit.hom_ext h _ _ fun a ↦ ?_, ?_⟩
    · obtain ⟨_ | _⟩ := a
      · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg₂).trans ((lift_snd _ _).trans
          (Category.id_comp _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg₁).trans ((lift_fst _ _).trans
          (Category.id_comp _).symm))
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hg₁, Category.id_comp]
      · rw [Category.assoc, lift_snd, hg₂, Category.id_comp]
  refine (isTruncatedObject_iff_of_iso (c₂ := HomotopyCategory.objEquiv
    (HomotopyCategory.mk y ⊗ HomotopyCategory.mk z)) i n).1 (hp n ?_)
  rintro ⟨_ | _⟩
  exacts [hZ, hY]

/-- A morphism of the homotopy category is `n`-connective if it is the class of an `n`-connective
morphism. -/
private def IsConn (n : WithBot (WithTop ℕ)) {Y Z : C.HomotopyCategory} (φ : Y ⟶ Z) : Prop :=
  ∃ f : Edge (HomotopyCategory.objEquiv Y) (HomotopyCategory.objEquiv Z),
    homMk f = φ ∧ IsNConnective n f

omit [CartesianMonoidalCategory C.HomotopyCategory] in
private theorem IsConn.comp (hC : ConnectivityAmbient C) {n : WithBot (WithTop ℕ)}
    {Y Z W : C.HomotopyCategory} {φ : Y ⟶ Z} {ψ : Z ⟶ W} (hφ : IsConn n φ) (hψ : IsConn n ψ) :
    IsConn n (φ ≫ ψ) := by
  have := hC.quasicategory
  obtain ⟨f, rfl, hf⟩ := hφ
  obtain ⟨g, rfl, hg⟩ := hψ
  obtain ⟨h, hh⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk g)
  exact ⟨h, hh, hC.isNConnective_comp hh.symm hf hg⟩

omit [CartesianMonoidalCategory C.HomotopyCategory] in
/-- Let `φ : Y ⟶ Z` be `n`-connective, and let `P` and `Q` be products of `W` with `Y` and `Z` in
the homotopy category. Then the map `ψ : P ⟶ Q` induced by `φ` is `n`-connective, because it is a
retract of a base change of `φ` along `Q ⟶ Z`. -/
private theorem IsConn.of_product (hC : ConnectivityAmbient C) {n : WithBot (WithTop ℕ)}
    {Y Z W P Q : C.HomotopyCategory} {φ : Y ⟶ Z} (hφ : IsConn n φ) (p₁ : P ⟶ Y) (p₂ : P ⟶ W)
    (q₁ : Q ⟶ Z) (q₂ : Q ⟶ W) (hP : ∀ {T : C.HomotopyCategory} (a : T ⟶ Y) (c : T ⟶ W),
      ∃ l : T ⟶ P, l ≫ p₁ = a ∧ l ≫ p₂ = c)
    (hP' : ∀ {T : C.HomotopyCategory} (a c : T ⟶ P), a ≫ p₁ = c ≫ p₁ → a ≫ p₂ = c ≫ p₂ → a = c)
    (hQ' : ∀ {T : C.HomotopyCategory} (a c : T ⟶ Q), a ≫ q₁ = c ≫ q₁ → a ≫ q₂ = c ≫ q₂ → a = c)
    (ψ : P ⟶ Q) (h₁ : ψ ≫ q₁ = p₁ ≫ φ) (h₂ : ψ ≫ q₂ = p₂) : IsConn n ψ := by
  have := hC.quasicategory
  obtain ⟨f, rfl, hf⟩ := hφ
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom q₁
  obtain ⟨g', hg'⟩ := exists_edge_of_homotopyCategory_hom ψ
  obtain ⟨R, r₁, r₂, S, hS, hsq⟩ := exists_isPullbackSquare_isSquareWithSides
    hC.isCartesianFibration g f
  have hr := hsq.homMk_comp_eq
  obtain ⟨i, hi₁, hi₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right ψ p₁ h₁
  obtain ⟨r, hr₁, hr₂⟩ := hP (homMk r₂) (homMk r₁ ≫ q₂)
  refine ⟨g', hg', hC.isNConnective_of_retract i r ?_ (hi₁.trans hg'.symm) ?_
    (hC.isNConnective_of_isPullbackSquare hS hsq hf)⟩
  · apply hP'
    · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hr₁).trans
        (hi₂.trans (Category.id_comp _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hr₂).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q₂) hi₁).trans
        (h₂.trans (Category.id_comp _).symm))
  · rw [hg']
    apply hQ'
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) h₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homMk f) hr₁).trans hr.symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) h₂).trans hr₂)

private theorem IsConn.tensorHom (hC : ConnectivityAmbient C) {n : WithBot (WithTop ℕ)}
    {Y Z Y' Z' : C.HomotopyCategory} {φ : Y ⟶ Z} {ψ : Y' ⟶ Z'} (hφ : IsConn n φ)
    (hψ : IsConn n ψ) : IsConn n (φ ⊗ₘ ψ) := by
  rw [tensorHom_def]
  refine IsConn.comp hC ?_ ?_
  · exact hφ.of_product hC (fst _ _) (snd _ _) (fst _ _) (snd _ _)
      (fun a c ↦ ⟨lift a c, lift_fst _ _, lift_snd _ _⟩)
      (fun a c ↦ CartesianMonoidalCategory.hom_ext a c)
      (fun a c ↦ CartesianMonoidalCategory.hom_ext a c) _ (whiskerRight_fst _ _)
      (whiskerRight_snd _ _)
  · exact hψ.of_product hC (snd _ _) (fst _ _) (snd _ _) (fst _ _)
      (fun a c ↦ ⟨lift c a, lift_snd _ _, lift_fst _ _⟩)
      (fun a c h h' ↦ CartesianMonoidalCategory.hom_ext a c h' h)
      (fun a c h h' ↦ CartesianMonoidalCategory.hom_ext a c h' h) _ (whiskerLeft_snd _ _)
      (whiskerLeft_fst _ _)

omit [CartesianMonoidalCategory C.HomotopyCategory] in
private theorem IsConn.bijective_comp (hC : ConnectivityAmbient C)
    {Y Z T : C.HomotopyCategory} {φ : Y ⟶ Z} (hφ : IsConn (connectivityDegreeOfInt (0 + 1)) φ)
    (hZ : truncatedObjectProperty 0 C Z) (hT : truncatedObjectProperty 0 C T) :
    Function.Bijective fun r : Z ⟶ T ↦ φ ≫ r := by
  have := hC.quasicategory
  obtain ⟨f, rfl, hf⟩ := hφ
  exact ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ f).2
    ⟨hZ, fun z hz ↦ hC.isIso_nativePrecomposition f hf hz⟩).bijective_homMk_comp
      (z := HomotopyCategory.objEquiv T) hT

end Products

section Truncation

variable {X : SSet.{u + 1}} [CartesianMonoidalCategory X.HomotopyCategory]

/-- **The `0`-truncation of a group object is a group object.** Let `e` be a group object of the
homotopy category of an ∞-topos and `τ : e ⟶ t` a `0`-truncation. Then `t` has exactly one structure
of a group object for which `τ` is a homomorphism. -/
theorem IsInfinityTopos.existsUnique_grpObj_zeroTruncation (hX : IsInfinityTopos.{u, u + 1} X)
    {e t : X _⦋0⦌} [GrpObj (HomotopyCategory.mk e)] {τ : Edge e t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge)) :
    ∃! G : GrpObj (HomotopyCategory.mk t), letI := G; IsMonHom (homMk τ) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  have ht : truncatedObjectProperty 0 X (HomotopyCategory.mk t) :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτ).1
  have h₁ : IsConn (connectivityDegreeOfInt (0 + 1)) (homMk τ) :=
    ⟨τ, rfl, hX.isNConnective_of_isLocalizationMorphism (by norm_num) hτ⟩
  have h₂ := h₁.tensorHom hC h₁
  have ht₂ := isTruncatedObject_tensor hC ht ht
  have b₁ := h₁.bijective_comp hC ht ht
  exact existsUnique_grpObj_isMonHom b₁.1 (b₁.2 _) (h₂.bijective_comp hC ht₂ ht)
    ((h₂.tensorHom hC h₁).bijective_comp hC (isTruncatedObject_tensor hC ht₂ ht) ht).1

/-- **Maps from a product of two `0`-truncations.** Let `τ : e ⟶ t` be a `0`-truncation in an
∞-topos. Then every map from `e ⊗ e` to a discrete object `z` factors uniquely through
`τ ⊗ τ : e ⊗ e ⟶ t ⊗ t`. -/
theorem IsInfinityTopos.bijective_tensorHom_zeroTruncation_comp (hX : IsInfinityTopos.{u, u + 1} X)
    {e t z : X _⦋0⦌} {τ : Edge e t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge))
    (hz : IsTruncatedObject 0 z) :
    Function.Bijective fun r : HomotopyCategory.mk t ⊗ HomotopyCategory.mk t ⟶
      HomotopyCategory.mk z ↦ (homMk τ ⊗ₘ homMk τ) ≫ r := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  have ht : truncatedObjectProperty 0 X (HomotopyCategory.mk t) :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτ).1
  have h₁ : IsConn (connectivityDegreeOfInt (0 + 1)) (homMk τ) :=
    ⟨τ, rfl, hX.isNConnective_of_isLocalizationMorphism (by norm_num) hτ⟩
  exact (h₁.tensorHom hC h₁).bijective_comp hC (isTruncatedObject_tensor hC ht ht) hz

/-- The `0`-truncation of a commutative group object is commutative. -/
theorem IsInfinityTopos.isCommMonObj_zeroTruncation [BraidedCategory X.HomotopyCategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {e t : X _⦋0⦌} [MonObj (HomotopyCategory.mk e)]
    [IsCommMonObj (HomotopyCategory.mk e)] [MonObj (HomotopyCategory.mk t)] {τ : Edge e t}
    [IsMonHom (homMk τ)]
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm τ.edge)) :
    IsCommMonObj (HomotopyCategory.mk t) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  have ht : truncatedObjectProperty 0 X (HomotopyCategory.mk t) :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτ).1
  have h₁ : IsConn (connectivityDegreeOfInt (0 + 1)) (homMk τ) :=
    ⟨τ, rfl, hX.isNConnective_of_isLocalizationMorphism (by norm_num) hτ⟩
  exact isCommMonObj_of_isMonHom (homMk τ)
    ((h₁.tensorHom hC h₁).bijective_comp hC (isTruncatedObject_tensor hC ht ht) ht).1

end Truncation

section Sphere

variable {X : SSet.{u + 1}} [X.Quasicategory] {x : X _⦋0⦌} {n : ℕ}
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ X}
  {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}

/-- **The group structure on `πₙ₊₁(x)`.** Let `x` be an object of an ∞-topos, and let `τ` be a
`0`-truncation in the slice over `x` from the group object `x ^ Sⁿ⁺¹ ⟶ x` to `t`. Then `t` has
exactly one structure of a group object of the homotopy category of the slice for which `τ` is a
homomorphism. -/
theorem IsInfinityTopos.existsUnique_grpObj_sphereHomotopyGroup
    (hX : IsInfinityTopos.{u, u + 1} X) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    letI := sphereEvaluationGrpObj hq hlim
    ∃! G : GrpObj (HomotopyCategory.mk t), letI := G; IsMonHom (homMk τ) :=
  letI := sphereEvaluationGrpObj hq hlim
  (isInfinityTopos_simplicialOvercategory hX x).existsUnique_grpObj_zeroTruncation hτ

/-- The multiplication on the maps from `d : y ⟶ x` to the homotopy group `t`: the product of the
maps given by `α` and `β` in `πₙ₊₁(Map(y, x), d)` is the map given by `α * β`. -/
theorem sphereEvaluationHom_mul_comp
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t}
    [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ))
    {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (α β : SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d)) :
    sphereEvaluationHom d hq hlim (α * β) ≫ homMk τ =
      (sphereEvaluationHom d hq hlim α ≫ homMk τ) *
        (sphereEvaluationHom d hq hlim β ≫ homMk τ) := by
  let := sphereEvaluationGrpObj hq hlim
  rw [sphereEvaluationHom_mul, Hom.mul_def, Hom.mul_def, Category.assoc, hG.mul_hom,
    lift_map_assoc]

/-- The unit of the group object `t` is the base point `b : id_x ⟶ t`, the composite of the constant
map `x ⟶ x ^ Sⁿ⁺¹` with the truncation `τ`. -/
theorem IsConstantConeMorphism.homMk_basePoint_eq
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q)
    {τ : Edge (cotensorEvaluation q h.inr_comp_target (boundaryLastVertex (n + 1))) t}
    {b : Edge (overcategoryVertex (Edge.id x)) t}
    (hb : homMk (h.constantPoint (boundaryLastVertex (n + 1))) ≫ homMk τ = homMk b)
    [GrpObj (HomotopyCategory.mk t)]
    (hτ : letI := sphereEvaluationGrpObj h.inr_comp_target hlim; IsMonHom (homMk τ)) :
    homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] := by
  let := sphereEvaluationGrpObj h.inr_comp_target hlim
  rw [← hb, homMk_constantPoint_eq h hlim, Category.assoc, IsMonHom.one_hom]

/-- **The homotopy group `πₙ₊₁(x)` is a group object.** Let `(t, b)` be the homotopy group in the
sense of HTT Definition 6.5.1.1, for any base point `k` of the sphere. For every limit cone `q`
there are a `0`-truncation `τ` from `x ^ Sⁿ⁺¹ ⟶ x` to `t` and a structure of a group object on `t`
such that `τ` is a homomorphism and `b` is the unit. The source of `τ` is the evaluation
`x ^ Sⁿ⁺¹ ⟶ x` at the last vertex of the sphere, not at `k`. -/
theorem IsSphereHomotopyGroup.exists_grpObj (hX : IsInfinityTopos.{u, u + 1} X)
    {k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌} {b : Edge (overcategoryVertex (Edge.id x)) t}
    (hb : IsSphereHomotopyGroup (n + 1) k b) (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj hq hlim
    ∃ (_ : GrpObj (HomotopyCategory.mk t)) (τ : Edge (cotensorEvaluation q hq
        (boundaryLastVertex (n + 1))) t),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
        IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] := by
  let := sphereEvaluationGrpObj hq hlim
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨τ, hτ, hτb⟩ := ((isSphereHomotopyGroup_iff_of_basePoint k _ b).1
    hb).isPointedZeroTruncation h hlim
  obtain ⟨G, hG, -⟩ := hX.existsUnique_grpObj_sphereHomotopyGroup hq hlim hτ
  exact ⟨G, τ, hτ, hG, h.homMk_basePoint_eq hlim hτb hG⟩

/-- **The homotopy group is commutative for `n > 1`.** Here the sphere is `Sⁿ⁺²`, and the group
structure on `t` is the one for which the `0`-truncation `τ` is a homomorphism. -/
theorem IsInfinityTopos.isCommMonObj_sphereHomotopyGroup
    [BraidedCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1))) t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge))
    [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ)) :
    IsCommMonObj (HomotopyCategory.mk t) :=
  letI := sphereEvaluationGrpObj hq hlim
  haveI := isCommMonObj_sphereEvaluation hq hlim
  (isInfinityTopos_simplicialOvercategory hX x).isCommMonObj_zeroTruncation hτ

end Sphere

section Discrete

variable {D : SSet.{u}}

/-- A map to `t` in the category of discrete objects, as a map of the homotopy category of `D`. -/
@[expose] def discreteHomVal {Z : discreteObjectsCategory D}
    {t : (truncatedObjects 0 D : SSet.{u}) _⦋0⦌} (f : Z ⟶ HomotopyCategory.mk t) :
    (mapHomotopyCategory (truncatedObjects 0 D).ι).obj Z ⟶ HomotopyCategory.mk t.val :=
  (mapHomotopyCategory (truncatedObjects 0 D).ι).map f

/-- The discrete objects are a full subcategory of the homotopy category of `D`. -/
theorem bijective_discreteHomVal [D.Quasicategory] {Z : discreteObjectsCategory D}
    {t : (truncatedObjects 0 D : SSet.{u}) _⦋0⦌} :
    Function.Bijective (discreteHomVal (Z := Z) (t := t)) := by
  obtain ⟨hF⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 D)).ordinary
  exact hF.homEquiv.bijective

variable [D.Quasicategory] [CartesianMonoidalCategory D.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory D)]

/-- Let `t` be a discrete object of `D`. A structure of a group object on `t` in the homotopy
category of `D` comes from exactly one structure in the category of discrete objects. -/
theorem existsUnique_grpObj_discreteObjectsCategory (t : (truncatedObjects 0 D : SSet.{u}) _⦋0⦌)
    [G₀ : GrpObj (HomotopyCategory.mk t.val)] :
    ∃! G : GrpObj (HomotopyCategory.mk t : discreteObjectsCategory D), letI := G
      ∀ {Z : discreteObjectsCategory D} (f g : Z ⟶ HomotopyCategory.mk t),
        discreteHomVal (f * g) = discreteHomVal f * discreteHomVal g := by
  obtain ⟨hF⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 D)).ordinary
  let : GrpObj ((mapHomotopyCategory (truncatedObjects 0 D).ι).obj (HomotopyCategory.mk t)) := G₀
  exact existsUnique_grpObj_of_fullyFaithful hF _

/-- **The unit in the category of discrete objects.** Let `u : o ⟶ t` be a morphism of discrete
objects whose class `b` in the homotopy category of `D` is the unit of `t`. Then `u` is the unit of
`t` in the category of discrete objects. For `D = X_{/x}`, `o = id_x` and the base point `b` of
`πₙ(x)` this says that the unit of `πₙ(x)` in `Disc(X_{/x})` is the base point. -/
theorem eq_unit_of_discreteHomVal_eq {o t : (truncatedObjects 0 D : SSet.{u}) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk t.val)]
    [GrpObj (HomotopyCategory.mk t : discreteObjectsCategory D)]
    (h : ∀ {Z : discreteObjectsCategory D} (f g : Z ⟶ HomotopyCategory.mk t),
      discreteHomVal (f * g) = discreteHomVal f * discreteHomVal g)
    (u : (HomotopyCategory.mk o : discreteObjectsCategory D) ⟶ HomotopyCategory.mk t)
    {b : Edge o.val t.val} (hb : homMk b = toUnit _ ≫ η[HomotopyCategory.mk t.val])
    (hu : discreteHomVal u = homMk b) : u = toUnit _ ≫ η[HomotopyCategory.mk t] := by
  change u = 1
  have h₁ : discreteHomVal u = 1 := hu.trans hb
  have h₂ : u * u = u := bijective_discreteHomVal.1 (by rw [h, h₁, mul_one])
  exact mul_eq_left.1 h₂

/-- If `t` is commutative as a monoid object of the homotopy category of `D`, then it is commutative
in the category of discrete objects. -/
theorem isCommMonObj_discreteObjectsCategory [BraidedCategory D.HomotopyCategory]
    [BraidedCategory (discreteObjectsCategory D)] (t : (truncatedObjects 0 D : SSet.{u}) _⦋0⦌)
    [M₀ : MonObj (HomotopyCategory.mk t.val)] [h₀ : IsCommMonObj (HomotopyCategory.mk t.val)]
    [MonObj (HomotopyCategory.mk t : discreteObjectsCategory D)]
    (h : ∀ {Z : discreteObjectsCategory D} (f g : Z ⟶ HomotopyCategory.mk t),
      discreteHomVal (f * g) = discreteHomVal f * discreteHomVal g) :
    IsCommMonObj (HomotopyCategory.mk t : discreteObjectsCategory D) := by
  obtain ⟨hF⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 D)).ordinary
  have := hF.faithful
  let : MonObj ((mapHomotopyCategory (truncatedObjects 0 D).ι).obj (HomotopyCategory.mk t)) := M₀
  have : IsCommMonObj ((mapHomotopyCategory (truncatedObjects 0 D).ι).obj
    (HomotopyCategory.mk t)) := h₀
  exact isCommMonObj_of_faithful (mapHomotopyCategory (truncatedObjects 0 D).ι) _ h

end Discrete

section DiscreteSphere

/-- The category of discrete objects of an ∞-topos has finite products. -/
theorem IsInfinityTopos.hasFiniteProducts_discreteObjectsCategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasFiniteProducts (discreteObjectsCategory X) := by
  have := hX.quasicategory_ambient
  have := hX.hasLimitsOfSize_homotopyCategory_truncatedObjects_zero
  exact ⟨fun n ↦ hasLimitsOfShape_of_equivalence
    (Discrete.equivalence (Equiv.ulift.{u} (α := Fin n)))⟩

variable {X : SSet.{u + 1}} [X.Quasicategory] {x : X _⦋0⦌} {n : ℕ}
  [CartesianMonoidalCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
  {t : (truncatedObjects 0 (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
    SSet.{u + 1}) _⦋0⦌}

/-- **The homotopy group `πₙ₊₁(x)` as a group object of `Disc(X_{/x})`.** Let `(t, b)` be the
homotopy group in the sense of HTT Definition 6.5.1.1. Then `t` is a group object of the category of
discrete objects of the slice. Its multiplication is the one of the homotopy category of the slice,
for which a `0`-truncation `τ` from `x ^ Sⁿ⁺¹ ⟶ x` is a homomorphism and `b` is the unit. The source
of `τ` is the evaluation `x ^ Sⁿ⁺¹ ⟶ x` at the last vertex of the sphere, not at `k`. By
`eq_unit_of_discreteHomVal_eq` the unit in the category of discrete objects is `b` as well. -/
theorem IsSphereHomotopyGroup.exists_grpObj_discreteObjectsCategory
    (hX : IsInfinityTopos.{u, u + 1} X) {k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t.val} (hb : IsSphereHomotopyGroup (n + 1) k b)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj hq hlim
    ∃ (_ : GrpObj (HomotopyCategory.mk t.val)) (τ : Edge (cotensorEvaluation q hq
        (boundaryLastVertex (n + 1))) t.val) (_ : GrpObj (HomotopyCategory.mk t :
          discreteObjectsCategory (simplicialOvercategory (SSet.const x)))),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
        IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t.val] ∧
          ∀ {Z : discreteObjectsCategory (simplicialOvercategory (SSet.const x))}
            (f g : Z ⟶ HomotopyCategory.mk t),
              discreteHomVal (f * g) = discreteHomVal f * discreteHomVal g := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨G, τ, hτ, hG, hη⟩ := hb.exists_grpObj hX hq hlim
  obtain ⟨G', hG', -⟩ := existsUnique_grpObj_discreteObjectsCategory t
  exact ⟨G, τ, G', hτ, hG, hη, hG'⟩

end DiscreteSphere

end

end HigherToposTheory
