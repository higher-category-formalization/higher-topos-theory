module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.BoundaryGate
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.LeftEdgeLift
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightEdgeLift

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

variable {C D : SSet.{u}} [C.Quasicategory]

/-- The simplicial map represented by a family over an arbitrary parameter. -/
noncomputable def Families.toPairedMap {K : SSet.{u}} (q : Families C D K)
    (hq : q.IsPointwiseUnit) : K ⟶ Paired C D where
  app d := TypeCat.ofHom fun x ↦
    ⟨q.restrict (SSet.yonedaEquiv.symm x), q.isPointwiseUnit_restrict hq _⟩
  naturality := by
    intro d d' f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change q.restrict (SSet.yonedaEquiv.symm (K.map f x)) =
      (q.restrict (SSet.yonedaEquiv.symm x)).restrict (stdSimplex.map f.unop)
    rw [Families.restrict_comp]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    simpa only [Equiv.apply_symm_apply, Quiver.Hom.op_unop] using
      SSet.yonedaEquiv_naturality f.unop (SSet.yonedaEquiv.symm x)

theorem Families.toPairedMap_restrict {K L : SSet.{u}} (q : Families C D K)
    (hq : q.IsPointwiseUnit) (j : L ⟶ K) :
    (q.restrict j).toPairedMap (q.isPointwiseUnit_restrict hq j) = j ≫ q.toPairedMap hq := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (q.restrict j).restrict (SSet.yonedaEquiv.symm x) =
    q.restrict (SSet.yonedaEquiv.symm (j.app d x))
  rw [Families.restrict_comp]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem Families.toPairedMap_left {K : SSet.{u}} (q : Families C D K)
    (hq : q.IsPointwiseUnit) : q.toPairedMap hq ≫ leftEndpoint C D = q.left := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ q.left) = q.left.app d x
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

theorem Families.toPairedMap_right {K : SSet.{u}} (q : Families C D K)
    (hq : q.IsPointwiseUnit) : q.toPairedMap hq ≫ rightEndpoint C D = q.right := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ q.right) = q.right.app d x
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The precise remaining family extension obligation in dimension n + 1 on
the left. Each input face carries its entire twisted unit homotopy. -/
def LeftFamilyBoundary (n : ℕ) : Prop :=
  ∀ (a : (boundary.{u} (n + 1)).toSSet ⟶ Paired C D) (l : (Δ[n + 1] : SSet.{u}) ⟶ (FunLeft C D : SSet)),
    a ≫ leftEndpoint C D = (boundary (n + 1)).ι ≫ l →
    ∃ q : Families C D (Δ[n + 1]), q.IsPointwiseUnit ∧ q.left = l ∧
      ∀ j : Fin (n + 2), q.restrict (stdSimplex.δ j) =
        (SSet.yonedaEquiv (boundary.ι j ≫ a)).val

/-- The right family extension obligation keeps the entire right simplex
and all three pieces of data on every prescribed face. -/
def RightFamilyBoundary (n : ℕ) : Prop :=
  ∀ (a : (boundary.{u} (n + 1)).toSSet ⟶ Paired C D)
    (r : (Δ[n + 1] : SSet.{u}) ⟶ (FunRight D C : SSet).op),
    a ≫ rightEndpoint C D = (boundary (n + 1)).ι ≫ r →
    ∃ q : Families C D (Δ[n + 1]), q.IsPointwiseUnit ∧ q.right = r ∧
      ∀ j : Fin (n + 2), q.restrict (stdSimplex.δ j) =
        (SSet.yonedaEquiv (boundary.ι j ≫ a)).val

private theorem boundaryLiftOfFamily (n : ℕ) {B : SSet.{u}} (p : Paired C D ⟶ B)
    (h : ∀ (a : (boundary.{u} (n + 1)).toSSet ⟶ Paired C D) (b : (Δ[n + 1] : SSet.{u}) ⟶ B),
      a ≫ p = (boundary (n + 1)).ι ≫ b →
      ∃ q : (Paired C D) _⦋n + 1⦌, SSet.yonedaEquiv.symm (p.app _ q) = b ∧
        ∀ j : Fin (n + 2), q.val.restrict (stdSimplex.δ j) =
          (SSet.yonedaEquiv (boundary.ι j ≫ a)).val) :
    HasLiftingProperty (boundary.{u} (n + 1)).ι p := by
  constructor
  intro a b sq
  obtain ⟨q, hq, hface⟩ := h a b sq.w
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm q, ?_, ?_⟩
  · apply boundary.hom_ext
    intro j
    rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    have he := (SSet.yonedaEquiv_naturality (SimplexCategory.δ j)
      (SSet.yonedaEquiv.symm q)).symm
    rw [Equiv.apply_symm_apply] at he
    exact he.trans (Subtype.ext (hface j))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← hq, Equiv.apply_symm_apply]

theorem leftBoundaryOfFamily (n : ℕ) (h : LeftFamilyBoundary (C := C) (D := D) n) :
    HasLiftingProperty (boundary.{u} (n + 1)).ι (leftEndpoint C D) := by
  apply boundaryLiftOfFamily n
  intro a b hab
  obtain ⟨q, hq, hqb, hface⟩ := h a b hab
  exact ⟨⟨q, hq⟩, (leftEndpoint_app_yoneda ⟨q, hq⟩).trans hqb, hface⟩

theorem rightBoundaryOfFamily (n : ℕ) (h : RightFamilyBoundary (C := C) (D := D) n) :
    HasLiftingProperty (boundary.{u} (n + 1)).ι (rightEndpoint C D) := by
  apply boundaryLiftOfFamily n
  intro a b hab
  obtain ⟨q, hq, hqb, hface⟩ := h a b hab
  exact ⟨⟨q, hq⟩, (rightEndpoint_app_yoneda ⟨q, hq⟩).trans hqb, hface⟩

/-- The degree-zero and degree-one lifts reduce the trivial-fibration
criterion on both endpoints to the compatible higher families. -/
theorem endpointFibrations_of_higher_family_boundary_lifts [D.Quasicategory]
    (hl : ∀ n : ℕ, LeftFamilyBoundary (C := C) (D := D) (n + 1))
    (hr : ∀ n : ℕ, RightFamilyBoundary (C := C) (D := D) (n + 1)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (leftEndpoint C D) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp (rightEndpoint C D) := by
  rw [SSet.rlp_monomorphisms]
  constructor
  · rintro _ _ _ ⟨n⟩
    match n with
    | 0 => exact leftBoundaryZero
    | 1 => exact leftBoundaryOne
    | n + 2 => exact leftBoundaryOfFamily _ (hl n)
  · rintro _ _ _ ⟨n⟩
    match n with
    | 0 => exact rightBoundaryZero
    | 1 => exact rightBoundaryOne
    | n + 2 => exact rightBoundaryOfFamily _ (hr n)

/-- Given those higher lifts, the coherent span supplies an actual
comparison. Any already specified lift on a simplicial subobject can be
retained in the chosen section of the left endpoint. -/
theorem relativeComparison_of_higher_family_boundary_lifts [D.Quasicategory]
    (hl : ∀ n : ℕ, LeftFamilyBoundary (C := C) (D := D) (n + 1))
    (hr : ∀ n : ℕ, RightFamilyBoundary (C := C) (D := D) (n + 1))
    {A : SSet.{u}} (i : A ⟶ (FunLeft C D : SSet)) [Mono i]
    (a : A ⟶ Paired C D) (ha : a ≫ leftEndpoint C D = i) :
    ∃ s : (FunLeft C D : SSet) ⟶ Paired C D,
      s ≫ leftEndpoint C D = 𝟙 _ ∧ i ≫ s = a ∧
      SSet.categoricalEquivalences (s ≫ rightEndpoint C D) := by
  obtain ⟨hL, hR⟩ := endpointFibrations_of_higher_family_boundary_lifts hl hr
  let sq : CommSq a i (leftEndpoint C D) (𝟙 _) := ⟨by rwa [Category.comp_id]⟩
  obtain ⟨s⟩ := ((hL _ inferInstance).sq_hasLift sq).exists_lift
  have heL := SSet.categoricalEquivalence_of_rlp_monomorphisms hL
  have heR := SSet.categoricalEquivalence_of_rlp_monomorphisms hR
  have hs : SSet.categoricalEquivalences s.l :=
    SSet.categoricalEquivalences.of_postcomp s.l (leftEndpoint C D) heL
      (s.fac_right.symm ▸ SSet.categoricalEquivalences.id_mem _)
  exact ⟨s.l, s.fac_right, s.fac_left, SSet.categoricalEquivalences.comp_mem _ _ hs heR⟩

end HigherToposTheory.AdjointFunctorCategories
