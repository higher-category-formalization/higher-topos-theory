module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SquareShapeComparison

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Full subcategories stable under small colimits and finite limits

A full subcategory of an ∞-category `C` is given by a property `P` of the objects of the homotopy
category of `C`. The Book has the predicate `IsStableUnderSmallColimits P` of [HTT Definition
5.1.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=345). This file adds the predicate
`IsStableUnderFiniteLimits P`: the limit in `C` of a finite diagram of objects with the property
`P` has the property `P`. Both predicates speak about all limit and colimit cones, not about chosen
ones.

## Main results

* `isStableUnderSmallColimits_iff`: stability under small colimits in terms of the cone points.
* `IsStableUnderSmallColimits.comap`, `IsStableUnderFiniteLimits.comap`: inverse images along
  functors which preserve the colimits or limits.
* `IsStableUnderFiniteLimits.prop_of_isPullbackSquare`: stability under pullbacks.
* `isStableUnderFiniteLimits_essentialImageProperty`: the essential image of a left exact fully
  faithful functor.
* `IsStableUnderFiniteLimits.isLeftExact_ι`, `IsStableUnderSmallColimits.preservesSmallColimits_ι`:
  the inclusion of a stable full subcategory preserves finite limits and small colimits.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The full subcategory of the objects with the property `P` is *stable under finite limits* if the
cone point of every limit cone over a finite diagram of such objects has the property `P`. The case
of the empty diagram says that the final objects have the property `P`. -/
@[expose] def IsStableUnderFiniteLimits {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ ⦃K : SSet.{v}⦄ [K.Finite] (q : simplicialLeftCone K ⟶ C), IsLimitDiagram q →
    (∀ k : K _⦋0⦌, P (HomotopyCategory.mk ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
      P (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)))

noncomputable section

variable {C D : SSet.{v}} {P : ObjectProperty C.HomotopyCategory}

/-! ### Cones in a full subcategory -/

private theorem vertex_eq_yonedaEquiv_id (x : (Δ[0] : SSet.{v}) _⦋0⦌) :
    x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem range_rightCone_le {K : SSet.{v}} {c : simplicialRightCone K ⟶ C}
    (hb : ∀ k : K _⦋0⦌, P (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)))
    (ha : P (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) :
    Subcomplex.range c ≤ fullSubcategory C P := by
  refine simplicialJoin_range_le_fullSubcategory P c
    (range_le_fullSubcategory_of_vertices _ _ hb)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_)
  obtain rfl := vertex_eq_yonedaEquiv_id x
  exact ha

private theorem range_leftCone_le {K : SSet.{v}} {q : simplicialLeftCone K ⟶ C}
    (hb : ∀ k : K _⦋0⦌, P (HomotopyCategory.mk
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)))
    (ha : P (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)))) :
    Subcomplex.range q ≤ fullSubcategory C P := by
  refine simplicialJoin_range_le_fullSubcategory P q
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_)
    (range_le_fullSubcategory_of_vertices _ _ hb)
  obtain rfl := vertex_eq_yonedaEquiv_id x
  exact ha

private theorem prop_of_map {K : SSet.{v}} (p : K ⟶ (fullSubcategory C P : SSet.{v}))
    (k : K _⦋0⦌) : P (HomotopyCategory.mk ((p ≫ (fullSubcategory C P).ι).app (op ⦋0⦌) k)) :=
  (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) k).property

/-- A full subcategory is stable under small colimits if and only if it contains the cone point of
every colimit cone over a small diagram of its objects. -/
theorem isStableUnderSmallColimits_iff : IsStableUnderSmallColimits.{u} P ↔
    ∀ ⦃K : SSet.{v}⦄ [FunctorToTypes.Small.{u} K] (c : simplicialRightCone K ⟶ C),
      IsColimitDiagram c → (∀ k : K _⦋0⦌, P (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) →
          P (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  constructor
  · intro h K _ c hc hb
    exact h.mem_apex (Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hb)) c
      (Subcomplex.lift_ι _ _).symm hc
  · intro h K _ p c hp hc
    have hb (k : K _⦋0⦌) : P (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
      rw [hp]
      exact prop_of_map p k
    refine ⟨Subcomplex.lift c (range_rightCone_le hb (h c hc hb)), ?_, Subcomplex.lift_ι _ _⟩
    rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, hp]

/-- Let `P` be stable under finite limits. A limit cone over a finite diagram in the full
subcategory of `P` factors through this full subcategory. For small colimits, this is the
definition of stability in the Book. -/
theorem IsStableUnderFiniteLimits.exists_lift (hP : IsStableUnderFiniteLimits P) {K : SSet.{v}}
    [K.Finite] (p : K ⟶ (fullSubcategory C P : SSet.{v})) (q : simplicialLeftCone K ⟶ C)
    (hqp : simplicialLeftConeDiagram.app K ≫ q = p ≫ (fullSubcategory C P).ι)
    (hq : IsLimitDiagram q) : ∃ r : simplicialLeftCone K ⟶ (fullSubcategory C P : SSet.{v}),
      simplicialLeftConeDiagram.app K ≫ r = p ∧ r ≫ (fullSubcategory C P).ι = q := by
  have hb (k : K _⦋0⦌) : P (HomotopyCategory.mk
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) := by
    rw [hqp]
    exact prop_of_map p k
  refine ⟨Subcomplex.lift q (range_leftCone_le hb (hP q hq hb)), ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, hqp]

/-! ### Inverse images -/

/-- The inverse image of a full subcategory which is stable under small colimits, along a functor
which preserves small colimits, is stable under small colimits. -/
theorem IsStableUnderSmallColimits.comap {P : ObjectProperty D.HomotopyCategory}
    (hP : IsStableUnderSmallColimits.{u} P) {F : C ⟶ D} (hF : PreservesSmallColimits.{u} F) :
    IsStableUnderSmallColimits.{u} (P.inverseImage (mapHomotopyCategory F)) :=
  isStableUnderSmallColimits_iff.2 fun _ _ c hc hb ↦
    isStableUnderSmallColimits_iff.1 hP (c ≫ F) (hF c hc) hb

/-- The inverse image of a full subcategory which is stable under finite limits, along a left exact
functor, is stable under finite limits. -/
theorem IsStableUnderFiniteLimits.comap {P : ObjectProperty D.HomotopyCategory}
    (hP : IsStableUnderFiniteLimits P) {F : C ⟶ D} (hF : IsLeftExact F) :
    IsStableUnderFiniteLimits (P.inverseImage (mapHomotopyCategory F)) :=
  fun _ hK q hq hb ↦ hP (q ≫ F) (hF.isLimitDiagram_postcomp hK hq) hb

/-! ### Pullbacks -/

private theorem horn₂₂_vertex (k : (Λ[2, 2] : SSet.{v}) _⦋0⦌) :
    (∃ x, horn₂₂.ι₀₂.app (op ⦋0⦌) x = k) ∨ ∃ x, horn₂₂.ι₁₂.app (op ⦋0⦌) x = k := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases i
  · exact .inl ⟨stdSimplex.obj₀Equiv.symm 0, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩
  · exact .inr ⟨stdSimplex.obj₀Equiv.symm 0, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩
  · exact .inr ⟨stdSimplex.obj₀Equiv.symm 1, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩

/-- The vertices of the cospan of a square are the corners different from `(0, 0)`. -/
private theorem productSquareCospan_vertex (k : (Λ[2, 2] : SSet.{v}) _⦋0⦌) :
    (∃ i, productSquareCospan.app (op ⦋0⦌) k = squareShapeVertex i 1) ∨
      ∃ i, productSquareCospan.app (op ⦋0⦌) k = squareShapeVertex 1 i := by
  rcases horn₂₂_vertex k with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact .inl ⟨i, ConcreteCategory.congr_hom (congr_app productSquareCospan_first (op ⦋0⦌)) _⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    exact .inr ⟨i, ConcreteCategory.congr_hom (congr_app productSquareCospan_second (op ⦋0⦌)) _⟩

private theorem squareShapeVertex_injective {i j i' j' : Fin 2}
    (h : squareShapeVertex.{v} i j = squareShapeVertex i' j') : i = i' ∧ j = j' :=
  ⟨stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst h),
    stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd h)⟩

/-- A full subcategory which is stable under finite limits is stable under pullbacks: it contains
the corner `(0, 0)` of a pullback square if it contains the other three corners. -/
theorem IsStableUnderFiniteLimits.prop_of_isPullbackSquare (hP : IsStableUnderFiniteLimits P)
    {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (h₁₀ : P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 1 0))))
    (h₀₁ : P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 0 1))))
    (h₁₁ : P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  let i := cospanConeProductIso.{v}
  have hbase (k : (Λ[2, 2] : SSet.{v}) _⦋0⦌) : (simplicialLeftConeDiagram.app Λ[2, 2] ≫
      i.hom).app (op ⦋0⦌) k = productSquareCospan.app (op ⦋0⦌) k :=
    ConcreteCategory.congr_hom (congr_app productSquareCospan_eq (op ⦋0⦌)) k
  have h := hP (K := Λ[2, 2]) (i.hom ≫ s)
    ((DisjointCoproductPullback.isPullbackSquare_iff_isLimitDiagram_cospan s).1 hs)
    fun k ↦ by
      have hk : (simplicialLeftConeDiagram.app Λ[2, 2] ≫ i.hom ≫ s).app (op ⦋0⦌) k =
        s.app (op ⦋0⦌) (productSquareCospan.app (op ⦋0⦌) k) := congrArg (s.app (op ⦋0⦌)) (hbase k)
      rw [hk]
      rcases productSquareCospan_vertex k with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [hj] <;> fin_cases j <;>
        assumption
  suffices hv : i.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) = squareShapeVertex 0 0 from
    hv ▸ h
  -- The cone point is sent to the corner which is not a vertex of the cospan.
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (i.hom.app (op ⦋0⦌))).2
    (squareShapeVertex 0 0)
  rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨k, rfl⟩
  · obtain rfl := vertex_eq_yonedaEquiv_id x
    exact hz
  · have h₀ := (hbase k).symm.trans hz
    rcases productSquareCospan_vertex k with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact absurd (squareShapeVertex_injective (hj.symm.trans h₀)).2 (by decide)
    · exact absurd (squareShapeVertex_injective (hj.symm.trans h₀)).1 (by decide)

/-! ### The inclusion of a stable full subcategory -/

section Inclusion

variable [C.Quasicategory]

omit [C.Quasicategory] in
private theorem exists_limitDiagram_of_admitsFiniteColimits_op (hC : AdmitsFiniteColimits C.op)
    {K : SSet.{v}} [K.Finite] (p : K ⟶ C) : ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

private theorem IsStableUnderFiniteLimits.exists_limitDiagram (hP : IsStableUnderFiniteLimits P)
    (hC : AdmitsFiniteColimits C.op) {K : SSet.{v}} [K.Finite]
    (p : K ⟶ (fullSubcategory C P : SSet.{v})) :
    ∃ r : simplicialLeftCone K ⟶ (fullSubcategory C P : SSet.{v}),
      simplicialLeftConeDiagram.app K ≫ r = p ∧ IsLimitDiagram r ∧
        IsLimitDiagram (r ≫ (fullSubcategory C P).ι) := by
  obtain ⟨q, hqp, hq⟩ :=
    exists_limitDiagram_of_admitsFiniteColimits_op hC (p ≫ (fullSubcategory C P).ι)
  obtain ⟨r, hr, hrq⟩ := hP.exists_lift p q hqp hq
  have h : IsLimitDiagram (r ≫ (fullSubcategory C P).ι) := hrq.symm ▸ hq
  exact ⟨r, hr, isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) r h, h⟩

/-- A full subcategory which is stable under finite limits has finite limits, if the ambient
∞-category has them. (The Book states finite limits as finite colimits in the opposite.) -/
theorem IsStableUnderFiniteLimits.admitsFiniteColimits_op (hP : IsStableUnderFiniteLimits P)
    (hC : AdmitsFiniteColimits C.op) :
    AdmitsFiniteColimits (fullSubcategory C P : SSet.{v}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨r, hr, hlim, -⟩ := hP.exists_limitDiagram hC p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- **Finite limits in a stable full subcategory are computed in the ambient ∞-category.** -/
theorem IsStableUnderFiniteLimits.isLimitDiagram_comp_ι_iff (hP : IsStableUnderFiniteLimits P)
    (hC : AdmitsFiniteColimits C.op) {K : SSet.{v}} [K.Finite]
    (q : simplicialLeftCone K ⟶ (fullSubcategory C P : SSet.{v})) :
    IsLimitDiagram (q ≫ (fullSubcategory C P).ι) ↔ IsLimitDiagram q := by
  refine ⟨isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) q, fun hq ↦ ?_⟩
  obtain ⟨r, hr, hlim, hι⟩ := hP.exists_limitDiagram hC (K := K)
    (simplicialLeftConeDiagram.app K ≫ q)
  exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hlim hι

/-- The inclusion of a full subcategory which is stable under finite limits is left exact. -/
theorem IsStableUnderFiniteLimits.isLeftExact_ι (hP : IsStableUnderFiniteLimits P)
    (hC : AdmitsFiniteColimits C.op) : IsLeftExact (fullSubcategory C P).ι :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams (hP.admitsFiniteColimits_op hC) _).2
    fun _ _ q hq ↦ (hP.isLimitDiagram_comp_ι_iff hC q).2 hq

omit [C.Quasicategory] in
private theorem IsStableUnderSmallColimits.exists_colimitDiagram
    (hP : IsStableUnderSmallColimits.{u} P) (hC : AdmitsSmallColimits.{u} C) {K : SSet.{v}}
    [FunctorToTypes.Small.{u} K] (p : K ⟶ (fullSubcategory C P : SSet.{v})) :
    ∃ r : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}),
      simplicialRightConeDiagram.app K ≫ r = p ∧ IsColimitDiagram r ∧
        IsColimitDiagram (r ≫ (fullSubcategory C P).ι) := by
  obtain ⟨c, hcp, hc⟩ := hC (p ≫ (fullSubcategory C P).ι)
  obtain ⟨r, hr, hrc⟩ := hP p c hcp hc
  have h : IsColimitDiagram (r ≫ (fullSubcategory C P).ι) := hrc.symm ▸ hc
  exact ⟨r, hr, isColimitDiagram_of_fullSubcategory P r h, h⟩

omit [C.Quasicategory] in
/-- A full subcategory which is stable under small colimits has small colimits, if the ambient
∞-category has them. -/
theorem IsStableUnderSmallColimits.admitsSmallColimits (hP : IsStableUnderSmallColimits.{u} P)
    (hC : AdmitsSmallColimits.{u} C) :
    AdmitsSmallColimits.{u} (fullSubcategory C P : SSet.{v}) := fun {_} _ p ↦
  let ⟨r, hr, h, _⟩ := hP.exists_colimitDiagram hC p
  ⟨r, hr, h⟩

/-- **Small colimits in a stable full subcategory are computed in the ambient ∞-category.** -/
theorem IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff
    (hP : IsStableUnderSmallColimits.{u} P) (hC : AdmitsSmallColimits.{u} C) {K : SSet.{v}}
    [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v})) :
    IsColimitDiagram (q ≫ (fullSubcategory C P).ι) ↔ IsColimitDiagram q := by
  refine ⟨isColimitDiagram_of_fullSubcategory P q, fun hq ↦ ?_⟩
  obtain ⟨r, hr, hcol, hι⟩ := hP.exists_colimitDiagram hC (K := K)
    (simplicialRightConeDiagram.app K ≫ q)
  exact isColimitDiagram_comp_of_base_eq _ hr.symm hq hcol hι

/-- The inclusion of a full subcategory which is stable under small colimits preserves small
colimits. -/
theorem IsStableUnderSmallColimits.preservesSmallColimits_ι
    (hP : IsStableUnderSmallColimits.{u} P) (hC : AdmitsSmallColimits.{u} C) :
    PreservesSmallColimits.{u} (fullSubcategory C P).ι :=
  fun {_} _ q hq ↦ (hP.isColimitDiagram_comp_ι_iff hC q).2 hq

end Inclusion

/-! ### Essential images -/

section EssentialImage

variable [C.Quasicategory] [D.Quasicategory]

/-- Two limit cones on the same diagram have equivalent cone points. -/
private theorem nonempty_iso_leftConeVertex {K : SSet.{v}} {q r : simplicialLeftCone K ⟶ C}
    (hq : IsLimitDiagram q) (hr : IsLimitDiagram r)
    (h : simplicialLeftConeDiagram.app K ≫ q = simplicialLeftConeDiagram.app K ≫ r) :
    Nonempty (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  let p := simplicialLeftConeDiagram.app K ≫ r
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let x (c : simplicialLeftCone K ⟶ C) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
      (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩
  have hx (c : simplicialLeftCone K ⟶ C) (hc) :
      (simplicialOvercategoryVertexEquiv p (x c hc)).val = c :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨c, hc⟩)
  have ht (c : simplicialLeftCone K ⟶ C) (hc) (hlim : IsLimitDiagram c) :
      SimplicialMap.IsHFinal (x c hc) := by
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram, hx]
    exact hlim
  have hpt (c : simplicialLeftCone K ⟶ C) (hc) :
      (simplicialOvercategoryProjection p).app (op ⦋0⦌) (x c hc) =
        c.app (op ⦋0⦌) (simplicialLeftConeVertex K) := by
    have h₁ := simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm (x c hc))
    rw [← simplicialOvercategoryVertexEquiv_apply_val, hx] at h₁
    have h₂ := congrArg SSet.yonedaEquiv h₁
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₂
    exact h₂.trans (SSet.yonedaEquiv_comp _ _)
  obtain ⟨tq⟩ := (ht q h hq).isTerminal_homotopyCategory
  obtain ⟨tr⟩ := (ht r rfl hr).isTerminal_homotopyCategory
  have e := (mapHomotopyCategory (simplicialOvercategoryProjection p)).mapIso
    (tq.uniqueUpToIso tr)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hpt q h).symm) ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hpt r rfl))⟩

/-- The essential image of a left exact fully faithful functor is stable under finite limits, if the
source has finite limits. -/
theorem isStableUnderFiniteLimits_essentialImageProperty {F : D ⟶ C}
    (hD : AdmitsFiniteColimits D.op) (hF : IsLeftExact F) (hff : SimplicialMap.IsFullyFaithful F) :
    IsStableUnderFiniteLimits (essentialImageProperty F) := by
  intro K _ q hq hb
  let W : SSet.{v} := essentialImageSubcategory F
  let ι : W ⟶ C := (essentialImageSubcategory F).ι
  have hE : categoricalEquivalences (toEssentialImage F) :=
    categoricalEquivalences_toEssentialImage hff
  have : D.op.Quasicategory := quasicategory_op
  have : W.op.Quasicategory := quasicategory_op
  have hW : AdmitsFiniteColimits W.op := fun K hK p ↦
    AdmitsColimitsIndexedBy.of_categoricalEquivalences (𝒦 := fun K ↦ K.Finite)
      ((SSet.categoricalEquivalences_op_iff _).2 hE) (fun K hK p ↦ @hD K hK p) hK p
  let p : K ⟶ W := Subcomplex.lift _ (range_le_fullSubcategory_of_vertices _ _ hb)
  obtain ⟨r, hr, hlim⟩ := exists_limitDiagram_of_admitsFiniteColimits_op hW p
  -- The inclusion of the essential image is left exact, because `F` is.
  have hrι : IsLimitDiagram (r ≫ ι) := by
    obtain ⟨e, -, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hE
    have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
    let r' : simplicialLeftCone K ⟶ D := r ≫ e
    have h : AreHomotopic (r' ≫ toEssentialImage F) r := h₂.comp_left r
    have h' : AreHomotopic (r' ≫ F) (r ≫ ι) := by
      have := h.comp_right ι
      rwa [Category.assoc, toEssentialImage_ι] at this
    exact (isLimitDiagram_iff_of_areHomotopic h').1 (hF.isLimitDiagram_postcomp ‹_›
      ((isLimitDiagram_comp_iff_of_categoricalEquivalences hE _).1
        ((isLimitDiagram_iff_of_areHomotopic h).2 hlim)))
  obtain ⟨i⟩ := nonempty_iso_leftConeVertex hrι hq
    ((congrArg (· ≫ ι) hr).trans (Subcomplex.lift_ι _ _))
  exact (essentialImageProperty F).prop_of_iso i
    ((mem_fullSubcategory_obj_zero _ _).1 (r.app (op ⦋0⦌) (simplicialLeftConeVertex K)).property)

end EssentialImage

end

end HigherToposTheory
