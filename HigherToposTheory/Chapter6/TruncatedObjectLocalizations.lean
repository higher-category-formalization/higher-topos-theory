module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Left exact localizations and truncated objects

Let `P` be an ∞-category with finite limits, and let `L : P ⟶ Y` be a left exact functor with a
fully faithful right adjoint `R`. Both functors are left exact, so they preserve `k`-truncated
objects ([HTT Proposition 5.5.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514)).
Hence they restrict to an adjunction
```
  τ≤k P ---τ≤k L--> τ≤k Y
    |                 |
    P -------L------> Y
```
and we show that `τ≤k L` is again a left exact localization. If `L ≫ R` preserves `κ`-filtered
colimits and `k`-truncated objects of `P` are closed under them, then `τ≤k L ≫ τ≤k R` preserves
`κ`-filtered colimits as well. This is the implication (2) ⇒ (3) in
[HTT Theorem 6.4.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658), before it is
specialized to presheaves.

## Main results

- `truncatedObjectsMap`: the restriction `τ≤k C ⟶ τ≤k D` of a functor preserving `k`-truncated
  objects.
- `IsLeftExact.restrict_truncatedObjects`: it is left exact if the functor is left
  exact and `C` has finite limits.
- `isTruncatedObject_truncatedObjects_iff`: an object of `τ≤k C` is `l`-truncated there if and
  only if it is `l`-truncated in `C`. Finite limits in `C` are used, because the definition
  tests an object of `τ≤k C` only on maps from `k`-truncated objects.
- `truncatedObjectsTruncatedIso`: hence, for `l ≤ k`, `τ≤l (τ≤k C) ≅ τ≤l C`.
- `TruncatedClosedUnderFilteredColimits`: closure of `k`-truncated objects under filtered colimits.
- `IsKappaContinuousOfSize.restrict_truncatedObjects`: the continuity statement.
- `IsQuasicategoryLeftAdjoint.restrict_truncatedObjects`: the statement about localizations.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{v}}

/-- A vertex of `τ≤k C` is a `k`-truncated object of `C`. -/
theorem isTruncatedObject_val {k : ℤ} (x : (truncatedObjects k C : SSet.{v}) _⦋0⦌) :
    IsTruncatedObject k x.val :=
  (mem_fullSubcategory_obj_zero _ _).1 x.property

/-- **The restriction of a functor to `k`-truncated objects**, for a functor which preserves
them. -/
def truncatedObjectsMap (F : C ⟶ D) (k : ℤ)
    (hF : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (F.app (op ⦋0⦌) x)) :
    (truncatedObjects k C : SSet.{v}) ⟶ (truncatedObjects k D : SSet.{v}) :=
  Subcomplex.lift ((truncatedObjects k C).ι ≫ F)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ hF _ (isTruncatedObject_val x))

@[reassoc (attr := simp)]
theorem truncatedObjectsMap_ι (F : C ⟶ D) (k : ℤ)
    (hF : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (F.app (op ⦋0⦌) x)) :
    truncatedObjectsMap F k hF ≫ (truncatedObjects k D).ι = (truncatedObjects k C).ι ≫ F :=
  Subcomplex.lift_ι _ _

/-- An isomorphism `C ≅ D` of ∞-categories restricts to an isomorphism `τ≤k C ≅ τ≤k D`. -/
def truncatedObjectsIsoOfIso [C.Quasicategory] [D.Quasicategory] (e : C ≅ D)
    (k : ℤ) : (truncatedObjects k C).toSSet ≅ (truncatedObjects k D).toSSet where
  hom := truncatedObjectsMap e.hom k fun x hx ↦
    (isTruncatedObject_iff_of_categoricalEquivalence (categoricalEquivalences.of_isIso _) x).2 hx
  inv := truncatedObjectsMap e.inv k fun x hx ↦
    (isTruncatedObject_iff_of_categoricalEquivalence (categoricalEquivalences.of_isIso _) x).2 hx
  hom_inv_id := by
    apply (cancel_mono (truncatedObjects k C).ι).1
    simp
  inv_hom_id := by
    apply (cancel_mono (truncatedObjects k D).ι).1
    simp

/-! ### Finite limits -/

/-- A finite diagram of `k`-truncated objects has a limit cone in `τ≤k C` which is also a limit cone
in `C`. -/
theorem exists_isLimitDiagram_truncatedObjects [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (k : ℤ) {K : SSet.{v}} [K.Finite] (p : K ⟶ (truncatedObjects k C : SSet.{v})) :
    ∃ r : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ (truncatedObjects k C : SSet.{v}),
      simplicialJoinInr Δ[0] K ≫ r = p ∧ IsLimitDiagram r ∧
        IsLimitDiagram (r ≫ (truncatedObjects k C).ι) := by
  let i := (truncatedObjects k C).ι
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K (p ≫ i)
  let q := (simplicialOvercategoryVertexEquiv (p ≫ i) c).val
  have hb : simplicialJoinInr Δ[0] K ≫ q = p ≫ i :=
    (simplicialOvercategoryVertexEquiv (p ≫ i) c).property
  have hq : IsLimitDiagram q := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) c).1 hc
  have hr := hq.range_le_truncatedObjects (k := k) fun v ↦ by
    rw [hb]
    exact isTruncatedObject_val (p.app (op ⦋0⦌) v)
  have hq' : IsLimitDiagram (Subcomplex.lift q hr ≫ i) := by rwa [Subcomplex.lift_ι]
  refine ⟨Subcomplex.lift q hr, ?_, hq'.isLimitDiagram_truncatedObjects, hq'⟩
  apply (cancel_mono i).1
  rw [Category.assoc, Subcomplex.lift_ι, hb]

/-- The inclusion `τ≤k C ⟶ C` preserves finite limit cones. -/
theorem IsLimitDiagram.comp_truncatedObjects_ι [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {k : ℤ} {K : SSet.{v}} [K.Finite]
    {q : simplicialJoin (Δ[0] : SSet.{v}) K ⟶ (truncatedObjects k C : SSet.{v})}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ (truncatedObjects k C).ι) := by
  let : (truncatedObjects k C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨r, hr, hrlim, hrC⟩ :=
    exists_isLimitDiagram_truncatedObjects hC k (simplicialJoinInr Δ[0] K ≫ q)
  exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hrlim hrC

/-- If `C` has finite limits, then so does `τ≤k C`. -/
theorem admitsFiniteColimits_op_truncatedObjects [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (k : ℤ) :
    AdmitsFiniteColimits (truncatedObjects k C : SSet.{v}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨r, hr, hrlim, -⟩ := exists_isLimitDiagram_truncatedObjects hC k p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- The inclusion `τ≤k C ⟶ C` is left exact. -/
theorem isLeftExact_truncatedObjects_ι [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) (k : ℤ) :
    IsLeftExact (truncatedObjects k C).ι := by
  let : (truncatedObjects k C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_truncatedObjects hC k) _).2
      fun _ _ _ hq ↦ hq.comp_truncatedObjects_ι hC

/-- **Restriction to `k`-truncated objects preserves left exactness.** -/
theorem IsLeftExact.restrict_truncatedObjects [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : IsLeftExact F) (hC : AdmitsFiniteColimits C.op) (k : ℤ)
    (h : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (F.app (op ⦋0⦌) x)) :
    IsLeftExact (truncatedObjectsMap F k h) := by
  let : (truncatedObjects k C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k D : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_truncatedObjects hC k) _).2 fun K _ q hq ↦ ?_
  apply IsLimitDiagram.isLimitDiagram_truncatedObjects
  rw [Category.assoc, truncatedObjectsMap_ι, ← Category.assoc]
  exact hF.isLimitDiagram_postcomp inferInstance (hq.comp_truncatedObjects_ι hC)

/-! ### Iterated truncation -/

/-- **Truncatedness is intrinsic to `τ≤k C`.** Let `C` have finite limits. An object of `τ≤k C` is
`l`-truncated in `τ≤k C` if and only if it is `l`-truncated in `C`. -/
theorem isTruncatedObject_truncatedObjects_iff [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {k l : ℤ} (x : (truncatedObjects k C : SSet.{v}) _⦋0⦌) :
    IsTruncatedObject l x ↔ IsTruncatedObject l x.val := by
  let : (truncatedObjects k C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨fun h ↦ (isLeftExact_truncatedObjects_ι hC k).isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (admitsFiniteColimits_op_truncatedObjects hC k) K p) l h, .of_fullSubcategory⟩

/-- For `l ≤ k`, the subcategory `τ≤l C` is contained in `τ≤k C`. -/
theorem truncatedObjects_mono [C.Quasicategory] {k l : ℤ} (h : l ≤ k) :
    truncatedObjects l C ≤ truncatedObjects k C :=
  fun _ _ hx v ↦ IsTruncatedObject.mono h (hx v)

private theorem range_truncatedObjects_ι_comp_ι_le [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (k l : ℤ) :
    Subcomplex.range ((truncatedObjects l (truncatedObjects k C : SSet.{v})).ι ≫
      (truncatedObjects k C).ι) ≤ truncatedObjects l C :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦
    (isTruncatedObject_truncatedObjects_iff hC x.val).1 (isTruncatedObject_val x)

private def truncatedIsoHom [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) (k l : ℤ) :
    (truncatedObjects l (truncatedObjects k C : SSet.{v}) : SSet.{v}) ⟶
      (truncatedObjects l C : SSet.{v}) :=
  Subcomplex.lift _ (range_truncatedObjects_ι_comp_ι_le hC k l)

private def truncatedIsoInv [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) {k l : ℤ}
    (h : l ≤ k) : (truncatedObjects l C : SSet.{v}) ⟶
      (truncatedObjects l (truncatedObjects k C : SSet.{v}) : SSet.{v}) :=
  let j : (truncatedObjects l C : SSet.{v}) ⟶ (truncatedObjects k C : SSet.{v}) :=
    Subcomplex.homOfLE (truncatedObjects_mono h)
  Subcomplex.lift j (range_le_fullSubcategory_of_vertices _ j fun x ↦
    (isTruncatedObject_truncatedObjects_iff hC (j.app (op ⦋0⦌) x)).2 (isTruncatedObject_val x))

/-- **Truncations compose.** If `C` has finite limits and `l ≤ k`, then `τ≤l (τ≤k C) ≅ τ≤l C`. -/
def truncatedObjectsTruncatedIso [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {k l : ℤ} (h : l ≤ k) :
    (truncatedObjects l (truncatedObjects k C : SSet.{v}) : SSet.{v}) ≅
      (truncatedObjects l C : SSet.{v}) where
  hom := truncatedIsoHom hC k l
  inv := truncatedIsoInv hC h
  hom_inv_id := rfl
  inv_hom_id := rfl

@[reassoc (attr := simp)]
theorem truncatedObjectsTruncatedIso_hom_ι [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {k l : ℤ} (h : l ≤ k) :
    (truncatedObjectsTruncatedIso hC h).hom ≫ (truncatedObjects l C).ι =
      (truncatedObjects l (truncatedObjects k C : SSet.{v})).ι ≫ (truncatedObjects k C).ι :=
  Subcomplex.lift_ι _ (range_truncatedObjects_ι_comp_ι_le hC k l)

/-! ### Filtered colimits -/

/-- The `k`-truncated objects of `C` are closed under `u`-small `κ`-filtered colimits. -/
@[expose] def TruncatedClosedUnderFilteredColimits (C : SSet.{v}) (k : ℤ) (κ : Cardinal.{u}) :
    Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
    ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q →
      (∀ x : K _⦋0⦌, IsTruncatedObject k ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) →
        IsTruncatedObject k (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q))

section FilteredColimits

variable {k : ℤ} {κ : Cardinal.{u}}

/-- A `κ`-filtered diagram of `k`-truncated objects which has a colimit in `C` has a colimit cone in
`τ≤k C` which is also a colimit cone in `C`. -/
theorem TruncatedClosedUnderFilteredColimits.exists_isColimitDiagram
    (h : TruncatedClosedUnderFilteredColimits.{u} C k κ) {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K κ) (p : K ⟶ (truncatedObjects k C : SSet.{v}))
    (hp : ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c =
      p ≫ (truncatedObjects k C).ι ∧ IsColimitDiagram c) :
    ∃ r : simplicialRightCone K ⟶ (truncatedObjects k C : SSet.{v}),
      simplicialRightConeDiagram.app K ≫ r = p ∧ IsColimitDiagram r ∧
        IsColimitDiagram (r ≫ (truncatedObjects k C).ι) := by
  let i := (truncatedObjects k C).ι
  obtain ⟨c, hc, hcolim⟩ := hp
  have hbase (x : K _⦋0⦌) :
      IsTruncatedObject k ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x) := by
    rw [hc]
    exact isTruncatedObject_val (p.app (op ⦋0⦌) x)
  have hrange : Subcomplex.range c ≤ truncatedObjects k C := by
    apply simplicialJoin_range_le_fullSubcategory
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact h hK c hcolim hbase
  have hr : IsColimitDiagram (Subcomplex.lift c hrange ≫ i) :=
    (congrArg IsColimitDiagram (Subcomplex.lift_ι c hrange)).mpr hcolim
  refine ⟨Subcomplex.lift c hrange, ?_, isColimitDiagram_of_fullSubcategory _ _ hr, hr⟩
  apply (cancel_mono i).1
  rw [Category.assoc, Subcomplex.lift_ι, hc]

/-- If `k`-truncated objects are closed under `κ`-filtered colimits, then the inclusion `τ≤k C ⟶ C`
preserves those colimits which exist in `C`. -/
theorem TruncatedClosedUnderFilteredColimits.isColimitDiagram_comp_ι [C.Quasicategory]
    (h : TruncatedClosedUnderFilteredColimits.{u} C k κ) {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K κ) (q : simplicialRightCone K ⟶ (truncatedObjects k C : SSet.{v}))
    (hq : IsColimitDiagram q)
    (hp : ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c =
      (simplicialRightConeDiagram.app K ≫ q) ≫ (truncatedObjects k C).ι ∧ IsColimitDiagram c) :
    IsColimitDiagram (q ≫ (truncatedObjects k C).ι) := by
  let : (truncatedObjects k C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨r, hr, hrcolim, hrC⟩ := h.exists_isColimitDiagram hK _ hp
  exact isColimitDiagram_comp_of_base_eq _ hr.symm hq hrcolim hrC

/-- **Continuity of the restriction to `k`-truncated objects.** Let `F : C ⟶ D` preserve
`κ`-filtered colimits and `k`-truncated objects, and let the `k`-truncated objects of `C` be closed
under `κ`-filtered colimits. Then `τ≤k C ⟶ τ≤k D` preserves `κ`-filtered colimits. -/
theorem IsKappaContinuousOfSize.restrict_truncatedObjects {F : C ⟶ D}
    (hF : IsKappaContinuousOfSize.{u} F κ) (h : TruncatedClosedUnderFilteredColimits.{u} C k κ)
    (hk : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (F.app (op ⦋0⦌) x)) :
    IsKappaContinuousOfSize.{u} (truncatedObjectsMap F k hk) κ := by
  let : C.Quasicategory := hF.sourceQuasicategory
  let : D.Quasicategory := hF.targetQuasicategory
  refine ⟨fullSubcategory_quasicategory _, fullSubcategory_quasicategory _, hF.isRegular,
    fun hK p ↦ ?_, fun hK c hc ↦ ?_⟩
  · obtain ⟨r, hr, hrcolim, -⟩ := h.exists_isColimitDiagram hK p (hF.exists_colimit hK _)
    exact ⟨r, hr, hrcolim⟩
  · apply isColimitDiagram_of_fullSubcategory
    have h' := hF.preserves_colimit hK _
      (h.isColimitDiagram_comp_ι hK c hc (hF.exists_colimit hK _))
    refine (congrArg IsColimitDiagram ?_).mp h'
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (truncatedObjectsMap_ι F k hk).symm).trans
      (Category.assoc _ _ _).symm)

/-- For `l ≤ k`, closure under `κ`-filtered colimits of the `l`-truncated and the `k`-truncated
objects of `C` implies closure of the `l`-truncated objects of `τ≤k C`. -/
theorem TruncatedClosedUnderFilteredColimits.restrict_truncatedObjects [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {l : ℤ} (h : TruncatedClosedUnderFilteredColimits.{u} C k κ)
    (hl : TruncatedClosedUnderFilteredColimits.{u} C l κ)
    (hcolim : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ p : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
        simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c) :
    TruncatedClosedUnderFilteredColimits.{u} (truncatedObjects k C : SSet.{v}) l κ := by
  intro K _ hK q hq hx
  refine (isTruncatedObject_truncatedObjects_iff hC _).2 ?_
  have h' := hl hK (q ≫ (truncatedObjects k C).ι) (h.isColimitDiagram_comp_ι hK q hq (hcolim hK _))
    fun x ↦ (isTruncatedObject_truncatedObjects_iff hC _).1 (hx x)
  have e : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q ≫ (truncatedObjects k C).ι) =
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)).val :=
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)
  exact e ▸ h'

end FilteredColimits

/-! ### Localizations -/

/-- **Truncated objects in a left exact localization.** Let `L : C ⟶ D` be left exact, with a fully
faithful right adjoint `R`, and let `C` have finite limits. Then `L` and `R` preserve `k`-truncated
objects, and the restriction of `L` to `τ≤k C ⟶ τ≤k D` is left exact and has the restriction of `R`
as a fully faithful right adjoint. -/
theorem IsQuasicategoryLeftAdjoint.restrict_truncatedObjects {L : C ⟶ D} {R : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) (k : ℤ) :
    ∃ (hLk : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (L.app (op ⦋0⦌) x))
      (hRk : ∀ y : D _⦋0⦌, IsTruncatedObject k y → IsTruncatedObject k (R.app (op ⦋0⦌) y)),
      IsQuasicategoryLeftAdjoint (truncatedObjectsMap L k hLk) (truncatedObjectsMap R k hRk) ∧
        SimplicialMap.IsFullyFaithful (truncatedObjectsMap R k hRk) ∧
          IsLeftExact (truncatedObjectsMap L k hLk) := by
  let : C.Quasicategory := hL.1
  let : D.Quasicategory := hL.2.1
  have hRex : IsLeftExact R := (isLeftExact_iff_preservesFiniteLimitDiagrams hD R).2
    fun _ _ q hq ↦ adj.isLimitDiagram_comp q hq
  have hLk (x : C _⦋0⦌) (hx : IsTruncatedObject k x) := hL.isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p) k hx
  have hRk (y : D _⦋0⦌) (hy : IsTruncatedObject k y) := hRex.isTruncatedObject_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hD K p) k hy
  let : (truncatedObjects k C : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k D : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨hLk, hRk, adj.restrict_fullSubcategories (truncatedObjectsMap_ι _ _ _)
    (truncatedObjectsMap_ι _ _ _),
    isFullyFaithful_restrict_fullSubcategories hR (truncatedObjectsMap_ι _ _ _),
    hL.restrict_truncatedObjects hC k hLk⟩

end

end HigherToposTheory
