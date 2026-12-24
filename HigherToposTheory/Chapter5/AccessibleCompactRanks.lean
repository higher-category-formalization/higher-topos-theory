module

public import HigherToposTheory.Chapter5.CompactObjectRetracts
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
public import HigherToposTheory.Chapter6.ZeroToposClassification

import HigherToposTheory.Chapter5.CompactSmallColimits
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Compactness ranks in accessible quasicategories

Every object of a `κ₀`-accessible quasicategory is `τ`-compact for some regular cardinal
`τ ≥ κ₀` (`exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory`), and any small family
of objects is simultaneously `κ`-compact at a single regular cardinal `κ ≥ κ₀`
(`exists_forall_isKappaCompactObject_of_small`). Each object is a small `κ₀`-filtered colimit of
`κ₀`-compact generators; enlarging the cardinal past the size of the indexing diagram makes that
colimit `τ`-small, so its apex is `τ`-compact by
[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(`IsColimitDiagram.isKappaCompactObject_of_vertexwise`).

The module also records monotonicity of small `κ`-continuity in the regular cardinal, together
with identities and composites of small `κ`-continuous functors.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Monotonicity in the regular cardinal -/

/-- The same small `κ`-filtered colimit cones witness `τ`-filtered colimits at
every larger regular cardinal `τ ≥ κ`. -/
private theorem HasSmallKappaFilteredColimits.of_le {C : SSet.{u}} {κ τ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    HasSmallKappaFilteredColimits.{u, v, w} C τ where
  quasicategory := hC.quasicategory
  isRegular := hτ
  exists_colimit hK p := hC.exists_colimit (hK.of_le hC.isRegular h) p

/-- A small `κ`-continuous functor is small `τ`-continuous for every regular `τ ≥ κ`. -/
theorem IsSmallKappaContinuous.of_le_anyShape {C D : SSet.{u}} {G : D ⟶ C} {κ τ : Cardinal.{v}}
    (hG : IsSmallKappaContinuous.{u, v, w} G κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsSmallKappaContinuous.{u, v, w} G τ where
  domain := hG.domain.of_le hτ h
  codomain := hG.codomain
  preserves_colimit hK c hc := hG.preserves_colimit (hK.of_le hG.domain.isRegular h) c hc

/-- The identity functor on a quasicategory with small `κ`-filtered colimits is
small `κ`-continuous. -/
theorem IsSmallKappaContinuous.id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (𝟙 C) κ where
  domain := hC
  codomain := hC.quasicategory
  preserves_colimit {K} _ _ c h :=
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr h

/-- Small `κ`-continuous functors compose. -/
theorem IsSmallKappaContinuous.comp_anyShape {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ)
    (hG : IsSmallKappaContinuous.{u, v, w} G κ) :
    IsSmallKappaContinuous.{u, v, w} (F ≫ G) κ where
  domain := hF.domain
  codomain := hG.codomain
  preserves_colimit {K} _ hK c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
      (hG.preserves_colimit hK _ (hF.preserves_colimit hK c hc))

/-- Every `κ`-compact object is `τ`-compact for every regular `τ ≥ κ`. -/
private theorem IsKappaCompactObject.of_le {C : SSet.{u}} {κ τ : Cardinal.{v}} {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} κ x) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsKappaCompactObject.{u, v, w} τ x :=
  ⟨hx.1.of_le hτ h, fun hK c hc ↦ hx.2 (hK.of_le hx.1.isRegular h) c hc⟩

/-- An object isomorphic in the homotopy category to a `κ`-compact object is `κ`-compact. -/
private theorem IsKappaCompactObject.of_iso {C : SSet.{u}} {κ : Cardinal.{v}} {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hy : IsKappaCompactObject.{u, v, w} κ y) :
    IsKappaCompactObject.{u, v, w} κ x :=
  hy.of_retract (Retract.ofIso e)

/-- The nondegenerate simplices of a degreewise `w`-small simplicial set form a `w`-small type. -/
theorem small_nondegenerate_of_small {K : SSet.{u}} [FunctorToTypes.Small.{w} K] :
    Small.{w} K.N := by
  have hinj : Function.Injective (fun x : K.N ↦ (⟨x.dim, x.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) := by
    intro x y h
    obtain ⟨dx, ⟨ax, hx⟩, rfl⟩ := SSet.N.mk_surjective x
    obtain ⟨dy, ⟨ay, hy⟩, rfl⟩ := SSet.N.mk_surjective y
    have hd : dx = dy := congrArg Sigma.fst h
    subst hd
    have hs : ax = ay := eq_of_heq (Sigma.mk.inj h).2
    subst hs
    rfl
  exact small_of_injective hinj

/-! ### Limits of equivalences in spaces -/


/-! ### Every object in an accessible quasicategory is τ-compact for some regular τ -/

/-- In a `κ₀`-accessible quasicategory, every vertex is `τ`-compact for some regular
cardinal `τ ≥ κ₀`. -/
theorem exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory
    {X : SSet.{u}} {κ₀ : Cardinal.{w}}
    (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀) (x : X _⦋0⦌) :
    ∃ τ : Cardinal.{w}, κ₀ ≤ τ ∧ τ.IsRegular ∧ IsKappaCompactObject.{u, w, w} τ x := by
  obtain ⟨hCol, B, _, _, f, -, hCompact, hGen⟩ := hAcc
  obtain ⟨K, hSmallK, hFiltK, d, c, hbase, hc, ⟨e⟩⟩ := hGen x
  let : FunctorToTypes.Small.{w} K := hSmallK
  have : Small.{w} K.N := small_nondegenerate_of_small
  let τ : Cardinal.{w} := Order.succ (max κ₀ (Cardinal.mk (Shrink.{w} K.N)))
  have hτ_reg : τ.IsRegular :=
    Cardinal.isRegular_succ (hCol.isRegular.aleph0_le.trans (le_max_left _ _))
  have hκ₀_le : κ₀ ≤ τ := (le_max_left _ _).trans (Order.le_succ _)
  have hK_lt : HasCardinalLT K.N τ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{w} K.N) τ, hasCardinalLT_iff_cardinal_mk_lt]
    exact (le_max_right κ₀ _).trans_lt (Order.lt_succ _)
  have hCompApex : IsKappaCompactObject.{u, w, w} τ
      (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
    refine IsColimitDiagram.isKappaCompactObject_of_vertexwise (hCol.of_le hτ_reg hκ₀_le) hK_lt hc
      fun k ↦ ?_
    rw [hbase]
    exact (hCompact (d.app (op ⦋0⦌) k)).of_le hτ_reg hκ₀_le
  have hApexEq : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) =
      c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  exact ⟨τ, hκ₀_le, hτ_reg,
    hCompApex.of_iso (e.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hApexEq.symm))⟩

/-- In a `κ₀`-accessible quasicategory, every `w`-small family of vertices is
simultaneously `κ`-compact at a single regular cardinal `κ ≥ κ₀`. -/
theorem exists_forall_isKappaCompactObject_of_small
    {X : SSet.{u}} {κ₀ : Cardinal.{w}}
    (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀)
    {ι : Type*} [Small.{w} ι] (x : ι → X _⦋0⦌) :
    ∃ κ : Cardinal.{w}, κ₀ ≤ κ ∧ κ.IsRegular ∧
      ∀ i : ι, IsKappaCompactObject.{u, w, w} κ (x i) := by
  have hEach (i : Shrink.{w} ι) :=
    exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory hAcc (x ((equivShrink ι).symm i))
  choose τ hle hreg hcomp using hEach
  let κ : Cardinal.{w} := Order.succ (max κ₀ (⨆ i, τ i))
  have hκ_reg : κ.IsRegular :=
    Cardinal.isRegular_succ (hAcc.1.isRegular.aleph0_le.trans (le_max_left _ _))
  have hκ₀_le : κ₀ ≤ κ := (le_max_left _ _).trans (Order.le_succ _)
  refine ⟨κ, hκ₀_le, hκ_reg, fun i ↦ ?_⟩
  let j := equivShrink ι i
  have hτ_le : τ j ≤ κ :=
    ((le_ciSup Cardinal.bddAbove_of_small j).trans (le_max_right _ _)).trans
      (Order.le_succ _)
  have hx := (hcomp j).of_le hκ_reg hτ_le
  simpa only [j, Equiv.symm_apply_apply] using hx

end

end HigherToposTheory
