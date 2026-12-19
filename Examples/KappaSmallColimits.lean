module

-- `LocallyCartesianFibrations` supplies the instance `quasicategory_stdSimplex` for `Δ[0]`.
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.KappaSmallColimits

/-!
Witnesses for the hypotheses of HTT Propositions 4.4.2.6 and 4.4.2.7
(`HigherToposTheory.Chapter4.KappaSmallColimits`).

1. Every cocone in the terminal ∞-category `Δ[0]` is a colimit cocone, so `Δ[0]` admits pushouts
   and `κ`-small coproducts for every cardinal `κ`, and every map into `Δ[0]` preserves both.
2. At `κ = ω` the finite-dimensional case therefore makes `Δ[0]` `ω`-closed.
3. The empty simplicial set admits pushouts, since `Λ[2, 0]` has a vertex, but no `κ`-small
   coproducts for `κ > 0`: the coproduct of the empty family would be an initial object. So the
   coproduct hypothesis does not follow from the pushout hypothesis.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

universe u v

namespace KappaSmallColimitsExamples

/-- Every cocone in `Δ[0]` is a colimit cocone: its undercategory has exactly one simplex in each
degree. -/
private theorem isColimitDiagram_deltaZero {K : SSet.{u}}
    (g : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Δ[0]) : IsColimitDiagram g := by
  have hterm : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
  let p := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ g
  change IsInitial (simplicialUndercategory p) _
  refine isInitial_iff_boundary.2 fun n f _ ↦ ⟨(simplicialUndercategoryHomEquiv p _).symm
    ⟨hterm.from _, hterm.hom_ext _ _⟩, ?_⟩
  exact (simplicialUndercategoryHomEquiv p _).injective (Subtype.ext (hterm.hom_ext _ _))

theorem admitsPushouts_deltaZero : AdmitsPushouts (Δ[0] : SSet.{u}) := fun _ ↦
  ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
    isColimitDiagram_deltaZero _⟩

theorem admitsKappaSmallCoproducts_deltaZero (κ : Cardinal.{v}) :
    AdmitsKappaSmallCoproducts (Δ[0] : SSet.{u}) κ := fun _ _ _ ↦ by
  refine ⟨(simplicialUndercategoryVertexEquiv _).symm
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ?_⟩
  rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact isColimitDiagram_deltaZero _

/-- Every map into `Δ[0]` preserves pushouts and `κ`-small coproducts. -/
theorem preserves_toDeltaZero {C : SSet.{u}} (f : C ⟶ Δ[0]) (κ : Cardinal.{v}) :
    PreservesPushouts f ∧ PreservesKappaSmallCoproducts f κ :=
  ⟨fun _ _ ↦ isColimitDiagram_deltaZero _, fun _ _ _ _ ↦ isColimitDiagram_deltaZero _⟩

/-- The `κ = ω` case of Proposition 4.4.2.6 applies to `Δ[0]`. -/
example : IsKappaClosed (Δ[0] : SSet.{u}) Cardinal.aleph0.{v} :=
  isKappaClosed_aleph0_of_admitsKappaSmallCoproducts admitsPushouts_deltaZero
    (admitsKappaSmallCoproducts_deltaZero _)

/-- The empty simplicial set admits pushouts but no `κ`-small coproducts once `κ > 0`. -/
example (κ : Cardinal.{v}) (hκ : 0 < κ) :
    AdmitsPushouts ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ∧
      ¬ AdmitsKappaSmallCoproducts ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) κ := by
  refine ⟨fun p ↦ ?_, fun h ↦ ?_⟩
  · let v := nerveSpanIsoHorn20.{u}.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ SpanIdx.mid)
    exact False.elim (p.app (op ⦋0⦌) v).property
  · obtain ⟨x, _⟩ := hasInitialObject_of_admitsKappaSmallCoproducts h hκ
    exact x.property

end KappaSmallColimitsExamples
