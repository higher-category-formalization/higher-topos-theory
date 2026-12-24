module

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.SiftedColimitCriterion
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import all HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all Examples.KappaSmallColimits
import all Examples.ProductPreservingPresheaves

/-!
An example for HTT Proposition 5.5.8.15.

Let `X` be a space. Part (1) for the point `Δ⁰` gives a functor `g : P_Σ(Δ⁰) ⟶ 𝒮` which carries the
representable presheaf to `X` and preserves small filtered colimits and geometric realizations. By
part (2) it preserves all small sifted colimits. By part (3) it preserves small colimits only if
the initial object of `Δ⁰`, which is an empty coproduct, goes to an initial object of `𝒮`. For
`X = Δ⁰` this fails, since there is no map from the point to the empty space. So the condition on
finite coproducts in part (3) cannot be dropped.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace SiftedCocompletionExamples

noncomputable section

/-- Every vertex of the terminal simplicial set is initial. -/
theorem isInitial_of_isTerminal {X : SSet.{u}} (hX : Limits.IsTerminal X) (x : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial X x :=
  LeanFormalizations.Quasicategories.isInitial_iff_boundary.2
    fun _ _ _ ↦ ⟨hX.from _, hX.hom_ext _ _⟩

/-- The one-point space is not an initial object of the ∞-category of spaces. -/
theorem not_isInitial_onePointSpace :
    ¬ LeanFormalizations.Quasicategories.IsInitial spaces.{u} (spaces.ofKan onePointSpace) :=
  fun h ↦ by
    obtain ⟨e, h₁, h₀⟩ := h.exists_hom (spaces.ofKan (discreteKan PEmpty.{u + 1}))
    obtain ⟨x⟩ := (nonempty_edge_onePointSpace_iff _).1 ⟨SSet.Edge.mk e h₁ h₀⟩
    exact x.elim

/-- There is a functor on `P_Σ(Δ⁰)` which preserves small sifted colimits, but not all small
colimits. -/
theorem exists_preservesSmallSiftedColimits_not_preservesSmallColimits :
    ∃ g : (productPreservingPresheaves (Δ[0] : SSet.{u}) : SSet.{u + 1}) ⟶ spaces.{u},
      PreservesColimitsIndexedBy smallSiftedShapes.{u} g ∧
        ¬ PreservesColimitsIndexedBy smallShapes.{u, u + 1} g := by
  have hC := KappaSmallColimitsExamples.admitsKappaSmallCoproducts_deltaZero Cardinal.aleph0.{u}
  have hD : AdmitsColimitsIndexedBy filteredOrRealizationShapes.{u} spaces.{u} := fun K hK d ↦
    let := (filteredOrRealizationShapes_le K hK).1
    exists_colimitDiagram_spaces d
  let U := (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})
  let g₀ : U ⟶ spaces.{u} := SSet.const (spaces.ofKan onePointSpace)
  let : (productPreservingPresheaves (Δ[0] : SSet.{u}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨g, hg, hgg⟩ := (isFreeCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le).exists_extension hD (g := g₀) (fun _ _ h ↦ h.elim)
  refine ⟨g, preservesSmallSiftedColimits_of_filtered_of_realization hC hg, fun h ↦ ?_⟩
  have hU : Limits.IsTerminal U := stdSimplex.isTerminalObj₀.isTerminalObj SSet.uliftFunctor
  let q : simplicialJoin (nerve (Discrete PEmpty.{u + 2})) (Δ[0] : SSet.{u + 1}) ⟶ U := hU.from _
  have hq : IsCoproductDiagram q :=
    (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty _).2
      (isInitial_of_isTerminal hU _)
  have h₁ := (preservesSmallColimits_iff_preservesFiniteCoproducts hC hg).1 h _ q hq
  have h₂ := (isColimitDiagram_comp_iff_of_areHomotopic hgg q).1 h₁
  have h₃ := (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty _).1 h₂
  have h₄ : SSet.yonedaEquiv ((simplicialJoinInr (nerve (Discrete PEmpty.{u + 2})) Δ[0] ≫ q) ≫
      (SSet.const (spaces.ofKan onePointSpace) : U ⟶ spaces.{u})) = spaces.ofKan onePointSpace := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  exact not_isInitial_onePointSpace (h₄ ▸ h₃)

end

end SiftedCocompletionExamples
