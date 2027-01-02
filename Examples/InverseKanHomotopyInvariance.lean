module

import HigherToposTheory.Chapter1.InverseKanHomotopyInvariance
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.Data.Nat.Cast.WithTop

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.InverseLimitMatching
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

-- The largest index has all finite indices as strict predecessors.
private abbrev J := WithTop ℕ
private abbrev Y : SSet.{0} := coherentIso
private abbrev O : SSet.{0} := Δ[0]
private abbrev F : Jᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj Y
private abbrev G : Jᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj O
private abbrev collapse : Y ⟶ O := stdSimplex.isTerminalObj₀.from _
private def η : F ⟶ G where
  app _ := collapse
  naturality _ _ _ := by simp

private theorem Y_kan : Y.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private theorem collapse_inverse : HasSimplicialHomotopyInverse collapse := by
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀.{0}
  have he : collapse = terminal.from Y ≫ e.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he]
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms SSet.{0}).rlp.comp_mem _ _ coherentIso.rlp_terminal_from
      ((monomorphisms SSet.{0}).rlp.of_isIso e.hom))

set_option backward.isDefEq.respectTransparency false in
/-- The actual matching object of a constant Kan diagram over this order is
terminal at zero, and its matching map is an isomorphism at every positive index,
including infinity. -/
private theorem constant_matching_fibration (X : SSet.{0}) [X.KanComplex] (j : J) :
    Fibration (matchingMap ((Functor.const Jᵒᵖ).obj X) j) := by
  let D := (Functor.const Jᵒᵖ).obj X
  refine fibration_matchingMap_of_cases D j ?_ (fun _ ↦ (show X.KanComplex from inferInstance)) ?_
  · intro hj
    have hne : j ≠ ⊥ := by
      intro e
      subst j
      exact hj.not_isMin (fun _ _ ↦ bot_le)
    let k₀ : Set.Iio j := ⟨⊥, bot_lt_iff_ne_bot.mpr hne⟩
    let r : matchingObject D j ⟶ X := limit.π (restrict D (Set.Iio j)) (op k₀)
    have h₀ : matchingMap D j ≫ r = 𝟙 _ := by
      change matchingMap D j ≫ limit.π (restrict D (Set.Iio j)) (op k₀) = _
      rw [matchingMap_π]
      rfl
    have h₁ : r ≫ matchingMap D j = 𝟙 _ := by
      apply limit.hom_ext
      intro k
      rw [Category.assoc, matchingMap_π, Category.id_comp]
      change r ≫ 𝟙 X = limit.π (restrict D (Set.Iio j)) k
      rw [Category.comp_id]
      let m : k ⟶ op k₀ := (homOfLE (show k₀ ≤ k.unop from (show (⊥ : J) ≤ k.unop.val from bot_le))).op
      have he := limit.w (restrict D (Set.Iio j)) m
      change limit.π (restrict D (Set.Iio j)) k ≫ 𝟙 X = r at he
      exact ((Category.comp_id (limit.π (restrict D (Set.Iio j)) k)).symm.trans he).symm
    exact ⟨⟨r, h₀, h₁⟩⟩
  · intro _ _
    change Fibration (𝟙 X)
    infer_instance

private theorem F_kan (j : J) : (F.obj (op j)).KanComplex := Y_kan
private theorem G_kan (j : J) : (G.obj (op j)).KanComplex := kanComplex_standardPoint
private theorem F_matching (j : J) : Fibration (matchingMap F j) := by
  let := Y_kan
  exact constant_matching_fibration Y j
private theorem G_matching (j : J) : Fibration (matchingMap G j) := by
  let := kanComplex_standardPoint.{0}
  exact constant_matching_fibration O j
private theorem η_inverse (j : J) : HasSimplicialHomotopyInverse (η.app (op j)) := collapse_inverse

-- The components collapse two distinct original vertices to the same vertex.
example : ∃ x y : (F.obj (op (⊤ : J))) _⦋0⦌,
    x ≠ y ∧ (η.app (op ⊤)).app _ x = (η.app (op ⊤)).app _ y := by
  refine ⟨coherentIso.x₀, coherentIso.x₁, coherentIso_x₀_ne_x₁, ?_⟩
  change collapse.app _ coherentIso.x₀ = collapse.app _ coherentIso.x₁
  apply stdSimplex.obj₀Equiv.injective
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

-- The actual matching object at infinity is an inverse limit over all finite stages.
example : HasSimplicialHomotopyInverse (limMap (restrictMap η (Set.Iio (⊤ : J)))) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams η F_kan G_kan F_matching G_matching η_inverse
    (IsLowerSet.Iio _)

-- The actual full diagram, including its limit index, and the empty diagram both work.
example : HasSimplicialHomotopyInverse (limMap (restrictMap η (Set.univ : Set J))) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams η F_kan G_kan F_matching G_matching η_inverse
    isLowerSet_univ

example : (limit (restrict F (∅ : Set J))).KanComplex :=
  kanComplex_limit_of_matchingFibrations F isLowerSet_empty (fun _ h ↦ h.elim)
