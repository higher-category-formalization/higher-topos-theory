import HigherToposTheory

/-! Root-import regressions for HTT Definition 1.2.8.1 and Proposition 1.2.8.3. -/

open CategoryTheory Limits MonoidalCategory HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

noncomputable section

section
open scoped LeanFormalizations.Quasicategories.SimplicialJoinMonoidal

example : 𝟙_ SSet.{u} = (⊥_ SSet.{u}) := rfl

example {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) = simplicialJoinBifunctor.map (f ×ₘ g) := rfl

example (X Y : SSet.{u}) :
    (α_ X (⊥_ SSet.{u}) Y).hom ≫ simplicialJoinBifunctor.map
        (𝟙 X ×ₘ (simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Y).inv) =
      simplicialJoinBifunctor.map
        ((simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial X).inv ×ₘ 𝟙 Y) := by
  rw [← simplicialJoin_leftUnitor, ← simplicialJoin_rightUnitor]
  exact MonoidalCategory.triangle X Y

end

-- The opt-in scope leaves the ordinary cartesian tensor unchanged.
example (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (X ⊗ Y).obj d = (X.obj d × Y.obj d) := rfl

-- Insert a left block while taking an inner coface on the surviving block.
example :
    simplicialJoinBifunctor.{u}.map (initial.to (Δ[1] : SSet.{u}) ×ₘ
        SSet.stdSimplex.δ (1 : Fin 3)) ≫ (simplicialJoinStdIso 1 2).hom =
      (simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[1]).inv ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3) ≫
          AugmentedSimplexCategory.inr' ⦋1⦌ ⦋2⦌) := by
  rw [← simplicialJoinAugmentedStdNatIso_of_of, ← simplicialJoinAugmentedStdNatIso_empty_left]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality_empty_left
    1 (SimplexCategory.δ (1 : Fin 3))

-- Insert a right block while taking a non-injective map on the surviving block.
example :
    simplicialJoinBifunctor.{u}.map (SSet.stdSimplex.σ (1 : Fin 2) ×ₘ
        initial.to (Δ[3] : SSet.{u})) ≫ (simplicialJoinStdIso 1 3).hom =
      (simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[2]).inv ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2) ≫
          AugmentedSimplexCategory.inl' ⦋1⦌ ⦋3⦌) := by
  rw [← simplicialJoinAugmentedStdNatIso_of_of, ← simplicialJoinAugmentedStdNatIso_empty_right]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality_empty_right
    (SimplexCategory.σ (1 : Fin 2)) 3

example (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory]
    (n : ℕ) (i : Fin (n + 1)) (hi : 0 < i) (hj : i < Fin.last n)
    (p : (Λ[n, i] : SSet) ⟶ simplicialJoin X Y) :
    ∃ σ : Δ[n] ⟶ simplicialJoin X Y, Λ[n, i].ι ≫ σ = p :=
  (quasicategory_iff_innerHornFilling _).mp (quasicategory_simplicialJoin X Y) n i hi hj p
