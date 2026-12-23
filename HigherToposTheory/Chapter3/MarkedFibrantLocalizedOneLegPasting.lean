module

public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [ModelCategory A] [ModelCategory B] [ModelCategory C]
  {R : A ⥤ C} {L : C ⥤ A} {a : L ⊣ R}
  {P : A ⥤ B} {N : B ⥤ A} {b : N ⊣ P}
  {S : B ⥤ C} {M : C ⥤ B} {c : M ⊣ S}

/-- The derived image of a fibrant isomorphism respects the original
point-set comparison of a right Quillen functor with a composite. -/
private theorem fibrantLocalizedMap_oneLegPasting
    (ha : IsQuillenAdjunction a) (hb : IsQuillenAdjunction b) (hc : IsQuillenAdjunction c)
    (ρ : R ≅ P ⋙ S) {F G : A} [IsFibrant F] [IsFibrant G]
    (e : Q[A].obj F ≅ Q[A].obj G) :
    letI : IsFibrant (P.obj F) := hb.isFibrant_rightObj F
    letI : IsFibrant (P.obj G) := hb.isFibrant_rightObj G
    fibrantLocalizedMap ha e.hom ≫ Q[C].map (ρ.hom.app G) =
      Q[C].map (ρ.hom.app F) ≫ fibrantLocalizedMap hc (fibrantLocalizedMap hb e.hom) := by
  obtain ⟨X, p, q, hX, hp, -, h⟩ := exists_fibrantTrivialFibrationSpan e
  let : IsFibrant X := hX
  let : IsFibrant (P.obj F) := hb.isFibrant_rightObj F
  let : IsFibrant (P.obj G) := hb.isFibrant_rightObj G
  let : IsFibrant (P.obj X) := hb.isFibrant_rightObj X
  let : IsIso (Q[C].map (R.map p)) :=
    Localization.inverts Q[C] (weakEquivalences C) _ (ha.map_trivialFibration p hp).2
  have h₁ := fibrantLocalizedMap_span ha p q e.hom h
  have h₂ := fibrantLocalizedMap_span hc _ _ _ (fibrantLocalizedMap_span hb p q e.hom h)
  have hρ {V W : A} (f : V ⟶ W) :
      Q[C].map (R.map f) ≫ Q[C].map (ρ.hom.app W) =
        Q[C].map (ρ.hom.app V) ≫ Q[C].map (S.map (P.map f)) := by
    rw [← Q[C].map_comp, ← Q[C].map_comp]
    exact congrArg Q[C].map (ρ.hom.naturality f)
  apply (cancel_epi (Q[C].map (R.map p))).1
  rw [← Category.assoc, h₁, hρ q, ← Category.assoc, hρ p, Category.assoc, h₂]

end
end HigherToposTheory
