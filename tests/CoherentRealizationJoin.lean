import HigherToposTheory

/-! HTT §1.2.8, p. 41, through the public Book import. -/

open CategoryTheory EnrichedCategory HigherToposTheory Limits
open LeanFormalizations.Quasicategories (EnrichedJoin)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

noncomputable section

variable (X Y : SSet.{u})

-- The two actual inclusion equations characterize the comparison.
example (f : coherentRealization.obj (simplicialJoin X Y) ⟶
    simplicialCategoryJoin (coherentRealization.obj X) (coherentRealization.obj Y))
    (hl : coherentRealization.map (simplicialJoinInl X Y) ≫ f =
      EnrichedJoin.inclLeft SSet.{u} _ _)
    (hr : coherentRealization.map (simplicialJoinInr X Y) ≫ f =
      EnrichedJoin.inclRight SSet.{u} _ _) :
    f = coherentRealizationJoinComparison X Y :=
  (existsUnique_coherentRealizationJoinComparison X Y).unique ⟨hl, hr⟩
    ⟨coherentRealizationJoinComparison_inl X Y, coherentRealizationJoinComparison_inr X Y⟩

-- The object equivalence is induced by realization of the inclusions.
example : Function.Bijective (Sum.elim (coherentRealization.map (simplicialJoinInl X Y)).obj
    (coherentRealization.map (simplicialJoinInr X Y)).obj) :=
  (coherentRealizationJoinObjectEquiv X Y).bijective

example (a : coherentRealization.obj X) (b : coherentRealization.obj Y) :
    (coherentRealization.map (simplicialJoinInl X Y)).obj a ≠
      (coherentRealization.map (simplicialJoinInr X Y)).obj b := by
  intro h
  have eq := congrArg (coherentRealizationJoinComparison X Y).obj h
  rw [coherentRealizationJoinComparison_obj_inl, coherentRealizationJoinComparison_obj_inr] at eq
  contradiction

-- Recover the preimage of a left label from the comparison.
example (x : coherentRealization.obj (simplicialJoin X Y)) (a : coherentRealization.obj X)
    (hx : (coherentRealizationJoinComparison X Y).obj x = EnrichedJoin.left a) :
    (coherentRealization.map (simplicialJoinInl X Y)).obj a = x := by
  have h := (coherentRealizationJoinObjectEquiv X Y).apply_symm_apply x
  rw [coherentRealizationJoinObjectEquiv_symm, hx] at h
  exact h

-- These full inclusions act by isomorphisms on the hom simplicial sets.
example (a a' : coherentRealization.obj X) (b b' : coherentRealization.obj Y) :
    IsIso ((coherentRealization.map (simplicialJoinInl X Y)).map a a') ∧
      IsIso ((coherentRealization.map (simplicialJoinInr X Y)).map b b') :=
  ⟨(coherentRealizationJoinFull X Y).1 a a', (coherentRealizationJoinFull X Y).2 b b'⟩

-- The reverse hom has no simplices in any degree.
example (b : coherentRealization.obj Y) (a : coherentRealization.obj X) (n : ℕ) :
    IsEmpty (((coherentRealization.map (simplicialJoinInr X Y)).obj b ⟶[SSet.{u}]
      (coherentRealization.map (simplicialJoinInl X Y)).obj a) _⦋n⦌) := by
  let E : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)
  exact ⟨fun x ↦ (((coherentRealizationJoinBackward X Y b a).to E).app _ x).property⟩

example {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫
        coherentRealizationJoinComparison X' Y' =
      coherentRealizationJoinComparison X Y ≫
        simplicialCategoryJoinBifunctor.map (coherentRealization.map f ×ₘ coherentRealization.map g) :=
  coherentRealizationJoinComparison_naturality f g

-- Empty factors are allowed.
example :
    (coherentRealization.obj (⊥_ SSet.{u}) : Type u) ⊕ (coherentRealization.obj Y : Type u) ≃
      (coherentRealization.obj (simplicialJoin (⊥_ SSet.{u}) Y) : Type u) :=
  coherentRealizationJoinObjectEquiv (⊥_ SSet.{u}) Y

example : Function.Bijective
    (Sum.elim (coherentRealization.map (simplicialJoinInl X (⊥_ SSet.{u}))).obj
      (coherentRealization.map (simplicialJoinInr X (⊥_ SSet.{u}))).obj) :=
  (coherentRealizationJoinObjectEquiv X (⊥_ SSet.{u})).bijective

-- The obstruction holds for any possible isomorphism.
example (e : coherentRealization.obj (simplicialJoin (Δ[1] : SSet.{u}) Δ[0]) ≅
    simplicialCategoryJoin (coherentRealization.obj Δ[1]) (coherentRealization.obj Δ[0])) :
    False :=
  coherentRealizationJoin_not_nonempty_iso.{u} ⟨e⟩

example : ¬ IsIso (coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0]) :=
  coherentRealizationJoinComparison_not_isIso

end
