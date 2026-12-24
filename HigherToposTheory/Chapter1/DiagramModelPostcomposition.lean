module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.CategoryTheory.Adjunction.Whiskering

import HigherToposTheory.Chapter1.IdentityQuillenEquivalence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Functoriality of the diagram model structures

[HTT Remark A.2.8.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=850),
April 2017, printed pp. 832–833.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe w v₁ v₂ u₁ u₂

namespace HigherToposTheory

variable {J : Type w} [SmallCategory J]
  {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R : B ⥤ A} {adj : L ⊣ R}

private theorem IsQuillenAdjunction.map_fibration_right (q : IsQuillenAdjunction adj)
    {X Y : B} (p : X ⟶ Y) (hp : fibrations B p) : fibrations A (R.map p) := by
  rw [← trivialCofibrations_rlp]
  intro U V i hi
  rw [← trivialCofibrations_rlp] at hp
  exact (adj.hasLiftingProperty_iff i p).1 (hp _ (q.map_trivialCofibration i hi))

private theorem IsQuillenAdjunction.map_trivialFibration_right (q : IsQuillenAdjunction adj)
    {X Y : B} (p : X ⟶ Y) (hp : trivialFibrations B p) : trivialFibrations A (R.map p) := by
  rw [← cofibrations_rlp]
  intro U V i hi
  rw [← cofibrations_rlp] at hp
  exact (adj.hasLiftingProperty_iff i p).1 (hp _ (q.map_cofibration i hi))

private theorem isQuillenAdjunction_of_right
    (hF : ∀ ⦃X Y : B⦄ (p : X ⟶ Y), fibrations B p → fibrations A (R.map p))
    (hT : ∀ ⦃X Y : B⦄ (p : X ⟶ Y), trivialFibrations B p → trivialFibrations A (R.map p)) :
    IsQuillenAdjunction adj := by
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp] at hi ⊢
    exact fun _ _ p hp ↦ (adj.hasLiftingProperty_iff i p).2 (hi _ (hT p hp))
  · intro X Y i hi
    rw [← fibrations_llp] at hi ⊢
    exact fun _ _ p hp ↦ (adj.hasLiftingProperty_iff i p).2 (hi _ (hF p hp))

omit [ModelCategory A] [ModelCategory B] in
/-- Transposing a map under the inverse hom-set equivalence of the
postcomposition adjunction transposes its component at each index. -/
theorem postcomposition_homEquiv_symm_app (X : J ⥤ A) (Y : J ⥤ B)
    (s : X ⟶ Y ⋙ R) (j : J) :
    (((adj.whiskerRight J).homEquiv X Y).symm s).app j =
      (adj.homEquiv (X.obj j) (Y.obj j)).symm (s.app j) := by
  rw [Adjunction.homEquiv_counit, NatTrans.comp_app, Adjunction.homEquiv_counit]
  rw [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
    Adjunction.whiskerRight_counit_app_app]

section DiagramModels

variable [ModelCategory (J ⥤ A)] [ModelCategory (J ⥤ B)]

/-- Postcomposition by the original adjunction is Quillen for the
projective diagram structures. -/
theorem isQuillenAdjunction_postcomposition_projective (q : IsQuillenAdjunction adj)
    (hAW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hBW : weakEquivalences (J ⥤ B) = diagramWeakEquivalences J B)
    (hAF : fibrations (J ⥤ A) = projectiveFibrations J A)
    (hBF : fibrations (J ⥤ B) = projectiveFibrations J B) :
    IsQuillenAdjunction (adj.whiskerRight J) := by
  apply isQuillenAdjunction_of_right
  · intro X Y p hp
    rw [hBF] at hp
    rw [hAF]
    intro j
    exact q.map_fibration_right _ (hp j)
  · intro X Y p hp
    change (fibrations (J ⥤ B) ⊓ weakEquivalences (J ⥤ B)) p at hp
    change (fibrations (J ⥤ A) ⊓ weakEquivalences (J ⥤ A)) _
    rw [hBF, hBW] at hp
    rw [hAF, hAW]
    have h j := q.map_trivialFibration_right (p.app j) ⟨hp.1 j, hp.2 j⟩
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

/-- Postcomposition by the original adjunction is Quillen for the
injective diagram structures. -/
theorem isQuillenAdjunction_postcomposition_injective (q : IsQuillenAdjunction adj)
    (hAW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hBW : weakEquivalences (J ⥤ B) = diagramWeakEquivalences J B)
    (hAC : cofibrations (J ⥤ A) = injectiveCofibrations J A)
    (hBC : cofibrations (J ⥤ B) = injectiveCofibrations J B) :
    IsQuillenAdjunction (adj.whiskerRight J) := by
  constructor
  · intro X Y i hi
    rw [hAC] at hi
    rw [hBC]
    intro j
    exact q.map_cofibration _ (hi j)
  · intro X Y i hi
    change (cofibrations (J ⥤ A) ⊓ weakEquivalences (J ⥤ A)) i at hi
    change (cofibrations (J ⥤ B) ⊓ weakEquivalences (J ⥤ B)) _
    rw [hAC, hAW] at hi
    rw [hBC, hBW]
    have h j := q.map_trivialCofibration (i.app j) ⟨hi.1 j, hi.2 j⟩
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

private theorem isCofibrant_obj_of_diagram
    (hC : cofibrations (J ⥤ A) ≤ injectiveCofibrations J A)
    (X : J ⥤ A) [IsCofibrant X] (j : J) : IsCofibrant (X.obj j) := by
  have h := hC _ ((cofibration_iff _).1
    ((isCofibrant_iff X).1 (inferInstance : IsCofibrant X)))
  exact (isCofibrant_iff_of_isInitial (initial.to X |>.app j)
    (initialIsInitial.isInitialObj ((evaluation J A).obj j))).2
      ((cofibration_iff _).2 (h j))

private theorem isFibrant_obj_of_diagram
    (hF : fibrations (J ⥤ B) ≤ projectiveFibrations J B)
    (Y : J ⥤ B) [IsFibrant Y] (j : J) : IsFibrant (Y.obj j) := by
  have h := hF _ ((fibration_iff _).1
    ((isFibrant_iff Y).1 (inferInstance : IsFibrant Y)))
  exact (isFibrant_iff_of_isTerminal (terminal.from Y |>.app j)
    (terminalIsTerminal.isTerminalObj ((evaluation J B).obj j))).2
      ((fibration_iff _).2 (h j))

private theorem postcomposition_weakEquivalenceCriterion
    (q : IsQuillenAdjunction adj) (hc : q.WeakEquivalenceCriterion)
    (qJ : IsQuillenAdjunction (adj.whiskerRight J))
    (hAW : weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hBW : weakEquivalences (J ⥤ B) = diagramWeakEquivalences J B)
    (hC : cofibrations (J ⥤ A) ≤ injectiveCofibrations J A)
    (hF : fibrations (J ⥤ B) ≤ projectiveFibrations J B) :
    qJ.WeakEquivalenceCriterion := by
  intro X Y _ _ s
  rw [weakEquivalence_iff, hAW, diagramWeakEquivalences_iff,
    weakEquivalence_iff, hBW, diagramWeakEquivalences_iff]
  apply forall_congr'
  intro j
  let : IsCofibrant (X.obj j) := isCofibrant_obj_of_diagram hC X j
  let : IsFibrant (Y.obj j) := isFibrant_obj_of_diagram hF Y j
  rw [postcomposition_homEquiv_symm_app]
  exact hc (X.obj j) (Y.obj j) (s.app j)

end DiagramModels

private theorem projectiveCofibrations_le_of_diagramModels [HasCoproducts.{w} A]
    (P I : ModelCategory (J ⥤ A))
    (hPW : letI := P; weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hPF : letI := P; fibrations (J ⥤ A) = projectiveFibrations J A)
    (hIC : letI := I; cofibrations (J ⥤ A) = injectiveCofibrations J A)
    (hIW : letI := I; weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A)
    (hIF : letI := I; fibrations (J ⥤ A) = injectiveFibrations J A) :
    (letI := P; cofibrations (J ⥤ A)) ≤ injectiveCofibrations J A := by
  have hT : (letI := I; trivialFibrations (J ⥤ A)) ≤
      (letI := P; trivialFibrations (J ⥤ A)) := by
    intro F G f hf
    change (letI := I; (fibrations (J ⥤ A) ⊓ weakEquivalences (J ⥤ A)) f) at hf
    change (letI := P; (fibrations (J ⥤ A) ⊓ weakEquivalences (J ⥤ A)) f)
    rw [hIF, hIW] at hf
    rw [hPF, hPW]
    exact ⟨injectiveFibrations_le_projectiveFibrations J A _ hf.1, hf.2⟩
  have hP : (letI := P; (trivialFibrations (J ⥤ A)).llp = cofibrations (J ⥤ A)) :=
    letI := P; trivialFibrations_llp _
  have hI : (letI := I; (trivialFibrations (J ⥤ A)).llp = cofibrations (J ⥤ A)) :=
    letI := I; trivialFibrations_llp _
  rw [← hP, ← hIC, ← hI]
  exact antitone_llp hT

/-- HTT A.2.8.6. The original identity from the projective to the
injective diagram model is left Quillen and its derived functor is an
equivalence. The two explicit model structures are on the same category. -/
theorem identity_quillenEquivalence_diagramModels [HasCoproducts.{w} A]
    (P I : ModelCategory (J ⥤ A))
    (hP : letI := P
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = projectiveFibrations J A)
    (hI : letI := I
      cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = injectiveFibrations J A) :
    ∃ q : @IsQuillenAdjunction (J ⥤ A) (J ⥤ A) _ _ P I _ _ (Adjunction.id),
      (@IsQuillenAdjunction.leftDerived _ _ _ _ P I _ _ _ q).IsEquivalence := by
  refine identity_quillenEquivalence_of_cofibrations_le P I ?_ (hP.1.trans hI.2.1.symm)
  rw [hI.1]
  exact projectiveCofibrations_le_of_diagramModels P I hP.1 hP.2 hI.1 hI.2.1 hI.2.2

/-- HTT A.2.8.6. The given Quillen adjunction extends to the actual
projective and injective diagram models. In both cases its derived functor
is an equivalence if the original derived functor is an equivalence. -/
theorem diagramModelPostcomposition
    [HasCoproducts.{w} A] [HasCoproducts.{w} B] (q : IsQuillenAdjunction adj)
    (PA IA : ModelCategory (J ⥤ A)) (PB IB : ModelCategory (J ⥤ B))
    (hPA : letI := PA
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = projectiveFibrations J A)
    (hPB : letI := PB
      weakEquivalences (J ⥤ B) = diagramWeakEquivalences J B ∧
        fibrations (J ⥤ B) = projectiveFibrations J B)
    (hIA : letI := IA
      cofibrations (J ⥤ A) = injectiveCofibrations J A ∧
        weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
        fibrations (J ⥤ A) = injectiveFibrations J A)
    (hIB : letI := IB
      cofibrations (J ⥤ B) = injectiveCofibrations J B ∧
        weakEquivalences (J ⥤ B) = diagramWeakEquivalences J B ∧
        fibrations (J ⥤ B) = injectiveFibrations J B) :
    (∃ qP : @IsQuillenAdjunction (J ⥤ A) (J ⥤ B) _ _ PA PB _ _ (adj.whiskerRight J),
      q.leftDerived.IsEquivalence →
        (@IsQuillenAdjunction.leftDerived _ _ _ _ PA PB _ _ _ qP).IsEquivalence) ∧
    (∃ qI : @IsQuillenAdjunction (J ⥤ A) (J ⥤ B) _ _ IA IB _ _ (adj.whiskerRight J),
      q.leftDerived.IsEquivalence →
        (@IsQuillenAdjunction.leftDerived _ _ _ _ IA IB _ _ _ qI).IsEquivalence) := by
  constructor
  · let := PA
    let := PB
    have qP := isQuillenAdjunction_postcomposition_projective q hPA.1 hPB.1 hPA.2 hPB.2
    refine ⟨qP, fun he ↦ qP.left_isEquivalence_iff_criterion.2 ?_⟩
    exact postcomposition_weakEquivalenceCriterion q (q.left_isEquivalence_iff_criterion.1 he)
      qP hPA.1 hPB.1
      (projectiveCofibrations_le_of_diagramModels PA IA hPA.1 hPA.2 hIA.1 hIA.2.1 hIA.2.2)
      hPB.2.le
  · let := IA
    let := IB
    have qI := isQuillenAdjunction_postcomposition_injective q hIA.2.1 hIB.2.1 hIA.1 hIB.1
    refine ⟨qI, fun he ↦ qI.left_isEquivalence_iff_criterion.2 ?_⟩
    exact postcomposition_weakEquivalenceCriterion q (q.left_isEquivalence_iff_criterion.1 he)
      qI hIA.2.1 hIB.2.1 hIA.1.le
      (hIB.2.2 ▸ injectiveFibrations_le_projectiveFibrations J B)

end HigherToposTheory

end
