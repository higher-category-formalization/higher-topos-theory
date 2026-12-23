module

public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
public import HigherToposTheory.Chapter3.MarkedHomotopyPushoutPreservation
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} [ModelCategory MarkedSSet.{u}]
  [ModelCategory (MarkedSimplicialPresheafDiagram B)]

local notation "D" => MarkedSimplicialPresheafDiagram B

variable
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})

include hC in
private theorem cofibration_evaluate_of_projective
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B)
    {X Y : D} (i : X ⟶ Y) [Cofibration i] (b : B) :
    Cofibration ((evaluate b).map i) := by
  have h : projectiveCofibrations B i := (congrArg (fun C ↦ C i) hPC).mp (mem_cofibrations i)
  have hb := cofibrations_evaluate b i h
  exact (cofibration_iff _).2 ((congrArg (fun C ↦ C ((evaluate b).map i)) hC).mpr hb)

include hW in
private theorem weakEquivalence_evaluate_of_projective
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    {X Y : D} (i : X ⟶ Y) [WeakEquivalence i] (b : B) :
    WeakEquivalence ((evaluate b).map i) := by
  have h : projectiveWeakEquivalences B i := (congrArg (fun W ↦ W i) hPW).mp (mem_weakEquivalences i)
  exact (weakEquivalence_iff _).2 ((congrArg (fun W ↦ W ((evaluate b).map i)) hW).mpr (h b))

include hC hW in
/-- An actual square of marked enriched diagrams is a projective
homotopy pushout exactly when each of its original evaluations is an
absolute Cartesian homotopy pushout. -/
theorem isHomotopyPushout_iff_evaluate
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    {A U V P : D}
    {f : A ⟶ U} {g : A ⟶ V} {l : U ⟶ P} {r : V ⟶ P} (sq : CommSq f g l r) :
    IsHomotopyPushout sq ↔ ∀ b : B, IsHomotopyPushout ((evaluate b).map_commSq sq) := by
  constructor
  · intro h b
    let : (evaluate b).IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction b).isLeftAdjoint
    refine isHomotopyPushout_map (evaluate b) ?_ ?_ h
    · intro X Y i hi
      let : Cofibration i := (cofibration_iff _).2 hi
      exact (cofibration_iff _).1 (cofibration_evaluate_of_projective hC hPC i b)
    · intro X Y i hi
      let : WeakEquivalence i := (weakEquivalence_iff _).2 hi
      exact (weakEquivalence_iff _).1 (weakEquivalence_evaluate_of_projective hW hPW i b)
  · intro h
    let S := CofibrantSpanResolution.ofSpan f g
    apply (isHomotopyPushout_iff sq S).2
    apply (weakEquivalence_iff _).2
    apply (congrArg (fun W ↦ W (S.comparison sq)) hPW).mpr
    change ∀ b, MarkedSSet.absoluteCartesianEquivalences ((evaluate b).map (S.comparison sq))
    intro b
    let E := evaluate b
    let : E.IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction b).isLeftAdjoint
    let : Cofibration S.i := S.cofibration_i
    let : Cofibration S.j := S.cofibration_j
    let : WeakEquivalence S.π := S.weakEquivalence_π
    let : WeakEquivalence S.π₀ := S.weakEquivalence_π₀
    let : WeakEquivalence S.π₁ := S.weakEquivalence_π₁
    let : IsCofibrant S.apex := S.cofibrant_apex
    let : IsCofibrant (E.obj S.apex) :=
      (isCofibrant_iff_of_isInitial (E.map (initial.to S.apex)) (initialIsInitial.isInitialObj E)).2
        (cofibration_evaluate_of_projective hC hPC _ b)
    let : Cofibration (E.map S.i) := cofibration_evaluate_of_projective hC hPC _ b
    let : Cofibration (E.map S.j) := cofibration_evaluate_of_projective hC hPC _ b
    let : WeakEquivalence (E.map S.π) := weakEquivalence_evaluate_of_projective hW hPW _ b
    let : WeakEquivalence (E.map S.π₀) := weakEquivalence_evaluate_of_projective hW hPW _ b
    let : WeakEquivalence (E.map S.π₁) := weakEquivalence_evaluate_of_projective hW hPW _ b
    let po := (IsPushout.of_hasPushout S.i S.j).map E
    have h' : WeakEquivalence (E.map (S.comparison sq)) :=
      weakEquivalence_of_isPushout_comparison po (E.map_commSq sq) (h b)
        (by rw [← E.map_comp, ← E.map_comp, S.i_π₀])
        (by rw [← E.map_comp, ← E.map_comp, S.j_π₁])
        (by rw [← E.map_comp, ← E.map_comp, CofibrantSpanResolution.inl_comparison])
        (by rw [← E.map_comp, ← E.map_comp, CofibrantSpanResolution.inr_comparison])
    exact (congrArg (fun W ↦ W (E.map (S.comparison sq))) hW).mp ((weakEquivalence_iff _).1 h')

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
