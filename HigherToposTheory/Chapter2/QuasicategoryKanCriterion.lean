module

public import HigherToposTheory.Chapter2.FirstOuterHornEquivalences

/-!
# Kan complexes and groupoid homotopy categories

HTT Proposition 1.2.5.1 (April 9, 2017, printed p. 35, PDF p. 53)
gives four equivalent conditions for a simplicial set. The two one-sided
horn tests imply the groupoid condition by the earlier Book results.
In the converse direction the first outer horn criterion handles the
initial horn, and simplicial opposition gives the other one-sided test.
The terminal projection formulations give the same horn tests.

Keima Akasaka's [companion criterion](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/HomotopyGroupoidCriterion.lean)
gives the corresponding terminal results in the companion predicates.
Here the proof uses the Book's forward implication of 1.2.4.3 and the
Book homotopy category.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem terminalTarget_lift_of_extend {A B X T : SSet.{u}}
    {j : A ⟶ B} {p : X ⟶ T} (hT : IsTerminal T)
    (h : ∀ f : A ⟶ X, ∃ l : B ⟶ X, j ≫ l = f) : HasLiftingProperty j p :=
  ⟨fun {f g} _ ↦ by
    obtain ⟨l, hl⟩ := h f
    exact CommSq.HasLift.mk' ⟨l, hl, hT.hom_ext _ _⟩⟩

private theorem initialVertex_terminalTarget_lift {X T : SSet.{u}} (p : X ⟶ T)
    (hT : IsTerminal T) : HasLiftingProperty (SSet.horn 1 (0 : Fin 2)).ι p := by
  apply (HasLiftingProperty.iff_of_arrow_iso_left sourceHornInclusionIso p).1
  apply terminalTarget_lift_of_extend hT
  intro f
  let r := SSet.stdSimplex.isTerminalObj₀.{u}.from (Δ[1] : SSet.{u})
  refine ⟨r ≫ f, ?_⟩
  rw [← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.δ (1 : Fin 2) ≫ r) (𝟙 _),
    Category.id_comp]

open SSet.HomotopyCategory (homMk) in
private theorem leftFibration_of_all_edges_equivalences {X T : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ T) (hT : IsTerminal T) (hEdge : ∀ {x y : X _⦋0⦌} (e : X.Edge x y), IsIso (homMk e)) :
    IsLeftFibration p := by
  let : SSet.InnerFibration p := (SSet.quasicategory_iff_of_isTerminal p hT).1 inferInstance
  intro n i hi
  by_cases hi₀ : i = 0
  · subst i
    cases n with
    | zero => exact initialVertex_terminalTarget_lift p hT
    | succ n =>
      have h := terminalTarget_lift_of_extend (p := p) hT
        (fun f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X ↦
          exists_firstOuterHornExtension_of_equivalence n f
            (hEdge (Edge.mk' (yonedaEquiv (firstOuterHornInitialEdge n ≫ f)))))
      have hDim : 0 + n + 2 = n + 1 + 1 := by omega
      exact Eq.mp (congrArg (fun m : ℕ ↦ HasLiftingProperty (SSet.horn m 0).ι p) hDim) h
  · cases n with
    | zero =>
      have hv : i.val < 1 := hi
      have hz : i.val = 0 := by omega
      exact (hi₀ (Fin.ext hz)).elim
    | succ n =>
      exact SSet.mem_innerFibrations p _ (.intro i (Fin.pos_iff_ne_zero.2 hi₀) hi)

private theorem terminalRightLeft_of_homotopyGroupoid {X : SSet.{u}} [X.Quasicategory]
    [IsGroupoid X.HomotopyCategory] :
    IsLeftFibration (terminal.from X) ∧ IsRightFibration (terminal.from X) := by
  let p := terminal.from X
  have left : IsLeftFibration p := leftFibration_of_all_edges_equivalences p terminalIsTerminal
    (fun e ↦ inferInstance)
  let : X.op.Quasicategory := quasicategory_op
  have right : IsRightFibration p := (isRightFibration_iff_op_isLeftFibration p).2
    (leftFibration_of_all_edges_equivalences (SSet.opFunctor.map p)
      (terminalIsTerminal.isTerminalObj SSet.opEquivalence.{u}.functor)
      (fun e ↦ isIso_homMk_of_opposite_of_homotopyGroupoid e))
  exact ⟨left, right⟩

/-- A simplicial set is Kan exactly when it is a quasicategory with groupoid homotopy category. -/
theorem kanComplex_iff_quasicategory_and_homotopyGroupoid (X : SSet.{u}) :
    X.KanComplex ↔ X.Quasicategory ∧ IsGroupoid X.HomotopyCategory := by
  constructor
  · intro h
    let : X.KanComplex := h
    exact ⟨inferInstance, homotopyCategory_isGroupoid_of_kanComplex⟩
  · rintro ⟨hq, hg⟩
    let : X.Quasicategory := hq
    let : IsGroupoid X.HomotopyCategory := hg
    obtain ⟨hL, hR⟩ := terminalRightLeft_of_homotopyGroupoid (X := X)
    apply (kanComplex_iff_hornFilling X).2
    intro n i f
    let s : CommSq f (SSet.horn (n + 1) i).ι (terminal.from X) (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    have h : s.HasLift := by
      by_cases hi : i = Fin.last (n + 1)
      · subst i
        exact (hR n _ (Nat.zero_lt_succ n)).sq_hasLift s
      · exact (hL n _ (Fin.lt_last_iff_ne_last.2 hi)).sq_hasLift s
    let : s.HasLift := h
    exact ⟨s.lift, s.fac_left⟩

/-- Filling all left horns is equivalent to filling every horn. -/
theorem leftHornFilling_iff_kanComplex (X : SSet.{u}) :
    (∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) →
      ∀ f : (Λ[n + 1, i] : SSet.{u}) ⟶ X, ∃ l, Λ[n + 1, i].ι ≫ l = f) ↔ X.KanComplex :=
  ⟨fun h ↦ (kanComplex_iff_quasicategory_and_homotopyGroupoid X).2
    (quasicategory_and_homotopyGroupoid_of_leftHornFilling h),
    fun h n i _ ↦ (kanComplex_iff_hornFilling X).1 h n i⟩

/-- Filling all right horns is equivalent to filling every horn. -/
theorem rightHornFilling_iff_kanComplex (X : SSet.{u}) :
    (∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
      ∀ f : (Λ[n + 1, i] : SSet.{u}) ⟶ X, ∃ l, Λ[n + 1, i].ι ≫ l = f) ↔ X.KanComplex :=
  ⟨fun h ↦ (kanComplex_iff_quasicategory_and_homotopyGroupoid X).2
    (quasicategory_and_homotopyGroupoid_of_rightHornFilling h),
    fun h n i _ ↦ (kanComplex_iff_hornFilling X).1 h n i⟩

/-- The terminal projection of a simplicial set is a left fibration exactly when it is Kan. -/
theorem isLeftFibration_terminal_iff_kanComplex (X : SSet.{u}) :
    IsLeftFibration (terminal.from X) ↔ X.KanComplex := by
  constructor
  · intro h
    apply (leftHornFilling_iff_kanComplex X).1
    intro n i hi f
    let s : CommSq f (SSet.horn (n + 1) i).ι (terminal.from X) (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let : s.HasLift := (h n i hi).sq_hasLift s
    exact ⟨s.lift, s.fac_left⟩
  · intro h n i hi
    exact terminalTarget_lift_of_extend terminalIsTerminal ((leftHornFilling_iff_kanComplex X).2 h n i hi)

/-- The terminal projection of a simplicial set is a right fibration exactly when it is Kan. -/
theorem isRightFibration_terminal_iff_kanComplex (X : SSet.{u}) :
    IsRightFibration (terminal.from X) ↔ X.KanComplex := by
  constructor
  · intro h
    apply (rightHornFilling_iff_kanComplex X).1
    intro n i hi f
    let s : CommSq f (SSet.horn (n + 1) i).ι (terminal.from X) (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let : s.HasLift := (h n i hi).sq_hasLift s
    exact ⟨s.lift, s.fac_left⟩
  · intro h n i hi
    exact terminalTarget_lift_of_extend terminalIsTerminal ((rightHornFilling_iff_kanComplex X).2 h n i hi)

end HigherToposTheory
