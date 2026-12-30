module

import HigherToposTheory.Chapter2.SimplexUnstraighteningEquivalence

/-!
# Moving example for HTT Lemma 2.2.3.10

Over the walking edge `Δ[1]`, the inclusion of the initial vertex `{0} ⟶ Δ[1]` is a right
fibration whose fibers move: the fiber over `0` is a point and the fiber over `1` is empty.
By HTT Lemma 2.2.3.10 it is equivalent, in the simplicial category of right fibrations over
`Δ[1]`, to the unstraightening of a projectively bifibrant (projectively cofibrant and
objectwise Kan) simplicial presheaf on `C[Δ[1]]`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents (of ComponentCategory)
open scoped Simplicial SimplicialUnstraightening

namespace HigherToposTheory.Examples.SimplexUnstraighteningEquivalence

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})

private abbrev initialPoint : P ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private theorem rightFibrations_initialPoint : rightFibrations initialPoint := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨0, (ne_of_gt hi).symm, ?_⟩
      rintro ⟨a, ha⟩
      have h := congrArg Fin.val ha
      change n + 1 = (0 : ℕ) at h
      omega⟩
  have hg : (g.app (op ⦋0⦌) v.val) 0 = 0 := by
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congrArg (fun x : I _⦋0⦌ ↦ x 0) hv).symm
  have htop : SSet.yonedaEquiv g (Fin.last (n + 1)) = 0 := by
    have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
    rw [Equiv.symm_apply_apply] at hv
    exact (congrArg (fun x : I _⦋0⦌ ↦ x 0) hv).symm.trans hg
  refine CommSq.HasLift.mk' ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · change _ ≫ SSet.const _ = g
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    change (0 : Fin 2) = SSet.yonedaEquiv g j
    rw [← htop]
    apply le_antisymm _ (stdSimplex.monotone_apply _ (Fin.le_last j))
    change SSet.yonedaEquiv g (Fin.last (n + 1)) ≤ SSet.yonedaEquiv g j
    rw [htop]
    exact Fin.zero_le _

/-- The initial vertex of the walking edge, as a right fibration over `Δ[1]`. -/
private def initialSheet : CoherentUnstraighteningRightFibrations I :=
  ⟨Over.mk initialPoint, rightFibrations_initialPoint⟩

/-- The fibers of `initialSheet` move: every vertex lies over `0`, so the fiber over `1`
is empty while the fiber over `0` is not. -/
private theorem initialSheet_fibers :
    (∀ x : P _⦋0⦌, initialSheet.val.hom.app _ x = stdSimplex.obj₀Equiv.symm 0) ∧
      (∀ x : P _⦋0⦌, initialSheet.val.hom.app _ x ≠ stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨fun _ ↦ rfl, fun x h ↦ ?_⟩
  have h' : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := h
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

/-- HTT Lemma 2.2.3.10 at `n = 1`: unstraightening is an equivalence of simplicial categories,
and the moving right fibration `initialSheet` is equivalent to the unstraightening of a
projectively bifibrant presheaf on `C[Δ[1]]`. -/
example :
    SimplicialFunctor.IsGeometricEquivalence (coherentUnstraighteningRightFibrationFunctor I) ∧
      (∀ x : P _⦋0⦌, initialSheet.val.hom.app _ x ≠ stdSimplex.obj₀Equiv.symm 1) ∧
      ∃ F, Nonempty ((of ((coherentUnstraighteningRightFibrationFunctor I).obj F) :
        ComponentCategory.{0} (CoherentUnstraighteningRightFibrations I)) ≅ of initialSheet) := by
  have h := simplexUnstraightening_isGeometricEquivalence.{0} 1
  refine ⟨h, initialSheet_fibers.2, ?_⟩
  have hs := ((SimplicialFunctor.isGeometricEquivalence_iff _).1 h).2
  obtain ⟨F, ⟨e⟩⟩ := hs.mem_essImage (of initialSheet)
  exact ⟨_, ⟨e⟩⟩

end

end HigherToposTheory.Examples.SimplexUnstraighteningEquivalence
