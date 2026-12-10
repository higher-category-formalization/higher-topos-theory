module

public import HigherToposTheory.Chapter1.EndpointHomotopies

/-!
# Identity homotopy classes

Stretching or collapsing an interval preserves the homotopy class when the
endpoint times agree. Applying this to the two halves of concatenation gives
the unit laws for the homotopy classes in HTT Example 1.1.1.2.
-/

@[expose] public section

open ContinuousMap
open scoped unitInterval

universe u v

namespace HigherToposTheory

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)}

local notation "clamp" => Set.projIcc (0 : ℝ) 1 zero_le_one

/-- Two continuous time changes of a cylinder map give endpoint-relative
homotopic representatives if their initial and final times agree. -/
theorem EndpointHomotopic.of_reparam {F G : Homotopy f g}
    (P : C(I × X, Y)) (φ ψ : C(I, I)) (h0 : φ 0 = ψ 0) (h1 : φ 1 = ψ 1)
    (hF : ∀ t x, F (t, x) = P (φ t, x)) (hG : ∀ t x, G (t, x) = P (ψ t, x)) :
    EndpointHomotopic F G := by
  let blend : C(I × I, I) :=
    ⟨fun ⟨s, t⟩ ↦ clamp ((1 - (s : ℝ)) * (φ t : ℝ) + s * (ψ t : ℝ)),
      (show Continuous clamp from continuous_projIcc).comp (by fun_prop)⟩
  refine ⟨⟨{
    toFun := fun ⟨s, t, x⟩ ↦ P (blend (s, t), x)
    continuous_toFun := by fun_prop
    map_zero_left := fun ⟨t, x⟩ ↦ by simp [blend, hF]
    map_one_left := fun ⟨t, x⟩ ↦ by simp [blend, hG] }, ?_⟩⟩
  intro s p hp
  obtain ⟨t, x⟩ := p
  have htime : ψ t = φ t := by
    rcases hp with ht | ht
    · rw [show t = 0 from ht, h0]
    · rw [show t = 1 from ht, h1]
  change P (clamp ((1 - (s : ℝ)) * (φ t : ℝ) + s * (ψ t : ℝ)), x) = F (t, x)
  rw [hF, htime, show (1 - (s : ℝ)) * (φ t : ℝ) + s * (φ t : ℝ) = φ t by ring,
    Set.projIcc_val]

private noncomputable def affineTime (a b : ℝ) : C(I, I) :=
  ⟨fun t ↦ clamp (a * t + b), (show Continuous clamp from continuous_projIcc).comp (by fun_prop)⟩

private theorem trans_refl_endpointHomotopic (F : Homotopy f g) :
    EndpointHomotopic (F.trans (Homotopy.refl g)) F := by
  refine EndpointHomotopic.of_reparam F.toContinuousMap (affineTime 2 0) (ContinuousMap.id I)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · change clamp (2 * (0 : ℝ) + 0) = 0
    exact projIcc_eq_zero.2 (by norm_num)
  · change clamp (2 * (1 : ℝ) + 0) = 1
    exact projIcc_eq_one.2 (by norm_num)
  · intro t x
    rw [Homotopy.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dite_eq_left ht]
      change F (_, x) = F (clamp (2 * (t : ℝ) + 0), x)
      rw [add_zero, Set.projIcc_of_mem zero_le_one ((unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]
    · rw [dite_eq_right ht]
      change g x = F (clamp (2 * (t : ℝ) + 0), x)
      rw [projIcc_eq_one.2 (by linarith), F.apply_one]

private theorem refl_trans_endpointHomotopic (F : Homotopy f g) :
    EndpointHomotopic ((Homotopy.refl f).trans F) F := by
  refine EndpointHomotopic.of_reparam F.toContinuousMap (affineTime 2 (-1))
    (ContinuousMap.id I) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · change clamp (2 * (0 : ℝ) + -1) = 0
    exact projIcc_eq_zero.2 (by norm_num)
  · change clamp (2 * (1 : ℝ) + -1) = 1
    exact projIcc_eq_one.2 (by norm_num)
  · intro t x
    rw [Homotopy.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dite_eq_left ht]
      change f x = F (clamp (2 * (t : ℝ) - 1), x)
      rw [projIcc_eq_zero.2 (by linarith), F.apply_zero]
    · rw [dite_eq_right ht]
      change F (_, x) = F (clamp (2 * (t : ℝ) - 1), x)
      rw [Set.projIcc_of_mem zero_le_one (unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]

/-- The constant homotopy represents the identity class. -/
def HomotopyClass.refl (f : C(X, Y)) : HomotopyClass f f :=
  Quotient.mk _ (Homotopy.refl f)

@[simp]
theorem HomotopyClass.refl_concat (q : HomotopyClass f g) :
    (refl f).concat q = q :=
  Quotient.inductionOn q (fun F ↦ Quotient.sound (refl_trans_endpointHomotopic F))

@[simp]
theorem HomotopyClass.concat_refl (q : HomotopyClass f g) :
    q.concat (refl g) = q :=
  Quotient.inductionOn q (fun F ↦ Quotient.sound (trans_refl_endpointHomotopic F))

private def intervalHomotopy :
    Homotopy (ContinuousMap.const PUnit (0 : ℝ)) (ContinuousMap.const PUnit 1) where
  toFun p := p.1
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left _ := rfl

-- The identity law holds in the quotient even when concatenating with the
-- constant homotopy changes the representative.
example :
    ∃ F : Homotopy (ContinuousMap.const PUnit (0 : ℝ)) (ContinuousMap.const PUnit 1),
      F.trans (Homotopy.refl _) ≠ F ∧
        (Quotient.mk _ (F.trans (Homotopy.refl _)) : HomotopyClass _ _) = Quotient.mk _ F := by
  refine ⟨intervalHomotopy, ?_, Quotient.sound (trans_refl_endpointHomotopic _)⟩
  intro h
  let t : I := ⟨3 / 4, by norm_num⟩
  have ht : ¬ (t : ℝ) ≤ 1 / 2 := by norm_num [t]
  have he := Homotopy.congr_fun h (t, PUnit.unit)
  rw [Homotopy.trans_apply, dite_eq_right ht] at he
  change (1 : ℝ) = 3 / 4 at he
  norm_num at he

end HigherToposTheory
