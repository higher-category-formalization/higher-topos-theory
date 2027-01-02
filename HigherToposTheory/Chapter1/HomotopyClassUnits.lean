module

public import HigherToposTheory.Chapter1.EndpointHomotopies
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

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

-- The actual time change from the pinned Mathlib path unit proof (Shing Tak Lam).
-- The endpoint-relative homotopy of cylinder maps is still built globally.
private noncomputable def transReflTime : C(I, I) :=
  ⟨fun t ↦ ⟨Path.Homotopy.transReflReparamAux t,
      Path.Homotopy.transReflReparamAux_mem_I t⟩,
    Path.Homotopy.continuous_transReflReparamAux.subtype_mk _⟩

private theorem trans_refl_endpointHomotopic (F : Homotopy f g) :
    EndpointHomotopic (F.trans (Homotopy.refl g)) F := by
  refine EndpointHomotopic.of_reparam F.toContinuousMap transReflTime (ContinuousMap.id I)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · exact Subtype.ext Path.Homotopy.transReflReparamAux_zero
  · exact Subtype.ext Path.Homotopy.transReflReparamAux_one
  · intro t x
    have e := congrArg (fun p : Path (f x) (g x) ↦ p t)
      (Path.Homotopy.trans_refl_reparam (F.evalAt x))
    change ((F.evalAt x).trans (Path.refl (g x))) t =
      (F.evalAt x) (transReflTime t) at e
    have hrefl : (Homotopy.refl g).evalAt x = Path.refl (g x) := by
      ext r
      rfl
    rw [← hrefl] at e
    change (F.trans (Homotopy.refl g)) (t, x) = F (transReflTime t, x)
    simpa only [Homotopy.evalAt_apply, Homotopy.trans_apply, Path.trans_apply] using e

private theorem refl_trans_endpointHomotopic (F : Homotopy f g) :
    EndpointHomotopic ((Homotopy.refl f).trans F) F := by
  have hrefl : (Homotopy.refl f).symm = Homotopy.refl f := by
    ext p
    rfl
  simpa only [Homotopy.symm_trans, Homotopy.symm_symm, hrefl] using
    (trans_refl_endpointHomotopic F.symm).reverse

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

-- The left unit also changes the representative but not the endpoint-relative class.
example :
    (Homotopy.refl _).trans intervalHomotopy ≠ intervalHomotopy ∧
      (Quotient.mk _ ((Homotopy.refl _).trans intervalHomotopy) : HomotopyClass _ _) =
        Quotient.mk _ intervalHomotopy := by
  refine ⟨?_, Quotient.sound (refl_trans_endpointHomotopic intervalHomotopy)⟩
  intro h
  let t : I := ⟨1 / 4, by norm_num⟩
  have ht : (t : ℝ) ≤ 1 / 2 := by norm_num [t]
  have he := Homotopy.congr_fun h (t, PUnit.unit)
  rw [Homotopy.trans_apply, dite_eq_left ht] at he
  change (0 : ℝ) = 1 / 4 at he
  norm_num at he

end HigherToposTheory
