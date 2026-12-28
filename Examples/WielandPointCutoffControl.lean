module

public import HigherToposTheory.Chapter7.WielandEMDiscrete
public import HigherToposTheory.Chapter7.WielandPointRepresentative
public import HigherToposTheory.Chapter7.WielandRealizeGenerator
public import HigherToposTheory.Chapter7.WielandTruncatedOperation

/-!
# Why pointed realization requires zero below the shift

For the single degree-zero generator shifted by one, projection and zero
agree on the cyclic and loop tests of HTT Warning 7.2.2.31. The vertex
with value one distinguishes their pointed classes on the product.
-/

public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane WielandUnstableSquares.TensorResolution

/-- The two tests in `Realizes` do not force a low coordinate to be pointed null. -/
theorem pointCutoffControl :
    let d := fun _ : Unit => 0
    let v := freeGen d ()
    let p := gemProjection d ()
    Realizes d 1 0 v p ∧
      pointRep (gemPoint d) p rfl ≠ 0 ∧
      Realizes d 1 0 v (emZero 0) ∧
      pointRep (gemPoint d) (emZero 0) rfl = 0 := by
  intro d v p
  refine ⟨realizes_gen d 1 (), ?_, realizes_low d 1 0 v Nat.zero_lt_one,
    pointRep_zero (gemPoint d) 0⟩
  intro h
  have he := (relCylinder_em_zero_iff _ p (emZero 0)).mp
    ((pointRep_eq_zero_iff (gemPoint d) p rfl).mp h)
  -- Adapt the vertex from Examples/WielandFiniteTower.lean to this singleton product.
  let x : (gem d) _⦋0⦌ := fun _ =>
    ⟨⟨fun _ => 1, by
      intro α hn
      refine (hn ?_).elim
      rw [SimplexCategory.mono_iff_injective]
      exact fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩, by
      change cobdry (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => (1 : ZMod 2)) = 0
      funext β
      simp [cobdry]
      decide⟩
  have hx := congrArg (fun f : gem d ⟶ EM 0 => (f.app _ x).1.1 (𝟙 ⦋0⦌)) he
  exact one_ne_zero (α := ZMod 2) hx

end HigherToposTheory.WielandTower
