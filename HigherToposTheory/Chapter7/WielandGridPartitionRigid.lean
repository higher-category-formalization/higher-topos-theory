module

public import HigherToposTheory.Chapter7.WielandGridPartitionData
import all HigherToposTheory.Chapter7.WielandGridPartitionData
import HigherToposTheory.Chapter7.WielandGridPartitionPin
import HigherToposTheory.Chapter7.WielandGridPathBounds

/-! # Rigidity of shuffle faces with a unique coordinate -/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPartition

open GridPath

variable {p q : ℕ}

/-- If either coordinate occurs only at the mark, the shuffle pairing fixes the path. -/
public theorem rigid (t : Flag p q) (h : LoneL t ∨ LoneR t) : changeCorner t = t := by
  obtain ⟨a, i⟩ := t
  let b := GridPath.flip a i
  have hs : Same a b i := same a i
  obtain ⟨lz, rz, le, re⟩ := endpoints b
  have agree (j) : a.L j = b.L j ∧ a.R j = b.R j := by
    by_cases hj : j = i
    · subst j
      have ha := a.total i
      have hb := b.total i
      rcases h with hl | hr
      · have e := pin a.L b.L a.ml b.ml (stepL b) (Fin.ext lz) (Fin.ext le) i
          (fun k hk => (hs k hk).1) hl
        exact ⟨e, by omega⟩
      · have e := pin a.R b.R a.mr b.mr (stepR b) (Fin.ext rz) (Fin.ext re) i
          (fun k hk => (hs k hk).2) hr
        exact ⟨by omega, e⟩
    · exact hs j hj
  exact Prod.ext (Grid.ext (fun j => (agree j).1) (fun j => (agree j).2)).symm rfl

end HigherToposTheory.WielandTower.GridPartition
