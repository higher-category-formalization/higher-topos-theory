module

import HigherToposTheory.Chapter1.EndpointChain
import Mathlib.Order.Fin.Basic

open HigherToposTheory EndpointChain
open scoped Classical

namespace EndpointChainImageMaps

private def f : Fin 4 →o Fin 3 where
  toFun i := ⟨min i.val 2, by omega⟩
  monotone' a b h := by
    change a.val ≤ b.val at h
    change min a.val 2 ≤ min b.val 2
    exact min_le_min_right _ h

private def g : Fin 3 →o Fin 5 where
  toFun i := ⟨i.val + 1, by have hi := i.isLt; omega⟩
  monotone' _ _ h := Nat.add_le_add_right h 1

private noncomputable def s : EndpointChain (0 : Fin 4) 2 :=
  (edge (show (0 : Fin 4) ≤ 1 from by decide)).comp
    (edge (show (1 : Fin 4) ≤ 2 from by decide))

private noncomputable def t : EndpointChain (2 : Fin 4) 3 :=
  edge (by decide)

-- Non-injective and non-identity actual label maps.
example : f 2 = f 3 := by decide
example : g (f 0) = 1 := by decide
example : g (f 3) = 3 := by decide
example : ((s.map f).map g) = s.map (g.comp f) :=
  map_map f g s
example : (s.comp t).map f = (s.map f).comp (t.map f) :=
  map_comp f s t
example : (s.comp t).map (OrderHom.id : Fin 4 →o Fin 4) = s.comp t :=
  map_id (s.comp t)
example : (single (3 : Fin 4)).map f = single (f 3) :=
  map_single f 3

-- Internal point survives the composite; 0 is absent after the shift.
example : (2 : Fin 5) ∈ ((s.comp t).map (g.comp f)).chain.finset := by
  apply (mem_map _ _ _).mpr
  refine ⟨1, (mem_comp _ _ _).mpr (Or.inl ?_), by decide⟩
  exact (mem_comp _ _ _).mpr (Or.inl ((mem_edge _ _).mpr (Or.inr rfl)))
example : (0 : Fin 5) ∉ ((s.comp t).map (g.comp f)).chain.finset := by
  intro h
  obtain ⟨i, _, hi⟩ := (mem_map _ _ _).mp h
  exact (by decide : ∀ j : Fin 4, (g.comp f) j ≠ 0) i hi

end EndpointChainImageMaps
