module

public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.PresentablePosets
public import HigherToposTheory.Chapter6.PosetNerveFunctors

/-!
Morphisms of complete lattice nerves in the fixed-universe all-shapes target for [HTT Corollary 5.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=434). The proof also treats the preservation of existing joins between arbitrary posets.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.AllShapes

/-- For the actual map of nerves, preservation of all shape-colimits is
equivalent to preserving every existing least upper bound, including the
empty one. Neither poset needs to have joins in advance. -/
theorem preservesAllColimits_nerve_iff_isLUB {A B : Type u} [PartialOrder A] [PartialOrder B]
    (f : nerve A ⟶ nerve B) :
    PreservesColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) f ↔
      ∀ (s : Set A) (a : A), IsLUB s a →
        IsLUB (posetNerveOrderHom f '' s) (posetNerveOrderHom f a) := by
  let F := posetNerveOrderHom f
  have vertices {K : SSet.{u}} (q : simplicialRightCone K ⟶ nerve A) :
      Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ q ≫ f)) =
        F '' Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ q)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun k ↦ (posetNerveOrderHom_nerveEquiv f _).symm)
  have apex {K : SSet.{u}} (q : simplicialRightCone K ⟶ nerve A) :
      rightConeApex (q ≫ f) = F (rightConeApex q) :=
    (posetNerveOrderHom_nerveEquiv f _).symm
  constructor
  · intro h s a ha
    let p : nerve s ⟶ nerve A :=
      nerveMap (Monotone.functor (f := ((↑) : s → A)) fun _ _ hab ↦ hab)
    have hr : Set.range (posetNerveEval p) = s := by
      ext b
      constructor
      · rintro ⟨k, rfl⟩
        exact (nerveEquiv k).2
      · intro hb
        exact ⟨nerveEquiv.symm ⟨b, hb⟩, rfl⟩
    obtain ⟨q, hq, hc⟩ := (exists_isColimitDiagram_nerve_iff_isLUB p).2
      ⟨a, hr.symm ▸ ha⟩
    change simplicialJoinInl (nerve s) (Δ[0] : SSet.{u}) ≫ q = p at hq
    have hr' : Set.range (posetNerveEval (simplicialJoinInl (nerve s) Δ[0] ≫ q)) = s := by
      rw [hq]
      exact hr
    have hp := (isColimitDiagram_nerve_iff q).1 hc
    change IsLUB (Set.range (posetNerveEval (simplicialJoinInl (nerve s) Δ[0] ≫ q))) (rightConeApex q) at hp
    rw [hr'] at hp
    have hf := (isColimitDiagram_nerve_iff (q ≫ f)).1 (h trivial q hc)
    change IsLUB (Set.range (posetNerveEval (simplicialJoinInl (nerve s) Δ[0] ≫ q ≫ f))) (rightConeApex (q ≫ f)) at hf
    rwa [vertices, apex, hr', hp.unique ha] at hf
  · intro h K _ q hc
    apply (isColimitDiagram_nerve_iff (q ≫ f)).2
    rw [vertices, apex]
    exact h _ _ ((isColimitDiagram_nerve_iff q).1 hc)

/-- Between complete lattice nerves these are exactly the maps preserving
all suprema, as required for the morphisms of the all-shapes target. -/
theorem preservesAllColimits_nerve_iff_map_sSup {A B : Type u} [CompleteLattice A]
    [CompleteLattice B] (f : nerve A ⟶ nerve B) :
    PreservesColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) f ↔
      ∀ s : Set A, posetNerveOrderHom f (sSup s) = sSup (posetNerveOrderHom f '' s) := by
  rw [preservesAllColimits_nerve_iff_isLUB]
  constructor
  · exact fun h s ↦ (h s (sSup s) (isLUB_sSup s)).sSup_eq.symm
  · intro h s a ha
    rw [← ha.sSup_eq, h]
    exact isLUB_sSup _

end HigherToposTheory.AllShapes
