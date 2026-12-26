import HigherToposTheory.Chapter5.AllShapesCocompletion
import HigherToposTheory.Chapter5.UnboundedCocompletionObstruction

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.AllShapes HigherToposTheory.UnboundedCocompletionObstruction
open scoped Simplicial

namespace Examples.AllShapesCocompletion

set_option backward.isDefEq.respectTransparency false

private abbrev finiteSet (n : ℕ) : FinInj.{0} := ⟨⟨n⟩⟩

private noncomputable def finiteClass (n : ℕ) : ReachabilityPoset (nerve FinInj.{0}) :=
  reachabilityClass (nerve FinInj.{0}) (nerveEquiv.symm (finiteSet n))

private theorem finiteClass_le_iff (n m : ℕ) : finiteClass n ≤ finiteClass m ↔ n ≤ m := by
  rw [finiteClass, finiteClass, reachabilityClass_le_iff]
  constructor
  · rintro ⟨e⟩
    let i : Fin n ↪ Fin m := (nerve.homEquiv e).down
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding i
  · intro h
    exact ⟨nerve.homEquiv.symm (ULift.up (Fin.castLEEmb h))⟩

/-- On the very input of the filtered counterexample, reachability is exactly
the ordinary order of the finite cardinalities. Thus the unit lands in lower
sets of this chain, including the empty and unbounded lower sets. -/
noncomputable def finiteReachabilityIso : ℕ ≃o ReachabilityPoset (nerve FinInj.{0}) :=
  OrderIso.ofBijective finiteClass ⟨fun {n m} h ↦
    le_antisymm ((finiteClass_le_iff _ _).1 h.le) ((finiteClass_le_iff _ _).1 h.ge), by
    intro z
    obtain ⟨v, rfl⟩ := reachabilityClass_surjective (nerve FinInj.{0}) z
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    exact ⟨a.card.down, rfl⟩⟩ finiteClass_le_iff

/-- Membership in the actual value of the unit records the finite cardinal
inequality. This checks the specified map in the original model. -/
example (n m : ℕ) :
    finiteClass n ∈ nerveEquiv ((lowerSetUnit (nerve FinInj.{0})).app (op ⦋0⦌)
      (nerveEquiv.symm (finiteSet m))) ↔ n ≤ m := by
  rw [lowerSetUnit_vertex, LowerSet.mem_Iic_iff]
  exact finiteClass_le_iff n m

/-- The two-element finite set has two distinct permutations. Its identity and
transposition have the same image under the all-shapes unit. -/
example :
    let C := nerve FinInj.{0}
    let x : C _⦋0⦌ := nerveEquiv.symm (finiteSet 2)
    ∃ (a b : Edge x x), a ≠ b ∧ a.map (lowerSetUnit C) = b.map (lowerSetUnit C) := by
  let x : (nerve FinInj.{0}) _⦋0⦌ := nerveEquiv.symm (finiteSet 2)
  let a : Edge x x := nerve.homEquiv.symm (𝟙 (finiteSet 2))
  let b : Edge x x := nerve.homEquiv.symm (ULift.up ((Equiv.swap (0 : Fin 2) 1).toEmbedding))
  refine ⟨a, b, ?_, ?_⟩
  · intro h
    have hh : (ULift.up (Function.Embedding.refl (Fin 2)) : ULift.{0} (Fin 2 ↪ Fin 2)) =
        ULift.up ((Equiv.swap (0 : Fin 2) 1).toEmbedding) :=
      (nerve.homEquiv (x := x) (y := x)).symm.injective h
    have eq := congrArg (fun u : ULift.{0} (Fin 2 ↪ Fin 2) ↦ u.down 0) hh
    simp at eq
  · apply nerve.homEquiv.injective
    exact Subsingleton.elim _ _

private def emptyMap : Bool →o Set Bool := OrderHom.const _ ∅
private def downMap : Bool →o Set Bool := ⟨Set.Iic, fun _ _ h ↦ Set.Iic_subset_Iic.2 h⟩

/-- A genuine moving transformation, from the empty-valued functor to the
principal-ideal functor, extends to the original lower-set completion. The
lift maps exactly to the chosen edge and has different endpoint functors. -/
example :
    let C := nerve Bool
    let Q := nerve (Set Bool)
    let p := functorsPreservingColimits (⊤ : ObjectProperty SSet.{0}) (lowerSetCompletion C) Q
    let r := p.ι ≫ (pre (lowerSetUnit C)).app Q
    let a := (functorSimplicialSetVertexEquiv C Q).symm (nerveMap emptyMap.monotone.functor)
    let b := (functorSimplicialSetVertexEquiv C Q).symm (nerveMap downMap.monotone.functor)
    a ≠ b ∧ ∃ (e : Edge a b) (l : (p : SSet.{0}) _⦋1⦌),
      r.app (op ⦋1⦌) l = e.edge := by
  dsimp only
  constructor
  · intro h
    have hf := (functorSimplicialSetVertexEquiv _ _).symm.injective h
    have hval := congrArg (fun f ↦ posetNerveOrderHom f false) hf
    simp only [posetNerveOrderHom_nerveMap] at hval
    have hx : false ∈ downMap false := by change false ≤ false; exact le_rfl
    rw [← hval] at hx
    exact hx
  · obtain ⟨e⟩ := (nonempty_edge_functorSimplicialSet_nerve_iff
      (nerveMap emptyMap.monotone.functor) (nerveMap downMap.monotone.functor)).2
      (by rw [posetNerveOrderHom_nerveMap, posetNerveOrderHom_nerveMap]; exact fun _ ↦ Set.empty_subset _)
    let r := (functorsPreservingColimits (⊤ : ObjectProperty SSet.{0})
      (lowerSetCompletion (nerve Bool)) (nerve (Set Bool))).ι ≫
      (pre (lowerSetUnit (nerve Bool))).app (nerve (Set Bool))
    have : IsIso r := isIso_lowerSetRestriction (nerve Bool) (Set Bool)
    have surj : Function.Surjective (r.app (op ⦋1⦌)) :=
      ((CategoryTheory.isIso_iff_bijective _).1 (inferInstanceAs (IsIso (r.app (op ⦋1⦌))))).2
    obtain ⟨l, hl⟩ := surj e.edge
    exact ⟨e, l, hl⟩

end Examples.AllShapesCocompletion
