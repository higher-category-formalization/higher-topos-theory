import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# A simplicial category without Kan mapping objects

The simplicial category `Bool` below has two objects, and each of its mapping simplicial sets is the
interval `Δ[1]`, which is not a Kan complex. Composition is the maximum. The homotopy category of
its nerve is still its homotopy category, by the unconditional form of HTT Warning 1.2.3.3. Its two
morphisms `false ⟶ true` differ but are identified in both homotopy categories.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory SSet
open HigherToposTheory LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

namespace SimplicialNerveHomotopyCategoryExample

noncomputable section

private def sup : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun p ↦ stdSimplex.objMk
    ((stdSimplex.objEquiv p.1).toOrderHom ⊔ (stdSimplex.objEquiv p.2).toOrderHom)
  naturality _ _ _ := rfl

private def bot : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

local instance : EnrichedCategory SSet.{0} Bool where
  Hom _ _ := Δ[1]
  id _ := SSet.const bot
  comp _ _ _ := sup
  id_comp _ _ := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact bot_sup_eq ((stdSimplex.objEquiv a).toOrderHom i)
  comp_id _ _ := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact sup_bot_eq ((stdSimplex.objEquiv a).toOrderHom i)
  assoc _ _ _ _ := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact sup_assoc ((stdSimplex.objEquiv a.1).toOrderHom i)
      ((stdSimplex.objEquiv a.2.1).toOrderHom i) ((stdSimplex.objEquiv a.2.2).toOrderHom i)

private abbrev C := ForgetEnrichment SSet.{0} Bool

private def arrow (i : Fin 2) : (ForgetEnrichment.of SSet.{0} false : C) ⟶
    ForgetEnrichment.of SSet.{0} true :=
  (eHomEquiv SSet.{0}).symm ((SSet.unitHomEquiv _).symm (stdSimplex.obj₀Equiv.symm i))

private theorem arrow_vertex (i : Fin 2) :
    (eHomEquiv SSet.{0} (arrow i)).app (.op ⦋0⦌) PUnit.unit = stdSimplex.obj₀Equiv.symm i := by
  rw [arrow, Equiv.apply_symm_apply]
  exact (SSet.unitHomEquiv (Δ[1] : SSet.{0})).apply_symm_apply (stdSimplex.obj₀Equiv.symm i)

private def interval : (Δ[1] : SSet.{0}).Edge (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

/-- The mapping simplicial sets are not Kan complexes, and the homotopy category of the nerve is
the homotopy category. -/
example : ¬ ((ForgetEnrichment.of SSet.{0} false : C) ⟶[SSet.{0}]
      (ForgetEnrichment.of SSet.{0} true : C)).KanComplex ∧
    (nerveHomotopyCategoryToComponents C).IsEquivalence :=
  ⟨not_kanComplex_stdSimplex_one, inferInstance⟩

/-- The two morphisms `false ⟶ true` given by the ends of the interval differ. -/
example : arrow 0 ≠ arrow 1 := fun h ↦ by
  have := (arrow_vertex 0).symm.trans ((congrArg (fun f ↦
    (eHomEquiv SSet.{0} f).app (.op ⦋0⦌) PUnit.unit) h).trans (arrow_vertex 1))
  exact absurd (stdSimplex.obj₀Equiv.symm.injective this) (by decide)

/-- They have the same class in the homotopy category of the nerve. -/
example : HomotopyCategory.homMk (simplicialNerveEdge (arrow 0)) =
    HomotopyCategory.homMk (simplicialNerveEdge (arrow 1)) :=
  homMk_simplicialNerveEdge_eq_of_edge
    (interval.ofEq (arrow_vertex 0).symm (arrow_vertex 1).symm)

end

end SimplicialNerveHomotopyCategoryExample
