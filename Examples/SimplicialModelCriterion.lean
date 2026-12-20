module

import HigherToposTheory.Chapter1.SimplicialModelCriterion
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Adjunction.Unique

/-! The point tensor of the interval in the trivial model structure. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.Examples

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev interval : SSet.{0} := Δ[1]

private def collapse : interval ⟶ point := SSet.stdSimplex.isTerminalObj₀.from _

private theorem collapse_not_iso : ¬ IsIso collapse := by
  intro h
  have hδ : SSet.stdSimplex.δ (0 : Fin 2) = SSet.stdSimplex.δ (1 : Fin 2) := by
    apply (cancel_mono collapse).1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₀ : SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2))) =
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))) :=
    congrArg (SSet.stdSimplex.obj₀Equiv ∘ SSet.yonedaEquiv) hδ
  rw [SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_one_eq_const,
    SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h₀
  exact (by decide : (1 : Fin 2) ≠ 0) h₀

/-- At the point, the actual tensor functor is naturally the identity, so the
degree-one criterion tests the original collapse of the interval to the point. -/
private def pointTensorIso (T : SimplicialTensorCotensor (C := SSet.{0})) :
    T.tensor.obj point ≅ 𝟭 SSet.{0} := by
  let e : ihom point ≅ (eHomFunctor SSet.{0} SSet.{0}).obj (op point) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro Y Z f
      exact (Category.comp_id _).trans
        ((enrichedOrdinaryCategorySelf_eHomWhiskerLeft SSet.{0} point f).symm.trans
          (Category.id_comp _).symm))
  let p : point ≅ 𝟙_ SSet.{0} := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit
  exact (T.tensorHom.adj point).leftAdjointUniq ((ihom.adjunction point).ofNatIsoRight e) ≪≫
    (tensoringLeft SSet.{0}).mapIso p ≪≫ leftUnitorNatIso SSet.{0}

/-- In the trivial model structure on simplicial sets, every object is
cofibrant and the weak equivalences are the isomorphisms. The original
tensor projection from the interval fails the criterion for the
Cartesian self-enrichment. -/
example : letI := trivialModelStructure SSet.{0}; ¬ IsSimplicialModelCategory SSet.{0} := by
  let := trivialModelStructure SSet.{0}
  let : (weakEquivalences SSet.{0}).IsStableUnderFilteredColimits.{0, 0} :=
    inferInstanceAs (MorphismProperty.isomorphisms SSet.{0}).IsStableUnderFilteredColimits.{0, 0}
  have hc (X : SSet.{0}) : IsCofibrant X :=
    (isCofibrant_iff X).2 (trivialModelStructure_cofibration _ (initial.to X))
  intro hT
  obtain ⟨T, _, hΔ⟩ := (isSimplicialModelCategory_iff hc).1 hT
  have h := hΔ point 1
  let e := pointTensorIso T
  let : IsIso (T.simplexProjection point 1) := (trivialModelStructure_weakEquivalence_iff _ _).1 h
  have w : T.simplexProjection point 1 ≫ e.hom.app point = e.hom.app interval ≫ collapse :=
    e.hom.naturality collapse
  have h' : IsIso (e.hom.app interval ≫ collapse) := w ▸ inferInstance
  exact collapse_not_iso (IsIso.of_isIso_comp_left (e.hom.app interval) collapse)

end

end HigherToposTheory.Examples
