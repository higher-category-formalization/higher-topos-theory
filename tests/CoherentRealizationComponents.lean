import HigherToposTheory
import Mathlib.CategoryTheory.CodiscreteCategory

open CategoryTheory Limits HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u

namespace CoherentComponentsTests
noncomputable section

-- A functor on the vertex category descends uniquely if it equates the two endpoints.
example (C : SmallSimplicialCategory.{u}) (D : Cat.{u, u})
    (F : degreeCat C (op ⦋0⦌) ⟶ D)
    (h : componentFace C 1 ≫ F = componentFace C 0 ≫ F) :
    ∃! G : simplicialComponentFunctor.obj C ⟶ D, (componentProjection C).toCatHom ≫ G = F := by
  let s : Cofork (componentFace C 1) (componentFace C 0) := Cofork.ofπ F h
  let p := componentCoforkIsColimit C
  refine ⟨p.desc s, p.fac s .one, ?_⟩
  intro G hg
  apply Cofork.IsColimit.hom_ext p
  exact hg.trans (p.fac s .one).symm

-- The non-Kan interval detects that a constant map cannot hit the other isomorphism class.
private abbrev I : SSet.{0} := Δ[1]
private def v (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private def zero : I ⟶ I := SSet.const (v 0)
private def readOrder : I.HomotopyCategory ⥤ ULift.{0} (Fin 2) :=
  SSet.Truncated.HomotopyCategory.descOfTruncation
    ((truncation 2).map (stdSimplex.isoNerve 1).hom)

example : ¬ SimplicialFunctor.IsEssentiallySurjective (coherentRealization.map zero) := by
  rw [coherentRealization_isEssentiallySurjective_iff]
  intro h
  obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage (HomotopyCategory.mk (v 1))
  induction x using HomotopyCategory.rec with
  | mk x =>
    have k := leOfHom (readOrder.map e.inv)
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) k

-- Both vertices are isomorphic in this nerve. Constant maps can be essentially
-- surjective here even when the underlying map on vertices misses one.
private abbrev pair := Codiscrete Bool
private def first : pair ⥤ pair := (Functor.const _).obj (Codiscrete.mk false)
private def collapse : nerve pair ⟶ nerve pair := nerveMap first

example : SimplicialFunctor.IsEssentiallySurjective (coherentRealization.map collapse) ∧
    ¬ Function.Surjective (collapse.app (op ⦋0⦌)) := by
  refine ⟨(coherentRealization_isEssentiallySurjective_iff collapse).2 ?_, ?_⟩
  · let E := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of pair))
    constructor
    intro y
    exact ⟨y, ⟨E.functor.preimageIso (Codiscrete.iso _ _)⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := h (nerveEquiv.symm (Codiscrete.mk true))
    exact Bool.false_ne_true (congrArg (fun a ↦ (nerveEquiv a).as) hx)

-- The comparison agrees with the fixed object labels on both endpoints.
example (i : Fin 2) :
    (coherentRealizationComponentsIso.hom.app I).toFunctor.obj
      (of.{0} (coherentRealizationObjectsIso.inv.app I (v i))) = HomotopyCategory.mk (v i) :=
  coherentRealizationComponentsIso_vertex _

#print axioms HigherToposTheory.componentCoforkIsColimit
#print axioms HigherToposTheory.coherentRealizationComponentsIso
#print axioms HigherToposTheory.coherentRealization_isEssentiallySurjective_iff

end
end CoherentComponentsTests
