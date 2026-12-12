import HigherToposTheory
import LeanFormalizations.Quasicategories.RightMappingSpaces
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory HigherToposTheory SSet Opposite
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u v w

namespace CoherentHomsTests
noncomputable section

-- In the inner horn the two composable edges yield an ordinary arrow, but
-- there is no single edge between those endpoints.
private abbrev K : SSet.{u} := (horn 2 1).toSSet

private def v (i : Fin 3) : K.{u} _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [horn_obj_zero 0 1]; exact Set.mem_univ _⟩

private def e₀₁ : Edge (v.{u} 0) (v 1) :=
  Edge.mk (SSet.yonedaEquiv horn₂₁.ι₀₁)
    (Subtype.ext (stdSimplex.obj₀Equiv.injective rfl))
    (Subtype.ext (stdSimplex.obj₀Equiv.injective rfl))

private def e₁₂ : Edge (v.{u} 1) (v 2) :=
  Edge.mk (SSet.yonedaEquiv horn₂₁.ι₁₂)
    (Subtype.ext (stdSimplex.obj₀Equiv.injective rfl))
    (Subtype.ext (stdSimplex.obj₀Equiv.injective rfl))

private theorem noEdge (e : Edge (v.{u} 0) (v 2)) : False := by
  have h₀ : e.edge.val 0 = 0 :=
    congrArg (fun x ↦ stdSimplex.obj₀Equiv x.val) e.src_eq
  have h₂ : e.edge.val 1 = 2 :=
    congrArg (fun x ↦ stdSimplex.obj₀Equiv x.val) e.tgt_eq
  obtain ⟨j, hj, h⟩ := (mem_horn_iff_notMem_range e.edge.val 1).1 e.edge.property
  fin_cases j
  · exact h ⟨0, h₀⟩
  · exact hj rfl
  · exact h ⟨1, h₂⟩

-- In every geometric localization there is not even a morphism in this
-- direction. Thus the two localized objects cannot be isomorphic.
example {H : Type v} [Category.{w} H] (L : SSet.{u} ⥤ H)
    [L.IsLocalization simplicialGeometricWeakEquivalences] :
    IsEmpty (L.obj (realizedHom coherentRealization coherentRealizationObjectsIso (v 0) (v 2)) ⟶
      L.obj (rightMappingSpace (v 0) (v 2))) := by
  constructor
  intro g
  let a := (localizedCoherentHomEquiv L (v 0) (v 2)).symm
    (HomotopyCategory.homMk e₀₁ ≫ HomotopyCategory.homMk e₁₂)
  obtain ⟨b, _⟩ := π₀.mk_surjective ((localizedSimplexEquiv L ⦋0⦌ _).symm (a ≫ g))
  apply noEdge
  exact LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (v 0) (v 2)
    ((rightMappingSpaceIso _ _).hom.app _ b)

-- A constant map would have to lift an identity to a backwards arrow.
private abbrev I : SSet.{0} := Δ[1]
private def t (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private def collapse : I ⟶ I := SSet.const (t 0)
private def readOrder : I.HomotopyCategory ⥤ ULift.{0} (Fin 2) :=
  SSet.Truncated.HomotopyCategory.descOfTruncation
    ((truncation 2).map (stdSimplex.isoNerve 1).hom)

example : ¬ SimplicialMap.IsFullyFaithful collapse := by
  intro h
  obtain ⟨ff⟩ := h.ordinary
  let e := ff.preimage (X := HomotopyCategory.mk (t 1)) (Y := HomotopyCategory.mk (t 0))
    (𝟙 (HomotopyCategory.mk (t 0)))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (readOrder.map e))

#print axioms HigherToposTheory.SimplicialMap.isFullyFaithful_iff
#print axioms HigherToposTheory.localizedCoherentHomEquiv_naturality
#print axioms HigherToposTheory.SimplicialMap.IsFullyFaithful.isEquivalence_iff

end
end CoherentHomsTests
