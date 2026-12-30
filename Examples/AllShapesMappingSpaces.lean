import HigherToposTheory.Chapter5.AllShapesTargets
import HigherToposTheory.Chapter5.AllShapesPosetMaps
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.AllShapes
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace AllShapesWitness

/-- The four-element powerset lattice has all ambient colimits. -/
private theorem powersetColimits :
    AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet) (nerve (Set Bool)) :=
  admitsAllColimits_iff_completeLatticeNerve.2
    ⟨Set Bool, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩

/-- In this genuine four-object example the two alternatives for mapping
spaces are detected by the original subset relation at the specified endpoints. -/
example (s t : Set Bool) :
    let x := (nerveEquiv.symm s : (nerve (Set Bool)) _⦋0⦌)
    let y := (nerveEquiv.symm t : (nerve (Set Bool)) _⦋0⦌)
    (s ⊆ t → HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from (rightMappingSpace (C := nerve (Set Bool)) x y))) ∧
    (¬ s ⊆ t → Nonempty (IsInitial (rightMappingSpace (C := nerve (Set Bool)) x y))) := by
  dsimp only
  let x : (nerve (Set Bool)) _⦋0⦌ := nerveEquiv.symm s
  let y : (nerve (Set Bool)) _⦋0⦌ := nerveEquiv.symm t
  let := rightMappingSpace_kanComplex (C := nerve (Set Bool)) x y
  have h := isHomotopyTruncated_neg_one_iff.1
    (rightMappingSpace_negOne_of_admitsAllColimits powersetColimits x y)
  constructor
  · intro hst
    exact h.resolve_left fun hi ↦ (nonempty_isInitial_iff_isEmpty.1 hi).false
      ((rightMappingSpaceEdgeEquiv (X := nerve (Set Bool)) x y).symm (nerve.homEquiv.symm (homOfLE hst)))
  · intro hst
    apply nonempty_isInitial_iff_isEmpty.2
    exact ⟨fun v ↦ hst (leOfHom (nerve.homEquiv ((rightMappingSpaceEdgeEquiv (X := nerve (Set Bool)) x y) v)))⟩

/-- Even on complete lattices, a monotone map can fail the empty-colimit test. -/
example : ¬ PreservesColimitsIndexedBy (⊤ : ObjectProperty SSet)
    (nerveMap (OrderHom.const (Set Bool) (Set.univ : Set Bool)).monotone.functor) := by
  intro h
  have he := (preservesAllColimits_nerve_iff_map_sSup _).1 h ∅
  rw [posetNerveOrderHom_nerveMap] at he
  have hf : (false : Bool) ∈ (∅ : Set Bool) := by
    simpa using congrArg (fun U : Set Bool ↦ false ∈ U) he
  exact hf

end AllShapesWitness
