module

import HigherToposTheory.Chapter7.OrdinarySiteSheaves

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.OrdinaryTruncatedPresheaves HigherToposTheory.OrdinarySiteSheaves
open scoped Simplicial

namespace HigherToposTheory.Examples.OrdinarySiteSheaves

noncomputable section

private def K : CategoryTheory.GrothendieckTopology Bool := ⊤
private abbrev J := ordinaryTopologyOnHomotopy Bool K
private abbrev C := (nerve Bool).HomotopyCategory
private abbrev c : C := HomotopyCategory.mk (nerveEquiv.symm true)
private def singletonPresheaf : Cᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
private def emptyPresheaf : Cᵒᵖ ⥤ Type := (Functor.const _).obj PEmpty

private theorem botCover : (⊥ : Sieve c) ∈ J c := by
  change (⊥ : Sieve c) ∈ (grothendieckTopologyEquivOfEquivalence
    (nerveOrdinaryEquivalence Bool)).symm K c
  rw [transportedTopology_eq_induced, Functor.mem_inducedTopology_iff_of_isCoverDense]
  trivial

private theorem singleton_isSheaf : Presheaf.IsSheaf J singletonPresheaf :=
  Presheaf.isSheaf_of_isTerminal J Types.isTerminalPUnit

/-- The empty presheaf fails the actual ordinary descent test at the empty covering sieve. -/
private theorem empty_not_sheaf : ¬ Presheaf.IsSheaf J emptyPresheaf := by
  intro h
  have hb := (ordinarySheaf_iff_bijective J emptyPresheaf).1 h c ⊥ botCover
  let t : (⊥ : Sieve c).functor ⟶ emptyPresheaf :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.property
      naturality := by
        intro X Y f
        ext x
        exact False.elim x.property }
  obtain ⟨g, _⟩ := hb.surjective t
  exact PEmpty.elim (CategoryTheory.yonedaEquiv g)

/-- On the chaotic ordinary site Bool, the actual zero-truncated space-presheaf model of the
singleton ordinary presheaf is local, while that of the empty ordinary presheaf is not. Both
models are actual objects of the Book equivalence and the topology is the original nerve
bijection of the site. -/
example : ∃ (U V : TruncatedPresheaves Bool),
    Nonempty ((ordinaryPresheaf Bool).obj U ≅ singletonPresheaf) ∧
    Nonempty ((ordinaryPresheaf Bool).obj V ≅ emptyPresheaf) ∧
    localProperty Bool J U ∧ ¬ localProperty Bool J V ∧
    topology Bool J = (infinityGrothendieckTopologyNerveEquiv Bool).symm K := by
  let e := ordinaryPresheafEquivalence Bool
  let U := e.inverse.obj singletonPresheaf
  let V := e.inverse.obj emptyPresheaf
  have hU : (ordinaryPresheaf Bool).obj U ≅ singletonPresheaf := by
    rw [← ordinaryPresheafEquivalence_functor]
    exact e.counitIso.app singletonPresheaf
  have hV : (ordinaryPresheaf Bool).obj V ≅ emptyPresheaf := by
    rw [← ordinaryPresheafEquivalence_functor]
    exact e.counitIso.app emptyPresheaf
  refine ⟨U, V, ⟨hU⟩, ⟨hV⟩, ?_, ?_, topology_ordinary Bool K⟩
  · exact (localProperty_iff_isSheaf Bool J U).2 ((Presheaf.isSheaf_of_iso_iff hU).2 singleton_isSheaf)
  · intro h
    exact empty_not_sheaf ((Presheaf.isSheaf_of_iso_iff hV).1 ((localProperty_iff_isSheaf Bool J V).1 h))

end

end HigherToposTheory.Examples.OrdinarySiteSheaves
