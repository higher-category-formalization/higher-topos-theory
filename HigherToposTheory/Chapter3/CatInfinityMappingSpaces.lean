module

public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CatInfinity
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Mapping spaces of the ∞-category of ∞-categories

By [HTT Definition 3.0.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=162), `Cat∞` is the
coherent nerve of a simplicial category, whose Hom from `X` to `Y` is the largest Kan complex in
`Fun(X, Y)`. So this Kan complex is a model for the mapping space from `X` to `Y` in `Cat∞`.

- `catInfinity.edgeToFunctor`: the functor `X ⟶ Y` underlying an edge. This is a bijection
  (`catInfinity.edgeToFunctor_bijective`).
- `catInfinity.coreToRightMappingSpace`: the canonical map from the largest Kan complex in
  `Fun(X, Y)` to `Hom^R(X, Y)`. It is a homotopy equivalence
  (`catInfinity.hasSimplicialHomotopyInverse_coreToRightMappingSpace`), and it sends a functor to
  the corresponding edge (`catInfinity.rightMappingSpaceEdgeEquiv_coreToRightMappingSpace`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory.catInfinity

noncomputable section

/-- The functor underlying an edge of `Cat∞`. -/
@[expose] def edgeToFunctor {x y : catInfinity.{u} _⦋0⦌} (e : Edge x y) :
    (vertexEquiv x).1 ⟶ (vertexEquiv y).1 :=
  edgeEquiv _ _ e.toCoherentNerveEdge

/-- The edges of `Cat∞` from `x` to `y` are the functors. -/
theorem edgeToFunctor_bijective (x y : catInfinity.{u} _⦋0⦌) :
    Function.Bijective (edgeToFunctor : Edge x y → _) :=
  (edgeEquiv _ _).bijective.comp
    ⟨Edge.toCoherentNerveEdge_injective, Edge.toCoherentNerveEdge_surjective⟩

/-- A functor as a vertex of the core of the functor category. -/
@[expose] def coreVertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    (equivalenceCore ((ihom X).obj Y) : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv X Y f, vertex_mem_equivalenceCore _⟩

/-- The canonical map from the core of `Fun(x, y)` to the right mapping space of `Cat∞`. -/
def coreToRightMappingSpace (x y : catInfinity.{u} _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (equivalenceCore ((ihom (vertexEquiv x).1).obj
      (vertexEquiv y).1) : SSet.{u}) ⟶ rightMappingSpace x y :=
  (homIsoULiftEquivalenceCore _ _).inv ≫ homToRightMappingSpace x y

/-- The core of `Fun(x, y)` is a model for the mapping space of `Cat∞`. -/
theorem hasSimplicialHomotopyInverse_coreToRightMappingSpace (x y : catInfinity.{u} _⦋0⦌) :
    HasSimplicialHomotopyInverse (coreToRightMappingSpace x y) := by
  have : (coherentNerveVertexEquiv catInfinitySimplicial.{u} x ⟶[SSet.{u + 1}]
      coherentNerveVertexEquiv catInfinitySimplicial.{u} y).KanComplex := kanComplex_hom _ _
  have h := hasSimplicialHomotopyInverse_homToRightMappingSpace x y
  have : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  have := (vertexEquiv y).2
  have : ((ihom (vertexEquiv x).1).obj (vertexEquiv y).1).Quasicategory := quasicategory_ihom _ _
  have := equivalenceCore_kanComplex ((ihom (vertexEquiv x).1).obj (vertexEquiv y).1)
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at h ⊢
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) h

/-- The comparison of the enriched Hom with the core of `Fun(C, D)`, on vertices. -/
private theorem homIsoULiftEquivalenceCore_app_vertex {C D : SmallQuasicategory.{u}}
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    (homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) v =
      ULift.up (coreVertex (homVertexEquiv C D v)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (homIsoULiftEquivalenceCore_hom_comp C D) (op ⦋0⦌)) v
  rw [homInclusion_app_vertex] at h
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
    (inferInstance : Mono (simplicialULiftExpComparison.{u, u + 1} C.1 D.1)) (op ⦋0⦌))
  exact ULift.down_injective (Subtype.ext (congrArg ULift.down
    (hinj (h.trans (simplicialULiftExpComparison_vertex _).symm))))

/-- The canonical map sends a functor to the edge of `Cat∞` which it defines. -/
theorem rightMappingSpaceEdgeEquiv_coreToRightMappingSpace {x y : catInfinity.{u} _⦋0⦌}
    (e : Edge x y) : rightMappingSpaceEdgeEquiv x y ((coreToRightMappingSpace x y).app (op ⦋0⦌)
      (ULift.up (coreVertex (edgeToFunctor e)))) = e := by
  have h := homIsoULiftEquivalenceCore_app_vertex
    (coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge)
  have h' : (homIsoULiftEquivalenceCore _ _).inv.app (op ⦋0⦌)
      (ULift.up (coreVertex (edgeToFunctor e))) =
        coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge :=
    (congrArg _ h.symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (homIsoULiftEquivalenceCore _ _).hom_inv_id (op ⦋0⦌)) _)
  refine Eq.trans (congrArg _ ?_) (rightMappingSpaceEdgeEquiv_homToRightMappingSpace e)
  exact congrArg ((homToRightMappingSpace x y).app (op ⦋0⦌)) h'

end

end HigherToposTheory.catInfinity
