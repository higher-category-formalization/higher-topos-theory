import HigherToposTheory.Chapter1.CofibrantFunctorRepresentation
import HigherToposTheory.Chapter1.TopologicalCategoryUniverseLift
import HigherToposTheory.Chapter2.InitialFinalObjects

/-! Witnesses for `HigherToposTheory.Chapter1.CofibrantFunctorRepresentation` and
`HigherToposTheory.Chapter1.TopologicalMappingPathCategory` (HTT Remark 1.2.7.1).

(a) The simplicial set S in the example C = |C[S]| need not be an ∞-category: the inner horn
Λ[2, 1] is not a quasicategory, yet |C[Λ[2, 1]]| is cofibrant in every universe (and in the
generator form in `TopologicalCategory.{0, 0}`), and every map from N|C[Λ[2, 1]]|
to the nerve of any topological category is homotopic to the nerve of a topological functor.
Representation for |C[S]| also follows from the general cofibrant clause.

(b) The retract hypothesis is met by every isomorphism of topological categories, so
representation of all functors is invariant under isomorphism.

(c) The walking arrow [1] is cofibrant by `quillen_hasLiftingProperty_obstruction`, so it
represents all functors.

(d) The mapping-path factorization of the projection from the interval resolution onto the
commuting square [1] × [1]: the end-point functor is a trivial fibration, although the projection
itself has no section (`noSection`).

(e) The universe lift `universeLift` of `HigherToposTheory.Chapter1.TopologicalCategoryUniverseLift`.
The lift of the interval-resolution projection to any larger universe is still a weak equivalence,
and its nerve a categorical equivalence. The walking arrow is cofibrant, so its lift represents all
functors into topological categories of any larger universe, and so does the lift of |C[Λ[2, 1]]|.

(f) The universe-lift tools behind (e): the universe lift of small categories preserves pushouts,
and coherent realization of the lifted horn Λ[2, 1] is the lift of its coherent realization. -/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open HigherToposTheory.TopologicalCategory.IntervalResolution
open scoped Simplicial

universe u

namespace CofibrantFunctorRepresentationExamples

/-! (a) A source that is not an ∞-category. -/

example : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory ∧
    RepresentsFunctors (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u})) :=
  ⟨not_quasicategory_horn_two_one, representsFunctors_topologicalCoherentRealization _⟩

example : IsCofibrantObject (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u})) :=
  topologicalCoherentRealization_cofibrant _

example {X Y : TopologicalCategory.{0, 0}} (F : X ⟶ Y)
    (hF : topologicalCofibrationGenerators.rlp F) :
    HasLiftingProperty
      (emptyCategoryIsInitial.to (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{0}))) F :=
  (isCofibrantObject_iff_generators _).1 (topologicalCoherentRealization_cofibrant _) F hF

example (S : SSet.{u}) : RepresentsFunctors (topologicalCoherentRealization.obj S) :=
  representsFunctors_of_cofibrant (topologicalCoherentRealization_cofibrant S)

/-! (b) Invariance under isomorphism. -/

example {C P : TopologicalCategory.{u, u}} (e : C ≅ P) (hP : RepresentsFunctors P) :
    RepresentsFunctors C :=
  hP.of_retract e.hom e.inv e.hom_inv_id

/-! (c) The walking arrow is cofibrant, so it represents all functors. -/

example : RepresentsFunctors walkingArrow :=
  representsFunctors_of_cofibrant
    ((isCofibrantObject_iff_generators _).2 quillen_hasLiftingProperty_obstruction.1)

/-! (d) The mapping-path factorization of a projection without a section. -/

example : quillenTrivialFibrations (pathEnd projection) ∧
    pathIncl projection ≫ pathEnd projection = projection ∧
    ∀ F : commutingSquare ⟶ intervalResolution, F ≫ projection ≠ 𝟙 _ :=
  ⟨pathEnd_mem_topologicalTrivialFibrations projection projection_objHomOnto.1
      ((isGeometricEquivalence_iff_weakHomotopyEquivalence projection).1
        projection_isGeometricEquivalence).1,
    pathIncl_comp_pathEnd projection, fun F h ↦ noSection F h⟩

/-! (e) The universe lift. -/

universe v

example : IsGeometricEquivalence (universeLift.{0, v}.map projection) :=
  universeLift_map_isGeometricEquivalence projection
    ((isGeometricEquivalence_iff_weakHomotopyEquivalence projection).1
      projection_isGeometricEquivalence).1 projection_objHomOnto.1

example : SimplicialMap.IsCategoricalEquivalence
    (topologicalNerveFunctor.map (universeLift.{0, v}.map projection)) :=
  (isGeometricEquivalence_iff_topologicalNerve _).1
    (universeLift_map_isGeometricEquivalence projection
      ((isGeometricEquivalence_iff_weakHomotopyEquivalence projection).1
        projection_isGeometricEquivalence).1 projection_objHomOnto.1)

noncomputable example (x y : walkingArrow) :
    homSpace (C := universeLift.{0, v}.obj walkingArrow) (universeLiftObjEquiv _ x)
      (universeLiftObjEquiv _ y) ≃ₜ homSpace x y :=
  universeLiftHomHomeomorph _ x y

example (hA : RepresentsFunctors (universeLift.{0, v}.obj
      (topologicalCoherentRealization.obj (topologicalNerveFunctor.obj walkingArrow)))) :
    RepresentsFunctors (universeLift.{0, v}.obj walkingArrow) :=
  representsFunctors_universeLift_of_cofibrant_of_realization
    ((isCofibrantObject_iff_generators _).2 quillen_hasLiftingProperty_obstruction.1) hA

example : RepresentsFunctors (universeLift.{0, v}.obj walkingArrow) :=
  representsFunctors_universeLift_of_cofibrant
    ((isCofibrantObject_iff_generators _).2 quillen_hasLiftingProperty_obstruction.1)

/-- Unfolded: every map from the nerve of the lifted walking arrow to the nerve of a topological
category in universe 1 is homotopic to the nerve of a topological functor. -/
example (D : TopologicalCategory.{1, 1})
    (g : topologicalNerveFunctor.obj (universeLift.{0, 1}.obj walkingArrow) ⟶
      topologicalNerveFunctor.obj D) :
    ∃ F : universeLift.{0, 1}.obj walkingArrow ⟶ D,
      AreHomotopic (topologicalNerveFunctor.map F) g :=
  representsFunctors_universeLift_of_cofibrant
    ((isCofibrantObject_iff_generators _).2 quillen_hasLiftingProperty_obstruction.1) D g

example : RepresentsFunctors
    (universeLift.{u, v}.obj (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u}))) :=
  representsFunctors_universeLift_topologicalCoherentRealization _

noncomputable example : universeLift.{u, v}.obj
      (topologicalCoherentRealization.obj (Λ[2, 1] : SSet.{u})) ≅
    topologicalCoherentRealization.obj ((SSet.uliftFunctor.{v, u}).obj Λ[2, 1]) :=
  universeLiftCoherentRealizationIso _

/-! (f) The universe-lift tools. -/

example : Limits.PreservesColimitsOfShape Limits.WalkingSpan Cat.uliftFunctor.{1, 0} :=
  inferInstance

example : Limits.PreservesColimitsOfShape Limits.WalkingSpan simplicialCategoryULift.{1, 0} :=
  inferInstance

noncomputable example : coherentRealization.obj ((SSet.uliftFunctor.{v, u}).obj Λ[2, 1]) ≅
    simplicialCategoryULift.{v, u}.obj (coherentRealization.obj (Λ[2, 1] : SSet.{u})) :=
  coherentRealizationULiftIso.app _

end CofibrantFunctorRepresentationExamples
