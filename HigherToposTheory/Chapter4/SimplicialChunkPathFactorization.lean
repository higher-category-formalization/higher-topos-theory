module

public import HigherToposTheory.Chapter4.EnrichedChunkPathObject
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramSimplicialChunk
import all HigherToposTheory.Chapter4.SimplicialChunk
import all HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# The path factorization from the finite product clause

The binary span construction uses the same enriched factorization choice
that closes a simplicial chunk under finite product families.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.SimplicialArrowFactorization

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {U : ObjectProperty A}

local notation "Diagram" => EnrichedFunctorCategory SSet (Span U) A

private def spanValue (F : EnrichedFunctor SSet.{s} (Span U) U.FullSubcategory) : Diagram :=
  EnrichedFunctorCategory.of {
    obj x := (F.obj x).obj
    map := F.map
    map_id := F.map_id
    map_comp := F.map_comp }

private def branch : Fin 2 → Diagram :=
  Fin.cases (spanValue Span.leftFunctor) (fun _ ↦ spanValue Span.rightFunctor)

private def leftLeg :
    spanValue (Span.apexFunctor (U := U)) ⟶ spanValue Span.leftFunctor :=
  homOfOrdinaryComponents (fun x ↦ x.l) (fun x y ↦ Span.comm_left x y)

private def rightLeg :
    spanValue (Span.apexFunctor (U := U)) ⟶ spanValue Span.rightFunctor :=
  homOfOrdinaryComponents (fun x ↦ x.r) (fun x y ↦ Span.comm_right x y)

omit [ModelCategory A] in
private theorem component_leftLeg (x : Span U) : component leftLeg x = x.l := by
  rw [leftLeg, component_homOfOrdinaryComponents]

omit [ModelCategory A] in
private theorem component_rightLeg (x : Span U) : component rightLeg x = x.r := by
  rw [rightLeg, component_homOfOrdinaryComponents]

private def leg (j : Fin 2) : spanValue (Span.apexFunctor (U := U)) ⟶ branch j :=
  Fin.cases (motive := fun j ↦ spanValue (Span.apexFunctor (U := U)) ⟶ branch j)
    leftLeg (fun _ ↦ rightLeg) j

variable (T : EnrichedTensors SSet.{s} A)

private abbrev spanProduct := familyProduct T 2 (branch (U := U))

private def spanProductIso (x : Span U) :
    (spanProduct (U := U) T).cone.pt.toEnrichedFunctor.obj x ≅ x.left.obj ⨯ x.right.obj := by
  let Y (j : Fin 2) := ((branch (U := U)) j).toEnrichedFunctor.obj x
  change (∏ᶜ Y) ≅ x.left.obj ⨯ x.right.obj
  let π : ∀ j : Fin 2, x.left.obj ⨯ x.right.obj ⟶ Y j :=
    Fin.cases (motive := fun j ↦ x.left.obj ⨯ x.right.obj ⟶ Y j) prod.fst (fun _ ↦ prod.snd)
  refine ⟨prod.lift (Pi.π Y 0) (Pi.π Y 1), Pi.lift π, ?_, ?_⟩
  · apply Pi.hom_ext
    intro j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      exact prod.lift_fst _ _
    · rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
      fin_cases k
      exact prod.lift_snd _ _
  · apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Pi.lift_comp_π, Category.id_comp]
      rfl
    · rw [Category.assoc, prod.lift_snd, Pi.lift_comp_π, Category.id_comp]
      rfl

private theorem spanProduct_projection (x : Span U) (j : Fin 2) :
    component ((spanProduct (U := U) T).cone.π.app ⟨j⟩) x =
      Pi.π (fun k ↦ ((branch (U := U)) k).toEnrichedFunctor.obj x) j := by
  unfold spanProduct familyProduct pointwiseLimitCone
  rw [component_homOfOrdinaryComponents]
  rfl

private theorem spanProductIso_fst (x : Span U) :
    (spanProductIso T x).hom ≫ prod.fst =
      component ((spanProduct (U := U) T).cone.π.app ⟨0⟩) x := by
  rw [spanProduct_projection]
  exact prod.lift_fst _ _

private theorem spanProductIso_snd (x : Span U) :
    (spanProductIso T x).hom ≫ prod.snd =
      component ((spanProduct (U := U) T).cone.π.app ⟨1⟩) x := by
  rw [spanProduct_projection]
  exact prod.lift_snd _ _

/-- The binary map of the original path object, obtained by factoring
the finite fan with its two original legs. -/
def SimplicialChunk.pathProductFactorization (K : SimplicialChunk U) :
    ProductFactorization.{s} U := by
  let F := spanValue (Span.apexFunctor (U := U))
  let q := familyProductMap T 2 branch F leg
  let d := K.factorProductFamily 2 branch F T leg (fun x ↦ x.apex.property) (fun j x ↦ by
    refine Fin.cases x.left.property (fun _ ↦ x.right.property) j)
  let H := middleIn U d.val d.property
  let p (x : Span U) := component d.val.right x ≫ (spanProductIso T x).hom
  refine ⟨H, component d.val.left, p, ?_, d.val.left_mem, ?_, ?_, ?_, ?_⟩
  · intro x
    have e := congrArg (fun g ↦ component g x) d.val.factors
    rw [component_comp] at e
    have hq (j : Fin 2) :
        component q x ≫ component ((spanProduct (U := U) T).cone.π.app ⟨j⟩) x =
          component (leg j) x := by
      have h := (spanProduct (U := U) T).isLimit.fac
        (Cone.mk F (Discrete.natTrans fun j ↦ leg j.as)) ⟨j⟩
      exact (component_comp _ _ x).symm.trans (congrArg (fun g ↦ component g x) h)
    apply prod.hom_ext
    · rw [Category.assoc, show p x ≫ prod.fst = _ by
        rw [Category.assoc, spanProductIso_fst], ← Category.assoc, e, hq 0]
      exact (component_leftLeg x).trans (prod.lift_fst _ _).symm
    · rw [Category.assoc, show p x ≫ prod.snd = _ by
        rw [Category.assoc, spanProductIso_snd], ← Category.assoc, e, hq 1]
      exact (component_rightLeg x).trans (prod.lift_snd _ _).symm
  · intro x
    let : Fibration (component d.val.right x) := (fibration_iff _).2 (d.val.right_mem x)
    change Fibration (component d.val.right x ≫ (spanProductIso T x).hom)
    infer_instance
  · exact component_naturality d.val.left
  · intro x y
    have e := component_naturality (d.val.right ≫ (spanProduct (U := U) T).cone.π.app ⟨0⟩) x y
    simp only [component_comp] at e
    simpa only [p, Category.assoc, spanProductIso_fst] using! e
  · intro x y
    have e := component_naturality (d.val.right ≫ (spanProduct (U := U) T).cone.π.app ⟨1⟩) x y
    simp only [component_comp] at e
    simpa only [p, Category.assoc, spanProductIso_snd] using! e

end

end HigherToposTheory.StrictSimplicialDiagrams
