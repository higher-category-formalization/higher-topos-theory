module

public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Restriction along a finite-limit completion with relations

The provider is the finite-rank, same-universe instance of the dual of
[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628).
Its inputs are arbitrary families of finite cones in one small category.
When used for Lemma 6.3.4.4 the family is given by the original cocone legs.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

/-- Precomposition restricted to two full functor subcategories. -/
def restrictFunctors {C D E : SSet.{u}} (F : C ⟶ D)
    {P : (D ⟶ E) → Prop} {Q : (C ⟶ E) → Prop} (h : ∀ G, P G → Q (F ≫ G)) :
    (functorSubcategory D E P : SSet.{u}) ⟶ (functorSubcategory C E Q : SSet.{u}) :=
  Subcomplex.lift ((functorSubcategory D E P).ι ≫ (pre F).app E)
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      change Q ((functionSpaceVertexEquiv C E).symm
        (((pre F).app E).app (op ⦋0⦌) z.val))
      have hv := functionSpaceVertexEquiv_pre F ((functionSpaceVertexEquiv D E).symm z.val)
      rw [Equiv.apply_symm_apply] at hv
      rw [hv, Equiv.symm_apply_apply]
      exact h _ ((mem_fullSubcategory_obj_zero _ z.val).1 z.property))

@[reassoc]
theorem restrictFunctors_ι {C D E : SSet.{u}} (F : C ⟶ D)
    {P : (D ⟶ E) → Prop} {Q : (C ⟶ E) → Prop} (h : ∀ G, P G → Q (F ≫ G)) :
    restrictFunctors F h ≫ (functorSubcategory C E Q).ι =
      (functorSubcategory D E P).ι ≫ (pre F).app E :=
  Subcomplex.lift_ι _ _

/-- Convert the fully faithful and essential-image formulation of the
completion theorem to the equivalence of the two literal full subcategories. -/
theorem categoricalEquivalences_restrictFunctors_of_essImage {C D E : SSet.{u}}
    [E.Quasicategory] (F : C ⟶ D) {P : (D ⟶ E) → Prop} {Q : (C ⟶ E) → Prop}
    (h : ∀ G, P G → Q (F ≫ G))
    (hFF : SimplicialMap.IsFullyFaithful ((functorSubcategory D E P).ι ≫ (pre F).app E))
    (hImage : ∀ G : C ⟶ E,
      (mapHomotopyCategory ((functorSubcategory D E P).ι ≫ (pre F).app E)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv C E G)) ↔ Q G) :
    categoricalEquivalences (restrictFunctors F h) := by
  let f := (functorSubcategory D E P).ι ≫ (pre F).app E
  let : ((ihom C).obj E).Quasicategory := quasicategory_ihom _ _
  let : ((ihom D).obj E).Quasicategory := quasicategory_ihom _ _
  let : (functorSubcategory D E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hObj : essentialImageProperty f =
      (fun z ↦ Q ((functionSpaceVertexEquiv C E).symm (HomotopyCategory.objEquiv z))) := by
    funext z
    apply propext
    change essentialImageProperty f (HomotopyCategory.mk (HomotopyCategory.objEquiv z)) ↔ _
    have h' := hImage ((functionSpaceVertexEquiv C E).symm (HomotopyCategory.objEquiv z))
    rwa [Equiv.apply_symm_apply] at h'
  have hEq : essentialImageSubcategory f = functorSubcategory C E Q :=
    congrArg (fullSubcategory _) hObj
  let j := toEssentialImage f ≫ (Subcomplex.eqToIso hEq).hom
  have hj : j = restrictFunctors F h := by
    apply (cancel_mono (functorSubcategory C E Q).ι).1
    rw [restrictFunctors_ι, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
      toEssentialImage_ι]
  exact hj ▸ categoricalEquivalences.comp_mem _ _
    (toEssentialImage_isCategoricalEquivalence f hFF).categoricalEquivalences
    (categoricalEquivalences.of_isIso _)

/-- Exactness for an arbitrary family of opposite finite-limit relations. -/
def SendsRelationsToLimits {C E : SSet.{u}} {I : Type u} {K : I → SSet.{u}}
    (r : ∀ i, simplicialRightCone (K i) ⟶ C.op) (G : C ⟶ E) : Prop :=
  ∀ i, IsColimitDiagram (r i ≫ opFunctor.map G)

theorem SendsRelationsToLimits.comp {C D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    {I : Type u} {K : I → SSet.{u}} [∀ i, (K i).Finite]
    (r : ∀ i, simplicialRightCone (K i) ⟶ C.op) {F : C ⟶ D} (hF : SendsRelationsToLimits r F)
    (hD : AdmitsFiniteColimits D.op) {G : D ⟶ E} (hG : PreservesFiniteLimitDiagrams G) :
    SendsRelationsToLimits r (F ≫ G) := by
  intro i
  have h := (preservesFiniteLimitDiagrams_iff_op hD G).1 hG (K i) _ (hF i)
  exact (congrArg (IsColimitDiagram (K := K i))
    ((Category.assoc (r i) (opFunctor.map F) (opFunctor.map G)).trans
      (congrArg (r i ≫ ·) (Functor.map_comp opFunctor F G).symm))).mp h

/-- The portion of the dual of 6.3.4.2 needed here. It asks for a completion
in the source universe at finite shapes and tests against targets in that
same universe. Both the relations and the restriction map are specified. -/
def HasFiniteLimitCompletionsWithRelations : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (I : Type u) (K : I → SSet.{u}) [∀ i, (K i).Finite]
    (r : ∀ i, simplicialRightCone (K i) ⟶ C.op),
    ∃ (D : SSet.{u}) (hDq : D.Quasicategory) (F : C ⟶ D)
      (hD : AdmitsFiniteColimits D.op) (hF : SendsRelationsToLimits (K := K) r F),
      letI := hDq
      ∀ (E : SSet.{u}) [E.Quasicategory] (_ : AdmitsFiniteColimits E.op),
        categoricalEquivalences (restrictFunctors (E := E) F
          (P := PreservesFiniteLimitDiagrams) (Q := SendsRelationsToLimits (K := K) r)
          (fun G hG ↦ SendsRelationsToLimits.comp r hF hD (G := G) hG))

/-- The stagewise test identifies the target of the *actual* precomposition
map. In this formulation the equivalence comes from the completion with
the supplied relations on the colimit of the underlying diagram. -/
theorem exists_completion_of_colimitLegs (hCompletion : HasFiniteLimitCompletionsWithRelations.{u})
    {I : Type u} {A : I → SSet.{u}} [∀ i, (A i).Quasicategory] {C : SSet.{u}} [C.Quasicategory]
    (φ : ∀ i, A i ⟶ C) (hA : ∀ i, AdmitsFiniteColimits (A i).op) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (F : C ⟶ D)
      (_ : AdmitsFiniteColimits D.op)
      (hLegs : ∀ i, PreservesFiniteLimitDiagrams (φ i ≫ F)),
      ∀ (E : SSet.{u}) [E.Quasicategory] (_ : AdmitsFiniteColimits E.op),
        categoricalEquivalences
          (restrictFunctors (E := E) F (P := PreservesFiniteLimitDiagrams) (Q := fun G ↦ ∀ i, PreservesFiniteLimitDiagrams (φ i ≫ G))
            (fun G hG i ↦ (Category.assoc (φ i) F G) ▸ (hLegs i).comp hG)) := by
  obtain ⟨D, hDq, F, hD, hF, hUP⟩ :=
    hCompletion C (RelationIndex A) relationShape (oppositeRelation φ)
  let : D.Quasicategory := hDq
  have hLegs := (sends_oppositeRelations_iff_stagewiseLeftExact φ hA F).1 hF
  refine ⟨D, hDq, F, hD, hLegs, fun E _ hE ↦ ?_⟩
  have hQ : (fun G : C ⟶ E ↦ SendsRelationsToLimits (K := relationShape) (oppositeRelation φ) G) =
      (fun G ↦ ∀ i, PreservesFiniteLimitDiagrams (φ i ≫ G)) :=
    funext fun G ↦ propext (sends_oppositeRelations_iff_stagewiseLeftExact φ hA G)
  have transport (Q : (C ⟶ E) → Prop)
      (hEq : (fun G ↦ SendsRelationsToLimits (K := relationShape) (oppositeRelation φ) G) = Q)
      (hR : ∀ G, PreservesFiniteLimitDiagrams G → Q (F ≫ G)) :
      categoricalEquivalences (restrictFunctors F hR) := by
    subst Q
    exact hUP E hE
  exact transport _ hQ _

end
end HigherToposTheory.FiniteLimitColimit
