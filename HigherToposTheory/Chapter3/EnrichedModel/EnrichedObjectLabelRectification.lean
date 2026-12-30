module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation
public import Mathlib.AlgebraicTopology.ModelCategory.Cylinder

/-!
# Rectifying the labels of the adjoined enriched points

This is the relative extension step in the converse of HTT A.3.2.24
(April 2017, printed p. 868).
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits
  HomotopicalAlgebra MonoidalCategory

namespace HigherToposTheory.EnrichedModel.ObjectFirst

universe w u

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- Extend the prescribed new labels to the original target of `G`, relative
to its old source and over the given base map. The old labels are at `i₁`. -/
theorem rectifyAdjoinedLabels [ModelCategory (EnrichedCat.{w,u,w} V)]
    {A B C' D : EnrichedCat.{w,u,w} V}
    (G : A ⟶ B) [Cofibration (remaining G)]
    (p : C' ⟶ D) [Fibration p] (α : B ⟶ C') (d : B ⟶ D) (hα : α ≫ p = d)
    (s : Missing G → C') (Q : Missing G → Precylinder (point V))
    [∀ b, Cofibration (Q b).i₀] [∀ b, Cofibration (Q b).i₁]
    [∀ b, WeakEquivalence (Q b).i₁]
    (H : ∀ b, (Q b).I ⟶ C')
    (hOver : ∀ b, H b ≫ p = (Q b).π ≫ selectObject V (d.obj b.val))
    (hStart : ∀ b, (Q b).i₁ ≫ H b = selectObject V (α.obj b.val))
    (hStop : ∀ b, (Q b).i₀ ≫ H b = selectObject V (s b)) :
    ∃ α' : B ⟶ C', G ≫ α' = G ≫ α ∧ α' ≫ p = d ∧
      ∀ b : Missing G, α'.obj b.val = s b := by
  let cylinders : Option (Missing G) → EnrichedCat.{w,u,w} V
    | none => A
    | some b => (Q b).I
  let endpointLeg (e : ∀ b, point V ⟶ (Q b).I) :
      ∀ j, objectFamily G j ⟶ cylinders j
    | none => 𝟙 A
    | some b => e b
  let endpoint (e : ∀ b, point V ⟶ (Q b).I) : adjoined G ⟶ EnrichedCoproducts.obj cylinders :=
    EnrichedCoproducts.desc (objectFamily G)
      (fun j ↦ endpointLeg e j ≫ EnrichedCoproducts.ι cylinders j)
  have endpoint_ι (e : ∀ b, point V ⟶ (Q b).I) (j : Option (Missing G)) :
      EnrichedCoproducts.ι (objectFamily G) j ≫ endpoint e =
        endpointLeg e j ≫ EnrichedCoproducts.ι cylinders j :=
    EnrichedCoproducts.ι_desc _ _ j
  let start := fun b ↦ (Q b).i₁
  let stop := fun b ↦ (Q b).i₀
  let pStart := endpoint start
  let pStop := endpoint stop
  let π : EnrichedCoproducts.obj cylinders ⟶ adjoined G :=
    EnrichedCoproducts.desc cylinders
      (fun | none => old G | some b => (Q b).π ≫ newPoint G b)
  have endpoint_π (e : ∀ b, point V ⟶ (Q b).I)
      (he : ∀ b, e b ≫ (Q b).π = 𝟙 (point V)) : endpoint e ≫ π = 𝟙 (adjoined G) := by
    apply EnrichedCoproducts.hom_ext (objectFamily G)
    intro j
    rw [← Category.assoc, endpoint_ι, Category.assoc, EnrichedCoproducts.ι_desc,
      Category.comp_id]
    cases j with
    | none => exact Category.id_comp _
    | some b =>
      change e b ≫ (Q b).π ≫ newPoint G b = newPoint G b
      rw [← Category.assoc, he b, Category.id_comp]
  have hpStartπ : pStart ≫ π = 𝟙 (adjoined G) :=
    endpoint_π start fun b ↦ (Q b).i₁_π
  have hpStopπ : pStop ≫ π = 𝟙 (adjoined G) :=
    endpoint_π stop fun b ↦ (Q b).i₀_π
  have hpStart : trivialCofibrations (EnrichedCat.{w,u,w} V) pStart := by
    apply MorphismProperty.colimitsOfShape_le (J := Discrete (Option (Missing G)))
    refine MorphismProperty.colimitsOfShape.mk' (Discrete.functor (objectFamily G))
      (Discrete.functor cylinders) _ _ (adjoinedIsCoproduct G)
      (EnrichedCoproducts.cofanIsColimit cylinders) (Discrete.natTrans (fun j ↦ endpointLeg start j.as))
      ?_ pStart ?_
    · rintro ⟨j⟩
      change trivialCofibrations (EnrichedCat.{w,u,w} V) (endpointLeg start j)
      cases j with
      | none => exact mem_trivialCofibrations (𝟙 A)
      | some b => exact mem_trivialCofibrations (Q b).i₁
    · rintro ⟨j⟩
      exact endpoint_ι start j
  have : Cofibration pStart := (mem_trivialCofibrations_iff _).mp hpStart |>.1
  have : WeakEquivalence pStart := (mem_trivialCofibrations_iff _).mp hpStart |>.2

  let cylinderMap : EnrichedCoproducts.obj cylinders ⟶ C' :=
    EnrichedCoproducts.desc cylinders (fun | none => G ≫ α | some b => H b)
  have hGlue : pStart ≫ cylinderMap = remaining G ≫ α := by
    apply EnrichedCoproducts.hom_ext (objectFamily G)
    intro j
    rw [← Category.assoc, endpoint_ι, Category.assoc, EnrichedCoproducts.ι_desc]
    cases j with
    | none =>
      change 𝟙 A ≫ (G ≫ α) = old G ≫ remaining G ≫ α
      rw [Category.id_comp, old_remaining_assoc]
    | some b =>
      change (Q b).i₁ ≫ H b = newPoint G b ≫ remaining G ≫ α
      rw [hStart b, newPoint_remaining_assoc]
      exact point_ext' rfl
  have hCylinderOver : cylinderMap ≫ p = π ≫ remaining G ≫ d := by
    apply EnrichedCoproducts.hom_ext cylinders
    intro j
    rw [← Category.assoc, EnrichedCoproducts.ι_desc, ← Category.assoc,
      EnrichedCoproducts.ι_desc]
    cases j with
    | none =>
      change (G ≫ α) ≫ p = old G ≫ remaining G ≫ d
      rw [Category.assoc, hα, old_remaining_assoc]
    | some b =>
      change H b ≫ p = ((Q b).π ≫ newPoint G b) ≫ remaining G ≫ d
      rw [hOver b, Category.assoc, newPoint_remaining_assoc]
      exact congrArg ((Q b).π ≫ ·) (point_ext' rfl)

  -- The inclusion of B is the cobase change of pStart and a section of m.
  let m : pushout pStart (remaining G) ⟶ B :=
    pushout.desc (π ≫ remaining G) (𝟙 B) (by
      rw [← Category.assoc, hpStartπ, Category.id_comp, Category.comp_id])
  have hm : pushout.inr pStart (remaining G) ≫ m = 𝟙 B := pushout.inr_desc ..
  have : WeakEquivalence m := weakEquivalence_of_precomp_of_fac hm
  let fact := MorphismProperty.factorizationData
    (trivialCofibrations (EnrichedCat.{w,u,w} V)) (fibrations (EnrichedCat.{w,u,w} V)) m
  have : Cofibration fact.i := (mem_trivialCofibrations_iff _).mp fact.hi |>.1
  have : WeakEquivalence fact.i := (mem_trivialCofibrations_iff _).mp fact.hi |>.2
  have : Fibration fact.p := (fibration_iff _).mpr fact.hp
  have : WeakEquivalence fact.p := weakEquivalence_of_precomp_of_fac fact.fac

  let sqStop : CommSq (pStop ≫ pushout.inl pStart (remaining G) ≫ fact.i)
      (remaining G) fact.p (𝟙 B) := ⟨by
    rw [Category.assoc, Category.assoc, fact.fac]
    change pStop ≫ pushout.inl pStart (remaining G) ≫
      pushout.desc (π ≫ remaining G) (𝟙 B) _ = remaining G ≫ 𝟙 B
    rw [pushout.inl_desc, ← Category.assoc, hpStopπ, Category.id_comp, Category.comp_id]⟩
  obtain ⟨stopLift⟩ := (inferInstance : HasLiftingProperty (remaining G) fact.p).sq_hasLift
    sqStop |>.exists_lift

  let glued : pushout pStart (remaining G) ⟶ C' := pushout.desc cylinderMap α hGlue
  have hGluedOver : glued ≫ p = m ≫ d := by
    apply pushout.hom_ext
    · simp only [glued, m, pushout.inl_desc_assoc, Category.assoc, hCylinderOver]
    · simp only [glued, m, pushout.inr_desc_assoc, hα, Category.id_comp]
  let sqExtend : CommSq glued fact.i p (fact.p ≫ d) := ⟨by
    rw [← Category.assoc, fact.fac, hGluedOver]⟩
  obtain ⟨extension⟩ := (inferInstance : HasLiftingProperty fact.i p).sq_hasLift
    sqExtend |>.exists_lift

  -- Evaluate both lifts on the original adjoined source.
  have hRestriction : remaining G ≫ (stopLift.l ≫ extension.l) = pStop ≫ cylinderMap := by
    rw [← Category.assoc, stopLift.fac_left]
    simp only [Category.assoc, extension.fac_left, glued, pushout.inl_desc]
  refine ⟨stopLift.l ≫ extension.l, ?_, ?_, ?_⟩
  · calc
      G ≫ (stopLift.l ≫ extension.l) = old G ≫ remaining G ≫ (stopLift.l ≫ extension.l) := by
        rw [old_remaining_assoc]
      _ = old G ≫ pStop ≫ cylinderMap := by rw [hRestriction]
      _ = G ≫ α := by
        rw [← Category.assoc, endpoint_ι stop none]
        change (𝟙 A ≫ EnrichedCoproducts.ι cylinders none) ≫ cylinderMap = G ≫ α
        rw [Category.id_comp, EnrichedCoproducts.ι_desc]
  · rw [Category.assoc, extension.fac_right, ← Category.assoc, stopLift.fac_right,
      Category.id_comp]
  · intro b
    have hPoint : selectObject V b.val ≫ (stopLift.l ≫ extension.l) =
        selectObject V (s b) := by
      calc
        _ = newPoint G b ≫ remaining G ≫ (stopLift.l ≫ extension.l) := by
          rw [newPoint_remaining_assoc]
        _ = newPoint G b ≫ pStop ≫ cylinderMap := by rw [hRestriction]
        _ = selectObject V (s b) := by
          rw [← Category.assoc, endpoint_ι stop (some b)]
          change ((Q b).i₀ ≫ EnrichedCoproducts.ι cylinders (some b)) ≫ cylinderMap = _
          rw [Category.assoc, EnrichedCoproducts.ι_desc, hStop b]
    exact congrArg (fun k : point V ⟶ C' ↦ k.obj PUnit.unit) hPoint

end HigherToposTheory.EnrichedModel.ObjectFirst
