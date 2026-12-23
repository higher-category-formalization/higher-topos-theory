module

public import HigherToposTheory.Chapter3.MarkedPresheafPresentability
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
public import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.CartesianPushoutProducts

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

/-- Projective weak equivalences of the original marked diagrams. -/
@[expose] def projectiveWeakEquivalences (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  fun _ _ f ↦ ∀ b : B, MarkedSSet.absoluteCartesianEquivalences (component f b)

instance : (projectiveWeakEquivalences B).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg x := by
    change MarkedSSet.absoluteCartesianEquivalences ((evaluate x).map (f ≫ g))
    rw [Functor.map_comp]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hf x) (hg x)
  of_precomp f g hf hfg x := by
    apply MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _ (hf x)
    change MarkedSSet.absoluteCartesianEquivalences ((evaluate x).map f ≫ (evaluate x).map g)
    rw [← CategoryTheory.Functor.map_comp]
    exact hfg x
  of_postcomp f g hg hfg x := by
    apply MarkedSSet.absoluteCartesianEquivalences.of_postcomp _ _ (hg x)
    change MarkedSSet.absoluteCartesianEquivalences ((evaluate x).map f ≫ (evaluate x).map g)
    rw [← CategoryTheory.Functor.map_comp]
    exact hfg x

private def markedEvaluationGenerators (B : SmallSimplicialCategory.{u})
    (I : MorphismProperty MarkedSSet.{u}) : MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  ofHoms (X := fun s : B × I.toSet ↦ (freeMarkedEvaluation s.1).obj s.2.val.left)
    (Y := fun s : B × I.toSet ↦ (freeMarkedEvaluation s.1).obj s.2.val.right)
    (fun s ↦ (freeMarkedEvaluation s.1).map s.2.val.hom)

private theorem markedEvaluationGenerators_rlp (I : MorphismProperty MarkedSSet.{u}) :
    (markedEvaluationGenerators B I).rlp = fun _ _ p ↦ ∀ b, I.rlp (component p b) := by
  ext F G p
  constructor
  · intro h b U V j hj
    let s : B × I.toSet := (b, ⟨Arrow.mk j, hj⟩)
    have hs : markedEvaluationGenerators B I ((freeMarkedEvaluation s.1).map s.2.val.hom) :=
      ofHoms.mk s
    exact ((freeMarkedEvaluationAdjunction b).hasLiftingProperty_iff j p).1
      (h _ hs)
  · intro h U V j hj
    rcases hj with ⟨⟨b, a⟩⟩
    exact ((freeMarkedEvaluationAdjunction b).hasLiftingProperty_iff a.val.hom p).2
      (h b a.val.hom a.prop)

private theorem wfs_markedEvaluationGenerators [IsLocallyPresentable.{u} D]
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] :
    IsWeakFactorizationSystem (markedEvaluationGenerators B I).rlp.llp
      (markedEvaluationGenerators B I).rlp := by
  let J := markedEvaluationGenerators B I
  let : IsSmall.{u} J := isSmall_ofHoms _
  let := hasFunctorialFactorization_smallObject J
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  exact .mk' _ _ (fun i p hi hp ↦ weakSaturation_le_llp_rlp J i hi p hp)

private theorem freeEvaluation_trivialCofibration [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (b x : B) {U V : MarkedSSet.{u}} (f : U ⟶ V) (hf : trivialCofibrations MarkedSSet.{u} f) :
    trivialCofibrations MarkedSSet.{u} (component ((freeMarkedEvaluation b).map f) x) := by
  let H := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] b)
  have hc : MarkedSSet.cofibrations f := by rw [← hC]; exact hf.1
  have hw : MarkedSSet.absoluteCartesianEquivalences f := by rw [← hW]; exact hf.2
  have hc' : MarkedSSet.cofibrations (H ◁ f) := by
    apply (MarkedSSet.cofibrations_iff _).2
    rw [MarkedSSet.whiskerLeft_hom, ← id_tensorHom]
    let : Mono f.hom := (MarkedSSet.cofibrations_iff _).1 hc
    exact MarkedSSet.mono_tensorHom _ _
  have hw' : MarkedSSet.absoluteCartesianEquivalences (H ◁ f) := absolute_whiskerLeft H hw
  have ht : trivialCofibrations MarkedSSet.{u} (H ◁ f) := by
    exact ⟨hC.symm ▸ hc', hW.symm ▸ hw'⟩
  let e : Arrow.mk (component ((freeMarkedEvaluation b).map f) x) ≅ Arrow.mk (H ◁ f) :=
    Arrow.isoMk (freeMarkedEvaluationValueIso b x U) (freeMarkedEvaluationValueIso b x V)
      (freeMarkedEvaluation_map_component b x f).symm
  exact ((trivialCofibrations MarkedSSet.{u}).arrow_mk_iso_iff e).2 ht

/-- Existence of the projective model on the original marked enriched
presheaf diagrams from the indicated small generating families for the
absolute marked model. -/
theorem exists_projectiveMarkedDiagramModelCategory
    [ModelCategory MarkedSSet.{u}] [IsLocallyPresentable.{u} MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (I J : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] [IsSmall.{u} J]
    (hI : I.rlp = trivialFibrations MarkedSSet.{u})
    (hJ : J.rlp = fibrations MarkedSSet.{u}) :
    ∃ M : ModelCategory D, letI := M
      HomotopicalAlgebra.cofibrations D = projectiveCofibrations B ∧
      weakEquivalences D = projectiveWeakEquivalences B ∧
      fibrations D = projectiveFibrations B := by
  let : IsLocallyPresentable.{u} D := isLocallyPresentable_of_markedValues
  let : HasFiniteLimits D := ⟨fun _ _ _ ↦ hasLimitsOfShape_of_markedValues⟩
  let CI := markedEvaluationGenerators B I
  let CJ := markedEvaluationGenerators B J
  let : IsSmall.{u} CJ := isSmall_ofHoms _
  let : CategoryWithCofibrations D := ⟨projectiveCofibrations B⟩
  let : CategoryWithWeakEquivalences D := ⟨projectiveWeakEquivalences B⟩
  let : CategoryWithFibrations D := ⟨projectiveFibrations B⟩
  have hProjTriv : trivialFibrations D = projectiveTrivialFibrations B := by
    ext _ _ f
    change ((∀ b, (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
        (component f b)) ∧ (∀ b, MarkedSSet.absoluteCartesianEquivalences (component f b))) ↔
      ∀ b, MarkedSSet.cofibrations.rlp (component f b)
    have hAbs : (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp =
        fibrations MarkedSSet.{u} := by
      rw [inf_comm, ← hC, ← hW]
      exact trivialCofibrations_rlp (C := MarkedSSet.{u})
    rw [← forall_and, hAbs, ← hC, ← hW, cofibrations_rlp]
    rfl
  have hCI : CI.rlp = trivialFibrations D := by
    rw [hProjTriv]
    change (markedEvaluationGenerators B I).rlp = _
    rw [markedEvaluationGenerators_rlp, hI, ← cofibrations_rlp, hC]
    rfl
  have hCJ : CJ.rlp = fibrations D := by
    change (markedEvaluationGenerators B J).rlp = projectiveFibrations B
    rw [markedEvaluationGenerators_rlp, hJ, ← trivialCofibrations_rlp]
    change (fun _ _ f ↦ ∀ b, (HomotopicalAlgebra.cofibrations MarkedSSet.{u} ⊓
      weakEquivalences MarkedSSet.{u}).rlp (component f b)) = _
    rw [hC, hW, inf_comm]
    rfl
  have hCIt : CI.rlp.llp = HomotopicalAlgebra.cofibrations D := by
    rw [hCI, hProjTriv]
    rfl
  have hWeak : CJ.rlp.llp ≤ projectiveWeakEquivalences B := by
    rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    intro F G f hf b
    let E := evaluate b
    let P := (trivialCofibrations MarkedSSet.{u}).inverseImage E
    let : IsWeaklySaturated.{u} (trivialCofibrations MarkedSSet.{u}) := by
      rw [← fibrations_llp]
      infer_instance
    let : IsWeaklySaturated.{u} P :=
      isWeaklySaturated_inverseImage (cofreeMarkedEvaluationAdjunction b) _
    have hGen : CJ ≤ P := by
      rintro _ _ _ ⟨⟨x, a⟩⟩
      apply freeEvaluation_trivialCofibration hC hW
      rw [← fibrations_llp, ← hJ]
      exact le_llp_rlp J _ a.prop
    have ht : trivialCofibrations MarkedSSet.{u} (component f b) :=
      weakSaturation_le hGen f hf
    exact hW ▸ ht.2
  have hCJC : CJ.rlp.llp = trivialCofibrations D := by
    change CJ.rlp.llp = projectiveCofibrations B ⊓ projectiveWeakEquivalences B
    apply le_antisymm
    · refine le_inf ?_ hWeak
      rw [hCJ, projectiveCofibrations]
      exact antitone_llp (hProjTriv ▸ inf_le_left)
    · intro F G f hf
      let := hasFunctorialFactorization_smallObject CJ
      let d := factorizationData (weakSaturation.{u} CJ) CJ.rlp f
      have hi : CJ.rlp.llp d.i := weakSaturation_le_llp_rlp CJ _ d.hi
      have hiw : projectiveWeakEquivalences B d.i := hWeak _ hi
      have hpw : projectiveWeakEquivalences B d.p :=
        (projectiveWeakEquivalences B).of_precomp _ _ hiw (d.fac.symm ▸ hf.2)
      have hp : trivialFibrations D d.p := ⟨hCJ ▸ d.hp, hpw⟩
      have := hf.1 _ (hProjTriv ▸ hp)
      exact (CJ.rlp.llp).of_retract (RetractArrow.ofLeftLiftingProperty d.fac) hi
  have : IsWeakFactorizationSystem (HomotopicalAlgebra.cofibrations D) (trivialFibrations D) :=
    hCIt ▸ hCI ▸ wfs_markedEvaluationGenerators I
  have : IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D) :=
    hCJC ▸ hCJ ▸ wfs_markedEvaluationGenerators J
  have : (weakEquivalences D).HasTwoOutOfThreeProperty :=
    inferInstanceAs (projectiveWeakEquivalences B).HasTwoOutOfThreeProperty
  exact ⟨ModelCategory.mk' D, rfl, rfl, rfl⟩

/-- The boundary and marking-inclusion family generates the absolute trivial
fibrations, so the projective construction only needs the given absolute
generating family for fibrations. -/
theorem exists_projectiveMarkedDiagramModelCategory_of_absolute
    [ModelCategory MarkedSSet.{u}] [IsLocallyPresentable.{u} MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (J : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} J]
    (hJ : J.rlp = fibrations MarkedSSet.{u}) :
    ∃ M : ModelCategory D, letI := M
      HomotopicalAlgebra.cofibrations D = projectiveCofibrations B ∧
      weakEquivalences D = projectiveWeakEquivalences B ∧
      fibrations D = projectiveFibrations B := by
  let source : Sum ℕ Unit → MarkedSSet.{u} :=
    Sum.elim (fun n ↦ MarkedSSet.flat.obj (SSet.boundary n : SSet.{u}))
      (fun _ ↦ MarkedSSet.flat.obj (Δ[1] : SSet.{u}))
  let target : Sum ℕ Unit → MarkedSSet.{u} :=
    Sum.elim (fun n ↦ MarkedSSet.flat.obj (Δ[n] : SSet.{u}))
      (fun _ ↦ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}))
  let g : ∀ k, source k ⟶ target k := fun k ↦
    match k with
    | Sum.inl n => MarkedSSet.flat.map (SSet.boundary n).ι
    | Sum.inr _ => MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})
  let h : ∀ k : ULift.{u} (Sum ℕ Unit), source k.down ⟶ target k.down := fun k ↦ g k.down
  let I := ofHoms h
  let : IsSmall.{u} I := MorphismProperty.isSmall_ofHoms.{u} h
  have hI : I = MarkedSSet.cofibrationGenerators := by
    apply le_antisymm
    · rintro _ _ _ ⟨⟨n | ⟨⟩⟩⟩
      · exact Or.inl ⟨n⟩
      · exact Or.inr ⟨⟩
    · rintro _ _ _ (hn | ha)
      · rcases hn with ⟨n⟩
        exact ofHoms.mk (f := h) (ULift.up (Sum.inl n))
      · cases ha
        exact ofHoms.mk (f := h) (ULift.up (Sum.inr ()))
  have hIR : I.rlp = trivialFibrations MarkedSSet.{u} := by
    rw [← rlp_weakSaturation.{u} I, hI, MarkedSSet.weakSaturation_cofibrationGenerators, ← hC,
      cofibrations_rlp]
  exact exists_projectiveMarkedDiagramModelCategory hC hW I J hIR hJ


end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
