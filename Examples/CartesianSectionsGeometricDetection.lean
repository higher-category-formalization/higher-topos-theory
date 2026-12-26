module

import HigherToposTheory.Chapter6.CartesianSectionsGeometricDetection
import HigherToposTheory.Chapter6.FilteredToposCartesianSections
import HigherToposTheory.Chapter1.EdgeHomotopies
import HigherToposTheory.Chapter1.NerveEdgeLocalization
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Examples for the corrected HTT Proposition 6.3.3.8

We use the constant topos fibration `natProj : P × N(ℕ) ⟶ N(ℕ)` with fibre the presheaf
∞-topos `P` on a point, over the infinite filtered poset `NatPoset := ULift.{1, 0} ℕ`, which has
**no greatest element**. So no evaluation of a Cartesian section is an equivalence for trivial
reasons, and the colimit formula of Lemma 6.3.3.7 is genuinely used.

- `exists_geometricMorphism_of_cartesianSectionsEvaluation` applies to the identity of the
  ∞-topos of Cartesian sections: its composites with the evaluations are geometric by
  Proposition 6.3.3.5, so the corrected 6.3.3.8 recovers the identity as a geometric morphism,
  with the inverse image constructed by the adjoint functor theorem.
- The equivalence form `exists_geometricMorphism_iff_forall_cartesianSectionsEvaluation`
  applied to the same identity.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (sectionSpace)
open scoped Simplicial

noncomputable section

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 1)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

private theorem toPoint_isToposFibration :
    IsToposFibration.{0, 1} (stdSimplex.isTerminalObj₀.from P) := by
  let q := stdSimplex.isTerminalObj₀.from P
  have hCart : IsCartesianFibration q := MarkedSSet.isCartesianFibration_toPoint P
  have hCoc : IsCocartesianFibration q := by
    let : P.op.Quasicategory := quasicategory_op
    have hqOp : SSet.opFunctor.map q =
        stdSimplex.isTerminalObj₀.from P.op ≫ (stdSimplex.opIso ⦋0⦌).inv := by
      rw [Iso.eq_comp_inv]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [IsCocartesianFibration, hqOp]
    exact isCartesianFibration_comp (MarkedSSet.isCartesianFibration_toPoint P.op)
      (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋0⦌).inv)
  refine ⟨hCart, hCoc, fun s ↦ ?_, fun e F hF ↦ ?_⟩
  · let eFib : pullback q (SSet.const (X := (Δ[0] : SSet.{1})) s) ≅ P :=
      { hom := pullback.fst q (SSet.const s)
        inv := pullback.lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
    exact presheafTopos.of_iso eFib
  · let pe := pullback.snd q e
    let eTot : pullback q e ≅ P ⊗ Δ[1] :=
      { hom := lift (pullback.fst q e) (pullback.snd q e)
        inv := pullback.lift (fst P Δ[1]) (snd P Δ[1]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp }
    let eFib (j : Fin 2) : correspondenceFiber pe j ≅ P :=
      { hom := pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ pullback.fst q e
        inv := pullback.lift
          (pullback.lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm j))
            (stdSimplex.isTerminalObj₀.hom_ext _ _))
          (stdSimplex.isTerminalObj₀.from P)
          (by
            dsimp only [pe]
            rw [pullback.lift_snd, SSet.comp_const])
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp only [Category.assoc, pullback.lift_fst,
                Category.comp_id, Category.id_comp]
            · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
                Category.id_comp]
              change _ ≫ _ ≫ _ = pullback.fst pe _ ≫ pe
              rw [SSet.comp_const, SSet.comp_const, pullback.condition, SSet.comp_const]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
    let F₀ : correspondenceFiber pe 0 ⟶ correspondenceFiber pe 1 :=
      (eFib 0).hom ≫ (eFib 1).inv
    have hF₀ : (strictSectionIntervalCorrespondence pe).IsAssociatedLeft F₀ := by
      let cyl : correspondenceFiber pe 0 ⊗ Δ[1] ⟶ pullback q e :=
        ((eFib 0).hom ▷ Δ[1]) ≫ eTot.inv
      refine ⟨{
        hom := cyl
        over := by
          change ((eFib 0).hom ▷ Δ[1]) ≫ pullback.lift (fst P Δ[1]) (snd P Δ[1]) _ ≫
            pullback.snd q e = snd _ Δ[1]
          rw [pullback.lift_snd, whiskerRight_snd]
        atSource := by
          change lift (𝟙 _) (SSet.const _) ≫ ((eFib 0).hom ▷ Δ[1]) ≫ eTot.inv =
            𝟙 _ ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          apply pullback.hom_ext
          · dsimp only [eTot, eFib]
            simp only [Category.assoc, pullback.lift_fst, whiskerRight_fst, lift_fst_assoc,
              Category.id_comp]
          · dsimp only [eTot]
            simp only [Category.assoc, pullback.lift_snd, whiskerRight_snd, lift_snd,
              Category.id_comp]
            change _ = pullback.fst pe _ ≫ pe
            rw [pullback.condition, SSet.comp_const]
        atTarget := by
          change lift (𝟙 _) (SSet.const _) ≫ ((eFib 0).hom ▷ Δ[1]) ≫ eTot.inv =
            F₀ ≫ 𝟙 _ ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          have h1fst : (eFib 1).inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
              pullback.fst q e = 𝟙 P := by
            dsimp only [eFib]
            rw [pullback.lift_fst_assoc, pullback.lift_fst]
          have h1snd : (eFib 1).inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
              pullback.snd q e = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
            dsimp only [eFib]
            rw [pullback.lift_fst_assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · dsimp only [eTot, F₀]
            simp only [Category.assoc, pullback.lift_fst, whiskerRight_fst, lift_fst_assoc,
              Category.id_comp, h1fst, Category.comp_id]
          · dsimp only [eTot, F₀]
            simp only [Category.assoc, pullback.lift_snd, whiskerRight_snd, lift_snd,
              Category.id_comp, h1snd, SSet.comp_const] }, fun x ↦ ?_⟩
      change IsCocartesianEdge pe (IntervalCorrespondence.intervalEdge x ≫ cyl)
      have hconst : (IntervalCorrespondence.intervalEdge x ≫ cyl) ≫ pullback.fst q e =
          SSet.const ((eFib 0).hom.app (op ⦋0⦌) x) := by
        dsimp only [cyl, eTot, IntervalCorrespondence.intervalEdge]
        rw [Category.assoc, Category.assoc, pullback.lift_fst, whiskerRight_fst, lift_fst_assoc,
          SSet.const_comp]
      have hpb : IsPullback (pullback.fst q e) pe q e := IsPullback.of_hasPullback q e
      have hCartOp : IsCartesianFibration (SSet.opFunctor.map q) := hCoc
      let : PreservesLimits SSet.opFunctor.{1} :=
        SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
      rw [isCocartesianEdge_iff_shared,
        LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
        ← isCartesianEdge_iff_shared]
      rw [hCartOp.isCartesianEdge_iff_of_isPullback (hpb.map SSet.opFunctor),
        ← LeanFormalizations.Quasicategories.opEdgeMap_comp, hconst]
      have hconstOp : LeanFormalizations.Quasicategories.opEdgeMap
          (SSet.const (X := (Δ[1] : SSet.{1})) ((eFib 0).hom.app (op ⦋0⦌) x)) =
          SSet.const (X := (Δ[1] : SSet.{1})) (opObjEquiv.symm ((eFib 0).hom.app (op ⦋0⦌) x)) := by
        ext n y; rfl
      rw [hconstOp]
      exact hCartOp.isCartesianEdge_const _
    have hpeCart : IsCartesianFibration pe :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hCart
    have hpeCoc : IsCocartesianFibration pe := by
      let : PreservesLimits SSet.opFunctor.{1} :=
        SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
      exact isCartesianFibration_of_isPullback ((IsPullback.of_hasPullback q e).map SSet.opFunctor) hCoc
    let : InnerFibration pe := hpeCart.innerFibration
    let : (correspondenceFiber pe 0).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd pe (SSet.const _))
    let : (correspondenceFiber pe 1).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd pe (SSet.const _))
    let : (correspondenceFiber pe 0).op.Quasicategory := quasicategory_op
    let : (correspondenceFiber pe 1).op.Quasicategory := quasicategory_op
    let M : QuasicategoryAdjunction (correspondenceFiber pe 0) (correspondenceFiber pe 1) :=
      { toIntervalCorrespondence := strictSectionIntervalCorrespondence pe
        sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        cartesian := hpeCart
        cocartesian := hpeCoc }
    obtain ⟨G, hG⟩ := M.toIntervalCorrespondence.exists_isAssociatedRight M.cartesian
    have hAdj : IsQuasicategoryLeftAdjoint F G := ⟨M, hF, hG⟩
    have hAdj₀ : IsQuasicategoryLeftAdjoint F₀ G := ⟨M, hF₀, hG⟩
    have hHomOp : AreHomotopic (SSet.opFunctor.map F) (SSet.opFunctor.map F₀) :=
      hAdj.op.areHomotopic_rightAdjoint hAdj₀.op
    let : IsIso (eFib 0).hom := Iso.isIso_hom (eFib 0)
    let : IsIso (eFib 1).inv := Iso.isIso_inv (eFib 1)
    let : IsIso F₀ := IsIso.comp_isIso
    have hLeftF₀ : IsLeftExact F₀ := leftExact_of_iso F₀
    change IsKappaLeftExact F Cardinal.aleph0.{1}
    rw [isKappaLeftExact_iff_op]
    exact (isKappaRightExact_iff_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomOp)).2
      ((isKappaLeftExact_iff_op F₀ Cardinal.aleph0.{1}).1 hLeftF₀)

/-! ### The infinite filtered poset `NatPoset = ULift.{1, 0} ℕ` (no greatest element) -/

private abbrev NatPoset : Type 1 := ULift.{1, 0} ℕ

private instance : PartialOrder NatPoset where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

private instance : IsDirected NatPoset (· ≤ ·) :=
  ⟨fun a b ↦ ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩⟩

/-- Boundary witness: `NatPoset` is an infinite filtered poset with no greatest element. -/
example : ¬ ∃ ω : NatPoset, ∀ n : NatPoset, n ≤ ω := by
  rintro ⟨ω, hω⟩
  exact Nat.not_succ_le_self ω.down (hω (ULift.up (ω.down + 1)))

private abbrev natProj :
    pullback (stdSimplex.isTerminalObj₀.from P) (stdSimplex.isTerminalObj₀.from (nerve NatPoset)) ⟶
      nerve NatPoset :=
  pullback.snd (stdSimplex.isTerminalObj₀.from P) (stdSimplex.isTerminalObj₀.from (nerve NatPoset))

private theorem natProj_isToposFibration : IsToposFibration.{0, 1} natProj :=
  toPoint_isToposFibration.pullback (stdSimplex.isTerminalObj₀.from (nerve NatPoset))

private instance : Small.{0} NatPoset := ⟨⟨ℕ, ⟨Equiv.ulift⟩⟩⟩

private abbrev Y : SSet.{1} := (cartesianSections natProj : SSet.{1})

private theorem Y_topos : IsInfinityTopos.{0, 1} Y :=
  isInfinityTopos_cartesianSections natProj_isToposFibration

/-- Every composite of the identity of `Y` with an evaluation is geometric (Proposition 6.3.3.5).
-/
private theorem evaluations_geometric (α : NatPoset) :
    ∃ g : GeometricMorphism.{0, 1} Y
        (pullback natProj (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex α))),
      g.pushforward = 𝟙 Y ≫ cartesianSectionsEvaluation natProj (nerveVertex α) := by
  rw [Category.id_comp]
  exact exists_geometricMorphism_cartesianSectionsEvaluation α natProj_isToposFibration

/-- The corrected HTT Proposition 6.3.3.8 over `NatPoset`, applied to the identity functor of the
∞-topos of Cartesian sections of `natProj`. -/
example : ∃ g : GeometricMorphism.{0, 1} Y Y, g.pushforward = 𝟙 Y :=
  exists_geometricMorphism_of_cartesianSectionsEvaluation natProj_isToposFibration Y_topos (𝟙 Y)
    evaluations_geometric

/-- The equivalence form at the evaluation at `3 : ℕ`: a geometric identity of `Y` yields a
geometric composite with the evaluation at `3`. -/
example : ∃ g : GeometricMorphism.{0, 1} Y
    (pullback natProj (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex (ULift.up 3)))),
      g.pushforward = 𝟙 Y ≫ cartesianSectionsEvaluation natProj (nerveVertex (ULift.up 3)) :=
  (exists_geometricMorphism_iff_forall_cartesianSectionsEvaluation natProj_isToposFibration
    Y_topos (𝟙 Y)).1
      (exists_geometricMorphism_of_cartesianSectionsEvaluation natProj_isToposFibration Y_topos
        (𝟙 Y) evaluations_geometric) (ULift.up 3)
