module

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
# Examples and boundary witnesses for HTT Proposition 6.3.3.3

We construct a topos fibration `p : X ⟶ nerve NatPoset` over the infinite filtered partially
ordered set `NatPoset := ULift.{1, 0} ℕ`, which has **no greatest element** (genuinely beyond
the bounded/greatest-element case of `FilteredToposEvaluation.exists_cartesianSectionsLocalization_of_isTop`).

- **Positive witnesses**:
  1. `exists_accessibleLeftExactLocalization_natPoset`: applies
     `FilteredToposCartesianSections.exists_accessibleLeftExactLocalization_cartesianSections`
     directly over `NatPoset`, obtaining an accessible left exact localization onto
     `cartesianSections p`.
  2. `isCofinalSubset_tail`: every tail `{ n : NatPoset | k ≤ n.down }` is cofinal in `NatPoset`.
  3. `mem_cartesianSections_constSection` and `mem_pointwiseRightKan_constSection`: a concrete
     constant section over `nerve NatPoset` lies in `cartesianSections p` and in
     `pointwiseRightKanObjects p (tailSubset k)` for every `k : ℕ`.
- **Negative / boundary witnesses**:
  1. `not_exists_greatest_natPoset`: `NatPoset` has no greatest element.
  2. `not_isCofinalSubset_singletonZero`: `{ ULift.up 0 }` is not a cofinal subset of `NatPoset`.
  3. `not_mem_cartesianSections_stepSection`: a concrete step section sending `0 ↦ ∅` and
     `n + 1 ↦ Δ[0]` is a valid section of `p` that is **not** Cartesian.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet HigherToposTheory HigherToposTheory.PointwiseKanExtension
  HigherToposTheory.FilteredToposCartesianSections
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

/-- Positive witness 1: HTT Proposition 6.3.3.3 applies unconditionally to `natProj` over the
infinite filtered poset `NatPoset` (which has no greatest element). -/
example :
    ∃ L : sectionSpace natProj (𝟙 (nerve NatPoset)) ⟶ (cartesianSections natProj : SSet.{1}),
      IsAccessibleLeftExactLocalization (cartesianSectionsProperty natProj) L :=
  exists_accessibleLeftExactLocalization_cartesianSections natProj_isToposFibration

/-- Positive witness 2: every tail `{ n : NatPoset | k ≤ n.down }` is cofinal in `NatPoset`. -/
private def tailSubset (k : ℕ) : Set NatPoset := { n | k ≤ n.down }

private theorem isCofinalSubset_tail (k : ℕ) : IsCofinalSubset (tailSubset k) :=
  fun n ↦ ⟨ULift.up (max k n.down), le_max_left k n.down, le_max_right k n.down⟩

/-- Negative witness 1: the singleton `{ 0 }` is not a cofinal subset of `NatPoset`. -/
example : ¬ IsCofinalSubset ({ ULift.up 0 } : Set NatPoset) := by
  intro h
  obtain ⟨β, hβ, hle⟩ := h (ULift.up 1)
  have h0 : β = ULift.up 0 := Set.mem_singleton_iff.1 hβ
  rw [h0] at hle
  exact Nat.not_succ_le_zero 0 hle

/-! ### Concrete Cartesian and non-Cartesian sections over `nerve NatPoset` -/

private def emptyKan : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj PEmpty)
private def unitKan : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj PUnit)

private def emptyToUnitKan : emptyKan ⟶ unitKan :=
  ObjectProperty.homMk
    { app := fun _ ↦ TypeCat.ofHom PEmpty.elim
      naturality := fun _ _ _ ↦ by ext x; exact x.elim }

private def emptyToUnitEdge : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (nerveEdgeOfHom emptyToUnitKan).edge

private def constPresheaf : spaces.{0} ⟶ P :=
  curry (snd LiftedIndex spaces.{0})

private def indexZeroVertex : LiftedIndex _⦋0⦌ :=
  ULift.up (0 : Fin 1)

private theorem constPresheaf_eval :
    constPresheaf ≫ evalAtVertex indexZeroVertex spaces.{0} =
      𝟙 spaces.{0} := by
  dsimp only [constPresheaf]
  rw [comp_evalAtVertex, uncurry_curry, lift_snd]

private def sectionOfMap (f : nerve NatPoset ⟶ P) :
    (sectionSpace natProj (𝟙 (nerve NatPoset))) _⦋0⦌ :=
  (strictSectionVertexEquiv natProj (𝟙 (nerve NatPoset))).symm
    ⟨pullback.lift f (𝟙 (nerve NatPoset)) (stdSimplex.isTerminalObj₀.hom_ext _ _),
      pullback.lift_snd _ _ _⟩

/-- Positive witness 3: a concrete constant section lies in `cartesianSections natProj` and in
`pointwiseRightKanObjects natProj (tailSubset k)` for every `k : ℕ`. -/
private def constSectionVertex : (sectionSpace natProj (𝟙 (nerve NatPoset))) _⦋0⦌ :=
  sectionOfMap (SSet.const (constPresheaf.app (op ⦋0⦌) (spaces.ofKan unitKan)))

example (k : ℕ) :
    cartesianSectionsProperty natProj (HomotopyCategory.mk constSectionVertex) ∧
    pointwiseRightKanObjects natProj (tailSubset k) (HomotopyCategory.mk constSectionVertex) := by
  have hCart : cartesianSectionsProperty natProj (HomotopyCategory.mk constSectionVertex) := by
    intro e
    change IsCartesianEdge natProj
      (e ≫ (strictSectionVertexEquiv natProj (𝟙 (nerve NatPoset)) constSectionVertex).val)
    dsimp only [constSectionVertex, sectionOfMap]
    rw [Equiv.apply_symm_apply]
    have hpb := IsPullback.of_hasPullback (stdSimplex.isTerminalObj₀.from P)
      (stdSimplex.isTerminalObj₀.from (nerve NatPoset))
    rw [toPoint_isToposFibration.isCartesian.isCartesianEdge_iff_of_isPullback hpb]
    rw [Category.assoc, pullback.lift_fst, SSet.comp_const]
    exact toPoint_isToposFibration.isCartesian.isCartesianEdge_const _
  exact ⟨hCart,
    (cartesianSectionsProperty_iff_forall_cofinal_pointwiseRightKan
      natProj_isToposFibration.isCartesian _).1 hCart (tailSubset k) (isCofinalSubset_tail k)⟩

/-- Negative witness 2: a concrete step section sending `0 ↦ ∅` and `n + 1 ↦ Δ[0]` is a valid
section of `natProj` over `nerve NatPoset` that is NOT Cartesian. -/
private def stepFunctor : NatPoset ⥤ ULift.{1, 0} (Fin 2) where
  obj n := ULift.up.{1, 0} (if n.down = 0 then (0 : Fin 2) else 1)
  map {a b} f :=
    homOfLE (show ULift.up.{1, 0} (if a.down = 0 then (0 : Fin 2) else 1) ≤
        ULift.up.{1, 0} (if b.down = 0 then 0 else 1) by
      have hab : a.down ≤ b.down := (leOfHom f : a ≤ b)
      by_cases ha : a.down = 0
      · simp [ha]
      · have hb : b.down ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero ha) hab)
        simp [ha, hb])
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def incl01Functor : ULift.{1, 0} (Fin 2) ⥤ NatPoset where
  obj i := ULift.up.{1, 0} i.down.val
  map {i j} f :=
    homOfLE (show ULift.up.{1, 0} i.down.val ≤ ULift.up.{1, 0} j.down.val from
      Fin.le_def.1 (leOfHom f : i ≤ j))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def stepSectionVertex : (sectionSpace natProj (𝟙 (nerve NatPoset))) _⦋0⦌ :=
  sectionOfMap (nerveMap stepFunctor ≫
    (stdSimplex.isoNerve.{1} 1).inv ≫ emptyToUnitEdge ≫ constPresheaf)

example : ¬ cartesianSectionsProperty natProj (HomotopyCategory.mk stepSectionVertex) := by
  intro hCart
  let e01 : (Δ[1] : SSet.{1}) ⟶ nerve NatPoset :=
    (stdSimplex.isoNerve.{1} 1).hom ≫ nerveMap incl01Functor
  have hStep : e01 ≫ nerveMap stepFunctor ≫ (stdSimplex.isoNerve.{1} 1).inv =
      𝟙 (Δ[1] : SSet.{1}) := by
    have hComp : nerveMap incl01Functor ≫ nerveMap stepFunctor = 𝟙 (nerve (ULift.{1, 0} (Fin 2))) := by
      ext n x i
      change (if (x.obj i).down.val = 0 then (0 : Fin 2) else 1).val = (x.obj i).down.val
      rcases x.obj i with ⟨k⟩
      fin_cases k <;> rfl
    dsimp only [e01]
    rw [Category.assoc, ← Category.assoc (nerveMap _), hComp, Category.id_comp, Iso.hom_inv_id]
  have hEdgeCart : IsCartesianEdge natProj
      (e01 ≫ (strictSectionVertexEquiv natProj (𝟙 (nerve NatPoset)) stepSectionVertex).val) :=
    hCart e01
  dsimp only [stepSectionVertex, sectionOfMap] at hEdgeCart
  rw [Equiv.apply_symm_apply] at hEdgeCart
  have hpb := IsPullback.of_hasPullback (stdSimplex.isTerminalObj₀.from P)
    (stdSimplex.isTerminalObj₀.from (nerve NatPoset))
  rw [toPoint_isToposFibration.isCartesian.isCartesianEdge_iff_of_isPullback hpb,
    Category.assoc, pullback.lift_fst, ← Category.assoc e01,
    ← Category.assoc (e01 ≫ nerveMap stepFunctor),
    Category.assoc e01 (nerveMap stepFunctor) (stdSimplex.isoNerve.{1} 1).inv,
    hStep, Category.id_comp] at hEdgeCart
  let eP : Edge (constPresheaf.app (op ⦋0⦌) (spaces.ofKan emptyKan))
      (constPresheaf.app (op ⦋0⦌) (spaces.ofKan unitKan)) :=
    (nerveEdgeOfHom emptyToUnitKan).map constPresheaf
  have heP_eq : SSet.yonedaEquiv.symm eP.edge = emptyToUnitEdge ≫ constPresheaf := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    dsimp only [eP, emptyToUnitEdge]
    rw [Equiv.apply_symm_apply]
    rfl
  have hIsoP : IsIso (HomotopyCategory.homMk eP) :=
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from P)
      stdSimplex.isTerminalObj₀ eP).1 (heP_eq.symm ▸ hEdgeCart)
  let ev0 : P ⟶ spaces.{0} := evalAtVertex indexZeroVertex spaces.{0}
  have hIsoS : IsIso ((SSet.hoFunctor.map ev0).toFunctor.map (HomotopyCategory.homMk eP)) :=
    Functor.map_isIso (SSet.hoFunctor.map ev0).toFunctor _
  have h0 : ev0.app (op ⦋0⦌) (constPresheaf.app (op ⦋0⦌) (spaces.ofKan emptyKan)) =
      spaces.ofKan emptyKan :=
    ConcreteCategory.congr_hom (NatTrans.congr_app constPresheaf_eval (op ⦋0⦌)) (spaces.ofKan emptyKan)
  have h1 : ev0.app (op ⦋0⦌) (constPresheaf.app (op ⦋0⦌) (spaces.ofKan unitKan)) =
      spaces.ofKan unitKan :=
    ConcreteCategory.congr_hom (NatTrans.congr_app constPresheaf_eval (op ⦋0⦌)) (spaces.ofKan unitKan)
  let gHo : HomotopyCategory.mk (spaces.ofKan unitKan) ⟶
      HomotopyCategory.mk (spaces.ofKan emptyKan) :=
    eqToHom (congrArg HomotopyCategory.mk h1.symm) ≫
      @inv _ _ _ _ ((SSet.hoFunctor.map ev0).toFunctor.map (HomotopyCategory.homMk eP)) hIsoS ≫
      eqToHom (congrArg HomotopyCategory.mk h0)
  have hExistEdge : ∀ {a b : spaces.{0}.HomotopyCategory}, (a ⟶ b) →
      Nonempty (Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b)) := by
    intro a b m
    induction m using SSet.HomotopyCategory.hom_rec with
    | homMk e => exact ⟨e⟩
    | comp _ _ hm₁ hm₂ =>
      obtain ⟨e₁⟩ := hm₁
      obtain ⟨e₂⟩ := hm₂
      obtain ⟨⟨p, _⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
      exact ⟨Edge.ofTruncated p⟩
  obtain ⟨eInv⟩ := hExistEdge gHo
  exact ((homOfNerveEdge eInv).hom.app (op ⦋0⦌) PUnit.unit).elim

end
