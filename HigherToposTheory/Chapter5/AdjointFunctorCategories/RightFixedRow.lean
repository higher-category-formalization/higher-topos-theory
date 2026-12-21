module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightRowArrows

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint fixedSourceArrows fixedSourceArrowsTarget)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000


private def flipRow (C : SSet.{u}) : I ⊗ C ⟶ C ⊗ I :=
  lift (snd I C) (fst I C)

@[reassoc] private theorem flipRow_face (C : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i C ≫ flipRow C = IntervalCorrespondence.intervalFace C i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, flipRow,
    IntervalCorrespondence.intervalFace]

private theorem flipRow_epi (C : SSet.{u}) : Epi (flipRow C) := by
  have : IsSplitEpi (flipRow C) := ⟨⟨lift (snd C I) (fst C I), by
    apply CartesianMonoidalCategory.hom_ext <;> simp [flipRow]⟩⟩
  infer_instance

def vertical {B : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ B) : I ⟶ B ⊗ I :=
  lift (SSet.const (SSet.yonedaEquiv z)) (𝟙 I)

private theorem vertical_eq {C B : SSet.{u}} (x : C _⦋0⦌) (z : (Δ[0] : SSet.{u}) ⟶ B) :
    lift (SSet.const x) (vertical z) =
      IntervalCorrespondence.intervalEdge x ≫ rowVertex C z := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowVertex, IntervalCorrespondence.intervalEdge]
  · apply CartesianMonoidalCategory.hom_ext
    · have hz : (SSet.const (SSet.yonedaEquiv z) : I ⟶ B) = stdSimplex.isTerminalObj₀.from I ≫ z := by
        have h := SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv z)
        rw [Equiv.symm_apply_apply] at h
        calc
          _ = stdSimplex.isTerminalObj₀.from I ≫ (SSet.const (SSet.yonedaEquiv z) : Δ[0] ⟶ B) :=
            (SSet.comp_const _ _).symm
          _ = _ := congrArg (stdSimplex.isTerminalObj₀.from I ≫ ·) h.symm
      simp only [vertical, rowVertex, IntervalCorrespondence.intervalEdge, Category.assoc,
        lift_snd_assoc, lift_fst, lift_fst_assoc, hz]
      have ht : (SSet.const x : I ⟶ C) ≫ stdSimplex.isTerminalObj₀.from C =
          stdSimplex.isTerminalObj₀.from I := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, ht]
    · simp [vertical, rowVertex, IntervalCorrespondence.intervalEdge]

/-- Fill a fixed right row from its exact boundary arrow and left family.
The hypothesis on the initial vertical cylinder refers to the original
unit under the actual coordinate permutation. -/
theorem fillFixedRightRow {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) (n : ℕ)
    (l : C ⊗ (boundary (n + 1)).toSSet ⟶ D)
    (a : (boundary (n + 1)).toSSet ⟶ fixedSourceArrows (identityFunctorVertex C))
    (ha : uncurry (a ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = l ≫ g)
    (z : (Δ[0] : SSet.{u}) ⟶ (boundary (n + 1)).toSSet)
    (hz : vertical z ≫ (boundary (n + 1)).ι ▷ I = prismVerticalEdge (n + 1))
    (η : AdjunctionUnitTransformation (atPoint C z ≫ l) g) (hη : η.IsUnit)
    (hUnit : rowVertex C z ≫ rowPrismSwap C _ ≫ rowArrowUnit a = η.h) :
    ∃ (L : C ⊗ (Δ[n + 1] : SSet.{u}) ⟶ D)
      (w : (Δ[n + 1] : SSet.{u}) ⟶ fixedSourceArrows (identityFunctorVertex C)),
      C ◁ (boundary (n + 1)).ι ≫ L = l ∧
      (boundary (n + 1)).ι ≫ w = a ∧
      uncurry (w ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) = L ≫ g := by
  let m := n + 1
  let B := (boundary.{u} m).toSSet
  let P := (Δ[m] : SSet.{u})
  let U := rowArrowUnit a
  have hU : leftCylinderEndpoint 1 (C ⊗ B) ≫ U = l ≫ g :=
    (rowArrowUnit_one a).trans ha
  let p := strictRowProbe g U l hU
  let E := rowPrismSwap C B ≫ p.left
  have hE : E ≫ (totalOver g).hom = snd C _ ≫ snd _ I := by
    change (rowPrismSwap C B ≫ p.left) ≫ _ = _
    rw [Category.assoc, Over.w p]
    exact lift_fst _ _
  have hE₀ : C ◁ IntervalCorrespondence.intervalFace B 0 ≫ E =
      fst C B ≫ (correspondence g).sourceInclusion := by
    change C ◁ IntervalCorrespondence.intervalFace B 0 ≫ rowPrismSwap C B ≫ p.left = _
    rw [rowPrismSwap_face_assoc]
    exact strictRowProbe_zero g U l hU (rowArrowUnit_zero a)
  have hE₁ : C ◁ IntervalCorrespondence.intervalFace B 1 ≫ E =
      l ≫ (correspondence g).targetInclusion := by
    change C ◁ IntervalCorrespondence.intervalFace B 1 ≫ rowPrismSwap C B ≫ p.left = _
    rw [rowPrismSwap_face_assoc, strictRowProbe_one]
  obtain ⟨F, hF, hCo⟩ := exists_strict_unitCylinder η
  let v : prismOver C ⟶ totalOver g := Over.homMk
    (flipRow C ≫ rowVertex C z ≫ E) (by
      rw [Category.assoc, Category.assoc, hE]
      change flipRow C ≫ rowVertex C z ≫ snd C (B ⊗ I) ≫ snd B I = fst I C
      rw [rowVertex, lift_snd_assoc, lift_snd]
      exact lift_snd _ _)
  let w : prismOver C ⟶ totalOver g := Over.homMk (flipRow C ≫ F.hom) (by
    change flipRow C ≫ F.hom ≫ (correspondence g).projection = fst I C
    rw [F.over]
    exact lift_snd _ _)
  have hvw : v = w := by
    apply strictRowProbe_ext g
    · change flipRow C ≫ rowVertex C z ≫ rowPrismSwap C B ≫
          p.left ≫ sourceCoordinate g = flipRow C ≫ F.hom ≫ sourceCoordinate g
      rw [strictRowProbe_sourceCoordinate, hUnit, hF]
    · change leftCylinderEndpoint 1 C ≫ flipRow C ≫ rowVertex C z ≫ E =
          leftCylinderEndpoint 1 C ≫ flipRow C ≫ F.hom
      have hFace : IntervalCorrespondence.intervalFace C 1 ≫ rowVertex C z =
          atPoint C z ≫ C ◁ IntervalCorrespondence.intervalFace B 1 := by
        have H : IntervalCorrespondence.intervalFace C 1 ≫ rowVertex C z =
            lift (𝟙 C) (lift (stdSimplex.isTerminalObj₀.from C ≫ z)
              (SSet.const (stdSimplex.obj₀Equiv.symm 1))) := by
          rw [rowVertex, comp_lift, IntervalCorrespondence.intervalFace, lift_fst, comp_lift,
            lift_fst_assoc, lift_snd, Category.id_comp]
        rw [H, atPoint, lift_whiskerLeft, IntervalCorrespondence.intervalFace, comp_lift]
        rw [Category.comp_id, SSet.comp_const]
      rw [flipRow_face_assoc, flipRow_face_assoc, ← Category.assoc
        (IntervalCorrespondence.intervalFace C 1), hFace, Category.assoc, hE₁]
      exact (Category.assoc _ _ _).symm.trans F.atTarget.symm
  have hEF : rowVertex C z ≫ E = F.hom := by
    let : Epi (flipRow C) := flipRow_epi C
    exact (cancel_epi (flipRow C)).1 (congrArg Over.Hom.left hvw)
  have he (x : C _⦋0⦌) : IsCocartesianEdge (totalOver g).hom
      (lift (SSet.const x) (vertical z) ≫ E) := by
    rw [vertical_eq, Category.assoc, hEF]
    exact hCo hη x
  obtain ⟨V, hSide, hFloor, hOver⟩ :=
    fillFixedRightPrism g (row_isCocartesianFibration F (hCo hη)) n E hE hE₀ (vertical z) hz he
  let V' : prismOver (C ⊗ P) ⟶ totalOver g := Over.homMk (rowPrismUnswap C P ≫ V) (by
    rw [Category.assoc, hOver]
    change rowPrismUnswap C P ≫ snd C (P ⊗ I) ≫ snd P I = fst I (C ⊗ P)
    rw [rowPrismUnswap, lift_snd_assoc, lift_snd])
  obtain ⟨L, hL, eL⟩ := strictRowProbe_recover g V'
  let U' := V'.left ≫ sourceCoordinate g
  have hFloor' : leftCylinderEndpoint 0 (C ⊗ P) ≫ U' = fst C P := by
    have hs : leftCylinderEndpoint 0 (C ⊗ P) ≫ rowPrismUnswap C P =
        C ◁ IntervalCorrespondence.intervalFace P 0 := by
      rw [← rowPrismSwap_face, Category.assoc, rowPrismSwap_unswap, Category.comp_id]
    change leftCylinderEndpoint 0 (C ⊗ P) ≫ (rowPrismUnswap C P ≫ V) ≫ sourceCoordinate g = _
    rw [Category.assoc (rowPrismUnswap C P), ← Category.assoc (leftCylinderEndpoint 0 (C ⊗ P)),
      hs, ← Category.assoc, hFloor, Category.assoc, sourceInclusion_sourceCoordinate,
      Category.comp_id]
  obtain ⟨w', hw'⟩ := exists_rowArrowUnit U' hFloor'
  have hV : I ◁ (C ◁ (boundary m).ι) ≫ V'.left = p.left := by
    change I ◁ (C ◁ (boundary m).ι) ≫ rowPrismUnswap C P ≫ V = _
    rw [← rowPrismUnswap_swap_assoc C B (I ◁ (C ◁ (boundary m).ι) ≫ _),
      rowPrismSwap_natural_assoc, rowPrismSwap_unswap_assoc, hSide]
    change rowPrismUnswap C B ≫ rowPrismSwap C B ≫ p.left = p.left
    rw [rowPrismUnswap_swap_assoc]
  refine ⟨L, w', ?_, ?_, ?_⟩
  · let i : C ⊗ B ⟶ C ⊗ P := C ◁ (boundary m).ι
    have hNatur :
        leftCylinderEndpoint 1 (C ⊗ B) ≫ I ◁ i =
          i ≫ leftCylinderEndpoint 1 (C ⊗ P) := by
      rw [leftCylinderEndpoint, lift_whiskerLeft, leftCylinderEndpoint, comp_lift,
        SSet.comp_const, Category.comp_id, Category.id_comp]
    have hTop : leftCylinderEndpoint 1 (C ⊗ B) ≫ I ◁ i ≫ U' = (i ≫ L) ≫ g := by
      rw [← Category.assoc, hNatur, Category.assoc, hL, Category.assoc]
    have eq : (strictRowProbe g ((I ◁ i) ≫ U') (i ≫ L) hTop).left = p.left := by
      rw [← strictRowProbe_naturality]
      exact (congrArg (fun f : prismOver (C ⊗ P) ⟶ totalOver g ↦ (I ◁ i) ≫ f.left) eL).symm.trans hV
    exact strictRowProbe_label_injective g eq
  · apply rowArrowUnit_injective
    rw [rowArrowUnit_natural, hw', ← Category.assoc, hV, strictRowProbe_sourceCoordinate]
  · rw [← rowArrowUnit_one, hw']
    exact hL

end

end HigherToposTheory.AdjointFunctorCategories
