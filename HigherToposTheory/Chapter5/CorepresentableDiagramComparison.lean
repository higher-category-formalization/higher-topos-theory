module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.SmoothMaps

/-!
# Comparison of pointed pullbacks of equivalent diagrams

Equivalences in the functor quasicategory act on the literal pullbacks of
pointed spaces. The two endpoint maps into the fibration over the coherent
cylinder are weak homotopy equivalences on the actual vertex fibres.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev endpoint (K : SSet.{u}) (t : coherentIso.{u} _⦋0⦌) : K ⟶ K ⊗ coherentIso :=
  lift (𝟙 K) (SSet.const t)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_endpoint {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K)
    (t : coherentIso.{u} _⦋0⦌) :
    IsPullback (endpoint Δ[0] t) v (v ▷ coherentIso) (endpoint K t) := by
  apply IsPullback.mk'
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  · intro A a b _ _
    exact stdSimplex.isTerminalObj₀.hom_ext a b
  · intro A a b h
    refine ⟨a ≫ fst _ _, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · have hs := congrArg (· ≫ snd K coherentIso) h
        simpa [Category.assoc, SSet.comp_const] using hs.symm
    · have hf := congrArg (· ≫ fst K coherentIso) h
      simpa [Category.assoc] using hf

set_option backward.isDefEq.respectTransparency false in
private theorem endpoint_zigzag {K E : SSet.{u}} (p : E ⟶ K ⊗ coherentIso)
    (hp : leftFibrations p) (t : coherentIso.{u} _⦋0⦌) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd p (endpoint K t)))
      (Over.mk (p ≫ fst K coherentIso)) := by
  let i := endpoint K t
  let r := fst K coherentIso
  let s := pullback.fst p i
  let d := pullback.snd p i
  have hd : leftFibrations d := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hr : leftFibrations r := by
    apply leftFibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (CartesianMonoidalCategory.tensorProductIsBinaryProduct K coherentIso)
        terminalIsTerminal).flip
    intro A B j hj
    obtain ⟨i, _⟩ := hj
    exact coherentIso.rlp_terminal_from _ (MorphismProperty.monomorphisms.infer_property _)
  let f : Over.mk d ⟶ Over.mk (p ≫ r) := Over.homMk s (by
    change s ≫ p ≫ r = d
    rw [← Category.assoc, pullback.condition, Category.assoc]
    simp [i, r, d])
  refine LeftFibrationCovariantZigzag.of_vertexFibres f hd
    (leftFibrations.comp_mem _ _ hp hr) fun v ↦ ?_
  let a := ((Over.pullback v).map f).left
  let Q := pullback (p ≫ r) v
  let q : Q ⟶ Δ[0] ⊗ coherentIso :=
    lift (pullback.snd (p ≫ r) v) (pullback.fst (p ≫ r) v ≫ p ≫ snd K coherentIso)
  have hq : IsPullback (pullback.fst (p ≫ r) v) q p (v ▷ coherentIso) := by
    apply IsPullback.of_bot (v₂₂ := r) (v₂₁ := fst Δ[0] coherentIso)
      (h₃₁ := v)
    · simpa [q, r, CartesianMonoidalCategory.lift_fst] using IsPullback.of_hasPullback (p ≫ r) v
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, q]
        exact pullback.condition
      · simp [q]
    · apply IsPullback.mk' (CartesianMonoidalCategory.whiskerRight_fst v coherentIso)
      · intro A a b h₁ h₂
        apply CartesianMonoidalCategory.hom_ext
        · exact h₂
        · simpa [Category.assoc] using congrArg (· ≫ snd K coherentIso) h₁
      · intro A a b h
        refine ⟨lift b (a ≫ snd K coherentIso), ?_, by simp⟩
        apply CartesianMonoidalCategory.hom_ext
        · simpa [Category.assoc] using h.symm
        · simp
  have ha : a ≫ pullback.fst (p ≫ r) v = pullback.fst d v ≫ s := by
    simp [a, f, Over.pullback]
  have hA : IsPullback a (pullback.snd d v) q (endpoint Δ[0] t) := by
    apply IsPullback.of_right (h₁₂ := pullback.fst (p ≫ r) v)
      (v₁₃ := p) (h₂₂ := v ▷ coherentIso)
    · rw [ha, (isPullback_endpoint v t).w]
      exact (IsPullback.of_hasPullback d v).paste_horiz (IsPullback.of_hasPullback p i)
    · apply CartesianMonoidalCategory.hom_ext
      · simp [a, q, Over.pullback]
      · simp only [q, Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc a, ha, Category.assoc, ← Category.assoc s, pullback.condition]
        simp [i, SSet.comp_const]
    · exact hq
  have hlf : leftFibrations q := leftFibrations.of_isPullback hq hp
  exact simplicialGeometricWeakEquivalences_of_isCofinal
    ((isCofinal_of_isRightAnodyne (isRightAnodyne_coherentIso_endpoint Δ[0] t)).of_isPullback_isSmooth
      hA.flip (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations q).2 hlf)))

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism over the base gives a comparison between the left fibrations. -/
theorem LeftFibrationCovariantZigzag.of_iso {K : SSet.{u}} {P Q : Over K} (e : P ≅ Q)
    (hq : leftFibrations Q.hom) : LeftFibrationCovariantZigzag P Q := by
  have hp : leftFibrations P.hom :=
    (leftFibrations.arrow_mk_iso_iff
      (Arrow.isoMk ((Over.forget K).mapIso e) (Iso.refl _) (by simp))).2 hq
  refine Relation.EqvGen.rel _ _ ⟨hp, hq, e.hom, ?_⟩
  have : IsIso e.hom.left := ((Over.forget K).mapIso e).isIso_hom
  exact covariantHEquivalences_of_rlp_monomorphisms e.hom (MorphismProperty.rlp_of_isIso _ _)

/-- An equivalence of diagrams in the functor quasicategory gives a covariant
zigzag between the two canonical pointed-spaces pullbacks. -/
theorem pointedSpacesPullback_zigzag_of_areHomotopic {K : SSet.{u + 1}}
    {f g : K ⟶ spaces.{u}} (h : AreHomotopic f g) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd pointedSpacesProjection g)) := by
  let := coherentIso_kanComplex.{u + 1}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let p := pullback.snd pointedSpacesProjection H
  have hp : leftFibrations p :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hEndpoint (b : K ⟶ spaces.{u}) (t : coherentIso.{u + 1} _⦋0⦌)
      (hb : endpoint K t ≫ H = b) :
      LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection b))
        (Over.mk (p ≫ fst K coherentIso)) := by
    let j := endpoint K t
    have hs : IsPullback (pullback.fst p j ≫ pullback.fst pointedSpacesProjection H)
        (pullback.snd p j) pointedSpacesProjection b :=
      hb ▸ (IsPullback.of_hasPullback p j).paste_horiz (IsPullback.of_hasPullback pointedSpacesProjection H)
    let e : Over.mk (pullback.snd p j) ≅ Over.mk (pullback.snd pointedSpacesProjection b) :=
      Over.isoMk hs.isoPullback hs.isoPullback_hom_snd
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso e.symm (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp))
      (endpoint_zigzag p hp t)
  exact Relation.EqvGen.trans _ _ _ (hEndpoint f coherentIso.x₀ h₀)
    (Relation.EqvGen.symm _ _ (hEndpoint g coherentIso.x₁ h₁))

end

end HigherToposTheory
