module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonRelativeEdge
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import LeanFormalizations.Quasicategories.TwistedArrowHorn
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare

/-!
# Transport of a prescribed normalization on a subobject

In the section-space fibration, lift the given boundary path at its terminal
point. Its initial point now has *normalized* boundary. After normalization
relative to this fixed boundary we compose the two paths over the degeneracy
of the original boundary path. Thus no reparametrization, reversal, or change
of the prescribed homotopy is needed.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.WeakExponentialLimit
noncomputable section

variable {A K X Y C : SSet.{u}}

private theorem liftLast {p : X ⟶ Y} [Fibration p] (a : (Δ[0] : SSet.{u}) ⟶ X)
    (h : (Δ[1] : SSet.{u}) ⟶ Y) (w : a ≫ p = stdSimplex.δ 0 ≫ h) :
    ∃ k : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ k = a ∧ k ≫ p = h := by
  let f := (horn (1 : ℕ) (1 : Fin 2)).ι ≫ stdSimplex.σ 0
  have e : horn.ι (1 : Fin 2) 0 (by decide) ≫ f = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have sq : CommSq (f ≫ a) (horn 1 1).ι p h := by
    constructor
    apply horn.hom_ext'
    intro i hi
    have : i = 0 := (by decide : ∀ j : Fin 2, j ≠ 1 → j = 0) i hi
    subst i
    rw [← Category.assoc, ← Category.assoc, e, Category.id_comp, w, horn.ι_ι_assoc]
  refine ⟨sq.lift, ?_, sq.fac_right⟩
  rw [← horn.ι_ι (1 : Fin 2) 0 (by decide), Category.assoc, sq.fac_left,
    ← Category.assoc, e, Category.id_comp]

private theorem appendVertical {p : X ⟶ Y} [Fibration p]
    (l r : (Δ[1] : SSet.{u}) ⟶ X)
    (w : stdSimplex.δ 0 ≫ l = stdSimplex.δ 1 ≫ r)
    (v : l ≫ p = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ r ≫ p) :
    ∃ k : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 1 ≫ k = stdSimplex.δ 1 ≫ l ∧
      stdSimplex.δ 0 ≫ k = stdSimplex.δ 0 ≫ r ∧ k ≫ p = r ≫ p := by
  let P := horn₂₁.isPushout.{u}
  have e₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ 2 := by simp
  have e₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ 0 := by simp
  have sq : CommSq (P.desc l r w) (horn 2 1).ι p (stdSimplex.σ 0 ≫ r ≫ p) := by
    constructor
    apply P.hom_ext
    · rw [P.inl_desc_assoc, v, ← Category.assoc horn₂₁.ι₀₁, e₂, ← Category.assoc (stdSimplex.δ 2)]
      erw [stdSimplex.δ_comp_σ_of_gt (j := (0 : Fin 1)) (i := 1) (by decide), Category.assoc]
    · rw [P.inr_desc_assoc, ← Category.assoc horn₂₁.ι₁₂, e₀, ← Category.assoc (stdSimplex.δ 0)]
      erw [stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)), Category.id_comp]
  refine ⟨stdSimplex.δ 1 ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    erw [stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl |>.symm, Category.assoc,
      ← e₂, Category.assoc, sq.fac_left, P.inl_desc]
  · rw [← Category.assoc]
    erw [stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl, Category.assoc,
      ← e₀, Category.assoc, sq.fac_left, P.inr_desc]
  · rw [Category.assoc, sq.fac_right, ← Category.assoc]
    erw [stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)), Category.id_comp]

private theorem fstCancel {f g : K ⟶ X}
    (h : fst K (Δ[0] : SSet.{u}) ≫ f = fst K _ ≫ g) : f = g := by
  let j := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  simpa only [← Category.assoc, j, lift_fst, Category.id_comp] using
    congrArg (fun a ↦ j ≫ a) h

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

/-- Normalize a section whose restriction is already normalized, keeping that
restriction fixed throughout the homotopy. -/
@[expose] def NormalizesRel (i : A ⟶ K) (a : twistedArrow K ⟶ twistedArrow C) : Prop :=
  ∃ G : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C, IsCutNormalization a G ∧
    tw i ▷ Δ[1] ≫ G = fst _ _ ≫ tw i ≫ a

/-- The transport argument works for any fibration of the two actual spaces
of sections. Only the fiber over the base diagram of `a` is involved. -/
theorem extendsCutNormalizations_of_normalizesRel (i : A ⟶ K)
    (a : twistedArrow K ⟶ twistedArrow C)
    (hf : Fibration (sectionSpaceRestriction (tw i) (twistedArrowProjection C)
      (a ≫ twistedArrowProjection C)))
    (h : ∀ b : twistedArrow K ⟶ twistedArrow C,
      b ≫ twistedArrowProjection C = a ≫ twistedArrowProjection C →
      CutNormalized (tw i ≫ b) → NormalizesRel i b) :
    ExtendsCutNormalizations i a := by
  intro H hH
  let j := tw i
  let p := twistedArrowProjection C
  let g := a ≫ p
  let r := sectionSpaceRestriction j p g
  let t := (sectionSpaceHomEquiv p g Δ[0]).symm ⟨fst _ _ ≫ a, Category.assoc ..⟩
  let u := (sectionSpaceHomEquiv p (j ≫ g) Δ[1]).symm
    ⟨H, by rw [hH.2.1, Category.assoc j]; rfl⟩
  have w : t ≫ r = stdSimplex.δ 0 ≫ u := by
    apply (sectionSpaceHomEquiv p (j ≫ g) Δ[0]).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_parameter,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, topWhisker, Category.assoc, hH.1]
    exact whiskerRight_fst_assoc ..
  obtain ⟨k, hk, kr⟩ := liftLast t u w
  let B := (sectionSpaceHomEquiv p g Δ[1] k).val
  have b₁ : ι₁ ≫ B = a := by
    apply fstCancel
    rw [← Category.assoc, ← topWhisker, ← sectionSpaceHomEquiv_comp_parameter, hk,
      Equiv.apply_symm_apply]
  have jb : j ▷ Δ[1] ≫ B = H := by
    rw [← sectionSpaceHomEquiv_comp_restriction, kr, Equiv.apply_symm_apply]
  let b := ι₀ ≫ B
  have bp : b ≫ p = g := by
    rw [show b = ι₀ ≫ B from rfl, Category.assoc, (sectionSpaceHomEquiv p g Δ[1] k).property,
      ι₀_fst_assoc]
  have jb₀ : j ≫ b = ι₀ ≫ H := by
    rw [show b = ι₀ ≫ B from rfl, ← Category.assoc, bottomNat, Category.assoc, jb]
  obtain ⟨L, hL, jL⟩ := h b bp (jb₀.symm ▸ hH.2.2)
  let l := (sectionSpaceHomEquiv p g Δ[1]).symm ⟨L, by rw [hL.2.1, bp]⟩
  have meet : stdSimplex.δ 0 ≫ l = stdSimplex.δ 1 ≫ k := by
    apply (sectionSpaceHomEquiv p g Δ[0]).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter,
      Equiv.apply_symm_apply, topWhisker, bottomWhisker, Category.assoc, hL.1, Category.assoc]
  have vertical : l ≫ r = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ k ≫ r := by
    apply (sectionSpaceHomEquiv p (j ≫ g) Δ[1]).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, Equiv.apply_symm_apply, jL, kr,
      sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_parameter,
      Equiv.apply_symm_apply, bottomWhisker, Category.assoc, whiskerLeft_fst_assoc, jb₀]
  obtain ⟨m, ml, mk, mr⟩ := appendVertical l k meet vertical
  let M := sectionSpaceHomEquiv p g Δ[1] m
  refine ⟨M.val, ⟨?_, M.property, ?_⟩, ?_⟩
  · apply fstCancel
    rw [← Category.assoc, ← topWhisker, ← sectionSpaceHomEquiv_comp_parameter, mk, hk,
      Equiv.apply_symm_apply]
  · have e : ι₀ ≫ M.val = ι₀ ≫ L := by
      apply fstCancel
      rw [← Category.assoc, ← bottomWhisker, ← sectionSpaceHomEquiv_comp_parameter, ml,
        sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, bottomWhisker, Category.assoc]
    rw [e]
    exact hL.2.2
  · rw [← sectionSpaceHomEquiv_comp_restriction, mr, kr, Equiv.apply_symm_apply]

/-- For fixed diagrams the moving-boundary and stationary-boundary problems
are equivalent, provided the twisted projection is a right fibration. -/
theorem extendsCutNormalizations_iff_normalizesRel (i : A ⟶ K) [Mono i]
    (hp : rightFibrations (twistedArrowProjection C)) (Z E : K ⟶ C) :
    (∀ a : twistedArrow K ⟶ twistedArrow C,
      a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z →
      a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E →
      ExtendsCutNormalizations i a) ↔
    (∀ a : twistedArrow K ⟶ twistedArrow C,
      a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z →
      a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E →
      CutNormalized (tw i ≫ a) → NormalizesRel i a) := by
  constructor
  · intro h a hz he hn
    apply h a hz he (fst _ _ ≫ tw i ≫ a)
    exact ⟨by rw [ι₁_fst_assoc], Category.assoc .., by rw [ι₀_fst_assoc]; exact hn⟩
  · intro h a hz he
    have : Mono (tw i) := (NatTrans.mono_iff_mono_app _).mpr fun d ↦
      (NatTrans.mono_iff_mono_app i).mp inferInstance (twistedArrowOrdinal.op.obj d)
    apply extendsCutNormalizations_of_normalizesRel i a (fibration_sectionSpaceRestriction hp _ _)
    intro b hb
    apply h b
    · rw [← twistedArrowProjection_fst, ← Category.assoc, hb, Category.assoc,
        twistedArrowProjection_fst, hz]
    · rw [← twistedArrowProjection_snd, ← Category.assoc, hb, Category.assoc,
        twistedArrowProjection_snd, he]

/-- The comparison problem now only needs deformations fixed on the
boundary, starting with dimension two. -/
theorem rightTransformationsToEnd_surjective_of_normalizesRel [C.Quasicategory]
    {Z E : K ⟶ C}
    (h : ∀ (n : ℕ) (F G : Δ[n+2] ⟶ C) (a : twistedArrow Δ[n+2] ⟶ twistedArrow C),
      a ≫ twistedArrowSource C = twistedArrowSource _ ≫ F →
      a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map G →
      CutNormalized (tw (boundary (n+2)).ι ≫ a) → NormalizesRel (boundary (n+2)).ι a)
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) := by
  apply rightTransformationsToEnd_surjective_of_higherCutExtension _ s
  intro n F G
  exact (extendsCutNormalizations_iff_normalizesRel _ (rightFibrations_twistedArrowProjection C) F G).mpr (h n F G)

end
end HigherToposTheory.WeakExponentialLimit
