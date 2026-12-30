module

public import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import HigherToposTheory.Chapter3.CartesianExponentials
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation

/-!
# Adjunctions along natural equivalences

Being a left adjoint to a fixed right functor is invariant under natural
equivalence of the left functor (HTT Proposition 5.2.2.8 and its proof:
the unit is determined only up to equivalence). We prove this directly on
associated cylinders. The cylinder of the original left functor is composed,
inside the functor quasicategory over the interval, with the natural
equivalence placed in the target fiber. Each component of the composite is the
long edge of a triangle whose first edge is coCartesian and whose last edge is
an equivalence, so it is coCartesian.

A natural equivalence is presented by a map `C ⊗ coherentIso ⟶ D`, as in the
interchange of Cartesian factors used for HTT Proposition A.3.6.15.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The forward edge of the walking isomorphism, as a map from the interval. -/
abbrev coherentIsoForward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- The backward edge of the walking isomorphism, as a map from the interval. -/
abbrev coherentIsoBackward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.inv.edge

namespace NaturalEquivalenceTransport

private theorem whiskerLeft_δ_zero (K : SSet.{u}) :
    K ◁ stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem whiskerLeft_δ_one (K : SSet.{u}) :
    K ◁ stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem intervalEdge_whiskerLeft {K : SSet.{u}} (x : K _⦋0⦌) (i : Fin 3) :
    IntervalCorrespondence.intervalEdge x ≫ K ◁ stdSimplex.δ i =
      stdSimplex.δ i ≫ lift (SSet.const x) (𝟙 (Δ[2] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem δ_two_comp_σ_one :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl

private theorem δ_one_comp_σ_one :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

private theorem δ_zero_comp_σ_one :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)

private theorem intervalFace_whiskerLeft_edge {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁)
    (K : SSet.{u}) :
    IntervalCorrespondence.intervalFace K 0 ≫ K ◁ SSet.yonedaEquiv.symm e.edge =
        lift (𝟙 K) (SSet.const x₀) ∧
      IntervalCorrespondence.intervalFace K 1 ≫ K ◁ SSet.yonedaEquiv.symm e.edge =
        lift (𝟙 K) (SSet.const x₁) := by
  have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : K ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ 1 := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : K ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ 0 := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have k0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : K ⟶ Δ[1]) ≫
      SSet.yonedaEquiv.symm e.edge = SSet.const x₀ := by
    rw [h0, Category.assoc, Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  have k1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : K ⟶ Δ[1]) ≫
      SSet.yonedaEquiv.symm e.edge = SSet.const x₁ := by
    rw [h1, Category.assoc, Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  constructor <;> apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simpa [IntervalCorrespondence.intervalFace] using k0
  · simp [IntervalCorrespondence.intervalFace]
  · simpa [IntervalCorrespondence.intervalFace] using k1

private theorem intervalEdge_whiskerLeft_edge {K X : SSet.{u}} (x : K _⦋0⦌)
    (j : (Δ[1] : SSet.{u}) ⟶ X) :
    IntervalCorrespondence.intervalEdge x ≫ K ◁ j = j ≫ lift (SSet.const x) (𝟙 X) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

end NaturalEquivalenceTransport

open NaturalEquivalenceTransport in
/-- An associated left cylinder can be composed with a pointwise invertible
natural transformation `f ⟶ f'` in the target. The base correspondence is
assumed Cartesian only to make the functor category over the interval an inner
fibration. -/
theorem IntervalCorrespondence.IsAssociatedLeft.of_pointwiseInvertible {C D : SSet.{u}}
    {M : IntervalCorrespondence C D} (hp : IsCartesianFibration M.projection) {f f' : C ⟶ D}
    (hf : M.IsAssociatedLeft f) (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ D)
    (h₀ : IntervalCorrespondence.intervalFace C 0 ≫ H = f)
    (h₁ : IntervalCorrespondence.intervalFace C 1 ≫ H = f')
    (hH : ∀ x : C _⦋0⦌, Nonempty
      (Edge.mk' (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x ≫ H))).InvStruct) :
    M.IsAssociatedLeft f' := by
  obtain ⟨F, hF⟩ := hf
  let U := curry F.hom
  let V := curry (H ≫ M.targetInclusion)
  let b := curry (snd C (Δ[2] : SSet.{u}) ≫ stdSimplex.σ (1 : Fin 2))
  let p := (ihom C).map M.projection
  let : InnerFibration p := (isCartesianFibration_ihom_map hp C).innerFibration
  have hMeet : stdSimplex.δ (0 : Fin 2) ≫ U = stdSimplex.δ (1 : Fin 2) ≫ V := by
    apply uncurry_injective
    simp only [U, V, uncurry_natural_left, uncurry_curry, whiskerLeft_δ_zero,
      whiskerLeft_δ_one, Category.assoc, reassoc_of% h₀, F.atTarget]
  have hFrontBase : stdSimplex.δ (2 : Fin 3) ≫ b = U ≫ p := by
    apply uncurry_injective
    change uncurry (stdSimplex.δ (2 : Fin 3) ≫ b) = uncurry (U ≫ (ihom C).map M.projection)
    rw [uncurry_natural_right, uncurry_natural_left]
    simp only [b, U, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd_assoc, F.over]
    rw [δ_two_comp_σ_one, Category.comp_id]
  have hLastBase : stdSimplex.δ (0 : Fin 3) ≫ b = V ≫ p := by
    apply uncurry_injective
    change uncurry (stdSimplex.δ (0 : Fin 3) ≫ b) = uncurry (V ≫ (ihom C).map M.projection)
    rw [uncurry_natural_right, uncurry_natural_left]
    have hTarget : M.targetInclusion ≫ M.projection =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      change (M.target ≫ pullback.fst _ _) ≫ M.projection = _
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    simp only [b, V, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      Category.assoc, hTarget, SSet.comp_const]
    rw [δ_zero_comp_σ_one]
    simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let P := horn₂₁.isPushout.{u}
  let a := P.desc U V hMeet
  have hU : horn₂₁.ι₀₁ ≫ a = U := P.inl_desc _ _ _
  have hV : horn₂₁.ι₁₂ ≫ a = V := P.inr_desc _ _ _
  let sq : CommSq a (horn 2 1).ι p b := ⟨by
    apply P.hom_ext
    · rw [← Category.assoc, hU, ← Category.assoc, horn.ι_ι, hFrontBase]
    · rw [← Category.assoc, hV, ← Category.assoc, horn.ι_ι, hLastBase]⟩
  have hl :=
    mem_innerFibrations p (horn 2 1).ι (innerHornInclusions.intro 1 (by decide) (by decide))
  obtain ⟨L⟩ := (hl.sq_hasLift sq).exists_lift
  let T := uncurry L.l
  have hFront : C ◁ stdSimplex.δ (2 : Fin 3) ≫ T = F.hom := by
    have he : stdSimplex.δ (2 : Fin 3) ≫ L.l = U := by
      rw [← horn.ι_ι (1 : Fin 3) (2 : Fin 3) (by decide), Category.assoc, L.fac_left]
      exact hU
    simpa only [T, U, uncurry_natural_left, uncurry_curry] using congrArg uncurry he
  have hLast : C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = H ≫ M.targetInclusion := by
    have he : stdSimplex.δ (0 : Fin 3) ≫ L.l = V := by
      rw [← horn.ι_ι (1 : Fin 3) (0 : Fin 3) (by decide), Category.assoc, L.fac_left]
      exact hV
    simpa only [T, V, uncurry_natural_left, uncurry_curry] using congrArg uncurry he
  have hOver : T ≫ M.projection = snd C Δ[2] ≫ stdSimplex.σ (1 : Fin 2) := by
    change uncurry L.l ≫ M.projection = _
    rw [← uncurry_natural_right]
    exact congrArg uncurry L.fac_right |>.trans (uncurry_curry _)
  let e := C ◁ stdSimplex.δ (1 : Fin 3) ≫ T
  refine ⟨⟨e, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · change (C ◁ stdSimplex.δ (1 : Fin 3) ≫ T) ≫ M.projection = _
    rw [Category.assoc, hOver, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      δ_one_comp_σ_one, Category.comp_id]
  · have h0 : IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (1 : Fin 3) =
        IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (2 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc,
          SSet.const_comp]
        rfl
    change IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = _
    rw [← Category.assoc, h0, Category.assoc, hFront, F.atSource]
  · have h1 : IntervalCorrespondence.intervalFace C 1 ≫ C ◁ stdSimplex.δ (1 : Fin 3) =
        IntervalCorrespondence.intervalFace C 1 ≫ C ◁ stdSimplex.δ (0 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd_assoc,
          SSet.const_comp]
        rfl
    change IntervalCorrespondence.intervalFace C 1 ≫ C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = _
    rw [← Category.assoc, h1, Category.assoc, hLast, reassoc_of% h₁]
  · let : InnerFibration M.projection := hp.innerFibration
    let σ := lift (SSet.const x) (𝟙 (Δ[2] : SSet.{u})) ≫ T
    have hσ (i : Fin 3) : stdSimplex.δ i ≫ σ =
        IntervalCorrespondence.intervalEdge x ≫ C ◁ stdSimplex.δ i ≫ T := by
      rw [← Category.assoc, ← intervalEdge_whiskerLeft, Category.assoc]
    have hFirst : IsCocartesianEdge M.projection (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
      rw [hσ, hFront]
      exact hF x
    have hInv : IsCocartesianEdge M.projection (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
      rw [hσ, hLast, isCocartesianEdge_iff_shared]
      apply isCocartesianEdge_of_invStruct
      refine ⟨((hH x).some.map M.targetInclusion).ofEq ?_⟩
      simp [SSet.yonedaEquiv_comp]
      rfl
    rw [isCocartesianEdge_iff_shared] at hFirst hInv
    have hLong := (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
      M.projection σ hFirst).1 hInv
    rw [← isCocartesianEdge_iff_shared, hσ] at hLong
    exact hLong

open NaturalEquivalenceTransport in
/-- An associated left functor can be replaced by a naturally equivalent one,
the equivalence running from the original functor at `x₀` to the new one at
`x₁`. -/
theorem IntervalCorrespondence.IsAssociatedLeft.of_coherentIso {C D : SSet.{u}}
    {M : IntervalCorrespondence C D} (hp : IsCartesianFibration M.projection) {f f' : C ⟶ D}
    (hf : M.IsAssociatedLeft f) (H : C ⊗ coherentIso.{u} ⟶ D)
    (h₀ : lift (𝟙 C) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 C) (SSet.const coherentIso.x₁) ≫ H = f') :
    M.IsAssociatedLeft f' := by
  obtain ⟨e₀, e₁⟩ := intervalFace_whiskerLeft_edge coherentIso.hom C
  refine hf.of_pointwiseInvertible hp (C ◁ coherentIsoForward ≫ H)
    (by rw [← Category.assoc, e₀, h₀]) (by rw [← Category.assoc, e₁, h₁]) fun x ↦ ?_
  rw [← Category.assoc, intervalEdge_whiskerLeft_edge, Category.assoc]
  exact ⟨coherentIso.invStructOfEqMapHom (g := lift (SSet.const x) (𝟙 _) ≫ H)
    (by simp [SSet.yonedaEquiv_comp])⟩

open NaturalEquivalenceTransport in
/-- An associated left functor can be replaced by a naturally equivalent one,
the equivalence running from the new functor at `x₀` to the original one at
`x₁`. -/
theorem IntervalCorrespondence.IsAssociatedLeft.of_coherentIso_symm {C D : SSet.{u}}
    {M : IntervalCorrespondence C D} (hp : IsCartesianFibration M.projection) {f f' : C ⟶ D}
    (hf : M.IsAssociatedLeft f) (H : C ⊗ coherentIso.{u} ⟶ D)
    (h₀ : lift (𝟙 C) (SSet.const coherentIso.x₀) ≫ H = f')
    (h₁ : lift (𝟙 C) (SSet.const coherentIso.x₁) ≫ H = f) :
    M.IsAssociatedLeft f' := by
  obtain ⟨e₀, e₁⟩ := intervalFace_whiskerLeft_edge coherentIso.inv C
  refine hf.of_pointwiseInvertible hp (C ◁ coherentIsoBackward ≫ H)
    (by rw [← Category.assoc, e₀, h₁]) (by rw [← Category.assoc, e₁, h₀]) fun x ↦ ?_
  rw [← Category.assoc, intervalEdge_whiskerLeft_edge, Category.assoc]
  exact ⟨(coherentIso.invStructHom.invStructInv.map
    (lift (SSet.const x) (𝟙 _) ≫ H)).ofEq (by simp [SSet.yonedaEquiv_comp])⟩

/-- **Left adjoints along natural equivalences.** If `f` is left adjoint to
`g` and `H : C ⊗ coherentIso ⟶ D` is a natural equivalence from `f` to `f'`,
then `f'` is left adjoint to `g`. -/
theorem IsQuasicategoryLeftAdjoint.of_coherentIso {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (H : C ⊗ coherentIso.{u} ⟶ D)
    (h₀ : lift (𝟙 C) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 C) (SSet.const coherentIso.x₁) ≫ H = f') :
    IsQuasicategoryLeftAdjoint f' g := by
  rw [isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence] at h ⊢
  exact h.of_coherentIso (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g)
    H h₀ h₁

/-- **Left adjoints along natural equivalences**, with the equivalence running
from `f'` to `f`. -/
theorem IsQuasicategoryLeftAdjoint.of_coherentIso_symm {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (H : C ⊗ coherentIso.{u} ⟶ D)
    (h₀ : lift (𝟙 C) (SSet.const coherentIso.x₀) ≫ H = f')
    (h₁ : lift (𝟙 C) (SSet.const coherentIso.x₁) ≫ H = f) :
    IsQuasicategoryLeftAdjoint f' g := by
  rw [isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence] at h ⊢
  exact h.of_coherentIso_symm
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g) H h₀ h₁

end

end HigherToposTheory
