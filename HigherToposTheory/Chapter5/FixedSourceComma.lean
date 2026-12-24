module

public import HigherToposTheory.Chapter2.LeftAnodynePrism
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.PushoutPasting
public import LeanFormalizations.Quasicategories.FixedSourceArrows
public import LeanFormalizations.Quasicategories.InitialObjects

import LeanFormalizations.Quasicategories.CoherentZeroTriangles

/-!
# Initial objects of `T ×_Y Y^{x/}`

For a map `g : T ⟶ Y` of simplicial sets and a vertex `x` of `Y` let `fixedSourceComma x g` be the
pullback of `Y^{x/} ⟶ Y` along `g`. Its objects are the pairs of an object `t` of `T` and a morphism
`x ⟶ g(t)`; an initial object is a universal such morphism.

## Main declarations

- `fixedSourceComma x g`, `fixedSourceCommaProjection x g`: the pullback and its projection to `T`.
- `fixedSourceCommaEquiv x g K`: maps `K ⟶ T ×_Y Y^{x/}` are maps `t : K ⟶ T` with a homotopy from
  the constant map at `x` to `g ∘ t`.
- `isInitial_fixedSourceComma_of_isLeftFibration`: for a left fibration `q : P ⟶ F` with an initial
  object `σ`, initial objects of `T ×_F P` give initial objects of `T ×_F F^{q(σ)/}`.
- `exists_prismExtension`: the lifting problem for `∂Δⁿ × Δ¹ ∪ Δⁿ × {0} ⊆ Δⁿ × Δ¹`.
- `isInitial_iff_of_homEquiv`: initial vertices correspond under a natural bijection of maps.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex fixedSourceArrows
  fixedSourceArrowsTarget fixedSourceArrowsHomEquiv leftCylinderEndpoint isInitial_iff_boundary)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Extensions over a prism -/

private theorem whiskerLeft_initialEndpoint_ι (K : SSet.{u}) :
    K ◁ (initialEndpoint.{u}).ι = fst K _ ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨k, e, he⟩
    apply stdSimplex.ext
    intro j
    have : e ∈ (initialEndpoint.{u}).obj (op ⦋d⦌) := he
    simp only [initialEndpoint, stdSimplex.mem_face_iff, Finset.mem_singleton] at this
    exact this j

/-- To extend a map from `∂Δⁿ × Δ¹ ∪ Δⁿ × {0}` it suffices to extend the two pieces: every lifting
problem for the initial prism is given by a map on the side, a map on the bottom and a map on the
base. -/
theorem exists_prismExtension {X Y : SSet.{u}} {p : X ⟶ Y} {n : ℕ}
    (side : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X) (f₀ : (Δ[n] : SSet.{u}) ⟶ X)
    (g : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ side = (boundary n).ι ≫ f₀)
    (hs : side ≫ p = (boundary n).ι ▷ Δ[1] ≫ g) (hg : SSet.ι₀ ≫ g = f₀ ≫ p)
    (H : ∀ (top : (initialPrism n : SSet.{u}) ⟶ X) (sq : CommSq top (initialPrism n).ι p g),
      Subcomplex.unionProd.ι₂ _ _ ≫ top = side → sq.HasLift) :
    ∃ f : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      (boundary n).ι ▷ Δ[1] ≫ f = side ∧ SSet.ι₀ ≫ f = f₀ ∧ f ≫ p = g := by
  let P := Subcomplex.unionProd.isPushout (boundary.{u} n) initialEndpoint
  have hw : (boundary n).ι ▷ (initialEndpoint : SSet.{u}) ≫ fst _ _ ≫ f₀ =
      (boundary n : SSet.{u}) ◁ (initialEndpoint.{u}).ι ≫ side := by
    rw [whiskerLeft_initialEndpoint_ι, Category.assoc, h₀,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let top : (initialPrism n : SSet.{u}) ⟶ X := P.desc (fst _ _ ≫ f₀) side hw
  have hl : Subcomplex.unionProd.ι₁ _ _ ≫ top = fst _ _ ≫ f₀ := P.inl_desc _ _ _
  have hr : Subcomplex.unionProd.ι₂ _ _ ≫ top = side := P.inr_desc _ _ _
  have sq : CommSq top (initialPrism n).ι p g := ⟨by
    apply P.hom_ext
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hl)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ g) (Subcomplex.unionProd.ι₁_ι _ _).symm)
      rw [whiskerLeft_initialEndpoint_ι, Category.assoc, Category.assoc, hg]
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hr)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact hs.trans (congrArg (· ≫ g) (Subcomplex.unionProd.ι₂_ι _ _).symm)⟩
  obtain ⟨⟨f, hf, hfp⟩⟩ := H top sq hr
  refine ⟨f, ?_, ?_, hfp⟩
  · exact (congrArg (Subcomplex.unionProd.ι₂ _ _ ≫ ·) hf).trans hr
  · let z : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ (initialEndpoint : SSet.{u}) :=
      lift (𝟙 _) (SSet.const ⟨stdSimplex.obj₀Equiv.symm 0, by
        simp only [initialEndpoint, stdSimplex.mem_face_iff, Finset.mem_singleton]
        exact fun _ ↦ rfl⟩)
    have hz : (SSet.ι₀ : (Δ[n] : SSet.{u}) ⟶ _) = z ≫ Δ[n] ◁ (initialEndpoint.{u}).ι := by
      rw [whiskerLeft_initialEndpoint_ι, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    have h₁ : Δ[n] ◁ (initialEndpoint.{u}).ι ≫ f = fst _ _ ≫ f₀ := by
      exact (congrArg (Subcomplex.unionProd.ι₁ _ _ ≫ ·) hf).trans hl
    rw [hz, Category.assoc, h₁, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-! ### The simplicial set `T ×_Y Y^{x/}` -/

/-- For a vertex `x` of `Y` and a map `g : T ⟶ Y`, the simplicial set `T ×_Y Y^{x/}`: its simplices
are simplices of `T` together with a homotopy from the constant simplex `x` to their image. -/
abbrev fixedSourceComma {T Y : SSet.{u}} (x : Y _⦋0⦌) (g : T ⟶ Y) : SSet.{u} :=
  pullback (fixedSourceArrowsTarget x) g

/-- The projection `T ×_Y Y^{x/} ⟶ T`. -/
abbrev fixedSourceCommaProjection {T Y : SSet.{u}} (x : Y _⦋0⦌) (g : T ⟶ Y) :
    fixedSourceComma x g ⟶ T :=
  pullback.snd (fixedSourceArrowsTarget x) g

private theorem ι₀_braiding (K : SSet.{u}) :
    SSet.ι₀ ≫ (β_ K (Δ[1] : SSet.{u})).hom = leftCylinderEndpoint 0 K :=
  LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint K

private theorem ι₁_braiding (K : SSet.{u}) :
    SSet.ι₁ ≫ (β_ K (Δ[1] : SSet.{u})).hom = leftCylinderEndpoint 1 K :=
  LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint K

private theorem endpoint_braiding₀ (K : SSet.{u}) :
    leftCylinderEndpoint 0 K ≫ (β_ K (Δ[1] : SSet.{u})).inv = SSet.ι₀ := by
  rw [← ι₀_braiding, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem endpoint_braiding₁ (K : SSet.{u}) :
    leftCylinderEndpoint 1 K ≫ (β_ K (Δ[1] : SSet.{u})).inv = SSet.ι₁ := by
  rw [← ι₁_braiding, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A map `K ⟶ T ×_Y Y^{x/}` is a map `t : K ⟶ T` with a homotopy `K × Δ¹ ⟶ Y` from the constant map
`x` to `t ≫ g`. -/
def fixedSourceCommaEquiv {T Y : SSet.{u}} (x : Y _⦋0⦌) (g : T ⟶ Y) (K : SSet.{u}) :
    (K ⟶ fixedSourceComma x g) ≃
      { q : (K ⟶ T) × (K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) //
        SSet.ι₀ ≫ q.2 = SSet.const x ∧ SSet.ι₁ ≫ q.2 = q.1 ≫ g } where
  toFun a := ⟨(a ≫ pullback.snd _ _, (β_ K Δ[1]).hom ≫
      (fixedSourceArrowsHomEquiv x (a ≫ pullback.fst _ _)).val), by
    constructor
    · rw [← Category.assoc, ι₀_braiding]
      exact (fixedSourceArrowsHomEquiv x _).property
    · dsimp only
      rw [← Category.assoc, ι₁_braiding,
        LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_target, Category.assoc,
        Category.assoc, pullback.condition]⟩
  invFun q := pullback.lift
    ((fixedSourceArrowsHomEquiv x).symm ⟨(β_ K Δ[1]).inv ≫ q.val.2, by
      rw [← Category.assoc, endpoint_braiding₀, q.property.1]⟩) q.val.1 (by
      rw [← LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_target,
        Equiv.apply_symm_apply, ← Category.assoc, endpoint_braiding₁, q.property.2])
  left_inv a := by
    dsimp only
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply (fixedSourceArrowsHomEquiv x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact Iso.inv_hom_id_assoc _ _
    · rw [pullback.lift_snd]
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · exact pullback.lift_snd _ _ _
    · dsimp only
      rw [pullback.lift_fst, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

theorem fixedSourceCommaEquiv_fst {T Y : SSet.{u}} (x : Y _⦋0⦌) (g : T ⟶ Y) {K : SSet.{u}}
    (a : K ⟶ fixedSourceComma x g) :
    (fixedSourceCommaEquiv x g K a).val.1 = a ≫ fixedSourceCommaProjection x g := by
  rfl

theorem fixedSourceCommaEquiv_snd {T Y : SSet.{u}} (x : Y _⦋0⦌) (g : T ⟶ Y) {K : SSet.{u}}
    (a : K ⟶ fixedSourceComma x g) :
    (fixedSourceCommaEquiv x g K a).val.2 =
      (β_ K Δ[1]).hom ≫ (fixedSourceArrowsHomEquiv x (a ≫ pullback.fst _ _)).val := by
  rfl

/-- Naturality of `fixedSourceCommaEquiv` in the test object. -/
theorem fixedSourceCommaEquiv_precomp {T Y : SSet.{u}} (x : Y _⦋0⦌) (g : T ⟶ Y) {K L : SSet.{u}}
    (i : K ⟶ L) (a : L ⟶ fixedSourceComma x g) :
    (fixedSourceCommaEquiv x g K (i ≫ a)).val =
      (i ≫ (fixedSourceCommaEquiv x g L a).val.1,
        i ▷ Δ[1] ≫ (fixedSourceCommaEquiv x g L a).val.2) := by
  apply Prod.ext
  · exact Category.assoc _ _ _
  · dsimp only [fixedSourceCommaEquiv, Equiv.coe_fn_mk]
    rw [Category.assoc, LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_naturality]
    exact (BraidedCategory.braiding_naturality_left_assoc i (Δ[1] : SSet.{u}) _).symm

/-- The map to `T ×_Y Y^{x/}` given by a map to `T` and a homotopy. -/
def fixedSourceCommaLift {T Y : SSet.{u}} {x : Y _⦋0⦌} {g : T ⟶ Y} {K : SSet.{u}} (t : K ⟶ T)
    (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ h = SSet.const x) (h₁ : SSet.ι₁ ≫ h = t ≫ g) :
    K ⟶ fixedSourceComma x g :=
  (fixedSourceCommaEquiv x g K).symm ⟨(t, h), h₀, h₁⟩

section Lift

variable {T Y : SSet.{u}} {x : Y _⦋0⦌} {g : T ⟶ Y} {K : SSet.{u}} (t : K ⟶ T)
  (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ h = SSet.const x) (h₁ : SSet.ι₁ ≫ h = t ≫ g)

@[simp]
theorem fixedSourceCommaEquiv_lift :
    (fixedSourceCommaEquiv x g K (fixedSourceCommaLift t h h₀ h₁)).val = (t, h) :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

@[reassoc (attr := simp)]
theorem fixedSourceCommaLift_projection :
    fixedSourceCommaLift t h h₀ h₁ ≫ fixedSourceCommaProjection x g = t :=
  congrArg Prod.fst (fixedSourceCommaEquiv_lift t h h₀ h₁)

/-- Two maps to `T ×_Y Y^{x/}` agree when they have the same data. -/
theorem fixedSourceComma_hom_ext {a b : K ⟶ fixedSourceComma x g}
    (hab : (fixedSourceCommaEquiv x g K a).val = (fixedSourceCommaEquiv x g K b).val) : a = b :=
  (fixedSourceCommaEquiv x g K).injective (Subtype.ext hab)

theorem comp_fixedSourceCommaLift {L : SSet.{u}} (i : L ⟶ K) :
    i ≫ fixedSourceCommaLift t h h₀ h₁ = fixedSourceCommaLift (i ≫ t) (i ▷ Δ[1] ≫ h)
      (by rw [SSet.ι₀_comp_assoc, h₀, SSet.comp_const])
      (by rw [SSet.ι₁_comp_assoc, h₁, Category.assoc]) := by
  apply fixedSourceComma_hom_ext
  rw [fixedSourceCommaEquiv_precomp, fixedSourceCommaEquiv_lift, fixedSourceCommaEquiv_lift]

end Lift

/-! ### Transfer along a left fibration -/

/-- Let `q : P ⟶ F` be a left fibration of ∞-categories, `σ` an initial object of `P` and
`g : T ⟶ F` a map. If `(p, t)` is an initial object of `P ×_F T` and `H : σ ⟶ p` is an edge, then
`(t, q(H))` is an initial object of `T ×_F F^{q(σ)/}`. -/
theorem isInitial_fixedSourceComma_of_isLeftFibration {P F T : SSet.{u}} [P.Quasicategory]
    {q : P ⟶ F} (hq : IsLeftFibration q) {σ : P _⦋0⦌} (hσ : IsInitial P σ) (g : T ⟶ F)
    (r : (Δ[0] : SSet.{u}) ⟶ pullback q g) (hr : IsInitial _ (SSet.yonedaEquiv r))
    (H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ P) (H₀ : SSet.ι₀ ≫ H = SSet.const σ)
    (H₁ : SSet.ι₁ ≫ H = r ≫ pullback.fst q g) {x : F _⦋0⦌} (hx : q.app (op ⦋0⦌) σ = x)
    (h₀ : SSet.ι₀ ≫ H ≫ q = SSet.const x) (h₁ : SSet.ι₁ ≫ H ≫ q = (r ≫ pullback.snd q g) ≫ g) :
    IsInitial (fixedSourceComma x g)
      (SSet.yonedaEquiv (fixedSourceCommaLift (r ≫ pullback.snd q g) (H ≫ q) h₀ h₁)) := by
  subst hx
  let M := fixedSourceComma σ (pullback.fst q g)
  let D := fixedSourceCommaEquiv σ (pullback.fst q g) M (𝟙 M)
  let Φ : M ⟶ fixedSourceComma (q.app (op ⦋0⦌) σ) g :=
    fixedSourceCommaLift (D.val.1 ≫ pullback.snd q g) (D.val.2 ≫ q)
      (by rw [← Category.assoc, D.property.1, SSet.const_comp])
      (by rw [← Category.assoc, D.property.2, Category.assoc, pullback.condition, Category.assoc])
  have hΦ {K : SSet.{u}} (a : K ⟶ M) : (fixedSourceCommaEquiv _ g K (a ≫ Φ)).val =
      ((fixedSourceCommaEquiv σ (pullback.fst q g) K a).val.1 ≫ pullback.snd q g,
        (fixedSourceCommaEquiv σ (pullback.fst q g) K a).val.2 ≫ q) := by
    have ha := fixedSourceCommaEquiv_precomp σ (pullback.fst q g) a (𝟙 M)
    rw [Category.comp_id] at ha
    rw [fixedSourceCommaEquiv_precomp, fixedSourceCommaEquiv_lift, ha]
    simp only [D, Category.assoc]
  let m : (Δ[0] : SSet.{u}) ⟶ M := fixedSourceCommaLift r H H₀ H₁
  have hm : m ≫ Φ = fixedSourceCommaLift (r ≫ pullback.snd q g) (H ≫ q) h₀ h₁ := by
    apply fixedSourceComma_hom_ext
    rw [hΦ, fixedSourceCommaEquiv_lift, fixedSourceCommaEquiv_lift]
  have hproj : trivialKanFibrations (fixedSourceCommaProjection σ (pullback.fst q g)) := by
    have h :=
      LeanFormalizations.Quasicategories.rlp_monomorphisms_fixedSourceArrowsTarget_of_isInitial
      σ hσ
    rw [SSet.rlp_monomorphisms] at h
    exact trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) h
  have hΦt : trivialKanFibrations Φ := by
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    let A := fixedSourceCommaEquiv σ (pullback.fst q g) _ a
    let B := fixedSourceCommaEquiv (q.app (op ⦋0⦌) σ) g _ b
    have hAB := congrArg (fun c ↦ (fixedSourceCommaEquiv _ g _ c).val) sq.w
    dsimp only at hAB
    rw [hΦ, fixedSourceCommaEquiv_precomp] at hAB
    obtain ⟨f, hf, hf₀, hfq⟩ := exists_prismExtension (p := q) A.val.2
      (SSet.const σ) B.val.2 (A.property.1.trans (SSet.comp_const _ _).symm)
      (congrArg Prod.snd hAB) (B.property.1.trans (SSet.const_comp _ _).symm)
      (fun top sq _ ↦ ((isLeftFibration_iff_initialPrism q).1 hq n).sq_hasLift sq)
    let c := fixedSourceCommaLift (x := σ) (g := pullback.fst q g)
      (pullback.lift (SSet.ι₁ ≫ f) B.val.1 (by rw [Category.assoc, hfq, B.property.2])) f hf₀
      (pullback.lift_fst _ _ _).symm
    refine ⟨⟨c, ?_, ?_⟩⟩
    · apply fixedSourceComma_hom_ext
      rw [fixedSourceCommaEquiv_precomp, fixedSourceCommaEquiv_lift]
      refine Prod.ext (pullback.hom_ext ?_ ?_) hf
      · rw [Category.assoc, pullback.lift_fst, ← A.property.2, ← hf, SSet.ι₁_comp_assoc]
      · rw [Category.assoc, pullback.lift_snd]
        exact (congrArg Prod.fst hAB).symm
    · apply fixedSourceComma_hom_ext
      rw [hΦ, fixedSourceCommaEquiv_lift]
      exact Prod.ext (pullback.lift_snd _ _ _) hfq
  have hmi : IsInitial M (SSet.yonedaEquiv m) := by
    apply (isInitial_iff_of_trivialKanFibrations hproj _).2
    rw [← SSet.yonedaEquiv_comp, fixedSourceCommaLift_projection]
    exact hr
  have h := (isInitial_iff_of_trivialKanFibrations hΦt _).1 hmi
  rwa [← SSet.yonedaEquiv_comp, hm] at h

/-- An equivalence, natural in the test object, between maps to `X` and maps to `Y` preserves and
reflects strongly initial vertices. -/
theorem isInitial_iff_of_homEquiv {X Y : SSet.{u}} (e : ∀ K : SSet.{u}, (K ⟶ X) ≃ (K ⟶ Y))
    (he : ∀ {K L : SSet.{u}} (i : K ⟶ L) (a : L ⟶ X), e K (i ≫ a) = i ≫ e L a)
    (z : (Δ[0] : SSet.{u}) ⟶ X) :
    IsInitial X (SSet.yonedaEquiv z) ↔ IsInitial Y (SSet.yonedaEquiv (e _ z)) := by
  have h (K : SSet.{u}) (a : K ⟶ X) : a ≫ e X (𝟙 X) = e K a := by rw [← he, Category.comp_id]
  let i : X ≅ Y :=
    { hom := e X (𝟙 X)
      inv := (e Y).symm (𝟙 Y)
      hom_inv_id := by
        apply (e X).injective
        rw [he, Equiv.apply_symm_apply, Category.comp_id]
      inv_hom_id := by rw [h, Equiv.apply_symm_apply] }
  have hi : trivialKanFibrations i.hom :=
    have : IsIso i.hom := i.isIso_hom
    trivialKanFibrations.of_isIso _
  rw [isInitial_iff_of_trivialKanFibrations hi,
    ← SSet.yonedaEquiv_comp]
  change IsInitial Y (SSet.yonedaEquiv (z ≫ e X (𝟙 X))) ↔ _
  rw [h]

end

end HigherToposTheory
