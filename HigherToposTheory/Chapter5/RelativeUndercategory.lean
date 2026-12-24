module

public import HigherToposTheory.Chapter5.FixedSourceComma
public import HigherToposTheory.Chapter2.CartesianFibrations

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryCartesian

/-!
# A relative undercategory over a base

Let `p : X ⟶ S` and `b : B ⟶ S` be maps of simplicial sets, and let `a : B ⟶ X` and
`e : B × T ⟶ X` be maps over `S`. We construct a simplicial set `E` over `B` whose vertices over `β`
are the pairs of a vertex `t` of `T` and an edge `a(β) ⟶ e(β, t)` in the fibre of `p` over `b(β)`.
If `p` is a Cartesian fibration, `T` is an ∞-category and `e` carries the edges `(ε, id_t)` to
`p`-Cartesian edges, then `E ⟶ B` is a Cartesian fibration.

## Main declarations

- `relativeUndercategory p b a e`, `relativeUndercategoryProjection p b a e`: the simplicial set `E`
  and its projection to `B`.
- `relativeUndercategoryEquiv p b a e K`: maps `K ⟶ E` are the data `RelativeUndercategoryData`.
- `isCartesianFibration_relativeUndercategoryProjection`: the projection is a Cartesian fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Paths as homotopies -/

private def pathEquiv (K X : SSet.{u}) :
    (K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) ≃ (K ⊗ (Δ[1] : SSet.{u}) ⟶ X) where
  toFun a := (β_ K Δ[1]).hom ≫ uncurry a
  invFun h := curry ((β_ K Δ[1]).inv ≫ h)
  left_inv a := by dsimp only; rw [Iso.inv_hom_id_assoc, curry_uncurry]
  right_inv h := by dsimp only; rw [uncurry_curry, Iso.hom_inv_id_assoc]

private theorem pathEquiv_precomp {K L X : SSet.{u}} (i : K ⟶ L)
    (a : L ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    pathEquiv K X (i ≫ a) = i ▷ Δ[1] ≫ pathEquiv L X a := by
  dsimp only [pathEquiv, Equiv.coe_fn_mk]
  rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

private theorem pathEquiv_postcomp {K X Y : SSet.{u}} (p : X ⟶ Y)
    (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    pathEquiv K Y (a ≫ (ihom Δ[1]).map p) = pathEquiv K X a ≫ p := by
  dsimp only [pathEquiv, Equiv.coe_fn_mk]
  rw [uncurry_natural_right, Category.assoc]

private theorem pathEquiv_zero {K X : SSet.{u}} (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    SSet.ι₀ ≫ pathEquiv K X a = a ≫ arrowEndpoint X 0 := by
  obtain ⟨h, rfl⟩ := (pathEquiv K X).symm.surjective a
  rw [Equiv.apply_symm_apply]
  dsimp only [pathEquiv, Equiv.coe_fn_symm_mk]
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem pathEquiv_one {K X : SSet.{u}} (a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    SSet.ι₁ ≫ pathEquiv K X a = a ≫ arrowEndpoint X 1 := by
  obtain ⟨h, rfl⟩ := (pathEquiv K X).symm.surjective a
  rw [Equiv.apply_symm_apply]
  dsimp only [pathEquiv, Equiv.coe_fn_symm_mk]
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc,
    Iso.hom_inv_id_assoc]

/-! ### The relative undercategory -/

variable {X S B T : SSet.{u}} (p : X ⟶ S) (b : B ⟶ S) (a : B ⟶ X) (e : B ⊗ T ⟶ X)

/-- Let `p : X ⟶ S` and `b : B ⟶ S`, let `a : B ⟶ X` be a map over `S`, and let
`e : B × T ⟶ X` be a family of maps `T ⟶ X_{b(β)}`. The simplicial set of triples `(β, t, h)` of a
simplex `β` of `B`, a simplex `t` of `T` and a homotopy `h : a(β) ⟶ e(β, t)` in `X` whose image in
`S` is constant. Its fibre over a vertex `β` of `B` is `T ×_{X_{b(β)}} (X_{b(β)})^{a(β)/}`. -/
def relativeUndercategory : SSet.{u} :=
  pullback (lift (lift (arrowEndpoint X 0) (arrowEndpoint X 1)) ((ihom (Δ[1] : SSet.{u})).map p))
    (lift (lift (fst B T ≫ a) e) (fst B T ≫ b ≫ (pathEquiv S S).symm (fst S _)))

/-- The data of a map to the relative undercategory. -/
@[ext]
structure RelativeUndercategoryData (K : SSet.{u}) where
  /-- The map to the base. -/
  base : K ⟶ B
  /-- The map to the parameters of the target. -/
  target : K ⟶ T
  /-- The homotopy. -/
  hom : K ⊗ (Δ[1] : SSet.{u}) ⟶ X
  /-- The homotopy is vertical. -/
  over : hom ≫ p = fst _ _ ≫ base ≫ b
  /-- The homotopy starts at the given section. -/
  zero : SSet.ι₀ ≫ hom = base ≫ a
  /-- The homotopy ends at the given family. -/
  one : SSet.ι₁ ≫ hom = lift base target ≫ e

/-- Restriction of the data along a map. -/
@[expose, simps]
def RelativeUndercategoryData.restrict {p : X ⟶ S} {b : B ⟶ S} {a : B ⟶ X} {e : B ⊗ T ⟶ X}
    {K L : SSet.{u}} (D : RelativeUndercategoryData p b a e L) (i : K ⟶ L) :
    RelativeUndercategoryData p b a e K where
  base := i ≫ D.base
  target := i ≫ D.target
  hom := i ▷ Δ[1] ≫ D.hom
  over := by
    rw [Category.assoc, D.over, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc]
  zero := by rw [SSet.ι₀_comp_assoc, D.zero, Category.assoc]
  one := by rw [SSet.ι₁_comp_assoc, D.one, CartesianMonoidalCategory.comp_lift_assoc]

private theorem constPath_eq {K : SSet.{u}} (β : K ⟶ B) :
    pathEquiv K S (β ≫ b ≫ (pathEquiv S S).symm (fst S _)) = fst _ _ ≫ β ≫ b := by
  rw [← Category.assoc, pathEquiv_precomp, Equiv.apply_symm_apply,
    CartesianMonoidalCategory.whiskerRight_fst]

/-- Maps to the relative undercategory. -/
def relativeUndercategoryEquiv (K : SSet.{u}) :
    (K ⟶ relativeUndercategory p b a e) ≃ RelativeUndercategoryData p b a e K where
  toFun z :=
    let z₁ : K ⟶ _ := z ≫ pullback.fst _ _
    let z₂ : K ⟶ _ := z ≫ pullback.snd _ _
    have hz : z₁ ≫ _ = z₂ ≫ _ := by
      dsimp only [z₁, z₂]
      exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)
    { base := z₂ ≫ fst B T
      target := z₂ ≫ snd B T
      hom := pathEquiv K X z₁
      over := by
        rw [← pathEquiv_postcomp, ← constPath_eq]
        congr 1
        have := congrArg (· ≫ snd _ _) hz
        simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using this
      zero := by
        rw [pathEquiv_zero]
        have := congrArg (· ≫ fst _ _ ≫ fst _ _) hz
        simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst_assoc] using this
      one := by
        rw [pathEquiv_one]
        have := congrArg (· ≫ fst _ _ ≫ snd _ _) hz
        have hl : lift (z₂ ≫ fst B T) (z₂ ≫ snd B T) = z₂ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [hl]
        simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_fst_assoc] using this }
  invFun D := pullback.lift ((pathEquiv K X).symm D.hom) (lift D.base D.target) (by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst_assoc]
        rw [← pathEquiv_zero, Equiv.apply_symm_apply, D.zero]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_fst_assoc]
        rw [← pathEquiv_one, Equiv.apply_symm_apply, D.one]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_fst_assoc]
      apply (pathEquiv K S).injective
      rw [pathEquiv_postcomp, Equiv.apply_symm_apply, D.over, constPath_eq])
  left_inv z := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact Equiv.symm_apply_apply _ _
    · refine (pullback.lift_snd _ _ _).trans ?_
      apply CartesianMonoidalCategory.hom_ext
      · exact CartesianMonoidalCategory.lift_fst _ _
      · exact CartesianMonoidalCategory.lift_snd _ _
  right_inv D := by
    apply RelativeUndercategoryData.ext
    · exact (congrArg (· ≫ fst B T) (pullback.lift_snd _ _ _)).trans
        (CartesianMonoidalCategory.lift_fst _ _)
    · exact (congrArg (· ≫ snd B T) (pullback.lift_snd _ _ _)).trans
        (CartesianMonoidalCategory.lift_snd _ _)
    · exact (congrArg (pathEquiv K X) (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)

/-- The projection of the relative undercategory to the base. -/
def relativeUndercategoryProjection : relativeUndercategory p b a e ⟶ B :=
  pullback.snd _ _ ≫ fst B T

theorem relativeUndercategoryEquiv_base {K : SSet.{u}} (z : K ⟶ relativeUndercategory p b a e) :
    (relativeUndercategoryEquiv p b a e K z).base = z ≫ relativeUndercategoryProjection p b a e :=
  Category.assoc _ _ _

theorem relativeUndercategoryEquiv_precomp {K L : SSet.{u}} (i : K ⟶ L)
    (z : L ⟶ relativeUndercategory p b a e) :
    relativeUndercategoryEquiv p b a e K (i ≫ z) =
      (relativeUndercategoryEquiv p b a e L z).restrict i := by
  apply RelativeUndercategoryData.ext
  · rw [relativeUndercategoryEquiv_base, RelativeUndercategoryData.restrict_base,
      relativeUndercategoryEquiv_base, Category.assoc]
  · exact (congrArg (· ≫ snd B T) (Category.assoc i z _)).trans (Category.assoc _ _ _)
  · exact (congrArg (pathEquiv K X) (Category.assoc i z _)).trans (pathEquiv_precomp i _)

theorem comp_relativeUndercategoryEquiv_symm {K L : SSet.{u}} (i : K ⟶ L)
    (D : RelativeUndercategoryData p b a e L) :
    i ≫ (relativeUndercategoryEquiv p b a e L).symm D =
      (relativeUndercategoryEquiv p b a e K).symm (D.restrict i) := by
  apply (relativeUndercategoryEquiv p b a e K).injective
  rw [relativeUndercategoryEquiv_precomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem relativeUndercategoryEquiv_symm_projection {K : SSet.{u}}
    (D : RelativeUndercategoryData p b a e K) :
    (relativeUndercategoryEquiv p b a e K).symm D ≫ relativeUndercategoryProjection p b a e =
      D.base := by
  rw [← relativeUndercategoryEquiv_base, Equiv.apply_symm_apply]

/-! ### The projection is a Cartesian fibration -/

/-- A homotopy on the last horn with prescribed ends on the simplex extends along a Cartesian
fibration if the last edge of its final end is Cartesian. -/
private theorem exists_lastHornCylinderLift {q : X ⟶ S} (hq : IsCartesianFibration q) (n : ℕ)
    (side : (horn (n + 1) (Fin.last (n + 1)) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (f₀ f₁ : (Δ[n + 1] : SSet.{u}) ⟶ X) (g : (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ S)
    (hside : side ≫ q = (horn (n + 1) (Fin.last (n + 1))).ι ▷ Δ[1] ≫ g)
    (h₀ : SSet.ι₀ ≫ side = (horn (n + 1) (Fin.last (n + 1))).ι ≫ f₀)
    (h₁ : SSet.ι₁ ≫ side = (horn (n + 1) (Fin.last (n + 1))).ι ≫ f₁)
    (hg₀ : SSet.ι₀ ≫ g = f₀ ≫ q) (hg₁ : SSet.ι₁ ≫ g = f₁ ≫ q)
    (hf : IsCartesianEdge q (MarkedSSet.finalEdge n ≫ f₁)) :
    ∃ f : (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      (horn (n + 1) (Fin.last (n + 1))).ι ▷ Δ[1] ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = f₁ := by
  let j := (horn.{u} (n + 1) (Fin.last (n + 1))).ι
  let s (K : SSet.{u}) : K ⟶ (Δ[0] : SSet.{u}) ⊗ K :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  have hs (K : SSet.{u}) : s K ≫ snd _ _ = 𝟙 K := CartesianMonoidalCategory.lift_snd _ _
  have hsj : j ≫ s _ = s _ ≫ (Δ[0] : SSet.{u}) ◁ j := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
        Category.id_comp]
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄⟩ :=
    RelativeFatJoin.exists_weightedLastHornCylinderLift (T := (Δ[0] : SSet.{u})) hq n
    (snd _ _ ▷ Δ[1] ≫ side) (snd _ _ ≫ f₀) (snd _ _ ≫ f₁) (snd _ _ ▷ Δ[1] ≫ g)
    (by
      rw [Category.assoc, hside, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        CartesianMonoidalCategory.whiskerLeft_snd])
    (by rw [SSet.ι₀_comp_assoc, h₀, CartesianMonoidalCategory.whiskerLeft_snd_assoc])
    (by rw [SSet.ι₁_comp_assoc, h₁, CartesianMonoidalCategory.whiskerLeft_snd_assoc])
    (by rw [SSet.ι₀_comp_assoc, hg₀, Category.assoc])
    (by rw [SSet.ι₁_comp_assoc, hg₁, Category.assoc])
    (fun a ↦ by rwa [CartesianMonoidalCategory.lift_snd_assoc])
  refine ⟨s _ ▷ Δ[1] ≫ f, ?_, ?_, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, hsj, comp_whiskerRight_assoc, hf₁, ← comp_whiskerRight_assoc,
      hs, id_whiskerRight, Category.id_comp]
  · rw [Category.assoc, hf₂, ← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp]
  · rw [SSet.ι₀_comp_assoc, hf₃, ← Category.assoc, hs, Category.id_comp]
  · rw [SSet.ι₁_comp_assoc, hf₄, ← Category.assoc, hs, Category.id_comp]

variable {p b a e}

private theorem hasLift_of_data {K L : SSet.{u}} {i : K ⟶ L} {d : K ⟶ relativeUndercategory p b a e}
    {c : L ⟶ B} (sq : CommSq d i (relativeUndercategoryProjection p b a e) c) (t : L ⟶ T)
    (ht : i ≫ t = (relativeUndercategoryEquiv p b a e K d).target)
    (h : L ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hi : i ▷ Δ[1] ≫ h = (relativeUndercategoryEquiv p b a e K d).hom)
    (ho : h ≫ p = fst _ _ ≫ c ≫ b) (h₀ : SSet.ι₀ ≫ h = c ≫ a) (h₁ : SSet.ι₁ ≫ h = lift c t ≫ e) :
    sq.HasLift := by
  let D : RelativeUndercategoryData p b a e L := ⟨c, t, h, ho, h₀, h₁⟩
  refine ⟨⟨(relativeUndercategoryEquiv p b a e L).symm D, ?_,
    relativeUndercategoryEquiv_symm_projection p b a e D⟩⟩
  rw [comp_relativeUndercategoryEquiv_symm, Equiv.symm_apply_eq]
  apply RelativeUndercategoryData.ext
  · exact sq.w.symm.trans (relativeUndercategoryEquiv_base p b a e d).symm
  · exact ht
  · exact hi

theorem innerFibration_relativeUndercategoryProjection [T.Quasicategory] [InnerFibration p]
    (ha : a ≫ p = b) (he : e ≫ p = fst _ _ ≫ b) :
    InnerFibration (relativeUndercategoryProjection p b a e) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  rename_i n
  refine ⟨fun {d c} sq ↦ ?_⟩
  let D := relativeUndercategoryEquiv p b a e _ d
  have hDb : D.base = (horn (n + 2) i).ι ≫ c :=
    (relativeUndercategoryEquiv_base p b a e d).trans sq.w
  obtain ⟨t, ht⟩ := Quasicategory.hornFilling h0 hn D.target
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_cylinder_innerHornExtension p (n + 1) i h0 hn (c ≫ a)
    (lift c t ≫ e) D.hom (by rw [D.zero, hDb, Category.assoc])
    (by rw [D.one, hDb, ht, CartesianMonoidalCategory.comp_lift_assoc]) (fst _ _ ≫ c ≫ b)
    (by rw [D.over, hDb, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc])
    (by rw [SSet.ι₀_fst_assoc, Category.assoc, ha])
    (by rw [SSet.ι₁_fst_assoc, Category.assoc, he, CartesianMonoidalCategory.lift_fst_assoc])
  exact hasLift_of_data sq t ht.symm h h₁ h₄ h₂ h₃

/-- An edge of the relative undercategory whose component in `T` is constant is Cartesian over
`B`. -/
theorem isCartesianEdge_relativeUndercategoryProjection [T.Quasicategory]
    (hp : IsCartesianFibration p) (ha : a ≫ p = b) (he : e ≫ p = fst _ _ ≫ b)
    (hcart : ∀ (ε : (Δ[1] : SSet.{u}) ⟶ B) (t : T _⦋0⦌),
      IsCartesianEdge p (lift ε (SSet.const t) ≫ e))
    (z : (Δ[1] : SSet.{u}) ⟶ relativeUndercategory p b a e) (t₀ : T _⦋0⦌)
    (hz : (relativeUndercategoryEquiv p b a e _ z).target = SSet.const t₀) :
    IsCartesianEdge (relativeUndercategoryProjection p b a e) z := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hd
  let D := relativeUndercategoryEquiv p b a e _ d
  have hDb : D.base = (horn (0 + n + 2) (Fin.last _)).ι ≫ c :=
    (relativeUndercategoryEquiv_base p b a e d).trans sq.w
  have hDt : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ D.target =
      SSet.const t₀ := by
    rw [← hz, ← hd, relativeUndercategoryEquiv_precomp]
    rfl
  obtain ⟨t, ht⟩ : ∃ t : (Δ[0 + n + 2] : SSet.{u}) ⟶ T, (horn (0 + n + 2) (Fin.last _)).ι ≫ t =
      D.target := by
    let r : T ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from T
    have : InnerFibration r := (quasicategory_iff_of_isTerminal r stdSimplex.isTerminalObj₀).1
      inferInstance
    have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    have hT : IsCartesianEdge r (SSet.const (X := Δ[1]) t₀) := isPCartesianEdge_const r t₀
    have sq' : CommSq D.target (horn (0 + n + 2) (Fin.last _)).ι r
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    obtain ⟨⟨t, ht, _⟩⟩ := (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hT n sq' hDt
    exact ⟨t, ht⟩
  have hF : MarkedSSet.finalEdge (0 + n + 1) =
      LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι :=
    (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n).symm
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_lastHornCylinderLift hp (0 + n + 1) D.hom (c ≫ a)
    (lift c t ≫ e) (fst _ _ ≫ c ≫ b)
    (by rw [D.over, hDb, CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc])
    (by rw [D.zero, hDb, Category.assoc])
    (by rw [D.one, hDb, ← ht, CartesianMonoidalCategory.comp_lift_assoc])
    (by rw [SSet.ι₀_fst_assoc, Category.assoc, ha])
    (by rw [SSet.ι₁_fst_assoc, Category.assoc, he, CartesianMonoidalCategory.lift_fst_assoc])
    (by
      rw [CartesianMonoidalCategory.comp_lift_assoc, hF, Category.assoc _ _ t, ht, hDt]
      exact hcart _ _)
  exact hasLift_of_data sq t ht h h₁ h₂ h₃ h₄

private theorem finalEdge_zero : MarkedSSet.finalEdge.{u} 0 = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem lastHorn_one_ι : (horn.{u} 1 (Fin.last 1)).ι =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ stdSimplex.δ (0 : Fin 2) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, hx⟩
  apply stdSimplex.ext
  intro j
  obtain ⟨k, hk, hkx⟩ := (mem_horn_iff_notMem_range _ _).1 hx
  have hk0 : k = 0 := by fin_cases k <;> simp_all
  have hj : x j ≠ 0 := fun h ↦ hkx ⟨j, h.trans hk0.symm⟩
  exact Fin.eq_one_of_ne_zero _ hj

private theorem exists_lastHorn_one_section : ∃ m : (Δ[0] : SSet.{u}) ⟶ horn 1 (Fin.last 1),
    m ≫ (horn.{u} 1 (Fin.last 1)).ι = stdSimplex.δ (0 : Fin 2) := by
  refine ⟨Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) ?_, Subcomplex.lift_ι _ _⟩
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  refine (mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, ?_⟩
  rintro ⟨j, hj⟩
  have h : ((stdSimplex.δ (0 : Fin 2)).app (op ⦋n⦌) x) j = (0 : Fin 2).succAbove (x j) := rfl
  exact Fin.succAbove_ne _ _ (h.symm.trans hj)

/-- **The relative undercategory is Cartesian over the base.** Let `p` be a Cartesian fibration and
`T` an ∞-category, and suppose that for every `t : T` the section `e(-, t)` sends all edges of `B`
to `p`-Cartesian edges. Then the projection of the relative undercategory to `B` is a Cartesian
fibration. -/
theorem isCartesianFibration_relativeUndercategoryProjection [T.Quasicategory]
    (hp : IsCartesianFibration p) (ha : a ≫ p = b) (he : e ≫ p = fst _ _ ≫ b)
    (hcart : ∀ (ε : (Δ[1] : SSet.{u}) ⟶ B) (t : T _⦋0⦌),
      IsCartesianEdge p (lift ε (SSet.const t) ≫ e)) :
    IsCartesianFibration (relativeUndercategoryProjection p b a e) := by
  have : InnerFibration p := hp.innerFibration
  refine ⟨innerFibration_relativeUndercategoryProjection ha he, fun ε y hy ↦ ?_⟩
  let D := relativeUndercategoryEquiv p b a e _ y
  have hDb : D.base = stdSimplex.δ 0 ≫ ε := (relativeUndercategoryEquiv_base p b a e y).trans hy
  let t₀ : T _⦋0⦌ := SSet.yonedaEquiv D.target
  have hDt : D.target = SSet.const t₀ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let k : (horn 1 (Fin.last 1) : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hk : (horn.{u} 1 (Fin.last 1)).ι = k ≫ stdSimplex.δ (0 : Fin 2) := lastHorn_one_ι
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := exists_lastHornCylinderLift hp 0 (k ▷ Δ[1] ≫ D.hom) (ε ≫ a)
    (lift ε (SSet.const t₀) ≫ e) (fst _ _ ≫ ε ≫ b)
    (by
      rw [Category.assoc, D.over, hDb, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, hk, Category.assoc])
    (by rw [SSet.ι₀_comp_assoc, D.zero, hDb, hk, Category.assoc, Category.assoc])
    (by
      rw [SSet.ι₁_comp_assoc, D.one, hDb, hDt, hk, CartesianMonoidalCategory.comp_lift_assoc,
        CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, SSet.comp_const,
        Category.assoc])
    (by rw [SSet.ι₀_fst_assoc, Category.assoc, ha])
    (by rw [SSet.ι₁_fst_assoc, Category.assoc, he, CartesianMonoidalCategory.lift_fst_assoc])
    (by rw [finalEdge_zero]; rw [Category.id_comp (lift ε _ ≫ e)]; exact hcart _ _)
  let D' : RelativeUndercategoryData p b a e Δ[1] := ⟨ε, SSet.const t₀, h, h₂, h₃, h₄⟩
  refine ⟨(relativeUndercategoryEquiv p b a e _).symm D', ?_,
    relativeUndercategoryEquiv_symm_projection p b a e D', ?_⟩
  · rw [comp_relativeUndercategoryEquiv_symm, Equiv.symm_apply_eq]
    apply RelativeUndercategoryData.ext
    · exact hDb.symm
    · exact (SSet.comp_const _ _).trans hDt.symm
    · obtain ⟨m, hm⟩ := exists_lastHorn_one_section.{u}
      change stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ h = D.hom
      rw [← hm, comp_whiskerRight_assoc, h₁, ← comp_whiskerRight_assoc,
        stdSimplex.isTerminalObj₀.hom_ext (m ≫ k) (𝟙 _), id_whiskerRight, Category.id_comp]
  · apply isCartesianEdge_relativeUndercategoryProjection hp ha he hcart _ t₀
    rw [Equiv.apply_symm_apply]

end

end HigherToposTheory
