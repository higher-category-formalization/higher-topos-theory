module

public import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter4.FatJoin
import all HigherToposTheory.Chapter4.FatJoinGeneral
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.ArrowLimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Identification of the pulled-back homotopy groups `pullObj n ≅ f^* π_n(y)` (HTT Remark 6.5.1.5)

For any morphism `f : Edge x y` in an ∞-topos `X`, any `S : RelativeHomotopySeq f`, any pullback
functor `P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)`, and any
sphere homotopy group `(t_y, b_y)` witnessing `IsSphereHomotopyGroup n (boundaryLastVertex n) b_y`
at `y`, we construct a pointed isomorphism `S.pullObj n ≅ P.functor (t_y)` in `ho(pointSlice X x)`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.RelativeHomotopySequence

universe u

local instance (priority := high) hasPushout_sset_fast {A B C : SSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) : HasPushout f g :=
  (inferInstance : HasPushouts SSet.{u}).has_colimit (span f g)

public section

noncomputable section

section PullbackShapeSpan

/-- Explicit isomorphism `Δ[0] ⊗ Δ[1] ≅ Δ[1]`. -/
private def ptProdIso : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ≅ (Δ[1] : SSet.{u}) where
  hom := snd (Δ[0] : SSet.{u}) Δ[1]
  inv := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 (Δ[1] : SSet.{u}))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := by rw [lift_snd]

/-- Intermediate pushout `M(n) := (Δ[0] ⊗ Δ[1]) ⨿_{Δ[0]} (Δ[0] ★ Equator n)` gluing `Δ[0] × {1}`
to `boundaryLastVertex n ∈ Equator n ⊂ Δ[0] ★ Equator n`. -/
private abbrev pullConeShape (n : ℕ) : SSet.{u} :=
  pushout (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (SSet.const (boundaryLastVertex.{u} n) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator n))

private abbrev pullConeInl (n : ℕ) : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⟶ pullConeShape.{u} n :=
  pushout.inl (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (SSet.const (boundaryLastVertex.{u} n) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator n))

private abbrev pullConeInr (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator n) ⟶ pullConeShape.{u} n :=
  pushout.inr (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (SSet.const (boundaryLastVertex.{u} n) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator n))

private instance finite_pullConeShape (n : ℕ) : (pullConeShape.{u} n).Finite := by
  let _ := finite_simplicialJoin (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator.{u} n)
  apply SSet.finite_of_isColimit (pushoutIsPushout _ _)
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

/-- Cospan pushout `L := (Δ[0] ⊗ Δ[1]) ⨿_{Δ[0]} (Δ[0] ★ Δ[0]) ≅ Λ[2, 2]`. -/
private abbrev pullCospanShape : SSet.{u} :=
  pushout (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])

private abbrev pullCospanInl : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⟶ pullCospanShape.{u} :=
  pushout.inl (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])

private abbrev pullCospanInr :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ pullCospanShape.{u} :=
  pushout.inr (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])

/-- Shape inclusion `pullShape n ⟶ pullConeShape n`. -/
private def pullToConeShape (n : ℕ) : pullShape.{u} n ⟶ pullConeShape.{u} n :=
  pushout.desc (pullConeInl n)
    (simplicialJoinInr (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator n) ≫ pullConeInr n)
    (by
      rw [← Category.assoc]
      exact pushout.condition)

/-- Shape inclusion `pullCospanShape ⟶ pullConeShape n`. -/
private def cospanToConeShape (n : ℕ) : pullCospanShape.{u} ⟶ pullConeShape.{u} n :=
  pushout.desc (pullConeInl n)
    (simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (boundaryLastVertex.{u} n)) ≫ pullConeInr n)
    (by
      rw [← Category.assoc, simplicialJoinInr_naturality]
      exact pushout.condition)

private theorem stdSimplex_ext_eq {m k : ℕ} {g₁ g₂ : (Δ[m] : SSet.{u}) ⟶ Δ[k]}
    (h : ∀ j : Fin (m + 1), stdSimplex.asOrderHom (SSet.yonedaEquiv g₁) j =
      stdSimplex.asOrderHom (SSet.yonedaEquiv g₂) j) : g₁ = g₂ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  exact h

private theorem hom_ext_stdSimplex_const {m k : ℕ} {g₁ g₂ : (Δ[m] : SSet.{u}) ⟶ Δ[k]}
    (h : ∀ j : Fin (m + 1),
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ g₁ =
      (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ g₂) :
    g₁ = g₂ := by
  apply stdSimplex_ext_eq
  intro j
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app (h j) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have hv (g : (Δ[m] : SSet.{u}) ⟶ Δ[k]) :
      ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ g).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom (SSet.yonedaEquiv g) j) := by
    change g.app (op ⦋0⦌) ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[m]).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [const_app_zero]
    have hNat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op)
      (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})))
    dsimp only [types_comp_apply] at hNat
    have h1 : (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
        (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) = stdSimplex.obj₀Equiv.symm j := by
      apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← h1, hNat]
    have h2 : g.app (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) = SSet.yonedaEquiv g := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [h2]; apply stdSimplex.ext; intro i; fin_cases i; rfl
  rw [hv g₁, hv g₂] at hc
  exact stdSimplex.obj₀Equiv.symm.injective hc

private theorem const_eq_stdSimplex_map {m : ℕ} (a : Fin (m + 1)) :
    (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ a) :=
  stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl

private theorem const_comp_simplicialJoinStdIso_inv_left {p q : ℕ}
    {k : Fin (p + q + 1 + 1)} (i : Fin (p + 1)) (hk : k.val = i.val) :
    (SSet.const (stdSimplex.obj₀Equiv.symm k) :
        (Δ[0] : SSet.{u}) ⟶ Δ[p + q + 1]) ≫ (simplicialJoinStdIso p q).inv =
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ simplicialJoinInl (Δ[p] : SSet.{u}) Δ[q] := by
  rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inl,
    const_eq_stdSimplex_map, const_eq_stdSimplex_map, ← stdSimplex.map_comp]
  congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext l
  apply Fin.ext
  exact hk.trans (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋p⦌ ⦋q⦌ i)).symm

private theorem const_comp_simplicialJoinStdIso_inv_right {p q : ℕ}
    {k : Fin (p + q + 1 + 1)} (j : Fin (q + 1)) (hk : k.val = p + 1 + j.val) :
    (SSet.const (stdSimplex.obj₀Equiv.symm k) :
        (Δ[0] : SSet.{u}) ⟶ Δ[p + q + 1]) ≫ (simplicialJoinStdIso p q).inv =
      SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ simplicialJoinInr (Δ[p] : SSet.{u}) Δ[q] := by
  rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inr,
    const_eq_stdSimplex_map, const_eq_stdSimplex_map, ← stdSimplex.map_comp]
  congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext l
  apply Fin.ext
  exact hk.trans (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋p⦌ ⦋q⦌ j)).symm

private theorem yonedaEquiv_symm_edge_id {C : SSet.{u}} (y : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id y).edge = (SSet.const y : (Δ[1] : SSet.{u}) ⟶ C) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; exact Fin.eq_zero _
  change C.map (SimplexCategory.σ (0 : Fin 1)).op y = C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
  rw [hσ]

private theorem leg_one_collapseConeMap :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      collapseConeMap = (simplicialJoinStdIso 0 0).hom := by
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  rw [Iso.inv_hom_id]
  apply hom_ext_stdSimplex_const; intro j; rw [Category.comp_id]
  fin_cases j <;> dsimp only
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, inl_collapseConeMap]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, inr_collapseConeMap]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl

private theorem edge_map_id_edge {D E : SSet.{u}} (F : D ⟶ E) (a : D _⦋0⦌) :
    ((Edge.id a).map F).edge = (Edge.id (F.app (op ⦋0⦌) a)).edge :=
  ConcreteCategory.congr_hom (F.naturality (SimplexCategory.σ (0 : Fin 1)).op) a

/-- Explicit isomorphism `pullCospanShape ≅ Λ[2, 2]` sending `Δ[0] ⊗ Δ[1]` to `ι₀₂` and
`Δ[0] ★ Δ[0]` to `ι₁₂`. -/
private def pullCospanIsoHorn22 : pullCospanShape.{u} ≅ (Λ[2, 2] : SSet.{u}) where
  hom := pushout.desc (ptProdIso.hom ≫ SSet.horn₂₂.ι₀₂)
    ((simplicialJoinStdIso 0 0).hom ≫ SSet.horn₂₂.ι₁₂) (by
      rw [ptProdIso, SSet.ι₁_snd_assoc, ← Category.assoc, simplicialJoinStdIso_inr]
      have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.δ (0 : Fin 2) := (stdSimplex.δ_zero_eq_const.{u}).symm
      have h2 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
          (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
        stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
      rw [h1, h2]
      exact SSet.horn₂₂.isPushout.w)
  inv := SSet.horn₂₂.isPushout.desc (ptProdIso.inv ≫ pullCospanInl)
    ((simplicialJoinStdIso 0 0).inv ≫ pullCospanInr) (by
      have hL : stdSimplex.δ (0 : Fin 2) ≫ ptProdIso.inv = SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · dsimp only [ptProdIso]; rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd,
            stdSimplex.δ_zero_eq_const]
      have hR : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
      rw [← Category.assoc, hL, ← Category.assoc, hR]
      exact pushout.condition)
  hom_inv_id := by
    apply pushout.hom_ext
    · rw [Category.comp_id pullCospanInl, pushout.inl_desc_assoc, Category.assoc,
        SSet.horn₂₂.isPushout.inl_desc, ptProdIso.hom_inv_id_assoc]
    · rw [Category.comp_id pullCospanInr, pushout.inr_desc_assoc, Category.assoc,
        SSet.horn₂₂.isPushout.inr_desc, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [Category.comp_id SSet.horn₂₂.ι₀₂, SSet.horn₂₂.isPushout.inl_desc_assoc, Category.assoc,
        pushout.inl_desc, ptProdIso.inv_hom_id_assoc]
    · rw [Category.comp_id SSet.horn₂₂.ι₁₂, SSet.horn₂₂.isPushout.inr_desc_assoc, Category.assoc,
        pushout.inr_desc, Iso.inv_hom_id_assoc]

private theorem pullCospanIsoHorn22_hom_inl :
    pullCospanInl.{u} ≫ pullCospanIsoHorn22.{u}.hom = ptProdIso.hom ≫ SSet.horn₂₂.ι₀₂ :=
  pushout.inl_desc _ _ _

private theorem pullCospanIsoHorn22_hom_inr :
    pullCospanInr.{u} ≫ pullCospanIsoHorn22.{u}.hom =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.horn₂₂.ι₁₂ :=
  pushout.inr_desc _ _ _

/-- Helper: in any quasicategory `C`, restriction along `simplicialJoinInr Δ[0] K` for a limit cone
`q : Δ[0] ★ K ⟶ C` is a categorical equivalence `C_{/q} ⟶ C_{/p}`. -/
private theorem categoricalEquivalences_restrict_inr_of_isLimitDiagram {C : SSet.{u}}
    [C.Quasicategory] {K : SSet.{u}} {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    {p : K ⟶ C} (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p) (hLim : IsLimitDiagram q) :
    categoricalEquivalences (simplicialOvercategoryRestrict
      (simplicialJoinInr (Δ[0] : SSet.{u}) K) hq) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let v := coneSliceVertex q hq
  have hFin : IsFinal (simplicialOvercategory p) v := isFinal_coneSliceVertex hLim hq
  have hProj : trivialKanFibrations (simplicialOvercategoryProjection (SSet.const v)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection v).1 hFin
  have hDiag : overcategoryJoinDiagram p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) = q := by
    rw [overcategoryJoinDiagram]
    have hV : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) = SSet.yonedaEquiv.symm v :=
      (SSet.yonedaEquiv_symm_zero v).symm
    rw [hV, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [v, coneSliceVertex]
    rw [Equiv.apply_symm_apply]
  let eIt := iteratedOvercategoryJoinIso p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
  let eEq : simplicialOvercategory (overcategoryJoinDiagram p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)) ≅
      simplicialOvercategory q := eqToIso (congrArg simplicialOvercategory hDiag)
  have hComp : eIt.hom ≫ eEq.hom ≫ simplicialOvercategoryRestrict
      (simplicialJoinInr (Δ[0] : SSet.{u}) K) hq =
      simplicialOvercategoryProjection (SSet.const v) := by
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    have hEqVal : ∀ {T : SSet.{u}} {p₁ p₂ : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} (hp : p₁ = p₂)
        (w : T ⟶ simplicialOvercategory p₁),
        (simplicialOvercategoryHomEquiv p₂ T (w ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
          (simplicialOvercategoryHomEquiv p₁ T w).val := by
      rintro T p₁ _ rfl w; simp
    have hL : (simplicialOvercategoryHomEquiv p _
        (eIt.hom ≫ eEq.hom ≫ simplicialOvercategoryRestrict
          (simplicialJoinInr (Δ[0] : SSet.{u}) K) hq)).val =
        simplicialJoinBifunctor.map (𝟙 _ ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K) ≫
          (simplicialJoinAssociator _ (Δ[0] : SSet.{u}) K).inv ≫
            overcategoryJoinDiagram p (overcategoryJoinDiagram (SSet.const v) (𝟙 _)) := by
      rw [← Category.assoc, simplicialOvercategoryHomEquiv_restrict, hEqVal hDiag]
      exact congrArg (simplicialJoinBifunctor.map _ ≫ ·)
        (overcategoryJoinDiagram_iteratedOvercategoryJoinIso p (SSet.const v) (𝟙 _))
    rw [hL]
    let O := simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p)
    have hInrA : simplicialJoinBifunctor.map (𝟙 O ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K) ≫
        (simplicialJoinAssociator O (Δ[0] : SSet.{u}) K).inv =
        simplicialJoinBifunctor.map (simplicialJoinInl O (Δ[0] : SSet.{u}) ×ₘ 𝟙 K) := by
      apply (Iso.comp_inv_eq (simplicialJoinAssociator O (Δ[0] : SSet.{u}) K)).2
      exact (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator O _ _).symm
    have hP : (simplicialOvercategoryHomEquiv p _ (simplicialOvercategoryProjection (SSet.const v))).val =
        simplicialJoinBifunctor.map (simplicialJoinInl O (Δ[0] : SSet.{u}) ×ₘ 𝟙 K) ≫
          overcategoryJoinDiagram p (overcategoryJoinDiagram (SSet.const v) (𝟙 O)) := by
      rw [← overcategoryJoinDiagram_comp, simplicialJoinInl_overcategoryJoinDiagram]
      rfl
    have hInrA' := congrArg (· ≫ overcategoryJoinDiagram p (overcategoryJoinDiagram (SSet.const v) (𝟙 O))) hInrA
    rw [hP]
    exact (Category.assoc _ _ _).symm.trans hInrA'
  have h1 : categoricalEquivalences (eIt.hom ≫ eEq.hom ≫
      simplicialOvercategoryRestrict (simplicialJoinInr (Δ[0] : SSet.{u}) K) hq) := by
    rw [hComp]
    exact categoricalEquivalences_of_trivialKanFibrations hProj
  have hIso : categoricalEquivalences (eIt.hom ≫ eEq.hom) :=
    categoricalEquivalences.of_isIso (eIt ≪≫ eEq).hom
  rw [← Category.assoc] at h1
  exact categoricalEquivalences.of_precomp _ _ hIso h1

/-- Helper: for any `q : Δ[0] ★ K ⟶ C` and any vertex `v : Δ[0] ⟶ K`, restricting cones over `q`
along `𝟙 Δ[0] ★ v : Δ[0] ★ Δ[0] ⟶ Δ[0] ★ K` is a categorical equivalence. -/
private theorem categoricalEquivalences_restrict_cone_vertex {C : SSet.{u}} [C.Quasicategory]
    {K : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ K) :
    categoricalEquivalences (simplicialOvercategoryRestrict
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v)) (p := q) rfl) := by
  have hInl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v) =
      simplicialJoinInl (Δ[0] : SSet.{u}) K := by
    rw [simplicialJoinInl_naturality, Category.id_comp]
  have h1 := categoricalEquivalences_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (simplicialJoinInl (Δ[0] : SSet.{u}) K) (leftAnodyneExtensions_simplicialJoinInl_point K)
      (p := q) (r := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v) ≫ q) (by rw [← Category.assoc, hInl]))
  have h2 := categoricalEquivalences_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) (leftAnodyneExtensions_simplicialJoinInl_point Δ[0])
      (p := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v) ≫ q) rfl)
  apply categoricalEquivalences.of_postcomp _ _ h2
  rw [simplicialOvercategoryRestrict_comp_eq,
    simplicialOvercategoryRestrict_congr hInl _ (by rw [← Category.assoc, hInl])]
  exact h1

/-- Helper: right-fibration horn-filling of `Λ[2, 2]` with edges `e₀₂ : a ⟶ c`, `e₁₂ : b ⟶ c`
lying over `δ₁(τ)` and `δ₀(τ)` of `τ : Δ[2] ⟶ B`, yielding an edge `a ⟶ b` over `δ₂(τ)`. -/
private theorem exists_edge_lift_of_isRightFibration {E B : SSet.{u}} {p : E ⟶ B}
    (hp : IsRightFibration p) {a b c : E _⦋0⦌}
    (e₀₂ : Edge a c) (e₁₂ : Edge b c) (τ : (Δ[2] : SSet.{u}) ⟶ B)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₀₂.edge ≫ p)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₁₂.edge ≫ p) :
    ∃ e₀₁ : Edge a b, SSet.yonedaEquiv.symm e₀₁.edge ≫ p = stdSimplex.δ (2 : Fin 3) ≫ τ := by
  let hHorn : (Λ[2, 2] : SSet.{u}) ⟶ E :=
    SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm e₀₂.edge) (SSet.yonedaEquiv.symm e₁₂.edge)
      (by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, e₀₂.tgt_eq, e₁₂.tgt_eq])
  have hι₀₂ : SSet.horn₂₂.ι₀₂ ≫ (SSet.horn.{u} 2 2).ι = stdSimplex.δ (1 : Fin 3) :=
    stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  have hι₁₂ : SSet.horn₂₂.ι₁₂ ≫ (SSet.horn.{u} 2 2).ι = stdSimplex.δ (0 : Fin 3) :=
    stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  have hComm : hHorn ≫ p = (SSet.horn.{u} 2 2).ι ≫ τ := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [SSet.horn₂₂.isPushout.inl_desc_assoc, ← Category.assoc, hι₀₂, hτ₁]
    · rw [SSet.horn₂₂.isPushout.inr_desc_assoc, ← Category.assoc, hι₁₂, hτ₀]
  have : HasLiftingProperty (SSet.horn.{u} 2 2).ι p := hp 1 2 (by decide)
  let sq : CommSq hHorn (SSet.horn.{u} 2 2).ι p τ := ⟨hComm⟩
  let σ : (Δ[2] : SSet.{u}) ⟶ E := sq.lift
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁₂.edge := by
    rw [← hι₁₂, Category.assoc, sq.fac_left, SSet.horn₂₂.isPushout.inr_desc]
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₀₂.edge := by
    rw [← hι₀₂, Category.assoc, sq.fac_left, SSet.horn₂₂.isPushout.inl_desc]
  let e : E _⦋1⦌ := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)
  have hSrc : E.δ 1 e = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hId : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
      stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
    rw [hId, Category.assoc, hσ₁, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e₀₂.src_eq
  have hTgt : E.δ 0 e = b := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hId : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
      stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
    rw [hId, Category.assoc, hσ₀, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact e₁₂.src_eq
  refine ⟨⟨e, hSrc, hTgt⟩, ?_⟩
  change SSet.yonedaEquiv.symm e ≫ p = _
  rw [Equiv.symm_apply_apply, Category.assoc, sq.fac_right]

/-- Helper: lifting a 1-simplex `e : x ⟶ p(c)` ending at `c` along a right fibration `p`. -/
private theorem exists_edge_target_lift_of_isRightFibration {E B : SSet.{u}} {p : E ⟶ B}
    (hp : IsRightFibration p) {x : B _⦋0⦌} {c : E _⦋0⦌}
    (e : Edge x (p.app (op ⦋0⦌) c)) :
    ∃ (a : E _⦋0⦌) (e' : Edge a c), SSet.yonedaEquiv.symm e'.edge ≫ p = SSet.yonedaEquiv.symm e.edge := by
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const c ≫ p := by
    rw [SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.tgt_eq
  obtain ⟨γ, hγ₀, hγ, -⟩ :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1.2
      (SSet.yonedaEquiv.symm e.edge) (SSet.const c) hTgt.symm
  let e' : E _⦋1⦌ := SSet.yonedaEquiv γ
  have hTgt' : E.δ 0 e' = c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hγ₀, SSet.yonedaEquiv_const]
  refine ⟨E.δ 1 e', ⟨e', rfl, hTgt'⟩, ?_⟩
  change SSet.yonedaEquiv.symm e' ≫ p = _
  rwa [Equiv.symm_apply_apply]

private theorem exists_edge_of_isFinal {D : SSet.{u}} [D.Quasicategory] {z : D _⦋0⦌}
    (hz : IsFinal D z) (a : D _⦋0⦌) : Nonempty (Edge a z) := by
  let t := ((SimplicialMap.isHFinal_iff_isFinal _).2 hz).isTerminal_homotopyCategory.some
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (t.from (HomotopyCategory.mk a))
  exact ⟨e⟩

set_option maxHeartbeats 600000 in
/-- Helper: in any quasicategory `D` with a final vertex `z`, any three edges `e₀₁ : a ⟶ b`,
`e₁₂ : b ⟶ z`, `e₀₂ : a ⟶ z` bound a 2-simplex `τ : Δ[2] ⟶ D`. -/
private theorem exists_triangle_to_isFinal {D : SSet.{u}} [D.Quasicategory] {a b z : D _⦋0⦌}
    (hz : IsFinal D z) (e₀₁ : Edge a b) (e₁₂ : Edge b z) (e₀₂ : Edge a z) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ D,
      stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₀₁.edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₁₂.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₀₂.edge := by
  have hProj : trivialKanFibrations (simplicialOvercategoryProjection (SSet.const z)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection z).1 hz
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hProj
  let u : (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
    coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2))
  have huMono : Mono u := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro x y hxy
    have hSurj : ∀ w : ((Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u})).obj k,
        w = (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app k (stdSimplex.const 0 0 k) ∨
        w = (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app k (stdSimplex.const 0 0 k) := by
      intro w
      have hCol := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k)
        (coprodIsCoprod (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
      obtain ⟨(_ | _), t, ht⟩ := Types.jointly_surjective_of_isColimit hCol w
      · left; rw [← ht]; congr 1; apply stdSimplex.ext; intro j; exact Fin.eq_zero _
      · right; rw [← ht]; congr 1; apply stdSimplex.ext; intro j; exact Fin.eq_zero _
    have hValL : u.app k ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app k (stdSimplex.const 0 0 k)) =
        stdSimplex.const 1 0 k := by
      change (coprod.inl ≫ u).app k _ = _
      rw [coprod.inl_desc]; apply stdSimplex.ext; intro j; rfl
    have hValR : u.app k ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app k (stdSimplex.const 0 0 k)) =
        stdSimplex.const 1 1 k := by
      change (coprod.inr ≫ u).app k _ = _
      rw [coprod.inr_desc]; apply stdSimplex.ext; intro j; rfl
    have h01 : stdSimplex.const 1 (0 : Fin 2) k ≠ stdSimplex.const 1 (1 : Fin 2) k := by
      intro h
      have h' := congrArg (fun s ↦ stdSimplex.asOrderHom s ⟨0, Nat.zero_lt_succ _⟩) h
      change (0 : Fin 2) = (1 : Fin 2) at h'
      exact absurd h' (by decide)
    rcases hSurj x with rfl | rfl <;> rcases hSurj y with rfl | rfl
    · rfl
    · rw [hValL, hValR] at hxy; exact absurd hxy h01
    · rw [hValL, hValR] at hxy; exact absurd hxy.symm h01
    · rfl
  have : HasLiftingProperty u (simplicialOvercategoryProjection (SSet.const z)) :=
    hProj u huMono
  let v₀ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ :=
    overcategoryVertex e₀₂
  let v₁ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ :=
    overcategoryVertex e₁₂
  let gB : (Δ[0] : SSet.{u}) ⨿ (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z) :=
    coprod.desc (SSet.const v₀) (SSet.const v₁)
  have hComm : gB ≫ simplicialOvercategoryProjection (SSet.const z) =
      u ≫ SSet.yonedaEquiv.symm e₀₁.edge := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e₀₁.src_eq.symm
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e₀₁.tgt_eq.symm
  let sq : CommSq gB u (simplicialOvercategoryProjection (SSet.const z))
      (SSet.yonedaEquiv.symm e₀₁.edge) := ⟨hComm⟩
  let l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z) := sq.lift
  let τ : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const z) Δ[1] l).val
  have hl1 : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.yonedaEquiv.symm v₀ := by
    have h1 : stdSimplex.δ (1 : Fin 2) = (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _) ≫ u :=
      (coprod.inl_desc _ _).symm
    rw [h1, Category.assoc, sq.fac_left, coprod.inl_desc, SSet.yonedaEquiv_symm_zero]
  have hl0 : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.yonedaEquiv.symm v₁ := by
    have h0 : stdSimplex.δ (0 : Fin 2) = (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _) ≫ u :=
      (coprod.inr_desc _ _).symm
    rw [h0, Category.assoc, sq.fac_left, coprod.inr_desc, SSet.yonedaEquiv_symm_zero]
  have hJoinFace : ∀ (k : Fin 2) (k' : Fin 3),
      (∀ (i : Fin 1), (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
          stdSimplex.δ k ≫ stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ k') →
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ k') →
      stdSimplex.δ k' ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    intro k k' h0 h1
    rw [Iso.comp_inv_eq, Category.assoc]
    apply hom_ext_stdSimplex_const; intro j; fin_cases j <;> dsimp only
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 0) 0 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.assoc, simplicialJoinStdIso_inl, ← Category.assoc]
      exact (h0 0).symm
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 0) 0 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      exact h1.symm
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hD2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    dsimp only [τ]
    rw [← Category.assoc, hD2, ← simplicialOvercategoryProjection_homEquiv, sq.fac_right]
  · have hD0 := hJoinFace (0 : Fin 2) (0 : Fin 3)
      (fun i ↦ stdSimplex_ext_eq fun j ↦ by fin_cases i; fin_cases j; rfl)
      (stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl)
    dsimp only [τ]
    rw [← Category.assoc, hD0, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, hl0,
      ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]
  · have hD1 := hJoinFace (1 : Fin 2) (1 : Fin 3)
      (fun i ↦ stdSimplex_ext_eq fun j ↦ by fin_cases i; fin_cases j; rfl)
      (stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl)
    dsimp only [τ]
    rw [← Category.assoc, hD1, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, hl1,
      ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, Iso.inv_hom_id_assoc]

/-! ### Cube 3-simplices for `SlicePullback.square` -/

/-- Monotone simplex `Δ[m] ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[1])` with coordinates `(s, (i, t))`. -/
private def cubeSimplex {m : ℕ} (s i t : Fin (m + 1) →o Fin 2) :
    (Δ[m] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk s))
    (lift (stdSimplex.map (SimplexCategory.Hom.mk i))
      (stdSimplex.map (SimplexCategory.Hom.mk t)))

/-- The diagonal 2-simplex `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `(0, 1, 2) ↦ ((0,0), (0,1), (1,1))`. -/
private def diagTriangle : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by
      intro a b h; dsimp; split_ifs with h1 h2 <;> omega⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by
      intro a b h; dsimp; split_ifs with h1 h2 <;> omega⟩))

set_option maxHeartbeats 600000 in
/-- `diagTriangle` composed with `uncurry (w ≫ overcategoryArrow p)` recovers the join-model
2-simplex `(simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv p Δ[1] w).val`. -/
private theorem diagTriangle_comp_uncurry_overcategoryArrow {C : SSet.{u}} {p : (Δ[0] : SSet.{u}) ⟶ C}
    (w : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p) :
    diagTriangle ≫ uncurry (w ≫ overcategoryArrow p) =
      (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv p Δ[1] w).val := by
  have hUncurry : uncurry (w ≫ overcategoryArrow p) =
      lift (lift (snd (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinder (Δ[1] : SSet.{u}) Δ[0] ≫
          fatJoinComparison (Δ[1] : SSet.{u}) Δ[0] ≫
            (simplicialOvercategoryHomEquiv p Δ[1] w).val := by
    have h1 : w ≫ overcategoryArrow p =
        (w ≫ fatOvercategoryComparison p) ≫ (fatOvercategoryFixedTargetIso p).hom ≫
          pullback.fst (arrowEndpoint C 1) p := by
      simp [overcategoryArrow, overcategoryToFixedTargetArrowFiber, Category.assoc]
    rw [h1, fatOvercategoryFixedTargetIso_hom_fst, fatOvercategoryHomEquiv_comparison]
  have hInv : lift (lift (snd (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _))
      (fst (Δ[1] : SSet.{u}) Δ[1]) = (targetCylinderIso (Δ[1] : SSet.{u})).inv := by
    apply (cancel_mono (targetCylinderIso (Δ[1] : SSet.{u})).hom).1
    rw [Iso.inv_hom_id]
    apply CartesianMonoidalCategory.hom_ext <;> simp [targetCylinderIso, pointFactorIso]
  rw [hUncurry, hInv, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
  rw [Iso.inv_hom_id]
  apply hom_ext_stdSimplex_const
  intro j
  rw [Category.comp_id]
  fin_cases j
  · have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        diagTriangle = (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
    change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc _ diagTriangle, h0,
      Category.assoc, leftCylinderEndpoint_zero_inv_assoc, fatJoinInl_comparison_assoc,
      simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        diagTriangle = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
    change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc _ diagTriangle, h1,
      Category.assoc, leftCylinderEndpoint_zero_inv_assoc, fatJoinInl_comparison_assoc,
      simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫
        diagTriangle = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
    change (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc _ diagTriangle, h2,
      Category.assoc, leftCylinderEndpoint_one_inv_assoc, fatJoinInr_comparison_assoc,
      simplicialJoinStdIso_inr]
    have hId : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hId, Category.id_comp]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl

/-- The 3-simplex `(0,0,0) ≤ (0,1,0) ≤ (1,1,0) ≤ (1,1,1)` in `Δ[1] ⊗ (Δ[1] ⊗ Δ[1])`. -/
private def cubeF : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  cubeSimplex
    ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
    ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
    ⟨fun j ↦ if 3 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩

/-- The 3-simplex `(0,0,0) ≤ (0,1,0) ≤ (0,1,1) ≤ (1,1,1)` in `Δ[1] ⊗ (Δ[1] ⊗ Δ[1])`. -/
private def cubeU : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  cubeSimplex
    ⟨fun j ↦ if 3 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
    ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
    ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩

/-- The 3-simplex `(0,0,0) ≤ (0,0,1) ≤ (0,1,1) ≤ (1,1,1)` in `Δ[1] ⊗ (Δ[1] ⊗ Δ[1])`. -/
private def cubeSigma : (Δ[3] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  cubeSimplex
    ⟨fun j ↦ if 3 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
    ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
    ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩

/-- Standalone helper: `Δ[1] ★ (Δ[0] ⊗ Δ[1]) ≅ Δ[3]`. -/
private def isoJoinPtProd :
    simplicialJoin (Δ[1] : SSet.{u}) ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ≅ (Δ[3] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[1] : SSet.{u})).prod ptProdIso) ≪≫
    simplicialJoinStdIso 1 1

/-- Standalone helper: `Δ[1] ★ (Δ[0] ★ Δ[0]) ≅ Δ[3]`. -/
private def isoJoinPtJoin :
    simplicialJoin (Δ[1] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≅ (Δ[3] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[1] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
    simplicialJoinStdIso 1 1

private theorem isoJoinPtProd_hom_eq :
    isoJoinPtProd.{u}.hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ ptProdIso.hom) ≫
        (simplicialJoinStdIso 1 1).hom := rfl

private theorem isoJoinPtJoin_hom_eq :
    isoJoinPtJoin.{u}.hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).hom) ≫
        (simplicialJoinStdIso 1 1).hom := rfl

/-- All simplicial-join face identities for `isoJoinPtProd` and `isoJoinPtJoin`, proved cleanly via
vertex evaluation (`hom_ext_stdSimplex_const`). -/
private theorem isoJoin_face_ι₁ :
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])) ≫
        isoJoinPtProd.hom = stdSimplex.δ (2 : Fin 4) := by
  apply hom_ext_stdSimplex_const; intro j; rw [isoJoinPtProd_hom_eq]
  fin_cases j <;> dsimp only
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 1) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 1) (q := 0) 1 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 1) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, simplicialJoinStdIso_inr, ← Category.assoc, ← Category.assoc]
    have hP : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
        SSet.ι₁ ≫ ptProdIso.hom = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      dsimp only [ptProdIso]; rw [SSet.ι₁_snd, SSet.comp_const]
    rw [Category.assoc _ SSet.ι₁, hP]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl

private theorem isoJoin_face_ι₀ :
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])) ≫
        isoJoinPtProd.hom = stdSimplex.δ (3 : Fin 4) := by
  apply hom_ext_stdSimplex_const; intro j; rw [isoJoinPtProd_hom_eq]
  fin_cases j <;> dsimp only
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 1) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 1) (q := 0) 1 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 1) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, simplicialJoinStdIso_inr, ← Category.assoc, ← Category.assoc]
    have hP : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
        SSet.ι₀ ≫ ptProdIso.hom = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      dsimp only [ptProdIso]; rw [SSet.ι₀_snd, SSet.comp_const]
    rw [Category.assoc _ SSet.ι₀, hP]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl

private theorem isoJoin_face_inr :
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
        isoJoinPtJoin.hom = stdSimplex.δ (2 : Fin 4) := by
  apply hom_ext_stdSimplex_const; intro j; rw [isoJoinPtJoin_hom_eq]
  fin_cases j <;> dsimp only
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 1) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 1) (q := 0) 1 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.id_comp, simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 1) (q := 0) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInr (Δ[1] : SSet.{u}) _),
      simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr,
      ← Category.assoc, ← Category.assoc]
    have hP : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [simplicialJoinStdIso_inr]; exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
    rw [Category.assoc _ (simplicialJoinInr _ _), hP]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl

private theorem isoJoin_inr_F :
    simplicialJoinInr (Δ[1] : SSet.{u}) ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ≫ isoJoinPtProd.hom =
      ptProdIso.hom ≫ stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
  rw [isoJoinPtProd_hom_eq, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    simplicialJoinStdIso_inr]
  congr 1; exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

private theorem isoJoin_inr_U :
    simplicialJoinInr (Δ[1] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫ isoJoinPtJoin.hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
  rw [isoJoinPtJoin_hom_eq, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    simplicialJoinStdIso_inr]
  congr 1; exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

private theorem isoJoin_δ_std (k : Fin 2) :
    (simplicialJoinStdIso.{u} 0 1).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 1).hom =
      stdSimplex.δ (if k = 0 then (0 : Fin 4) else (1 : Fin 4)) := by
  fin_cases k <;> dsimp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero]
  · apply hom_ext_stdSimplex_const; intro j; fin_cases j <;> dsimp only
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 1) 0 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.assoc, simplicialJoinStdIso_inl]
      exact stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 1) 0 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      exact stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 1) 1 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      exact stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl
  · apply hom_ext_stdSimplex_const; intro j; fin_cases j <;> dsimp only
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 1) 0 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.assoc, simplicialJoinStdIso_inl]
      exact stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 1) 0 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      exact stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl
    · rw [← Category.assoc, const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 1) 1 rfl,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.id_comp, simplicialJoinStdIso_inr]
      exact stdSimplex_ext_eq fun l ↦ by fin_cases l; rfl

private theorem isoJoin_δ_F (k : Fin 2) :
    (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod ptProdIso) ≪≫
        simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 ((Δ[0] : SSet.{u}) ⊗ Δ[1])) ≫
        isoJoinPtProd.hom =
      stdSimplex.δ (if k = 0 then (0 : Fin 4) else (1 : Fin 4)) := by
  have hInv : (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod ptProdIso) ≪≫
      simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptProdIso.inv) := rfl
  rw [hInv, isoJoinPtProd_hom_eq, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Functor.map_comp, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, prod_comp, Category.id_comp, Category.comp_id, Category.comp_id, ptProdIso.inv_hom_id]
  exact isoJoin_δ_std k

private theorem isoJoin_δ_U (k : Fin 2) :
    (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
        simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])) ≫
        isoJoinPtJoin.hom =
      stdSimplex.δ (if k = 0 then (0 : Fin 4) else (1 : Fin 4)) := by
  have hInv : (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
      simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) := rfl
  rw [hInv, isoJoinPtJoin_hom_eq, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Functor.map_comp, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, prod_comp, Category.id_comp, Category.comp_id, Category.comp_id, Iso.inv_hom_id]
  exact isoJoin_δ_std k

set_option maxHeartbeats 600000 in
private theorem isoJoin_assoc_std :
    (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
        simplicialJoinStdIso 0 1).inv ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom = 𝟙 (Δ[2] : SSet.{u}) := by
  apply hom_ext_stdSimplex_const; intro j
  rw [Category.comp_id]
  have hInv : (simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
      simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) := rfl
  have hInlA : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] := by
    apply (Iso.comp_inv_eq (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0])).2
    have h1 := LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator
      (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})
    have h2 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) =
        simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
      rw [simplicialJoinInl_naturality, Category.id_comp]
    symm
    exact (Category.assoc _ _ _).trans ((congrArg (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ ·) h1).trans h2)
  let hTail := simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 1 0).hom
  have hInlA' : simplicialJoinInl (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫ hTail =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ≫ hTail := by
    have := congrArg (· ≫ hTail) hInlA
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _))
  have hInrA' : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫ hTail =
      simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ hTail := by
    have := congrArg (· ≫ hTail) (inr_joinAssoc_inv (Δ[0] : SSet.{u}) Δ[0] Δ[0])
    exact (Category.assoc _ _ _).symm.trans this
  rw [hInv]
  simp only [Category.assoc]
  fin_cases j <;> dsimp only
  · rw [← Category.assoc (SSet.const _),
      const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 1) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
      simplicialJoinInl_naturality, Category.id_comp]
    refine (congrArg (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ·) hInlA').trans ?_
    dsimp only [hTail]
    rw [← Category.assoc (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0]),
      simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl,
      ← Category.assoc (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]),
      simplicialJoinStdIso_inl]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc (SSet.const _),
      const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 1) 0 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc]
    refine (congrArg (fun z ↦ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
      (simplicialJoinStdIso 0 0).inv ≫ z) hInrA').trans ?_
    dsimp only [hTail]
    have h0 := const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 0) (k := 0) 0 rfl
    rw [← Category.assoc (SSet.const _), h0, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinStdIso_inl, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinStdIso_inr]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  · rw [← Category.assoc (SSet.const _),
      const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 1) 1 rfl,
      Category.assoc, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc]
    refine (congrArg (fun z ↦ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
      (simplicialJoinStdIso 0 0).inv ≫ z) hInrA').trans ?_
    dsimp only [hTail]
    have h1 := const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 0) (k := 1) 0 rfl
    rw [← Category.assoc (SSet.const _), h1, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.id_comp,
      simplicialJoinStdIso_inr]
    exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl

/-- Helper: triangle 0 of `horn22LeftConeIsoSquare`. -/
private theorem horn22LeftConeIsoSquare_triangleZero :
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        horn22LeftConeIsoSquare.hom =
      lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 3 ↦ if 1 ≤ j.val then 1 else 0, by
          intro a b h; dsimp; split_ifs <;> omega⟩))
        (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 3 ↦ if 2 ≤ j.val then 1 else 0, by
          intro a b h; dsimp; split_ifs <;> omega⟩)) := by
  rw [horn22LeftConeIsoSquare_hom_eq]
  have hT : ((simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
        cospanConeProductIso.hom = squareTriangle 0 :=
    cospanConeProductIso_triangleZero.{u}
  have hT' := congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) hT
  have hL : (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg ((simplicialJoinStdIso 0 1).inv ≫ ·)
      (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans hT'))
  refine hL.trans ?_
  apply CartesianMonoidalCategory.hom_ext <;>
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

/-- Helper: triangle 1 of `horn22LeftConeIsoSquare`. -/
private theorem horn22LeftConeIsoSquare_triangleOne :
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        horn22LeftConeIsoSquare.hom =
      lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 3 ↦ if 2 ≤ j.val then 1 else 0, by
          intro a b h; dsimp; split_ifs <;> omega⟩))
        (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 3 ↦ if 1 ≤ j.val then 1 else 0, by
          intro a b h; dsimp; split_ifs <;> omega⟩)) := by
  rw [horn22LeftConeIsoSquare_hom_eq]
  have hT : ((simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
        cospanConeProductIso.hom = squareTriangle 1 :=
    cospanConeProductIso_triangleOne.{u}
  have hT' := congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) hT
  have hL : (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg ((simplicialJoinStdIso 0 1).inv ≫ ·)
      (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans hT'))
  refine hL.trans ?_
  apply CartesianMonoidalCategory.hom_ext <;>
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

private theorem horn22LeftConeIsoSquare_inr_ι₀₂ :
    SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
  have hD0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  rw [← Category.assoc, ← simplicialJoinInr_naturality, ← hD0, Category.assoc, Category.assoc,
    horn22LeftConeIsoSquare_triangleZero]
  apply CartesianMonoidalCategory.hom_ext <;>
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

private theorem horn22LeftConeIsoSquare_inr_ι₁₂ :
    SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      horn22LeftConeIsoSquare.hom =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  have hD0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  rw [← Category.assoc, ← simplicialJoinInr_naturality, ← hD0, Category.assoc, Category.assoc,
    horn22LeftConeIsoSquare_triangleOne]
  apply CartesianMonoidalCategory.hom_ext <;>
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

private theorem inr_pullCospan_comp {C : SSet.{u}}
    (sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (g₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (g₁ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C)
    (hg : (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫ g₀ =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ g₁)
    (h₀ : ptProdIso.hom ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ sq = g₀)
    (h₁ : (simplicialJoinStdIso 0 0).hom ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq = g₁) :
    simplicialJoinInr (Δ[0] : SSet.{u}) pullCospanShape ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
      horn22LeftConeIsoSquare.hom ≫ sq = pushout.desc g₀ g₁ hg := by
  have hNat := congrArg (· ≫ horn22LeftConeIsoSquare.hom ≫ sq)
    (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) pullCospanIsoHorn22.hom)
  refine ((Category.assoc _ _ _).symm.trans hNat).trans ?_
  rw [Category.assoc]
  apply pushout.hom_ext
  · rw [pushout.inl_desc, ← Category.assoc, pullCospanIsoHorn22_hom_inl]
    have hL0 := congrArg (fun z ↦ ptProdIso.hom ≫ z ≫ sq) horn22LeftConeIsoSquare_inr_ι₀₂.{u}
    simp only [Category.assoc] at hL0 ⊢
    exact hL0.trans h₀
  · rw [pushout.inr_desc, ← Category.assoc, pullCospanIsoHorn22_hom_inr]
    have hL1 := congrArg (fun z ↦ (simplicialJoinStdIso 0 0).hom ≫ z ≫ sq) horn22LeftConeIsoSquare_inr_ι₁₂.{u}
    simp only [Category.assoc] at hL1 ⊢
    exact hL1.trans h₁

/-- Helper: `q_L` lies over `D_L`. -/
private theorem inr_qL_eq_DL {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    let q_ev := (simplicialOvercategoryVertexEquiv (SSet.const y) u_y).val
    let h_ev_inr := (simplicialOvercategoryVertexEquiv (SSet.const y) u_y).property
    simplicialJoinInr (Δ[0] : SSet.{u}) pullCospanShape ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
        arrowCoherentSquare (IntervalCorrespondence.intervalEdge u_y ≫ P.square)) =
      pushout.desc (snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) q_ev
        (by rw [SSet.ι₁_snd_assoc, const_one_comp_edge, h_ev_inr]) := by
  intro q_ev h_ev_inr
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
  exact inr_pullCospan_comp (P.objectSquare u_y) _ _ _
    (by rw [P.objectSquare_one]; rfl)
    (by rw [P.objectSquare_fst_one, arrowVertexEdge_overcategoryArrow,
          ← simplicialOvercategoryVertexEquiv_overcategoryVertex,
          overcategoryVertex_overVertexEdgeStruct])

/-- Helper: left vertical edge of `horn22LeftConeIsoSquare`. -/
private theorem horn22LeftConeIsoSquare_leftEdge :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ SSet.horn₂₂.ι₀₂)) ≫
      horn22LeftConeIsoSquare.hom =
    (simplicialJoinStdIso 0 0).hom ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  rw [Iso.inv_hom_id_assoc]
  have hD2 : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) =
      stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv := by
    symm
    rw [Iso.comp_inv_eq, Category.assoc]
    apply hom_ext_stdSimplex_const; intro j; fin_cases j <;> dsimp only
    · rw [← Category.assoc (SSet.const _),
        const_comp_simplicialJoinStdIso_inv_left (p := 0) (q := 0) 0 rfl, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
        simplicialJoinStdIso_inl]
      exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
    · rw [← Category.assoc (SSet.const _),
        const_comp_simplicialJoinStdIso_inv_right (p := 0) (q := 0) 0 rfl, Category.assoc,
        ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc,
        simplicialJoinStdIso_inr]
      exact stdSimplex_ext_eq fun k ↦ by fin_cases k; rfl
  have hSplit : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ SSet.horn₂₂.ι₀₂)) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
    rw [← Functor.map_comp]; congr 1
  rw [hSplit, ← Category.assoc, ← Category.assoc, hD2, Category.assoc, Category.assoc,
    horn22LeftConeIsoSquare_triangleZero]
  apply CartesianMonoidalCategory.hom_ext <;>
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

/-- Helper: the cone `v_σ` lies over `q_ev`. -/
private theorem inr_v_σ_eq {C : SSet.{u}} {y : C _⦋0⦌}
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val =
      (simplicialOvercategoryVertexEquiv (SSet.const y) u_y).val := by
  have hA := congrArg (· ≫ simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val)
    (inr_joinAssoc_inv (Δ[0] : SSet.{u}) Δ[0] Δ[0])
  have h1 : simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp, simplicialJoinStdIso_inr]
    congr 2; exact stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
  have hD0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm σ.edge = SSet.yonedaEquiv.symm u_y := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact σ.tgt_eq
  calc _
      = simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val :=
        (Category.assoc _ _ _).symm.trans hA
    _ = (simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val := by
        rw [Category.assoc]
    _ = simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val := by
        rw [h1]
    _ = _ := by
        rw [← simplicialOvercategoryHomEquiv_naturality, hD0, ← simplicialOvercategoryVertexEquiv_apply_val]

private theorem coneSliceVertex_val {C K : SSet.{u}} {D : K ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = D) :
    (simplicialOvercategoryVertexEquiv D (coneSliceVertex q hq)).val = q :=
  congrArg Subtype.val ((simplicialOvercategoryVertexEquiv D).apply_symm_apply ⟨q, hq⟩)

private theorem overcategoryHomEquiv_symm_val {K D X : SSet.{u}} {p : K ⟶ X}
    (g : simplicialJoin D K ⟶ X) (hg : simplicialJoinInr D K ≫ g = p) :
    (simplicialOvercategoryHomEquiv p D ((simplicialOvercategoryHomEquiv p D).symm ⟨g, hg⟩)).val = g :=
  congrArg Subtype.val ((simplicialOvercategoryHomEquiv p D).apply_symm_apply ⟨g, hg⟩)

private abbrev cospanQev {C : SSet.{u}} {y : C _⦋0⦌}
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C :=
  (simplicialOvercategoryVertexEquiv (SSet.const y) u_y).val

private abbrev cospanDL {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    pullCospanShape.{u} ⟶ C :=
  pushout.desc (snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) (cospanQev u_y)
    (by rw [SSet.ι₁_snd_assoc, const_one_comp_edge,
      (simplicialOvercategoryVertexEquiv (SSet.const y) u_y).property])

private abbrev cospanQL {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) pullCospanShape.{u} ⟶ C :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
    arrowCoherentSquare (IntervalCorrespondence.intervalEdge u_y ≫ P.square)

private abbrev cospanV0f : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  SSet.yonedaEquiv (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])

private theorem cospanV0f_inl_const :
    (SSet.const (pullCospanInl.app (op ⦋0⦌) cospanV0f.{u}) : (Δ[0] : SSet.{u}) ⟶ pullCospanShape) =
      SSet.ι₀ ≫ pullCospanInl := by
  rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private abbrev cospanEL {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    simplicialOvercategory (cospanDL f u_y) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict
    (SSet.const (pullCospanInl.app (op ⦋0⦌) cospanV0f.{u}))
    (by rw [cospanV0f_inl_const, Category.assoc, pushout.inl_desc, SSet.ι₀_snd_assoc,
      const_zero_comp_edge])

private abbrev cospanRev {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    simplicialOvercategory (cospanDL f u_y) ⟶ simplicialOvercategory (cospanQev u_y) :=
  simplicialOvercategoryRestrict pullCospanInr (pushout.inr_desc _ _ _)

private abbrev cospanCubeH {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ C :=
  uncurry ((SSet.yonedaEquiv.symm σ.edge ▷ (Δ[1] : SSet.{u})) ≫ P.square)

private theorem cospanPushJ :
    IsPushout
      (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])))
      (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]))
      (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanInl))
      (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanInr)) := by
  let J := simplicialJoinFixedLeft (Δ[1] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan (Δ[1] : SSet.{u})
  exact (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])).map J

private theorem cospanAgree {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])) ≫
      isoJoinPtProd.hom ≫ cubeF ≫ cospanCubeH f P σ =
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) ≫
      isoJoinPtJoin.hom ≫ cubeU ≫ cospanCubeH f P σ := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_epi (simplicialJoinStdIso 1 0).inv).1
  have h1 := congrArg (· ≫ cubeF) isoJoin_face_ι₁.{u}
  have h2 := congrArg (· ≫ cubeU) isoJoin_face_inr.{u}
  simp only [Category.assoc] at h1 h2 ⊢
  rw [h1, h2]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cubeF, cubeU, cubeSimplex, Category.assoc, lift_fst]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [cubeF, cubeU, cubeSimplex, Category.assoc, lift_fst, lift_snd]
    · simp only [cubeF, cubeU, cubeSimplex, Category.assoc, lift_snd]
      exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl

private def cospanEPJoin {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    simplicialJoin (Δ[1] : SSet.{u}) pullCospanShape.{u} ⟶ C :=
  cospanPushJ.desc (isoJoinPtProd.hom ≫ cubeF ≫ cospanCubeH f P σ)
    (isoJoinPtJoin.hom ≫ cubeU ≫ cospanCubeH f P σ) (cospanAgree f P σ)

private theorem cospanCubeH_face1 {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y)
    {m : ℕ} (s t : Fin (m + 1) →o Fin 2) :
    cubeSimplex s ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ t ≫ cospanCubeH f P σ =
      lift (stdSimplex.map (SimplexCategory.Hom.mk s))
        (stdSimplex.map (SimplexCategory.Hom.mk t)) ≫ P.objectSquare u_y := by
  dsimp only [cospanCubeH, cubeSimplex, SlicePullback.objectSquare]
  have hFac : lift (stdSimplex.map (SimplexCategory.Hom.mk s))
      (lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩))
        (stdSimplex.map (SimplexCategory.Hom.mk t))) =
      lift (stdSimplex.map (SimplexCategory.Hom.mk s))
        (stdSimplex.map (SimplexCategory.Hom.mk t)) ≫
      ((Δ[1] : SSet.{u}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u}))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp; exact stdSimplex_ext_eq fun j ↦ rfl
      · simp
  rw [hFac, Category.assoc, ← uncurry_natural_left]
  congr 2
  rw [← Category.assoc]
  have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      (SSet.yonedaEquiv.symm σ.edge ▷ (Δ[1] : SSet.{u})) =
      IntervalCorrespondence.intervalEdge u_y := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [IntervalCorrespondence.intervalEdge]
      have hD0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm σ.edge = SSet.const u_y := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        exact σ.tgt_eq
      have hC1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
        rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, hC1, Category.assoc, hD0,
        SSet.comp_const, lift_fst]
    · dsimp only [IntervalCorrespondence.intervalEdge]
      rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  rw [hL]

private theorem cospanEL_qL {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (cospanEL f u_y).app (op ⦋0⦌) (coneSliceVertex (cospanQL f P u_y) (inr_qL_eq_DL f P u_y)) =
      P.functor.app (op ⦋0⦌) u_y := by
  apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex_val]
  dsimp only [cospanQL]
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Functor.map_comp, prod_comp, Category.id_comp]
  have hLeft : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      (SSet.const (pullCospanInl.app (op ⦋0⦌) cospanV0f.{u}) ≫ pullCospanIsoHorn22.hom)) ≫
      horn22LeftConeIsoSquare.hom =
      (simplicialJoinStdIso 0 0).hom ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [cospanV0f_inl_const, Category.assoc, pullCospanIsoHorn22_hom_inl, ← Category.assoc,
      ptProdIso, SSet.ι₀_snd]
    exact horn22LeftConeIsoSquare_leftEdge
  rw [← Category.assoc, hLeft, Category.assoc]
  change (simplicialJoinStdIso 0 0).hom ≫
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ P.objectSquare u_y = _
  rw [P.objectSquare_fst_zero, arrowVertexEdge_overcategoryArrow,
    ← simplicialOvercategoryVertexEquiv_overcategoryVertex, overcategoryVertex_overVertexEdgeStruct]

private theorem cospanEPJoin_inr {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    simplicialJoinInr (Δ[1] : SSet.{u}) pullCospanShape ≫ cospanEPJoin f P σ = cospanDL f u_y := by
  dsimp only [cospanEPJoin]
  apply pushout.hom_ext
  · rw [pushout.inl_desc, ← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc,
      cospanPushJ.inl_desc, ← Category.assoc, ← Category.assoc, isoJoin_inr_F,
      Category.assoc, Category.assoc]
    have hCompF : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4)) ≫ cubeF =
        cubeSimplex ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
          ⟨fun j ↦ j, fun _ _ h ↦ h⟩ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [cubeF, cubeSimplex, Category.assoc, lift_fst]
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
      · apply CartesianMonoidalCategory.hom_ext <;>
          (simp only [cubeF, cubeSimplex, Category.assoc, lift_fst, lift_snd]
           exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 3) ≫ _), hCompF, cospanCubeH_face1]
    have hId1 : lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ : Fin 2 ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩))
        (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 2 ↦ j, fun _ _ h ↦ h⟩)) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    rw [hId1, P.objectSquare_one]; rfl
  · rw [pushout.inr_desc, ← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc,
      cospanPushJ.inr_desc, ← Category.assoc, ← Category.assoc, isoJoin_inr_U,
      Category.assoc, Category.assoc]
    have hCompU : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4)) ≫ cubeU =
        cubeSimplex ⟨fun j ↦ j, fun _ _ h ↦ h⟩ ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
          ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [cubeU, cubeSimplex, Category.assoc, lift_fst]
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
      · apply CartesianMonoidalCategory.hom_ext <;>
          (simp only [cubeU, cubeSimplex, Category.assoc, lift_fst, lift_snd]
           exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 3) ≫ _), hCompU, cospanCubeH_face1]
    have hId2 : lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 2 ↦ j, fun _ _ h ↦ h⟩))
        (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ : Fin 2 ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩)) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    rw [hId2, P.objectSquare_fst_one, arrowVertexEdge_overcategoryArrow,
      ← simplicialOvercategoryVertexEquiv_overcategoryVertex, overcategoryVertex_overVertexEdgeStruct]

private def cospanEPMap {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (cospanDL f u_y) :=
  (simplicialOvercategoryHomEquiv (cospanDL f u_y) Δ[1]).symm
    ⟨cospanEPJoin f P σ, cospanEPJoin_inr f P σ⟩

private theorem cospanEPMap_val {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (simplicialOvercategoryHomEquiv (cospanDL f u_y) Δ[1] (cospanEPMap f P σ)).val =
      cospanEPJoin f P σ :=
  overcategoryHomEquiv_symm_val _ _

private theorem cubeF_δ0 :
    stdSimplex.δ (0 : Fin 4) ≫ cubeF.{u} =
      cubeSimplex ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
        ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
        ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cubeF, cubeSimplex, Category.assoc, lift_fst]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  · apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [cubeF, cubeSimplex, Category.assoc, lift_fst, lift_snd]
       exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)

private theorem cubeU_δ0 :
    stdSimplex.δ (0 : Fin 4) ≫ cubeU.{u} =
      cubeSimplex ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩
        ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
        ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cubeU, cubeSimplex, Category.assoc, lift_fst]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  · apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [cubeU, cubeSimplex, Category.assoc, lift_fst, lift_snd]
       exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)

private theorem cubeSigma_δ1_eq_cubeU_δ1 :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])) ≫
      isoJoinPtJoin.hom ≫ cubeSigma.{u} =
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0])) ≫
      isoJoinPtJoin.hom ≫ cubeU.{u} := by
  let e2 := simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
    simplicialJoinStdIso 0 1
  apply (cancel_epi e2.inv).1
  have hD1 := isoJoin_δ_U.{u} (1 : Fin 2)
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hD1
  have hD1a := congrArg (· ≫ cubeSigma) hD1
  have hD1b := congrArg (· ≫ cubeU) hD1
  simp only [Category.assoc] at hD1a hD1b ⊢
  rw [hD1a, hD1b]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [cubeSigma, cubeU, cubeSimplex, Category.assoc, lift_fst]
  · apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [cubeSigma, cubeU, cubeSimplex, Category.assoc, lift_fst, lift_snd]
       exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)

set_option maxHeartbeats 400000 in
private theorem cospanEP_tgt {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (simplicialOvercategory (cospanDL f u_y)).δ 0 (SSet.yonedaEquiv (cospanEPMap f P σ)) =
      coneSliceVertex (cospanQL f P u_y) (inr_qL_eq_DL f P u_y) := by
  apply (simplicialOvercategoryVertexEquiv (cospanDL f u_y)).injective; apply Subtype.ext
  rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality,
    cospanEPMap_val, coneSliceVertex_val]
  let J0 := simplicialJoinFixedLeft (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan J0 :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan (Δ[0] : SSet.{u})
  have hPushJ0 := (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])).map J0
  apply hPushJ0.hom_ext
  · change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInl) ≫ _ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInl) ≫ cospanQL f P u_y
    have hSwap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInl) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 pullCospanShape) =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanInl) := by
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    rw [← Category.assoc, hSwap, Category.assoc]
    dsimp only [cospanEPJoin, cospanQL]
    rw [cospanPushJ.inl_desc, arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ pullCospanInl)),
      ← Functor.map_comp, prod_comp, Category.id_comp, pullCospanIsoHorn22_hom_inl]
    let e2 := simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod ptProdIso) ≪≫
      simplicialJoinStdIso 0 1
    apply (cancel_epi e2.inv).1
    have hL2 := isoJoin_δ_F.{u} (0 : Fin 2)
    simp only [↓reduceIte] at hL2
    have hL2a := congrArg (· ≫ cubeF ≫ cospanCubeH f P σ) hL2
    simp only [Category.assoc] at hL2a ⊢
    rw [hL2a, ← Category.assoc (stdSimplex.δ (0 : Fin 4)), cubeF_δ0, cospanCubeH_face1]
    have hR2 : e2.inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (ptProdIso.hom ≫ SSet.horn₂₂.ι₀₂)) ≫ horn22LeftConeIsoSquare.hom =
        lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by
            intro a b h; dsimp; split_ifs <;> omega⟩))
          (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by
            intro a b h; dsimp; split_ifs <;> omega⟩)) := by
      have hInv : e2.inv = (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptProdIso.inv) := rfl
      rw [hInv, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, ptProdIso.inv_hom_id_assoc]
      exact horn22LeftConeIsoSquare_triangleZero
    have hR2a := congrArg (· ≫ P.objectSquare u_y) hR2
    simp only [Category.assoc] at hR2a
    exact hR2a.symm
  · change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInr) ≫ _ =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInr) ≫ cospanQL f P u_y
    have hSwap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInr) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 pullCospanShape) =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanInr) := by
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    rw [← Category.assoc, hSwap, Category.assoc]
    dsimp only [cospanEPJoin, cospanQL]
    rw [cospanPushJ.inr_desc, arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ pullCospanInr)),
      ← Functor.map_comp, prod_comp, Category.id_comp, pullCospanIsoHorn22_hom_inr]
    let e2 := simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
      simplicialJoinStdIso 0 1
    apply (cancel_epi e2.inv).1
    have hL2 := isoJoin_δ_U.{u} (0 : Fin 2)
    simp only [↓reduceIte] at hL2
    have hL2a := congrArg (· ≫ cubeU ≫ cospanCubeH f P σ) hL2
    simp only [Category.assoc] at hL2a ⊢
    rw [hL2a, ← Category.assoc (stdSimplex.δ (0 : Fin 4)), cubeU_δ0, cospanCubeH_face1]
    have hR2 : e2.inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((simplicialJoinStdIso 0 0).hom ≫ SSet.horn₂₂.ι₁₂)) ≫ horn22LeftConeIsoSquare.hom =
        lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j ↦ if 2 ≤ j.val then 1 else 0, by
            intro a b h; dsimp; split_ifs <;> omega⟩))
          (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j ↦ if 1 ≤ j.val then 1 else 0, by
            intro a b h; dsimp; split_ifs <;> omega⟩)) := by
      have hInv : e2.inv = (simplicialJoinStdIso 0 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) := rfl
      rw [hInv, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id_assoc]
      exact horn22LeftConeIsoSquare_triangleOne
    have hR2a := congrArg (· ≫ P.objectSquare u_y) hR2
    simp only [Category.assoc] at hR2a
    exact hR2a.symm

private theorem cospanEP_EL {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (cospanEL f u_y).app (op ⦋1⦌) (SSet.yonedaEquiv (cospanEPMap f P σ)) =
      (σ.map P.functor).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv (SSet.const x) Δ[1]).injective
  apply Subtype.ext
  have hE1 : SSet.yonedaEquiv.symm ((cospanEL f u_y).app (op ⦋1⦌) (SSet.yonedaEquiv (cospanEPMap f P σ))) =
      cospanEPMap f P σ ≫ cospanEL f u_y := by
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
  rw [hE1, simplicialOvercategoryHomEquiv_restrict, cospanEPMap_val]
  have hMapProd : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.ι₀ ≫ pullCospanInl)) =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanInl) := by
    rw [← Functor.map_comp]; congr 1
  rw [cospanV0f_inl_const, hMapProd, Category.assoc]
  dsimp only [cospanEPJoin]
  rw [cospanPushJ.inl_desc]
  apply (cancel_epi (simplicialJoinStdIso 1 0).inv).1
  have hF3a := congrArg (· ≫ cubeF ≫ cospanCubeH f P σ) isoJoin_face_ι₀.{u}
  simp only [Category.assoc] at hF3a ⊢
  rw [hF3a]
  have hF3 : stdSimplex.δ (3 : Fin 4) ≫ cubeF =
      diagTriangle ≫ ((Δ[1] : SSet.{u}) ◁ (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [cubeF, cubeSimplex, diagTriangle, Category.assoc, lift_fst, whiskerLeft_fst]
      exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    · apply CartesianMonoidalCategory.hom_ext <;>
        (simp only [cubeF, cubeSimplex, diagTriangle, Category.assoc, lift_fst, lift_snd,
          whiskerLeft_snd_assoc, SSet.ι₀_fst, SSet.ι₀_snd, Category.comp_id, SSet.comp_const]
         exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)
  rw [← Category.assoc (stdSimplex.δ (3 : Fin 4)), hF3, Category.assoc]
  dsimp only [cospanCubeH]
  rw [← uncurry_natural_left, ← Category.assoc, SSet.ι₀_comp, Category.assoc, P.square_zero,
    ← Category.assoc]
  have hMap : SSet.yonedaEquiv.symm σ.edge ≫ P.functor =
      SSet.yonedaEquiv.symm (σ.map P.functor).edge :=
    SSet.yonedaEquiv_symm_comp σ.edge P.functor
  rw [hMap, diagTriangle_comp_uncurry_overcategoryArrow]

private theorem cospanESig_inr {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    simplicialJoinInr (Δ[1] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
      (isoJoinPtJoin.hom ≫ cubeSigma ≫ cospanCubeH f P σ) = cospanQev u_y := by
  rw [← Category.assoc, ← Category.assoc, isoJoin_inr_U, Category.assoc, Category.assoc]
  have hCompS : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4)) ≫ cubeSigma =
      cubeSimplex ⟨fun j ↦ j, fun _ _ h ↦ h⟩ ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩
        ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [cubeSigma, cubeSimplex, Category.assoc, lift_fst]
      exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    · apply CartesianMonoidalCategory.hom_ext <;>
        (simp only [cubeSigma, cubeSimplex, Category.assoc, lift_fst, lift_snd]
         exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)
  rw [← Category.assoc (stdSimplex.δ (0 : Fin 3) ≫ _), hCompS, cospanCubeH_face1]
  have hId2 : lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 2 ↦ j, fun _ _ h ↦ h⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ : Fin 2 ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
  have hP1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      P.objectSquare u_y = SSet.yonedaEquiv.symm (overVertexEdgeStruct y u_y).edge :=
    (P.objectSquare_fst_one u_y).trans
      (congrArg SSet.yonedaEquiv.symm (arrowVertexEdge_overcategoryArrow u_y))
  calc (simplicialJoinStdIso 0 0).hom ≫
          lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun j : Fin 2 ↦ j, fun _ _ h ↦ h⟩))
            (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun _ : Fin 2 ↦ (1 : Fin 2), fun _ _ _ ↦ le_rfl⟩)) ≫
          P.objectSquare u_y
      = (simplicialJoinStdIso 0 0).hom ≫
          (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            P.objectSquare u_y) := by rw [hId2]
    _ = (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct y u_y).edge :=
          congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) hP1
    _ = (simplicialOvercategoryVertexEquiv (SSet.const y)
          (overcategoryVertex (overVertexEdgeStruct y u_y))).val :=
          (simplicialOvercategoryVertexEquiv_overcategoryVertex (overVertexEdgeStruct y u_y)).symm
    _ = cospanQev u_y := by rw [overcategoryVertex_overVertexEdgeStruct]

private def cospanESigMap {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (cospanQev u_y) :=
  (simplicialOvercategoryHomEquiv (cospanQev u_y) Δ[1]).symm
    ⟨isoJoinPtJoin.hom ≫ cubeSigma ≫ cospanCubeH f P σ, cospanESig_inr f P σ⟩

private theorem cospanESigMap_val {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (simplicialOvercategoryHomEquiv (cospanQev u_y) Δ[1] (cospanESigMap f P σ)).val =
      isoJoinPtJoin.hom ≫ cubeSigma ≫ cospanCubeH f P σ :=
  overcategoryHomEquiv_symm_val _ _

private theorem cospanESig_src {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (simplicialOvercategory (cospanQev u_y)).δ 1 (SSet.yonedaEquiv (cospanESigMap f P σ)) =
      (cospanRev f u_y).app (op ⦋0⦌)
        ((simplicialOvercategory (cospanDL f u_y)).δ 1 (SSet.yonedaEquiv (cospanEPMap f P σ))) := by
  apply (simplicialOvercategoryVertexEquiv (cospanQev u_y)).injective; apply Subtype.ext
  rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality,
    cospanESigMap_val]
  have hRHS : (simplicialOvercategoryVertexEquiv (cospanQev u_y) ((cospanRev f u_y).app (op ⦋0⦌)
      ((simplicialOvercategory (cospanDL f u_y)).δ 1 (SSet.yonedaEquiv (cospanEPMap f P σ))))).val =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫
        isoJoinPtJoin.hom ≫ cubeU ≫ cospanCubeH f P σ := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict]
    have hcP : SSet.yonedaEquiv.symm ((simplicialOvercategory (cospanDL f u_y)).δ 1
        (SSet.yonedaEquiv (cospanEPMap f P σ))) = stdSimplex.δ (1 : Fin 2) ≫ cospanEPMap f P σ := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    rw [hcP, simplicialOvercategoryHomEquiv_naturality, cospanEPMap_val]
    have hSwap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInr) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 pullCospanShape) =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanInr) := by
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    rw [← Category.assoc, hSwap, Category.assoc]
    dsimp only [cospanEPJoin]
    rw [cospanPushJ.inr_desc]
  rw [hRHS, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ cospanCubeH f P σ) cubeSigma_δ1_eq_cubeU_δ1

private theorem cospanESig_tgt {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    (simplicialOvercategory (cospanQev u_y)).δ 0 (SSet.yonedaEquiv (cospanESigMap f P σ)) =
      coneSliceVertex ((simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
          simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val)
        (inr_v_σ_eq σ) := by
  apply (simplicialOvercategoryVertexEquiv (cospanQev u_y)).injective; apply Subtype.ext
  rw [← stdSimplex.yonedaEquiv_δ_comp, simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, cospanESigMap_val]
  refine Eq.trans ?_ (coneSliceVertex_val _ _).symm
  let e2 := simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
    simplicialJoinStdIso 0 1
  apply (cancel_epi e2.inv).1
  have hD0 := isoJoin_δ_U.{u} (0 : Fin 2)
  simp only [↓reduceIte] at hD0
  have hD0a := congrArg (· ≫ cubeSigma ≫ cospanCubeH f P σ) hD0
  simp only [Category.assoc] at hD0a ⊢
  rw [hD0a]
  have hS0 : stdSimplex.δ (0 : Fin 4) ≫ cubeSigma =
      diagTriangle ≫ ((Δ[1] : SSet.{u}) ◁ (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [cubeSigma, cubeSimplex, diagTriangle, Category.assoc, lift_fst, whiskerLeft_fst]
      exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    · apply CartesianMonoidalCategory.hom_ext <;>
        (simp only [cubeSigma, cubeSimplex, diagTriangle, Category.assoc, lift_fst, lift_snd,
          whiskerLeft_snd_assoc, SSet.ι₁_fst, SSet.ι₁_snd, Category.comp_id, SSet.comp_const]
         exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl)
  rw [← Category.assoc (stdSimplex.δ (0 : Fin 4)), hS0, Category.assoc]
  dsimp only [cospanCubeH]
  rw [← uncurry_natural_left, ← Category.assoc, SSet.ι₁_comp, Category.assoc, P.square_one,
    diagTriangle_comp_uncurry_overcategoryArrow]
  have hAssocInv : e2.inv ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      (simplicialJoinStdIso 1 0).inv := by
    apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
    rw [Iso.inv_hom_id]
    have h1 := isoJoin_assoc_std.{u}
    exact (Category.assoc _ _ _).trans ((congrArg (e2.inv ≫ ·) (Category.assoc _ _ _)).trans h1)
  have hEq := congrArg (· ≫ (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1]
    (SSet.yonedaEquiv.symm σ.edge)).val) hAssocInv.symm
  exact hEq.trans ((Category.assoc _ _ _).trans (congrArg (e2.inv ≫ ·) (Category.assoc _ _ _)))

/-- Uncurrying `((SSet.yonedaEquiv.symm σ.edge ▷ Δ[1]) ≫ P.square)` gives a cube `Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C`
whose faces assemble into a 1-simplex `e_P : c_P ⟶ q_L` in `C_{/D_L}` with `E_L(e_P) = P.functor(σ)`
and a 1-simplex `e_P_to_σ : c_P|_{q_ev} ⟶ v_σ` in `C_{/q_ev}`. -/
private theorem exists_pullback_cospan_edge {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {u_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id y)) u_y) :
    IsLimitDiagram (cospanQL f P u_y) ∧
    (cospanEL f u_y).app (op ⦋0⦌) (coneSliceVertex (cospanQL f P u_y) (inr_qL_eq_DL f P u_y)) =
      P.functor.app (op ⦋0⦌) u_y ∧
    ∃ (c_P : (simplicialOvercategory (cospanDL f u_y)) _⦋0⦌)
      (e_P : Edge c_P (coneSliceVertex (cospanQL f P u_y) (inr_qL_eq_DL f P u_y))),
      Nonempty (Edge ((cospanRev f u_y).app (op ⦋0⦌) c_P)
        (coneSliceVertex ((simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
            simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val)
          (inr_v_σ_eq σ))) ∧
      (cospanEL f u_y).app (op ⦋0⦌) c_P = P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y)) ∧
      (e_P.map (cospanEL f u_y)).edge = (σ.map P.functor).edge := by
  have hLim_qL : IsLimitDiagram (cospanQL f P u_y) :=
    (isLimitDiagram_iff_of_iso pullCospanIsoHorn22
      (arrowCoherentSquare (IntervalCorrespondence.intervalEdge u_y ≫ P.square))).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 (P.isCartesianEdge_square u_y))
  let e_P_edge := SSet.yonedaEquiv (cospanEPMap f P σ)
  let c_P := (simplicialOvercategory (cospanDL f u_y)).δ 1 e_P_edge
  let e_P : Edge c_P (coneSliceVertex (cospanQL f P u_y) (inr_qL_eq_DL f P u_y)) :=
    ⟨e_P_edge, rfl, cospanEP_tgt f P σ⟩
  have hEL_eP : (e_P.map (cospanEL f u_y)).edge = (σ.map P.functor).edge := cospanEP_EL f P σ
  have hEL_cP : (cospanEL f u_y).app (op ⦋0⦌) c_P =
      P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y)) := by
    have h1 := congrArg ((simplicialOvercategory (SSet.const x)).δ 1) hEL_eP
    exact (e_P.map (cospanEL f u_y)).src_eq.symm.trans (h1.trans (σ.map P.functor).src_eq)
  exact ⟨hLim_qL, cospanEL_qL f P u_y, c_P, e_P,
    ⟨⟨SSet.yonedaEquiv (cospanESigMap f P σ), cospanESig_src f P σ, cospanESig_tgt f P σ⟩⟩,
    hEL_cP, hEL_eP⟩

end PullbackShapeSpan

private theorem join_id_inr_comp_assoc_inv (A B K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr B K) ≫
      (simplicialJoinAssociator A B K).inv =
    simplicialJoinBifunctor.map (simplicialJoinInl A B ×ₘ 𝟙 K) :=
  (Iso.comp_inv_eq (simplicialJoinAssociator A B K)).2
    (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator A B K).symm

/-! ### Main Identification Theorem -/

section PullbackSpanHelpers

private abbrev spanDiagF {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) :
    (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
  snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ SSet.yonedaEquiv.symm f.edge

private def spanV0f : ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌ :=
  SSet.yonedaEquiv (SSet.ι₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])

private theorem spanV0f_const :
    (SSet.const (spanV0f.{u}) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) = SSet.ι₀ := by
  rw [spanV0f, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem spanV0f_proj :
    (snd (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌) spanV0f.{u} = stdSimplex.obj₀Equiv.symm 0 := by
  change (SSet.ι₀ ≫ snd (Δ[0] : SSet.{u + 1}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
  rw [SSet.ι₀_snd, const_app_zero]

private theorem spanDiagF_ι₁ {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) :
    (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) ≫ spanDiagF f = SSet.const y := by
  dsimp only [spanDiagF]; rw [SSet.ι₁_snd_assoc, const_one_comp_edge]

private theorem spanDiagF_v0 {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) :
    (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) ≫ spanDiagF f = SSet.const x := by
  dsimp only [spanDiagF]; rw [spanV0f_const, SSet.ι₀_snd_assoc, const_zero_comp_edge]

private abbrev spanDiagPull {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) (n : ℕ) :
    pullShape.{u + 1} n ⟶ X :=
  edgeDiagram f (arrowShapeProj (SSet.const (boundaryLastVertex.{u + 1} n) : (Δ[0] : SSet.{u + 1}) ⟶ _))

private abbrev spanDiagM {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    pullConeShape.{u + 1} n ⟶ X :=
  pushout.desc (spanDiagF f) q_y (by
    rw [spanDiagF_ι₁, Category.assoc, hq_inr, SSet.comp_const])

private abbrev spanQev {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ X :=
  (simplicialOvercategoryVertexEquiv (SSet.const y)
    (cotensorEvaluation q_y hq_inr (boundaryLastVertex n))).val

private theorem spanQev_eq {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    spanQev q_y hq_inr =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (boundaryLastVertex n)) ≫ q_y :=
  coneSliceVertex_val _ _

private theorem spanQev_inr {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ spanQev q_y hq_inr = SSet.const y :=
  (simplicialOvercategoryVertexEquiv (SSet.const y)
    (cotensorEvaluation q_y hq_inr (boundaryLastVertex n))).property

private abbrev spanDiagL {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    pullCospanShape.{u + 1} ⟶ X :=
  pushout.desc (spanDiagF f) (spanQev q_y hq_inr) (by
    rw [spanDiagF_ι₁, spanQev_inr])

private theorem spanDiagM_comp_pull {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    pullToConeShape n ≫ spanDiagM f q_y hq_inr = spanDiagPull f n := by
  apply pushout.hom_ext
  · rw [pullToConeShape, pushout.inl_desc_assoc, spanDiagM, pushout.inl_desc]
    dsimp only [spanDiagPull, spanDiagF, edgeDiagram]
    rw [← Category.assoc, arrowShapeInl_proj]
  · rw [pullToConeShape, pushout.inr_desc_assoc, Category.assoc, spanDiagM, pushout.inr_desc, hq_inr]
    dsimp only [spanDiagPull, edgeDiagram]
    rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge]

private theorem spanDiagM_comp_cospan {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    cospanToConeShape n ≫ spanDiagM f q_y hq_inr = spanDiagL f q_y hq_inr := by
  apply pushout.hom_ext
  · rw [cospanToConeShape, pushout.inl_desc_assoc, spanDiagM, spanDiagL, pushout.inl_desc, pushout.inl_desc]
  · rw [cospanToConeShape, pushout.inr_desc_assoc, Category.assoc, spanDiagM, spanDiagL,
      pushout.inr_desc, pushout.inr_desc, spanQev_eq]

private abbrev spanR1 {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialOvercategory (spanDiagM f q_y hq_inr) ⟶ simplicialOvercategory (spanDiagPull f n) :=
  simplicialOvercategoryRestrict (pullToConeShape n) (spanDiagM_comp_pull f q_y hq_inr)

private abbrev spanR2 {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialOvercategory (spanDiagM f q_y hq_inr) ⟶ simplicialOvercategory (spanDiagL f q_y hq_inr) :=
  simplicialOvercategoryRestrict (cospanToConeShape n) (spanDiagM_comp_cospan f q_y hq_inr)

private abbrev spanEPull {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) (n : ℕ) :
    simplicialOvercategory (spanDiagPull f n) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  simplicialOvercategoryRestrict (SSet.const (pullBase n)) (const_edgeDiagram_eq f (pullBase n) (pullBase_proj n))

private abbrev spanEM {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialOvercategory (spanDiagM f q_y hq_inr) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  simplicialOvercategoryRestrict
    (SSet.const ((pullConeInl n).app (op ⦋0⦌) spanV0f))
    (by rw [← SSet.const_comp, Category.assoc, spanDiagM, pushout.inl_desc, spanDiagF_v0])

private abbrev spanEL {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialOvercategory (spanDiagL f q_y hq_inr) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  simplicialOvercategoryRestrict
    (SSet.const (pullCospanInl.app (op ⦋0⦌) spanV0f))
    (by rw [← SSet.const_comp, Category.assoc, spanDiagL, pushout.inl_desc, spanDiagF_v0])

private theorem pullBase_const_eq (n : ℕ) :
    (SSet.const (pullBase.{u + 1} n) : (Δ[0] : SSet.{u + 1}) ⟶ pullShape n) =
      SSet.ι₀ ≫ arrowShapeInl _ := by
  dsimp only [pullBase, arrowShapeZero]
  rw [← SSet.const_comp,
    stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _),
    Category.id_comp]

private theorem spanR1_comp_EPull {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    spanR1 f q_y hq_inr ≫ spanEPull f n = spanEM f q_y hq_inr := by
  dsimp only [spanR1, spanEPull, spanEM]
  rw [simplicialOvercategoryRestrict_comp_eq]
  apply simplicialOvercategoryRestrict_congr
  rw [pullBase_const_eq, Category.assoc, pullToConeShape, pushout.inl_desc, ← SSet.const_comp, spanV0f_const]

private theorem spanR2_comp_EL {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    spanR2 f q_y hq_inr ≫ spanEL f q_y hq_inr = spanEM f q_y hq_inr := by
  dsimp only [spanR2, spanEL, spanEM]
  rw [simplicialOvercategoryRestrict_comp_eq]
  apply simplicialOvercategoryRestrict_congr
  have hL0 : (SSet.const (pullCospanInl.app (op ⦋0⦌) spanV0f.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ pullCospanShape) = SSet.ι₀ ≫ pullCospanInl := by
    rw [← SSet.const_comp, spanV0f_const]
  have hM0 : (SSet.const ((pullConeInl n).app (op ⦋0⦌) spanV0f.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ pullConeShape n) = SSet.ι₀ ≫ pullConeInl n := by
    rw [← SSet.const_comp, spanV0f_const]
  rw [hL0, hM0, Category.assoc, cospanToConeShape, pushout.inl_desc]

private def spanCf {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) :
    (simplicialOvercategory (spanDiagF f)) _⦋0⦌ :=
  coneSliceVertex (constEdgeCone f (snd (Δ[0] : SSet.{u + 1}) Δ[1])) (inr_constEdgeCone f _)

private abbrev spanEvF1 {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) :
    simplicialOvercategory (spanDiagF f) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  simplicialOvercategoryRestrict (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) (spanDiagF_ι₁ f)

private theorem spanCf_evF1 {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : Edge x y) :
    (spanEvF1 f).app (op ⦋0⦌) (spanCf f) = overcategoryVertex f := by
  apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  have h1 : (simplicialOvercategoryVertexEquiv (spanDiagF f) (spanCf f)).val =
      constEdgeCone f (snd (Δ[0] : SSet.{u + 1}) Δ[1]) := coneSliceVertex_val _ _
  rw [h1, precomp_constEdgeCone f SSet.ι₁ (SSet.ι₁_snd (Δ[0] : SSet.{u + 1}))]
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
      SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ collapseConeMap ≫ SSet.yonedaEquiv.symm f.edge = _
  rw [← Category.assoc, leg_one_collapseConeMap]

private def spanVκCone {X : SSet.{u + 1}} {n : ℕ}
    (κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (simplicialJoin (Δ[0] : SSet.{u + 1})
      (RelativeHomotopyBoundary.Equator.{u + 1} n)) ⟶ X :=
  (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
    simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
      𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y

private theorem spanVκCone_inr {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    {q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    {κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    (hκ_y : IsConstantConeMorphism y q_y κ_y) :
    simplicialJoinInr (Δ[0] : SSet.{u + 1})
      (simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n)) ≫
      spanVκCone κ_y = q_y := by
  dsimp only [spanVκCone]
  have hA := congrArg (· ≫ simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
    𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y)
    (inr_joinAssoc_inv (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n))
  have h1 : simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp, simplicialJoinStdIso_inr]
    congr 2; exact stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
  exact ((Category.assoc _ _ _).symm.trans hA).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ_y) h1).trans hκ_y.target))

private def spanVκ {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    {q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    {κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    (hκ_y : IsConstantConeMorphism y q_y κ_y) :
    (simplicialOvercategory q_y) _⦋0⦌ :=
  coneSliceVertex (spanVκCone κ_y) (spanVκCone_inr hκ_y)

private abbrev spanEvQ1 {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    (q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X)
    (hq_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ≫ q_y =
      SSet.const y) :
    simplicialOvercategory q_y ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  simplicialOvercategoryRestrict
    (SSet.const (boundaryLastVertex n) ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1})
      (RelativeHomotopyBoundary.Equator n))
    (by rw [Category.assoc, hq_inr, SSet.comp_const])

set_option maxHeartbeats 400000 in
private theorem spanVκ_evQ1 {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    {q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    {κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    (hκ_y : IsConstantConeMorphism y q_y κ_y) :
    (spanEvQ1 q_y hκ_y.inr_comp_target).app (op ⦋0⦌) (spanVκ hκ_y) = overcategoryVertex (Edge.id y) := by
  let v_n : (RelativeHomotopyBoundary.Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  have h1v : (simplicialOvercategoryVertexEquiv q_y (spanVκ hκ_y)).val = spanVκCone κ_y :=
    coneSliceVertex_val _ _
  rw [h1v]
  dsimp only [spanVκCone]
  have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        ((SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n))) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
        (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n)) := by
    have hA := join_id_inr_comp_assoc_inv (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
      (RelativeHomotopyBoundary.Equator n)
    have hSplit : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          ((SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) ≫
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n))) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n)) := by
      rw [← Functor.map_comp]; congr 1
    have hStep : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n)) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) =
        simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n))) hA)
    rw [hSplit, Category.assoc, hStep, ← Functor.map_comp, ← Functor.map_comp, prod_comp,
      prod_comp, Category.id_comp, Category.id_comp, Category.comp_id, simplicialJoinStdIso_inl]
    congr 2; exact stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
  have h1' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        ((SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n))) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
        (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n)) ≫ κ_y := by
    have hA1 := (Category.assoc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          ((SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) ≫
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n))))
      ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n))) κ_y).symm
    have hA2 := congrArg (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          ((SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) ≫
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n))) ≫ ·)
      (Category.assoc (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0]
          (RelativeHomotopyBoundary.Equator n)).inv
        (simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n))) κ_y).symm
    exact hA2.trans (hA1.trans (congrArg (· ≫ κ_y) h1))
  refine h1'.trans ?_
  have h2 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
        (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n)) ≫ κ_y =
      SSet.const y := by
    have hSplit : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
          (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n)) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n)) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    rw [hSplit, Category.assoc, hκ_y.source, SSet.comp_const]
  rw [h2, yonedaEquiv_symm_edge_id, SSet.comp_const]

set_option maxHeartbeats 800000 in
/-- Step 5 helper: edge `γ₁ : R₁(c_M) ⟶ constEdgeCone` in `X_{/D_pull}` over `id_{id_x}`. -/
private theorem exists_pull_comparison_edge {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f : Edge x y) (n : ℕ)
    {q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    {κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    (hκ_y : IsConstantConeMorphism y q_y κ_y)
    (e_f : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    {c_q : (simplicialOvercategory q_y) _⦋0⦌}
    (e_q : Edge c_q (spanVκ hκ_y))
    (he_q_proj : SSet.yonedaEquiv.symm e_q.edge ≫ spanEvQ1 q_y hκ_y.inr_comp_target =
      SSet.yonedaEquiv.symm (e_f.ofEq rfl (spanVκ_evQ1 hκ_y).symm).edge)
    (c_M : (simplicialOvercategory (spanDiagM f q_y hκ_y.inr_comp_target)) _⦋0⦌)
    (hcM_f : (simplicialOvercategoryRestrict (pullConeInl n)
        (show pullConeInl n ≫ spanDiagM f q_y hκ_y.inr_comp_target = spanDiagF f from
          pushout.inl_desc _ _ _)).app (op ⦋0⦌) c_M = spanCf f)
    (hcM_q : (simplicialOvercategoryRestrict (pullConeInr n)
        (show pullConeInr n ≫ spanDiagM f q_y hκ_y.inr_comp_target = q_y from
          pushout.inr_desc _ _ _)).app (op ⦋0⦌) c_M = c_q)
    (hEM_cM : (spanEM f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M =
      overcategoryVertex (Edge.id x)) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ γ₁ : Edge ((spanR1 f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M)
        (coneSliceVertex (constEdgeCone f (arrowShapeProj (SSet.const (boundaryLastVertex n))))
          (inr_constEdgeCone f _)),
      homMk (γ₁.map (spanEPull f n)) =
        eqToHom (congrArg HomotopyCategory.mk
          ((ConcreteCategory.congr_hom (NatTrans.congr_app (spanR1_comp_EPull f q_y hκ_y.inr_comp_target)
            (op ⦋0⦌)) c_M).trans
          (hEM_cM.trans (edgeConeEval_constEdgeCone f (pullBase n) (pullBase_proj n)).symm))) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let v_n : (RelativeHomotopyBoundary.Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  let c_pull : (simplicialOvercategory (spanDiagPull f n)) _⦋0⦌ :=
    coneSliceVertex (constEdgeCone f (arrowShapeProj (SSet.const v_n))) (inr_constEdgeCone f _)
  have hDF_eq_pull : arrowShapeInl (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
      spanDiagPull f n = spanDiagF f := by
    dsimp only [spanDiagPull, spanDiagF, edgeDiagram]; rw [← Category.assoc, arrowShapeInl_proj]
  have hPb_pull := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n))
    hDF_eq_pull
    (show arrowShapeInr (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ spanDiagPull f n = SSet.const y from by
      dsimp only [spanDiagPull, edgeDiagram]; rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge])
    (spanDiagF_ι₁ f) (SSet.comp_const _ y)
  let R_eq : simplicialOvercategory q_y ⟶
      simplicialOvercategory (SSet.const y : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ X) :=
    simplicialOvercategoryRestrict (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n))
      hκ_y.inr_comp_target
  let ev_y1 : simplicialOvercategory (SSet.const y : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ X) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    simplicialOvercategoryRestrict (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) (SSet.comp_const _ y)
  have hReq_ev : R_eq ≫ ev_y1 = spanEvQ1 q_y hκ_y.inr_comp_target :=
    simplicialOvercategoryRestrict_comp_eq _ _ _ _
  have hRF_y1 : IsRightFibration ev_y1 := by
    have : Mono (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact isRightFibration_simplicialOvercategoryRestrict (SSet.const v_n) (SSet.comp_const _ y)
  have hReq_vκ : R_eq.app (op ⦋0⦌) (spanVκ hκ_y) =
      coneSliceVertex (SSet.const y : simplicialJoin (Δ[0] : SSet.{u + 1})
        (RelativeHomotopyBoundary.Equator n) ⟶ X) (SSet.comp_const _ y) := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
    have h1 : (simplicialOvercategoryVertexEquiv q_y (spanVκ hκ_y)).val = spanVκCone κ_y :=
      coneSliceVertex_val _ _
    have h2 : (simplicialOvercategoryVertexEquiv (SSet.const y : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ X)
        (coneSliceVertex (SSet.const y) (SSet.comp_const _ y))).val = SSet.const y :=
      coneSliceVertex_val _ _
    rw [h1, h2]
    dsimp only [spanVκCone]
    have hA := join_id_inr_comp_assoc_inv (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
      (RelativeHomotopyBoundary.Equator n)
    have hStep1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n)) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y =
        simplicialJoinBifunctor.map (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
          𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y) hA)
    rw [hStep1, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
      Category.id_comp, simplicialJoinStdIso_inl]
    have hD1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y = SSet.const y := hκ_y.source
    have hEq : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      stdSimplex_ext_eq fun j ↦ by fin_cases j; rfl
    rwa [hEq]
  let R_from : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      simplicialOvercategory (SSet.const y : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ X) :=
    simplicialOvercategoryRestrict (stdSimplex.isTerminalObj₀.from _) (SSet.comp_const _ y)
  have hRfrom_ev : R_from ≫ ev_y1 = 𝟙 _ := by
    have hId : (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n) ≫
        stdSimplex.isTerminalObj₀.from (RelativeHomotopyBoundary.Equator n) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact (simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans
      ((simplicialOvercategoryRestrict_congr hId _ (Category.id_comp _)).trans
        (simplicialOvercategoryRestrict_id _))
  have hRfrom_f : R_from.app (op ⦋0⦌) (overcategoryVertex f) =
      (simplicialOvercategoryRestrict (arrowShapeInr (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _))
        (by dsimp only [spanDiagPull, edgeDiagram]; rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge])).app
          (op ⦋0⦌) c_pull := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    have h1 : (simplicialOvercategoryVertexEquiv (spanDiagPull f n) c_pull).val =
        constEdgeCone f (arrowShapeProj (SSet.const v_n)) := coneSliceVertex_val _ _
    rw [h1, precomp_constEdgeCone f (arrowShapeInr _) (arrowShapeInr_proj _)]
    change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.isTerminalObj₀.from _) ≫
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ collapseConeMap ≫ SSet.yonedaEquiv.symm f.edge
    have hC1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := (SSet.comp_const _ _).symm
    have hMP : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (stdSimplex.isTerminalObj₀.from (RelativeHomotopyBoundary.Equator n) ≫
            (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          stdSimplex.isTerminalObj₀.from (RelativeHomotopyBoundary.Equator n)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) := by
      rw [← Functor.map_comp]; congr 1
    rw [hC1, hMP, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ SSet.const _)),
      leg_one_collapseConeMap]
  have hRfrom_id : R_from.app (op ⦋0⦌) (overcategoryVertex (Edge.id y)) =
      coneSliceVertex (SSet.const y : simplicialJoin (Δ[0] : SSet.{u + 1})
        (RelativeHomotopyBoundary.Equator n) ⟶ X) (SSet.comp_const _ y) := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    have h1 : (simplicialOvercategoryVertexEquiv (SSet.const y : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ X)
        (coneSliceVertex (SSet.const y) (SSet.comp_const _ y))).val = SSet.const y :=
      coneSliceVertex_val _ _
    rw [h1, yonedaEquiv_symm_edge_id, SSet.comp_const, SSet.comp_const]
  let τ_deg : (Δ[2] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_f.edge
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ_deg =
      SSet.yonedaEquiv.symm ((e_q.map R_eq).ofEq rfl hReq_vκ).edge ≫ ev_y1 := by
    dsimp only [τ_deg]
    rw [← Category.assoc]
    have hS : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) :=
      stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    rw [hS, Category.id_comp]
    change SSet.yonedaEquiv.symm e_f.edge = SSet.yonedaEquiv.symm (R_eq.app (op ⦋1⦌) e_q.edge) ≫ ev_y1
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hReq_ev]
    exact he_q_proj.symm
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ_deg =
      SSet.yonedaEquiv.symm ((e_f.map R_from).ofEq hRfrom_f hRfrom_id).edge ≫ ev_y1 := by
    dsimp only [τ_deg]
    rw [← Category.assoc]
    have hS : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) :=
      stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    rw [hS, Category.id_comp]
    change SSet.yonedaEquiv.symm e_f.edge = SSet.yonedaEquiv.symm (R_from.app (op ⦋1⦌) e_f.edge) ≫ ev_y1
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hRfrom_ev, Category.comp_id]
  obtain ⟨γ_y, hγ_y⟩ := exists_edge_lift_of_isRightFibration hRF_y1
    ((e_q.map R_eq).ofEq rfl hReq_vκ) ((e_f.map R_from).ofEq hRfrom_f hRfrom_id) τ_deg hτ₁ hτ₀
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ_deg = SSet.yonedaEquiv.symm (Edge.id (overcategoryVertex f)).edge := by
    dsimp only [τ_deg]
    rw [← Category.assoc]
    have hS : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) :=
      stdSimplex_ext_eq fun j ↦ by fin_cases j <;> rfl
    rw [hS, Category.assoc]
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_f.edge =
        SSet.yonedaEquiv.symm (overcategoryVertex f) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_f.src_eq
    rw [hSrc, SSet.yonedaEquiv_symm_zero, SSet.comp_const, yonedaEquiv_symm_edge_id]
  let γ₁_map : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (spanDiagPull f n) :=
    hPb_pull.lift (SSet.yonedaEquiv.symm (Edge.id (spanCf f)).edge) (SSet.yonedaEquiv.symm γ_y.edge) (by
      rw [hγ_y, hτ₂]
      have hIdCf : SSet.yonedaEquiv.symm (Edge.id (spanCf f)).edge ≫ spanEvF1 f =
          SSet.yonedaEquiv.symm (Edge.id (overcategoryVertex f)).edge := by
        rw [SSet.yonedaEquiv_symm_comp, ← spanCf_evF1 f]
        exact congrArg SSet.yonedaEquiv.symm (edge_map_id_edge (spanEvF1 f) (spanCf f))
      exact hIdCf)
  let γ₁_edge : (simplicialOvercategory (spanDiagPull f n)) _⦋1⦌ := SSet.yonedaEquiv γ₁_map
  have hγ₁_δ (i : Fin 2) :
      SSet.yonedaEquiv.symm ((simplicialOvercategory (spanDiagPull f n)).δ i γ₁_edge) =
        stdSimplex.δ i ≫ γ₁_map := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
  have hγ₁_src : (simplicialOvercategory (spanDiagPull f n)).δ 1 γ₁_edge =
      (spanR1 f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M := by
    apply (SSet.yonedaEquiv.symm).injective
    apply hPb_pull.hom_ext
    · rw [hγ₁_δ 1, Category.assoc, hPb_pull.lift_fst]
      have hL : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.id (spanCf f)).edge =
          SSet.yonedaEquiv.symm (spanCf f) := by
        apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact (Edge.id (spanCf f)).src_eq
      rw [hL, ← SSet.yonedaEquiv_symm_comp]
      have hF : spanR1 f q_y hκ_y.inr_comp_target ≫
            simplicialOvercategoryRestrict (arrowShapeInl _) hDF_eq_pull =
          simplicialOvercategoryRestrict (pullConeInl n)
            (show pullConeInl n ≫ spanDiagM f q_y hκ_y.inr_comp_target = spanDiagF f from
              pushout.inl_desc _ _ _) := by
        dsimp only [spanR1]
        rw [simplicialOvercategoryRestrict_comp_eq]
        exact simplicialOvercategoryRestrict_congr (pushout.inl_desc _ _ _) _ _
      rw [Category.assoc, hF, SSet.yonedaEquiv_symm_comp, hcM_f]
    · rw [hγ₁_δ 1, Category.assoc, hPb_pull.lift_snd]
      have hL : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm γ_y.edge =
          SSet.yonedaEquiv.symm (R_eq.app (op ⦋0⦌) c_q) := by
        apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact γ_y.src_eq
      rw [hL, ← SSet.yonedaEquiv_symm_comp c_M (spanR1 f q_y hκ_y.inr_comp_target)]
      have hF : spanR1 f q_y hκ_y.inr_comp_target ≫
            simplicialOvercategoryRestrict (arrowShapeInr (SSet.const v_n))
              (by dsimp only [spanDiagPull, edgeDiagram]; rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge]) =
          simplicialOvercategoryRestrict (pullConeInr n)
            (show pullConeInr n ≫ spanDiagM f q_y hκ_y.inr_comp_target = q_y from
              pushout.inr_desc _ _ _) ≫ R_eq := by
        dsimp only [spanR1, R_eq]
        rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
        exact simplicialOvercategoryRestrict_congr (pushout.inr_desc _ _ _) _ _
      rw [Category.assoc, hF, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hcM_q,
        SSet.yonedaEquiv_symm_comp]
  have hγ₁_tgt : (simplicialOvercategory (spanDiagPull f n)).δ 0 γ₁_edge = c_pull := by
    apply (SSet.yonedaEquiv.symm).injective
    apply hPb_pull.hom_ext
    · rw [hγ₁_δ 0, Category.assoc, hPb_pull.lift_fst]
      have hL : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (Edge.id (spanCf f)).edge =
          SSet.yonedaEquiv.symm (spanCf f) := by
        apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact (Edge.id (spanCf f)).tgt_eq
      rw [hL, SSet.yonedaEquiv_symm_comp]
      congr 1
      apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
        ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
        ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val]
      have h1 : (simplicialOvercategoryVertexEquiv (spanDiagF f) (spanCf f)).val =
          constEdgeCone f (snd (Δ[0] : SSet.{u + 1}) Δ[1]) := coneSliceVertex_val _ _
      have h2 : (simplicialOvercategoryVertexEquiv (spanDiagPull f n) c_pull).val =
          constEdgeCone f (arrowShapeProj (SSet.const v_n)) := coneSliceVertex_val _ _
      rw [h1, h2, precomp_constEdgeCone f (arrowShapeInl _) (arrowShapeInl_proj _)]
    · rw [hγ₁_δ 0, Category.assoc, hPb_pull.lift_snd]
      have hL : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm γ_y.edge =
          SSet.yonedaEquiv.symm ((simplicialOvercategoryRestrict (arrowShapeInr (SSet.const v_n))
            (by dsimp only [spanDiagPull, edgeDiagram]; rw [← Category.assoc, arrowShapeInr_proj,
              const_one_comp_edge])).app (op ⦋0⦌) c_pull) := by
        apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact γ_y.tgt_eq
      rw [hL, SSet.yonedaEquiv_symm_comp]
  refine ⟨⟨γ₁_edge, hγ₁_src, hγ₁_tgt⟩, ?_⟩
  have hE_eq : (Edge.mk γ₁_edge hγ₁_src hγ₁_tgt |>.map (spanEPull f n)).edge =
      (Edge.id (overcategoryVertex (Edge.id x))).edge := by
    have hFac : simplicialOvercategoryRestrict (arrowShapeInl _) hDF_eq_pull ≫
        simplicialOvercategoryRestrict (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
          (spanDiagF_v0 f) = spanEPull f n := by
      dsimp only [spanEPull]
      rw [simplicialOvercategoryRestrict_comp_eq]
      apply simplicialOvercategoryRestrict_congr
      rw [pullBase_const_eq, spanV0f_const]
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm ((spanEPull f n).app (op ⦋1⦌) γ₁_edge) = _
    rw [← SSet.yonedaEquiv_symm_comp]
    dsimp only [γ₁_edge]
    rw [Equiv.symm_apply_apply]
    rw [← hFac, ← Category.assoc, hPb_pull.lift_fst, SSet.yonedaEquiv_symm_comp]
    have hIdCf : (simplicialOvercategoryRestrict
        (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
        (spanDiagF_v0 f)).app (op ⦋0⦌) (spanCf f) =
        overcategoryVertex (Edge.id x) :=
      edgeConeEval_constEdgeCone f spanV0f spanV0f_proj
    rw [← hIdCf]
    exact congrArg SSet.yonedaEquiv.symm (edge_map_id_edge
      (simplicialOvercategoryRestrict (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
        (spanDiagF_v0 f)) (spanCf f))
  have key : ∀ {a b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (ha : a = overcategoryVertex (Edge.id x)) (hb : b = overcategoryVertex (Edge.id x))
      (p : Edge a b), p.edge = (Edge.id (overcategoryVertex (Edge.id x))).edge →
      homMk p = eqToHom (congrArg HomotopyCategory.mk (ha.trans hb.symm)) := by
    rintro _ _ rfl rfl p hp
    rw [Edge.ext hp]; simp [HomotopyCategory.homMk_id]
  exact key
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (spanR1_comp_EPull f q_y hκ_y.inr_comp_target)
      (op ⦋0⦌)) c_M).trans hEM_cM)
    (edgeConeEval_constEdgeCone f (pullBase n) (pullBase_proj n)) _ hE_eq

set_option maxHeartbeats 400000 in
private theorem spanVκ_Rqu {X : SSet.{u + 1}} {y : X _⦋0⦌} {n : ℕ}
    {q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    {κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    (hκ_y : IsConstantConeMorphism y q_y κ_y) :
    (simplicialOvercategoryRestrict
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (boundaryLastVertex n)))
        (spanQev_eq q_y hκ_y.inr_comp_target).symm).app (op ⦋0⦌) (spanVκ hκ_y) =
      coneSliceVertex ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1]
          (SSet.yonedaEquiv.symm (hκ_y.constantPoint (boundaryLastVertex n)).edge)).val)
        (inr_v_σ_eq (hκ_y.constantPoint (boundaryLastVertex n))) := by
  let v_n : (RelativeHomotopyBoundary.Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  apply (simplicialOvercategoryVertexEquiv (spanQev q_y hκ_y.inr_comp_target)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
  have h1 : (simplicialOvercategoryVertexEquiv q_y (spanVκ hκ_y)).val = spanVκCone κ_y :=
    coneSliceVertex_val _ _
  rw [h1]
  refine Eq.trans ?_ (coneSliceVertex_val _ _).symm
  dsimp only [spanVκCone]
  have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n)) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv =
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map (𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) ×ₘ SSet.const v_n) := by
    have hN := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality
      (Z := (Δ[0] : SSet.{u + 1})) (𝟙 (Δ[0] : SSet.{u + 1})) (𝟙 (Δ[0] : SSet.{u + 1}))
      (SSet.const v_n)
    have hId : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
        𝟙 (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) := by
      rw [← prod_id, CategoryTheory.Functor.map_id]
    rw [hId] at hN
    exact (Iso.comp_inv_eq (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0]
      (RelativeHomotopyBoundary.Equator n))).2
      ((Category.assoc _ _ _).trans
        ((Iso.inv_comp_eq (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0])).2 hN)).symm
  have hSwap2 : simplicialJoinBifunctor.map (𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) ×ₘ SSet.const v_n) ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (RelativeHomotopyBoundary.Equator n)) =
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const v_n) := by
    rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
  have hStep : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n)) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] (RelativeHomotopyBoundary.Equator n)).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
        𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y =
      (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const v_n) ≫ κ_y := by
    calc _
        = ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
            simplicialJoinBifunctor.map (𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) ×ₘ SSet.const v_n)) ≫
            simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
              𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
              𝟙 (RelativeHomotopyBoundary.Equator n)) ≫ κ_y) hNat)
      _ = (simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
            (simplicialJoinBifunctor.map (𝟙 (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) ×ₘ SSet.const v_n) ≫
            simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ
              𝟙 (RelativeHomotopyBoundary.Equator n))) ≫ κ_y :=
          (Category.assoc _ _ _).trans
            (congrArg ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫ ·)
              (Category.assoc _ _ _).symm)
      _ = _ := congrArg ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫ ·)
            ((congrArg (· ≫ κ_y) hSwap2).trans (Category.assoc _ _ _))
  rw [hStep]
  congr 2
  exact (hκ_y.precomp (SSet.const v_n)).homEquiv_coneEdge.symm

set_option maxHeartbeats 600000 in
/-- Step 6 helper: edge `η : R₂(c_M) ⟶ c_P` in `X_{/D_L}` over the terminal iso `eId`. -/
private theorem exists_cospan_comparison_edge {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f : Edge x y)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (n : ℕ)
    {q_y : simplicialJoin (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    {κ_y : simplicialJoin (Δ[1] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator.{u + 1} n) ⟶ X}
    (hκ_y : IsConstantConeMorphism y q_y κ_y)
    (e_f : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    {c_q : (simplicialOvercategory q_y) _⦋0⦌}
    (e_q : Edge c_q (spanVκ hκ_y))
    (he_q_proj : SSet.yonedaEquiv.symm e_q.edge ≫ spanEvQ1 q_y hκ_y.inr_comp_target =
      SSet.yonedaEquiv.symm (e_f.ofEq rfl (spanVκ_evQ1 hκ_y).symm).edge)
    (c_M : (simplicialOvercategory (spanDiagM f q_y hκ_y.inr_comp_target)) _⦋0⦌)
    (hcM_f : (simplicialOvercategoryRestrict (pullConeInl n)
        (show pullConeInl n ≫ spanDiagM f q_y hκ_y.inr_comp_target = spanDiagF f from
          pushout.inl_desc _ _ _)).app (op ⦋0⦌) c_M = spanCf f)
    (hcM_q : (simplicialOvercategoryRestrict (pullConeInr n)
        (show pullConeInr n ≫ spanDiagM f q_y hκ_y.inr_comp_target = q_y from
          pushout.inr_desc _ _ _)).app (op ⦋0⦌) c_M = c_q)
    (hEM_cM : (spanEM f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M =
      overcategoryVertex (Edge.id x))
    (c_P : (simplicialOvercategory (spanDiagL f q_y hκ_y.inr_comp_target)) _⦋0⦌)
    (e_P_to_σ : Edge
      ((simplicialOvercategoryRestrict pullCospanInr
        (show pullCospanInr ≫ spanDiagL f q_y hκ_y.inr_comp_target = spanQev q_y hκ_y.inr_comp_target from
          pushout.inr_desc _ _ _)).app (op ⦋0⦌) c_P)
      (coneSliceVertex
        ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
          simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1]
            (SSet.yonedaEquiv.symm (hκ_y.constantPoint (boundaryLastVertex n)).edge)).val)
        (inr_v_σ_eq (hκ_y.constantPoint (boundaryLastVertex n)))))
    (hEL_cP : (spanEL f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_P =
      P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let tIdX := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
    let tPIdY := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_slicePullback_id f P)).isTerminal_homotopyCategory.some
    ∃ η : Edge ((spanR2 f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M) c_P,
      homMk (η.map (spanEL f q_y hκ_y.inr_comp_target)) =
        eqToHom (congrArg HomotopyCategory.mk
          ((ConcreteCategory.congr_hom (NatTrans.congr_app (spanR2_comp_EL f q_y hκ_y.inr_comp_target)
            (op ⦋0⦌)) c_M).trans hEM_cM)) ≫
        (tIdX.uniqueUpToIso tPIdY).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hEL_cP.symm) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  intro tIdX tPIdY
  let : (simplicialOvercategory (spanDiagF f)).Quasicategory := quasicategory_simplicialOvercategory _
  let v_n : (RelativeHomotopyBoundary.Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  let σ := hκ_y.constantPoint v_n
  have hDF_eq_L : pullCospanInl ≫ spanDiagL f q_y hκ_y.inr_comp_target = spanDiagF f :=
    pushout.inl_desc _ _ _
  have hPb_L := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]))
    hDF_eq_L (pushout.inr_desc _ _ _) (spanDiagF_ι₁ f) (spanQev_inr q_y hκ_y.inr_comp_target)
  let p_L_f := simplicialOvercategoryRestrict pullCospanInl hDF_eq_L
  let p_L_u := simplicialOvercategoryRestrict pullCospanInr
    (show pullCospanInr ≫ spanDiagL f q_y hκ_y.inr_comp_target = spanQev q_y hκ_y.inr_comp_target from
      pushout.inr_desc _ _ _)
  let E_f := simplicialOvercategoryRestrict (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
    (spanDiagF_v0 f)
  have hEf_cat : trivialKanFibrations E_f := by
    have hLA : leftAnodyneExtensions (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) := by
      rw [spanV0f_const]; exact leftAnodyneExtensions_initialCylinderEndpoint (Δ[0] : SSet.{u + 1})
    exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _ hLA _
  have hEf_Eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences E_f
    (categoricalEquivalences_of_trivialKanFibrations hEf_cat)
  have hFin_cP_f : IsFinal (simplicialOvercategory (spanDiagF f)) (p_L_f.app (op ⦋0⦌) c_P) := by
    have hEq : E_f.app (op ⦋0⦌) (p_L_f.app (op ⦋0⦌) c_P) =
        P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y)) := by
      have hFac : p_L_f ≫ E_f = spanEL f q_y hκ_y.inr_comp_target := by
        dsimp only [p_L_f, E_f, spanEL]
        rw [simplicialOvercategoryRestrict_comp_eq]
        exact simplicialOvercategoryRestrict_congr (SSet.const_comp spanV0f pullCospanInl) _ _
      change (p_L_f ≫ E_f).app (op ⦋0⦌) c_P = _
      rw [hFac]; exact hEL_cP
    have hH : SimplicialMap.IsHFinal (E_f.app (op ⦋0⦌) (p_L_f.app (op ⦋0⦌) c_P)) := by
      rw [hEq]; exact (SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_slicePullback_id f P)
    exact (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEf_Eq _).1 hH)
  obtain ⟨η_f⟩ := exists_edge_of_isFinal hFin_cP_f (spanCf f)
  let R_qu : simplicialOvercategory q_y ⟶ simplicialOvercategory (spanQev q_y hκ_y.inr_comp_target) :=
    simplicialOvercategoryRestrict
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n))
      (spanQev_eq q_y hκ_y.inr_comp_target).symm
  let ev_u1 : simplicialOvercategory (spanQev q_y hκ_y.inr_comp_target) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    simplicialOvercategoryRestrict (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0])
      (spanQev_inr q_y hκ_y.inr_comp_target)
  have hRqu_ev : R_qu ≫ ev_u1 = spanEvQ1 q_y hκ_y.inr_comp_target := by
    dsimp only [R_qu, ev_u1, spanEvQ1]
    rw [simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr
      (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const v_n)) _ _
  have hRF_u1 : IsRightFibration ev_u1 := by
    have : Mono (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) := mono_inr _ _
    exact isRightFibration_simplicialOvercategoryRestrict (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) _
  have hRqu_vκ : R_qu.app (op ⦋0⦌) (spanVκ hκ_y) =
      coneSliceVertex ((simplicialJoinAssociator (Δ[0] : SSet.{u + 1}) Δ[0] Δ[0]).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] (SSet.yonedaEquiv.symm σ.edge)).val)
        (inr_v_σ_eq σ) := spanVκ_Rqu hκ_y
  have hP_ev : ev_u1.app (op ⦋0⦌) (p_L_u.app (op ⦋0⦌) c_P) = (spanEvF1 f).app (op ⦋0⦌) (p_L_f.app (op ⦋0⦌) c_P) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hPb_L.w (op ⦋0⦌)) c_P).symm
  have hVσ_ev : ev_u1.app (op ⦋0⦌) (R_qu.app (op ⦋0⦌) (spanVκ hκ_y)) = overcategoryVertex (Edge.id y) := by
    change (R_qu ≫ ev_u1).app (op ⦋0⦌) (spanVκ hκ_y) = _; rw [hRqu_ev]; exact spanVκ_evQ1 hκ_y
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := exists_triangle_to_isFinal (isFinal_overcategoryVertex_id y)
    ((η_f.map (spanEvF1 f)).ofEq (spanCf_evF1 f) rfl)
    ((e_P_to_σ.map ev_u1).ofEq hP_ev ((congrArg (ev_u1.app (op ⦋0⦌)) hRqu_vκ.symm).trans hVσ_ev))
    e_f
  obtain ⟨η_u, hη_u⟩ := exists_edge_lift_of_isRightFibration hRF_u1
    ((e_q.map R_qu).ofEq rfl hRqu_vκ) e_P_to_σ τ
    (by rw [hτ₁]; change SSet.yonedaEquiv.symm e_f.edge = SSet.yonedaEquiv.symm (R_qu.app (op ⦋1⦌) e_q.edge) ≫ ev_u1
        rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hRqu_ev]; exact he_q_proj.symm)
    (by rw [hτ₀]; change SSet.yonedaEquiv.symm (ev_u1.app (op ⦋1⦌) e_P_to_σ.edge) = _
        rw [← SSet.yonedaEquiv_symm_comp]; rfl)
  let η_map : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (spanDiagL f q_y hκ_y.inr_comp_target) :=
    hPb_L.lift (SSet.yonedaEquiv.symm η_f.edge) (SSet.yonedaEquiv.symm η_u.edge) (by
      rw [hη_u, hτ₂]; change SSet.yonedaEquiv.symm η_f.edge ≫ spanEvF1 f =
        SSet.yonedaEquiv.symm ((spanEvF1 f).app (op ⦋1⦌) η_f.edge)
      rw [← SSet.yonedaEquiv_symm_comp])
  let η_edge : (simplicialOvercategory (spanDiagL f q_y hκ_y.inr_comp_target)) _⦋1⦌ :=
    SSet.yonedaEquiv η_map
  have hη_δ (i : Fin 2) :
      SSet.yonedaEquiv.symm ((simplicialOvercategory (spanDiagL f q_y hκ_y.inr_comp_target)).δ i η_edge) =
        stdSimplex.δ i ≫ η_map := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
  have hη_src : (simplicialOvercategory (spanDiagL f q_y hκ_y.inr_comp_target)).δ 1 η_edge =
      (spanR2 f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M := by
    apply (SSet.yonedaEquiv.symm).injective
    apply hPb_L.hom_ext
    · rw [hη_δ 1, Category.assoc, hPb_L.lift_fst]
      have hL : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm η_f.edge =
          SSet.yonedaEquiv.symm (spanCf f) := by
        apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact η_f.src_eq
      rw [hL, ← SSet.yonedaEquiv_symm_comp]
      have hF : spanR2 f q_y hκ_y.inr_comp_target ≫ p_L_f =
          simplicialOvercategoryRestrict (pullConeInl n)
            (show pullConeInl n ≫ spanDiagM f q_y hκ_y.inr_comp_target = spanDiagF f from
              pushout.inl_desc _ _ _) := by
        dsimp only [spanR2, p_L_f]
        rw [simplicialOvercategoryRestrict_comp_eq]
        exact simplicialOvercategoryRestrict_congr (pushout.inl_desc _ _ _) _ _
      rw [Category.assoc, hF, SSet.yonedaEquiv_symm_comp, hcM_f]
    · rw [hη_δ 1, Category.assoc, hPb_L.lift_snd]
      have hL : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm η_u.edge =
          SSet.yonedaEquiv.symm (R_qu.app (op ⦋0⦌) c_q) := by
        apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; exact η_u.src_eq
      rw [hL, ← SSet.yonedaEquiv_symm_comp c_M (spanR2 f q_y hκ_y.inr_comp_target)]
      have hF : spanR2 f q_y hκ_y.inr_comp_target ≫ p_L_u =
          simplicialOvercategoryRestrict (pullConeInr n)
            (show pullConeInr n ≫ spanDiagM f q_y hκ_y.inr_comp_target = q_y from
              pushout.inr_desc _ _ _) ≫ R_qu := by
        dsimp only [spanR2, p_L_u, R_qu]
        rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
        exact simplicialOvercategoryRestrict_congr (pushout.inr_desc _ _ _) _ _
      rw [Category.assoc, hF, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hcM_q,
        SSet.yonedaEquiv_symm_comp]
  have hη_tgt : (simplicialOvercategory (spanDiagL f q_y hκ_y.inr_comp_target)).δ 0 η_edge = c_P := by
    apply (SSet.yonedaEquiv.symm).injective
    apply hPb_L.hom_ext
    · rw [hη_δ 0, Category.assoc, hPb_L.lift_fst, SSet.yonedaEquiv_symm_comp]
      apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]; exact η_f.tgt_eq
    · rw [hη_δ 0, Category.assoc, hPb_L.lift_snd, SSet.yonedaEquiv_symm_comp]
      apply SSet.yonedaEquiv.injective; rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]; exact η_u.tgt_eq
  refine ⟨⟨η_edge, hη_src, hη_tgt⟩, ?_⟩
  have hSrcEq : (spanEL f q_y hκ_y.inr_comp_target).app (op ⦋0⦌)
      ((spanR2 f q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_M) = overcategoryVertex (Edge.id x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (spanR2_comp_EL f q_y hκ_y.inr_comp_target)
      (op ⦋0⦌)) c_M).trans hEM_cM
  have h1 := tPIdY.hom_ext
    (eqToHom (congrArg HomotopyCategory.mk hSrcEq.symm) ≫
      homMk ((Edge.mk η_edge hη_src hη_tgt).map (spanEL f q_y hκ_y.inr_comp_target)) ≫
      eqToHom (congrArg HomotopyCategory.mk hEL_cP))
    (tIdX.uniqueUpToIso tPIdY).hom
  rw [← Category.assoc] at h1
  have h2 := congrArg (fun z ↦ eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
    z ≫ eqToHom (congrArg HomotopyCategory.mk hEL_cP.symm)) h1
  have h3 : homMk ((Edge.mk η_edge hη_src hη_tgt).map (spanEL f q_y hκ_y.inr_comp_target)) =
      eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
        (tIdX.uniqueUpToIso tPIdY).hom ≫ eqToHom (congrArg HomotopyCategory.mk hEL_cP.symm) := by
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h2
  exact h3

end PullbackSpanHelpers

set_option maxHeartbeats 1200000 in
/-- **Identification 3 (`pullObj n ≅ f^* π_n(y)`):**
For every morphism `f : Edge x y` in an ∞-topos `X`, every `S : RelativeHomotopySeq f`,
every pullback functor `P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)`,
every `n : ℕ`, and every sphere homotopy group `(t_y, b_y)` witnessing
`IsSphereHomotopyGroup n (boundaryLastVertex n) b_y` at `y`, there is a pointed isomorphism
between `S.pullObj n` and `P.functor (t_y)` in `ho(pointSlice X x)`. -/
theorem exists_iso_pullObj_slicePullback {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (f : Edge x y)
    (S : RelativeHomotopySeq f)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (n : ℕ)
    {t_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (b_y : Edge (overcategoryVertex (Edge.id y)) t_y)
    (ht_y : IsSphereHomotopyGroup n (boundaryLastVertex n) b_y) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))))
      (e : HomotopyCategory.mk (S.pullObj n).obj ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t_y)),
      homMk (S.pullObj n).point ≫ e.hom =
        eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_y) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q_y, κ_y, hκ_y, hLim_y, hTrunc_y⟩ := ht_y
  let v_n : (RelativeHomotopyBoundary.Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  let u_y := cotensorEvaluation q_y hκ_y.inr_comp_target v_n
  let σ : Edge (overcategoryVertex (Edge.id y)) u_y := hκ_y.constantPoint v_n
  -- Step 1: Span `X_{/D_pull} <--R₁-- X_{/D_M} --R₂--> X_{/D_L}` over `X_{/x}`.
  let D_pull := spanDiagPull f n
  let D_M := spanDiagM f q_y hκ_y.inr_comp_target
  let D_L := spanDiagL f q_y hκ_y.inr_comp_target
  let R₁ := spanR1 f q_y hκ_y.inr_comp_target
  let R₂ := spanR2 f q_y hκ_y.inr_comp_target
  let E_pull := spanEPull f n
  let E_M := spanEM f q_y hκ_y.inr_comp_target
  let E_L := spanEL f q_y hκ_y.inr_comp_target
  have hR₁E : R₁ ≫ E_pull = E_M := spanR1_comp_EPull f q_y hκ_y.inr_comp_target
  have hR₂E : R₂ ≫ E_L = E_M := spanR2_comp_EL f q_y hκ_y.inr_comp_target
  -- Step 2: Both `R₁` and `R₂` are categorical equivalences!
  let : (simplicialOvercategory D_pull).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory D_M).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory D_L).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory q_y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (spanQev q_y hκ_y.inr_comp_target)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : RelativeHomotopyBoundary.Equator.{u + 1} n ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (spanDiagF f)).Quasicategory := quasicategory_simplicialOvercategory _
  have hDF_eq_pull : arrowShapeInl (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ D_pull = spanDiagF f := by
    dsimp only [D_pull, spanDiagPull, spanDiagF, edgeDiagram]; rw [← Category.assoc, arrowShapeInl_proj]
  have hDF_eq_M : pullConeInl n ≫ D_M = spanDiagF f := pushout.inl_desc _ _ _
  have hDF_eq_L : pullCospanInl ≫ D_L = spanDiagF f := pushout.inl_desc _ _ _
  have hPb_pull := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ RelativeHomotopyBoundary.Equator n))
    hDF_eq_pull
    (show arrowShapeInr (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ D_pull = SSet.const y from by
      dsimp only [D_pull, spanDiagPull, edgeDiagram]; rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge])
    (spanDiagF_ι₁ f) (SSet.comp_const _ y)
  have hPb_M := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (SSet.const v_n ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (RelativeHomotopyBoundary.Equator n)))
    hDF_eq_M (pushout.inr_desc _ _ _) (spanDiagF_ι₁ f)
    (by rw [Category.assoc, hκ_y.inr_comp_target, SSet.comp_const])
  have hPb_L := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]))
    hDF_eq_L (pushout.inr_desc _ _ _) (spanDiagF_ι₁ f) (spanQev_inr q_y hκ_y.inr_comp_target)
  have : Mono (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) :=
    SplitMono.mono ⟨fst _ _, SSet.ι₁_fst (Δ[0] : SSet.{u + 1})⟩
  have hIsoFib_f : quasicategoryIsofibrations (spanEvF1 f) :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryRestrict (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
        (spanDiagF_ι₁ f))
  have hR₁_cat : categoricalEquivalences R₁ := by
    have hEqQ := categoricalEquivalences_restrict_inr_of_isLimitDiagram hκ_y.inr_comp_target hLim_y
    exact categoricalEquivalences_of_pullbackMap hPb_M.flip hPb_pull.flip hIsoFib_f hIsoFib_f
      (by rw [Category.comp_id, simplicialOvercategoryRestrict_comp_eq])
      (by rw [Category.comp_id, Category.id_comp])
      hEqQ (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (by dsimp only [R₁, spanR1]; rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
          exact simplicialOvercategoryRestrict_congr (pushout.inr_desc _ _ _) _ _)
      (by dsimp only [R₁, spanR1]; rw [Category.comp_id, simplicialOvercategoryRestrict_comp_eq]
          exact simplicialOvercategoryRestrict_congr (pushout.inl_desc _ _ _) _ _)
  have hR₂_cat : categoricalEquivalences R₂ := by
    have hEqV : categoricalEquivalences (simplicialOvercategoryRestrict
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n))
        (p := q_y) (r := spanQev q_y hκ_y.inr_comp_target) (spanQev_eq q_y hκ_y.inr_comp_target).symm) :=
      (show ∀ {r : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ X}
          (hr : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n) ≫ q_y = r),
          categoricalEquivalences (simplicialOvercategoryRestrict
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n)) hr) from by
        rintro _ rfl; exact categoricalEquivalences_restrict_cone_vertex q_y (SSet.const v_n))
        (spanQev_eq q_y hκ_y.inr_comp_target).symm
    exact categoricalEquivalences_of_pullbackMap hPb_M.flip hPb_L.flip hIsoFib_f hIsoFib_f
      (by rw [Category.comp_id, simplicialOvercategoryRestrict_comp_eq]
          exact simplicialOvercategoryRestrict_congr
            (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const v_n)).symm _ _)
      (by rw [Category.comp_id, Category.id_comp])
      hEqV (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (by dsimp only [R₂, spanR2]; rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
          exact simplicialOvercategoryRestrict_congr (pushout.inr_desc _ _ _) _ _)
      (by dsimp only [R₂, spanR2]; rw [Category.comp_id, simplicialOvercategoryRestrict_comp_eq]
          exact simplicialOvercategoryRestrict_congr (pushout.inl_desc _ _ _) _ _)
  -- Step 3: Get the limit cone `q_L` over `D_L`, the 3-cube edge `e_P : c_P ⟶ q_L`, and a limit cone `q_M` over `D_M`!
  obtain ⟨hLim_qL, hEL_qL, c_P, e_P, ⟨e_P_to_σ⟩, hEL_cP, hEL_eP⟩ :=
    exists_pullback_cospan_edge f P σ
  let q_L : simplicialJoin (Δ[0] : SSet.{u + 1}) pullCospanShape.{u + 1} ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ pullCospanIsoHorn22.hom) ≫
      arrowCoherentSquare (IntervalCorrespondence.intervalEdge u_y ≫ P.square)
  have hq_L : simplicialJoinInr (Δ[0] : SSet.{u + 1}) pullCospanShape ≫ q_L = D_L :=
    inr_qL_eq_DL f P u_y
  have hR₂Eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R₂ hR₂_cat
  have hR₁Eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R₁ hR₁_cat
  obtain ⟨q_M_cone, hq_M_cone, hLim_qM⟩ :=
    hX.connectivityAmbient.exists_isLimitDiagram (pullConeShape.{u + 1} n) D_M
  let q_M : (simplicialOvercategory D_M) _⦋0⦌ := coneSliceVertex q_M_cone hq_M_cone
  have hFin_qM : IsFinal (simplicialOvercategory D_M) q_M :=
    isFinal_coneSliceVertex hLim_qM hq_M_cone
  have hFin_qL : IsFinal (simplicialOvercategory D_L) (coneSliceVertex q_L hq_L) :=
    isFinal_coneSliceVertex hLim_qL hq_L
  have hFin_R₁qM : IsFinal (simplicialOvercategory D_pull) (R₁.app (op ⦋0⦌) q_M) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hR₁Eq q_M).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qM))
  have hFin_R₂qM : IsFinal (simplicialOvercategory D_L) (R₂.app (op ⦋0⦌) q_M) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hR₂Eq q_M).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qM))
  let Q_pull := S.cones.pull n
  let tQ_pull := (isTerminal_coneSliceVertex Q_pull.base_eq Q_pull.isLimit).some
  let tR₁qM := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_R₁qM).isTerminal_homotopyCategory.some
  let tq_L := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qL).isTerminal_homotopyCategory.some
  let tR₂qM := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_R₂qM).isTerminal_homotopyCategory.some
  let iso1 : HomotopyCategory.mk (coneSliceVertex Q_pull.cone Q_pull.base_eq) ≅
      HomotopyCategory.mk (R₁.app (op ⦋0⦌) q_M) := tQ_pull.uniqueUpToIso tR₁qM
  let iso2 : HomotopyCategory.mk (R₂.app (op ⦋0⦌) q_M) ≅
      HomotopyCategory.mk (coneSliceVertex q_L hq_L) := tR₂qM.uniqueUpToIso tq_L
  have hE₁_eq : E_pull.app (op ⦋0⦌) (R₁.app (op ⦋0⦌) q_M) = E_M.app (op ⦋0⦌) q_M :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hR₁E (op ⦋0⦌)) q_M
  have hE₂_eq : E_L.app (op ⦋0⦌) (R₂.app (op ⦋0⦌) q_M) = E_M.app (op ⦋0⦌) q_M :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hR₂E (op ⦋0⦌)) q_M
  let eRaw : HomotopyCategory.mk (S.cones.pullVertex n) ≅
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) u_y) :=
    (mapHomotopyCategory E_pull).mapIso iso1 ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hE₁_eq.trans hE₂_eq.symm)) ≪≫
      (mapHomotopyCategory E_L).mapIso iso2 ≪≫
      eqToIso (congrArg HomotopyCategory.mk hEL_qL)
  -- Step 4: Construct `c_M = (c_f, c_q) ∈ X_{/D_M}` and obtain `γ₁` (Step 5) and `η` (Step 6)!
  obtain ⟨e_f⟩ := exists_edge_of_isFinal (isFinal_overcategoryVertex_id y) (overcategoryVertex f)
  have hRF_q1 : IsRightFibration (spanEvQ1 q_y hκ_y.inr_comp_target) := by
    have : Mono (SSet.const v_n ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1})
        (RelativeHomotopyBoundary.Equator n)) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact isRightFibration_simplicialOvercategoryRestrict _ _
  obtain ⟨c_q, e_q, he_q_proj⟩ :=
    exists_edge_target_lift_of_isRightFibration hRF_q1 (e_f.ofEq rfl (spanVκ_evQ1 hκ_y).symm)
  have hcq_ev1 : (spanEvQ1 q_y hκ_y.inr_comp_target).app (op ⦋0⦌) c_q = overcategoryVertex f := by
    have h1 := congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)) he_q_proj
    rw [← Category.assoc, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    have hS : (simplicialOvercategory (SSet.const y)).δ 1 (e_f.ofEq rfl (spanVκ_evQ1 hκ_y).symm).edge =
        overcategoryVertex f := (e_f.ofEq rfl (spanVκ_evQ1 hκ_y).symm).src_eq
    have hL : (simplicialOvercategory q_y).δ 1 e_q.edge = c_q := e_q.src_eq
    rw [hL, hS] at h1
    exact h1
  let c_M_map : (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory D_M :=
    hPb_M.lift (SSet.yonedaEquiv.symm (spanCf f)) (SSet.yonedaEquiv.symm c_q) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, spanCf_evF1 f, hcq_ev1])
  let c_M : (simplicialOvercategory D_M) _⦋0⦌ := SSet.yonedaEquiv c_M_map
  have hcM_f : (simplicialOvercategoryRestrict (pullConeInl n) hDF_eq_M).app (op ⦋0⦌) c_M = spanCf f := by
    change SSet.yonedaEquiv (c_M_map ≫ _) = spanCf f
    rw [hPb_M.lift_fst, Equiv.apply_symm_apply]
  have hcM_q : (simplicialOvercategoryRestrict (pullConeInr n) (pushout.inr_desc _ _ _)).app (op ⦋0⦌) c_M = c_q := by
    change SSet.yonedaEquiv (c_M_map ≫ _) = c_q
    rw [hPb_M.lift_snd, Equiv.apply_symm_apply]
  have hEM_cM : E_M.app (op ⦋0⦌) c_M = overcategoryVertex (Edge.id x) := by
    have hFac : simplicialOvercategoryRestrict (pullConeInl n) hDF_eq_M ≫
        simplicialOvercategoryRestrict (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
          (spanDiagF_v0 f) = E_M := by
      dsimp only [E_M, spanEM]
      rw [simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr (SSet.const_comp spanV0f (pullConeInl n)) _ _
    rw [← hFac]
    change (simplicialOvercategoryRestrict (SSet.const spanV0f.{u} : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      _).app (op ⦋0⦌) ((simplicialOvercategoryRestrict (pullConeInl n) hDF_eq_M).app (op ⦋0⦌) c_M) = _
    rw [hcM_f]
    exact edgeConeEval_constEdgeCone f spanV0f spanV0f_proj
  -- Step 5 & 6: Obtain `γ₁` and `η` via the factored helper theorems!
  let c_pull : (simplicialOvercategory D_pull) _⦋0⦌ :=
    coneSliceVertex (constEdgeCone f (arrowShapeProj (SSet.const v_n))) (inr_constEdgeCone f _)
  obtain ⟨γ₁, hγ₁_E⟩ := exists_pull_comparison_edge f n hκ_y e_f e_q he_q_proj c_M hcM_f hcM_q hEM_cM
  let tIdX := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
  let tPIdY := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_slicePullback_id f P)).isTerminal_homotopyCategory.some
  let eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) :=
    tIdX.uniqueUpToIso tPIdY
  obtain ⟨η, hη_E⟩ := exists_cospan_comparison_edge f P n hκ_y e_f e_q he_q_proj c_M hcM_f hcM_q hEM_cM
    c_P e_P_to_σ hEL_cP
  -- Step 7: Basepoint compatibility `pull.basePointHom ≫ eRaw.hom = eId.hom ≫ P.functor(σ)`!
  have hBP_raw : (S.cones.pull n).basePointHom (pullBase n) (pullBase_proj n) ≫ eRaw.hom =
      eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk σ) := by
    let tq_M := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qM).isTerminal_homotopyCategory.some
    let u_M := tq_M.from (HomotopyCategory.mk c_M)
    have hD1 : homMk γ₁ ≫ tQ_pull.from (HomotopyCategory.mk c_pull) ≫ iso1.hom =
        (mapHomotopyCategory R₁).map u_M := tR₁qM.hom_ext _ _
    have hD2 : homMk η ≫ homMk e_P = (mapHomotopyCategory R₂).map u_M ≫ iso2.hom := tq_L.hom_ext _ _
    have hMap1 := congrArg (mapHomotopyCategory E_pull).map hD1
    have hMap2 := congrArg (mapHomotopyCategory E_L).map hD2
    rw [(mapHomotopyCategory E_pull).map_comp, (mapHomotopyCategory E_pull).map_comp] at hMap1
    simp only [Functor.map_comp] at hMap2
    have hNat1 : (mapHomotopyCategory E_pull).map ((mapHomotopyCategory R₁).map u_M) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hR₁E (op ⦋0⦌)) c_M)) ≫
        (mapHomotopyCategory E_M).map u_M ≫
        eqToHom (congrArg HomotopyCategory.mk hE₁_eq.symm) := by
      have hC : mapHomotopyCategory R₁ ⋙ mapHomotopyCategory E_pull = mapHomotopyCategory E_M := by
        rw [← hR₁E]; exact (mapHomotopyCategory_comp_eq R₁ E_pull).symm
      exact Functor.congr_hom hC u_M
    have hNat2 : (mapHomotopyCategory E_L).map ((mapHomotopyCategory R₂).map u_M) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hR₂E (op ⦋0⦌)) c_M)) ≫
        (mapHomotopyCategory E_M).map u_M ≫
        eqToHom (congrArg HomotopyCategory.mk hE₂_eq.symm) := by
      have hC : mapHomotopyCategory R₂ ⋙ mapHomotopyCategory E_L = mapHomotopyCategory E_M := by
        rw [← hR₂E]; exact (mapHomotopyCategory_comp_eq R₂ E_L).symm
      exact Functor.congr_hom hC u_M
    have hMap1' := hMap1.trans hNat1
    have hMap2' := hMap2.trans
      (((mapHomotopyCategory E_L).map_comp ((mapHomotopyCategory R₂).map u_M) iso2.hom).trans
        (congrArg (· ≫ (mapHomotopyCategory E_L).map iso2.hom) hNat2))
    have hEM_eP : (mapHomotopyCategory E_L).map (homMk e_P) =
        eqToHom (congrArg HomotopyCategory.mk hEL_cP) ≫
        (mapHomotopyCategory P.functor).map (homMk σ) ≫
        eqToHom (congrArg HomotopyCategory.mk hEL_qL.symm) := by
      have key : ∀ {a b c d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (hab : a = b) (hcd : c = d) (p : Edge a d) (q : Edge b c), p.edge = q.edge →
          homMk p = eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk q ≫
            eqToHom (congrArg HomotopyCategory.mk hcd) := by
        rintro a _ c _ rfl rfl p q hp; simp [Edge.ext hp]
      exact key hEL_cP hEL_qL.symm (e_P.map E_L) (σ.map P.functor) hEL_eP
    have hEM_γ₁ : (mapHomotopyCategory E_pull).map (homMk γ₁) = homMk (γ₁.map E_pull) := rfl
    have hEM_η : (mapHomotopyCategory E_L).map (homMk η) = homMk (η.map E_L) := rfl
    rw [hEM_γ₁, hγ₁_E] at hMap1'
    rw [hEM_η, hη_E, hEM_eP] at hMap2'
    dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint, eRaw, Iso.trans_hom,
      Functor.mapIso_hom, eqToIso.hom]
    have hCancel : ∀ {a₀ a₁ a₂ a₃ a₄ b_M b₁ b₂ c₀ c₁ d₀ d₁ e₀ :
          (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory}
        (ha₁ : a₁ = a₀) (ha₂ : a₂ = a₁) (ha₃ : a₃ = a₁) (ha₄ : a₄ = a₀)
        (hb₁ : b₁ = b_M) (hb₂ : b₂ = b_M) (hc₁ : c₁ = c₀) (hd₁ : d₁ = d₀)
        {base : a₄ ⟶ e₀} {i1 : e₀ ⟶ b₁} {uM : a₁ ⟶ b_M} {i2 : b₂ ⟶ d₁}
        {eId' : a₀ ⟶ c₀} {pσ : c₀ ⟶ d₀},
        eqToHom (ha₂.trans (ha₁.trans ha₄.symm)) ≫ base ≫ i1 =
          eqToHom ha₂ ≫ uM ≫ eqToHom hb₁.symm →
        (eqToHom (ha₃.trans ha₁) ≫ eId' ≫ eqToHom hc₁.symm) ≫
          (eqToHom hc₁ ≫ pσ ≫ eqToHom hd₁.symm) =
          (eqToHom ha₃ ≫ uM ≫ eqToHom hb₂.symm) ≫ i2 →
        (eqToHom ha₄.symm ≫ base) ≫ (i1 ≫ eqToHom (hb₁.trans hb₂.symm) ≫ i2 ≫ eqToHom hd₁) =
          eId' ≫ pσ := by
      rintro a₀ _ _ _ _ b_M _ _ c₀ _ d₀ _ e₀ rfl rfl rfl rfl rfl rfl rfl rfl
        base i1 uM i2 eId' pσ h1 h2
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h1 h2 ⊢
      rw [← Category.assoc, h1, h2.symm]
    exact hCancel
      (congrArg HomotopyCategory.mk hEM_cM)
      (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hR₁E (op ⦋0⦌)) c_M))
      (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hR₂E (op ⦋0⦌)) c_M))
      (congrArg HomotopyCategory.mk (edgeConeEval_constEdgeCone f (pullBase n) (pullBase_proj n)))
      (congrArg HomotopyCategory.mk hE₁_eq)
      (congrArg HomotopyCategory.mk hE₂_eq)
      (congrArg HomotopyCategory.mk hEL_cP)
      (congrArg HomotopyCategory.mk hEL_qL)
      hMap1' hMap2'
  -- Step 8: Pass from `pullVertex n ≅ P.functor u_y` to `0`-truncations `S.pullObj n ≅ P.functor t_y`!
  obtain ⟨τ_y, hτ_y_loc, hτ_y_bp⟩ := hTrunc_y
  have hLocP : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (τ_y.map P.functor).edge) :=
    isLocalizationMorphism_zero_slicePullback hX f P τ_y hτ_y_loc
  let bP_src : Edge (overcategoryVertex (Edge.id x)) (P.functor.app (op ⦋0⦌) u_y) :=
    (exists_edge_of_homotopyCategory_hom (eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk σ))).choose
  have hbP_src : homMk bP_src = eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk σ) :=
    (exists_edge_of_homotopyCategory_hom _).choose_spec
  let bP_tgt : Edge (overcategoryVertex (Edge.id x)) (P.functor.app (op ⦋0⦌) t_y) :=
    (exists_edge_of_homotopyCategory_hom (eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_y))).choose
  have hbP_tgt : homMk bP_tgt = eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_y) :=
    (exists_edge_of_homotopyCategory_hom _).choose_spec
  let D_P : PointedZeroTruncData bP_src :=
    { vertex := { obj := P.functor.app (op ⦋0⦌) t_y, point := bP_tgt }
      truncEdge := τ_y.map P.functor
      isLoc := hLocP
      comm := by
        rw [hbP_src, hbP_tgt]
        exact (Category.assoc eId.hom ((mapHomotopyCategory P.functor).map (homMk σ))
          ((mapHomotopyCategory P.functor).map (homMk τ_y))).trans
          (congrArg (eId.hom ≫ ·)
            (((mapHomotopyCategory P.functor).map_comp (homMk σ) (homMk τ_y)).symm.trans
              (congrArg (mapHomotopyCategory P.functor).map hτ_y_bp))) }
  let m := truncPointedMorphism (S.pullTrunc n) D_P eRaw.hom (by
    rw [EdgeLimitCone.homMk_basePointEdge, hbP_src]; exact hBP_raw)
  let : IsIso (homMk m.edge) := truncPointedMorphism_isIso (S.pullTrunc n) D_P eRaw _
  refine ⟨eId, asIso (homMk m.edge), ?_⟩
  change homMk (S.pullObj n).point ≫ homMk m.edge = _
  rw [m.pointed]
  exact hbP_tgt

end

end

end HigherToposTheory.RelativeHomotopySequence
