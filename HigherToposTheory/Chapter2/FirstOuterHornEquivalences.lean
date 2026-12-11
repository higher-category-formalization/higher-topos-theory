module

public import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
public import HigherToposTheory.Chapter2.RightFibrationEquivalences
public import HigherToposTheory.Chapter2.NerveSourceLifts

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# First outer horns with an equivalent initial edge

HTT Proposition 1.2.4.3 (April 9, 2017, printed p. 34, PDF p. 52)
reduces the first outer horn to a lifting problem for overcategory
restriction. A horn of dimension `n + 2` uses the first one-dimensional
horn and the boundary of the final `n`-simplex. The proof on printed
p. 61 / PDF p. 79 uses right-fibration reflection and the lift with a
specified source.

Keima Akasaka's [companion outer-horn theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/FirstOuterHornFilling.lean)
works with inverse data on the initial edge. The Book uses its
homotopy category and the actual join and relative restriction maps.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private noncomputable def firstOuterHornJoinPushout (n : ℕ) :=
  CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u})
    (SSet.horn.{u} 1 (0 : Fin 2)).ι (SSet.boundary.{u} n).ι

private noncomputable def firstOuterHornArrowIso (n : ℕ) :
    { e : Arrow.mk (firstOuterHornJoinPushout.{u} n).ι ≅ Arrow.mk (SSet.horn.{u} (0 + n + 2) 0).ι //
      e.hom.right = (standardHornBoundaryJoinIso 0 n).hom } :=
  standardHornBoundaryJoinArrowIso (m := 0) (n := n) 0
    (firstOuterHornJoinPushout.{u} n).isPushout.flip
    (firstOuterHornJoinPushout.{u} n).inr_ι (firstOuterHornJoinPushout.{u} n).inl_ι

/-- The edge joining the first two vertices of the first outer horn. -/
def firstOuterHornInitialEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ (Λ[0 + n + 2, 0] : SSet.{u}) :=
  simplicialJoinInl Δ[1] ∂Δ[n] ≫
    (firstOuterHornJoinPushout n).inl ≫ (firstOuterHornArrowIso n).val.hom.left

/-- In the ambient simplex the marked edge joins vertex zero to vertex one. -/
theorem firstOuterHornInitialEdge_ι (n : ℕ) :
    firstOuterHornInitialEdge.{u} n ≫ (SSet.horn (0 + n + 2) 0).ι =
      SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) := by
  let P := firstOuterHornJoinPushout.{u} n
  let e := (firstOuterHornArrowIso.{u} n).val
  have he : e.hom.left ≫ (SSet.horn (0 + n + 2) 0).ι = P.ι ≫ e.hom.right := Arrow.w e.hom
  have hr : e.hom.right = (standardHornBoundaryJoinIso.{u} 0 n).hom :=
    (firstOuterHornArrowIso n).property
  have hl : P.inl ≫ P.ι =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.boundary n).ι) := P.inl_ι
  change (simplicialJoinInl Δ[1] ∂Δ[n] ≫ P.inl ≫ e.hom.left) ≫
      (SSet.horn (0 + n + 2) 0).ι = _
  rw [Category.assoc, Category.assoc, he, ← Category.assoc P.inl, hl, hr,
    ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact standardHornBoundaryJoinIso_firstEdge n

open SSet.HomotopyCategory (homMk) in
private theorem sourceHorn_hasLift_of_equivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {q : X ⟶ Y} (hq : IsRightFibration q)
    {top : (Λ[1, 0] : SSet.{u}) ⟶ X} {bottom : (Δ[1] : SSet.{u}) ⟶ Y}
    (sq : CommSq top (SSet.horn 1 (0 : Fin 2)).ι q bottom)
    (hEq : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv bottom)))) : sq.HasLift := by
  let v₀ := sourceHornInclusionIso.{u}.hom.left
  have h₀ : v₀ ≫ (SSet.horn 1 (0 : Fin 2)).ι = SSet.stdSimplex.δ (1 : Fin 2) :=
    sourceHornInclusionIso_hom_left_ι
  let x := SSet.yonedaEquiv (v₀ ≫ top)
  let y := SSet.yonedaEquiv bottom
  have hsrc : Y.δ 1 y = q.app _ x := by
    rw [show y = SSet.yonedaEquiv bottom from rfl, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← h₀,
      Category.assoc, ← sq.w, ← Category.assoc, SSet.yonedaEquiv_comp]
  let f : Y.Edge (q.app _ x) (Y.δ 0 y) := SSet.Edge.mk y hsrc rfl
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hEq
  have hf : IsIso (homMk f) := (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq rfl⟩
  obtain ⟨z, g, hz, hg, _⟩ := exists_equivalence_lift_at_source_of_isRightFibration q hq f hf
  let l := SSet.yonedaEquiv.symm g.edge
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · let : IsIso v₀ := inferInstance
    apply (cancel_epi v₀).1
    rw [← Category.assoc, h₀]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv l = g.edge from
      Equiv.apply_symm_apply _ _, g.src_eq]
  · have he := congrArg (fun z ↦ z.edge) hg
    change q.app _ g.edge = y at he
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv l = g.edge from Equiv.apply_symm_apply _ _, he]

open SSet.HomotopyCategory (homMk) in
/-- A first outer horn of dimension at least two extends if its initial
edge is an equivalence. This is the forward implication of HTT Proposition 1.2.4.3. -/
theorem exists_firstOuterHornExtension_of_equivalence {C : SSet.{u}} [C.Quasicategory]
    (n : ℕ) (f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ C)
    (hf : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f))))) :
    ∃ l : (Δ[0 + n + 2] : SSet.{u}) ⟶ C, (SSet.horn (0 + n + 2) 0).ι ≫ l = f := by
  let H := (Λ[1, 0] : SSet.{u})
  let D := (Δ[1] : SSet.{u})
  let B := (Δ[n] : SSet.{u})
  let A := (∂Δ[n] : SSet.{u})
  let k : H ⟶ D := (SSet.horn 1 (0 : Fin 2)).ι
  let j : A ⟶ B := (SSet.boundary n).ι
  let P := firstOuterHornJoinPushout.{u} n
  let e := (firstOuterHornArrowIso.{u} n).val
  let τ := e.hom.left ≫ f
  let a := P.inr ≫ τ
  let b := P.inl ≫ τ
  let p := simplicialJoinInr H B ≫ a
  have hP : simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ P.inl =
      simplicialJoinBifunctor.map (𝟙 H ×ₘ j) ≫ P.inr := P.isPushout.w
  have hInr₀ :
      simplicialJoinInr H A ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) = simplicialJoinInr D A := by
    simpa only [Category.id_comp] using simplicialJoinInr_naturality k (𝟙 A)
  have hInr₁ : simplicialJoinInr H A ≫ simplicialJoinBifunctor.map (𝟙 H ×ₘ j) =
      j ≫ simplicialJoinInr H B := simplicialJoinInr_naturality (𝟙 H) j
  have hb : simplicialJoinInr D A ≫ b = j ≫ p := by
    calc
      _ = simplicialJoinInr H A ≫ (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ P.inl) ≫ τ := by
        simp only [b, ← Category.assoc, hInr₀]
      _ = simplicialJoinInr H A ≫ (simplicialJoinBifunctor.map (𝟙 H ×ₘ j) ≫ P.inr) ≫ τ := by
        rw [hP]
      _ = _ := by simp only [p, a, ← Category.assoc, hInr₁]
  let top := (simplicialOvercategoryHomEquiv p H).symm ⟨a, rfl⟩
  let bottom := (simplicialOvercategoryHomEquiv (j ≫ p) D).symm ⟨b, hb⟩
  have hBottom : (simplicialOvercategoryHomEquiv (j ≫ p) D bottom).val = b := by
    simp only [bottom, Equiv.apply_symm_apply]
  let restrict := simplicialOvercategoryRestrict (p := p) (r := j ≫ p) j rfl
  let sq : CommSq top k restrict bottom := ⟨by
    apply (simplicialOvercategoryHomEquiv (j ≫ p) H).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality]
    simp only [top, bottom, Equiv.apply_symm_apply, a, b, ← Category.assoc]
    rw [hP]⟩
  let π := simplicialOvercategoryProjection (j ≫ p)
  let g := SSet.Edge.mk' (SSet.yonedaEquiv bottom)
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (simplicialOvercategory (j ≫ p)).Quasicategory := quasicategory_simplicialOvercategory (j ≫ p)
  have hEdge : (SSet.Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f))).edge =
      (g.map π).edge := by
    change SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f) = π.app _ (SSet.yonedaEquiv bottom)
    rw [← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv]
    change _ = SSet.yonedaEquiv
      (simplicialJoinInl D A ≫ (simplicialOvercategoryHomEquiv (j ≫ p) D bottom).val)
    rw [hBottom]
    simp only [firstOuterHornInitialEdge, b, τ, Category.assoc]
    rfl
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hf
  have hGMap : IsIso (homMk (g.map π)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq hEdge⟩
  have hG : IsIso (homMk g) :=
    isIso_homMk_of_isRightFibration π (isRightFibration_simplicialOvercategoryProjection _) g hGMap
  let : sq.HasLift := sourceHorn_hasLift_of_equivalence
    (isRightFibration_simplicialOvercategoryRestrict j rfl) sq hG
  let l := (simplicialOvercategoryHomEquiv p D sq.lift).val
  have hLeft : simplicialJoinBifunctor.map (𝟙 D ×ₘ j) ≫ l = b := by
    have hh := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (j ≫ p) D z).val) sq.fac_right
    simpa only [restrict, simplicialOvercategoryHomEquiv_restrict, bottom, Equiv.apply_symm_apply] using hh
  have hRight : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ l = a := by
    have hh := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv p H z).val) sq.fac_left
    simpa only [simplicialOvercategoryHomEquiv_naturality, top, Equiv.apply_symm_apply] using hh
  have hPLeft : P.inl ≫ P.ι = simplicialJoinBifunctor.map (𝟙 D ×ₘ j) := P.inl_ι
  have hPRight : P.inr ≫ P.ι = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) := P.inr_ι
  have hFill : P.ι ≫ l = τ := by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, hPLeft, hLeft]
    · rw [← Category.assoc, hPRight, hRight]
  refine ⟨e.inv.right ≫ l, ?_⟩
  have heInv : (SSet.horn (0 + n + 2) 0).ι ≫ e.inv.right = e.inv.left ≫ P.ι :=
    (Arrow.w e.inv).symm
  rw [← Category.assoc, heInv, Category.assoc, hFill]
  change e.inv.left ≫ e.hom.left ≫ f = f
  have hId : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg Arrow.Hom.left e.inv_hom_id
  rw [← Category.assoc, hId, Category.id_comp]

end

end HigherToposTheory
