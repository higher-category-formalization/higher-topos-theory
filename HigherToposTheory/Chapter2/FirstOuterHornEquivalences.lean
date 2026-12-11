module

public import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
public import HigherToposTheory.Chapter2.RightFibrationEquivalences
public import HigherToposTheory.Chapter2.NerveSourceLifts

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# First outer horns with an equivalent initial edge

The forward implication of HTT Proposition 1.2.4.3 (April 9, 2017,
printed p. 34, PDF p. 52) reduces the first outer horn to a lifting problem for overcategory
restriction. A horn of dimension `n + 2` uses the first one-dimensional
horn and the boundary of the final `n`-simplex. The proof on printed
p. 61 / PDF p. 79 uses right-fibration reflection and the lift with a
specified source. The converse fills the first outer horns in dimensions
two and three to obtain a single inverse edge and both inverse triangles.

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

open SSet

private abbrev edgeMap {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm e.edge

private abbrev triangleMap {X : SSet.{u}} {x y z : X _⦋0⦌}
    {e : X.Edge x y} {g : X.Edge y z} {h : X.Edge x z} (t : Edge.CompStruct e g h) :
    (Δ[2] : SSet.{u}) ⟶ X :=
  SSet.yonedaEquiv.symm t.simplex

private lemma triangleMap_d₂ {X : SSet.{u}} {x y z : X _⦋0⦌}
    {e : X.Edge x y} {g : X.Edge y z} {h : X.Edge x z} (t : Edge.CompStruct e g h) :
    stdSimplex.δ (2 : Fin 3) ≫ triangleMap t = edgeMap e := by
  rw [triangleMap, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]

private lemma triangleMap_d₁ {X : SSet.{u}} {x y z : X _⦋0⦌}
    {e : X.Edge x y} {g : X.Edge y z} {h : X.Edge x z} (t : Edge.CompStruct e g h) :
    stdSimplex.δ (1 : Fin 3) ≫ triangleMap t = edgeMap h := by
  rw [triangleMap, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]

private lemma triangleMap_d₀ {X : SSet.{u}} {x y z : X _⦋0⦌}
    {e : X.Edge x y} {g : X.Edge y z} {h : X.Edge x z} (t : Edge.CompStruct e g h) :
    stdSimplex.δ (0 : Fin 3) ≫ triangleMap t = edgeMap g := by
  rw [triangleMap, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]

private theorem firstOuterHornInitialEdge_two :
    firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
  apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
  rw [firstOuterHornInitialEdge_ι, horn.ι_ι]
  apply congrArg stdSimplex.map
  ext j
  fin_cases j <;> decide

private theorem firstOuterHornInitialEdge_three :
    firstOuterHornInitialEdge.{u} 1 =
      stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
  apply (cancel_mono (horn 3 (0 : Fin 4)).ι).1
  rw [firstOuterHornInitialEdge_ι, Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (3 : Fin 4))
  rw [← CategoryTheory.Functor.map_comp]
  apply congrArg stdSimplex.map
  ext j
  fin_cases j <;> decide

private def fillsFirstOuterHorns {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∀ (n : ℕ) (f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X),
    firstOuterHornInitialEdge n ≫ f = e →
      ∃ l : (Δ[0 + n + 2] : SSet.{u}) ⟶ X, (horn (0 + n + 2) 0).ι ≫ l = f

private theorem leftInverse_of_firstOuterHornFillers {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) (he : fillsFirstOuterHorns (edgeMap e)) :
    ∃ g : X.Edge y x, Nonempty (Edge.CompStruct e g (Edge.id x)) := by
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ edgeMap e =
      stdSimplex.δ (1 : Fin 2) ≫ edgeMap (Edge.id x) := by
    apply (SSet.yonedaEquiv (n := ⦋0⦌)).injective
    simp only [edgeMap, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.src_eq]
  let f := horn₂₀.isPushout.desc (edgeMap e) (edgeMap (Edge.id x)) hsrc
  have hf : firstOuterHornInitialEdge 0 ≫ f = edgeMap e := by
    rw [firstOuterHornInitialEdge_two]
    exact horn₂₀.isPushout.inl_desc _ _ _
  obtain ⟨l, hl⟩ := he 0 f hf
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ l = edgeMap e := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, hl]
    exact horn₂₀.isPushout.inl_desc _ _ _
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ l = edgeMap (Edge.id x) := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, hl]
    exact horn₂₀.isPushout.inr_desc _ _ _
  let s := SSet.yonedaEquiv l
  obtain ⟨x₀, x₁, x₂, a, b, c, t, ht⟩ := Edge.CompStruct.exists_of_simplex s
  have ha : a.edge = e.edge := by
    rw [← t.d₂, ht, ← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have hc : c.edge = (Edge.id x).edge := by
    rw [← t.d₁, ht, ← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  have hx₀ : x₀ = x := by
    simpa only [Edge.src_eq] using congrArg (X.δ (1 : Fin 2)) ha
  have hx₁ : x₁ = y := by
    simpa only [Edge.tgt_eq] using congrArg (X.δ (0 : Fin 2)) ha
  have hx₂ : x₂ = x := by
    simpa only [Edge.tgt_eq] using congrArg (X.δ (0 : Fin 2)) hc
  subst x₀ x₁ x₂
  have ha' : a = e := Edge.ext ha
  have hc' : c = Edge.id x := Edge.ext hc
  subst a c
  exact ⟨b, ⟨t⟩⟩

private def inverseHornFace {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) {g : X.Edge y x} (t : Edge.CompStruct e g (Edge.id x))
    (j : Fin 4) (_ : j ≠ 0) : (Δ[2] : SSet.{u}) ⟶ X :=
  if j = 1 then triangleMap (Edge.CompStruct.idComp e)
  else if j = 2 then triangleMap (Edge.CompStruct.compId e)
  else triangleMap t

private theorem inverseHornFace_compatible {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) {g : X.Edge y x} (t : Edge.CompStruct e g (Edge.id x)) :
    horn.IsCompatible (inverseHornFace e t) := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j
  all_goals try contradiction
  · change stdSimplex.δ (1 : Fin 3) ≫ triangleMap (Edge.CompStruct.idComp e) =
      stdSimplex.δ (1 : Fin 3) ≫ triangleMap (Edge.CompStruct.compId e)
    rw [triangleMap_d₁, triangleMap_d₁]
  · change stdSimplex.δ (2 : Fin 3) ≫ triangleMap (Edge.CompStruct.idComp e) =
      stdSimplex.δ (1 : Fin 3) ≫ triangleMap t
    rw [triangleMap_d₂, triangleMap_d₁]
  · change stdSimplex.δ (2 : Fin 3) ≫ triangleMap (Edge.CompStruct.compId e) =
      stdSimplex.δ (2 : Fin 3) ≫ triangleMap t
    rw [triangleMap_d₂, triangleMap_d₂]

private theorem rightInverse_of_firstOuterHornFillers {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) {g : X.Edge y x} (t : Edge.CompStruct e g (Edge.id x))
    (he : fillsFirstOuterHorns (edgeMap e)) : Nonempty (Edge.CompStruct g e (Edge.id y)) := by
  -- The vertices are x, y, x, y. The missing face gives the other inverse triangle.
  let h := inverseHornFace_compatible e t
  let f : (Λ[3, 0] : SSet.{u}) ⟶ X := h.desc
  have hEdge : firstOuterHornInitialEdge 1 ≫ f = edgeMap e := by
    rw [firstOuterHornInitialEdge_three, Category.assoc, h.ι_desc]
    exact triangleMap_d₂ t
  obtain ⟨l, hl⟩ := he 1 f hEdge
  have hface (j : Fin 4) (hj : j ≠ 0) : stdSimplex.δ j ≫ l = inverseHornFace e t j hj := by
    rw [← horn.ι_ι 0 j hj, Category.assoc, hl]
    exact h.ι_desc j hj
  let m := stdSimplex.δ (0 : Fin 4) ≫ l
  have hm (j : Fin 3) : stdSimplex.δ j ≫ m =
      stdSimplex.δ (0 : Fin 3) ≫ inverseHornFace e t j.succ (Fin.succ_ne_zero _) := by
    have hfaceEq : stdSimplex.δ j ≫ stdSimplex.δ (0 : Fin 4) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ j.succ := by
      change stdSimplex.map (SimplexCategory.δ j) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ j.succ)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      exact congrArg stdSimplex.map (SimplexCategory.δ_comp_δ (Fin.zero_le j)).symm
    change stdSimplex.δ j ≫ stdSimplex.δ (0 : Fin 4) ≫ l = _
    rw [← Category.assoc, hfaceEq, Category.assoc, hface]
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ m = edgeMap g :=
    (hm 2).trans (triangleMap_d₀ t)
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ m = edgeMap e :=
    (hm 0).trans (triangleMap_d₀ (Edge.CompStruct.idComp e))
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ m = edgeMap (Edge.id y) :=
    (hm 1).trans (triangleMap_d₀ (Edge.CompStruct.compId e))
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv m) ?_ ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

open SSet.HomotopyCategory (homMk) in
/-- HTT Proposition 1.2.4.3. A map from the standard edge to a quasicategory
represents an equivalence exactly when every first outer horn of dimension
at least two with that initial edge extends across its horn inclusion. -/
theorem isIso_homMk_iff_fillsFirstOuterHorns {C : SSet.{u}} [C.Quasicategory]
    (φ : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv φ))) ↔
      ∀ (n : ℕ) (f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ C),
        firstOuterHornInitialEdge n ≫ f = φ →
          ∃ l : (Δ[0 + n + 2] : SSet.{u}) ⟶ C, (horn (0 + n + 2) 0).ι ≫ l = f := by
  constructor
  · intro h n f hf
    apply exists_firstOuterHornExtension_of_equivalence n f
    rw [hf]
    exact h
  · intro h
    let e := Edge.mk' (SSet.yonedaEquiv φ)
    have hFill : fillsFirstOuterHorns (edgeMap e) := by
      have he : edgeMap e = φ := Equiv.symm_apply_apply _ _
      rw [he]
      exact h
    obtain ⟨g, ⟨t⟩⟩ := leftInverse_of_firstOuterHornFillers e hFill
    obtain ⟨t'⟩ := rightInverse_of_firstOuterHornFillers e t hFill
    exact (isIso_homMk_iff_nonempty_invStruct e).2 ⟨⟨g, t, t'⟩⟩

end

end HigherToposTheory
