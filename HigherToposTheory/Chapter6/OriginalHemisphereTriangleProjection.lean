module

import all HigherToposTheory.Chapter1.EnrichedOrdinalTail
import all HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.OriginalHemisphereJointFaces
import all HigherToposTheory.Chapter6.OriginalHemisphereFirstEdgeCylinder
import all HigherToposTheory.Chapter6.OriginalHemisphereInitialTargetFinal

/-!
# Target restriction triangle projection comparison

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678).
Identifies the projection `targetRestrictionTriangle p q i ≫ ambientSliceChart R.Z ≫ π_Z`
of the canonical 2-simplex in `nerve Z` with the exact slice-chart 2-simplex of
`(strictRestrictionEdge p q i).val ≫ ambientSliceChart R.X`.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section TriangleProjectionComparison

open BifibrantSliceNerve BifibrantSliceMappingComparison KanAmbientComparison KanSliceBaseChange SplitUniverseQuillen

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

set_option quotPrecheck false
set_option hygiene false

local notation "V" => SSet.{u}
local notation "N" => simplicialNerveFunctor.{u+1}
local notation "B" => DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} V)

private theorem stdSimplex_hom_ext_at_zero {X : SSet.{u}} {m : ℕ}
    (f g : X ⟶ (Δ[m] : SSet.{u}))
    (h : ∀ v : X _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  intro d
  induction d with | op d =>
  rcases d with ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro σ
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  have hev (k : X ⟶ (Δ[m] : SSet.{u})) :
      (stdSimplex.objEquiv (k.app (op ⦋n⦌) σ)).toOrderHom j =
      (stdSimplex.objEquiv (k.app (op ⦋0⦌)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ))).toOrderHom 0 := by
    have hnat := ConcreteCategory.congr_hom
      (k.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) σ
    change (stdSimplex.objEquiv (((Δ[m] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op) (k.app (op ⦋n⦌) σ))).toOrderHom 0 = _
    rw [← ConcreteCategory.comp_apply, ← hnat]; rfl
  exact congrArg Fin.val ((hev f).trans
    ((congrArg (fun z => (stdSimplex.objEquiv z).toOrderHom 0) (h _)).trans (hev g).symm))

set_option maxHeartbeats 600000 in
/-- On the `(Δ[1] ⊗ Δ[0]) ⊗ Δ[1]` cylinder, `fatJoinComparison Δ[1] Δ[0]`
composed with `(simplicialJoinStdIso 1 0).hom` is literally
`(fst Δ[1] Δ[0] ▷ Δ[1]) ≫ edgeTriangleMap`. -/
theorem fatJoinCylinder_comparison_deltaOne :
    fatJoinCylinder (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      fatJoinComparison (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (simplicialJoinStdIso 1 0).hom =
    (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫ edgeTriangleMap.{u} := by
  rw [fatJoinCylinder_comparison_assoc]
  let X : SSet.{u} := ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ⊗ (Δ[1] : SSet.{u})
  let LHS : X ⟶ (Δ[2] : SSet.{u}) :=
    fatJoinCylinderComparison (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ (simplicialJoinStdIso 1 0).hom
  let RHS : X ⟶ (Δ[2] : SSet.{u}) :=
    (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫ edgeTriangleMap.{u}
  change LHS = RHS
  have hι₀ : (SSet.ι₀ : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ⟶ _) ≫ LHS =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ stdSimplex.δ (2 : Fin 3) := by
    dsimp only [LHS]
    rw [← Category.assoc, ι₀_fatJoinCylinderComparison, Category.assoc,
      simplicialJoinStdIso_inl]
    congr 1; simp only [CosimplicialObject.δ]; congr 1; decide
  have hι₁ : (SSet.ι₁ : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ⟶ _) ≫ LHS =
      snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
    dsimp only [LHS]
    rw [← Category.assoc, ι₁_fatJoinCylinderComparison, Category.assoc,
      simplicialJoinStdIso_inr]
    congr 1; apply congrArg stdSimplex.map; decide
  have heT (a b : Fin 2) :
      (stdSimplex.objEquiv.{u} (edgeTriangleMap.{u}.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.{u}.symm a, stdSimplex.obj₀Equiv.{u}.symm b))).toOrderHom 0 =
      if b = 1 then (2 : Fin 3) else if a = 1 then 1 else 0 := by
    change (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm _)).toOrderHom 0 = _
    rw [Equiv.apply_symm_apply]
    change (if (stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm b)).toOrderHom 0 = 1 then (2 : Fin 3)
      else if (stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm a)).toOrderHom 0 = 1 then 1 else 0) = _
    fin_cases a <;> fin_cases b <;> rfl
  refine stdSimplex_hom_ext_at_zero LHS RHS ?_
  rintro ⟨⟨x, y⟩, t⟩
  obtain ⟨ix, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨iy, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  obtain ⟨it, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases iy
  fin_cases it
  · have hl := congrArg (fun f : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ⟶ (Δ[2] : SSet.{u}) =>
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm ix, stdSimplex.obj₀Equiv.symm (0 : Fin 1))) hι₀
    refine hl.trans ?_
    apply stdSimplex.objEquiv.injective; ext j; fin_cases j
    apply congrArg Fin.val
    change (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        ((stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm ix)).toOrderHom 0) =
      (stdSimplex.objEquiv.{u} (edgeTriangleMap.{u}.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.{u}.symm ix, stdSimplex.obj₀Equiv.{u}.symm 0))).toOrderHom 0
    rw [heT ix 0]
    fin_cases ix <;> rfl
  · have hl := congrArg (fun f : ((Δ[1] : SSet.{u}) ⊗ Δ[0]) ⟶ (Δ[2] : SSet.{u}) =>
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm ix, stdSimplex.obj₀Equiv.symm (0 : Fin 1))) hι₁
    refine hl.trans ?_
    apply stdSimplex.objEquiv.injective; ext j; fin_cases j
    apply congrArg Fin.val
    change (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).toOrderHom
        ((stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1))).toOrderHom 0) =
      (stdSimplex.objEquiv.{u} (edgeTriangleMap.{u}.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.{u}.symm ix, stdSimplex.obj₀Equiv.{u}.symm 1))).toOrderHom 0
    rw [heT ix 1]
    simp only [↓reduceIte]
    rfl

private theorem enrichedFunctor_congr_map {D C : SmallSimplicialCategory.{u}}
    {F G : D ⟶ C} (h : F = G) (x y : D) :
    F.map x y ≫ eqToHom (congrArg₂ (fun p q : C => p ⟶[SSet.{u}] q)
      (congrArg (fun K : D ⟶ C => K.obj x) h) (congrArg (fun K : D ⟶ C => K.obj y) h)) =
    G.map x y := by
  subst h; simp

private theorem fin_path_subsingleton {n : ℕ} {a b : Fin (n + 1)} (hab : b.val ≤ a.val + 1) :
    Subsingleton (SimplicialThickening.Path (ULift.up.{u} a) (ULift.up.{u} b)) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun k h h' ↦ by
    change a.val < k.down.val at h
    change k.down.val < b.val at h'
    omega

private theorem simplicialThickening_pathVertex_isIso {J : Type u} [LinearOrder J]
    {i j : SimplicialThickening J} (h : i.as ≤ j.as)
    [Subsingleton (SimplicialThickening.Path i.as j.as)] :
    IsIso (SimplicialThickening.pathVertex h) :=
  ⟨⟨CartesianMonoidalCategory.isTerminalTensorUnit.from _,
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _,
    SimplicialThickening.hom_ext_of_subsingleton _ _⟩⟩

set_option maxHeartbeats 1200000 in
/-- In any small simplicial category `C`, the 2-simplex of
`coherentCompositionPrism` on two 0-simplices `eHomEquiv u`, `eHomEquiv v`
coincides on the nose with `appendEnrichedOrdinalArrow` applied to the edge
of `u` and the arrow `v`. -/
theorem coherentCompositionTriangle_eq_appendEnrichedOrdinalArrow
    {C : SmallSimplicialCategory.{u}} {a b c : C}
    (u : ForgetEnrichment.of SSet.{u} a ⟶ ForgetEnrichment.of SSet.{u} b)
    (v : ForgetEnrichment.of SSet.{u} b ⟶ ForgetEnrichment.of SSet.{u} c) :
    let G : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ C :=
      SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := C) (eHomEquiv SSet.{u} u)).val
    have hG₁ : G.obj (enrichedOrdinalLast 1) = b := by
      have ht := (coherentNerveEdgeOfPoint (C := C) (eHomEquiv SSet.{u} u)).property.2
      rw [coherentNerveEdge_target] at ht
      exact ht
    lift (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}))
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}))) (𝟙 (Δ[2] : SSet.{u})) ≫
      coherentCompositionPrism (C := C) (a := a) (b := b) (c := c)
        (SSet.const (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} u)))
        (SSet.const (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} v))) =
    SSet.yonedaEquiv.symm (show (simplicialNerveFunctor.obj C) _⦋2⦌ from
      appendEnrichedOrdinalArrow G
        (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hG₁) ≫ v)) := by
  intro G hG₁
  let eu : CoherentNerveEdge a b := coherentNerveEdgeOfPoint (C := C) (eHomEquiv SSet.{u} u)
  let ev : CoherentNerveEdge b c := coherentNerveEdgeOfPoint (C := C) (eHomEquiv SSet.{u} v)
  let f₀ : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b) :=
    SSet.const (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} u))
  let g₀ : (Δ[0] : SSet.{u}) ⟶ (b ⟶[SSet.{u}] c) :=
    SSet.const (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} v))
  have hf₀_eq : f₀ = SSet.const (coherentNerveEdgeEquiv a b eu) := by
    dsimp only [f₀, eu, coherentNerveEdgeOfPoint]
    rw [Equiv.apply_symm_apply]
  have hg₀_eq : g₀ = SSet.const (coherentNerveEdgeEquiv b c ev) := by
    dsimp only [g₀, ev, coherentNerveEdgeOfPoint]
    rw [Equiv.apply_symm_apply]
  let sPt : (Δ[2] : SSet.{u}) ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[0]) ⊗ Δ[2] :=
    lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
      (𝟙 (Δ[2] : SSet.{u}))
  let L_sim : (Δ[2] : SSet.{u}) ⟶ (simplicialNerveFunctor.obj C) :=
    sPt ≫ coherentCompositionPrism f₀ g₀
  let R_fun : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ C :=
    appendEnrichedOrdinalArrow G (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hG₁) ≫ v)
  let L_fun : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ C := SSet.yonedaEquiv L_sim
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change L_fun = R_fun
  -- Step 1: Compare `δ 2` (`0 → 1`) and `δ 0` (`1 → 2`) of both 2-simplices!
  have hL_d2 : stdSimplex.δ (2 : Fin 3) ≫ L_sim = eu.val := by
    dsimp only [L_sim, sPt]
    have hcomm : stdSimplex.δ (2 : Fin 3) ≫
        lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
          (𝟙 (Δ[2] : SSet.{u})) =
        lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
          (𝟙 (Δ[1] : SSet.{u})) ≫
        (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, hcomm, Category.assoc, coherentCompositionPrism_first,
      ← Category.assoc]
    have h1 : lift (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) (𝟙 (Δ[1] : SSet.{u})) ≫
        ((fst (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f₀) ▷ (Δ[1] : SSet.{u})) =
        cylinderPoint (SSet.const (coherentNerveEdgeEquiv a b eu)) := by
      rw [hf₀_eq]
      apply CartesianMonoidalCategory.hom_ext <;> simp [cylinderPoint, SSet.comp_const]
    rw [h1]
    exact cylinderPoint_edge eu
  have hL_d0 : stdSimplex.δ (0 : Fin 3) ≫ L_sim = ev.val := by
    dsimp only [L_sim, sPt]
    have hcomm : stdSimplex.δ (0 : Fin 3) ≫
        lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
          (𝟙 (Δ[2] : SSet.{u})) =
        lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
          (𝟙 (Δ[1] : SSet.{u})) ≫
        (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, hcomm, Category.assoc, coherentCompositionPrism_second,
      ← Category.assoc]
    have h1 : lift (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) (𝟙 (Δ[1] : SSet.{u})) ≫
        ((snd (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ g₀) ▷ (Δ[1] : SSet.{u})) =
        cylinderPoint (SSet.const (coherentNerveEdgeEquiv b c ev)) := by
      rw [hg₀_eq]
      apply CartesianMonoidalCategory.hom_ext <;> simp [cylinderPoint, SSet.comp_const]
    rw [h1]
    exact cylinderPoint_edge ev
  have hface_L : cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3)) ≫ L_fun = G := by
    have h := congrArg SSet.yonedaEquiv hL_d2
    rw [stdSimplex.yonedaEquiv_δ_comp] at h
    exact h
  have hface_R : cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3)) ≫ R_fun = G := by
    have hδ : SimplexCategory.δ (2 : Fin 3) = enrichedOrdinalTailFace 1 := by decide
    rw [hδ]
    exact appendEnrichedOrdinalArrow_face G _
  have hlast_L : cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3)) ≫ L_fun =
      SSet.yonedaEquiv ev.val := by
    have h := congrArg SSet.yonedaEquiv hL_d0
    rw [stdSimplex.yonedaEquiv_δ_comp] at h
    exact h
  -- Step 2: Objects agree for all `x : cosimplicialThickening.obj ⦋2⦌`
  let p0 : cosimplicialThickening.{u}.obj ⦋2⦌ := SimplicialThickening.mk (ULift.up (0 : Fin 3))
  let p1 : cosimplicialThickening.{u}.obj ⦋2⦌ := SimplicialThickening.mk (ULift.up (1 : Fin 3))
  let p2 : cosimplicialThickening.{u}.obj ⦋2⦌ := enrichedOrdinalLast.{u} 2
  let q0 : cosimplicialThickening.{u}.obj ⦋1⦌ := SimplicialThickening.mk (ULift.up (0 : Fin 2))
  let q1 : cosimplicialThickening.{u}.obj ⦋1⦌ := SimplicialThickening.mk (ULift.up (1 : Fin 2))
  have hd2_0 : (cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q0 = p0 := by
    apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
  have hd2_1 : (cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q1 = p1 := by
    apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
  have hd0_0 : (cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).obj q0 = p1 := by
    apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
  have hd0_1 : (cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).obj q1 = p2 := by
    apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
  have hObj : ∀ x : cosimplicialThickening.{u}.obj ⦋2⦌, L_fun.obj x = R_fun.obj x := by
    rintro ⟨⟨k⟩⟩
    fin_cases k
    · have h0 := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ C => F.obj q0)
        (hface_L.trans hface_R.symm)
      change L_fun.obj ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q0) =
        R_fun.obj ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q0) at h0
      rw [hd2_0] at h0; exact h0
    · have h1 := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ C => F.obj q1)
        (hface_L.trans hface_R.symm)
      change L_fun.obj ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q1) =
        R_fun.obj ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q1) at h1
      rw [hd2_1] at h1; exact h1
    · have h2L := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ C => F.obj q1) hlast_L
      have hc : (SSet.yonedaEquiv ev.val).obj q1 = c := by
        have ht := ev.property.2
        rw [coherentNerveEdge_target] at ht
        exact ht
      have h2R : R_fun.obj p2 = c := appendEnrichedOrdinalArrow_last G _
      change L_fun.obj p2 = R_fun.obj p2
      rw [← hd0_1]
      exact (h2L.trans hc).trans h2R.symm
  -- Precompute `hm01` and `hm12` once to reuse in `(0, 1)`, `(1, 2)`, and `(0, 2)`!
  have hm01 : L_fun.map p0 p1 ≫ eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y)
      (hObj p0) (hObj p1)) = R_fun.map p0 p1 := by
    let : Subsingleton (SimplicialThickening.Path p0.as p1.as) :=
      fin_path_subsingleton (by decide)
    let : IsIso (SimplicialThickening.pathVertex (by decide : p0.as ≤ p1.as)) :=
      simplicialThickening_pathVertex_isIso (by decide : p0.as ≤ p1.as)
    apply (cancel_epi (SimplicialThickening.pathVertex (by decide : p0.as ≤ p1.as))).1
    have hm := enrichedFunctor_congr_map (hface_L.trans hface_R.symm) q0 q1
    have hpath : SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫
        (cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).map q0 q1 ≫
        eqToHom (by rw [hd2_0, hd2_1]) =
        SimplicialThickening.pathVertex (by decide : p0.as ≤ p1.as) :=
      SimplicialThickening.hom_ext_of_subsingleton _ _
    have h1 := congrArg (SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫ ·) hm
    have haux {D : SmallSimplicialCategory.{u}} (F : D ⟶ C) {x₁ x₂ y₁ y₂ : D}
        (hx : x₁ = x₂) (hy : y₁ = y₂) :
        eqToHom (by rw [hx, hy]) ≫ F.map x₂ y₂ =
          F.map x₁ y₁ ≫ eqToHom (by rw [hx, hy]) := by subst hx hy; simp
    rw [← hpath, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      reassoc_of% (haux L_fun hd2_0 hd2_1), haux R_fun hd2_0 hd2_1]
    change SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫
        (cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).map q0 q1 ≫
        L_fun.map ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q0)
          ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q1) ≫ eqToHom _ =
      SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫
        (cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).map q0 q1 ≫
        R_fun.map ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q0)
          ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj q1) at h1
    have h1' := congrArg (· ≫ eqToHom (by rw [hd2_0, hd2_1])) h1
    simpa [Category.assoc, eqToHom_trans] using h1'
  have hm12 : L_fun.map p1 p2 ≫ eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y)
      (hObj p1) (hObj p2)) = R_fun.map p1 p2 := by
    let : Subsingleton (SimplicialThickening.Path p1.as p2.as) :=
      fin_path_subsingleton (by decide)
    let : IsIso (SimplicialThickening.pathVertex (by decide : p1.as ≤ p2.as)) :=
      simplicialThickening_pathVertex_isIso (by decide : p1.as ≤ p2.as)
    have h12R := appendEnrichedOrdinalArrow_last_edge G
      (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hG₁) ≫ v)
    have h1L : L_fun.obj p1 = b := by
      have := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ C => F.obj q1) hface_L
      rw [← hd2_1]; exact this.trans hG₁
    have h2L : L_fun.obj p2 = c := (hObj p2).trans (appendEnrichedOrdinalArrow_last G _)
    have h12L : SimplicialThickening.pathVertex (by decide : p1.as ≤ p2.as) ≫
        L_fun.map p1 p2 ≫ eqToHom (by rw [h1L, h2L]; rfl) = eHomEquiv SSet.{u} v := by
      have hm := enrichedFunctor_congr_map hlast_L q0 q1
      have hs : (SSet.yonedaEquiv ev.val).obj q0 = b := by
        have h := ev.property.1; rw [coherentNerveEdge_source] at h; exact h
      have ht : (SSet.yonedaEquiv ev.val).obj q1 = c := by
        have h := ev.property.2; rw [coherentNerveEdge_target] at h; exact h
      have hpt : SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫
          (SSet.yonedaEquiv ev.val).map q0 q1 ≫
          eqToHom (by rw [hs, ht]; rfl) = eHomEquiv SSet.{u} v := by
        have hcv := (coherentNerveEdgeEquiv (C := C) b c).apply_symm_apply
          (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} v))
        rw [coherentNerveEdgeEquiv_apply] at hcv
        have h' := congrArg (SSet.unitHomEquiv _).symm hcv
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
        simpa [ev, coherentNerveEdgeOfPoint,
          LeanFormalizations.Quasicategories.RightMappingComparison.homMap,
          coherentIntervalPathIso_hom] using h'
      have hpath : SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫
          (cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).map q0 q1 ≫
          eqToHom (by rw [hd0_0, hd0_1]) =
          SimplicialThickening.pathVertex (by decide : p1.as ≤ p2.as) :=
        SimplicialThickening.hom_ext_of_subsingleton _ _
      have haux {D : SmallSimplicialCategory.{u}} (F : D ⟶ C) {x₁ x₂ y₁ y₂ : D}
          (hx : x₁ = x₂) (hy : y₁ = y₂) :
          eqToHom (by rw [hx, hy]) ≫ F.map x₂ y₂ =
            F.map x₁ y₁ ≫ eqToHom (by rw [hx, hy]) := by subst hx hy; simp
      rw [← hpath, Category.assoc, Category.assoc, reassoc_of% (haux L_fun hd0_0 hd0_1)]
      have h' := congrArg (SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫ · ≫
        eqToHom (by rw [hs, ht])) hm
      change SimplicialThickening.pathVertex (by decide : q0.as ≤ q1.as) ≫
          (cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).map q0 q1 ≫
          L_fun.map ((cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).obj q0)
            ((cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).obj q1) ≫
          eqToHom _ ≫ eqToHom _ = _ at h'
      simpa [Category.assoc, eqToHom_trans, hpt] using h'
    have hp1_eq : p1 = enrichedOrdinalPenultimate.{u} 1 := by
      apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
    have h1R : R_fun.obj p1 = b := (hObj p1).symm.trans h1L
    have h2R : R_fun.obj p2 = c := appendEnrichedOrdinalArrow_last G _
    have h12R' : SimplicialThickening.pathVertex (by decide : p1.as ≤ p2.as) ≫
        R_fun.map p1 p2 ≫ eqToHom (by rw [h1R, h2R]; rfl) = eHomEquiv SSet.{u} v := by
      have haux {D : SmallSimplicialCategory.{u}} (F : D ⟶ C) {x₁ x₂ y : D} (hx : x₁ = x₂) :
          eqToHom (by rw [hx]) ≫ F.map x₂ y = F.map x₁ y ≫ eqToHom (by rw [hx]) := by
        subst hx; simp
      have hpath : SimplicialThickening.pathVertex (enrichedOrdinalPenultimate_le_last.{u} 1) ≫
          eqToHom (by rw [hp1_eq]) = SimplicialThickening.pathVertex (by decide : p1.as ≤ p2.as) :=
        SimplicialThickening.hom_ext_of_subsingleton _ _
      rw [← hpath, Category.assoc, reassoc_of% (haux R_fun hp1_eq.symm)]
      have h' := congrArg (· ≫ eqToHom (by
        change (G.obj (enrichedOrdinalLast 1) ⟶[SSet.{u}] c) = (b ⟶[SSet.{u}] c)
        rw [hG₁])) h12R
      simp only [Category.assoc, eqToHom_trans] at h'
      have aux {x y : C} (h : x = y)
          (w : ForgetEnrichment.of SSet.{u} y ⟶ ForgetEnrichment.of SSet.{u} c) :
          eHomEquiv SSet.{u} (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) h) ≫ w) ≫
            eqToHom (by rw [h]) = eHomEquiv SSet.{u} w := by subst h; simp
      rw [aux hG₁ v] at h'
      simpa [R_fun, Category.assoc, eqToHom_trans] using h'
    apply (cancel_epi (SimplicialThickening.pathVertex (by decide : p1.as ≤ p2.as))).1
    apply (cancel_mono (eqToHom (by rw [h1R, h2R]))).1
    simpa [Category.assoc, eqToHom_trans] using h12L.trans h12R'.symm
  -- Step 3: Extensionality on `Hom(x, y)` for all `x, y : Fin 3`
  apply EnrichedFunctor.ext SSet.{u} hObj
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  by_cases hij : j < i
  · exact (simplicialThickening_isInitial_of_lt (SimplicialThickening.mk (ULift.up.{u} i))
      (SimplicialThickening.mk (ULift.up.{u} j)) hij).hom_ext _ _
  · by_cases heq : i = j
    · subst heq
      let : IsIso (eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} i) :
          cosimplicialThickening.{u}.obj ⦋2⦌)) :=
        SimplicialThickening.isIso_eId _
      apply (cancel_epi (eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} i) :
          cosimplicialThickening.{u}.obj ⦋2⦌))).1
      have hL_id := L_fun.map_id (SimplicialThickening.mk (ULift.up.{u} i))
      have hR_id := R_fun.map_id (SimplicialThickening.mk (ULift.up.{u} i))
      have aux {x y : C} (h : x = y) :
          eId SSet.{u} x ≫ eqToHom (congrArg₂ (fun p q : C => p ⟶[SSet.{u}] q) h h) =
            eId SSet.{u} y := by subst h; simp
      rw [reassoc_of% hL_id, hR_id, aux (hObj _)]
    · -- Now `i < j` in `Fin 3`: the 3 cases `(0, 1)`, `(0, 2)`, `(1, 2)`
      fin_cases i <;> fin_cases j <;> try (exfalso; revert hij heq; decide)
      · exact hm01
      · -- Case `(0, 2)`: BOTH `L_fun.map p0 p2` and `R_fun.map p0 p2` are constant (factor through `𝟙_ SSet`),
        -- and agree after precomposition with `eComp p0 p1 p2` because `hm01` and `hm12` hold!
        have hL_const : ∃ wL : 𝟙_ SSet.{u} ⟶ (L_fun.obj p0 ⟶[SSet.{u}] L_fun.obj p2),
            L_fun.map p0 p2 = CartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫ wL := by
          let E₀ := EnrichedCompositionTriangle.evaluate f₀ g₀
          let K : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ EnrichedCompositionTriangle.obj
              (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) :=
            SSet.yonedaEquiv (sPt ≫ liftedTriangle (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
          have hL_eq : L_fun = K ≫ E₀ := by
            change SSet.yonedaEquiv (sPt ≫ liftedTriangle _ _ ≫ (simplicialNerveFunctor.map E₀)) = _
            rw [← Category.assoc, SSet.yonedaEquiv_comp]
            rfl
          have hterm : IsTerminal (K.obj p0 ⟶[SSet.{u}] K.obj p2) := by
            have hk0 : K.obj p0 = EnrichedCompositionTriangle.Label.first := by
              have hv : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ sPt ≫
                  liftedTriangle (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) =
                  SSet.const ((coherentNerveVertexEquiv _).symm EnrichedCompositionTriangle.Label.first) := by
                have hcomm : stdSimplex.δ (2 : Fin 3) ≫ sPt =
                    lift (lift (SSet.stdSimplex.isTerminalObj₀.from _)
                        (SSet.stdSimplex.isTerminalObj₀.from _)) (𝟙 (Δ[1] : SSet.{u})) ≫
                      (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ◁ stdSimplex.δ (2 : Fin 3)) := by
                  dsimp only [sPt]
                  apply CartesianMonoidalCategory.hom_ext
                  · apply CartesianMonoidalCategory.hom_ext <;>
                      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
                  · simp
                rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), hcomm, Category.assoc,
                  liftedTriangle_edge₀₁, ← Category.assoc, ← Category.assoc]
                have h1 : (stdSimplex.δ (1 : Fin 2) ≫
                    lift (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
                        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})))
                      (𝟙 (Δ[1] : SSet.{u}))) ≫
                    (edgeParam₀₁ (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ▷ Δ[1]) =
                    (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
                      (CartesianMonoidalCategory.isTerminalTensorUnit.from _)) ≫ SSet.ι₀ := by
                  dsimp only [edgeParam₀₁]
                  apply CartesianMonoidalCategory.hom_ext
                  · apply CartesianMonoidalCategory.hom_ext
                    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
                    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
                  · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
                rw [h1, Category.assoc]
                exact (congrArg _ (@coherentHomCylinder_zero
                  (EnrichedCompositionTriangle.obj (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
                  EnrichedCompositionTriangle.Label.first EnrichedCompositionTriangle.Label.middle)).trans
                  (SSet.comp_const _ _)
              have hkv := congrArg SSet.yonedaEquiv hv
              rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hkv
              have hobj := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ _ =>
                F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) hkv
              have h0eq : (cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj
                  ((cosimplicialThickening.{u}.map (SimplexCategory.δ (1 : Fin 2))).obj
                    (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) = p0 := by
                apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
              have hrhs : (SSet.yonedaEquiv (SSet.const ((coherentNerveVertexEquiv
                  (EnrichedCompositionTriangle.obj (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))).symm
                  EnrichedCompositionTriangle.Label.first))).obj
                  (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
                  EnrichedCompositionTriangle.Label.first := by
                rw [SSet.yonedaEquiv_const, ← coherentNerveVertexEquiv_eval,
                  Equiv.apply_symm_apply]
              change K.obj ((cosimplicialThickening.{u}.map (SimplexCategory.δ (2 : Fin 3))).obj
                ((cosimplicialThickening.{u}.map (SimplexCategory.δ (1 : Fin 2))).obj
                  (SimplicialThickening.mk (ULift.up (0 : Fin 1))))) = _ at hobj
              rw [h0eq, hrhs] at hobj
              exact hobj
            have hk2 : K.obj p2 = EnrichedCompositionTriangle.Label.last := by
              have hv : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ sPt ≫
                  liftedTriangle (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) =
                  SSet.const ((coherentNerveVertexEquiv _).symm EnrichedCompositionTriangle.Label.last) := by
                have hcomm : stdSimplex.δ (0 : Fin 3) ≫ sPt =
                    lift (lift (SSet.stdSimplex.isTerminalObj₀.from _)
                        (SSet.stdSimplex.isTerminalObj₀.from _)) (𝟙 (Δ[1] : SSet.{u})) ≫
                      (((Δ[0] : SSet.{u}) ⊗ Δ[0]) ◁ stdSimplex.δ (0 : Fin 3)) := by
                  dsimp only [sPt]
                  apply CartesianMonoidalCategory.hom_ext
                  · apply CartesianMonoidalCategory.hom_ext <;>
                      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
                  · simp
                rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), hcomm, Category.assoc,
                  liftedTriangle_edge₁₂, ← Category.assoc, ← Category.assoc]
                have h1 : (stdSimplex.δ (0 : Fin 2) ≫
                    lift (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
                        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})))
                      (𝟙 (Δ[1] : SSet.{u}))) ≫
                    (edgeParam₁₂ (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ▷ Δ[1]) =
                    (lift (CartesianMonoidalCategory.isTerminalTensorUnit.from _)
                      (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))) ≫ SSet.ι₁ := by
                  dsimp only [edgeParam₁₂]
                  apply CartesianMonoidalCategory.hom_ext
                  · apply CartesianMonoidalCategory.hom_ext
                    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
                    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
                  · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
                rw [h1, Category.assoc]
                exact (congrArg _ (@coherentHomCylinder_one
                  (EnrichedCompositionTriangle.obj (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))
                  EnrichedCompositionTriangle.Label.middle EnrichedCompositionTriangle.Label.last)).trans
                  (SSet.comp_const _ _)
              have hkv := congrArg SSet.yonedaEquiv hv
              rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hkv
              have hobj := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋0⦌ ⟶ _ =>
                F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) hkv
              have h2eq : (cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).obj
                  ((cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 2))).obj
                    (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) = p2 := by
                apply congrArg (fun k : Fin 3 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
              have hrhs : (SSet.yonedaEquiv (SSet.const ((coherentNerveVertexEquiv
                  (EnrichedCompositionTriangle.obj (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))).symm
                  EnrichedCompositionTriangle.Label.last))).obj
                  (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
                  EnrichedCompositionTriangle.Label.last := by
                rw [SSet.yonedaEquiv_const, ← coherentNerveVertexEquiv_eval,
                  Equiv.apply_symm_apply]
              change K.obj ((cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 3))).obj
                ((cosimplicialThickening.{u}.map (SimplexCategory.δ (0 : Fin 2))).obj
                  (SimplicialThickening.mk (ULift.up (0 : Fin 1))))) = _ at hobj
              rw [h2eq, hrhs] at hobj
              exact hobj
            rw [hk0, hk2]
            change IsTerminal ((Δ[0] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}))
            exact IsTerminal.ofUniqueHom (fun X => lift (SSet.stdSimplex.isTerminalObj₀.from X)
              (SSet.stdSimplex.isTerminalObj₀.from X)) (fun X m => by
                apply CartesianMonoidalCategory.hom_ext <;>
                  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          have hfactor : K.map p0 p2 =
              CartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫ hterm.from (𝟙_ SSet.{u}) :=
            hterm.hom_ext _ _
          have hmap := enrichedFunctor_congr_map hL_eq.symm p0 p2
          refine ⟨hterm.from (𝟙_ SSet.{u}) ≫ E₀.map (K.obj p0) (K.obj p2) ≫
            eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y)
              (congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ C => F.obj p0) hL_eq.symm)
              (congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ C => F.obj p2) hL_eq.symm)), ?_⟩
          rw [← hmap]
          change (K.map p0 p2 ≫ E₀.map (K.obj p0) (K.obj p2)) ≫ _ = _
          rw [hfactor, Category.assoc, Category.assoc]
        -- Show `R_fun.map p0 p2` factors through `𝟙_ SSet`
        have hR_const : ∃ wR : 𝟙_ SSet.{u} ⟶ (R_fun.obj p0 ⟶[SSet.{u}] R_fun.obj p2),
            R_fun.map p0 p2 = CartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫ wR := by
          have hp0_ne : p0 ≠ enrichedOrdinalLast 2 := by
            intro h; have := congrArg (fun t : SimplicialThickening (ULift.{u} (Fin 3)) => t.as.down) h
            exact absurd this (by decide)
          have hmR := appendEnrichedOrdinalArrow_map_last G
            (eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hG₁) ≫ v) hp0_ne
          let Rc := cosimplicialThickening.{u}.map (enrichedOrdinalTailCollapse 1)
          have hRc0 : Rc.obj p0 = SimplicialThickening.mk (ULift.up (0 : Fin 2)) := by
            apply congrArg (fun k : Fin 2 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
          have hRc2 : Rc.obj p2 = SimplicialThickening.mk (ULift.up (1 : Fin 2)) := by
            apply congrArg (fun k : Fin 2 ↦ SimplicialThickening.mk (ULift.up.{u} k)); decide
          let : Subsingleton (SimplicialThickening.Path (Rc.obj p0).as (Rc.obj p2).as) := by
            rw [hRc0, hRc2]; exact fin_path_subsingleton (by decide)
          have hle : (Rc.obj p0).as ≤ (Rc.obj p2).as := by
            rw [hRc0, hRc2]; decide
          let pt := SimplicialThickening.pathVertex hle
          have hterm : IsTerminal (Rc.obj p0 ⟶[SSet.{u}] Rc.obj p2) :=
            IsTerminal.ofUniqueHom
              (fun X => CartesianMonoidalCategory.isTerminalTensorUnit.from X ≫ pt)
              (fun X m => SimplicialThickening.hom_ext_of_subsingleton _ _)
          have heq_obj : (ForgetEnrichment.of SSet.{u} (G.obj (Rc.obj p0)) ⟶[SSet.{u}]
              ForgetEnrichment.of SSet.{u} c) = (R_fun.obj p0 ⟶[SSet.{u}] R_fun.obj p2) := by
            dsimp only [R_fun]
            rw [appendEnrichedOrdinalArrow_obj_of_ne_last G _ hp0_ne,
              appendEnrichedOrdinalArrow_last G _]
            rfl
          have hR_map : R_fun.map p0 p2 =
              Rc.map p0 p2 ≫ G.map (Rc.obj p0) (Rc.obj p2) ≫
                eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (G.obj (Rc.obj p0)))
                  (eqToHom (congrArg (fun j ↦ ForgetEnrichment.of SSet.{u} (G.obj j))
                    (enrichedOrdinalTailCollapse_obj_last 1)) ≫
                    eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hG₁) ≫ v) ≫
                eqToHom heq_obj := by
            have h' := congrArg (· ≫ eqToHom heq_obj) hmR
            simpa [R_fun, Rc, Category.assoc] using h'
          refine ⟨hterm.from (𝟙_ SSet.{u}) ≫ G.map (Rc.obj p0) (Rc.obj p2) ≫
            eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (G.obj (Rc.obj p0)))
              (eqToHom (congrArg (fun j ↦ ForgetEnrichment.of SSet.{u} (G.obj j))
                (enrichedOrdinalTailCollapse_obj_last 1)) ≫
                eqToHom (congrArg (ForgetEnrichment.of SSet.{u}) hG₁) ≫ v) ≫
            eqToHom heq_obj, ?_⟩
          rw [hR_map, show Rc.map p0 p2 =
            CartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫ hterm.from (𝟙_ SSet.{u}) from
            hterm.hom_ext _ _, Category.assoc]
        -- Now prove `wL ≫ eqToHom = wR` by evaluating on the composite `0 → 1 → 2`!
        obtain ⟨wL, hwL⟩ := hL_const
        obtain ⟨wR, hwR⟩ := hR_const
        let pt01 : 𝟙_ SSet.{u} ⟶ (p0 ⟶[SSet.{u}] p1) :=
          SimplicialThickening.pathVertex (by decide : (0 : Fin 3) ≤ 1)
        let pt12 : 𝟙_ SSet.{u} ⟶ (p1 ⟶[SSet.{u}] p2) :=
          SimplicialThickening.pathVertex (by decide : (1 : Fin 3) ≤ 2)
        let pt02 : 𝟙_ SSet.{u} ⟶ (p0 ⟶[SSet.{u}] p2) :=
          (λ_ (𝟙_ SSet.{u})).inv ≫ (pt01 ⊗ₘ pt12) ≫ eComp SSet.{u} p0 p1 p2
        have hcomp_eq : pt02 ≫ L_fun.map p0 p2 ≫
            eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y) (hObj p0) (hObj p2)) =
            pt02 ≫ R_fun.map p0 p2 := by
          dsimp only [pt02]
          simp only [Category.assoc]
          rw [L_fun.map_comp_assoc, R_fun.map_comp]
          have hnat {a₁ b₁ c₁ a₂ b₂ c₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
              eComp SSet.{u} a₁ b₁ c₁ ≫
                eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y) ha hc) =
              (eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y) ha hb) ⊗ₘ
                eqToHom (congrArg₂ (fun x y : C => x ⟶[SSet.{u}] y) hb hc)) ≫
                eComp SSet.{u} a₂ b₂ c₂ := by subst ha hb hc; simp
          rw [hnat (hObj p0) (hObj p1) (hObj p2),
            ← Category.assoc (L_fun.map p0 p1 ⊗ₘ L_fun.map p1 p2),
            tensorHom_comp_tensorHom, hm01, hm12]
        change L_fun.map p0 p2 ≫ eqToHom _ = R_fun.map p0 p2
        rw [hwL, hwR] at hcomp_eq ⊢
        have hpt_id : pt02 ≫ CartesianMonoidalCategory.isTerminalTensorUnit.from _ =
            𝟙 (𝟙_ SSet.{u}) := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
        simp only [← Category.assoc] at hcomp_eq
        rw [hpt_id, Category.id_comp, Category.id_comp] at hcomp_eq
        rw [Category.assoc, hcomp_eq]
      · exact hm12

private theorem lift_strictSliceNerveEdge_to_comparison {z : B} {a b : B}
    (fa : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} z)
    (fb : ForgetEnrichment.of SSet.{u+1} b ⟶ ForgetEnrichment.of SSet.{u+1} z)
    (m : ForgetEnrichment.of SSet.{u+1} a ⟶ ForgetEnrichment.of SSet.{u+1} b)
    (hm : m ≫ fb = fa)
    [Fibration (modelMap fa)] [Fibration (modelMap fb)] :
    let hz := modelObject_bifibrant z
    let A : comparisonSource V (modelObject z) hz := ofFibration fa (includedFibration fa)
    let U : comparisonSource V (modelObject z) hz := ofFibration fb (includedFibration fb)
    let r : (fibrationObject (modelMap fa)).val ⟶ (fibrationObject (modelMap fb)).val :=
      Over.homMk (modelMap m) (by
        change modelMap m ≫ modelMap fb = modelMap fa
        rw [← hm]; simp only [modelMap, Functor.map_comp])
    (strictSliceNerveEdge r).val ≫ (N).map (kanSliceChartIso hz).inv =
      (coherentNerveEdgeOfPoint (C := comparisonSource V (modelObject z) hz)
        (pointOfTriangle A.property U.property m hm)).val := by
  intro hz A U r
  let v := pointOfTriangle A.property U.property m hm
  let c := (N).mapIso (kanSliceChartIso hz)
  have hpt : v ≫ (strictSliceChart hz).map A U =
      liftPointEquiv.{u,u+1} _ (strictOverPoint r) := by
    apply (cancel_mono (liftedMappingIso A U).hom).1
    change (v ≫ (liftedMappingIso A U).inv) ≫ (liftedMappingIso A U).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [liftPointEquiv_apply, liftedMappingIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Category.assoc]
    rw [← Functor.map_comp_assoc]
    have hpoint : strictOverPoint r ≫ (mappingIso (originalArrow A) (originalArrow U)).inv =
        (EnrichedOver.Fibers.ofHasPullbacks V (modelObject z)).point r := by
      apply (cancel_mono (mappingIso (originalArrow A) (originalArrow U)).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (strictMapping_point r).symm
    rw [hpoint]
    apply (IsPullback.of_hasPullback
      (eHomWhiskerLeft SSet.{u+1} A.val.left U.val.hom) (eHomEquiv SSet.{u+1} A.val.hom)).hom_ext
    · change v ≫ (BifibrantSliceNerve.projection _).map A U =
        _ ≫ (BifibrantSliceNerve.projection _).map A U
      simp only [Category.assoc, strictMappingIso_projection]
      simp only [show eqToHom (originalDomainHom_eq A U) = 𝟙 _ from rfl, Category.comp_id]
      rw [← Functor.map_comp]
      let R : Over.mk fa ⟶ Over.mk fb := Over.homMk m hm
      have h₁ : v ≫ (BifibrantSliceNerve.projection (liftedApex V (modelObject z) hz)).map A U =
          eHomEquiv SSet.{u+1} m := (strictFibers z).point_ι R
      rw [h₁]
      let F := EnrichedOver.Fibers.ofHasPullbacks V (modelObject z)
      have hs : F.point r ≫ pullback.fst
          (eHomWhiskerLeft V (originalArrow A).left (originalArrow U).hom)
          (eHomEquiv V (originalArrow A).hom) = eHomEquiv V r.left := F.point_ι r
      rw [hs]
      exact point_down ((DerivedQuillenAdjunction.bifibrantInclusion _).forget.map m)
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  have he : (coherentNerveEdgeOfPoint v).val ≫ c.hom = (strictSliceNerveEdge r).val := by
    refine (pointEdge_ambient (strictSliceChart hz) v).trans ?_
    exact congrArg (fun t ↦ (coherentNerveEdgeOfPoint
      (C := lifted.{u,u+1} (KanSlice (modelObject z)))
      (b := fibrationObject (modelMap fa)) (c := fibrationObject (modelMap fb)) t).val) hpt
  rw [← he, Category.assoc]
  exact (congrArg _ c.hom_inv_id).trans (Category.comp_id _)

set_option maxHeartbeats 1800000 in
/-- The projection `targetRestrictionTriangle p q i ≫ ambientSliceChart R.Z ≫ π_Z`
in `spaces` is literally the slice-chart 2-simplex of
`(strictRestrictionEdge p q i).val ≫ ambientSliceChart R.X`. -/
theorem targetRestrictionTriangle_projection_eq_ambientSliceChart
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (i : ℕ) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    targetRestrictionTriangle p q i ≫ ambientSliceChart R.Z ≫
        simplicialOvercategoryProjection (pointClass (ambientVertex R.Z)) =
      (simplicialJoinStdIso 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (pointClass (ambientVertex R.X)) (Δ[1] : SSet.{u+1})
          (edgeMap (strictRestrictionEdge p q i) ≫ ambientSliceChart R.X)).val := by
  intro hp hq p q
  let : Fibration p := hp
  let : Fibration q := hq
  let : IsFibrant (modelObject R.X) := (modelObject_bifibrant R.X).2
  let Asrc := strictHemisphereSource p q i
  let Btgt := strictHemisphereTarget p q i
  let : Fibration Asrc.val.hom := Asrc.property
  let : Fibration Btgt.val.hom := Btgt.property
  let r_X := strictBoundaryRestriction p q i
  have hA_bif : IsCofibrant Asrc.val.left ∧ IsFibrant Asrc.val.left :=
    ⟨(isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
      isFibrant_of_fibration Asrc.val.hom⟩
  have hB_bif : IsCofibrant Btgt.val.left ∧ IsFibrant Btgt.val.left :=
    ⟨(isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
      isFibrant_of_fibration Btgt.val.hom⟩
  let jB := liftedKanArrow hB_bif (modelObject_bifibrant R.X) Btgt.val.hom
  let jr := liftedKanArrow hA_bif hB_bif r_X.left
  let jA := jr ≫ jB
  have hjB : modelMap jB = Btgt.val.hom := liftedKanArrow_original _ _ _
  have hjr : modelMap jr = r_X.left := liftedKanArrow_original _ _ _
  have hmo {u₁ u₂ u₃ : B}
      (m₁ : ForgetEnrichment.of SSet.{u+1} u₁ ⟶ ForgetEnrichment.of SSet.{u+1} u₂)
      (m₂ : ForgetEnrichment.of SSet.{u+1} u₂ ⟶ ForgetEnrichment.of SSet.{u+1} u₃) :
      modelMap (m₁ ≫ m₂) = modelMap m₁ ≫ modelMap m₂ := by
    simp only [modelMap, Functor.map_comp]
  have hjA : modelMap jA = Asrc.val.hom := by
    rw [hmo, hjr, hjB]; exact Over.w r_X
  let : Fibration (modelMap jB) := hjB.symm ▸ Btgt.property
  let : Fibration (modelMap jA) := hjA.symm ▸ Asrc.property
  let mXZ := R.p ≫ R.q
  have hmXZ : modelMap mXZ = p ≫ q := hmo R.p R.q
  let : Fibration (modelMap mXZ) := (fibration_iff _).2 (hmXZ.symm ▸
    (fibrations V).comp_mem _ _ ((fibration_iff _).1 hp) ((fibration_iff _).1 hq))
  let : Fibration (modelMap (jB ≫ mXZ)) := (fibration_iff _).2 ((hmo jB mXZ).symm ▸
    (fibrations V).comp_mem _ _ ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap jB))))
      ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap mXZ)))))
  let : Fibration (modelMap (jA ≫ mXZ)) := (fibration_iff _).2 ((hmo jA mXZ).symm ▸
    (fibrations V).comp_mem _ _ ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap jA))))
      ((fibration_iff _).1 (inferInstanceAs (Fibration (modelMap mXZ)))))
  -- Step 1: Compute LHS in `N(B)` followed by `ambientNerveIso.hom`
  let hZ := modelObject_bifibrant R.Z
  let F_Z : lifted.{u,u+1} (KanSlice (modelObject R.Z)) ⟶ B :=
    (kanSliceChartIso hZ).inv ≫ BifibrantSliceNerve.projection (liftedApex V (modelObject R.Z) hZ)
  have hCZ_proj : ambientSliceChart R.Z ≫
      simplicialOvercategoryProjection (pointClass (ambientVertex R.Z)) =
      (N).map F_Z ≫ ambientNerveIso.hom := by
    rw [ambientSliceChart, Category.assoc, originalSliceComparison_projection, ← Category.assoc,
      Functor.mapIso_inv, ← Functor.map_comp]
  rw [hCZ_proj, ← Category.assoc]
  -- Evaluate `targetRestrictionTriangle p q i ≫ (N).map F_Z` via `prism_post`
  let rZ : (fibrationObject (modelMap (jA ≫ mXZ))).val ⟶
      (fibrationObject (modelMap (jB ≫ mXZ))).val :=
    Over.homMk (modelMap jr) (by
      change modelMap jr ≫ modelMap (jB ≫ mXZ) = modelMap (jA ≫ mXZ)
      rw [← hmo, ← Category.assoc])
  let lZ : (fibrationObject (modelMap (jB ≫ mXZ))).val ⟶
      (fibrationObject (modelMap mXZ)).val :=
    Over.homMk (modelMap jB) (by
      change modelMap jB ≫ modelMap mXZ = modelMap (jB ≫ mXZ)
      rw [← hmo])
  have hA₀_eq : fibrationObject (modelMap (jA ≫ mXZ)) = universalSource p q i :=
    Subtype.ext (congrArg Over.mk (by rw [hmo, hjA, hmXZ]; rfl))
  have hB₀_eq : fibrationObject (modelMap (jB ≫ mXZ)) = universalTarget p q i :=
    Subtype.ext (congrArg Over.mk (by rw [hmo, hjB, hmXZ]; rfl))
  have hX₀_eq : fibrationObject (modelMap mXZ) = preBoundaryObj p q :=
    Subtype.ext (congrArg Over.mk hmXZ)
  -- Direct computation on the two edges `rZ` and `lZ` under `F_Z`:
  have hrZ_edge : (strictSliceNerveEdge rZ).val ≫ (N).map F_Z =
      (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).val := by
    dsimp only [F_Z]
    rw [Functor.map_comp, ← Category.assoc,
      lift_strictSliceNerveEdge_to_comparison (jA ≫ mXZ) (jB ≫ mXZ) jr
        (Category.assoc jr jB mXZ).symm,
      ← comparison_projection]
    exact comparison_ofTriangle _ _ jr (Category.assoc jr jB mXZ).symm
  have hlZ_edge : (strictSliceNerveEdge lZ).val ≫ (N).map F_Z =
      (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jB)).val := by
    dsimp only [F_Z]
    rw [Functor.map_comp, ← Category.assoc,
      lift_strictSliceNerveEdge_to_comparison (jB ≫ mXZ) mXZ jB rfl,
      ← comparison_projection]
    exact comparison_ofTriangle _ _ jB rfl
  have hF_Z_obj {o : B} (m : ForgetEnrichment.of SSet.{u+1} o ⟶ ForgetEnrichment.of SSet.{u+1} R.Z)
      [Fibration (modelMap m)] :
      F_Z.obj (fibrationObject (modelMap m)) = o := by
    dsimp only [F_Z]
    have h1 : (strictSliceChart hZ).obj (ofFibration m (includedFibration m)) =
        fibrationObject (modelMap m) := strictSliceObject_ofFibration m
    have h2 : (kanSliceChartIso hZ).inv.obj (fibrationObject (modelMap m)) =
        ofFibration m (includedFibration m) := by
      rw [← h1]
      exact congrArg (fun F : comparisonSource V (modelObject R.Z) hZ ⟶ _ => F.obj _)
        (kanSliceChartIso hZ).hom_inv_id
    change (BifibrantSliceNerve.projection (liftedApex V (modelObject R.Z) hZ)).obj
      ((kanSliceChartIso hZ).inv.obj (fibrationObject (modelMap m))) = o
    rw [h2]; rfl
  let aB : B := liftedApex V Asrc.val.left hA_bif
  let bB : B := liftedApex V Btgt.val.left hB_bif
  have hobj_a : F_Z.obj (fibrationObject (modelMap (jA ≫ mXZ))) = aB := hF_Z_obj (jA ≫ mXZ)
  have hobj_b : F_Z.obj (fibrationObject (modelMap (jB ≫ mXZ))) = bB := hF_Z_obj (jB ≫ mXZ)
  have hobj_x : F_Z.obj (fibrationObject (modelMap mXZ)) = R.X := hF_Z_obj mXZ
  have htr_cast : targetRestrictionTriangle p q i =
      lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _))
        (𝟙 (Δ[2] : SSet.{u+1})) ≫
      coherentCompositionPrism (C := lifted.{u,u+1} (KanSlice (modelObject R.Z)))
        (a := fibrationObject (modelMap (jA ≫ mXZ)))
        (b := fibrationObject (modelMap (jB ≫ mXZ)))
        (c := fibrationObject (modelMap mXZ))
        (SSet.const (coherentNerveEdgeEquiv _ _ (strictSliceNerveEdge rZ)))
        (SSet.const (coherentNerveEdgeEquiv _ _ (strictSliceNerveEdge lZ))) := by
    have hr_eq : (strictSliceNerveEdge rZ).val =
        (strictSliceNerveEdge (targetStrictRestriction p q i)).val :=
      strictSliceNerveEdge_congr rZ (targetStrictRestriction p q i)
        (congrArg Subtype.val hA₀_eq) (congrArg Subtype.val hB₀_eq) (heq_of_eq hjr)
    have hl_eq : (strictSliceNerveEdge lZ).val =
        (strictSliceNerveEdge (targetLastMap p q i)).val :=
      strictSliceNerveEdge_congr lZ (targetLastMap p q i)
        (congrArg Subtype.val hB₀_eq) (congrArg Subtype.val hX₀_eq) (heq_of_eq hjB)
    have aux {A₁ A₂ B₁ B₂ C₁ C₂ : lifted.{u,u+1} (KanSlice (modelObject R.Z))}
        (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (e₁ : CoherentNerveEdge A₁ B₁) (e₁' : CoherentNerveEdge A₂ B₂) (he₁ : e₁.val = e₁'.val)
        (e₂ : CoherentNerveEdge B₁ C₁) (e₂' : CoherentNerveEdge B₂ C₂) (he₂ : e₂.val = e₂'.val) :
        coherentCompositionPrism
          (SSet.const (X := (Δ[0] : SSet.{u+1})) (coherentNerveEdgeEquiv A₂ B₂ e₁'))
          (SSet.const (X := (Δ[0] : SSet.{u+1})) (coherentNerveEdgeEquiv B₂ C₂ e₂')) =
        coherentCompositionPrism
          (SSet.const (X := (Δ[0] : SSet.{u+1})) (coherentNerveEdgeEquiv A₁ B₁ e₁))
          (SSet.const (X := (Δ[0] : SSet.{u+1})) (coherentNerveEdgeEquiv B₁ C₁ e₂)) := by
      subst hA hB hC
      have h1 : e₁ = e₁' := Subtype.ext he₁
      have h2 : e₂ = e₂' := Subtype.ext he₂
      subst h1 h2
      rfl
    unfold targetRestrictionTriangle
    exact congrArg (_ ≫ ·) (aux hA₀_eq hB₀_eq hX₀_eq _ _ hr_eq _ _ hl_eq)
  have hpt_map {X₁ X₂ : lifted.{u,u+1} (KanSlice (modelObject R.Z))} {Y₁ Y₂ : B}
      (u₁ : F_Z.obj X₁ = Y₁) (u₂ : F_Z.obj X₂ = Y₂)
      (e : CoherentNerveEdge X₁ X₂) (m : ForgetEnrichment.of SSet.{u+1} Y₁ ⟶ ForgetEnrichment.of SSet.{u+1} Y₂)
      (hm : e.val ≫ (N).map F_Z = (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} m)).val) :
      SSet.const (X := (Δ[0] : SSet.{u+1})) (coherentNerveEdgeEquiv X₁ X₂ e) ≫
        RightMappingComparison.homMap F_Z u₁ u₂ =
      SSet.const (X := (Δ[0] : SSet.{u+1})) (SSet.unitHomEquiv _ (eHomEquiv SSet.{u+1} m)) := by
    subst Y₁ Y₂
    have h1 := pointEdge_ambient F_Z (SSet.unitHomEquiv _ |>.symm (coherentNerveEdgeEquiv X₁ X₂ e))
    have h2 : (coherentNerveEdgeOfPoint (C := lifted.{u,u+1} (KanSlice (modelObject R.Z)))
        ((SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv X₁ X₂ e))).val = e.val := by
      dsimp only [coherentNerveEdgeOfPoint]
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [h2, hm] at h1
    have h3 := congrArg (coherentNerveEdgeEquiv (C := B) (F_Z.obj X₁) (F_Z.obj X₂)) (Subtype.ext h1)
    dsimp only [coherentNerveEdgeOfPoint] at h3
    change (coherentNerveEdgeEquiv (F_Z.obj X₁) (F_Z.obj X₂))
        ((coherentNerveEdgeEquiv (F_Z.obj X₁) (F_Z.obj X₂)).symm
          (SSet.unitHomEquiv _ (eHomEquiv SSet.{u+1} m))) =
      (coherentNerveEdgeEquiv (F_Z.obj X₁) (F_Z.obj X₂))
        ((coherentNerveEdgeEquiv (F_Z.obj X₁) (F_Z.obj X₂)).symm _) at h3
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    refine Eq.trans ?_ h3.symm
    simp [RightMappingComparison.homMap, SSet.unitHomEquiv]
  have hLHS : targetRestrictionTriangle p q i ≫ (N).map F_Z =
      SSet.yonedaEquiv.symm (show (N).obj B _⦋2⦌ from
        appendEnrichedOrdinalArrow
          (SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).val)
          (eqToHom (congrArg (ForgetEnrichment.of SSet.{u+1}) (by
            have ht := (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).property.2
            rw [coherentNerveEdge_target] at ht; exact ht)) ≫ jB)) := by
    rw [htr_cast, Category.assoc, prism_post _ _ F_Z hobj_a hobj_b hobj_x,
      hpt_map hobj_a hobj_b _ jr hrZ_edge, hpt_map hobj_b hobj_x _ jB hlZ_edge]
    exact coherentCompositionTriangle_eq_appendEnrichedOrdinalArrow jr jB
  -- Step 2: Compute RHS in `N(B)` followed by `ambientNerveIso.hom`
  let hX := modelObject_bifibrant R.X
  let AX : comparisonSource V (modelObject R.X) hX := ofFibration jA (includedFibration jA)
  let BX : comparisonSource V (modelObject R.X) hX := ofFibration jB (includedFibration jB)
  let rX' : (fibrationObject (modelMap jA)).val ⟶ (fibrationObject (modelMap jB)).val :=
    Over.homMk (modelMap jr) (by
      change modelMap jr ≫ modelMap jB = modelMap jA
      rw [← hmo])
  have hrX_eq : edgeMap (strictRestrictionEdge p q i) = (strictSliceNerveEdge rX').val := by
    let rX_ab : Asrc.val ⟶ Btgt.val := r_X
    have h1 : edgeMap (strictRestrictionEdge p q i) = (strictSliceNerveEdge rX_ab).val := by
      dsimp only [edgeMap, strictRestrictionEdge, strictSliceEdge, ordinaryPointEdge,
        strictSliceNerveEdge, rX_ab]
      simp only [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
      exact Equiv.symm_apply_apply _ _
    exact h1.trans (strictSliceNerveEdge_congr rX' rX_ab
      (congrArg Over.mk hjA) (congrArg Over.mk hjB) (heq_of_eq hjr)).symm
  have hAX_edge : edgeMap (strictRestrictionEdge p q i) ≫ (N).map (kanSliceChartIso hX).inv =
      (coherentNerveEdgeOfPoint (C := comparisonSource V (modelObject R.X) hX)
        (pointOfTriangle AX.property BX.property jr rfl)).val := by
    rw [hrX_eq]
    exact lift_strictSliceNerveEdge_to_comparison jA jB jr rfl
  let g_X := (coherentNerveEdgeOfPoint (C := comparisonSource V (modelObject R.X) hX)
    (pointOfTriangle AX.property BX.property jr rfl)).val
  have hRHS : (simplicialJoinStdIso 1 0).inv ≫
      (simplicialOvercategoryHomEquiv (pointClass (ambientVertex R.X)) (Δ[1] : SSet.{u+1})
        (edgeMap (strictRestrictionEdge p q i) ≫ ambientSliceChart R.X)).val =
      SSet.yonedaEquiv.symm (show (N).obj B _⦋2⦌ from
        appendEnrichedOrdinalArrow
          (SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).val)
          (eqToHom (congrArg (ForgetEnrichment.of SSet.{u+1}) (by
            have ht := (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).property.2
            rw [coherentNerveEdge_target] at ht; exact ht)) ≫ jB)) ≫
        ambientNerveIso.hom := by
    have hcast {p' p'' : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}} (h : p' = p'')
        (k : (Δ[1] : SSet.{u+1}) ⟶ simplicialOvercategory p') :
        (simplicialOvercategoryHomEquiv p'' _ (k ≫ eqToHom (congrArg simplicialOvercategory h))).val =
          (simplicialOvercategoryHomEquiv p' _ k).val := by subst p''; simp
    rw [ambientSliceChart, ← Category.assoc, Functor.mapIso_inv, hAX_edge]
    simp only [kanOriginalSliceComparison, ← Category.assoc]
    rw [hcast (ambientVertex_point R.X), simplicialOvercategoryHomEquiv_postcomp, Category.assoc]
    rw [← Category.assoc _ _ ambientNerveIso.hom]
    refine congrArg (· ≫ ambientNerveIso.hom) ?_
    rw [← simplicialOvercategoryIsoShared_homEquiv, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    change (simplicialJoinStdIso 1 0).inv ≫
      transposeCone (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u+1} R.X))
        ((g_X ≫ (N).map (sliceInclusion R.X)) ≫ strictComparison R.X) = _
    rw [strictTranspose, strictCone_append R.X (g_X ≫ (N).map (sliceInclusion R.X))]
    -- Identify `(SSet.yonedaEquiv (g_X ≫ (N).map (sliceInclusion R.X))) ≫ strictForget R.X`
    -- with `SSet.yonedaEquiv (coherentNerveEdgeOfPoint (eHomEquiv jr)).val`!
    have hG_eq : SSet.yonedaEquiv (g_X ≫ (N).map (sliceInclusion R.X)) ≫ strictForget R.X =
        SSet.yonedaEquiv (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).val := by
      have h1 : g_X ≫ (N).map (sliceInclusion R.X ≫ strictForget R.X) =
          (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).val := by
        change g_X ≫ (N).map (BifibrantSliceNerve.projection (liftedApex V (modelObject R.X) hX)) = _
        rw [← comparison_projection]
        exact comparison_ofTriangle AX.property BX.property jr rfl
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [Functor.map_comp, ← Category.assoc] at h2
      exact h2
    have hb_last : (SSet.yonedaEquiv (g_X ≫ (N).map (sliceInclusion R.X))).obj
        (enrichedOrdinalLast 1) = BX.val := by
      have ht := (coherentNerveEdgeOfPoint (C := comparisonSource V (modelObject R.X) hX)
        (pointOfTriangle AX.property BX.property jr rfl)).property.2
      rw [coherentNerveEdge_target] at ht
      change (sliceInclusion R.X).obj ((SSet.yonedaEquiv g_X).obj coherentIntervalTarget) = BX.val
      dsimp only [g_X]
      rw [ht]
      rfl
    have aux {F₁ F₂ : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ B} (hF : F₁ = F₂)
        {e₁ : ForgetEnrichment.of SSet.{u+1} (F₁.obj (enrichedOrdinalLast 1)) ⟶
            ForgetEnrichment.of SSet.{u+1} R.X}
        {e₂ : ForgetEnrichment.of SSet.{u+1} (F₂.obj (enrichedOrdinalLast 1)) ⟶
            ForgetEnrichment.of SSet.{u+1} R.X}
        (he : HEq e₁ e₂) :
        appendEnrichedOrdinalArrow F₁ e₁ = appendEnrichedOrdinalArrow F₂ e₂ := by
      subst hF
      have : e₁ = e₂ := eq_of_heq he
      subst this
      rfl
    apply congrArg SSet.yonedaEquiv.symm
    refine aux hG_eq ?_
    have he_cast {o₁ o₂ : B} (ho : o₁ = o₂) (w : ForgetEnrichment.of SSet.{u+1} o₂ ⟶
        ForgetEnrichment.of SSet.{u+1} R.X) :
        HEq (eqToHom (congrArg (ForgetEnrichment.of SSet.{u+1}) ho) ≫ w) w := by
      subst ho; simp
    have h1 : HEq ((SSet.yonedaEquiv (g_X ≫ (N).map (sliceInclusion R.X))).obj
        (enrichedOrdinalLast 1)).hom jB := by
      have aux_over {u₁ u₂ : Over (ForgetEnrichment.of SSet.{u+1} R.X)} (hu : u₁ = u₂) :
          HEq u₁.hom u₂.hom := by subst hu; rfl
      exact aux_over hb_last
    exact h1.trans (he_cast (by
      have ht := (coherentNerveEdgeOfPoint (C := B) (eHomEquiv SSet.{u+1} jr)).property.2
      rw [coherentNerveEdge_target] at ht; exact ht) jB).symm
  rw [hLHS, hRHS]

end TriangleProjectionComparison

end

end HigherToposTheory.RelativeHomotopyBoundary
