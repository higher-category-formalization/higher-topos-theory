module

import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedLiteralPresentability
import HigherToposTheory.Chapter5.StronglySaturatedPresentability

/-!
# Concrete witnesses for HTT Lemma 5.5.4.14

On the presentable poset nerve `fourSetQuasicategory := nerve (ULift.{1} (Set (Fin 2)))` in
`SSet.{1}`:

1. **Positive non-trivial witness**: The strongly saturated closure `posSaturatedClass` of the
   single non-invertible inclusion `{0} ⊆ Set.univ` is `0`-small-generated, strictly contains a
   non-equivalence edge, and by HTT Lemma 5.5.4.14 cuts out an accessible and presentable arrow
   quasicategory `saturatedArrowSubcategory posSaturatedClass`.
2. **Negative control**: The nonempty `0`-small edge set `twoDisjointIdClass` consisting of the
   two identity edges on `{0}` and `{1}` omits the initial-object identity on `∅`, so it is
   neither strongly saturated nor small-generated under strong saturation, and its full arrow
   subcomplex `saturatedArrowSubcategory twoDisjointIdClass` lacks an initial object and fails
   both `AdmitsSmallColimits.{0, 1}` and `IsPresentableQuasicategory.{0, 1}`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.StronglySaturatedPresentability

noncomputable section

private abbrev fourSetQuasicategory : SSet.{1} :=
  nerve (ULift.{1} (Set (Fin 2)))

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_fourSetQuasicategory :
    IsPresentableQuasicategory.{0, 1} fourSetQuasicategory := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} fourSetQuasicategory :=
    ⟨fourSetQuasicategory, small_nerve_liftedPoset (Set (Fin 2)), inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} fourSetQuasicategory :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT (Set (Fin 2)) Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} fourSetQuasicategory Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} (Set (Fin 2)))⟩

/-! ### Part 1: Positive moving witness -/

private def inclZeroUniv :
    (ULift.up ({0} : Set (Fin 2))) ⟶ (ULift.up (Set.univ : Set (Fin 2))) :=
  homOfLE (Set.subset_univ _)

private def edgeZeroUniv : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory :=
  nerveEdge inclZeroUniv

private def posSaturatedClass : Set ((Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory) :=
  stronglySaturatedClosure.{1, 0} {edgeZeroUniv}

private instance small_singleton_edgeZeroUniv :
    Small.{0} ({edgeZeroUniv} : Set ((Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory)) :=
  ⟨PUnit.{1}, ⟨{
    toFun := fun _ ↦ PUnit.unit
    invFun := fun _ ↦ ⟨edgeZeroUniv, rfl⟩
    left_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm
    right_inv := fun _ ↦ rfl }⟩⟩

private theorem not_isEquivalenceEdge_edgeZeroUniv : ¬ IsEquivalenceEdge edgeZeroUniv := by
  intro h
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h
  let g : fourSetQuasicategory _⦋1⦌ := inv.inv.edge
  have hSrc : g.obj 0 = ULift.up (Set.univ : Set (Fin 2)) := by
    have h0 := inv.inv.src_eq
    change (fourSetQuasicategory.δ 1 g).obj 0 = _
    rw [h0]
    rfl
  have hTgt : g.obj 1 = ULift.up ({0} : Set (Fin 2)) := by
    have h1 := inv.inv.tgt_eq
    change (fourSetQuasicategory.δ 0 g).obj 0 = _
    rw [h1]
    rfl
  have hLe : g.obj 0 ≤ g.obj 1 := leOfHom (g.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [hSrc, hTgt] at hLe
  have hMem : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hLe (Set.mem_univ (1 : Fin 2))
  exact absurd (Set.mem_singleton_iff.1 hMem) (by decide)

/-- Positive witness for HTT Lemma 5.5.4.14: the strongly saturated closure of the non-invertible
inclusion `{0} ⊆ Set.univ` in `nerve (ULift (Set (Fin 2)))` strictly exceeds the equivalences and
cuts out an accessible and presentable arrow subcomplex. -/
example :
    IsStronglySaturated.{1, 0} posSaturatedClass ∧
      IsSmallGeneratedStronglySaturated.{1, 0} posSaturatedClass ∧
      (edgeZeroUniv ∈ posSaturatedClass ∧ ¬ IsEquivalenceEdge edgeZeroUniv) ∧
      IsAccessibleQuasicategory.{0, 1} (saturatedArrowSubcategory posSaturatedClass : SSet.{1}) ∧
      IsPresentableQuasicategory.{0, 1} (saturatedArrowSubcategory posSaturatedClass : SSet.{1}) := by
  have hSat : IsStronglySaturated.{1, 0} posSaturatedClass :=
    isStronglySaturated_stronglySaturatedClosure _
  have hGen : IsSmallGeneratedStronglySaturated.{1, 0} posSaturatedClass :=
    isSmallGeneratedStronglySaturated_stronglySaturatedClosure {edgeZeroUniv}
  have hTfae :=
    hSat.isAccessible_isPresentable_isSmallGenerated_tfae isPresentable_fourSetQuasicategory
  exact ⟨hSat, hGen,
    ⟨subset_stronglySaturatedClosure {edgeZeroUniv} (Set.mem_singleton edgeZeroUniv),
      not_isEquivalenceEdge_edgeZeroUniv⟩,
    (hTfae.out 3 1).1 hGen,
    (hTfae.out 3 2).1 hGen⟩

/-- HTT Lemma 5.5.4.14 with Definitions 5.4.2.1 and 5.5.0.1: for the strongly saturated closure of
the non-invertible inclusion `{0} ⊆ Set.univ`, the arrow subcomplex is equivalent to `Ind_κ` of a
small ∞-category for some small regular cardinal `κ`, and is presentable. -/
example :
    (edgeZeroUniv ∈ posSaturatedClass ∧ ¬ IsEquivalenceEdge edgeZeroUniv) ∧
      IsIndAccessible.{0} (saturatedArrowSubcategory posSaturatedClass : SSet.{1}) ∧
      IsPresentableQuasicategory.{0, 1} (saturatedArrowSubcategory posSaturatedClass : SSet.{1}) := by
  have hSat : IsStronglySaturated.{1, 0} posSaturatedClass :=
    isStronglySaturated_stronglySaturatedClosure _
  have hGen : IsSmallGeneratedStronglySaturated.{1, 0} posSaturatedClass :=
    isSmallGeneratedStronglySaturated_stronglySaturatedClosure {edgeZeroUniv}
  have hTfae := hSat.isIndAccessible_isPresentable_isSmallGenerated_tfae
    isPresentable_fourSetQuasicategory
  exact ⟨⟨subset_stronglySaturatedClosure {edgeZeroUniv} (Set.mem_singleton edgeZeroUniv),
      not_isEquivalenceEdge_edgeZeroUniv⟩,
    (hTfae.out 3 1).1 hGen,
    (hTfae.out 3 2).1 hGen⟩

/-! ### Part 2: Negative control -/

private def vEmpty : fourSetQuasicategory _⦋0⦌ :=
  nerveEquiv.symm (ULift.up (∅ : Set (Fin 2)))

private def vZero : fourSetQuasicategory _⦋0⦌ :=
  nerveEquiv.symm (ULift.up ({0} : Set (Fin 2)))

private def vOne : fourSetQuasicategory _⦋0⦌ :=
  nerveEquiv.symm (ULift.up ({1} : Set (Fin 2)))

private def twoDisjointIdClass : Set ((Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory) :=
  {SSet.const vZero, SSet.const vOne}

private theorem const_vZero_ne_const_vOne :
    (SSet.const vZero : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory) ≠ SSet.const vOne := by
  intro hEq
  have h0 := congrArg
    (fun f : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory ↦
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)).obj 0) hEq
  simp only [SSet.comp_const, SSet.yonedaEquiv_const] at h0
  have hMem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := by
    have hSet : ({0} : Set (Fin 2)) = {1} := congrArg ULift.down h0
    exact hSet ▸ Set.mem_singleton (0 : Fin 2)
  exact absurd (Set.mem_singleton_iff.1 hMem) (by decide)

private instance small_twoDisjointIdClass : Small.{0} twoDisjointIdClass :=
  ⟨Bool, ⟨{
    toFun := fun x ↦ by
      classical
      exact decide (x.1 = SSet.const vOne)
    invFun := fun b ↦
      if b then ⟨SSet.const vOne, Or.inr rfl⟩ else ⟨SSet.const vZero, Or.inl rfl⟩
    left_inv := fun ⟨x, hx⟩ ↦ by
      apply Subtype.ext
      rcases hx with rfl | rfl
      · simp [const_vZero_ne_const_vOne]
      · simp
    right_inv := fun b ↦ by
      cases b
      · simp [const_vZero_ne_const_vOne]
      · simp }⟩⟩

private theorem isEquivalenceEdge_const_vEmpty :
    IsEquivalenceEdge (SSet.const vEmpty : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory) := by
  change IsIso (SSet.HomotopyCategory.homMk
    (Edge.mk' (SSet.yonedaEquiv (SSet.const vEmpty : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory))))
  have h : (Edge.mk' (SSet.yonedaEquiv
      (SSet.const vEmpty : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory))).edge =
      (Edge.id vEmpty).edge := by
    change fourSetQuasicategory.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op vEmpty =
      fourSetQuasicategory.map (SimplexCategory.σ (0 : Fin 1)).op vEmpty
    have hEq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [hEq]
  have : IsIso (SSet.HomotopyCategory.homMk (Edge.id vEmpty)) := by
    rw [SSet.HomotopyCategory.homMk_id]; infer_instance
  exact isIso_homMk_of_edge_eq (Edge.id vEmpty) _ h.symm inferInstance

private theorem not_isStronglySaturated_twoDisjointIdClass :
    ¬ IsStronglySaturated.{1, 0} twoDisjointIdClass := by
  intro hSat
  have hInit : HasInitialObject fourSetQuasicategory :=
    hasInitialObject_of_admitsSmallColimits isPresentable_fourSetQuasicategory.2
  have hMem : (SSet.const vEmpty : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory) ∈
      twoDisjointIdClass :=
    hSat.mem_of_isEquivalenceEdge hInit isEquivalenceEdge_const_vEmpty
  rcases hMem with hZero | hOne
  · have h0 := congrArg
      (fun f : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory ↦
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)).obj 0) hZero
    simp only [SSet.comp_const, SSet.yonedaEquiv_const] at h0
    have hSet : (∅ : Set (Fin 2)) = {0} := congrArg ULift.down h0
    exact Set.notMem_empty (0 : Fin 2) (hSet.symm ▸ Set.mem_singleton (0 : Fin 2))
  · have h0 := congrArg
      (fun f : (Δ[1] : SSet.{1}) ⟶ fourSetQuasicategory ↦
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)).obj 0) hOne
    simp only [SSet.comp_const, SSet.yonedaEquiv_const] at h0
    have hSet : (∅ : Set (Fin 2)) = {1} := congrArg ULift.down h0
    exact Set.notMem_empty (1 : Fin 2) (hSet.symm ▸ Set.mem_singleton (1 : Fin 2))

private theorem arrowEndpoint_zero_arrowVertex_const (c : fourSetQuasicategory _⦋0⦌) :
    (arrowEndpoint fourSetQuasicategory 0).app (op ⦋0⦌) (arrowVertex (SSet.const c)) = c := by
  rw [arrowVertex, ← SSet.yonedaEquiv_comp, curry_arrowEndpoint, SSet.comp_const,
    SSet.comp_const, SSet.yonedaEquiv_const]

private theorem not_admitsSmallColimits_twoDisjointIdClass :
    ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1}
        (saturatedArrowSubcategory twoDisjointIdClass : SSet.{1}) := by
  intro hCol
  let D := saturatedArrowSubcategory twoDisjointIdClass
  obtain ⟨x₀, hx₀⟩ := hasInitialObject_of_admitsSmallColimits hCol
  let wZero : (D : SSet.{1}) _⦋0⦌ :=
    ⟨arrowVertex (SSet.const vZero),
      (mem_saturatedArrowSubcategory_vertex twoDisjointIdClass _).2 (by simp [twoDisjointIdClass])⟩
  let wOne : (D : SSet.{1}) _⦋0⦌ :=
    ⟨arrowVertex (SSet.const vOne),
      (mem_saturatedArrowSubcategory_vertex twoDisjointIdClass _).2 (by simp [twoDisjointIdClass])⟩
  obtain ⟨e₀, hs₀, ht₀⟩ := hx₀.exists_hom wZero
  obtain ⟨e₁, hs₁, ht₁⟩ := hx₀.exists_hom wOne
  let p : (D : SSet.{1}) ⟶ fourSetQuasicategory := D.ι ≫ arrowEndpoint fourSetQuasicategory 0
  let d₀ : fourSetQuasicategory _⦋1⦌ := p.app (op ⦋1⦌) e₀
  let d₁ : fourSetQuasicategory _⦋1⦌ := p.app (op ⦋1⦌) e₁
  have hd₀Src : d₀.obj 0 = (p.app (op ⦋0⦌) x₀).obj 0 := by
    change (fourSetQuasicategory.δ 1 (p.app (op ⦋1⦌) e₀)).obj 0 = _
    rw [← SSet.δ_naturality_apply, hs₀]
  have hd₀Tgt : d₀.obj 1 = ULift.up ({0} : Set (Fin 2)) := by
    change (fourSetQuasicategory.δ 0 (p.app (op ⦋1⦌) e₀)).obj 0 = _
    rw [← SSet.δ_naturality_apply, ht₀]
    change ((arrowEndpoint fourSetQuasicategory 0).app (op ⦋0⦌) (arrowVertex (SSet.const vZero))).obj 0 = _
    rw [arrowEndpoint_zero_arrowVertex_const]
    rfl
  have hd₁Src : d₁.obj 0 = (p.app (op ⦋0⦌) x₀).obj 0 := by
    change (fourSetQuasicategory.δ 1 (p.app (op ⦋1⦌) e₁)).obj 0 = _
    rw [← SSet.δ_naturality_apply, hs₁]
  have hd₁Tgt : d₁.obj 1 = ULift.up ({1} : Set (Fin 2)) := by
    change (fourSetQuasicategory.δ 0 (p.app (op ⦋1⦌) e₁)).obj 0 = _
    rw [← SSet.δ_naturality_apply, ht₁]
    change ((arrowEndpoint fourSetQuasicategory 0).app (op ⦋0⦌) (arrowVertex (SSet.const vOne))).obj 0 = _
    rw [arrowEndpoint_zero_arrowVertex_const]
    rfl
  have hLeZero : (p.app (op ⦋0⦌) x₀).obj 0 ≤ ULift.up ({0} : Set (Fin 2)) := by
    rw [← hd₀Src, ← hd₀Tgt]
    exact leOfHom (d₀.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have hLeOne : (p.app (op ⦋0⦌) x₀).obj 0 ≤ ULift.up ({1} : Set (Fin 2)) := by
    rw [← hd₁Src, ← hd₁Tgt]
    exact leOfHom (d₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have hx₀Mem : edgeOfArrowVertex x₀.val ∈ twoDisjointIdClass :=
    (mem_saturatedArrowSubcategory_vertex twoDisjointIdClass x₀.val).1 x₀.property
  rcases hx₀Mem with hxZero | hxOne
  · have hxVal : x₀.val = arrowVertex (SSet.const vZero) := by
      rw [← arrowVertex_edgeOfArrowVertex x₀.val, hxZero]
    have hSrcEq : (p.app (op ⦋0⦌) x₀).obj 0 = ULift.up ({0} : Set (Fin 2)) := by
      change ((arrowEndpoint fourSetQuasicategory 0).app (op ⦋0⦌) x₀.val).obj 0 = _
      rw [hxVal, arrowEndpoint_zero_arrowVertex_const]
      rfl
    rw [hSrcEq] at hLeOne
    have hMem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hLeOne (Set.mem_singleton (0 : Fin 2))
    exact absurd (Set.mem_singleton_iff.1 hMem) (by decide)
  · have hxVal : x₀.val = arrowVertex (SSet.const vOne) := by
      rw [← arrowVertex_edgeOfArrowVertex x₀.val, hxOne]
    have hSrcEq : (p.app (op ⦋0⦌) x₀).obj 0 = ULift.up ({1} : Set (Fin 2)) := by
      change ((arrowEndpoint fourSetQuasicategory 0).app (op ⦋0⦌) x₀.val).obj 0 = _
      rw [hxVal, arrowEndpoint_zero_arrowVertex_const]
      rfl
    rw [hSrcEq] at hLeZero
    have hMem : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hLeZero (Set.mem_singleton (1 : Fin 2))
    exact absurd (Set.mem_singleton_iff.1 hMem) (by decide)

/-- Negative control for HTT Lemma 5.5.4.14: on the same presentable quasicategory
`nerve (ULift (Set (Fin 2)))`, the nonempty `0`-small class `{id_{0}, id_{1}}` fails strong
saturation, fails small generation under strong saturation, and cuts out an arrow subcomplex that
neither has `0`-small colimits nor is presentable. -/
example :
    twoDisjointIdClass.Nonempty ∧
      Small.{0} twoDisjointIdClass ∧
      ¬ IsStronglySaturated.{1, 0} twoDisjointIdClass ∧
      ¬ IsSmallGeneratedStronglySaturated.{1, 0} twoDisjointIdClass ∧
      ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1}
          (saturatedArrowSubcategory twoDisjointIdClass : SSet.{1}) ∧
      ¬ IsPresentableQuasicategory.{0, 1}
          (saturatedArrowSubcategory twoDisjointIdClass : SSet.{1}) :=
  ⟨⟨SSet.const vZero, Or.inl rfl⟩,
    inferInstance,
    not_isStronglySaturated_twoDisjointIdClass,
    fun ⟨T, _, _, hEq⟩ ↦
      not_isStronglySaturated_twoDisjointIdClass (hEq ▸ isStronglySaturated_stronglySaturatedClosure T),
    not_admitsSmallColimits_twoDisjointIdClass,
    fun hPres ↦ not_admitsSmallColimits_twoDisjointIdClass hPres.2⟩

end

end HigherToposTheory.Examples.StronglySaturatedPresentability
