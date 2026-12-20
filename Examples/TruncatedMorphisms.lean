module

import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import LeanFormalizations.Quasicategories.FinalVertices

/-!
Examples and negative controls for HTT §5.5.6 (`5.5.6.4`, `5.5.6.8`–`5.5.6.16`), formalized in
`HigherToposTheory.Chapter5.TruncatedMorphisms`.

Highlights:
1. **Remark 5.5.6.4 (positive & negative)**:
   - `Δ[0]` is `(-2)`-truncated as an object of `spaces`.
   - The discrete two-point Kan complex `discreteKan (ULift Bool)` is **not** `(-1)`-truncated
     in `spaces` (a `∂Δ[1]` boundary sending `0 ↦ false`, `1 ↦ true` does not extend to `Δ[1]`).
2. **Definition 5.5.6.8 & Remark 5.5.6.9 (positive & negative)**:
   - `𝟙 Δ[0]` is a `(-2)`-truncated map of Kan complexes, and `spacesEdge (𝟙 Δ[0])` is a
     `(-2)`-truncated morphism in `spaces`.
   - The projection `discreteKan (ULift Bool) ⟶ discreteKan (ULift PUnit)` is **not**
     `(-1)`-truncated as a Kan map, and its image `spacesEdge` is **not** `(-1)`-truncated in
     `spaces`.
3. **Remark 5.5.6.10, Example 5.5.6.13, and Lemma 5.5.6.14 (positive & negative)**:
   - Any identity edge `SSet.Edge.id c` in a quasicategory `C` is `(-2)`-truncated.
   - The non-degenerate edge `e01 : 0 → 1` in `Δ[1]` is a monomorphism (`(-1)`-truncated), so
     `overcategoryEdgeToTarget e01` is fully faithful and `overcategoryVertex e01` is
     `(-1)`-truncated in `(Δ[1])_{/1}`.
   - **Negative control**: `e01 : 0 → 1` in `Δ[1]` is **not** `(-2)`-truncated (it is not an
     isomorphism in `h(Δ[1])`).
4. **Lemma 5.5.6.11**:
   - For the right fibration `leftJoinExtensionsProjection (const v1) : (Δ[1])_{/1} ⟶ Δ[1]`, an
     edge is `k`-truncated in `(Δ[1])_{/1}` iff its projection is `k`-truncated in `Δ[1]`.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace TruncatedMorphismsExamples

noncomputable section

private abbrev v0 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v1 : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The unique non-degenerate edge `0 → 1` in `Δ[1]`. -/
private def e01 : SSet.Edge (v0.{u}) (v1.{u}) :=
  SSet.Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by
      apply stdSimplex.obj₀Equiv.injective
      change (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) 0 = _
      exact (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)).symm)
    (by
      apply stdSimplex.obj₀Equiv.injective
      change (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) 0 = _
      exact (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).symm)

/-- Positive witness (Remark 5.5.6.4): `Δ[0]` is `(-2)`-truncated in `spaces`. -/
theorem isTruncatedObject_neg_two_point_in_spaces :
    let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    IsTruncatedObject (-2) (spaces.ofKan (KanCat.of (Δ[0] : SSet.{u}))) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact (isTruncatedObject_spaces_iff (-2) (Δ[0] : SSet.{u})).2
    (isHomotopyTruncated_stdSimplex_zero (-2))

private theorem boundary_one_const {n : ℕ} (s : (∂Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin (n + 1)) :
    s.val i = s.val 0 := by
  obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.prop
  have hi : s.val i ≠ k := fun h ↦ hk ⟨i, h⟩
  have h0 : s.val 0 ≠ k := fun h ↦ hk ⟨0, h⟩
  omega

/-- A boundary map `∂Δ[1] ⟶ discreteKan (ULift Bool)` sending `0 ↦ false` and `1 ↦ true`. -/
private def boolBoundary : (∂Δ[1] : SSet.{u}) ⟶ (discreteKan (ULift.{u} Bool)).obj where
  app := fun ⟨⟨_⟩⟩ ↦ TypeCat.ofHom fun s ↦
    if s.val 0 = 0 then ULift.up false else ULift.up true
  naturality := by
    intro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
    apply ConcreteCategory.hom_ext
    intro s
    have hEq : ((∂Δ[1] : SSet.{u}).map f s).val 0 = s.val 0 := by
      change s.val (f.unop.toOrderHom 0) = s.val 0
      exact boundary_one_const s (f.unop.toOrderHom 0)
    change (if ((∂Δ[1] : SSet.{u}).map f s).val 0 = 0 then ULift.up false else ULift.up true) =
      (if s.val 0 = 0 then ULift.up false else ULift.up true)
    rw [hEq]

/-- Negative witness: the discrete two-point Kan complex `discreteKan (ULift Bool)` is **not**
`(-1)`-truncated. -/
theorem not_isHomotopyTruncated_neg_one_bool :
    ¬ IsHomotopyTruncated (-1) (discreteKan (ULift.{u} Bool)).obj := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_simplex_extension 1 (by omega) boolBoundary.{u}
  let b0 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨v0.{u}, (SSet.mem_boundary_iff_notMem_range v0.{u}).2 ⟨1, by
      rintro ⟨i, hi⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have h0 : v0.{u} 0 = 0 := stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)
      exact absurd (h0.symm.trans hi) (by decide)⟩⟩
  let b1 : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨v1.{u}, (SSet.mem_boundary_iff_notMem_range v1.{u}).2 ⟨0, by
      rintro ⟨i, hi⟩
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have h1 : v1.{u} 0 = 1 := stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)
      exact absurd (h1.symm.trans hi) (by decide)⟩⟩
  have hg0 : g.app (op ⦋0⦌) v0.{u} = ULift.up false := by
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) b0
    have h0 : b0.val 0 = 0 := stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)
    have hb : boolBoundary.{u}.app (op ⦋0⦌) b0 = ULift.up false := by
      change (if b0.val 0 = 0 then ULift.up false else ULift.up true) = ULift.up false
      rw [h0]; simp only [↓reduceIte]
    exact hEq.trans hb
  have hg1 : g.app (op ⦋0⦌) v1.{u} = ULift.up true := by
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) b1
    have h1 : b1.val 0 = 1 := stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)
    have hb : boolBoundary.{u}.app (op ⦋0⦌) b1 = ULift.up true := by
      change (if b1.val 0 = 0 then ULift.up false else ULift.up true) = ULift.up true
      rw [h1]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    exact hEq.trans hb
  have hconst0 : g.app (op ⦋0⦌) v0.{u} = g.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
    have hnat := g.naturality_apply (SimplexCategory.δ (n := 0) (1 : Fin 2)).op
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (n := 0) (1 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = v0.{u} := by
      apply stdSimplex.obj₀Equiv.injective
      change (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) 0 = _
      exact (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2)).symm
    rw [hv] at hnat
    exact hnat
  have hconst1 : g.app (op ⦋0⦌) v1.{u} = g.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
    have hnat := g.naturality_apply (SimplexCategory.δ (n := 0) (0 : Fin 2)).op
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    have hv : (Δ[1] : SSet.{u}).map (SimplexCategory.δ (n := 0) (0 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = v1.{u} := by
      apply stdSimplex.obj₀Equiv.injective
      change (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) 0 = _
      exact (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).trans
        (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (1 : Fin 2)).symm
    rw [hv] at hnat
    exact hnat
  have hft : (ULift.up false : ULift.{u} Bool) = ULift.up true :=
    hg0.symm.trans (hconst0.trans (hconst1.symm.trans hg1))
  exact Bool.false_ne_true (congrArg ULift.down hft)

/-- Negative control (Remark 5.5.6.4): `discreteKan (ULift Bool)` is **not** `(-1)`-truncated as
an object of `spaces`. -/
theorem not_isTruncatedObject_neg_one_bool_in_spaces :
    ¬ IsTruncatedObject (-1) (spaces.ofKan (discreteKan (ULift.{u} Bool))) := by
  rw [isTruncatedObject_spaces_iff (-1) (discreteKan (ULift.{u} Bool)).obj]
  exact not_isHomotopyTruncated_neg_one_bool

/-- Positive witness (Definition 5.5.6.8 & Remark 5.5.6.9): `𝟙 Δ[0]` is a `(-2)`-truncated map of
Kan complexes and `spacesEdge (𝟙 Δ[0])` is `(-2)`-truncated in `spaces`. -/
theorem isTruncatedMorphism_neg_two_spacesEdge_id_point :
    let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    IsTruncatedKanMap (-2) (𝟙 (Δ[0] : SSet.{u})) ∧
      IsTruncatedMorphism (-2) (spacesEdge (𝟙 (Δ[0] : SSet.{u}))) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hKan : IsTruncatedKanMap (-2) (𝟙 (Δ[0] : SSet.{u})) :=
    (isTruncatedKanMap_neg_two_iff (𝟙 (Δ[0] : SSet.{u}))).2
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan
        (𝟙 (Δ[0] : SSet.{u}))).1 (by rw [CategoryTheory.Functor.map_id]; infer_instance))
  exact ⟨hKan, (isTruncatedMorphism_spacesEdge_iff (-2) (𝟙 (Δ[0] : SSet.{u}))).2 hKan⟩

/-- Negative control (Definition 5.5.6.8 & Remark 5.5.6.9): the collapse map
`discreteKan (ULift Bool) ⟶ Δ[0]` is **not** `(-1)`-truncated as a map of Kan complexes, and its
corresponding edge in `spaces` is **not** `(-1)`-truncated. -/
theorem not_isTruncatedMorphism_neg_one_bool_to_point :
    let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    let p : (discreteKan (ULift.{u} Bool)).obj ⟶ (Δ[0] : SSet.{u}) :=
      SSet.const (stdSimplex.obj₀Equiv.symm 0)
    ¬ IsTruncatedKanMap (-1) p ∧ ¬ IsTruncatedMorphism (-1) (spacesEdge p) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let p : (discreteKan (ULift.{u} Bool)).obj ⟶ (Δ[0] : SSet.{u}) :=
    SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hp : ¬ IsTruncatedKanMap (-1) p := by
    intro h
    have hSrc : IsHomotopyTruncated (-1) (discreteKan (ULift.{u} Bool)).obj :=
      (isHomotopyTruncated_source_iff_isTruncatedKanMap
        (isHomotopyTruncated_stdSimplex_zero (-1)) p).2 h
    exact not_isHomotopyTruncated_neg_one_bool hSrc
  exact ⟨hp, fun hM ↦ hp ((isTruncatedMorphism_spacesEdge_iff (-1) p).1 hM)⟩

/-- Positive witness (Example 5.5.6.13(1)): every identity edge is `(-2)`-truncated. -/
theorem isTruncatedMorphism_neg_two_id {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    IsTruncatedMorphism (-2) (SSet.Edge.id c) := by
  rw [isTruncatedMorphism_neg_two_iff_isIso]
  rw [SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- The terminal vertex `1 ∈ Δ[1]` is `(-2)`-truncated. -/
private theorem isTruncatedObject_neg_two_v1 : IsTruncatedObject (-2) (v1.{u}) := by
  intro d
  have hle : stdSimplex.obj₀Equiv d ≤ (1 : Fin 2) := Fin.le_last _
  have hT : IsTerminal (rightMappingSpace (C := (Δ[1] : SSet.{u}))
      (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv d)) v1.{u}) :=
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex hle).ofIso
      (rightMappingSpaceIso _ _).symm
  rw [Equiv.symm_apply_apply] at hT
  exact isHomotopyTruncated_of_isTerminal hT (-2)

/-- Every mapping space into `0 ∈ Δ[1]` is `(-1)`-truncated: either a point (from `0`) or empty
(from `1`). -/
private theorem isTruncatedObject_neg_one_v0 : IsTruncatedObject (-1) (v0.{u}) := by
  intro d
  by_cases hd : stdSimplex.obj₀Equiv d = (0 : Fin 2)
  · have hle : stdSimplex.obj₀Equiv d ≤ (0 : Fin 2) := by omega
    have hT : IsTerminal (rightMappingSpace (C := (Δ[1] : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv d)) v0.{u}) :=
      (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex hle).ofIso
        (rightMappingSpaceIso _ _).symm
    rw [Equiv.symm_apply_apply] at hT
    exact isHomotopyTruncated_of_isTerminal hT (-1)
  · have hd1 : stdSimplex.obj₀Equiv d = (1 : Fin 2) := by
      apply Fin.ext
      have hne : (stdSimplex.obj₀Equiv d).val ≠ 0 := fun hv ↦ hd (Fin.ext hv)
      have hlt : (stdSimplex.obj₀Equiv d).val < 2 := (stdSimplex.obj₀Equiv d).isLt
      change (stdSimplex.obj₀Equiv d).val = 1
      omega
    have : (rightMappingSpace (C := (Δ[1] : SSet.{u})) d v0.{u}).KanComplex :=
      rightMappingSpace_kanComplex d v0.{u}
    have hEmpty : IsEmpty ((rightMappingSpace (C := (Δ[1] : SSet.{u})) d v0.{u}) _⦋0⦌) := by
      refine ⟨fun x ↦ ?_⟩
      let e : SSet.Edge d v0.{u} :=
        LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv d v0.{u}
          ((rightMappingSpaceIso d v0.{u}).hom.app (op ⦋0⦌) x)
      have hle : (stdSimplex.asOrderHom e.edge) 0 ≤ (stdSimplex.asOrderHom e.edge) 1 :=
        (stdSimplex.asOrderHom e.edge).monotone (by decide : (0 : Fin 2) ≤ 1)
      have h0 : (stdSimplex.asOrderHom e.edge) 0 = 1 := by
        have hsrc := congrArg stdSimplex.obj₀Equiv e.src_eq
        exact hsrc.trans hd1
      have h1 : (stdSimplex.asOrderHom e.edge) 1 = 0 := by
        have htgt := congrArg stdSimplex.obj₀Equiv.{u} e.tgt_eq
        exact htgt.trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply (0 : Fin 2))
      rw [h0, h1] at hle
      exact absurd hle (by decide)
    exact isHomotopyTruncated_of_isEmpty (by omega)

/-- Positive witnesses (Remark 5.5.6.10, Example 5.5.6.13(2), Lemma 5.5.6.14): the edge
`e01 : 0 → 1` in `Δ[1]` is a monomorphism (`(-1)`-truncated), so `overcategoryEdgeToTarget e01`
is fully faithful and `overcategoryVertex e01` is `(-1)`-truncated in `(Δ[1])_{/1}`. -/
theorem e01_isMonomorphism_witnesses :
    IsMonomorphism (e01.{u}) ∧
      SimplicialMap.IsFullyFaithful (overcategoryEdgeToTarget (e01.{u})) ∧
      IsTruncatedObject (-1) (overcategoryVertex (e01.{u})) := by
  have hMono : IsMonomorphism (e01.{u}) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (isTruncatedObject_neg_two_v1.mono (by omega)) e01.{u}).1 isTruncatedObject_neg_one_v0
  exact ⟨hMono,
    (isMonomorphism_iff_isFullyFaithful_overcategoryEdgeToTarget e01.{u}).1 hMono,
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) e01.{u}).1 hMono⟩

/-- Negative control (Example 5.5.6.13(1)): the monomorphism `e01 : 0 → 1` in `Δ[1]` is **not**
`(-2)`-truncated, because there is no edge `1 → 0` in `Δ[1]`. -/
theorem not_isTruncatedMorphism_neg_two_e01 :
    ¬ IsTruncatedMorphism (-2) (e01.{u}) := by
  intro h
  have hObj0 : IsTruncatedObject (-2) (v0.{u}) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism isTruncatedObject_neg_two_v1 e01.{u}).2 h
  have hEmpty : IsEmpty ((rightMappingSpace (C := (Δ[1] : SSet.{u})) v1.{u} v0.{u}) _⦋0⦌) := by
    refine ⟨fun x ↦ ?_⟩
    let e : SSet.Edge v1.{u} v0.{u} :=
      LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv v1.{u} v0.{u}
        ((rightMappingSpaceIso v1.{u} v0.{u}).hom.app (op ⦋0⦌) x)
    have hle : (stdSimplex.asOrderHom e.edge) 0 ≤ (stdSimplex.asOrderHom e.edge) 1 :=
      (stdSimplex.asOrderHom e.edge).monotone (by decide : (0 : Fin 2) ≤ 1)
    have h0 : (stdSimplex.asOrderHom e.edge) 0 = 1 :=
      (congrArg stdSimplex.obj₀Equiv.{u} e.src_eq).trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply 1)
    have h1 : (stdSimplex.asOrderHom e.edge) 1 = 0 :=
      (congrArg stdSimplex.obj₀Equiv.{u} e.tgt_eq).trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply 0)
    rw [h0, h1] at hle
    exact absurd hle (by decide)
  have : (rightMappingSpace (C := (Δ[1] : SSet.{u})) v1.{u} v0.{u}).KanComplex :=
    rightMappingSpace_kanComplex v1.{u} v0.{u}
  have htr := hObj0 v1.{u}
  obtain ⟨eVtx, _⟩ := htr.exists_simplex_extension 0 (by omega)
    (by
      have h0 : (boundary.{u} 0 : SSet.{u}) = ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
        congrArg Subcomplex.toSSet SSet.boundary_zero
      exact eqToHom h0 ≫ SSet.Subcomplex.isInitialBot.to _)
  exact hEmpty.false (SSet.yonedaEquiv eVtx)

/-- Positive witness (Lemma 5.5.6.11): the right fibration `(Δ[1])_{/1} ⟶ Δ[1]` detects
`k`-truncatedness of morphisms. -/
theorem rightFibration_pointOvercategory_truncation_iff (k : ℤ)
    {x y : (LeanFormalizations.Quasicategories.leftJoinExtensions
      (SSet.const (v1.{u}) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) _⦋0⦌}
    (g : SSet.Edge x y) :
    let π := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
      (SSet.const (v1.{u}) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let : (LeanFormalizations.Quasicategories.leftJoinExtensions
      (SSet.const (v1.{u}) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
    IsTruncatedMorphism k g ↔ IsTruncatedMorphism k (g.map π) := by
  let π := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
    (SSet.const (v1.{u}) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  let : (LeanFormalizations.Quasicategories.leftJoinExtensions
    (SSet.const (v1.{u}) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have hRF : IsRightFibration π :=
    (isRightFibration_iff_rightFibrations π).2
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  exact hRF.isTruncatedMorphism_map_iff k g

end

end TruncatedMorphismsExamples
