module

import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

/-!
A genuinely moving (nonconstant) witness for HTT Corollary 5.1.6.12.
Take `C = Δ[2]`, `K = Δ[1]`, and `p = δ 0 : Δ[1] ⟶ Δ[2]` (the nonconstant edge
`1 ⟶ 2`). The slice `C_{/p}` has two distinct vertices `v₀` (the cone `0 ⟶ 1 ⟶ 2`,
projecting to `0`) and `v₁` (the degenerate cone `1 ⟶ 1 ⟶ 2`, projecting to `1`).
Theorem 5.1.5.6 produces a small-colimit-preserving functor
`F : P(C_{/p}) ⟶ P(C)_{/p'}` extending `f : C_{/p} ⟶ P(C)_{/p'}` up to homotopy;
Corollary 5.1.6.12 shows `F` is a categorical equivalence, and `F` sends the
representables of `v₀` and `v₁` to distinct non-isomorphic objects (with no
morphism from `F(j'(v₁))` to `F(j'(v₀))` in the homotopy category).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PresheafOvercategoryEquivalenceExamples

noncomputable section

private abbrev C : SSet.{0} := Δ[2]
private abbrev K : SSet.{0} := Δ[1]

/-- The nonconstant edge `1 ⟶ 2` in `Δ[2]`. -/
private def p : K ⟶ C := stdSimplex.δ (0 : Fin 3)

private abbrev kZero : K _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev kOne : K _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev cZero : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev cOne : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem p_nonconstant : p.app (op ⦋0⦌) kZero ≠ p.app (op ⦋0⦌) kOne := by
  intro h
  have h0 : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) kZero) = (1 : Fin 3) := rfl
  have h1 : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) kOne) = (2 : Fin 3) := rfl
  have eq := congrArg stdSimplex.obj₀Equiv h
  rw [h0, h1] at eq
  exact (by decide : (1 : Fin 3) ≠ 2) eq

/-- Cone `0 ⟶ 1 ⟶ 2` in `Δ[2]` over `p = δ 0`. -/
private def cone0 : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) K ⟶ C :=
  (HigherToposTheory.simplicialJoinStdIso 0 1).hom

private theorem cone0_inr :
    HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ cone0 = p := by
  rw [cone0, HigherToposTheory.simplicialJoinStdIso_inr]
  have eq : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  exact congrArg stdSimplex.map eq

/-- Cone `1 ⟶ 1 ⟶ 2` in `Δ[2]` over `p = δ 0`. -/
private def cone1 : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{0}) K ⟶ C :=
  (HigherToposTheory.simplicialJoinStdIso 0 1).hom ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ p

private theorem cone1_inr :
    HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ cone1 = p := by
  rw [cone1, ← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inr,
    ← stdSimplex.map_comp]
  have eq : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  rw [eq, CategoryTheory.Functor.map_id, Category.id_comp]

private def v₀ : (simplicialOvercategory p) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨cone0, cone0_inr⟩

private def v₁ : (simplicialOvercategory p) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨cone1, cone1_inr⟩

private theorem v₀_projection :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) v₀ = cZero := by
  have h := simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm v₀)
  rw [← simplicialOvercategoryVertexEquiv_apply_val] at h
  dsimp only [v₀] at h
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  dsimp only [v₀]
  rw [h']
  dsimp only [cone0]
  rw [HigherToposTheory.simplicialJoinStdIso_inl]
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem v₁_projection :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) v₁ = cOne := by
  have h := simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm v₁)
  rw [← simplicialOvercategoryVertexEquiv_apply_val] at h
  dsimp only [v₁] at h
  rw [Equiv.apply_symm_apply] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  dsimp only [v₁]
  rw [h']
  dsimp only [cone1]
  rw [← Category.assoc, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl,
    ← stdSimplex.map_comp]
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem no_hom_cOne_to_cZero :
    IsEmpty (HomotopyCategory.mk (printedYonedaVertex cOne) ⟶
      HomotopyCategory.mk (printedYonedaVertex cZero)) := by
  refine ⟨fun u ↦ ?_⟩
  let : C.Quasicategory := quasicategory_stdSimplex 2
  let j := printedYonedaEmbedding C
  let : (SSet.uliftFunctor.{1, 0}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨hj⟩ := (printedYonedaEmbedding_isFullyFaithful C).ordinary
  let u' : (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up cOne)) ⟶
      (mapHomotopyCategory j).obj (HomotopyCategory.mk (ULift.up cZero)) := u
  obtain ⟨g, _⟩ := exists_edge_of_homotopyCategory_hom (hj.preimage u')
  have hsrc : g.edge.down 0 = 1 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj C) _⦋0⦌ ↦ v.down 0) g.src_eq
  have htgt : g.edge.down 1 = 0 :=
    congrArg (fun v : (SSet.uliftFunctor.{1, 0}.obj C) _⦋0⦌ ↦ v.down 0) g.tgt_eq
  have hle := stdSimplex.monotone_apply g.edge.down (show (0 : Fin 2) ≤ 1 by decide)
  change (g.edge.down 0 : Fin 3) ≤ g.edge.down 1 at hle
  rw [hsrc, htgt] at hle
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) hle

private theorem vertex_iso_of_areHomotopic {A B : SSet.{1}} {f g : A ⟶ B}
    (h : AreHomotopic f g) (x : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  have he := (mapHomotopyCategory (evalAtVertex x B)).mapIso e
  have h1 : (mapHomotopyCategory (evalAtVertex x B)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv A B f)) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
    congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv f x)
  have h2 : (mapHomotopyCategory (evalAtVertex x B)).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv A B g)) =
      HomotopyCategory.mk (g.app (op ⦋0⦌) x) :=
    congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv g x)
  exact ⟨eqToIso h1.symm ≪≫ he ≪≫ eqToIso h2⟩

/-- Moving witness for HTT Corollary 5.1.6.12: for the nonconstant edge
`p = δ 0 : Δ[1] ⟶ Δ[2]`, the colimit-preserving functor
`F : P(Δ[2]_{/p}) ⟶ P(Δ[2])_{/p'}` extending `f` up to homotopy exists, is
a categorical equivalence, and sends the two representables `j'(v₀)` and
`j'(v₁)` to distinct non-isomorphic objects (with no morphism from
`F(j'(v₁))` to `F(j'(v₀))` in the homotopy category). -/
example :
    p.app (op ⦋0⦌) kZero ≠ p.app (op ⦋0⦌) kOne ∧
    ∃ F : printedPresheaves (simplicialOvercategory p) ⟶
        simplicialOvercategory (printedYonedaDiagram p),
      PresheafUniversalProperty.PreservesSmallColimits F ∧
      AreHomotopic (printedYonedaEmbedding (simplicialOvercategory p) ≫ F)
        (printedYonedaOvercategoryMap p) ∧
      SimplicialMap.IsCategoricalEquivalence F ∧
      F.app (op ⦋0⦌) (printedYonedaVertex v₀) ≠ F.app (op ⦋0⦌) (printedYonedaVertex v₁) ∧
      IsEmpty (HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex v₁)) ⟶
        HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex v₀))) := by
  let : C.Quasicategory := quasicategory_stdSimplex 2
  obtain ⟨F, hF, hHom⟩ := exists_presheafOvercategoryFunctor p
  have hEq : SimplicialMap.IsCategoricalEquivalence F :=
    isCategoricalEquivalence_presheafOvercategoryFunctor p F hF hHom
  obtain ⟨iso0⟩ := vertex_iso_of_areHomotopic hHom (ULift.up v₀)
  obtain ⟨iso1⟩ := vertex_iso_of_areHomotopic hHom (ULift.up v₁)
  let π := simplicialOvercategoryProjection (printedYonedaDiagram p)
  have hproj0 : π.app (op ⦋0⦌) ((printedYonedaOvercategoryMap p).app (op ⦋0⦌) (ULift.up v₀)) =
      printedYonedaVertex cZero := by
    have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) (ULift.up v₀))
      (printedYonedaOvercategoryMap_projection p)
    exact h1.trans (congrArg printedYonedaVertex v₀_projection)
  have hproj1 : π.app (op ⦋0⦌) ((printedYonedaOvercategoryMap p).app (op ⦋0⦌) (ULift.up v₁)) =
      printedYonedaVertex cOne := by
    have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) (ULift.up v₁))
      (printedYonedaOvercategoryMap_projection p)
    exact h1.trans (congrArg printedYonedaVertex v₁_projection)
  have hno : IsEmpty (HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex v₁)) ⟶
      HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex v₀))) := by
    refine ⟨fun u ↦ ?_⟩
    have u' : HomotopyCategory.mk ((printedYonedaOvercategoryMap p).app (op ⦋0⦌) (ULift.up v₁)) ⟶
        HomotopyCategory.mk ((printedYonedaOvercategoryMap p).app (op ⦋0⦌) (ULift.up v₀)) :=
      iso1.inv ≫ u ≫ iso0.hom
    have pu := (mapHomotopyCategory π).map u'
    have pu' : HomotopyCategory.mk (printedYonedaVertex cOne) ⟶
        HomotopyCategory.mk (printedYonedaVertex cZero) :=
      eqToHom (congrArg HomotopyCategory.mk hproj1.symm) ≫ pu ≫
        eqToHom (congrArg HomotopyCategory.mk hproj0)
    exact no_hom_cOne_to_cZero.false pu'
  have hne : F.app (op ⦋0⦌) (printedYonedaVertex v₀) ≠ F.app (op ⦋0⦌) (printedYonedaVertex v₁) := by
    intro h
    exact hno.false (eqToHom (congrArg HomotopyCategory.mk h.symm))
  exact ⟨p_nonconstant, F, hF, hHom, hEq, hne, hno⟩

end
end PresheafOvercategoryEquivalenceExamples
