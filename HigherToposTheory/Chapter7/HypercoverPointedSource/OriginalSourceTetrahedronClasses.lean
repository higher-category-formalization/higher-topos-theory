module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConeTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTetrahedronEvaluation
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativeTrianglePointEvaluation
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictTetrahedronSide

/-! The strict fourth face of the actual source tetrahedron contributes
an identity in the evaluated native path square. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev nativeBoundary (t : (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1}) :=
  (boundary 3).ι ≫ t ≫ nativeNerveChart.{u}

private theorem homMk_comp_of_fourth_degenerate {S : SSet.{u}} {x y z w : S _⦋0⦌}
    (e : Edge x y) (f : Edge y w) (g : Edge x z) (k : Edge z w)
    (h : homMk e ≫ homMk f = homMk g ≫ homMk k)
    (hk : k.edge = (Edge.id z).edge) :
    ∃ he : w = z, homMk e ≫ homMk (f.ofEq rfl he) = homMk g := by
  have he : w = z := k.tgt_eq.symm.trans (hk ▸ (Edge.id z).tgt_eq)
  refine ⟨he, ?_⟩
  subst w
  have hki : k = Edge.id z := Edge.ext hk
  subst k
  have hf : f.ofEq rfl rfl = f := Edge.ext rfl
  rw [hf]
  simpa only [HomotopyCategory.homMk_id, Category.comp_id] using h

private def NativeSourceTetrahedronPathEquation
    (t : (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1})
    (p : (V (nativeBoundary t) 0).obj _⦋0⦌) : Prop :=
    let B := nativeBoundary t
    let E : endpointHom B ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj (V B 3).obj :=
      (SSet.uliftFunctor.{u + 2, u + 1}).map (evalAtVertex p (V B 3).obj)
    let M := endpointHom B
    let a := M.δ 1 (sideSimplex B 1 0)
    let b := M.δ 0 (sideSimplex B 1 0)
    let c := M.δ 1 (sideSimplex B 1 1)
    let e := M.δ 0 (sideSimplex B 1 1)
    let f : Edge a b := Edge.mk (sideSimplex B 1 0) rfl rfl
    let g : Edge b e := Edge.mk (sideSimplex B 0 1) (sideCorner B 1 0) (sideCorner B 1 1)
    let j : Edge a c := Edge.mk (sideSimplex B 0 0) (sideCorner B 0 0) (sideCorner B 0 1)
    ∃ he : (E.app (op ⦋0⦌) e).down = (E.app (op ⦋0⦌) c).down,
      homMk (edgeULiftDown (f.map E)) ≫ homMk ((edgeULiftDown (g.map E)).ofEq rfl he) =
        homMk (edgeULiftDown (j.map E))

/-- After evaluation, the two nonconstant sides of the actual strict-stage
tetrahedron compose to its direct side. The fourth side is the identity
at the same Kan point. -/
private theorem nativeBoundary_evaluate_strict_square
    (t : (Δ[3] : SSet.{u + 2}) ⟶ spaces.{u + 1})
    (d : ComposableArrows KanCat.{u + 1} 2)
    (hd : SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ t) =
      (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d)
    (p : (V (nativeBoundary t) 0).obj _⦋0⦌) :
    NativeSourceTetrahedronPathEquation t p := by
  let B := nativeBoundary t
  let E : endpointHom B ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj (V B 3).obj :=
    (SSet.uliftFunctor.{u + 2, u + 1}).map (evalAtVertex p (V B 3).obj)
  let : (endpointHom B).KanComplex :=
    (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom (V B 0) (V B 3))
  have hB : CoherentNerveTetrahedronCommutes B :=
    (exists_nerveTetrahedron_iff_coherentNerveTetrahedronCommutes B).1
      ⟨⟨t ≫ nativeNerveChart.{u}, rfl⟩⟩
  have hp := evaluatedTetrahedron_commutes B hB p
  dsimp only [NativeSourceTetrahedronPathEquation] at hp ⊢
  apply homMk_comp_of_fourth_degenerate _ _ _ _ hp
  obtain ⟨q, hq⟩ := nativeTetrahedronSide_constant_of_strict t (3 : Fin 4) d hd
  change coherentNerveTetrahedronSide B 1 1 = SSet.const q at hq
  have he : sideSimplex B 1 1 = (Edge.id q).edge := by
    change SSet.yonedaEquiv (coherentNerveTetrahedronSide B 1 1) = _
    rw [hq, yonedaEquiv_const_path]
  have hc : (endpointHom B).δ 1 (sideSimplex B 1 1) = q := he ▸ (Edge.id q).src_eq
  have hm := congrArg (fun y => (E.app (op ⦋1⦌) y).down) he
  change _ = (Edge.id ((E.app (op ⦋0⦌) ((endpointHom B).δ 1 (sideSimplex B 1 1))).down)).edge
  have hId : ((E.app (op ⦋1⦌) (Edge.id q).edge)).down =
      (Edge.id ((E.app (op ⦋0⦌) q).down)).edge :=
    congrArg ULift.down (SSet.σ_naturality_apply E 0 q)
  exact hm.trans (hId.trans (congrArg
    (fun w => (Edge.id ((E.app (op ⦋0⦌) w).down)).edge) hc.symm))

open HoyoisLocalizedComparison HypercoverIndex

/-- The original refinement pair inherits the evaluated path equation on
the very tetrahedron whose faces are the three original cone triangles. -/
theorem exists_originalSourceTetrahedron_pathEquation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    {a b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : a ⟶ b) (s : b ⟶ c) (K : KanCat.{u}) :
    ∃ σ : spaces.{u + 1} _⦋3⦌,
      spaces.{u + 1}.δ 0 σ = (originalSourceConeTriangle K r).simplex ∧
      spaces.{u + 1}.δ 1 σ = (originalSourceConeTriangle K (r ≫ s)).simplex ∧
      spaces.{u + 1}.δ 2 σ = (originalSourceConeTriangle K s).simplex ∧
      ∀ p, NativeSourceTetrahedronPathEquation (SSet.yonedaEquiv.symm σ) p := by
  obtain ⟨σ, h₀, h₁, h₂, h₃⟩ := exists_originalSourceConeTetrahedron r s K
  obtain ⟨d, hd⟩ := refinementPair_value_strict r s K
  have hs : SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ SSet.yonedaEquiv.symm σ) =
      (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h₃, hd]
  exact ⟨σ, h₀, h₁, h₂, nativeBoundary_evaluate_strict_square _ d hs⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
