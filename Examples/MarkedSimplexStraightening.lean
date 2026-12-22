module

import HigherToposTheory.Chapter3.MarkedSimplexStraighteningQuillen
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CartesianComposition
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
Non-constant moving examples for HTT Corollary 3.2.1.16, Lemmas 3.2.3.2–3.2.3.3,
and Proposition 3.2.3.4 over the standard 1-simplex `Δ[1]`.

1. Take the non-constant diagram `D : (Fin 2)ᵒᵖ ⥤ SSet.{0}` with `D(1) = Δ[0]`,
   `D(0) = Δ[1]`, and transition map `δ 1 : Δ[0] ⟶ Δ[1]` (hitting vertex `0` and
   missing vertex `1` of `Δ[1]`). We verify that the two fibers are genuinely
   distinct, the transition is non-surjective, and the fiber comparison
   `ψ_i^{M^♮(D)} : T((M^♮(D))_i) ⟶ St⁺_{Δ[1]}(M^♮(D))(i)` is an absolute
   Cartesian equivalence at both vertices `0` and `1` (HTT Lemma 3.2.3.3), alongside
   the last-coface pushout decomposition and last-coface retraction equivalence.
2. For the non-constant diagram `D_iso : (Fin 2)ᵒᵖ ⥤ SSet.{0}` with
   `D_iso(1) = coherentIso` and `D_iso(0) = Δ[0]`, the projection
   `M^♮(D_iso) ⟶ Δ[1]♯` is a Cartesian equivalence whose image under `St⁺_{Δ[1]}`
   is an objectwise Cartesian equivalence (HTT Corollary 3.2.1.16).
3. On `Δ[1]`, we witness the Quillen equivalence `(St⁺_{Δ[1]}, Un⁺_{Δ[1]})`
   (HTT Proposition 3.2.3.4) and unstraightening detection of objectwise Cartesian
   equivalences between projectively fibrant diagrams (HTT Lemma 3.2.3.2).
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.MarkedSimplexStraighteningExamples

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev interval : SSet.{0} := Δ[1]

private def reverseIndex : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

/-- Non-constant transition `Δ[0] ⟶ Δ[1]` picking vertex `0` of `Δ[1]`. -/
private abbrev leftEndpoint : point ⟶ interval := stdSimplex.δ (1 : Fin 2)

/-- Non-constant diagram over `Δ[1]` with `D(1) = Δ[0]`, `D(0) = Δ[1]`, and
transition `D(0 ≤ 1) = δ 1 : Δ[0] ⟶ Δ[1]`. -/
private abbrev movingDiagram : (Fin 2)ᵒᵖ ⥤ SSet.{0} :=
  reverseIndex ⋙ ComposableArrows.mk₁ leftEndpoint

/-- The two vertices of `D(0) = Δ[1]` are distinct, and the transition from `D(1) = Δ[0]`
hits vertex `0` while missing vertex `1`. -/
theorem movingDiagram_nontrivial :
    let v0 : (movingDiagram.obj (op (0 : Fin 2))) _⦋0⦌ := stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    let v1 : (movingDiagram.obj (op (0 : Fin 2))) _⦋0⦌ := stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    let u : (movingDiagram.obj (op (1 : Fin 2))) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
    v0 ≠ v1 ∧
      (movingDiagram.map (homOfLE (Fin.zero_le (1 : Fin 2))).op).app (op ⦋0⦌) u = v0 ∧
      ∀ x : (movingDiagram.obj (op (1 : Fin 2))) _⦋0⦌,
        (movingDiagram.map (homOfLE (Fin.zero_le (1 : Fin 2))).op).app (op ⦋0⦌) x ≠ v1 := by
  intro v0 v1 u
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun x ↦ ((stdSimplex.objEquiv x).toOrderHom (0 : Fin 1)).val) h
    simp only [v0, v1, Equiv.apply_symm_apply] at h0
    exact absurd h0 (by decide)
  · apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k
    decide
  · intro x hx
    have h0 := congrArg (fun y ↦ ((stdSimplex.objEquiv y).toOrderHom (0 : Fin 1)).val) hx
    have hx' : x = u := stdSimplex.objEquiv.injective (by
      ext k
      have h1 := ((stdSimplex.objEquiv x).toOrderHom k).isLt
      have h2 := ((stdSimplex.objEquiv u).toOrderHom k).isLt
      change ((stdSimplex.objEquiv x).toOrderHom k).val = ((stdSimplex.objEquiv u).toOrderHom k).val
      dsimp only [SimplexCategory.len_mk] at h1 h2
      omega)
    subst hx'
    simp only [v1, Equiv.apply_symm_apply] at h0
    have hL : ((stdSimplex.objEquiv
        ((movingDiagram.map (homOfLE (Fin.zero_le (1 : Fin 2))).op).app (op ⦋0⦌) u)).toOrderHom
        (0 : Fin 1)).val = 0 := by
      decide
    rw [hL] at h0
    exact absurd h0 (by decide)

/-- HTT Lemma 3.2.3.3 witnessed at both vertices of the non-constant mapping simplex
`M^♮(movingDiagram)` over `Δ[1]`, together with its last-coface pushout decomposition and
retraction equivalence. -/
example :
    MarkedSSet.absoluteCartesianEquivalences
        (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj interval))
          (cartesianMappingSimplexVertexMap (0 : Fin 2))
          (markedCartesianMappingSimplexOver movingDiagram)) ∧
      MarkedSSet.absoluteCartesianEquivalences
        (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj interval))
          (cartesianMappingSimplexVertexMap (1 : Fin 2))
          (markedCartesianMappingSimplexOver movingDiagram)) ∧
      IsPushout (markedFlatSimplexLastCoface (movingDiagram.obj (op (Fin.last 1))) 0)
        (markedMappingSimplexLastFaceFinalMap movingDiagram)
        (markedMappingSimplexFinalProductOver movingDiagram)
        (markedMappingSimplexLastCofaceMap movingDiagram) ∧
      MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj interval))).map
            (markedFlatSimplexLastCoface point 0))
          (vertexLabel (𝟙 (coherentRealization.obj interval))
            (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 1).castSucc)))) :=
  ⟨markedStraighteningFiberComparison_mappingSimplex_cartesianEquivalence 1 movingDiagram 0,
    markedStraighteningFiberComparison_mappingSimplex_cartesianEquivalence 1 movingDiagram 1,
    isPushout_markedCartesianMappingSimplex_lastCoface movingDiagram,
    retraction_face_straightening_cartesianEquivalence 0 point 0⟩

/-- Second non-constant diagram over `Δ[1]` with distinct fibers `D_iso(1) = coherentIso`
(2 vertices) and `D_iso(0) = Δ[0]` (1 vertex). -/
private abbrev isoCollapse : (coherentIso : SSet.{0}) ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev isoDiagram : (Fin 2)ᵒᵖ ⥤ SSet.{0} := reverseIndex ⋙ ComposableArrows.mk₁ isoCollapse

private theorem isoDiagram_quasiEquivalence :
    IsCartesianMappingSimplexQuasiEquivalence isoDiagram (𝟙 interval)
      (cartesianMappingSimplexProjection isoDiagram) := by
  refine ⟨cartesianFibrations.id_mem _, Category.comp_id _, ?_, ?_⟩
  · intro e _
    exact HigherToposTheory.isCartesianEdge_of_isIso (𝟙 interval)
      (e ≫ cartesianMappingSimplexProjection isoDiagram)
  · intro i
    let f := cartesianMappingSimplexFiberComparison isoDiagram (𝟙 interval)
      (cartesianMappingSimplexProjection isoDiagram) (Category.comp_id _) i
    let v : point ⟶ interval := cartesianMappingSimplexVertexMap i
    have : IsIso (pullback.snd (𝟙 interval) v) :=
      (IsPullback.of_hasPullback (𝟙 interval) v).isIso_snd_of_isIso
    have hf : f ≫ pullback.snd (𝟙 interval) v =
        stdSimplex.isTerminalObj₀.from (isoDiagram.obj (op i)) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    apply categoricalEquivalences.of_postcomp f (pullback.snd (𝟙 interval) v)
      (categoricalEquivalences.of_isIso _)
    rw [hf]
    fin_cases i
    · change categoricalEquivalences (stdSimplex.isTerminalObj₀.from point)
      rw [show stdSimplex.isTerminalObj₀.from point = 𝟙 point from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact categoricalEquivalences.id_mem _
    · change categoricalEquivalences isoCollapse
      let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{0})
      have hc : isoCollapse = terminal.from coherentIso ≫ e.hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hc]
      exact categoricalEquivalences.comp_mem _ _
        (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
        (categoricalEquivalences.of_isIso _)

/-- HTT Corollary 3.2.1.16 witnessed on the non-constant Cartesian equivalence
`M^♮(isoDiagram) ⟶ Δ[1]♯` over `Δ[1]`. -/
example :
    MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences
      (coherentRealization.obj interval)
      ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj interval))).map
        (markedCartesianMappingSimplexComparison isoDiagram_quasiEquivalence)) :=
  coherentMarkedStraightening_map_objectwiseCartesianEquivalence
    (𝟙 (coherentRealization.obj interval))
    (markedCartesianMappingSimplexComparison isoDiagram_quasiEquivalence)
    (isCartesianEquivalence_markedCartesianMappingSimplexComparison isoDiagram_quasiEquivalence)

/-- HTT Proposition 3.2.3.4 and HTT Lemma 3.2.3.2 witnessed over `Δ[1]`:
`(St⁺_{Δ[1]}, Un⁺_{Δ[1]})` is a Quillen equivalence, and for any morphism `p : F ⟶ G`
between projectively fibrant diagrams on `ℭ[Δ[1]]`, if `Un⁺_{Δ[1]}(p)` is a Cartesian
equivalence over `Δ[1]` then `p` is an objectwise Cartesian equivalence. -/
example :
    (∃ (M : ModelCategory (MarkedSSetOver interval))
        (N : ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj interval))),
        letI := M
        letI := N
        ∃ h : IsQuillenAdjunction
            (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj interval))),
          h.leftDerived.IsEquivalence) ∧
      (∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj interval)},
        F.IsProjectivelyFibrant → G.IsProjectivelyFibrant →
        ∀ p : F ⟶ G,
          MarkedSSet.IsCartesianEquivalence
            ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj interval))).map p) →
          MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences
            (coherentRealization.obj interval) p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, N, _, _, _, _, _, _, h, he⟩ :=
      exists_quillenEquivalence_markedSimplexStraightening.{0} 1
    exact ⟨M, N, h, he⟩
  · intro F G hF hG p hp
    have hEss : SimplicialFunctor.IsEssentiallySurjective (𝟙 (coherentRealization.obj interval)) :=
      ⟨fun x ↦ ⟨x, ⟨eqToIso rfl⟩⟩⟩
    exact isObjectwiseCartesianEquivalence_of_unstraightening
      (𝟙 (coherentRealization.obj interval)) hEss hF hG p hp

end

end HigherToposTheory.MarkedSimplexStraighteningExamples
