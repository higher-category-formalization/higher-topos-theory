module

import HigherToposTheory.Chapter5.PresheafRestrictionKanExtension
import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Presheaf restriction Kan extension example (HTT Lemma 5.2.6.7)

We instantiate HTT Lemma 5.2.6.7 on the non-surjective, non-constant face inclusion
`f = stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]` (`0 ↦ 0, 1 ↦ 1`) and the small-colimit-preserving
pushforward functor `H = Pf : P(Δ[1]) ⟶ P(Δ[2])` from Proposition 5.2.6.3
(`exists_presheafRestriction_leftAdjoint f`):

1. The canonical left extension `presheafRestrictionKanExtension f H` has target
   `printedYonedaEmbedding Δ[2] ≫ G ≫ H`, satisfies
   `prismIn_presheafRestrictionKanExtension_toCylinder`, and is a left Kan extension of
   `printedYonedaEmbedding Δ[1] ≫ H` along `ulift.map f`
   (`isLeftKan_presheafRestrictionKanExtension` and `exists_isLeftKan_presheafRestriction_comp`).
2. Non-vacuity and genuine motion:
   - `f` is not surjective on vertices (`2` is outside the vertex image of `f`).
   - `j_C ≫ H` is non-constant: there is a morphism `(j_C ≫ H)(0) ⟶ (j_C ≫ H)(1)` in
     `P(Δ[2]).HomotopyCategory`, and no morphism `(j_C ≫ H)(1) ⟶ (j_C ≫ H)(0)`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.PresheafRestrictionKanExtensionExamples

private abbrev C : SSet.{0} := Δ[1]
private abbrev C' : SSet.{0} := Δ[2]
private abbrev X : SSet.{1} := printedPresheaves C'
private abbrev f : C ⟶ C' := stdSimplex.δ (2 : Fin 3)

private instance : C.Quasicategory := quasicategory_stdSimplex 1
private instance : C'.Quasicategory := quasicategory_stdSimplex 2
private instance : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
private instance : X.Quasicategory := functorSimplicialSet_quasicategory _ _

private abbrev c₀ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev c₁ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev b₀ : C' _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev b₁ : C' _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev b₂ : C' _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2

/-- `f = δ 2 : Δ[1] ⟶ Δ[2]` is not surjective on vertices (`b₂` is missed). -/
theorem vertex_two_not_in_range_f : b₂ ∉ Set.range (f.app (op ⦋0⦌)) := by
  rintro ⟨v, hv⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have h0 := congrArg stdSimplex.obj₀Equiv hv
  rw [Equiv.apply_symm_apply] at h0
  fin_cases i
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

/-- Evaluating a homotopy `AreHomotopic h₁ h₂` at a vertex gives an isomorphism in the
homotopy category of the target quasicategory. -/
private theorem vertexIsoOfAreHomotopic {A B : SSet.{1}} [B.Quasicategory] {h₁ h₂ : A ⟶ B}
    (h : AreHomotopic h₁ h₂) (x : A _⦋0⦌) :
    Nonempty (SSet.HomotopyCategory.mk (h₁.app (op ⦋0⦌) x) ≅
      SSet.HomotopyCategory.mk (h₂.app (op ⦋0⦌) x)) := by
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso h₁ h₂).1 h
  let ev := SSet.mapHomotopyCategory (evalAtVertex x B)
  have h1 : ev.obj (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A B h₁)) =
      SSet.HomotopyCategory.mk (h₁.app (op ⦋0⦌) x) :=
    (SSet.mapHomotopyCategory_obj_mk (evalAtVertex x B) _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv h₁ x))
  have h2 : ev.obj (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A B h₂)) =
      SSet.HomotopyCategory.mk (h₂.app (op ⦋0⦌) x) :=
    (SSet.mapHomotopyCategory_obj_mk (evalAtVertex x B) _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv h₂ x))
  exact ⟨eqToIso h1.symm ≪≫ ev.mapIso e ≪≫ eqToIso h2⟩

/-- There is no morphism `j_{C'}(1) ⟶ j_{C'}(0)` in `hP(Δ[2])`. -/
private theorem no_hom_yoneda_b₁_b₀ :
    IsEmpty (SSet.HomotopyCategory.mk (printedYonedaVertex b₁) ⟶
      SSet.HomotopyCategory.mk (printedYonedaVertex b₀)) := by
  refine ⟨fun φ ↦ ?_⟩
  let L := SSet.uliftFunctor.{1, 0}
  let : (L.obj C').Quasicategory := (quasicategory_ulift_iff C').2 inferInstance
  obtain ⟨hFull⟩ := (printedYonedaEmbedding_isFullyFaithful C').ordinary
  have h1 : (SSet.mapHomotopyCategory (printedYonedaEmbedding C')).obj
      (SSet.HomotopyCategory.mk (ULift.up b₁)) =
      SSet.HomotopyCategory.mk (printedYonedaVertex b₁) :=
    SSet.mapHomotopyCategory_obj_mk _ _
  have h0 : (SSet.mapHomotopyCategory (printedYonedaEmbedding C')).obj
      (SSet.HomotopyCategory.mk (ULift.up b₀)) =
      SSet.HomotopyCategory.mk (printedYonedaVertex b₀) :=
    SSet.mapHomotopyCategory_obj_mk _ _
  let ψ : SSet.HomotopyCategory.mk (ULift.up b₁) ⟶
      SSet.HomotopyCategory.mk (ULift.up b₀) :=
    hFull.preimage (eqToHom h1 ≫ φ ≫ eqToHom h0.symm)
  let e := uliftStdIso.{0, 1} ⦋2⦌
  let χ := (SSet.mapHomotopyCategory e.hom).map ψ
  have he1 : (SSet.mapHomotopyCategory e.hom).obj
      (SSet.HomotopyCategory.mk (X := L.obj C') (ULift.up b₁)) =
      SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :=
    (SSet.mapHomotopyCategory_obj_mk e.hom (ULift.up b₁)).trans
      (congrArg SSet.HomotopyCategory.mk (by apply stdSimplex.obj₀Equiv.injective; rfl))
  have he0 : (SSet.mapHomotopyCategory e.hom).obj
      (SSet.HomotopyCategory.mk (X := L.obj C') (ULift.up b₀)) =
      SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :=
    (SSet.mapHomotopyCategory_obj_mk e.hom (ULift.up b₀)).trans
      (congrArg SSet.HomotopyCategory.mk (by apply stdSimplex.obj₀Equiv.injective; rfl))
  have hle := le_of_hom_homotopyCategory_stdSimplex (eqToHom he1.symm ≫ χ ≫ eqToHom he0)
  exact absurd hle (by decide)

/-- Non-vacuous witness of HTT Lemma 5.2.6.7 on `f = δ 2 : Δ[1] ⟶ Δ[2]` and its
pushforward functor `H : P(Δ[1]) ⟶ P(Δ[2])`: both the canonical and existential forms hold,
and the base diagram `j_C ≫ H` exhibits genuine non-constant motion. -/
theorem presheafRestrictionKanExtension_example :
    ∃ H : printedPresheaves C ⟶ X,
      (presheafRestrictionKanExtension f H).IsLeftKan ∧
      (presheafRestrictionKanExtension f H).target =
        printedYonedaEmbedding C' ≫
          (pre ((SSet.uliftFunctor.{1, 0}).map (opFunctor.map f))).app spaces.{0} ≫ H ∧
      LeftExtensionCylinder.prismIn ((SSet.uliftFunctor.{1, 0}).map f) ≫
          (presheafRestrictionKanExtension f H).toCylinder =
        (printedYonedaNaturality f).h ≫ H ∧
      (∃ E : LeftExtension ((SSet.uliftFunctor.{1, 0}).map f) (printedYonedaEmbedding C ≫ H),
        E.target = printedYonedaEmbedding C' ≫
          (pre ((SSet.uliftFunctor.{1, 0}).map (opFunctor.map f))).app spaces.{0} ≫ H ∧
        E.IsLeftKan) ∧
      Nonempty (SSet.HomotopyCategory.mk ((printedYonedaEmbedding C ≫ H).app (op ⦋0⦌) (ULift.up c₀)) ⟶
        SSet.HomotopyCategory.mk ((printedYonedaEmbedding C ≫ H).app (op ⦋0⦌) (ULift.up c₁))) ∧
      IsEmpty (SSet.HomotopyCategory.mk ((printedYonedaEmbedding C ≫ H).app (op ⦋0⦌) (ULift.up c₁)) ⟶
        SSet.HomotopyCategory.mk ((printedYonedaEmbedding C ≫ H).app (op ⦋0⦌) (ULift.up c₀))) := by
  obtain ⟨H, _, hH, hYon⟩ := exists_presheafRestriction_leftAdjoint f
  refine ⟨H, isLeftKan_presheafRestrictionKanExtension f H hH,
    presheafRestrictionKanExtension_target f H,
    prismIn_presheafRestrictionKanExtension_toCylinder f H,
    exists_isLeftKan_presheafRestriction_comp f H hH, ?_, ?_⟩
  · let edge01 : Edge (X := C) c₀ c₁ := Edge.mk (SSet.yonedaEquiv (𝟙 C))
      (by apply stdSimplex.obj₀Equiv.injective; rfl)
      (by apply stdSimplex.obj₀Equiv.injective; rfl)
    let uedge : Edge (X := (SSet.uliftFunctor.{1, 0}).obj C) (ULift.up c₀) (ULift.up c₁) :=
      { edge := ULift.up edge01.edge
        src_eq := congrArg ULift.up edge01.src_eq
        tgt_eq := congrArg ULift.up edge01.tgt_eq }
    exact ⟨SSet.HomotopyCategory.homMk (uedge.map (printedYonedaEmbedding C ≫ H))⟩
  · obtain ⟨e0⟩ := vertexIsoOfAreHomotopic hYon (ULift.up c₀)
    obtain ⟨e1⟩ := vertexIsoOfAreHomotopic hYon (ULift.up c₁)
    have hf0 : ((SSet.uliftFunctor.{1, 0}).map f ≫ printedYonedaEmbedding C').app (op ⦋0⦌)
        (ULift.up c₀) = printedYonedaVertex b₀ := by
      have : f.app (op ⦋0⦌) c₀ = b₀ := by apply stdSimplex.obj₀Equiv.injective; rfl
      exact congrArg printedYonedaVertex this
    have hf1 : ((SSet.uliftFunctor.{1, 0}).map f ≫ printedYonedaEmbedding C').app (op ⦋0⦌)
        (ULift.up c₁) = printedYonedaVertex b₁ := by
      have : f.app (op ⦋0⦌) c₁ = b₁ := by apply stdSimplex.obj₀Equiv.injective; rfl
      exact congrArg printedYonedaVertex this
    refine ⟨fun φ ↦ no_hom_yoneda_b₁_b₀.false
      (eqToHom (congrArg SSet.HomotopyCategory.mk hf1.symm) ≫ e1.inv ≫ φ ≫ e0.hom ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hf0))⟩

end HigherToposTheory.PresheafRestrictionKanExtensionExamples

end
