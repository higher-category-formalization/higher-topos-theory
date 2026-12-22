module

import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Presheaf colimit adjunction example (HTT Corollary 5.2.6.5 and Proposition 5.2.6.3)

We instantiate HTT Proposition 5.2.6.3 and Corollary 5.2.6.5 on the non-surjective,
non-constant face inclusion `ι = stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]` (`0 ↦ 0, 1 ↦ 1`):

- `C := Δ[1]` (small quasicategory) and `D := printedPresheaves Δ[2]` (a locally small
  quasicategory admitting all small colimits, distinct from `P(C)`).
- `F : P(Δ[1]) ⟶ P(Δ[2])` is the colimit-preserving left adjoint to presheaf restriction
  along `ι` from Proposition 5.2.6.3 (`exists_presheafRestriction_leftAdjoint`).
- `G := locallySmallYonedaEmbedding D _ ≫ pre((j_C ≫ F).op) : P(Δ[2]) ⟶ P(Δ[1])`.

We verify:
1. `IsQuasicategoryLeftAdjoint F G` and for any unit `η`, the whiskered transformation
   `η.whiskeredLeftExtension (printedYonedaEmbedding C) F` is a left Kan extension of
   `j_C ≫ F` along itself (Corollary 5.2.6.5).
2. `G` is homotopic to presheaf restriction along `ι`.
3. Genuine non-constancy / motion of both `F` and `G`: there is a morphism
   `F(j_C(0)) ⟶ F(j_C(1))` in `D.HomotopyCategory`, no morphism in the reverse direction
   `F(j_C(1)) ⟶ F(j_C(0))` (so `F(j_C(0))` and `F(j_C(1))` are non-isomorphic), and
   likewise `G(j_B(0))` and `G(j_B(1))` are non-isomorphic in `P(Δ[1]).HomotopyCategory`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.PresheafColimitAdjunctionExamples

private abbrev C : SSet.{0} := Δ[1]
private abbrev B : SSet.{0} := Δ[2]
private abbrev D : SSet.{1} := printedPresheaves B
private abbrev ι : C ⟶ B := stdSimplex.δ (2 : Fin 3)

private instance : C.Quasicategory := quasicategory_stdSimplex 1
private instance : B.Quasicategory := quasicategory_stdSimplex 2
private instance : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
private instance : D.Quasicategory := functorSimplicialSet_quasicategory _ _

private abbrev c₀ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev c₁ : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev b₀ : B _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev b₁ : B _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem ι_c₀ : ι.app (op ⦋0⦌) c₀ = b₀ := by
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem ι_c₁ : ι.app (op ⦋0⦌) c₁ = b₁ := by
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- Evaluating a homotopy `AreHomotopic h₁ h₂` at a vertex gives an isomorphism in the
homotopy category of the target quasicategory. -/
private theorem vertexIsoOfAreHomotopic {X Y : SSet.{1}} [Y.Quasicategory] {h₁ h₂ : X ⟶ Y}
    (h : AreHomotopic h₁ h₂) (x : X _⦋0⦌) :
    Nonempty (SSet.HomotopyCategory.mk (h₁.app (op ⦋0⦌) x) ≅
      SSet.HomotopyCategory.mk (h₂.app (op ⦋0⦌) x)) := by
  let : ((ihom X).obj Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso h₁ h₂).1 h
  let ev := SSet.mapHomotopyCategory (evalAtVertex x Y)
  have h1 : ev.obj (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv X Y h₁)) =
      SSet.HomotopyCategory.mk (h₁.app (op ⦋0⦌) x) :=
    (SSet.mapHomotopyCategory_obj_mk (evalAtVertex x Y) _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv h₁ x))
  have h2 : ev.obj (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv X Y h₂)) =
      SSet.HomotopyCategory.mk (h₂.app (op ⦋0⦌) x) :=
    (SSet.mapHomotopyCategory_obj_mk (evalAtVertex x Y) _).trans
      (congrArg SSet.HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv h₂ x))
  exact ⟨eqToIso h1.symm ≪≫ ev.mapIso e ≪≫ eqToIso h2⟩

/-- There is no morphism `j_B(1) ⟶ j_B(0)` in `hP(Δ[2])`. -/
private theorem no_hom_yoneda_b₁_b₀ :
    IsEmpty (SSet.HomotopyCategory.mk (printedYonedaVertex b₁) ⟶
      SSet.HomotopyCategory.mk (printedYonedaVertex b₀)) := by
  refine ⟨fun φ ↦ ?_⟩
  let L := SSet.uliftFunctor.{1, 0}
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨hFull⟩ := (printedYonedaEmbedding_isFullyFaithful B).ordinary
  have h1 : (SSet.mapHomotopyCategory (printedYonedaEmbedding B)).obj
      (SSet.HomotopyCategory.mk (ULift.up b₁)) =
      SSet.HomotopyCategory.mk (printedYonedaVertex b₁) :=
    SSet.mapHomotopyCategory_obj_mk _ _
  have h0 : (SSet.mapHomotopyCategory (printedYonedaEmbedding B)).obj
      (SSet.HomotopyCategory.mk (ULift.up b₀)) =
      SSet.HomotopyCategory.mk (printedYonedaVertex b₀) :=
    SSet.mapHomotopyCategory_obj_mk _ _
  let ψ : SSet.HomotopyCategory.mk (ULift.up b₁) ⟶
      SSet.HomotopyCategory.mk (ULift.up b₀) :=
    hFull.preimage (eqToHom h1 ≫ φ ≫ eqToHom h0.symm)
  let e := uliftStdIso.{0, 1} ⦋2⦌
  let χ := (SSet.mapHomotopyCategory e.hom).map ψ
  have he1 : (SSet.mapHomotopyCategory e.hom).obj
      (SSet.HomotopyCategory.mk (X := L.obj B) (ULift.up b₁)) =
      SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :=
    (SSet.mapHomotopyCategory_obj_mk e.hom (ULift.up b₁)).trans
      (congrArg SSet.HomotopyCategory.mk (by apply stdSimplex.obj₀Equiv.injective; rfl))
  have he0 : (SSet.mapHomotopyCategory e.hom).obj
      (SSet.HomotopyCategory.mk (X := L.obj B) (ULift.up b₀)) =
      SSet.HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :=
    (SSet.mapHomotopyCategory_obj_mk e.hom (ULift.up b₀)).trans
      (congrArg SSet.HomotopyCategory.mk (by apply stdSimplex.obj₀Equiv.injective; rfl))
  have hle := le_of_hom_homotopyCategory_stdSimplex (eqToHom he1.symm ≫ χ ≫ eqToHom he0)
  exact absurd hle (by decide)

/-- A genuinely moving (nonconstant) witness for HTT Proposition 5.2.6.3 and
Corollary 5.2.6.5 on `ι = δ 2 : Δ[1] ⟶ Δ[2]`. Both the left adjoint `F : P(Δ[1]) ⟶ P(Δ[2])`
and the Yoneda-restriction right adjoint `G : P(Δ[2]) ⟶ P(Δ[1])` separate `0` and `1`
up to equivalence, and `F` sends the forward edge `0 → 1` to a non-invertible morphism. -/
example :
    ∃ (F : printedPresheaves C ⟶ D),
      let G := locallySmallYonedaEmbedding D (locallySmall_printedPresheaves B) ≫
        (pre (opFunctor.map (printedYonedaEmbedding C ≫ F))).app spaces.{0}
      PresheafUniversalProperty.PreservesSmallColimits F ∧
      IsQuasicategoryLeftAdjoint F G ∧
      (∃ η : AdjunctionUnitTransformation F G,
        η.IsUnit ∧ (η.whiskeredLeftExtension (printedYonedaEmbedding C) F).IsLeftKan) ∧
      AreHomotopic G ((pre ((SSet.uliftFunctor.{1, 0}).map (opFunctor.map ι))).app spaces.{0}) ∧
      Nonempty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀)) ⟶
        SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁))) ∧
      IsEmpty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁)) ⟶
        SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀))) ∧
      ¬ Nonempty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀)) ≅
        SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁))) ∧
      ¬ Nonempty (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex b₀)) ≅
        SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex b₁))) := by
  obtain ⟨F, hAdjRes, hF, hYon⟩ := exists_presheafRestriction_leftAdjoint ι
  let G := locallySmallYonedaEmbedding D (locallySmall_printedPresheaves B) ≫
    (pre (opFunctor.map (printedYonedaEmbedding C ≫ F))).app spaces.{0}
  obtain ⟨hAdj, hKan⟩ :=
    presheafColimitAdjunction_locallySmallYonedaEmbedding (locallySmall_printedPresheaves B) F hF
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 hAdj
  let L := SSet.uliftFunctor.{1, 0}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  -- Identify `F(j_C(c₀)) ≅ j_B(b₀)` and `F(j_C(c₁)) ≅ j_B(b₁)` in `D.HomotopyCategory`.
  obtain ⟨e₀⟩ := vertexIsoOfAreHomotopic hYon (ULift.up c₀)
  obtain ⟨e₁⟩ := vertexIsoOfAreHomotopic hYon (ULift.up c₁)
  have hF₀ : SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀)) ≅
      SSet.HomotopyCategory.mk (printedYonedaVertex b₀) :=
    e₀ ≪≫ eqToIso (congrArg (fun v ↦ SSet.HomotopyCategory.mk (printedYonedaVertex v)) ι_c₀)
  have hF₁ : SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁)) ≅
      SSet.HomotopyCategory.mk (printedYonedaVertex b₁) :=
    e₁ ≪≫ eqToIso (congrArg (fun v ↦ SSet.HomotopyCategory.mk (printedYonedaVertex v)) ι_c₁)
  -- Forward morphism `F(j_C(0)) ⟶ F(j_C(1))` from the nondegenerate edge of `Δ[1]`.
  have hFwd : Nonempty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀)) ⟶
      SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁))) := by
    let edgeL : (L.obj C).Edge (ULift.up c₀) (ULift.up c₁) :=
      { edge := ULift.up (SSet.yonedaEquiv (𝟙 C))
        src_eq := congrArg ULift.up (by apply stdSimplex.obj₀Equiv.injective; rfl)
        tgt_eq := congrArg ULift.up (by apply stdSimplex.obj₀Equiv.injective; rfl) }
    exact ⟨SSet.HomotopyCategory.homMk (edgeL.map (printedYonedaEmbedding C ≫ F))⟩
  -- No backward morphism `F(j_C(1)) ⟶ F(j_C(0))`.
  have hNoBwd : IsEmpty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁)) ⟶
      SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀))) :=
    ⟨fun φ ↦ no_hom_yoneda_b₁_b₀.false (hF₁.inv ≫ φ ≫ hF₀.hom)⟩
  -- Hence `F(j_C(0))` and `F(j_C(1))` are not isomorphic.
  have hFNonIso : ¬ Nonempty (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₀)) ≅
      SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁))) :=
    fun ⟨e⟩ ↦ hNoBwd.false e.inv
  -- Using the adjunction `F ⊣ G` on homotopy categories, `G(j_B(0))` and `G(j_B(1))` are not isomorphic.
  have hGNonIso : ¬ Nonempty (SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex b₀)) ≅
      SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex b₁))) := by
    rintro ⟨eG⟩
    obtain ⟨adj⟩ := hAdj.nonempty_adjunction
    have hObjF : (SSet.mapHomotopyCategory F).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex c₁)) =
        SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (printedYonedaVertex c₁)) :=
      SSet.mapHomotopyCategory_obj_mk F _
    have hObjG₀ : (SSet.mapHomotopyCategory G).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex b₀)) =
        SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex b₀)) :=
      SSet.mapHomotopyCategory_obj_mk G _
    have hObjG₁ : (SSet.mapHomotopyCategory G).obj
        (SSet.HomotopyCategory.mk (printedYonedaVertex b₁)) =
        SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (printedYonedaVertex b₁)) :=
      SSet.mapHomotopyCategory_obj_mk G _
    let u₁ : SSet.HomotopyCategory.mk (printedYonedaVertex c₁) ⟶
        (SSet.mapHomotopyCategory G).obj (SSet.HomotopyCategory.mk (printedYonedaVertex b₁)) :=
      adj.homEquiv _ _ (eqToHom hObjF ≫ hF₁.hom)
    let u₀ : SSet.HomotopyCategory.mk (printedYonedaVertex c₁) ⟶
        (SSet.mapHomotopyCategory G).obj (SSet.HomotopyCategory.mk (printedYonedaVertex b₀)) :=
      u₁ ≫ eqToHom hObjG₁ ≫ eG.inv ≫ eqToHom hObjG₀.symm
    let bad : SSet.HomotopyCategory.mk (printedYonedaVertex b₁) ⟶
        SSet.HomotopyCategory.mk (printedYonedaVertex b₀) :=
      hF₁.inv ≫ eqToHom hObjF.symm ≫ (adj.homEquiv _ _).symm u₀
    exact no_hom_yoneda_b₁_b₀.false bad
  exact ⟨F, hF, hAdj, ⟨η, hη, hKan η hη⟩, hAdj.areHomotopic_rightAdjoint hAdjRes,
    hFwd, hNoBwd, hFNonIso, hGNonIso⟩

end HigherToposTheory.PresheafColimitAdjunctionExamples
