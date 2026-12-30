module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpPointHomotopy
public import HigherToposTheory.Chapter3.MarkedSharpHomotopyDetection
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
import all HigherToposTheory.Chapter3.MarkedPresheafSharpPointHomotopy
import all HigherToposTheory.Chapter3.MarkedSharpHomotopyDetection
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import all HigherToposTheory.Chapter3.MarkedPresheafHomotopyCartesianIso

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {D : SmallSimplicialCategory.{u}}

private theorem markedSharpPoint_precomp_homotopyTests
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hPF : fibrations (MarkedSimplicialPresheafDiagram D) = projectiveFibrations D)
    {X Y G : MarkedSimplicialPresheafDiagram D} [IsCofibrant X] [IsCofibrant Y] [IsFibrant G]
    (f : X ⟶ Y) (hf : simplicialGeometricWeakEquivalences (markedSharpEndPrecomp f G)) :
    (∀ b : X ⟶ G, ∃ a : Y ⟶ G, LeftHomotopyRel (f ≫ a) b) ∧
      (∀ a b : Y ⟶ G, LeftHomotopyRel (f ≫ a) (f ≫ b) → LeftHomotopyRel a b) := by
  let A := markedSharpDiagramEnd Y G
  let B := markedSharpDiagramEnd X G
  let k : A ⟶ B := markedSharpEndPrecomp f G
  let P := (Δ[0] : SSet.{u})
  let EX := markedSharpVertexFamily X G
  let EY := markedSharpVertexFamily Y G
  let : A.KanComplex := markedSharpDiagramEnd_kan_of_model hPC hPF G Y
  let : B.KanComplex := markedSharpDiagramEnd_kan_of_model hPC hPF G X
  let A' : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let e : P ≅ (⊤_ SSet.{u}) := IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀ terminalIsTerminal
  let : (⊤_ SSet.{u}).KanComplex := kanComplex_terminal
  let P' : KanHomotopyCategory.{u} := ⟨P, kanComplex_of_iso_for_square e.symm⟩
  have hk : HasSimplicialHomotopyInverse k :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf)
  constructor
  · intro b
    obtain ⟨r, _, ⟨hr⟩⟩ := hk
    let b' := EX.symm b
    let a' := b' ≫ r
    have h : Nonempty (SSet.Homotopy (a' ≫ k) b') := by
      have hh := KanHomotopyCategory.homotopy_precomp b' hr
      rw [← Category.assoc b' r k] at hh
      exact (Category.comp_id b') ▸ hh
    have hh := (markedSharpVertexFamily_homotopy_iff hPC hPW X G (a' ≫ k) b').1 h
    refine ⟨EY a', ?_⟩
    rw [markedSharpVertexFamily_precomp] at hh
    exact (EX.apply_symm_apply b) ▸ hh
  · intro a b h
    let a' := EY.symm a
    let b' := EY.symm b
    have ha : EX (a' ≫ k) = f ≫ a :=
      (markedSharpVertexFamily_precomp f a').trans (congrArg (f ≫ ·) (EY.apply_symm_apply a))
    have hb : EX (b' ≫ k) = f ≫ b :=
      (markedSharpVertexFamily_precomp f b').trans (congrArg (f ≫ ·) (EY.apply_symm_apply b))
    have hh := (markedSharpVertexFamily_homotopy_iff hPC hPW X G (a' ≫ k) (b' ≫ k)).2
      (by change LeftHomotopyRel (EX (a' ≫ k)) (EX (b' ≫ k)); rw [ha, hb]; exact h)
    let q := KanHomotopyCategory.classOf (X := A') (Y := B') k
    let : IsIso q := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hk
    have h₀ : KanHomotopyCategory.classOf (X := P') (Y := B') (a' ≫ k) =
        KanHomotopyCategory.classOf (X := P') (Y := B') (b' ≫ k) :=
      (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 hh
    have h₁ : KanHomotopyCategory.classOf (X := P') (Y := A') a' =
        KanHomotopyCategory.classOf (X := P') (Y := A') b' := by
      apply (cancel_mono q).1
      exact (KanHomotopyCategory.classOf_comp (Y := A') _ _).symm.trans
        (h₀.trans (KanHomotopyCategory.classOf_comp (Y := A') _ _))
    have h₂ := (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).1 h₁
    have h₃ := (markedSharpVertexFamily_homotopy_iff hPC hPW Y G a' b').1 h₂
    exact (EY.apply_symm_apply a) ▸ (EY.apply_symm_apply b) ▸ h₃

/-- The original sharp ends with fibrant-cofibrant targets recognize a
projective weak equivalence of cofibrant sources with fibrant target. -/
private theorem weakEquivalence_of_markedSharpEndPrecomp
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hPF : fibrations (MarkedSimplicialPresheafDiagram D) = projectiveFibrations D)
    {X Y : MarkedSimplicialPresheafDiagram D} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Y] (f : X ⟶ Y)
    (h : ∀ (G : MarkedSimplicialPresheafDiagram D) [IsCofibrant G] [IsFibrant G], simplicialGeometricWeakEquivalences (markedSharpEndPrecomp f G)) :
    WeakEquivalence f := by
  apply weakEquivalence_of_cofibrantHomotopyTests f
  · intro G _ _ b
    exact (markedSharpPoint_precomp_homotopyTests hPC hPW hPF f (h G)).1 b
  · intro G _ _ a b h'
    exact (markedSharpPoint_precomp_homotopyTests hPC hPW hPF f (h G)).2 a b h'

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
