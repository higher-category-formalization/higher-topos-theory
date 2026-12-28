module

import all HigherToposTheory.Chapter7.ClassicalEtaleRestriction
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter7.EtaleRefinementHomotopies
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter1.BisimplicialMatchingLimits
import Mathlib.AlgebraicTopology.CechNerve
import all Examples.ConnectedAffineEtaleBasis

/-! The original two-copy Čech maps over Spec ℤ and their common actual refinement. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories (boundaryOneOfVertices boundaryOneOfVertices_face)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverFiniteRefinement HypercoverIndex StrictLocalLifting LocalModelStructure
open EtaleSchemeComponents SplitHypercoverResolution.ChartRestricted SimplicialCopower

universe u

noncomputable section

variable (X : Scheme.{u})

open BisimplicialReedy (R FaceIndex boundaryEval)

section MovingExample

private def vertexFace (n : ℕ) (j : Fin (n + 2)) : FaceIndex (n + 1) :=
  ⟨Under.mk (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j).op,
    (simplexReedyCategory_right_iff _).2 (fun a b _ => @Subsingleton.elim (Fin 1) _ a b),
    fun h => Nat.noConfusion (congrArg (fun p : SimplexCategoryᵒᵖ => p.unop.len) h)⟩

private def faceToVertex (n : ℕ) (i : FaceIndex (n + 1))
    (j : Fin (i.obj.right.unop.len + 1)) :
    i ⟶ vertexFace n (i.obj.hom.unop.toOrderHom j) :=
  ObjectProperty.homMk (Under.homMk (SimplexCategory.const ⦋0⦌ i.obj.right.unop j).op (by
    change _ = (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (i.obj.hom.unop.toOrderHom j)).op
    apply Quiver.Hom.unop_inj
    rfl))

@[reassoc]
private theorem cechMap_π (Z : X.Etale) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (j : Fin (m.unop.len + 1)) :
    (cechNerveTerminalFrom Z).map f ≫ Pi.π (fun _ : Fin (m.unop.len + 1) => Z) j =
      Pi.π (fun _ : Fin (n.unop.len + 1) => Z) (f.unop.toOrderHom j) :=
  Pi.lift_comp_π _ _

set_option backward.isDefEq.respectTransparency false in
private theorem cech_positive_cover (Z : X.Etale) (n : ℕ)
    (M : MatchingCone X (cechNerveTerminalFrom Z) (n + 1)) :
    Function.Surjective (matchingCover X M).left := by
  let V := cechNerveTerminalFrom Z
  let π (j : Fin (n + 2)) :=
    M.cone.π.app (vertexFace n j) ≫ Pi.π (fun _ : Fin 1 => Z) 0
  let s : M.cone.pt ⟶ V.obj (op ⦋n + 1⦌) := Pi.lift π
  have hs : s ≫ matchingCover X M = 𝟙 _ := by
    apply M.isLimit.hom_ext
    intro i
    have hf : matchingCover X M ≫ M.cone.π.app i = V.map i.obj.hom :=
      M.isLimit.fac (R.matchingCone V (op ⦋n + 1⦌)) i
    erw [Category.assoc, Category.id_comp, hf]
    change s ≫ V.map i.obj.hom = M.cone.π.app i
    apply Pi.hom_ext
    intro j
    have h := M.cone.w (faceToVertex n i j)
    change M.cone.π.app i ≫ V.map (SimplexCategory.const ⦋0⦌ i.obj.right.unop j).op =
      M.cone.π.app (vertexFace n (i.obj.hom.unop.toOrderHom j)) at h
    calc
      _ = π (i.obj.hom.unop.toOrderHom j) := by
        erw [Category.assoc, cechMap_π, Pi.lift_comp_π]
      _ = _ := by
        have h' := congrArg (· ≫ Pi.π (fun _ : Fin 1 => Z) 0) h.symm
        erw [Category.assoc, cechMap_π] at h'
        exact h'
  intro x
  exact ⟨s.left x, congrArg (fun f => f.left x) hs⟩

private theorem cech_classicalCover (Z : X.Etale) (t : Scheme.Etale.mk (𝟙 X) ⟶ Z) :
    ClassicalCover X (canonicalAugmentation X (cechNerveTerminalFrom Z)) := by
  refine ⟨?_, fun n => ⟨chosenMatchingCone X _ _, cech_positive_cover X Z n _⟩⟩
  let s : Scheme.Etale.mk (𝟙 X) ⟶ (cechNerveTerminalFrom Z).obj (op ⦋0⦌) :=
    Pi.lift fun _ => t
  have hs : s ≫ (canonicalAugmentation X (cechNerveTerminalFrom Z)).app (op ⦋0⦌) = 𝟙 _ :=
    (etaleTerminal X).hom_ext _ _
  intro x
  exact ⟨s.left x, congrArg (fun f => f.left x) hs⟩

set_option backward.isDefEq.respectTransparency false in
private def constantCechMap (U : SimplicialObject X.Etale) {Z : X.Etale}
    (t : Scheme.Etale.mk (𝟙 X) ⟶ Z) : U ⟶ cechNerveTerminalFrom Z where
  app n := Pi.lift fun _ => (canonicalAugmentation X U).app n ≫ t
  naturality n m f := by
    apply Pi.hom_ext
    intro i
    let V := cechNerveTerminalFrom Z
    let a := canonicalAugmentation X U
    let lm : U.obj m ⟶ V.obj m := Pi.lift fun _ => a.app m ≫ t
    let ln : U.obj n ⟶ V.obj n := Pi.lift fun _ => a.app n ≫ t
    change (U.map f ≫ lm) ≫ Pi.π _ i = (ln ≫ V.map f) ≫ Pi.π _ i
    have hm : lm ≫ Pi.π _ i = a.app m ≫ t := Pi.lift_comp_π _ _
    have hn : ln ≫ Pi.π _ (f.unop.toOrderHom i) = a.app n ≫ t := Pi.lift_comp_π _ _
    calc
      _ = U.map f ≫ (a.app m ≫ t) := (Category.assoc _ _ _).trans (congrArg (U.map f ≫ ·) hm)
      _ = a.app n ≫ t := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ t) ((etaleTerminal X).hom_ext _ _))
      _ = _ := ((Category.assoc _ _ _).trans
        ((congrArg (ln ≫ ·) (cechMap_π X Z f i)).trans hn)).symm

open HigherToposTheory.Examples.ConnectedAffineEtaleBasis

private abbrev movingCopies : Bool → base.Etale :=
  fun _ => Scheme.Etale.mk (𝟙 base)

private abbrev movingTarget : SimplicialObject base.Etale :=
  cechNerveTerminalFrom (∐ movingCopies : base.Etale)

set_option backward.isDefEq.respectTransparency false in
private theorem movingCechRefinements :
    ∃ (b : ConnectedAffineSplitEtaleIndex base) (f g : splitActual base b ⟶ movingTarget),
      f ≠ g ∧
      ∃ (w : ConnectedAffineSplitEtaleIndex base) (r s : w ⟶ b),
        Quotient.mk (relativeSetoid base (splitActual base w) movingTarget)
            ((connectedSplitSchemeDiagram base).map r ≫ f) =
          Quotient.mk (relativeSetoid base (splitActual base w) movingTarget)
            ((connectedSplitSchemeDiagram base).map s ≫ g) := by
  have : IsLocallyNoetherian base := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))
  let P := connectedAffine base
  let B := representableSSet (⊤_ (Site base))
  let b : ConnectedAffineSplitEtaleIndex base :=
    ⟨ofAugmentation (splitClass base) (toBase P B ≫ 𝟙 B)
      (isSplitHypercover_toBase P (topology base) _
        (StrictLocalAcyclic.id (J := topology base) (F := B))),
      resolution_generated P B⟩
  let f (i : Bool) : splitActual base b ⟶ movingTarget :=
    constantCechMap base _ (Sigma.ι movingCopies i)
  have hne : f false ≠ f true := by
    intro h
    obtain ⟨x, hx⟩ := (realize_classicalCover base b).1 genericPrime
    have hcoord (i : Bool) :
        (f i).app (op ⦋0⦌) ≫ Pi.π (fun _ : Fin 1 => (∐ movingCopies : base.Etale)) 0 =
          (canonicalAugmentation base (splitActual base b)).app (op ⦋0⦌) ≫
            Sigma.ι movingCopies i := Pi.lift_comp_π _ _
    have hpt := congrArg (fun k : splitActual base b ⟶ movingTarget =>
      (k.app (op ⦋0⦌) ≫ Pi.π (fun _ : Fin 1 => (∐ movingCopies : base.Etale)) 0).left x) h
    rw [hcoord, hcoord] at hpt
    change (Sigma.ι movingCopies false).left
      (((canonicalAugmentation base (splitActual base b)).app (op ⦋0⦌)).left x) =
        (Sigma.ι movingCopies true).left
          (((canonicalAugmentation base (splitActual base b)).app (op ⦋0⦌)).left x) at hpt
    rw [hx] at hpt
    have he : coproductEquiv movingCopies ⟨false, ConnectedComponents.mk genericPrime⟩ =
        coproductEquiv movingCopies ⟨true, ConnectedComponents.mk genericPrime⟩ := by
      rw [coproductEquiv_apply, coproductEquiv_apply]
      exact congrArg ConnectedComponents.mk hpt
    exact Bool.false_ne_true (congrArg Sigma.fst ((coproductEquiv movingCopies).injective he))
  obtain ⟨w, r, s, _, _, _, _, _, h⟩ :=
    exists_actual_joint_refinement base (canonicalAugmentation base movingTarget)
      (cech_classicalCover base _ (Sigma.ι movingCopies false)) (f false) (f true)
  exact ⟨b, f false, f true, hne, w, r, s, h⟩

end MovingExample

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
