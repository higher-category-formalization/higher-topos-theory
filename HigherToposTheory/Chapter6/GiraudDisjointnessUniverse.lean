module

public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all LeanFormalizations.Quasicategories.FilteredUniverseJoin
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Disjoint coproducts under enlargement of the ambient simplicial universe

The two square charts agree with the degreewise universe lift. Initial
vertices and the original pushout and pullback cones then transport along
these chart comparisons.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.IndAmbient
open scoped CategoryTheory.Prod Simplicial
open CartesianMonoidalCategory

universe u w

namespace HigherToposTheory

private noncomputable def squareLiftIso :
    IndAmbient.lift.{u,w}.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅ ((Δ[1] : SSet.{max u w}) ⊗ Δ[1]) :=
  (asIso (Functor.LaxMonoidal.μ (IndAmbient.lift.{u,w}) (Δ[1] : SSet.{u}) Δ[1])).symm ≪≫
    MonoidalCategory.tensorIso (uliftStdIso.{u,w} ⦋1⦌) (uliftStdIso.{u,w} ⦋1⦌)

private noncomputable def leftChartLiftIso :
    IndAmbient.lift.{u,w}.obj (simplicialLeftCone (Λ[2,2] : SSet.{u})) ≅
      simplicialLeftCone (Λ[2,2] : SSet.{max u w}) :=
  uliftLeftConeIso.{u,w} _ ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (uliftHornIso.{u,w} 2 2))

private noncomputable def rightChartLiftIso :
    IndAmbient.lift.{u,w}.obj (simplicialRightCone (Λ[2,0] : SSet.{u})) ≅
      simplicialRightCone (Λ[2,0] : SSet.{max u w}) :=
  uliftJoinStdIso.{u,w} _ ⦋0⦌ ≪≫
    simplicialJoinBifunctor.mapIso ((uliftHornIso.{u,w} 2 0).prod (Iso.refl _))

set_option backward.isDefEq.respectTransparency false in
private theorem squareLiftIso_vertex (i j : Fin 2) :
    squareLiftIso.{u,w}.hom.app (op ⦋0⦌) (ULift.up.{w} (squareShapeVertex.{u} i j)) =
      squareShapeVertex i j := by
  let V := IndAmbient.lift.{u,w}
  let a := uliftStdIso.{u,w} ⦋1⦌
  let e := asIso (Functor.LaxMonoidal.μ V (Δ[1] : SSet.{u}) Δ[1])
  have hf : squareLiftIso.{u,w}.hom ≫ fst _ _ = V.map (fst _ _) ≫ a.hom := by
    change (e.inv ≫ (a.hom ⊗ₘ a.hom)) ≫ fst _ _ = _
    rw [Category.assoc, tensorHom_fst, ← Category.assoc,
      ← Functor.Monoidal.μ_fst V (Δ[1] : SSet.{u}) Δ[1]]
    change (e.inv ≫ e.hom ≫ _) ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  have hs : squareLiftIso.{u,w}.hom ≫ snd _ _ = V.map (snd _ _) ≫ a.hom := by
    change (e.inv ≫ (a.hom ⊗ₘ a.hom)) ≫ snd _ _ = _
    rw [Category.assoc, tensorHom_snd, ← Category.assoc,
      ← Functor.Monoidal.μ_snd V (Δ[1] : SSet.{u}) Δ[1]]
    change (e.inv ≫ e.hom ≫ _) ≫ _ = _
    rw [Iso.inv_hom_id_assoc]
  apply Prod.ext
  · exact congrArg (fun f : V.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{max u w}) ↦
      f.app (op ⦋0⦌) (ULift.up.{w} (squareShapeVertex.{u} i j))) hf
  · exact congrArg (fun f : V.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{max u w}) ↦
      f.app (op ⦋0⦌) (ULift.up.{w} (squareShapeVertex.{u} i j))) hs

set_option backward.isDefEq.respectTransparency false in
private theorem leftChart_inl (j : (Δ[0] : SSet.{u}) _⦋0⦌) :
    leftChartLiftIso.{u,w}.hom.app (op ⦋0⦌)
      (ULift.up ((simplicialLeftConePoint.app (Λ[2,2] : SSet.{u})).app (op ⦋0⦌) j)) =
    (simplicialLeftConePoint.app (Λ[2,2] : SSet.{max u w})).app (op ⦋0⦌)
      ((uliftStdIso.{u,w} ⦋0⦌).hom.app (op ⦋0⦌) (ULift.up.{w} j)) := by
  have h :
      IndAmbient.lift.{u,w}.map (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2,2] : SSet.{u})) ≫ leftChartLiftIso.hom =
        (uliftStdIso.{u,w} ⦋0⦌).hom ≫ simplicialJoinInl (Δ[0] : SSet.{max u w}) (Λ[2,2] : SSet.{max u w}) := by
    change (SSet.uliftFunctor.{w,u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2,2] : SSet.{u})) ≫
      (uliftStdJoinIso.{u,w} ⦋0⦌ _).hom ≫ _ = _
    rw [← Category.assoc, uliftStdJoinIso_inl, Category.assoc]
    change _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftHornIso.{u,w} 2 2).hom)) = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
    rfl
  exact congrArg (fun f : (IndAmbient.lift.{u,w}.obj (Δ[0] : SSet.{u})) ⟶
      simplicialLeftCone (Λ[2,2] : SSet.{max u w}) ↦ f.app (op ⦋0⦌) (ULift.up.{w} j)) h

set_option backward.isDefEq.respectTransparency false in
private theorem leftChart_inr (j : (Λ[2,2] : SSet.{u}) _⦋0⦌) :
    leftChartLiftIso.{u,w}.hom.app (op ⦋0⦌)
      (ULift.up ((simplicialLeftConeDiagram.app (Λ[2,2] : SSet.{u})).app (op ⦋0⦌) j)) =
    (simplicialLeftConeDiagram.app (Λ[2,2] : SSet.{max u w})).app (op ⦋0⦌)
      ((uliftHornIso.{u,w} 2 2).hom.app (op ⦋0⦌) (ULift.up.{w} j)) := by
  have h :
      IndAmbient.lift.{u,w}.map (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2,2] : SSet.{u})) ≫ leftChartLiftIso.hom =
        (uliftHornIso.{u,w} 2 2).hom ≫ simplicialJoinInr (Δ[0] : SSet.{max u w}) (Λ[2,2] : SSet.{max u w}) := by
    change (SSet.uliftFunctor.{w,u}).map
      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2,2] : SSet.{u})) ≫
      (uliftStdJoinIso.{u,w} ⦋0⦌ _).hom ≫ _ = _
    rw [← Category.assoc, uliftStdJoinIso_inr]
    change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftHornIso.{u,w} 2 2).hom) = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
    rfl
  exact congrArg (fun f : (IndAmbient.lift.{u,w}.obj (Λ[2,2] : SSet.{u})) ⟶
      simplicialLeftCone (Λ[2,2] : SSet.{max u w}) ↦ f.app (op ⦋0⦌) (ULift.up.{w} j)) h

set_option backward.isDefEq.respectTransparency false in
private theorem leftChart_apex (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
    horn22LeftConeIsoSquare.{u}.hom.app (op ⦋0⦌)
      ((simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌) a) =
        squareShapeVertex 0 0 := by
  apply squareIsoNerve_injective
  have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦ f.app (op ⦋0⦌) a)
    simplicialJoinInl_horn22LeftConeIsoSquare.{u}
  exact h.trans (ComposableArrows.ext₀ rfl)

private def leftCoords (i : Fin 3) : Fin 2 × Fin 2 :=
  ((fin3ToCospan.{0} i).down.val : Fin 2 × Fin 2)

set_option backward.isDefEq.respectTransparency false in
private theorem leftChart_base (i : Fin 3)
    (hi : stdSimplex.obj₀Equiv.symm i ∈ (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)) :
    horn22LeftConeIsoSquare.{u}.hom.app (op ⦋0⦌)
      ((simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌) ⟨_, hi⟩) =
        squareShapeVertex (leftCoords i).1 (leftCoords i).2 := by
  apply squareIsoNerve_injective
  have h := congrArg (fun f : (Λ[2, 2] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦
    f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hi⟩)
    simplicialJoinInr_horn22LeftConeIsoSquare.{u}
  refine h.trans (ComposableArrows.ext₀ ?_)
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem squareLiftIso_left :
    leftChartLiftIso.{u,w}.hom ≫ horn22LeftConeIsoSquare.hom =
      IndAmbient.lift.{u,w}.map horn22LeftConeIsoSquare.hom ≫ squareLiftIso.hom := by
  apply (cancel_mono squareIsoNerve.{max u w}.hom).1
  apply nerve_poset_hom_ext
  rintro ⟨x⟩
  apply congrArg (squareIsoNerve.{max u w}.hom.app (op ⦋0⦌))
  rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        (leftChartLiftIso.hom.app (op ⦋0⦌)
          (ULift.up ((simplicialLeftConePoint.app (Λ[2,2] : SSet.{u})).app (op ⦋0⦌) a))) =
      squareLiftIso.hom.app (op ⦋0⦌) (ULift.up (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        ((simplicialLeftConePoint.app (Λ[2,2] : SSet.{u})).app (op ⦋0⦌) a)))
    rw [leftChart_inl, leftChart_apex, leftChart_apex, squareLiftIso_vertex]
  · obtain ⟨b, hb⟩ := b
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    change horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        (leftChartLiftIso.hom.app (op ⦋0⦌)
          (ULift.up ((simplicialLeftConeDiagram.app (Λ[2,2] : SSet.{u})).app (op ⦋0⦌)
            ⟨stdSimplex.obj₀Equiv.symm i, hb⟩))) =
      squareLiftIso.hom.app (op ⦋0⦌) (ULift.up (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        ((simplicialLeftConeDiagram.app (Λ[2,2] : SSet.{u})).app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm i, hb⟩)))
    rw [leftChart_inr, leftChart_base, squareLiftIso_vertex]
    change horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
      ((simplicialLeftConeDiagram.app (Λ[2,2] : SSet.{max u w})).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, _⟩) = _
    exact leftChart_base i _


set_option backward.isDefEq.respectTransparency false in
private theorem rightChart_inl (j : (Λ[2,0] : SSet.{u}) _⦋0⦌) :
    rightChartLiftIso.{u,w}.hom.app (op ⦋0⦌)
      (ULift.up ((simplicialRightConeDiagram.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌) j)) =
    (simplicialRightConeDiagram.app (Λ[2,0] : SSet.{max u w})).app (op ⦋0⦌)
      ((uliftHornIso.{u,w} 2 0).hom.app (op ⦋0⦌) (ULift.up j)) := by
  have h :
      (SSet.uliftFunctor.{w,u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinInl (Λ[2,0] : SSet.{u}) Δ[0]) ≫
        rightChartLiftIso.hom =
        (uliftHornIso.{u,w} 2 0).hom ≫ simplicialJoinInl (Λ[2,0] : SSet.{max u w}) Δ[0] := by
    change _ ≫ (uliftJoinStdIso.{u,w} _ ⦋0⦌).hom ≫ _ = _
    rw [← Category.assoc, uliftJoinStdIso_inl]
    change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((uliftHornIso.{u,w} 2 0).hom ×ₘ 𝟙 _) = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
    rfl
  exact congrArg (fun f : (IndAmbient.lift.{u,w}.obj (Λ[2,0] : SSet.{u})) ⟶
      simplicialRightCone (Λ[2,0] : SSet.{max u w}) ↦ f.app (op ⦋0⦌) (ULift.up.{w} j)) h

set_option backward.isDefEq.respectTransparency false in
private theorem rightChart_inr (j : (Δ[0] : SSet.{u}) _⦋0⦌) :
    rightChartLiftIso.{u,w}.hom.app (op ⦋0⦌)
      (ULift.up ((simplicialRightConePoint.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌) j)) =
    (simplicialRightConePoint.app (Λ[2,0] : SSet.{max u w})).app (op ⦋0⦌)
      ((uliftStdIso.{u,w} ⦋0⦌).hom.app (op ⦋0⦌) (ULift.up j)) := by
  have h :
      (SSet.uliftFunctor.{w,u}).map
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Λ[2,0] : SSet.{u}) Δ[0]) ≫
        rightChartLiftIso.hom =
        (uliftStdIso.{u,w} ⦋0⦌).hom ≫ simplicialJoinInr (Λ[2,0] : SSet.{max u w}) Δ[0] := by
    change _ ≫ (uliftJoinStdIso.{u,w} _ ⦋0⦌).hom ≫ _ = _
    rw [← Category.assoc]
    erw [liftJoinStdIso_inr.{u,w} (Λ[2,0] : SSet.{u}) ⦋0⦌]
    rw [Category.assoc]
    change _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((uliftHornIso.{u,w} 2 0).hom ×ₘ 𝟙 _)) = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
    rfl
  exact congrArg (fun f : (IndAmbient.lift.{u,w}.obj (Δ[0] : SSet.{u})) ⟶
      simplicialRightCone (Λ[2,0] : SSet.{max u w}) ↦ f.app (op ⦋0⦌) (ULift.up.{w} j)) h

set_option backward.isDefEq.respectTransparency false in
private theorem rightChart_apex (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
    horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)
      ((simplicialRightConePoint.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌) a) =
        squareShapeVertex 1 1 := by
  apply squareIsoNerve_injective
  have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦ f.app (op ⦋0⦌) a)
    horn20RightConeIsoSquare_hom_inr.{u}
  exact h.trans (ComposableArrows.ext₀ rfl)

private def rightCoords (i : Fin 3) : Fin 2 × Fin 2 :=
  ((fin3ToSpan.{0} i).down.val : Fin 2 × Fin 2)

set_option backward.isDefEq.respectTransparency false in
private theorem rightChart_base (i : Fin 3)
    (hi : stdSimplex.obj₀Equiv.symm i ∈ (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)) :
    horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌) ⟨_, hi⟩) =
        squareShapeVertex (rightCoords i).1 (rightCoords i).2 := by
  apply squareIsoNerve_injective
  have h := congrArg (fun f : (Λ[2,0] : SSet.{u}) ⟶ nerve SquarePoset.{u} ↦
    f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hi⟩)
    horn20RightConeIsoSquare_hom_inl.{u}
  refine h.trans (ComposableArrows.ext₀ ?_)
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem squareLiftIso_right :
    rightChartLiftIso.{u,w}.hom ≫ horn20RightConeIsoSquare.hom =
      IndAmbient.lift.{u,w}.map horn20RightConeIsoSquare.hom ≫ squareLiftIso.hom := by
  apply (cancel_mono squareIsoNerve.{max u w}.hom).1
  apply nerve_poset_hom_ext
  rintro ⟨x⟩
  apply congrArg (squareIsoNerve.{max u w}.hom.app (op ⦋0⦌))
  rcases simplicialJoin_vertex_mem_range _ _ x with ⟨b, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨b, hb⟩ := b
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    change horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
        (rightChartLiftIso.hom.app (op ⦋0⦌)
          (ULift.up ((simplicialRightConeDiagram.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌)
            ⟨stdSimplex.obj₀Equiv.symm i, hb⟩))) =
      squareLiftIso.hom.app (op ⦋0⦌) (ULift.up (horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌)
          ⟨stdSimplex.obj₀Equiv.symm i, hb⟩)))
    rw [rightChart_inl, rightChart_base, squareLiftIso_vertex]
    change horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app (Λ[2,0] : SSet.{max u w})).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm i, _⟩) = _
    exact rightChart_base i _
  · change horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
        (rightChartLiftIso.hom.app (op ⦋0⦌)
          (ULift.up ((simplicialRightConePoint.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌) a))) =
      squareLiftIso.hom.app (op ⦋0⦌) (ULift.up (horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
        ((simplicialRightConePoint.app (Λ[2,0] : SSet.{u})).app (op ⦋0⦌) a)))
    rw [rightChart_inr, rightChart_apex, rightChart_apex, squareLiftIso_vertex]

set_option backward.isDefEq.respectTransparency false in
private theorem upperLeftCorner_eq_vertex {C : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    DisjointCoproductPullback.upperLeftCorner s = s.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
  rw [DisjointCoproductPullback.upperLeftCorner, SSet.yonedaEquiv_comp]
  apply congrArg (s.app (op ⦋0⦌))
  apply prodStdSimplex.objEquiv.injective
  exact DFunLike.ext _ _ (fun k ↦ by fin_cases k; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Disjointness survives enlargement of the ambient universe. The two
square charts identify the supplied square with its original presentation. -/
theorem hasDisjointCoproducts_ulift {C : SSet.{u}} [C.Quasicategory]
    (hC : DisjointCoproductPullback.HasDisjointCoproducts C) :
    DisjointCoproductPullback.HasDisjointCoproducts (IndAmbient.lift.{u,w}.obj C) := by
  let V := IndAmbient.lift.{u,w}
  let : (V.obj C).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  intro σ hI hP
  let ff := fullyFaithfulSSetULift.{u,w}
  let e := squareLiftIso.{u,w}
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := ff.preimage (e.hom ≫ σ)
  have hLift : V.map s = e.hom ≫ σ := ff.map_preimage _
  have hVertex : ULift.up.{w} (DisjointCoproductPullback.upperLeftCorner s) =
      DisjointCoproductPullback.upperLeftCorner σ := by
    simp only [upperLeftCorner_eq_vertex]
    have hv := congrArg (fun f : V.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ V.obj C ↦
      f.app (op ⦋0⦌) (ULift.up.{w} (squareShapeVertex.{u} 0 0))) hLift
    change _ = σ.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌)
      (ULift.up.{w} (squareShapeVertex.{u} 0 0))) at hv
    rw [squareLiftIso_vertex] at hv
    exact hv
  have hInit := (isInitial_lift_iff (DisjointCoproductPullback.upperLeftCorner s)).1 (hVertex.symm ▸ hI)
  have hRight :
      liftCone.{u,w} (horn20RightConeIsoSquare.hom ≫ s) =
        simplicialRightConeFunctor.map (uliftHornIso.{u,w} 2 0).hom ≫
          horn20RightConeIsoSquare.hom ≫ σ := by
    unfold liftCone
    rw [Functor.map_comp, hLift]
    let a := uliftJoinStdIso.{u,w} (Λ[2,0] : SSet.{u}) ⦋0⦌
    let r := simplicialRightConeFunctor.map (uliftHornIso.{u,w} 2 0).hom
    have h : (a.hom ≫ r) ≫ horn20RightConeIsoSquare.hom =
        V.map horn20RightConeIsoSquare.hom ≫ e.hom := squareLiftIso_right.{u,w}
    change a.inv ≫ V.map horn20RightConeIsoSquare.hom ≫ e.hom ≫ σ =
      r ≫ horn20RightConeIsoSquare.hom ≫ σ
    rw [← Category.assoc (V.map horn20RightConeIsoSquare.hom), ← h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hPush : IsPushoutSquare s := by
    apply (isColimitDiagram_liftCone_iff (horn20RightConeIsoSquare.hom ≫ s)).1
    rw [hRight]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (uliftHornIso.{u,w} 2 0).hom) _).1 hP
  have hPull : IsPullbackSquare s := hC s hInit hPush
  have hLeft :
      (uliftLeftConeIso.{u,w} (Λ[2,2] : SSet.{u})).inv ≫ V.map (horn22LeftConeIsoSquare.hom ≫ s) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ (uliftHornIso.{u,w} 2 2).hom) ≫
          horn22LeftConeIsoSquare.hom ≫ σ := by
    rw [Functor.map_comp, hLift]
    let a := uliftLeftConeIso.{u,w} (Λ[2,2] : SSet.{u})
    let r := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u w}) ×ₘ (uliftHornIso.{u,w} 2 2).hom)
    have h : (a.hom ≫ r) ≫ horn22LeftConeIsoSquare.hom =
        V.map horn22LeftConeIsoSquare.hom ≫ e.hom := squareLiftIso_left.{u,w}
    change a.inv ≫ V.map horn22LeftConeIsoSquare.hom ≫ e.hom ≫ σ =
      r ≫ horn22LeftConeIsoSquare.hom ≫ σ
    rw [← Category.assoc (V.map horn22LeftConeIsoSquare.hom), ← h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hlim := (isLimitDiagram_ulift_iff (horn22LeftConeIsoSquare.hom ≫ s)).2 hPull
  change IsLimitDiagram ((uliftLeftConeIso.{u,w} (Λ[2,2] : SSet.{u})).inv ≫
    V.map (horn22LeftConeIsoSquare.hom ≫ s)) at hlim
  rw [hLeft] at hlim
  exact (isLimitDiagram_iff_of_iso (uliftHornIso.{u,w} 2 2) _).2 hlim


end HigherToposTheory
