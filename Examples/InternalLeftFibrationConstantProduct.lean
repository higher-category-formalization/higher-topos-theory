module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter7.InternalLeftFibrationConstantProduct
import HigherToposTheory.Chapter7.SheafLimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.InternalLeftFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev Walking := (Δ[1] : SSet.{1})

private noncomputable def emptyToPoint : spaces.{0}.Edge
    (spaces.ofKan (discreteKan PEmpty)) (spaces.ofKan (discreteKan (Fin 1))) :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))

private noncomputable def moving : Walking ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm emptyToPoint.edge

private theorem moving_endpoints_ne :
    moving.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      moving.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  have h₀ := congrArg SSet.yonedaEquiv emptyToPoint.δ_one_yonedaEquiv_symm
  have h₁ := congrArg SSet.yonedaEquiv emptyToPoint.δ_zero_yonedaEquiv_symm
  change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ moving) = _ at h₀
  change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ moving) = _ at h₁
  rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h₀
  rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h₁
  rw [h₀, h₁]
  intro h
  have h' := congrArg (fun x : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) h
  change PEmpty = Fin 1 at h'
  exact (cast h'.symm (0 : Fin 1)).elim

/-! The projection to the constant factor retains the original empty-to-point transition in the
parameter, even when the base diagram also varies along the empty-to-point edge. -/
example :
    let I := functionSpaceVertexEquiv Walking spaces.{0} moving
    ∃ P : ConstantProductFamily I,
      let p := moving ≫ SSet.ι₁ ≫ P.squares ≫ arrowEndpoint ((ihom Walking).obj spaces.{0}) 0 ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{0}
      p = moving ∧ p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
        p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  intro I
  obtain ⟨P⟩ := nonempty_constantProductFamily admitsFiniteColimits_op_spaces I
  have h : functorDiagonal Walking spaces.{0} ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{0} = 𝟙 _ := by
    rw [comp_evalAtVertex, uncurry_functorDiagonal, lift_snd]
  refine ⟨P, ?_⟩
  dsimp only
  rw [← P.topRight] at h
  simp only [Category.assoc] at h
  rw [h, Category.comp_id]
  exact ⟨rfl, moving_endpoints_ne⟩

/-! The moving family lands in the diagram subcategory, with a pullback square on the
nonidentity edge of the original empty-to-point diagram. -/
example :
    let I := functionSpaceVertexEquiv Walking spaces.{0} moving
    let edges (_ : Unit) := 𝟙 Walking
    ∃ (P : ConstantProductFamily I) (f : Walking ⟶ (diagrams edges I : SSet.{1})),
      f ≫ (diagrams edges I).ι = moving ≫ P.toSlice ∧
      IsPullbackSquare (comparisonSquare I
        ((f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val) (𝟙 Walking)) := by
  intro I edges
  obtain ⟨P⟩ := nonempty_constantProductFamily admitsFiniteColimits_op_spaces I
  let f := moving ≫ P.toDiagrams admitsFiniteColimits_op_spaces edges
  have hf : f ≫ (diagrams edges I).ι = moving ≫ P.toSlice := by
    dsimp only [f]
    rw [Category.assoc, P.toDiagrams_ι]
  refine ⟨P, f, hf, ?_⟩
  have h := congrArg (fun a ↦ a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hf
  change (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val =
    P.toSlice.app (op ⦋0⦌) (moving.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) at h
  rw [h]
  exact P.isPullbackSquare_comparison admitsFiniteColimits_op_spaces _ _
