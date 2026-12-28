module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter7.InternalLeftFibrationConstantProduct
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SkyscraperSheaves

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

private abbrev Shape := (simplexCategoryNerve.{1}).op
private abbrev SmallWalking := (Δ[1] : SSet.{0})

private noncomputable def simplexDiagram : Shape ⟶ spaces.{0} :=
  (nerveOpIso (AsSmall.{1} SimplexCategory)).inv ≫
    discreteSpacesDiagram (AsSmall.down.op ⋙ SmallWalking)

private def degreeVertex (n : ℕ) : Shape _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌))

private theorem simplexDiagram_degree (n : ℕ) :
    simplexDiagram.app (op ⦋0⦌) (degreeVertex n) =
      spaces.ofKan (discreteKan (SmallWalking.obj (op ⦋n⦌))) := by
  change (discreteSpacesDiagram (AsSmall.down.op ⋙ SmallWalking)).app (op ⦋0⦌)
    ((nerveOpIso (AsSmall.{1} SimplexCategory)).inv.app (op ⦋0⦌) (degreeVertex n)) = _
  refine (congrArg ((discreteSpacesDiagram (AsSmall.down.op ⋙ SmallWalking)).app (op ⦋0⦌))
    (nerveOpIso_inv_app (AsSmall.{1} SimplexCategory) (n := 0) _)).trans ?_
  have h : reverseNerveChain (AsSmall.{1} SimplexCategory) (nerveVertex (AsSmall.up.obj ⦋n⦌)) =
      nerveVertex (op (AsSmall.up.obj ⦋n⦌)) := ComposableArrows.ext₀ rfl
  rw [h, discreteSpacesDiagram_vertex]
  rfl

private theorem simplexDiagram_degrees_ne :
    simplexDiagram.app (op ⦋0⦌) (degreeVertex 0) ≠ simplexDiagram.app (op ⦋0⦌) (degreeVertex 1) := by
  rw [simplexDiagram_degree, simplexDiagram_degree]
  intro h
  have hTypes := congrArg (fun x : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) h
  change SmallWalking _⦋0⦌ = SmallWalking _⦋1⦌ at hTypes
  let f : Fin 3 → SmallWalking _⦋1⦌ :=
    ![stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0),
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)]
  have hf : Function.Injective f := by
    intro i j hij
    have h₀ := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) hij
    have h₁ := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 1) hij
    fin_cases i <;> fin_cases j <;> simp [f, Equiv.apply_symm_apply] at h₀ h₁ ⊢
  let g : Fin 3 → Fin 2 := fun i ↦ stdSimplex.obj₀Equiv (cast hTypes.symm (f i))
  have hg : Function.Injective g :=
    stdSimplex.obj₀Equiv.injective.comp ((Equiv.cast hTypes.symm).injective.comp hf)
  simpa using Fintype.card_le_of_injective g hg

/-! On the simplicial object of discrete spaces associated with the walking arrow, the selected
diagonal gives the actual products in degrees zero and one. Their second feet distinguish the
two degrees, and the cone points are the evaluations of the same internal left fibration. -/
example :
    let I := functionSpaceVertexEquiv Shape spaces.{0} simplexDiagram
    let x := spaces.ofKan (discreteKan (Fin 1))
    let P := constantProductFamily admitsFiniteColimits_op_spaces I
    let a := (constantProductDiagonal admitsFiniteColimits_op_spaces I).app (op ⦋0⦌) x
    let q (n : ℕ) := P.degreeProduct x (degreeVertex n)
    IsPullbackSquare (comparisonSquare I a.val (initialVertex 1)) ∧
    (∀ n, IsLimitDiagram (q n) ∧
      (q n).app (op ⦋0⦌) (simplicialLeftConeVertex binaryProductShape) =
        (simplicialOvercategoryProjection (SSet.const I) ≫ evalAtVertex (degreeVertex n) spaces.{0}).app
          (op ⦋0⦌) a.val ∧
      (q n).app (op ⦋0⦌) (binaryProductFoot false) = x) ∧
    (q 0).app (op ⦋0⦌) (binaryProductFoot true) ≠ (q 1).app (op ⦋0⦌) (binaryProductFoot true) := by
  intro I x P a q
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) x)
    (constantProductDiagonal_ι admitsFiniteColimits_op_spaces I)
  change a.val = P.toSlice.app (op ⦋0⦌) x at h
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    exact P.isPullbackSquare_comparison admitsFiniteColimits_op_spaces x (initialVertex 1)
  · intro n
    rw [h]
    exact ⟨P.isLimitDiagram_degreeProduct admitsFiniteColimits_op_spaces x _,
      P.degreeProduct_apex x _, P.degreeProduct_first x _⟩
  · dsimp only [q]
    rw [P.degreeProduct_second, P.degreeProduct_second]
    dsimp only [I]
    rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv]
    exact simplexDiagram_degrees_ne
