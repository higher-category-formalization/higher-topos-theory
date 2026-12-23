module

import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import all Examples.GeometricMorphismHomotopyDimension

/-!
Two examples for clause (4) of HTT Theorem 6.1.3.9, both with a coproduct of two arrows.

In the ∞-topos `spaces`, take the arrows `∅ ⟶ Δ⁰` and `Δ⁰ ⟶ Δ⁰`. By descent each of them is the
pullback of the coproduct arrow along the inclusion of its target. For the first arrow this says
that the two summands of `Δ⁰ ⊔ Δ⁰` are disjoint.

In the nerve of the locale `Prop`, small colimits are universal, but descent fails. For the arrows
`False ⟶ True` and `True ⟶ True` the coproduct arrow is `True ⟶ True`, and the pullback of this
arrow along `True ⟶ True` is not `False ⟶ True`. So universality of colimits does not imply
clause (4).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (isInfinityTopos_of_iso)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

noncomputable section

/-! ### Disjoint coproducts of spaces -/

private local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

private theorem spacesTopos : IsInfinityTopos.{0, 1} spaces.{0} :=
  isInfinityTopos_of_iso presheaves.pointIso

private abbrev Two : SSet.{1} := nerve (Discrete (ULift.{1} Bool))

private instance : FunctorToTypes.Small.{0} Two := fun d ↦ by
  change Small.{0} (ComposableArrows (Discrete (ULift.{1} Bool)) d.unop.len)
  refine small_of_injective (β := Fin (d.unop.len + 1) → Bool)
    (f := fun F i ↦ (F.obj i).as.down) fun F G h ↦ ?_
  exact CategoryTheory.Functor.ext
    (fun i ↦ Discrete.ext (ULift.down_injective (congrFun h i))) fun _ _ _ ↦ Subsingleton.elim _ _

private def two (b : Bool) : Two _⦋0⦌ := (Functor.const _).obj ⟨⟨b⟩⟩

/-- Every pair of arrows of spaces is obtained from its coproduct by base change. -/
private theorem exists_coproduct_baseChange (f : Bool → ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) :
    ∃ α : simplicialRightCone Two ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0},
      IsColimitDiagram (α ≫ arrowEndpoint spaces.{0} 0) ∧
      IsColimitDiagram (α ≫ arrowEndpoint spaces.{0} 1) ∧
      ∀ b, (simplicialRightConeDiagram.app Two ≫ α).app _ (two b) =
          functionSpaceVertexEquiv _ _ (f b) ∧
        IsLimitDiagram (arrowCoherentSquare (rightConeLeg (two b) ≫ α)) := by
  let d : Two ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
    discreteDiagram fun b ↦ functionSpaceVertexEquiv _ _ (f b.down)
  have h (q : Two ⟶ spaces.{0}) := spacesTopos.admitsSmallColimits q
  obtain ⟨α, hd, hα⟩ := exists_colimitDiagram_functorSimplicialSet d fun _ ↦ h _
  have hE := (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{1})) α
    fun _ ↦ h _).1 hα
  refine ⟨α, hE (stdSimplex.obj₀Equiv.symm 0), hE (stdSimplex.obj₀Equiv.symm 1), fun b ↦ ⟨?_,
    spacesTopos.isLimitDiagram_coproductLeg (hE (stdSimplex.obj₀Equiv.symm 0))
      (hE (stdSimplex.obj₀Equiv.symm 1)) _⟩⟩
  exact (congrArg (fun g ↦ g.app _ (two b)) hd).trans (discreteDiagram_app_zero _ _)

/-- The arrow of spaces given by a map of sets. -/
private def setArrow {A B : Type} (f : A ⟶ B) : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom (X := discreteKan A) (Y := discreteKan B)
    (ObjectProperty.homMk ((SimplicialObject.const (Type 0)).map f))).edge

/-- The arrows `∅ ⟶ Δ⁰` and `Δ⁰ ⟶ Δ⁰`. Their coproduct has nonempty source, but its pullback along
the inclusion of the first summand of `Δ⁰ ⊔ Δ⁰` is `∅ ⟶ Δ⁰`. -/
example : ∃ α : simplicialRightCone Two ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0},
    IsColimitDiagram (α ≫ arrowEndpoint spaces.{0} 0) ∧
    IsColimitDiagram (α ≫ arrowEndpoint spaces.{0} 1) ∧
    (simplicialRightConeDiagram.app Two ≫ α).app _ (two false) =
      functionSpaceVertexEquiv _ _ (setArrow (↾(Empty.elim : Empty → Unit))) ∧
    (simplicialRightConeDiagram.app Two ≫ α).app _ (two true) =
      functionSpaceVertexEquiv _ _ (setArrow (𝟙 Unit)) ∧
    IsLimitDiagram (arrowCoherentSquare (rightConeLeg (two false) ≫ α)) := by
  obtain ⟨α, h₀, h₁, h⟩ := exists_coproduct_baseChange fun b ↦
    match b with
    | false => setArrow (↾(Empty.elim : Empty → Unit))
    | true => setArrow (𝟙 Unit)
  exact ⟨α, h₀, h₁, (h false).1, (h true).1, (h false).2⟩

/-! ### Failure of descent in a locale -/

private abbrev Pair : SSet.{0} := nerve (Discrete Bool)

private abbrev Truth : SSet.{0} := nerve Prop

/-- The values of an edge of the nerve of `Prop`. -/
private def value (e : (Δ[1] : SSet.{0}) ⟶ Truth) (i : Fin 2) : Prop :=
  (show ComposableArrows Prop 1 from SSet.yonedaEquiv e).obj i

private theorem isIso_edge_iff (e : (Δ[1] : SSet.{0}) ⟶ Truth) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e))) ↔ (value e 1 → value e 0) := by
  rw [isIso_homMk_nerve_iff]
  exact ⟨fun h ↦ leOfHom (inv (nerve.homEquiv (Edge.mk' (SSet.yonedaEquiv e)))),
    fun h ↦ ⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private theorem value_mono (e : (Δ[1] : SSet.{0}) ⟶ Truth) : value e 0 → value e 1 :=
  leOfHom ((show ComposableArrows Prop 1 from SSet.yonedaEquiv e).map (homOfLE (Fin.zero_le 1)))

/-- The value of a vertex of the nerve of `Prop`. -/
private def point (v : (Δ[0] : SSet.{0}) ⟶ Truth) : Prop :=
  (show ComposableArrows Prop 0 from SSet.yonedaEquiv v).obj 0

private theorem point_face (e : (Δ[1] : SSet.{0}) ⟶ Truth) (i : Fin 2) :
    point (stdSimplex.δ i.rev ≫ e) = value e i := by
  have h := stdSimplex.yonedaEquiv_δ_comp e i.rev
  refine (congrArg (fun F : ComposableArrows Prop 0 ↦ F.obj 0) h).trans ?_
  fin_cases i <;> rfl

/-- The arrow `a ⟶ True` of `Prop`. -/
private def arrow (a : Prop) : (Δ[1] : SSet.{0}) ⟶ Truth :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (fun _ ↦ trivial : a ≤ True)))

private theorem evalAtVertex_arrow (e : (Δ[1] : SSet.{0}) ⟶ Truth) (i : Fin 2) :
    (arrowEndpoint Truth i).app _ (functionSpaceVertexEquiv _ _ e) =
      e.app _ (stdSimplex.obj₀Equiv.symm i) := by
  change (evalAtVertex (stdSimplex.obj₀Equiv.symm i) Truth).app _ _ = _
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv _ _ e),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex]
  have hu : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ e)) =
      fst _ (Δ[0] : SSet.{0}) ≫ e := by
    change uncurry (curry (fst _ (Δ[0] : SSet.{0}) ≫ e)) = _
    rw [uncurry_curry]
  rw [hu, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp,
    SSet.yonedaEquiv_const]

/-- In the nerve of the locale `Prop` small colimits are universal, but clause (4) of HTT
Theorem 6.1.3.9 fails for a coproduct of two arrows. -/
example : HasUniversalSmallColimits Truth ∧
    ∃ α : simplicialRightCone Pair ⟶ (ihom (Δ[1] : SSet.{0})).obj Truth,
      IsColimitDiagram (α ≫ arrowEndpoint Truth 0) ∧
      IsColimitDiagram (α ≫ arrowEndpoint Truth 1) ∧
      IsCartesianTransformation (simplicialRightConeDiagram.app Pair ≫ α) ∧
      ¬ IsCartesianTransformation α := by
  have hLUB (s : Set Prop) : ∃ u, IsLUB s u := ⟨sSup s, isLUB_sSup s⟩
  refine ⟨(hasUniversalSmallColimits_nerve_iff_isLocale hLUB).2 (Order.Frame.isLocale Prop), ?_⟩
  have h (q : Pair ⟶ Truth) := hasSmallColimits_nerve_iff.2 hLUB Pair q
  let d : Pair ⟶ (ihom (Δ[1] : SSet.{0})).obj Truth :=
    discreteDiagram fun b ↦ functionSpaceVertexEquiv _ _ (arrow (b = true))
  obtain ⟨α, hd, hα⟩ := exists_colimitDiagram_functorSimplicialSet d fun _ ↦ h _
  have hE := (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{0})) α
    fun _ ↦ h _).1 hα
  refine ⟨α, hE (stdSimplex.obj₀Equiv.symm 0), hE (stdSimplex.obj₀Equiv.symm 1),
    SmallColimitDescent.isCartesianTransformation_discrete _, fun hC ↦ ?_⟩
  let : InnerFibration (arrowEndpoint Truth 1) := arrowTarget_innerFibration
  let α' : simplicialJoin Pair (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Truth := α
  have hd' : simplicialJoinInl Pair Δ[0] ≫ α' = d := hd
  let z (b : Bool) : Pair _⦋0⦌ := (Functor.const _).obj ⟨b⟩
  let L (b : Bool) : (Δ[1] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Truth :=
    CartesianEdgeColimits.coneLeg (z b) ≫ α'
  have hSource (b : Bool) (i : Fin 2) :
      value (L b ≫ arrowEndpoint Truth i) 0 = value (arrow (b = true)) i := by
    rw [← point_face]
    have h₁ : stdSimplex.δ (1 : Fin 2) ≫ L b =
        SSet.const (functionSpaceVertexEquiv _ _ (arrow (b = true))) := by
      change stdSimplex.δ (1 : Fin 2) ≫ CartesianEdgeColimits.coneLeg (z b) ≫ α' = _
      rw [← Category.assoc, CartesianEdgeColimits.mixedEdge_source, Category.assoc, hd',
        SSet.const_comp]
      exact congrArg _ (discreteDiagram_app_zero _ b)
    change point (stdSimplex.δ (1 : Fin 2) ≫ L b ≫ _) = _
    rw [← Category.assoc, h₁, SSet.const_comp, evalAtVertex_arrow]
    fin_cases i <;> rfl
  have hTarget (b : Bool) (i : Fin 2) : value (L b ≫ arrowEndpoint Truth i) 1 =
      value (L true ≫ arrowEndpoint Truth i) 1 := by
    rw [← point_face, ← point_face]
    have h₀ (b : Bool) : stdSimplex.δ (0 : Fin 2) ≫ L b =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ simplicialJoinInr Pair Δ[0]) ≫ α' := by
      change stdSimplex.δ (0 : Fin 2) ≫ CartesianEdgeColimits.coneLeg (z b) ≫ α' = _
      rw [← Category.assoc, CartesianEdgeColimits.mixedEdge_target]
    change point (stdSimplex.δ (0 : Fin 2) ≫ L b ≫ _) =
      point (stdSimplex.δ (0 : Fin 2) ≫ L true ≫ _)
    rw [← Category.assoc (stdSimplex.δ 0) (L b), ← Category.assoc (stdSimplex.δ 0) (L true),
      h₀, h₀]
  have h₁ : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (L false ≫ arrowEndpoint Truth 1)))) :=
    (isIso_edge_iff _).2 fun _ ↦ (hSource false 1).symm ▸ trivial
  have hL : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (L false)))) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint Truth 1) _).2
      ⟨?_, ?_⟩
    · refine (congrArg _ (Equiv.symm_apply_apply _ _)).mpr
        ((isCartesianTransformation_iff_cartesianEdges α).1 hC _)
    · exact isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp _ _) h₁
  have h₀ : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (L false ≫ arrowEndpoint Truth 0)))) := by
    have h := Functor.map_isIso (mapHomotopyCategory (arrowEndpoint Truth 0))
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (L false))))
    exact isIso_homMk_of_edge_eq ((Edge.mk' _).map _) _ (SSet.yonedaEquiv_comp _ _).symm h
  have hF := (isIso_edge_iff _).1 h₀ ((hTarget false 0).symm ▸
    value_mono _ ((hSource true 0).symm ▸ (rfl : true = true)))
  rw [hSource] at hF
  exact Bool.false_ne_true hF

end
