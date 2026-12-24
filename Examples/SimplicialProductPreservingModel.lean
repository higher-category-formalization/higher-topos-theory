module

import HigherToposTheory.Chapter5.SimplicialProductPreservingModel
import HigherToposTheory.Chapter2.CoherentDiagramTensor
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import all HigherToposTheory.Chapter2.CoherentDiagramProjective
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-! Examples for HTT Remark 5.5.9.10 on a genuinely non-discrete small simplicial category
admitting finite products:
1. Non-discreteness witness: a 1-simplex in a mapping space with distinct boundary vertices.
2. Positive strict witness: the enriched representable diagram `G` lies in `StrictDiagram P`,
   carrying the transferred combinatorial simplicial model structure.
3. Positive weak-not-strict witness: `G × Δ[1]` fails strict product preservation (its value at
   the empty product is an interval), yet weakly preserves finite products and lies in the
   essential image of `derivedInclusion P` (isomorphic in `HomotopyCategory C` to `strictG`).
4. Negative witness: a simplicial diagram `badDiag` that strictly preserves the empty product
   yet fails binary product preservation on `π₀` and lies outside the essential image of
   `derivedInclusion P`.
5. Covariant `FiniteProducts` and discrete-compatibility witnesses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedProductReflection
open HigherToposTheory.SimplicialProductPreservingModel
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.SimplicialProductPreservingModel.Examples

/-- The simplicial set whose `n`-simplices are `(n + 1)`-tuples of elements of `A`. -/
private def vertices (A : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → A
  map f := ↾fun v i ↦ v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

local instance : EnrichedCategory SSet.{0} ℕ where
  Hom x y := vertices (Fin x → Fin y)
  id _ := { app _ := ↾fun _ _ ↦ id, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p i ↦ p.2 i ∘ p.1 i, naturality _ _ _ := rfl }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

/-- A genuinely non-discrete small simplicial category whose `n`-simplices from `x` to `y` are
`(n + 1)`-tuples of maps `Fin x → Fin y`. -/
private abbrev C : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} ℕ

private def indices (X : Family C) : Fin (Fintype.card (Σ i, Fin (X.obj i))) ≃
    (Σ i, Fin (X.obj i)) := (Fintype.equivFin _).symm

/-- Finite products in `Cᵒᵖ` (coproducts in `C`), given by disjoint union cardinalities. -/
private def P : Products C where
  obj X := Fintype.card (Σ i, Fin (X.obj i))
  ι X i := { app _ := ↾fun _ _ j ↦ (indices X).symm ⟨i, j⟩, naturality _ _ _ := rfl }
  bijective X d n := by
    constructor
    · intro f g h
      funext v j
      let p := indices X j
      have e := congrFun (congrFun (congrFun h p.1) v) p.2
      change f v ((indices X).symm (indices X j)) = g v ((indices X).symm (indices X j)) at e
      simpa only [Equiv.symm_apply_apply] using e
    · intro f
      refine ⟨fun v j ↦ f ((indices X) j).1 v ((indices X) j).2, ?_⟩
      funext i v j
      have e := (indices X).apply_symm_apply ⟨i, j⟩
      exact congrArg (fun p : Σ i, Fin (X.obj i) ↦ f p.1 v p.2) e

private abbrev zeroObj : C := (0 : ℕ)
private abbrev oneObj : C := (1 : ℕ)
private abbrev twoObj : C := (2 : ℕ)

private abbrev emptyFamily : Family C := ⟨0, Fin.elim0⟩
private abbrev pairFamily : Family C := ⟨2, fun _ ↦ oneObj⟩

/-- Non-discreteness witness: `Hom 1 2` contains a 1-simplex whose `0`- and `1`-faces are
distinct, so it is not degenerate (unlike any discrete simplicial category). -/
example :
    ∃ e : (oneObj ⟶[SSet.{0}] twoObj).obj (op ⦋1⦌),
      (oneObj ⟶[SSet.{0}] twoObj).map (SimplexCategory.δ (0 : Fin 2)).op e ≠
        (oneObj ⟶[SSet.{0}] twoObj).map (SimplexCategory.δ (1 : Fin 2)).op e := by
  refine ⟨fun t _ ↦ t, fun h ↦ ?_⟩
  have h0 := congrFun (congrFun h 0) 0
  exact (by decide : (1 : Fin 2) ≠ 0) h0

/-- The enriched representable simplicial diagram at `2 : ℕ`. -/
private def G : SimplicialPresheafDiagram C :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ (x ⟶[SSet.{0}] twoObj))
    (fun _ _ ↦ eComp SSet.{0} _ _ _) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)⟩

private theorem G_act {x y : C} {n : SimplexCategoryᵒᵖ}
    (a : (x ⟶[SSet.{0}] y).obj n) (v : (G.presheaf.value y).obj n) :
    Diagram.act G a v = fun j ↦ v j ∘ a j := by
  have h : G.presheaf.action x y = eComp SSet.{0} x y twoObj := by
    unfold G
    rw [SimplicialPresheaf.ofAction_action]
  change (G.presheaf.action x y).app n ⟨a, v⟩ = _
  rw [h]
  rfl

private theorem G_preserves : Diagram.PreservesProducts P G := by
  apply (Diagram.preservesProducts_iff P G).mpr
  intro X n
  have h : (fun v : (G.presheaf.value (P.obj X)).obj n ↦
      fun i ↦ Diagram.act G (P.leg X i n) v) =
      fun v i ↦ comp (P.leg X i n) v := by
    funext v i
    exact G_act _ _
  rw [h]
  exact P.bijective X twoObj n

private def strictG : StrictDiagram P := ⟨G, G_preserves⟩

/-- Positive witness: `StrictDiagram P` carries a combinatorial simplicial model structure and
the right derived inclusion is fully faithful with `G` in its essential image. -/
example :
    (letI := modelCategory P; IsCombinatorialModelCategory.{0} (StrictDiagram P)) ∧
    (letI := modelCategory P; IsSimplicialModelCategory (StrictDiagram P)) ∧
    Nonempty ((derivedInclusion P).FullyFaithful) ∧
    (derivedInclusion P).essImage ((toHomotopyCategory C).obj G) :=
  ⟨isCombinatorialModelCategory P, isSimplicialModelCategory P,
    ⟨derivedInclusionFullyFaithful P⟩,
    (essImage_derivedInclusion_iff P G).2 (weaklyPreservesProducts_of_preserves P G G_preserves)⟩

/-- The pointwise product of `G` with the 1-simplex `Δ[1]`. -/
private def thickG : SimplicialPresheafDiagram C :=
  SimplicialPresheafDiagram.tensorObject G Δ[1]

private def collapse : thickG ⟶ G :=
  SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ fst (G.presheaf.value c) Δ[1])
    (fun x y ↦ by
      change (SimplicialPresheafDiagram.tensorObject G Δ[1]).presheaf.action x y ≫ _ = _
      rw [SimplicialPresheafDiagram.tensorObject_action]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨h, v, k⟩
      rfl)

private theorem collapse_weakEquivalence :
    SimplicialPresheafDiagram.projectiveWeakEquivalences C collapse := by
  intro c
  have hcomp : SimplicialPresheafDiagram.component collapse c = fst (G.presheaf.value c) Δ[1] := by
    unfold collapse
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c
  rw [hcomp]
  have hΔ : simplicialGeometricWeakEquivalences (toUnit (Δ[1] : SSet.{0})) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      (isWeaklyContractible_stdSimplex _)
      ((isWeaklyContractible_iff_of_iso
        (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀)).2
          (isWeaklyContractible_stdSimplex _))
  have h1 := simplicialGeometricWeakEquivalences_tensor (𝟙 (G.presheaf.value c)) _
    (simplicialGeometricWeakEquivalences.id_mem _) hΔ
  have hρ : simplicialGeometricWeakEquivalences (ρ_ (G.presheaf.value c)).hom := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    exact Functor.map_isIso _ (ρ_ (G.presheaf.value c)).hom
  have e : fst (G.presheaf.value c) Δ[1] =
      (𝟙 (G.presheaf.value c) ⊗ₘ toUnit (Δ[1] : SSet.{0})) ≫ (ρ_ (G.presheaf.value c)).hom := rfl
  rw [e]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1 hρ

/-- Positive weak-not-strict witness: `G × Δ[1]` does NOT strictly preserve finite products
(its value at the empty product `0` has two distinct vertices). -/
example : ¬ Diagram.PreservesProducts P thickG := by
  intro hp
  have hbij := (Diagram.preservesProducts_iff P thickG).mp hp emptyFamily (op ⦋0⦌)
  let v₀ : (G.presheaf.value (P.obj emptyFamily)).obj (op ⦋0⦌) :=
    fun _ j ↦ Fin.elim0 ((indices emptyFamily j).1)
  let a (i : Fin 2) : (thickG.presheaf.value (P.obj emptyFamily)).obj (op ⦋0⦌) :=
    (v₀, stdSimplex.obj₀Equiv.symm i)
  have heq : a 0 = a 1 := hbij.1 (funext fun i ↦ Fin.elim0 i)
  have hi := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd heq)
  exact (by decide : (0 : Fin 2) ≠ 1) hi

/-- Positive weak-not-strict witness: `G × Δ[1]` weakly preserves finite products, lies in the
essential image of `derivedInclusion P`, and is isomorphic in `HomotopyCategory C` to the image
of `strictG`. -/
example :
    Diagram.WeaklyPreservesProducts P thickG ∧
    (derivedInclusion P).essImage ((toHomotopyCategory C).obj thickG) ∧
    Nonempty ((derivedInclusion P).obj ((toStrictHomotopyCategory P).obj strictG) ≅
      (toHomotopyCategory C).obj thickG) := by
  have hw : Diagram.WeaklyPreservesProducts P thickG :=
    (weaklyPreservesProducts_iff_of_weakEquivalence P collapse collapse_weakEquivalence).2
      (weaklyPreservesProducts_of_preserves P G G_preserves)
  have hiso : IsIso ((toHomotopyCategory C).map collapse) := by
    let := SimplicialPresheafDiagram.projectiveModelCategory C
    exact Localization.inverts (toHomotopyCategory C)
      (HomotopicalAlgebra.weakEquivalences (SimplicialPresheafDiagram C))
      collapse collapse_weakEquivalence
  exact ⟨hw, (essImage_derivedInclusion_iff P thickG).2 hw,
    ⟨((asIso (derivedInclusionComparison P)).app strictG).symm ≪≫
      (asIso ((toHomotopyCategory C).map collapse)).symm⟩⟩

/-- Value function for the negative witness: a point at `0`, and two discrete vertices at `n + 1`. -/
private def badValue (n : ℕ) : SSet.{0} :=
  Nat.casesOn n Δ[0] (fun _ ↦ (SimplicialObject.const (Type 0)).obj (Fin 2))

private def badAction (x y : ℕ) :
    ((show C from x) ⟶[SSet.{0}] (show C from y)) ⊗ badValue y ⟶ badValue x :=
  Nat.casesOn (motive := fun x ↦ ((show C from x) ⟶[SSet.{0}] (show C from y)) ⊗ badValue y ⟶ badValue x) x
    (stdSimplex.isTerminalObj₀.from _)
    (fun _ ↦ Nat.casesOn (motive := fun y ↦
        ((show C from (_ + 1)) ⟶[SSet.{0}] (show C from y)) ⊗ badValue y ⟶
          (SimplicialObject.const (Type 0)).obj (Fin 2)) y
      { app _ := ↾fun p ↦ Fin.elim0 (p.1 0 0)
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext
          intro p
          exact Fin.elim0 (p.1 0 0) }
      (fun _ ↦ snd _ _))

/-- A simplicial diagram on the non-discrete simplicial category `C` that strictly preserves the
empty product (`badDiag(0) = Δ[0]`) yet fails binary product preservation. -/
private def badDiag : SimplicialPresheafDiagram C :=
  ⟨SimplicialPresheaf.ofAction (fun x : C ↦ badValue x) (fun x y : C ↦ badAction x y)
    (fun x : C ↦ by
      cases x with
      | zero => exact stdSimplex.isTerminalObj₀.hom_ext _ _
      | succ x =>
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro v
        rfl)
    (fun x y z : C ↦ by
      cases x with
      | zero => exact stdSimplex.isTerminalObj₀.hom_ext _ _
      | succ x =>
        cases y with
        | zero =>
          apply NatTrans.ext
          funext n
          apply ConcreteCategory.hom_ext
          intro p
          exact Fin.elim0 (p.1 0 0)
        | succ y =>
          cases z with
          | zero =>
            apply NatTrans.ext
            funext n
            apply ConcreteCategory.hom_ext
            intro p
            exact Fin.elim0 (p.2.1 0 0)
          | succ z =>
            apply NatTrans.ext
            funext n
            apply ConcreteCategory.hom_ext
            rintro ⟨_, _, v⟩
            rfl)⟩

/-- `badDiag` strictly preserves the empty product. -/
example : IsIso (Diagram.productComparison P badDiag emptyFamily) := by
  let emptyTuple : SSet.{0} :=
    tuple (fun i : Fin emptyFamily.size ↦ badDiag.presheaf.value (emptyFamily.obj i))
  have ht : IsTerminal emptyTuple :=
    IsTerminal.ofUniqueHom (fun S : SSet.{0} ↦ tupleLift fun i : Fin 0 ↦ Fin.elim0 i)
      (fun S f ↦ (tupleIsLimit _).hom_ext fun ⟨i⟩ ↦ Fin.elim0 i)
  have hP0 : P.obj emptyFamily = zeroObj := by
    change Fintype.card (Σ i : Fin 0, Fin (Fin.elim0 i)) = 0
    exact Fintype.card_eq_zero
  have hval : IsTerminal (badDiag.presheaf.value (P.obj emptyFamily)) := by
    change IsTerminal (badValue (P.obj emptyFamily))
    rw [hP0]
    exact stdSimplex.isTerminalObj₀
  have hcomp : Diagram.productComparison P badDiag emptyFamily =
      (hval.uniqueUpToIso ht).hom := ht.hom_ext _ _
  rw [hcomp]
  infer_instance

/-- Negative witness: `badDiag` fails binary product preservation on `π₀` (the comparison map
at `pairFamily` hits only the diagonal `Fin 2 → Fin 2 × Fin 2`, missing `(0, 1)`) and therefore
lies outside the essential image of `derivedInclusion P`. -/
example :
    ¬ Diagram.WeaklyPreservesProducts P badDiag ∧
    ¬ (derivedInclusion P).essImage ((toHomotopyCategory C).obj badDiag) := by
  have hnot : ¬ Diagram.WeaklyPreservesProducts P badDiag := by
    intro hw
    have hc : Function.Bijective (mapπ₀ (Diagram.productComparison P badDiag pairFamily)) :=
      (isIso_iff_bijective _).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _ (hw pairFamily))
    let T : SSet.{0} := tuple (fun _ : Fin 2 ↦ (SimplicialObject.const (Type 0)).obj (Fin 2))
    let target : T _⦋0⦌ := fun i : Fin 2 ↦ i
    obtain ⟨u, hu⟩ := hc.2 (π₀.mk (X := T) target)
    obtain ⟨v, rfl⟩ := π₀.mk_surjective u
    let check : π₀ T → Prop :=
      π₀.lift (X := T) (fun f ↦ f 0 = f 1) (fun x y e ↦ by
        have hxy : x = y := e.src_eq.symm.trans e.tgt_eq
        rw [hxy])
    have heq : check (mapπ₀ (Diagram.productComparison P badDiag pairFamily) (π₀.mk v)) =
        check (π₀.mk (X := T) target) := congrArg check hu
    have hP2 : P.obj pairFamily = twoObj := by
      change Fintype.card (Σ _ : Fin 2, Fin 1) = 2
      simp
    have hact_aux : ∀ (y : ℕ) (_ : y = 2) (w : (badValue y).obj (op ⦋0⦌))
        (a b : (oneObj ⟶[SSet.{0}] (show C from y)).obj (op ⦋0⦌)),
        (badAction 1 y).app (op ⦋0⦌) ⟨a, w⟩ = (badAction 1 y).app (op ⦋0⦌) ⟨b, w⟩ := by
      rintro _ rfl _ _ _
      rfl
    have hdiag : ((Diagram.productComparison P badDiag pairFamily).app (op ⦋0⦌) v) 0 =
        ((Diagram.productComparison P badDiag pairFamily).app (op ⦋0⦌) v) 1 := by
      change (badDiag.presheaf.action oneObj (P.obj pairFamily)).app (op ⦋0⦌)
          ⟨P.leg pairFamily 0 (op ⦋0⦌), v⟩ =
        (badDiag.presheaf.action oneObj (P.obj pairFamily)).app (op ⦋0⦌)
          ⟨P.leg pairFamily 1 (op ⦋0⦌), v⟩
      have hbad : badDiag.presheaf.action oneObj (P.obj pairFamily) =
          badAction 1 (P.obj pairFamily) := by
        unfold badDiag
        rw [SimplicialPresheaf.ofAction_action]
      rw [hbad]
      exact hact_aux (P.obj pairFamily) hP2 v _ _
    have h01 : (0 : Fin 2) = 1 := Eq.mp heq hdiag
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  exact ⟨hnot, fun h ↦ hnot ((essImage_derivedInclusion_iff P badDiag).1 h)⟩

/-- Covariant `FiniteProducts` witness on `Cᵒᵖ` and discrete Quillen-equivalence compatibility on
the terminal ordinary category `PUnit`. -/
example :
    let FP : FiniteProducts (EnrichedCat.of SSet.{0} ℕᵒᵖ) :=
      { obj := fun X ↦ op (P.obj ⟨X.size, fun i ↦ (X.obj i).unop⟩)
        π := fun X i ↦ P.ι ⟨X.size, fun j ↦ (X.obj j).unop⟩ i
        bijective := fun X d n ↦ P.bijective ⟨X.size, fun j ↦ (X.obj j).unop⟩ d.unop n }
    (letI := modelCategory FP.toOppositeProducts;
      IsSimplicialModelCategory (StrictDiagram FP.toOppositeProducts)) ∧
    (letI := modelCategory (discreteProducts (PUnit.{1}));
      letI := ProductPreservingDiagramModel.modelCategory (C := PUnit.{1});
      (discreteStrictDiagramEquiv_isQuillenAdjunction (PUnit.{1})).leftDerived.IsEquivalence ∧
      (discreteStrictDiagramEquiv_isQuillenAdjunction (PUnit.{1})).rightDerived.IsEquivalence) :=
  ⟨isSimplicialModelCategory _, discreteStrictDiagramEquiv_isQuillenEquivalence (PUnit.{1})⟩

end HigherToposTheory.SimplicialProductPreservingModel.Examples
