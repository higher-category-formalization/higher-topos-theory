module

public import HigherToposTheory.Chapter6.MappingSpaceLoopTorsor
public import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.PullbackSquareProducts
import all HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.PointedGroupObjects
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.MappingSpaceLoops
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.MappingSpaceLoopTorsor

/-!
# Pullbacks of slices and products of arrows

Let `z : s ⟶ x` be a morphism of a quasicategory. The pullback `s ×_x k` of an object `k` of the
slice over `x` is the source of the product of `z` and `k` in the slice. Here this is made natural
in `k` on the level of homotopy categories.

A natural family of squares with last corner `x` gives a natural family of squares of arrows to `x`:
at the vertex `(s, h)` it is the arrow `t ↦ U(max s t, max h t)`. The left and the upper sides are
natural transformations, and the last corner is the identity of `x`, a final object. A pullback
square over a final object is a product (`IsPullbackSquare.nonempty_isLimit_binaryFan`).

- `exists_products_of_slicePullback`: the functor of products, with values in the arrows to `x`, and
  its projections.
- `exists_endofunctor_products_of_slicePullback`: the same as an endofunctor of the homotopy
  category of the slice.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev iv (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

open ColimitTransformation (lift_const_one_intervalMax lift_intervalMax_const_one
  lift_const_zero_intervalMax lift_intervalMax_const_zero)

variable {C K : SSet.{u}} {x : C _⦋0⦌}

/-- The contraction `(s, k, h), t ↦ (max s t, k, max h t)` of `Δ¹ ⊗ (K ⊗ Δ¹)` to the last
corner. -/
private def contract : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) ⊗ (Δ[1] : SSet.{u}) ⟶
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ intervalMax)
    (lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax))

private theorem ι₀_contract : SSet.ι₀ ≫ contract (K := K) = 𝟙 _ := by
  have h₁ : SSet.ι₀ ≫
      lift (fst ((Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) Δ[1] ≫ fst _ _) (snd _ _) =
      lift (fst _ _) (SSet.const (iv 0)) := by
    ext1 <;> simp
  have h₂ : SSet.ι₀ ≫
      lift (fst ((Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) Δ[1] ≫ snd _ _ ≫ snd _ _)
      (snd _ _) = lift (snd _ _ ≫ snd _ _) (SSet.const (iv 0)) := by
    ext1 <;> simp
  rw [contract, comp_lift, comp_lift, ← Category.assoc, h₁, lift_intervalMax_const_zero,
    ← Category.assoc _ _ intervalMax,
    h₂, lift_intervalMax_const_zero]
  ext1
  · simp
  · ext1 <;> simp

private theorem ι₁_contract : SSet.ι₁ ≫ contract (K := K) =
    lift (SSet.const (iv 1)) (lift (snd _ _ ≫ fst _ _) (SSet.const (iv 1))) := by
  have h₁ : SSet.ι₁ ≫
      lift (fst ((Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) Δ[1] ≫ fst _ _) (snd _ _) =
      lift (fst _ _) (SSet.const (iv 1)) := by
    ext1 <;> simp
  have h₂ : SSet.ι₁ ≫
      lift (fst ((Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) Δ[1] ≫ snd _ _ ≫ snd _ _)
      (snd _ _) = lift (snd _ _ ≫ snd _ _) (SSet.const (iv 1)) := by
    ext1 <;> simp
  rw [contract, comp_lift, comp_lift, ← Category.assoc, h₁, lift_intervalMax_const_one,
    ← Category.assoc _ _ intervalMax,
    h₂, lift_intervalMax_const_one]
  congr 1

/-- A family of squares with last corner `x`, as a family of squares of arrows to `x`. -/
private def arrowSquares (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ arrowsTo x :=
  arrowsMk (contract ≫ U) (by
    rw [← Category.assoc, ι₁_contract]
    have h : lift (SSet.const (iv 1)) (lift (snd _ _ ≫ fst _ _) (SSet.const (iv 1))) =
        (snd (Δ[1] : SSet.{u}) (K ⊗ (Δ[1] : SSet.{u})) ≫ fst _ _) ≫
          lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) := by
      simp [comp_lift, SSet.comp_const]
    rw [h, Category.assoc, hU, SSet.comp_const])

private theorem arrowSquares_source (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x) :
    arrowSquares U hU ≫ pullback.fst _ _ ≫ arrowEndpoint C 0 = U := by
  rw [arrowSquares, arrowsMk_source, ← Category.assoc, ι₀_contract, Category.id_comp]

/-! ### Natural transformations -/

/-- The nondegenerate edge of `Δ[1]`. -/
private def unitInterval : Edge (iv.{u} 0) (iv 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const])

/-- The natural transformation of homotopy categories given by a cylinder. -/
private def cylinderNatTrans {E : SSet.{u}} (G : K ⊗ (Δ[1] : SSet.{u}) ⟶ E) :
    mapHomotopyCategory (SSet.ι₀ ≫ G) ⟶ mapHomotopyCategory (SSet.ι₁ ≫ G) :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun k ↦ homMk (pairEdge G (.id k) unitInterval))
    (by
      intro k k' e
      exact (homMk_pairEdge_square (K := (Δ[1] : SSet.{u})) G (Edge.mk e.edge e.src_eq e.tgt_eq)
        unitInterval).symm)

private theorem cylinderNatTrans_app {E : SSet.{u}} (G : K ⊗ (Δ[1] : SSet.{u}) ⟶ E) (k : K _⦋0⦌) :
    (cylinderNatTrans G).app (HomotopyCategory.mk k) = homMk (pairEdge G (.id k) unitInterval) :=
  rfl

private theorem yonedaEquiv_symm_pairEdge {E : SSet.{u}} (G : K ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (k : K _⦋0⦌) : SSet.yonedaEquiv.symm (pairEdge G (.id k) unitInterval).edge =
      lift (SSet.const k) (𝟙 _) ≫ G := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  refine congrArg (G.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact (SimplicialHomotopyGroup.yonedaEquiv_const_edge (x := k)).symm

section Squares

/-- The cylinder of the upper sides. -/
private def topCylinder (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ arrowsTo x :=
  lift (SSet.const (iv 0)) (𝟙 _) ≫ arrowSquares U hU

/-- The cylinder of the left sides. -/
private def leftCylinder (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ arrowsTo x :=
  lift (snd _ _) (lift (fst _ _) (SSet.const (iv 0))) ≫ arrowSquares U hU

private theorem ι₀_cylinders (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x) :
    SSet.ι₀ ≫ topCylinder U hU = SSet.ι₀ ≫ leftCylinder U hU := by
  rw [topCylinder, leftCylinder, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext1
  · simp [SSet.comp_const]
  · ext1 <;> simp [SSet.comp_const]

/-- The square of arrows to `x` at the vertex `k`. -/
private def squareAt (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x)
    (k : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ arrowsTo x :=
  (Δ[1] : SSet.{u}) ◁ lift (SSet.const k) (𝟙 _) ≫ arrowSquares U hU

private theorem yonedaEquiv_symm_prodEdge {L M E : SSet.{u}} (G : L ⊗ M ⟶ E) {a b : L _⦋0⦌}
    {c d : M _⦋0⦌} (f : Edge a b) (g : Edge c d) : SSet.yonedaEquiv.symm (pairEdge G f g).edge =
      lift (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge) ≫ G := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  exact congrArg (G.app (op ⦋1⦌)) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply _).symm
    (SSet.yonedaEquiv.apply_symm_apply _).symm)

private theorem yonedaEquiv_symm_id {X : SSet.{u}} (k : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id k).edge = (SSet.const k : (Δ[1] : SSet.{u}) ⟶ X) := by
  rw [Equiv.symm_apply_eq]
  exact (SimplicialHomotopyGroup.yonedaEquiv_const_edge (x := k)).symm

private theorem yonedaEquiv_symm_unitInterval :
    SSet.yonedaEquiv.symm (unitInterval.{u}).edge = 𝟙 _ :=
  SSet.yonedaEquiv.symm_apply_apply _

/-- The last corner of the square at `k`. -/
private def lastCorner (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x)
    (k : K _⦋0⦌) :
    (arrowsTo x) _⦋0⦌ := (arrowSquares U hU).app (op ⦋0⦌) (iv 1, (k, iv 1))

private theorem isSquareWithSides_squareAt (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x)
    (k : K _⦋0⦌) :
    ∃ (f : Edge ((SSet.ι₁ ≫ leftCylinder U hU).app (op ⦋0⦌) k) (lastCorner U hU k))
      (g : Edge ((SSet.ι₁ ≫ topCylinder U hU).app (op ⦋0⦌) k) (lastCorner U hU k)),
    IsSquareWithSides (squareAt U hU k) (pairEdge (leftCylinder U hU) (.id k) unitInterval)
      ((pairEdge (topCylinder U hU) (.id k) unitInterval).ofEq
        (ConcreteCategory.congr_hom (congr_app (ι₀_cylinders U hU) (op ⦋0⦌)) k) rfl) f g := by
  have hc {X Y : SSet.{u}} (y : Y _⦋0⦌) (a : X _⦋0⦌) :
      (SSet.const y : X ⟶ Y).app (op ⦋0⦌) a = y := by
    simp
  refine ⟨(pairEdge (arrowSquares U hU) (.id (iv 1))
      ((prodEdge (.id k) unitInterval :
        Edge (X := K ⊗ (Δ[1] : SSet.{u})) (k, iv 0) (k, iv 1)))).ofEq
        ?_ rfl, (pairEdge (arrowSquares U hU) unitInterval (.id (X := K ⊗ (Δ[1] : SSet.{u}))
          (k, iv 1))).ofEq ?_ rfl, ?_, ?_, ?_, ?_⟩
  · exact congrArg ((arrowSquares U hU).app (op ⦋0⦌)) (Prod.ext (hc (iv 1) k).symm (Prod.ext rfl
      (hc (X := K ⊗ (Δ[1] : SSet.{u})) (iv 0) (k, (SSet.const (iv 1)).app (op ⦋0⦌) k)).symm))
  · exact congrArg ((arrowSquares U hU).app (op ⦋0⦌)) (Prod.ext
      (hc (X := K ⊗ (Δ[1] : SSet.{u})) (iv 0) (k, (SSet.const (iv 1)).app (op ⦋0⦌) k)).symm
        (Prod.ext rfl (hc (iv 1) k).symm))
  · rw [yonedaEquiv_symm_pairEdge, leftCylinder, squareAt, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext1
    · simp
    · ext1 <;> simp [SSet.comp_const]
  · refine (yonedaEquiv_symm_pairEdge (topCylinder U hU) k).trans ?_
    rw [topCylinder, squareAt, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext1
    · simp [SSet.comp_const]
    · ext1 <;> simp [SSet.comp_const]
  · refine (yonedaEquiv_symm_prodEdge _ _ _).trans ?_
    rw [yonedaEquiv_symm_id, squareAt, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext1
    · simp
    · refine (yonedaEquiv_symm_prodEdge (𝟙 _) (Edge.id k) unitInterval).trans ?_
      rw [yonedaEquiv_symm_id, yonedaEquiv_symm_unitInterval]
      simp
  · refine (yonedaEquiv_symm_prodEdge _ _ _).trans ?_
    refine (congrArg₂ (fun a b ↦ lift a b ≫ arrowSquares U hU) yonedaEquiv_symm_unitInterval
      (yonedaEquiv_symm_id (X := K ⊗ (Δ[1] : SSet.{u})) (k, iv 1))).trans ?_
    rw [squareAt, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext1
    · simp
    · have h₁ := SSet.const_comp (X := (Δ[1] : SSet.{u})) (Y := K ⊗ (Δ[1] : SSet.{u})) (k, iv 1)
        (fst _ _)
      have h₂ := SSet.const_comp (X := (Δ[1] : SSet.{u})) (Y := K ⊗ (Δ[1] : SSet.{u})) (k, iv 1)
        (snd _ _)
      ext1
      · simp only [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, comp_lift, lift_fst,
          SSet.comp_const]
        exact h₁
      · simp only [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc, comp_lift, lift_snd,
          Category.comp_id]
        exact h₂

/-- The arrow `id_x` is a final object of the arrows to `x`. -/
private theorem isFinal_of_comp_fst [C.Quasicategory] [(arrowsTo x).Quasicategory]
    {z : (arrowsTo x) _⦋0⦌} (hz : SSet.yonedaEquiv.symm z ≫ pullback.fst _ _ =
      curry (SSet.const x : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ C)) : IsFinal _ z := by
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h := (isFinal_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _))
      _).2 (isFinal_overcategoryVertex_id x)
  refine (congrArg (IsFinal _) (SSet.yonedaEquiv.symm.injective (arrowsTo_hom_ext ?_))).mp h
  rw [hz]
  apply uncurry_injective
  let f : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
    SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id x))
  have h₁ := fatOvercategoryFixedTargetIso_hom_fst (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    (f ≫ fatOvercategoryComparison _)
  rw [fatOvercategoryHomEquiv_comparison] at h₁
  have h₂ : SSet.yonedaEquiv.symm ((overcategoryToFixedTargetArrowFiber (SSet.const x)).app
      (op ⦋0⦌) (overcategoryVertex (Edge.id x))) = f ≫ overcategoryToFixedTargetArrowFiber _ :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [h₂, overcategoryToFixedTargetArrowFiber]
  simp only [Category.assoc] at h₁ ⊢
  have h₃ : (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[0] : SSet.{u}) f).val =
      SSet.const x := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, yonedaEquiv_symm_id, SSet.comp_const]
  rw [h₁, h₃, uncurry_curry]
  simp only [SSet.comp_const]

private theorem isFinal_lastCorner [C.Quasicategory] [(arrowsTo x).Quasicategory]
    (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x)
    (k : K _⦋0⦌) : IsFinal _ (lastCorner U hU k) := by
  apply isFinal_of_comp_fst
  have h : SSet.yonedaEquiv.symm (lastCorner U hU k) =
      lift (SSet.const (iv 1)) (lift (SSet.const k) (SSet.const (iv 1))) ≫ arrowSquares U hU := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact congrArg ((arrowSquares U hU).app (op ⦋0⦌)) (Prod.ext (SSet.yonedaEquiv_const _).symm
      (Prod.ext (SSet.yonedaEquiv_const _).symm (SSet.yonedaEquiv_const _).symm))
  rw [h, arrowSquares, comp_arrowsMk, arrowsMk_fst]
  congr 1
  have h₁ : (lift (SSet.const (iv 1)) (lift (SSet.const k) (SSet.const (iv 1))) :
      (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) ▷ (Δ[1] : SSet.{u}) ≫
      contract (K := K) = (SSet.const k : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ K) ≫
        lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) := by
    have h₂ : (lift (SSet.const (iv 1)) (lift (SSet.const k) (SSet.const (iv 1))) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) ▷ (Δ[1] : SSet.{u}) ≫
          lift (fst _ _ ≫ fst _ _) (snd _ _) = lift (SSet.const (iv 1)) (snd _ _) := by
      ext1 <;> simp [SSet.comp_const]
    have h₃ : (lift (SSet.const (iv 1)) (lift (SSet.const k) (SSet.const (iv 1))) :
        (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u}))) ▷ (Δ[1] : SSet.{u}) ≫
          lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) = lift (SSet.const (iv 1)) (snd _ _) := by
      ext1 <;> simp [SSet.comp_const]
    rw [contract, comp_lift, comp_lift, ← Category.assoc, h₂, lift_const_one_intervalMax,
      ← Category.assoc _ _ intervalMax, h₃, lift_const_one_intervalMax]
    simp [comp_lift, SSet.comp_const]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) h₁)) |>.trans ?_
  rw [Category.assoc, hU, SSet.comp_const, SSet.comp_const]

/-- The left and the upper sides of the squares are the projections of products in the homotopy
category. -/
private theorem nonempty_isLimit_squareAt [C.Quasicategory] [(arrowsTo x).Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (U : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C)
    (hU : lift (SSet.const (iv 1)) (lift (𝟙 K) (SSet.const (iv 1))) ≫ U = SSet.const x) (k : K _⦋0⦌)
    (hk : IsPullbackSquare ((Δ[1] : SSet.{u}) ◁ lift (SSet.const k) (𝟙 _) ≫ U)) :
    Nonempty (IsLimit (BinaryFan.mk ((cylinderNatTrans (leftCylinder U hU)).app (.mk k))
      (eqToHom (congrArg (fun f ↦ (mapHomotopyCategory f).obj (.mk k)) (ι₀_cylinders U hU).symm) ≫
        (cylinderNatTrans (topCylinder U hU)).app (.mk k)))) := by
  obtain ⟨f, g, h⟩ := isSquareWithSides_squareAt U hU k
  have hp : IsPullbackSquare (squareAt U hU k) := by
    refine (isRightFibration_arrowsSource.isPullbackSquare_comp_iff hC _).1 ?_
    rw [squareAt, Category.assoc, arrowSquares_source]
    exact hk
  obtain ⟨hl⟩ := hp.nonempty_isLimit_binaryFan h (isFinal_lastCorner U hU k)
  have key {y y' z : (arrowsTo x) _⦋0⦌} (e : Edge y z) (hy : y = y') :
      homMk (e.ofEq hy rfl) = eqToHom (congrArg HomotopyCategory.mk hy.symm) ≫ homMk e := by
    subst hy
    exact (Category.id_comp _).symm
  have e := key (pairEdge (topCylinder U hU) (.id k) unitInterval)
    (ConcreteCategory.congr_hom (congr_app (ι₀_cylinders U hU) (op ⦋0⦌)) k)
  exact ⟨(congrArg (fun g ↦ IsLimit (BinaryFan.mk
    (homMk (pairEdge (leftCylinder U hU) (.id k) unitInterval)) g)) e).mp hl⟩

end Squares

private theorem lift_const_uncurry {S L : SSet.{u}} (g : S ⟶ L)
    (Q : L ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    lift (SSet.const (iv i)) g ≫ uncurry Q = g ≫ Q ≫ arrowEndpoint C i := by
  have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint i (uncurry Q)
  rw [curry_uncurry] at h
  rw [h, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext1
  · exact (SSet.comp_const g _).symm
  · exact (Category.comp_id _).symm

private theorem uncurry_const {S : SSet.{u}} (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    uncurry (SSet.const w : S ⟶ _) =
      fst _ _ ≫ SSet.yonedaEquiv.symm (arrowVertexEdge w).edge := by
  have h : (SSet.const w : S ⟶ _) = stdSimplex.isTerminalObj₀.from S ≫ SSet.yonedaEquiv.symm w := by
    rw [SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_const _).symm, SSet.comp_const]
  have h' : SSet.yonedaEquiv.symm (arrowVertexEdge w).edge = lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm w) :=
    SSet.yonedaEquiv.symm_apply_apply _
  rw [h, h', uncurry_natural_left, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext1
  · simp
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

section SlicePullback

variable {s : C _⦋0⦌} {z : Edge s x}
  (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm z.edge))

private theorem family_corner : lift (SSet.const (iv 1)) (lift (𝟙 _) (SSet.const (iv 1))) ≫
    uncurry P.square = SSet.const x := by
  rw [lift_const_uncurry, P.square_target, lift_snd_assoc, SSet.const_comp]
  have h : (SSet.yonedaEquiv.symm z.edge).app (op ⦋0⦌) (iv 1) = x := by
    apply SSet.yonedaEquiv.symm.injective
    have h₁ := z.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h₁
    refine (SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_const _).symm).trans (h₁.trans ?_)
    rfl
  exact congrArg SSet.const h

private theorem ι₁_topCylinder :
    SSet.ι₁ ≫ topCylinder (uncurry P.square) (family_corner P) = sliceToArrows x := by
  apply arrowsTo_hom_ext
  refine Eq.trans ?_ P.square_one
  apply uncurry_injective
  rw [topCylinder, arrowSquares, comp_arrowsMk, comp_arrowsMk, arrowsMk_fst, uncurry_curry,
    uncurry_natural_left]
  have h₁ : (β_ (Δ[1] : SSet.{u}) _).hom ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) ≫
      (lift (SSet.const (iv 0)) (𝟙 (simplicialOvercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⊗ (Δ[1] : SSet.{u})))) ▷ (Δ[1] : SSet.{u}) ≫
        lift (fst _ _ ≫ fst _ _) (snd _ _) = lift (SSet.const (iv 0)) (fst _ _) := by
    ext1 <;> simp [SSet.comp_const]
  have h₂ : (β_ (Δ[1] : SSet.{u}) _).hom ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) ≫
      (lift (SSet.const (iv 0)) (𝟙 (simplicialOvercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⊗ (Δ[1] : SSet.{u})))) ▷ (Δ[1] : SSet.{u}) ≫
        lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) = lift (SSet.const (iv 1)) (fst _ _) := by
    ext1 <;> simp [SSet.comp_const]
  have h : (β_ (Δ[1] : SSet.{u}) _).hom ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) ≫
      (lift (SSet.const (iv 0)) (𝟙 (simplicialOvercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⊗ (Δ[1] : SSet.{u})))) ▷ (Δ[1] : SSet.{u}) ≫
        contract = (Δ[1] : SSet.{u}) ◁ SSet.ι₁ := by
    ext1
    · have := congrArg (· ≫ intervalMax) h₁
      simp only [Category.assoc, lift_const_zero_intervalMax] at this
      simpa [contract] using this
    · ext1
      · simp [contract]
      · have := congrArg (· ≫ intervalMax) h₂
        simp only [Category.assoc, lift_const_one_intervalMax] at this
        simpa [contract, SSet.comp_const] using this
  simpa only [Category.assoc] using congrArg (· ≫ uncurry P.square) h

private theorem ι₀_leftCylinder_source :
    (SSet.ι₀ ≫ leftCylinder (uncurry P.square) (family_corner P)) ≫ pullback.fst _ _ ≫
      arrowEndpoint C 0 = P.functor ≫ simplicialOvercategoryProjection _ := by
  have h : SSet.ι₀ ≫ lift (snd _ _) (lift (fst _ _) (SSet.const (iv 0))) =
      lift (SSet.const (iv 0)) (SSet.ι₀ (X := simplicialOvercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) := by
    ext1
    · simp
    · ext1 <;> simp [SSet.comp_const]
  rw [leftCylinder, Category.assoc, Category.assoc, arrowSquares_source, ← Category.assoc, h,
    lift_const_uncurry, ← Category.assoc, P.square_zero, Category.assoc, overcategoryArrow_source]

private theorem ι₁_leftCylinder :
    SSet.ι₁ ≫ leftCylinder (uncurry P.square) (family_corner P) =
      SSet.const ((sliceToArrows x).app (op ⦋0⦌) (overcategoryVertex z)) := by
  apply arrowsTo_hom_ext
  rw [SSet.const_comp]
  have h₀ : (pullback.fst (arrowEndpoint C 1) (SSet.const x)).app (op ⦋0⦌)
      ((sliceToArrows x).app (op ⦋0⦌) (overcategoryVertex z)) =
        (overcategoryArrow (SSet.const x)).app (op ⦋0⦌) (overcategoryVertex z) := rfl
  rw [h₀]
  apply uncurry_injective
  rw [uncurry_const, arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex,
    leftCylinder, arrowSquares, comp_arrowsMk, comp_arrowsMk, arrowsMk_fst, uncurry_curry]
  let K := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have h₁ : (β_ (Δ[1] : SSet.{u}) K).hom ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) ≫
      (lift (snd _ _) (lift (fst _ _) (SSet.const (iv 0)))) ▷ (Δ[1] : SSet.{u}) ≫
        lift (fst _ _ ≫ fst _ _) (snd _ _) = lift (SSet.const (iv 1)) (fst _ _) := by
    ext1 <;> simp [SSet.comp_const]
  have h₂ : (β_ (Δ[1] : SSet.{u}) K).hom ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) ≫
      (lift (snd _ _) (lift (fst _ _) (SSet.const (iv 0)))) ▷ (Δ[1] : SSet.{u}) ≫
        lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) = lift (SSet.const (iv 0)) (fst _ _) := by
    ext1 <;> simp [SSet.comp_const]
  have h : (β_ (Δ[1] : SSet.{u}) K).hom ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{u})) ≫
      (lift (snd _ _) (lift (fst _ _) (SSet.const (iv 0)))) ▷ (Δ[1] : SSet.{u}) ≫
        contract = lift (SSet.const (iv 1)) (lift (snd _ _) (fst _ _)) := by
    ext1
    · have := congrArg (· ≫ intervalMax) h₁
      simp only [Category.assoc, lift_const_one_intervalMax] at this
      simpa [contract] using this
    · ext1
      · simp [contract]
      · have := congrArg (· ≫ intervalMax) h₂
        simp only [Category.assoc, lift_const_zero_intervalMax] at this
        simpa [contract, SSet.comp_const] using this
  have h' := congrArg (· ≫ uncurry P.square) h
  simp only [Category.assoc] at h'
  rw [h', lift_const_uncurry, P.square_target, lift_snd_assoc]

/-- **Products with an object of the slice.** Let `z : s ⟶ x` be a morphism of `C`, and let `P` be a
pullback functor along `z`. There are a functor `D` from the homotopy category of the slice over `x`
to the homotopy category of the arrows to `x` and natural transformations from `D` to the comparison
of the two and to the constant functor at `z`. For every object `k` they are the projections of a
product `z × k`, and the source of `D k` is the source `s ×_x k` of the pullback `P k`. -/
theorem exists_products_of_slicePullback [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) :
    ∃ (D : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
        (arrowsTo x).HomotopyCategory)
      (κ : D ⟶ mapHomotopyCategory (overcategoryToFixedTargetArrowFiber (SSet.const x)))
      (π : D ⟶ mapHomotopyCategory (SSet.const ((overcategoryToFixedTargetArrowFiber
        (SSet.const x)).app (op ⦋0⦌) (overcategoryVertex z)))),
      (∀ k, Nonempty (IsLimit (BinaryFan.mk (π.app k) (κ.app k)))) ∧
        Nonempty (D ⋙ mapHomotopyCategory (pullback.fst (arrowEndpoint C 1) (SSet.const x) ≫
          arrowEndpoint C 0) ≅
            mapHomotopyCategory (P.functor ≫ simplicialOvercategoryProjection _)) := by
  have : (arrowsTo x).Quasicategory := inferInstance
  let U := uncurry P.square
  let hU := family_corner P
  have key {f g : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶ arrowsTo x}
      (hf : SSet.ι₁ ≫ topCylinder U hU = f) (hg : SSet.ι₁ ≫ leftCylinder U hU = g) :
      ∃ (κ : mapHomotopyCategory (SSet.ι₀ ≫ leftCylinder U hU) ⟶ mapHomotopyCategory f)
        (π : mapHomotopyCategory (SSet.ι₀ ≫ leftCylinder U hU) ⟶ mapHomotopyCategory g),
        ∀ k, Nonempty (IsLimit (BinaryFan.mk (π.app k) (κ.app k))) := by
    subst hf hg
    refine ⟨eqToHom (congrArg mapHomotopyCategory (ι₀_cylinders U hU).symm) ≫
      cylinderNatTrans _, cylinderNatTrans _, ?_⟩
    intro k
    induction k with | _ k
    have hk : (Δ[1] : SSet.{u}) ◁ lift (SSet.const k) (𝟙 _) ≫ U = P.objectSquare k :=
      (uncurry_natural_left _ _).symm
    obtain ⟨h⟩ := nonempty_isLimit_squareAt hC U hU k (hk ▸ P.isPullbackSquare_objectSquare k)
    refine ⟨(congrArg (fun g ↦ IsLimit (BinaryFan.mk
      ((cylinderNatTrans (leftCylinder U hU)).app (.mk k)) g)) ?_).mp h⟩
    exact ((NatTrans.comp_app _ _ _).trans (congrArg (· ≫ _) (eqToHom_app _ _))).symm
  obtain ⟨κ, π, h⟩ := key (ι₁_topCylinder P) (ι₁_leftCylinder P)
  exact ⟨_, κ, π, h, ⟨(IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
    eqToIso (congrArg mapHomotopyCategory (ι₀_leftCylinder_source P))⟩⟩

end SlicePullback

/-! ### Products in the slice -/

section Transport

variable {H H' B : Type*} [Category* H] [Category* H'] [Category* B]

/-- A natural family of products `J v × J w` in the target of an equivalence `J` comes from a
natural family of products `v × w`. -/
private theorem exists_products_of_isEquivalence (J : H ⥤ H') [J.IsEquivalence] {D₀ : H ⥤ H'}
    (κ₀ : D₀ ⟶ J) {v : H} (π₀ : ∀ w, D₀.obj w ⟶ J.obj v)
    (hπ₀ : ∀ {w w'} (f : w ⟶ w'), D₀.map f ≫ π₀ w' = π₀ w)
    (h₀ : ∀ w, Nonempty (IsLimit (BinaryFan.mk (π₀ w) (κ₀.app w)))) {p : H ⥤ B} {p' : H' ⥤ B}
    (e : J ⋙ p' ≅ p) :
    ∃ (D : H ⥤ H) (κ : D ⟶ 𝟭 H) (π : ∀ w, D.obj w ⟶ v),
      (∀ {w w'} (f : w ⟶ w'), D.map f ≫ π w' = π w) ∧
        (∀ w, Nonempty (IsLimit (BinaryFan.mk (π w) (κ.app w)))) ∧
          Nonempty (D ⋙ p ≅ D₀ ⋙ p') := by
  let ε : J.inv ⋙ J ≅ 𝟭 H' := J.asEquivalence.counitIso
  have hε {a b : H'} (f : a ⟶ b) : J.map (J.inv.map f) ≫ ε.hom.app b = ε.hom.app a ≫ f :=
    ε.hom.naturality f
  let κ (w : H) : J.inv.obj (D₀.obj w) ⟶ w := J.preimage (ε.hom.app _ ≫ κ₀.app w)
  let π (w : H) : J.inv.obj (D₀.obj w) ⟶ v := J.preimage (ε.hom.app _ ≫ π₀ w)
  have hκ (w) : J.map (κ w) = ε.hom.app _ ≫ κ₀.app w := J.map_preimage _
  have hπ (w) : J.map (π w) = ε.hom.app _ ≫ π₀ w := J.map_preimage _
  refine ⟨D₀ ⋙ J.inv, { app := κ, naturality := fun w w' f ↦ J.map_injective ?_ }, π,
    fun f ↦ J.map_injective ?_, fun w ↦ ?_, ⟨?_⟩⟩
  · simp only [Functor.comp_map, Functor.id_map, Functor.map_comp]
    refine (congrArg (_ ≫ ·) (hκ w')).trans
      (Eq.trans ?_ (congrArg (· ≫ J.map f) (hκ w)).symm)
    rw [← Category.assoc, hε, Category.assoc, Category.assoc, κ₀.naturality]
  · simp only [Functor.comp_map, Functor.map_comp, hπ]
    rw [← Category.assoc, hε, Category.assoc, hπ₀]
  · obtain ⟨h⟩ := h₀ w
    refine ⟨BinaryFan.isLimitMk
      (fun s ↦ J.preimage (h.lift (BinaryFan.mk (J.map s.fst) (J.map s.snd)) ≫ ε.inv.app _))
      (fun s ↦ J.map_injective ?_) (fun s ↦ J.map_injective ?_) fun s m h₁ h₂ ↦ ?_⟩
    · rw [J.map_comp, J.map_preimage, hπ, Category.assoc, Iso.inv_hom_id_app_assoc]
      exact h.fac _ ⟨.left⟩
    · rw [J.map_comp, J.map_preimage]
      refine (congrArg (_ ≫ ·) (hκ w)).trans ?_
      rw [Category.assoc, Iso.inv_hom_id_app_assoc]
      exact h.fac _ ⟨.right⟩
    · apply J.map_injective
      rw [J.map_preimage, ← cancel_mono (ε.hom.app _), Category.assoc, Iso.inv_hom_id_app]
      refine BinaryFan.IsLimit.hom_ext h ?_ ?_
      · have := congrArg J.map h₁
        rw [J.map_comp, hπ] at this
        exact (Category.assoc _ _ _).trans (this.trans
          ((congrArg (· ≫ π₀ w) (Category.comp_id _)).trans
            (h.fac (BinaryFan.mk (J.map s.fst) (J.map s.snd)) ⟨.left⟩)).symm)
      · have := (J.map_comp _ _).symm.trans (congrArg J.map h₂)
        replace this := (congrArg (_ ≫ ·) (hκ w)).symm.trans this
        exact (Category.assoc _ _ _).trans (this.trans
          ((congrArg (· ≫ κ₀.app w) (Category.comp_id _)).trans
            (h.fac (BinaryFan.mk (J.map s.fst) (J.map s.snd)) ⟨.right⟩)).symm)
  · exact (Functor.isoWhiskerLeft (D₀ ⋙ J.inv) e.symm) ≪≫
      Functor.isoWhiskerLeft D₀ (Functor.isoWhiskerRight ε p')

end Transport

private theorem map_const_obj {S Y : SSet.{u}} (y : Y _⦋0⦌) (k : S.HomotopyCategory) :
    (mapHomotopyCategory (SSet.const y : S ⟶ Y)).obj k = HomotopyCategory.mk y := by
  induction k with | _ k
  have h : (SSet.const y : S ⟶ Y).app (op ⦋0⦌) k = y := by simp
  exact congrArg HomotopyCategory.mk h

private theorem map_const_comp_eqToHom {S Y : SSet.{u}} [S.Quasicategory] (y : Y _⦋0⦌)
    {k k' : S.HomotopyCategory} (f : k ⟶ k') :
    (mapHomotopyCategory (SSet.const y : S ⟶ Y)).map f ≫ eqToHom (map_const_obj y k') =
      eqToHom (map_const_obj y k) := by
  induction k with | _ k
  induction k' with | _ k'
  obtain ⟨f, rfl⟩ : ∃ e : Edge k k', homMk e = f :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  have key {a b : Y _⦋0⦌} (e : Edge a b) (ha : a = y) (hb : b = y) (he : e.edge = Y.σ 0 y) :
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) =
        eqToHom (congrArg HomotopyCategory.mk ha) := by
    subst ha
    obtain rfl := hb
    rw [homMk_eq_id_of_edge e he, Category.id_comp]
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  exact key (f.map (SSet.const y)) (by simp) (by simp) (congrArg
    (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ Y.map g.op y) hσ)

/-- **Products with an object of the slice, second form.** Let `z : s ⟶ x` be a morphism of `C`, and
let `P` be a pullback functor along `z`. There are an endofunctor `D` of the homotopy category of
the slice over `x` and natural morphisms `D k ⟶ z` and `D k ⟶ k` which are the projections of a
product `z × k`. The source of `D k` is naturally isomorphic to the source of the pullback `P k`. -/
theorem exists_endofunctor_products_of_slicePullback [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {s : C _⦋0⦌} {z : Edge s x}
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm z.edge)) :
    ∃ (D : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory)
      (κ : D ⟶ 𝟭 _) (π : ∀ k, D.obj k ⟶ HomotopyCategory.mk (overcategoryVertex z)),
      (∀ {k k'} (f : k ⟶ k'), D.map f ≫ π k' = π k) ∧
        (∀ k, Nonempty (IsLimit (BinaryFan.mk (π k) (κ.app k)))) ∧
          Nonempty (D ⋙ mapHomotopyCategory (simplicialOvercategoryProjection _) ≅
            mapHomotopyCategory (P.functor ≫ simplicialOvercategoryProjection _)) := by
  obtain ⟨D₀, κ₀, π₀, h₀, ⟨e₀⟩⟩ := exists_products_of_slicePullback P hC
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let y := (sliceToArrows x).app (op ⦋0⦌) (overcategoryVertex z)
  obtain ⟨D, κ, π, h₁, h₂, ⟨e⟩⟩ := exists_products_of_isEquivalence
    (mapHomotopyCategory (sliceToArrows x)) κ₀ (v := HomotopyCategory.mk (overcategoryVertex z))
    (fun k ↦ π₀.app k ≫ eqToHom (map_const_obj y k))
    (fun {k k'} f ↦ by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (π₀.naturality f)).trans ?_)
      exact (Category.assoc _ _ _).trans
        (congrArg (π₀.app k ≫ ·) (map_const_comp_eqToHom y f)))
    (fun k ↦ ⟨BinaryFan.isLimitCompLeftIso _ (eqToHom (map_const_obj y k)) (h₀ k).some⟩)
    (p := mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const x)))
    (p' := mapHomotopyCategory (pullback.fst (arrowEndpoint C 1) (SSet.const x) ≫
      arrowEndpoint C 0))
    ((IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
      eqToIso (congrArg mapHomotopyCategory (overcategoryToFixedTargetArrowFiber_source _)))
  exact ⟨D, κ, π, h₁, h₂, ⟨e ≪≫ e₀⟩⟩

end

end HigherToposTheory
