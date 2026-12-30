module

import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter7.SpaceHomotopyDimensionOne
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Contractible

/-!
# Examples for HTT Example 7.2.1.4 (`n = 1` CW Homotopy-Equivalence Completion)

Discriminating, non-trivial witnesses for
`HigherToposTheory.Chapter7.SpaceHomotopyDimensionOne`:

1. **Moving edge-square receiver witness (`EdgeSquare`)**: on the identity square
   `ContinuousMap.id (I × I)`, `EdgeSquare.squareToHomotopy`, `EdgeSquare.descend`, and
   `EdgeSquare.square_roundtrip` recover the non-constant square with
   `EdgeSquare.descend H (0, 1) ≠ EdgeSquare.descend H (1, 0)`, and
   `EdgeSquare.square_of_path_classes` produces a moving continuous square with
   `G (0, 0) ≠ G (1, 1)`.
2. **Non-abelian figure-eight bouquet (`bouquetSSet Bool`) & moving graph map**:
   - Symbolic-universe witness for `bouquetSSet_isOneDimensional (ULift.{u} Bool)` and
     `bouquetFundamentalGroupEquiv (ULift.{u} Bool)`.
   - Non-abelian fundamental group:
     `bouquetFundamentalGroupEquiv Bool (FreeGroup.of false * FreeGroup.of true) ≠`
     `bouquetFundamentalGroupEquiv Bool (FreeGroup.of true * FreeGroup.of false)`.
   - Moving graph involution `swap : |bouquetSSet Bool| ⟶ |bouquetSSet Bool|` built via
     `graphMapOfEdgePaths` and `bouquetNonDegenerateOneEquiv` swapping the `false` and `true`
     loops, verified to act non-trivially on `π₁` and satisfy
     `(swap ≫ swap).hom.Homotopic (ContinuousMap.id _)` via
     `homotopic_of_fundamentalGroup_eq_on_graph`.
   - Full `(1) ⇔ (2) ⇔ (3)` and componentwise bouquet equivalence on
     `figureEightKan := singularKan.obj |bouquetSSet Bool|` at `n = 1`, while failing `n = 0`.
3. **Disconnected mixed-dimension `n = 1` witness (`bouquetSSet Bool ∐ Δ[0]`) and boundary
   cases (`bouquetSSet Empty`, `⊥_ SSet.{0}`)**: `figureEightPlusPointKan` satisfies `(1)`, `(2)`,
   `(3)`, and `hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet` at `n = 1`; the
   empty-basis bouquet `bouquetSSet Empty` has trivial `π₁`, and the empty Kan complex `emptyKan`
   satisfies `(1) ⇔ (3)` at `n = 1`.
4. **Negative contrast at `n = 1` (`2`-torus `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`)**:
   `π₁(T², (0, 0)) ≃* Multiplicative ℤ × Multiplicative ℤ` is abelian and non-cyclic, hence not
   a free group; consequently `torusKan` fails all three conditions `(1)`, `(2)`, and `(3)` of
   HTT Example 7.2.1.4 at `n = 1`.
-/

open CategoryTheory Limits SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval

namespace HigherToposTheoryExamples.SpaceHomotopyDimensionOne

/-! ### 1. Moving edge-square receiver witness -/

/-- Non-constant / moving witness for `EdgeSquare.squareToHomotopy`, `EdgeSquare.descend`,
`EdgeSquare.square_roundtrip`, and `EdgeSquare.square_of_path_classes` on `I × I`. -/
example :
    let F : C(I × I, I × I) := ContinuousMap.id (I × I)
    let top : Path ((0 : I), (0 : I)) ((1 : I), (0 : I)) :=
      { toFun := fun t ↦ (t, 0)
        continuous_toFun := continuous_id.prodMk continuous_const
        source' := rfl
        target' := rfl }
    let bot : Path ((0 : I), (1 : I)) ((1 : I), (1 : I)) :=
      { toFun := fun t ↦ (t, 1)
        continuous_toFun := continuous_id.prodMk continuous_const
        source' := rfl
        target' := rfl }
    let left : Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) :=
      { toFun := fun s ↦ (0, s)
        continuous_toFun := continuous_const.prodMk continuous_id
        source' := rfl
        target' := rfl }
    let right : Path ((1 : I), (0 : I)) ((1 : I), (1 : I)) :=
      { toFun := fun s ↦ (1, s)
        continuous_toFun := continuous_const.prodMk continuous_id
        source' := rfl
        target' := rfl }
    let H := EdgeSquare.squareToHomotopy top bot left right
      F (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    EdgeSquare.descend H (0, 1) ≠ EdgeSquare.descend H (1, 0) ∧
      ∃ G : C(I × I, I × I),
        (∀ t, G (t, 0) = top t) ∧
        (∀ t, G (t, 1) = bot t) ∧
        (∀ s, G (0, s) = left s) ∧
        (∀ s, G (1, s) = right s) ∧
        G (0, 0) ≠ G (1, 1) := by
  intro F top bot left right H
  have hrt : EdgeSquare.descend H = F :=
    EdgeSquare.square_roundtrip top bot left right F
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hneq : EdgeSquare.descend H (0, 1) ≠ EdgeSquare.descend H (1, 0) := by
    rw [hrt]
    intro h
    have h01 : (0 : I) = (1 : I) := congrArg Prod.fst h
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val h01
    norm_num at hval
  have hClass :
      Path.Homotopic.Quotient.mk (top.trans right) =
        Path.Homotopic.Quotient.mk (left.trans bot) :=
    Quotient.sound ⟨H⟩
  obtain ⟨G, h0, h1, hL, hR⟩ := EdgeSquare.square_of_path_classes top bot left right hClass
  refine ⟨hneq, G, h0, h1, hL, hR, ?_⟩
  rw [h0 0, h1 1]
  intro h
  have h01 : (0 : I) = (1 : I) := congrArg Prod.fst h
  have hval : (0 : ℝ) = 1 := congrArg Subtype.val h01
  norm_num at hval

/-! ### 2. Non-abelian figure-eight bouquet & moving graph involution -/

/-- Symbolic-universe check: `bouquetSSet (ULift.{u} Bool)` is one-dimensional (equivalently
`HasDimensionLT 2`) and has fundamental group isomorphic to `FreeGroup (ULift.{u} Bool)`. -/
example :
    IsOneDimensional (bouquetSSet (ULift.{u} Bool)) ∧
      (bouquetSSet (ULift.{u} Bool)).HasDimensionLT 2 ∧
      Nonempty (FreeGroup (ULift.{u} Bool) ≃*
        FundamentalGroup (toTop.obj (bouquetSSet (ULift.{u} Bool)))
          (realizedVertex (bouquetVertex (ULift.{u} Bool)))) :=
  ⟨bouquetSSet_isOneDimensional (ULift.{u} Bool),
    (isOneDimensional_iff_hasDimensionLT _).1 (bouquetSSet_isOneDimensional (ULift.{u} Bool)),
    ⟨bouquetFundamentalGroupEquiv (ULift.{u} Bool)⟩⟩

private theorem freeGroup_ne_comm {B : Type 0} {b₁ b₂ : B} (hne : b₁ ≠ b₂) :
    FreeGroup.of b₁ * FreeGroup.of b₂ ≠ FreeGroup.of b₂ * FreeGroup.of b₁ := by
  classical
  intro h
  let φ : FreeGroup B →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun b ↦ if b = b₁ then Equiv.swap 0 1 else Equiv.swap 1 2
  have hφ := congrArg (fun x ↦ φ x 0) h
  have h1 : φ (FreeGroup.of b₁ * FreeGroup.of b₂) 0 = 1 := by
    simp [φ, hne.symm]
    decide
  have h2 : φ (FreeGroup.of b₂ * FreeGroup.of b₁) 0 = 2 := by
    simp [φ, hne.symm]
  rw [h1, h2] at hφ
  exact absurd hφ (by decide)

private theorem subsingleton_freeGroup_of_isEmpty {B : Type 0} [IsEmpty B] :
    Subsingleton (FreeGroup B) := by
  have h1 : ∀ w : FreeGroup B, w = 1 := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rfl
    | of b => exact IsEmpty.elim ‹IsEmpty B› b
    | inv_of b => exact IsEmpty.elim ‹IsEmpty B› b
    | mul x y hx hy => rw [hx, hy, mul_one]
  exact ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩

/-- Non-abelian `π₁`, moving loop-swapping graph involution `swap` built via `graphMapOfEdgePaths`,
and `swap ≫ swap ∼ id` proved via `homotopic_of_fundamentalGroup_eq_on_graph`. -/
example :
    let W := bouquetSSet Bool
    let w₀ := bouquetVertex Bool
    let eW := bouquetFundamentalGroupEquiv Bool
    let swap : toTop.obj W ⟶ toTop.obj W :=
      graphMapOfEdgePaths (bouquetSSet_isOneDimensional Bool)
        (fun _ ↦ realizedVertex w₀)
        (fun e ↦ realizedEdgePath (bouquetLoop Bool (!bouquetNonDegenerateOneEquiv Bool e)))
    eW (FreeGroup.of false * FreeGroup.of true) ≠ eW (FreeGroup.of true * FreeGroup.of false) ∧
      ∃ h₀ : swap (realizedVertex w₀) = realizedVertex w₀,
        FundamentalGroup.mapOfEq swap.hom h₀ (eW (FreeGroup.of false)) = eW (FreeGroup.of true) ∧
        FundamentalGroup.mapOfEq swap.hom h₀ (eW (FreeGroup.of false)) ≠ eW (FreeGroup.of false) ∧
        (swap ≫ swap).hom.Homotopic (ContinuousMap.id (toTop.obj W)) := by
  intro W w₀ eW swap
  have hNonAb : eW (FreeGroup.of false * FreeGroup.of true) ≠
      eW (FreeGroup.of true * FreeGroup.of false) :=
    fun h ↦ freeGroup_ne_comm Bool.false_ne_true (eW.injective h)
  have h₀ : swap (realizedVertex w₀) = realizedVertex w₀ :=
    graphMapOfEdgePaths_vertex (bouquetSSet_isOneDimensional Bool) _ _ w₀
  have hSwapGen : ∀ b : Bool,
      FundamentalGroup.mapOfEq swap.hom h₀ (eW (FreeGroup.of b)) = eW (FreeGroup.of (!b)) := by
    intro b
    rw [bouquetFundamentalGroupEquiv_of, bouquetFundamentalGroupEquiv_of,
      FundamentalGroup.mapOfEq_apply]
    apply End.ext
    let eB : W.nonDegenerate 1 :=
      ⟨bouquetLoopSimplex Bool b, bouquetLoopSimplex_mem_nonDegenerate Bool b⟩
    have hpath : ((realizedEdgePath (bouquetLoop Bool b)).map swap.hom.continuous).cast
        h₀.symm h₀.symm = realizedEdgePath (bouquetLoop Bool (!b)) := by
      ext t
      have heval := graphMapOfEdgePaths_edge (bouquetSSet_isOneDimensional Bool)
        (fun _ ↦ realizedVertex w₀)
        (fun e ↦ realizedEdgePath (bouquetLoop Bool (!bouquetNonDegenerateOneEquiv Bool e))) eB t
      have hloop : realizedEdgePath (bouquetLoop Bool b) t =
          realizedEdgePath (SSet.Edge.mk' eB.1) t := by
        have hEqEdge : ∀ {v w : W _⦋0⦌} (e₁ : W.Edge v w) (e₂ : W.Edge w₀ w₀),
            e₁.edge = e₂.edge → realizedEdgePath e₁ t = realizedEdgePath e₂ t := by
          intro v w e₁ e₂ h
          have hv : v = w₀ := Subsingleton.elim v w₀
          have hw : w = w₀ := Subsingleton.elim w w₀
          subst hv; subst hw
          rw [SSet.Edge.ext h]
        exact (hEqEdge (SSet.Edge.mk' eB.1) (bouquetLoop Bool b)
          (bouquetLoop_edge Bool b).symm).symm
      change swap (realizedEdgePath (bouquetLoop Bool b) t) = _
      rw [hloop, heval, bouquetNonDegenerateOneEquiv_loop]
    change Path.Homotopic.Quotient.mk
      (((realizedEdgePath (bouquetLoop Bool b)).map swap.hom.continuous).cast h₀.symm h₀.symm) = _
    rw [hpath]
  have hSwapNe : FundamentalGroup.mapOfEq swap.hom h₀ (eW (FreeGroup.of false)) ≠
      eW (FreeGroup.of false) := by
    rw [hSwapGen false]
    intro h
    have hfg : FreeGroup.of true = FreeGroup.of false := eW.injective h
    have htf : true = false := FreeGroup.of_injective hfg
    exact Bool.false_ne_true htf.symm
  have hSwap2 : (swap ≫ swap).hom.Homotopic (ContinuousMap.id (toTop.obj W)) := by
    have : Subsingleton (π₀ W) := bouquetSSet_subsingleton_piZero Bool
    have hPC : PathConnectedSpace (toTop.obj W) := by
      have hSub : Subsingleton (ZerothHomotopy (toTop.obj W)) :=
        (realizationComponentEquiv W).symm.injective.subsingleton
      refine ⟨⟨realizedVertex w₀⟩, fun x y ↦ ?_⟩
      exact Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))
    have h₀₂ : (swap ≫ swap) (realizedVertex w₀) = realizedVertex w₀ := by
      change swap (swap (realizedVertex w₀)) = realizedVertex w₀
      rw [h₀, h₀]
    have hEqId : ∀ α : FundamentalGroup (toTop.obj W) (realizedVertex w₀),
        FundamentalGroup.mapOfEq (swap ≫ swap).hom h₀₂ α = α := by
      have hHom : (FundamentalGroup.mapOfEq (swap ≫ swap).hom h₀₂).comp eW.toMonoidHom =
          eW.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro b
        change FundamentalGroup.mapOfEq (swap ≫ swap).hom h₀₂ (eW (FreeGroup.of b)) =
          eW (FreeGroup.of b)
        have hcomp : FundamentalGroup.mapOfEq (swap ≫ swap).hom h₀₂ (eW (FreeGroup.of b)) =
            FundamentalGroup.mapOfEq swap.hom h₀
              (FundamentalGroup.mapOfEq swap.hom h₀ (eW (FreeGroup.of b))) := by
          apply End.ext
          have hObj : (FundamentalGroupoid.map swap.hom).obj (FundamentalGroupoid.mk (realizedVertex w₀)) =
              FundamentalGroupoid.mk (realizedVertex w₀) := congrArg FundamentalGroupoid.mk h₀
          have hObj2 : (FundamentalGroupoid.map (swap ≫ swap).hom).obj
              (FundamentalGroupoid.mk (realizedVertex w₀)) =
              FundamentalGroupoid.mk (realizedVertex w₀) := congrArg FundamentalGroupoid.mk h₀₂
          have hcompMap : (FundamentalGroupoid.map (swap ≫ swap).hom).map (eW (FreeGroup.of b)).asHom =
              (FundamentalGroupoid.map swap.hom).map
                ((FundamentalGroupoid.map swap.hom).map (eW (FreeGroup.of b)).asHom) :=
            Quotient.inductionOn (eW (FreeGroup.of b)).asHom fun q ↦ by
              change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (swap ≫ swap).hom =
                Path.Homotopic.Quotient.map
                  (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) swap.hom) swap.hom
              rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
                ← Path.Homotopic.Quotient.mk_map]
              rfl
          change eqToHom hObj2.symm ≫
              (FundamentalGroupoid.map (swap ≫ swap).hom).map (eW (FreeGroup.of b)).asHom ≫
              eqToHom hObj2 =
            eqToHom hObj.symm ≫ (FundamentalGroupoid.map swap.hom).map
              (eqToHom hObj.symm ≫
                (FundamentalGroupoid.map swap.hom).map (eW (FreeGroup.of b)).asHom ≫
                eqToHom hObj) ≫ eqToHom hObj
          rw [hcompMap]
          simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
            eqToHom_trans_assoc]
          rfl
        rw [hcomp, hSwapGen b, hSwapGen (!b), Bool.not_not]
      intro α
      have h := DFunLike.congr_fun hHom (eW.symm α)
      simpa using h
    let k₀ : Path ((swap ≫ swap) (realizedVertex w₀)) (realizedVertex w₀) :=
      (Path.refl (realizedVertex w₀)).cast h₀₂ rfl
    have hπ₁ : ∀ α : FundamentalGroup (toTop.obj W) (realizedVertex w₀),
        FundamentalGroup.fundamentalGroupMulEquivOfPath k₀
          (FundamentalGroup.map (swap ≫ swap).hom (realizedVertex w₀) α) =
        FundamentalGroup.map (ContinuousMap.id (toTop.obj W)) (realizedVertex w₀) α := by
      intro α
      have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath k₀
          (FundamentalGroup.map (swap ≫ swap).hom (realizedVertex w₀) α) =
          FundamentalGroup.mapOfEq (swap ≫ swap).hom h₀₂ α := by
        apply End.ext
        have hPathEq : ∀ {a b : toTop.obj W} (h : a = b) (m : FundamentalGroup (toTop.obj W) a),
            (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl b).cast h rfl) m).asHom =
              eqToHom (congrArg FundamentalGroupoid.mk h.symm) ≫ m.asHom ≫
                eqToHom (congrArg FundamentalGroupoid.mk h) := by
          rintro a _ rfl m
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          let e : (FundamentalGroupoid.mk a : FundamentalGroupoid (toTop.obj W)) ≅
              FundamentalGroupoid.mk a :=
            (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk (Path.refl a))
          have he : e.hom = 𝟙 (FundamentalGroupoid.mk a) := rfl
          have hinv : e.inv = 𝟙 (FundamentalGroupoid.mk a) := by
            have := e.hom_inv_id
            rw [he, Category.id_comp] at this
            exact this
          change e.inv ≫ m.asHom ≫ e.hom = m.asHom
          rw [he, hinv, Category.id_comp, Category.comp_id]
        exact hPathEq h₀₂ _
      rw [h1, hEqId α]
      apply End.ext
      have hid : ∀ p : Path.Homotopic.Quotient (realizedVertex w₀) (realizedVertex w₀),
          p = p.map (ContinuousMap.id (toTop.obj W)) :=
        fun p ↦ Quotient.inductionOn p fun q ↦ by
          change Path.Homotopic.Quotient.mk q =
            (Path.Homotopic.Quotient.mk q).map (ContinuousMap.id (toTop.obj W))
          rw [← Path.Homotopic.Quotient.mk_map]
          rfl
      exact hid α.asHom
    exact homotopic_of_fundamentalGroup_eq_on_graph (bouquetSSet_isOneDimensional Bool) hPC w₀
      (swap ≫ swap) (𝟙 (toTop.obj W)) k₀ hπ₁
  exact ⟨hNonAb, h₀, hSwapGen false, hSwapNe, hSwap2⟩

/-- The singular Kan complex of the figure-eight bouquet `|bouquetSSet Bool|`. -/
private noncomputable abbrev figureEightKan : KanCat.{0} :=
  singularKan.obj (toTop.obj (bouquetSSet Bool))

/-- Positive `n = 1` HTT 7.2.1.4 witness: `figureEightKan` satisfies `(1)`, `(2)`, `(3)`, and the
componentwise bouquet equivalence at `n = 1`, while failing `n = 0`. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan figureEightKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan figureEightKan))) (1 : ℕ) ∧
      IsHomotopyRetractOfCWComplex (toTop.obj figureEightKan.obj) (1 : ℕ) ∧
      IsHomotopyEquivToCWComplex (toTop.obj figureEightKan.obj) (1 : ℕ) ∧
      (∀ c : π₀ figureEightKan.obj, ∃ B : Type 0,
        Nonempty (ContinuousMap.HomotopyEquiv
          (toTop.obj (componentSubcomplex (· = c) : SSet.{0}))
          (toTop.obj (bouquetSSet B)))) ∧
      ¬ IsHomotopyEquivToCWComplex (toTop.obj figureEightKan.obj) (0 : ℕ) := by
  have h3 : IsHomotopyEquivToCWComplex (toTop.obj figureEightKan.obj) (1 : ℕ) :=
    ⟨toTop.obj (bouquetSSet Bool), realizationCW (bouquetSSet Bool),
      bouquetSSet_cwComplex_cells_le_one Bool,
      ⟨realizedSingularCounitHomotopyEquiv (bouquetSSet Bool)⟩⟩
  have h1 : HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan figureEightKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan figureEightKan))) (1 : ℕ) :=
    (hasHomotopyDimensionLE_slice_spaces_one_iff_isHomotopyEquivToCWComplex figureEightKan).2 h3
  have h2 : IsHomotopyRetractOfCWComplex (toTop.obj figureEightKan.obj) (1 : ℕ) :=
    (isHomotopyRetractOfCWComplex_one_iff_isHomotopyEquivToCWComplex figureEightKan.obj).2 h3
  have hBouq := (hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet figureEightKan).1 h1
  have hNot0 : ¬ IsHomotopyEquivToCWComplex (toTop.obj figureEightKan.obj) (0 : ℕ) := by
    intro h0
    have hRet : IsHomotopyRetractOfCWComplex (toTop.obj (bouquetSSet Bool)) 0 :=
      h0.isHomotopyRetractOfCWComplex.congr
        (realizedSingularCounitHomotopyEquiv (bouquetSSet Bool))
    have : Subsingleton (π₀ (bouquetSSet Bool)) := bouquetSSet_subsingleton_piZero Bool
    have hPC : PathConnectedSpace (toTop.obj (bouquetSSet Bool)) := by
      have hSub : Subsingleton (ZerothHomotopy (toTop.obj (bouquetSSet Bool))) :=
        (realizationComponentEquiv (bouquetSSet Bool)).symm.injective.subsingleton
      refine ⟨⟨realizedVertex (bouquetVertex Bool)⟩, fun x y ↦ ?_⟩
      exact Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))
    have : ContractibleSpace (toTop.obj (bouquetSSet Bool)) := hRet.contractibleSpace
    have hSub : Subsingleton (FundamentalGroup (toTop.obj (bouquetSSet Bool))
        (realizedVertex (bouquetVertex Bool))) := inferInstance
    have hEq := (bouquetFundamentalGroupEquiv Bool).injective (Subsingleton.elim
      (bouquetFundamentalGroupEquiv Bool (FreeGroup.of false))
      (bouquetFundamentalGroupEquiv Bool (FreeGroup.of true)))
    exact Bool.false_ne_true (FreeGroup.of_injective hEq)
  exact ⟨h1, h2, h3, hBouq, hNot0⟩

/-! ### 3. Disconnected mixed-dimension `n = 1` witness & boundary cases -/

private noncomputable abbrev figureEightPlusPointSSet : SSet.{0} :=
  ∐ fun b : Bool ↦ cond b (bouquetSSet Bool) (Δ[0] : SSet.{0})

private noncomputable abbrev figureEightPlusPointKan : KanCat.{0} :=
  singularKan.obj (toTop.obj figureEightPlusPointSSet)

private theorem cwComplex_point_cells_le_one :
    ∀ e : (realizationCW (Δ[0] : SSet.{0})).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ (1 : ℕ) := by
  intro e
  let s := realizationCWCellsEquiv _ e
  have h : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  have hs := (Δ[0] : SSet.{0}).dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ 1
  have hle : s.dim ≤ 1 := by omega
  exact WithBot.coe_le_coe.2 (h ▸ hle)

/-- Disconnected mixed-dimension `n = 1` witness: `figureEightPlusPointKan` satisfies `(1)`, `(2)`,
`(3)`, and `hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet` at `n = 1`. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan figureEightPlusPointKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan figureEightPlusPointKan))) (1 : ℕ) ∧
      IsHomotopyEquivToCWComplex (toTop.obj figureEightPlusPointKan.obj) (1 : ℕ) ∧
      (∀ c : π₀ figureEightPlusPointKan.obj, ∃ B : Type 0,
        Nonempty (ContinuousMap.HomotopyEquiv
          (toTop.obj (componentSubcomplex (· = c) : SSet.{0}))
          (toTop.obj (bouquetSSet B)))) := by
  let F : Bool → SSet.{0} := fun b ↦ cond b (bouquetSSet Bool) (Δ[0] : SSet.{0})
  let target : TopCat.{0} := ∐ fun b : Bool ↦ toTop.obj (F b)
  let eTop : toTop.obj figureEightPlusPointSSet ≅ target := PreservesCoproduct.iso toTop F
  let eHom : ContinuousMap.HomotopyEquiv (toTop.obj figureEightPlusPointKan.obj) target :=
    (realizedSingularCounitHomotopyEquiv figureEightPlusPointSSet).trans
      (TopCat.homeoOfIso eTop).toHomotopyEquiv
  have h3 : IsHomotopyEquivToCWComplex (toTop.obj figureEightPlusPointKan.obj) (1 : ℕ) := by
    refine ⟨target, cwComplexCoproduct (fun b ↦ realizationCW (F b)),
      cwComplexCoproduct_cells_le _ fun b ↦ ?_, ⟨eHom⟩⟩
    cases b with
    | false => exact cwComplex_point_cells_le_one
    | true => exact bouquetSSet_cwComplex_cells_le_one Bool
  have h1 :=
    (hasHomotopyDimensionLE_slice_spaces_one_iff_isHomotopyEquivToCWComplex
      figureEightPlusPointKan).2 h3
  exact ⟨h1, h3,
    (hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet figureEightPlusPointKan).1 h1⟩

/-- Boundary cases: empty-basis bouquet `bouquetSSet Empty` (trivial `π₁`) and empty Kan complex
`singularKan.obj |⊥|` satisfy `(1) ⇔ (3)` and the bouquet equivalence at `n = 1`. -/
example :
    Subsingleton (FundamentalGroup (toTop.obj (bouquetSSet Empty))
        (realizedVertex (bouquetVertex Empty))) ∧
      (let emptyKan : KanCat.{0} := singularKan.obj (toTop.obj (⊥_ SSet.{0}))
       HasHomotopyDimensionLE
          (simplicialOvercategory
            (SSet.const (spaces.ofKan emptyKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
          (overcategoryVertex (Edge.id (spaces.ofKan emptyKan))) (1 : ℕ) ∧
        IsHomotopyEquivToCWComplex (toTop.obj emptyKan.obj) (1 : ℕ)) := by
  have : Subsingleton (FreeGroup Empty) := subsingleton_freeGroup_of_isEmpty
  have hSubπ : Subsingleton (FundamentalGroup (toTop.obj (bouquetSSet Empty))
      (realizedVertex (bouquetVertex Empty))) :=
    (bouquetFundamentalGroupEquiv Empty).symm.injective.subsingleton
  refine ⟨hSubπ, ?_⟩
  let emptyKan : KanCat.{0} := singularKan.obj (toTop.obj (⊥_ SSet.{0}))
  have hEmptyTop : IsEmpty (toTop.obj (⊥_ SSet.{0})) := by
    let f : toTop.obj (⊥_ SSet.{0}) ⟶ TopCat.of PEmpty.{1} :=
      (PreservesInitial.iso toTop.{0}).hom ≫ initial.to (TopCat.of PEmpty.{1})
    exact ⟨fun x ↦ (f x : PEmpty.{1}).elim⟩
  let pt0 : toTop.obj (Δ[0] : SSet.{0}) :=
    (⦋0⦌.toTopHomeo.{0}).symm (Convexity.StdSimplex.single (0 : Fin 1))
  have hEmpty : IsEmpty (emptyKan.obj _⦋0⦌) :=
    ⟨fun s0 ↦ hEmptyTop.false
      (((sSetTopAdj.homEquiv (Δ[0] : SSet.{0}) (toTop.obj (⊥_ SSet.{0}))).symm
        (SSet.yonedaEquiv.symm s0)) pt0)⟩
  have h1 : HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan emptyKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan emptyKan))) (1 : ℕ) := by
    rw [hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet]
    intro c
    obtain ⟨v, _⟩ := π₀.mk_surjective c
    exact hEmpty.elim v
  exact ⟨h1,
    (hasHomotopyDimensionLE_slice_spaces_one_iff_isHomotopyEquivToCWComplex emptyKan).1 h1⟩

/-! ### 4. Negative contrast at `n = 1`: the `2`-torus `T² = S¹ × S¹` -/

/-- `Multiplicative ℤ × Multiplicative ℤ` is not a free group (abelian implies at most one
generator, hence cyclic, contradicting the two independent generators `(1, 0)` and `(0, 1)`). -/
private theorem not_freeGroup_mulEquiv_int_prod (B : Type 0) :
    IsEmpty (FreeGroup B ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  refine ⟨fun e ↦ ?_⟩
  have hComm : ∀ x y : FreeGroup B, x * y = y * x := fun x y ↦
    e.injective (by simp [mul_comm])
  have hSubB : Subsingleton B := by
    refine ⟨fun b₁ b₂ ↦ ?_⟩
    by_contra hne
    exact freeGroup_ne_comm hne (hComm (FreeGroup.of b₁) (FreeGroup.of b₂))
  by_cases hNon : Nonempty B
  · obtain ⟨b₀⟩ := hNon
    let g := e (FreeGroup.of b₀)
    have hGen : ∀ w : FreeGroup B, ∃ n : ℤ, w = (FreeGroup.of b₀) ^ n := by
      intro w
      induction w using FreeGroup.induction_on with
      | one => exact ⟨0, by simp⟩
      | of b => exact ⟨1, by rw [Subsingleton.elim b b₀]; simp⟩
      | inv_of b => exact ⟨-1, by rw [Subsingleton.elim b b₀]; simp⟩
      | mul x y hx hy =>
        obtain ⟨m, rfl⟩ := hx
        obtain ⟨n, rfl⟩ := hy
        exact ⟨m + n, by rw [zpow_add]⟩
    obtain ⟨m, hm⟩ := hGen (e.symm (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0))
    obtain ⟨n, hn⟩ := hGen (e.symm (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1))
    have hm' : (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)) = g ^ m := by
      have := congrArg e hm
      simpa [g] using this
    have hn' : (Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)) = g ^ n := by
      have := congrArg e hn
      simpa [g] using this
    have hpow1 : ∀ (k : ℤ), Multiplicative.toAdd (g ^ k).1 = k * Multiplicative.toAdd g.1 := by
      intro k
      change Multiplicative.toAdd (g.1 ^ k) = k * Multiplicative.toAdd g.1
      rw [toAdd_zpow, zsmul_eq_mul]
      rfl
    have hpow2 : ∀ (k : ℤ), Multiplicative.toAdd (g ^ k).2 = k * Multiplicative.toAdd g.2 := by
      intro k
      change Multiplicative.toAdd (g.2 ^ k) = k * Multiplicative.toAdd g.2
      rw [toAdd_zpow, zsmul_eq_mul]
      rfl
    have hm1 : (1 : ℤ) = m * Multiplicative.toAdd g.1 := by
      have := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.1) hm'
      simpa [hpow1] using this
    have hm2 : (0 : ℤ) = m * Multiplicative.toAdd g.2 := by
      have := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.2) hm'
      simpa [hpow2] using this
    have hn2 : (1 : ℤ) = n * Multiplicative.toAdd g.2 := by
      have := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.2) hn'
      simpa [hpow2] using this
    have hm0 : m ≠ 0 := by
      intro h; rw [h, zero_mul] at hm1; omega
    have hg2 : Multiplicative.toAdd g.2 = 0 :=
      (mul_eq_zero.mp hm2.symm).resolve_left hm0
    rw [hg2, mul_zero] at hn2
    omega
  · have : IsEmpty B := not_nonempty_iff.mp hNon
    have : Subsingleton (FreeGroup B) := subsingleton_freeGroup_of_isEmpty
    have hEq := congrArg e (Subsingleton.elim
      (e.symm (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)))
      (e.symm (Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (0 : ℤ))))
    simp only [MulEquiv.apply_symm_apply] at hEq
    have h10 : (1 : ℤ) = 0 := congrArg (fun p ↦ Multiplicative.toAdd p.1) hEq
    omega

/-- A homotopy equivalence between topological spaces induces a group isomorphism on fundamental
groups. -/
private noncomputable def fundamentalGroupMulEquivOfHomotopyEquiv {X Y : Type 0}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x₀ : X) :
    FundamentalGroup X x₀ ≃* FundamentalGroup Y (e.toFun x₀) := by
  let f : FundamentalGroup X x₀ →* FundamentalGroup Y (e.toFun x₀) :=
    FundamentalGroup.map e.toFun x₀
  let Hleft := Classical.choice e.left_inv
  let Hright := Classical.choice e.right_inv
  let g : FundamentalGroup Y (e.toFun x₀) →* FundamentalGroup X x₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (Hleft.evalAt x₀)).toMonoidHom.comp
      (FundamentalGroup.map e.invFun (e.toFun x₀))
  have hgf : ∀ α : FundamentalGroup X x₀, g (f α) = α := by
    intro α
    apply End.ext
    have hNat := (FundamentalGroupoidFunctor.homotopicMapsNatIso Hleft).naturality α.asHom
    let pM : (FundamentalGroupoid.mk (e.invFun (e.toFun x₀)) : FundamentalGroupoid X) ⟶
        FundamentalGroupoid.mk x₀ :=
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Hleft.evalAt x₀))
    have hid : (FundamentalGroupoid.map (ContinuousMap.id X)).map α.asHom = α.asHom :=
      Quotient.inductionOn α.asHom fun q ↦ by
        change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (ContinuousMap.id X) =
          Path.Homotopic.Quotient.mk q
        rw [← Path.Homotopic.Quotient.mk_map]; rfl
    have hNat' : (FundamentalGroupoid.map (e.invFun.comp e.toFun)).map α.asHom ≫ pM =
        pM ≫ α.asHom := by
      change (FundamentalGroupoid.map (e.invFun.comp e.toFun)).map α.asHom ≫ pM =
        pM ≫ (FundamentalGroupoid.map (ContinuousMap.id X)).map α.asHom at hNat
      rw [hid] at hNat; exact hNat
    have hcomp : (FundamentalGroupoid.map e.invFun).map ((FundamentalGroupoid.map e.toFun).map α.asHom) =
        (FundamentalGroupoid.map (e.invFun.comp e.toFun)).map α.asHom :=
      Quotient.inductionOn α.asHom fun q ↦ by
        change Path.Homotopic.Quotient.map
            (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) e.toFun) e.invFun =
          Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (e.invFun.comp e.toFun)
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_map]; rfl
    let iso : (FundamentalGroupoid.mk (e.invFun (e.toFun x₀)) : FundamentalGroupoid X) ≅
        FundamentalGroupoid.mk x₀ :=
      (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk (Hleft.evalAt x₀))
    have hiso : iso.hom = pM := rfl
    have hstep : (FundamentalGroupoid.map e.invFun).map
        ((FundamentalGroupoid.map e.toFun).map α.asHom) ≫ pM = pM ≫ α.asHom :=
      (congrArg (· ≫ pM) hcomp).trans hNat'
    change iso.inv ≫ ((FundamentalGroupoid.map e.invFun).map
        ((FundamentalGroupoid.map e.toFun).map α.asHom) ≫ pM) = α.asHom
    exact (congrArg (iso.inv ≫ ·) hstep).trans
      (by rw [← Category.assoc, ← hiso, iso.inv_hom_id, Category.id_comp])
  have hfg : Function.Surjective f := by
    let pR : Path (e.toFun (e.invFun (e.toFun x₀))) (e.toFun x₀) := Hright.evalAt (e.toFun x₀)
    intro β
    have hConj : ∀ δ : FundamentalGroup Y (e.toFun x₀),
        FundamentalGroup.fundamentalGroupMulEquivOfPath pR
          (FundamentalGroup.map (e.toFun.comp e.invFun) (e.toFun x₀) δ) = δ := by
      intro δ
      apply End.ext
      have hNat := (FundamentalGroupoidFunctor.homotopicMapsNatIso Hright).naturality δ.asHom
      let qM : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ⟶
          FundamentalGroupoid.mk (e.toFun x₀) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk pR)
      have hid : (FundamentalGroupoid.map (ContinuousMap.id Y)).map δ.asHom = δ.asHom :=
        Quotient.inductionOn δ.asHom fun q ↦ by
          change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (ContinuousMap.id Y) =
            Path.Homotopic.Quotient.mk q
          rw [← Path.Homotopic.Quotient.mk_map]; rfl
      let dComp : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ⟶
          FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) :=
        (FundamentalGroupoid.map (e.toFun.comp e.invFun)).map δ.asHom
      have hNat' : dComp ≫ qM = qM ≫ δ.asHom := by
        change dComp ≫ qM = qM ≫ (FundamentalGroupoid.map (ContinuousMap.id Y)).map δ.asHom at hNat
        rw [hid] at hNat; exact hNat
      let isoR : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ≅
          FundamentalGroupoid.mk (e.toFun x₀) :=
        (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk pR)
      have hisoR : isoR.hom = qM := rfl
      change isoR.inv ≫ dComp ≫ isoR.hom = δ.asHom
      rw [hisoR, hNat', ← Category.assoc, ← hisoR, isoR.inv_hom_id, Category.id_comp]
    let pL : Path (e.toFun (e.invFun (e.toFun x₀))) (e.toFun x₀) :=
      (Hleft.evalAt x₀).map e.toFun.continuous
    let loop : FundamentalGroup Y (e.toFun x₀) :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pR.symm.trans pL))
    have hMapConj : ∀ δ : FundamentalGroup Y (e.toFun x₀),
        f (FundamentalGroup.fundamentalGroupMulEquivOfPath (Hleft.evalAt x₀)
            (FundamentalGroup.map e.invFun (e.toFun x₀) δ)) =
          loop * δ * loop⁻¹ := by
      intro δ
      have hfδ : f (FundamentalGroup.fundamentalGroupMulEquivOfPath (Hleft.evalAt x₀)
            (FundamentalGroup.map e.invFun (e.toFun x₀) δ)) =
          FundamentalGroup.fundamentalGroupMulEquivOfPath pL
            (FundamentalGroup.map (e.toFun.comp e.invFun) (e.toFun x₀) δ) := by
        apply End.ext
        let isoL : (FundamentalGroupoid.mk (e.invFun (e.toFun x₀)) : FundamentalGroupoid X) ≅
            FundamentalGroupoid.mk x₀ :=
          (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk (Hleft.evalAt x₀))
        let isoY : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ≅
            FundamentalGroupoid.mk (e.toFun x₀) :=
          (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk pL)
        have hmapHom : (FundamentalGroupoid.map e.toFun).map isoL.hom = isoY.hom := by
          change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (Hleft.evalAt x₀)) e.toFun =
            Path.Homotopic.Quotient.mk ((Hleft.evalAt x₀).map e.toFun.continuous)
          rw [← Path.Homotopic.Quotient.mk_map]
        have hmapInv : (FundamentalGroupoid.map e.toFun).map isoL.inv = isoY.inv := by
          have h1 : (FundamentalGroupoid.map e.toFun).map isoL.hom ≫
              (FundamentalGroupoid.map e.toFun).map isoL.inv = 𝟙 _ := by
            rw [← Functor.map_comp, isoL.hom_inv_id, (FundamentalGroupoid.map e.toFun).map_id]
          rw [hmapHom] at h1
          have h2 := congrArg (isoY.inv ≫ ·) h1
          let invM : (FundamentalGroupoid.mk (e.toFun x₀) : FundamentalGroupoid Y) ⟶
              FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) :=
            (FundamentalGroupoid.map e.toFun).map isoL.inv
          change isoY.inv ≫ isoY.hom ≫ invM = isoY.inv ≫ 𝟙 _ at h2
          rw [← Category.assoc, isoY.inv_hom_id, Category.id_comp, Category.comp_id] at h2
          exact h2
        let dX : (FundamentalGroupoid.mk (e.invFun (e.toFun x₀)) : FundamentalGroupoid X) ⟶
            FundamentalGroupoid.mk (e.invFun (e.toFun x₀)) :=
          (FundamentalGroupoid.map e.invFun).map δ.asHom
        have hcomp : (FundamentalGroupoid.map e.toFun).map dX =
            (FundamentalGroupoid.map (e.toFun.comp e.invFun)).map δ.asHom := by
          dsimp only [dX]
          exact Quotient.inductionOn δ.asHom fun q ↦ by
            change Path.Homotopic.Quotient.map
                (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) e.invFun) e.toFun =
              Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (e.toFun.comp e.invFun)
            rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
              ← Path.Homotopic.Quotient.mk_map]; rfl
        change (FundamentalGroupoid.map e.toFun).map (isoL.inv ≫ dX ≫ isoL.hom) =
          isoY.inv ≫ (FundamentalGroupoid.map (e.toFun.comp e.invFun)).map δ.asHom ≫ isoY.hom
        rw [Functor.map_comp, Functor.map_comp, hmapInv, hmapHom, hcomp]
        rfl
      rw [hfδ]
      conv_rhs => rw [← hConj δ]
      apply End.ext
      let isoR : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ≅
          FundamentalGroupoid.mk (e.toFun x₀) :=
        (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk pR)
      let isoL : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ≅
          FundamentalGroupoid.mk (e.toFun x₀) :=
        (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk pL)
      have hloop : loop.asHom = isoR.inv ≫ isoL.hom := by
        have hRinv : isoR.inv = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk pR.symm) := by
          have h1 : isoR.hom ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk pR.symm) = 𝟙 _ := by
            change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk pR)
              (Path.Homotopic.Quotient.mk pR.symm) = Path.Homotopic.Quotient.mk (Path.refl _)
            rw [← Path.Homotopic.Quotient.mk_trans]
            exact Quotient.sound ⟨(Path.Homotopy.reflTransSymm pR).symm⟩
          have h2 := congrArg (isoR.inv ≫ ·) h1
          simpa only [← Category.assoc, isoR.inv_hom_id, Category.id_comp, Category.comp_id] using h2.symm
        rw [hRinv]
        change Path.Homotopic.Quotient.mk (pR.symm.trans pL) =
          Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk pR.symm)
            (Path.Homotopic.Quotient.mk pL)
        rw [Path.Homotopic.Quotient.mk_trans]
      have hloopInv : (loop⁻¹).asHom = isoL.inv ≫ isoR.hom := by
        have h1 : loop.asHom ≫ (isoL.inv ≫ isoR.hom) = 𝟙 _ := by
          rw [hloop]
          simp only [Category.assoc, isoL.hom_inv_id_assoc, isoR.inv_hom_id]
        have h2 : (loop⁻¹).asHom ≫ loop.asHom = 𝟙 _ := by
          change (loop * loop⁻¹).asHom = (1 : FundamentalGroup Y (e.toFun x₀)).asHom
          rw [mul_inv_cancel]
        have h3 := congrArg (· ≫ (isoL.inv ≫ isoR.hom)) h2
        simpa only [Category.assoc, h1, Category.comp_id, Category.id_comp] using h3
      let dComp : (FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) : FundamentalGroupoid Y) ⟶
          FundamentalGroupoid.mk (e.toFun (e.invFun (e.toFun x₀))) :=
        (FundamentalGroupoid.map (e.toFun.comp e.invFun)).map δ.asHom
      change isoL.inv ≫ dComp ≫ isoL.hom =
        (loop⁻¹).asHom ≫ (isoR.inv ≫ dComp ≫ isoR.hom) ≫ loop.asHom
      rw [hloop, hloopInv]
      simp only [Category.assoc, isoR.hom_inv_id_assoc]
    refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath (Hleft.evalAt x₀)
        (FundamentalGroup.map e.invFun (e.toFun x₀) (loop⁻¹ * β * loop)), ?_⟩
    rw [hMapConj]
    group
  exact MulEquiv.ofBijective f ⟨Function.LeftInverse.injective hgf, hfg⟩

/-- The singular Kan complex of the `2`-torus `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
private noncomputable abbrev torusTop : TopCat.{0} :=
  TopCat.of (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

private noncomputable abbrev torusKan : KanCat.{0} :=
  singularKan.obj torusTop

/-- Negative contrast at `n = 1`: the `2`-torus `T² = AddCircle 1 × AddCircle 1` has fundamental
group `ℤ × ℤ`, which is not free; therefore `torusKan` fails all three conditions `(1)`, `(2)`,
and `(3)` of HTT Example 7.2.1.4 at `n = 1`. -/
example :
    ¬ HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan torusKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan torusKan))) (1 : ℕ) ∧
      ¬ IsHomotopyRetractOfCWComplex (toTop.obj torusKan.obj) (1 : ℕ) ∧
      ¬ IsHomotopyEquivToCWComplex (toTop.obj torusKan.obj) (1 : ℕ) := by
  have hNot1 : ¬ HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan torusKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan torusKan))) (1 : ℕ) := by
    intro h1
    have hPC1 : PathConnectedSpace (AddCircle (1 : ℝ)) :=
      (AddCircle.homeomorphCircle one_ne_zero).symm.surjective.pathConnectedSpace
        (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
    have hPCT : PathConnectedSpace torusTop := inferInstance
    let : torusKan.obj.KanComplex := singularSet_kanComplex torusTop
    -- `torusKan.obj.FundamentalGroupoid ≃ FundamentalGroupoid torusTop`
    let isoSing : Cat.of torusKan.obj.FundamentalGroupoid ≅
        Cat.of (FundamentalGroupoid torusTop) :=
      (homotopyCategoryIsoFundamentalGroupoid torusKan.obj).symm ≪≫
        FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid torusTop
    let Fsing : torusKan.obj.FundamentalGroupoid ⥤ FundamentalGroupoid torusTop :=
      isoSing.hom.toFunctor
    have : Fsing.IsEquivalence := (Cat.equivOfIso isoSing).isEquivalence_functor
    -- `torusKan.obj` is connected because `torusTop` is path-connected
    let v0 : torusKan.obj _⦋0⦌ :=
      SSet.yonedaEquiv
        ((sSetTopAdj.homEquiv (Δ[0] : SSet.{0}) torusTop)
          (TopCat.ofHom (ContinuousMap.const _ ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))))
    have hSubπ0 : Subsingleton (π₀ torusKan.obj) := by
      refine ⟨fun c₁ c₂ ↦ ?_⟩
      obtain ⟨x₁, rfl⟩ := π₀.mk_surjective c₁
      obtain ⟨x₂, rfl⟩ := π₀.mk_surjective c₂
      let q : Path (Fsing.obj (SSet.FundamentalGroupoid.mk x₁)).as
          (Fsing.obj (SSet.FundamentalGroupoid.mk x₂)).as :=
        PathConnectedSpace.somePath _ _
      let mTop : Fsing.obj (SSet.FundamentalGroupoid.mk x₁) ⟶
          Fsing.obj (SSet.FundamentalGroupoid.mk x₂) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)
      let mSimp : SSet.FundamentalGroupoid.mk x₁ ⟶ SSet.FundamentalGroupoid.mk x₂ :=
        Fsing.preimage mTop
      let : Groupoid (Discrete (π₀ torusKan.obj)) :=
        { inv := fun f ↦ eqToHom (Discrete.ext (Discrete.eq_of_hom f).symm) }
      let pi0Const : torusKan.obj.FundamentalGroupoid ⥤ Discrete (π₀ torusKan.obj) :=
        SSet.FundamentalGroupoid.desc (fun v ↦ Discrete.mk (π₀.mk v))
          (fun e ↦ eqToHom (congrArg Discrete.mk (π₀.sound e)))
          (fun _ ↦ Subsingleton.elim _ _)
      have hhom : pi0Const.obj (SSet.FundamentalGroupoid.mk x₁) ⟶
          pi0Const.obj (SSet.FundamentalGroupoid.mk x₂) := pi0Const.map mSimp
      exact Discrete.eq_of_hom (show Discrete.mk (π₀.mk x₁) ⟶ Discrete.mk (π₀.mk x₂) from hhom)
    obtain ⟨B, ⟨eTopBouq⟩⟩ :=
      exists_bouquet_homotopyEquiv_of_hasHomotopyDimensionLE_one_connected torusKan hSubπ0 v0 h1
    have : Subsingleton (π₀ (bouquetSSet B)) := bouquetSSet_subsingleton_piZero B
    have hPCW : PathConnectedSpace (toTop.obj (bouquetSSet B)) := by
      have hSubZ : Subsingleton (ZerothHomotopy (toTop.obj (bouquetSSet B))) :=
        (realizationComponentEquiv (bouquetSSet B)).symm.injective.subsingleton
      refine ⟨⟨realizedVertex (bouquetVertex B)⟩, fun x y ↦ ?_⟩
      exact Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))
    let e1 : FreeGroup B ≃*
        FundamentalGroup (toTop.obj (bouquetSSet B)) (eTopBouq.toFun (realizedVertex v0)) :=
      (bouquetFundamentalGroupEquiv B).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath (realizedVertex (bouquetVertex B))
            (eTopBouq.toFun (realizedVertex v0))))
    let e2 : FundamentalGroup (toTop.obj (bouquetSSet B)) (eTopBouq.toFun (realizedVertex v0)) ≃*
        FundamentalGroup (toTop.obj torusKan.obj) (realizedVertex v0) :=
      (fundamentalGroupMulEquivOfHomotopyEquiv eTopBouq (realizedVertex v0)).symm
    let e3 : FundamentalGroup (toTop.obj torusKan.obj) (realizedVertex v0) ≃*
        End (SSet.FundamentalGroupoid.mk v0) :=
      (realizedFundamentalGroupMulEquiv torusKan.obj v0).symm
    let e4 : End (SSet.FundamentalGroupoid.mk v0) ≃*
        FundamentalGroup torusTop (Fsing.obj (SSet.FundamentalGroupoid.mk v0)).as :=
      { toFun := fun m ↦ End.of (Fsing.map m.asHom)
        invFun := fun m ↦ End.of (Fsing.preimage m.asHom)
        left_inv := fun m ↦ End.ext (Fsing.preimage_map m.asHom)
        right_inv := fun m ↦ End.ext (Fsing.map_preimage m.asHom)
        map_mul' := fun m₁ m₂ ↦ End.ext (Fsing.map_comp m₂.asHom m₁.asHom) }
    let e5 : FundamentalGroup torusTop (Fsing.obj (SSet.FundamentalGroupoid.mk v0)).as ≃*
        FundamentalGroup torusTop ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ _)
    let eProd : FundamentalGroup torusTop ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) ≃*
        FundamentalGroup (AddCircle (1 : ℝ)) 0 × FundamentalGroup (AddCircle (1 : ℝ)) 0 :=
      { toFun := fun m ↦
          (End.of (Path.Homotopic.projLeft m.asHom), End.of (Path.Homotopic.projRight m.asHom))
        invFun := fun p ↦ End.of (Path.Homotopic.prod p.1.asHom p.2.asHom)
        left_inv := fun m ↦ End.ext (by
          have h : ∀ p : Path.Homotopic.Quotient
              ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) (0, 0),
              Path.Homotopic.prod (Path.Homotopic.projLeft p) (Path.Homotopic.projRight p) = p :=
            fun p ↦ Quotient.inductionOn p fun q ↦ rfl
          exact h m.asHom)
        right_inv := fun p ↦ Prod.ext
          (End.ext (Path.Homotopic.projLeft_prod p.1.asHom p.2.asHom))
          (End.ext (Path.Homotopic.projRight_prod p.1.asHom p.2.asHom))
        map_mul' := fun m₁ m₂ ↦ Prod.ext
          (End.ext (by
            have h : ∀ p₁ p₂ : Path.Homotopic.Quotient
                ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) (0, 0),
                Path.Homotopic.projLeft (Path.Homotopic.Quotient.trans p₂ p₁) =
                  Path.Homotopic.Quotient.trans
                    (Path.Homotopic.projLeft p₂) (Path.Homotopic.projLeft p₁) :=
              fun p₁ p₂ ↦ Quotient.inductionOn₂ p₁ p₂ fun q₁ q₂ ↦ by
                change Path.Homotopic.projLeft
                    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk q₂)
                      (Path.Homotopic.Quotient.mk q₁)) =
                  Path.Homotopic.Quotient.trans
                    (Path.Homotopic.Quotient.mk (q₂.map continuous_fst))
                    (Path.Homotopic.Quotient.mk (q₁.map continuous_fst))
                rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
                change Path.Homotopic.Quotient.mk ((q₂.trans q₁).map continuous_fst) = _
                rw [Path.map_trans]
            exact h m₁.asHom m₂.asHom))
          (End.ext (by
            have h : ∀ p₁ p₂ : Path.Homotopic.Quotient
                ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) (0, 0),
                Path.Homotopic.projRight (Path.Homotopic.Quotient.trans p₂ p₁) =
                  Path.Homotopic.Quotient.trans
                    (Path.Homotopic.projRight p₂) (Path.Homotopic.projRight p₁) :=
              fun p₁ p₂ ↦ Quotient.inductionOn₂ p₁ p₂ fun q₁ q₂ ↦ by
                change Path.Homotopic.projRight
                    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk q₂)
                      (Path.Homotopic.Quotient.mk q₁)) =
                  Path.Homotopic.Quotient.trans
                    (Path.Homotopic.Quotient.mk (q₂.map continuous_snd))
                    (Path.Homotopic.Quotient.mk (q₁.map continuous_snd))
                rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
                change Path.Homotopic.Quotient.mk ((q₂.trans q₁).map continuous_snd) = _
                rw [Path.map_trans]
            exact h m₁.asHom m₂.asHom)) }
    let e6 : FundamentalGroup (AddCircle (1 : ℝ)) 0 × FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃*
        Multiplicative ℤ × Multiplicative ℤ :=
      MulEquiv.prodCongr (AddCircle.windingNumberIso (p := 1) 0)
        (AddCircle.windingNumberIso (p := 1) 0)
    let eTotal : FreeGroup B ≃* Multiplicative ℤ × Multiplicative ℤ :=
      e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (eProd.trans e6)))))
    exact (not_freeGroup_mulEquiv_int_prod B).false eTotal
  refine ⟨hNot1, ?_, ?_⟩
  · intro h2
    exact hNot1 ((hasHomotopyDimensionLE_slice_spaces_iff torusKan 1).2 h2)
  · intro h3
    exact hNot1 ((hasHomotopyDimensionLE_slice_spaces_one_iff_isHomotopyEquivToCWComplex torusKan).2 h3)

end HigherToposTheoryExamples.SpaceHomotopyDimensionOne
