module

public import Examples.ChainComplexMappingGroups
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition

/-!
# Concrete witnesses, AW-order discrimination, and negative controls for `ChainComplexMappingComposition` (Hub `#4095`)

Over `R = ℤ`, reusing `singleZeroInt` (`ℤ[0]`) and `diskOneZeroInt` (`Disk(ℤ, 1 → 0)`) from
`Examples.ChainComplexMappingGroups`:
1. **Graded Leibniz sign control on `Disk(ℤ, 1 → 0)` (Hub `#4095` §4)**:
   - The contracting degree-`1` element `diskContractDegreeOne` (`h : D_0 → D_1` the identity)
     satisfies `h ≠ 0`, `2 • h ≠ 0`, `d h = 1`, and `m(h, h) = 0` (no degree-`2` object exists).
   - The signed Leibniz right-hand side is `m(dh, h) + (-1)^1 • m(h, dh) = h - h = 0 = d(m(h, h))`,
     whereas dropping the `(-1)^p` sign gives `h + h = 2 • h ≠ 0`
     (`unsigned_leibniz_fails_on_disk`).
2. **Moving edge `1 → 3` in `Δ[3]` and degree-one parameter formula (`aw_moving`,
   `unsigned_overlap_fails`)**:
   - Checks the AW formula on `movingEdge : ⦋1⦌ ⟶ ⦋3⦌` (`0 ↦ 1, 1 ↦ 3`) and verifies that the
     adjacent-cut overlap terms evaluate to `-1` and `+1` on `(1, 3)` (failing if unsigned: `2 ≠ 0`).
3. **Moving-simplex fixed-map equality with non-identity scalars (`2` and `-1`)**:
   - On the genuine moving `1`-simplex `diskMovingEdge` built from `diskMooreBoundaryWitness`
     (`δ_1 = 0`, `δ_0 = oneDiskVertex ≠ 0`), joint AW composition with `constSimplex (mulDiskMap k) 1`
     and `constSimplex (mulSingleMap k) 1` agrees literally with `mappingSimplicialPostcomp` and
     `mappingSimplicialPrecomp`, with `oneReadout` evaluating at `(1 : ℤ)` to `k` (`k = 2`, `-1`).
4. **Strict AW-order discrimination on two moving Dold–Kan edges (`@Yonoha` Comment 2)**:
   - Translates `diskOneZeroInt` to `diskTwoOneInt` (`Disk(ℤ, 2 → 1)`), builds a second moving
     Moore `1`-simplex `yEdge` (`D_1 → E_2` identity), and proves both decisive degree-`1`
     equations:
     `(oneReadout C E)(yEdge ∘ diskMovingEdge) = 0` while the opposite-diagonal formula evaluates to
     `1 ≠ 0`, whereas on `yEdge' = s_0(y₁) - yEdge` the actual AW composition evaluates to `1 ≠ 0`
     while the opposite-diagonal formula vanishes.
5. **Non-additivity sharpness in `SimplicialObject AddCommGrpCat` and `Quasicategory` nerve check**:
   - Proves that no morphism out of the categorical binary product in
     `SimplicialObject AddCommGrpCat` can underlie `mappingSimplicialSetOuterComp` on `ℤ[0]`, and
     instantiates `BoundedFiniteFreeChainComplex.coherentNerve ℤ` as a `Quasicategory`.
-/

public section

open CategoryTheory Category Limits MonoidalCategory Opposite
open HigherToposTheory.ChainComplexMappingGroups
open HigherToposTheory.ChainComplexMappingComposition
open ChainComplexMappingGroupsExample
open scoped Simplicial

namespace ChainComplexMappingCompositionExample

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Graded Leibniz sign control on `Disk(ℤ, 1 → 0)` -/

private def diskContractFun (i j : ℤ) : diskOneZeroInt.X i ⟶ diskOneZeroInt.X j :=
  if hi : i = 0 then
    if hj : j = 1 then
      eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; rw [ite_eq_left (Or.inr hi)]) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; rw [ite_eq_left (Or.inl hj)])
    else 0
  else 0

/-- Contracting chain homotopy `Homotopy (𝟙 diskOneZeroInt) 0` with sole nonzero component
`D_0 → D_1` equal to `𝟙 ℤ`. -/
def diskContractHomotopy : Homotopy (𝟙 diskOneZeroInt) 0 where
  hom := diskContractFun
  zero i j hij := by
    dsimp only [diskContractFun]
    split_ifs with hi hj
    · exfalso
      apply hij
      simp only [ComplexShape.down_Rel, hi, hj, zero_add]
    · rfl
    · rfl
  comm i := by
    rw [dNext_eq diskContractFun (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq diskContractFun (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    change (𝟙 (diskOneZeroInt.X i)) =
      diskOneZeroDiff i (i - 1) ≫ diskContractFun (i - 1) i +
        diskContractFun i (i + 1) ≫ diskOneZeroDiff (i + 1) i + 0
    rw [add_zero]
    by_cases hi1 : i = 1
    · subst hi1
      dsimp only [diskOneZeroDiff, diskContractFun]
      simp
    · by_cases hi0 : i = 0
      · subst hi0
        dsimp only [diskOneZeroDiff, diskContractFun]
        simp
      · have hNot : ¬ (i = 1 ∨ i = 0) := by omega
        have hPUnit : diskOneZeroInt.X i = ModuleCat.of ℤ PUnit.{1} := by
          dsimp only [diskOneZeroInt, diskOneZeroObj]
          exact ite_eq_right hNot
        have hZero : IsZero (diskOneZeroInt.X i) := by
          rw [hPUnit, IsZero.iff_id_eq_zero]
          ext x
        exact hZero.eq_of_src _ _

/-- Degree-`1` element `h ∈ T(Disk, Disk)_1` corresponding to `diskContractHomotopy`. -/
def diskContractDegreeOne :
    (truncatedHomChainComplex diskOneZeroInt diskOneZeroInt).X 1 :=
  (truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0).inv.hom
    (CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy diskContractHomotopy))

theorem toCochain_diskContractDegreeOne_eval_one :
    (((truncatedHomToCochain diskOneZeroInt diskOneZeroInt 1 diskContractDegreeOne).v
      0 (-1) (by omega)).hom (1 : ℤ) : ℤ) = (1 : ℤ) := by
  dsimp only [diskContractDegreeOne, truncatedHomToCochain, truncatedHomToCochainHom]
  have hInv :
      (truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0).hom.hom
        ((truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0).inv.hom
          (CochainComplex.HomComplex.Cochain.ofHomotopy
            (negToCochainHomotopy diskContractHomotopy))) =
      CochainComplex.HomComplex.Cochain.ofHomotopy
        (negToCochainHomotopy diskContractHomotopy) :=
    (addEquivOfAddCommGrpIso
      (truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0)).apply_symm_apply _
  rw [hInv]
  dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
  rw [CochainComplex.HomComplex.Cochain.mk_v]
  dsimp only [negToCochainHomotopy, diskContractHomotopy, diskContractFun]
  simp
  rfl

theorem two_zsmul_diskContractDegreeOne_ne_zero :
    (2 : ℤ) • diskContractDegreeOne ≠ 0 := by
  intro hZero
  have hCoch := congrArg (truncatedHomToCochain diskOneZeroInt diskOneZeroInt 1) hZero
  rw [two_zsmul, truncatedHomToCochain_add, truncatedHomToCochain_zero] at hCoch
  have hV := CochainComplex.HomComplex.Cochain.congr_v hCoch 0 (-1) (by omega)
  have hEval :
      (((truncatedHomToCochain diskOneZeroInt diskOneZeroInt 1 diskContractDegreeOne +
          truncatedHomToCochain diskOneZeroInt diskOneZeroInt 1 diskContractDegreeOne).v
          0 (-1) (by omega)).hom (1 : ℤ)) =
        ((0 : (homCochainComplex diskOneZeroInt diskOneZeroInt).X (-1)).v
          0 (-1) (by omega)).hom (1 : ℤ) :=
    congrArg (fun f ↦ f.hom (1 : ℤ)) hV
  rw [CochainComplex.HomComplex.Cochain.add_v,
    CochainComplex.HomComplex.Cochain.zero_v] at hEval
  change (((truncatedHomToCochain diskOneZeroInt diskOneZeroInt 1
        diskContractDegreeOne).v 0 (-1) (by omega)).hom (1 : ℤ) : ℤ) +
      (((truncatedHomToCochain diskOneZeroInt diskOneZeroInt 1
        diskContractDegreeOne).v 0 (-1) (by omega)).hom (1 : ℤ) : ℤ) = (0 : ℤ) at hEval
  rw [toCochain_diskContractDegreeOne_eval_one] at hEval
  exact absurd (show (1 : ℤ) + 1 = 0 from hEval) (by decide)

/-- `d h = 1` in `T(Disk, Disk)_0`. -/
theorem diskContractDegreeOne_d_eq_id :
    ((truncatedHomChainComplex diskOneZeroInt diskOneZeroInt).d 1 0).hom
      diskContractDegreeOne = truncatedHomId diskOneZeroInt := by
  apply truncatedHomToCochain_injective diskOneZeroInt diskOneZeroInt 0
  rw [truncatedHomToCochain_d, truncatedHomToCochain_ofHom]
  dsimp only [diskContractDegreeOne, truncatedHomToCochain, truncatedHomToCochainHom]
  have hInv :
      (truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0).hom.hom
        ((truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0).inv.hom
          (CochainComplex.HomComplex.Cochain.ofHomotopy
            (negToCochainHomotopy diskContractHomotopy))) =
      CochainComplex.HomComplex.Cochain.ofHomotopy
        (negToCochainHomotopy diskContractHomotopy) :=
    (addEquivOfAddCommGrpIso
      (truncatedHomSuccIsoCochain diskOneZeroInt diskOneZeroInt 0)).apply_symm_apply _
  rw [hInv]
  change CochainComplex.HomComplex.δ (-1) 0
      (CochainComplex.HomComplex.Cochain.ofHomotopy
        (negToCochainHomotopy diskContractHomotopy)) = _
  rw [CochainComplex.HomComplex.δ_ofHomotopy, negToCochainMap_zero]
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hqp : q = p := by omega
  subst hqp
  simp

/-- `m(h, h) = 0` in `T(Disk, Disk)_2` because `Disk(ℤ, 1 → 0)` has no chain objects two degrees
apart. -/
theorem diskContractDegreeOne_mul_self_eq_zero :
    truncatedHomMul diskContractDegreeOne diskContractDegreeOne = 0 := by
  apply truncatedHomToCochain_injective diskOneZeroInt diskOneZeroInt 2
  change truncatedHomToCochain diskOneZeroInt diskOneZeroInt (1 + 1)
      (truncatedHomMul diskContractDegreeOne diskContractDegreeOne) =
    truncatedHomToCochain diskOneZeroInt diskOneZeroInt 2 0
  rw [truncatedHomToCochain_mul, truncatedHomToCochain_zero]
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  rw [CochainComplex.HomComplex.Cochain.comp_v _ _ _ p (p + (-1)) q (by omega) (by omega)]
  by_cases hp : -p = 1 ∨ -p = 0
  · have hqNot : ¬ (-q = 1 ∨ -q = 0) := by omega
    have hTargetPUnit : (negToCochain diskOneZeroInt).X q = ModuleCat.of ℤ PUnit.{1} := by
      dsimp only [negToCochain, diskOneZeroInt, diskOneZeroObj]
      exact ite_eq_right hqNot
    have hZeroTarget : IsZero ((negToCochain diskOneZeroInt).X q) := by
      rw [hTargetPUnit, IsZero.iff_id_eq_zero]
      ext x
    exact hZeroTarget.eq_of_tgt _ _
  · have hSourcePUnit : (negToCochain diskOneZeroInt).X p = ModuleCat.of ℤ PUnit.{1} := by
      dsimp only [negToCochain, diskOneZeroInt, diskOneZeroObj]
      exact ite_eq_right hp
    have hZeroSource : IsZero ((negToCochain diskOneZeroInt).X p) := by
      rw [hSourcePUnit, IsZero.iff_id_eq_zero]
      ext x
    exact hZeroSource.eq_of_src _ _

/-- **Signed vs unsigned Leibniz control on `Disk(ℤ, 1 → 0)`**:
`d m(h, h) = m(dh, h) + (-1)^1 • m(h, dh) = h - h = 0`, whereas the unsigned expression
`m(dh, h) + m(h, dh) = 2 • h ≠ 0` fails `d m(h, h)`. -/
theorem signed_leibniz_holds_and_unsigned_leibniz_fails_on_disk :
    let h := diskContractDegreeOne
    let dh := ((truncatedHomChainComplex diskOneZeroInt diskOneZeroInt).d 1 0).hom h
    truncatedHomMul h h = 0 ∧
      ((truncatedHomChainComplex diskOneZeroInt diskOneZeroInt).d 2 1).hom
          (truncatedHomMul h h) =
        truncatedHomMulCast (Nat.zero_add 1) dh h +
          (-1 : ℤ) ^ 1 • truncatedHomMulCast (Nat.add_zero 1) h dh ∧
      truncatedHomMulCast (Nat.zero_add 1) dh h +
          truncatedHomMulCast (Nat.add_zero 1) h dh = (2 : ℤ) • h ∧
      truncatedHomMulCast (Nat.zero_add 1) dh h +
          truncatedHomMulCast (Nat.add_zero 1) h dh ≠
        ((truncatedHomChainComplex diskOneZeroInt diskOneZeroInt).d 2 1).hom
          (truncatedHomMul h h) := by
  refine ⟨diskContractDegreeOne_mul_self_eq_zero, ?_, ?_, ?_⟩
  · simpa only [truncatedHomMulCast_rfl] using
      truncatedHom_d_mulCast_succ_succ (p := 0) (q := 0) (r := 1) rfl
        diskContractDegreeOne diskContractDegreeOne
  · rw [diskContractDegreeOne_d_eq_id, truncatedHomMulCast_id_left,
      truncatedHomMulCast_id_right, two_zsmul]
  · rw [diskContractDegreeOne_d_eq_id, truncatedHomMulCast_id_left,
      truncatedHomMulCast_id_right, ← two_zsmul,
      diskContractDegreeOne_mul_self_eq_zero, map_zero]
    exact two_zsmul_diskContractDegreeOne_ne_zero

/-! ### 2. Non-identity moving edge `1 → 3` in `Δ[3]` and overlap sign control -/

/-- Non-identity moving edge `⦋1⦌ ⟶ ⦋3⦌` (`0 ↦ 1, 1 ↦ 3`) from `@Yonoha` Comment 0/1. -/
def movingEdge : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 1 3 (by decide)

theorem aw_moving {R : Type*} [AddCommMonoid R]
    (mul : ∀ {a b : ℕ}, (⦋a⦌ ⟶ ⦋3⦌) → (⦋b⦌ ⟶ ⦋3⦌) → R) :
    aw movingEdge mul =
      mul (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) movingEdge +
        mul movingEdge (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) := by
  have hf0 : front (0 : Fin 2) ≫ movingEdge = SimplexCategory.const ⦋0⦌ ⦋3⦌ 1 := by
    ext k : 3
    apply Fin.ext
    have hk : k.val = 0 := Nat.lt_one_iff.mp k.is_lt
    change ((movingEdge).toOrderHom ((front (0 : Fin 2)).toOrderHom k)).val = 1
    have hfk : ((front (0 : Fin 2)).toOrderHom k) = 0 := by
      apply Fin.ext
      change 0 + k.val = 0
      omega
    rw [hfk]
    rfl
  have hb0 : back (0 : Fin 2) ≫ movingEdge = movingEdge := by
    rw [back_zero]
    exact Category.id_comp movingEdge
  have hf1 : front (1 : Fin 2) ≫ movingEdge = movingEdge := by
    change front (Fin.last 1) ≫ movingEdge = movingEdge
    rw [front_last]
    exact Category.id_comp movingEdge
  have hb1 : back (1 : Fin 2) ≫ movingEdge = SimplexCategory.const ⦋0⦌ ⦋3⦌ 3 := by
    ext k : 3
    apply Fin.ext
    have hk : k.val = 0 := Nat.lt_one_iff.mp k.is_lt
    change ((movingEdge).toOrderHom ((back (1 : Fin 2)).toOrderHom k)).val = 3
    have hbk : ((back (1 : Fin 2)).toOrderHom k) = 1 := by
      apply Fin.ext
      change 1 + k.val = 1
      omega
    rw [hbk]
    rfl
  rw [aw, Fin.sum_univ_two, hf0, hb0, hf1, hb1]

/-- Indicator pairing detecting `(vertex 1, vertex 3)` in `Δ[3]`. -/
def pair13 : Pairing 3 ℤ := fun x y ↦
  if (x.toOrderHom 0).val = 1 ∧ (y.toOrderHom 0).val = 3 then 1 else 0

theorem overlap_moving_first :
    firstTerm movingEdge pair13 (0 : Fin 1) 1 = -1 := by
  decide

theorem overlap_moving_second :
    secondTerm movingEdge pair13 (0 : Fin 1) 0 = 1 := by
  decide

theorem unsigned_overlap_fails :
    -firstTerm movingEdge pair13 (0 : Fin 1) 1 +
      secondTerm movingEdge pair13 (0 : Fin 1) 0 ≠ 0 := by
  rw [overlap_moving_first, overlap_moving_second]
  decide

/-! ### 3. Moving-simplex fixed-map equality with `diskMooreBoundaryWitness` and scalars `2, -1` -/

/-- Actual moving `1`-simplex in `A(ℤ[0], Disk)_1` obtained by embedding `#1899`'s
`diskMooreBoundaryWitness` via `(inclusionOfMooreComplexMap _).f 1` (`(objX _ 1).arrow`). -/
def diskMovingEdge :
    (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).obj (op ⦋1⦌) :=
  ((AlgebraicTopology.inclusionOfMooreComplexMap
    (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt)).f 1).hom
    diskMooreBoundaryWitness

/-- `diskMovingEdge` has distinct faces `δ_1 = 0` and `δ_0 = oneDiskVertex ≠ 0`, so it is a
genuinely moving `1`-simplex. -/
theorem diskMovingEdge_faces :
    ((mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).δ (1 : Fin 2)).hom
        diskMovingEdge = 0 ∧
      ((mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).δ (0 : Fin 2)).hom
        diskMovingEdge = oneDiskVertex ∧
      oneDiskVertex ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun φ ↦ φ.hom diskMooreBoundaryWitness)
      (AlgebraicTopology.DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap
        (X := mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt) 0
        (0 : Fin 1) (le_refl 1))
  · have hδ0 := ConcreteCategory.congr_hom
      (mooreBoundaryToVertices_eq_δ₀ singleZeroInt diskOneZeroInt).symm
      diskMooreBoundaryWitness
    change (((mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).δ (0 : Fin 2)).hom
        diskMovingEdge) =
      (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom diskMooreBoundaryWitness at hδ0
    rw [hδ0, mooreBoundaryToVertices_witnessOfHomotopy oneDiskHomotopyZero]
    change oneDiskVertex - zeroDiskVertex = oneDiskVertex
    have hz : zeroDiskVertex = 0 := map_zero _
    rw [hz, sub_zero]
  · simpa only [map_zero] using oneDiskVertex_ne_zeroDiskVertex

private theorem oneDiskHomotopyZero_hom_zero_one_eval :
    ((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)) = (1 : ℤ) := by
  have hc := oneDiskHomotopyZero.comm 0
  have hd : dNext (0 : ℤ) oneDiskHomotopyZero.hom = 0 := by
    rw [dNext_eq oneDiskHomotopyZero.hom (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)]
    change (0 : singleZeroInt.X 0 ⟶ singleZeroInt.X (-1)) ≫ _ = 0
    exact zero_comp
  have hp : prevD (0 : ℤ) oneDiskHomotopyZero.hom =
      oneDiskHomotopyZero.hom 0 1 ≫ diskOneZeroInt.d 1 0 :=
    prevD_eq oneDiskHomotopyZero.hom (show (ComplexShape.down ℤ).Rel 1 0 by simp)
  have hz0 : zeroDiskMap.f 0 = 0 := rfl
  rw [hd, hp, zero_add, hz0, add_zero] at hc
  have hd10 : diskOneZeroInt.d 1 0 =
      eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) := by
    dsimp only [diskOneZeroInt, diskOneZeroDiff]
    simp
  rw [hd10] at hc
  have hEval := congrArg (fun φ : singleZeroInt.X 0 ⟶ diskOneZeroInt.X 0 ↦
    (φ.hom (1 : ℤ) : ℤ)) hc
  rw [oneDiskMap_f_zero_one] at hEval
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe,
    id_eq] at hEval
  have hCast :
      ((eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) :
          diskOneZeroInt.X 1 ⟶ ModuleCat.of ℤ ℤ).hom
        (((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)))) =
        (((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)) : ℤ) := rfl
  have hCast2 :
      ((eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) :
          ModuleCat.of ℤ ℤ ⟶ diskOneZeroInt.X 0).hom
        (((eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) :
            diskOneZeroInt.X 1 ⟶ ModuleCat.of ℤ ℤ).hom
          (((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)))))) =
        (((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)) : ℤ) := rfl
  exact hCast2.symm.trans hEval.symm

/-- Fixed-map composition equality on `diskMovingEdge` for any scalar `k : ℤ` (instantiated below at
non-identity scalars `2` and `-1`), together with explicit degree-`(-1)` cochain readout value `k`. -/
theorem moving_edge_fixed_scalar_comp_and_readout (k : ℤ) :
    mappingSimplicialSetCompSimplex (constSimplex (mulDiskMap k) 1) diskMovingEdge =
        ((mappingSimplicialPostcomp singleZeroInt (mulDiskMap k)).app (op ⦋1⦌)).hom
          diskMovingEdge ∧
      mappingSimplicialSetCompSimplex diskMovingEdge (constSimplex (mulSingleMap k) 1) =
        ((mappingSimplicialPrecomp (mulSingleMap k) diskOneZeroInt).app (op ⦋1⦌)).hom
          diskMovingEdge ∧
      ((((oneReadout singleZeroInt diskOneZeroInt).hom
          (mappingSimplicialSetCompSimplex (constSimplex (mulDiskMap k) 1) diskMovingEdge)).v
        0 (-1) (by omega)).hom (1 : ℤ) : ℤ) = k ∧
      ((((oneReadout singleZeroInt diskOneZeroInt).hom
          (mappingSimplicialSetCompSimplex diskMovingEdge (constSimplex (mulSingleMap k) 1))).v
        0 (-1) (by omega)).hom (1 : ℤ) : ℤ) = k := by
  refine ⟨mappingSimplicialSetCompSimplex_const_left singleZeroInt (mulDiskMap k) diskMovingEdge,
    mappingSimplicialSetCompSimplex_const_right (mulSingleMap k) diskOneZeroInt diskMovingEdge,
    ?_, ?_⟩
  · rw [oneReadout_compSimplex]
    have hConstFace :
        vertexAddEquivHom diskOneZeroInt diskOneZeroInt
          (((mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).δ (1 : Fin 2)).hom
            (constSimplex (mulDiskMap k) 1)) = mulDiskMap k := by
      have hComp : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        (SimplexCategory.eq_const_to_zero _).trans SimplexCategory.const_eq_id
      have hMapEq :
          (mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).map
              (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
            (mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).map
              (SimplexCategory.δ (1 : Fin 2)).op = 𝟙 _ := by
        rw [← (mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).map_comp,
          ← op_comp, hComp, op_id,
          (mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).map_id]
      have hEval := congrArg (fun φ ↦ vertexAddEquivHom diskOneZeroInt diskOneZeroInt
        (φ.hom ((vertexAddEquivHom diskOneZeroInt diskOneZeroInt).symm (mulDiskMap k)))) hMapEq
      simpa only [constSimplex, SimplicialObject.δ, AddCommGrpCat.hom_comp,
        AddMonoidHom.coe_comp, Function.comp_apply, AddCommGrpCat.id_apply,
        AddEquiv.apply_symm_apply] using hEval
    have hConstReadout :
        (oneReadout diskOneZeroInt diskOneZeroInt).hom (constSimplex (mulDiskMap k) 1) = 0 := by
      have hEqσ :
          constSimplex (mulDiskMap k) 1 =
            ((mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).σ (0 : Fin 1)).hom
              ((vertexAddEquivHom diskOneZeroInt diskOneZeroInt).symm (mulDiskMap k)) := by
        dsimp only [constSimplex, SimplicialObject.σ]
        exact congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ ↦
          ((mappingSimplicialAbelianGroup diskOneZeroInt diskOneZeroInt).map α.op).hom
            ((vertexAddEquivHom diskOneZeroInt diskOneZeroInt).symm (mulDiskMap k)))
          (SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))).symm
      rw [hEqσ, oneReadout_σ_zero]
    rw [hConstFace, hConstReadout, CochainComplex.HomComplex.Cochain.comp_zero, add_zero]
    dsimp only [diskMovingEdge, diskMooreBoundaryWitness]
    rw [oneReadout_mooreBoundaryWitnessOfHomotopy,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero (-1)) 0 (-1) (-1)
        (by omega) (add_zero (-1)),
      CochainComplex.HomComplex.Cochain.ofHom_v]
    dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
    rw [CochainComplex.HomComplex.Cochain.mk_v]
    change (((mulDiskMap k).f 1).hom ((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)) : ℤ) = k
    change (k • ((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ) : ℤ)) = k
    rw [oneDiskHomotopyZero_hom_zero_one_eval]
    simp
  · rw [oneReadout_compSimplex]
    have hConstFace :
        vertexAddEquivHom singleZeroInt singleZeroInt
          (((mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).δ (0 : Fin 2)).hom
            (constSimplex (mulSingleMap k) 1)) = mulSingleMap k := by
      have hComp : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ :=
        (SimplexCategory.eq_const_to_zero _).trans SimplexCategory.const_eq_id
      have hMapEq :
          (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).map
              (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
            (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).map
              (SimplexCategory.δ (0 : Fin 2)).op = 𝟙 _ := by
        rw [← (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).map_comp,
          ← op_comp, hComp, op_id,
          (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).map_id]
      have hEval := congrArg (fun φ ↦ vertexAddEquivHom singleZeroInt singleZeroInt
        (φ.hom ((vertexAddEquivHom singleZeroInt singleZeroInt).symm (mulSingleMap k)))) hMapEq
      simpa only [constSimplex, SimplicialObject.δ, AddCommGrpCat.hom_comp,
        AddMonoidHom.coe_comp, Function.comp_apply, AddCommGrpCat.id_apply,
        AddEquiv.apply_symm_apply] using hEval
    have hConstReadout :
        (oneReadout singleZeroInt singleZeroInt).hom (constSimplex (mulSingleMap k) 1) = 0 := by
      have hEqσ :
          constSimplex (mulSingleMap k) 1 =
            ((mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).σ (0 : Fin 1)).hom
              ((vertexAddEquivHom singleZeroInt singleZeroInt).symm (mulSingleMap k)) := by
        dsimp only [constSimplex, SimplicialObject.σ]
        exact congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ ↦
          ((mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).map α.op).hom
            ((vertexAddEquivHom singleZeroInt singleZeroInt).symm (mulSingleMap k)))
          (SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))).symm
      rw [hEqσ, oneReadout_σ_zero]
    rw [hConstFace, hConstReadout, CochainComplex.HomComplex.Cochain.zero_comp, zero_add]
    dsimp only [diskMovingEdge, diskMooreBoundaryWitness]
    rw [oneReadout_mooreBoundaryWitnessOfHomotopy,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add (-1)) 0 0 (-1)
        (add_zero 0) (by omega),
      CochainComplex.HomComplex.Cochain.ofHom_v]
    dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
    rw [CochainComplex.HomComplex.Cochain.mk_v]
    change ((oneDiskHomotopyZero.hom 0 1).hom (((mulSingleMap k).f 0).hom (1 : ℤ)) : ℤ) = k
    change ((oneDiskHomotopyZero.hom 0 1).hom (k • (1 : ℤ)) : ℤ) = k
    rw [map_zsmul, oneDiskHomotopyZero_hom_zero_one_eval]
    simp

/-- Concrete non-identity scalar checks at `k = 2` and `k = -1`. -/
theorem moving_edge_nonidentity_scalars_two_and_neg_one :
    (((oneReadout singleZeroInt diskOneZeroInt).hom
        (mappingSimplicialSetCompSimplex (constSimplex (mulDiskMap 2) 1) diskMovingEdge)).v
      0 (-1) (by omega)).hom (1 : ℤ) = (2 : ℤ) ∧
      (((oneReadout singleZeroInt diskOneZeroInt).hom
          (mappingSimplicialSetCompSimplex diskMovingEdge (constSimplex (mulSingleMap (-1)) 1))).v
        0 (-1) (by omega)).hom (1 : ℤ) = (-1 : ℤ) :=
  ⟨(moving_edge_fixed_scalar_comp_and_readout 2).2.2.1,
    (moving_edge_fixed_scalar_comp_and_readout (-1)).2.2.2⟩

/-! ### 4. Strict AW-order discrimination on two moving Dold–Kan edges (`@Yonoha` Comment 2) -/

/-- Underlying graded `ℤ`-modules of the shifted identity disk `Disk(ℤ, 2 → 1)`. -/
abbrev diskTwoOneObj (i : ℤ) : ModuleCat.{0} ℤ :=
  if i = 2 ∨ i = 1 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit.{1}

/-- Differential of `diskTwoOneInt`: the identity `ℤ ⟶ ℤ` from degree `2` to degree `1`, and `0`
elsewhere. -/
abbrev diskTwoOneDiff (i j : ℤ) : diskTwoOneObj i ⟶ diskTwoOneObj j :=
  if hi : i = 2 then
    if hj : j = 1 then
      eqToHom (by dsimp only [diskTwoOneObj]; rw [ite_eq_left (Or.inl hi)]) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskTwoOneObj]; rw [ite_eq_left (Or.inr hj)])
    else 0
  else 0

/-- Shifted identity disk `Disk(ℤ, 2 → 1)` concentrated in degrees `2` and `1`. -/
abbrev diskTwoOneInt : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X := diskTwoOneObj
  d := diskTwoOneDiff
  shape i j hij := by
    dsimp only [diskTwoOneDiff]
    split_ifs with hi hj
    · exfalso
      apply hij
      simp only [ComplexShape.down_Rel, hi, hj]
      omega
    · rfl
    · rfl
  d_comp_d' i j k _ _ := by
    dsimp only [diskTwoOneDiff]
    by_cases hi : i = 2
    · rw [dite_eq_left hi]
      by_cases hj : j = 1
      · rw [dite_eq_left hj, dite_eq_right (by omega), comp_zero]
      · rw [dite_eq_right hj, zero_comp]
    · rw [dite_eq_right hi, zero_comp]

theorem isBoundedFiniteFree_diskTwoOneInt : IsBoundedFiniteFreeChainComplex diskTwoOneInt where
  isBounded := ⟨1, 2, fun i hi ↦ by
    have hne : ¬ (i = 2 ∨ i = 1) := by rcases hi with h | h <;> omega
    have hPUnit : diskTwoOneInt.X i = ModuleCat.of ℤ PUnit.{1} := by
      dsimp only [diskTwoOneInt, diskTwoOneObj]
      exact ite_eq_right hne
    rw [hPUnit, IsZero.iff_id_eq_zero]
    ext x⟩
  free i := by
    by_cases h : i = 2 ∨ i = 1
    · have hEq : diskTwoOneInt.X i = ModuleCat.of ℤ ℤ := ite_eq_left h
      rw [hEq]; infer_instance
    · have hEq : diskTwoOneInt.X i = ModuleCat.of ℤ PUnit.{1} := ite_eq_right h
      rw [hEq]; infer_instance
  finite i := by
    by_cases h : i = 2 ∨ i = 1
    · have hEq : diskTwoOneInt.X i = ModuleCat.of ℤ ℤ := ite_eq_left h
      rw [hEq]; infer_instance
    · have hEq : diskTwoOneInt.X i = ModuleCat.of ℤ PUnit.{1} := ite_eq_right h
      rw [hEq]; infer_instance

/-- Bundled bounded finite-free `Disk(ℤ, 2 → 1)`. -/
abbrev diskTwoOneBFF : BoundedFiniteFreeChainComplex.{0, 0} ℤ :=
  ⟨diskTwoOneInt, isBoundedFiniteFree_diskTwoOneInt⟩

private def moveH :
    ∀ i j : ℤ, (ComplexShape.down ℤ).Rel j i → (diskOneZeroInt.X i ⟶ diskTwoOneInt.X j) :=
  fun i j hij ↦
    if hi : i = 1 then
      have hj : j = 2 := by simp only [ComplexShape.down_Rel] at hij; omega
      eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; rw [ite_eq_left (Or.inl hi)]) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by
          dsimp only [diskTwoOneInt, diskTwoOneObj]
          rw [ite_eq_left (Or.inl hj)])
    else 0

/-- Chain map `y₁ : Disk(1 → 0) ⟶ Disk(2 → 1)` (`𝟙 ℤ` in degree `1`, `0` elsewhere) built via
`Homotopy.nullHomotopicMap'`. -/
def yOneMap : diskOneZeroInt ⟶ diskTwoOneInt :=
  Homotopy.nullHomotopicMap' moveH

/-- Nullhomotopy `Homotopy yOneMap 0` with sole nonzero component `D_1 → E_2` equal to `𝟙 ℤ`. -/
def yNullHomotopy : Homotopy yOneMap 0 :=
  Homotopy.nullHomotopy' moveH

/-- Actual moving Moore `1`-simplex `y ∈ A(Disk(1 → 0), Disk(2 → 1))_1` with `δ_1 y = 0` and
`δ_0 y = (vertexAddEquivHom _ _).symm yOneMap`. -/
def yMovingEdge :
    (mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).obj (op ⦋1⦌) :=
  ((AlgebraicTopology.inclusionOfMooreComplexMap
    (mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt)).f 1).hom
    (mooreBoundaryWitnessOfHomotopy yNullHomotopy)

/-- Modified moving `1`-simplex `y' = s_0(y₁) - y` in `A(Disk(1 → 0), Disk(2 → 1))_1` with
`δ_1 y' = y₁`, `δ_0 y' = 0`, and `oneReadout y' = -oneReadout y`. -/
def yPrimeMovingEdge :
    (mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).obj (op ⦋1⦌) :=
  ((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).σ (0 : Fin 1)).hom
      ((vertexAddEquivHom diskOneZeroInt diskTwoOneInt).symm yOneMap) -
    yMovingEdge

/-- **Decisive AW-order control 1 (`@Yonoha` Comment 2)**:
On the two moving edges `(yMovingEdge, diskMovingEdge)`, the actual outer-first AW joint
composition has `oneReadout = 0`, whereas the opposite-diagonal formula `y₁ h_x + h_y x₀`
evaluates at `(0, -1)` on `(1 : ℤ)` to `1 ≠ 0`! -/
theorem aw_order_discriminates_two_moving_edges :
    (oneReadout singleZeroInt diskTwoOneInt).hom
        (mappingSimplicialSetCompSimplex yMovingEdge diskMovingEdge) = 0 ∧
      ((((oneReadout singleZeroInt diskOneZeroInt).hom diskMovingEdge).comp
          (CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap
              (vertexAddEquivHom diskOneZeroInt diskTwoOneInt
                (((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ
                    (0 : Fin 2)).hom yMovingEdge))))
          (add_zero (-1)) +
        (CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap
              (vertexAddEquivHom singleZeroInt diskOneZeroInt
                (((mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).δ
                    (1 : Fin 2)).hom diskMovingEdge)))).comp
          ((oneReadout diskOneZeroInt diskTwoOneInt).hom yMovingEdge)
          (zero_add (-1))).v 0 (-1) (by omega)).hom (1 : ℤ) = (1 : ℤ) := by
  have hyδ1 :
      ((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (1 : Fin 2)).hom
        yMovingEdge = 0 :=
    congrArg (fun φ ↦ φ.hom (mooreBoundaryWitnessOfHomotopy yNullHomotopy))
      (AlgebraicTopology.DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap
        (X := mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt)
        0 (0 : Fin 1) (le_refl 1))
  have hyδ0 :
      vertexAddEquivHom diskOneZeroInt diskTwoOneInt
        (((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (0 : Fin 2)).hom
          yMovingEdge) = yOneMap := by
    have hδ0 := ConcreteCategory.congr_hom
      (mooreBoundaryToVertices_eq_δ₀ diskOneZeroInt diskTwoOneInt).symm
      (mooreBoundaryWitnessOfHomotopy yNullHomotopy)
    change ((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (0 : Fin 2)).hom
        yMovingEdge =
      (mooreBoundaryToVertices diskOneZeroInt diskTwoOneInt).hom
        (mooreBoundaryWitnessOfHomotopy yNullHomotopy) at hδ0
    rw [hδ0, mooreBoundaryToVertices_witnessOfHomotopy yNullHomotopy, map_zero, sub_zero,
      AddEquiv.apply_symm_apply]
  have hy1_at_1 : yOneMap.f 1 =
      eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskTwoOneInt, diskTwoOneObj]; simp) := by
    dsimp only [yOneMap]
    rw [Homotopy.nullHomotopicMap'_f (k₂ := 2) (k₁ := 1) (k₀ := 0) (by simp) (by simp)]
    dsimp only [moveH, diskOneZeroInt, diskOneZeroDiff, diskTwoOneInt, diskTwoOneDiff]
    simp
  refine ⟨?_, ?_⟩
  · rw [oneReadout_compSimplex, hyδ1, map_zero, negToCochainMap_zero,
      CochainComplex.HomComplex.Cochain.ofHom_zero,
      CochainComplex.HomComplex.Cochain.comp_zero, zero_add]
    rw [diskMovingEdge_faces.2.1, AddEquiv.apply_symm_apply]
    dsimp only [yMovingEdge]
    rw [oneReadout_mooreBoundaryWitnessOfHomotopy]
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add (-1)) p p q (add_zero p) hpq,
      CochainComplex.HomComplex.Cochain.ofHom_v,
      CochainComplex.HomComplex.Cochain.zero_v]
    dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
    rw [CochainComplex.HomComplex.Cochain.mk_v]
    dsimp only [negToCochainMap, negToCochainHomotopy, yNullHomotopy]
    by_cases hp : p = 0
    · have hq1 : q = -1 := by omega
      subst hp hq1
      have hZeroH : (Homotopy.nullHomotopy' moveH).hom (-0) (- -1) = 0 := by
        rw [Homotopy.nullHomotopy'_hom]
        simp [moveH]
      rw [hZeroH, comp_zero]
    · have hpNeg : -p ≠ 0 := by omega
      have hPUnit : (negToCochain singleZeroInt).X p = ModuleCat.of ℤ PUnit.{1} := by
        dsimp only [negToCochain, singleZeroInt, singleZeroObj]
        exact ite_eq_right hpNeg
      have hZeroSrc : IsZero ((negToCochain singleZeroInt).X p) := by
        rw [hPUnit, IsZero.iff_id_eq_zero]
        ext x
      exact hZeroSrc.eq_of_src _ _
  · rw [hyδ0, diskMovingEdge_faces.1, map_zero, negToCochainMap_zero,
      CochainComplex.HomComplex.Cochain.ofHom_zero,
      CochainComplex.HomComplex.Cochain.zero_comp, add_zero]
    dsimp only [diskMovingEdge, diskMooreBoundaryWitness]
    rw [oneReadout_mooreBoundaryWitnessOfHomotopy,
      CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero (-1)) 0 (-1) (-1)
        (by omega) (add_zero (-1)),
      CochainComplex.HomComplex.Cochain.ofHom_v]
    dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
    rw [CochainComplex.HomComplex.Cochain.mk_v]
    change (yOneMap.f 1).hom ((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)) = (1 : ℤ)
    rw [hy1_at_1, oneDiskHomotopyZero_hom_zero_one_eval]
    simp
    rfl

/-- **Decisive AW-order control 2 (`@Yonoha` Comment 2)**:
On `(yPrimeMovingEdge, diskMovingEdge)` where `y' = s_0(y₁) - y`, the actual outer-first AW joint
composition produces a nonzero degree-`(-1)` cochain evaluating at `(0, -1)` on `(1 : ℤ)` to `1`. -/
theorem aw_positive_nonzero_on_yPrime_and_diskMovingEdge :
    (((oneReadout singleZeroInt diskTwoOneInt).hom
        (mappingSimplicialSetCompSimplex yPrimeMovingEdge diskMovingEdge)).v
      0 (-1) (by omega)).hom (1 : ℤ) = (1 : ℤ) := by
  rw [oneReadout_compSimplex]
  have hy'δ1 :
      vertexAddEquivHom diskOneZeroInt diskTwoOneInt
        (((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (1 : Fin 2)).hom
          yPrimeMovingEdge) = yOneMap := by
    dsimp only [yPrimeMovingEdge]
    rw [map_sub]
    have hyδ1 :
        ((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (1 : Fin 2)).hom
          yMovingEdge = 0 :=
      congrArg (fun φ ↦ φ.hom (mooreBoundaryWitnessOfHomotopy yNullHomotopy))
        (AlgebraicTopology.DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap
          (X := mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt)
          0 (0 : Fin 1) (le_refl 1))
    have hσδ1 :
        ((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).σ (0 : Fin 1) ≫
          (mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (1 : Fin 2)) = 𝟙 _ :=
      SimplicialObject.δ_comp_σ_succ'
        (X := mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt)
        (i := (0 : Fin 1)) (j := (1 : Fin 2)) rfl
    have hEval := congrArg (fun φ ↦ φ.hom
      ((vertexAddEquivHom diskOneZeroInt diskTwoOneInt).symm yOneMap)) hσδ1
    change ((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).δ (1 : Fin 2)).hom
        (((mappingSimplicialAbelianGroup diskOneZeroInt diskTwoOneInt).σ (0 : Fin 1)).hom _) = _
      at hEval
    rw [hyδ1, sub_zero, hEval, AddCommGrpCat.id_apply, AddEquiv.apply_symm_apply]
  have hy'Readout :
      (oneReadout diskOneZeroInt diskTwoOneInt).hom yPrimeMovingEdge =
        -(oneReadout diskOneZeroInt diskTwoOneInt).hom yMovingEdge := by
    dsimp only [yPrimeMovingEdge]
    rw [map_sub, oneReadout_σ_zero, zero_sub]
  have hSecondZero :
      (CochainComplex.HomComplex.Cochain.ofHom
          (negToCochainMap
            (vertexAddEquivHom singleZeroInt diskOneZeroInt
              (((mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).δ
                  (0 : Fin 2)).hom diskMovingEdge)))).comp
        ((oneReadout diskOneZeroInt diskTwoOneInt).hom yPrimeMovingEdge)
        (zero_add (-1)) = 0 := by
    rw [hy'Readout, CochainComplex.HomComplex.Cochain.comp_neg, neg_eq_zero,
      diskMovingEdge_faces.2.1, AddEquiv.apply_symm_apply]
    dsimp only [yMovingEdge]
    rw [oneReadout_mooreBoundaryWitnessOfHomotopy]
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    rw [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add (-1)) p p q (add_zero p) hpq,
      CochainComplex.HomComplex.Cochain.ofHom_v,
      CochainComplex.HomComplex.Cochain.zero_v]
    dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
    rw [CochainComplex.HomComplex.Cochain.mk_v]
    dsimp only [negToCochainMap, negToCochainHomotopy, yNullHomotopy]
    by_cases hp : p = 0
    · have hq1 : q = -1 := by omega
      subst hp hq1
      have hZeroH : (Homotopy.nullHomotopy' moveH).hom (-0) (- -1) = 0 := by
        rw [Homotopy.nullHomotopy'_hom]
        simp [moveH]
      rw [hZeroH, comp_zero]
    · have hpNeg : -p ≠ 0 := by omega
      have hPUnit : (negToCochain singleZeroInt).X p = ModuleCat.of ℤ PUnit.{1} := by
        dsimp only [negToCochain, singleZeroInt, singleZeroObj]
        exact ite_eq_right hpNeg
      have hZeroSrc : IsZero ((negToCochain singleZeroInt).X p) := by
        rw [hPUnit, IsZero.iff_id_eq_zero]
        ext x
      exact hZeroSrc.eq_of_src _ _
  rw [hSecondZero, add_zero, hy'δ1]
  have hy1_at_1 : yOneMap.f 1 =
      eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; simp) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskTwoOneInt, diskTwoOneObj]; simp) := by
    dsimp only [yOneMap]
    rw [Homotopy.nullHomotopicMap'_f (k₂ := 2) (k₁ := 1) (k₀ := 0) (by simp) (by simp)]
    dsimp only [moveH, diskOneZeroInt, diskOneZeroDiff, diskTwoOneInt, diskTwoOneDiff]
    simp
  dsimp only [diskMovingEdge, diskMooreBoundaryWitness]
  rw [oneReadout_mooreBoundaryWitnessOfHomotopy,
    CochainComplex.HomComplex.Cochain.comp_v _ _ (add_zero (-1)) 0 (-1) (-1)
      (by omega) (add_zero (-1)),
    CochainComplex.HomComplex.Cochain.ofHom_v]
  dsimp only [CochainComplex.HomComplex.Cochain.ofHomotopy]
  rw [CochainComplex.HomComplex.Cochain.mk_v]
  change (yOneMap.f 1).hom ((oneDiskHomotopyZero.hom 0 1).hom (1 : ℤ)) = (1 : ℤ)
  rw [hy1_at_1, oneDiskHomotopyZero_hom_zero_one_eval]
  simp
  rfl

/-! ### 5. Non-additivity sharpness in `SimplicialObject AddCommGrpCat` & quasicategory nerve -/

/-- **Sharpness / negative control**: no morphism out of a binary product cone in
`SimplicialObject AddCommGrpCat` on `A(ℤ[0], ℤ[0])` can agree with `mappingSimplicialSetOuterComp`
even at degree `0`, because morphisms in `AddCommGrpCat` are group homomorphisms (`F(1, 1) =
F(1, 0) + F(0, 1)`), whereas composition is bilinear (`1 ∘ 0 = 0`, `0 ∘ 1 = 0`, `1 ∘ 1 = 1 ≠ 0`). -/
theorem no_simplicialAbelianGroup_product_hom_realizes_comp :
    ¬ ∃ φ :
        AddCommGrpCat.of
          (((mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌) : Type) ×
            ((mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌) : Type)) ⟶
        (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌),
      ∀ y x : (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌),
        φ.hom (y, x) = mappingSimplicialSetCompSimplex y x := by
  rintro ⟨φ, hφ⟩
  have hSplit : (oneSphereVertex, oneSphereVertex) =
      (oneSphereVertex, (0 : (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌))) +
      (0, oneSphereVertex) := by
    ext <;> simp
  have hAdd := φ.hom.map_add
    (oneSphereVertex, (0 : (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌)))
    (0, oneSphereVertex)
  rw [← hSplit, hφ, hφ, hφ] at hAdd
  have hHom := congrArg (vertexAddEquivHom singleZeroInt singleZeroInt) hAdd
  rw [map_add, vertexAddEquivHom_compSimplex, vertexAddEquivHom_compSimplex,
    vertexAddEquivHom_compSimplex, map_zero, AddEquiv.apply_symm_apply,
    comp_id, comp_zero, zero_comp, add_zero] at hHom
  exact oneSphereMap_ne_zeroSphereMap hHom

/-- End-to-end instantiation of the locally Kan simplicial enrichment and quasicategory coherent
nerve on `BoundedFiniteFreeChainComplex.{0, 0} ℤ`. -/
theorem quasicategory_and_enriched_comp_on_boundedFiniteFree_int :
    (BoundedFiniteFreeChainComplex.coherentNerve.{0, 0} ℤ).Quasicategory ∧
      BoundedFiniteFreeChainComplex.kanComplex_enrichedHom singleZeroBFF diskOneZeroBFF =
        singleZeroBFF.kanComplex_mappingSSet diskOneZeroBFF ∧
      singleZeroBFF.vertexAddEquiv diskOneZeroBFF
        ((BoundedFiniteFreeChainComplex.mappingSSetComp
            singleZeroBFF singleZeroBFF diskOneZeroBFF).app (op ⦋0⦌)
          ((singleZeroBFF.vertexAddEquiv singleZeroBFF).symm (mulSingleMap 2),
            (singleZeroBFF.vertexAddEquiv diskOneZeroBFF).symm oneDiskMap)) =
        mulSingleMap 2 ≫ oneDiskMap := by
  refine ⟨BoundedFiniteFreeChainComplex.quasicategory_coherentNerve.{0, 0} ℤ, rfl, ?_⟩
  change vertexAddEquivHom singleZeroInt diskOneZeroInt
      (mappingSimplicialSetCompSimplex
        ((vertexAddEquivHom singleZeroInt diskOneZeroInt).symm oneDiskMap)
        ((vertexAddEquivHom singleZeroInt singleZeroInt).symm (mulSingleMap 2))) = _
  rw [vertexAddEquivHom_compSimplex, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end

end ChainComplexMappingCompositionExample
