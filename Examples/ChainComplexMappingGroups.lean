module

public import HigherToposTheory.Chapter4.ChainComplexMappingGroups

/-!
# Concrete witnesses and negative control for `ChainComplexMappingGroups` (Hub `#4068`)

Over `R = ℤ`:
1. **Bounded finite-free complexes `ℤ[0]` and `Disk(ℤ, 1 → 0)`**:
   - `singleZeroInt`: `ℤ` concentrated in degree `0` (`PUnit` elsewhere), proved bounded
     finite-free (`isBoundedFiniteFree_singleZeroInt`).
   - `diskOneZeroInt`: the identity disk `ℤ ⟶ ℤ` in degrees `1 → 0` (`PUnit` elsewhere), proved
     bounded finite-free (`isBoundedFiniteFree_diskOneZeroInt`).
2. **Positive witness (`C = ℤ[0]`, `D = Disk(ℤ, 1 → 0)`)**:
   - The two distinct chain maps `zeroDiskMap, oneDiskMap : singleZeroInt ⟶ diskOneZeroInt` with
     degree-zero values `0` and `1` correspond under `vertexAddEquivHom` to distinct vertices
     `zeroDiskVertex ≠ oneDiskVertex` of the Kan mapping group, and differ by an explicit Moore
     `1`-chain boundary `diskMooreBoundaryWitness`.
3. **Negative control (`C = ℤ[0]`, `D = ℤ[0]`)**:
   - The two distinct chain maps `zeroSphereMap, oneSphereMap : singleZeroInt ⟶ singleZeroInt`
     with degree-zero values `0` and `1` correspond to distinct vertices
     `zeroSphereVertex ≠ oneSphereVertex` whose difference does **not** lie in the image of
     `mooreBoundaryToVertices`.
4. **Pre- and postcomposition transport**:
   - Postcomposition by `mulDiskMap k : diskOneZeroInt ⟶ diskOneZeroInt` and precomposition by
     `mulSingleMap k : singleZeroInt ⟶ singleZeroInt` transport both the original vertices (to the
     chain maps of degree-zero value `k` and `0`) and the Moore `1`-chain boundary witness on the
     nose.
-/

public section

open CategoryTheory Category Limits Opposite
open HigherToposTheory.ChainComplexMappingGroups
open scoped Simplicial

namespace ChainComplexMappingGroupsExample

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Bounded finite-free complexes `ℤ[0]` and `Disk(ℤ, 1 → 0)` over `ℤ` -/

/-- Underlying graded `ℤ`-modules of `ℤ[0]`: `ℤ` in degree `0` and `PUnit` elsewhere. -/
abbrev singleZeroObj (i : ℤ) : ModuleCat.{0} ℤ :=
  if i = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit.{1}

/-- `ℤ[0]` as an integer-indexed chain complex of `ℤ`-modules. -/
abbrev singleZeroInt : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X := singleZeroObj
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

private theorem isZero_moduleCat_punit : IsZero (ModuleCat.of ℤ PUnit.{1}) := by
  rw [IsZero.iff_id_eq_zero]
  ext x

private theorem free_of_eq {M N : ModuleCat.{0} ℤ} (h : M = N) [Module.Free ℤ N] :
    Module.Free ℤ M := by
  subst h
  infer_instance

private theorem finite_of_eq {M N : ModuleCat.{0} ℤ} (h : M = N) [Module.Finite ℤ N] :
    Module.Finite ℤ M := by
  subst h
  infer_instance

/-- `singleZeroInt` is bounded, finite, and free in every degree. -/
theorem isBoundedFiniteFree_singleZeroInt : IsBoundedFiniteFreeChainComplex singleZeroInt where
  isBounded := ⟨0, 0, fun i hi ↦ by
    have hne : i ≠ 0 := by rcases hi with h | h <;> omega
    dsimp only [singleZeroInt, singleZeroObj]
    rw [ite_eq_right hne]
    exact isZero_moduleCat_punit⟩
  free i := by
    by_cases h : i = 0
    · exact free_of_eq (N := ModuleCat.of ℤ ℤ) (ite_eq_left h)
    · exact free_of_eq (N := ModuleCat.of ℤ PUnit.{1}) (ite_eq_right h)
  finite i := by
    by_cases h : i = 0
    · exact finite_of_eq (N := ModuleCat.of ℤ ℤ) (ite_eq_left h)
    · exact finite_of_eq (N := ModuleCat.of ℤ PUnit.{1}) (ite_eq_right h)

/-- Bundled bounded finite-free `ℤ[0]`. -/
abbrev singleZeroBFF : BoundedFiniteFreeChainComplex.{0, 0} ℤ :=
  ⟨singleZeroInt, isBoundedFiniteFree_singleZeroInt⟩

/-- Underlying graded `ℤ`-modules of the identity disk in degrees `1` and `0`. -/
abbrev diskOneZeroObj (i : ℤ) : ModuleCat.{0} ℤ :=
  if i = 1 ∨ i = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit.{1}

/-- Differential of `diskOneZeroInt`: the identity `ℤ ⟶ ℤ` from degree `1` to degree `0`, and `0`
elsewhere. -/
abbrev diskOneZeroDiff (i j : ℤ) : diskOneZeroObj i ⟶ diskOneZeroObj j :=
  if hi : i = 1 then
    if hj : j = 0 then
      eqToHom (by dsimp only [diskOneZeroObj]; rw [ite_eq_left (Or.inl hi)]) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskOneZeroObj]; rw [ite_eq_left (Or.inr hj)])
    else 0
  else 0

/-- The identity disk chain complex `ℤ --id--> ℤ` concentrated in degrees `1` and `0`. -/
abbrev diskOneZeroInt : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X := diskOneZeroObj
  d := diskOneZeroDiff
  shape i j hij := by
    dsimp only [diskOneZeroDiff]
    split_ifs with hi hj
    · exfalso
      apply hij
      simp only [ComplexShape.down_Rel, hi, hj, zero_add]
    · rfl
    · rfl
  d_comp_d' i j k _ _ := by
    dsimp only [diskOneZeroDiff]
    by_cases hi : i = 1
    · rw [dite_eq_left hi]
      by_cases hj : j = 0
      · rw [dite_eq_left hj, dite_eq_right (by omega), comp_zero]
      · rw [dite_eq_right hj, zero_comp]
    · rw [dite_eq_right hi, zero_comp]

/-- `diskOneZeroInt` is bounded, finite, and free in every degree. -/
theorem isBoundedFiniteFree_diskOneZeroInt : IsBoundedFiniteFreeChainComplex diskOneZeroInt where
  isBounded := ⟨0, 1, fun i hi ↦ by
    have hne : ¬ (i = 1 ∨ i = 0) := by rcases hi with h | h <;> omega
    dsimp only [diskOneZeroInt, diskOneZeroObj]
    rw [ite_eq_right hne]
    exact isZero_moduleCat_punit⟩
  free i := by
    by_cases h : i = 1 ∨ i = 0
    · exact free_of_eq (N := ModuleCat.of ℤ ℤ) (ite_eq_left h)
    · exact free_of_eq (N := ModuleCat.of ℤ PUnit.{1}) (ite_eq_right h)
  finite i := by
    by_cases h : i = 1 ∨ i = 0
    · exact finite_of_eq (N := ModuleCat.of ℤ ℤ) (ite_eq_left h)
    · exact finite_of_eq (N := ModuleCat.of ℤ PUnit.{1}) (ite_eq_right h)

/-- Bundled bounded finite-free identity disk complex in degrees `1` and `0`. -/
abbrev diskOneZeroBFF : BoundedFiniteFreeChainComplex.{0, 0} ℤ :=
  ⟨diskOneZeroInt, isBoundedFiniteFree_diskOneZeroInt⟩

/-- Underlying simplicial mapping space `Map(ℤ[0], Disk)` is a Kan complex. -/
theorem kanComplex_singleZero_to_disk :
    (singleZeroBFF.mappingSSet diskOneZeroBFF).KanComplex :=
  singleZeroBFF.kanComplex_mappingSSet diskOneZeroBFF

/-! ### Positive witness: two distinct maps `ℤ[0] ⟶ Disk(ℤ, 1 → 0)` differing by a Moore boundary -/

/-- The zero chain map `ℤ[0] ⟶ Disk(ℤ, 1 → 0)` (degree-zero value `0`). -/
abbrev zeroDiskMap : singleZeroInt ⟶ diskOneZeroInt := 0

/-- The chain map `ℤ[0] ⟶ Disk(ℤ, 1 → 0)` with degree-zero value `1` (identity on `ℤ` at `0`). -/
def oneDiskMap : singleZeroInt ⟶ diskOneZeroInt where
  f i :=
    if hi : i = 0 then
      eqToHom (by dsimp only [singleZeroInt, singleZeroObj]; rw [ite_eq_left hi]) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; rw [ite_eq_left (Or.inr hi)])
    else 0
  comm' i j _ := by
    rw [zero_comp]
    dsimp only [diskOneZeroInt, diskOneZeroDiff]
    by_cases hi : i = 0
    · rw [dite_eq_left hi, dite_eq_right (by omega), comp_zero]
    · rw [dite_eq_right hi, zero_comp]

@[simp]
theorem oneDiskMap_f_zero_one : (oneDiskMap.f 0).hom (1 : ℤ) = (1 : ℤ) := by
  dsimp only [oneDiskMap]
  rw [dite_eq_left rfl]
  rfl

/-- Evaluation at `(1 : ℤ)` in degree `0` distinguishes `oneDiskMap` from `zeroDiskMap`. -/
theorem oneDiskMap_ne_zeroDiskMap : oneDiskMap ≠ zeroDiskMap := by
  intro hEq
  have h0 : oneDiskMap.f 0 = (0 : singleZeroInt.X 0 ⟶ diskOneZeroInt.X 0) :=
    congrArg (fun φ : singleZeroInt ⟶ diskOneZeroInt ↦ φ.f 0) hEq
  have h1 : (oneDiskMap.f 0).hom (1 : ℤ) =
      ((0 : singleZeroInt.X 0 ⟶ diskOneZeroInt.X 0).hom (1 : ℤ)) :=
    ConcreteCategory.congr_hom h0 (1 : ℤ)
  rw [oneDiskMap_f_zero_one] at h1
  change (1 : ℤ) = (0 : ℤ) at h1
  omega

/-- Vertices in `(mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt)_0` corresponding to
`zeroDiskMap` and `oneDiskMap`. -/
abbrev zeroDiskVertex :
    (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).obj (op ⦋0⦌) :=
  (vertexAddEquivHom singleZeroInt diskOneZeroInt).symm zeroDiskMap

abbrev oneDiskVertex :
    (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt).obj (op ⦋0⦌) :=
  (vertexAddEquivHom singleZeroInt diskOneZeroInt).symm oneDiskMap

theorem oneDiskVertex_ne_zeroDiskVertex : oneDiskVertex ≠ zeroDiskVertex := fun h ↦
  oneDiskMap_ne_zeroDiskMap ((vertexAddEquivHom singleZeroInt diskOneZeroInt).symm.injective h)

private def oneDiskHomotopyFun (i j : ℤ) : singleZeroInt.X i ⟶ diskOneZeroInt.X j :=
  if hi : i = 0 then
    if hj : j = 1 then
      eqToHom (by dsimp only [singleZeroInt, singleZeroObj]; rw [ite_eq_left hi]) ≫
        𝟙 (ModuleCat.of ℤ ℤ) ≫
        eqToHom (by dsimp only [diskOneZeroInt, diskOneZeroObj]; rw [ite_eq_left (Or.inl hj)])
    else 0
  else 0

/-- Explicit chain homotopy `Homotopy oneDiskMap zeroDiskMap` lifting degree `0` to degree `1`
along the identity differential of `diskOneZeroInt`. -/
def oneDiskHomotopyZero : Homotopy oneDiskMap zeroDiskMap where
  hom := oneDiskHomotopyFun
  zero i j hij := by
    dsimp only [oneDiskHomotopyFun]
    split_ifs with hi hj
    · exfalso
      apply hij
      simp only [ComplexShape.down_Rel, hi, hj, zero_add]
    · rfl
    · rfl
  comm i := by
    have hd : dNext i oneDiskHomotopyFun = 0 := by
      rw [dNext_eq oneDiskHomotopyFun (show (ComplexShape.down ℤ).Rel i (i - 1) by simp)]
      change (0 : singleZeroInt.X i ⟶ singleZeroInt.X (i - 1)) ≫ _ = 0
      exact zero_comp
    have hp : prevD i oneDiskHomotopyFun =
        oneDiskHomotopyFun i (i + 1) ≫ diskOneZeroInt.d (i + 1) i :=
      prevD_eq oneDiskHomotopyFun (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)
    rw [hd, hp, zero_add]
    change oneDiskMap.f i =
      oneDiskHomotopyFun i (i + 1) ≫ diskOneZeroDiff (i + 1) i + 0
    rw [add_zero]
    by_cases hi : i = 0
    · subst hi
      dsimp only [oneDiskMap, oneDiskHomotopyFun, diskOneZeroDiff]
      simp
    · dsimp only [oneDiskMap, oneDiskHomotopyFun]
      rw [dite_eq_right hi, dite_eq_right hi, zero_comp]

/-- Actual Moore `1`-chain in `(N A_{ℤ[0], Disk})_1` witnessing the boundary between
`oneDiskVertex` and `zeroDiskVertex`. -/
abbrev diskMooreBoundaryWitness :
    (CategoryTheory.Abelian.DoldKan.N.obj
      (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt)).X 1 :=
  mooreBoundaryWitnessOfHomotopy oneDiskHomotopyZero

/-- `oneDiskVertex` and `zeroDiskVertex` are distinct vertices whose difference is the image of
`diskMooreBoundaryWitness` under `mooreBoundaryToVertices` (and `-diskMooreBoundaryWitness` gives
`zeroDiskVertex - oneDiskVertex`). -/
theorem disk_distinct_maps_differ_by_actual_moore_boundary :
    oneDiskVertex ≠ zeroDiskVertex ∧
      (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom diskMooreBoundaryWitness =
        oneDiskVertex - zeroDiskVertex ∧
      (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom (-diskMooreBoundaryWitness) =
        zeroDiskVertex - oneDiskVertex :=
  ⟨oneDiskVertex_ne_zeroDiskVertex,
    mooreBoundaryToVertices_witnessOfHomotopy oneDiskHomotopyZero,
    mooreBoundaryToVertices_neg_witnessOfHomotopy oneDiskHomotopyZero⟩

/-- The negative of the actual nonzero disk map is still nullhomotopic. -/
theorem neg_oneDiskMap_mem_nullHomotopicSubgroup :
    -oneDiskMap ∈ nullHomotopicSubgroup singleZeroInt diskOneZeroInt := by
  have h : oneDiskMap ∈ nullHomotopicSubgroup singleZeroInt diskOneZeroInt :=
    ⟨oneDiskHomotopyZero⟩
  exact (nullHomotopicSubgroup singleZeroInt diskOneZeroInt).neg_mem h

/-! ### Negative control: `D = ℤ[0]`, where the `0` and `1` chain maps do NOT differ by a boundary -/

/-- The zero chain map `ℤ[0] ⟶ ℤ[0]`. -/
abbrev zeroSphereMap : singleZeroInt ⟶ singleZeroInt := 0

/-- The identity chain map `ℤ[0] ⟶ ℤ[0]` (degree-zero value `1`). -/
abbrev oneSphereMap : singleZeroInt ⟶ singleZeroInt := 𝟙 singleZeroInt

theorem oneSphereMap_ne_zeroSphereMap : oneSphereMap ≠ zeroSphereMap := by
  intro hEq
  have h0 : (𝟙 singleZeroInt : singleZeroInt ⟶ singleZeroInt).f 0 = 0 :=
    congrArg (fun φ : singleZeroInt ⟶ singleZeroInt ↦ φ.f 0) hEq
  have h1 : (1 : ℤ) = (0 : ℤ) := ConcreteCategory.congr_hom h0 (1 : ℤ)
  omega

abbrev zeroSphereVertex :
    (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌) :=
  (vertexAddEquivHom singleZeroInt singleZeroInt).symm zeroSphereMap

abbrev oneSphereVertex :
    (mappingSimplicialAbelianGroup singleZeroInt singleZeroInt).obj (op ⦋0⦌) :=
  (vertexAddEquivHom singleZeroInt singleZeroInt).symm oneSphereMap

theorem oneSphereVertex_ne_zeroSphereVertex : oneSphereVertex ≠ zeroSphereVertex := fun h ↦
  oneSphereMap_ne_zeroSphereMap ((vertexAddEquivHom singleZeroInt singleZeroInt).symm.injective h)

/-- `oneSphereMap` and `zeroSphereMap` are not chain homotopic because all differentials of
`singleZeroInt` vanish. -/
theorem not_homotopy_oneSphereMap_zeroSphereMap :
    ¬ Nonempty (Homotopy oneSphereMap zeroSphereMap) := by
  rintro ⟨h⟩
  have hc := h.comm 0
  have hd : dNext (0 : ℤ) h.hom = 0 := by
    rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)]
    change (0 : singleZeroInt.X 0 ⟶ singleZeroInt.X (-1)) ≫ _ = 0
    exact zero_comp
  have hp : prevD (0 : ℤ) h.hom = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.down ℤ).Rel 1 0 by simp)]
    change _ ≫ (0 : singleZeroInt.X 1 ⟶ singleZeroInt.X 0) = 0
    exact comp_zero
  rw [hd, hp, zero_add, zero_add] at hc
  have h1 : (1 : ℤ) = (0 : ℤ) := ConcreteCategory.congr_hom hc (1 : ℤ)
  omega

/-- **Negative control**: in `A_{ℤ[0], ℤ[0]}`, the distinct vertices `oneSphereVertex` and
`zeroSphereVertex` do NOT differ by an element in the image of `mooreBoundaryToVertices`. -/
theorem sphere_distinct_maps_not_moore_boundary :
    oneSphereVertex ≠ zeroSphereVertex ∧
      oneSphereVertex - zeroSphereVertex ∉
        (mooreBoundaryToVertices singleZeroInt singleZeroInt).hom.range ∧
      zeroSphereVertex - oneSphereVertex ∉
        (mooreBoundaryToVertices singleZeroInt singleZeroInt).hom.range := by
  refine ⟨oneSphereVertex_ne_zeroSphereVertex, ?_, ?_⟩
  · intro hMem
    rw [sub_mem_range_mooreBoundaryToVertices_iff_homotopy,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hMem
    exact not_homotopy_oneSphereMap_zeroSphereMap hMem
  · intro hMem
    have hNeg : -(zeroSphereVertex - oneSphereVertex) ∈
        (mooreBoundaryToVertices singleZeroInt singleZeroInt).hom.range :=
      AddSubgroup.neg_mem _ hMem
    rw [neg_sub, sub_mem_range_mooreBoundaryToVertices_iff_homotopy,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hNeg
    exact not_homotopy_oneSphereMap_zeroSphereMap hNeg

/-! ### Pre- and postcomposition transport of vertices and Moore boundaries -/

/-- Multiplication by `k : ℤ` as an endomorphism of `diskOneZeroInt`. -/
abbrev mulDiskMap (k : ℤ) : diskOneZeroInt ⟶ diskOneZeroInt := k • 𝟙 diskOneZeroInt

/-- Multiplication by `k : ℤ` as an endomorphism of `singleZeroInt`. -/
abbrev mulSingleMap (k : ℤ) : singleZeroInt ⟶ singleZeroInt := k • 𝟙 singleZeroInt

/-- Postcomposition by `mulDiskMap k` transports the original vertices `oneDiskVertex` and
`zeroDiskVertex` to `oneDiskMap ≫ mulDiskMap k` (taking `(1 : ℤ)` in degree `0` to `k`) and `0`,
and transports `diskMooreBoundaryWitness` to an actual Moore `1`-chain bounding their difference. -/
theorem postcomp_transports_vertices_and_moore_boundary (k : ℤ) :
    let post := mappingSimplicialPostcomp singleZeroInt (mulDiskMap k)
    let w' := ((CategoryTheory.Abelian.DoldKan.N.map post).f 1).hom diskMooreBoundaryWitness
    vertexAddEquivHom singleZeroInt diskOneZeroInt ((post.app (op ⦋0⦌)).hom oneDiskVertex) =
        oneDiskMap ≫ mulDiskMap k ∧
      ((oneDiskMap ≫ mulDiskMap k).f 0).hom (1 : ℤ) = k ∧
      vertexAddEquivHom singleZeroInt diskOneZeroInt ((post.app (op ⦋0⦌)).hom zeroDiskVertex) = 0 ∧
      (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom w' =
        (post.app (op ⦋0⦌)).hom oneDiskVertex - (post.app (op ⦋0⦌)).hom zeroDiskVertex := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vertexAddEquivHom_postcomp, AddEquiv.apply_symm_apply]
  · change ((mulDiskMap k).f 0).hom ((oneDiskMap.f 0).hom (1 : ℤ)) = k
    rw [oneDiskMap_f_zero_one]
    change (k • (1 : ℤ)) = k
    simp
  · rw [vertexAddEquivHom_postcomp, AddEquiv.apply_symm_apply]
    exact zero_comp
  · have hNat := ConcreteCategory.congr_hom
      (mooreBoundaryToVertices_postcomp singleZeroInt (mulDiskMap k)) diskMooreBoundaryWitness
    change (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom
        (((CategoryTheory.Abelian.DoldKan.N.map
          (mappingSimplicialPostcomp singleZeroInt (mulDiskMap k))).f 1).hom
          diskMooreBoundaryWitness) =
      ((mappingSimplicialPostcomp singleZeroInt (mulDiskMap k)).app (op ⦋0⦌)).hom
        ((mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom diskMooreBoundaryWitness) at hNat
    rw [hNat, mooreBoundaryToVertices_witnessOfHomotopy oneDiskHomotopyZero]
    exact map_sub ((mappingSimplicialPostcomp singleZeroInt (mulDiskMap k)).app (op ⦋0⦌)).hom
      oneDiskVertex zeroDiskVertex

/-- Precomposition by `mulSingleMap k` likewise transports both vertices and the Moore `1`-chain
boundary witness on the nose. -/
theorem precomp_transports_vertices_and_moore_boundary (k : ℤ) :
    let pre := mappingSimplicialPrecomp (mulSingleMap k) diskOneZeroInt
    let w' := ((CategoryTheory.Abelian.DoldKan.N.map pre).f 1).hom diskMooreBoundaryWitness
    vertexAddEquivHom singleZeroInt diskOneZeroInt ((pre.app (op ⦋0⦌)).hom oneDiskVertex) =
        mulSingleMap k ≫ oneDiskMap ∧
      ((mulSingleMap k ≫ oneDiskMap).f 0).hom (1 : ℤ) = k ∧
      vertexAddEquivHom singleZeroInt diskOneZeroInt ((pre.app (op ⦋0⦌)).hom zeroDiskVertex) = 0 ∧
      (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom w' =
        (pre.app (op ⦋0⦌)).hom oneDiskVertex - (pre.app (op ⦋0⦌)).hom zeroDiskVertex := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vertexAddEquivHom_precomp, AddEquiv.apply_symm_apply]
  · change (oneDiskMap.f 0).hom (((mulSingleMap k).f 0).hom (1 : ℤ)) = k
    change (oneDiskMap.f 0).hom (k • (1 : ℤ)) = k
    rw [map_zsmul, oneDiskMap_f_zero_one]
    simp
  · rw [vertexAddEquivHom_precomp, AddEquiv.apply_symm_apply]
    exact comp_zero
  · have hNat := ConcreteCategory.congr_hom
      (mooreBoundaryToVertices_precomp (mulSingleMap k) diskOneZeroInt) diskMooreBoundaryWitness
    change (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom
        (((CategoryTheory.Abelian.DoldKan.N.map
          (mappingSimplicialPrecomp (mulSingleMap k) diskOneZeroInt)).f 1).hom
          diskMooreBoundaryWitness) =
      ((mappingSimplicialPrecomp (mulSingleMap k) diskOneZeroInt).app (op ⦋0⦌)).hom
        ((mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom diskMooreBoundaryWitness) at hNat
    rw [hNat, mooreBoundaryToVertices_witnessOfHomotopy oneDiskHomotopyZero]
    exact map_sub ((mappingSimplicialPrecomp (mulSingleMap k) diskOneZeroInt).app (op ⦋0⦌)).hom
      oneDiskVertex zeroDiskVertex

/-- Cross-module usability check on `mappingSimplicialSet` / `BoundedFiniteFreeChainComplex.mappingSSet`
vertices, `mappingSimplicialSetPostcomp` / `mappingSimplicialSetPrecomp`,
`mappingSimplicialBifunctor`, `negToCochainFunctor`, `vertexToHom` / `homToVertex`, and
`mooreZeroInclusion`. -/
theorem sset_vertices_and_exposed_api_usability (k : ℤ) :
    letI : AddCommGroup ((singleZeroBFF.mappingSSet diskOneZeroBFF) _⦋0⦌) :=
      addCommGroupMappingSimplicialSetObj singleZeroInt diskOneZeroInt (op ⦋0⦌)
    let v₁ : (singleZeroBFF.mappingSSet diskOneZeroBFF) _⦋0⦌ :=
      homToVertex singleZeroInt diskOneZeroInt oneDiskMap
    let v₀ : (singleZeroBFF.mappingSSet diskOneZeroBFF) _⦋0⦌ :=
      homToVertex singleZeroInt diskOneZeroInt zeroDiskMap
    singleZeroBFF.vertexAddEquiv diskOneZeroBFF v₁ = oneDiskMap ∧
      vertexToHom singleZeroInt diskOneZeroInt
          ((mappingSimplicialSetPostcomp singleZeroInt (mulDiskMap k)).app (op ⦋0⦌) v₁) =
        oneDiskMap ≫ mulDiskMap k ∧
      vertexToHom singleZeroInt diskOneZeroInt
          ((mappingSimplicialSetPrecomp (mulSingleMap k) diskOneZeroInt).app (op ⦋0⦌) v₁) =
        mulSingleMap k ≫ oneDiskMap ∧
      v₁ - v₀ =
        (mooreBoundaryToVertices singleZeroInt diskOneZeroInt).hom diskMooreBoundaryWitness ∧
      ((mappingSimplicialBifunctor.obj (op singleZeroInt)).obj diskOneZeroInt) =
        mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt ∧
      negToCochainFunctor.obj singleZeroInt = negToCochain singleZeroInt ∧
      mooreBoundaryToVertices singleZeroInt diskOneZeroInt =
        (CategoryTheory.Abelian.DoldKan.N.obj
            (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt)).d 1 0 ≫
          mooreZeroInclusion (mappingSimplicialAbelianGroup singleZeroInt diskOneZeroInt) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact AddEquiv.apply_symm_apply _ oneDiskMap
  · change vertexAddEquivHom singleZeroInt diskOneZeroInt
      (((mappingSimplicialPostcomp singleZeroInt (mulDiskMap k)).app (op ⦋0⦌)).hom oneDiskVertex) = _
    rw [vertexAddEquivHom_postcomp, AddEquiv.apply_symm_apply]
  · change vertexAddEquivHom singleZeroInt diskOneZeroInt
      (((mappingSimplicialPrecomp (mulSingleMap k) diskOneZeroInt).app (op ⦋0⦌)).hom oneDiskVertex) = _
    rw [vertexAddEquivHom_precomp, AddEquiv.apply_symm_apply]
  · exact (mooreBoundaryToVertices_witnessOfHomotopy oneDiskHomotopyZero).symm

end

end ChainComplexMappingGroupsExample
