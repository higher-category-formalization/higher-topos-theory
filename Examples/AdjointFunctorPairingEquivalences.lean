module

import HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# Examples for HTT Proposition 5.2.6.2 and Remark 5.2.6.4 (`AdjointFunctorPairingEquivalences`)

Concrete positive witnesses, higher-homotopy and contravariance probes, negative controls, and
moving-unit mate computations exercising the exported theorems of
`HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences` (Hub `#3581` / `#4755`,
crediting Keima Akasaka (`@Yonoha`),
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3581#issuecomment-8021943952`):

1. **Covariant Yoneda contravariance on `Δ[1]` and higher homotopy on `spaces.{0}` (`B C₅`):**
   - Applies `printedCovariantYonedaEmbedding_isFullyFaithful` and
     `printedCovariantYonedaRightMappingSpaceMap_geometric` to the non-invertible interval `Δ[1]`,
     verifying contravariant arrow reversal (`Hom_{h(Δ[1]ᵒᵖ)}(1, 0)` is nonempty while
     `Hom_{h(Δ[1]ᵒᵖ)}(0, 1)` is empty).
   - Applies `printedCovariantYonedaEmbedding_isFullyFaithful` and
     `printedCovariantYonedaRightMappingSpaceMap_geometric` to `spaces.{0}` at the point
     `spaces.ofKan onePointSpace.{0}` and the classifying space `B C₅ = spaces.ofKan (KanCat.of X₅)`
     (whose fundamental group `π₁(B C₅) ≅ C₅` is witnessed to contain a non-identity loop in
     `h(X₅)`).
2. **Pairing equivalences and negative control for `isUnit_iff_isIso_unitMappingSpaceMap`:**
   - Applies `rightAdjointPairing_isCategoricalEquivalence`,
     `leftAdjointPairing_isCategoricalEquivalence`, `categoricalEquivalences_rightAdjointPairing`,
     `categoricalEquivalences_leftAdjointPairing`, `rightMappingPairing_isFullyFaithful`, and
     `leftMappingPairing_isFullyFaithful` to `Δ[1]`.
   - Negative control on `Δ[1]`: the natural transformation `η : 𝟙 Δ[1] ⟹ 𝟙 Δ[1] ≫ const 1`
     exists on `Δ[1]`, yet fails `η.IsUnit`, fails the geometric mapping-space isomorphism criterion
     of `AdjunctionUnitTransformation.isUnit_iff_isIso_unitMappingSpaceMap`, and witnesses
     `¬ IsQuasicategoryLeftAdjoint (𝟙 Δ[1]) (const 1)` and failure of `AreHomotopic` via
     `isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram`.
3. **Moving-unit mate square on `N(B C₅)` (`@Yonoha`'s `#3581` witness) and Step 4 comparison:**
   - On `X₅ = nerve (SingleObj (Multiplicative (ZMod 5)))`, with non-identity units `η₀ = 1` and
     `η₁ = 2` and left transformation `α = 2`, the right mate `β` produced by
     `existsRightMateWithPrescribedUnits` has component `1 ∈ ZMod 5` — distinct from both `α = 2`
     and `α⁻¹ = 3` — with shared mixed unit `η₀₁ = 3`, and both routes around the moving-unit mate
     square shift every `h ∈ ZMod 5` by `3`.
   - Invokes `pairedEndpoints_homotopyCategoryNatIso`,
     `exists_adjointFunctorEquivalence_compatible_with_pairings`, and
     `adjointComparisonSection_restrictBirepresentable_homotopyCategory` on `X₅ = N(B C₅)` along
     the non-identity inversion equivalence `g ↦ g⁻¹` on `B C₅`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.AdjointFunctorPairingEquivalences

noncomputable section

private abbrev C₅ := Multiplicative (ZMod 5)
private abbrev BC₅ := SingleObj C₅
private abbrev X₅ : SSet.{0} := nerve BC₅
private abbrev star₅ : BC₅ := SingleObj.star C₅

private def invC₅ (g : star₅ ⟶ star₅) : star₅ ⟶ star₅ := Inv.inv (α := C₅) g

private instance : IsGroupoid BC₅ where
  all_isIso {X Y} f := by
    let g : C₅ := f
    refine ⟨⟨Inv.inv (α := C₅) g, ?_, ?_⟩⟩
    · change g⁻¹ * g = 1; exact inv_mul_cancel g
    · change g * g⁻¹ = 1; exact mul_inv_cancel g

private instance : X₅.KanComplex := kanComplex_nerve_of_isGroupoid BC₅

/-! ### Probe 1: Covariant Yoneda contravariance on `Δ[1]` and `B C₅` in `spaces.{0}` -/

/-- `printedCovariantYonedaEmbedding Δ[1]` is fully faithful, induces geometric equivalences on
right mapping spaces, and reverses direction: `1 ⟶ 0` exists in `h(Δ[1]ᵒᵖ)` while `0 ⟶ 1` does
not. -/
example :
    let v0 : (Δ[1] : SSet.{0}).op _⦋0⦌ :=
      SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)
    let v1 : (Δ[1] : SSet.{0}).op _⦋0⦌ :=
      SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)
    SimplicialMap.IsFullyFaithful (printedCovariantYonedaEmbedding (Δ[1] : SSet.{0})) ∧
      simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (printedCovariantYonedaEmbedding (Δ[1] : SSet.{0}))
          (ULift.up v1) (ULift.up v0)) ∧
      Nonempty (HomotopyCategory.mk v1 ⟶ HomotopyCategory.mk v0) ∧
      IsEmpty (HomotopyCategory.mk v0 ⟶ HomotopyCategory.mk v1) := by
  let v0 : (Δ[1] : SSet.{0}).op _⦋0⦌ := SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)
  let v1 : (Δ[1] : SSet.{0}).op _⦋0⦌ := SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)
  have h10 : Nonempty (HomotopyCategory.mk v1 ⟶ HomotopyCategory.mk v0) := by
    let e : SSet.Edge (X := (Δ[1] : SSet.{0}).op) v1 v0 :=
      SSet.Edge.mk (SSet.opObjEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        (by rw [SSet.op_δ]; apply SSet.opObjEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
        (by rw [SSet.op_δ]; apply SSet.opObjEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)
    exact ⟨SSet.HomotopyCategory.homMk e⟩
  have h01 : IsEmpty (HomotopyCategory.mk v0 ⟶ HomotopyCategory.mk v1) := by
    refine ⟨fun f ↦ ?_⟩
    have hle : ∀ {x y : (Δ[1] : SSet.{0}).op.HomotopyCategory}, (x ⟶ y) →
        (stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv y)) : Fin 2) ≤
          stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.HomotopyCategory.objEquiv x)) := by
      intro x y g
      induction g using SSet.HomotopyCategory.hom_rec with
      | @homMk x' y' e =>
        let σ : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.opObjEquiv e.edge)
        have hsrc : σ.toOrderHom 1 = (stdSimplex.objEquiv (SSet.opObjEquiv x')).toOrderHom 0 := by
          have h := congrArg (fun t ↦ (stdSimplex.objEquiv (SSet.opObjEquiv t)).toOrderHom 0) e.src_eq
          rw [SSet.op_δ] at h
          exact h
        have htgt : σ.toOrderHom 0 = (stdSimplex.objEquiv (SSet.opObjEquiv y')).toOrderHom 0 := by
          have h := congrArg (fun t ↦ (stdSimplex.objEquiv (SSet.opObjEquiv t)).toOrderHom 0) e.tgt_eq
          rw [SSet.op_δ] at h
          exact h
        have hmono : σ.toOrderHom 0 ≤ σ.toOrderHom 1 := σ.toOrderHom.monotone (by decide)
        rw [hsrc, htgt] at hmono
        exact hmono
      | comp _ _ h₁ h₂ => exact le_trans h₂ h₁
    exact absurd (hle f) (by decide)
  exact ⟨printedCovariantYonedaEmbedding_isFullyFaithful (Δ[1] : SSet.{0}),
    printedCovariantYonedaRightMappingSpaceMap_geometric (Δ[1] : SSet.{0}) (ULift.up v1) (ULift.up v0),
    h10, h01⟩

/-- Higher-homotopy probe: `printedCovariantYonedaEmbedding spaces.{0}` is fully faithful and
induces a geometric equivalence on the right mapping space between the point `pt` and the
non-discrete classifying space `B C₅ = spaces.ofKan (KanCat.of X₅)` (whose fundamental group
contains a non-identity loop in `h(X₅)`). -/
example :
    let pt : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}
    let bc5 : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of X₅)
    let x₀ : X₅ _⦋0⦌ := nerveEquiv.symm star₅
    (∃ γ : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₀, γ ≠ 𝟙 _) ∧
      SimplicialMap.IsFullyFaithful (printedCovariantYonedaEmbedding spaces.{0}) ∧
      simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (printedCovariantYonedaEmbedding spaces.{0})
          (ULift.up (SSet.opObjEquiv.symm bc5)) (ULift.up (SSet.opObjEquiv.symm pt))) := by
  let pt : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}
  let bc5 : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of X₅)
  let x₀ : X₅ _⦋0⦌ := nerveEquiv.symm star₅
  have hloop : ∃ γ : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₀, γ ≠ 𝟙 _ := by
    have hsub0 : Subsingleton (X₅ _⦋0⦌) :=
      ⟨fun a b ↦ nerveEquiv.injective (Subsingleton.elim _ _)⟩
    let e : SSet.Edge (X := X₅) x₀ x₀ :=
      SSet.Edge.mk (ComposableArrows.mk₁ (show star₅ ⟶ star₅ from Multiplicative.ofAdd (1 : ZMod 5)))
        (hsub0.elim _ _) (hsub0.elim _ _)
    let evalFun : X₅.HomotopyCategory ⥤ BC₅ :=
      SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj X₅)
        (fun _ ↦ star₅)
        (fun m ↦ (m.edge : ComposableArrows BC₅ 1).map' 0 1)
        (fun x ↦ by
          change (x : ComposableArrows BC₅ 0).map (𝟙 (0 : Fin 1)) = 𝟙 star₅
          exact CategoryTheory.Functor.map_id _ _)
        (fun {x₀ x₁ x₂ e₀₁ e₁₂ e₀₂} h ↦ by
          let z : ComposableArrows BC₅ 2 := h.simplex
          have hd0 : (e₁₂.edge : ComposableArrows BC₅ 1).map' 0 1 = z.map' 1 2 := by
            rw [← h.d₀]; exact congrArg z.map (Subsingleton.elim _ _)
          have hd1 : (e₀₂.edge : ComposableArrows BC₅ 1).map' 0 1 = z.map' 0 2 := by
            rw [← h.d₁]; exact congrArg z.map (Subsingleton.elim _ _)
          have hd2 : (e₀₁.edge : ComposableArrows BC₅ 1).map' 0 1 = z.map' 0 1 := by
            rw [← h.d₂]; exact congrArg z.map (Subsingleton.elim _ _)
          rw [hd2, hd0, hd1]
          exact (z.map'_comp 0 1 2).symm)
    refine ⟨SSet.HomotopyCategory.homMk e, fun heq ↦ ?_⟩
    have h1 := congrArg evalFun.map heq
    have h2 : (show star₅ ⟶ star₅ from Multiplicative.ofAdd (1 : ZMod 5)) = 𝟙 star₅ := h1
    have h3 : (1 : ZMod 5) = 0 := congrArg Multiplicative.toAdd h2
    exact (by decide : (1 : ZMod 5) ≠ 0) h3
  exact ⟨hloop, printedCovariantYonedaEmbedding_isFullyFaithful spaces.{0},
    printedCovariantYonedaRightMappingSpaceMap_geometric spaces.{0}
      (ULift.up (SSet.opObjEquiv.symm bc5)) (ULift.up (SSet.opObjEquiv.symm pt))⟩

/-! ### Probe 2: Actual pairing equivalences on `Δ[1]` and negative control on `isUnit_iff` -/

/-- Both actual pairing functors for `(Δ[1], Δ[1])` are categorical equivalences, and both
unrestricted mapping pairings are fully faithful. -/
example :
    SimplicialMap.IsCategoricalEquivalence (rightAdjointPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
      SSet.categoricalEquivalences (rightAdjointPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
      SimplicialMap.IsCategoricalEquivalence (leftAdjointPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
      SSet.categoricalEquivalences (leftAdjointPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
      SimplicialMap.IsFullyFaithful (rightMappingPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
      SimplicialMap.IsFullyFaithful (leftMappingPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) :=
  ⟨rightAdjointPairing_isCategoricalEquivalence (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}),
    categoricalEquivalences_rightAdjointPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}),
    leftAdjointPairing_isCategoricalEquivalence (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}),
    categoricalEquivalences_leftAdjointPairing (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}),
    rightMappingPairing_isFullyFaithful (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}),
    leftMappingPairing_isFullyFaithful (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})⟩

/-- Negative control: on `Δ[1]`, there is a natural transformation `η : 𝟙 Δ[1] ⟹ 𝟙 Δ[1] ≫ const 1`,
yet `η` is NOT an adjunction unit (the geometric mapping-space comparison at `(1, 0)` maps an empty
space to a nonempty space), `𝟙 Δ[1]` is NOT left adjoint to `const 1`, and the two corresponding
mapping-space diagrams are NOT homotopic. -/
example :
    let f : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := 𝟙 (Δ[1] : SSet.{0})
    let g : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
      SSet.const (stdSimplex.obj₀Equiv.symm 1)
    ∃ η : AdjunctionUnitTransformation f g,
      ¬ η.IsUnit ∧
      ¬ (∀ (x : (Δ[1] : SSet.{0}) _⦋0⦌) (y : (Δ[1] : SSet.{0}) _⦋0⦌),
          IsIso (toSimplicialGeometricHomotopyCategory.map (unitMappingSpaceMap η x y))) ∧
      ¬ IsQuasicategoryLeftAdjoint f g ∧
      ¬ AreHomotopic
          (mappingSpaceDiagram (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}).op ≫ opFunctor.map f)
            (fst (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}).op))
          (mappingSpaceDiagram (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}).op)
            (fst (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}).op ≫ g)) := by
  let f : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := 𝟙 (Δ[1] : SSet.{0})
  let g : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  -- `h : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` given pointwise by `max : Fin 2 × Fin 2 → Fin 2`.
  let h : (Δ[1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
    { app := fun _ ↦ TypeCat.ofHom fun ⟨a, b⟩ ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun i ↦ max ((stdSimplex.objEquiv a).toOrderHom i) ((stdSimplex.objEquiv b).toOrderHom i),
            fun i j hij ↦ max_le_max ((stdSimplex.objEquiv a).toOrderHom.monotone hij)
              ((stdSimplex.objEquiv b).toOrderHom.monotone hij)⟩)
      naturality := fun _ _ _ ↦ by ext ⟨a, b⟩; apply stdSimplex.ext; intro i; rfl }
  let η : AdjunctionUnitTransformation f g :=
    { h := h
      h₀ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        apply stdSimplex.ext; intro i
        change max ((stdSimplex.objEquiv a).toOrderHom i) (0 : Fin 2) =
          (stdSimplex.objEquiv a).toOrderHom i
        exact max_eq_left (Fin.zero_le _)
      h₁ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        apply stdSimplex.ext; intro i
        change max ((stdSimplex.objEquiv a).toOrderHom i) (1 : Fin 2) = (1 : Fin 2)
        exact max_eq_right (Fin.le_last _)
      rel := ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{0}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ }
  have hNotAdj : ¬ IsQuasicategoryLeftAdjoint f g := by
    intro hadj
    obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hadj
    have hIso := hη' (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0)
    -- `rightMappingSpace (op 0) (op 1)` is empty while `rightMappingSpace (op (g 0)) (op 1)` is nonempty.
    let : (Δ[1] : SSet.{0}).op.Quasicategory := quasicategory_op
    have hg0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := by
      simp [g, SSet.const_app]
    have hf1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1 := rfl
    have hNonempty : Nonempty (LeanFormalizations.Quasicategories.rightMappingSpace (X := (Δ[1] : SSet.{0}).op)
        (SSet.opObjEquiv.symm (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) := by
      rw [hg0]
      exact ⟨(rightMappingSpaceVertexEquiv _ _).symm
        (SSet.Edge.id (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1)))⟩
    have hEmpty : IsEmpty (LeanFormalizations.Quasicategories.rightMappingSpace (X := (Δ[1] : SSet.{0}).op)
        (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))
        (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) _⦋0⦌) := by
      rw [hf1]
      refine ⟨fun v ↦ ?_⟩
      let e := rightMappingSpaceVertexEquiv _ _ v
      let σ : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.opObjEquiv e.edge)
      have hsrc : σ.toOrderHom 1 = 0 := by
        have h := congrArg (fun t ↦ (stdSimplex.objEquiv (SSet.opObjEquiv t)).toOrderHom 0) e.src_eq
        rw [SSet.op_δ] at h
        exact h
      have htgt : σ.toOrderHom 0 = 1 := by
        have h := congrArg (fun t ↦ (stdSimplex.objEquiv (SSet.opObjEquiv t)).toOrderHom 0) e.tgt_eq
        rw [SSet.op_δ] at h
        exact h
      have hmono : σ.toOrderHom 0 ≤ σ.toOrderHom 1 := σ.toOrderHom.monotone (by decide)
      rw [hsrc, htgt] at hmono
      exact absurd hmono (by decide)
    -- Between Kan complexes, an isomorphism in `KanHomotopyCategory` has a simplicial homotopy inverse,
    -- which is impossible from a nonempty Kan complex to an empty one.
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (X := (Δ[1] : SSet.{0}).op)
        (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))
        (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (X := (Δ[1] : SSet.{0}).op)
        (SSet.opObjEquiv.symm (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    obtain ⟨gInv, _, _⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan
      (η'.mappingSpaceComparison (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0))).1 hIso
    exact hEmpty.false (gInv.app (op ⦋0⦌) (Classical.choice hNonempty))
  have hNotUnit : ¬ η.IsUnit := fun hη ↦
    hNotAdj ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2 ⟨η, hη⟩)
  exact ⟨η, hNotUnit,
    fun hIso ↦ hNotUnit ((AdjunctionUnitTransformation.isUnit_iff_isIso_unitMappingSpaceMap η).2 hIso),
    hNotAdj,
    fun hHom ↦ hNotAdj
      ((isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram f g).2 hHom)⟩

/-! ### Probe 3: Moving-unit mate square on `N(B C₅)` (`@Yonoha`'s `#3581` witness) and Step 4 -/

private def castC₅ {x y : BC₅} (f : x ⟶ y) : C₅ := f

private theorem step_mul (k : ZMod 5) (u v : C₅) {a b c : Fin 2} (ha : a ≤ b) (hb : b ≤ c) :
    (v * u) * (if a = 0 ∧ c = 1 then Multiplicative.ofAdd k else (1 : C₅)) =
      (v * (if b = 0 ∧ c = 1 then Multiplicative.ofAdd k else (1 : C₅))) *
      (u * (if a = 0 ∧ b = 1 then Multiplicative.ofAdd k else (1 : C₅))) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd ha (by decide)
    | exact absurd hb (by decide)
    | simp [mul_assoc, mul_left_comm, mul_comm]

private def centralHomotopyApp (k : ZMod 5) {n : ℕ} (x : ComposableArrows BC₅ n)
    (s : (Δ[1] : SSet.{0}) _⦋n⦌) : ComposableArrows BC₅ n where
  obj _ := star₅
  map {i j} hij :=
    castC₅ (x.map hij) *
      (if (stdSimplex.objEquiv s).toOrderHom i = 0 ∧ (stdSimplex.objEquiv s).toOrderHom j = 1
        then Multiplicative.ofAdd k else (1 : C₅))
  map_id i := by
    change castC₅ (x.map (𝟙 i)) *
      (if (stdSimplex.objEquiv s).toOrderHom i = 0 ∧ (stdSimplex.objEquiv s).toOrderHom i = 1
        then Multiplicative.ofAdd k else (1 : C₅)) = 1
    rw [CategoryTheory.Functor.map_id]
    have hneq : ¬ ((stdSimplex.objEquiv s).toOrderHom i = 0 ∧
        (stdSimplex.objEquiv s).toOrderHom i = 1) := by
      rintro ⟨h0, h1⟩; rw [h0] at h1; exact (by decide : (0 : Fin 2) ≠ 1) h1
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hneq), mul_one]
    rfl
  map_comp {i j l} hij hjl := by
    have ha : (stdSimplex.objEquiv s).toOrderHom i ≤ (stdSimplex.objEquiv s).toOrderHom j :=
      (stdSimplex.objEquiv s).toOrderHom.monotone hij.le
    have hb : (stdSimplex.objEquiv s).toOrderHom j ≤ (stdSimplex.objEquiv s).toOrderHom l :=
      (stdSimplex.objEquiv s).toOrderHom.monotone hjl.le
    rw [CategoryTheory.Functor.map_comp]
    exact step_mul k (castC₅ (x.map hij)) (castC₅ (x.map hjl)) ha hb

private def centralHomotopy (k : ZMod 5) : SSet.Homotopy (𝟙 X₅) (𝟙 X₅) where
  h :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ centralHomotopyApp k p.1 p.2
      naturality := fun _ _ _ ↦ by
        ext ⟨x, s⟩
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl }
  h₀ := by
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change castC₅ (x.map' i (i + 1)) *
        (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then Multiplicative.ofAdd k else (1 : C₅)) =
      castC₅ (x.map' i (i + 1))
    simp
  h₁ := by
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change castC₅ (x.map' i (i + 1)) *
        (if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then Multiplicative.ofAdd k else (1 : C₅)) =
      castC₅ (x.map' i (i + 1))
    simp
  rel := ((Subcomplex.isInitialBot (X := X₅)).isInitialObj
    (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _

private def unitOfZMod5 (k : ZMod 5) : AdjunctionUnitTransformation (𝟙 X₅) (𝟙 X₅) where
  h := (centralHomotopy k).h
  h₀ := (centralHomotopy k).h₀
  h₁ := (centralHomotopy k).h₁.trans (Category.comp_id _).symm
  rel := ((Subcomplex.isInitialBot (X := X₅)).isInitialObj
    (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_rightMappingSpacePostcompose_X₅ (y : X₅.op _⦋0⦌)
    {u v : X₅.op _⦋0⦌} (m : SSet.Edge u v) :
    let : X₅.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose y m)) := by
  let : X₅.op.Quasicategory := quasicategory_op
  have hsub0 : Subsingleton (X₅ _⦋0⦌) :=
    ⟨fun a b ↦ nerveEquiv.injective (Subsingleton.elim _ _)⟩
  let g : C₅ := (SSet.opObjEquiv m.edge : ComposableArrows BC₅ 1).map' 0 1
  let gInv : star₅ ⟶ star₅ := Inv.inv (α := C₅) g
  let eInv : SSet.Edge v u :=
    SSet.Edge.mk (SSet.opObjEquiv.symm (ComposableArrows.mk₁ gInv))
      (by apply SSet.opObjEquiv.injective; exact hsub0.elim _ _)
      (by apply SSet.opObjEquiv.injective; exact hsub0.elim _ _)
  let sL : X₅ _⦋2⦌ := ComposableArrows.mk₂ gInv (show star₅ ⟶ star₅ from g)
  let sR : X₅ _⦋2⦌ := ComposableArrows.mk₂ (show star₅ ⟶ star₅ from g) gInv
  have hL : SSet.Edge.CompStruct m eInv (SSet.Edge.id u) := by
    refine SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm sL) ?_ ?_ ?_
    · rw [SSet.op_δ]; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ (C := BC₅) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    · rw [SSet.op_δ]; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ (C := BC₅) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    · rw [SSet.op_δ]; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ (C := BC₅) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change g * g⁻¹ = (SSet.opObjEquiv (X₅.op.σ 0 u) : ComposableArrows BC₅ 1).map' 0 1
      rw [mul_inv_cancel g, SSet.op_σ, Equiv.apply_symm_apply]
      exact (CategoryTheory.Functor.map_id (SSet.opObjEquiv u) (0 : Fin 1)).symm
  have hR : SSet.Edge.CompStruct eInv m (SSet.Edge.id v) := by
    refine SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm sR) ?_ ?_ ?_
    · rw [SSet.op_δ]; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ (C := BC₅) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    · rw [SSet.op_δ]; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ (C := BC₅) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
    · rw [SSet.op_δ]; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ComposableArrows.ext₁ (C := BC₅) rfl rfl ?_
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change g⁻¹ * g = (SSet.opObjEquiv (X₅.op.σ 0 v) : ComposableArrows BC₅ 1).map' 0 1
      rw [inv_mul_cancel g, SSet.op_σ, Equiv.apply_symm_apply]
      exact (CategoryTheory.Functor.map_id (SSet.opObjEquiv v) (0 : Fin 1)).symm
  exact ⟨⟨toKanHomotopyCategory.map (rightMappingSpacePostcompose y eInv),
    (rightMappingSpacePostcompose_comp_in_homotopyCategory y hL).trans
      (rightMappingSpacePostcompose_id_in_homotopyCategory y u),
    (rightMappingSpacePostcompose_comp_in_homotopyCategory y hR).trans
      (rightMappingSpacePostcompose_id_in_homotopyCategory y v)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem unitOfZMod5_isUnit (k : ZMod 5) : (unitOfZMod5 k).IsUnit := by
  intro x y
  let : X₅.op.Quasicategory := quasicategory_op
  rw [AdjunctionUnitTransformation.mappingSpaceComparison, Functor.map_comp]
  have : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map (𝟙 X₅))
        (SSet.opObjEquiv.symm y)
        (SSet.opObjEquiv.symm (((𝟙 X₅ : X₅ ⟶ X₅).app (op ⦋0⦌)) x)))) := by
    rw [opFunctor.map_id, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id]
    infer_instance
  have := isIso_rightMappingSpacePostcompose_X₅
    (SSet.opObjEquiv.symm (((𝟙 X₅ : X₅ ⟶ X₅).app (op ⦋0⦌)) y))
    (opEdge ((unitOfZMod5 k).component x))
  exact IsIso.comp_isIso

private def atVertex₅ (n : ℕ) : (Δ[n] : SSet.{0}) ⟶ X₅ ⊗ Δ[n] :=
  lift (SSet.const (nerveEquiv.symm star₅)) (𝟙 _)

private def evaluatedEdge₅ (f : X₅ ⊗ (Δ[1] : SSet.{0}) ⟶ X₅) : ZMod 5 :=
  Multiplicative.toAdd ((SSet.yonedaEquiv (atVertex₅ 1 ≫ f) : ComposableArrows BC₅ 1).map' 0 1)

private theorem evaluatedEdge₅_central (k : ZMod 5) :
    evaluatedEdge₅ (centralHomotopy k).h = k := by
  unfold evaluatedEdge₅ centralHomotopy
  have h1 : (((SSet.const (nerveEquiv.symm star₅) : (Δ[1] : SSet.{0}) ⟶ X₅).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) : ComposableArrows BC₅ 1).map' 0 1 = 𝟙 star₅ := by
    change (X₅.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm star₅)).map' 0 1 = 𝟙 star₅
    exact CategoryTheory.Functor.map_id (nerveEquiv.symm star₅) (0 : Fin 1)
  change Multiplicative.toAdd
    (castC₅
      ((((SSet.const (nerveEquiv.symm star₅) : (Δ[1] : SSet.{0}) ⟶ X₅).app (op ⦋1⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) : ComposableArrows BC₅ 1).map' 0 1) *
      (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then Multiplicative.ofAdd k else (1 : C₅))) = k
  rw [h1]
  change Multiplicative.toAdd ((1 : C₅) * Multiplicative.ofAdd k) = k
  simp

private theorem evaluatesTriangle₅ (U : X₅ ⊗ (Δ[2] : SSet.{0}) ⟶ X₅) :
    evaluatedEdge₅ (X₅ ◁ stdSimplex.δ (0 : Fin 3) ≫ U) +
      evaluatedEdge₅ (X₅ ◁ stdSimplex.δ (2 : Fin 3) ≫ U) =
      evaluatedEdge₅ (X₅ ◁ stdSimplex.δ (1 : Fin 3) ≫ U) := by
  let z : ComposableArrows BC₅ 2 := SSet.yonedaEquiv (atVertex₅ 2 ≫ U)
  have face (i : Fin 3) :
      evaluatedEdge₅ (X₅ ◁ stdSimplex.δ i ≫ U) =
        Multiplicative.toAdd (show C₅ from (X₅.map (SimplexCategory.δ i).op z).map' 0 1) := by
    have hi : atVertex₅ 1 ≫ (X₅ ◁ stdSimplex.δ i) = stdSimplex.δ i ≫ atVertex₅ 2 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [atVertex₅]; exact (SSet.comp_const _ _).symm
      · simp [atVertex₅]
    unfold evaluatedEdge₅
    rw [← Category.assoc, hi, Category.assoc]
    have h : SSet.yonedaEquiv (stdSimplex.δ i ≫ (atVertex₅ 2 ≫ U)) =
        X₅.map (SimplexCategory.δ i).op z :=
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) (atVertex₅ 2 ≫ U)).symm
    exact congrArg (fun f : ComposableArrows BC₅ 1 ↦ Multiplicative.toAdd (show C₅ from f.map' 0 1)) h
  rw [face, face, face]
  have hf0 : (X₅.map (SimplexCategory.δ (0 : Fin 3)).op z).map' 0 1 = z.map' 1 2 :=
    congrArg z.map (Subsingleton.elim _ _)
  have hf1 : (X₅.map (SimplexCategory.δ (1 : Fin 3)).op z).map' 0 1 = z.map' 0 2 :=
    congrArg z.map (Subsingleton.elim _ _)
  have hf2 : (X₅.map (SimplexCategory.δ (2 : Fin 3)).op z).map' 0 1 = z.map' 0 1 :=
    congrArg z.map (Subsingleton.elim _ _)
  rw [hf0, hf1, hf2]
  have hc : (show C₅ from z.map' 1 2) * (show C₅ from z.map' 0 1) =
      (show C₅ from z.map' 0 2) := (z.map'_comp 0 1 2).symm
  have ha := congrArg Multiplicative.toAdd hc
  simpa [toAdd_mul] using ha

/-- **`@Yonoha`'s moving-unit mate witness on `N(B C₅)`** (Hub `#3581#issuecomment-8021943952`):
with `η₀ = 1`, `η₁ = 2`, and `α = 2` in `ZMod 5`, the actual right mate `β` has component `1`
(distinct from both `α = 2` and `α⁻¹ = -2 = 3`), the shared mixed unit `γ` has component `3`, and
both paths around the mate square shift every `h : ZMod 5` by `3`. -/
example :
    ∃ (β : SSet.Homotopy (𝟙 X₅) (𝟙 X₅)) (γ : AdjunctionUnitTransformation (𝟙 X₅) (𝟙 X₅))
      (U V : X₅ ⊗ (Δ[2] : SSet.{0}) ⟶ X₅),
      X₅ ◁ stdSimplex.δ (0 : Fin 3) ≫ U = (centralHomotopy 2).h ∧
      X₅ ◁ stdSimplex.δ (0 : Fin 3) ≫ V = β.h ∧
      X₅ ◁ stdSimplex.δ (1 : Fin 3) ≫ U = γ.h ∧
      X₅ ◁ stdSimplex.δ (1 : Fin 3) ≫ V = γ.h ∧
      evaluatedEdge₅ (centralHomotopy 2).h = 2 ∧
      evaluatedEdge₅ β.h = 1 ∧
      evaluatedEdge₅ γ.h = 3 ∧
      evaluatedEdge₅ β.h ≠ evaluatedEdge₅ (centralHomotopy 2).h ∧
      evaluatedEdge₅ β.h ≠ -evaluatedEdge₅ (centralHomotopy 2).h ∧
      ∀ h : ZMod 5, (h + evaluatedEdge₅ (centralHomotopy 2).h) + 1 = (h + 2) + evaluatedEdge₅ β.h := by
  obtain ⟨β, γ, U, V, hU₂, hU₀, hU₁, hV₂, hV₀, hV₁⟩ :=
    existsRightMateWithPrescribedUnits (centralHomotopy 2) (unitOfZMod5 1) (unitOfZMod5 2)
      (unitOfZMod5_isUnit 2)
  have hU := evaluatesTriangle₅ U
  have hV := evaluatesTriangle₅ V
  rw [hU₀, hU₂, hU₁, Category.comp_id] at hU
  rw [hV₀, hV₂, hV₁, id_whiskerRight, Category.id_comp] at hV
  have hγ : evaluatedEdge₅ γ.h = 3 := by
    change evaluatedEdge₅ (centralHomotopy 2).h + evaluatedEdge₅ (centralHomotopy 1).h =
      evaluatedEdge₅ γ.h at hU
    rw [evaluatedEdge₅_central, evaluatedEdge₅_central] at hU
    exact hU.symm.trans (by decide)
  have hβ : evaluatedEdge₅ β.h = 1 := by
    change evaluatedEdge₅ β.h + evaluatedEdge₅ (centralHomotopy 2).h = evaluatedEdge₅ γ.h at hV
    rw [evaluatedEdge₅_central, hγ] at hV
    exact (eq_sub_of_add_eq hV).trans (by decide)
  refine ⟨β, γ, U, V, by simpa only [Category.comp_id] using hU₀,
    by simpa only [id_whiskerRight, Category.id_comp] using hV₀, hU₁, hV₁,
    evaluatedEdge₅_central 2, hβ, hγ, ?_, ?_, ?_⟩
  · rw [hβ, evaluatedEdge₅_central]; decide
  · rw [hβ, evaluatedEdge₅_central]; decide
  · intro h; rw [hβ, evaluatedEdge₅_central]

private def invFunctorC₅ : BC₅ ⥤ BC₅ where
  obj _ := star₅
  map f := invC₅ f
  map_id _ := inv_one (G := C₅)
  map_comp f g := by
    let a : C₅ := f
    let b : C₅ := g
    change (b * a)⁻¹ = b⁻¹ * a⁻¹
    rw [mul_inv_rev, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Step 4 theorems on `X₅ = N(B C₅)` with the non-identity inversion adjunction `inv ⊣ inv`:
`pairedEndpoints_homotopyCategoryNatIso`,
`exists_adjointFunctorEquivalence_compatible_with_pairings`, and
`adjointComparisonSection_restrictBirepresentable_homotopyCategory`. -/
example :
    let f : X₅ ⟶ X₅ := nerveMap invFunctorC₅
    ∃ (hf : IsQuasicategoryLeftAdjoint f f),
      f ≠ 𝟙 X₅ ∧
      Nonempty
        (SSet.mapHomotopyCategory
           ((SSet.uliftFunctor.{1, 0}).map (opFunctor.map (leftEndpoint X₅ X₅)) ≫
             leftAdjointPairing X₅ X₅) ≅
         SSet.mapHomotopyCategory
           ((SSet.uliftFunctor.{1, 0}).map
               (opFunctor.map (rightEndpoint X₅ X₅) ≫ opFunctorCompOpFunctorIso.hom.app _) ≫
             rightAdjointPairing X₅ X₅)) ∧
      (∃ F : (FunLeft X₅ X₅ : SSet.{0}) ⟶ (FunRight X₅ X₅ : SSet.{0}).op,
        SSet.categoricalEquivalences F ∧
        Nonempty
          (SSet.mapHomotopyCategory (leftAdjointPairing X₅ X₅) ≅
           SSet.mapHomotopyCategory
             ((SSet.uliftFunctor.{1, 0}).map
                 (opFunctor.map F ≫ opFunctorCompOpFunctorIso.hom.app _) ≫
               rightAdjointPairing X₅ X₅))) ∧
      ∀ (s : (FunLeft X₅ X₅ : SSet.{0}) ⟶ Paired X₅ X₅),
        s ≫ leftEndpoint X₅ X₅ = 𝟙 _ →
        let Φ := opFunctor.map (s ≫ rightEndpoint X₅ X₅) ≫ opFunctorCompOpFunctorIso.hom.app _
        Nonempty
          (SSet.mapHomotopyCategory
             ((SSet.uliftFunctor.{1, 0}).map (Φ ≫ composeRightAdjoint hf X₅)) ≅
           SSet.mapHomotopyCategory
             ((SSet.uliftFunctor.{1, 0}).map
               (opFunctor.map (composeLeftAdjoint hf X₅) ≫ Φ))) := by
  let f : X₅ ⟶ X₅ := nerveMap invFunctorC₅
  have hff : f ≫ f = 𝟙 X₅ := by
    have hcomp : invFunctorC₅ ⋙ invFunctorC₅ = 𝟭 BC₅ := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ g ↦ ?_)
      simp [invFunctorC₅, invC₅]
    change nerveFunctor.map (invFunctorC₅.toCatHom) ≫ nerveFunctor.map (invFunctorC₅.toCatHom) =
      nerveFunctor.map (𝟙 (Cat.of BC₅))
    rw [← nerveFunctor.map_comp]
    exact congrArg nerveFunctor.map (Cat.Hom.ext hcomp)
  let η : AdjunctionUnitTransformation f f :=
    { h := (centralHomotopy 0).h
      h₀ := (centralHomotopy 0).h₀
      h₁ := (centralHomotopy 0).h₁.trans hff.symm
      rel := ((Subcomplex.isInitialBot (X := X₅)).isInitialObj
        (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ }
  have hη : η.IsUnit := by
    intro x y
    let : X₅.op.Quasicategory := quasicategory_op
    have hsub0 : Subsingleton (X₅.op _⦋0⦌) :=
      ⟨fun a b ↦ SSet.opObjEquiv.injective (nerveEquiv.injective (Subsingleton.elim _ _))⟩
    have hfix : ∀ v : X₅.op _⦋0⦌, (opFunctor.map f).app (op ⦋0⦌) v = v :=
      fun _ ↦ hsub0.elim _ _
    rw [AdjunctionUnitTransformation.mappingSpaceComparison, Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x)))) := by
      have hIsoRaw : ∀ {A B : SSet.{0}} (e : A ≅ B) (a b : A _⦋0⦌),
          IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b) := by
        intro A B e a b
        have hcongr : ∀ {U V : SSet.{0}} {p q : U ⟶ V} (hpq : p = q) (u v : U _⦋0⦌),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap p u v ≫
              eqToHom (by subst hpq; rfl) =
              LeanFormalizations.Quasicategories.rightMappingSpaceMap q u v := by
          intro U V p q hpq u v; subst hpq; simp
        have h1 := LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp e.hom e.inv a b
        have h1' := hcongr e.hom_inv_id a b
        rw [h1, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id] at h1'
        have h2 := LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp e.inv e.hom
          (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)
        have h2' := hcongr e.inv_hom_id (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)
        rw [h2, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id] at h2'
        have hInvL : LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b ≫
            (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.inv
              (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b) ≫
              eqToHom (by
                have ha : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a := by
                  simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
                have hb : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b) = b := by
                  simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
                rw [ha, hb])) = 𝟙 _ := by
          simpa [Category.assoc] using h1'
        have hInvR : (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.inv
              (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b) ≫
              eqToHom (by
                have ha : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a := by
                  simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
                have hb : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b) = b := by
                  simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
                rw [ha, hb])) ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b = 𝟙 _ := by
          have ha : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a := by
            simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
          have hb : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b) = b := by
            simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
          have hshift : eqToHom (by rw [ha, hb]) ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b =
              LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom
                (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a))
                (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b)) ≫
              eqToHom (by rw [ha, hb]) := by
            generalize e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a' at ha
            generalize e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b) = b' at hb
            subst ha; subst hb; simp
          rw [Category.assoc, hshift, ← Category.assoc]
          simpa [Category.assoc] using h2'
        exact ⟨⟨_, hInvL, hInvR⟩⟩
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))) :=
        hIsoRaw (opFunctor.mapIso ⟨f, f, hff, hff⟩)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) x))
      exact Functor.map_isIso toKanHomotopyCategory _
    have := isIso_rightMappingSpacePostcompose_X₅
      (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) y)) (opEdge (η.component x))
    exact IsIso.comp_isIso
  have hf : IsQuasicategoryLeftAdjoint f f :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f f).2 ⟨η, hη⟩
  have hne : f ≠ 𝟙 X₅ := by
    intro heq
    have h1 := congrArg (fun m : X₅ ⟶ X₅ ↦
      (m.app (op ⦋1⦌) (ComposableArrows.mk₁ (show star₅ ⟶ star₅ from Multiplicative.ofAdd (1 : ZMod 5)))).map' 0 1)
      heq
    change (show C₅ from (Multiplicative.ofAdd (1 : ZMod 5))⁻¹) =
      Multiplicative.ofAdd (1 : ZMod 5) at h1
    have h2 : (-1 : ZMod 5) = 1 := by
      simpa using congrArg Multiplicative.toAdd h1
    exact (by decide : (-1 : ZMod 5) ≠ 1) h2
  exact ⟨hf, hne, pairedEndpoints_homotopyCategoryNatIso X₅ X₅,
    exists_adjointFunctorEquivalence_compatible_with_pairings X₅ X₅,
    fun s hs ↦ adjointComparisonSection_restrictBirepresentable_homotopyCategory hf s hs s hs⟩

end

end HigherToposTheory.Examples.AdjointFunctorPairingEquivalences
