module

import HigherToposTheory.Chapter2.RelativeHomotopyStrictFiber
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Examples: Relative homotopy and the actual strict restriction fiber (HTT §2.3.4)

Regression fixtures and controls for `HigherToposTheory.RelativeHomotopyStrictFiber`
matching the acceptance criteria of Hub #4119:

1. **Positive moving nonempty-boundary witness** (`moving_boundary_relative_iso_in_strictFiber`):
   For `B = Δ[1]`, `A = ∂Δ[1]`, and `C = cofreeEdgeLabels` (the right adjoint to degree-1
   evaluation on `ULift Bool`, as in `NCategoryNoninvariance.lean`), two distinct edges
   `f ≠ g : Δ[1] ⟶ C` agree on `∂Δ[1]` (both labeling every boundary-supported `1`-simplex
   by `false`, differing only on the nondegenerate `1`-simplex `idEdge`). An explicit
   relative homotopy cylinder lifts via `fixedFamilyEquiv` to an invertible edge in the
   actual strict fiber `fixedRestriction (boundary 1).ι w`, witnessing
   `IsHomotopicRelOver (terminal.from C) (boundary 1).ι w (terminal.from Δ[1]) f g` and
   an isomorphism of `fixedPoint` vertices in `HomotopyCategory (fixedRestriction ...)`.

2. **Negative control: ambient functor-space equivalence vs strict fiber**
   (`bc2_ambient_iso_but_not_strictFiber_iso`):
   In `C = nerve BC2` (the nerve of the one-object groupoid with morphism group `ℤ/2ℤ`),
   take `B = Δ[1]`, `A = ∂Δ[1]`, `f` = identity edge, `g` = generator edge.
   An explicit square `H_amb : Δ[1] ⊗ Δ[1] ⟶ nerve BC2` (with endpoint components `id`
   and `generator`) gives an equivalence cylinder (`IsEquivalenceCylinder H_amb`) and hence
   an isomorphism in `HomotopyCategory ((ihom Δ[1]).obj (nerve BC2))`, yet `f` and `g` are
   NOT homotopic relative to `∂Δ[1]` and their `fixedPoint` lifts are NOT isomorphic in
   `HomotopyCategory (fixedRestriction (boundary 1).ι w)`.

3. **Degree-0 negative control: non-invertible edge in `N([1])`**
   (`degree_zero_noninvertible_edge_rejected`):
   In `C = nerve (ULift (Fin 2))` (`N([1])`), for `B = Δ[0]` and `A = ∂Δ[0]`, the two
   vertices `0` and `1` are joined by an actual edge `k : Δ[1] ⟶ fixedRestriction (boundary 0).ι w`
   with `stdSimplex.δ 1 ≫ k = fixedPoint ... f hf` and `stdSimplex.δ 0 ≫ k = fixedPoint ... g hg`,
   yet `k` is not invertible (`¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k)))`),
   `f` and `g` are not homotopic relative to `∂Δ[0]`, and their `fixedPoint` lifts are not
   isomorphic in `HomotopyCategory (fixedRestriction (boundary 0).ι w)`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.RelativeHomotopyStrictFiber
open scoped Simplicial

universe u

namespace RelativeHomotopyStrictFiberExamples

noncomputable section

/-! ### 1. Positive, moving, nonempty-boundary witness (`B = Δ[1]`, `A = ∂Δ[1]`) -/

private abbrev twoLabels : Type u := ULift.{u} Bool

private abbrev cofreeEdgeLabels : SSet.{u} :=
  (evaluationRightAdjoint (Type u) (op ⦋1⦌)).obj twoLabels.{u}

private theorem cofreeEdgeLabels_rlp :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from cofreeEdgeLabels.{u}) := by
  intro A B i hi
  let : Mono i := hi
  constructor
  intro f g _
  let adj := evaluationAdjunctionLeft (Type u) (op ⦋1⦌)
  let labelA := (adj.homEquiv A twoLabels.{u}).symm f
  let labelB : B.obj (op ⦋1⦌) ⟶ twoLabels.{u} :=
    TypeCat.ofHom (Function.extend (i.app (op ⦋1⦌)) labelA (fun _ ↦ ULift.up false))
  refine CommSq.HasLift.mk' ⟨adj.homEquiv B _ labelB, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply (adj.homEquiv A twoLabels.{u}).symm.injective
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  ext x
  exact congrArg ULift.down
    ((injective_of_mono (i.app (op ⦋1⦌))).extend_apply labelA (fun _ ↦ ULift.up false) x)

private theorem cofreeEdgeLabels_quasicategory : cofreeEdgeLabels.{u}.Quasicategory :=
  (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from cofreeEdgeLabels.{u})
    stdSimplex.isTerminalObj₀).2
    ⟨fun _ _ i hi ↦ cofreeEdgeLabels_rlp i (innerHornInclusions_le_monomorphisms i hi)⟩

private def idEdge : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) :=
  stdSimplex.objMk .id

private def isIdEdge (x : (Δ[1] : SSet.{u}).obj (op ⦋1⦌)) : Bool :=
  (x.down.toOrderHom 0 == 0) && (x.down.toOrderHom 1 == 1)

private def isConstOneEdge (y : (Δ[1] : SSet.{u}).obj (op ⦋1⦌)) : Bool :=
  (y.down.toOrderHom 0 == 1) && (y.down.toOrderHom 1 == 1)

private theorem isIdEdge_eq_false_of_mem_boundary (x : (∂Δ[1] : SSet.{u}).obj (op ⦋1⦌)) :
    isIdEdge x.val = false := by
  by_contra h
  have ht : isIdEdge x.val = true := by
    cases hb : isIdEdge x.val
    · exact absurd hb h
    · rfl
  have h01 : x.val.down.toOrderHom 0 = 0 ∧ x.val.down.toOrderHom 1 = 1 := by
    simpa [isIdEdge] using ht
  have heq : x.val = stdSimplex.objMk .id := by
    apply ULift.ext
    apply SimplexCategory.Hom.ext
    ext i
    fin_cases i
    · exact congrArg Fin.val h01.1
    · exact congrArg Fin.val h01.2
  exact stdSimplex.notMem_boundary 1 (heq ▸ x.property)

private def movingF : (Δ[1] : SSet.{u}) ⟶ cofreeEdgeLabels.{u} :=
  (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv (Δ[1] : SSet.{u}) twoLabels.{u}
    (TypeCat.ofHom (fun _ ↦ ULift.up false))

private def movingG : (Δ[1] : SSet.{u}) ⟶ cofreeEdgeLabels.{u} :=
  (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv (Δ[1] : SSet.{u}) twoLabels.{u}
    (TypeCat.ofHom (fun x ↦ ULift.up (isIdEdge x)))

private def movingH : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ cofreeEdgeLabels.{u} :=
  (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) twoLabels.{u}
    (TypeCat.ofHom (fun p ↦ ULift.up (isIdEdge p.1 && isConstOneEdge p.2)))

private theorem movingF_ne_movingG : movingF.{u} ≠ movingG.{u} := by
  intro h
  have h' := ((evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv _ _).injective h
  have hval := congrArg ULift.down (ConcreteCategory.congr_hom h' idEdge)
  exact (by decide : false ≠ true) hval

private theorem moving_boundary_eq :
    (boundary 1).ι ≫ movingF.{u} = (boundary 1).ι ≫ movingG.{u} := by
  dsimp only [movingF, movingG]
  simp only [← (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv_naturality_left]
  apply congrArg ((evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv _ _)
  ext x
  exact (isIdEdge_eq_false_of_mem_boundary x).symm

private theorem ι₀_movingH : ι₀ ≫ movingH.{u} = movingF.{u} := by
  dsimp only [movingH, movingF]
  rw [← (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv_naturality_left]
  apply congrArg ((evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv _ _)
  ext x
  let p := (ι₀ (X := (Δ[1] : SSet.{u}))).app (op ⦋1⦌) x
  have h0 : isConstOneEdge p.2 = false := rfl
  change (isIdEdge p.1 && isConstOneEdge p.2) = false
  rw [h0, Bool.and_false]

private theorem ι₁_movingH : ι₁ ≫ movingH.{u} = movingG.{u} := by
  dsimp only [movingH, movingG]
  rw [← (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv_naturality_left]
  apply congrArg ((evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv _ _)
  ext x
  let p := (ι₁ (X := (Δ[1] : SSet.{u}))).app (op ⦋1⦌) x
  have h1 : isConstOneEdge p.2 = true := rfl
  change (isIdEdge x && isConstOneEdge p.2) = isIdEdge x
  rw [h1, Bool.and_true]

private theorem boundary_movingH :
    ((boundary 1).ι ▷ (Δ[1] : SSet.{u})) ≫ movingH.{u} =
      fst (∂Δ[1] : SSet.{u}) Δ[1] ≫ ((boundary 1).ι ≫ movingF.{u}) := by
  dsimp only [movingH, movingF]
  rw [← (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv_naturality_left,
    ← (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv_naturality_left,
    ← (evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv_naturality_left]
  apply congrArg ((evaluationAdjunctionLeft (Type u) (op ⦋1⦌)).homEquiv _ _)
  ext ⟨x, y⟩
  change (isIdEdge x.val && isConstOneEdge y) = false
  rw [isIdEdge_eq_false_of_mem_boundary x, Bool.false_and]

/-- Positive moving nonempty-boundary witness: `movingF ≠ movingG` agree on `∂Δ[1]` and
lift to isomorphic objects in the actual strict fiber `fixedRestriction (boundary 1).ι w`
via an explicit invertible edge `k : Δ[1] ⟶ fixedRestriction (boundary 1).ι w`. -/
theorem moving_boundary_relative_iso_in_strictFiber :
    let : cofreeEdgeLabels.{u}.Quasicategory := cofreeEdgeLabels_quasicategory
    let w := (boundary 1).ι ≫ movingF.{u}
    let : (fixedRestriction (boundary 1).ι w).Quasicategory :=
      fixedRestriction_quasicategory (boundary 1).ι w
    movingF.{u} ≠ movingG.{u} ∧
      IsHomotopicRelOver (terminal.from cofreeEdgeLabels.{u}) (boundary 1).ι w
        (terminal.from Δ[1]) movingF.{u} movingG.{u} ∧
      Nonempty
        (HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (boundary 1).ι w movingF.{u} rfl)) ≅
          HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (boundary 1).ι w movingG.{u} moving_boundary_eq.symm))) ∧
      ∃ k : (Δ[1] : SSet.{u}) ⟶ fixedRestriction (boundary 1).ι w,
        stdSimplex.δ (1 : Fin 2) ≫ k = fixedPoint (boundary 1).ι w movingF.{u} rfl ∧
        stdSimplex.δ (0 : Fin 2) ≫ k =
          fixedPoint (boundary 1).ι w movingG.{u} moving_boundary_eq.symm ∧
        IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k))) := by
  let : cofreeEdgeLabels.{u}.Quasicategory := cofreeEdgeLabels_quasicategory
  let w := (boundary 1).ι ≫ movingF.{u}
  let : (fixedRestriction (boundary 1).ι w).Quasicategory :=
    fixedRestriction_quasicategory (boundary 1).ι w
  have htracks : ∀ b : (Δ[1] : SSet.{u}) _⦋0⦌,
      Nonempty (Edge.mk' (cylinderEdge movingH.{u} b)).InvStruct := by
    intro b
    have hb : b ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 1 (by omega)]
      trivial
    have hconst : lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) ≫ movingH.{u} =
        SSet.const (movingF.{u}.app (op ⦋0⦌) b) := by
      have hfactor : lift (SSet.const b) (𝟙 (Δ[1] : SSet.{u})) =
          lift (SSet.const (⟨b, hb⟩ : (∂Δ[1] : SSet.{u}) _⦋0⦌)) (𝟙 (Δ[1] : SSet.{u})) ≫
            ((boundary 1).ι ▷ (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]
        · simp
      rw [hfactor, Category.assoc, boundary_movingH, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      rfl
    have hdeg : cylinderEdge movingH.{u} b = cofreeEdgeLabels.{u}.σ 0 (movingF.{u}.app (op ⦋0⦌) b) := by
      rw [cylinderEdge, hconst, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have hinv : IsFiberEquivalence (terminal.from cofreeEdgeLabels.{u})
        (cofreeEdgeLabels.{u}.σ 0 (movingF.{u}.app (op ⦋0⦌) b)) :=
      isFiberEquivalence_σ (terminal.from cofreeEdgeLabels.{u}) _
    rw [isFiberEquivalence_iff_of_isTerminal _ terminalIsTerminal] at hinv
    rwa [hdeg]
  have hrel : IsHomotopicRelOver (terminal.from cofreeEdgeLabels.{u}) (boundary 1).ι w
      (terminal.from Δ[1]) movingF.{u} movingG.{u} :=
    (isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).2
      ⟨movingH.{u}, ι₀_movingH, ι₁_movingH, boundary_movingH, htracks⟩
  have hiso := (isHomotopicRelOver_boundary_iff_fixedRestriction_iso 1 w movingF.{u} movingG.{u}
    rfl moving_boundary_eq.symm).1 hrel
  let k := (fixedFamilyEquiv (boundary 1).ι w Δ[1]).symm ⟨movingH.{u}, boundary_movingH⟩
  have hk : ((fixedFamilyEquiv (boundary 1).ι w Δ[1]) k).val = movingH.{u} :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨movingF_ne_movingG, hrel, hiso, k, ?_, ?_, ?_⟩
  · exact (source_iff (boundary 1).ι w movingF.{u} rfl k).2 (by rw [hk]; exact ι₀_movingH)
  · exact (target_iff (boundary 1).ι w movingG.{u} moving_boundary_eq.symm k).2
      (by rw [hk]; exact ι₁_movingH)
  · apply (edge_iff_tracks (boundary 1).ι w k).2
    rw [hk]
    exact htracks

/-! ### 2. Negative control: ambient equivalence in `E` vs non-equivalence in strict fiber `P` -/

/-- The one-object groupoid `B C₂` with morphism group `ℤ/2ℤ` (represented by `ULift Bool`
under `xor`). -/
private inductive BC2 : Type u where
  | pt : BC2

private instance : Category.{u} BC2.{u} where
  Hom _ _ := ULift.{u} Bool
  id _ := ULift.up false
  comp a b := ULift.up (xor a.down b.down)
  id_comp a := by cases a with | up b => cases b <;> rfl
  comp_id a := by cases a with | up b => cases b <;> rfl
  assoc a b c := by
    cases a with | up x =>
    cases b with | up y =>
    cases c with | up z =>
    cases x <;> cases y <;> cases z <;> rfl

private def bc2Edge (b : Bool) : (Δ[1] : SSet.{u}) ⟶ nerve BC2.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (show BC2.pt ⟶ BC2.pt from ULift.up b) : (nerve BC2.{u}) _⦋1⦌)

private theorem bc2Edge_false_ne_true : bc2Edge.{u} false ≠ bc2Edge.{u} true := by
  intro h
  have h' := SSet.yonedaEquiv.symm.injective h
  have hm := congrArg (fun arr : ComposableArrows BC2.{u} 1 ↦ (arr.map' 0 1).down) h'
  exact (by decide : false ≠ true) hm

private theorem bc2Edge_boundary_eq :
    (boundary 1).ι ≫ bc2Edge.{u} false = (boundary 1).ι ≫ bc2Edge.{u} true := by
  apply boundary.hom_ext
  intro i
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  cases (SSet.yonedaEquiv (stdSimplex.δ i ≫ bc2Edge.{u} false)).obj 0
  cases (SSet.yonedaEquiv (stdSimplex.δ i ≫ bc2Edge.{u} true)).obj 0
  rfl

private def bc2Corner (x y : Fin 2) : Bool :=
  (x == 1) && (y == 1)

private def bc2AmbientSquare : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve BC2.{u} where
  app n := TypeCat.ofHom fun p ↦
    { obj := fun _ ↦ BC2.pt
      map := fun {i j} _ ↦
        ULift.up (xor (bc2Corner (p.1.down.toOrderHom i) (p.2.down.toOrderHom i))
          (bc2Corner (p.1.down.toOrderHom j) (p.2.down.toOrderHom j)))
      map_id := fun i ↦ by
        change ULift.up (xor _ _) = ULift.up false
        cases bc2Corner (p.1.down.toOrderHom i) (p.2.down.toOrderHom i) <;> rfl
      map_comp := fun {i j k} _ _ ↦ by
        change ULift.up (xor _ _) = ULift.up (xor (xor _ _) (xor _ _))
        cases bc2Corner (p.1.down.toOrderHom i) (p.2.down.toOrderHom i) <;>
          cases bc2Corner (p.1.down.toOrderHom j) (p.2.down.toOrderHom j) <;>
          cases bc2Corner (p.1.down.toOrderHom k) (p.2.down.toOrderHom k) <;> rfl }
  naturality _ _ _ := rfl

private theorem yonedaEquiv_bc2Edge (b : Bool) :
    SSet.yonedaEquiv (bc2Edge.{u} b) =
      (ComposableArrows.mk₁ (show BC2.pt ⟶ BC2.pt from ULift.up b) : (nerve BC2.{u}) _⦋1⦌) :=
  Equiv.apply_symm_apply SSet.yonedaEquiv _

private theorem ι₀_bc2AmbientSquare : ι₀ ≫ bc2AmbientSquare.{u} = bc2Edge.{u} false := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_bc2Edge]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

private theorem ι₁_bc2AmbientSquare : ι₁ ≫ bc2AmbientSquare.{u} = bc2Edge.{u} true := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_bc2Edge]
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

private theorem bc2_edge_isIso (e : (nerve BC2.{u}) _⦋1⦌) :
    IsIso (homMk (Edge.mk' e)) := by
  let pt0 : (nerve BC2.{u}) _⦋0⦌ := ComposableArrows.mk₀ BC2.pt
  have hx : (nerve BC2.{u}).δ 1 e = pt0 := by
    apply ComposableArrows.ext₀
    cases ((nerve BC2.{u}).δ 1 e).obj 0
    rfl
  have hy : (nerve BC2.{u}).δ 0 e = pt0 := by
    apply ComposableArrows.ext₀
    cases ((nerve BC2.{u}).δ 0 e).obj 0
    rfl
  let b : Bool := (e.map' 0 1).down
  let f : BC2.pt ⟶ BC2.pt := ULift.up b
  let s : (nerve BC2.{u}) _⦋2⦌ := ComposableArrows.mk₂ f f
  have hδ₂ : (nerve BC2.{u}).δ 2 s = e := by
    refine ComposableArrows.ext₁ (by cases e.left; rfl) (by cases e.right; rfl) ?_
    have hl : e.left = BC2.pt := by cases e.left; rfl
    have hr : e.right = BC2.pt := by cases e.right; rfl
    change ULift.up (e.map' 0 1).down = eqToHom hl.symm ≫ e.hom ≫ eqToHom hr
    simp only [ComposableArrows.hom, ComposableArrows.map']
    cases hl; cases hr
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hδ₀ : (nerve BC2.{u}).δ 0 s = e := by
    refine ComposableArrows.ext₁ (by cases e.left; rfl) (by cases e.right; rfl) ?_
    have hl : e.left = BC2.pt := by cases e.left; rfl
    have hr : e.right = BC2.pt := by cases e.right; rfl
    change ULift.up (e.map' 0 1).down = eqToHom hl.symm ≫ e.hom ≫ eqToHom hr
    simp only [ComposableArrows.hom, ComposableArrows.map']
    cases hl; cases hr
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hδ₁ : (nerve BC2.{u}).δ 1 s = (Edge.id pt0).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change ULift.up (xor b b) = ULift.up false
    cases b <;> rfl
  let edge : (nerve BC2.{u}).Edge pt0 pt0 := Edge.mk e hx hy
  let c : Edge.CompStruct edge edge (Edge.id pt0) :=
    Edge.CompStruct.mk s hδ₂ hδ₀ hδ₁
  have hcomp : homMk edge ≫ homMk edge = 𝟙 (HomotopyCategory.mk pt0) := by
    rw [HomotopyCategory.homMk_comp_homMk c, HomotopyCategory.homMk_id]
  have hiso : IsIso (homMk edge) := ⟨homMk edge, hcomp, hcomp⟩
  apply (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' e)).1
  simpa only [edge, Edge.mk_edge, Edge.mk'_edge] using
    (edge_mem_equivalenceCore_iff_isIso_homMk edge).2 hiso

/-- Negative control separating ambient equivalence from strict-fiber equivalence:
in `nerve BC2`, the identity edge `bc2Edge false` and generator edge `bc2Edge true` agree on
`∂Δ[1]` and ARE isomorphic in `HomotopyCategory ((ihom Δ[1]).obj (nerve BC2))`, yet are NOT
homotopic relative to `∂Δ[1]` and are NOT isomorphic in
`HomotopyCategory (fixedRestriction (boundary 1).ι w)`. -/
theorem bc2_ambient_iso_but_not_strictFiber_iso :
    let w := (boundary 1).ι ≫ bc2Edge.{u} false
    Nonempty
      (HomotopyCategory.mk (SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} false))) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} true)))) ∧
      ¬ IsHomotopicRelOver (terminal.from (nerve BC2.{u})) (boundary 1).ι w
          (terminal.from Δ[1]) (bc2Edge.{u} false) (bc2Edge.{u} true) ∧
      ¬ Nonempty
        (HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (boundary 1).ι w (bc2Edge.{u} false) rfl)) ≅
          HomotopyCategory.mk
            (SSet.yonedaEquiv
              (fixedPoint (boundary 1).ι w (bc2Edge.{u} true) bc2Edge_boundary_eq.symm))) := by
  let w := (boundary 1).ι ≫ bc2Edge.{u} false
  have hCyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder bc2AmbientSquare.{u} :=
    (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff bc2AmbientSquare.{u}).2
      fun t ↦ bc2_edge_isIso (cylinderEdge bc2AmbientSquare.{u} t)
  have hAmbIso : Nonempty
      (HomotopyCategory.mk (SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} false))) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} true)))) := by
    let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve BC2.{u}) :=
      curry bc2AmbientSquare.{u}
    have hsrc : stdSimplex.δ (1 : Fin 2) ≫ k = functionSpaceDiagramPoint (bc2Edge.{u} false) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h1 : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ bc2AmbientSquare.{u} =
          fst (Δ[1] : SSet.{u}) Δ[0] ≫ ι₀ ≫ bc2AmbientSquare.{u} := by
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc, stdSimplex.δ_one_eq_const]
      rw [h1, ι₀_bc2AmbientSquare]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hconst, Category.id_comp] using
        (uncurry_functionSpaceDiagramPoint (bc2Edge.{u} false) Δ[0]).symm
    have htgt : stdSimplex.δ (0 : Fin 2) ≫ k = functionSpaceDiagramPoint (bc2Edge.{u} true) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h0 : ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ bc2AmbientSquare.{u} =
          fst (Δ[1] : SSet.{u}) Δ[0] ≫ ι₁ ≫ bc2AmbientSquare.{u} := by
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc, stdSimplex.δ_zero_eq_const]
      rw [h0, ι₁_bc2AmbientSquare]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hconst, Category.id_comp] using
        (uncurry_functionSpaceDiagramPoint (bc2Edge.{u} true) Δ[0]).symm
    have hs : ((ihom (Δ[1] : SSet.{u})).obj (nerve BC2.{u})).δ 1 (SSet.yonedaEquiv k) =
        SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} false)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc]
    have ht : ((ihom (Δ[1] : SSet.{u})).obj (nerve BC2.{u})).δ 0 (SSet.yonedaEquiv k) =
        SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} true)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, htgt]
    let e : ((ihom (Δ[1] : SSet.{u})).obj (nerve BC2.{u})).Edge
        (SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} false)))
        (SSet.yonedaEquiv (functionSpaceDiagramPoint (bc2Edge.{u} true))) :=
      Edge.mk (SSet.yonedaEquiv k) hs ht
    let : IsIso (homMk e) := by
      apply (edge_mem_equivalenceCore_iff_isIso_homMk e).1
      simpa only [e, Edge.mk_edge, Edge.mk'_edge] using
        (edge_mem_equivalenceCore_iff_isIso_homMk _).2 hCyl
    exact ⟨asIso (homMk e)⟩
  have hNotRel : ¬ IsHomotopicRelOver (terminal.from (nerve BC2.{u})) (boundary 1).ι w
      (terminal.from Δ[1]) (bc2Edge.{u} false) (bc2Edge.{u} true) := by
    intro hrel
    have hrel' : IsHomotopicRelOver (terminal.from (nerve BC2.{u})) (boundary 1).ι w
        (bc2Edge.{u} false ≫ terminal.from (nerve BC2.{u}))
        (bc2Edge.{u} false) (bc2Edge.{u} true) := by
      rwa [terminal.hom_ext (bc2Edge.{u} false ≫ terminal.from _) (terminal.from Δ[1])]
    exact bc2Edge_false_ne_true
      ((isNCategory_one_nerve BC2.{u}).eq_of_isHomotopicRelOver 1 rfl _ _ hrel')
  have hNotStrict : ¬ Nonempty
      (HomotopyCategory.mk
          (SSet.yonedaEquiv (fixedPoint (boundary 1).ι w (bc2Edge.{u} false) rfl)) ≅
        HomotopyCategory.mk
          (SSet.yonedaEquiv
            (fixedPoint (boundary 1).ι w (bc2Edge.{u} true) bc2Edge_boundary_eq.symm))) := by
    intro hiso
    exact hNotRel
      ((isHomotopicRelOver_boundary_iff_fixedRestriction_iso 1 w (bc2Edge.{u} false)
        (bc2Edge.{u} true) rfl bc2Edge_boundary_eq.symm).2 hiso)
  exact ⟨hAmbIso, hNotRel, hNotStrict⟩

/-! ### 3. Degree-0 negative control: non-invertible edge in `N([1])` -/

private def fin2Vertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (ULift.up i) : (nerve (ULift.{u} (Fin 2))) _⦋0⦌)

private def fin2Arrow : (Δ[1] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2)) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁
        (homOfLE (show ULift.up (0 : Fin 2) ≤ ULift.up (1 : Fin 2) by decide)) :
      (nerve (ULift.{u} (Fin 2))) _⦋1⦌)

private theorem fin2Vertex_zero_ne_one : fin2Vertex.{u} 0 ≠ fin2Vertex.{u} 1 := by
  intro h
  have h' := SSet.yonedaEquiv.symm.injective h
  have h0 := congrArg (fun arr : ComposableArrows (ULift.{u} (Fin 2)) 0 ↦ (arr.obj 0).down) h'
  exact (by decide : (0 : Fin 2) ≠ 1) h0

/-- Degree-0 negative control: in `N([1]) = nerve (ULift (Fin 2))`, there is a genuine edge
`k : Δ[1] ⟶ fixedRestriction (boundary 0).ι w` connecting vertex `0` to vertex `1`, yet `k`
is not invertible, `0` and `1` are not homotopic relative to `∂Δ[0]`, and their `fixedPoint`
lifts are not isomorphic in `HomotopyCategory (fixedRestriction (boundary 0).ι w)`. -/
theorem degree_zero_noninvertible_edge_rejected :
    let w := (boundary 0).ι ≫ fin2Vertex.{u} 0
    let : (fixedRestriction (boundary 0).ι w).Quasicategory :=
      fixedRestriction_quasicategory (boundary 0).ι w
    have h01 : (boundary 0).ι ≫ fin2Vertex.{u} 1 = w := boundary.hom_ext₀
    (∃ k : (Δ[1] : SSet.{u}) ⟶ fixedRestriction (boundary 0).ι w,
      stdSimplex.δ (1 : Fin 2) ≫ k = fixedPoint (boundary 0).ι w (fin2Vertex.{u} 0) rfl ∧
      stdSimplex.δ (0 : Fin 2) ≫ k = fixedPoint (boundary 0).ι w (fin2Vertex.{u} 1) h01 ∧
      ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k)))) ∧
      ¬ IsHomotopicRelOver (terminal.from (nerve (ULift.{u} (Fin 2)))) (boundary 0).ι w
          (terminal.from Δ[0]) (fin2Vertex.{u} 0) (fin2Vertex.{u} 1) ∧
      ¬ Nonempty
        (HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (boundary 0).ι w (fin2Vertex.{u} 0) rfl)) ≅
          HomotopyCategory.mk
            (SSet.yonedaEquiv (fixedPoint (boundary 0).ι w (fin2Vertex.{u} 1) h01))) := by
  let w := (boundary 0).ι ≫ fin2Vertex.{u} 0
  let : (fixedRestriction (boundary 0).ι w).Quasicategory :=
    fixedRestriction_quasicategory (boundary 0).ι w
  have h01 : (boundary 0).ι ≫ fin2Vertex.{u} 1 = w := boundary.hom_ext₀
  have hNotRel : ¬ IsHomotopicRelOver (terminal.from (nerve (ULift.{u} (Fin 2))))
      (boundary 0).ι w (terminal.from Δ[0]) (fin2Vertex.{u} 0) (fin2Vertex.{u} 1) := by
    intro hrel
    have hrel' : IsHomotopicRelOver (terminal.from (nerve (ULift.{u} (Fin 2))))
        (boundary 0).ι w (fin2Vertex.{u} 0 ≫ terminal.from _)
        (fin2Vertex.{u} 0) (fin2Vertex.{u} 1) := by
      rwa [terminal.hom_ext (fin2Vertex.{u} 0 ≫ terminal.from _) (terminal.from Δ[0])]
    exact fin2Vertex_zero_ne_one
      ((isNCategory_zero_nerve (ULift.{u} (Fin 2))).eq_of_isHomotopicRelOver 0 rfl _ _ hrel')
  have hNotStrict : ¬ Nonempty
      (HomotopyCategory.mk
          (SSet.yonedaEquiv (fixedPoint (boundary 0).ι w (fin2Vertex.{u} 0) rfl)) ≅
        HomotopyCategory.mk
          (SSet.yonedaEquiv (fixedPoint (boundary 0).ι w (fin2Vertex.{u} 1) h01))) := by
    intro hiso
    exact hNotRel
      ((isHomotopicRelOver_boundary_iff_fixedRestriction_iso 0 w (fin2Vertex.{u} 0)
        (fin2Vertex.{u} 1) rfl h01).2 hiso)
  let H : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⟶ nerve (ULift.{u} (Fin 2)) :=
    snd (Δ[0] : SSet.{u}) Δ[1] ≫ fin2Arrow.{u}
  have hHw : ((boundary 0).ι ▷ (Δ[1] : SSet.{u})) ≫ H =
      fst (∂Δ[0] : SSet.{u}) Δ[1] ≫ w :=
    boundary_zero_tensor_hom_ext _ _
  let k : (Δ[1] : SSet.{u}) ⟶ fixedRestriction (boundary 0).ι w :=
    (fixedFamilyEquiv (boundary 0).ι w Δ[1]).symm ⟨H, hHw⟩
  have hk : ((fixedFamilyEquiv (boundary 0).ι w Δ[1]) k).val = H :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hsrcH : ι₀ ≫ H = fin2Vertex.{u} 0 := by
    dsimp only [H]
    rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp,
      show SSet.yonedaEquiv fin2Arrow.{u} = _ from Equiv.apply_symm_apply SSet.yonedaEquiv _,
      show SSet.yonedaEquiv (fin2Vertex.{u} 0) = _ from Equiv.apply_symm_apply SSet.yonedaEquiv _]
    apply ComposableArrows.ext₀
    rfl
  have htgtH : ι₁ ≫ H = fin2Vertex.{u} 1 := by
    dsimp only [H]
    rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp,
      show SSet.yonedaEquiv fin2Arrow.{u} = _ from Equiv.apply_symm_apply SSet.yonedaEquiv _,
      show SSet.yonedaEquiv (fin2Vertex.{u} 1) = _ from Equiv.apply_symm_apply SSet.yonedaEquiv _]
    apply ComposableArrows.ext₀
    rfl
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ k = fixedPoint (boundary 0).ι w (fin2Vertex.{u} 0) rfl :=
    (source_iff (boundary 0).ι w (fin2Vertex.{u} 0) rfl k).2 (by rw [hk]; exact hsrcH)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ k = fixedPoint (boundary 0).ι w (fin2Vertex.{u} 1) h01 :=
    (target_iff (boundary 0).ι w (fin2Vertex.{u} 1) h01 k).2 (by rw [hk]; exact htgtH)
  have hNotIso : ¬ IsIso (homMk (Edge.mk' (SSet.yonedaEquiv k))) := by
    intro hiso
    have htracks := (edge_iff_tracks (boundary 0).ι w k).1 hiso
    rw [hk] at htracks
    exact hNotRel
      ((isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).2
        ⟨H, hsrcH, htgtH, hHw, htracks⟩)
  exact ⟨⟨k, hsrc, htgt, hNotIso⟩, hNotRel, hNotStrict⟩

end

end RelativeHomotopyStrictFiberExamples
