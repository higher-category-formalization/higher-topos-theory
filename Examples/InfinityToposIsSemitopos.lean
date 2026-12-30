module

import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import Mathlib.Order.CompleteLattice.Basic

/-!
# Examples and negative contrast for HTT Remark 6.2.3.2 (every ∞-topos is a semitopos)

1. **Positive witness 1 (`spaces.{0}`)**:
   - `spaces.{0}` is a semitopos (`isSemitopos_spaces.{0}`), unpacking all three clauses of
     `IsSemitopos` (presentability, universal small colimits, effectiveness of Čech nerves).
   - Non-degeneracy: `spaces.ofKan (discreteKan Bool) ≠ spaces.ofKan (discreteKan PUnit)` and the
     explicit collapse edge `Bool → PUnit` in `spaces.{0}` admits a Čech nerve
     (`exists_isCechNerveOf_spaces`) whose underlying groupoid is effective
     (`IsSemitopos.isEffectiveGroupoid_of_isCechNerve`).
2. **Positive witness 2 (presheaves on `Δ[1]`)**:
   - Both `PresheafAmbient.presheaves.{0, 1} (Δ[1] : SSet.{0})` and
     `printedPresheaves (Δ[1] : SSet.{0})` are semitopoi (`isSemitopos_presheaves`,
     `isSemitopos_printedPresheaves`).
   - Non-degeneracy: the two Yoneda representables `y(0)` and `y(1)` in
     `printedPresheaves (Δ[1] : SSet.{0})` are distinct (and non-isomorphic in the homotopy
     category, by full faithfulness of `printedYonedaEmbedding`).
3. **Positive witness 3 (categorical equivalence invariance)**:
   - `IsSemitopos.{0, 1} (PresheafAmbient.presheaves.{0, 1} (Δ[1] : SSet.{0})) ↔
      IsSemitopos.{0, 1} (printedPresheaves (Δ[1] : SSet.{0}))` via
     `isSemitopos_iff_of_categoricalEquivalences`.
4. **Negative contrast (`Y = nerve (ULift.{1} DiamondLattice)`)**:
   - The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}` gives a presentable
     ∞-category (`IsPresentableQuasicategory.{0, 1} Y`) admitting all finite limits
     (`AdmitsFiniteColimits Y.op`), yet universal small colimits fail
     (`c ∧ (a ∨ b) = c ≠ ⊥ = (c ∧ a) ∨ (c ∧ b)`).
   - Consequently `¬ IsSemitopos.{0, 1} Y` and, by HTT Remark 6.2.3.2
     (`isSemitopos_of_isInfinityTopos`), `¬ IsInfinityTopos.{0, 1} Y`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.InfinityToposIsSemitopos
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Positive witness 1: `spaces.{0}` with non-trivial collapse edge & effective Čech nerve -/

example :
    IsSemitopos.{0, 1} spaces.{0} ∧
    IsPresentableQuasicategory.{0, 1} spaces.{0} ∧
    HasSmallUniversalColimits.{1, 0} spaces.{0} ∧
    spaces.ofKan (discreteKan Bool) ≠ spaces.ofKan (discreteKan PUnit) ∧
    ∃ (e : SSet.Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan (discreteKan PUnit)))
      (V : AugmentedSimplicialObjectIn spaces.{0}),
      IsCechNerveOf V e ∧ IsEffectiveGroupoid V.forget := by
  have hSemi : IsSemitopos.{0, 1} spaces.{0} := isSemitopos_spaces.{0}
  have hNe : spaces.ofKan (discreteKan Bool) ≠ spaces.ofKan (discreteKan PUnit) := by
    intro h
    have hKan : discreteKan Bool = discreteKan PUnit := by
      have h1 := congrArg spaces.vertexEquiv h
      rwa [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at h1
    have h0 : ((discreteKan Bool).1 _⦋0⦌) = ((discreteKan PUnit).1 _⦋0⦌) :=
      congrArg (fun K : KanCat.{0} ↦ K.1 _⦋0⦌) hKan
    have hEquiv : Bool ≃ PUnit := Equiv.cast h0
    exact (by decide : true ≠ false) (hEquiv.injective (Subsingleton.elim _ _))
  let collapseEdge : SSet.Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan (discreteKan PUnit)) :=
    { edge := discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit)))
      src_eq := by
        let f : (nerve (Type 0)) _⦋1⦌ :=
          ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))
        have hNat := ConcreteCategory.congr_hom
          (discreteSpaces.{0}.naturality (SimplexCategory.δ (1 : Fin 2)).op) f
        have hSrc : (nerve (Type 0)).map (SimplexCategory.δ (1 : Fin 2)).op f =
            nerveEquiv.symm Bool :=
          ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        exact hNat.symm.trans ((congrArg (discreteSpaces.{0}.app (op ⦋0⦌)) hSrc).trans
          (discreteSpaces_vertex Bool))
      tgt_eq := by
        let f : (nerve (Type 0)) _⦋1⦌ :=
          ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))
        have hNat := ConcreteCategory.congr_hom
          (discreteSpaces.{0}.naturality (SimplexCategory.δ (0 : Fin 2)).op) f
        have hTgt : (nerve (Type 0)).map (SimplexCategory.δ (0 : Fin 2)).op f =
            nerveEquiv.symm PUnit :=
          ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        exact hNat.symm.trans ((congrArg (discreteSpaces.{0}.app (op ⦋0⦌)) hTgt).trans
          (discreteSpaces_vertex PUnit)) }
  obtain ⟨V, hV⟩ := exists_isCechNerveOf_spaces collapseEdge
  exact ⟨hSemi, hSemi.isPresentable, hSemi.hasSmallUniversalColimits, hNe,
    ⟨collapseEdge, V, hV, hSemi.isEffectiveGroupoid_of_isCechNerve hV⟩⟩

/-! ### Positive witness 2: Presheaves on `Δ[1]` with distinct non-isomorphic representables -/

example :
    IsSemitopos.{0, 1} (PresheafAmbient.presheaves.{0, 1} (Δ[1] : SSet.{0})) ∧
    IsSemitopos.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) ∧
    let y := printedYonedaEmbedding (Δ[1] : SSet.{0})
    let v0 : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) _⦋0⦌ :=
      ULift.up (stdSimplex.obj₀Equiv.symm 0)
    let v1 : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) _⦋0⦌ :=
      ULift.up (stdSimplex.obj₀Equiv.symm 1)
    y.app (op ⦋0⦌) v0 ≠ y.app (op ⦋0⦌) v1 ∧
    IsEmpty (SSet.HomotopyCategory.mk (y.app (op ⦋0⦌) v0) ≅
      SSet.HomotopyCategory.mk (y.app (op ⦋0⦌) v1)) := by
  refine ⟨isSemitopos_presheaves.{0, 1} (Δ[1] : SSet.{0}),
    isSemitopos_printedPresheaves.{0} (Δ[1] : SSet.{0}), ?_⟩
  intro y v0 v1
  have hNoIso : IsEmpty (SSet.HomotopyCategory.mk (y.app (op ⦋0⦌) v0) ≅
      SSet.HomotopyCategory.mk (y.app (op ⦋0⦌) v1)) := by
    refine ⟨fun iso ↦ ?_⟩
    have hFF : SimplicialMap.IsFullyFaithful y :=
      printedYonedaEmbedding_isFullyFaithful (A := (Δ[1] : SSet.{0}))
    obtain ⟨ffOrd⟩ := hFF.ordinary
    have hBack : SSet.HomotopyCategory.mk v1 ⟶ SSet.HomotopyCategory.mk v0 :=
      ffOrd.preimage iso.inv
    have : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    obtain ⟨e, _⟩ := SliceClassification.exists_homMk_eq hBack
    have h0 : (stdSimplex.objEquiv e.edge.down).toOrderHom 0 = 1 := by
      have hsrc := congrArg (fun z : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) _⦋0⦌ ↦
        (stdSimplex.objEquiv z.down).toOrderHom 0) e.src_eq
      exact hsrc
    have h1 : (stdSimplex.objEquiv e.edge.down).toOrderHom 1 = 0 := by
      have htgt := congrArg (fun z : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) _⦋0⦌ ↦
        (stdSimplex.objEquiv z.down).toOrderHom 0) e.tgt_eq
      exact htgt
    have hMono := (stdSimplex.objEquiv e.edge.down).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [h0, h1] at hMono
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) hMono
  exact ⟨fun hEq ↦ hNoIso.false (eqToIso (congrArg SSet.HomotopyCategory.mk hEq)), hNoIso⟩

/-! ### Positive witness 3: Categorical equivalence invariance of `IsSemitopos` -/

example :
    IsSemitopos.{0, 1} (PresheafAmbient.presheaves.{0, 1} (Δ[1] : SSet.{0})) ↔
      IsSemitopos.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) :=
  isSemitopos_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso
      (uliftFunctorSelfIso.{1} (printedPresheaves (Δ[1] : SSet.{0}))).hom)

/-! ### Negative contrast: 5-element diamond lattice `M₃` (presentable + finite limits, NOT a semitopos) -/

private theorem admitsSmallColimits_nerve_completeLattice_semitopos (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private def nervePosetOpIso_semitopos (P : Type 1) [PartialOrder P] :
    (nerve P).op ≅ nerve Pᵒᵈ :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun x ↦
          { obj := fun i ↦ OrderDual.toDual (x.obj i.rev)
            map := fun {i j} h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun x ↦
          { obj := fun i ↦ OrderDual.ofDual (x.obj i.rev)
            map := fun {i j} h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        left_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} f ↦ by
      ext x i
      change OrderDual.toDual (x.obj ((f.unop.toOrderHom i.rev.rev).rev)) =
        OrderDual.toDual (x.obj (f.unop.toOrderHom i).rev)
      rw [Fin.rev_rev])

private theorem admitsFiniteColimits_op_nerve_completeLattice_semitopos (P : Type 1)
    [CompleteLattice P] : AdmitsFiniteColimits (nerve P).op := by
  let : (nerve P).op.Quasicategory := quasicategory_op
  have hCol : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve Pᵒᵈ) :=
    admitsSmallColimits_nerve_completeLattice_semitopos Pᵒᵈ
  have hColOp : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P).op :=
    admitsSmallColimits_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (nervePosetOpIso_semitopos P).inv) hCol
  intro K hKf d
  have : FunctorToTypes.Small.{0} K := fun _ ↦ inferInstance
  exact hColOp d

private theorem isPresentable_nerve_finiteCompleteLattice_semitopos (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice_semitopos (ULift.{1} P)⟩

private inductive DiamondLatticeM3 : Type 0 where
  | bot
  | a
  | b
  | c
  | top

private instance : Finite DiamondLatticeM3 :=
  Finite.of_equiv (Fin 5)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .bot
        | ⟨1, _⟩ => .a
        | ⟨2, _⟩ => .b
        | ⟨3, _⟩ => .c
        | ⟨4, _⟩ => .top
      invFun := fun x ↦ match x with
        | .bot => 0
        | .a => 1
        | .b => 2
        | .c => 3
        | .top => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private def DiamondLatticeM3.le (x y : DiamondLatticeM3) : Prop :=
  x = .bot ∨ y = .top ∨ x = y

private instance : PartialOrder DiamondLatticeM3 where
  le := DiamondLatticeM3.le
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl
      · cases h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl
    · rcases hyx with rfl | h | rfl <;> [rfl; cases h; rfl]
    · rcases hyx with h | rfl | rfl <;> [cases h; rfl; rfl]
    · rfl

open Classical in
private instance : CompleteLattice DiamondLatticeM3 where
  sup x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> simp [LE.le, DiamondLatticeM3.le]
  le_sup_right x y := by cases x <;> cases y <;> simp [LE.le, DiamondLatticeM3.le]
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
  inf x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> simp [LE.le, DiamondLatticeM3.le]
  inf_le_right x y := by cases x <;> cases y <;> simp [LE.le, DiamondLatticeM3.le]
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
  top := .top
  le_top _ := Or.inr (Or.inl rfl)
  bot := .bot
  bot_le _ := Or.inl rfl
  sSup s :=
    if .top ∈ s then .top
    else if (.a ∈ s ∧ .b ∈ s) ∨ (.a ∈ s ∧ .c ∈ s) ∨ (.b ∈ s ∧ .c ∈ s) then .top
    else if .a ∈ s then .a
    else if .b ∈ s then .b
    else if .c ∈ s then .c
    else .bot
  isLUB_sSup s := by
    constructor
    · intro x hx
      cases x <;> split_ifs <;> simp_all [LE.le, DiamondLatticeM3.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hza := hz ha; have hzb := hz hb
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
        · have hza := hz ha; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
        · have hzb := hz hb; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inl rfl
  sInf s :=
    if .bot ∈ s then .bot
    else if (.a ∈ s ∧ .b ∈ s) ∨ (.a ∈ s ∧ .c ∈ s) ∨ (.b ∈ s ∧ .c ∈ s) then .bot
    else if .a ∈ s then .a
    else if .b ∈ s then .b
    else if .c ∈ s then .c
    else .top
  isGLB_sInf s := by
    constructor
    · intro x hx
      cases x <;> split_ifs <;> simp_all [LE.le, DiamondLatticeM3.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hza := hz ha; have hzb := hz hb
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
        · have hza := hz ha; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
        · have hzb := hz hb; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inr (Or.inl rfl)

/-- **Negative contrast for HTT Remark 6.2.3.2.**
The 5-element non-distributive diamond lattice `M₃` yields a presentable ∞-category
`Y = nerve (ULift.{1} DiamondLatticeM3)` admitting all finite limits, yet universal small colimits
fail (`c ∧ (a ∨ b) = c ≠ ⊥ = (c ∧ a) ∨ (c ∧ b)`). Thus `Y` is neither a semitopos nor an ∞-topos. -/
example :
    let Y : SSet.{1} := nerve (ULift.{1} DiamondLatticeM3)
    IsPresentableQuasicategory.{0, 1} Y ∧
    AdmitsFiniteColimits Y.op ∧
    ¬ HasSmallUniversalColimits.{1, 0} Y ∧
    ¬ IsSemitopos.{0, 1} Y ∧
    ¬ IsInfinityTopos.{0, 1} Y := by
  intro Y
  have hPres : IsPresentableQuasicategory.{0, 1} Y :=
    isPresentable_nerve_finiteCompleteLattice_semitopos DiamondLatticeM3
  have hFinLim : AdmitsFiniteColimits Y.op :=
    admitsFiniteColimits_op_nerve_completeLattice_semitopos (ULift.{1} DiamondLatticeM3)
  have hNotUniv : ¬ HasSmallUniversalColimits.{1, 0} Y := by
    intro hUniv
    let K : SSet.{1} := nerve (Discrete (ULift.{1} Bool))
    have : FunctorToTypes.Small.{0} K := fun _ ↦ by
      apply small_of_injective (f := fun x : K.obj _ ↦ fun i ↦ (x.obj i).as.down)
      intro x y h
      exact ComposableArrows.ext (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hp : IsCartesianFibration (arrowEndpoint Y 1) :=
      isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hFinLim
    have hColim : ∀ (J : SSet.{1}) [FunctorToTypes.Small.{0} J] (d : J ⟶ Y),
        ∃ c, IsInfinityColimit d c := fun J _ d ↦ by
      obtain ⟨q, hqBase, hqCol⟩ := hPres.2 d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hqCol
    have hCrit5 := ((hasSmallUniversalColimits_tfae hp hColim).out 1 5).1 hUniv
    let dTop : K ⟶ Y := nerveMap
      { obj := fun x ↦ ULift.up (if x.as.down then DiamondLatticeM3.b else DiamondLatticeM3.a)
        map := fun {x y} h ↦ by
          have : x = y := Discrete.ext (Discrete.eq_of_hom h)
          subst this; exact 𝟙 _ }
    let qTop : simplicialRightCone K ⟶ Y :=
      (nervePosetJoinHomEquiv K Δ[0] (ULift.{1} DiamondLatticeM3)).symm
        ⟨(dTop, SSet.const (nerveEquiv.symm (ULift.up DiamondLatticeM3.top))),
          fun _ _ ↦ Or.inr (Or.inl rfl)⟩
    let cElem : ULift.{1} DiamondLatticeM3 := ULift.up DiamondLatticeM3.c
    let Hval : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K) _⦋0⦌ → ULift.{1} DiamondLatticeM3 :=
      fun p ↦ if stdSimplex.obj₀Equiv p.1 = 0 then posetNerveEval qTop p.2 ⊓ cElem
        else posetNerveEval qTop p.2
    have hδ1 : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (1 : Fin 2)).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext t; fin_cases t; rfl
    have hδ0 : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (0 : Fin 2)).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext t; fin_cases t; rfl
    have hMap0 {Z : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ Z) :
        Z.δ (1 : Fin 2) (SSet.yonedaEquiv f) =
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) hδ1)
    have hMap1 {Z : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ Z) :
        Z.δ (0 : Fin 2) (SSet.yonedaEquiv f) =
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) hδ0)
    let H : (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K ⟶ Y :=
      (nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K) (ULift.{1} DiamondLatticeM3)).symm
        ⟨Hval, fun e ↦ by
          let eM : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K :=
            SSet.yonedaEquiv.symm e
          let e₁ : (Δ[1] : SSet.{1}) ⟶ Δ[1] := eM ≫ fst (Δ[1] : SSet.{1}) (simplicialRightCone K)
          let e₂ : (Δ[1] : SSet.{1}) ⟶ simplicialRightCone K :=
            eM ≫ snd (Δ[1] : SSet.{1}) (simplicialRightCone K)
          have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 ≤
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 :=
            (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom.monotone (by decide)
          have h2 : posetNerveEval qTop (e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
              posetNerveEval qTop (e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
            have h := (nervePosetHomEquiv (simplicialRightCone K) (ULift.{1} DiamondLatticeM3) qTop).2
              (SSet.yonedaEquiv e₂)
            rwa [hMap0 e₂, hMap1 e₂] at h
          have he0 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (1 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
            have := hMap0 eM
            rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have he1 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (0 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
            have := hMap1 eM
            rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have hf0 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 :=
            (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (hMap0 e₁)).symm
          have hf1 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 :=
            (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (hMap1 e₁)).symm
          rw [he0, he1]
          dsimp only [Hval]
          rw [hf0, hf1]
          generalize (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 = i0 at h1 ⊢
          generalize (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 = i1 at h1 ⊢
          fin_cases i0 <;> fin_cases i1
          · exact inf_le_inf_right cElem h2
          · exact inf_le_left.trans h2
          · exact absurd h1 (by decide)
          · exact h2⟩
    have hHeval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval H (stdSimplex.obj₀Equiv.symm i, w) =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      change (nervePosetHomEquiv _ _ H).1 (stdSimplex.obj₀Equiv.symm i, w) = _
      rw [Equiv.apply_symm_apply]
      dsimp only [Hval]
      rw [Equiv.apply_symm_apply]
    let α : simplicialRightCone K ⟶ (ihom Δ[1]).obj Y := curry H
    have hαEval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval (α ≫ arrowEndpoint Y i) w =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      have hEv : α ≫ arrowEndpoint Y i =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H := by
        have h1 : α ≫ leftCylinderEndpoint i ((ihom (Δ[1] : SSet.{1})).obj Y) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
              ((Δ[1] : SSet.{1}) ◁ α) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [leftCylinderEndpoint, SSet.comp_const]
          · simp [leftCylinderEndpoint]
        calc α ≫ arrowEndpoint Y i
            = (α ≫ leftCylinderEndpoint i _) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y :=
              (Category.assoc _ _ _).symm
          _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
                (((Δ[1] : SSet.{1}) ◁ α) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y) := by
              rw [h1, Category.assoc]
          _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H := by
              rw [← uncurry_eq, uncurry_curry]
      rw [hEv]
      exact hHeval i w
    have hα1 : α ≫ arrowEndpoint Y 1 = qTop := by
      apply nerve_poset_hom_ext; intro w
      apply nerveEquiv.injective
      exact hαEval 1 w
    have hCartα : IsCartesianTransformation α := by
      intro e
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change IsPullbackSquare (uncurry (e ≫ α))
      rw [isPullbackSquare_nerve_iff]
      have hUnc : uncurry (e ≫ α) = (𝟙 (Δ[1] : SSet.{1}) ⊗ₘ e) ≫ H := by
        rw [uncurry_eq, ← uncurry_curry H, uncurry_eq, ← Category.assoc]
        congr 1
      have hCorner (i j : Fin 2) :
          squareCorner (uncurry (e ≫ α)) i j =
            if i = 0 then posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ⊓ cElem
            else posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
        rw [hUnc]
        exact hHeval i (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
      have hLe : posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
          posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
        have h := (nervePosetHomEquiv (simplicialRightCone K) (ULift.{1} DiamondLatticeM3) qTop).2
          (SSet.yonedaEquiv e)
        rwa [hMap0 e, hMap1 e] at h
      rw [hCorner 0 0, hCorner 1 0, hCorner 0 1]
      dsimp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat]
      refine ⟨?_, fun z hz ↦ ?_⟩
      · rintro x (rfl | rfl)
        · exact inf_le_left
        · exact inf_le_inf_right cElem hLe
      · exact le_inf (hz (Set.mem_insert _ _)) ((hz (Set.mem_insert_of_mem _ rfl)).trans inf_le_right)
    have hBaseTop : simplicialRightConeDiagram.app K ≫ qTop = dTop :=
      nervePosetJoinHomEquiv_symm_inl _
    have hPtTop : simplicialRightConePoint.app K ≫ qTop =
        SSet.const (nerveEquiv.symm (ULift.up DiamondLatticeM3.top)) :=
      nervePosetJoinHomEquiv_symm_inr _
    have hTopCol : IsColimitDiagram (α ≫ arrowEndpoint Y 1) := by
      have hColTop : IsColimitDiagram qTop := by
        rw [isColimitDiagram_nerve_iff]
        change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop)))
          (posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0))
        rw [hBaseTop, hPtTop]
        constructor
        · intro _ _; exact Or.inr (Or.inl rfl)
        · intro z hz
          have ha : ULift.up DiamondLatticeM3.a ≤ z :=
            hz ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)), rfl⟩
          have hb : ULift.up DiamondLatticeM3.b ≤ z :=
            hz ⟨nerveEquiv.symm (Discrete.mk (ULift.up true)), rfl⟩
          rcases z with ⟨z⟩
          cases z <;> simp_all [LE.le, DiamondLatticeM3.le]
      exact hα1.symm ▸ hColTop
    have hBotCol : IsColimitDiagram (α ≫ arrowEndpoint Y 0) := hCrit5 K α hCartα hTopCol
    rw [isColimitDiagram_nerve_iff] at hBotCol
    have hBotBase (k : K _⦋0⦌) :
        posetNerveEval (simplicialRightConeDiagram.app K ≫ (α ≫ arrowEndpoint Y 0)) k =
          ULift.up DiamondLatticeM3.bot := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) = _
      rw [hαEval 0]
      dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
          posetNerveEval dTop k := by
        change posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop) k = _
        rw [hBaseTop]
      rw [hq]
      apply ULift.ext
      change (if (k.obj 0).as.down then DiamondLatticeM3.b else DiamondLatticeM3.a) ⊓
        DiamondLatticeM3.c = DiamondLatticeM3.bot
      cases (k.obj 0).as.down <;> rfl
    have hBotApex : rightConeApex (α ≫ arrowEndpoint Y 0) = ULift.up DiamondLatticeM3.c := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [hαEval 0]
      dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop
          ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          ULift.up DiamondLatticeM3.top := by
        change posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hPtTop]; rfl
      rw [hq]
      apply ULift.ext; rfl
    rw [hBotApex] at hBotCol
    have hLeBot : ULift.up DiamondLatticeM3.c ≤ ULift.up DiamondLatticeM3.bot :=
      hBotCol.2 (by
        rintro _ ⟨k, rfl⟩
        exact le_of_eq (hBotBase k))
    rcases hLeBot with h | h | h <;> cases h
  exact ⟨hPres, hFinLim, hNotUniv,
    fun hSemi ↦ hNotUniv hSemi.hasSmallUniversalColimits,
    fun hTopos ↦ hNotUniv (isSemitopos_of_isInfinityTopos hTopos).hasSmallUniversalColimits⟩

end

end HigherToposTheory.Examples
