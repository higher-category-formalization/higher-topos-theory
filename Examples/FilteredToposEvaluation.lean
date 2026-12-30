module

import HigherToposTheory.Chapter6.FilteredToposEvaluation
import HigherToposTheory.Chapter6.FilteredToposEvaluationAssembly
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
A genuine non-constant topos fibration over the three-element chain `0 < 1 < 2`,
built by twisting the ∞-topos `P = printedPresheaves (Fin 3)` by the non-commuting
transpositions `swap 0 1` and `swap 1 2`.

We construct a concrete Cartesian section `s` whose literal evaluations at `0`, `1`,
and `2` take three pairwise distinct values (`spaceAt 0`, `spaceAt 1`, `spaceAt 2`)
at coordinate `0`. Applying `exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop`
at every vertex (including the proper interior vertex `1`, where `UpperSet 1 ⊊ Fin 3`
exercises Step 1's cofinal restriction as well as Steps 2–3) produces geometric morphisms
whose literal pushforwards evaluate `s` to these three pairwise distinct values.

The last example exercises the filtered assembly of `FilteredToposEvaluationAssembly`: it
applies `exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos` at the interior
vertex `1`. The only input is that the Cartesian sections over the whole chain form an ∞-topos;
the localization on `UpperSet 1` comes from HTT Proposition 6.3.3.3 rather than from the
greatest-element construction.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet HigherToposTheory HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (sectionSpace)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 3)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := printedPresheaves Index

private theorem adjunction_of_iso {X Y : SSet.{1}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private theorem presheafTopos : IsInfinityTopos.{0, 1} P := by
  let e : PresheafAmbient.presheaves.{0, 1} Index ≅ P := uliftFunctorSelfIso.{1} P
  refine ⟨Index, inferInstance, e.hom, e.inv, adjunction_of_iso e, ?_,
    leftExact_of_iso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ e.hom)
      change simplicialRightCone K ⟶ P at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ e.hom at hc
      refine ⟨c ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

private def indexIso (σ : Equiv.Perm (Fin 3)) : LiftedIndex ≅ LiftedIndex :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso (Equiv.ulift.trans (σ.trans Equiv.ulift.symm)))
    (by intros; rfl)

private def reindex (σ : Equiv.Perm (Fin 3)) : P ≅ P where
  hom := (pre (indexIso σ).hom).app spaces
  inv := (pre (indexIso σ).inv).app spaces
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private def spaceAt (i : Fin 3) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin i.val)))

private theorem spaceAt_injective : Function.Injective spaceAt := by
  intro i j h
  apply Fin.ext
  simpa [spaceAt, spaces.vertexEquiv_ofKan] using
    congrArg (fun x ↦ Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h

private def probeDiagram : LiftedIndex ⟶ spaces.{0} where
  app n := ↾fun i ↦ (SSet.const (X := LiftedIndex) (spaceAt i.down)).app n i
  naturality m n φ := by
    ext i
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := LiftedIndex) (spaceAt i.down)).naturality φ) i

private def probe : P _⦋0⦌ := functionSpaceVertexEquiv LiftedIndex spaces probeDiagram

private def value (i : Fin 3) (x : P _⦋0⦌) : spaces.{0} _⦋0⦌ :=
  ((functionSpaceVertexEquiv LiftedIndex spaces).symm x).app (op ⦋0⦌) (ULift.up i)

/-! ### The three-element chain and twisted topos fibration -/

private abbrev Chain : Type 1 := ULift.{1, 0} (Fin 3)

private instance : PartialOrder Chain where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ULift.ext (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

private abbrev a₀ : Chain := ULift.up 0
private abbrev a₁ : Chain := ULift.up 1
private abbrev a₂ : Chain := ULift.up 2

private theorem le_a₂ (β : Chain) : β ≤ a₂ := Fin.le_last β.down

/-- Cumulative non-commuting permutations along the chain `0 < 1 < 2`:
`σ 0 = 1`, `σ 1 = swap 0 1`, `σ 2 = swap 1 2 * swap 0 1`. -/
private def twistPerm (k : Fin 3) : Equiv.Perm (Fin 3) :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 0 1
  | ⟨2, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1

private theorem twistPerm_apply_zero :
    twistPerm 0 0 = 0 ∧ twistPerm 1 0 = 1 ∧ twistPerm 2 0 = 2 := by
  decide

/-- Generic twisted total space over `nerve Chain`, parameterized over an abstract simplicial set
`Q` and automorphisms `R : Fin 3 → (Q ≅ Q)`. Keeping `Q` abstract avoids unfolding `printedPresheaves`
during functoriality and isomorphism proofs. -/
private def twistedTotalGen (Q : SSet.{1}) (R : Fin 3 → (Q ≅ Q)) : SSet.{1} where
  obj d := Q.obj d × (nerve Chain).obj d
  map {d e} φ := TypeCat.ofHom fun p ↦
    let k₀ := (p.2.obj 0).down
    let k₁ := (((nerve Chain).map φ p.2).obj 0).down
    (((R k₁).hom.app e) (Q.map φ ((R k₀).inv.app d p.1)),
      (nerve Chain).map φ p.2)
  map_id d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, γ⟩
    apply Prod.ext
    · change ((R (γ.obj 0).down).hom.app d)
          (Q.map (𝟙 d) ((R (γ.obj 0).down).inv.app d x)) = x
      rw [Q.map_id]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (R (γ.obj 0).down).inv_hom_id d) x
    · rfl
  map_comp {d e f} φ ψ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, γ⟩
    apply Prod.ext
    · let k₀ := (γ.obj 0).down
      let k₁ := (((nerve Chain).map φ γ).obj 0).down
      let k₂ := (((nerve Chain).map (φ ≫ ψ) γ).obj 0).down
      change ((R k₂).hom.app f)
          (Q.map (φ ≫ ψ) ((R k₀).inv.app d x)) =
        ((R k₂).hom.app f)
          (Q.map ψ ((R k₁).inv.app e
            ((R k₁).hom.app e
              (Q.map φ ((R k₀).inv.app d x)))))
      have hcancel : ((R k₁).inv.app e)
          (((R k₁).hom.app e) (Q.map φ ((R k₀).inv.app d x))) =
          Q.map φ ((R k₀).inv.app d x) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (R k₁).hom_inv_id e)
          (Q.map φ ((R k₀).inv.app d x))
      rw [hcancel, Q.map_comp]
      rfl
    · rfl

private def twistedProjGen (Q : SSet.{1}) (R : Fin 3 → (Q ≅ Q)) :
    twistedTotalGen Q R ⟶ nerve Chain where
  app _ := TypeCat.ofHom Prod.snd
  naturality _ _ _ := rfl

private def twistIsoGen (Q : SSet.{1}) (R : Fin 3 → (Q ≅ Q)) :
    Q ⊗ nerve Chain ≅ twistedTotalGen Q R where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun p ↦
        ((R (p.2.obj 0).down).hom.app d p.1, p.2)
      naturality := fun {d e} φ ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, γ⟩
        apply Prod.ext
        · change ((R (((nerve Chain).map φ γ).obj 0).down).hom.app e)
              (Q.map φ x) =
            ((R (((nerve Chain).map φ γ).obj 0).down).hom.app e)
              (Q.map φ ((R (γ.obj 0).down).inv.app d
                ((R (γ.obj 0).down).hom.app d x)))
          have hcancel := ConcreteCategory.congr_hom
            (NatTrans.congr_app (R (γ.obj 0).down).hom_inv_id d) x
          exact (congrArg (fun z ↦ (R (((nerve Chain).map φ γ).obj 0).down).hom.app e
            (Q.map φ z)) hcancel).symm
        · rfl }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun p ↦
        ((R (p.2.obj 0).down).inv.app d p.1, p.2)
      naturality := fun {d e} φ ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, γ⟩
        apply Prod.ext
        · change ((R (((nerve Chain).map φ γ).obj 0).down).inv.app e)
              (((R (((nerve Chain).map φ γ).obj 0).down).hom.app e)
                (Q.map φ ((R (γ.obj 0).down).inv.app d x))) =
            Q.map φ ((R (γ.obj 0).down).inv.app d x)
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (R (((nerve Chain).map φ γ).obj 0).down).hom_inv_id e)
            (Q.map φ ((R (γ.obj 0).down).inv.app d x))
        · rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, γ⟩
    apply Prod.ext
    · change ((R (γ.obj 0).down).inv.app d) (((R (γ.obj 0).down).hom.app d) x) = x
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (R (γ.obj 0).down).hom_inv_id d) x
    · rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, γ⟩
    apply Prod.ext
    · change ((R (γ.obj 0).down).hom.app d) (((R (γ.obj 0).down).inv.app d) x) = x
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (R (γ.obj 0).down).inv_hom_id d) x
    · rfl

private theorem twistIsoGen_hom_proj (Q : SSet.{1}) (R : Fin 3 → (Q ≅ Q)) :
    (twistIsoGen Q R).hom ≫ twistedProjGen Q R = snd Q (nerve Chain) := rfl

private abbrev TwistedTotal : SSet.{1} := twistedTotalGen P (fun k ↦ reindex (twistPerm k))
private abbrev twistedProj : TwistedTotal ⟶ nerve Chain :=
  twistedProjGen P (fun k ↦ reindex (twistPerm k))
private abbrev twistIso : P ⊗ nerve Chain ≅ TwistedTotal :=
  twistIsoGen P (fun k ↦ reindex (twistPerm k))
private theorem twistIso_hom_proj : twistIso.hom ≫ twistedProj = snd P (nerve Chain) :=
  twistIsoGen_hom_proj P (fun k ↦ reindex (twistPerm k))

private theorem toPoint_isToposFibration :
    IsToposFibration.{0, 1} (stdSimplex.isTerminalObj₀.from P) := by
  let q := stdSimplex.isTerminalObj₀.from P
  have hCart : IsCartesianFibration q := MarkedSSet.isCartesianFibration_toPoint P
  have hCoc : IsCocartesianFibration q := by
    let : P.op.Quasicategory := quasicategory_op
    have hqOp : SSet.opFunctor.map q =
        stdSimplex.isTerminalObj₀.from P.op ≫ (stdSimplex.opIso ⦋0⦌).inv := by
      rw [Iso.eq_comp_inv]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [IsCocartesianFibration, hqOp]
    exact isCartesianFibration_comp (MarkedSSet.isCartesianFibration_toPoint P.op)
      (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋0⦌).inv)
  refine ⟨hCart, hCoc, fun s ↦ ?_, fun e F hF ↦ ?_⟩
  · let eFib : pullback q (SSet.const (X := (Δ[0] : SSet.{1})) s) ≅ P :=
      { hom := pullback.fst q (SSet.const s)
        inv := pullback.lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
    exact presheafTopos.of_iso eFib
  · -- Over `Δ[0]`, the pullback `pullback q e` is isomorphic to `P ⊗ Δ[1]`, where the identity
    -- transition `F₀` is an associated left functor; hence `F` is homotopic to the isomorphism `F₀`.
    let pe := pullback.snd q e
    let eTot : pullback q e ≅ P ⊗ Δ[1] :=
      { hom := lift (pullback.fst q e) (pullback.snd q e)
        inv := pullback.lift (fst P Δ[1]) (snd P Δ[1]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        hom_inv_id := by apply pullback.hom_ext <;> simp
        inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp }
    let eFib (j : Fin 2) : correspondenceFiber pe j ≅ P :=
      { hom := pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ pullback.fst q e
        inv := pullback.lift
          (pullback.lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm j))
            (stdSimplex.isTerminalObj₀.hom_ext _ _))
          (stdSimplex.isTerminalObj₀.from P)
          (by
            dsimp only [pe]
            rw [pullback.lift_snd, SSet.comp_const])
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp only [Category.assoc, pullback.lift_fst,
                Category.comp_id, Category.id_comp]
            · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
                Category.id_comp]
              change _ ≫ _ ≫ _ = pullback.fst pe _ ≫ pe
              rw [SSet.comp_const, SSet.comp_const, pullback.condition, SSet.comp_const]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
    let F₀ : correspondenceFiber pe 0 ⟶ correspondenceFiber pe 1 :=
      (eFib 0).hom ≫ (eFib 1).inv
    have hF₀ : (strictSectionIntervalCorrespondence pe).IsAssociatedLeft F₀ := by
      let cyl : correspondenceFiber pe 0 ⊗ Δ[1] ⟶ pullback q e :=
        ((eFib 0).hom ▷ Δ[1]) ≫ eTot.inv
      refine ⟨{
        hom := cyl
        over := by
          change ((eFib 0).hom ▷ Δ[1]) ≫ pullback.lift (fst P Δ[1]) (snd P Δ[1]) _ ≫
            pullback.snd q e = snd _ Δ[1]
          rw [pullback.lift_snd, whiskerRight_snd]
        atSource := by
          change lift (𝟙 _) (SSet.const _) ≫ ((eFib 0).hom ▷ Δ[1]) ≫ eTot.inv =
            𝟙 _ ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          apply pullback.hom_ext
          · dsimp only [eTot, eFib]
            simp only [Category.assoc, pullback.lift_fst, whiskerRight_fst, lift_fst_assoc,
              Category.id_comp]
          · dsimp only [eTot]
            simp only [Category.assoc, pullback.lift_snd, whiskerRight_snd, lift_snd,
              Category.id_comp]
            change _ = pullback.fst pe _ ≫ pe
            rw [pullback.condition, SSet.comp_const]
        atTarget := by
          change lift (𝟙 _) (SSet.const _) ≫ ((eFib 0).hom ▷ Δ[1]) ≫ eTot.inv =
            F₀ ≫ 𝟙 _ ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          have h1fst : (eFib 1).inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
              pullback.fst q e = 𝟙 P := by
            dsimp only [eFib]
            rw [pullback.lift_fst_assoc, pullback.lift_fst]
          have h1snd : (eFib 1).inv ≫ pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
              pullback.snd q e = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
            dsimp only [eFib]
            rw [pullback.lift_fst_assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · dsimp only [eTot, F₀]
            simp only [Category.assoc, pullback.lift_fst, whiskerRight_fst, lift_fst_assoc,
              Category.id_comp, h1fst, Category.comp_id]
          · dsimp only [eTot, F₀]
            simp only [Category.assoc, pullback.lift_snd, whiskerRight_snd, lift_snd,
              Category.id_comp, h1snd, SSet.comp_const] }, fun x ↦ ?_⟩
      change IsCocartesianEdge pe (IntervalCorrespondence.intervalEdge x ≫ cyl)
      have hconst : (IntervalCorrespondence.intervalEdge x ≫ cyl) ≫ pullback.fst q e =
          SSet.const ((eFib 0).hom.app (op ⦋0⦌) x) := by
        dsimp only [cyl, eTot, IntervalCorrespondence.intervalEdge]
        rw [Category.assoc, Category.assoc, pullback.lift_fst, whiskerRight_fst, lift_fst_assoc,
          SSet.const_comp]
      have hpb : IsPullback (pullback.fst q e) pe q e := IsPullback.of_hasPullback q e
      have hCartOp : IsCartesianFibration (SSet.opFunctor.map q) := hCoc
      let : PreservesLimits SSet.opFunctor.{1} :=
        SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
      rw [isCocartesianEdge_iff_shared,
        LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
        ← isCartesianEdge_iff_shared]
      rw [hCartOp.isCartesianEdge_iff_of_isPullback (hpb.map SSet.opFunctor),
        ← LeanFormalizations.Quasicategories.opEdgeMap_comp, hconst]
      have hconstOp : LeanFormalizations.Quasicategories.opEdgeMap
          (SSet.const (X := (Δ[1] : SSet.{1})) ((eFib 0).hom.app (op ⦋0⦌) x)) =
          SSet.const (X := (Δ[1] : SSet.{1})) (opObjEquiv.symm ((eFib 0).hom.app (op ⦋0⦌) x)) := by
        ext n y; rfl
      rw [hconstOp]
      exact hCartOp.isCartesianEdge_const _
    have hpeCart : IsCartesianFibration pe :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hCart
    have hpeCoc : IsCocartesianFibration pe := by
      let : PreservesLimits SSet.opFunctor.{1} :=
        SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
      exact isCartesianFibration_of_isPullback ((IsPullback.of_hasPullback q e).map SSet.opFunctor) hCoc
    let : InnerFibration pe := hpeCart.innerFibration
    let : (correspondenceFiber pe 0).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd pe (SSet.const _))
    let : (correspondenceFiber pe 1).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd pe (SSet.const _))
    let : (correspondenceFiber pe 0).op.Quasicategory := quasicategory_op
    let : (correspondenceFiber pe 1).op.Quasicategory := quasicategory_op
    let M : QuasicategoryAdjunction (correspondenceFiber pe 0) (correspondenceFiber pe 1) :=
      { toIntervalCorrespondence := strictSectionIntervalCorrespondence pe
        sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        cartesian := hpeCart
        cocartesian := hpeCoc }
    obtain ⟨G, hG⟩ := M.toIntervalCorrespondence.exists_isAssociatedRight M.cartesian
    have hAdj : IsQuasicategoryLeftAdjoint F G := ⟨M, hF, hG⟩
    have hAdj₀ : IsQuasicategoryLeftAdjoint F₀ G := ⟨M, hF₀, hG⟩
    have hHomOp : AreHomotopic (SSet.opFunctor.map F) (SSet.opFunctor.map F₀) :=
      hAdj.op.areHomotopic_rightAdjoint hAdj₀.op
    let : IsIso (eFib 0).hom := Iso.isIso_hom (eFib 0)
    let : IsIso (eFib 1).inv := Iso.isIso_inv (eFib 1)
    let : IsIso F₀ := IsIso.comp_isIso
    have hLeftF₀ : IsLeftExact F₀ := leftExact_of_iso F₀
    change IsKappaLeftExact F Cardinal.aleph0.{1}
    rw [isKappaLeftExact_iff_op]
    exact (isKappaRightExact_iff_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHomOp)).2
      ((isKappaLeftExact_iff_op F₀ Cardinal.aleph0.{1}).1 hLeftF₀)

/-- Transport of a topos fibration across an isomorphism of total spaces over the same base. -/
private theorem isToposFibration_of_overIso {X' X S : SSet.{1}} {p' : X' ⟶ S} {p : X ⟶ S}
    (hp : IsToposFibration.{0, 1} p) (e : X' ≅ X) (he : e.hom ≫ p = p') :
    IsToposFibration.{0, 1} p' := by
  have hpb : IsPullback e.hom p' p (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  let ePb : X' ≅ pullback p (𝟙 S) := hpb.isoPullback
  have hPbSnd : ePb.hom ≫ pullback.snd p (𝟙 S) = p' := hpb.isoPullback_hom_snd
  have hp1 : IsToposFibration.{0, 1} (pullback.snd p (𝟙 S)) := hp.pullback (𝟙 S)
  refine
    { isCartesian := isCartesianFibration_of_isPullback hpb hp.isCartesian
      isCocartesian := by
        let : PreservesLimits SSet.opFunctor.{1} :=
          SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
        exact isCartesianFibration_of_isPullback (hpb.map SSet.opFunctor) hp.isCocartesian
      fiberTopos := fun s ↦ by
        let eF : pullback p' (SSet.const (X := (Δ[0] : SSet.{1})) s) ≅
            pullback p (SSet.const (X := (Δ[0] : SSet.{1})) s) :=
          { hom := pullback.lift (pullback.fst p' _ ≫ e.hom) (pullback.snd p' _) (by
              rw [Category.assoc, he, pullback.condition])
            inv := pullback.lift (pullback.fst p _ ≫ e.inv) (pullback.snd p _) (by
              rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, pullback.condition])
            hom_inv_id := by apply pullback.hom_ext <;> simp
            inv_hom_id := by apply pullback.hom_ext <;> simp }
        exact (hp.fiberTopos s).of_iso eF
      edgeLeftExact := fun f F hF ↦ by
        let eTot : pullback p' f ≅ pullback p f :=
          { hom := pullback.lift (pullback.fst p' f ≫ e.hom) (pullback.snd p' f) (by
              rw [Category.assoc, he, pullback.condition])
            inv := pullback.lift (pullback.fst p f ≫ e.inv) (pullback.snd p f) (by
              rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, pullback.condition])
            hom_inv_id := by apply pullback.hom_ext <;> simp
            inv_hom_id := by apply pullback.hom_ext <;> simp }
        let eF (j : Fin 2) : correspondenceFiber (pullback.snd p' f) j ≅
            correspondenceFiber (pullback.snd p f) j :=
          { hom := pullback.lift (pullback.fst _ _ ≫ eTot.hom) (pullback.snd _ _) (by
              rw [Category.assoc]; dsimp only [eTot]; rw [pullback.lift_snd, pullback.condition])
            inv := pullback.lift (pullback.fst _ _ ≫ eTot.inv) (pullback.snd _ _) (by
              rw [Category.assoc]; dsimp only [eTot]; rw [pullback.lift_snd, pullback.condition])
            hom_inv_id := by apply pullback.hom_ext <;> simp
            inv_hom_id := by apply pullback.hom_ext <;> simp }
        let F' : correspondenceFiber (pullback.snd p f) 0 ⟶
            correspondenceFiber (pullback.snd p f) 1 := (eF 0).inv ≫ F ≫ (eF 1).hom
        have hF' : (strictSectionIntervalCorrespondence (pullback.snd p f)).IsAssociatedLeft F' := by
          obtain ⟨c, hc⟩ := hF
          let chom : correspondenceFiber (pullback.snd p' f) 0 ⊗ Δ[1] ⟶ pullback p' f := c.hom
          refine ⟨{
            hom := ((eF 0).inv ▷ Δ[1]) ≫ chom ≫ eTot.hom
            over := by
              change ((eF 0).inv ▷ Δ[1]) ≫ (chom ≫ eTot.hom) ≫ pullback.snd p f = snd _ Δ[1]
              have hsnd : eTot.hom ≫ pullback.snd p f = pullback.snd p' f := pullback.lift_snd _ _ _
              rw [Category.assoc, hsnd]
              have hco : chom ≫ pullback.snd p' f = snd _ Δ[1] := c.over
              rw [hco, whiskerRight_snd]
            atSource := by
              change lift (𝟙 _) (SSet.const _) ≫ ((eF 0).inv ▷ Δ[1]) ≫ chom ≫ eTot.hom =
                𝟙 _ ≫ pullback.fst _ _
              rw [lift_whiskerRight_assoc, Category.id_comp]
              have h0 : lift (eF 0).inv (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
                  (eF 0).inv ≫ IntervalCorrespondence.intervalFace _ 0 := by
                apply CartesianMonoidalCategory.hom_ext <;> simp
              have hcat0 : IntervalCorrespondence.intervalFace _ 0 ≫ chom =
                  pullback.fst (pullback.snd p' f) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
                simpa only [chom, strictSectionIntervalCorrespondence,
                  IntervalCorrespondence.sourceInclusion, Category.id_comp] using c.atSource
              rw [h0, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 0),
                hcat0]
              simp [eF]
            atTarget := by
              change lift (𝟙 _) (SSet.const _) ≫ ((eF 0).inv ▷ Δ[1]) ≫ chom ≫ eTot.hom =
                F' ≫ 𝟙 _ ≫ pullback.fst _ _
              rw [lift_whiskerRight_assoc, Category.id_comp]
              have h1 : lift (eF 0).inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
                  (eF 0).inv ≫ IntervalCorrespondence.intervalFace _ 1 := by
                apply CartesianMonoidalCategory.hom_ext <;> simp
              have hcat1 : IntervalCorrespondence.intervalFace _ 1 ≫ chom =
                  F ≫ pullback.fst (pullback.snd p' f) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
                simpa only [chom, strictSectionIntervalCorrespondence,
                  IntervalCorrespondence.targetInclusion, Category.id_comp] using c.atTarget
              rw [h1, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 1),
                hcat1]
              simp [F', eF] }, fun x ↦ ?_⟩
          change IsCocartesianEdge (pullback.snd p f)
            (IntervalCorrespondence.intervalEdge x ≫ ((eF 0).inv ▷ Δ[1]) ≫ chom ≫ eTot.hom)
          have hedge : IntervalCorrespondence.intervalEdge x ≫
              ((eF 0).inv ▷ Δ[1]) ≫ chom ≫ eTot.hom =
              (IntervalCorrespondence.intervalEdge ((eF 0).inv.app (op ⦋0⦌) x) ≫ chom) ≫ eTot.hom := by
            dsimp only [IntervalCorrespondence.intervalEdge]
            rw [lift_whiskerRight_assoc, SSet.const_comp, Category.assoc]
          rw [hedge]
          let : PreservesLimits SSet.opFunctor.{1} :=
            SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
          let : IsIso eTot.hom := Iso.isIso_hom eTot
          have hpbTot : IsPullback eTot.hom (pullback.snd p' f) (pullback.snd p f) (𝟙 Δ[1]) :=
            IsPullback.of_horiz_isIso ⟨by
              dsimp only [eTot]; rw [pullback.lift_snd, Category.comp_id]⟩
          have hpCocF : IsCartesianFibration (SSet.opFunctor.map (pullback.snd p f)) :=
            isCartesianFibration_of_isPullback
              ((IsPullback.of_hasPullback p f).map SSet.opFunctor) hp.isCocartesian
          rw [isCocartesianEdge_iff_shared,
            LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
            ← isCartesianEdge_iff_shared,
            LeanFormalizations.Quasicategories.opEdgeMap_comp]
          have hx := hc ((eF 0).inv.app (op ⦋0⦌) x)
          rw [isCocartesianEdge_iff_shared,
            LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
            ← isCartesianEdge_iff_shared] at hx
          exact (hpCocF.isCartesianEdge_iff_of_isPullback (hpbTot.map SSet.opFunctor) _).1 hx
        have hLeftF' : IsLeftExact F' := hp.edgeLeftExact f F' hF'
        have hCartF : IsCartesianFibration (pullback.snd p' f) :=
          isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p' f)
            (isCartesianFibration_of_isPullback hpb hp.isCartesian)
        let : InnerFibration (pullback.snd p' f) := hCartF.innerFibration
        let : (correspondenceFiber (pullback.snd p' f) 0).Quasicategory :=
          SSet.quasicategory_of_innerFibration (pullback.snd (pullback.snd p' f) (SSet.const _))
        let : (correspondenceFiber (pullback.snd p' f) 1).Quasicategory :=
          SSet.quasicategory_of_innerFibration (pullback.snd (pullback.snd p' f) (SSet.const _))
        let : (correspondenceFiber (pullback.snd p f) 0).Quasicategory := hLeftF'.1
        let : (correspondenceFiber (pullback.snd p f) 1).Quasicategory := hLeftF'.2.1
        have hFeq : F = (eF 0).hom ≫ F' ≫ (eF 1).inv := by simp [F']
        rw [hFeq]
        let : IsIso (eF 0).hom := Iso.isIso_hom (eF 0)
        let : IsIso (eF 1).inv := Iso.isIso_inv (eF 1)
        exact (leftExact_of_iso (eF 0).hom).comp (hLeftF'.comp (leftExact_of_iso (eF 1).inv)) }

private theorem twistedProj_isToposFibration : IsToposFibration.{0, 1} twistedProj := by
  let q := stdSimplex.isTerminalObj₀.from P
  let b := stdSimplex.isTerminalObj₀.from (nerve Chain)
  have hPb : IsToposFibration.{0, 1} (pullback.snd q b) := toPoint_isToposFibration.pullback b
  let eProd : P ⊗ nerve Chain ≅ pullback q b :=
    { hom := pullback.lift (fst P (nerve Chain)) (snd P (nerve Chain))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      inv := lift (pullback.fst q b) (pullback.snd q b)
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact isToposFibration_of_overIso hPb (twistIso.symm ≪≫ eProd) (by
    rw [Iso.trans_hom, Category.assoc]
    dsimp only [eProd]
    rw [pullback.lift_snd, ← twistIso_hom_proj, Iso.symm_hom, Iso.inv_hom_id_assoc])

/-! ### Concrete non-constant Cartesian section and evaluation witness -/

private def twistedSectionMap : nerve Chain ⟶ TwistedTotal :=
  lift (SSet.const probe) (𝟙 (nerve Chain)) ≫ twistIso.hom

private theorem twistedSectionMap_proj : twistedSectionMap ≫ twistedProj = 𝟙 (nerve Chain) := by
  dsimp only [twistedSectionMap]
  rw [Category.assoc, twistIso_hom_proj, lift_snd]

private def twistedSection : (cartesianSections twistedProj : SSet.{1}) _⦋0⦌ :=
  let v : (sectionSpace twistedProj (𝟙 (nerve Chain))) _⦋0⦌ :=
    (strictSectionVertexEquiv twistedProj (𝟙 (nerve Chain))).symm
      ⟨twistedSectionMap, twistedSectionMap_proj⟩
  ⟨v, (mem_cartesianSections_vertex twistedProj v).2 fun e ↦ by
    have hv : (strictSectionVertexEquiv twistedProj (𝟙 (nerve Chain)) v).val =
        twistedSectionMap := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hv]
    let q := stdSimplex.isTerminalObj₀.from P
    have hpb : IsPullback (twistIso.inv ≫ fst P (nerve Chain)) twistedProj q
        (stdSimplex.isTerminalObj₀.from (nerve Chain)) :=
      { w := stdSimplex.isTerminalObj₀.hom_ext _ _
        isLimit' := ⟨PullbackCone.IsLimit.mk (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (fun s ↦ lift s.fst s.snd ≫ twistIso.hom)
          (fun s ↦ by rw [Category.assoc, Iso.hom_inv_id_assoc, lift_fst])
          (fun s ↦ by rw [Category.assoc, twistIso_hom_proj, lift_snd])
          (fun s m hm1 hm2 ↦ by
            apply (cancel_mono twistIso.inv).1
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, hm1, lift_fst]
            · rw [Category.assoc, ← twistIso_hom_proj, Iso.inv_hom_id_assoc, hm2, twistIso_hom_proj, lift_snd])⟩ }
    rw [(MarkedSSet.isCartesianFibration_toPoint P).isCartesianEdge_iff_of_isPullback hpb]
    dsimp only [twistedSectionMap]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, lift_fst, SSet.comp_const]
    exact (MarkedSSet.isCartesianFibration_toPoint P).isCartesianEdge_const probe⟩

private theorem eval_twistedSection_value (k : Fin 3) :
    value 0 ((pullback.fst twistedProj (SSet.const (nerveVertex (ULift.up k : Chain)))).app (op ⦋0⦌)
      ((cartesianSectionsEvaluation twistedProj (nerveVertex (ULift.up k : Chain))).app (op ⦋0⦌)
        twistedSection)).1 = spaceAt k := by
  have hfst := comp_strictFiberSectionEvaluation_fst twistedProj
    (nerveVertex (ULift.up k : Chain)) (cartesianSections twistedProj).ι
  have hEval : (pullback.fst twistedProj (SSet.const (nerveVertex (ULift.up k : Chain)))).app (op ⦋0⦌)
      ((cartesianSectionsEvaluation twistedProj (nerveVertex (ULift.up k : Chain))).app (op ⦋0⦌)
        twistedSection) =
      twistedSectionMap.app (op ⦋0⦌) (nerveVertex (ULift.up k : Chain)) := by
    have h1 := strictSectionVertexEquiv_parameter twistedProj (𝟙 (nerve Chain))
      (cartesianSections twistedProj).ι twistedSection
    have h2 : (strictSectionVertexEquiv twistedProj (𝟙 (nerve Chain))
        ((cartesianSections twistedProj).ι.app (op ⦋0⦌) twistedSection)).val =
        twistedSectionMap := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [h2, sectionSpaceParameterFamily_eq] at h1
    have hpt : (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex (ULift.up k : Chain))) ≫
          twistedSectionMap =
        (SSet.const (X := (Δ[0] : SSet.{1})) twistedSection) ≫
          cartesianSectionsEvaluation twistedProj (nerveVertex (ULift.up k : Chain)) ≫
          pullback.fst twistedProj (SSet.const (nerveVertex (ULift.up k : Chain))) := by
      rw [h1]
      dsimp only [cartesianSectionsEvaluation]
      rw [Category.assoc, hfst, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
    have hpt0 := ConcreteCategory.congr_hom (NatTrans.congr_app hpt (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    simpa [SSet.const_app] using hpt0.symm
  rw [hEval]
  dsimp only [twistedSectionMap, twistIso, twistIsoGen]
  change value 0 (((pre (indexIso (twistPerm k)).hom).app spaces).app (op ⦋0⦌) probe) = spaceAt k
  rw [probe, functionSpaceVertexEquiv_pre]
  change spaceAt (twistPerm k 0) = spaceAt k
  fin_cases k
  · exact congrArg spaceAt twistPerm_apply_zero.1
  · exact congrArg spaceAt twistPerm_apply_zero.2.1
  · exact congrArg spaceAt twistPerm_apply_zero.2.2

/-- **Moving example for HTT Proposition 6.3.3.5 (`exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop`).**
For the non-constant twisted topos fibration `twistedProj : TwistedTotal ⟶ nerve Chain` over
`0 < 1 < 2`:
1. The upper set `UpperSet a₁ = {1, 2}` is strictly smaller than `Chain` (`a₀` is omitted),
   so Step 1's cofinal restriction is genuinely proper.
2. Evaluation at each of `a₀`, `a₁`, `a₂` is unconditionally the pushforward of a geometric
   morphism `g₀`, `g₁`, `g₂`.
3. On the concrete Cartesian section `twistedSection`, the three literal pushforwards evaluate
   to three pairwise distinct spaces `spaceAt 0`, `spaceAt 1`, `spaceAt 2`. -/
example :
    (a₀ ∉ Set.range (Subtype.val : UpperSet a₁ → Chain)) ∧
    ∃ (g₀ : GeometricMorphism.{0, 1} (cartesianSections twistedProj : SSet.{1})
        (pullback twistedProj (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex a₀))))
      (g₁ : GeometricMorphism.{0, 1} (cartesianSections twistedProj : SSet.{1})
        (pullback twistedProj (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex a₁))))
      (g₂ : GeometricMorphism.{0, 1} (cartesianSections twistedProj : SSet.{1})
        (pullback twistedProj (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex a₂)))),
      g₀.pushforward = cartesianSectionsEvaluation twistedProj (nerveVertex a₀) ∧
      g₁.pushforward = cartesianSectionsEvaluation twistedProj (nerveVertex a₁) ∧
      g₂.pushforward = cartesianSectionsEvaluation twistedProj (nerveVertex a₂) ∧
      let v₀ := value 0 ((pullback.fst twistedProj (SSet.const (nerveVertex a₀))).app (op ⦋0⦌)
        (g₀.pushforward.app (op ⦋0⦌) twistedSection)).1
      let v₁ := value 0 ((pullback.fst twistedProj (SSet.const (nerveVertex a₁))).app (op ⦋0⦌)
        (g₁.pushforward.app (op ⦋0⦌) twistedSection)).1
      let v₂ := value 0 ((pullback.fst twistedProj (SSet.const (nerveVertex a₂))).app (op ⦋0⦌)
        (g₂.pushforward.app (op ⦋0⦌) twistedSection)).1
      v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₀ ≠ v₂ := by
  obtain ⟨g₀, hg₀⟩ := exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop
    a₂ le_a₂ a₀ twistedProj_isToposFibration
  obtain ⟨g₁, hg₁⟩ := exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop
    a₂ le_a₂ a₁ twistedProj_isToposFibration
  obtain ⟨g₂, hg₂⟩ := exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop
    a₂ le_a₂ a₂ twistedProj_isToposFibration
  refine ⟨?_, g₀, g₁, g₂, hg₀, hg₁, hg₂, ?_, ?_, ?_⟩
  · rintro ⟨⟨b, hb⟩, hEq⟩
    change b = a₀ at hEq
    rw [hEq] at hb
    exact absurd hb (by decide)
  · rw [hg₀, hg₁, eval_twistedSection_value 0, eval_twistedSection_value 1]
    intro h; exact absurd (spaceAt_injective h) (by decide)
  · rw [hg₁, hg₂, eval_twistedSection_value 1, eval_twistedSection_value 2]
    intro h; exact absurd (spaceAt_injective h) (by decide)
  · rw [hg₀, hg₂, eval_twistedSection_value 0, eval_twistedSection_value 2]
    intro h; exact absurd (spaceAt_injective h) (by decide)

private instance : IsDirected Chain (· ≤ ·) := ⟨fun a b ↦ ⟨a₂, le_a₂ a, le_a₂ b⟩⟩

/-- **Moving example for `exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos`.**
For the twisted topos fibration over `0 < 1 < 2`, the Cartesian sections form an ∞-topos, and the
filtered assembly yields a geometric morphism at the interior vertex `a₁` whose literal
pushforward sends `twistedSection` to `spaceAt 1`, while evaluation at `a₀` gives the different
value `spaceAt 0`. -/
example :
    ∃ g₁ : GeometricMorphism.{0, 1} (cartesianSections twistedProj : SSet.{1})
        (pullback twistedProj (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex a₁))),
      g₁.pushforward = cartesianSectionsEvaluation twistedProj (nerveVertex a₁) ∧
      value 0 ((pullback.fst twistedProj (SSet.const (nerveVertex a₁))).app (op ⦋0⦌)
        (g₁.pushforward.app (op ⦋0⦌) twistedSection)).1 = spaceAt 1 ∧
      value 0 ((pullback.fst twistedProj (SSet.const (nerveVertex a₀))).app (op ⦋0⦌)
        ((cartesianSectionsEvaluation twistedProj (nerveVertex a₀)).app (op ⦋0⦌)
          twistedSection)).1 ≠ spaceAt 1 := by
  obtain ⟨hY, -⟩ := exists_cartesianSectionsLocalization_of_isTop a₂ le_a₂
    twistedProj_isToposFibration
  obtain ⟨g₁, hg₁⟩ := exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos
    a₁ twistedProj_isToposFibration hY
  refine ⟨g₁, hg₁, ?_, ?_⟩
  · rw [hg₁, eval_twistedSection_value 1]
  · rw [eval_twistedSection_value 0]
    intro h; exact absurd (spaceAt_injective h) (by decide)
