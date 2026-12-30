module

import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
import all HigherToposTheory.Chapter3.RelativeNerve
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.MarkedSimplicialSets
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverse

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

/-! A varying quasicategory diagram on the walking arrow. The two original
edges over its nonidentity arrow have different coCartesian behavior. The
diagram nerve targets `HigherToposTheory.catInfinity`, the lifted opposite
relative nerve is classified in the sense of HTT §3.3.2 by
`strictQuasicategoryDiagramOppositeNerve`, and a wrong classifying map (the
constant point diagram) fails `IsCartesianClassifiedBy` on the fiber over `1`. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev F : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (stdSimplex.δ (1 : Fin 2))

private theorem valuesQuasicategory (c : Fin 2) : (F.obj c).Quasicategory := by
  fin_cases c
  · exact quasicategory_stdSimplex 0
  · exact quasicategory_stdSimplex 1

private abbrev baseChain : ComposableArrows (Fin 2) 1 := 𝟭 (Fin 2)

private def edgeValue (e : I ⟶ I) (j : Fin 2) : (Δ[j.val] : SSet.{0}) ⟶ F.obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ F.obj j) (𝟙 P)
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact e) j

private def overIndexArrow (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) : Simplex F 1 where
  base := baseChain
  value := edgeValue e
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hm : stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) :=
        stdSimplex.map_id _
      have hF : F.map (𝟙 i) = 𝟙 (F.obj i) := F.map_id i
      rw [hin, hm, Category.id_comp, hId, hF]
      exact (Category.comp_id (edgeValue e i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := i.isLt
        omega
      subst i j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫ e =
        𝟙 P ≫ stdSimplex.δ 1
      rw [Category.id_comp, ← he]
      congr 1
      decide

private def originalEdge (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) : I ⟶ relativeNerve F :=
  SSet.yonedaEquiv.symm (overIndexArrow e he)

private theorem originalEdge_projection (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) :
    originalEdge e he ≫ relativeNerveProjection F = SSet.yonedaEquiv.symm baseChain := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, projection_comp, originalEdge, Equiv.apply_symm_apply]
  rfl

private theorem originalEdge_target_test (e : I ⟶ I) (he : stdSimplex.δ (1 : Fin 2) ≫ e =
    stdSimplex.δ (1 : Fin 2)) :
    IsEquivalenceInTarget (originalEdge e he) ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  unfold IsEquivalenceInTarget edgeTargetValue originalEdge
  rw [Equiv.apply_symm_apply]
  rfl

private theorem identityEdge_not_equivalence :
    ¬ Nonempty (Edge.mk' (SSet.yonedaEquiv (𝟙 I))).InvStruct := by
  rintro ⟨J⟩
  have hs : J.inv.edge 0 = 1 := congrArg (fun z : I _⦋0⦌ ↦ z 0) J.inv.src_eq
  have ht : J.inv.edge 1 = 0 := congrArg (fun z : I _⦋0⦌ ↦ z 0) J.inv.tgt_eq
  have hle := stdSimplex.monotone_apply J.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  change J.inv.edge 0 ≤ J.inv.edge 1 at hle
  rw [hs, ht] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private abbrev constPt : Fin 2 ⥤ SSet.{0} := (Functor.const (Fin 2)).obj P

private theorem constPt_quasicategory (c : Fin 2) : (constPt.obj c).Quasicategory :=
  quasicategory_stdSimplex 0

private theorem not_classified_by_constPt :
    ¬ IsCartesianClassifiedBy
        (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection F)))
        (strictQuasicategoryDiagramOppositeNerve constPt constPt_quasicategory) := by
  rintro ⟨hp, e, he⟩
  let b₀ := strictQuasicategoryDiagramOppositeNerve constPt constPt_quasicategory
  let E := (Over.pullback (MarkedSSet.sharp.map b₀)).obj ambientMarkedUniversalProjection.{0}
  have hE : MarkedSSet.markedAnodyne.rlp E.hom :=
    MarkedSSet.markedAnodyne.rlp.of_isPullback
      (IsPullback.of_hasPullback ambientMarkedUniversalProjection.{0}.hom (MarkedSSet.sharp.map b₀))
      rlp_markedAnodyne_ambientMarkedUniversalProjection
  obtain ⟨hEq, hEm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural E.left E.hom.hom).1 hE
  let eNat : E ≅ MarkedSSetOver.mk (MarkedSSet.natural E.hom.hom hEq) E.hom.hom :=
    Over.isoMk (eqToIso hEm) (by
      apply MarkedSSet.hom_ext
      have hu : (eqToHom hEm).hom = 𝟙 E.left.obj := by
        change MarkedSSet.forget.map (eqToHom hEm) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hEm).hom ≫ E.hom.hom = E.hom.hom
      exact (congrArg (· ≫ E.hom.hom) hu).trans (Category.id_comp _))
  let W := MarkedSSet.cartesianEquivalences (((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))).op)
  let e' := e ≫ eNat.hom
  have he' : MarkedSSet.IsCartesianEquivalence e' :=
    W.comp_mem _ _ he (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom)
  let e₀ := markedRelativeNerveUniversalComparison constPt constPt_quasicategory
  let e₀' := e₀ ≫ eNat.hom
  have he₀' : MarkedSSet.IsCartesianEquivalence e₀' :=
    W.comp_mem _ _
      (isCartesianEquivalence_markedRelativeNerveUniversalComparison constPt constPt_quasicategory)
      (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom)
  let v₁ : (Δ[0] : SSet.{1}) ⟶ ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))).op :=
    (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{1, 0}).map (ordinaryOppositeNervePoint (1 : Fin 2))
  obtain ⟨r, hL, hR⟩ := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse hp hEq e').1 he'
  have hfib := MarkedSSet.isCategoricalEquivalence_vertexFiber_of_strongInverse v₁ e' r hL hR
  obtain ⟨r₀, hL₀, hR₀⟩ := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse
    (isCartesianFibration_opposite_ulift_relativeNerveProjection constPt constPt_quasicategory)
    hEq e₀').1 he₀'
  have hfib₀ := MarkedSSet.isCategoricalEquivalence_vertexFiber_of_strongInverse v₁ e₀' r₀ hL₀ hR₀
  -- Identify the fiber of `p` over `v₁` with `(F.obj 1)↑.op = (Δ[1]↑).op`, and similarly for `constPt`.
  have mkFiberIso (G : Fin 2 ⥤ SSet.{0}) :
      pullback (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection G))) v₁ ≅
        (SSet.uliftFunctor.{1, 0}).obj (G.obj 1).op := by
    let : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{1, 0} := by
      unfold SSet.uliftFunctor; infer_instance
    have hsq : IsPullback
        ((SSet.uliftFunctor.{1, 0}).map (pullback.fst (SSet.opFunctor.map (relativeNerveProjection G))
          (ordinaryOppositeNervePoint (1 : Fin 2))))
        ((SSet.uliftFunctor.{1, 0}).map (pullback.snd (SSet.opFunctor.map (relativeNerveProjection G))
          (ordinaryOppositeNervePoint (1 : Fin 2))) ≫
            (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋0⦌).hom)
        (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection G))) v₁ := by
      refine ((IsPullback.of_hasPullback (SSet.opFunctor.map (relativeNerveProjection G))
        (ordinaryOppositeNervePoint (1 : Fin 2))).map (SSet.uliftFunctor.{1, 0})).of_iso
        (Iso.refl _) (Iso.refl _)
        (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋0⦌) (Iso.refl _)
        (Category.id_comp _).symm (Category.id_comp _).symm (Category.id_comp _).symm ?_
      change SSet.uliftFunctor.map (ordinaryOppositeNervePoint 1) ≫ 𝟙 _ = _
      dsimp only [v₁]
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
    exact hsq.isoPullback.symm ≪≫
      (SSet.uliftFunctor.{1, 0}).mapIso (ordinaryOppositeRelativeNerveFiberIso G 1).symm
  let := (SimplicialMap.IsCategoricalEquivalence.of_isIso (mkFiberIso F).inv).isEquivalence_mapHomotopyCategory
  let := hfib.isEquivalence_mapHomotopyCategory
  let := hfib₀.isEquivalence_mapHomotopyCategory
  let := (SimplicialMap.IsCategoricalEquivalence.of_isIso (mkFiberIso constPt).hom).isEquivalence_mapHomotopyCategory
  let H : ((SSet.uliftFunctor.{1, 0}).obj (F.obj 1).op).HomotopyCategory ⥤
      ((SSet.uliftFunctor.{1, 0}).obj (constPt.obj 1).op).HomotopyCategory :=
    mapHomotopyCategory (mkFiberIso F).inv ⋙
      mapHomotopyCategory (baseChangeMap (r := e'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w e')) v₁) ⋙
      (mapHomotopyCategory (baseChangeMap (r := e₀'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w e₀')) v₁)).inv ⋙
      mapHomotopyCategory (mkFiberIso constPt).hom
  let : H.IsEquivalence := inferInstance
  -- In `ho((Δ[0]↑).op)`, every morphism is an isomorphism; `H` reflects isomorphisms.
  let A := (SSet.uliftFunctor.{1, 0}).obj (F.obj 1).op
  have : A.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      (letI : (F.obj 1).Quasicategory := valuesQuasicategory 1
       LeanFormalizations.Quasicategories.quasicategory_op)
  let edgeA :=
    Edge.mk' (X := A) (ULift.up (SSet.opObjEquiv.symm (SSet.yonedaEquiv (𝟙 I))))
  let u := HomotopyCategory.homMk edgeA
  have hIsoAll : ∀ {a b : ((SSet.uliftFunctor.{1, 0}).obj (constPt.obj 1).op).HomotopyCategory}
      (α : a ⟶ b), IsIso α := by
    intro a b α
    induction α using SSet.HomotopyCategory.hom_rec with
    | @homMk x y e =>
      have hxy : x = y := by
        apply ULift.ext
        apply SSet.opObjEquiv.injective
        apply stdSimplex.objEquiv.injective
        exact Subsingleton.elim _ _
      subst hxy
      have he : e = Edge.id x := by
        apply Edge.ext
        apply ULift.ext
        apply SSet.opObjEquiv.injective
        apply stdSimplex.objEquiv.injective
        exact Subsingleton.elim _ _
      rw [he, SSet.HomotopyCategory.homMk_id]
      infer_instance
    | comp _ _ hf hg => infer_instance
  have hIsoImg : IsIso (H.map u) := hIsoAll (H.map u)
  have hIsoU : IsIso u := isIso_of_reflects_iso u H
  obtain ⟨J⟩ := (isIso_homMk_iff_nonempty_invStruct edgeA).1 hIsoU
  let eInv : I _⦋1⦌ := SSet.opObjEquiv (ULift.down J.inv.edge)
  have h0 : I.δ (1 : Fin 2) eInv = I.δ (0 : Fin 2) (SSet.yonedaEquiv (𝟙 I)) := by
    have h := congrArg (fun z : A _⦋0⦌ ↦ SSet.opObjEquiv (ULift.down z)) J.inv.tgt_eq
    exact (δ_opObjEquiv (X := I) (1 : Fin 2) (ULift.down J.inv.edge)).trans
      (h.trans ((δ_opObjEquiv (X := I) (0 : Fin 2)
        (SSet.opObjEquiv.symm (SSet.yonedaEquiv (𝟙 I)))).symm.trans
          (congrArg (I.δ (0 : Fin 2)) (Equiv.apply_symm_apply _ _))))
  have h1 : I.δ (0 : Fin 2) eInv = I.δ (1 : Fin 2) (SSet.yonedaEquiv (𝟙 I)) := by
    have h := congrArg (fun z : A _⦋0⦌ ↦ SSet.opObjEquiv (ULift.down z)) J.inv.src_eq
    exact (δ_opObjEquiv (X := I) (0 : Fin 2) (ULift.down J.inv.edge)).trans
      (h.trans ((δ_opObjEquiv (X := I) (1 : Fin 2)
        (SSet.opObjEquiv.symm (SSet.yonedaEquiv (𝟙 I)))).symm.trans
          (congrArg (I.δ (1 : Fin 2)) (Equiv.apply_symm_apply _ _))))
  have hs : eInv 0 = 1 := congrArg (fun z : I _⦋0⦌ ↦ z 0) h0
  have ht : eInv 1 = 0 := congrArg (fun z : I _⦋0⦌ ↦ z 0) h1
  have hle := stdSimplex.monotone_apply eInv (by decide : (0 : Fin 2) ≤ 1)
  change eInv 0 ≤ eInv 1 at hle
  rw [hs, ht] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-- Both original edges lie over the same nonidentity indexing arrow.
Only the edge with degenerate terminal value is coCartesian. The diagram
nerve targets `HigherToposTheory.catInfinity` with the expected vertices
and edge, `IsCartesianClassifiedBy` holds for `strictQuasicategoryDiagramOppositeNerve F`,
and fails for the constant point diagram `constPt`. -/
example : ∃ e g : I ⟶ relativeNerve F,
    e ≫ relativeNerveProjection F = SSet.yonedaEquiv.symm baseChain ∧
    g ≫ relativeNerveProjection F = SSet.yonedaEquiv.symm baseChain ∧
    IsCocartesianEdge (relativeNerveProjection F) e ∧
    ¬ IsCocartesianEdge (relativeNerveProjection F) g ∧
    catInfinity.vertexEquiv
      ((strictQuasicategoryDiagramNerve F valuesQuasicategory).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (0 : Fin 2)))) = ⟨P, valuesQuasicategory 0⟩ ∧
    catInfinity.vertexEquiv
      ((strictQuasicategoryDiagramNerve F valuesQuasicategory).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (1 : Fin 2)))) = ⟨I, valuesQuasicategory 1⟩ ∧
    catInfinity.edgeEquiv ⟨P, valuesQuasicategory 0⟩ ⟨I, valuesQuasicategory 1⟩
      (strictQuasicategoryDiagramNerveEdge F valuesQuasicategory
        (homOfLE (by decide : (0 : Fin 2) ≤ 1))) = stdSimplex.δ (1 : Fin 2) ∧
    IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection F)))
      (strictQuasicategoryDiagramOppositeNerve F valuesQuasicategory) ∧
    ¬ IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection F)))
      (strictQuasicategoryDiagramOppositeNerve constPt constPt_quasicategory) := by
  let c := stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)
  have hc : stdSimplex.δ (1 : Fin 2) ≫ c = stdSimplex.δ (1 : Fin 2) := by
    rw [← Category.assoc,
      CosimplicialObject.δ_comp_σ_succ' stdSimplex (show (0 : Fin 1).succ = 1 from rfl),
      Category.id_comp]
  let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : P ⟶ I)
  have hx : SSet.yonedaEquiv c = I.σ (0 : Fin 1) x := by
    exact stdSimplex.yonedaEquiv_σ_comp _ _
  have hi : Nonempty (Edge.mk' (SSet.yonedaEquiv c)).InvStruct := by
    refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
    rw [Edge.mk'_edge, hx]
    rfl
  let e := originalEdge c hc
  let g := originalEdge (𝟙 I) (Category.comp_id _)
  obtain ⟨_, hEdge, hClassifies⟩ := relativeNerve_quasicategoryDiagram F valuesQuasicategory
  refine ⟨e, g, originalEdge_projection _ _, originalEdge_projection _ _, ?_, ?_,
    strictQuasicategoryDiagramNerve_vertex F valuesQuasicategory 0,
    strictQuasicategoryDiagramNerve_vertex F valuesQuasicategory 1,
    strictQuasicategoryDiagramNerve_edge F valuesQuasicategory
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)),
    hClassifies, not_classified_by_constPt⟩
  · exact (hEdge e).2 ((originalEdge_target_test _ _).2 hi)
  · intro h
    exact identityEdge_not_equivalence ((originalEdge_target_test _ _).1 ((hEdge g).1 h))

/-! ### A variance-detecting witness

The values `Δ[0]` and `Δ[1]` above are isomorphic to their opposites. The
constant diagram on `Fin 2` at the nerve of the poset `a ≤ t ≥ b` is not: that
nerve has a greatest vertex but no least one. For this diagram the literal
coCartesian clause of HTT Definition 3.3.2.2, which asks `N(f)ᵒᵖ` to classify
`pᵒᵖ`, fails, while `strictQuasicategoryDiagramOppositeNerve` does classify it
(source erratum, Hub #3655). -/

/-- If one map classifies the lifted opposite relative nerves of `G₁` and of `G₂`,
their opposite values at `1` have equivalent homotopy categories. -/
private theorem common_classifier (G₁ G₂ : Fin 2 ⥤ SSet.{0})
    (b₀ : ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))).op ⟶ ambientOppositeCatInfinity.{0})
    (c₁ : IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection G₁))) b₀)
    (c₂ : IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection G₂))) b₀) :
    ∃ H : ((SSet.uliftFunctor.{1, 0}).obj (G₁.obj 1).op).HomotopyCategory ⥤
      ((SSet.uliftFunctor.{1, 0}).obj (G₂.obj 1).op).HomotopyCategory, H.IsEquivalence := by
  obtain ⟨hp, e, he⟩ := c₁
  obtain ⟨hp₀, e₀, he₀⟩ := c₂
  let E := (Over.pullback (MarkedSSet.sharp.map b₀)).obj ambientMarkedUniversalProjection.{0}
  have hE : MarkedSSet.markedAnodyne.rlp E.hom :=
    MarkedSSet.markedAnodyne.rlp.of_isPullback
      (IsPullback.of_hasPullback ambientMarkedUniversalProjection.{0}.hom (MarkedSSet.sharp.map b₀))
      rlp_markedAnodyne_ambientMarkedUniversalProjection
  obtain ⟨hEq, hEm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural E.left E.hom.hom).1 hE
  let eNat : E ≅ MarkedSSetOver.mk (MarkedSSet.natural E.hom.hom hEq) E.hom.hom :=
    Over.isoMk (eqToIso hEm) (by
      apply MarkedSSet.hom_ext
      have hu : (eqToHom hEm).hom = 𝟙 E.left.obj := by
        change MarkedSSet.forget.map (eqToHom hEm) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hEm).hom ≫ E.hom.hom = E.hom.hom
      exact (congrArg (· ≫ E.hom.hom) hu).trans (Category.id_comp _))
  let W := MarkedSSet.cartesianEquivalences (((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))).op)
  let e' := e ≫ eNat.hom
  have he' : MarkedSSet.IsCartesianEquivalence e' :=
    W.comp_mem _ _ he (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom)
  let e₀' := e₀ ≫ eNat.hom
  have he₀' : MarkedSSet.IsCartesianEquivalence e₀' :=
    W.comp_mem _ _ he₀ (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom)
  let v₁ : (Δ[0] : SSet.{1}) ⟶ ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))).op :=
    (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{1, 0}).map (ordinaryOppositeNervePoint (1 : Fin 2))
  obtain ⟨r, hL, hR⟩ := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse hp hEq e').1 he'
  have hfib := MarkedSSet.isCategoricalEquivalence_vertexFiber_of_strongInverse v₁ e' r hL hR
  obtain ⟨r₀, hL₀, hR₀⟩ := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse
    hp₀ hEq e₀').1 he₀'
  have hfib₀ := MarkedSSet.isCategoricalEquivalence_vertexFiber_of_strongInverse v₁ e₀' r₀ hL₀ hR₀
  have mkFiberIso (G : Fin 2 ⥤ SSet.{0}) :
      pullback (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection G))) v₁ ≅
        (SSet.uliftFunctor.{1, 0}).obj (G.obj 1).op := by
    let : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{1, 0} := by
      unfold SSet.uliftFunctor; infer_instance
    have hsq : IsPullback
        ((SSet.uliftFunctor.{1, 0}).map (pullback.fst (SSet.opFunctor.map (relativeNerveProjection G))
          (ordinaryOppositeNervePoint (1 : Fin 2))))
        ((SSet.uliftFunctor.{1, 0}).map (pullback.snd (SSet.opFunctor.map (relativeNerveProjection G))
          (ordinaryOppositeNervePoint (1 : Fin 2))) ≫
            (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋0⦌).hom)
        (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection G))) v₁ := by
      refine ((IsPullback.of_hasPullback (SSet.opFunctor.map (relativeNerveProjection G))
        (ordinaryOppositeNervePoint (1 : Fin 2))).map (SSet.uliftFunctor.{1, 0})).of_iso
        (Iso.refl _) (Iso.refl _)
        (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋0⦌) (Iso.refl _)
        (Category.id_comp _).symm (Category.id_comp _).symm (Category.id_comp _).symm ?_
      change SSet.uliftFunctor.map (ordinaryOppositeNervePoint 1) ≫ 𝟙 _ = _
      dsimp only [v₁]
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
    exact hsq.isoPullback.symm ≪≫
      (SSet.uliftFunctor.{1, 0}).mapIso (ordinaryOppositeRelativeNerveFiberIso G 1).symm
  let := (SimplicialMap.IsCategoricalEquivalence.of_isIso
    (mkFiberIso G₁).inv).isEquivalence_mapHomotopyCategory
  let := hfib.isEquivalence_mapHomotopyCategory
  let := hfib₀.isEquivalence_mapHomotopyCategory
  let := (SimplicialMap.IsCategoricalEquivalence.of_isIso
    (mkFiberIso G₂).hom).isEquivalence_mapHomotopyCategory
  exact ⟨mapHomotopyCategory (mkFiberIso G₁).inv ⋙
      mapHomotopyCategory (baseChangeMap (r := e'.left.hom)
        (congrArg MarkedSSet.Hom.hom (Over.w e')) v₁) ⋙
      (mapHomotopyCategory (baseChangeMap (r := e₀'.left.hom)
        (congrArg MarkedSSet.Hom.hom (Over.w e₀')) v₁)).inv ⋙
      mapHomotopyCategory (mkFiberIso G₂).hom, inferInstance⟩

/-- The poset `a ≤ t ≥ b`: a greatest element and no least element. -/
private abbrev Wedge := {x : Bool × Bool // x ≠ (false, false)}
private abbrev wedgeNerve : SSet.{0} := nerve Wedge
private abbrev wedgeTop : Wedge := ⟨(true, true), by decide⟩
private abbrev WedgeOp : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj wedgeNerve.op
private abbrev WedgeOpOp : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj wedgeNerve.op.op
private def valOp (x : WedgeOp _⦋0⦌) : Wedge := nerveEquiv (SSet.opObjEquiv x.down)
private def valOpOp (x : WedgeOpOp _⦋0⦌) : Wedge :=
  nerveEquiv (SSet.opObjEquiv (SSet.opObjEquiv x.down))

private theorem le_of_edgeOp {x y : WedgeOp _⦋0⦌} (e : Edge x y) : valOp y ≤ valOp x := by
  let s : ComposableArrows Wedge 1 := SSet.opObjEquiv e.edge.down
  have h1 : valOp x = s.obj 1 := by
    rw [← e.src_eq]
    exact (congrArg nerveEquiv (δ_opObjEquiv (X := wedgeNerve) (0 : Fin 2) e.edge.down)).symm
  have h0 : valOp y = s.obj 0 := by
    rw [← e.tgt_eq]
    exact (congrArg nerveEquiv (δ_opObjEquiv (X := wedgeNerve) (1 : Fin 2) e.edge.down)).symm
  rw [h0, h1]
  exact leOfHom (s.map (homOfLE (by decide)))

private theorem le_of_homOp {x y : WedgeOp.HomotopyCategory} (f : x ⟶ y) :
    valOp (HomotopyCategory.objEquiv y) ≤ valOp (HomotopyCategory.objEquiv x) := by
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact le_of_edgeOp e
  | comp _ _ h g => exact g.trans h

private abbrev wedgeDiag : Fin 2 ⥤ SSet.{0} := (Functor.const (Fin 2)).obj wedgeNerve

private theorem wedgeDiag_quasicategory (c : Fin 2) : (wedgeDiag.obj c).Quasicategory :=
  (inferInstance : (nerve Wedge).Quasicategory)

private def vOpOp (p : Wedge) : WedgeOpOp _⦋0⦌ :=
  ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (nerveEquiv.symm p)))

private theorem exists_edgeOpOp (p : Wedge) : Nonempty (Edge (vOpOp p) (vOpOp wedgeTop)) := by
  have h : p ≤ wedgeTop := by revert p; decide
  refine ⟨Edge.mk (ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm
    (ComposableArrows.mk₁ (homOfLE h) : wedgeNerve _⦋1⦌)))) ?_ ?_⟩
  · apply ULift.ext; apply SSet.opObjEquiv.injective; apply SSet.opObjEquiv.injective
    apply nerveEquiv.injective
    rfl
  · apply ULift.ext; apply SSet.opObjEquiv.injective; apply SSet.opObjEquiv.injective
    apply nerveEquiv.injective
    rfl

/-- The literal coCartesian clause of HTT Definition 3.3.2.2 fails for the wedge
diagram: the opposite of its nerve does not classify the lifted opposite relative
nerve, which `strictQuasicategoryDiagramOppositeNerve` does classify. -/
example : ¬ IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection wedgeDiag)))
      (SSet.opFunctor.map (strictQuasicategoryDiagramNerve wedgeDiag wedgeDiag_quasicategory) ≫
        catInfinity.oppositeIso.{0}.hom) ∧
    IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{1, 0}).map (relativeNerveProjection wedgeDiag)))
      (strictQuasicategoryDiagramOppositeNerve wedgeDiag wedgeDiag_quasicategory) := by
  refine ⟨fun h ↦ ?_, (relativeNerve_quasicategoryDiagram wedgeDiag wedgeDiag_quasicategory).2.2⟩
  obtain ⟨H, hH⟩ := common_classifier wedgeDiag (wedgeDiag ⋙ SSet.opFunctor) _ h
    (isCartesianClassifiedBy_opposite_relativeNerve_opDiagram wedgeDiag wedgeDiag_quasicategory)
  let H : WedgeOp.HomotopyCategory ⥤ WedgeOpOp.HomotopyCategory := H
  let : H.IsEquivalence := hH
  let x := H.objPreimage (HomotopyCategory.mk (vOpOp wedgeTop))
  have key (z : WedgeOp.HomotopyCategory) :
      valOp (HomotopyCategory.objEquiv x) ≤ valOp (HomotopyCategory.objEquiv z) := by
    let y := HomotopyCategory.objEquiv (H.obj z)
    have hy : y = vOpOp (valOpOp y) := by
      apply ULift.ext; apply SSet.opObjEquiv.injective; apply SSet.opObjEquiv.injective
      exact (nerveEquiv.symm_apply_apply _).symm
    obtain ⟨e⟩ := exists_edgeOpOp (valOpOp y)
    have m : H.obj z ⟶ HomotopyCategory.mk (vOpOp wedgeTop) :=
      eqToHom (congrArg HomotopyCategory.mk hy) ≫ HomotopyCategory.homMk e
    exact le_of_homOp (H.preimage (m ≫ (H.objObjPreimageIso _).inv))
  have key' (p : Wedge) : valOp (HomotopyCategory.objEquiv x) ≤ p :=
    key (HomotopyCategory.mk (ULift.up (SSet.opObjEquiv.symm (nerveEquiv.symm p))))
  have : ∀ q : Wedge, ¬ ∀ p : Wedge, q ≤ p := by decide
  exact this _ key'
