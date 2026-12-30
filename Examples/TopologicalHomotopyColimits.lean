module

import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter1.TopologicalHomotopyColimits
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import Mathlib.Topology.UnitInterval

/-!
# Moving examples for HTT Remark 1.2.13.6

Witnesses for `HigherToposTheory.Chapter1.TopologicalHomotopyColimits` on a
topological category `targetTopCat` with three objects (`left0`, `left1`, `sink`)
and a non-discrete topological mapping space `unitInterval` (`[0, 1]`) from
`{left0, left1}` to `sink` (with no maps back):

* A non-constant topological diagram `diagram : chaoticTwo ⟶ targetTopCat`
  (`diagram.obj .a = .left0 ≠ .left1 = diagram.obj .b`) admits both a positive
  homotopy colimit witness (`colimitCocone`, apex `.left1`) and a positive
  homotopy limit witness (`limitCone`, apex `.left0`), verified in both the
  `IsColimitDiagram`/`IsLimitDiagram` and Definition 1.2.13.4
  `IsHInitial`/`IsHFinal` readings.
* Continuous moving families `nonColimitCocone t` and `nonLimitCone t` indexed by
  `t : unitInterval` (with distinct legs at `t = 0` and `t = 1`) fail to be
  colimit/limit diagrams and fail to exhibit homotopy colimits/limits.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory HigherToposTheory.TopologicalJoin
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Simplicial CategoryTheory.Prod

namespace Examples.TopologicalHomotopyColimits

private inductive IndexObj : Type where
  | a
  | b

private inductive TargetObj : Type where
  | left0
  | left1
  | sink

private inductive ArrowObj : Type where
  | src
  | tgt

noncomputable section

set_option backward.isDefEq.respectTransparency false

private instance : IsEmpty (emptySpace.{0}).obj :=
  inferInstanceAs (IsEmpty PEmpty.{1})

/-! ### Edge isomorphism helpers -/

private theorem yonedaEquiv_δ_comp {X : SSet.{0}} (i : Fin 2) (f : (Δ[1] : SSet.{0}) ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = X.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.yonedaEquiv (𝟙 Δ[1]))

private theorem isIso_homMk_of_edge_eq {X : SSet.{0}} {a b a' b' : X _⦋0⦌}
    (e : X.Edge a b) (e' : X.Edge a' b') (h : e.edge = e'.edge)
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk e') := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  subst ha hb
  exact (SSet.Edge.ext h) ▸ he

private theorem isIso_homMk_map {X Y : SSet.{0}} (f : X ⟶ Y) (e : X _⦋1⦌)
    (h : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e))) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (f.app (op ⦋1⦌) e))) := by
  have hMap : IsIso ((mapHomotopyCategory f).map (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e))) :=
    (mapHomotopyCategory f).map_isIso _
  rw [mapHomotopyCategory_map_homMk] at hMap
  exact isIso_homMk_of_edge_eq ((SSet.Edge.mk' e).map f) (SSet.Edge.mk' (f.app (op ⦋1⦌) e)) rfl hMap

private theorem opEdge_id_aux {X : SSet.{0}} (x : X _⦋0⦌) :
    opEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv (X := X).symm x) := by
  apply SSet.Edge.ext
  simp only [opEdge_edge, SSet.Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
    show (0 : Fin 1).rev = 0 from rfl]

private def opTriangleAux {X : SSet.{0}} {x y z : X _⦋0⦌}
    {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h) :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex)
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge])

private def unopTriangleAux {X : SSet.{0}} {x y z : X _⦋0⦌}
    {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) :
    SSet.Edge.CompStruct f g h :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv t.simplex)
    (by simp only [SSet.δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge, Equiv.apply_symm_apply])
    (by simp only [SSet.δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge, Equiv.apply_symm_apply])
    (by simp only [SSet.δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge, Equiv.apply_symm_apply])

private theorem isIso_homMk_opEdge_iff {X : SSet.{0}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk (opEdge e)) ↔ IsIso (SSet.HomotopyCategory.homMk e) := by
  have : X.op.Quasicategory := quasicategory_op
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  constructor
  · rintro ⟨invData⟩
    let inverse : X.Edge y x := SSet.Edge.mk (SSet.opObjEquiv invData.inv.edge)
      (by simp [SSet.δ_opObjEquiv, invData.inv.tgt_eq])
      (by simp [SSet.δ_opObjEquiv, invData.inv.src_eq])
    have hi : opEdge inverse = invData.inv := SSet.Edge.ext (Equiv.symm_apply_apply _ _)
    exact ⟨⟨inverse, unopTriangleAux (by simpa only [hi, opEdge_id_aux] using invData.invHomId),
      unopTriangleAux (by simpa only [hi, opEdge_id_aux] using invData.homInvId)⟩⟩
  · rintro ⟨invData⟩
    exact ⟨⟨opEdge invData.inv,
      by simpa only [opEdge_id_aux] using opTriangleAux invData.invHomId,
      by simpa only [opEdge_id_aux] using opTriangleAux invData.homInvId⟩⟩

private theorem isIso_homMk_op_iff {X : SSet.{0}} [X.Quasicategory] (e : X.op _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (X := X.op) e)) ↔
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (X := X) (SSet.opObjEquiv e))) := by
  have h := isIso_homMk_opEdge_iff (SSet.Edge.mk' (X := X) (SSet.opObjEquiv e))
  have hEdge : (opEdge (SSet.Edge.mk' (X := X) (SSet.opObjEquiv e))).edge =
      (SSet.Edge.mk' (X := X.op) e).edge :=
    SSet.opObjEquiv.symm_apply_apply e
  exact ⟨fun he ↦ h.1 (isIso_homMk_of_edge_eq _ _ hEdge.symm he),
    fun he ↦ isIso_homMk_of_edge_eq _ _ hEdge (h.2 he)⟩

/-! ### Chaotic two-object topological index -/

private instance : SmallCategory IndexObj where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private def indexObjTerminal : IsTerminal (IndexObj.a : IndexObj) :=
  IsTerminal.ofUniqueHom (fun _ ↦ PUnit.unit) (fun _ _ ↦ rfl)

private def chaoticTwo : TopologicalCategory.{0, 0} where
  Obj := IndexObj
  enrichment :=
    { Hom := fun _ _ ↦ cgPoint
      id := fun _ ↦ cgPointIsTerminal.from _
      comp := fun _ _ _ ↦ cgPointIsTerminal.from _
      id_comp := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      comp_id := fun _ _ ↦ cgPointIsTerminal.hom_ext _ _
      assoc := fun _ _ _ _ ↦ cgPointIsTerminal.hom_ext _ _ }

private def cgSingPointIsTerminal : IsTerminal (cgSingular.obj cgPoint.{0}) :=
  cgPointIsTerminal.isTerminalObj cgSingular

private def topologicalNerveChaoticTwoIso :
    topologicalNerve chaoticTwo ≅ nerve IndexObj :=
  NatIso.ofComponents (fun n ↦
    { hom := TypeCat.ofHom fun G ↦ ComposableArrows.mkOfObjOfMapSucc
        (fun i ↦ G.obj (SimplicialThickening.mk (ULift.up i))) (fun _ ↦ PUnit.unit)
      inv := TypeCat.ofHom fun σ ↦
        { obj := fun i ↦ σ.obj i.as.down
          map := fun _ _ ↦ cgSingPointIsTerminal.from _
          map_id := fun _ ↦ cgSingPointIsTerminal.hom_ext _ _
          map_comp := fun _ _ _ ↦ cgSingPointIsTerminal.hom_ext _ _ }
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro G
        refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
        exact cgSingPointIsTerminal.hom_ext _ _
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro σ
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl) })
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro G
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ rfl))

private theorem isWeaklyContractible_topologicalNerve_chaoticTwo :
    IsWeaklyContractible (topologicalNerve chaoticTwo) :=
  (isWeaklyContractible_iff_of_iso topologicalNerveChaoticTwoIso).2
    (isWeaklyContractible_nerve_of_isTerminal indexObjTerminal)

private theorem isIso_edge_nerve_indexObj (e : (nerve IndexObj) _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  let x : IndexObj := e.obj ⟨0, by simp⟩
  let y : IndexObj := e.obj ⟨1, by simp⟩
  have hSrc : (nerve IndexObj).δ 1 e = nerveEquiv.symm x :=
    ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi)
  have hTgt : (nerve IndexObj).δ 0 e = nerveEquiv.symm y :=
    ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi)
  let e' : (nerve IndexObj).Edge (nerveEquiv.symm x) (nerveEquiv.symm y) :=
    SSet.Edge.mk e hSrc hTgt
  let invEdge : (nerve IndexObj).Edge (nerveEquiv.symm y) (nerveEquiv.symm x) :=
    SSet.Edge.mk (ComposableArrows.mk₁ (PUnit.unit : y ⟶ x))
      (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi))
      (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi))
  have hInv : IsIso (SSet.HomotopyCategory.homMk e') := by
    refine (isIso_homMk_iff_nonempty_invStruct e').2 ⟨⟨invEdge, ?_, ?_⟩⟩
    · exact SSet.Edge.CompStruct.mk
        (ComposableArrows.mk₂ (PUnit.unit : x ⟶ y) (PUnit.unit : y ⟶ x))
        (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ rfl))
        (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ rfl))
        (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ rfl))
    · exact SSet.Edge.CompStruct.mk
        (ComposableArrows.mk₂ (PUnit.unit : y ⟶ x) (PUnit.unit : x ⟶ y))
        (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ rfl))
        (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ rfl))
        (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ rfl))
  exact isIso_homMk_of_edge_eq e' (SSet.Edge.mk' e) rfl hInv

private theorem isIso_edge_topologicalNerve_chaoticTwo (e : (topologicalNerve chaoticTwo) _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  have h := isIso_homMk_map topologicalNerveChaoticTwoIso.inv
    (topologicalNerveChaoticTwoIso.hom.app (op ⦋1⦌) e)
    (isIso_edge_nerve_indexObj _)
  have hEq : topologicalNerveChaoticTwoIso.inv.app (op ⦋1⦌)
      (topologicalNerveChaoticTwoIso.hom.app (op ⦋1⦌) e) = e :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app topologicalNerveChaoticTwoIso.hom_inv_id (op ⦋1⦌)) e
  exact isIso_homMk_of_edge_eq (SSet.Edge.mk' _) (SSet.Edge.mk' e) hEq h

private theorem isWeaklyContractible_simplicialNerve_chaoticTwoOp :
    IsWeaklyContractible
      (SimplicialNerve (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ) := by
  have e := simplicialNerveOppositeIso
    (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
  exact (isWeaklyContractible_iff_of_iso e.symm).2
    ((isWeaklyContractible_op_iff (topologicalNerve chaoticTwo)).2
      isWeaklyContractible_topologicalNerve_chaoticTwo)

private theorem isIso_edge_simplicialNerve_chaoticTwoOp
    (e : (SimplicialNerve (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ) _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  have : (SimplicialNerve (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))).Quasicategory :=
    topologicalNerve_quasicategory chaoticTwo
  let eIso := simplicialNerveOppositeIso
    (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
  have hOp : IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (X := (topologicalNerve chaoticTwo).op) (eIso.inv.app (op ⦋1⦌) e))) :=
    (isIso_homMk_op_iff _).2 (isIso_edge_topologicalNerve_chaoticTwo _)
  have h := isIso_homMk_map eIso.hom (eIso.inv.app (op ⦋1⦌) e) hOp
  have hEq : eIso.hom.app (op ⦋1⦌) (eIso.inv.app (op ⦋1⦌) e) = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eIso.inv_hom_id (op ⦋1⦌)) e
  exact isIso_homMk_of_edge_eq (SSet.Edge.mk' _) (SSet.Edge.mk' e) hEq h

/-! ### Target topological category with non-discrete `[0, 1]` hom spaces -/

private def cgUnitInterval : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of unitInterval, isWeakHausdorff_of_t2 unitInterval⟩

private def cgIntervalPoint (t : unitInterval) :
    𝟙_ CompactlyGeneratedWeakHausdorff.{0} ⟶ cgUnitInterval :=
  cgHom (ContinuousMap.const _ t)

private def targetHom (x y : TargetObj) : CompactlyGeneratedWeakHausdorff.{0} :=
  match x, y with
  | .left0, .left0 => cgPoint
  | .left0, .left1 => cgPoint
  | .left1, .left0 => cgPoint
  | .left1, .left1 => cgPoint
  | .sink, .sink => cgPoint
  | .left0, .sink => cgUnitInterval
  | .left1, .sink => cgUnitInterval
  | .sink, .left0 => emptySpace
  | .sink, .left1 => emptySpace

private def emptyLeftTensorIsInitial (A : CompactlyGeneratedWeakHausdorff.{0}) :
    IsInitial (emptySpace.{0} ⊗ A) :=
  have : IsEmpty (emptySpace.{0} ⊗ A).obj := ⟨fun p ↦ PEmpty.elim p.1⟩
  isInitialOfIsEmpty (emptySpace.{0} ⊗ A)

private def emptyRightTensorIsInitial (A : CompactlyGeneratedWeakHausdorff.{0}) :
    IsInitial (A ⊗ emptySpace.{0}) :=
  have : IsEmpty (A ⊗ emptySpace.{0}).obj := ⟨fun p ↦ PEmpty.elim p.2⟩
  isInitialOfIsEmpty (A ⊗ emptySpace.{0})

private def targetComp (x y z : TargetObj) : targetHom x y ⊗ targetHom y z ⟶ targetHom x z :=
  match x, y, z with
  | .left0, .left0, .left0 => cgPointIsTerminal.from _
  | .left0, .left0, .left1 => cgPointIsTerminal.from _
  | .left0, .left1, .left0 => cgPointIsTerminal.from _
  | .left0, .left1, .left1 => cgPointIsTerminal.from _
  | .left1, .left0, .left0 => cgPointIsTerminal.from _
  | .left1, .left0, .left1 => cgPointIsTerminal.from _
  | .left1, .left1, .left0 => cgPointIsTerminal.from _
  | .left1, .left1, .left1 => cgPointIsTerminal.from _
  | .sink, .sink, .sink => cgPointIsTerminal.from _
  | .left0, .left0, .sink => snd cgPoint cgUnitInterval
  | .left0, .left1, .sink => snd cgPoint cgUnitInterval
  | .left1, .left0, .sink => snd cgPoint cgUnitInterval
  | .left1, .left1, .sink => snd cgPoint cgUnitInterval
  | .left0, .sink, .sink => fst cgUnitInterval cgPoint
  | .left1, .sink, .sink => fst cgUnitInterval cgPoint
  | .left0, .sink, .left0 => (emptyRightTensorIsInitial _).to _
  | .left0, .sink, .left1 => (emptyRightTensorIsInitial _).to _
  | .left1, .sink, .left0 => (emptyRightTensorIsInitial _).to _
  | .left1, .sink, .left1 => (emptyRightTensorIsInitial _).to _
  | .sink, .left0, .left0 => (emptyLeftTensorIsInitial _).to _
  | .sink, .left0, .left1 => (emptyLeftTensorIsInitial _).to _
  | .sink, .left1, .left0 => (emptyLeftTensorIsInitial _).to _
  | .sink, .left1, .left1 => (emptyLeftTensorIsInitial _).to _
  | .sink, .sink, .left0 => (emptyRightTensorIsInitial _).to _
  | .sink, .sink, .left1 => (emptyRightTensorIsInitial _).to _
  | .sink, .left0, .sink => (emptyLeftTensorIsInitial _).to _
  | .sink, .left1, .sink => (emptyLeftTensorIsInitial _).to _

private theorem emptyTriple1_hom_ext {B C D : CompactlyGeneratedWeakHausdorff.{0}}
    (f g : emptySpace.{0} ⊗ (B ⊗ C) ⟶ D) : f = g :=
  have : IsEmpty (emptySpace.{0} ⊗ (B ⊗ C)).obj := ⟨fun p ↦ PEmpty.elim p.1⟩
  (isInitialOfIsEmpty (emptySpace.{0} ⊗ (B ⊗ C))).hom_ext f g

private theorem emptyTriple2_hom_ext {A C D : CompactlyGeneratedWeakHausdorff.{0}}
    (f g : A ⊗ (emptySpace.{0} ⊗ C) ⟶ D) : f = g :=
  have : IsEmpty (A ⊗ (emptySpace.{0} ⊗ C)).obj := ⟨fun p ↦ PEmpty.elim p.2.1⟩
  (isInitialOfIsEmpty (A ⊗ (emptySpace.{0} ⊗ C))).hom_ext f g

private theorem emptyTriple3_hom_ext {A B D : CompactlyGeneratedWeakHausdorff.{0}}
    (f g : A ⊗ (B ⊗ emptySpace.{0}) ⟶ D) : f = g :=
  have : IsEmpty (A ⊗ (B ⊗ emptySpace.{0})).obj := ⟨fun p ↦ PEmpty.elim p.2.2⟩
  (isInitialOfIsEmpty (A ⊗ (B ⊗ emptySpace.{0}))).hom_ext f g

private def targetTopCat : TopologicalCategory.{0, 0} where
  Obj := TargetObj
  enrichment :=
    { Hom := targetHom
      id := fun x ↦ match x with
        | .left0 => cgPointIsTerminal.from _
        | .left1 => cgPointIsTerminal.from _
        | .sink => cgPointIsTerminal.from _
      comp := targetComp
      id_comp := fun x y ↦ by
        cases x <;> cases y <;>
          first
          | exact cgPointIsTerminal.hom_ext _ _
          | exact (isInitialOfIsEmpty emptySpace.{0}).hom_ext _ _
          | (dsimp only [targetHom, targetComp];
             rw [CartesianMonoidalCategory.whiskerRight_snd,
               CartesianMonoidalCategory.leftUnitor_inv_snd])
      comp_id := fun x y ↦ by
        cases x <;> cases y <;>
          first
          | exact cgPointIsTerminal.hom_ext _ _
          | exact (isInitialOfIsEmpty emptySpace.{0}).hom_ext _ _
          | (dsimp only [targetHom, targetComp];
             rw [CartesianMonoidalCategory.whiskerLeft_fst,
               CartesianMonoidalCategory.rightUnitor_inv_fst])
      assoc := fun w x y z ↦ by
        cases z with
        | left0 =>
          cases w with
          | left0 | left1 => exact cgPointIsTerminal.hom_ext _ _
          | sink =>
            cases x <;> cases y
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple2_hom_ext _ _
            · exact emptyTriple2_hom_ext _ _
            · exact emptyTriple3_hom_ext _ _
        | left1 =>
          cases w with
          | left0 | left1 => exact cgPointIsTerminal.hom_ext _ _
          | sink =>
            cases x <;> cases y
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple1_hom_ext _ _
            · exact emptyTriple2_hom_ext _ _
            · exact emptyTriple2_hom_ext _ _
            · exact emptyTriple3_hom_ext _ _
        | sink =>
          cases w with
          | sink => exact cgPointIsTerminal.hom_ext _ _
          | left0 | left1 =>
            cases x <;> cases y
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_snd,
                CartesianMonoidalCategory.associator_inv_snd,
                CartesianMonoidalCategory.whiskerLeft_snd]
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_snd,
                CartesianMonoidalCategory.associator_inv_snd,
                CartesianMonoidalCategory.whiskerLeft_snd]
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_fst,
                CartesianMonoidalCategory.associator_inv_fst_snd,
                CartesianMonoidalCategory.whiskerLeft_snd]
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_snd,
                CartesianMonoidalCategory.associator_inv_snd,
                CartesianMonoidalCategory.whiskerLeft_snd]
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_snd,
                CartesianMonoidalCategory.associator_inv_snd,
                CartesianMonoidalCategory.whiskerLeft_snd]
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_fst,
                CartesianMonoidalCategory.associator_inv_fst_snd,
                CartesianMonoidalCategory.whiskerLeft_snd]
            · exact emptyTriple2_hom_ext _ _
            · exact emptyTriple2_hom_ext _ _
            · dsimp only [targetHom, targetComp]
              rw [CartesianMonoidalCategory.whiskerRight_fst,
                CartesianMonoidalCategory.associator_inv_fst_fst,
                CartesianMonoidalCategory.whiskerLeft_fst] }

/-! ### Obstruction functor to the walking arrow `ArrowObj` -/

private def arrowCatHom (i j : ArrowObj) : Type :=
  match i, j with
  | .src, .src => PUnit
  | .src, .tgt => PUnit
  | .tgt, .tgt => PUnit
  | .tgt, .src => PEmpty

private instance (i j : ArrowObj) : Subsingleton (arrowCatHom i j) :=
  ⟨fun f g ↦ by
    cases i <;> cases j
    · rfl
    · rfl
    · exact PEmpty.elim f
    · rfl⟩

private instance : SmallCategory ArrowObj where
  Hom := arrowCatHom
  id x := match x with
    | .src => PUnit.unit
    | .tgt => PUnit.unit
  comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PEmpty.elim g
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · exact PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private instance (i j : ArrowObj) : Subsingleton (i ⟶ j) :=
  inferInstanceAs (Subsingleton (arrowCatHom i j))

private def arrowHom (i j : ArrowObj) : CompactlyGeneratedWeakHausdorff.{0} :=
  match i, j with
  | .src, .src => cgPoint
  | .src, .tgt => cgPoint
  | .tgt, .tgt => cgPoint
  | .tgt, .src => emptySpace

private def arrowComp (i j k : ArrowObj) : arrowHom i j ⊗ arrowHom j k ⟶ arrowHom i k :=
  match i, j, k with
  | .src, .src, .src => cgPointIsTerminal.from _
  | .src, .src, .tgt => cgPointIsTerminal.from _
  | .src, .tgt, .src => (emptyRightTensorIsInitial _).to _
  | .src, .tgt, .tgt => cgPointIsTerminal.from _
  | .tgt, .src, .src => (emptyLeftTensorIsInitial _).to _
  | .tgt, .src, .tgt => (emptyLeftTensorIsInitial _).to _
  | .tgt, .tgt, .src => (emptyRightTensorIsInitial _).to _
  | .tgt, .tgt, .tgt => cgPointIsTerminal.from _

private def walkingArrowTopCat : TopologicalCategory.{0, 0} where
  Obj := ArrowObj
  enrichment :=
    { Hom := arrowHom
      id := fun i ↦ match i with
        | .src => cgPointIsTerminal.from _
        | .tgt => cgPointIsTerminal.from _
      comp := arrowComp
      id_comp := fun i j ↦ by
        cases i <;> cases j
        · exact cgPointIsTerminal.hom_ext _ _
        · exact cgPointIsTerminal.hom_ext _ _
        · exact (isInitialOfIsEmpty emptySpace.{0}).hom_ext _ _
        · exact cgPointIsTerminal.hom_ext _ _
      comp_id := fun i j ↦ by
        cases i <;> cases j
        · exact cgPointIsTerminal.hom_ext _ _
        · exact cgPointIsTerminal.hom_ext _ _
        · exact (isInitialOfIsEmpty emptySpace.{0}).hom_ext _ _
        · exact cgPointIsTerminal.hom_ext _ _
      assoc := fun i j k l ↦ by
        cases i <;> cases l
        · exact cgPointIsTerminal.hom_ext _ _
        · exact cgPointIsTerminal.hom_ext _ _
        · cases j <;> cases k
          · exact emptyTriple1_hom_ext _ _
          · exact emptyTriple1_hom_ext _ _
          · exact emptyTriple2_hom_ext _ _
          · exact emptyTriple3_hom_ext _ _
        · exact cgPointIsTerminal.hom_ext _ _ }

private def targetToWalkingArrow : targetTopCat ⟶ walkingArrowTopCat where
  obj x := match x with
    | .left0 => .src
    | .left1 => .src
    | .sink => .tgt
  map x y := by
    cases x <;> cases y
    · exact cgPointIsTerminal.from _
    · exact cgPointIsTerminal.from _
    · exact cgPointIsTerminal.from _
    · exact cgPointIsTerminal.from _
    · exact cgPointIsTerminal.from _
    · exact cgPointIsTerminal.from _
    · exact (isInitialOfIsEmpty emptySpace.{0}).to _
    · exact (isInitialOfIsEmpty emptySpace.{0}).to _
    · exact cgPointIsTerminal.from _
  map_id x := by cases x <;> exact cgPointIsTerminal.hom_ext _ _
  map_comp x y z := by
    cases x <;> cases y <;> cases z <;>
      first
      | exact cgPointIsTerminal.hom_ext _ _
      | exact (emptyLeftTensorIsInitial _).hom_ext _ _
      | exact (emptyRightTensorIsInitial _).hom_ext _ _

private def topologicalNerveWalkingArrowToNerve :
    topologicalNerve walkingArrowTopCat ⟶ nerve ArrowObj where
  app n := TypeCat.ofHom fun G ↦ ComposableArrows.mkOfObjOfMapSucc
    (fun i ↦ G.obj (SimplicialThickening.mk (ULift.up i)))
    (fun i ↦ by
      have hne : Nonempty ((arrowHom (G.obj (SimplicialThickening.mk (ULift.up i.castSucc)))
          (G.obj (SimplicialThickening.mk (ULift.up i.succ)))).obj) := by
        have hle : ULift.up.{0} i.castSucc ≤ ULift.up.{0} i.succ := Fin.castSucc_le_succ i
        let v := (G.map (SimplicialThickening.mk (ULift.up i.castSucc))
          (SimplicialThickening.mk (ULift.up i.succ))).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (SimplicialThickening.Path.Icc hle))
        let y := (cgSingularIso.hom.app _).app (op ⦋0⦌) v
        exact ⟨TopCat.toSSetObjEquiv _ _ y (Convexity.StdSimplex.single 0)⟩
      cases h1 : G.obj (SimplicialThickening.mk (ULift.up i.castSucc)) <;>
        cases h2 : G.obj (SimplicialThickening.mk (ULift.up i.succ))
      · exact PUnit.unit
      · exact PUnit.unit
      · rw [h1, h2] at hne
        exact PEmpty.elim hne.some
      · exact PUnit.unit)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro G
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem map_δ {X Y : SSet.{0}} (f : X ⟶ Y) (i : Fin 2) (e : X _⦋1⦌) :
    Y.δ i (f.app (op ⦋1⦌) e) = f.app (op ⦋0⦌) (X.δ i e) :=
  (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) e).symm

private theorem not_isIso_edge_to_sink (e : (topologicalNerve targetTopCat) _⦋1⦌)
    (hSrc : (topologicalNerve targetTopCat).δ 1 e =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
        TargetObj.left0)
    (hTgt : (topologicalNerve targetTopCat).δ 0 e =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
        TargetObj.sink) :
    ¬ IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  intro hIso
  let φ : topologicalNerve targetTopCat ⟶ nerve ArrowObj :=
    topologicalNerveMap targetToWalkingArrow ≫ topologicalNerveWalkingArrowToNerve
  have hPhiIso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (φ.app (op ⦋1⦌) e))) :=
    isIso_homMk_map φ e hIso
  obtain ⟨invData⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hPhiIso
  have hφ0 (x : TargetObj) :
      (φ.app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv
          (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm x)).obj
        ⟨0, by simp⟩ = targetToWalkingArrow.obj x :=
    congrArg targetToWalkingArrow.obj
      ((simplicialNerveVertexEquiv
        (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).apply_symm_apply x)
  have h0 : invData.inv.edge.obj ⟨0, by simp⟩ = ArrowObj.tgt := by
    have hδ1 : ((nerve ArrowObj).δ 1 invData.inv.edge).obj ⟨0, by simp⟩ =
        invData.inv.edge.obj ⟨0, by simp⟩ := rfl
    have hs : (nerve ArrowObj).δ 1 invData.inv.edge = (nerve ArrowObj).δ 0 (φ.app (op ⦋1⦌) e) :=
      invData.inv.src_eq
    have hnat : (nerve ArrowObj).δ 0 (φ.app (op ⦋1⦌) e) =
        φ.app (op ⦋0⦌) ((topologicalNerve targetTopCat).δ 0 e) :=
      map_δ φ 0 e
    exact hδ1.symm.trans
      ((congrArg (fun σ : ComposableArrows ArrowObj 0 ↦ σ.obj ⟨0, by simp⟩)
        (hs.trans (hnat.trans (congrArg (φ.app (op ⦋0⦌)) hTgt)))).trans (hφ0 TargetObj.sink))
  have h1 : invData.inv.edge.obj ⟨1, by simp⟩ = ArrowObj.src := by
    have hδ0 : ((nerve ArrowObj).δ 0 invData.inv.edge).obj ⟨0, by simp⟩ =
        invData.inv.edge.obj ⟨1, by simp⟩ := rfl
    have ht : (nerve ArrowObj).δ 0 invData.inv.edge = (nerve ArrowObj).δ 1 (φ.app (op ⦋1⦌) e) :=
      invData.inv.tgt_eq
    have hnat : (nerve ArrowObj).δ 1 (φ.app (op ⦋1⦌) e) =
        φ.app (op ⦋0⦌) ((topologicalNerve targetTopCat).δ 1 e) :=
      map_δ φ 1 e
    exact hδ0.symm.trans
      ((congrArg (fun σ : ComposableArrows ArrowObj 0 ↦ σ.obj ⟨0, by simp⟩)
        (ht.trans (hnat.trans (congrArg (φ.app (op ⦋0⦌)) hSrc)))).trans (hφ0 TargetObj.left0))
  exact PEmpty.elim (eqToHom h0.symm ≫ invData.inv.edge.map' 0 1 ≫ eqToHom h1)

/-! ### Non-constant diagram and positive colimit / limit witnesses -/

private def diagram : chaoticTwo ⟶ targetTopCat where
  obj x := match x with
    | .a => .left0
    | .b => .left1
  map x y := by cases x <;> cases y <;> exact cgPointIsTerminal.from _
  map_id x := by cases x <;> exact cgPointIsTerminal.hom_ext _ _
  map_comp x y z := by cases x <;> cases y <;> cases z <;> exact cgPointIsTerminal.hom_ext _ _

private theorem diagram_nonconstant : diagram.obj IndexObj.a ≠ diagram.obj IndexObj.b :=
  fun h ↦ TargetObj.noConfusion h

private def baseEnrichedCocone :
    StrictEnrichedCocone
      (I := ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
      (C := ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
      (EnrichedFunctor.id SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))) where
  pt := IndexObj.b
  leg _ := cgSingPointIsTerminal.from _
  compatibility _ _ := cgSingPointIsTerminal.hom_ext _ _

private def colimitCocone : StrictTopologicalCocone diagram where
  pt := TargetObj.left1
  leg x := by cases x <;> exact cgPointIsTerminal.from _
  compatibility x y := by cases x <;> cases y <;> exact cgPointIsTerminal.hom_ext _ _

private theorem strictEnrichedCocone_nerve_eq_of_heq
    {I C : Type} [SmallCategory I] [SimplicialCategory I]
    [SmallCategory C] [SimplicialCategory C]
    {F F' : EnrichedFunctor SSet.{0} I C} (hF : F = F')
    (c : StrictEnrichedCocone F) (c' : StrictEnrichedCocone F')
    (hpt : c.pt = c'.pt)
    (hleg : ∀ x : I, HEq (c.leg x) (c'.leg x)) :
    c.nerve = c'.nerve := by
  subst hF
  rcases c with ⟨p, l, hc⟩
  rcases c' with ⟨p', l', hc'⟩
  dsimp only at hpt hleg
  subst hpt
  have hl : l = l' := funext fun x ↦ eq_of_heq (hleg x)
  subst hl
  rfl

private theorem colimitCocone_nerve_eq :
    colimitCocone.nerve = baseEnrichedCocone.nerve ≫ topologicalNerveMap diagram := by
  let G : EnrichedFunctor SSet.{0}
      (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
      (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat)) :=
    enrichedFunctorTransport (C := chaoticTwo) (D := targetTopCat) cgSingular diagram
  have hG : (EnrichedFunctor.id SSet.{0} _).comp SSet.{0} G = G := by
    refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    simp [EnrichedFunctor.comp, EnrichedFunctor.id]
  have hNer : (baseEnrichedCocone.postcompose G).nerve = colimitCocone.nerve := by
    refine strictEnrichedCocone_nerve_eq_of_heq hG _ _ rfl (fun x ↦ ?_)
    apply heq_of_eq
    cases x <;> exact cgSingPointIsTerminal.hom_ext _ _
  rw [← hNer, StrictEnrichedCocone.nerve_postcompose]
  rfl

private theorem isColimitDiagram_colimitCocone : IsColimitDiagram colimitCocone.nerve := by
  have : (topologicalNerve targetTopCat).Quasicategory := topologicalNerve_quasicategory targetTopCat
  have hBase : ∀ e : (topologicalNerve chaoticTwo) _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' ((topologicalNerveMap diagram).app (op ⦋1⦌) e))) := fun e ↦
    isIso_homMk_map (topologicalNerveMap diagram) e (isIso_edge_topologicalNerve_chaoticTwo e)
  refine (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_topologicalNerve_chaoticTwo
    (topologicalNerveMap diagram) hBase colimitCocone.nerve colimitCocone.nerve_base).2 ?_
  intro e
  rw [colimitCocone_nerve_eq]
  exact isIso_homMk_map (topologicalNerveMap diagram) (baseEnrichedCocone.nerve.app (op ⦋1⦌) e)
    (isIso_edge_topologicalNerve_chaoticTwo _)

/-- Positive colimit witness for HTT Remark 1.2.13.6 on the non-constant diagram `diagram`. -/
example :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo)))) :=
      hasTerminal_nativePresheaves _
    diagram.obj IndexObj.a ≠ diagram.obj IndexObj.b ∧
      IsColimitDiagram colimitCocone.nerve ∧
      colimitCocone.ExhibitsHomotopyColimit ∧
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl (topologicalNerve chaoticTwo) Δ[0] ≫ colimitCocone.nerve)).symm
          ⟨colimitCocone.nerve, rfl⟩) := by
  let : HasTerminal (StrictEnrichedCocone.Presheaves
    (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo)))) :=
    hasTerminal_nativePresheaves _
  have hCol : IsColimitDiagram colimitCocone.nerve := isColimitDiagram_colimitCocone
  have hHom : colimitCocone.ExhibitsHomotopyColimit :=
    colimitCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit.1 hCol
  exact ⟨diagram_nonconstant, hCol, hHom,
    colimitCocone.isHInitial_nerve_iff_exhibitsHomotopyColimit.2 hHom⟩

private def baseEnrichedConeOp :
    StrictEnrichedCocone
      (I := (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ)
      (C := (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ)
      (EnrichedFunctor.id SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ) where
  pt := op IndexObj.a
  leg _ := cgSingPointIsTerminal.from _
  compatibility _ _ := cgSingPointIsTerminal.hom_ext _ _

private def limitCone : StrictTopologicalCone diagram where
  pt := TargetObj.left0
  leg x := by cases x <;> exact cgPointIsTerminal.from _
  compatibility x y := by cases x <;> cases y <;> exact cgPointIsTerminal.hom_ext _ _

private theorem isLimitDiagram_limitCone : IsLimitDiagram limitCone.nerve := by
  have : (topologicalNerve targetTopCat).Quasicategory := topologicalNerve_quasicategory targetTopCat
  have hEq : IsLimitDiagram limitCone.nerve ↔
      IsColimitDiagram limitCone.toStrictEnrichedCone.opposite.nerve :=
    limitCone.toStrictEnrichedCone.isLimitDiagram_nerve_iff_isColimitDiagram_opposite
      (singularEnrichmentHom_kanComplex targetTopCat)
  rw [hEq]
  let Iop := (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ
  let Fop := StrictEnrichedCone.oppositeDiagram
    (I := ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
    (C := ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))
    (enrichedFunctorTransport (C := chaoticTwo) (D := targetTopCat) cgSingular diagram)
  have hFop : (EnrichedFunctor.id SSet.{0} Iop).comp SSet.{0} Fop = Fop := by
    refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    simp [EnrichedFunctor.comp, EnrichedFunctor.id]
  have hNer : limitCone.toStrictEnrichedCone.opposite.nerve =
      baseEnrichedConeOp.nerve ≫ SimplicialNerve.map Fop := by
    rw [← StrictEnrichedCocone.nerve_postcompose]
    refine strictEnrichedCocone_nerve_eq_of_heq hFop.symm _ _ rfl (fun x ↦ ?_)
    apply heq_of_eq
    rcases x with ⟨x⟩
    cases x <;> exact cgSingPointIsTerminal.hom_ext _ _
  have hBase : ∀ e : (SimplicialNerve Iop) _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' ((SimplicialNerve.map Fop).app (op ⦋1⦌) e))) := fun e ↦
    isIso_homMk_map (SimplicialNerve.map Fop) e (isIso_edge_simplicialNerve_chaoticTwoOp e)
  have : (SimplicialNerve (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))ᵒᵖ).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory _ _ _
      (fun x y ↦ singularEnrichmentHom_kanComplex targetTopCat y.unop x.unop)
  refine (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_simplicialNerve_chaoticTwoOp
    (SimplicialNerve.map Fop) hBase
    limitCone.toStrictEnrichedCone.opposite.nerve
    limitCone.toStrictEnrichedCone.opposite.nerve_base).2 ?_
  intro e
  rw [hNer]
  exact isIso_homMk_map (SimplicialNerve.map Fop)
    (baseEnrichedConeOp.nerve.app (op ⦋1⦌) e)
    (isIso_edge_simplicialNerve_chaoticTwoOp _)

/-- Positive limit witness for HTT Remark 1.2.13.6 on the non-constant diagram `diagram`. -/
example :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    IsLimitDiagram limitCone.nerve ∧
      limitCone.ExhibitsHomotopyLimit ∧
      SimplicialMap.IsHFinal
        ((simplicialOvercategoryVertexEquiv
          (simplicialJoinInr Δ[0] (topologicalNerve chaoticTwo) ≫ limitCone.nerve)).symm
          ⟨limitCone.nerve, rfl⟩) := by
  let : HasTerminal (StrictEnrichedCocone.Presheaves
    (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  have hLim : IsLimitDiagram limitCone.nerve := isLimitDiagram_limitCone
  have hHom : limitCone.ExhibitsHomotopyLimit :=
    limitCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit.1 hLim
  exact ⟨hLim, hHom, limitCone.isHFinal_nerve_iff_exhibitsHomotopyLimit.2 hHom⟩

/-! ### Moving negative witnesses with non-discrete `[0, 1]` legs -/

private def nonColimitCocone (t : unitInterval) : StrictTopologicalCocone diagram where
  pt := TargetObj.sink
  leg x := by cases x <;> exact cgIntervalPoint t
  compatibility x y := by
    cases x <;> cases y <;>
    · change (_ ⊗ₘ cgIntervalPoint t) ≫ snd cgPoint cgUnitInterval = _
      rw [CartesianMonoidalCategory.tensorHom_snd]
      exact congrArg (· ≫ cgIntervalPoint t) (cgPointIsTerminal.hom_ext _ _)

private theorem nonColimitCocone_moving :
    (nonColimitCocone 0).leg IndexObj.a ≠ (nonColimitCocone 1).leg IndexObj.a := by
  intro h
  have hv : (0 : unitInterval) = 1 :=
    ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom) h) PUnit.unit
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val hv)

private theorem not_isColimitDiagram_nonColimitCocone (t : unitInterval) :
    ¬ IsColimitDiagram (nonColimitCocone t).nerve := by
  intro hCol
  have : (topologicalNerve targetTopCat).Quasicategory := topologicalNerve_quasicategory targetTopCat
  have hBase : ∀ e : (topologicalNerve chaoticTwo) _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' ((topologicalNerveMap diagram).app (op ⦋1⦌) e))) := fun e ↦
    isIso_homMk_map (topologicalNerveMap diagram) e (isIso_edge_topologicalNerve_chaoticTwo e)
  have hAll := (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_topologicalNerve_chaoticTwo
    (topologicalNerveMap diagram) hBase (nonColimitCocone t).nerve
    (nonColimitCocone t).nerve_base).1 hCol
  let vA : (Δ[0] : SSet.{0}) ⟶ topologicalNerve chaoticTwo :=
    SSet.yonedaEquiv.symm
      ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))).symm
        IndexObj.a)
  let edgeMap : (Δ[1] : SSet.{0}) ⟶ simplicialRightCone (topologicalNerve chaoticTwo) :=
    (simplicialJoinStdIso.{0} 0 0).inv ≫ simplicialJoinBifunctor.map (vA ×ₘ 𝟙 Δ[0])
  let e : (simplicialRightCone (topologicalNerve chaoticTwo)) _⦋1⦌ := SSet.yonedaEquiv edgeMap
  have hEdgeIso := hAll e
  have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeMap ≫ (nonColimitCocone t).nerve =
      SSet.yonedaEquiv.symm
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
          TargetObj.left0) := by
    have hInl : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
      apply (Iso.comp_inv_eq (simplicialJoinStdIso.{0} 0 0)).2
      rw [simplicialJoinStdIso_inl]
      exact congrArg SSet.stdSimplex.map (by ext x; fin_cases x; rfl)
    dsimp only [edgeMap]
    rw [← Category.assoc, ← Category.assoc, hInl, simplicialJoinInl_naturality, Category.assoc]
    change vA ≫ simplicialRightConeDiagram.app (topologicalNerve chaoticTwo) ≫
      (nonColimitCocone t).nerve = _
    rw [(nonColimitCocone t).nerve_base]
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg ((topologicalNerveMap diagram).app (op ⦋0⦌))
      (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
    apply (simplicialNerveVertexEquiv
      (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).injective
    rfl
  have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeMap ≫ (nonColimitCocone t).nerve =
      SSet.yonedaEquiv.symm
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
          TargetObj.sink) := by
    have hInr : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
      apply (Iso.comp_inv_eq (simplicialJoinStdIso.{0} 0 0)).2
      rw [simplicialJoinStdIso_inr]
      exact congrArg SSet.stdSimplex.map (by ext x; fin_cases x; rfl)
    dsimp only [edgeMap]
    rw [← Category.assoc, ← Category.assoc, hInr, simplicialJoinInr_naturality, Category.assoc,
      Category.id_comp]
    exact (nonColimitCocone t).nerve_apex
  have hSrc : (topologicalNerve targetTopCat).δ 1 ((nonColimitCocone t).nerve.app (op ⦋1⦌) e) =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
        TargetObj.left0 := by
    have h1 := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hδ1
    rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
    exact h1.trans (SSet.yonedaEquiv.apply_symm_apply _)
  have hTgt : (topologicalNerve targetTopCat).δ 0 ((nonColimitCocone t).nerve.app (op ⦋1⦌) e) =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
        TargetObj.sink := by
    have h0 := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hδ0
    rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h0
    exact h0.trans (SSet.yonedaEquiv.apply_symm_apply _)
  exact not_isIso_edge_to_sink _ hSrc hTgt hEdgeIso

/-- Moving negative colimit witness for HTT Remark 1.2.13.6. -/
example (t : unitInterval) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo)))) :=
      hasTerminal_nativePresheaves _
    (nonColimitCocone 0).leg IndexObj.a ≠ (nonColimitCocone 1).leg IndexObj.a ∧
      ¬ IsColimitDiagram (nonColimitCocone t).nerve ∧
      ¬ (nonColimitCocone t).ExhibitsHomotopyColimit ∧
      ¬ SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl (topologicalNerve chaoticTwo) Δ[0] ≫ (nonColimitCocone t).nerve)).symm
          ⟨(nonColimitCocone t).nerve, rfl⟩) := by
  let : HasTerminal (StrictEnrichedCocone.Presheaves
    (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo)))) :=
    hasTerminal_nativePresheaves _
  have hNot : ¬ IsColimitDiagram (nonColimitCocone t).nerve :=
    not_isColimitDiagram_nonColimitCocone t
  have hNotHom : ¬ (nonColimitCocone t).ExhibitsHomotopyColimit :=
    fun h ↦ hNot ((nonColimitCocone t).isColimitDiagram_nerve_iff_exhibitsHomotopyColimit.2 h)
  exact ⟨nonColimitCocone_moving, hNot, hNotHom,
    fun h ↦ hNotHom ((nonColimitCocone t).isHInitial_nerve_iff_exhibitsHomotopyColimit.1 h)⟩

private def sinkDiagram : chaoticTwo ⟶ targetTopCat where
  obj _ := TargetObj.sink
  map _ _ := cgPointIsTerminal.from _
  map_id _ := cgPointIsTerminal.hom_ext _ _
  map_comp _ _ _ := cgPointIsTerminal.hom_ext _ _

private def nonLimitCone (t : unitInterval) : StrictTopologicalCone sinkDiagram where
  pt := TargetObj.left0
  leg _ := cgIntervalPoint t
  compatibility _ _ := by
    change (cgIntervalPoint t ⊗ₘ _) ≫ fst cgUnitInterval cgPoint = _
    rw [CartesianMonoidalCategory.tensorHom_fst]
    exact congrArg (· ≫ cgIntervalPoint t) (cgPointIsTerminal.hom_ext _ _)

private theorem nonLimitCone_moving :
    (nonLimitCone 0).leg IndexObj.a ≠ (nonLimitCone 1).leg IndexObj.a := by
  intro h
  have hv : (0 : unitInterval) = 1 :=
    ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom) h) PUnit.unit
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val hv)

private theorem not_isLimitDiagram_nonLimitCone (t : unitInterval) :
    ¬ IsLimitDiagram (nonLimitCone t).nerve := by
  intro hLim
  have : (topologicalNerve targetTopCat).Quasicategory := topologicalNerve_quasicategory targetTopCat
  have : (topologicalNerve targetTopCat).op.Quasicategory := quasicategory_op
  have hColOp : IsColimitDiagram (nonLimitCone t).toStrictEnrichedCone.opposite.nerve :=
    ((nonLimitCone t).toStrictEnrichedCone.isLimitDiagram_nerve_iff_isColimitDiagram_opposite
      (singularEnrichmentHom_kanComplex targetTopCat)).1 hLim
  let Iop := (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ
  let Dop := (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))ᵒᵖ
  let Fop := StrictEnrichedCone.oppositeDiagram
    (I := ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))
    (C := ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))
    (enrichedFunctorTransport (C := chaoticTwo) (D := targetTopCat) cgSingular sinkDiagram)
  have : (SimplicialNerve Dop).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory _ _ _
      (fun x y ↦ singularEnrichmentHom_kanComplex targetTopCat y.unop x.unop)
  have hBaseOp : ∀ e : (SimplicialNerve Iop) _⦋1⦌,
      IsIso (SSet.HomotopyCategory.homMk
        (SSet.Edge.mk' ((SimplicialNerve.map Fop).app (op ⦋1⦌) e))) := fun e ↦
    isIso_homMk_map (SimplicialNerve.map Fop) e (isIso_edge_simplicialNerve_chaoticTwoOp e)
  have hAll := (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    isWeaklyContractible_simplicialNerve_chaoticTwoOp
    (SimplicialNerve.map Fop) hBaseOp
    (nonLimitCone t).toStrictEnrichedCone.opposite.nerve
    (nonLimitCone t).toStrictEnrichedCone.opposite.nerve_base).1 hColOp
  let vA : (Δ[0] : SSet.{0}) ⟶ SimplicialNerve Iop :=
    SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv Iop).symm (op IndexObj.a))
  let edgeMap : (Δ[1] : SSet.{0}) ⟶ simplicialRightCone (SimplicialNerve Iop) :=
    (simplicialJoinStdIso.{0} 0 0).inv ≫ simplicialJoinBifunctor.map (vA ×ₘ 𝟙 Δ[0])
  let e : (simplicialRightCone (SimplicialNerve Iop)) _⦋1⦌ := SSet.yonedaEquiv edgeMap
  let eIso := simplicialNerveOppositeIso
    (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))
  have hEdgeIsoOp : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
      (X := (topologicalNerve targetTopCat).op)
      (eIso.inv.app (op ⦋1⦌)
        ((nonLimitCone t).toStrictEnrichedCone.opposite.nerve.app (op ⦋1⦌) e)))) :=
    isIso_homMk_map eIso.inv _ (hAll e)
  let rawEdgeOp : (topologicalNerve targetTopCat).op _⦋1⦌ :=
    eIso.inv.app (op ⦋1⦌) ((nonLimitCone t).toStrictEnrichedCone.opposite.nerve.app (op ⦋1⦌) e)
  let rawEdge : (topologicalNerve targetTopCat) _⦋1⦌ := SSet.opObjEquiv rawEdgeOp
  have hEdgeIso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' rawEdge)) :=
    (isIso_homMk_op_iff rawEdgeOp).1 hEdgeIsoOp
  have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeMap ≫
      (nonLimitCone t).toStrictEnrichedCone.opposite.nerve =
      SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv Dop).symm (op TargetObj.sink)) := by
    have hInl : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
      apply (Iso.comp_inv_eq (simplicialJoinStdIso.{0} 0 0)).2
      rw [simplicialJoinStdIso_inl]
      exact congrArg SSet.stdSimplex.map (by ext x; fin_cases x; rfl)
    dsimp only [edgeMap]
    rw [← Category.assoc, ← Category.assoc, hInl, simplicialJoinInl_naturality, Category.assoc]
    change vA ≫ simplicialRightConeDiagram.app (SimplicialNerve Iop) ≫
      (nonLimitCone t).toStrictEnrichedCone.opposite.nerve = _
    rw [(nonLimitCone t).toStrictEnrichedCone.opposite.nerve_base]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply (simplicialNerveVertexEquiv Dop).injective
    rfl
  have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeMap ≫
      (nonLimitCone t).toStrictEnrichedCone.opposite.nerve =
      SSet.yonedaEquiv.symm ((simplicialNerveVertexEquiv Dop).symm (op TargetObj.left0)) := by
    have hInr : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{0} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
      apply (Iso.comp_inv_eq (simplicialJoinStdIso.{0} 0 0)).2
      rw [simplicialJoinStdIso_inr]
      exact congrArg SSet.stdSimplex.map (by ext x; fin_cases x; rfl)
    dsimp only [edgeMap]
    rw [← Category.assoc, ← Category.assoc, hInr, simplicialJoinInr_naturality, Category.assoc,
      Category.id_comp]
    exact (nonLimitCone t).toStrictEnrichedCone.opposite.nerve_apex
  have hSrc : (topologicalNerve targetTopCat).δ 1 rawEdge =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
        TargetObj.left0 := by
    have h0 := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) (congrArg (· ≫ eIso.inv) hδ0)
    simp only [Category.assoc] at h0
    have h0' : (topologicalNerve targetTopCat).op.δ 0 rawEdgeOp =
        eIso.inv.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Dop).symm (op TargetObj.left0)) := by
      rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply SSet.yonedaEquiv] at h0
      exact h0
    have h0'' : (topologicalNerve targetTopCat).δ 1 rawEdge =
        SSet.opObjEquiv ((topologicalNerve targetTopCat).op.δ 0 rawEdgeOp) := by
      rw [show rawEdge = SSet.opObjEquiv rawEdgeOp from rfl, SSet.δ_opObjEquiv]
      rfl
    rw [h0'', h0']
    apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).injective
    rfl
  have hTgt : (topologicalNerve targetTopCat).δ 0 rawEdge =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).symm
        TargetObj.sink := by
    have h1 := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) (congrArg (· ≫ eIso.inv) hδ1)
    simp only [Category.assoc] at h1
    have h1' : (topologicalNerve targetTopCat).op.δ 1 rawEdgeOp =
        eIso.inv.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Dop).symm (op TargetObj.sink)) := by
      rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply SSet.yonedaEquiv] at h1
      exact h1
    have h1'' : (topologicalNerve targetTopCat).δ 0 rawEdge =
        SSet.opObjEquiv ((topologicalNerve targetTopCat).op.δ 1 rawEdgeOp) := by
      rw [show rawEdge = SSet.opObjEquiv rawEdgeOp from rfl, SSet.δ_opObjEquiv]
      rfl
    rw [h1'', h1']
    apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{0} (singularEnrichment targetTopCat))).injective
    rfl
  exact not_isIso_edge_to_sink rawEdge hSrc hTgt hEdgeIso

/-- Moving negative limit witness for HTT Remark 1.2.13.6. -/
example (t : unitInterval) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    (nonLimitCone 0).leg IndexObj.a ≠ (nonLimitCone 1).leg IndexObj.a ∧
      ¬ IsLimitDiagram (nonLimitCone t).nerve ∧
      ¬ (nonLimitCone t).ExhibitsHomotopyLimit ∧
      ¬ SimplicialMap.IsHFinal
        ((simplicialOvercategoryVertexEquiv
          (simplicialJoinInr Δ[0] (topologicalNerve chaoticTwo) ≫ (nonLimitCone t).nerve)).symm
          ⟨(nonLimitCone t).nerve, rfl⟩) := by
  let : HasTerminal (StrictEnrichedCocone.Presheaves
    (EnrichedCat.of SSet.{0} (ForgetEnrichment SSet.{0} (singularEnrichment chaoticTwo))ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  have hNot : ¬ IsLimitDiagram (nonLimitCone t).nerve :=
    not_isLimitDiagram_nonLimitCone t
  have hNotHom : ¬ (nonLimitCone t).ExhibitsHomotopyLimit :=
    fun h ↦ hNot ((nonLimitCone t).isLimitDiagram_nerve_iff_exhibitsHomotopyLimit.2 h)
  exact ⟨nonLimitCone_moving, hNot, hNotHom,
    fun h ↦ hNotHom ((nonLimitCone t).isHFinal_nerve_iff_exhibitsHomotopyLimit.1 h)⟩

end

end Examples.TopologicalHomotopyColimits
