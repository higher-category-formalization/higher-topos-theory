module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.CofinalRestriction
import all HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import all HigherToposTheory.Chapter5.AdjointCompactObjects

/-!
# Cofinality of the canonical slice lift for a κ-filtered colimit

Given a `κ`-accessible quasicategory `X` witnessed by a fully faithful map `f : B ⟶ X` from
`κ`-compact objects, a small `κ`-filtered quasicategory `K`, a diagram `d : K ⟶ B`, and a
colimit cone `c : K▷ ⟶ X` for `d ≫ f` with apex `y`, the induced functor
`φ : K ⟶ B_{/y} := B ×_X X_{/y}` is cofinal (`isCofinal_toSlicePullback_of_filteredColimit`).

This supplies the cofinality step in the proof of
[HTT Lemma 5.4.7.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### Auxiliary geometric weak equivalence lemmas -/

section Helpers

/-- Pullback of a geometric weak equivalence along a Kan fibration is a geometric weak
equivalence (right properness of the Kan–Quillen model structure). -/
private theorem simplicialGeometricWeakEquivalences_pullback_snd_of_fibration
    {A X Y : SSet.{u}} (q : A ⟶ Y) (p : X ⟶ Y) [HomotopicalAlgebra.Fibration p]
    (hq : simplicialGeometricWeakEquivalences q) :
    simplicialGeometricWeakEquivalences (pullback.snd q p) := by
  let : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory
  have h1 : HomotopicalAlgebra.WeakEquivalence q :=
    (HomotopicalAlgebra.weakEquivalence_iff q).2 hq
  have h2 : HomotopicalAlgebra.WeakEquivalence (pullback.snd q p) :=
    (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper
      (IsPullback.of_hasPullback q p) inferInstance h1
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1 h2

/-- Pullback of a geometric weak equivalence along a Kan fibration (in the `pullback.fst`
orientation) is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_pullback_fst_of_fibration
    {A X Y : SSet.{u}} (p : X ⟶ Y) (q : A ⟶ Y) [HomotopicalAlgebra.Fibration p]
    (hq : simplicialGeometricWeakEquivalences q) :
    simplicialGeometricWeakEquivalences (pullback.fst p q) := by
  let : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory
  have h1 : HomotopicalAlgebra.WeakEquivalence q :=
    (HomotopicalAlgebra.weakEquivalence_iff q).2 hq
  have h2 : HomotopicalAlgebra.WeakEquivalence (pullback.fst p q) :=
    (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper
      (IsPullback.of_hasPullback p q).flip inferInstance h1
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1 h2

private theorem isWeaklyContractible_point : IsWeaklyContractible (Δ[0] : SSet.{u}) :=
  (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (Δ[0] : SSet.{u})).2 (by
    have h : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]; infer_instance)

/-- A map of right fibrations over `S` that is a geometric weak equivalence on every strict
vertex fiber pulls back along any base map `t : T ⟶ S` to a geometric weak equivalence on
total spaces. -/
private theorem simplicialGeometricWeakEquivalences_pullback_of_rightFibrations_vertexFibres
    {S T : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hfib : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left)
    (t : T ⟶ S) :
    simplicialGeometricWeakEquivalences ((Over.pullback t).map f).left := by
  let F := overOpFunctor S
  have hp' : leftFibrations (F.obj P).hom := (rightFibrations_iff_op_leftFibrations _).1 hp
  have hq' : leftFibrations (F.obj Q).hom := (rightFibrations_iff_op_leftFibrations _).1 hq
  have hcov : covariantHEquivalences S.op (F.map f) := by
    rw [covariantHEquivalences_iff_geometric_vertexFibres (F.map f) hp' hq']
    intro v
    obtain ⟨s, rfl⟩ : ∃ s : S.op _⦋0⦌, SSet.const s = v :=
      ⟨SSet.yonedaEquiv v, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    let s₀ : S _⦋0⦌ := SSet.opObjEquiv s
    let t₀ : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s₀
    have ht₀ : (SSet.opFunctor.map t₀ : (Δ[0] : SSet.{u}).op ⟶ S.op) =
        (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.const s := by
      dsimp only [t₀, s₀]
      rw [opFunctor_map_const_vertex, Equiv.symm_apply_apply]
    have hv := hfib t₀
    have hvOp : simplicialGeometricWeakEquivalences
        (SSet.opFunctor.map ((Over.pullback t₀).map f).left) :=
      (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hv
    let e := overOpPullbackIso t₀
    have hIso : simplicialGeometricWeakEquivalences
        ((Over.pullback (SSet.opFunctor.map t₀)).map (F.map f)).left := by
      let W := simplicialGeometricWeakEquivalences.{u}
      change W _
      rw [← W.cancel_left_of_respectsIso (e.hom.app P).left,
        ← W.cancel_right_of_respectsIso _ (e.inv.app Q).left]
      have hnat := congrArg Over.Hom.left (e.hom.naturality f)
      simp only [Functor.comp_map, Over.comp_left] at hnat
      have hcomp : (e.hom.app P).left ≫
          ((Over.pullback (SSet.opFunctor.map t₀)).map (F.map f)).left ≫
          (e.inv.app Q).left = ((overOpFunctor (Δ[0] : SSet.{u})).map ((Over.pullback t₀).map f)).left := by
        rw [← Category.assoc, ← hnat, Category.assoc]
        have hinv : (e.hom.app Q).left ≫ (e.inv.app Q).left = 𝟙 _ :=
          congrArg Over.Hom.left (Iso.hom_inv_id_app e Q)
        rw [hinv, Category.comp_id]
      rw [Category.assoc, hcomp]
      exact hvOp
    let eΔ := SSet.stdSimplex.opIso.{u} ⦋0⦌
    have hIso' : simplicialGeometricWeakEquivalences
        ((Over.pullback (eΔ.hom ≫ SSet.const s)).map (F.map f)).left := by
      have hAux : ∀ (a : (Δ[0] : SSet.{u}).op ⟶ S.op) (ha : a = eΔ.hom ≫ SSet.const s),
          simplicialGeometricWeakEquivalences ((Over.pullback a).map (F.map f)).left →
          simplicialGeometricWeakEquivalences ((Over.pullback (eΔ.hom ≫ SSet.const s)).map (F.map f)).left := by
        rintro _ rfl h; exact h
      exact hAux _ ht₀ hIso
    let eC := Over.pullbackComp eΔ.hom (SSet.const s)
    let W := simplicialGeometricWeakEquivalences.{u}
    have h1 : W (((Over.pullback (SSet.const s) ⋙ Over.pullback eΔ.hom).map (F.map f)).left) := by
      rw [← W.cancel_left_of_respectsIso (eC.hom.app (F.obj P)).left,
        ← W.cancel_right_of_respectsIso _ (eC.inv.app (F.obj Q)).left]
      have hnat := congrArg Over.Hom.left (eC.hom.naturality (F.map f))
      simp only [Functor.comp_map, Over.comp_left] at hnat
      have hEq : ((eC.hom.app (F.obj P)).left ≫
          ((Over.pullback (SSet.const s) ⋙ Over.pullback eΔ.hom).map (F.map f)).left) ≫
          (eC.inv.app (F.obj Q)).left =
          ((Over.pullback (eΔ.hom ≫ SSet.const s)).map (F.map f)).left := by
        simp only [Functor.comp_map]
        rw [← hnat, Category.assoc]
        have hinv : (eC.hom.app (F.obj Q)).left ≫ (eC.inv.app (F.obj Q)).left = 𝟙 _ :=
          congrArg Over.Hom.left (Iso.hom_inv_id_app eC (F.obj Q))
        rw [hinv, Category.comp_id]
      rw [hEq]
      exact hIso'
    let eP := asIso (pullback.fst ((Over.pullback (SSet.const s)).obj (F.obj P)).hom eΔ.hom)
    let eQ := asIso (pullback.fst ((Over.pullback (SSet.const s)).obj (F.obj Q)).hom eΔ.hom)
    have hsq : ((Over.pullback (SSet.const s) ⋙ Over.pullback eΔ.hom).map (F.map f)).left ≫ eQ.hom =
        eP.hom ≫ ((Over.pullback (SSet.const s)).map (F.map f)).left := by
      simp [eP, eQ, Over.pullback_map_left]
    change W _
    rw [← W.cancel_left_of_respectsIso eP.hom, ← hsq, W.cancel_right_of_respectsIso _ eQ.hom]
    exact h1
  have hOp := simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences
    (F.map f) hp' hq' hcov (SSet.opFunctor.map t)
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
  let e := overOpPullbackIso t
  let W := simplicialGeometricWeakEquivalences.{u}
  change W ((overOpFunctor T).map ((Over.pullback t).map f)).left
  have hnat := congrArg Over.Hom.left (e.hom.naturality f)
  simp only [Functor.comp_map, Over.comp_left] at hnat
  have hEq : ((overOpFunctor T).map ((Over.pullback t).map f)).left =
      (e.hom.app P).left ≫ ((Over.pullback (SSet.opFunctor.map t)).map (F.map f)).left ≫
        (e.inv.app Q).left := by
    rw [← Category.assoc, ← hnat, Category.assoc]
    have hinv : (e.hom.app Q).left ≫ (e.inv.app Q).left = 𝟙 _ :=
      congrArg Over.Hom.left (Iso.hom_inv_id_app e Q)
    rw [hinv, Category.comp_id]
  rw [hEq]
  exact W.comp_mem _ _ (W.of_isIso _) (W.comp_mem _ _ hOp (W.of_isIso _))

/-- Any overcategory `C_{/x}` of a vertex in a quasicategory is weakly contractible. -/
private theorem isWeaklyContractible_simplicialOvercategory_const {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    IsWeaklyContractible (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let e := actualPointOvercategoryIdentity x
  have he : IsRightAnodyne e := by
    let i := simplicialOvercategoryIsoShared (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    have hi : e ≫ i.hom = SSet.const (pointOvercategoryIdentity x) :=
      actualPointOvercategoryIdentity_shared x
    let a : Arrow.mk e ≅ Arrow.mk (SSet.const (pointOvercategoryIdentity x)) :=
      Arrow.isoMk (Iso.refl _) i (by simpa using hi.symm)
    have h := (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (isFinal_pointOvercategoryIdentity x).rightAnodyneExtensions_point
    exact fun _ _ p hp ↦ (HasLiftingProperty.iff_of_arrow_iso_left a p).2 (h p hp)
  have hgeom : simplicialGeometricWeakEquivalences e :=
    simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isRightAnodyne he)
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hgeom).1
    isWeaklyContractible_point

/-- For any quasicategory `K`, the cone point `simplicialRightConeVertex K` is final in `K▷`. -/
private theorem isFinal_simplicialRightConeVertex {K : SSet.{u}} [K.Quasicategory] :
    letI : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
    LeanFormalizations.Quasicategories.IsFinal (simplicialRightCone K)
      (simplicialRightConeVertex K) := by
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  apply isFinal_of_rightAnodyneExtensions_point
  have h : SSet.const (simplicialRightConeVertex K) = simplicialRightConePoint.app K := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [h]
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint K)

/-- For any quasicategory `K` and any vertex `x : K▷ _⦋0⦌`, the overcategory fiber
`(K▷.op)_{/op x} ×_{K▷.op} {op ∞}` is weakly contractible. -/
private theorem isWeaklyContractible_overcategoryFiber_rightConeOp_point
    {K : SSet.{u}} [K.Quasicategory] (x : (simplicialRightCone K) _⦋0⦌) :
    IsWeaklyContractible
      (HigherToposTheory.rightMappingSpace
        (SSet.opObjEquiv.symm (simplicialRightConeVertex K))
        (SSet.opObjEquiv.symm x)) := by
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  let : (simplicialRightCone K).op.Quasicategory := quasicategory_op
  let apex := simplicialRightConeVertex K
  have hFin := isFinal_simplicialRightConeVertex (K := K)
  have hTriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection apex).1 hFin
  have hFibTriv : trivialKanFibrations
      (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x apex)) := by
    have hpb := trivialKanFibrations.of_isPullback
      (IsPullback.of_hasPullback
        (simplicialOvercategoryProjection (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K)) hTriv
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (pullback.snd (simplicialOvercategoryProjection (SSet.const apex)) (SSet.const x))]
    exact hpb
  have hRW : IsWeaklyContractible (HigherToposTheory.rightMappingSpace x apex) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hFibTriv)).2
      isWeaklyContractible_point
  obtain ⟨rLR, hrLR⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace x apex
  have hLW : IsWeaklyContractible (leftMappingSpace x apex) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hrLR)).1 hRW
  have hLOpW : IsWeaklyContractible (leftMappingSpace x apex).op :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff (stdSimplex.isTerminalObj₀.from _)).2
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
          ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hLW)))).2
      (by
        have hIso : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso ⦋0⦌
        exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
          (simplicialGeometricWeakEquivalences.of_isIso hIso.hom)).2
          isWeaklyContractible_point)
  let eOp : (leftMappingSpace x apex).op ≅
      HigherToposTheory.rightMappingSpace (SSet.opObjEquiv.symm apex) (SSet.opObjEquiv.symm x) :=
    leftMappingSpaceOpIso x apex ≪≫ (rightMappingSpaceIso _ _).symm
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso eOp.hom)).1 hLOpW

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `leftMappingSpaceOpIso` with respect to any simplicial map `f : X ⟶ Y`. -/
private theorem leftMappingSpaceOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y) ≫
        (leftMappingSpaceOpIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (leftMappingSpaceOpIso x y).hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map f)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
  let fOp := SSet.opFunctor.map f
  let fx : Y _⦋0⦌ := f.app (op ⦋0⦌) x
  let fy : Y _⦋0⦌ := f.app (op ⦋0⦌) y
  let pfL := pullback.fst (joinExtensionsProjection (SSet.const fx : (Δ[0] : SSet.{u}) ⟶ Y))
    (SSet.const fy : (Δ[0] : SSet.{u}) ⟶ Y)
  let p0L := pullback.fst (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)
  let pfR := pullback.fst (leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm fx) : (Δ[0] : SSet.{u}) ⟶ Y.op))
    (SSet.const (SSet.opObjEquiv.symm fy) : (Δ[0] : SSet.{u}) ⟶ Y.op)
  let p0R := pullback.fst (leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op))
    (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op)
  have hLeftApp {Z : SSet.{u}} (a b : Z _⦋0⦌) (n : ℕ) (t : (leftMappingSpace a b) _⦋n⦌) :
      ((pullback.fst (joinExtensionsProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Z))
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Z)).app (op ⦋n⦌) t).right =
        (leftMappingSpaceHomEquiv Δ[n] a b (SSet.yonedaEquiv.symm t)).val := by
    rw [leftMappingSpaceHomEquiv_standard_val, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hRightApp {Z : SSet.{u}} (a b : Z _⦋0⦌) (n : ℕ)
      (t : (LeanFormalizations.Quasicategories.rightMappingSpace a b) _⦋n⦌) :
      ((pullback.fst (leftJoinExtensionsProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Z))
          (SSet.const a)).app (op ⦋n⦌) t).right =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[n] a b
          (SSet.yonedaEquiv.symm t)).val := by
    let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const b)
    let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
    let g : (Δ[n] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace a b :=
      SSet.yonedaEquiv.symm t
    let proj := pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Z)
    let u := (adj.homEquiv Δ[n] p).symm (g ≫ proj)
    have hu : adj.homEquiv Δ[n] p u = g ≫ proj := (adj.homEquiv Δ[n] p).apply_symm_apply _
    have h1 := congrArg (fun m ↦ (m.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))).right) hu
    rw [simplicialJoinUnderRight_homEquiv_app_right, Equiv.symm_apply_apply,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
    have h2 : (g ≫ proj).app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
        proj.app (op ⦋n⦌) t := by
      change proj.app (op ⦋n⦌) (g.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 Δ[n]))) = _
      have hg : g.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = t := by
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]; exact Equiv.apply_symm_apply _ t
      rw [hg]
    exact (congrArg Under.Hom.right h2.symm).trans h1.symm
  have hfst_right : ∀ (d : SimplexCategoryᵒᵖ) (s : (leftMappingSpace x y).op.obj d),
      (pfR.app d (((SSet.opFunctor.map (LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y) ≫
          (leftMappingSpaceOpIso fx fy).hom).app d) s)).right =
      (pfR.app d ((((leftMappingSpaceOpIso x y).hom ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap fOp
            (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).app d) s)).right := by
    intro d s
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      have hL : (pfR.app (op ⦋n⦌)
            (((SSet.opFunctor.map (LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y) ≫
              (leftMappingSpaceOpIso fx fy).hom).app (op ⦋n⦌)) s)).right =
          simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
            (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋n⦌).inv ≫
            SSet.opFunctor.map ((SSet.opObjEquiv ((SSet.opFunctor.map
              (LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y ≫ pfL)).app (op ⦋n⦌) s)).right) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (leftMappingSpaceOpIso_hom_fst fx fy) (op ⦋n⦌))
          ((SSet.opFunctor.map (LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y)).app (op ⦋n⦌) s)
        exact (congrArg Under.Hom.right h1).trans (oppositePointUndercategoryIso_app_right fx (op ⦋n⦌) _)
      have hLeftSimp : (SSet.opObjEquiv ((SSet.opFunctor.map
          (LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y ≫ pfL)).app (op ⦋n⦌) s)).right =
        (SSet.opObjEquiv ((SSet.opFunctor.map p0L).app (op ⦋n⦌) s)).right ≫ f := by
        change (pfL.app (op ⦋n⦌)
            ((LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y).app (op ⦋n⦌)
              (SSet.opObjEquiv s))).right =
          (p0L.app (op ⦋n⦌) (SSet.opObjEquiv s)).right ≫ f
        rw [hLeftApp fx fy n, hLeftApp x y n]
        have hcomp : SSet.yonedaEquiv.symm
            ((LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y).app (op ⦋n⦌)
              (SSet.opObjEquiv s)) =
            SSet.yonedaEquiv.symm (SSet.opObjEquiv s) ≫
              LeanFormalizations.Quasicategories.leftMappingSpaceMap f x y := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hcomp]
        exact LeanFormalizations.Quasicategories.leftMappingSpaceMap_homEquiv f x y
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv s))
      have hR : (pfR.app (op ⦋n⦌)
            ((((leftMappingSpaceOpIso x y).hom ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap fOp
                (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).app (op ⦋n⦌)) s)).right =
          (p0R.app (op ⦋n⦌) (((leftMappingSpaceOpIso x y).hom.app (op ⦋n⦌)) s)).right ≫ fOp := by
        let fyOp : Y.op _⦋0⦌ := fOp.app (op ⦋0⦌) (SSet.opObjEquiv.symm y)
        let fxOp : Y.op _⦋0⦌ := fOp.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)
        change ((pullback.fst (leftJoinExtensionsProjection (SSet.const fxOp : (Δ[0] : SSet.{u}) ⟶ Y.op))
            (SSet.const fyOp)).app (op ⦋n⦌)
            ((LeanFormalizations.Quasicategories.rightMappingSpaceMap fOp
              (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).app (op ⦋n⦌)
              (((leftMappingSpaceOpIso x y).hom.app (op ⦋n⦌)) s))).right = _
        rw [hRightApp fyOp fxOp n,
          hRightApp (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) n]
        have hcomp : SSet.yonedaEquiv.symm
            ((LeanFormalizations.Quasicategories.rightMappingSpaceMap fOp
              (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).app (op ⦋n⦌)
              (((leftMappingSpaceOpIso x y).hom.app (op ⦋n⦌)) s)) =
            SSet.yonedaEquiv.symm (((leftMappingSpaceOpIso x y).hom.app (op ⦋n⦌)) s) ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap fOp
                (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [hcomp]
        exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv fOp
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
          (SSet.yonedaEquiv.symm (((leftMappingSpaceOpIso x y).hom.app (op ⦋n⦌)) s))
      have hR0 : (p0R.app (op ⦋n⦌) (((leftMappingSpaceOpIso x y).hom.app (op ⦋n⦌)) s)).right =
          simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
            (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u}) ⦋n⦌).inv ≫
            SSet.opFunctor.map ((SSet.opObjEquiv ((SSet.opFunctor.map p0L).app (op ⦋n⦌) s)).right) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (leftMappingSpaceOpIso_hom_fst x y) (op ⦋n⦌)) s
        exact (congrArg Under.Hom.right h1).trans (oppositePointUndercategoryIso_app_right x (op ⦋n⦌) _)
      rw [hL, hLeftSimp, SSet.opFunctor.map_comp, hR, hR0, Category.assoc, Category.assoc]
  apply pullback.hom_ext
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    apply CommaMorphism.ext
    · exact Subsingleton.elim _ _
    · exact hfst_right d s
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end Helpers

/-! ### Fiberwise equivalence of the cone retraction `ρ : E ⟶ B` -/

section ConeRetractionFiberwise

set_option backward.isDefEq.respectTransparency false in
/-- Given a left fibration `q : E ⟶ K▷` over the right cone of a quasicategory `K`, let
`B := pullback q (simplicialRightConePoint.app K)` be the fiber over the cone point `∞`, with
inclusion `ι : B ⟶ E` and any retraction `ρ : E ⟶ B` (`ι ≫ ρ = 𝟙 B`). Then for every vertex
`α : B _⦋0⦌` (with `e := ι(α)`) and every `v : E _⦋0⦌`, the induced map on right mapping spaces
`HigherToposTheory.rightMappingSpaceMap ρ v e` is a geometric weak equivalence. -/
private theorem simplicialGeometricWeakEquivalences_rightMappingSpaceMap_coneRetraction
    {K E : SSet.{u}} [K.Quasicategory] (q : E ⟶ simplicialRightCone K) (hq : leftFibrations q)
    (ρ : E ⟶ pullback q (simplicialRightConePoint.app K))
    (hρ : pullback.fst q (simplicialRightConePoint.app K) ≫ ρ = 𝟙 _)
    (α : (pullback q (simplicialRightConePoint.app K)) _⦋0⦌) (v : E _⦋0⦌) :
    letI : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
    letI : InnerFibration q := (innerFibration_iff q).2 (leftFibrations_le_innerFibrations q hq)
    letI : E.Quasicategory := quasicategory_of_innerFibration q
    letI : (((Functor.const SSet).obj (Δ[0] : SSet.{u})).obj K).KanComplex := kanComplex_standardPoint
    letI : (pullback q (simplicialRightConePoint.app K)).KanComplex :=
      kanComplex_pullback_of_leftFibrations q hq (simplicialRightConePoint.app K)
    simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap ρ v
        ((pullback.fst q (simplicialRightConePoint.app K)).app (op ⦋0⦌) α)) := by
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  let : InnerFibration q := (innerFibration_iff q).2 (leftFibrations_le_innerFibrations q hq)
  let : E.Quasicategory := quasicategory_of_innerFibration q
  let : (((Functor.const SSet).obj (Δ[0] : SSet.{u})).obj K).KanComplex := kanComplex_standardPoint
  let B := pullback q (simplicialRightConePoint.app K)
  let : B.KanComplex := kanComplex_pullback_of_leftFibrations q hq (simplicialRightConePoint.app K)
  let ι : B ⟶ E := pullback.fst q (simplicialRightConePoint.app K)
  let e : E _⦋0⦌ := ι.app (op ⦋0⦌) α
  let apex : (simplicialRightCone K) _⦋0⦌ := simplicialRightConeVertex K
  have hConePt (z : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (simplicialRightConePoint.app K).app (op ⦋0⦌) z = apex := by
    have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hz]
    exact (SSet.yonedaEquiv_comp (𝟙 Δ[0]) (simplicialRightConePoint.app K)).symm.trans
      (by rw [Category.id_comp]; rfl)
  have hq_e : q.app (op ⦋0⦌) e = apex := by
    change (ι ≫ q).app (op ⦋0⦌) α = apex
    rw [pullback.condition]
    exact hConePt _
  -- Step 1: Produce an edge `γ : Δ[1] ⟶ E` from `v` to some `v' = ι(β')` lying over `q(v) ⟶ apex`.
  let kv : (simplicialRightCone K) _⦋0⦌ := q.app (op ⦋0⦌) v
  have hConeEdge : ∃ lam : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K,
      stdSimplex.δ (1 : Fin 2) ≫ lam = SSet.const kv ∧
      stdSimplex.δ (0 : Fin 2) ≫ lam = simplicialRightConePoint.app K := by
    have hFin := isFinal_simplicialRightConeVertex (K := K)
    have hTriv := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection apex).1 hFin
    have hSurj : Function.Surjective
        ((simplicialOvercategoryProjection
          (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K)).app (op ⦋0⦌)) := by
      intro x
      let e0 : (SSet.boundary 0 : (Δ[0] : SSet.{u}).Subcomplex).toSSet ⟶
          simplicialOvercategory (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :=
        { app d := TypeCat.ofHom fun z ↦ False.elim (z.property (fun y ↦ ⟨0, Fin.ext (by omega)⟩))
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro z
            exact False.elim (z.property (fun y ↦ ⟨0, Fin.ext (by omega)⟩)) }
      let sq : CommSq e0 (SSet.boundary 0).ι
          (simplicialOvercategoryProjection
            (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K))
          (SSet.const x) :=
        ⟨by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
            exact False.elim (z.property (fun y ↦ ⟨0, Fin.ext (by omega)⟩))⟩
      obtain ⟨l⟩ := (((trivialKanFibrations_iff _).1 hTriv 0).sq_hasLift sq).exists_lift
      exact ⟨SSet.yonedaEquiv l.l, by
        rw [← SSet.yonedaEquiv_comp, l.fac_right, SSet.yonedaEquiv_const]⟩
    obtain ⟨w, hw⟩ := hSurj kv
    let edgeK := overVertexEdgeStruct apex w
    refine ⟨SSet.yonedaEquiv.symm edgeK.edge, ?_, ?_⟩
    · rw [Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, hw]
    · rw [Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
  obtain ⟨lam, hlam1, hlam0⟩ := hConeEdge
  have hL : HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) q :=
    leftAnodyneExtensions_initialEndpoint q hq
  have hsq : CommSq (SSet.const v) (stdSimplex.δ (1 : Fin 2)) q lam :=
    ⟨by rw [SSet.const_comp, hlam1]⟩
  obtain ⟨γLift⟩ := (hL.sq_hasLift hsq).exists_lift
  let γ : (Δ[1] : SSet.{u}) ⟶ E := γLift.l
  have hγq : γ ≫ q = lam := γLift.fac_right
  have hγ1 : stdSimplex.δ (1 : Fin 2) ≫ γ = SSet.const v := γLift.fac_left
  let β'Pt : (Δ[0] : SSet.{u}) ⟶ B :=
    pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ γ) (𝟙 Δ[0]) (by
      rw [Category.assoc, hγq, hlam0, Category.id_comp])
  let β' : B _⦋0⦌ := SSet.yonedaEquiv β'Pt
  have hβ'Pt : SSet.const β' = β'Pt := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hγ0 : stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.const (ι.app (op ⦋0⦌) β') := by
    rw [← SSet.const_comp, hβ'Pt, pullback.lift_fst]
  -- Step 2: Work in `.op` where `q.op : E.op ⟶ (K▷).op` is a right fibration and `γ.op` is `q.op`-Cartesian.
  let : E.op.Quasicategory := quasicategory_op
  let : (simplicialRightCone K).op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : B.op.KanComplex := kanComplex_op
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let qOp : E.op ⟶ (simplicialRightCone K).op := SSet.opFunctor.map q
  let ρOp : E.op ⟶ B.op := SSet.opFunctor.map ρ
  let ιOp : B.op ⟶ E.op := SSet.opFunctor.map ι
  have hιρOp : ιOp ≫ ρOp = 𝟙 B.op := by
    rw [← SSet.opFunctor.map_comp, hρ, SSet.opFunctor.map_id]
  have hqOpRight : rightFibrations qOp := (leftFibrations_iff_op_rightFibrations q).1 hq
  let : InnerFibration qOp :=
    (innerFibration_iff qOp).2 (rightFibrations_le_innerFibrations qOp hqOpRight)
  let γOp : (Δ[1] : SSet.{u}) ⟶ E.op := (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map γ
  have hδ1Op : stdSimplex.δ (1 : Fin 2) ≫ (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i; fin_cases i; rfl
  have hδ0Op : stdSimplex.δ (0 : Fin 2) ≫ (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv =
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i; fin_cases i; rfl
  have hconstOp {Z : SSet.{u}} (z : Z _⦋0⦌) :
      (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) =
        SSet.const (SSet.opObjEquiv.symm z) := by
    rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  let αOp : B.op _⦋0⦌ := SSet.opObjEquiv.symm α
  let β'Op : B.op _⦋0⦌ := SSet.opObjEquiv.symm β'
  let eOp : E.op _⦋0⦌ := ιOp.app (op ⦋0⦌) αOp
  let vOp : E.op _⦋0⦌ := SSet.opObjEquiv.symm v
  let v'Op : E.op _⦋0⦌ := ιOp.app (op ⦋0⦌) β'Op
  let ρvOp : B.op _⦋0⦌ := SSet.opObjEquiv.symm (ρ.app (op ⦋0⦌) v)
  have hγOp1 : stdSimplex.δ (1 : Fin 2) ≫ γOp = SSet.const v'Op := by
    dsimp only [γOp]
    rw [← Category.assoc, hδ1Op, Category.assoc, ← SSet.opFunctor.map_comp, hγ0, hconstOp]
    rfl
  have hγOp0 : stdSimplex.δ (0 : Fin 2) ≫ γOp = SSet.const vOp := by
    dsimp only [γOp]
    rw [← Category.assoc, hδ0Op, Category.assoc, ← SSet.opFunctor.map_comp, hγ1, hconstOp]
  have hρOp_e : (SSet.const eOp : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ ρOp = SSet.const αOp := by
    rw [SSet.const_comp]
    congr 1
    change SSet.opObjEquiv.symm (ρ.app (op ⦋0⦌) (ι.app (op ⦋0⦌) α)) = αOp
    have : (ι ≫ ρ).app (op ⦋0⦌) α = α := by rw [hρ]; rfl
    exact congrArg SSet.opObjEquiv.symm this
  have hρOp_v' : (SSet.const v'Op : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ ρOp = SSet.const β'Op := by
    rw [SSet.const_comp]
    congr 1
    change SSet.opObjEquiv.symm (ρ.app (op ⦋0⦌) (ι.app (op ⦋0⦌) β')) = β'Op
    have : (ι ≫ ρ).app (op ⦋0⦌) β' = β' := by rw [hρ]; rfl
    exact congrArg SSet.opObjEquiv.symm this
  have hρOp_v : (SSet.const vOp : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ ρOp = SSet.const ρvOp := by
    rw [SSet.const_comp]; rfl
  -- Step 3a: Left leg of the ladder (`δ 1` is left anodyne).
  have hLA : leftAnodyneExtensions (stdSimplex.δ.{u} (1 : Fin 2)) :=
    leftAnodyneExtensions_initialEndpoint
  have hTopLeft : simplicialGeometricWeakEquivalences
      (simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const v'Op)
        (stdSimplex.δ (1 : Fin 2)) hγOp1 (SSet.const eOp)) := by
    have hAux : ∀ (a : (Δ[0] : SSet.{u}) ⟶ E.op) (ha : stdSimplex.δ (1 : Fin 2) ≫ γOp = a),
        simplicialGeometricWeakEquivalences
          (simplicialOvercategoryFiberRestrict (p := γOp) (r := a)
            (stdSimplex.δ (1 : Fin 2)) ha (SSet.const eOp)) := by
      rintro _ rfl
      exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
          (stdSimplex.δ 1) hLA γOp (SSet.const eOp))
    exact hAux _ hγOp1
  have hBotLeft : simplicialGeometricWeakEquivalences
      (simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := SSet.const β'Op)
        (stdSimplex.δ (1 : Fin 2)) (by rw [← Category.assoc, hγOp1, hρOp_v']) (SSet.const αOp)) := by
    have hAux : ∀ (a : (Δ[0] : SSet.{u}) ⟶ B.op) (ha : stdSimplex.δ (1 : Fin 2) ≫ γOp ≫ ρOp = a),
        simplicialGeometricWeakEquivalences
          (simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := a)
            (stdSimplex.δ (1 : Fin 2)) ha (SSet.const αOp)) := by
      rintro _ rfl
      exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
          (stdSimplex.δ 1) hLA (γOp ≫ ρOp) (SSet.const αOp))
    exact hAux _ (by rw [← Category.assoc, hγOp1, hρOp_v'])
  -- Helper: `relativeSimplicialOvercategoryFiber k p q x` is the pullback of the fiber change
  -- map along the base fiber restriction map.
  have hRelFibPb : ∀ {C D : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (p : (Δ[1] : SSet.{u}) ⟶ C) (r : (Δ[0] : SSet.{u}) ⟶ D) (f : C ⟶ D)
      (hr : k ≫ p ≫ f = r) (x : (Δ[0] : SSet.{u}) ⟶ C),
      Nonempty { eIso : relativeSimplicialOvercategoryFiber k p f x ≅
        pullback
          (simplicialOvercategoryFiberChange (r := r) (k ≫ p) (𝟙 Δ[0]) f (by rw [Category.id_comp, Category.assoc, hr]) x)
          (simplicialOvercategoryFiberRestrict (p := p ≫ f) (r := r) k hr (x ≫ f)) //
        simplicialOvercategoryFiberRelativeComparison k p f x ≫ eIso.hom ≫ pullback.fst _ _ =
          simplicialOvercategoryFiberRestrict (p := p) (r := k ≫ p) k rfl x } := by
    intro C D k p r f hr x
    let chg := simplicialOvercategoryFiberChange (r := r) (k ≫ p) (𝟙 Δ[0]) f
      (by rw [Category.id_comp, Category.assoc, hr]) x
    let rst := simplicialOvercategoryFiberRestrict (p := p ≫ f) (r := r) k hr (x ≫ f)
    let toPb : relativeSimplicialOvercategoryFiber k p f x ⟶ pullback chg rst :=
      pullback.lift
        (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
          (by rw [Category.assoc]; exact pullback.condition))
        (pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _)
          (by
            cases hr
            rw [Category.assoc, ← simplicialOvercategoryRestrict_projection (p := p ≫ f) (r := k ≫ p ≫ f) k rfl,
              ← pullback.condition_assoc, simplicialOvercategoryChange_projection,
              ← Category.assoc, ← Category.assoc]
            have hpc := pullback.condition (f := relativeSimplicialOvercategoryProjection k p f) (g := x)
            unfold relativeSimplicialOvercategoryProjection at hpc ⊢
            rw [Category.assoc (pullback.fst _ x), hpc, Category.assoc]))
        (by
          apply pullback.hom_ext
          · simp only [chg, rst, Category.assoc, simplicialOvercategoryFiberChange_fst,
              simplicialOvercategoryFiberRestrict_fst, pullback.lift_fst_assoc]
            exact congrArg (pullback.fst _ _ ≫ ·) (by
              have := pullback.condition (f := simplicialOvercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 Δ[0]) f
                (by rw [Category.id_comp, Category.assoc]))
                (g := simplicialOvercategoryRestrict (p := p ≫ f) (r := k ≫ p ≫ f) k rfl)
              cases hr
              exact this)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    let fromPb : pullback chg rst ⟶ relativeSimplicialOvercategoryFiber k p f x :=
      pullback.lift
        (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
          (by
            have h1 := congrArg (· ≫ pullback.fst _ _) (pullback.condition (f := chg) (g := rst))
            simp only [chg, rst, Category.assoc, simplicialOvercategoryFiberChange_fst,
              simplicialOvercategoryFiberRestrict_fst] at h1
            cases hr
            exact h1))
        (pullback.fst _ _ ≫ pullback.snd _ _)
        (by
          unfold relativeSimplicialOvercategoryProjection
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, pullback.condition,
            Category.assoc])
    let eIso : relativeSimplicialOvercategoryFiber k p f x ≅ pullback chg rst :=
      { hom := toPb
        inv := fromPb
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext <;> simp [toPb, fromPb]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp [toPb, fromPb]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · apply pullback.hom_ext
            · simp [toPb, fromPb]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    refine ⟨⟨eIso, ?_⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      have hfst : eIso.hom ≫ pullback.fst chg rst ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ pullback.fst _ _ := by
        simp [eIso, toPb]
      rw [hfst, ← Category.assoc, simplicialOvercategoryFiberRelativeComparison_fst,
        Category.assoc, simplicialOvercategoryRelativeComparison_fst,
        simplicialOvercategoryFiberRestrict_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Step 3b: Right leg of the ladder (`γOp` is `qOp`-Cartesian, `γOp ≫ ρOp` is `terminal.from`-Cartesian).
  have hγOpCart : IsCartesianEdge qOp γOp :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge qOp).1
      ((isRightFibration_iff_rightFibrations qOp).2 hqOpRight)).2 γOp
  have hTopRight : simplicialGeometricWeakEquivalences
      (simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const vOp)
        (stdSimplex.δ (0 : Fin 2)) hγOp0 (SSet.const eOp)) := by
    have hCompTriv : simplicialGeometricWeakEquivalences
        (cartesianEdgeFiberComparison qOp γOp (SSet.const eOp)) :=
      simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_cartesianEdgeFiberComparison hγOpCart (SSet.const eOp))
    have hqOp_e : (SSet.const eOp : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ qOp =
        SSet.const (SSet.opObjEquiv.symm apex) := by
      rw [SSet.const_comp]
      exact congrArg SSet.const (congrArg SSet.opObjEquiv.symm hq_e)
    have hBaseTgtW : IsWeaklyContractible
        (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ γOp ≫ qOp)
          (SSet.const eOp ≫ qOp)) := by
      rw [hqOp_e, ← Category.assoc, hγOp0, SSet.const_comp]
      exact isWeaklyContractible_overcategoryFiber_rightConeOp_point kv
    have hBaseSrcW : IsWeaklyContractible
        (simplicialOvercategoryFiber (γOp ≫ qOp) (SSet.const eOp ≫ qOp)) := by
      have hLA' := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
          (stdSimplex.δ 1) hLA (γOp ≫ qOp) (SSet.const eOp ≫ qOp))
      refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hLA').2 ?_
      rw [hqOp_e, ← Category.assoc, hγOp1, SSet.const_comp]
      exact isWeaklyContractible_overcategoryFiber_rightConeOp_point
        (q.app (op ⦋0⦌) (ι.app (op ⦋0⦌) β'))
    have hBaseEq : simplicialGeometricWeakEquivalences
        (simplicialOvercategoryFiberRestrict (p := γOp ≫ qOp) (r := stdSimplex.δ 0 ≫ γOp ≫ qOp)
          (stdSimplex.δ 0) rfl (SSet.const eOp ≫ qOp)) :=
      simplicialGeometricWeakEquivalences_of_isWeaklyContractible _ hBaseSrcW hBaseTgtW
    have hRightFib : HomotopicalAlgebra.Fibration
        (simplicialOvercategoryFiberChange (r := stdSimplex.δ 0 ≫ γOp ≫ qOp)
          (stdSimplex.δ 0 ≫ γOp) (𝟙 Δ[0]) qOp (by rw [Category.id_comp, Category.assoc]) (SSet.const eOp)) := by
      have : HomotopicalAlgebra.Fibration
          (HigherToposTheory.rightMappingSpaceMap qOp eOp vOp) :=
        fibration_rightMappingSpaceMap qOp eOp vOp
      have hAux : ∀ (a : (Δ[0] : SSet.{u}) ⟶ E.op) (b : (Δ[0] : SSet.{u}) ⟶ (simplicialRightCone K).op)
          (ha : a = SSet.const vOp) (hb : a ≫ qOp = b),
          HomotopicalAlgebra.Fibration
            (simplicialOvercategoryFiberChange (r := b) a (𝟙 Δ[0]) qOp
              (by rw [Category.id_comp, hb]) (SSet.const eOp)) := by
        rintro _ _ rfl rfl
        have hEq : simplicialOvercategoryFiberChange (r := SSet.const vOp ≫ qOp)
              (SSet.const vOp) (𝟙 Δ[0]) qOp (by rw [Category.id_comp]) (SSet.const eOp) =
            HigherToposTheory.rightMappingSpaceMap qOp eOp vOp ≫
              eqToHom (congrArg₂ simplicialOvercategoryFiber
                (SSet.const_comp vOp qOp).symm (SSet.const_comp eOp qOp).symm) := by
          apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
          apply Subtype.ext
          have h1 : ∀ {T : SSet.{u}} {a₁ a₂ b₁ b₂ : (Δ[0] : SSet.{u}) ⟶ (simplicialRightCone K).op}
              (ha : a₁ = a₂) (hb : b₁ = b₂)
              (g : T ⟶ simplicialOvercategoryFiber a₁ b₁),
              (simplicialOvercategoryFiberHomEquiv a₂ b₂ T
                (g ≫ eqToHom (congrArg₂ simplicialOvercategoryFiber ha hb))).val =
              (simplicialOvercategoryFiberHomEquiv a₁ b₁ T g).val := by
            rintro _ _ _ _ _ rfl rfl g; simp
          rw [h1 (SSet.const_comp vOp qOp).symm (SSet.const_comp eOp qOp).symm,
            ← HigherToposTheory.rightMappingSpaceHomEquiv_val,
            ← Category.id_comp (HigherToposTheory.rightMappingSpaceMap qOp eOp vOp),
            HigherToposTheory.rightMappingSpaceMap_homEquiv,
            HigherToposTheory.rightMappingSpaceHomEquiv_val,
            ← Category.id_comp (simplicialOvercategoryFiberChange (SSet.const vOp) (𝟙 Δ[0]) qOp
              (by rw [Category.id_comp]) (SSet.const eOp)),
            simplicialOvercategoryFiberHomEquiv_change, ← prod_id,
            CategoryTheory.Functor.map_id, Category.id_comp]
        rw [hEq]
        infer_instance
      exact hAux _ _ hγOp0 (Category.assoc _ _ _)
    have hTopPb := simplicialGeometricWeakEquivalences_pullback_fst_of_fibration
      (simplicialOvercategoryFiberChange (r := stdSimplex.δ 0 ≫ γOp ≫ qOp)
        (stdSimplex.δ 0 ≫ γOp) (𝟙 Δ[0]) qOp (Category.id_comp _) (SSet.const eOp))
      (simplicialOvercategoryFiberRestrict (p := γOp ≫ qOp) (r := stdSimplex.δ 0 ≫ γOp ≫ qOp)
        (stdSimplex.δ 0) rfl (SSet.const eOp ≫ qOp)) hBaseEq
    obtain ⟨⟨eIso, hFac⟩⟩ := hRelFibPb (stdSimplex.δ (0 : Fin 2)) γOp
      (stdSimplex.δ 0 ≫ γOp ≫ qOp) qOp rfl (SSet.const eOp)
    have hEq0 : simplicialGeometricWeakEquivalences
        (simplicialOvercategoryFiberRestrict (p := γOp) (r := stdSimplex.δ 0 ≫ γOp)
          (stdSimplex.δ 0) rfl (SSet.const eOp)) := by
      rw [← hFac]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hCompTriv
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso _) hTopPb)
    have hAux : ∀ (a : (Δ[0] : SSet.{u}) ⟶ E.op) (ha : stdSimplex.δ (0 : Fin 2) ≫ γOp = a),
        simplicialGeometricWeakEquivalences
          (simplicialOvercategoryFiberRestrict (p := γOp) (r := a)
            (stdSimplex.δ (0 : Fin 2)) ha (SSet.const eOp)) := by
      rintro _ rfl; exact hEq0
    exact hAux _ hγOp0
  have hBotRight : simplicialGeometricWeakEquivalences
      (simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := SSet.const ρvOp)
        (stdSimplex.δ (0 : Fin 2)) (by rw [← Category.assoc, hγOp0, hρOp_v]) (SSet.const αOp)) := by
    have hTermRight : rightFibrations (terminal.from B.op) := by
      have hFib : HomotopicalAlgebra.Fibration (terminal.from B.op) := inferInstance
      have hRlp := (SSet.modelCategoryQuillen.fibration_iff _).1 hFib
      exact (isRightFibration_iff_rightFibrations _).1
        (fun n i _ ↦ hRlp _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i))
    have hCartB : IsCartesianEdge (terminal.from B.op) (γOp ≫ ρOp) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        ((isRightFibration_iff_rightFibrations _).2 hTermRight)).2 (γOp ≫ ρOp)
    have hCompTriv : simplicialGeometricWeakEquivalences
        (cartesianEdgeFiberComparison (terminal.from B.op) (γOp ≫ ρOp) (SSet.const αOp)) :=
      simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_cartesianEdgeFiberComparison hCartB (SSet.const αOp))
    have hIsoBase : IsIso (simplicialOvercategoryFiberRestrict
        (p := (γOp ≫ ρOp) ≫ terminal.from B.op)
        (r := stdSimplex.δ 0 ≫ (γOp ≫ ρOp) ≫ terminal.from B.op)
        (stdSimplex.δ 0) rfl (SSet.const αOp ≫ terminal.from B.op)) := by
      have hTerm {A : SSet.{u}} (k : A ⟶ ⊤_ SSet.{u}) :
          IsTerminal (simplicialOvercategoryFiber k (SSet.const αOp ≫ terminal.from B.op)) := by
        have hTermOv : IsTerminal (simplicialOvercategory k) := by
          refine IsTerminal.ofUniqueHom
            (fun T ↦ (simplicialOvercategoryHomEquiv k T).symm
              ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) fun T z ↦ ?_
          apply (simplicialOvercategoryHomEquiv k T).injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          exact terminalIsTerminal.hom_ext _ _
        refine IsTerminal.ofUniqueHom
          (fun Z ↦ pullback.lift (hTermOv.from Z) (stdSimplex.isTerminalObj₀.from Z)
            (terminal.hom_ext _ _))
          (fun Z m ↦ by
            apply pullback.hom_ext
            · exact hTermOv.hom_ext _ _
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact isIso_of_isTerminal (hTerm _) (hTerm _) _
    have hIsoPb : IsIso (pullback.fst
        (simplicialOvercategoryFiberChange (r := stdSimplex.δ 0 ≫ (γOp ≫ ρOp) ≫ terminal.from B.op)
          (stdSimplex.δ 0 ≫ γOp ≫ ρOp) (𝟙 Δ[0]) (terminal.from B.op)
          (by rw [Category.id_comp, Category.assoc]) (SSet.const αOp))
        (simplicialOvercategoryFiberRestrict
          (p := (γOp ≫ ρOp) ≫ terminal.from B.op)
          (r := stdSimplex.δ 0 ≫ (γOp ≫ ρOp) ≫ terminal.from B.op)
          (stdSimplex.δ 0) rfl (SSet.const αOp ≫ terminal.from B.op))) := inferInstance
    obtain ⟨⟨eIso, hFac⟩⟩ := hRelFibPb (stdSimplex.δ (0 : Fin 2)) (γOp ≫ ρOp)
      (stdSimplex.δ 0 ≫ (γOp ≫ ρOp) ≫ terminal.from B.op) (terminal.from B.op) rfl (SSet.const αOp)
    have hEq0 : simplicialGeometricWeakEquivalences
        (simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := stdSimplex.δ 0 ≫ γOp ≫ ρOp)
          (stdSimplex.δ 0) rfl (SSet.const αOp)) := by
      rw [← hFac]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hCompTriv
        (simplicialGeometricWeakEquivalences.of_isIso _)
    have hAux : ∀ (a : (Δ[0] : SSet.{u}) ⟶ B.op) (ha : stdSimplex.δ (0 : Fin 2) ≫ γOp ≫ ρOp = a),
        simplicialGeometricWeakEquivalences
          (simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := a)
            (stdSimplex.δ (0 : Fin 2)) ha (SSet.const αOp)) := by
      rintro _ rfl; exact hEq0
    exact hAux _ (by rw [← Category.assoc, hγOp0, hρOp_v])
  -- Step 3c: Left rung `HigherToposTheory.rightMappingSpaceMap ρOp eOp v'Op` is a geometric weak equivalence!
  have hLeftRung : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap ρOp eOp v'Op) := by
    let rι := HigherToposTheory.rightMappingSpaceMap ιOp αOp β'Op
    let rq := HigherToposTheory.rightMappingSpaceMap qOp eOp v'Op
    let : HomotopicalAlgebra.Fibration rq := fibration_rightMappingSpaceMap qOp eOp v'Op
    have hqOp_e : qOp.app (op ⦋0⦌) eOp = SSet.opObjEquiv.symm apex :=
      congrArg SSet.opObjEquiv.symm hq_e
    have hqOp_v' : qOp.app (op ⦋0⦌) v'Op = SSet.opObjEquiv.symm apex := by
      change SSet.opObjEquiv.symm (q.app (op ⦋0⦌) (ι.app (op ⦋0⦌) β')) = _
      have : (ι ≫ q).app (op ⦋0⦌) β' = apex := by rw [pullback.condition]; exact hConePt _
      exact congrArg SSet.opObjEquiv.symm this
    have hBaseW : IsWeaklyContractible
        (HigherToposTheory.rightMappingSpace (qOp.app (op ⦋0⦌) eOp) (qOp.app (op ⦋0⦌) v'Op)) := by
      rw [hqOp_e, hqOp_v']
      exact isWeaklyContractible_overcategoryFiber_rightConeOp_point apex
    let idPt : (Δ[0] : SSet.{u}) ⟶
        HigherToposTheory.rightMappingSpace (qOp.app (op ⦋0⦌) eOp) (qOp.app (op ⦋0⦌) v'Op) :=
      (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u})
        (qOp.app (op ⦋0⦌) eOp) (qOp.app (op ⦋0⦌) v'Op)).symm
        ⟨SSet.const (SSet.opObjEquiv.symm apex),
          by rw [SSet.comp_const, hqOp_e], by rw [SSet.comp_const, hqOp_v']⟩
    have hIdWeak : simplicialGeometricWeakEquivalences idPt :=
      simplicialGeometricWeakEquivalences_of_isWeaklyContractible
        idPt isWeaklyContractible_point hBaseW
    have hPbB : IsPullback ιOp (SSet.opFunctor.map (pullback.snd q (simplicialRightConePoint.app K)))
        qOp (SSet.opFunctor.map (simplicialRightConePoint.app K)) :=
      (IsPullback.of_hasPullback q (simplicialRightConePoint.app K)).map SSet.opFunctor
    have hConeOp : (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialRightConePoint.app K) =
        SSet.const (SSet.opObjEquiv.symm apex) := by
      have h : simplicialRightConePoint.app K = SSet.const apex := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [h, hconstOp]
    have hIdVal (T : SSet.{u}) :
        (HigherToposTheory.rightMappingSpaceHomEquiv T (qOp.app (op ⦋0⦌) eOp)
          (qOp.app (op ⦋0⦌) v'Op) (stdSimplex.isTerminalObj₀.from T ≫ idPt)).val =
          SSet.const (SSet.opObjEquiv.symm apex) := by
      rw [HigherToposTheory.rightMappingSpaceHomEquiv_naturality]
      dsimp only [idPt]
      rw [Equiv.apply_symm_apply, SSet.comp_const]
    have hPbComm : rι ≫ rq = stdSimplex.isTerminalObj₀.from _ ≫ idPt := by
      apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
      apply Subtype.ext
      rw [HigherToposTheory.rightMappingSpaceMap_homEquiv, ← Category.id_comp rι,
        HigherToposTheory.rightMappingSpaceMap_homEquiv, Category.assoc, hIdVal]
      have hιq : ιOp ≫ qOp =
          SSet.opFunctor.map (pullback.snd q (simplicialRightConePoint.app K)) ≫
            SSet.opFunctor.map (simplicialRightConePoint.app K) := hPbB.w
      rw [hιq, ← Category.assoc]
      have hFrom : (HigherToposTheory.rightMappingSpaceHomEquiv _ αOp β'Op (𝟙 _)).val ≫
          SSet.opFunctor.map (pullback.snd q (simplicialRightConePoint.app K)) =
          stdSimplex.isTerminalObj₀.from _ ≫ (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv := by
        apply (Iso.cancel_iso_hom_right _ _ (SSet.stdSimplex.opIso.{u} ⦋0⦌)).1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hFrom, Category.assoc, hConeOp, SSet.comp_const]
    have hPb : IsPullback rι (stdSimplex.isTerminalObj₀.from _) rq idPt := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hPbComm) fun s ↦ ?_)
      have hSq : (HigherToposTheory.rightMappingSpaceHomEquiv s.pt eOp v'Op s.fst).val ≫ qOp =
          stdSimplex.isTerminalObj₀.from (simplicialJoin s.pt Δ[0]) ≫
            (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              SSet.opFunctor.map (simplicialRightConePoint.app K) := by
        rw [← HigherToposTheory.rightMappingSpaceMap_homEquiv, s.condition,
          show s.snd = stdSimplex.isTerminalObj₀.from s.pt from stdSimplex.isTerminalObj₀.hom_ext _ _,
          hIdVal, hConeOp, SSet.comp_const]
      let lJoin : simplicialJoin s.pt (Δ[0] : SSet.{u}) ⟶ B.op :=
        hPbB.lift (HigherToposTheory.rightMappingSpaceHomEquiv s.pt eOp v'Op s.fst).val
          (stdSimplex.isTerminalObj₀.from _ ≫ (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv)
          (by simpa [Category.assoc] using hSq)
      have hlInl : simplicialJoinInl s.pt Δ[0] ≫ lJoin = SSet.const αOp := by
        apply hPbB.hom_ext
        · rw [Category.assoc, hPbB.lift_fst,
            (HigherToposTheory.rightMappingSpaceHomEquiv s.pt eOp v'Op s.fst).property.1,
            SSet.const_comp]
        · rw [Category.assoc, hPbB.lift_snd]
          apply (Iso.cancel_iso_hom_right _ _ (SSet.stdSimplex.opIso.{u} ⦋0⦌)).1
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hlInr : simplicialJoinInr s.pt Δ[0] ≫ lJoin = SSet.const β'Op := by
        apply hPbB.hom_ext
        · rw [Category.assoc, hPbB.lift_fst,
            (HigherToposTheory.rightMappingSpaceHomEquiv s.pt eOp v'Op s.fst).property.2,
            SSet.const_comp]
        · rw [Category.assoc, hPbB.lift_snd]
          apply (Iso.cancel_iso_hom_right _ _ (SSet.stdSimplex.opIso.{u} ⦋0⦌)).1
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
      let l : s.pt ⟶ HigherToposTheory.rightMappingSpace αOp β'Op :=
        (HigherToposTheory.rightMappingSpaceHomEquiv s.pt αOp β'Op).symm ⟨lJoin, hlInl, hlInr⟩
      refine ⟨l, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, fun {m} hm _ ↦ ?_⟩
      · dsimp only [PullbackCone.mk_fst]
        apply (HigherToposTheory.rightMappingSpaceHomEquiv s.pt eOp v'Op).injective
        apply Subtype.ext
        rw [HigherToposTheory.rightMappingSpaceMap_homEquiv]
        dsimp only [l]
        rw [Equiv.apply_symm_apply]
        exact hPbB.lift_fst _ _ _
      · dsimp only [PullbackCone.mk_fst] at hm
        apply (HigherToposTheory.rightMappingSpaceHomEquiv s.pt αOp β'Op).injective
        apply Subtype.ext
        dsimp only [l]
        rw [Equiv.apply_symm_apply]
        apply hPbB.hom_ext
        · rw [← HigherToposTheory.rightMappingSpaceMap_homEquiv, hm, hPbB.lift_fst]
        · rw [hPbB.lift_snd]
          apply (Iso.cancel_iso_hom_right _ _ (SSet.stdSimplex.opIso.{u} ⦋0⦌)).1
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hιWeak : simplicialGeometricWeakEquivalences rι := by
      let : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory
      have h1 : HomotopicalAlgebra.WeakEquivalence idPt :=
        (HomotopicalAlgebra.weakEquivalence_iff idPt).2 hIdWeak
      exact (HomotopicalAlgebra.weakEquivalence_iff rι).1
        ((isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper hPb.flip inferInstance h1)
    have hαEq : ρOp.app (op ⦋0⦌) eOp = αOp := by
      change (ιOp ≫ ρOp).app (op ⦋0⦌) αOp = αOp; rw [hιρOp]; rfl
    have hβEq : ρOp.app (op ⦋0⦌) v'Op = β'Op := by
      change (ιOp ≫ ρOp).app (op ⦋0⦌) β'Op = β'Op; rw [hιρOp]; rfl
    have hComp : rι ≫ HigherToposTheory.rightMappingSpaceMap ρOp eOp v'Op ≫
        eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace hαEq hβEq) =
        𝟙 (HigherToposTheory.rightMappingSpace αOp β'Op) := by
      apply (HigherToposTheory.rightMappingSpaceHomEquiv _ αOp β'Op).injective
      apply Subtype.ext
      have hEqToHom : ∀ {T : SSet.{u}} {a₁ a₂ b₁ b₂ : B.op _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (u : T ⟶ HigherToposTheory.rightMappingSpace a₁ b₁),
          (HigherToposTheory.rightMappingSpaceHomEquiv T a₂ b₂
            (u ≫ eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace ha hb))).val =
          (HigherToposTheory.rightMappingSpaceHomEquiv T a₁ b₁ u).val := by
        rintro _ _ _ _ _ rfl rfl u; simp
      rw [← Category.assoc, hEqToHom hαEq hβEq, HigherToposTheory.rightMappingSpaceMap_homEquiv,
        ← Category.id_comp rι, HigherToposTheory.rightMappingSpaceMap_homEquiv,
        Category.assoc, hιρOp, Category.comp_id]
    exact simplicialGeometricWeakEquivalences.of_postcomp
      (HigherToposTheory.rightMappingSpaceMap ρOp eOp v'Op)
      (eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace hαEq hβEq))
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.of_precomp rι _ hιWeak
        (by rw [hComp]; exact simplicialGeometricWeakEquivalences.of_isIso _))
  -- Step 3d: Chase 2-of-3 across the ladder!
  have hFiberChangeEq (w : E.op _⦋0⦌) (wB : B.op _⦋0⦌)
      (hw : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ ρOp = SSet.const wB) :
      simplicialOvercategoryFiberChange (r := SSet.const wB) (SSet.const w) (𝟙 Δ[0]) ρOp
          (by rw [Category.id_comp, hw]) (SSet.const eOp) ≫
        eqToHom (congrArg (simplicialOvercategoryFiber (SSet.const wB)) hρOp_e) =
      HigherToposTheory.rightMappingSpaceMap ρOp eOp w ≫
        eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace
          (by have h := congrArg SSet.yonedaEquiv hρOp_e; simpa [SSet.const_comp, SSet.yonedaEquiv_const] using h)
          (by have h := congrArg SSet.yonedaEquiv hw; simpa [SSet.const_comp, SSet.yonedaEquiv_const] using h)) := by
    have hα : ρOp.app (op ⦋0⦌) eOp = αOp := by
      have h := congrArg SSet.yonedaEquiv hρOp_e; simpa [SSet.const_comp, SSet.yonedaEquiv_const] using h
    have hw' : ρOp.app (op ⦋0⦌) w = wB := by
      have h := congrArg SSet.yonedaEquiv hw; simpa [SSet.const_comp, SSet.yonedaEquiv_const] using h
    have hAux : ∀ (a₁ a₂ : B.op _⦋0⦌) (ha : ρOp.app (op ⦋0⦌) eOp = a₁)
        (hb : ρOp.app (op ⦋0⦌) w = a₂)
        (hρe : (SSet.const eOp : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ ρOp = SSet.const a₁)
        (hρw : (SSet.const w : (Δ[0] : SSet.{u}) ⟶ E.op) ≫ ρOp = SSet.const a₂),
        simplicialOvercategoryFiberChange (r := SSet.const a₂) (SSet.const w) (𝟙 Δ[0]) ρOp
            (by rw [Category.id_comp, hρw]) (SSet.const eOp) ≫
          eqToHom (congrArg (simplicialOvercategoryFiber (SSet.const a₂)) hρe) =
        HigherToposTheory.rightMappingSpaceMap ρOp eOp w ≫
          eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace ha hb) := by
      rintro _ _ rfl rfl hρe hρw
      simp only [eqToHom_refl, Category.comp_id]
      apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
      apply Subtype.ext
      rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceMap ρOp eOp w),
        HigherToposTheory.rightMappingSpaceMap_homEquiv,
        HigherToposTheory.rightMappingSpaceHomEquiv_val,
        HigherToposTheory.rightMappingSpaceHomEquiv_val]
      have h1 : ∀ {T : SSet.{u}} {z₁ z₂ : (Δ[0] : SSet.{u}) ⟶ B.op} (hz : z₁ = z₂)
          (g : T ⟶ simplicialOvercategoryFiber
            (SSet.const (ρOp.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u}) ⟶ B.op) z₁),
          (simplicialOvercategoryFiberHomEquiv
            (SSet.const (ρOp.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u}) ⟶ B.op) z₂ T
            (g ≫ eqToHom (congrArg (simplicialOvercategoryFiber
              (SSet.const (ρOp.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u}) ⟶ B.op)) hz))).val =
          (simplicialOvercategoryFiberHomEquiv
            (SSet.const (ρOp.app (op ⦋0⦌) w) : (Δ[0] : SSet.{u}) ⟶ B.op) z₁ T g).val := by
        rintro _ _ _ rfl g; simp
      rw [h1 hρe, ← Category.id_comp (simplicialOvercategoryFiberChange (SSet.const w) (𝟙 Δ[0]) ρOp
        (by rw [Category.id_comp, hρw]) (SSet.const eOp)),
        simplicialOvercategoryFiberHomEquiv_change, ← prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    exact hAux αOp wB hα hw' hρOp_e hw
  have hRightRung : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap ρOp eOp vOp) := by
    let W := simplicialGeometricWeakEquivalences.{u}
    let mMid : simplicialOvercategoryFiber γOp (SSet.const eOp) ⟶
        simplicialOvercategoryFiber (γOp ≫ ρOp) (SSet.const αOp) :=
      simplicialOvercategoryFiberChange γOp (𝟙 Δ[1]) ρOp (by rw [Category.id_comp]) (SSet.const eOp) ≫
        eqToHom (congrArg (simplicialOvercategoryFiber (γOp ≫ ρOp)) hρOp_e)
    let mL : simplicialOvercategoryFiber (SSet.const v'Op) (SSet.const eOp) ⟶
        simplicialOvercategoryFiber (SSet.const β'Op) (SSet.const αOp) :=
      simplicialOvercategoryFiberChange (r := SSet.const β'Op) (SSet.const v'Op) (𝟙 Δ[0]) ρOp
        (by rw [Category.id_comp, hρOp_v']) (SSet.const eOp) ≫
        eqToHom (congrArg (simplicialOvercategoryFiber (SSet.const β'Op)) hρOp_e)
    let mR : simplicialOvercategoryFiber (SSet.const vOp) (SSet.const eOp) ⟶
        simplicialOvercategoryFiber (SSet.const ρvOp) (SSet.const αOp) :=
      simplicialOvercategoryFiberChange (r := SSet.const ρvOp) (SSet.const vOp) (𝟙 Δ[0]) ρOp
        (by rw [Category.id_comp, hρOp_v]) (SSet.const eOp) ≫
        eqToHom (congrArg (simplicialOvercategoryFiber (SSet.const ρvOp)) hρOp_e)
    have hEqVal : ∀ {T K Z : SSet.{u}} {p : K ⟶ Z} {a₁ a₂ : (Δ[0] : SSet.{u}) ⟶ Z} (ha : a₁ = a₂)
        (g : T ⟶ simplicialOvercategoryFiber p a₁),
        (simplicialOvercategoryFiberHomEquiv p a₂ T
          (g ≫ eqToHom (congrArg (simplicialOvercategoryFiber p) ha))).val =
        (simplicialOvercategoryFiberHomEquiv p a₁ T g).val := by
      rintro _ _ _ _ _ _ rfl g; simp
    have hSqL : mMid ≫ simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := SSet.const β'Op)
          (stdSimplex.δ 1) (by rw [← Category.assoc, hγOp1, hρOp_v']) (SSet.const αOp) =
        simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const v'Op)
          (stdSimplex.δ 1) hγOp1 (SSet.const eOp) ≫ mL := by
      apply (simplicialOvercategoryFiberHomEquiv (SSet.const β'Op) (SSet.const αOp) _).injective
      apply Subtype.ext
      dsimp only [mMid, mL]
      rw [simplicialOvercategoryFiberHomEquiv_restrict, hEqVal hρOp_e,
        ← Category.id_comp (simplicialOvercategoryFiberChange γOp (𝟙 Δ[1]) ρOp _ _),
        simplicialOvercategoryFiberHomEquiv_change,
        ← Category.assoc (simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const v'Op)
          (stdSimplex.δ 1) hγOp1 (SSet.const eOp)),
        hEqVal hρOp_e, simplicialOvercategoryFiberHomEquiv_change,
        ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const v'Op)
          (stdSimplex.δ 1) hγOp1 (SSet.const eOp)),
        simplicialOvercategoryFiberHomEquiv_restrict]
      simp only [Category.assoc, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hSqR : mMid ≫ simplicialOvercategoryFiberRestrict (p := γOp ≫ ρOp) (r := SSet.const ρvOp)
          (stdSimplex.δ 0) (by rw [← Category.assoc, hγOp0, hρOp_v]) (SSet.const αOp) =
        simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const vOp)
          (stdSimplex.δ 0) hγOp0 (SSet.const eOp) ≫ mR := by
      apply (simplicialOvercategoryFiberHomEquiv (SSet.const ρvOp) (SSet.const αOp) _).injective
      apply Subtype.ext
      dsimp only [mMid, mR]
      rw [simplicialOvercategoryFiberHomEquiv_restrict, hEqVal hρOp_e,
        ← Category.id_comp (simplicialOvercategoryFiberChange γOp (𝟙 Δ[1]) ρOp _ _),
        simplicialOvercategoryFiberHomEquiv_change,
        ← Category.assoc (simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const vOp)
          (stdSimplex.δ 0) hγOp0 (SSet.const eOp)),
        hEqVal hρOp_e, simplicialOvercategoryFiberHomEquiv_change,
        ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := γOp) (r := SSet.const vOp)
          (stdSimplex.δ 0) hγOp0 (SSet.const eOp)),
        simplicialOvercategoryFiberHomEquiv_restrict]
      simp only [Category.assoc, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hmL : W mL := by
      rw [show mL = _ from hFiberChangeEq v'Op β'Op hρOp_v']
      exact W.comp_mem _ _ hLeftRung (W.of_isIso _)
    have hmMid : W mMid :=
      W.of_postcomp _ _ hBotLeft (by rw [hSqL]; exact W.comp_mem _ _ hTopLeft hmL)
    have hmR : W mR :=
      W.of_precomp _ _ hTopRight (by rw [← hSqR]; exact W.comp_mem _ _ hmMid hBotRight)
    rw [show mR = _ from hFiberChangeEq vOp ρvOp hρOp_v] at hmR
    exact W.of_postcomp _ _ (W.of_isIso _) hmR
  -- Step 4: Transfer from `HigherToposTheory.rightMappingSpaceMap ρOp eOp vOp` back to `HigherToposTheory.rightMappingSpaceMap ρ v e`!
  have hSharedOp : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap ρOp eOp vOp) := by
    let W := simplicialGeometricWeakEquivalences.{u}
    have hnat := rightMappingSpaceIso_naturality ρOp eOp vOp
    exact (W.cancel_left_of_respectsIso (rightMappingSpaceIso eOp vOp).hom _).1
      (by rw [← hnat]; exact W.comp_mem _ _ hRightRung (W.of_isIso _))
  have hLeft : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.leftMappingSpaceMap ρ v e) := by
    apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
    let W := simplicialGeometricWeakEquivalences.{u}
    have hnat := leftMappingSpaceOpIso_naturality ρ v e
    exact (W.cancel_right_of_respectsIso _ (leftMappingSpaceOpIso _ _).hom).1
      (by rw [hnat]; exact W.comp_mem _ _ (W.of_isIso _) hSharedOp)
  have : (leftMappingSpace v e).KanComplex := leftMappingSpace_kanComplex v e
  have : (leftMappingSpace (ρ.app (op ⦋0⦌) v) (ρ.app (op ⦋0⦌) e)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hInvL : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.leftMappingSpaceMap ρ v e) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hLeft)
  have hInvR : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap ρ v e) :=
    (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap ρ v e).1 hInvL
  have hSharedR : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap ρ v e) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hInvR
  let W := simplicialGeometricWeakEquivalences.{u}
  have hnat := rightMappingSpaceIso_naturality ρ v e
  exact (W.cancel_right_of_respectsIso _ (rightMappingSpaceIso _ _).hom).1
    (by rw [hnat]; exact W.comp_mem _ _ (W.of_isIso _) hSharedR)

end ConeRetractionFiberwise

/-! ### Cofinality of the canonical slice lift -/

section SliceLiftCofinality

/-- For any simplicial set `C`, the overcategory over the initial simplicial set is canonically
isomorphic to `C` via `simplicialOvercategoryProjection (initial.to C)`. -/
private theorem isIso_simplicialOvercategoryProjection_initial (C : SSet.{u}) :
    IsIso (simplicialOvercategoryProjection (initial.to C)) := by
  let inv : C ⟶ simplicialOvercategory (initial.to C) :=
    (simplicialOvercategoryHomEquiv (initial.to C) C).symm
      ⟨(simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) C).inv, initial.hom_ext _ _⟩
  refine ⟨inv, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv (initial.to C) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [inv]
    rw [Equiv.apply_symm_apply]
    have hnat : simplicialJoinBifunctor.map
          (simplicialOvercategoryProjection (initial.to C) ×ₘ 𝟙 (⊥_ SSet.{u})) ≫
        (simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) C).inv =
        (simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) _).inv ≫
          simplicialOvercategoryProjection (initial.to C) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact simplicialJoinInl_naturality (simplicialOvercategoryProjection (initial.to C)) (𝟙 _)
    rw [hnat, ← cancel_epi (simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) _).hom,
      Iso.hom_inv_id_assoc]
    exact (simplicialOvercategoryProjection_homEquiv (initial.to C) (𝟙 _)).trans rfl
  · rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [inv]
    rw [Equiv.apply_symm_apply]
    exact (simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) C).hom_inv_id

/-- For any inner fibration `q : E ⟶ S` and any diagram `p : L ⟶ E`, the canonical comparison
`E_{/p} ⟶ E ×_S S_{/(p ≫ q)}` is a right fibration. -/
private theorem isRightFibration_overcategory_comparison {L E S : SSet.{u}}
    (p : L ⟶ E) (q : E ⟶ S) [InnerFibration q] :
    IsRightFibration (pullback.lift
      (simplicialOvercategoryProjection p)
      (simplicialOvercategoryPostcomp p q)
      (simplicialOvercategoryPostcomp_projection p q).symm :
      simplicialOvercategory p ⟶ pullback q (simplicialOvercategoryProjection (p ≫ q))) := by
  let k : (⊥_ SSet.{u}) ⟶ L := initial.to L
  have : Mono k := inferInstanceAs (Mono (initial.to L))
  have hrf : IsRightFibration (simplicialOvercategoryRelativeComparison k p q) :=
    isRightFibration_simplicialOvercategoryRelativeComparison k p q
  have hkE : k ≫ p = initial.to E := initial.hom_ext _ _
  have hkS : k ≫ p ≫ q = initial.to S := initial.hom_ext _ _
  let : IsIso (simplicialOvercategoryProjection (k ≫ p)) := by
    rw [hkE]; exact isIso_simplicialOvercategoryProjection_initial E
  let : IsIso (simplicialOvercategoryProjection (k ≫ p ≫ q)) := by
    rw [hkS]; exact isIso_simplicialOvercategoryProjection_initial S
  let eE : simplicialOvercategory (k ≫ p) ≅ E := asIso (simplicialOvercategoryProjection (k ≫ p))
  let eS : simplicialOvercategory (k ≫ p ≫ q) ≅ S :=
    asIso (simplicialOvercategoryProjection (k ≫ p ≫ q))
  have hChg : simplicialOvercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 (⊥_ SSet.{u})) q
        (by rw [Category.id_comp, Category.assoc]) ≫ eS.hom = eE.hom ≫ q :=
    simplicialOvercategoryChange_projection (k ≫ p) (𝟙 _) q (by rw [Category.id_comp, Category.assoc])
  have hRst : simplicialOvercategoryRestrict (p := p ≫ q) (r := k ≫ p ≫ q) k rfl ≫ eS.hom =
      simplicialOvercategoryProjection (p ≫ q) :=
    simplicialOvercategoryRestrict_projection k rfl
  let toPb : relativeSimplicialOvercategory k p q ⟶
      pullback q (simplicialOvercategoryProjection (p ≫ q)) :=
    pullback.lift (pullback.fst _ _ ≫ eE.hom) (pullback.snd _ _)
      (by rw [Category.assoc, ← hChg, pullback.condition_assoc, hRst])
  let fromPb : pullback q (simplicialOvercategoryProjection (p ≫ q)) ⟶
      relativeSimplicialOvercategory k p q :=
    pullback.lift (pullback.fst _ _ ≫ eE.inv) (pullback.snd _ _)
      (by
        apply (cancel_mono eS.hom).1
        rw [Category.assoc, Category.assoc, hChg, Category.assoc, Iso.inv_hom_id_assoc, hRst]
        exact pullback.condition)
  let eRel : relativeSimplicialOvercategory k p q ≅
      pullback q (simplicialOvercategoryProjection (p ≫ q)) :=
    { hom := toPb
      inv := fromPb
      hom_inv_id := by apply pullback.hom_ext <;> simp [toPb, fromPb]
      inv_hom_id := by apply pullback.hom_ext <;> simp [toPb, fromPb] }
  have hEq : simplicialOvercategoryRelativeComparison k p q ≫ eRel.hom =
      pullback.lift (simplicialOvercategoryProjection p) (simplicialOvercategoryPostcomp p q)
        (simplicialOvercategoryPostcomp_projection p q).symm := by
    apply pullback.hom_ext
    · simp only [eRel, toPb, Category.assoc, pullback.lift_fst,
        simplicialOvercategoryRelativeComparison_fst_assoc]
      exact simplicialOvercategoryRestrict_projection k rfl
    · simp only [eRel, toPb, Category.assoc, pullback.lift_snd,
        simplicialOvercategoryRelativeComparison_snd]
  rw [← hEq]
  let : IsIso eRel.hom := ⟨⟨eRel.inv, eRel.hom_inv_id, eRel.inv_hom_id⟩⟩
  exact (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.comp_mem _ _ ((isRightFibration_iff_rightFibrations _).1 hrf)
      (rightFibrations.of_isIso eRel.hom))

private theorem simplicialUndercategoryPostcomp_projection {K C D : SSet.{u}}
    (p : K ⟶ C) (q : C ⟶ D) :
    simplicialUndercategoryPostcomp p q ≫ simplicialUndercategoryProjection (p ≫ q) =
      simplicialUndercategoryProjection p ≫ q := by
  rw [simplicialUndercategoryProjection_homEquiv, ← Category.id_comp (simplicialUndercategoryPostcomp p q),
    simplicialUndercategoryHomEquiv_postcomp, ← Category.assoc,
    ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Core slice-lift cofinality theorem.** Given a fully faithful map `f : B ⟶ X` of
quasicategories, a diagram `d : K ⟶ B` from a quasicategory `K`, and a cone `c : K▷ ⟶ X`
extending `d ≫ f` with apex `y` such that for every `b : B _⦋0⦌` the restriction
`X_{f(b)/} ×_X K ⟶ X_{f(b)/} ×_X K▷` is a geometric weak equivalence, the induced lift
`φ : K ⟶ B ×_X X_{/y}` is cofinal. -/
theorem isCofinal_toSlicePullback_of_compactTestCone
    {K B X : SSet.{u}} [K.Quasicategory] [B.Quasicategory] [X.Quasicategory]
    (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (d : K ⟶ B) (c : simplicialRightCone K ⟶ X)
    (hc_eq : simplicialRightConeDiagram.app K ≫ c = d ≫ f)
    (hTest : ∀ b : B _⦋0⦌,
      simplicialGeometricWeakEquivalences (pullback.fst
        (pullback.snd (simplicialUndercategoryProjection
          (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X)) c)
        (simplicialRightConeDiagram.app K))) :
    let y : X _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
    let cOver : K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) :=
      (simplicialOvercategoryHomEquiv (SSet.const y) K).symm ⟨c, by
        change simplicialRightConePoint.app K ≫ c = SSet.const y
        have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
        rw [h, SSet.const_comp]⟩
    IsCofinal (pullback.lift cOver d (by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [cOver]
      rw [Equiv.apply_symm_apply]
      exact hc_eq) :
      K ⟶ pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) f) := by
  intro y cOver
  let apex : (simplicialRightCone K) _⦋0⦌ := simplicialRightConeVertex K
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  have hConePtEq : simplicialRightConePoint.app K = SSet.const apex := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
  let By := pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) f
  let πOver : By ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) :=
    pullback.fst _ f
  let πB : By ⟶ B := pullback.snd _ f
  let : InnerFibration πB := (innerFibration_iff πB).2
    (rightFibrations_le_innerFibrations πB (rightFibrations.of_isPullback
      (IsPullback.of_hasPullback _ f)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (SSet.const y)))))
  let : By.Quasicategory := quasicategory_of_innerFibration πB
  let φ : K ⟶ By := pullback.lift cOver d (by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [cOver]
    rw [Equiv.apply_symm_apply]
    exact hc_eq)
  rw [isCofinal_iff_isWeaklyContractible_pullback φ]
  intro e
  let b : B _⦋0⦌ := πB.app (op ⦋0⦌) e
  let eX : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
    πOver.app (op ⦋0⦌) e
  have heX_proj : (SSet.const eX : (Δ[0] : SSet.{u}) ⟶ _) ≫
      simplicialOvercategoryProjection (SSet.const y) = SSet.const (f.app (op ⦋0⦌) b) := by
    have h1 : (SSet.const e : (Δ[0] : SSet.{u}) ⟶ By) ≫ πOver = SSet.const eX := SSet.const_comp e πOver
    have h2 : (SSet.const e : (Δ[0] : SSet.{u}) ⟶ By) ≫ πB = SSet.const b := SSet.const_comp e πB
    rw [← h1, Category.assoc, pullback.condition, ← Category.assoc, h2, SSet.const_comp]
  let r0 : (Δ[0] : SSet.{u}) ⟶
      simplicialUndercategory ((SSet.const eX : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialOvercategoryProjection (SSet.const y)) :=
    overcategoryDiagramTranspose (SSet.const y) (SSet.const eX)
  let eU : simplicialUndercategory ((SSet.const eX : (Δ[0] : SSet.{u}) ⟶ _) ≫
        simplicialOvercategoryProjection (SSet.const y)) ≅
      simplicialUndercategory (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X) :=
    eqToIso (congrArg simplicialUndercategory heX_proj)
  have heU_proj : eU.hom ≫ simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)) =
      simplicialUndercategoryProjection _ := by
    have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ X} (hp : p₁ = p₂),
        (eqToIso (congrArg simplicialUndercategory hp)).hom ≫
          simplicialUndercategoryProjection p₂ = simplicialUndercategoryProjection p₁ := by
      rintro _ _ rfl; exact Category.id_comp _
    exact hAux heX_proj
  let r : (Δ[0] : SSet.{u}) ⟶
      simplicialUndercategory (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X) :=
    r0 ≫ eU.hom
  have hr_proj : r ≫ simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)) =
      SSet.const y := by
    rw [Category.assoc, heU_proj]
    exact overcategoryDiagramTranspose_projection (SSet.const y) (SSet.const eX)
  let E_B := pullback (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) d
  let E_cone := pullback
    (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X)) c
  let q : E_cone ⟶ simplicialRightCone K := pullback.snd _ c
  have hq : leftFibrations q := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ c)
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b))))
  let : InnerFibration q := (innerFibration_iff q).2 (leftFibrations_le_innerFibrations q hq)
  let : E_cone.Quasicategory := quasicategory_of_innerFibration q
  let : (((Functor.const SSet).obj (Δ[0] : SSet.{u})).obj K).KanComplex := kanComplex_standardPoint
  let B_cone := pullback q (simplicialRightConePoint.app K)
  let : B_cone.KanComplex := kanComplex_pullback_of_leftFibrations q hq (simplicialRightConePoint.app K)
  let ι : B_cone ⟶ E_cone := pullback.fst q (simplicialRightConePoint.app K)
  have hPostB_eq : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ f = SSet.const (f.app (op ⦋0⦌) b) :=
    SSet.const_comp b f
  let uB_to_uX : simplicialUndercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ⟶
      simplicialUndercategory (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X) :=
    simplicialUndercategoryPostcomp (SSet.const b) f ≫
      (eqToIso (congrArg simplicialUndercategory hPostB_eq)).hom
  have huB_proj : uB_to_uX ≫ simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)) =
      simplicialUndercategoryProjection (SSet.const b) ≫ f := by
    have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ X} (hp : p₁ = p₂),
        (eqToIso (congrArg simplicialUndercategory hp)).hom ≫
          simplicialUndercategoryProjection p₂ = simplicialUndercategoryProjection p₁ := by
      rintro _ _ rfl; exact Category.id_comp _
    rw [Category.assoc, hAux hPostB_eq, simplicialUndercategoryPostcomp_projection]
  let gEB : E_B ⟶ E_cone :=
    pullback.lift (pullback.fst _ d ≫ uB_to_uX) (pullback.snd _ d ≫ simplicialRightConeDiagram.app K)
      (by rw [Category.assoc, huB_proj, pullback.condition_assoc, Category.assoc, hc_eq])
  let eConePt : (Δ[0] : SSet.{u}) ⟶ E_cone :=
    pullback.lift r (simplicialRightConePoint.app K)
      (by rw [hr_proj, hConePtEq, SSet.const_comp])
  let αPt : (Δ[0] : SSet.{u}) ⟶ B_cone :=
    pullback.lift eConePt (𝟙 Δ[0]) (by rw [pullback.lift_snd, Category.id_comp])
  let α : B_cone _⦋0⦌ := SSet.yonedaEquiv αPt
  let eCone : E_cone _⦋0⦌ := ι.app (op ⦋0⦌) α
  have hαPt : SSet.const α = αPt := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have heConePt : SSet.const eCone = eConePt := by
    rw [← SSet.const_comp α ι, hαPt, pullback.lift_fst]
  let LHS := pullback φ (simplicialUndercategoryProjection (SSet.const e : (Δ[0] : SSet.{u}) ⟶ By))
  let RHS := pullback gEB (simplicialOvercategoryProjection (SSet.const eCone : (Δ[0] : SSet.{u}) ⟶ E_cone))
  -- Step A: Build a pullback square showing `LHS ⟶ RHS` is left cofinal, hence a geometric weak equivalence!
  let lToEB : LHS ⟶ E_B :=
    pullback.lift
      (pullback.snd φ _ ≫ simplicialUndercategoryPostcomp (SSet.const e) πB ≫
        (eqToIso (congrArg simplicialUndercategory (SSet.const_comp e πB))).hom)
      (pullback.fst φ _)
      (by
        have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ B} (hp : p₁ = p₂),
            (eqToIso (congrArg simplicialUndercategory hp)).hom ≫
              simplicialUndercategoryProjection p₂ = simplicialUndercategoryProjection p₁ := by
          rintro _ _ rfl; exact Category.id_comp _
        rw [Category.assoc, Category.assoc, hAux (SSet.const_comp e πB),
          simplicialUndercategoryPostcomp_projection, ← pullback.condition_assoc,
          pullback.lift_snd])
  let lOverR : LHS ⟶ simplicialOvercategory r :=
    pullback.snd φ _ ≫ simplicialUndercategoryPostcomp (SSet.const e) πOver ≫
      (eqToIso (congrArg simplicialUndercategory (SSet.const_comp e πOver))).hom ≫
      (simplicialUndercategoryOvercategoryIso (SSet.const y) (SSet.const eX)).hom ≫
      simplicialOvercategoryPostcomp r0 eU.hom
  have hlOver_join : (simplicialOvercategoryHomEquiv r LHS lOverR).val ≫
      simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)) =
      simplicialJoinBifunctor.map (pullback.fst φ _ ×ₘ 𝟙 Δ[0]) ≫ c := by
    have hAuxPost : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶
          simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)} (hp : p₁ = p₂),
        (eqToIso (congrArg simplicialUndercategory hp)).hom ≫
          simplicialUndercategoryProjection p₂ = simplicialUndercategoryProjection p₁ := by
      rintro _ _ rfl; exact Category.id_comp _
    have hPostO : (simplicialOvercategoryPostcomp r0 eU.hom ≫
        simplicialOvercategoryChange (r := SSet.const y) r (𝟙 Δ[0])
          (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)))
          (by rw [Category.id_comp, hr_proj])) =
        simplicialOvercategoryChange (r := SSet.const y) r0 (𝟙 Δ[0])
          (simplicialUndercategoryProjection _)
          (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) := by
      apply (simplicialOvercategoryHomEquiv (SSet.const y) _).injective
      apply Subtype.ext
      have hR := simplicialOvercategoryHomEquiv_change (r := SSet.const y) r0 (𝟙 Δ[0])
        (simplicialUndercategoryProjection _)
        (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) (𝟙 _)
      rw [Category.id_comp] at hR
      rw [simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryPostcomp r0 eU.hom),
        simplicialOvercategoryHomEquiv_postcomp, Category.assoc, heU_proj, hR]
    have h1 := simplicialOvercategoryHomEquiv_change (r := SSet.const y) r (𝟙 Δ[0])
      (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)))
      (by rw [Category.id_comp, hr_proj]) lOverR
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
    have h2 : lOverR ≫ simplicialOvercategoryChange (r := SSet.const y) r (𝟙 Δ[0])
          (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)))
          (by rw [Category.id_comp, hr_proj]) =
        pullback.fst φ _ ≫ cOver := by
      dsimp only [lOverR]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hPostO,
        simplicialUndercategoryOvercategoryIso_hom_change, hAuxPost (SSet.const_comp e πOver),
        simplicialUndercategoryPostcomp_projection, ← pullback.condition_assoc,
        pullback.lift_fst]
    rw [← h1, h2, simplicialOvercategoryHomEquiv_naturality]
    dsimp only [cOver]
    rw [Equiv.apply_symm_apply]
  let lToOver : LHS ⟶ simplicialOvercategory (SSet.const eCone : (Δ[0] : SSet.{u}) ⟶ E_cone) :=
    (simplicialOvercategoryHomEquiv (SSet.const eCone) LHS).symm
      ⟨pullback.lift (simplicialOvercategoryHomEquiv r LHS lOverR).val
        (simplicialJoinBifunctor.map (pullback.fst φ _ ×ₘ 𝟙 Δ[0])) hlOver_join,
        by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, heConePt, pullback.lift_fst]
            exact (simplicialOvercategoryHomEquiv r LHS lOverR).property
          · rw [Category.assoc, pullback.lift_snd, heConePt, pullback.lift_snd]
            exact (simplicialJoinInr_naturality (pullback.fst φ _) (𝟙 Δ[0])).trans
              (Category.id_comp _)⟩
  have hlToRHS_comm : lToEB ≫ gEB = lToOver ≫ simplicialOvercategoryProjection (SSet.const eCone) := by
    apply pullback.hom_ext
    · have hR : lToOver ≫ simplicialOvercategoryProjection (SSet.const eCone) ≫ pullback.fst _ c =
          lOverR ≫ simplicialOvercategoryProjection r := by
        rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv]
        dsimp only [lToOver]
        rw [Equiv.apply_symm_apply, Category.assoc, pullback.lift_fst,
          ← simplicialOvercategoryProjection_homEquiv]
      rw [Category.assoc, Category.assoc, hR]
      dsimp only [lToEB, gEB, lOverR, uB_to_uX, r]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        simplicialOvercategoryPostcomp_projection]
      rw [reassoc_of% simplicialUndercategoryOvercategoryIso_hom_projection]
      have hAux2 : ∀ {Z : SSet.{u}} {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ Z} (hp : p₁ = p₂)
          (m : LHS ⟶ simplicialUndercategory p₁),
          (simplicialUndercategoryHomEquiv p₂ LHS (m ≫ (eqToIso (congrArg simplicialUndercategory hp)).hom)).val =
          (simplicialUndercategoryHomEquiv p₁ LHS m).val := by
        rintro _ _ _ rfl m; simp
      apply (simplicialUndercategoryHomEquiv (SSet.const (f.app (op ⦋0⦌) b)) LHS).injective
      apply Subtype.ext
      simp only [← Category.assoc]
      rw [hAux2 hPostB_eq, simplicialUndercategoryHomEquiv_postcomp,
        hAux2 (SSet.const_comp e πB), simplicialUndercategoryHomEquiv_postcomp,
        hAux2 heX_proj, simplicialUndercategoryHomEquiv_postcomp,
        hAux2 (SSet.const_comp e πOver), simplicialUndercategoryHomEquiv_postcomp,
        Category.assoc, Category.assoc, pullback.condition]
    · have hR : lToOver ≫ simplicialOvercategoryProjection (SSet.const eCone) ≫ q =
          pullback.fst φ _ ≫ simplicialRightConeDiagram.app K := by
        rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv]
        dsimp only [lToOver]
        rw [Equiv.apply_symm_apply, Category.assoc, pullback.lift_snd]
        exact (simplicialJoinInl_naturality (pullback.fst φ _) (𝟙 Δ[0])).trans rfl
      rw [Category.assoc, Category.assoc, hR]
      simp [lToEB, gEB]
  let lToRHS : LHS ⟶ RHS := pullback.lift lToEB lToOver hlToRHS_comm
  have hLHS_RHS : simplicialGeometricWeakEquivalences lToRHS := by
    let P_K := pullback
      (simplicialOvercategoryProjection (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K))
      (simplicialRightConeDiagram.app K)
    let pK : P_K ⟶ K := pullback.snd _ _
    have hpK_triv : trivialKanFibrations pK :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection apex).1
          isFinal_simplicialRightConeVertex)
    let sK_over : K ⟶ simplicialOvercategory (SSet.const apex : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K) :=
      (simplicialOvercategoryHomEquiv (SSet.const apex) K).symm ⟨𝟙 _, by
        rw [Category.comp_id]; exact hConePtEq⟩
    let sK : K ⟶ P_K := pullback.lift sK_over (𝟙 K) (by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [sK_over]
      rw [Equiv.apply_symm_apply, Category.comp_id, Category.id_comp]; rfl)
    have hsK : sK ≫ pK = 𝟙 K := pullback.lift_snd _ _ _
    let M := pullback (pullback.snd (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) d) pK
    let pM : M ⟶ E_B := pullback.fst _ pK
    have hpM_triv : trivialKanFibrations pM :=
      trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ pK).flip hpK_triv
    let sM : E_B ⟶ M := pullback.lift (𝟙 E_B) (pullback.snd _ d ≫ sK)
      (by rw [Category.id_comp, Category.assoc, hsK, Category.comp_id])
    have hsM : sM ≫ pM = 𝟙 E_B := pullback.lift_fst _ _ _
    have hsM_la : leftAnodyneExtensions sM :=
      leftAnodyneExtensions_of_section (by rw [← trivialKanFibrations_eq_rlp_monomorphisms]; exact hpM_triv) sM hsM
    have hsM_lcof : IsLeftCofinal sM :=
      (isLeftCofinal_iff_isCofinal_opFunctor sM).2
        (isCofinal_of_isRightAnodyne
          ((isRightAnodyne_iff_rightAnodyneExtensions _).2
            ((leftAnodyneExtensions_iff_op_rightAnodyneExtensions sM).1 hsM_la)))
    -- Map `RHS ⟶ M` is a right fibration (pullback of `isRightFibration_overcategory_comparison`)!
    have hqCone : (SSet.const eCone : (Δ[0] : SSet.{u}) ⟶ E_cone) ≫ q = SSet.const apex := by
      rw [heConePt, pullback.lift_snd, hConePtEq]
    let compE : simplicialOvercategory (SSet.const eCone : (Δ[0] : SSet.{u}) ⟶ E_cone) ⟶
        pullback q (simplicialOvercategoryProjection (SSet.const eCone ≫ q)) :=
      pullback.lift
        (simplicialOvercategoryProjection (SSet.const eCone))
        (simplicialOvercategoryPostcomp (SSet.const eCone) q)
        (simplicialOvercategoryPostcomp_projection (SSet.const eCone) q).symm
    have hCompRF : IsRightFibration compE :=
      isRightFibration_overcategory_comparison (SSet.const eCone) q
    let toBase : M ⟶ pullback q (simplicialOvercategoryProjection (SSet.const eCone ≫ q)) :=
      pullback.lift (pM ≫ gEB)
        (pullback.snd _ pK ≫ pullback.fst _ _ ≫
          (eqToIso (congrArg simplicialOvercategory hqCone.symm)).hom)
        (by
          have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K} (hp : p₁ = p₂),
              (eqToIso (congrArg simplicialOvercategory hp)).hom ≫
                simplicialOvercategoryProjection p₂ = simplicialOvercategoryProjection p₁ := by
            rintro _ _ rfl; exact Category.id_comp _
          dsimp only [pM]
          rw [Category.assoc, Category.assoc, Category.assoc, hAux hqCone.symm,
            pullback.lift_snd, ← Category.assoc, pullback.condition, Category.assoc,
            pullback.condition])
    let rToM : RHS ⟶ M :=
      pullback.lift (pullback.fst gEB _)
        (pullback.lift
          (pullback.snd gEB _ ≫ simplicialOvercategoryPostcomp (SSet.const eCone) q ≫
            (eqToIso (congrArg simplicialOvercategory hqCone)).hom)
          (pullback.fst gEB _ ≫ pullback.snd _ d)
          (by
            have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K} (hp : p₁ = p₂),
                (eqToIso (congrArg simplicialOvercategory hp)).hom ≫
                  simplicialOvercategoryProjection p₂ = simplicialOvercategoryProjection p₁ := by
              rintro _ _ rfl; exact Category.id_comp _
            rw [Category.assoc, Category.assoc, hAux hqCone, simplicialOvercategoryPostcomp_projection,
              ← pullback.condition_assoc, pullback.lift_snd, Category.assoc]))
        (by rw [pullback.lift_snd])
    have hRHS_pb : IsPullback rToM (pullback.snd gEB _) toBase compE := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk rToM (pullback.snd gEB _) (by
          apply pullback.hom_ext
          · simp only [rToM, toBase, compE, pM, Category.assoc, pullback.lift_fst,
              pullback.lift_fst_assoc, pullback.condition]
          · simp only [rToM, toBase, compE, Category.assoc, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc]
            have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K} (hp : p₁ = p₂),
                (eqToIso (congrArg simplicialOvercategory hp)).hom ≫
                  (eqToIso (congrArg simplicialOvercategory hp.symm)).hom = 𝟙 _ := by
              rintro _ _ rfl; exact Category.id_comp _
            rw [hAux hqCone, Category.comp_id]))
        fun s ↦ ?_)
      let l : s.pt ⟶ RHS := pullback.lift (s.fst ≫ pM) s.snd (by
        have h1 := congrArg (· ≫ pullback.fst _ _) s.condition
        simpa [toBase, compE] using h1)
      refine ⟨l, ?_, pullback.lift_snd _ _ _, fun {m} hm1 hm2 ↦ ?_⟩
      · dsimp only [PullbackCone.mk_fst]
        apply pullback.hom_ext
        · simp [l, rToM, pM]
        · apply pullback.hom_ext
          · simp only [l, rToM, Category.assoc, pullback.lift_snd, pullback.lift_fst,
              pullback.lift_snd_assoc]
            have h2 := congrArg (· ≫ pullback.snd _ _) s.condition
            simp only [toBase, compE, Category.assoc, pullback.lift_snd] at h2
            have h2' := congrArg (· ≫ (eqToIso (congrArg simplicialOvercategory hqCone)).hom) h2
            have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K} (hp : p₁ = p₂)
                (u : s.pt ⟶ simplicialOvercategory p₂),
                u ≫ (eqToIso (congrArg simplicialOvercategory hp.symm)).hom ≫
                  (eqToIso (congrArg simplicialOvercategory hp)).hom = u := by
              rintro _ _ rfl u; simp
            simpa only [Category.assoc] using h2'.symm.trans (by
              simp only [← Category.assoc]
              have := hAux hqCone (s.fst ≫
                pullback.snd (pullback.snd (simplicialUndercategoryProjection (SSet.const b)) d) pK ≫
                pullback.fst (simplicialOvercategoryProjection (SSet.const apex))
                  (simplicialRightConeDiagram.app K))
              simpa only [Category.assoc] using this)
          · simp only [l, rToM, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
            exact congrArg (s.fst ≫ ·) (pullback.condition (f := pullback.snd _ d) (g := pK))
      · dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
        exact pullback.hom_ext (k := m) (l := l)
          (by simp only [l, pullback.lift_fst, ← hm1, Category.assoc, rToM, pM, pullback.lift_fst])
          (by simp only [l, pullback.lift_snd, ← hm2])
    have hrToM_rf : IsRightFibration rToM :=
      (isRightFibration_iff_rightFibrations rToM).2
        (rightFibrations.of_isPullback hRHS_pb.flip ((isRightFibration_iff_rightFibrations _).1 hCompRF))
    -- Now verify that `LHS ⟶ RHS` is the pullback of `sM : E_B ⟶ M` along `rToM : RHS ⟶ M`!
    have hLHS_pb : IsPullback lToEB lToRHS sM rToM := by
      have hComm : lToEB ≫ sM = lToRHS ≫ rToM := by
        apply pullback.hom_ext
        · simp [lToEB, lToRHS, sM, rToM]
        · apply pullback.hom_ext
          · simp only [lToEB, lToRHS, sM, rToM, Category.assoc, pullback.lift_snd,
              pullback.lift_fst, pullback.lift_snd_assoc]
            apply (simplicialOvercategoryHomEquiv (SSet.const apex) LHS).injective
            apply Subtype.ext
            have hAuxO : ∀ {T : SSet.{u}} {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K}
                (hp : p₁ = p₂) (u : T ⟶ simplicialOvercategory p₁),
                (simplicialOvercategoryHomEquiv p₂ T
                  (u ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
                (simplicialOvercategoryHomEquiv p₁ T u).val := by
              rintro _ _ _ rfl u; simp
            rw [simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, hAuxO hqCone,
              simplicialOvercategoryHomEquiv_postcomp]
            have hL1 : (simplicialOvercategoryHomEquiv (SSet.const eCone) LHS lToOver).val ≫
                pullback.snd _ c =
                simplicialJoinBifunctor.map (pullback.fst φ _ ×ₘ 𝟙 Δ[0]) := by
              dsimp only [lToOver]
              rw [Equiv.apply_symm_apply, pullback.lift_snd]
            have hS1 : (simplicialOvercategoryHomEquiv (SSet.const apex) K
                (sK ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const apex))
                  (simplicialRightConeDiagram.app K))).val = 𝟙 (simplicialJoin K Δ[0]) := by
              dsimp only [sK]
              rw [pullback.lift_fst]
              dsimp only [sK_over]
              rw [Equiv.apply_symm_apply]
            rw [hL1, hS1, Category.comp_id]
          · simp [lToEB, lToRHS, sM, rToM, sK]
      have hlToRHS_fst : lToRHS ≫ pullback.fst gEB _ = lToEB := pullback.lift_fst _ _ _
      have hlToRHS_snd : lToRHS ≫ pullback.snd gEB _ = lToOver := pullback.lift_snd _ _ _
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk lToEB lToRHS hComm) fun s ↦ ?_)
      have hK_eq : s.fst ≫ pullback.snd _ d = s.snd ≫ pullback.fst gEB _ ≫ pullback.snd _ d := by
        have h1 := congrArg (· ≫ pM) s.condition
        simp only [Category.assoc, hsM, Category.comp_id] at h1
        have h2 : s.fst = s.snd ≫ pullback.fst gEB _ := by simpa [rToM, pM] using h1
        rw [h2, Category.assoc]
      have hCone_eq : (simplicialOvercategoryHomEquiv (SSet.const eCone) s.pt (s.snd ≫ pullback.snd gEB _)).val ≫
          pullback.snd _ c =
          simplicialJoinBifunctor.map ((s.fst ≫ pullback.snd _ d) ×ₘ 𝟙 Δ[0]) := by
        have h2 := congrArg (· ≫ pullback.snd _ pK ≫ pullback.fst _ _) s.condition
        simp only [sM, rToM, sK, Category.assoc, pullback.lift_fst,
          pullback.lift_snd_assoc] at h2
        have h3 := congrArg (fun u ↦ (simplicialOvercategoryHomEquiv (SSet.const apex) s.pt u).val) h2
        have hAuxO : ∀ {T : SSet.{u}} {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone K}
            (hp : p₁ = p₂) (u : T ⟶ simplicialOvercategory p₁),
            (simplicialOvercategoryHomEquiv p₂ T
              (u ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
            (simplicialOvercategoryHomEquiv p₁ T u).val := by
          rintro _ _ _ rfl u; simp
        simp only [← Category.assoc] at h3
        rw [hAuxO hqCone, simplicialOvercategoryHomEquiv_postcomp] at h3
        have hS1 : (simplicialOvercategoryHomEquiv (SSet.const apex) K sK_over).val =
            𝟙 (simplicialJoin K Δ[0]) := by
          dsimp only [sK_over]; rw [Equiv.apply_symm_apply]
        have hLHS_eq : (simplicialOvercategoryHomEquiv (SSet.const apex) s.pt
            ((s.fst ≫ pullback.snd _ d) ≫ sK_over)).val =
            simplicialJoinBifunctor.map ((s.fst ≫ pullback.snd _ d) ×ₘ 𝟙 Δ[0]) := by
          rw [simplicialOvercategoryHomEquiv_naturality, hS1, Category.comp_id]
        exact h3.symm.trans hLHS_eq
      -- Build the unique map `s.pt ⟶ LHS` from `s.fst : s.pt ⟶ E_B` and `s.snd : s.pt ⟶ RHS`!
      let tO : s.pt ⟶ simplicialOvercategory r0 :=
        (simplicialOvercategoryHomEquiv r0 s.pt).symm
          ⟨(simplicialOvercategoryHomEquiv (SSet.const eCone) s.pt (s.snd ≫ pullback.snd gEB _)).val ≫
              pullback.fst _ c ≫ eU.inv,
            by
              rw [← Category.assoc,
                (simplicialOvercategoryHomEquiv (SSet.const eCone) s.pt _).property,
                heConePt, pullback.lift_fst_assoc]
              change (r0 ≫ eU.hom) ≫ eU.inv = r0
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
      let tUX : s.pt ⟶ simplicialUndercategory (SSet.const eX) :=
        tO ≫ (simplicialUndercategoryOvercategoryIso (SSet.const y) (SSet.const eX)).inv
      let tU_join : simplicialJoin (Δ[0] : SSet.{u}) s.pt ⟶ By :=
        pullback.lift
          (simplicialUndercategoryHomEquiv (SSet.const eX) s.pt tUX).val
          (simplicialUndercategoryHomEquiv (SSet.const b) s.pt (s.fst ≫ pullback.fst _ d)).val
          (by
            have hUX_proj : (simplicialUndercategoryHomEquiv (SSet.const eX) s.pt tUX).val ≫
                simplicialOvercategoryProjection (SSet.const y) =
                (simplicialUndercategoryHomEquiv _ s.pt (tO ≫ simplicialOvercategoryProjection r0)).val := by
              rw [← simplicialUndercategoryHomEquiv_postcomp,
                ← simplicialUndercategoryOvercategoryIso_hom_projection]
              dsimp only [tUX]
              rw [Category.assoc, Iso.inv_hom_id_assoc]
            have hAuxU : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ X} (hp : p₁ = p₂)
                (u : s.pt ⟶ simplicialUndercategory p₁),
                (simplicialUndercategoryHomEquiv p₂ s.pt
                  (u ≫ (eqToIso (congrArg simplicialUndercategory hp)).hom)).val =
                (simplicialUndercategoryHomEquiv p₁ s.pt u).val := by
              rintro _ _ rfl u; simp
            have hO_proj : tO ≫ simplicialOvercategoryProjection r0 =
                (s.fst ≫ pullback.fst _ d) ≫ uB_to_uX ≫ eU.inv := by
              rw [simplicialOvercategoryProjection_homEquiv r0]
              dsimp only [tO]
              rw [Equiv.apply_symm_apply, ← Category.assoc,
                ← simplicialOvercategoryProjection_homEquiv (SSet.const eCone), Category.assoc]
              have hPB := congrArg (· ≫ pullback.fst _ c ≫ eU.inv)
                (show s.snd ≫ pullback.snd gEB _ ≫ simplicialOvercategoryProjection (SSet.const eCone) =
                    s.snd ≫ pullback.fst gEB _ ≫ gEB from by rw [pullback.condition])
              have h1 := congrArg (· ≫ pM) s.condition
              simp only [Category.assoc, hsM, Category.comp_id] at h1
              have h2 : s.fst = s.snd ≫ pullback.fst gEB _ := by simpa [rToM, pM] using h1
              simpa [gEB, h2, Category.assoc] using hPB
            rw [hUX_proj, hO_proj, ← Category.assoc, ← hAuxU heX_proj, Category.assoc,
              Iso.inv_hom_id, Category.comp_id]
            dsimp only [uB_to_uX]
            rw [← Category.assoc, hAuxU hPostB_eq, simplicialUndercategoryHomEquiv_postcomp])
      let tU : s.pt ⟶ simplicialUndercategory (SSet.const e : (Δ[0] : SSet.{u}) ⟶ By) :=
        (simplicialUndercategoryHomEquiv (SSet.const e) s.pt).symm ⟨tU_join, by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst,
              (simplicialUndercategoryHomEquiv (SSet.const eX) s.pt tUX).property, SSet.const_comp]
          · rw [Category.assoc, pullback.lift_snd,
              (simplicialUndercategoryHomEquiv (SSet.const b) s.pt _).property, SSet.const_comp]⟩
      let l : s.pt ⟶ LHS := pullback.lift (s.fst ≫ pullback.snd _ d) tU (by
        apply pullback.hom_ext
        · simp only [φ, Category.assoc, pullback.lift_fst]
          rw [← Category.assoc tU, simplicialUndercategoryProjection_homEquiv]
          dsimp only [tU, tU_join]
          rw [Equiv.apply_symm_apply, Category.assoc, pullback.lift_fst,
            ← simplicialUndercategoryProjection_homEquiv]
          dsimp only [tUX]
          rw [← simplicialUndercategoryOvercategoryIso_hom_change (SSet.const y) (SSet.const eX),
            Category.assoc, Iso.inv_hom_id_assoc]
          apply (simplicialOvercategoryHomEquiv (SSet.const y) s.pt).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
          dsimp only [tO]
          rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc,
            show eU.inv ≫ simplicialUndercategoryProjection _ =
                simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b)) from by
              rw [← heU_proj, Iso.inv_hom_id_assoc],
            pullback.condition, ← Category.assoc _ (pullback.snd _ c), hCone_eq,
            simplicialOvercategoryHomEquiv_naturality,
            simplicialOvercategoryHomEquiv_naturality]
          dsimp only [cOver]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← simplicialJoinBifunctor.map_comp,
            prod_comp, Category.comp_id]
        · simp only [φ, Category.assoc, pullback.lift_snd]
          rw [← Category.assoc tU, simplicialUndercategoryProjection_homEquiv]
          dsimp only [tU, tU_join]
          rw [Equiv.apply_symm_apply, Category.assoc, pullback.lift_snd,
            ← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition])
      have hAuxU : ∀ {Z : SSet.{u}} {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ Z} (hp : p₁ = p₂)
          (u : s.pt ⟶ simplicialUndercategory p₁),
          (simplicialUndercategoryHomEquiv p₂ s.pt
            (u ≫ (eqToIso (congrArg simplicialUndercategory hp)).hom)).val =
          (simplicialUndercategoryHomEquiv p₁ s.pt u).val := by
        rintro _ _ _ rfl u; simp
      have hl_fst : l ≫ pullback.fst φ _ = s.fst ≫ pullback.snd _ d := pullback.lift_fst _ _ _
      have hl_snd : l ≫ pullback.snd φ _ = tU := pullback.lift_snd _ _ _
      have hl1 : l ≫ lToEB = s.fst := by
        apply pullback.hom_ext
        · apply (simplicialUndercategoryHomEquiv (SSet.const b) s.pt).injective
          apply Subtype.ext
          simp only [l, lToEB, Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
          rw [← Category.assoc, hAuxU (SSet.const_comp e πB),
            simplicialUndercategoryHomEquiv_postcomp]
          dsimp only [tU, tU_join]
          rw [Equiv.apply_symm_apply, pullback.lift_snd]
        · simp [l, lToEB]
      refine ⟨l, hl1, ?_, fun {m} hm1 hm2 ↦ ?_⟩
      · dsimp only [PullbackCone.mk_snd, PullbackCone.mk_pt]
        apply pullback.hom_ext
        · have h1 := congrArg (· ≫ pM) s.condition
          simp only [Category.assoc, hsM, Category.comp_id] at h1
          have h2 : s.fst = s.snd ≫ pullback.fst gEB _ := by simpa [rToM, pM] using h1
          rw [← h2, ← hl1, Category.assoc, hlToRHS_fst]
        · apply (simplicialOvercategoryHomEquiv (SSet.const eCone) s.pt).injective
          apply Subtype.ext
          apply pullback.hom_ext
          · rw [Category.assoc, hlToRHS_snd, simplicialOvercategoryHomEquiv_naturality]
            have hL1 : (simplicialOvercategoryHomEquiv (SSet.const eCone) LHS lToOver).val ≫
                pullback.fst _ c = (simplicialOvercategoryHomEquiv r LHS lOverR).val := by
              dsimp only [lToOver]; rw [Equiv.apply_symm_apply, pullback.lift_fst]
            rw [Category.assoc, hL1, ← simplicialOvercategoryHomEquiv_naturality]
            have hT : (l ≫ pullback.snd φ _ ≫ simplicialUndercategoryPostcomp (SSet.const e) πOver ≫
                (eqToIso (congrArg simplicialUndercategory (SSet.const_comp e πOver))).hom) = tUX := by
              apply (simplicialUndercategoryHomEquiv (SSet.const eX) s.pt).injective
              apply Subtype.ext
              rw [← Category.assoc, ← Category.assoc, hAuxU (SSet.const_comp e πOver),
                simplicialUndercategoryHomEquiv_postcomp, hl_snd]
              dsimp only [tU, tU_join]
              rw [Equiv.apply_symm_apply, pullback.lift_fst]
            have hlR : l ≫ lOverR = tO ≫ simplicialOvercategoryPostcomp r0 eU.hom := by
              dsimp only [lOverR]
              have hT' : (((l ≫ pullback.snd φ _) ≫ simplicialUndercategoryPostcomp (SSet.const e) πOver) ≫
                  (eqToIso (congrArg simplicialUndercategory (SSet.const_comp e πOver))).hom) = tUX := by
                simpa only [Category.assoc] using hT
              simp only [← Category.assoc]
              rw [hT']
              dsimp only [tUX]
              rw [Category.assoc tO, Iso.inv_hom_id, Category.comp_id]
            rw [hlR, simplicialOvercategoryHomEquiv_postcomp]
            dsimp only [tO]
            rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]
          · rw [Category.assoc, hlToRHS_snd, simplicialOvercategoryHomEquiv_naturality]
            have hL2 : (simplicialOvercategoryHomEquiv (SSet.const eCone) LHS lToOver).val ≫
                pullback.snd _ c =
                simplicialJoinBifunctor.map (pullback.fst φ _ ×ₘ 𝟙 Δ[0]) := by
              dsimp only [lToOver]; rw [Equiv.apply_symm_apply, pullback.lift_snd]
            rw [Category.assoc, hL2, ← simplicialJoinBifunctor.map_comp, prod_comp, Category.comp_id,
              hl_fst]
            exact hCone_eq.symm
      · dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hm1 hm2
        exact pullback.hom_ext (k := m) (l := l)
          (by have h := congrArg (· ≫ pullback.snd _ d) hm1; simpa [l, lToEB] using h)
          (by
            apply (simplicialUndercategoryHomEquiv (SSet.const e) s.pt).injective
            apply Subtype.ext
            apply pullback.hom_ext
            · have h2 := congrArg (fun u ↦ (simplicialOvercategoryHomEquiv (SSet.const eCone) s.pt
                  (u ≫ pullback.snd gEB _)).val ≫ pullback.fst _ c ≫ eU.inv) hm2
              have hL1 : (simplicialOvercategoryHomEquiv (SSet.const eCone) LHS lToOver).val ≫
                  pullback.fst _ c = (simplicialOvercategoryHomEquiv r LHS lOverR).val := by
                dsimp only [lToOver]; rw [Equiv.apply_symm_apply, pullback.lift_fst]
              rw [Category.assoc, hlToRHS_snd, simplicialOvercategoryHomEquiv_naturality,
                Category.assoc, ← Category.assoc _ (pullback.fst _ c)] at h2
              dsimp only [PullbackCone.mk_pt] at h2
              rw [hL1, ← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality] at h2
              have hO_eq : (m ≫ pullback.snd φ _ ≫ simplicialUndercategoryPostcomp (SSet.const e) πOver ≫
                  (eqToIso (congrArg simplicialUndercategory (SSet.const_comp e πOver))).hom ≫
                  (simplicialUndercategoryOvercategoryIso (SSet.const y) (SSet.const eX)).hom) = tO := by
                apply (simplicialOvercategoryHomEquiv r0 s.pt).injective
                apply Subtype.ext
                dsimp only [tO]
                rw [Equiv.apply_symm_apply]
                dsimp only
                rw [← h2]
                dsimp only [lOverR]
                simp only [← Category.assoc]
                rw [simplicialOvercategoryHomEquiv_postcomp, Category.assoc _ eU.hom eU.inv,
                  Iso.hom_inv_id, Category.comp_id]
              have hUX_eq : (m ≫ pullback.snd φ _ ≫ simplicialUndercategoryPostcomp (SSet.const e) πOver ≫
                  (eqToIso (congrArg simplicialUndercategory (SSet.const_comp e πOver))).hom) = tUX := by
                dsimp only [tUX]
                rw [← hO_eq, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
                  Iso.hom_inv_id, Category.comp_id]
              have hVal := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (SSet.const eX) s.pt u).val) hUX_eq
              rw [← Category.assoc, ← Category.assoc,
                hAuxU (SSet.const_comp e πOver), simplicialUndercategoryHomEquiv_postcomp] at hVal
              rw [hl_snd]
              dsimp only [tU, tU_join]
              rw [Equiv.apply_symm_apply, pullback.lift_fst, ← hVal]
            · have h1 := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (SSet.const b) s.pt
                  (u ≫ pullback.fst _ d)).val) hm1
              simp only [lToEB, Category.assoc, pullback.lift_fst] at h1
              rw [← Category.assoc, ← Category.assoc,
                hAuxU (SSet.const_comp e πB), simplicialUndercategoryHomEquiv_postcomp] at h1
              rw [hl_snd]
              dsimp only [tU, tU_join]
              rw [Equiv.apply_symm_apply, pullback.lift_snd, ← h1])
    have hlToRHS_lcof : IsLeftCofinal lToRHS :=
      IsLeftCofinal.of_isPullback_isProper hLHS_pb hsM_lcof (isProper_of_isRightFibration hrToM_rf)
    exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
      (simplicialGeometricWeakEquivalences_of_isCofinal
        ((isLeftCofinal_iff_isCofinal_opFunctor lToRHS).1 hlToRHS_lcof))
  -- Step B: Prove `IsWeaklyContractible RHS` via the cone retraction `ρ : E_cone ⟶ B_cone`!
  have hRHS_wc : IsWeaklyContractible RHS := by
    have hMonoCone : Mono (simplicialRightConePoint.app K) :=
      stdSimplex.isTerminalObj₀.mono_from _
    have hMonoι : Mono ι := pullback.fst_of_mono
    have hιWeak : simplicialGeometricWeakEquivalences ι :=
      simplicialGeometricWeakEquivalences_pullback_rightConePoint q hq
    have hιAnod : anodyneExtensions ι :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences ι).2 ⟨hMonoι, hιWeak⟩
    have hLiftB : HasLiftingProperty ι (terminal.from B_cone) :=
      hιAnod (terminal.from B_cone)
        (by
          have hFib : HomotopicalAlgebra.Fibration (terminal.from B_cone) := inferInstance
          exact (SSet.modelCategoryQuillen.fibration_iff _).1 hFib)
    obtain ⟨ρLift⟩ := (hLiftB.sq_hasLift
      (CommSq.mk (terminal.hom_ext _ _) : CommSq (𝟙 B_cone) ι (terminal.from B_cone) (terminal.from E_cone))).exists_lift
    let ρ : E_cone ⟶ B_cone := ρLift.l
    have hιρ : ι ≫ ρ = 𝟙 B_cone := ρLift.fac_left
    have hρWeak : simplicialGeometricWeakEquivalences ρ :=
      simplicialGeometricWeakEquivalences.of_precomp ι ρ hιWeak
        (by rw [hιρ]; exact simplicialGeometricWeakEquivalences.of_isIso _)
    -- Map of right fibrations over `E_cone`: `(E_cone)_{/eCone} ⟶ E_cone ×_{B_cone} (B_cone)_{/α}`
    have hρ_eCone : (SSet.const eCone : (Δ[0] : SSet.{u}) ⟶ E_cone) ≫ ρ = SSet.const α := by
      rw [SSet.const_comp]
      congr 1
      change (ι ≫ ρ).app (op ⦋0⦌) α = α
      rw [hιρ]; rfl
    let P_ov : Over E_cone :=
      Over.mk (simplicialOvercategoryProjection (SSet.const eCone : (Δ[0] : SSet.{u}) ⟶ E_cone))
    let Q_ov : Over E_cone :=
      Over.mk (pullback.snd (simplicialOvercategoryProjection (SSet.const α : (Δ[0] : SSet.{u}) ⟶ B_cone)) ρ)
    let Ψ : P_ov ⟶ Q_ov :=
      Over.homMk
        (pullback.lift
          (simplicialOvercategoryPostcomp (SSet.const eCone) ρ ≫
            (eqToIso (congrArg simplicialOvercategory hρ_eCone)).hom)
          (simplicialOvercategoryProjection (SSet.const eCone))
          (by
            have hAux : ∀ {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ B_cone} (hp : p₁ = p₂),
                (eqToIso (congrArg simplicialOvercategory hp)).hom ≫
                  simplicialOvercategoryProjection p₂ = simplicialOvercategoryProjection p₁ := by
              rintro _ _ rfl; exact Category.id_comp _
            rw [Category.assoc, hAux hρ_eCone, simplicialOvercategoryPostcomp_projection]))
        (pullback.lift_snd _ _ _)
    have hpP : rightFibrations P_ov.hom :=
      (isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection (SSet.const eCone))
    have hpQ : rightFibrations Q_ov.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ ρ)
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection (SSet.const α)))
    have hΨ_fib : ∀ v : (Δ[0] : SSet.{u}) ⟶ E_cone,
        simplicialGeometricWeakEquivalences (((Over.pullback v).map Ψ).left) := by
      have hMain (v0 : E_cone _⦋0⦌) :
          simplicialGeometricWeakEquivalences
            (((Over.pullback (SSet.const v0 : (Δ[0] : SSet.{u}) ⟶ E_cone)).map Ψ).left) := by
        let αc : (Δ[0] : SSet.{u}) ⟶ B_cone := SSet.const α
        let v0c : (Δ[0] : SSet.{u}) ⟶ E_cone := SSet.const v0
        -- Identify the fiber map with `HigherToposTheory.rightMappingSpaceMap ρ v0 eCone`!
        have hCore := simplicialGeometricWeakEquivalences_rightMappingSpaceMap_coneRetraction
          q hq ρ hιρ α v0
        have hαEq : α = ρ.app (op ⦋0⦌) eCone := by
          change α = (ι ≫ ρ).app (op ⦋0⦌) α; rw [hιρ]; rfl
        let eTgt : ((Over.pullback v0c).obj Q_ov).left ≅
            HigherToposTheory.rightMappingSpace (ρ.app (op ⦋0⦌) v0) (ρ.app (op ⦋0⦌) eCone) := by
          let e1 : pullback (pullback.snd (simplicialOvercategoryProjection αc) ρ) v0c ≅
              pullback (simplicialOvercategoryProjection αc) (v0c ≫ ρ) :=
            pullbackLeftPullbackSndIso (simplicialOvercategoryProjection αc) ρ v0c
          exact e1 ≪≫ eqToIso (congrArg₂ simplicialOvercategoryFiber
            (congrArg (fun x : B_cone _⦋0⦌ ↦ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B_cone)) hαEq)
            (SSet.const_comp v0 ρ))
        have hSq : (((Over.pullback v0c).map Ψ).left) ≫ eTgt.hom =
            HigherToposTheory.rightMappingSpaceMap ρ v0 eCone := by
          apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
          apply Subtype.ext
          rw [← Category.id_comp (HigherToposTheory.rightMappingSpaceMap ρ v0 eCone),
            HigherToposTheory.rightMappingSpaceMap_homEquiv,
            HigherToposTheory.rightMappingSpaceHomEquiv_val,
            HigherToposTheory.rightMappingSpaceHomEquiv_val]
          have hAuxF : ∀ {T : SSet.{u}} {p₁ p₂ a₁ a₂ : (Δ[0] : SSet.{u}) ⟶ B_cone} (hp : p₁ = p₂)
              (ha : a₁ = a₂) (g : T ⟶ simplicialOvercategoryFiber p₁ a₁),
              (simplicialOvercategoryFiberHomEquiv p₂ a₂ T
                (g ≫ (eqToIso (congrArg₂ simplicialOvercategoryFiber hp ha)).hom)).val =
              (simplicialOvercategoryFiberHomEquiv p₁ a₁ T g).val := by
            rintro _ _ _ _ _ rfl rfl g; simp
          dsimp only [eTgt, Iso.trans_hom]
          rw [← Category.assoc,
            hAuxF (congrArg (fun x : B_cone _⦋0⦌ ↦ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B_cone)) hαEq)
              (SSet.const_comp v0 ρ)]
          have hAuxO : ∀ {T : SSet.{u}} {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ B_cone} (hp : p₁ = p₂)
              (u : T ⟶ simplicialOvercategory p₁),
              (simplicialOvercategoryHomEquiv p₂ T
                (u ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
              (simplicialOvercategoryHomEquiv p₁ T u).val := by
            rintro _ _ _ rfl u; simp
          change (simplicialOvercategoryHomEquiv αc _
            ((((Over.pullback v0c).map Ψ).left ≫
              (pullbackLeftPullbackSndIso (simplicialOvercategoryProjection αc) ρ v0c).hom) ≫
              pullback.fst _ _)).val = _
          have hFst : (((Over.pullback v0c).map Ψ).left ≫
              (pullbackLeftPullbackSndIso (simplicialOvercategoryProjection αc) ρ v0c).hom) ≫
              pullback.fst _ _ =
            pullback.fst _ v0c ≫
              simplicialOvercategoryPostcomp (SSet.const eCone) ρ ≫
              (eqToIso (congrArg simplicialOvercategory hρ_eCone)).hom := by
            rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst]
            simp only [Over.pullback_map_left]
            rw [← Category.assoc]
            have h1 : pullback.lift (pullback.fst P_ov.hom v0c ≫ Ψ.left)
                (pullback.snd P_ov.hom v0c)
                (by rw [Category.assoc, Over.w, pullback.condition]) ≫
                pullback.fst Q_ov.hom v0c =
                pullback.fst P_ov.hom v0c ≫ Ψ.left :=
              pullback.lift_fst _ _ _
            exact (congrArg (· ≫ pullback.fst (simplicialOvercategoryProjection αc) ρ) h1).trans
              (by
                rw [Category.assoc]
                exact congrArg (pullback.fst P_ov.hom v0c ≫ ·) (pullback.lift_fst _ _ _))
          rw [hFst, ← Category.assoc, hAuxO hρ_eCone, simplicialOvercategoryHomEquiv_postcomp,
            simplicialOvercategoryFiberHomEquiv_val]
          exact congrArg
            (fun u ↦ (simplicialOvercategoryHomEquiv (SSet.const eCone) _ u).val ≫ ρ)
            (Category.id_comp _).symm
        exact simplicialGeometricWeakEquivalences.of_postcomp _ eTgt.hom
          (simplicialGeometricWeakEquivalences.of_isIso _) (by rw [hSq]; exact hCore)
      intro v
      have hv0 : v = SSet.const (SSet.yonedaEquiv v) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      rw [hv0]
      exact hMain (SSet.yonedaEquiv v)
    have hPullΨ : simplicialGeometricWeakEquivalences (((Over.pullback gEB).map Ψ).left) :=
      simplicialGeometricWeakEquivalences_pullback_of_rightFibrations_vertexFibres
        Ψ hpP hpQ hΨ_fib gEB
    -- `gEB : E_B ⟶ E_cone` is a geometric weak equivalence (fully faithful + `hTest b`)!
    let E_K := pullback q (simplicialRightConeDiagram.app K)
    let eEK : E_K ≅ pullback
        (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X))
        (d ≫ f) :=
      pullbackLeftPullbackSndIso
        (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X))
        c (simplicialRightConeDiagram.app K) ≪≫
        eqToIso (congrArg
          (fun g : K ⟶ X ↦ pullback
            (simplicialUndercategoryProjection (SSet.const (f.app (op ⦋0⦌) b) : (Δ[0] : SSet.{u}) ⟶ X)) g)
          hc_eq)
    let gEB_K : E_B ⟶ E_K :=
      pullback.lift gEB (pullback.snd _ d) (by simp [gEB, q])
    have hgEB_K_weak : simplicialGeometricWeakEquivalences gEB_K := by
      have hFF := simplicialGeometricWeakEquivalences_pullback_undercategory_of_fullyFaithful
        f hf d b
      let bc : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
      let fbc : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (f.app (op ⦋0⦌) b)
      have hChgEq : uB_to_uX =
          simplicialUndercategoryChange (r := fbc)
            bc (𝟙 Δ[0]) f (by rw [Category.id_comp, SSet.const_comp]) := by
        apply (simplicialUndercategoryHomEquiv fbc _).injective
        apply Subtype.ext
        have hAux2 : ∀ {T : SSet.{u}} {p₁ p₂ : (Δ[0] : SSet.{u}) ⟶ X} (hp : p₁ = p₂)
            (m : T ⟶ simplicialUndercategory p₁),
            (simplicialUndercategoryHomEquiv p₂ T (m ≫ (eqToIso (congrArg simplicialUndercategory hp)).hom)).val =
            (simplicialUndercategoryHomEquiv p₁ T m).val := by
          rintro _ _ _ rfl m; simp
        dsimp only [uB_to_uX]
        rw [hAux2 hPostB_eq, ← Category.id_comp (simplicialUndercategoryPostcomp bc f),
          simplicialUndercategoryHomEquiv_postcomp,
          ← Category.id_comp (simplicialUndercategoryChange (r := fbc) bc (𝟙 Δ[0]) f _),
          simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
      have hEq : gEB_K ≫ eEK.hom =
          pullback.lift
            (pullback.fst _ d ≫ simplicialUndercategoryChange (r := fbc)
              bc (𝟙 Δ[0]) f (by rw [Category.id_comp, SSet.const_comp]))
            (pullback.snd _ d)
            (by rw [Category.assoc, simplicialUndercategoryChange_projection,
              pullback.condition_assoc]) := by
        have hAux : ∀ {p₁ p₂ : K ⟶ X} (hp : p₁ = p₂)
            (m : E_B ⟶ pullback (simplicialUndercategoryProjection fbc) p₁),
            m ≫ (eqToIso (congrArg (fun g : K ⟶ X ↦ pullback
              (simplicialUndercategoryProjection fbc) g) hp)).hom =
            pullback.lift (m ≫ pullback.fst _ _) (m ≫ pullback.snd _ _)
              (by cases hp; rw [Category.assoc, pullback.condition, Category.assoc]) := by
          rintro _ _ rfl m; apply pullback.hom_ext <;> simp
        dsimp only [eEK, Iso.trans_hom]
        rw [← Category.assoc, hAux hc_eq]
        apply pullback.hom_ext
        · rw [pullback.lift_fst, pullback.lift_fst]
          dsimp only [fbc, bc, gEB_K, gEB]
          rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, pullback.lift_fst_assoc,
            pullback.lift_fst, hChgEq]
        · rw [pullback.lift_snd, pullback.lift_snd]
          dsimp only [fbc, bc, gEB_K]
          rw [Category.assoc, pullbackLeftPullbackSndIso_hom_snd, pullback.lift_snd]
      exact simplicialGeometricWeakEquivalences.of_postcomp gEB_K eEK.hom
        (simplicialGeometricWeakEquivalences.of_isIso _) (by rw [hEq]; exact hFF)
    have hgEB_weak : simplicialGeometricWeakEquivalences gEB := by
      rw [show gEB = gEB_K ≫ pullback.fst q (simplicialRightConeDiagram.app K) by
        simp [gEB_K]]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hgEB_K_weak (hTest b)
    -- Now conclude `IsWeaklyContractible RHS`!
    have hRHS_iso : ((Over.pullback gEB).obj P_ov).left ≅ RHS :=
      pullbackSymmetry _ _
    have hQ_iso : ((Over.pullback gEB).obj Q_ov).left ≅
        pullback (gEB ≫ ρ) (simplicialOvercategoryProjection (SSet.const α)) :=
      pullbackLeftPullbackSndIso (simplicialOvercategoryProjection (SSet.const α)) ρ gEB ≪≫
        pullbackSymmetry _ _
    have hRHS_to_PB : simplicialGeometricWeakEquivalences
        (hRHS_iso.inv ≫ ((Over.pullback gEB).map Ψ).left ≫ hQ_iso.hom) :=
      simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hPullΨ
          (simplicialGeometricWeakEquivalences.of_isIso _))
    let : HomotopicalAlgebra.Fibration
        (simplicialOvercategoryProjection (SSet.const α : (Δ[0] : SSet.{u}) ⟶ B_cone)) :=
      fibration_of_isRightFibration_of_kanComplex _
        (isRightFibration_simplicialOvercategoryProjection (SSet.const α))
    have hPB_to_Ov : simplicialGeometricWeakEquivalences
        (pullback.snd (gEB ≫ ρ)
          (simplicialOvercategoryProjection (SSet.const α : (Δ[0] : SSet.{u}) ⟶ B_cone))) :=
      simplicialGeometricWeakEquivalences_pullback_snd_of_fibration (gEB ≫ ρ)
        (simplicialOvercategoryProjection (SSet.const α : (Δ[0] : SSet.{u}) ⟶ B_cone))
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hgEB_weak hρWeak)
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hRHS_to_PB hPB_to_Ov)).2
      (isWeaklyContractible_simplicialOvercategory_const α)
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hLHS_RHS).2 hRHS_wc

/-- **Cofinality of the canonical slice lift for a `κ`-filtered colimit of `κ`-compact objects.**
Given a fully faithful map `f : B ⟶ X` of quasicategories whose image consists of `κ`-compact
objects, a `w`-small `κ`-filtered quasicategory `K`, a diagram `d : K ⟶ B`, and a colimit cone
`c : K▷ ⟶ X` for `d ≫ f` with apex `y`, the induced functor `φ : K ⟶ B ×_X X_{/y}` is cofinal. -/
theorem isCofinal_toSlicePullback_of_filteredColimit
    {K B X : SSet.{u}} [K.Quasicategory] [B.Quasicategory] [X.Quasicategory]
    {κ : Cardinal.{v}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ)
    (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) b))
    (d : K ⟶ B) (c : simplicialRightCone K ⟶ X)
    (hc_eq : simplicialRightConeDiagram.app K ≫ c = d ≫ f) (hc : IsColimitDiagram c) :
    let y : X _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
    let cOver : K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) :=
      (simplicialOvercategoryHomEquiv (SSet.const y) K).symm ⟨c, by
        change simplicialRightConePoint.app K ≫ c = SSet.const y
        have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
        rw [h, SSet.const_comp]⟩
    IsCofinal (pullback.lift cOver d (by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [cOver]
      rw [Equiv.apply_symm_apply]
      exact hc_eq) :
      K ⟶ pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) f) :=
  isCofinal_toSlicePullback_of_compactTestCone f hf d c hc_eq fun b ↦
    (isColimitDiagram_compactTestCone_iff (f.app (op ⦋0⦌) b) c).1 ((hComp b).2 hK c hc)

end SliceLiftCofinality

end

end HigherToposTheory
