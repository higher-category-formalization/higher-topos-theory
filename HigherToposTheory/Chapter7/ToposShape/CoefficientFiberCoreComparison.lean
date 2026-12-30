module

public import HigherToposTheory.Chapter7.ToposShape.CoefficientCotensorMaps
public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter6.LeftFibrationUniqueness

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedMappingSpaces
import HigherToposTheory.Chapter3.SharpRightAnodyne
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-! Identification of coefficient fibers with equivalence cores. -/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

private local instance instOpFunctorIsEquivCoeff : SSet.opFunctor.{v}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor

private local instance instMarkedCorePreservesLimitsCoeff :
    PreservesLimits MarkedSSet.markedCoreFunctor.{v} :=
  MarkedSSet.sharpCoreAdjunction.rightAdjoint_preservesLimits

section CoefficientFunctoriality

variable {S : SSet.{v}}

/-- The strict fiber of `MarkedSSet.coefficientProjection C Z` over a point `s : Δ[0] ⟶ S` is
canonically isomorphic to `equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))`. -/
def coefficientFiberCoreIso (C : SSet.{v}) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    pullback (MarkedSSet.coefficientProjection C Z) s ≅
      (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s)) : SSet.{v}) := by
  let Zs : MarkedSSetOver (Δ[0] : SSet.{v}) := (Over.pullback (MarkedSSet.sharp.map s)).obj Z
  have hZs : MarkedSSet.markedAnodyne.rlp Zs.hom := MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ
  let eBase : pullback (MarkedSSet.coefficientProjection C Z) s ≅
      (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Zs).left : SSet.{v}) :=
    (Over.forget _).mapIso (coefficientProjectionBaseChangeIso C Z s)
  have hTerm : IsTerminal (MarkedSSet.sharp.obj (Δ[0] : SSet.{v})) :=
    IsTerminal.ofUniqueHom (fun X ↦ ⟨stdSimplex.isTerminalObj₀.from X.obj, fun _ ↦ trivial⟩)
      (fun X m ↦ MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hTermExp : IsTerminal ((ihom (MarkedSSet.flat.obj C)).obj
      (MarkedSSet.sharp.obj (Δ[0] : SSet.{v}))) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ curry (snd (MarkedSSet.flat.obj C) X ≫ hTerm.from _))
      (fun X m ↦ by
        apply MonoidalClosed.uncurry_injective
        exact hTerm.hom_ext _ _)
  let eCot : (MarkedSSet.coefficientCotensor C Zs).left ≅
      (ihom (MarkedSSet.flat.obj C)).obj Zs.left :=
    { hom := pullback.fst _ _
      inv := pullback.lift (𝟙 _) (hTerm.from _) (hTermExp.hom_ext _ _)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · exact hTerm.hom_ext _ _
      inv_hom_id := pullback.lift_fst _ _ _ }
  let eFlat : MarkedSSet.markedCoreFunctor.obj ((ihom (MarkedSSet.flat.obj C)).obj Zs.left) ≅
      MarkedSSet.markedCoreFunctor.obj (MarkedSSet.flatExp C Zs.left) :=
    MarkedSSet.markedCoreFunctor.mapIso (MarkedSSet.ihomFlatIso C Zs.left)
  have hCoreEq : MarkedSSet.markedCore (MarkedSSet.flatExp C Zs.left) =
      equivalenceCore ((ihom C).obj Zs.left.obj) := by
    obtain ⟨hp, hn⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Zs.left Zs.hom.hom).1 hZs
    let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration Zs.hom.hom := hp.innerFibration
    let : Zs.left.obj.Quasicategory := quasicategory_of_innerFibration Zs.hom.hom
    let : ((ihom C).obj Zs.left.obj).Quasicategory := quasicategory_ihom _ _
    apply MarkedSSet.markedCore_eq_equivalenceCore
    intro e
    rw [MarkedSSet.mem_flatExp_marked_iff, ← isIso_homMk_iff_nonempty_invStruct,
      PointwiseIsomorphisms.isIso_homMk_iff]
    refine forall_congr' fun c ↦ ?_
    let v := evalAtVertex c Zs.left.obj
    let d := (Edge.mk' e).map v
    have hv : SSet.yonedaEquiv.symm e ≫ v = SSet.yonedaEquiv.symm d.edge := by
      rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm e ≫ v ∈ Zs.left.marked ↔ IsIso (HomotopyCategory.homMk d)
    rw [hv, hn]
    have hcart : IsCartesianEdge Zs.hom.hom (SSet.yonedaEquiv.symm d.edge) ↔
        IsIso (HomotopyCategory.homMk (Edge.mk' d.edge)) :=
      isCartesianEdge_iff_isIso_homMk_of_isTerminal Zs.hom.hom stdSimplex.isTerminalObj₀
        (Edge.mk' d.edge)
    exact hcart.trans ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' d.edge) d rfl h,
      fun h ↦ isIso_homMk_of_edge_eq d (Edge.mk' d.edge) rfl h⟩
  let eObj : Zs.left.obj ≅ pullback Z.hom.hom s :=
    ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map s)).map MarkedSSet.forget).isoPullback
  exact eBase ≪≫ MarkedSSet.markedCoreFunctor.mapIso eCot ≪≫ eFlat ≪≫
    Subcomplex.eqToIso hCoreEq ≪≫
    equivalenceCoreFunctor.mapIso ((ihom C).mapIso eObj)

set_option backward.isDefEq.respectTransparency false in
theorem coefficientFiberCoreIso_hom_comp_fst (C : SSet.{v}) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    (coefficientFiberCoreIso C Z hZ s).hom ≫
        (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))).ι ≫
        (ihom C).map (pullback.fst Z.hom.hom s) =
      pullback.fst (MarkedSSet.coefficientProjection C Z) s ≫
        (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι := by
  let Zs := (Over.pullback (MarkedSSet.sharp.map s)).obj Z
  let eObj : Zs.left.obj ≅ pullback Z.hom.hom s :=
    ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map s)).map MarkedSSet.forget).isoPullback
  have hFst : eObj.hom ≫ pullback.fst Z.hom.hom s =
      (pullback.fst Z.hom (MarkedSSet.sharp.map s)).hom :=
    IsPullback.isoPullback_hom_fst _
  unfold coefficientFiberCoreIso
  simp only [Iso.trans_hom, Category.assoc, CategoryTheory.Functor.mapIso_hom]
  have hEqCore : equivalenceCoreFunctor.map ((ihom C).map eObj.hom) ≫
      (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))).ι =
      (equivalenceCore ((ihom C).obj Zs.left.obj)).ι ≫ (ihom C).map eObj.hom :=
    equivalenceCoreMap_ι ((ihom C).map eObj.hom)
  rw [← Category.assoc (equivalenceCoreFunctor.map _), hEqCore, Category.assoc,
    ← (ihom C).map_comp, hFst]
  have hCoreEq : MarkedSSet.markedCore (MarkedSSet.flatExp C Zs.left) =
      equivalenceCore ((ihom C).obj Zs.left.obj) := by
    obtain ⟨hp, hn⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Zs.left Zs.hom.hom).1
      (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
    let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration Zs.hom.hom := hp.innerFibration
    let : Zs.left.obj.Quasicategory := quasicategory_of_innerFibration Zs.hom.hom
    let : ((ihom C).obj Zs.left.obj).Quasicategory := quasicategory_ihom _ _
    apply MarkedSSet.markedCore_eq_equivalenceCore
    intro e
    rw [MarkedSSet.mem_flatExp_marked_iff, ← isIso_homMk_iff_nonempty_invStruct,
      PointwiseIsomorphisms.isIso_homMk_iff]
    refine forall_congr' fun c ↦ ?_
    let v := evalAtVertex c Zs.left.obj
    let d := (Edge.mk' e).map v
    have hv : SSet.yonedaEquiv.symm e ≫ v = SSet.yonedaEquiv.symm d.edge := by
      rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm e ≫ v ∈ Zs.left.marked ↔ IsIso (HomotopyCategory.homMk d)
    rw [hv, hn]
    exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal Zs.hom.hom stdSimplex.isTerminalObj₀
      (Edge.mk' d.edge)).trans ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' d.edge) d rfl h,
      fun h ↦ isIso_homMk_of_edge_eq d (Edge.mk' d.edge) rfl h⟩
  have hSub : (Subcomplex.eqToIso hCoreEq).hom ≫
      (equivalenceCore ((ihom C).obj Zs.left.obj)).ι =
      (MarkedSSet.markedCore (MarkedSSet.flatExp C Zs.left)).ι :=
    Subcomplex.homOfLE_ι hCoreEq.le
  rw [← Category.assoc (Subcomplex.eqToIso hCoreEq).hom, hSub]
  have hFlatMap : MarkedSSet.markedCoreFunctor.map (MarkedSSet.ihomFlatIso C Zs.left).hom ≫
      (MarkedSSet.markedCore (MarkedSSet.flatExp C Zs.left)).ι =
      (MarkedSSet.markedCore ((ihom (MarkedSSet.flat.obj C)).obj Zs.left)).ι ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Zs.left).ι :=
    MarkedSSet.markedCoreMap_ι (MarkedSSet.ihomFlatIso C Zs.left).hom
  rw [← Category.assoc (MarkedSSet.markedCoreFunctor.map (MarkedSSet.ihomFlatIso C Zs.left).hom),
    hFlatMap, Category.assoc]
  have hCotMap : MarkedSSet.markedCoreFunctor.map
      (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Zs.hom)
        (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj Δ[0])))) ≫
      (MarkedSSet.markedCore ((ihom (MarkedSSet.flat.obj C)).obj Zs.left)).ι =
      (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Zs).left).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Zs.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj Δ[0])))).hom :=
    MarkedSSet.markedCoreMap_ι _
  rw [← Category.assoc (MarkedSSet.markedCoreFunctor.map (pullback.fst _ _)), hCotMap, Category.assoc]
  have hMap : (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Zs.left).ι ≫
      (ihom C).map (pullback.fst Z.hom (MarkedSSet.sharp.map s)).hom =
      ((ihom (MarkedSSet.flat.obj C)).map (pullback.fst Z.hom (MarkedSSet.sharp.map s))).hom ≫
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι :=
    (MarkedSSet.ihom_map_hom_ι (MarkedSSet.flat.obj C)
      (pullback.fst Z.hom (MarkedSSet.sharp.map s))).symm
  have hB := coefficientProjectionBaseChangeIso_hom_fst C Z s
  have hB' := congrArg (· ≫ (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι) hB
  calc _ = ((Over.forget _).mapIso (coefficientProjectionBaseChangeIso C Z s)).hom ≫
        (MarkedSSet.markedCore _).ι ≫
        (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Zs.hom)
          (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj Δ[0])))).hom ≫
        ((ihom (MarkedSSet.flat.obj C)).map (pullback.fst Z.hom (MarkedSSet.sharp.map s))).hom ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι := by
          exact congrArg (fun m ↦ ((Over.forget _).mapIso (coefficientProjectionBaseChangeIso C Z s)).hom ≫
            (MarkedSSet.markedCore _).ι ≫
            (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Zs.hom)
              (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj Δ[0])))).hom ≫ m) hMap
    _ = _ := by simpa only [Category.assoc] using hB'

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `coefficientFiberCoreIso` in the coefficient `C`. -/
theorem coefficientFiberCoreIso_natural_pre {C₁ C₂ : SSet.{v}} (k : C₁ ⟶ C₂)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    ((Over.pullback s).map (coefficientProjectionPre k Z)).left ≫
        (coefficientFiberCoreIso C₁ Z hZ s).hom =
      (coefficientFiberCoreIso C₂ Z hZ s).hom ≫
        equivalenceCoreMap ((MonoidalClosed.pre k).app (pullback Z.hom.hom s)) := by
  have hMonoFst : Mono (pullback.fst Z.hom.hom s) := by
    have hm : Mono s := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (IsPullback.of_hasPullback Z.hom.hom s).mono_fst_of_mono hm
  apply (cancel_mono (equivalenceCore ((ihom C₁).obj (pullback Z.hom.hom s))).ι).1
  apply (cancel_mono ((ihom C₁).map (pullback.fst Z.hom.hom s))).1
  rw [Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst C₁ Z hZ s]
  rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι_assoc,
    ← (MonoidalClosed.pre k).naturality (pullback.fst Z.hom.hom s)]
  have hRHS := congrArg (· ≫ (MonoidalClosed.pre k).app Z.left.obj)
    (coefficientFiberCoreIso_hom_comp_fst C₂ Z hZ s)
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hRHS
  rw [hRHS]
  have hPbFst : ((Over.pullback s).map (coefficientProjectionPre k Z)).left ≫
      pullback.fst (MarkedSSet.coefficientProjection C₁ Z) s =
      pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫
        (coefficientProjectionPre k Z).left :=
    pullback.lift_fst _ _ _
  have hCorePre : (coefficientProjectionPre k Z).left ≫ (MarkedSSet.markedCore _).ι =
      (MarkedSSet.markedCore _).ι ≫ (coefficientCotensorPre k Z).left.hom :=
    coefficientProjectionPre_left_ι k Z
  have hCotPre : (coefficientCotensorPre k Z).left.hom ≫
      (pullback.fst ((ihom (MarkedSSet.flat.obj C₁)).map Z.hom) _).hom =
      (pullback.fst ((ihom (MarkedSSet.flat.obj C₂)).map Z.hom) _).hom ≫
        ((MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left).hom :=
    congrArg MarkedSSet.Hom.hom (coefficientCotensorPre_left_fst k Z)
  have hSubPre : ((MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left).hom ≫
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₁) Z.left).ι =
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₂) Z.left).ι ≫
        (MonoidalClosed.pre k).app Z.left.obj := by
    have hEv (C : SSet.{v}) :
        ((ihom.ev (MarkedSSet.flat.obj C)).app Z.left).hom =
          MonoidalClosed.uncurry (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι := by
      change MarkedSSet.tensorHomUnderlying (MarkedSSet.uncurryHom (𝟙 _)) = _
      rw [MarkedSSet.tensorHomUnderlying_uncurryHom, MarkedSSet.id_hom, Category.id_comp]; rfl
    apply MonoidalClosed.uncurry_injective
    have hL : MonoidalClosed.uncurry
        (((MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left).hom ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₁) Z.left).ι) =
        (C₁ ◁ ((MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left).hom) ≫
          ((ihom.ev (MarkedSSet.flat.obj C₁)).app Z.left).hom := by
      rw [MonoidalClosed.uncurry_natural_left, hEv C₁]
    have hR : MonoidalClosed.uncurry
        ((MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₂) Z.left).ι ≫
          (MonoidalClosed.pre k).app Z.left.obj) =
        (k ▷ ((ihom (MarkedSSet.flat.obj C₂)).obj Z.left).obj) ≫
          ((ihom.ev (MarkedSSet.flat.obj C₂)).app Z.left).hom := by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
        ← Category.assoc, whisker_exchange, Category.assoc, hEv C₂]
      rfl
    rw [hL, hR]
    exact congrArg MarkedSSet.Hom.hom (MonoidalClosed.uncurry_pre (MarkedSSet.flat.map k) Z.left)
  let tail₁ := (MarkedSSet.markedCore _).ι ≫
    (pullback.fst ((ihom (MarkedSSet.flat.obj C₁)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj C₁) (MarkedSSet.sharp.obj S)))).hom ≫
    (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₁) Z.left).ι
  let tail₂ := (pullback.fst ((ihom (MarkedSSet.flat.obj C₁)).map Z.hom)
      (curry (snd (MarkedSSet.flat.obj C₁) (MarkedSSet.sharp.obj S)))).hom ≫
    (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₁) Z.left).ι
  calc _ = (pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫
          (coefficientProjectionPre k Z).left) ≫ tail₁ := by
          rw [← Category.assoc, hPbFst]; rfl
    _ = pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫
          ((MarkedSSet.markedCore _).ι ≫ (coefficientCotensorPre k Z).left.hom) ≫ tail₂ := by
          rw [Category.assoc]
          exact congrArg (pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫ ·)
            ((reassoc_of% hCorePre) tail₂)
    _ = pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫
          (MarkedSSet.markedCore _).ι ≫
          ((pullback.fst ((ihom (MarkedSSet.flat.obj C₂)).map Z.hom)
            (curry (snd (MarkedSSet.flat.obj C₂) (MarkedSSet.sharp.obj S)))).hom ≫
            ((MonoidalClosed.pre (MarkedSSet.flat.map k)).app Z.left).hom) ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₁) Z.left).ι := by
          rw [Category.assoc (MarkedSSet.markedCore _).ι]
          exact congrArg (fun m ↦ pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫
            (MarkedSSet.markedCore _).ι ≫ m)
            ((reassoc_of% hCotPre) (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C₁) Z.left).ι)
    _ = _ := by
          refine congrArg (fun m ↦ pullback.fst (MarkedSSet.coefficientProjection C₂ Z) s ≫
            (MarkedSSet.markedCore _).ι ≫ m) ?_
          rw [Category.assoc, hSubPre, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `coefficientFiberCoreIso` in the marked fibration `Z`. -/
theorem coefficientFiberCoreIso_natural_post (C : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S}
    (hZ₁ : MarkedSSet.markedAnodyne.rlp Z₁.hom) (hZ₂ : MarkedSSet.markedAnodyne.rlp Z₂.hom)
    (f : Z₁ ⟶ Z₂) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    ((Over.pullback s).map (coefficientProjectionPost C f)).left ≫
        (coefficientFiberCoreIso C Z₂ hZ₂ s).hom =
      (coefficientFiberCoreIso C Z₁ hZ₁ s).hom ≫
        equivalenceCoreMap ((ihom C).map
          (pullback.lift (pullback.fst Z₁.hom.hom s ≫ f.left.hom) (pullback.snd Z₁.hom.hom s)
            (by
              have hw : f.left.hom ≫ Z₂.hom.hom = Z₁.hom.hom :=
                congrArg MarkedSSet.Hom.hom (Over.w f)
              rw [Category.assoc, hw, pullback.condition]))) := by
  have hMonoFst₂ : Mono (pullback.fst Z₂.hom.hom s) := by
    have hm : Mono s := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (IsPullback.of_hasPullback Z₂.hom.hom s).mono_fst_of_mono hm
  apply (cancel_mono (equivalenceCore ((ihom C).obj (pullback Z₂.hom.hom s))).ι).1
  apply (cancel_mono ((ihom C).map (pullback.fst Z₂.hom.hom s))).1
  rw [Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst C Z₂ hZ₂ s]
  rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι_assoc, ← (ihom C).map_comp,
    pullback.lift_fst, (ihom C).map_comp]
  have hRHS := congrArg (· ≫ (ihom C).map f.left.hom)
    (coefficientFiberCoreIso_hom_comp_fst C Z₁ hZ₁ s)
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hRHS
  rw [hRHS]
  have hLHS1 : ((Over.pullback s).map (coefficientProjectionPost C f)).left ≫
      pullback.fst (MarkedSSet.coefficientProjection C Z₂) s =
      pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫
        (coefficientProjectionPost C f).left :=
    pullback.lift_fst _ _ _
  have hCorePost : (coefficientProjectionPost C f).left ≫ (MarkedSSet.markedCore _).ι =
      (MarkedSSet.markedCore _).ι ≫ (coefficientCotensorPost C f).left.hom :=
    coefficientProjectionPost_left_ι C f
  have hCotPost : (coefficientCotensorPost C f).left.hom ≫
      (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom) _).hom =
      (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₁.hom) _).hom ≫
        ((ihom (MarkedSSet.flat.obj C)).map f.left).hom :=
    congrArg MarkedSSet.Hom.hom (coefficientCotensorPost_left_fst C f)
  have hSubPost : ((ihom (MarkedSSet.flat.obj C)).map f.left).hom ≫
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z₂.left).ι =
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z₁.left).ι ≫
        (ihom C).map f.left.hom :=
    MarkedSSet.ihom_map_hom_ι (MarkedSSet.flat.obj C) f.left
  let tail₁ := (MarkedSSet.markedCore _).ι ≫
    (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom)
      (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom ≫
    (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z₂.left).ι
  let tail₂ := (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₂.hom)
      (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom ≫
    (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z₂.left).ι
  calc _ = (pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫
          (coefficientProjectionPost C f).left) ≫ tail₁ := by
          rw [← Category.assoc, hLHS1]; rfl
    _ = pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫
          ((MarkedSSet.markedCore _).ι ≫ (coefficientCotensorPost C f).left.hom) ≫ tail₂ := by
          rw [Category.assoc]
          exact congrArg (pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫ ·)
            ((reassoc_of% hCorePost) tail₂)
    _ = pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫
          (MarkedSSet.markedCore _).ι ≫
          ((pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z₁.hom)
            (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj S)))).hom ≫
            ((ihom (MarkedSSet.flat.obj C)).map f.left).hom) ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z₂.left).ι := by
          rw [Category.assoc (MarkedSSet.markedCore _).ι]
          exact congrArg (fun m ↦ pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫
            (MarkedSSet.markedCore _).ι ≫ m)
            ((reassoc_of% hCotPost) (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z₂.left).ι)
    _ = _ := by
          refine congrArg (fun m ↦ pullback.fst (MarkedSSet.coefficientProjection C Z₁) s ≫
            (MarkedSSet.markedCore _).ι ≫ m) ?_
          rw [Category.assoc, hSubPost, ← Category.assoc]

end CoefficientFunctoriality

end

end HigherToposTheory.ToposShape
