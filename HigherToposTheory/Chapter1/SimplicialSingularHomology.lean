module

public import HigherToposTheory.Chapter5.RealizationHomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Elementary singular homology and simplicial excision

We package the elementary singular homotopy-invariance consequences, simplicial pushout excision
on relative chain complexes (via Mathlib's `isIso_cokernel_map_of_isPushout`), and naturality of
the canonical degree-0 augmentation `SSet.homology₀ε`. The comparison between simplicial homology
and singular homology of the realization is `simplicialHomologyIsoSingularHomology`; its
components are restated here as `sSetToSingularIso` with the homology objects in simplified form.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Opposite
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private abbrev singularH (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

/-- The component at `K` of `simplicialHomologyIsoSingularHomology`, typed as an isomorphism from
the homology of `K` to the singular homology of `|K|`. -/
def sSetToSingularIso (K : SSet.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) :
    K.homology R n ≅ ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj |K| :=
  (simplicialHomologyIsoSingularHomology R n).app K

theorem sSetToSingularIso_hom (K : SSet.{0}) (R : AddCommGrpCat.{0}) (n : ℕ) :
    (sSetToSingularIso K R n).hom = SSet.homologyMap (sSetTopAdj.unit.app K) R n :=
  simplicialHomologyIsoSingularHomology_hom_app R n K

@[reassoc]
theorem sSetToSingularIso_naturality {K L : SSet.{0}} (f : K ⟶ L)
    (R : AddCommGrpCat.{0}) (n : ℕ) :
    SSet.homologyMap f R n ≫ (sSetToSingularIso L R n).hom =
      (sSetToSingularIso K R n).hom ≫
        ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map (SSet.toTop.map f) :=
  (simplicialHomologyIsoSingularHomology R n).hom.naturality f

/-- Homotopic maps induce the same morphism on singular homology. -/
theorem singularHomology_map_eq_of_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (R : AddCommGrpCat.{0}) (n : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map f =
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map g := by
  obtain ⟨H'⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H' R n

/-- Positive-degree singular homology of a contractible space vanishes. -/
theorem isZero_singularHomology_of_contractible (X : TopCat.{0}) [ContractibleSpace X]
    (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).obj X) := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{0} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  have hpt : IsZero ((singularH R n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n R pt hn
  have hid : (singularH R n).map (p ≫ s) = 𝟙 _ := by
    rw [← (singularH R n).map_id]
    exact singularHomology_map_eq_of_homotopic ⟨h.symm⟩ R n
  rw [IsZero.iff_id_eq_zero, ← hid, (singularH R n).map_comp,
    hpt.eq_of_src ((singularH R n).map s) 0, comp_zero]

/-- Any constant map induces the zero morphism in positive-degree singular homology. -/
theorem singularHomology_map_const_eq_zero (X Y : TopCat.{0}) (y : Y)
    (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    ((singularHomologyFunctor AddCommGrpCat.{0} n).obj R).map
      (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let pt : TopCat.{0} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ Y := TopCat.ofHom (ContinuousMap.const pt y)
  have hfac : TopCat.ofHom (ContinuousMap.const X y) = p ≫ s := rfl
  have hpt : IsZero ((singularH R n).obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} n R pt hn
  rw [hfac, (singularH R n).map_comp, hpt.eq_of_src ((singularH R n).map s) 0, comp_zero]

/-- If the geometric realization `|K|` is contractible, then positive-degree simplicial homology
of `K` vanishes. -/
theorem isZero_sSet_homology_of_contractible_realization (K : SSet.{0})
    (hK : ContractibleSpace |K|) (R : AddCommGrpCat.{0}) {n : ℕ} (hn : n ≠ 0) :
    IsZero (K.homology R n) :=
  (@isZero_singularHomology_of_contractible |K| hK R n hn).of_iso (sSetToSingularIso K R n)

/-- Simplicial pushout excision: a pushout square of simplicial sets along a monomorphism induces
an isomorphism on relative simplicial chain complexes. -/
theorem isIso_sSetPair_chainComplexMap_of_isPushout
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{w} C] (R : C)
    {A A' B B' : SSet.{w}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') [Mono f] [Mono f'] :
    IsIso (SSetPair.chainComplexMap (P := SSetPair.of f) (P' := SSetPair.of f')
      (SSetPair.homMk g g' sq.w) R) := by
  have : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor C).obj R) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => by
      have : PreservesColimitsOfShape WalkingSpan (sigmaConst.obj R) :=
        PreservesColimitsOfSize.preservesColimitsOfShape
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp [SSet.chainComplexFunctor, SimplicialObject.whiskering]) :
          ((evaluation _ _).obj (op ⦋n⦌) ⋙ sigmaConst.obj R) ≅
            ((SSet.chainComplexFunctor C).obj R ⋙ HomologicalComplex.eval _ _ n))
  let P := SSetPair.of f
  let P' := SSetPair.of f'
  let φP : P ⟶ P' := SSetPair.homMk g g' sq.w
  have hPush : IsPushout (SSet.chainComplexMap P.hom R) (SSet.chainComplexMap φP.left R)
      (SSet.chainComplexMap φP.right R) (SSet.chainComplexMap P'.hom R) :=
    (sq.map ((SSet.chainComplexFunctor C).obj R)).flip
  have : IsIso (cokernel.map _ _ _ _ hPush.w) := isIso_cokernel_map_of_isPushout hPush
  let e : P.chainComplex R ≅ cokernel (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  let e' : P'.chainComplex R ≅ cokernel (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  have he : P.chainComplexπ R ≫ e.hom = cokernel.π (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have he' : P'.chainComplexπ R ≫ e'.hom = cokernel.π (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have hnat : P.chainComplexπ R ≫ SSetPair.chainComplexMap φP R =
      SSet.chainComplexMap φP.right R ≫ P'.chainComplexπ R :=
    (((SSetPair.chainComplexFunctorπ C).app R).naturality φP).symm
  have hcomm : SSetPair.chainComplexMap φP R ≫ e'.hom = e.hom ≫ cokernel.map _ _ _ _ hPush.w := by
    apply (cancel_epi (P.chainComplexπ R)).1
    rw [← Category.assoc, hnat, Category.assoc, he', ← Category.assoc, he, cokernel.π_desc]
  have hfac : SSetPair.chainComplexMap φP R = e.hom ≫ cokernel.map _ _ _ _ hPush.w ≫ e'.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfac]
  infer_instance

/-- Naturality of the canonical degree-0 augmentation `SSet.homology₀ε` with respect to every
simplicial map. -/
theorem sSet_homologyMap_comp_homology₀ε
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]
    {X Y : SSet.{w}} (f : X ⟶ Y) (R : C) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  have hiX : IsIso ((X.chainComplex R).iCycles 0) :=
    HomologicalComplex.isIso_iCycles _ 0 0 (by simp) (by simp)
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).1
  apply (cancel_epi (inv ((X.chainComplex R).iCycles 0))).1
  apply SSet.chainComplex_hom_ext
  intro x
  have hlift : X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, HomologicalComplex.liftCycles_i]
  have hcyc : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
      HomologicalComplex.cyclesMap (SSet.chainComplexMap f R) 0 =
      (Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) := by
    apply (cancel_mono ((Y.chainComplex R).iCycles 0)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i, SSet.ι_chainComplexMap_f]
  calc X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫ (X.chainComplex R).homologyπ 0 ≫
          SSet.homologyMap f R 0 ≫ Y.homology₀ε R
      = (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          (X.chainComplex R).homologyπ 0 ≫
            HomologicalComplex.homologyMap (SSet.chainComplexMap f R) 0 ≫ Y.homology₀ε R := by
        rw [← Category.assoc, hlift]
    _ = ((X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
          HomologicalComplex.cyclesMap (SSet.chainComplexMap f R) 0) ≫
            (Y.chainComplex R).homologyπ 0 ≫ Y.homology₀ε R := by
        rw [HomologicalComplex.homologyπ_naturality_assoc, Category.assoc]
    _ = 𝟙 R := by
        rw [hcyc, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
    _ = X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) ≫
          (X.chainComplex R).homologyπ 0 ≫ X.homology₀ε R := by
        rw [← Category.assoc, hlift, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

end

end HigherToposTheory
