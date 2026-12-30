module

public import HigherToposTheory.Chapter6.EtaleSliceFunctor
public import HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly
public import HigherToposTheory.Chapter6.LTopSlicesPreserveColimits
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AccessibleSectionsUnconditional
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSmallLimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.LTopLimitReflection
import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.WielandNativeCoverComparison
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Assertion `(*)` of HTT Theorem 6.3.5.13 (`EtaleColimitEdgeDetection`)

This module discharges **Assertion `(*)`** from the proof of
[HTT Theorem 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=641)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed pp. 623–624, PDF pp. 641–642):

> **Assertion `(*)`:** Given a `u`-small diagram `p : K ⟶ RTop^ét`, a colimit cone `q₀` of
> `p ≫ rTopEt.ι` in `RTop`, and a geometric morphism `e : colim(p) ⟶ Y` in `RTop` such that for
> every vertex `k` of `K` the composite `p(k) ⟶ colim(p) ⟶ Y` is étale, the morphism `e` is étale.

## Proof structure (following HTT pp. 623–624)

1. **Unconditional small-limit preservation (HTT Proposition 6.3.5.14):**
   Using `EtaleSliceFunctor.classifiesCartesianFibration_sliceClassifier`,
   `ClassifiesCartesianFibration.preservesSmallColimits_of_descent`,
   `isLimitDiagram_LTop_of_isLimitDiagram_catInfinity`, and
   `isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection`, we prove unconditionally that
   for every ∞-topos `X`, the lifted étale slice embedding
   `etaleSliceFunctor hX ≫ etaleUndercategoryInclusion hX : (sliceBase X)ᵒᵖ ⟶ LTop_{X/}`
   preserves all `u`-small limits (`isLimitDiagram_etaleSliceFunctor_comp_inclusion`).
2. **Discharge of `EtaleColimitEdgeDetection K` for every `u`-small `K`:**
   Assuming full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor hX` (HTT Remark 6.3.5.10,
   Hub `#4991`), we combine it with `EtaleSliceFunctor.isEssentiallySurjective_etaleSliceFunctor` to
   obtain a categorical equivalence `(sliceBase X)ᵒᵖ ≃ (lTopEt)_{X/}`, lift the dual limit cone
   `q₀ᵒᵖ : Δ⁰ ⋆ Kᵒᵖ ⟶ LTop` along the left fibration `LTop_{X/} ⟶ LTop`, factor its base diagram
   through `(lTopEt)_{X/} ≃ (sliceBase X)ᵒᵖ` via `EtaleSliceFunctor.etaleUndercategoryIsoFullSub`
   (HTT Corollary 6.3.5.9), take the limit in `(sliceBase X)ᵒᵖ`, push forward along
   `etaleSliceFunctor hX ≫ etaleUndercategoryInclusion hX`, and identify the apex `e` up to
   equivalence in `LTop_{X/}` with an étale slice morphism.
3. **Reduced capstone assembly:**
   Plugging `etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness` into
   `EtaleSmallColimitsAssembly.etaleSmallColimits_and_remark_6_3_5_2_c` reduces full HTT
   Theorem 6.3.5.13 and Remark 6.3.5.2(c) directly to the three upstream hypotheses
   `(EtaleSheafInputs, EtaleGroupoidRealizationEtale, EtaleSliceFullFaithfulnessHypothesis)`.

## Attribution

- Proof architecture and decomposition of HTT Theorem 6.3.5.13: `@Yonoha`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8021263839`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty Opposite SSet
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.EtaleSmallColimitsAssembly
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleColimitEdgeDetection

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Opposite simplicial helpers & `rTopEt` ↔ `lTopEt` edge transport -/

private theorem opFunctor_map_doubleOp_eq {A B : SSet.{v}} (f : A.op ⟶ B.op) :
    opFunctor.map (opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map f ≫
      opFunctorCompOpFunctorIso.hom.app B) = f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem opFunctorCompOpFunctorIso_inv_op {A : SSet.{v}} :
    opFunctorCompOpFunctorIso.inv.app A.op ≫ opFunctor.map (opFunctorCompOpFunctorIso.hom.app A) =
      𝟙 A.op := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem opFunctorCompOpFunctorIso_hom_op {A : SSet.{v}} :
    opFunctor.map (opFunctorCompOpFunctorIso.inv.app A) ≫ opFunctorCompOpFunctorIso.hom.app A.op =
      𝟙 A.op := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem opEdgeMap_comp {A B : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ A) (g : A ⟶ B) :
    opEdgeMap (e ≫ g) = opEdgeMap e ≫ opFunctor.map g := by
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, Category.assoc]

private theorem opEdgeMap_opEdgeMap {A : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ A) :
    opEdgeMap (opEdgeMap e) ≫ opFunctorCompOpFunctorIso.hom.app A = e := by
  have hinv : (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{v} ⦋1⦌).inv =
      opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{v}) := by
    ext ⟨⟨k⟩⟩ y
    apply SSet.stdSimplex.ext
    intro i
    change ((y : (Δ[1] : SSet.{v}) _⦋k⦌) i.rev.rev).rev.rev = y i
    rw [Fin.rev_rev, Fin.rev_rev]
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, ← Category.assoc, hinv]
  have hnat := (opFunctorCompOpFunctorIso.inv.naturality e).symm
  change (opFunctorCompOpFunctorIso.inv.app (Δ[1] : SSet.{v}) ≫
    (opFunctor ⋙ opFunctor).map e) ≫ opFunctorCompOpFunctorIso.hom.app A = e
  rw [hnat, Category.assoc]
  exact (congrArg (e ≫ ·) ((opFunctorCompOpFunctorIso.app A).inv_hom_id)).trans (Category.comp_id e)

private theorem delta_one_comp_opEdgeMap {A : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ A) :
    stdSimplex.δ (1 : Fin 2) ≫ opEdgeMap e =
      (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2) ≫ e) := by
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; decide

private theorem delta_zero_comp_opEdgeMap {A : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ A) :
    stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e =
      (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2) ≫ e) := by
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; decide

private theorem delta_two_comp_opTwoSimplex {A : SSet.{v}} (σ : (Δ[2] : SSet.{v}) ⟶ A) :
    stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.opIso.{v} ⦋2⦌).inv ≫ opFunctor.map σ =
      opEdgeMap (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> decide

private theorem delta_zero_comp_opTwoSimplex {A : SSet.{v}} (σ : (Δ[2] : SSet.{v}) ⟶ A) :
    stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.opIso.{v} ⦋2⦌).inv ≫ opFunctor.map σ =
      opEdgeMap (stdSimplex.δ (2 : Fin 3) ≫ σ) := by
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> decide

private theorem delta_one_comp_opTwoSimplex {A : SSet.{v}} (σ : (Δ[2] : SSet.{v}) ⟶ A) :
    stdSimplex.δ (1 : Fin 3) ≫ (stdSimplex.opIso.{v} ⦋2⦌).inv ≫ opFunctor.map σ =
      opEdgeMap (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  dsimp only [opEdgeMap]
  rw [opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> decide

private theorem yonedaEquiv_opVertex {A : SSet.{v}} (x : A _⦋0⦌) :
    SSet.yonedaEquiv ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm x)) =
      opObjEquiv.symm x := by
  have h1 : SSet.yonedaEquiv ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫
      opFunctor.map (SSet.yonedaEquiv.symm x)) =
      opObjEquiv.symm (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) :=
    yonedaEquiv_map_op (SSet.yonedaEquiv.symm x)
  rw [h1, Equiv.apply_symm_apply]

private theorem stdSimplex_δ_zero_comp_joinStdIso_01_inv :
    stdSimplex.δ.{v} (0 : Fin 3) ≫ (simplicialJoinStdIso.{v} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] := by
  apply (cancel_mono (simplicialJoinStdIso.{v} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  exact congrArg (stdSimplex.{v}.map) (by decide)

private theorem stdSimplex_δ_succ_comp_joinStdIso_01_inv (i : Fin 2) :
    stdSimplex.δ.{v} i.succ ≫ (simplicialJoinStdIso.{v} 0 1).inv =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ.{v} i) := by
  apply (cancel_mono (simplicialJoinStdIso.{v} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ← SSet.stdSimplex.map_id ⦋0⦌,
    show SSet.stdSimplex.δ.{v} i = SSet.stdSimplex.map (SimplexCategory.δ i) from rfl,
    simplicialJoinStdIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact congrArg (SSet.stdSimplex.{v}.map) (by fin_cases i <;> decide)

/-- Every edge `a : u ⟶ w` in the undercategory `C_{x/}` yields a 2-simplex `τ` in `C`
exhibiting `undercategoryVertexEdge x w` as a composite of `undercategoryVertexEdge x u`
followed by `a.map π`. -/
private theorem exists_twoSimplex_of_undercategoryEdge {C : SSet.{v}} {x : C _⦋0⦌}
    {u w : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌}
    (a : Edge u w) :
    ∃ τ : (Δ[2] : SSet.{v}) ⟶ C,
      SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ) = (undercategoryVertexEdge x u).edge ∧
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ) =
        (a.map (simplicialUndercategoryProjection _)).edge ∧
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ) = (undercategoryVertexEdge x w).edge := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let aM : (Δ[1] : SSet.{v}) ⟶ simplicialUndercategory p := SSet.yonedaEquiv.symm a.edge
  let g : simplicialJoin (Δ[0] : SSet.{v}) Δ[1] ⟶ C :=
    (simplicialUndercategoryHomEquiv p Δ[1] aM).val
  let τ : (Δ[2] : SSet.{v}) ⟶ C := (simplicialJoinStdIso 0 1).inv ≫ g
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ aM = SSet.yonedaEquiv.symm u := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact a.src_eq
    have hNat := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (1 : Fin 2)) aM
    dsimp only [τ]
    rw [← Category.assoc, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      stdSimplex_δ_succ_comp_joinStdIso_01_inv 1, Category.assoc]
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ g)) = _
    rw [← hNat, hδ1, ← simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  · dsimp only [τ]
    rw [← Category.assoc, stdSimplex_δ_zero_comp_joinStdIso_01_inv]
    have hProj : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] ≫ g =
        aM ≫ simplicialUndercategoryProjection p :=
      (simplicialUndercategoryProjection_homEquiv p aM).symm
    rw [hProj, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ aM = SSet.yonedaEquiv.symm w := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact a.tgt_eq
    have hNat := simplicialUndercategoryHomEquiv_naturality p (stdSimplex.δ (0 : Fin 2)) aM
    dsimp only [τ]
    rw [← Category.assoc, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      stdSimplex_δ_succ_comp_joinStdIso_01_inv 0, Category.assoc]
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ g)) = _
    rw [← hNat, hδ0, ← simplicialUndercategoryVertexEquiv_apply_val]
    rfl

/-- An edge in `RTop` homotopic (in `Fun(Δ¹, RTop)`) to an étale edge is itself étale. -/
theorem edge_mem_rTopEt_of_areHomotopic
    {a b : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (h : AreHomotopic a b)
    (hb : SSet.yonedaEquiv b ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv a ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  obtain ⟨η⟩ := h.nonempty_mapHomotopyCategory_iso
  let e1 : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u + 2}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (by apply SSet.stdSimplex.ext; intro i; fin_cases i; decide)
      (by apply SSet.stdSimplex.ext; intro i; fin_cases i; decide)
  have hNat := η.hom.naturality (homMk e1)
  have hEq : (mapHomotopyCategory a).map (homMk e1) =
      η.hom.app _ ≫ (mapHomotopyCategory b).map (homMk e1) ≫ η.inv.app _ := by
    rw [← Category.assoc, ← hNat, Category.assoc, η.hom_inv_id_app, Category.comp_id]
  have hMemB : rTopEtaleHom.{u} ((mapHomotopyCategory b).map (homMk e1)) := by
    rw [mapHomotopyCategory_map_homMk]
    have hEqB : (e1.map b).edge = SSet.yonedaEquiv b := rfl
    exact (edge_mem_wideHomotopySubcategory_iff rTopEtaleHom.{u} (e1.map b)).1 (hEqB.symm ▸ hb)
  have hMemA : rTopEtaleHom.{u} ((mapHomotopyCategory a).map (homMk e1)) := by
    rw [hEq]
    exact isMultiplicative_rTopEtaleHom.comp_mem _ _
      (isomorphisms_le_rTopEtaleHom _ inferInstance)
      (isMultiplicative_rTopEtaleHom.comp_mem _ _ hMemB
        (isomorphisms_le_rTopEtaleHom _ inferInstance))
  rw [mapHomotopyCategory_map_homMk] at hMemA
  exact (edge_mem_wideHomotopySubcategory_iff rTopEtaleHom.{u} (e1.map a)).2 hMemA

/-- Forward edge transport `RTop^ét ⟶ LTop^ét` along `rTopOpToLTop`. -/
theorem edge_mem_lTopEt_of_opEdgeMap_rTopEt
    {e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (he : SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv (opEdgeMap e ≫ rTopOpToLTop.{u}) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) := by
  have hRange : Subcomplex.range e ≤ rTopEt.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact he
  let e' : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) := Subcomplex.lift e hRange
  have he' : e' ≫ rTopEt.{u}.ι = e := Subcomplex.lift_ι e hRange
  rw [← he', opEdgeMap_comp, Category.assoc, ← rTopEtOpToLTopEt_comp_ι, ← Category.assoc,
    SSet.yonedaEquiv_comp]
  exact ((opEdgeMap e' ≫ rTopEtOpToLTopEt.{u}).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).2

/-- Backward edge transport `LTop^ét ⟶ RTop^ét`: if `opEdgeMap e ≫ rTopOpToLTop` lies in
`EtaleSliceFunctor.lTopEt`, then `e` lies in `rTopEt`. -/
theorem edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop
    {e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (he : SSet.yonedaEquiv (opEdgeMap e ≫ rTopOpToLTop.{u}) ∈
      EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)) :
    SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  have : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have : (rTop.{u} : SSet.{u + 2}).op.op.Quasicategory := quasicategory_op
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := opEdgeMap e ≫ rTopOpToLTop.{u}
  have hRange : Subcomplex.range eL ≤ EtaleSliceFunctor.lTopEt.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact he
  let eL' : (Δ[1] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}) :=
    Subcomplex.lift eL hRange
  have heL' : eL' ≫ EtaleSliceFunctor.lTopEt.{u}.ι = eL := Subcomplex.lift_ι eL hRange
  let eBack : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    opEdgeMap eL ≫ lTopOpToRTop.{u}
  have hBackMem : SSet.yonedaEquiv eBack ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    dsimp only [eBack]
    rw [← heL', opEdgeMap_comp, Category.assoc, ← lTopEtOpToRTopEt_comp_ι, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    exact ((opEdgeMap eL' ≫ lTopEtOpToRTopEt.{u}).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).2
  -- Show `AreHomotopic e eBack` from `areHomotopic_rTopOpToLTop_comp : rTopOpToLTop ≫ lTopToRTopOp ≃ 𝟙`.
  have hOpHom : AreHomotopic (opEdgeMap e ≫ rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}) (opEdgeMap e) := by
    have h1 := areHomotopic_rTopOpToLTop_comp.{u}.comp_left (opEdgeMap e)
    rwa [Category.comp_id] at h1
  have hDouble : AreHomotopic
      ((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        opFunctor.map (opEdgeMap e ≫ rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}) ≫
        opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}))
      ((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (opEdgeMap e) ≫
        opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) := by
    have h1 := (areHomotopic_opFunctor_map hOpHom).comp_left (stdSimplex.opIso.{u + 2} ⦋1⦌).inv
    have h2 := h1.comp_right (opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}))
    simpa only [Category.assoc] using h2
  have hLHS : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      opFunctor.map (opEdgeMap e ≫ rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}) ≫
      opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) = eBack := by
    dsimp only [eBack, eL, opEdgeMap, lTopOpToRTop]
    simp only [opFunctor.map_comp, Category.assoc]
  have hRHS : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (opEdgeMap e) ≫
      opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2}) = e := by
    simpa only [opEdgeMap, Category.assoc] using opEdgeMap_opEdgeMap e
  rw [hLHS, hRHS] at hDouble
  exact edge_mem_rTopEt_of_areHomotopic hDouble.symm hBackMem

/-! ### Section 2: Unconditional small-limit preservation of `etaleSliceFunctor hX ≫ inclusion` (HTT Proposition 6.3.5.14) -/

/-- For any ∞-topos `X` and `u`-small diagram `d : Kᵒᵖ ⟶ (sliceBase X)ᵒᵖ`, there exists a
limit cone `c : Δ⁰ ⋆ Kᵒᵖ ⟶ (sliceBase X)ᵒᵖ` extending `d`. -/
theorem exists_limitDiagram_sliceBaseOp {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (d : K.op ⟶ (sliceBase X).op) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K.op ⟶ (sliceBase X).op,
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) K.op ≫ c = d ∧
      IsLimitDiagram c := by
  have : X.Quasicategory := hX.quasicategory_ambient
  let d' : K ⟶ sliceBase X :=
    opFunctorCompOpFunctorIso.inv.app K ≫ opFunctor.map d ≫
      opFunctorCompOpFunctorIso.hom.app (sliceBase X)
  have hAdmits : PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (sliceBase X) :=
    PresheafAmbient.AdmitsSmallColimits.ulift hX.admitsSmallColimits
  obtain ⟨c', hc'Base, hc'Col⟩ := hAdmits d'
  refine ⟨oppositeCoconeDiagram c', ?_, (isColimitDiagram_iff_isLimitDiagram_opposite c').1 hc'Col⟩
  rw [oppositeCoconeDiagram_restrict]
  have hc'BaseJ : simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫ c' = d' := hc'Base
  rw [hc'BaseJ]
  exact opFunctor_map_doubleOp_eq d

/-- **Unconditional HTT Proposition 6.3.5.14 for `etaleSliceFunctor`:** for every ∞-topos `X`
and every `u`-small `K`, the lifted étale slice functor
`etaleSliceFunctor hX ≫ etaleUndercategoryInclusion hX : (sliceBase X)ᵒᵖ ⟶ LTop_{X/}`
preserves all `Kᵒᵖ`-indexed limit diagrams. -/
theorem isLimitDiagram_etaleSliceFunctor_comp_inclusion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K.op ⟶ (sliceBase X).op)
    (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ etaleSliceFunctor hX ≫ etaleUndercategoryInclusion hX) := by
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop.{u}
  have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  have : catInfinity.{u + 1}.op.op.Quasicategory := quasicategory_op
  have : ambientOppositeCatInfinity.{u + 1}.Quasicategory := inferInstance
  -- Step 1: Dualize `c` to a colimit cone `c' : K ⋆ Δ⁰ ⟶ sliceBase X`.
  let c' : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ sliceBase X :=
    opFunctorCompOpFunctorIso.inv.app (simplicialJoin K (Δ[0] : SSet.{u + 2})) ≫
      opFunctor.map ((oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ c) ≫
      opFunctorCompOpFunctorIso.hom.app (sliceBase X)
  have hc'Op : oppositeCoconeDiagram c' = c := by
    dsimp only [oppositeCoconeDiagram, c']
    rw [opFunctor_map_doubleOp_eq, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hc'Col : IsColimitDiagram c' :=
    (isColimitDiagram_iff_isLimitDiagram_opposite c').2 (hc'Op.symm ▸ hc)
  -- Step 2: `oppositeOfClassifier (sliceClassifier hX ≫ lTopEt.ι ≫ LTop.ι)` preserves small colimits.
  let χ : (sliceBase X).op ⟶ catInfinity.{u + 1} :=
    sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
  have hDesc : PresheafAmbient.PreservesSmallColimits.{u, u + 2} (oppositeOfClassifier χ) :=
    (classifiesCartesianFibration_sliceClassifier hX).preservesSmallColimits_of_descent.{u, u + 1}
      hX.admitsSmallColimits fun _ _ _ h₁ h₂ ↦ hX.isColimitDiagram_iff_isCartesianTransformation h₁ h₂
  have hColOpp : IsColimitDiagram (c' ≫ oppositeOfClassifier χ) := hDesc c' hc'Col
  -- Step 3: Strip `catInfinity.oppositeIso.hom` and dualize back to `IsLimitDiagram (c ≫ χ)`.
  have hColCatOp : IsColimitDiagram (c' ≫ opFunctorCompOpFunctorIso.inv.app (sliceBase X) ≫
      opFunctor.map χ) := by
    refine (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso catInfinity.oppositeIso.{u + 1}.hom) _).1 ?_
    simpa only [oppositeOfClassifier, Category.assoc] using hColOpp
  have hLimCatOpOp : IsLimitDiagram (oppositeCoconeDiagram
      (c' ≫ opFunctorCompOpFunctorIso.inv.app (sliceBase X) ≫ opFunctor.map χ)) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1 hColCatOp
  have hLimCat : IsLimitDiagram (c ≫ χ) := by
    have : ((opFunctor ⋙ opFunctor).obj catInfinity.{u + 1}).Quasicategory := quasicategory_op
    have : ((𝟭 SSet).obj catInfinity.{u + 1}).Quasicategory :=
      inferInstanceAs catInfinity.{u + 1}.Quasicategory
    have hEq : oppositeCoconeDiagram (c' ≫ opFunctorCompOpFunctorIso.inv.app (sliceBase X) ≫
        opFunctor.map χ) ≫ opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} = c ≫ χ := by
      rw [oppositeCoconeDiagram_postcomp, hc'Op, Category.assoc, opFunctor.map_comp,
        Category.assoc]
      have hnat := opFunctorCompOpFunctorIso.hom.naturality χ
      change c ≫ opFunctor.map (opFunctorCompOpFunctorIso.inv.app (sliceBase X)) ≫
        (opFunctor ⋙ opFunctor).map χ ≫ opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} = _
      rw [hnat, ← Category.assoc (opFunctor.map _), opFunctorCompOpFunctorIso_hom_op,
        Category.id_comp]
      rfl
    rw [← hEq]
    exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso
        (opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1})) _).2 hLimCatOpOp
  -- Step 4: Reflect from `catInfinity` to `LTop`, then to `LTop_{X/}`.
  have hLimLTop : IsLimitDiagram (c ≫ sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι) :=
    isLimitDiagram_LTop_of_isLimitDiagram_catInfinity
      (c ≫ sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι)
      (by simpa only [χ, Category.assoc] using hLimCat)
  have hProjComp : etaleUndercategoryInclusion hX ≫
      simplicialUndercategoryProjection (SSet.const (lTopVertex (LTopStrict.of hX))) =
      simplicialUndercategoryProjection (SSet.const (etaleVertex hX)) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι := by
    dsimp only [etaleUndercategoryInclusion]
    rw [Category.assoc]
    have hAux : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
        (hq : (SSet.const (etaleVertex hX) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
          EtaleSliceFunctor.lTopEt.{u}.ι = q),
        simplicialUndercategoryPostcomp (SSet.const (etaleVertex hX))
            EtaleSliceFunctor.lTopEt.{u}.ι ≫
          eqToHom (congrArg simplicialUndercategory hq) ≫
          simplicialUndercategoryProjection q =
        simplicialUndercategoryProjection (SSet.const (etaleVertex hX)) ≫
          EtaleSliceFunctor.lTopEt.{u}.ι := by
      rintro q rfl
      rw [eqToHom_refl, Category.id_comp, simplicialUndercategoryProjection_homEquiv,
        ← Category.id_comp (simplicialUndercategoryPostcomp _ _),
        simplicialUndercategoryHomEquiv_postcomp, ← Category.assoc,
        ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]
    exact hAux _ (SSet.const_comp (etaleVertex hX) EtaleSliceFunctor.lTopEt.{u}.ι)
  refine isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection _ _ ?_
  rw [Category.assoc, Category.assoc, hProjComp, ← Category.assoc (etaleSliceFunctor hX),
    etaleSliceFunctor_comp_projection hX]
  exact hLimLTop

/-! ### Section 3: Assertion `(*)` (`EtaleColimitEdgeDetection K`) from Remark 6.3.5.10 (`#4991`) -/

/-- **Full faithfulness hypothesis of HTT Remark 6.3.5.10** (Hub `#4991`): for every ∞-topos `X`,
the coherent étale slice functor `EtaleSliceFunctor.etaleSliceFunctor hX` is fully faithful. -/
@[expose] def EtaleSliceFullFaithfulnessHypothesis : Prop :=
  ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X),
    SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX)

/-- Combining full faithfulness of `etaleSliceFunctor hX` with
`EtaleSliceFunctor.isEssentiallySurjective_etaleSliceFunctor hX` gives a categorical equivalence
`(sliceBase X)ᵒᵖ ≃ (lTopEt)_{X/}`. -/
theorem categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hFF : SimplicialMap.IsFullyFaithful (EtaleSliceFunctor.etaleSliceFunctor hX)) :
    SSet.categoricalEquivalences (EtaleSliceFunctor.etaleSliceFunctor hX) := by
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have : (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}).Quasicategory :=
    EtaleSliceFunctor.quasicategory_lTopEt.{u}
  have : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hEssSurj : (mapHomotopyCategory (EtaleSliceFunctor.etaleSliceFunctor hX)).EssSurj :=
    ⟨fun y ↦ by
      obtain ⟨U, hU⟩ := isEssentiallySurjective_etaleSliceFunctor hX y
      exact ⟨HomotopyCategory.mk (sliceBaseOpVertex U), hU⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hEssSurj⟩)

/-- **Assertion `(*)` of HTT Theorem 6.3.5.13 (printed pp. 623–624) for EVERY `u`-small shape `K`:**
under `EtaleSliceFullFaithfulnessHypothesis` (HTT Remark 6.3.5.10, Hub `#4991`), any geometric
morphism `e : colim(p) ⟶ Y` in `RTop` out of a `u`-small colimit of étale morphisms whose
composite with every colimit leg `p(k) ⟶ colim(p) ⟶ Y` is étale is itself étale. -/
theorem etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness
    (hFF : EtaleSliceFullFaithfulnessHypothesis.{u})
    (K : SSet.{u + 2}) [FunctorToTypes.Small.{u} K] :
    EtaleColimitEdgeDetection.{u} K := by
  intro p q₀ hBase hCol y e h₁ h₀ hσ
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  have : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have : (rTop.{u} : SSet.{u + 2}).op.op.Quasicategory := quasicategory_op
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop.{u}
  have : (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}).Quasicategory :=
    EtaleSliceFunctor.quasicategory_lTopEt.{u}
  -- Step 1: Dualize the colimit cone `q₀` in `RTop` to a limit cone `q₀L` in `LTop`.
  let q₀J : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := q₀
  let q₀L : simplicialJoin (Δ[0] : SSet.{u + 2}) K.op ⟶ (LTop.{u} : SSet.{u + 2}) :=
    oppositeCoconeDiagram q₀J ≫ rTopOpToLTop.{u}
  have hq₀L_lim : IsLimitDiagram q₀L :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        isCategoricalEquivalence_rTopOpToLTop.{u}) _).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite q₀J).1 hCol)
  -- Identify the target ∞-topos `X` corresponding to `y : RTop`.
  let xL : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := rTopOpToLTop.{u}.app (op ⦋0⦌) (opObjEquiv.symm y)
  let X : SSet.{u + 1} := (catInfinity.vertexEquiv xL.1).1
  have hX : IsInfinityTopos.{u, u + 1} X := (mem_LTop_vertex_iff xL.1).1 xL.2
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have hxL_eq : lTopVertex (LTopStrict.of hX) = xL := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    exact vertexEquiv_lTopVertex (LTopStrict.of hX)
  let pX : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    SSet.const (lTopVertex (LTopStrict.of hX))
  let U := simplicialUndercategory pX
  let π := simplicialUndercategoryProjection pX
  have : U.Quasicategory := quasicategory_simplicialUndercategory pX
  -- Step 2: Build the vertex `v_e` of `LTop_{X/}` representing `eL := opEdgeMap e ≫ rTopOpToLTop`.
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := opEdgeMap e ≫ rTopOpToLTop.{u}
  have heL_src : stdSimplex.δ (1 : Fin 2) ≫ eL = pX := by
    dsimp only [eL]
    rw [← Category.assoc, delta_one_comp_opEdgeMap, Category.assoc, h₀, ← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_opVertex, SSet.yonedaEquiv_const]
    exact hxL_eq.symm
  have heL_tgt : stdSimplex.δ (0 : Fin 2) ≫ eL =
      simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op ≫ q₀L := by
    dsimp only [eL, q₀L, oppositeCoconeDiagram]
    rw [← Category.assoc, delta_zero_comp_opEdgeMap, Category.assoc, h₁]
    have hJoin : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op ≫
        (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
        (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
          opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u + 2})) := by
      apply (cancel_mono (oppositeUnderJoinSimplexIso K ⦋0⦌).hom).1
      have hFree : opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u + 2})) ≫
          (oppositeUnderJoinSimplexIso K ⦋0⦌).hom =
          (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl Δ[0] K.op :=
        oppositeUnderJoinSimplexIso_free K ⦋0⦌
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
        hFree, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [← Category.assoc (simplicialJoinInl _ _), ← Category.assoc (simplicialJoinInl _ _),
      hJoin, Category.assoc, Category.assoc, ← opFunctor.map_comp_assoc]
    rfl
  let ve : U _⦋0⦌ := (simplicialUndercategoryVertexEquiv pX).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ eL, by
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      have hδ1 : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
          SSet.stdSimplex.δ (1 : Fin 2) :=
        congrArg SSet.stdSimplex.map
          (show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide)
      rw [hδ1, heL_src]⟩
  have hve_edge : underVertexEdge hX ve = SSet.yonedaEquiv eL := by
    dsimp only [underVertexEdge, ve]
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hve_proj : π.app (op ⦋0⦌) ve = SSet.yonedaEquiv (simplicialJoinInl Δ[0] K.op ≫ q₀L) := by
    have h1 := simplicialUndercategoryProjection_homEquiv pX (SSet.yonedaEquiv.symm ve)
    have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm ve ≫ π) = π.app (op ⦋0⦌) ve := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← h2]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm ve ≫ simplicialUndercategoryProjection pX) = _
    rw [h1, ← simplicialUndercategoryVertexEquiv_apply_val]
    dsimp only [ve]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inr]
    have hδ0 : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
        SSet.stdSimplex.δ (0 : Fin 2) :=
      congrArg SSet.stdSimplex.map
        (show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide)
    rw [hδ0, heL_tgt]
  -- Step 3: Lift `q₀L` along the left fibration `π : LTop_{X/} ⟶ LTop`.
  have hSq : CommSq (SSet.const ve : (Δ[0] : SSet.{u + 2}) ⟶ U)
      (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op) π q₀L := by
    refine ⟨?_⟩
    rw [SSet.const_comp, hve_proj]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hLF : IsLeftFibration π := isLeftFibration_simplicialUndercategoryProjection pX
  have hLift : HasLiftingProperty (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op) π :=
    (leftAnodyneExtensions_simplicialJoinInl_point K.op) _
      ((isLeftFibration_iff_leftFibrations _).1 hLF)
  obtain ⟨⟨qL, hqL_inl, hqL_proj⟩⟩ := hLift.sq_hasLift hSq
  have hqL_lim : IsLimitDiagram qL :=
    isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection pX qL
      (hqL_proj.symm ▸ hq₀L_lim)
  -- Step 4: Every vertex of `pL := inr ≫ qL : Kᵒᵖ ⟶ LTop_{X/}` is étale over `X`.
  let pL : K.op ⟶ U := simplicialJoinInr (Δ[0] : SSet.{u + 2}) K.op ≫ qL
  have hpL_et : ∀ k : K.op _⦋0⦌,
      IsEtaleUnderVertex hX (HomotopyCategory.mk (pL.app (op ⦋0⦌) k)) := by
    intro k
    change underVertexEdge hX (pL.app (op ⦋0⦌) k) ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌)
    -- Construct the edge `a : ve ⟶ pL(k)` from `qL` restricted to `Δ⁰ ⋆ {k} ≅ Δ¹`.
    let legU : (Δ[1] : SSet.{u + 2}) ⟶ U := leftConeEdge qL k
    have hlegU_src : stdSimplex.δ (1 : Fin 2) ≫ legU = SSet.const ve := by
      dsimp only [legU, leftConeEdge]
      rw [← Category.assoc, ← Category.assoc]
      have h00 : stdSimplex.δ.{u + 2} (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        exact congrArg (stdSimplex.{u + 2}.map) (by decide)
      rw [h00, simplicialJoinInl_naturality, Category.id_comp]
      exact hqL_inl
    have hlegU_tgt : stdSimplex.δ (0 : Fin 2) ≫ legU = SSet.const (pL.app (op ⦋0⦌) k) := by
      dsimp only [legU, leftConeEdge, pL]
      rw [← Category.assoc, ← Category.assoc]
      have h00 : stdSimplex.δ.{u + 2} (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
        apply (cancel_mono (simplicialJoinStdIso.{u + 2} 0 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
        exact congrArg (stdSimplex.{u + 2}.map) (by decide)
      rw [h00, simplicialJoinInr_naturality, Category.assoc]
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫ (simplicialJoinInr Δ[0] K.op ≫ qL)) = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    let a : Edge ve (pL.app (op ⦋0⦌) k) :=
      Edge.mk (SSet.yonedaEquiv legU)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hlegU_src, SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hlegU_tgt, SSet.yonedaEquiv_const])
    obtain ⟨τ, hτ2, hτ0, hτ1⟩ := exists_twoSimplex_of_undercategoryEdge a
    -- Compare with the dual of `σ` from `hσ (opObjEquiv k)`.
    let k₀ : K _⦋0⦌ := opObjEquiv k
    obtain ⟨σ, hσ2, hσ0, hσ1⟩ := hσ k₀
    let σL : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
      (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫ opFunctor.map σ ≫ rTopOpToLTop.{u}
    have hσL2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σL) = SSet.yonedaEquiv eL := by
      dsimp only [σL, eL]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ _),
        delta_two_comp_opTwoSimplex, hσ0]
    have hσL0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σL) =
        (a.map π).edge := by
      dsimp only [σL]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ _),
        delta_zero_comp_opTwoSimplex, hσ2]
      have haProj : (a.map π).edge = SSet.yonedaEquiv (leftConeEdge q₀L k) := by
        change π.app (op ⦋1⦌) (SSet.yonedaEquiv legU) = _
        rw [← SSet.yonedaEquiv_comp]
        dsimp only [legU, leftConeEdge]
        rw [Category.assoc, Category.assoc, hqL_proj]
      rw [haProj]
      congr 1
      have hMix := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (WielandProfiniteSite.opposite_mixedRightLeg k₀)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hMix
      have hk0 : SSet.opObjEquiv.symm k₀ = k := Equiv.symm_apply_apply SSet.opObjEquiv k
      rw [hk0] at hMix
      have hConst0 : SSet.yonedaEquiv.symm k₀ = SSet.const k₀ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      have hConst : SSet.yonedaEquiv.symm k = SSet.const k := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      have hRight : rightConeDiagramEdge q₀ k₀ =
          WielandProfiniteSite.mixedJoinLeg (SSet.const k₀) (𝟙 (Δ[0] : SSet.{u + 2})) ≫ q₀J := by
        dsimp only [rightConeDiagramEdge, WielandProfiniteSite.mixedJoinLeg, q₀J]
        rw [hConst0, Category.assoc]
      have hLeft : leftConeEdge q₀L k =
          WielandProfiniteSite.mixedJoinLeg (𝟙 (Δ[0] : SSet.{u + 2})) (SSet.const k) ≫ q₀L := by
        dsimp only [leftConeEdge, WielandProfiniteSite.mixedJoinLeg]
        rw [Category.assoc]
        congr 2
        exact congrArg simplicialJoinBifunctor.map (Prod.ext rfl hConst)
      rw [hRight, hLeft]
      dsimp only [q₀L, oppositeCoconeDiagram]
      rw [opEdgeMap_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      exact congrArg (· ≫ opFunctor.map q₀J) hMix
    have hσL1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL) ∈
        EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) := by
      dsimp only [σL]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ _),
        delta_one_comp_opTwoSimplex]
      exact edge_mem_lTopEt_of_opEdgeMap_rTopEt hσ1
    -- Both `τ` and `σL` witness `δ₁` as a composite of `eL` (`δ₂`) and `a.map π` (`δ₀`) in `LTop`.
    let e_src : Edge (lTopVertex (LTopStrict.of hX)) (π.app (op ⦋0⦌) ve) :=
      undercategoryVertexEdge (lTopVertex (LTopStrict.of hX)) ve
    let e_mid : Edge (π.app (op ⦋0⦌) ve) (π.app (op ⦋0⦌) (pL.app (op ⦋0⦌) k)) := a.map π
    let e_tgtτ : Edge (lTopVertex (LTopStrict.of hX)) (π.app (op ⦋0⦌) (pL.app (op ⦋0⦌) k)) :=
      undercategoryVertexEdge (lTopVertex (LTopStrict.of hX)) (pL.app (op ⦋0⦌) k)
    let e_tgtσ : Edge (lTopVertex (LTopStrict.of hX)) (π.app (op ⦋0⦌) (pL.app (op ⦋0⦌) k)) :=
      Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL))
        (by
          have h1 := congrArg (fun z ↦ (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) z) hσL2
          have h2 : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2)
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL)) =
              (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2)
              (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σL)) := by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
              ← Category.assoc (SSet.stdSimplex.δ (1 : Fin 2)),
              ← Category.assoc (SSet.stdSimplex.δ (1 : Fin 2))]
            refine congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ σL)) ?_
            change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
                SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
              SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
                SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            exact congrArg SSet.stdSimplex.map (by decide)
          rw [h2, h1, ← hve_edge]; exact e_src.src_eq)
        (by
          have h1 := congrArg (fun z ↦ (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) z) hσL0
          have h2 : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2)
              (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL)) =
              (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2)
              (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σL)) := by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
              ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2)),
              ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 2))]
            refine congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ σL)) ?_
            change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
                SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
              SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
                SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
            exact congrArg SSet.stdSimplex.map (by decide)
          rw [h2, h1]; exact e_mid.tgt_eq)
    have hCompτ : Edge.CompStruct e_src e_mid e_tgtτ :=
      ⟨SSet.yonedaEquiv τ,
        by change (LTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) (SSet.yonedaEquiv τ) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hτ2,
        by change (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) (SSet.yonedaEquiv τ) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hτ0,
        by change (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 3) (SSet.yonedaEquiv τ) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hτ1⟩
    have hCompσ : Edge.CompStruct e_src e_mid e_tgtσ :=
      ⟨SSet.yonedaEquiv σL,
        by change (LTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) (SSet.yonedaEquiv σL) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hσL2.trans hve_edge.symm,
        by change (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) (SSet.yonedaEquiv σL) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hσL0,
        by change (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 3) (SSet.yonedaEquiv σL) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl⟩
    have hHomEq : homMk e_tgtτ = homMk e_tgtσ :=
      (HomotopyCategory.homMk_comp_homMk hCompτ).symm.trans
        (HomotopyCategory.homMk_comp_homMk hCompσ)
    have hMemσ : EtaleSliceFunctor.lTopEtaleHom.{u} (homMk e_tgtσ) :=
      (edge_mem_wideHomotopySubcategory_iff EtaleSliceFunctor.lTopEtaleHom.{u} e_tgtσ).1 hσL1
    have hMemτ : EtaleSliceFunctor.lTopEtaleHom.{u} (homMk e_tgtτ) := hHomEq.symm ▸ hMemσ
    exact (edge_mem_wideHomotopySubcategory_iff EtaleSliceFunctor.lTopEtaleHom.{u} e_tgtτ).2 hMemτ
  -- Step 5: Factor `pL` through `(lTopEt)_{X/} ≅ FullSub(LTop_{X/}, IsEtaleUnderVertex hX)`.
  have hpL_range : Subcomplex.range pL ≤ fullSubcategory U (IsEtaleUnderVertex hX) := by
    rintro ⟨d⟩ _ ⟨s, rfl⟩
    intro v
    have hv := hpL_et (K.op.map v.op s)
    have hNat := congrArg (fun φ ↦ φ s) (pL.naturality v.op)
    exact hNat.symm ▸ hv
  let pFull : K.op ⟶ (fullSubcategory U (IsEtaleUnderVertex hX) : SSet.{u + 2}) :=
    Subcomplex.lift pL hpL_range
  let pEt : K.op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2})) :=
    pFull ≫ (etaleUndercategoryIsoFullSub hX).inv
  have hpEt_eq : pEt ≫ etaleUndercategoryInclusion hX = pL := by
    dsimp only [pEt]
    rw [Category.assoc, ← etaleUndercategoryIsoFullSub_hom_ι hX,
      ← Category.assoc (etaleUndercategoryIsoFullSub hX).inv, Iso.inv_hom_id, Category.id_comp]
    exact Subcomplex.lift_ι pL hpL_range
  -- Step 6: Pull `pEt` back along the categorical equivalence `etaleSliceFunctor hX`, take a limit
  -- in `(sliceBase X)ᵒᵖ`, and push forward along `etaleSliceFunctor hX ≫ inclusion`.
  have : (simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hCatEq : SSet.categoricalEquivalences (EtaleSliceFunctor.etaleSliceFunctor hX) :=
    categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful hX (hFF hX)
  obtain ⟨g, -, hgf⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hCatEq
  have hgfHom : AreHomotopic (g ≫ EtaleSliceFunctor.etaleSliceFunctor hX) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf
  obtain ⟨c, hcBase, hcLim⟩ := exists_limitDiagram_sliceBaseOp hX (pEt ≫ g)
  let F : (sliceBase X).op ⟶ U := etaleSliceFunctor hX ≫ etaleUndercategoryInclusion hX
  have hcF_lim : IsLimitDiagram (c ≫ F) :=
    isLimitDiagram_etaleSliceFunctor_comp_inclusion hX c hcLim
  have hBaseHom : AreHomotopic
      (simplicialLeftConeDiagram.app K.op ≫ (c ≫ F))
      (simplicialLeftConeDiagram.app K.op ≫ qL) := by
    change AreHomotopic (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K.op ≫ (c ≫ F)) pL
    rw [← Category.assoc, hcBase, Category.assoc, ← Category.assoc g, ← hpEt_eq]
    have h1 := ((hgfHom.comp_left pEt).comp_right (etaleUndercategoryInclusion hX))
    simpa only [Category.comp_id, Category.assoc] using h1
  have hConeHom : AreHomotopic (c ≫ F) qL :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hcF_lim hqL_lim hBaseHom
  -- Step 7: Compare apices `F(c(-∞)) ≅ ve` in `LTop_{X/}` to deduce `eL ∈ lTopEt`, hence `e ∈ rTopEt`.
  have hApexHom : AreHomotopic
      (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op ≫ (c ≫ F))
      (SSet.const ve) := by
    rw [← hqL_inl]
    exact hConeHom.comp_left (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op)
  let uApex : U _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op ≫ (c ≫ F))
  have huApex_et : underVertexEdge hX uApex ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) := by
    let u0 := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op ≫ c ≫ etaleSliceFunctor hX)
    have huEq : uApex = (etaleUndercategoryInclusion hX).app (op ⦋0⦌) u0 := by
      dsimp only [uApex, u0, F]
      rw [← Category.assoc c, ← Category.assoc (simplicialJoinInl _ _), SSet.yonedaEquiv_comp]
    have hMemRange : uApex ∈ (Subcomplex.range (etaleUndercategoryInclusion hX)).obj (op ⦋0⦌) :=
      ⟨u0, huEq.symm⟩
    rw [range_etaleUndercategoryInclusion hX] at hMemRange
    have h : IsEtaleUnderVertex hX (HomotopyCategory.mk uApex) := by
      simpa only [op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply] using
        hMemRange (𝟙 ⦋0⦌)
    exact h
  obtain ⟨η⟩ := hApexHom.nonempty_mapHomotopyCategory_iso
  let v0 : (Δ[0] : SSet.{u + 2}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hSrcPt : (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K.op ≫ (c ≫ F)).app (op ⦋0⦌) v0 = uApex := rfl
  have hTgtPt : (SSet.const ve : (Δ[0] : SSet.{u + 2}) ⟶ U).app (op ⦋0⦌) v0 = ve := by
    change SSet.yonedaEquiv (SSet.const ve) = ve
    exact SSet.yonedaEquiv_const ve
  let isoApex : HomotopyCategory.mk uApex ≅ HomotopyCategory.mk ve :=
    eqToIso (congrArg HomotopyCategory.mk hSrcPt.symm) ≪≫
      η.app (HomotopyCategory.mk v0) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgtPt)
  obtain ⟨aApex, haApex⟩ := exists_edge_of_homotopyCategory_hom isoApex.hom
  have haApex_iso : IsIso (homMk aApex) := haApex.symm ▸ inferInstanceAs (IsIso isoApex.hom)
  have haApex_proj_iso : IsIso (homMk (aApex.map π)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory π).map_isIso (homMk aApex)
  obtain ⟨τ, hτ2, hτ0, hτ1⟩ := exists_twoSimplex_of_undercategoryEdge aApex
  have heL_mem : SSet.yonedaEquiv eL ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) := by
    rw [← hve_edge]
    have hComp : Edge.CompStruct
        (undercategoryVertexEdge (lTopVertex (LTopStrict.of hX)) uApex)
        (aApex.map π)
        (undercategoryVertexEdge (lTopVertex (LTopStrict.of hX)) ve) :=
      ⟨SSet.yonedaEquiv τ,
        by change (LTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) (SSet.yonedaEquiv τ) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hτ2,
        by change (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) (SSet.yonedaEquiv τ) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hτ0,
        by change (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 3) (SSet.yonedaEquiv τ) = _
           rw [← stdSimplex.yonedaEquiv_δ_comp]; exact hτ1⟩
    exact edge_mem_lTopEt_of_compStruct hComp huApex_et (edge_mem_lTopEt_of_isIso (aApex.map π))
  exact edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop heL_mem

/-! ### Section 4: Reduced capstone assembly for HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c) -/

/-- **HTT Theorem 6.3.5.13 (1)** from
`(EtaleSheafInputs, EtaleGroupoidRealizationEtale, EtaleSliceFullFaithfulnessHypothesis)`. -/
theorem admitsSmallColimits_rTopEt_of_etaleSliceFullFaithfulness
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hFF : EtaleSliceFullFaithfulnessHypothesis.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) :=
  have : FunctorToTypes.Small.{u} coequalizerShape.{u + 2} :=
    small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 2} Cardinal.isRegular_aleph_one)
  admitsSmallColimits_rTopEt inp hGpd
    (etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness hFF coequalizerShape.{u + 2})

/-- **HTT Theorem 6.3.5.13 (2)** from
`(EtaleSheafInputs, EtaleGroupoidRealizationEtale, EtaleSliceFullFaithfulnessHypothesis)`. -/
theorem preservesSmallColimits_rTopEt_ι_of_etaleSliceFullFaithfulness
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hFF : EtaleSliceFullFaithfulnessHypothesis.{u}) :
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι :=
  have : FunctorToTypes.Small.{u} coequalizerShape.{u + 2} :=
    small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 2} Cardinal.isRegular_aleph_one)
  preservesSmallColimits_rTopEt_ι inp hGpd
    (etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness hFF coequalizerShape.{u + 2})

/-- **HTT Remark 6.3.5.2 (c)** from
`(EtaleSheafInputs, EtaleGroupoidRealizationEtale, EtaleSliceFullFaithfulnessHypothesis)`. -/
theorem colimitLeg_mem_rTopEt_of_etaleSliceFullFaithfulness
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hFF : EtaleSliceFullFaithfulnessHypothesis.{u})
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
    (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2}))
    (hBase : simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι)
    (hCol : IsColimitDiagram q₀)
    (k : K _⦋0⦌) :
    (colimitConeLeg (q₀ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ _) k).edge ∈
      rTopEt.{u}.obj (op ⦋1⦌) :=
  have : FunctorToTypes.Small.{u} coequalizerShape.{u + 2} :=
    small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 2} Cardinal.isRegular_aleph_one)
  colimitLeg_mem_rTopEt_of_smallDiagram inp hGpd
    (etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness hFF coequalizerShape.{u + 2})
    p q₀ hBase hCol k

/-- **Bundled reduced capstone assembly for HTT Theorem 6.3.5.13 and Remark 6.3.5.2 (c):**
discharges `EtaleColimitEdgeDetection coequalizerShape` via
`etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness`, leaving explicit only the three
upstream hypotheses:
1. `EtaleSheafInputs.{u}` (sheaf inputs for HTT Lemma 6.3.5.15);
2. `EtaleGroupoidRealizationEtale.{u}` (Step `(b″)` groupoid realization leg étaleness, Hub `#5470`);
3. `EtaleSliceFullFaithfulnessHypothesis.{u}` (HTT Remark 6.3.5.10 full faithfulness, Hub `#4991`). -/
theorem etaleSmallColimits_and_remark_6_3_5_2_c_of_etaleSliceFullFaithfulness
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hFF : EtaleSliceFullFaithfulnessHypothesis.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) ∧
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι ∧
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (rTopEt.{u} : SSet.{u + 2}))
      (q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2})),
      simplicialRightConeDiagram.app K ≫ q₀ = p ≫ rTopEt.{u}.ι →
      IsColimitDiagram q₀ →
      ∀ k : K _⦋0⦌,
        (colimitConeLeg (q₀ : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ _) k).edge ∈
          rTopEt.{u}.obj (op ⦋1⦌)) :=
  have : FunctorToTypes.Small.{u} coequalizerShape.{u + 2} :=
    small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 2} Cardinal.isRegular_aleph_one)
  etaleSmallColimits_and_remark_6_3_5_2_c inp hGpd
    (etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness hFF coequalizerShape.{u + 2})

end

end HigherToposTheory.EtaleColimitEdgeDetection
