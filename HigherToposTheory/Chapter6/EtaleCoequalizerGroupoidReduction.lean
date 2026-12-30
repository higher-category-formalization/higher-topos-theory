module

public import HigherToposTheory.Chapter6.EtaleCoproducts
public import HigherToposTheory.Chapter6.EtaleParallelPairCommaIndex
public import HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
public import HigherToposTheory.Chapter5.PresheafAmbient

import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.EtaleParallelPairCommaIndex
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import HigherToposTheory.Chapter6.LTopPullbackTopoi
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Reduction of étale parallel-pair coequalizers to étale groupoid realizations

Partial progress toward
[HTT Theorem 6.3.5.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=641)
(April 9, 2017, printed pp. 623–626): the unconditional `(b′) → (b″)` reduction of
coequalizers of parallel pairs in `RTop^ét` to geometric realizations of simplicial
objects in `RTop^ét`, together with the reduction from `(b″)` to étale groupoid
realizations given the augmented `RTop` comparison data consumed from a groupoid
resolution (`EtaleGroupoidResolution`, distinct from the full `RTop^ét`-valued
simplicial transformation of printed HTT Lemma 6.3.5.15) and the étale terminal-shift
Cartesian structure for groupoid objects in `RTop^ét`.

## Scope and remaining open steps

This module does **not** prove the full HTT Theorem 6.3.5.13 (row `6.3.5.13` remains
`planned`). What is proved unconditionally here:
1. `admitsSmallColimits_rTop` and `admitsCountableColimits_rTop`: `RTop` admits all
   `u`-small (in particular countable) colimits, by `LTop ≃ RTopᵒᵖ` duality
   (`LTopRTopDuality`) and `admitsSmallLimitsOfSize_LTop` (`LTopPullbackTopoi`).
2. `range_le_rTopEt_of_isLeftKan_positiveIndexMap`,
   `exists_leftKanExtension_positiveIndexMap_rTopEt`, and
   `range_forget_le_rTopEt_of_isLeftKan_indexInclusion`: any left Kan extension in
   `RTop` of a parallel pair (or augmented parallel pair whose positive part lies) in
   `RTop^ét` along the two-endpoint inclusion `N(I) ⟶ N(Δ)ᵒᵖ` (or `indexInclusion`)
   yields a simplicial object factoring through `RTop^ét`.
3. `exists_etaleSimplicialResolution_of_coequalizer` and
   `etaleCoequalizerLeg_of_etaleRealizationLeg`: unconditional `(b′) → (b″)` reduction
   identifying the coequalizer leg `X₀ → X` of an étale parallel pair in `RTop` up to
   equivalence in `Fun(Δ¹, RTop)` with the zeroth leg `X₀' → |X•|` of a geometric
   realization of a simplicial object `X•` in `RTop^ét`.
4. `EtaleGroupoidResolution`, `etaleRealizationLeg_iff_of_etaleGroupoidResolution`,
   and `etaleCoequalizerLeg_of_etaleGroupoidRealizations`: reduction of `(b″)` (and
   hence `(b′)`) to geometric realizations of étale groupoid objects in `RTop` given
   the minimal augmented `RTop` comparison data consumed by the reduction (with the
   realization witness `hV : IsGeometricRealization (X ≫ rTopEt.ι) V` supplied
   separately by the caller rather than inside `EtaleGroupoidResolution`).
5. `terminalShift_rTopEt_realizes` and `isCartesianTransformation_terminalShift_rTopEt`:
   the terminal shift of a simplicial object of `RTop^ét` lies in `RTop^ét`, realizes
   to `X₀`, and for a groupoid object gives a Cartesian transformation in `RTop` with
   étale component edges `bₙ : X_{n+1} → Xₙ`.

Still open for full Theorem 6.3.5.13: constructing the printed `RTop^ét`-valued étale
groupoid resolution of HTT Lemma 6.3.5.15 and its induced augmented `RTop` comparison
(tracked separately under Hub `#5401`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5401),
proving the groupoid case of `(b″)`, and establishing global `(*)` / full step `(b)`
and arbitrary small colimits in `RTop^ét`.

## Attribution

* The combinatorial two-endpoint left Kan extension argument, its étale detection
  via finite coproduct legs (`IsCoproductDiagram.leg_mem_rTopEt` and
  `IsCoproductDiagram.mem_rTopEt_of_forall_comp`), and the coequalizer-leg comparison
  follow the mathematical sketch of `@Yonoha` at
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8026095644
  (extending `HigherToposTheory.Chapter6.EtaleParallelPairCommaIndex`).
* The terminal-shift Cartesian structure for étale groupoid objects follows the
  mathematical sketch of `@Yonoha` at
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8021263839
  (reusing `HigherToposTheory.Chapter6.TerminalShiftSimplicialObject`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.AugmentedParallelPair
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### 1. Small and countable colimits in `RTop` -/

private theorem small_op_of_small {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := fun n ↦ by
  let : Small.{u} (K.obj (op n.unop)) := hK (op n.unop)
  exact small_of_injective SSet.opObjEquiv.injective

private theorem small_of_smallZero {α : Type (u + 2)} [Small.{0} α] : Small.{u} α :=
  ⟨ULift.{u, 0} (Shrink.{0} α), ⟨(equivShrink.{0} α).trans Equiv.ulift.symm⟩⟩

private theorem oppositeLimitCone_base {K C : SSet.{u + 2}} (qOp : simplicialLeftCone K.op ⟶ C.op) :
    simplicialRightConeDiagram.app K ≫
      (simplicialJoinBifunctor.map
          ((opFunctorCompOpFunctorIso.app K).inv ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        oppositeLimitConeDiagram qOp ≫ (opFunctorCompOpFunctorIso.app C).hom) =
      (opFunctorCompOpFunctorIso.app K).inv ≫
        opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ qOp) ≫
          (opFunctorCompOpFunctorIso.app C).hom := by
  have h1 := simplicialJoinInl_naturality
    ((opFunctorCompOpFunctorIso.app K).inv) (𝟙 (Δ[0] : SSet.{u + 2}))
  have h2 : simplicialJoinInl K.op.op (Δ[0] : SSet.{u + 2}) ≫ oppositeLimitConeDiagram qOp =
      opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ qOp) := by
    change simplicialRightConeDiagram.app K.op.op ≫ (simplicialLeftConeOpIso K.op).inv ≫
      opFunctor.map qOp = _
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, Functor.map_comp]
  show (simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫
    simplicialJoinBifunctor.map
      ((opFunctorCompOpFunctorIso.app K).inv ×ₘ 𝟙 (Δ[0] : SSet.{u + 2}))) ≫
      oppositeLimitConeDiagram qOp ≫ (opFunctorCompOpFunctorIso.app C).hom = _
  erw [h1]
  show (opFunctorCompOpFunctorIso.app K).inv ≫
    (simplicialJoinInl K.op.op (Δ[0] : SSet.{u + 2}) ≫ oppositeLimitConeDiagram qOp) ≫
      (opFunctorCompOpFunctorIso.app C).hom = _
  rw [h2]

/-- **HTT Proposition 6.3.2.3 via `LTop ≃ RTopᵒᵖ` duality.** The ∞-category `RTop`
admits all `u`-small colimits. -/
theorem admitsSmallColimits_rTop :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTop.{u} : SSet.{u + 2}) := by
  intro K _ d
  let : FunctorToTypes.Small.{u} K.op := small_op_of_small
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : (rTop.{u} : SSet.{u + 2}).op.op.Quasicategory := quasicategory_op
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let dL : K.op ⟶ (LTop.{u} : SSet.{u + 2}) := opFunctor.map d ≫ rTopOpToLTop.{u}
  obtain ⟨qL, hqLBase, hqLLim⟩ := admitsSmallLimitsOfSize_LTop.{u} dL
  let qOp : simplicialLeftCone K.op ⟶ (rTop.{u} : SSet.{u + 2}).op := qL ≫ lTopToRTopOp.{u}
  have hqOpLim : IsLimitDiagram qOp :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      isCategoricalEquivalence_lTopToRTopOp.categoricalEquivalences qL).2 hqLLim
  let α := opFunctorCompOpFunctorIso.{u + 2}
  let αRTop : (rTop.{u} : SSet.{u + 2}).op.op ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (α.app (rTop.{u} : SSet.{u + 2})).hom
  let q₀ : simplicialRightCone K ⟶ (rTop.{u} : SSet.{u + 2}) :=
    simplicialJoinBifunctor.map ((α.app K).inv ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      oppositeLimitConeDiagram qOp ≫ αRTop
  have hq₀Colim : IsColimitDiagram q₀ := by
    have h1 : IsColimitDiagram (oppositeLimitConeDiagram qOp) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite qOp).1 hqOpLim
    have h2 : IsColimitDiagram (oppositeLimitConeDiagram qOp ≫ αRTop) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso αRTop) _).2 h1
    exact (isColimitDiagram_iff_of_iso (α.app K).symm _).1 h2
  have hqOpBase : AreHomotopic (simplicialLeftConeDiagram.app K.op ≫ qOp) (opFunctor.map d) := by
    change AreHomotopic (simplicialLeftConeDiagram.app K.op ≫ qL ≫ lTopToRTopOp.{u}) _
    rw [← Category.assoc, hqLBase]
    dsimp only [dL]
    rw [Category.assoc]
    simpa only [Category.comp_id] using
      areHomotopic_rTopOpToLTop_comp.{u}.comp_left (opFunctor.map d)
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app K ≫ q₀) d := by
    rw [oppositeLimitCone_base qOp]
    have h1 := (hqOpBase.op.comp_left (α.app K).inv).comp_right αRTop
    have h2 : (α.app K).inv ≫ opFunctor.map (opFunctor.map d) ≫ αRTop = d := by
      have hnat : opFunctor.map (opFunctor.map d) ≫ αRTop = (α.app K).hom ≫ d :=
        α.hom.naturality d
      rw [hnat, ← Category.assoc, (α.app K).inv_hom_id, Category.id_comp]
    simp only [Category.assoc] at h1
    rwa [h2] at h1
  let : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  obtain ⟨q, hqBase, hqHom⟩ :=
    exists_homotopic_extension (simplicialRightConeDiagram.app K) q₀ hBaseHom
  exact ⟨q, hqBase, (isColimitDiagram_iff_of_areHomotopic hqHom).1 hq₀Colim⟩

/-- `RTop` admits all countable colimits (in the sense of `CoequalizerSimplicialResolution`). -/
theorem admitsCountableColimits_rTop :
    AugmentedParallelPair.AdmitsCountableColimits (rTop.{u} : SSet.{u + 2}) := by
  intro K hK d
  let : FunctorToTypes.Small.{0} K := degreewiseSmall_of_countablySmall hK
  let : FunctorToTypes.Small.{u} K := fun n ↦
    let : Small.{0} (K.obj n) := ‹FunctorToTypes.Small.{0} K› n
    small_of_smallZero
  exact admitsSmallColimits_rTop.{u} d

/-! ### 2. Étale edge invariance and parallel-pair recognition -/

private theorem stdSimplex_δ_comp_map_eq_const {k : Fin 3} {j : Fin 2} {e : Fin 2}
    (h : SimplexCategory.δ k ≫ SimplexCategory.σ j = SimplexCategory.const ⦋1⦌ ⦋1⦌ e) :
    stdSimplex.δ k ≫ stdSimplex.map (SimplexCategory.σ j) =
      (SSet.const (stdSimplex.obj₀Equiv.symm e) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) := by
  change stdSimplex.map (SimplexCategory.δ k) ≫ stdSimplex.map (SimplexCategory.σ j) = _
  rw [← CategoryTheory.Functor.map_comp, h]
  ext n x
  apply stdSimplex.ext
  intro i
  rfl

private theorem stdSimplex_δ_comp_map_eq_id {k : Fin 3} {j : Fin 2}
    (h : SimplexCategory.δ k ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) :
    stdSimplex.δ k ≫ stdSimplex.map (SimplexCategory.σ j) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
  change stdSimplex.map (SimplexCategory.δ k) ≫ stdSimplex.map (SimplexCategory.σ j) = _
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]

private theorem rTop_triangle_edge_mem_iff_right
    (τ : (rTop.{u} : SSet.{u + 2}) _⦋2⦌)
    (h0Iso : IsIso (homMk (Edge.mk' ((rTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) τ)))) :
    (rTop.{u} : SSet.{u + 2}).δ (1 : Fin 3) τ ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔
      (rTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) τ ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let R := (rTop.{u} : SSet.{u + 2})
  have h12 : R.δ (1 : Fin 2) (R.δ (1 : Fin 3) τ) = R.δ (1 : Fin 2) (R.δ (2 : Fin 3) τ) :=
    (ConcreteCategory.congr_hom (R.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) τ).symm
  have h02 : R.δ (1 : Fin 2) (R.δ (0 : Fin 3) τ) = R.δ (0 : Fin 2) (R.δ (2 : Fin 3) τ) :=
    (ConcreteCategory.congr_hom (R.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) τ).symm
  have h01 : R.δ (0 : Fin 2) (R.δ (1 : Fin 3) τ) = R.δ (0 : Fin 2) (R.δ (0 : Fin 3) τ) :=
    ConcreteCategory.congr_hom (R.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) τ
  let e2 := Edge.mk' (R.δ (2 : Fin 3) τ)
  let e0 : Edge (R.δ (0 : Fin 2) (R.δ (2 : Fin 3) τ)) (R.δ (0 : Fin 2) (R.δ (0 : Fin 3) τ)) :=
    Edge.mk (R.δ (0 : Fin 3) τ) h02 rfl
  let e1 : Edge (R.δ (1 : Fin 2) (R.δ (2 : Fin 3) τ)) (R.δ (0 : Fin 2) (R.δ (0 : Fin 3) τ)) :=
    Edge.mk (R.δ (1 : Fin 3) τ) h12 h01
  have hcomp : homMk e2 ≫ homMk e0 = homMk e1 :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk τ rfl rfl rfl)
  have he0Iso : IsIso (homMk e0) := by
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (R.δ (0 : Fin 3) τ))).1 h0Iso
    exact (isIso_homMk_iff_nonempty_invStruct e0).2 ⟨inv.ofEq rfl⟩
  change e1.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔ e2.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
  rw [edge_mem_rTopEt_iff e1, edge_mem_rTopEt_iff e2,
    ← rTopEtaleHom_homMk_iff e1, ← rTopEtaleHom_homMk_iff e2]
  constructor
  · intro h1
    have hprod := rTopEtaleHom.comp_mem _ _ h1 (isomorphisms_le_rTopEtaleHom _ inferInstance :
      rTopEtaleHom.{u} (inv (homMk e0)))
    rwa [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hprod
  · intro h2
    rw [← hcomp]
    exact rTopEtaleHom.comp_mem _ _ h2 (isomorphisms_le_rTopEtaleHom _ he0Iso)

private theorem rTop_triangle_edge_mem_iff_left
    (τ : (rTop.{u} : SSet.{u + 2}) _⦋2⦌)
    (h2Iso : IsIso (homMk (Edge.mk' ((rTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) τ)))) :
    (rTop.{u} : SSet.{u + 2}).δ (1 : Fin 3) τ ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔
      (rTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) τ ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let R := (rTop.{u} : SSet.{u + 2})
  have h12 : R.δ (1 : Fin 2) (R.δ (1 : Fin 3) τ) = R.δ (1 : Fin 2) (R.δ (2 : Fin 3) τ) :=
    (ConcreteCategory.congr_hom (R.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) τ).symm
  have h02 : R.δ (1 : Fin 2) (R.δ (0 : Fin 3) τ) = R.δ (0 : Fin 2) (R.δ (2 : Fin 3) τ) :=
    (ConcreteCategory.congr_hom (R.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) τ).symm
  have h01 : R.δ (0 : Fin 2) (R.δ (1 : Fin 3) τ) = R.δ (0 : Fin 2) (R.δ (0 : Fin 3) τ) :=
    ConcreteCategory.congr_hom (R.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) τ
  let e2 := Edge.mk' (R.δ (2 : Fin 3) τ)
  let e0 : Edge (R.δ (0 : Fin 2) (R.δ (2 : Fin 3) τ)) (R.δ (0 : Fin 2) (R.δ (0 : Fin 3) τ)) :=
    Edge.mk (R.δ (0 : Fin 3) τ) h02 rfl
  let e1 : Edge (R.δ (1 : Fin 2) (R.δ (2 : Fin 3) τ)) (R.δ (0 : Fin 2) (R.δ (0 : Fin 3) τ)) :=
    Edge.mk (R.δ (1 : Fin 3) τ) h12 h01
  have hcomp : homMk e2 ≫ homMk e0 = homMk e1 :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk τ rfl rfl rfl)
  change e1.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔ e0.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
  rw [edge_mem_rTopEt_iff e1, edge_mem_rTopEt_iff e0,
    ← rTopEtaleHom_homMk_iff e1, ← rTopEtaleHom_homMk_iff e0]
  constructor
  · intro h1
    have hprod := rTopEtaleHom.comp_mem _ _ (isomorphisms_le_rTopEtaleHom _ inferInstance :
      rTopEtaleHom.{u} (inv (homMk e2))) h1
    rwa [← hcomp, IsIso.inv_hom_id_assoc] at hprod
  · intro h0
    rw [← hcomp]
    exact rTopEtaleHom.comp_mem _ _ (isomorphisms_le_rTopEtaleHom _ h2Iso) h0

/-- A 1-simplex of `RTop` belongs to `RTop^ét` if and only if any homotopic 1-simplex
(i.e. equivalent object in `Fun(Δ¹, RTop)`) belongs to `RTop^ét`. -/
theorem edge_mem_rTopEt_iff_of_areHomotopic
    {f g : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})} (h : AreHomotopic f g) :
    SSet.yonedaEquiv f ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv g ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    HigherToposTheory.quasicategory_ihom _ _
  let : (functorSimplicialSet (Δ[1] : SSet.{u + 2}) (rTop.{u} : SSet.{u + 2})).Quasicategory :=
    HigherToposTheory.quasicategory_ihom _ _
  obtain ⟨e, hsrc, htgt, heIso⟩ := (areHomotopic_iff_exists_equivalenceEdge f g).1 h
  let E : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).Edge
      (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g) :=
    Edge.mk e
      (by rwa [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv])
      (by rwa [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv])
  have hEIso : IsIso (homMk E) := by
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' e)).1 heIso
    exact (isIso_homMk_iff_nonempty_invStruct E).2 ⟨inv.ofEq rfl⟩
  let H : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2}) :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm E.edge)
  have hVertIso (i : Fin 2) :
      IsIso (homMk (E.map (PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u + 2})
        (rTop.{u} : SSet.{u + 2}) (stdSimplex.obj₀Equiv.symm i)))) :=
    (PointwiseIsomorphisms.isIso_homMk_iff E).1 hEIso (stdSimplex.obj₀Equiv.symm i)
  let m001 : (Δ[2] : SSet.{u + 2}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (0 : Fin 2))
  let m011 : (Δ[2] : SSet.{u + 2}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
  let σL : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift m011 m001
  let σU : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift m001 m011
  have hL_d2 : stdSimplex.δ (2 : Fin 3) ≫ σL ≫ H = f := by
    have h0 : stdSimplex.δ (2 : Fin 3) ≫ σL = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [σL, m011, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst]
        exact stdSimplex_δ_comp_map_eq_id (by decide)
      · simp only [σL, m001, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₀_snd]
        exact stdSimplex_δ_comp_map_eq_const (by decide)
    rw [← Category.assoc, h0]
    have hcur := LeftExtension.curry_edge_face H (1 : Fin 2)
    rw [curry_uncurry, Equiv.apply_symm_apply, E.src_eq] at hcur
    exact ((functionSpaceVertexEquiv _ _).injective hcur).symm
  have hU_d0 : stdSimplex.δ (0 : Fin 3) ≫ σU ≫ H = g := by
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ σU = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [σU, m001, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst]
        exact stdSimplex_δ_comp_map_eq_id (by decide)
      · simp only [σU, m011, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.ι₁_snd]
        exact stdSimplex_δ_comp_map_eq_const (by decide)
    rw [← Category.assoc, h1]
    have hcur := LeftExtension.curry_edge_face H (0 : Fin 2)
    rw [curry_uncurry, Equiv.apply_symm_apply, E.tgt_eq] at hcur
    exact ((functionSpaceVertexEquiv _ _).injective hcur).symm
  have hL_d0 : stdSimplex.δ (0 : Fin 3) ≫ σL ≫ H =
      SSet.yonedaEquiv.symm (E.map (PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u + 2})
        (rTop.{u} : SSet.{u + 2}) (stdSimplex.obj₀Equiv.symm 1))).edge := by
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ σL =
        IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [σL, m011, IntervalCorrespondence.intervalEdge, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        exact stdSimplex_δ_comp_map_eq_const (by decide)
      · simp only [σL, m001, IntervalCorrespondence.intervalEdge, Category.assoc,
          CartesianMonoidalCategory.lift_snd]
        exact stdSimplex_δ_comp_map_eq_id (by decide)
    rw [← Category.assoc, h1]
    simp only [H, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_eq,
      PointwiseIsomorphisms.evaluation, IntervalCorrespondence.intervalEdge,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  have hU_d2 : stdSimplex.δ (2 : Fin 3) ≫ σU ≫ H =
      SSet.yonedaEquiv.symm (E.map (PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u + 2})
        (rTop.{u} : SSet.{u + 2}) (stdSimplex.obj₀Equiv.symm 0))).edge := by
    have h0 : stdSimplex.δ (2 : Fin 3) ≫ σU =
        IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [σU, m001, IntervalCorrespondence.intervalEdge, Category.assoc,
          CartesianMonoidalCategory.lift_fst]
        exact stdSimplex_δ_comp_map_eq_const (by decide)
      · simp only [σU, m011, IntervalCorrespondence.intervalEdge, Category.assoc,
          CartesianMonoidalCategory.lift_snd]
        exact stdSimplex_δ_comp_map_eq_id (by decide)
    rw [← Category.assoc, h0]
    simp only [H, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_eq,
      PointwiseIsomorphisms.evaluation, IntervalCorrespondence.intervalEdge,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ σL ≫ H = stdSimplex.δ (1 : Fin 3) ≫ σU ≫ H := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [σL, σU, m011, m001, Category.assoc, CartesianMonoidalCategory.lift_fst]
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; decide
    · simp only [σL, σU, m011, m001, Category.assoc, CartesianMonoidalCategory.lift_snd]
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; decide
  let eL := SSet.yonedaEquiv (σL ≫ H)
  let eU := SSet.yonedaEquiv (σU ≫ H)
  have hd (σ : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) (i : Fin 3) :
      (rTop.{u} : SSet.{u + 2}).δ i (SSet.yonedaEquiv σ) =
        SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have hL0Iso : IsIso (homMk (Edge.mk' ((rTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) eL))) := by
    have h0 : (rTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) eL =
        (E.map (PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u + 2})
          (rTop.{u} : SSet.{u + 2}) (stdSimplex.obj₀Equiv.symm 1))).edge :=
      (hd _ 0).trans ((congrArg SSet.yonedaEquiv hL_d0).trans (Equiv.apply_symm_apply _ _))
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 (hVertIso 1)
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq h0.symm⟩
  have hU2Iso : IsIso (homMk (Edge.mk' ((rTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) eU))) := by
    have h2 : (rTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) eU =
        (E.map (PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u + 2})
          (rTop.{u} : SSet.{u + 2}) (stdSimplex.obj₀Equiv.symm 0))).edge :=
      (hd _ 2).trans ((congrArg SSet.yonedaEquiv hU_d2).trans (Equiv.apply_symm_apply _ _))
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 (hVertIso 0)
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq h2.symm⟩
  have h1 := rTop_triangle_edge_mem_iff_right eL hL0Iso
  have h2 := rTop_triangle_edge_mem_iff_left eU hU2Iso
  rw [hd _ 2, hL_d2, hd _ 1] at h1
  rw [hd _ 0, hU_d0, hd _ 1, ← hDiag] at h2
  exact h1.symm.trans h2

private theorem positiveIndex_hom_cases {a b : PositiveIndex.{u + 2}} (f : a ⟶ b) :
    (∃ h : a = b, f = eqToHom h) ∨
      (∃ (ha : a = one) (hb : b = zero) (e : Fin 2),
        f = eqToHom ha ≫ AugmentedParallelPair.endpoint e ≫ eqToHom hb.symm) := by
  rcases positiveIndex_cases a with rfl | rfl <;> rcases positiveIndex_cases b with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    exact (SimplexCategory.hom_zero_zero _).trans (SimplexCategory.hom_zero_zero _).symm
  · exact (zero_to_one_false f).elim
  · right
    refine ⟨rfl, rfl, (WithInitial.down f.hom.unop.down.val).toOrderHom 0, ?_⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    apply Subtype.ext
    apply SimplexCategory.Hom.ext_zero_left
    rfl
  · exact Or.inl ⟨rfl, one_to_one_eq_id f⟩

/-- A parallel-pair diagram `N(I) ⟶ RTop` factors through `RTop^ét` if and only if both
endpoint edges `Y ⇉ X₀` lie in `RTop^ét`. -/
theorem range_positive_le_rTopEt_iff
    (D : nerve PositiveIndex.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})) :
    Subcomplex.range D ≤ rTopEt.{u} ↔
      ∀ e : Fin 2, D.app (op ⦋1⦌) (ComposableArrows.mk₁ (AugmentedParallelPair.endpoint e)) ∈
        rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have hS : IsVertexEdgeDetermined rTopEt.{u} :=
    isVertexEdgeDetermined_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h
  constructor
  · intro h e
    exact h _ ⟨ComposableArrows.mk₁ (AugmentedParallelPair.endpoint e), rfl⟩
  · intro h
    rintro ⟨n⟩ _ ⟨σ, rfl⟩
    induction n using SimplexCategory.rec with | _ n
    refine hS _ (fun _ ↦ mem_rTopEt_vertex _) fun α ↦ ?_
    rw [← D.naturality_apply]
    obtain ⟨a, b, f, hf⟩ := ComposableArrows.mk₁_surjective ((nerve PositiveIndex.{u + 2}).map α.op σ)
    rw [hf]
    rcases positiveIndex_hom_cases f with ⟨rfl, rfl⟩ | ⟨rfl, rfl, e, rfl⟩
    · simp only [eqToHom_refl]
      let eId : (nerve PositiveIndex.{u + 2}).Edge (nerveVertex a) (nerveVertex a) :=
        Edge.mk (ComposableArrows.mk₁ (𝟙 a)) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
      have heId : eId = Edge.id (nerveVertex a) := by
        apply Edge.ext
        apply ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
        intro i hi
        change i < 1 at hi
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        rcases positiveIndex_cases a with rfl | rfl
        · apply InducedCategory.hom_ext
          apply Quiver.Hom.unop_inj
          apply ULift.ext
          apply Subtype.ext
          exact (SimplexCategory.hom_zero_zero _).trans (SimplexCategory.hom_zero_zero _).symm
        · exact (one_to_one_eq_id _).trans (one_to_one_eq_id _).symm
      have hIso : IsIso (homMk (eId.map D)) := by
        rw [heId]
        change IsIso ((mapHomotopyCategory D).map (homMk (Edge.id (nerveVertex a))))
        rw [HomotopyCategory.homMk_id]
        infer_instance
      exact edge_mem_rTopEt_of_isIso (eId.map D)
    · simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h e

/-! ### 3. Étale factorization of left Kan extensions with finite-coproduct commas -/

section EtaleLeftKanCore

open CoveringSievePlus (canonicalComma canonicalCommaToOriginal canonicalCommaToOriginal_projection
  canonicalCommaToOriginal_categoricalEquivalence comparisonIntervalMap)

/-- A vertex `b` of `B` has a `u`-small discrete cofinal comma family for `δ : A ⟶ B`
with `RTop^ét`-valued base edges. -/
private structure EtaleDiscreteCommaData {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    (δ : A ⟶ B) (D : A ⟶ (rTop.{u} : SSet.{u + 2})) (b : B _⦋0⦌) where
  Index : Type (u + 2)
  small : Small.{u} Index
  family : nerve (Discrete Index) ⟶ relativeLink δ (SSet.const b : Δ[0] ⟶ B)
  cofinal : IsCofinal family
  reaches : ∀ x : (relativeLink δ (SSet.const b : Δ[0] ⟶ B)) _⦋0⦌,
    ∃ a : Index, Nonempty (HomotopyCategory.mk x ⟶
      HomotopyCategory.mk (family.app (op ⦋0⦌) (discreteVertex a)))
  baseEtale : ∀ σ : (relativeLink δ (SSet.const b : Δ[0] ⟶ B)) _⦋1⦌,
    (linkProjection δ (SSet.const b) ≫ D).app (op ⦋1⦌) σ ∈ rTopEt.{u}.obj (op ⦋1⦌)

private theorem nonempty_iso_of_areHomotopic_const {X : SSet.{u + 2}} [X.Quasicategory]
    {x y : X _⦋0⦌} (h : AreHomotopic (SSet.const x : Δ[0] ⟶ X) (SSet.const y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : ((ihom (Δ[0] : SSet.{u + 2})).obj X).Quasicategory :=
    HigherToposTheory.quasicategory_ihom _ _
  obtain ⟨eIso⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  let evPt := PointwiseIsomorphisms.evaluation (Δ[0] : SSet.{u + 2}) X (stdSimplex.obj₀Equiv.symm 0)
  have hEvVal (z : X _⦋0⦌) :
      evPt.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (SSet.const z)) = z := by
    let p : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[0] : SSet.{u + 2})).obj X :=
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (SSet.const z))
    have hcomp : p ≫ evPt = SSet.const z := by
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[0]) =
          𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.hom_ext _ _
      have hl : CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 2})) p =
          CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 2})) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
            ((Δ[0] : SSet.{u + 2}) ◁ p) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have hUncurry : uncurry p =
          CartesianMonoidalCategory.fst (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫
            SSet.const z := by
        dsimp only [p]
        rw [functionSpaceVertexEquiv_eq_yoneda_curry_fst, Equiv.symm_apply_apply, uncurry_curry]
      change p ≫ CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev (Δ[0] : SSet.{u + 2})).app X = _
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
        hconst, hl, Category.assoc, ← uncurry_eq, hUncurry,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    have hy := congrArg SSet.yonedaEquiv hcomp
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at hy
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hEvVal x).symm) ≪≫
    (mapHomotopyCategory evPt).mapIso eIso ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hEvVal y))⟩

private theorem colimitConeLeg_restrict_eq {A B C : SSet.{u + 2}}
    (ι : A ⟶ B) (q : simplicialJoin B (Δ[0] : SSet.{u + 2}) ⟶ C) (a : A _⦋0⦌) :
    (colimitConeLeg (simplicialJoinBifunctor.map (ι ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q) a).edge =
      (colimitConeLeg q (ι.app (op ⦋0⦌) a)).edge := by
  rw [colimitConeLeg_edge, colimitConeLeg_edge]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp, SSet.const_comp]

private theorem colimitConeLeg_comp_eq {A B C : SSet.{u + 2}}
    (q : simplicialJoin A (Δ[0] : SSet.{u + 2}) ⟶ B) (G : B ⟶ C) (a : A _⦋0⦌) :
    (colimitConeLeg (q ≫ G) a).edge =
      G.app (op ⦋1⦌) (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const a ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q)) := by
  rw [colimitConeLeg_edge, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

private theorem colimitConeLeg_linkProbe_edge {A Q R : SSet.{u + 2}}
    (s : A ⟶ Q) (y : Q _⦋0⦌) (G : Q ⟶ R)
    (a₀ : A _⦋0⦌) (wEdge : Q.Edge (s.app (op ⦋0⦌) a₀) y)
    (vMap : (Δ[0] : SSet.{u + 2}) ⟶ relativeLink s (SSet.const y : Δ[0] ⟶ Q))
    (hv : simplicialJoinBifunctor.map (vMap ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        linkEvaluation s (SSet.const y : Δ[0] ⟶ Q) =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm wEdge.edge) :
    (colimitConeLeg (linkEvaluation s (SSet.const y : Δ[0] ⟶ Q) ≫ G)
        (SSet.yonedaEquiv vMap)).edge = (wEdge.map G).edge := by
  rw [colimitConeLeg_edge, const_eq vMap, ← Category.assoc _ (linkEvaluation _ _),
    hv, ← Category.assoc, Iso.inv_hom_id_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem homMk_comp_of_edge_eq {X : SSet.{u + 2}} [X.Quasicategory]
    {x y z x' y' z' : X _⦋0⦌}
    {e1 : X.Edge x y} {e2 : X.Edge y z} {e3 : X.Edge x z}
    {e1' : X.Edge x' y'} {e2' : X.Edge y' z'} {e3' : X.Edge x' z'}
    (h1 : e1.edge = e1'.edge) (h2 : e2.edge = e2'.edge) (h3 : e3.edge = e3'.edge)
    (hComp : Edge.CompStruct e1' e2' e3') :
    homMk e1 ≫ homMk e2 = homMk e3 :=
  HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk hComp.simplex (hComp.d₂.trans h1.symm)
      (hComp.d₀.trans h2.symm) (hComp.d₁.trans h3.symm))

set_option backward.isDefEq.respectTransparency false in
/-- From `EtaleDiscreteCommaData δ D b` and a colimit cone on `canonicalComma δ b`,
build a cofinal discrete family yielding a coproduct diagram in `RTop` and show that
every cone leg at any vertex `v` of `canonicalComma δ b` lies in `RTop^ét`. -/
private theorem discreteComma_coproduct_and_legs
    {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    {δ : A ⟶ B} {D : A ⟶ (rTop.{u} : SSet.{u + 2})}
    (G : (comparisonFactor δ).Z ⟶ (rTop.{u} : SSet.{u + 2}))
    (hsG : HigherToposTheory.s δ ≫ G = D)
    (b : B _⦋0⦌) (db : EtaleDiscreteCommaData δ D b)
    (hCone : IsColimitDiagram (linkEvaluation (HigherToposTheory.s δ)
      (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : Δ[0] ⟶ _) ≫ G)) :
    ∃ (ι : nerve (Discrete db.Index) ⟶ canonicalComma δ b),
      let q := linkEvaluation (HigherToposTheory.s δ)
        (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : Δ[0] ⟶ _) ≫ G
      let qC := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q
      IsCoproductDiagram qC ∧
      ∀ v : (canonicalComma δ b) _⦋0⦌,
        (colimitConeLeg q v).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : Small.{u} db.Index := db.small
  let : (canonicalComma δ b).Quasicategory := quasicategory_relativeLink _ _
  let : (relativeLink δ (SSet.const b : Δ[0] ⟶ B)).Quasicategory := quasicategory_relativeLink _ _
  let m := canonicalCommaToOriginal δ b
  have hm : categoricalEquivalences m := canonicalCommaToOriginal_categoricalEquivalence δ b
  obtain ⟨mInv, hm₁, hm₂⟩ := (categoricalEquivalences_iff_exists_inverse m).1 hm
  have hmInvCat : categoricalEquivalences mInv :=
    (categoricalEquivalences_iff_exists_inverse mInv).2 ⟨m, hm₂, hm₁⟩
  let ι : nerve (Discrete db.Index) ⟶ canonicalComma δ b := db.family ≫ mInv
  have hιCof : IsCofinal ι :=
    db.cofinal.comp (isCofinal_of_categoricalEquivalence mInv hmInvCat)
  let q := linkEvaluation (HigherToposTheory.s δ)
    (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : Δ[0] ⟶ _) ≫ G
  let qC : simplicialJoin (nerve (Discrete db.Index)) (Δ[0] : SSet.{u + 2}) ⟶
      (rTop.{u} : SSet.{u + 2}) :=
    simplicialJoinBifunctor.map (ι ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q
  have hqC : IsCoproductDiagram qC := isColimitDiagram_restrict_left hιCof hCone
  refine ⟨ι, hqC, fun v ↦ ?_⟩
  obtain ⟨a, ⟨f⟩⟩ := db.reaches (m.app (op ⦋0⦌) v)
  have hEqv : (mapHomotopyCategory m).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences m hm).isEquivalence_mapHomotopyCategory
  have hm₂Hom : AreHomotopic (mInv ≫ m) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hm₂
  have hEval' : AreHomotopic
      (SSet.const (m.app (op ⦋0⦌) (ι.app (op ⦋0⦌) (discreteVertex a))) : Δ[0] ⟶ _)
      (SSet.const (db.family.app (op ⦋0⦌) (discreteVertex a))) := by
    have hEval := (hm₂Hom.comp_left db.family).comp_left
      (SSet.const (discreteVertex a) : Δ[0] ⟶ _)
    rw [Category.comp_id] at hEval
    have hL : (SSet.const (discreteVertex a) : Δ[0] ⟶ _) ≫ db.family ≫ mInv ≫ m =
        SSet.const (m.app (op ⦋0⦌) (ι.app (op ⦋0⦌) (discreteVertex a))) := by
      simp only [ι, ← Category.assoc, SSet.const_comp]
      rfl
    have hR : (SSet.const (discreteVertex a) : Δ[0] ⟶ _) ≫ db.family =
        SSet.const (db.family.app (op ⦋0⦌) (discreteVertex a)) := SSet.const_comp _ _
    rwa [hL, hR] at hEval
  obtain ⟨hIso⟩ := nonempty_iso_of_areHomotopic_const hEval'
  let gHom : (mapHomotopyCategory m).obj (HomotopyCategory.mk v) ⟶
      (mapHomotopyCategory m).obj (HomotopyCategory.mk (ι.app (op ⦋0⦌) (discreteVertex a))) :=
    f ≫ hIso.inv
  obtain ⟨γ, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    ((mapHomotopyCategory m).preimage gHom)
  have hTri : homMk (γ.map (colimitConeDiagram q)) ≫
      homMk (colimitConeLeg q (ι.app (op ⦋0⦌) (discreteVertex a))) =
      homMk (colimitConeLeg q v) :=
    homMk_map_comp_homMk_colimitConeLeg q γ
  have hFac1 : (γ.map (colimitConeDiagram q)).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
    have hDiag : colimitConeDiagram q =
        m ≫ linkProjection δ (SSet.const b) ≫ D := by
      change simplicialJoinInl _ _ ≫ linkEvaluation (HigherToposTheory.s δ) _ ≫ G = _
      rw [← Category.assoc, linkEvaluation_inl, Category.assoc, hsG,
        ← canonicalCommaToOriginal_projection, Category.assoc]
    change (colimitConeDiagram q).app (op ⦋1⦌) γ.edge ∈ _
    rw [hDiag]
    exact db.baseEtale (m.app (op ⦋1⦌) γ.edge)
  have hLegEq : (colimitConeLeg q (ι.app (op ⦋0⦌) (discreteVertex a))).edge =
      (colimitConeLeg qC (discreteVertex a)).edge :=
    (colimitConeLeg_restrict_eq ι q (discreteVertex a)).symm
  have hFac2 : (colimitConeLeg q (ι.app (op ⦋0⦌) (discreteVertex a))).edge ∈
      rTopEt.{u}.obj (op ⦋1⦌) := by
    rw [hLegEq]
    exact hqC.leg_mem_rTopEt a
  change (colimitConeLeg q v).edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
  rw [edge_mem_rTopEt_iff, ← rTopEtaleHom_homMk_iff, ← hTri]
  rw [edge_mem_rTopEt_iff, ← rTopEtaleHom_homMk_iff] at hFac1 hFac2
  exact rTopEtaleHom.comp_mem _ _ hFac1 hFac2

set_option backward.isDefEq.respectTransparency false in
/-- Core étale-detection lemma: given a left Kan extension `e : LeftExtension δ D` in `RTop`
and an edge `eB : Edge b₁ b₂` in `B` whose source and target both admit `EtaleDiscreteCommaData`,
the image edge `eB.map e.target` lies in `RTop^ét`. -/
private theorem edge_mem_rTopEt_of_isLeftKan_of_discreteComma
    {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    {δ : A ⟶ B} {D : A ⟶ (rTop.{u} : SSet.{u + 2})}
    (e : LeftExtension δ D) (he : e.IsLeftKan)
    {b₁ b₂ : B _⦋0⦌} (eB : B.Edge b₁ b₂)
    (d₁ : EtaleDiscreteCommaData δ D b₁) (d₂ : EtaleDiscreteCommaData δ D b₂) :
    (eB.map e.target).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : Mono (HigherToposTheory.j δ) := (comparisonFactor δ).hi
  have hj : categoricalEquivalences (HigherToposTheory.j δ) :=
    categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalence_of_rlp_monomorphisms (comparisonFactor δ).hp)
      ((comparisonFactor δ).fac.symm ▸ categoricalEquivalences_cylinderComparison δ)
  obtain ⟨G, hG, hKan⟩ := he.exists_factorization_diagram
    (comparisonIntervalMap δ) (HigherToposTheory.j δ) hj (j_over δ)
  have hsG : HigherToposTheory.s δ ≫ G = D := by
    change (LeftExtensionCylinder.sourceIn δ ≫ HigherToposTheory.j δ) ≫ G = D
    rw [Category.assoc, hG, e.sourceIn_toCylinder]
  have htG : HigherToposTheory.t δ ≫ G = e.target := by
    change (LeftExtensionCylinder.targetIn δ ≫ HigherToposTheory.j δ) ≫ G = e.target
    rw [Category.assoc, hG, e.targetIn_toCylinder]
  let : (Δ[0] : SSet.{u + 2}).Quasicategory := quasicategory_stdSimplex 0
  let : (Δ[1] : SSet.{u + 2}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (comparisonIntervalMap δ) :=
    (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u + 2} 1)
      (comparisonIntervalMap δ)).2 inferInstance
  let : (LeftKanExtension.zeroFiber (comparisonIntervalMap δ)).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd (comparisonIntervalMap δ) LeftKanExtension.zeroEndpoint)
  have hConeColim (b : B _⦋0⦌) :
      IsColimitDiagram (linkEvaluation (HigherToposTheory.s δ)
        (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : Δ[0] ⟶ _) ≫ G) := by
    let y := (HigherToposTheory.t δ).app (op ⦋0⦌) b
    have h₁ : HigherToposTheory.s δ ≫ 𝟙 ((comparisonFactor δ).Z) =
        sourceZero δ ≫ LeftKanExtension.zeroFiberInclusion (comparisonIntervalMap δ) := by
      rw [Category.comp_id, sourceZero_inclusion]
    have h₂ : (SSet.const y : Δ[0] ⟶ _) ≫ 𝟙 _ = SSet.yonedaEquiv.symm y := by
      rw [Category.comp_id, SSet.yonedaEquiv_symm_zero]
    let m := linkPostcomp h₁ h₂
    let : (relativeLink (LeftKanExtension.zeroFiberInclusion (comparisonIntervalMap δ))
        (SSet.yonedaEquiv.symm y)).Quasicategory := quasicategory_relativeLink _ _
    have hm : IsCofinal m := isCofinal_of_categoricalEquivalence m
      (categoricalEquivalences_linkPostcomp h₁ h₂ (categoricalEquivalences_sourceZero δ)
        (categoricalEquivalences.id_mem _))
    have hc := isColimitDiagram_restrict_left hm (hKan y)
    rwa [LeftKanExtension.zeroFiberCone, ← Category.assoc, linkPostcomp_evaluation,
      Category.comp_id] at hc
  obtain ⟨ι₁, hqC₁, -⟩ := discreteComma_coproduct_and_legs G hsG b₁ d₁ (hConeColim b₁)
  obtain ⟨-, -, hLegs₂⟩ := discreteComma_coproduct_and_legs G hsG b₂ d₂ (hConeColim b₂)
  let y₁ := (HigherToposTheory.t δ).app (op ⦋0⦌) b₁
  let y₂ := (HigherToposTheory.t δ).app (op ⦋0⦌) b₂
  let q₁ := linkEvaluation (HigherToposTheory.s δ) (SSet.const y₁ : Δ[0] ⟶ _) ≫ G
  let q₂ := linkEvaluation (HigherToposTheory.s δ) (SSet.const y₂ : Δ[0] ⟶ _) ≫ G
  let qC₁ : simplicialJoin (nerve (Discrete d₁.Index)) (Δ[0] : SSet.{u + 2}) ⟶
      (rTop.{u} : SSet.{u + 2}) :=
    simplicialJoinBifunctor.map (ι₁ ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q₁
  let : Small.{u} d₁.Index := d₁.small
  have hApex₁ : colimitConeApex qC₁ = e.target.app (op ⦋0⦌) b₁ := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (ι₁ ×ₘ 𝟙 _) ≫
      linkEvaluation (HigherToposTheory.s δ) (SSet.const y₁) ≫ G) = _
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.id_comp, ← Category.assoc (simplicialJoinInr _ _), linkEvaluation_inr,
      SSet.const_comp, SSet.yonedaEquiv_const]
    change G.app (op ⦋0⦌) ((HigherToposTheory.t δ).app (op ⦋0⦌) b₁) = _
    rw [← NatTrans.comp_app_apply, htG]
  let E_trans : Edge (colimitConeApex qC₁) (e.target.app (op ⦋0⦌) b₂) :=
    Edge.mk (eB.map e.target).edge (by rw [Edge.src_eq, hApex₁]) (Edge.tgt_eq _)
  change E_trans.edge ∈ rTopEt.{u}.obj (op ⦋1⦌)
  refine hqC₁.mem_rTopEt_of_forall_comp E_trans fun a ↦ ?_
  let v₁ : (canonicalComma δ b₁) _⦋0⦌ := ι₁.app (op ⦋0⦌) (discreteVertex a)
  let a₀ : A _⦋0⦌ := (linkProjection (HigherToposTheory.s δ)
    (SSet.const y₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) v₁
  let uMap : (Δ[1] : SSet.{u + 2}) ⟶ (comparisonFactor δ).Z :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const v₁ ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        linkEvaluation (HigherToposTheory.s δ) (SSet.const y₁ : Δ[0] ⟶ _)
  have hInl00 : stdSimplex.δ (1 : Fin 2) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
    congrArg stdSimplex.map (by decide)
  have hInr00 : stdSimplex.δ (0 : Fin 2) =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
    congrArg stdSimplex.map (by decide)
  have huSrc : ((comparisonFactor δ).Z).δ (1 : Fin 2) (SSet.yonedaEquiv uMap) =
      (HigherToposTheory.s δ).app (op ⦋0⦌) a₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact hInl00
    rw [← Category.assoc, ← Category.assoc, hδ1,
      simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl,
      ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  have huTgt : ((comparisonFactor δ).Z).δ (0 : Fin 2) (SSet.yonedaEquiv uMap) = y₁ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact hInr00
    rw [← Category.assoc, ← Category.assoc, hδ0,
      simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr,
      SSet.yonedaEquiv_const]
  let uEdge : ((comparisonFactor δ).Z).Edge ((HigherToposTheory.s δ).app (op ⦋0⦌) a₀) y₁ :=
    Edge.mk (SSet.yonedaEquiv uMap) huSrc huTgt
  obtain ⟨⟨wTr, hCompTr⟩⟩ :=
    Truncated.Quasicategory₂.fill21 uEdge.toTruncated (eB.map (HigherToposTheory.t δ)).toTruncated
  let wEdge := Edge.ofTruncated wTr
  let hComp := Edge.CompStruct.ofTruncated hCompTr
  let v₂Map : (Δ[0] : SSet.{u + 2}) ⟶ canonicalComma δ b₂ :=
    linkProbe (SSet.const a₀) ((simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm wEdge.edge)
      (by
        rw [← Category.assoc, simplicialJoinStdIso_inl, ← hInl00,
          wEdge.δ_one_yonedaEquiv_symm, SSet.const_comp, SSet.yonedaEquiv_symm_zero])
      (by
        rw [← Category.assoc, simplicialJoinStdIso_inr, ← hInr00,
          wEdge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  let v₂ : (canonicalComma δ b₂) _⦋0⦌ := SSet.yonedaEquiv v₂Map
  have hLeg₁Eq : (colimitConeLeg qC₁ (discreteVertex a)).edge = (uEdge.map G).edge :=
    (colimitConeLeg_restrict_eq ι₁ q₁ (discreteVertex a)).trans
      (colimitConeLeg_comp_eq (linkEvaluation (HigherToposTheory.s δ) (SSet.const y₁ : Δ[0] ⟶ _)) G v₁)
  have hLeg₂Eq : (colimitConeLeg q₂ v₂).edge = (wEdge.map G).edge :=
    colimitConeLeg_linkProbe_edge (HigherToposTheory.s δ) y₂ G a₀ wEdge v₂Map
      (linkProbe_evaluation _ _ _ _)
  have hTransEq : E_trans.edge = ((eB.map (HigherToposTheory.t δ)).map G).edge := by
    change e.target.app (op ⦋1⦌) eB.edge = G.app (op ⦋1⦌) ((HigherToposTheory.t δ).app (op ⦋1⦌) eB.edge)
    rw [← NatTrans.comp_app_apply, htG]
  let g : Edge ((colimitConeDiagram qC₁).app (op ⦋0⦌) (discreteVertex a))
      (e.target.app (op ⦋0⦌) b₂) :=
    Edge.mk (colimitConeLeg q₂ v₂).edge
      (by rw [hLeg₂Eq, Edge.src_eq, ← (uEdge.map G).src_eq, ← hLeg₁Eq, Edge.src_eq])
      (by rw [hLeg₂Eq, Edge.tgt_eq, ← ((eB.map (HigherToposTheory.t δ)).map G).tgt_eq,
          ← hTransEq, Edge.tgt_eq])
  refine ⟨g, homMk_comp_of_edge_eq hLeg₁Eq hTransEq hLeg₂Eq (hComp.map G), hLegs₂ v₂⟩

end EtaleLeftKanCore

/-! ### 4. Étale factorization for the two-endpoint inclusion `N(I) ⟶ N(Δ)ᵒᵖ` -/

private theorem small_ulift_option_fin (n : ℕ) :
    Small.{u} (ULift.{u + 2} (Option (Fin n))) :=
  ⟨ULift.{u, 0} (Option (Fin n)), ⟨Equiv.ulift.trans Equiv.ulift.symm⟩⟩

private theorem quasicategory_simplexCategoryNerve :
    (simplexCategoryNerve.{u + 2}).Quasicategory :=
  inferInstanceAs (nerve (AsSmall.{u + 2} SimplexCategory)).Quasicategory

private theorem quasicategory_simplexCategoryNerveOp :
    (simplexCategoryNerve.{u + 2}).op.Quasicategory :=
  @quasicategory_op _ quasicategory_simplexCategoryNerve

private theorem categoricalEquivalences_endpointLinkToPositiveIndex (n : ℕ) :
    categoricalEquivalences (endpointLinkToPositiveIndex.{u + 2} n) := by
  let : (nerve (AsSmall.{u + 2} SimplexCategory)).op.Quasicategory := quasicategory_op
  exact categoricalEquivalences_linkPostcomp positiveIndex_square (endpointPoint_nerveOpIso n)
    (MorphismProperty.id_mem _ _) (SSet.categoricalEquivalences.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private def positiveIndexCommaData
    (D : nerve PositiveIndex.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2}))
    (hD : Subcomplex.range D ≤ rTopEt.{u}) (n : ℕ) :
    @EtaleDiscreteCommaData _ _ _ quasicategory_simplexCategoryNerveOp
      positiveIndexMap.{u + 2} D (SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n)) := by
  letI : (simplexCategoryNerve.{u + 2}).op.Quasicategory := quasicategory_simplexCategoryNerveOp
  letI : (relativeLink positiveIndexMap.{u + 2}
      (SSet.const (SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n)) :
        (Δ[0] : SSet.{u + 2}) ⟶ _)).Quasicategory :=
    @quasicategory_relativeLink _ _ _ _ quasicategory_simplexCategoryNerveOp _ _
  have eqP : positiveIndexPoint.{u + 2} n =
      SSet.const (SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n)) :=
    (const_eq (positiveIndexPoint.{u + 2} n)).symm
  have hCatPost : categoricalEquivalences (endpointLinkToPositiveIndex.{u + 2} n) :=
    categoricalEquivalences_endpointLinkToPositiveIndex n
  let φ : nerve (EndpointComma.{u + 2} n) ⟶
      relativeLink positiveIndexMap (SSet.const (SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n))) :=
    endpointCommaToLink n ≫ endpointLinkToPositiveIndex n ≫
      eqToHom (congrArg (relativeLink positiveIndexMap) eqP)
  have hφCat : categoricalEquivalences φ :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hCatPost (categoricalEquivalences.of_isIso _))
  exact
  { Index := ULift.{u + 2} (Option (Fin n))
    small := small_ulift_option_fin n
    family := nerveMap (commaFamily n) ≫ φ
    cofinal := (isCofinal_commaFamily n).comp (isCofinal_of_categoricalEquivalence φ hφCat)
    reaches := by
      intro x
      have hEqv : (mapHomotopyCategory φ).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences φ hφCat).isEquivalence_mapHomotopyCategory
      obtain ⟨x₀, ⟨hx₀⟩⟩ := hEqv.essSurj.mem_essImage (HomotopyCategory.mk x)
      obtain ⟨c, rfl⟩ : ∃ c : EndpointComma.{u + 2} n,
          HomotopyCategory.mk (nerveVertex c) = x₀ := by
        induction x₀ using HomotopyCategory.rec with | mk v =>
        exact ⟨nerveEquiv v, congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _)⟩
      obtain ⟨⟨a⟩, ⟨f⟩, -⟩ := unique_commaFamily_target c
      let eF : (nerve (EndpointComma.{u + 2} n)).Edge (nerveVertex c)
          (nerveVertex ((commaFamily n).obj (Discrete.mk a))) :=
        Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
      refine ⟨a, ⟨hx₀.inv ≫ (mapHomotopyCategory φ).map (homMk eF) ≫ eqToHom ?_⟩⟩
      rw [mapHomotopyCategory_obj_mk]
      apply congrArg HomotopyCategory.mk
      rw [NatTrans.comp_app_apply]
      exact congrArg (φ.app (op ⦋0⦌)) (nerveMap_app_mk₀ (commaFamily n) (Discrete.mk a)).symm
    baseEtale := fun σ ↦ hD _ ⟨_, rfl⟩ }

/-- **Étale factorization of the two-endpoint left Kan extension (HTT Theorem 6.3.5.13,
partial).** Any left Kan extension in `RTop` of an étale parallel pair `Y ⇉ X₀` along the
two-endpoint inclusion `N(I) ⟶ N(Δ)ᵒᵖ` produces a simplicial object factoring through
`RTop^ét`.

Adapted from `@Yonoha`'s sketch at
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8026095644. -/
theorem range_le_rTopEt_of_isLeftKan_positiveIndexMap
    {D : nerve PositiveIndex.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hD : Subcomplex.range D ≤ rTopEt.{u})
    (e : LeftExtension positiveIndexMap.{u + 2} D) (he : e.IsLeftKan) :
    Subcomplex.range e.target ≤ rTopEt.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : (nerve PositiveIndex.{u + 2}).Quasicategory := inferInstance
  let : (simplexCategoryNerve.{u + 2}).Quasicategory := quasicategory_simplexCategoryNerve
  let : (simplexCategoryNerve.{u + 2}).op.Quasicategory := quasicategory_simplexCategoryNerveOp
  have hS : IsVertexEdgeDetermined rTopEt.{u} :=
    isVertexEdgeDetermined_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h
  rintro ⟨k⟩ _ ⟨σ, rfl⟩
  induction k using SimplexCategory.rec with | _ k
  refine hS _ (fun _ ↦ mem_rTopEt_vertex _) fun α ↦ ?_
  rw [← e.target.naturality_apply]
  let e1 := ((simplexCategoryNerve.{u + 2}).op).map α.op σ
  let v₁ := ((simplexCategoryNerve.{u + 2}).op).δ (1 : Fin 2) e1
  let v₀ := ((simplexCategoryNerve.{u + 2}).op).δ (0 : Fin 2) e1
  have hvEq (v : (simplexCategoryNerve.{u + 2}).op _⦋0⦌) :
      ∃ n : ℕ, v = SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n) := by
    let a : AsSmall.{u + 2} SimplexCategory := nerveEquiv (SSet.opObjEquiv v)
    refine ⟨(AsSmall.down.obj a).len, ?_⟩
    rw [positiveIndexPoint, Equiv.apply_symm_apply]
    apply SSet.opObjEquiv.injective
    have ha : AsSmall.up.obj ⦋(AsSmall.down.obj a).len⦌ = a := by
      cases a with | up d =>
      induction d using SimplexCategory.rec with | _ n => rfl
    change SSet.opObjEquiv v = SSet.opObjEquiv
      (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋(AsSmall.down.obj a).len⦌)))
    rw [Equiv.apply_symm_apply, ha]
    exact (Equiv.symm_apply_apply nerveEquiv _).symm
  obtain ⟨n₁, hn₁⟩ := hvEq v₁
  obtain ⟨n₀, hn₀⟩ := hvEq v₀
  let e1' : ((simplexCategoryNerve.{u + 2}).op).Edge
      (SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n₁))
      (SSet.yonedaEquiv (positiveIndexPoint.{u + 2} n₀)) :=
    Edge.mk e1 hn₁ hn₀
  exact edge_mem_rTopEt_of_isLeftKan_of_discreteComma e he e1'
    (positiveIndexCommaData D hD n₁) (positiveIndexCommaData D hD n₀)

/-- Unconditional existence of a left Kan extension in `RTop` of an étale parallel pair
along `N(I) ⟶ N(Δ)ᵒᵖ`, with its extended simplicial object lifted to `RTop^ét`. -/
theorem exists_leftKanExtension_positiveIndexMap_rTopEt
    (D : nerve PositiveIndex.{u + 2} ⟶ (rTopEt.{u} : SSet.{u + 2})) :
    ∃ (e : LeftExtension positiveIndexMap.{u + 2} (D ≫ rTopEt.{u}.ι))
      (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})),
      e.IsLeftKan ∧ X ≫ rTopEt.{u}.ι = e.target := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have hConePos : LeanFormalizations.Quasicategories.IsKappaSmall
      (simplicialRightCone (nerve PositiveIndex.{u + 2})) (Cardinal.aleph.{u + 2} 1) :=
    countablySmall_index.of_mono coequalizerConeIndexIso.hom
  let : IsIso simplicialObjectAugmentationIso.{u + 2}.hom :=
    simplicialObjectAugmentationIso.isIso_hom
  have hConeOrd : LeanFormalizations.Quasicategories.IsKappaSmall
      (simplicialRightCone ((simplexCategoryNerve.{u + 2}).op)) (Cardinal.aleph.{u + 2} 1) :=
    @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _
      countablySmall_augmentedIndex simplicialObjectAugmentationIso.hom
        (show Mono simplicialObjectAugmentationIso.{u + 2}.hom from inferInstance)
  have hPos : LeanFormalizations.Quasicategories.IsKappaSmall
      (nerve PositiveIndex.{u + 2}) (Cardinal.aleph.{u + 2} 1) :=
    @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _ hConePos
      (simplicialJoinInl _ (Δ[0] : SSet.{u + 2}))
      (LeanFormalizations.Quasicategories.mono_inl _ _)
  have hOrd : LeanFormalizations.Quasicategories.IsKappaSmall
      ((simplexCategoryNerve.{u + 2}).op) (Cardinal.aleph.{u + 2} 1) :=
    @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _ hConeOrd
      (simplicialJoinInl _ (Δ[0] : SSet.{u + 2}))
      (LeanFormalizations.Quasicategories.mono_inl _ _)
  let : FunctorToTypes.Small.{u} (nerve PositiveIndex.{u + 2}) := fun n ↦
    let : Small.{0} ((nerve PositiveIndex.{u + 2}).obj n) := degreewiseSmall_of_countablySmall hPos n
    small_of_smallZero
  let : FunctorToTypes.Small.{u} ((simplexCategoryNerve.{u + 2}).op) := fun n ↦
    let : Small.{0} (((simplexCategoryNerve.{u + 2}).op).obj n) :=
      degreewiseSmall_of_countablySmall hOrd n
    small_of_smallZero
  obtain ⟨L, -, hL⟩ := SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint
    positiveIndexMap.{u + 2} admitsSmallColimits_rTop.{u}
  obtain ⟨H, hSrc, -, hKan⟩ := hL (D ≫ rTopEt.{u}.ι)
  let e : LeftExtension positiveIndexMap.{u + 2} (D ≫ rTopEt.{u}.ι) :=
    LeftExtension.ofCylinder H hSrc
  have he : e.IsLeftKan := by
    change IsLeftKanExtensionAlong e.toCylinder
    have hCyl : e.toCylinder = H := by
      change (LeftExtension.cylinderEquiv (LeftExtension.cylinderEquiv.symm ⟨H, hSrc⟩)).val = H
      rw [Equiv.apply_symm_apply]
    rwa [hCyl]
  have hRangeD : Subcomplex.range (D ≫ rTopEt.{u}.ι) ≤ rTopEt.{u} := by
    rintro n _ ⟨x, rfl⟩
    exact (D.app n x).property
  have hRange := range_le_rTopEt_of_isLeftKan_positiveIndexMap hRangeD e he
  exact ⟨e, Subcomplex.lift e.target hRange, he, Subcomplex.lift_ι _ _⟩

/-! ### 5. Étale factorization for augmented parallel-pair extensions and `(b′) → (b″)` -/

private abbrev augOrdObj (n : ℕ) : (AsSmall.{u + 2} AugmentedSimplexCategory)ᵒᵖ :=
  op (AsSmall.up.obj (WithInitial.of ⦋n⦌))

/-- The exact object-level identification of the positive and augmented comma categories
at an ordinary degree `n`. -/
private def positiveToAugmentedCommaObj (n : ℕ) (x : EndpointComma.{u + 2} n) :
    CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n) :=
  CostructuredArrow.mk (Y := positiveInclusion.obj x.left)
    (eqToHom (Functor.congr_obj positiveToSimplex_square x.left) ≫
      raisedInclusion.map x.hom)

private def positiveToAugmentedComma (n : ℕ) :
    EndpointComma.{u + 2} n ⥤
      CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n) where
  obj := positiveToAugmentedCommaObj n
  map {X Y} f := CostructuredArrow.homMk (positiveInclusion.map f.left) (by
    change oppositeInclusion.map (positiveInclusion.map f.left) ≫
      (eqToHom _ ≫ raisedInclusion.map Y.hom) = eqToHom _ ≫ raisedInclusion.map X.hom
    rw [← Category.assoc, ← CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.congr_hom positiveToSimplex_square f.left]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp, f.w])

private def augmentedToPositiveCommaObj (n : ℕ)
    (x : CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) :
    EndpointComma.{u + 2} n :=
  match h : x.left with
  | Opposite.op ⟨.minusOne⟩ => (WithInitial.false_of_to_star (h ▸ x.hom).unop.down).elim
  | Opposite.op ⟨.degreeZero⟩ => commaZero n
  | Opposite.op ⟨.degreeOne⟩ => commaOne (WithInitial.down (h ▸ x.hom).unop.down)

private theorem positiveToAugmentedCommaObj_eq_zero (n : ℕ) :
    positiveToAugmentedCommaObj.{u} n (commaZero n) =
      CostructuredArrow.mk (S := oppositeInclusion.{u + 2}) (Y := op (AsSmall.up.obj .degreeZero))
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))).op := by
  unfold positiveToAugmentedCommaObj
  refine congrArg (CostructuredArrow.mk (S := oppositeInclusion.{u + 2})
    (Y := op (AsSmall.up.obj .degreeZero))) ?_
  change eqToHom (rfl : oppositeInclusion.obj (op (AsSmall.up.obj .degreeZero)) =
    raisedInclusion.obj (positiveToSimplex.obj zero)) ≫
    raisedInclusion.map (commaZero n).hom = _
  rw [eqToHom_refl]
  exact Category.id_comp
    (f := (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))).op)

private theorem positiveToAugmentedCommaObj_eq_one (n : ℕ) (c : ⦋n⦌ ⟶ ⦋1⦌) :
    positiveToAugmentedCommaObj.{u} n (commaOne c) =
      CostructuredArrow.mk (S := oppositeInclusion.{u + 2}) (Y := op (AsSmall.up.obj .degreeOne))
        (AsSmall.up.map (WithInitial.incl.map c)).op := by
  unfold positiveToAugmentedCommaObj
  refine congrArg (CostructuredArrow.mk (S := oppositeInclusion.{u + 2})
    (Y := op (AsSmall.up.obj .degreeOne))) ?_
  change eqToHom (rfl : oppositeInclusion.obj (op (AsSmall.up.obj .degreeOne)) =
    raisedInclusion.obj (positiveToSimplex.obj one)) ≫
    raisedInclusion.map (commaOne c).hom = _
  rw [eqToHom_refl]
  exact Category.id_comp (f := (AsSmall.up.map (WithInitial.incl.map c)).op)

private theorem augmentedComma_cases (n : ℕ)
    (x : CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) :
    x = positiveToAugmentedCommaObj.{u} n (commaZero n) ∨
      ∃ c : ⦋n⦌ ⟶ ⦋1⦌, x = positiveToAugmentedCommaObj.{u} n (commaOne c) := by
  obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, f⟩ := x
  cases a with
  | minusOne => exact (WithInitial.false_of_to_star f.unop.down).elim
  | degreeZero =>
    left
    rw [positiveToAugmentedCommaObj_eq_zero]
    have hf : f = (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))).op := by
      apply Quiver.Hom.unop_inj; apply ULift.ext
      change WithInitial.incl.map (WithInitial.down f.unop.down) = _
      exact congrArg WithInitial.incl.map (SimplexCategory.eq_const_to_zero _)
    subst hf; rfl
  | degreeOne =>
    right
    refine ⟨WithInitial.down f.unop.down, ?_⟩
    rw [positiveToAugmentedCommaObj_eq_one]
    rfl

private def augmentedToPositiveComma (n : ℕ) :
    CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n) ⥤
      EndpointComma.{u + 2} n where
  obj := augmentedToPositiveCommaObj n
  map {X Y} f := by
    have hObj (Z : CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) :
        positiveInclusion.obj (augmentedToPositiveCommaObj.{u} n Z).left = Z.left := by
      obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, g⟩ := Z
      cases a with
      | minusOne => exact (WithInitial.false_of_to_star g.unop.down).elim
      | degreeZero => rfl
      | degreeOne => rfl
    refine CostructuredArrow.homMk
      ⟨eqToHom (hObj X) ≫ f.left ≫ eqToHom (hObj Y).symm⟩ ?_
    have hw := f.w
    obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, gX⟩ := X
    obtain ⟨⟨⟨b⟩⟩, ⟨⟨⟩⟩, gY⟩ := Y
    cases a with
    | minusOne => exact (WithInitial.false_of_to_star gX.unop.down).elim
    | degreeZero =>
      cases b with
      | minusOne => exact (WithInitial.false_of_to_star gY.unop.down).elim
      | degreeZero =>
        apply Quiver.Hom.unop_inj; apply ULift.ext
        exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
      | degreeOne => exact (zero_to_one_false ⟨f.left⟩).elim
    | degreeOne =>
      cases b with
      | minusOne => exact (WithInitial.false_of_to_star gY.unop.down).elim
      | degreeZero =>
        have hEq := congrArg (fun k ↦ WithInitial.down k.unop.down) hw
        apply Quiver.Hom.unop_inj; apply ULift.ext
        change SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ _ = _
        have hYeq : WithInitial.down gY.unop.down = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 :=
          SimplexCategory.eq_const_to_zero _
        rw [← hYeq]
        exact hEq
      | degreeOne =>
        have hEq := congrArg (fun k ↦ WithInitial.down k.unop.down) hw
        apply Quiver.Hom.unop_inj; apply ULift.ext
        exact hEq
  map_id X := by
    apply CostructuredArrow.hom_ext
    apply InducedCategory.hom_ext
    obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, g⟩ := X
    cases a with
    | minusOne => exact (WithInitial.false_of_to_star g.unop.down).elim
    | degreeZero => simp [eqToHom_refl]
    | degreeOne => simp [eqToHom_refl]
  map_comp {X Y Z} f g := by
    apply CostructuredArrow.hom_ext
    apply InducedCategory.hom_ext
    obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, gX⟩ := X
    obtain ⟨⟨⟨b⟩⟩, ⟨⟨⟩⟩, gY⟩ := Y
    obtain ⟨⟨⟨c⟩⟩, ⟨⟨⟩⟩, gZ⟩ := Z
    cases a with
    | minusOne => exact (WithInitial.false_of_to_star gX.unop.down).elim
    | degreeZero | degreeOne =>
      cases b with
      | minusOne => exact (WithInitial.false_of_to_star gY.unop.down).elim
      | degreeZero | degreeOne =>
        cases c with
        | minusOne => exact (WithInitial.false_of_to_star gZ.unop.down).elim
        | degreeZero | degreeOne => simp [eqToHom_refl]

private def positiveToAugmentedCommaIso (n : ℕ) :
    Cat.of (EndpointComma.{u + 2} n) ≅
      Cat.of (CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) where
  hom := (positiveToAugmentedComma.{u} n).toCatHom
  inv := (augmentedToPositiveComma.{u} n).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change positiveToAugmentedComma n ⋙ augmentedToPositiveComma n = 𝟭 _
    have hObj (Z : EndpointComma.{u + 2} n) :
        (positiveToAugmentedComma n ⋙ augmentedToPositiveComma n).obj Z = Z := by
      rcases endpointComma_cases Z with rfl | ⟨c, rfl⟩
      · change augmentedToPositiveCommaObj n (positiveToAugmentedCommaObj n (commaZero n)) = _
        rw [positiveToAugmentedCommaObj_eq_zero]; rfl
      · change augmentedToPositiveCommaObj n (positiveToAugmentedCommaObj n (commaOne c)) = _
        rw [positiveToAugmentedCommaObj_eq_one]; rfl
    exact CategoryTheory.Functor.ext hObj fun X Y f ↦ (comma_hom_subsingleton _ _).elim _ _
  inv_hom_id := by
    apply Cat.Hom.ext
    change augmentedToPositiveComma n ⋙ positiveToAugmentedComma n = 𝟭 _
    have hObj (Z : CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) :
        (augmentedToPositiveComma n ⋙ positiveToAugmentedComma n).obj Z = Z := by
      rcases augmentedComma_cases n Z with rfl | ⟨c, rfl⟩
      · rw [positiveToAugmentedCommaObj_eq_zero]
        change positiveToAugmentedCommaObj n (commaZero n) = _
        exact positiveToAugmentedCommaObj_eq_zero n
      · rw [positiveToAugmentedCommaObj_eq_one]
        change positiveToAugmentedCommaObj n (commaOne c) = _
        exact positiveToAugmentedCommaObj_eq_one n c
    have hLeft {Z₁ Z₂ : CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)}
        (h : Z₁ = Z₂) :
        (eqToHom h).left = eqToHom (congrArg CostructuredArrow.left h) := by
      cases h; rfl
    refine CategoryTheory.Functor.ext hObj fun X Y f ↦ ?_
    apply CostructuredArrow.hom_ext
    simp only [CostructuredArrow.comp_left, hLeft]
    obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, gX⟩ := X
    obtain ⟨⟨⟨b⟩⟩, ⟨⟨⟩⟩, gY⟩ := Y
    cases a with
    | minusOne => exact (WithInitial.false_of_to_star gX.unop.down).elim
    | degreeZero =>
      cases b with
      | minusOne => exact (WithInitial.false_of_to_star gY.unop.down).elim
      | degreeZero => simp only [positiveToAugmentedComma, augmentedToPositiveComma]; rfl
      | degreeOne => exact (zero_to_one_false ⟨f.left⟩).elim
    | degreeOne =>
      cases b with
      | minusOne => exact (WithInitial.false_of_to_star gY.unop.down).elim
      | degreeZero => simp only [positiveToAugmentedComma, augmentedToPositiveComma]; rfl
      | degreeOne => simp only [positiveToAugmentedComma, augmentedToPositiveComma]; rfl

/-- The vertex of `augmentedSimplicialObjectIndex` corresponding to the ordinary ordinal `[n]`. -/
abbrev augmentedOrdinaryVertex (n : ℕ) : augmentedSimplicialObjectIndex.{u + 2} _⦋0⦌ :=
  nerveVertex (op (AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
    (AsSmall.{u + 2} AugmentedSimplexCategory)ᵒᵖ)

private theorem eqToIso_linkProjection {A B : SSet.{u + 2}} (i : A ⟶ B)
    {p q : (Δ[0] : SSet.{u + 2}) ⟶ B} (h : p = q) :
    (eqToIso (congrArg (relativeLink i) h)).hom ≫ linkProjection i q = linkProjection i p := by
  cases h
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
private def indexInclusionCommaData
    (U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2}))
    (hU : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) (n : ℕ) :
    let : AugmentedParallelPair.index.{u + 2}.Quasicategory := by unfold index; infer_instance
    let : augmentedSimplicialObjectIndex.{u + 2}.Quasicategory := by
      unfold augmentedSimplicialObjectIndex; infer_instance
    EtaleDiscreteCommaData indexInclusion.{u + 2} U (augmentedOrdinaryVertex.{u} n) := by
  let : AugmentedParallelPair.index.{u + 2}.Quasicategory := by unfold index; infer_instance
  let : augmentedSimplicialObjectIndex.{u + 2}.Quasicategory := by
    unfold augmentedSimplicialObjectIndex; infer_instance
  let eCat := nerveFunctor.mapIso (positiveToAugmentedCommaIso.{u} n)
  let eqP : nervePoint (augOrdObj.{u} n) = SSet.const (augmentedOrdinaryVertex.{u} n) := by
    rw [nervePoint, SSet.yonedaEquiv_symm_zero]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  let eLink : nerve (CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) ≅
      relativeLink indexInclusion.{u + 2} (SSet.const (augmentedOrdinaryVertex.{u} n)) :=
    asIso (PresheafSimplicialResolution.nerveToLink oppositeInclusion (augOrdObj.{u} n)) ≪≫
      eqToIso (congrArg (relativeLink indexInclusion.{u + 2}) eqP)
  let φIso : nerve (EndpointComma.{u + 2} n) ≅
      relativeLink indexInclusion.{u + 2} (SSet.const (augmentedOrdinaryVertex.{u} n)) :=
    eCat ≪≫ eLink
  exact
  { Index := ULift.{u + 2} (Option (Fin n))
    small := small_ulift_option_fin n
    family := nerveMap (commaFamily n) ≫ φIso.hom
    cofinal := (isCofinal_commaFamily n).comp (isCofinal_of_isIso φIso.hom)
    reaches := by
      intro x
      have hEqv : (mapHomotopyCategory φIso.hom).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences φIso.hom
          (categoricalEquivalences.of_isIso _)).isEquivalence_mapHomotopyCategory
      obtain ⟨x₀, ⟨hx₀⟩⟩ := hEqv.essSurj.mem_essImage (HomotopyCategory.mk x)
      obtain ⟨c, rfl⟩ : ∃ c : EndpointComma.{u + 2} n,
          HomotopyCategory.mk (nerveVertex c) = x₀ := by
        induction x₀ using HomotopyCategory.rec with | mk v =>
        exact ⟨nerveEquiv v, congrArg HomotopyCategory.mk (Equiv.symm_apply_apply _ _)⟩
      obtain ⟨⟨a⟩, ⟨f⟩, -⟩ := unique_commaFamily_target c
      let eF : (nerve (EndpointComma.{u + 2} n)).Edge (nerveVertex c)
          (nerveVertex ((commaFamily n).obj (Discrete.mk a))) :=
        Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
      refine ⟨a, ⟨hx₀.inv ≫ (mapHomotopyCategory φIso.hom).map (homMk eF) ≫ eqToHom ?_⟩⟩
      rw [mapHomotopyCategory_obj_mk]
      congr 1
    baseEtale := by
      intro σ
      obtain ⟨τ, rfl⟩ : ∃ τ, eLink.hom.app (op ⦋1⦌) τ = σ :=
        (ConcreteCategory.bijective_of_isIso (eLink.hom.app (op ⦋1⦌))).2 σ
      obtain ⟨c₀, c₁, f, rfl⟩ := ComposableArrows.mk₁_surjective τ
      have hne (c : CostructuredArrow oppositeInclusion.{u + 2} (augOrdObj.{u} n)) :
          AsSmall.down.obj c.left.unop ≠ .minusOne := by
        obtain ⟨⟨⟨a⟩⟩, ⟨⟨⟩⟩, g⟩ := c
        cases a with
        | minusOne => exact (WithInitial.false_of_to_star g.unop.down).elim
        | degreeZero => nofun
        | degreeOne => nofun
      let fPos : (⟨c₀.left, hne c₀⟩ : PositiveIndex.{u + 2}) ⟶ ⟨c₁.left, hne c₁⟩ := ⟨f.left⟩
      have hProj : eLink.hom ≫ linkProjection indexInclusion.{u + 2}
          (SSet.const (augmentedOrdinaryVertex.{u} n)) =
          nerveMap (CostructuredArrow.proj oppositeInclusion (augOrdObj.{u} n)) := by
        dsimp only [eLink]
        rw [Iso.trans_hom, Category.assoc, eqToIso_linkProjection indexInclusion.{u + 2} eqP]
        exact PresheafSimplicialResolution.nerveToLink_projection oppositeInclusion (augOrdObj.{u} n)
      have hEq : (linkProjection indexInclusion.{u + 2}
          (SSet.const (augmentedOrdinaryVertex.{u} n)) ≫ U).app (op ⦋1⦌)
          (eLink.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
          (nerveMap positiveInclusion.{u + 2} ≫ U).app (op ⦋1⦌) (ComposableArrows.mk₁ fPos) := by
        rw [← NatTrans.comp_app_apply, ← Category.assoc, hProj]
        rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
        congr 1
        change (nerveMap (CostructuredArrow.proj oppositeInclusion (augOrdObj.{u} n))).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f) =
          (nerveMap positiveInclusion.{u + 2}).app (op ⦋1⦌) (ComposableArrows.mk₁ fPos)
        rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
        rfl
      rw [hEq]
      exact hU _ ⟨ComposableArrows.mk₁ fPos, rfl⟩ }

/-- **Étale factorization of the simplicial restriction of an augmented parallel-pair left
Kan extension.** If `U : index ⟶ RTop` has étale positive parallel pair and `e` is a left Kan
extension of `U` along `indexInclusion : index ⟶ augmentedSimplicialObjectIndex`, then the
underlying simplicial object `AugmentedSimplicialObjectIn.forget e.target` factors through
`RTop^ét`. -/
theorem range_forget_le_rTopEt_of_isLeftKan_indexInclusion
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u})
    (e : LeftExtension indexInclusion.{u + 2} U) (he : e.IsLeftKan) :
    Subcomplex.range (AugmentedSimplicialObjectIn.forget e.target) ≤ rTopEt.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : AugmentedParallelPair.index.{u + 2}.Quasicategory := by unfold index; infer_instance
  let : augmentedSimplicialObjectIndex.{u + 2}.Quasicategory := by
    unfold augmentedSimplicialObjectIndex; infer_instance
  have hS : IsVertexEdgeDetermined rTopEt.{u} :=
    isVertexEdgeDetermined_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h
  rintro ⟨k⟩ _ ⟨σ, rfl⟩
  induction k using SimplexCategory.rec with | _ k
  refine hS _ (fun _ ↦ mem_rTopEt_vertex _) fun α ↦ ?_
  rw [← (AugmentedSimplicialObjectIn.forget e.target).naturality_apply]
  change e.target.app (op ⦋1⦌)
    (simplicialObjectAugmentationInclusion.app (op ⦋1⦌)
      (((simplexCategoryNerve.{u + 2}).op).map α.op σ)) ∈ _
  let e1 := simplicialObjectAugmentationInclusion.app (op ⦋1⦌)
    (((simplexCategoryNerve.{u + 2}).op).map α.op σ)
  have hvEq (v : (simplexCategoryNerve.{u + 2}).op _⦋0⦌) :
      ∃ n : ℕ, simplicialObjectAugmentationInclusion.app (op ⦋0⦌) v =
        augmentedOrdinaryVertex.{u} n := by
    let a : (AsSmall.{u + 2} SimplexCategory)ᵒᵖ :=
      nerveEquiv ((nerveOpIso (AsSmall.{u + 2} SimplexCategory)).inv.app (op ⦋0⦌) v)
    refine ⟨(AsSmall.down.obj a.unop).len, ?_⟩
    change (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app
      (op ⦋0⦌) ((nerveOpIso (AsSmall.{u + 2} SimplexCategory)).inv.app (op ⦋0⦌) v) = _
    have ha : (nerveOpIso (AsSmall.{u + 2} SimplexCategory)).inv.app (op ⦋0⦌) v =
        ComposableArrows.mk₀ a := (Equiv.symm_apply_apply nerveEquiv _).symm
    rw [ha]
    change (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app
      (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      ComposableArrows.mk₀ (op (AsSmall.up.obj (WithInitial.of ⦋(AsSmall.down.obj a.unop).len⦌)))
    rw [nerveMap_app_mk₀]
    obtain ⟨⟨d⟩⟩ := a
    induction d using SimplexCategory.rec with | _ n => rfl
  let w := ((simplexCategoryNerve.{u + 2}).op).map α.op σ
  obtain ⟨n₁, hn₁⟩ := hvEq (((simplexCategoryNerve.{u + 2}).op).δ (1 : Fin 2) w)
  obtain ⟨n₀, hn₀⟩ := hvEq (((simplexCategoryNerve.{u + 2}).op).δ (0 : Fin 2) w)
  have hd1 : augmentedSimplicialObjectIndex.{u + 2}.δ (1 : Fin 2) e1 =
      augmentedOrdinaryVertex.{u} n₁ := by
    change augmentedSimplicialObjectIndex.{u + 2}.map (SimplexCategory.δ (1 : Fin 2)).op
      (simplicialObjectAugmentationInclusion.app (op ⦋1⦌) w) = _
    rw [← simplicialObjectAugmentationInclusion.naturality_apply]
    exact hn₁
  have hd0 : augmentedSimplicialObjectIndex.{u + 2}.δ (0 : Fin 2) e1 =
      augmentedOrdinaryVertex.{u} n₀ := by
    change augmentedSimplicialObjectIndex.{u + 2}.map (SimplexCategory.δ (0 : Fin 2)).op
      (simplicialObjectAugmentationInclusion.app (op ⦋1⦌) w) = _
    rw [← simplicialObjectAugmentationInclusion.naturality_apply]
    exact hn₀
  let e1' : augmentedSimplicialObjectIndex.{u + 2}.Edge
      (augmentedOrdinaryVertex.{u} n₁) (augmentedOrdinaryVertex.{u} n₀) :=
    Edge.mk e1 hd1 hd0
  exact edge_mem_rTopEt_of_isLeftKan_of_discreteComma e he e1'
    (indexInclusionCommaData U hU n₁) (indexInclusionCommaData U hU n₀)

/-- **HTT Theorem 6.3.5.13 `(b′) → (b″)` (partial): étale simplicial resolution of an étale
parallel-pair coequalizer in `RTop`.**

Given a coequalizer diagram `U : index ⟶ RTop` whose parallel edges `Y ⇉ X₀` lie in
`RTop^ét`, there exist a simplicial object `X : SimplicialObjectIn RTop^ét` and an
augmented simplicial object `V : AugmentedSimplicialObjectIn RTop` such that:
1. `V` is a geometric realization of `X ≫ RTop^ét.ι` in `RTop`, and
2. the original coequalizer leg `X₀ → X` (`augmentationIndex ≫ U`) is homotopic in
   `Fun(Δ¹, RTop)` to the zeroth leg `X₀' → |X•|` (`augmentedSimplicialObjectAugmentation ≫ V`). -/
theorem exists_etaleSimplicialResolution_of_coequalizer
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    ∃ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V ∧
      AreHomotopic (augmentationIndex.{u + 2} ≫ U)
        (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  obtain ⟨e, he⟩ := exists_leftKanExtension_indexInclusion admitsCountableColimits_rTop.{u} U
  have hReal : IsGeometricRealization (AugmentedSimplicialObjectIn.forget e.target) e.target :=
    isGeometricRealization_of_isLeftKan_coequalizer admitsCountableColimits_rTop.{u} hU e he
  have hRange : Subcomplex.range (AugmentedSimplicialObjectIn.forget e.target) ≤ rTopEt.{u} :=
    range_forget_le_rTopEt_of_isLeftKan_indexInclusion hEt e he
  let X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}) :=
    Subcomplex.lift (AugmentedSimplicialObjectIn.forget e.target) hRange
  have hX : X ≫ rTopEt.{u}.ι = AugmentedSimplicialObjectIn.forget e.target := Subcomplex.lift_ι _ _
  refine ⟨X, e.target, hX.symm ▸ hReal, augmentationUnit_homotopy e he⟩

/-- **HTT Theorem 6.3.5.13 `(b″) ⇒ (b′)` (partial).** If every geometric realization in `RTop`
of a simplicial object of `RTop^ét` has an étale zeroth leg `X₀ → |X•|`, then every
coequalizer diagram in `RTop` of an étale parallel pair `Y ⇉ X₀` has an étale coequalizer
leg `X₀ → X`. -/
theorem etaleCoequalizerLeg_of_etaleRealizationLeg
    (hReal : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V →
      SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
        rTopEt.{u}.obj (op ⦋1⦌))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨X, V, hV, hHom⟩ := exists_etaleSimplicialResolution_of_coequalizer hU hEt
  exact (edge_mem_rTopEt_iff_of_areHomotopic hHom).2 (hReal X V hV)

/-! ### 6. Reduction to étale groupoid realizations and terminal-shift structure -/

/-- The minimal augmented `RTop` comparison data consumed from a groupoid resolution to
transfer étaleness between the zeroth legs of `V` and `realization`.

Specifically, given parameters `X` (a simplicial object in `RTop^ét`) and `V` (an augmented
simplicial object in `RTop`), this structure stores a simplicial object `target` of `RTop^ét`
which is a groupoid object in `RTop` (`isGroupoid`), a geometric realization `realization` of
`target` in `RTop` (`isRealization`), and a morphism `comparison : V ⟶ realization` of
augmented simplicial objects in `RTop` whose degree-`0` component (`isIso_degreeZero`) and
augmentation component (`isIso_augmentation`) are equivalences in `RTop`.

**Difference from printed HTT Lemma 6.3.5.15 (April 9, 2017, printed p. 625):**
* In print, Lemma 6.3.5.15 produces a transformation `X• ⟶ X'•` of simplicial objects in
  `RTop^ét`, whereas `comparison` here lives in augmented simplicial objects of `RTop`
  (`augmentedSimplicialObjectCategory rTop`).
* The fields of `EtaleGroupoidResolution X V` do **not** tie `V` to `X`. The caller supplies
  that geometric-realization relation separately via `hV : IsGeometricRealization (X ≫ rTopEt.ι) V`
  (for example, in the hypothesis `hRes` of `etaleCoequalizerLeg_of_etaleGroupoidRealizations`);
  having `comparison` with equivalences at degree `0` and the augmentation vertex already
  suffices to transfer étaleness between the zeroth legs of `V` and `realization`.
* Constructing the printed `RTop^ét`-valued transformation `X• ⟶ X'•` of HTT Lemma 6.3.5.15
  and the induced augmented comparison `V ⟶ realization` in `RTop` from `hV` and
  `isRealization` is left to a future construction tracked separately under Hub `#5401`
  (https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5401). -/
structure EtaleGroupoidResolution
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) where
  /-- The resolving simplicial object in `RTop^ét`. -/
  target : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})
  /-- The geometric realization of `target` in `RTop`. -/
  realization : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})
  /-- Groupoid condition on `target` in `RTop` (corresponding to clause (2) of printed
  HTT Lemma 6.3.5.15). -/
  isGroupoid : IsGroupoidObject (target ≫ rTopEt.{u}.ι)
  /-- `realization` exhibits the geometric realization of `target` in `RTop`. -/
  isRealization : IsGeometricRealization (target ≫ rTopEt.{u}.ι) realization
  /-- The comparison morphism `V ⟶ realization` in augmented simplicial objects of `RTop`. -/
  comparison : (Δ[1] : SSet.{u + 2}) ⟶ augmentedSimplicialObjectCategory (rTop.{u} : SSet.{u + 2})
  /-- Source endpoint of `comparison` is `V`. -/
  src_eq : stdSimplex.δ (1 : Fin 2) ≫ comparison = SSet.const (functionSpaceVertexEquiv _ _ V)
  /-- Target endpoint of `comparison` is `realization`. -/
  tgt_eq : stdSimplex.δ (0 : Fin 2) ≫ comparison =
    SSet.const (functionSpaceVertexEquiv _ _ realization)
  /-- Equivalence on degree `0` induced by `comparison` in `RTop` (corresponding to clause (1)
  of printed HTT Lemma 6.3.5.15 once `V` is linked to `X` by a separate witness `hV`). -/
  isIso_degreeZero :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (comparison ≫ PointwiseIsomorphisms.evaluation
        augmentedSimplicialObjectIndex.{u + 2} (rTop.{u} : SSet.{u + 2})
        (augmentedOrdinaryVertex.{u} 0)))))
  /-- Equivalence at the augmentation vertex induced by `comparison` in `RTop` (corresponding
  to clause (3) of printed HTT Lemma 6.3.5.15 once `V` is linked to `X` by a separate
  witness `hV`). -/
  isIso_augmentation :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (comparison ≫ PointwiseIsomorphisms.evaluation
        augmentedSimplicialObjectIndex.{u + 2} (rTop.{u} : SSet.{u + 2})
        (nerveVertex (op (AsSmall.up.obj WithInitial.star) :
          (AsSmall.{u + 2} AugmentedSimplexCategory)ᵒᵖ))))))

/-- **Groupoid-resolution invariance of the zeroth leg.** For any `EtaleGroupoidResolution R`
of `(X, V)`, the zeroth leg `X₀ ⟶ |X•|` of `V` is homotopic in `Fun(Δ¹, RTop)` to the zeroth
leg `X'₀ ⟶ |X'•|` of `R.realization`, and therefore lies in `RTop^ét` if and only if the
zeroth leg of `R.realization` does. -/
theorem etaleRealizationLeg_iff_of_etaleGroupoidResolution
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})}
    (R : EtaleGroupoidResolution X V) :
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
        rTopEt.{u}.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ R.realization) ∈
        rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let a := augmentedSimplicialObjectAugmentation.{u + 2}
  let p := (MonoidalClosed.pre a).app (rTop.{u} : SSet.{u + 2})
  let E := Edge.mk' (SSet.yonedaEquiv (R.comparison ≫ p))
  have hEnds (i : Fin 2) (W : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
      (hW : stdSimplex.δ i ≫ R.comparison = SSet.const (functionSpaceVertexEquiv _ _ W)) :
      ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).δ i E.edge =
        functionSpaceVertexEquiv _ _ (a ≫ W) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hW,
      SSet.const_comp, SSet.yonedaEquiv_const]
    exact functionSpaceVertexEquiv_pre a W
  have hHom : AreHomotopic (a ≫ V) (a ≫ R.realization) := by
    apply areHomotopic_of_iso_diagram_edge (hEnds 1 V R.src_eq) (hEnds 0 R.realization R.tgt_eq)
    apply (PointwiseIsomorphisms.isIso_homMk_iff E).2
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    let ev := PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u + 2})
      (rTop.{u} : SSet.{u + 2}) (stdSimplex.obj₀Equiv.symm i)
    have hComp : (E.map ev).edge = SSet.yonedaEquiv (R.comparison ≫
        PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{u + 2}
          (rTop.{u} : SSet.{u + 2}) (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        PointwiseIsomorphisms.evaluation_precomposition]
    have ha0 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        augmentedOrdinaryVertex.{u} 0 := by
      have hc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
          (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) = stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact stdSimplex.obj₀Equiv.injective rfl
      have hv := congrArg SSet.yonedaEquiv (congrArg (· ≫ a) hc)
      rw [SSet.const_comp, SSet.yonedaEquiv_const] at hv
      rw [hv, stdSimplex.yonedaEquiv_δ_comp]
      have haEq : SSet.yonedaEquiv a =
          (ComposableArrows.mk₁ ((AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op) :
            augmentedSimplicialObjectIndex.{u + 2} _⦋1⦌) :=
        Equiv.apply_symm_apply SSet.yonedaEquiv _
      rw [haEq]
      exact ComposableArrows.ext₀ rfl
    have ha1 : a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        nerveVertex (op (AsSmall.up.obj WithInitial.star) :
          (AsSmall.{u + 2} AugmentedSimplexCategory)ᵒᵖ) := by
      have hc : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) = stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        exact stdSimplex.obj₀Equiv.injective rfl
      have hv := congrArg SSet.yonedaEquiv (congrArg (· ≫ a) hc)
      rw [SSet.const_comp, SSet.yonedaEquiv_const] at hv
      rw [hv, stdSimplex.yonedaEquiv_δ_comp]
      have haEq : SSet.yonedaEquiv a =
          (ComposableArrows.mk₁ ((AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op) :
            augmentedSimplicialObjectIndex.{u + 2} _⦋1⦌) :=
        Equiv.apply_symm_apply SSet.yonedaEquiv _
      rw [haEq]
      exact ComposableArrows.ext₀ rfl
    have hi : IsIso (homMk (Edge.mk' (E.map ev).edge)) := by
      rw [hComp]
      fin_cases i
      · change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (R.comparison ≫
          PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{u + 2}
            (rTop.{u} : SSet.{u + 2}) (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))))))
        rw [ha0]
        exact R.isIso_degreeZero
      · change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (R.comparison ≫
          PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{u + 2}
            (rTop.{u} : SSet.{u + 2}) (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))))))
        rw [ha1]
        exact R.isIso_augmentation
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hi
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq rfl⟩
  exact edge_mem_rTopEt_iff_of_areHomotopic hHom

/-- **HTT Theorem 6.3.5.13 `(b′) → (b″)_gpd` (partial): full reduction of étale parallel-pair
coequalizers to étale groupoid realizations.**

Assuming:
1. `hRes`: for every simplicial object `X` of `RTop^ét` and augmented simplicial object `V`
   of `RTop` together with a geometric-realization witness
   `hV : IsGeometricRealization (X ≫ rTopEt.ι) V` (supplied internally here by
   `exists_etaleSimplicialResolution_of_coequalizer`), there exists an
   `EtaleGroupoidResolution X V` providing the augmented `RTop` comparison data consumed
   by `etaleRealizationLeg_iff_of_etaleGroupoidResolution`, and
2. `hGpd` (groupoid case of `(b″)`): every geometric realization in `RTop` of a simplicial
   object of `RTop^ét` which is a groupoid object in `RTop` has an étale zeroth leg,

every coequalizer diagram `U : index ⟶ RTop` of an étale parallel pair `Y ⇉ X₀` has an étale
coequalizer leg `X₀ → X` (assertion `(b′)`).

Note that `hRes` is strictly the `RTop`-augmented comparison interface consumed by this
reduction, distinct from printed HTT Lemma 6.3.5.15 (April 9, 2017, printed p. 625): a
future construction (tracked separately under Hub `#5401`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5401)
must construct the printed `RTop^ét`-valued transformation of simplicial objects `X• ⟶ X'•`
and derive from `hV` and `isRealization` the induced augmented comparison `V ⟶ V'` in
`RTop` needed to discharge `hRes`. -/
theorem etaleCoequalizerLeg_of_etaleGroupoidRealizations
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    (hGpd : ∀ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V' : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGroupoidObject (X' ≫ rTopEt.{u}.ι) →
      IsGeometricRealization (X' ≫ rTopEt.{u}.ι) V' →
      SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V') ∈
        rTopEt.{u}.obj (op ⦋1⦌))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  etaleCoequalizerLeg_of_etaleRealizationLeg (fun X V hV ↦ by
    obtain ⟨R⟩ := hRes X V hV
    exact (etaleRealizationLeg_iff_of_etaleGroupoidResolution R).2
      (hGpd R.target R.realization R.isGroupoid R.isRealization)) hU hEt

/-- **Terminal shift of a simplicial object in `RTop^ét`.** For any simplicial object `X`
of `RTop^ét`, the augmented terminal shift `(X ≫ RTop^ét.ι).terminalShift` realizes its
underlying shifted simplicial object in `RTop`, has augmentation apex `X₀`, and factors
through `RTop^ét`.

Adapted from `@Yonoha`'s groupoid-shift outline at
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8021263839. -/
theorem terminalShift_rTopEt_realizes
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    IsGeometricRealization
        (AugmentedSimplicialObjectIn.forget (SimplicialObjectIn.terminalShift (X ≫ rTopEt.{u}.ι)))
        (SimplicialObjectIn.terminalShift (X ≫ rTopEt.{u}.ι)) ∧
      AugmentedSimplicialObjectIn.augmentationVertex
          (SimplicialObjectIn.terminalShift (X ≫ rTopEt.{u}.ι)) =
        SimplicialObjectIn.degree (X ≫ rTopEt.{u}.ι) 0 ∧
      Subcomplex.range (SimplicialObjectIn.terminalShift (X ≫ rTopEt.{u}.ι)) ≤ rTopEt.{u} := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  refine ⟨SimplicialObjectIn.isGeometricRealization_terminalShift (X ≫ rTopEt.{u}.ι),
    SimplicialObjectIn.terminalShift_augmentationVertex (X ≫ rTopEt.{u}.ι), ?_⟩
  rintro n _ ⟨σ, rfl⟩
  change (TerminalShift.indexMap ≫ X ≫ rTopEt.{u}.ι).app n σ ∈ _
  exact ((TerminalShift.indexMap ≫ X).app n σ).property

/-- **Cartesian terminal shift of an étale groupoid object in `RTop` (Step 1 of the groupoid
case of `(b″)`).** If `X` is a simplicial object of `RTop^ét` which is a groupoid object in
`RTop`, then its terminal-shift transformation `b : X_{•+1} ⟶ X_•` is a Cartesian
transformation in `RTop` (every square over `α : [m] ⟶ [n]` is a pullback in `RTop`), and
every component edge `bₙ : X_{n+1} ⟶ Xₙ` lies in `RTop^ét`.

Adapted from `@Yonoha`'s groupoid-shift outline at
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4060#issuecomment-8021263839. -/
theorem isCartesianTransformation_terminalShift_rTopEt
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι)) :
    IsCartesianTransformation (SimplicialObjectIn.terminalShiftTransformation (X ≫ rTopEt.{u}.ι)) ∧
      ∀ n : ℕ,
        ((X ≫ rTopEt.{u}.ι).app (op ⦋1⦌)
          (TerminalShift.indexIso.hom.app (op ⦋1⦌)
            (ComposableArrows.mk₁ (TerminalShift.projection.{u + 2}.app (op ⟨⦋n⦌⟩))))) ∈
          rTopEt.{u}.obj (op ⦋1⦌) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  refine ⟨SimplicialObjectIn.isCartesianTransformation_terminalShift hX, fun n ↦ ?_⟩
  let s := TerminalShift.indexIso.hom.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (TerminalShift.projection.{u + 2}.app (op ⟨⦋n⦌⟩)))
  exact (X.app (op ⦋1⦌) s).property

end

end HigherToposTheory
