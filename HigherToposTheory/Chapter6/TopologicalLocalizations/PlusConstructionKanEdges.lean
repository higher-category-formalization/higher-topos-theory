module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionFibers

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import LeanFormalizations.Quasicategories.RightMappingSpaceZeroContraction
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-!
# Limit cones at initial/final objects and Kan-extension cylinder edges

Auxiliary results for [HTT Remark 6.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=598)
and [HTT Remark 6.2.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
(April 9, 2017, printed pp. 580–581):

- `isIso_homMk_of_isLimitDiagram_initial` / `isIso_homMk_of_isColimitDiagram_final`: in any limit
  (resp. colimit) cone over a diagram with an initial (resp. final) object, the edge from the cone
  apex to the initial object (resp. from the final object to the cocone apex) is an equivalence.
- `isIso_prismEdge_of_isLeftKan_toTerminal_final`: in any left Kan extension along `K ⟶ T`
  (`T` terminal) where `K` has a final object `x₀`, the cylinder edge at `x₀` is an equivalence.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension (terminalSectionSpaceIso)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev U := SSet.uliftFunctor.{u + 1, u}

/-! ### Section 1: Limit/colimit cones over diagrams with initial/final objects -/

private theorem isIso_homMk_opEdge_iff_unit {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : C.Edge a b) :
    IsIso (HomotopyCategory.homMk (opEdge e)) ↔ IsIso (HomotopyCategory.homMk e) := by
  let : C.op.Quasicategory := quasicategory_op
  have hedge : (opEdge e).edge = (edgeToOpFlip e).edge := rfl
  have h1 : IsIso (HomotopyCategory.homMk (opEdge e)) ↔
      IsIso (HomotopyCategory.homMk (edgeToOpFlip e)) :=
    ⟨isIso_homMk_of_edge_eq (opEdge e) (edgeToOpFlip e) hedge,
      isIso_homMk_of_edge_eq (edgeToOpFlip e) (opEdge e) hedge.symm⟩
  rw [h1, ← opToOpHomotopy_map_homMk e]
  have : (opToOpHomotopy C).IsEquivalence := (opHomotopyEquiv C).isEquivalence_inverse
  refine ⟨fun _ ↦ ?_, fun _ ↦ Functor.map_isIso (opToOpHomotopy C) (HomotopyCategory.homMk e).op⟩
  have : IsIso (HomotopyCategory.homMk e).op :=
    isIso_of_reflects_iso (HomotopyCategory.homMk e).op (opToOpHomotopy C)
  exact isIso_of_op (HomotopyCategory.homMk e)

private theorem stdSimplex_one_hom_ext {n : ℕ} (f g : (Δ[1] : SSet.{u}) ⟶ Δ[n])
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  have hv : ∀ (k : (Δ[1] : SSet.{u}) ⟶ Δ[n]) (j : Fin 2),
      (SSet.yonedaEquiv k) j =
        stdSimplex.obj₀Equiv (SSet.yonedaEquiv
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫ k)) := by
    intro k j
    have hnat := ConcreteCategory.congr_hom (k.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have h1 : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) := by
      apply stdSimplex.ext; intro a; fin_cases a; rfl
    have h2 : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ≫ k) =
        k.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    rw [h2, ← h1]
    have h3 : k.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (SSet.yonedaEquiv k) :=
      hnat
    rw [h3]; rfl
  rw [hv f i, hv g i]
  fin_cases i
  · have hc : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    change stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ f)) =
      stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ g))
    rw [hc, h0]
  · have hc : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    change stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ f)) =
      stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ g))
    rw [hc, h1]

/-- Any endomorphism of a final vertex in a quasicategory is the identity in its homotopy category. -/
private theorem homMk_eq_id_of_isFinal {S : SSet.{u}} [S.Quasicategory] {v : S _⦋0⦌}
    (hv : IsFinal S v) (e : S.Edge v v) :
    HomotopyCategory.homMk e = 𝟙 (HomotopyCategory.mk v) := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal v).2 hv).isTerminal_homotopyCategory
  exact t.hom_ext _ _

/-- Any two final vertices of a quasicategory are isomorphic in its homotopy category. This
restates `ToposShape.nonempty_iso_of_isFinal` without importing Chapter 7. -/
theorem nonempty_homotopyCategoryIso_of_isFinal {S : SSet.{u}} [S.Quasicategory] {x y : S _⦋0⦌}
    (hx : IsFinal S x) (hy : IsFinal S y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨f, hf0, hf1⟩ := hy.exists_hom x
  obtain ⟨g, hg0, hg1⟩ := hx.exists_hom y
  let ef : S.Edge x y := Edge.mk f hf0 hf1
  let eg : S.Edge y x := Edge.mk g hg0 hg1
  obtain ⟨efg, hefg⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk ef ≫ HomotopyCategory.homMk eg)
  obtain ⟨egf, hegf⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk eg ≫ HomotopyCategory.homMk ef)
  refine ⟨⟨HomotopyCategory.homMk ef, HomotopyCategory.homMk eg, ?_, ?_⟩⟩
  · rw [← hefg]; exact homMk_eq_id_of_isFinal hx efg
  · rw [← hegf]; exact homMk_eq_id_of_isFinal hy egf

/-- A limit diagram `q : Δ[0] ⋆ Δ[0] ⟶ D` in a quasicategory `D` classifies an isomorphism edge
`(simplicialJoinStdIso 0 0).inv ≫ q` in `D.HomotopyCategory`. -/
theorem isIso_homMk_of_isLimitDiagram_stdSimplexZero {D : SSet.{u}} [D.Quasicategory]
    (q : simplicialLeftCone (Δ[0] : SSet.{u}) ⟶ D) (hq : IsLimitDiagram q) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ q)))) := by
  let d : D _⦋0⦌ := (simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)
  have hp : simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ q = SSet.const d := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change (simplicialLeftConeDiagram.app (Δ[0] : SSet.{u}) ≫ q).app (op ⦋0⦌) _ = d
    congr 1
    exact stdSimplex.ext _ _ (fun i ↦ Fin.ext (by omega))
  let q' : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D := q
  let v : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const d)).symm ⟨q', hp⟩
  have hv_fin : IsFinal (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) v := by
    have hlim : IsInfinityLimit (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) v :=
      (isInfinityLimit_iff_isLimitDiagram (SSet.const d) v).2 (by
        have heq : (simplicialOvercategoryVertexEquiv (SSet.const d) v).val = q :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        simpa [heq] using hq)
    exact hlim
  let : (simplicialOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨iso⟩ := nonempty_homotopyCategoryIso_of_isFinal hv_fin (isFinal_overcategoryVertex_id d)
  let isoOver := (overHomotopyFunctor d).mapIso iso
  rw [overHomotopyFunctor_obj_mk, overHomotopyFunctor_obj_mk] at isoOver
  have : IsIso isoOver.hom.left := Functor.map_isIso (Over.forget _) isoOver.hom
  have hid_edge : (overVertexEdgeStruct d (overcategoryVertex (Edge.id d))).edge = (Edge.id d).edge :=
    overVertexEdgeStruct_overcategoryVertex (Edge.id d)
  have : IsIso (HomotopyCategory.homMk (overVertexEdgeStruct d (overcategoryVertex (Edge.id d)))) :=
    isIso_homMk_of_edge_eq (Edge.id d) (overVertexEdgeStruct d (overcategoryVertex (Edge.id d)))
      hid_edge.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hIsoV : IsIso (HomotopyCategory.homMk (overVertexEdgeStruct d v)) := by
    have hw : isoOver.hom.left ≫
        HomotopyCategory.homMk (overVertexEdgeStruct d (overcategoryVertex (Edge.id d))) =
        HomotopyCategory.homMk (overVertexEdgeStruct d v) := isoOver.hom.w
    rw [← hw]
    exact IsIso.comp_isIso
  have hv_edge : (overVertexEdgeStruct d v).edge =
      (Edge.mk' (SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ q))).edge := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const d) Δ[0] (SSet.yonedaEquiv.symm v)).val) =
      SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ q)
    have hval : (simplicialOvercategoryHomEquiv (SSet.const d) Δ[0] (SSet.yonedaEquiv.symm v)).val = q := by
      have h1 := simplicialOvercategoryVertexEquiv_apply_val (SSet.const d) v
      have h2 := congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (SSet.const d)).apply_symm_apply ⟨q', hp⟩)
      exact h1.symm.trans h2
    rw [hval]
  exact isIso_homMk_of_edge_eq (overVertexEdgeStruct d v) _ hv_edge hIsoV

private theorem oppositeLimitConeDiagram_map {K L D : SSet.{u}} (f : K ⟶ L)
    (q : simplicialLeftCone L ⟶ D) :
    simplicialRightConeFunctor.map (opFunctor.map f) ≫ oppositeLimitConeDiagram q =
      oppositeLimitConeDiagram (simplicialLeftConeFunctor.map f ≫ q) := by
  unfold oppositeLimitConeDiagram
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_epi (simplicialLeftConeOpIso K).hom).1
  rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  apply (cancel_mono (simplicialLeftConeOpIso L).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [simplicialLeftConeOpIso, simplicialRightConeFunctor, simplicialLeftConeFunctor,
    simplicialLeftCone, simplicialRightCone]
  simp only [Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  have hnat := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) f
  have hL : ((((Functor.const SSet.{u}).obj (Δ[0] : SSet.{u})).prod' (𝟭 SSet.{u})) ⋙
      simplicialJoinBifunctor).map f =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) := rfl
  have hR : (((𝟭 SSet.{u}).prod' ((Functor.const SSet.{u}).obj (Δ[0] : SSet.{u}))) ⋙
      simplicialJoinBifunctor).map (opFunctor.map f) =
      simplicialJoinBifunctor.map (opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := rfl
  rw [hL, hR]
  calc (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
        simplicialJoinBifunctor.map ((Iso.refl K.op).prod (stdSimplex.opIso ⦋0⦌)).hom ≫
        simplicialJoinBifunctor.map (opFunctor.map f ×ₘ 𝟙 Δ[0])
      = (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
          simplicialJoinBifunctor.map (opFunctor.map f ×ₘ opFunctor.map (𝟙 Δ[0])) ≫
          simplicialJoinBifunctor.map ((Iso.refl L.op).prod (stdSimplex.opIso ⦋0⦌)).hom := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 2
    _ = ((simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
          simplicialJoinBifunctor.map (opFunctor.map f ×ₘ opFunctor.map (𝟙 Δ[0]))) ≫
          simplicialJoinBifunctor.map ((Iso.refl L.op).prod (stdSimplex.opIso ⦋0⦌)).hom := by
        simp only [Category.assoc]
    _ = (opFunctor.map (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ f)) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{u}) L).hom) ≫
          simplicialJoinBifunctor.map ((Iso.refl L.op).prod (stdSimplex.opIso ⦋0⦌)).hom :=
        congrArg (· ≫ _) hnat.symm
    _ = _ := by simp only [Category.assoc]

/-- In a limit cone `q : simplicialLeftCone K ⟶ D` whose diagram `K` has an initial vertex `x₀`,
the edge `(simplicialJoinStdIso 0 0).inv ≫ simplicialLeftConeFunctor.map (SSet.const x₀) ≫ q`
from the cone apex to `q(x₀)` is an isomorphism in `D.HomotopyCategory`. -/
theorem isIso_homMk_of_isLimitDiagram_initial {K D : SSet.{u}} [K.Quasicategory] [D.Quasicategory]
    {x₀ : K _⦋0⦌} (hx₀ : IsInitial K x₀) (q : simplicialLeftCone K ⟶ D) (hq : IsLimitDiagram q) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialLeftConeFunctor.map (SSet.const x₀) ≫ q)))) := by
  let : K.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hLA : leftAnodyneExtensions (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ K) :=
    hx₀.leftAnodyneExtensions_point
  have hRA : IsRightAnodyne (opFunctor.map (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ K)) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).1 hLA)
  have hCof : IsCofinal (opFunctor.map (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ K)) :=
    isCofinal_of_isRightAnodyne hRA
  have hq0 : IsLimitDiagram
      (simplicialLeftConeFunctor.map (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ K) ≫ q) := by
    rw [isLimitDiagram_iff_isColimitDiagram_opposite] at hq ⊢
    rw [← oppositeLimitConeDiagram_map]
    exact (isColimitDiagram_restrict_iff hCof (oppositeLimitConeDiagram q)).1 hq
  exact isIso_homMk_of_isLimitDiagram_stdSimplexZero _ hq0

private theorem opIso_one_inv_comp_opFunctorCompOpFunctorIso :
    (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
      (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom = 𝟙 Δ[1] := by
  apply stdSimplex_one_hom_ext
  · rw [Category.comp_id]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  · rw [Category.comp_id]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

/-- Dual of `isIso_homMk_of_isLimitDiagram_initial`: in a colimit cone `q : simplicialRightCone K ⟶ D`
whose diagram `K` has a final vertex `x₀`, the edge from `q(x₀)` to the cocone apex is an
isomorphism in `D.HomotopyCategory`. -/
theorem isIso_homMk_of_isColimitDiagram_final {K D : SSet.{u}} [K.Quasicategory] [D.Quasicategory]
    {x₀ : K _⦋0⦌} (hx₀ : IsFinal K x₀) (q : simplicialRightCone K ⟶ D) (hq : IsColimitDiagram q) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const x₀) ≫ q)))) := by
  have hCof : IsCofinal (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ K) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hx₀.rightAnodyneExtensions_point)
  have hq0 : IsColimitDiagram (simplicialRightConeFunctor.map (SSet.const x₀) ≫ q) :=
    (isColimitDiagram_restrict_iff hCof q).1 hq
  exact DisjointCoproductPullback.isEquivalenceEdge_of_singleton_colimit _ hq0

/-! ### Section 2: Cylinder edge at a final object of a pointwise left Kan extension to a point -/

private theorem small_commaLink_unit {Q : SSet.{u + 1}} [hQ : FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory) (x : Q _⦋0⦌) :
    FunctorToTypes.Small.{u} (commaLink P x) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let i := (fullSubcategory Q P).ι
    let σ := SSet.yonedaEquiv.symm x
    let p := simplicialOvercategoryProjection σ
    let e := simplicialOvercategoryHomEquiv σ (Δ[n] : SSet.{u + 1})
    let j := simplicialJoinStdIso.{u + 1} n 0
    let : Small.{u} (Q _⦋n⦌) := hQ _
    let : Small.{u} ((fullSubcategory Q P : SSet.{u + 1}) _⦋n⦌) :=
      small_of_injective Subtype.val_injective
    let : Small.{u} (Q _⦋n + 0 + 1⦌) := hQ _
    refine small_of_injective (f := fun (z : (commaLink P x) _⦋n⦌) ↦
      (SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z ≫ pullback.fst p i)).val),
        (pullback.snd p i).app (op ⦋n⦌) z)) ?_
    intro a b h
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply e.injective
      apply Subtype.ext
      exact (cancel_epi j.inv).1 (SSet.yonedaEquiv.injective (congrArg Prod.fst h))
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h

private theorem small_cylinder_unit {A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} A]
    [hB : FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    FunctorToTypes.Small.{u} (LeftExtensionCylinder δ) := by
  intro d
  let L := LeftExtensionCylinder δ
  let hA : FunctorToTypes.Small.{u} (A ⊗ (Δ[1] : SSet.{u + 1})) := small_tensor_stdSimplex A 1
  let : Small.{u} ((A ⊗ (Δ[1] : SSet.{u + 1})).obj d) := hA d
  let : Small.{u} (B.obj d) := hB d
  let f : (A ⊗ (Δ[1] : SSet.{u + 1})).obj d ⊕ B.obj d → L.obj d :=
    Sum.elim ((LeftExtensionCylinder.prismIn δ).app d) ((LeftExtensionCylinder.targetIn δ).app d)
  apply small_of_surjective (f := f)
  intro x
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ :=
    Types.eq_or_eq_of_isPushout ((LeftExtensionCylinder.isPushout δ).map ((evaluation _ _).obj d)) x
  · exact ⟨Sum.inl y, hy⟩
  · exact ⟨Sum.inr y, hy⟩

private def leftExtensionCylinderPointIsoFatJoin_unit (K : SSet.{u}) :
    LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) ≅ fatJoin K (Δ[0] : SSet.{u}) := by
  let t := stdSimplex.isTerminalObj₀.from K
  let isoK : K ⊗ (Δ[0] : SSet.{u}) ≅ K :=
    { hom := fst K Δ[0]
      inv := lift (𝟙 K) t
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  let hom : LeftExtensionCylinder t ⟶ fatJoin K (Δ[0] : SSet.{u}) :=
    (LeftExtensionCylinder.isPushout t).desc
      ((isoK.inv ▷ (Δ[1] : SSet.{u})) ≫ fatJoinCylinder K Δ[0])
      (fatJoinInr K Δ[0]) (by
        rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ι₁_fatJoinCylinder, ← Category.assoc]
        exact congrArg (· ≫ fatJoinInr K Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let inv : fatJoin K (Δ[0] : SSet.{u}) ⟶ LeftExtensionCylinder t :=
    fatJoin.desc (LeftExtensionCylinder.sourceIn t)
      ((isoK.hom ▷ (Δ[1] : SSet.{u})) ≫ LeftExtensionCylinder.prismIn t)
      (LeftExtensionCylinder.targetIn t)
      (by rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ← LeftExtensionCylinder.sourceIn])
      (by
        rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, LeftExtensionCylinder.timeOne_prismIn,
          ← Category.assoc]
        exact congrArg (· ≫ LeftExtensionCylinder.targetIn t) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (LeftExtensionCylinder.isPushout t).hom_ext
    · rw [← Category.assoc, (LeftExtensionCylinder.isPushout t).inl_desc, Category.assoc,
        fatJoin.cylinder_desc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        isoK.inv_hom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, (LeftExtensionCylinder.isPushout t).inr_desc, fatJoin.inr_desc,
        Category.comp_id]
  · apply fatJoin.hom_ext
    · rw [← Category.assoc, fatJoin.inl_desc, LeftExtensionCylinder.sourceIn, Category.assoc,
        (LeftExtensionCylinder.isPushout t).inl_desc, ← Category.assoc, SSet.ι₀_comp,
        Category.assoc, ι₀_fatJoinCylinder, ← Category.assoc]
      have h1 : isoK.inv ≫ fst K Δ[0] = 𝟙 K := isoK.inv_hom_id
      rw [h1, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, fatJoin.cylinder_desc, Category.assoc,
        (LeftExtensionCylinder.isPushout t).inl_desc, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, isoK.hom_inv_id, id_whiskerRight,
        Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, fatJoin.inr_desc, (LeftExtensionCylinder.isPushout t).inr_desc,
        Category.comp_id]

set_option maxHeartbeats 400000 in
/-- In any left Kan extension `β : LeftExtension (hT.from K) F` (`T` terminal, `K` `u`-small
quasicategory, `D` quasicategory) where `x₀` is a final vertex of `K`, the prism edge at `x₀`
is an isomorphism in `D.HomotopyCategory`. -/
theorem isIso_prismEdge_of_isLeftKan_toTerminal_final
    {K T D : SSet.{u + 1}} [K.Quasicategory] [D.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hT : IsTerminal T) {F : K ⟶ D}
    (β : LeftExtension (hT.from K) F) (hβ : β.IsLeftKan)
    {x₀ : K _⦋0⦌} (hx₀ : IsFinal K x₀) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeftExtensionCylinder.prismIn (hT.from K) ≫ β.toCylinder)))) := by
  let eT : T ≅ (Δ[0] : SSet.{u + 1}) := hT.uniqueUpToIso stdSimplex.isTerminalObj₀
  let t : T _⦋0⦌ := eT.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let : FunctorToTypes.Small.{u} T := fun d ↦
    small_of_injective (f := fun _ : T.obj d ↦ PUnit.unit) fun x y _ ↦
      (mono_iff_injective (eT.hom.app d)).1 inferInstance
        (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  let Cyl := LeftExtensionCylinder (hT.from K)
  let : FunctorToTypes.Small.{u} Cyl := small_cylinder_unit (hT.from K)
  let S := FunctorToTypes.shrink.{u} Cyl
  let eS := simplicialShrinkLiftIso Cyl
  let Q₀ := quasicategoryReplacement.obj S
  let Q := U.obj Q₀
  let k : Cyl ⟶ Q := eS.inv ≫ U.map (quasicategoryReplacementUnit.app S)
  have hi : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso eS.inv)
      (innerAnodyneExtensions_ulift (innerAnodyneExtensions_quasicategoryReplacementUnit S))
  let : Mono k := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection (hT.from K)) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u + 1})) :=
    hi _ (mem_innerFibrations _)
  let p : Q ⟶ Δ[1] := sq.lift
  have hk : k ≫ p = LeftExtensionCylinder.projection (hT.from K) := sq.fac_left
  obtain ⟨G, hGk, hGkan⟩ :=
    hβ.exists_factorization_diagram p k hi.categoricalEquivalence hk
  let y : Q _⦋0⦌ := (LeftExtensionCylinder.targetIn (hT.from K) ≫ k).app (op ⦋0⦌) t
  -- Show `y` is final in `Q`, just as in `PlusConstructionLeftExact.lean`.
  let cylIso : Cyl ≅ LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) :=
    { hom := (LeftExtensionCylinder.isPushout (hT.from K)).desc
        (LeftExtensionCylinder.prismIn _) (eT.hom ≫ LeftExtensionCylinder.targetIn _) (by
          rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
          exact congrArg (· ≫ LeftExtensionCylinder.targetIn _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _))
      inv := (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).desc
        (LeftExtensionCylinder.prismIn _) (eT.inv ≫ LeftExtensionCylinder.targetIn _) (by
          rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
          exact congrArg (· ≫ LeftExtensionCylinder.targetIn _) (hT.hom_ext _ _))
      hom_inv_id := by
        apply (LeftExtensionCylinder.isPushout (hT.from K)).hom_ext
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inl_desc,
            (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inl_desc,
            Category.comp_id]
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc,
            Category.assoc, (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).hom_ext
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inl_desc,
            (LeftExtensionCylinder.isPushout (hT.from K)).inl_desc, Category.comp_id]
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc,
            Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc,
            Iso.inv_hom_id_assoc, Category.comp_id] }
  let toCone : Cyl ⟶ simplicialRightCone K :=
    cylIso.hom ≫ (leftExtensionCylinderPointIsoFatJoin_unit K).hom ≫ fatJoinComparison K Δ[0]
  have : IsIso cylIso.hom := Iso.isIso_hom cylIso
  have hToCone : SSet.categoricalEquivalences toCone :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso cylIso.hom)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso (leftExtensionCylinderPointIsoFatJoin_unit K).hom)
        (categoricalEquivalences_fatJoinComparison K Δ[0]))
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  have : (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u + 1})).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K Δ[0]
  have : (simplicialRightCone K).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K Δ[0]
  let fac := factorizationData (monomorphisms SSet.{u + 1}) (monomorphisms SSet.{u + 1}).rlp toCone
  let : Mono fac.i := fac.hi
  let : InnerFibration fac.p := ⟨fun _ _ j hj ↦ fac.hp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : fac.Z.Quasicategory := quasicategory_of_innerFibration fac.p
  have hi_cat : SSet.categoricalEquivalences fac.i :=
    SSet.categoricalEquivalences.of_postcomp fac.i fac.p
      (SSet.categoricalEquivalence_of_rlp_monomorphisms fac.hp) (fac.fac.symm ▸ hToCone)
  let sqLift : CommSq k fac.i (terminal.from Q) (terminal.from fac.Z) := ⟨terminal.hom_ext _ _⟩
  have hQCat := (quasicategory_iff_categoricalFibrations_terminal_from Q).1 inferInstance
  obtain ⟨liftZ⟩ := ((hQCat fac.i ⟨inferInstance, hi_cat⟩).sq_hasLift sqLift).exists_lift
  have hLiftZ_cat : SSet.categoricalEquivalences liftZ.l :=
    SSet.categoricalEquivalences.of_precomp fac.i liftZ.l hi_cat
      (liftZ.fac_left.symm ▸ hi.categoricalEquivalence)
  let vZ : fac.Z _⦋0⦌ := (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i).app (op ⦋0⦌) t
  have hvZ_p : fac.p.app (op ⦋0⦌) vZ = LeanFormalizations.Quasicategories.rightConeApex K := by
    have hcomp : LeftExtensionCylinder.targetIn (hT.from K) ≫ toCone =
        eT.hom ≫ simplicialJoinInr K (Δ[0] : SSet.{u + 1}) := by
      dsimp only [toCone]
      have h1 : LeftExtensionCylinder.targetIn (hT.from K) ≫ cylIso.hom =
          eT.hom ≫ LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) :=
        (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc _ _ _
      have h2 : LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) ≫
          (leftExtensionCylinderPointIsoFatJoin_unit K).hom = fatJoinInr K Δ[0] :=
        (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc _ _ _
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (LeftExtensionCylinder.targetIn _),
        h2, fatJoinInr_comparison]
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i ≫ fac.p).app (op ⦋0⦌) t = _
    rw [fac.fac, hcomp]
    have ht0 : eT.hom.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change (simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) (eT.hom.app (op ⦋0⦌) t) = _
    rw [ht0]; rfl
  have hvZ_l : liftZ.l.app (op ⦋0⦌) vZ = y := by
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i ≫ liftZ.l).app (op ⦋0⦌) t = _
    rw [liftZ.fac_left]
  have hy_final : IsFinal Q y := by
    rw [← SimplicialMap.isHFinal_iff_isFinal]
    have hApex : SimplicialMap.IsHFinal (LeanFormalizations.Quasicategories.rightConeApex K) :=
      (SimplicialMap.isHFinal_iff_isFinal (LeanFormalizations.Quasicategories.rightConeApex K)).2 (isFinal_rightConeApex K)
    have hZ : SimplicialMap.IsHFinal vZ :=
      (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences fac.p).2
          (SSet.categoricalEquivalence_of_rlp_monomorphisms fac.hp)) vZ).1 (hvZ_p.symm ▸ hApex)
    have hW := (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences liftZ.l).2 hLiftZ_cat)
      vZ).2 hZ
    rwa [hvZ_l] at hW
  -- Hence `π_y : I_y ⟶ zeroFiber p` is a categorical equivalence, and `sZero : K ⟶ zeroFiber p` is too!
  have hProj_rlp : (monomorphisms SSet.{u + 1}).rlp
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y)) := by
    have hSh := (isFinal_iff_rlp_leftJoinExtensionsProjection y).1 hy_final
    have hEqProj : ∀ {a b : (Δ[0] : SSet.{u + 1}) ⟶ Q} (hab : a = b),
        (eqToIso (congrArg leftJoinExtensions hab)).hom ≫ leftJoinExtensionsProjection b =
          leftJoinExtensionsProjection a := by
      rintro a _ rfl; simp
    have hIso : Arrow.mk (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y)) ≅
        Arrow.mk (leftJoinExtensionsProjection (SSet.const y)) :=
      Arrow.isoMk
        (simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm y) ≪≫
          eqToIso (congrArg leftJoinExtensions (SSet.yonedaEquiv_symm_zero y)))
        (Iso.refl Q) (by
          simp only [Arrow.mk_hom, Iso.trans_hom, Iso.refl_hom, Category.assoc]
          rw [hEqProj (SSet.yonedaEquiv_symm_zero y), simplicialOvercategoryIsoShared_projection]
          exact (Category.comp_id _).symm)
    exact ((monomorphisms SSet.{u + 1}).rlp.arrow_mk_iso_iff hIso).2 hSh
  let I_y := relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y)
  let π_y : I_y ⟶ zeroFiber p := linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y)
  have hπ_rlp : (monomorphisms SSet.{u + 1}).rlp π_y :=
    (monomorphisms SSet.{u + 1}).rlp.of_isPullback
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
        (zeroFiberInclusion p)) hProj_rlp
  have hπ_cat : SSet.categoricalEquivalences π_y :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hπ_rlp
  let : (fullSubcategory Q (zeroVertices p) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory (zeroVertices p)
  let : InnerFibration (zeroFiberIsoFullSubcategory p).hom :=
    ⟨innerFibrations.of_isIso (zeroFiberIsoFullSubcategory p).hom⟩
  let : (zeroFiber p).Quasicategory :=
    quasicategory_of_innerFibration (zeroFiberIsoFullSubcategory p).hom
  let : InnerFibration π_y := ⟨fun _ _ j hj ↦ hπ_rlp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : I_y.Quasicategory := quasicategory_of_innerFibration π_y
  let sZero : K ⟶ zeroFiber p := sourceComparison k hk ≫ (zeroFiberIsoFullSubcategory p).inv
  have hsZero_cat : SSet.categoricalEquivalences sZero :=
    SSet.categoricalEquivalences.comp_mem _ _
      (innerAnodyne_sourceComparison k hk hi).categoricalEquivalence
      (SSet.categoricalEquivalences.of_isIso _)
  -- Construct the explicit vertex `z₀ : I_y _⦋0⦌` classifying the prism edge at `x₀` in `Q`!
  let e₀ : (Δ[1] : SSet.{u + 1}) ⟶ Q :=
    lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ LeftExtensionCylinder.prismIn (hT.from K) ≫ k
  have he₀_tgt : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
      (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ e₀ = SSet.yonedaEquiv.symm y := by
    rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inr]
    dsimp only [e₀]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{u + 1})) =
        SSet.const x₀ ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.comp_const]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc,
      ← Category.assoc SSet.ι₁, LeftExtensionCylinder.timeOne_prismIn]
    have ht_eq : (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ K) ≫ hT.from K = SSet.const t :=
      hT.hom_ext _ _
    rw [Category.assoc, ← Category.assoc (SSet.const x₀), ht_eq,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have he₀_src : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
      (simplicialJoinStdIso.{u + 1} 0 0).hom ≫ e₀ =
      SSet.const (sZero.app (op ⦋0⦌) x₀) ≫ zeroFiberInclusion p := by
    rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inl]
    dsimp only [e₀]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{u + 1})) =
        SSet.const x₀ ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.comp_const]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc,
      ← Category.assoc SSet.ι₀, ← LeftExtensionCylinder.sourceIn]
    have hsZero_eq : sZero ≫ zeroFiberInclusion p = LeftExtensionCylinder.sourceIn (hT.from K) ≫ k := by
      dsimp only [sZero]
      rw [Category.assoc, zeroFiberIsoFullSubcategory_inv_inclusion, sourceComparison_ι k hk]
    rw [← hsZero_eq, ← Category.assoc, SSet.const_comp]
  let z₀Map : (Δ[0] : SSet.{u + 1}) ⟶ I_y :=
    pullback.lift
      ((simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm y) Δ[0]).symm
        ⟨(simplicialJoinStdIso.{u + 1} 0 0).hom ≫ e₀, he₀_tgt⟩)
      (SSet.const (sZero.app (op ⦋0⦌) x₀))
      (by
        rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        exact he₀_src)
  let z₀ : I_y _⦋0⦌ := SSet.yonedaEquiv z₀Map
  have hz₀_π : π_y.app (op ⦋0⦌) z₀ = sZero.app (op ⦋0⦌) x₀ := by
    have h := congrArg SSet.yonedaEquiv
      (pullback.lift_snd (f := simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
        (g := zeroFiberInclusion p)
        ((simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm y) Δ[0]).symm
          ⟨(simplicialJoinStdIso.{u + 1} 0 0).hom ≫ e₀, he₀_tgt⟩)
        (SSet.const (sZero.app (op ⦋0⦌) x₀))
        (by rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]; exact he₀_src))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact h
  -- `z₀` is final in `I_y` because `sZero` and `π_y` are categorical equivalences and `x₀` is final in `K`!
  have hz₀_final : IsFinal I_y z₀ := by
    rw [← SimplicialMap.isHFinal_iff_isFinal]
    have hx₀_hfin : SimplicialMap.IsHFinal x₀ := (SimplicialMap.isHFinal_iff_isFinal x₀).2 hx₀
    have hs_hfin : SimplicialMap.IsHFinal (sZero.app (op ⦋0⦌) x₀) :=
      (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences sZero).2 hsZero_cat)
        x₀).2 hx₀_hfin
    rw [← hz₀_π] at hs_hfin
    exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences π_y).2 hπ_cat)
      z₀).1 hs_hfin
  -- Apply `isIso_homMk_of_isColimitDiagram_final` to `zeroFiberCone p G y` at `z₀`!
  have hIsoCone := isIso_homMk_of_isColimitDiagram_final hz₀_final (zeroFiberCone p G y) (hGkan y)
  have hConeEdge : (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const z₀) ≫ zeroFiberCone p G y =
      lift (SSet.const x₀) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeftExtensionCylinder.prismIn (hT.from K) ≫ β.toCylinder := by
    have hz₀_eq : SSet.const z₀ = z₀Map := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact Equiv.symm_apply_apply _ _
    rw [hz₀_eq, zeroFiberCone, ← Category.assoc (simplicialRightConeFunctor.map _)]
    change (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      (simplicialJoinBifunctor.map (z₀Map ×ₘ 𝟙 Δ[0]) ≫
        linkEvaluation (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y)) ≫ G = _
    rw [linkEvaluation_on_probe]
    have hfst : z₀Map ≫ pullback.fst (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
        (zeroFiberInclusion p) =
        (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm y) Δ[0]).symm
          ⟨(simplicialJoinStdIso.{u + 1} 0 0).hom ≫ e₀, he₀_tgt⟩ :=
      pullback.lift_fst (f := simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
        (g := zeroFiberInclusion p) _ _ _
    rw [hfst, Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, Category.assoc, hGk]
  have htr : ∀ {f g : (Δ[1] : SSet.{u + 1}) ⟶ D}, f = g →
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) →
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv g))) := by
    rintro _ _ rfl h; exact h
  exact htr hConeEdge hIsoCone

end

end HigherToposTheory
