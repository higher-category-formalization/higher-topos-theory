module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.RelativeColimitEdgeTransport
public import HigherToposTheory.Chapter5.ArrowEndpointFamilies
public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter6.ProductLimits

import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter3.CatInfinityTriangles
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CoherentCylinder
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.MateTriangles
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# CoCartesian classification and `(co)limit`-preserving subcategory criteria

[HTT Remarks 5.4.7.12 and 5.4.7.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471)
(April 9, 2017, printed pp. 453–454), supplying input criteria for
[HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470).

## Contents

1. **Subcategories of `Cat∞` and Proposition 5.4.7.11 hypotheses**:
   `CatInfinitySubcategory` packages a **replete** subcategory of `catInfinity.{v}` (objects closed
   under categorical equivalence and equivalences between objects included as morphisms — an added
   hypothesis beyond a general HTT §1.2.11 subcategory, needed to transfer membership across fiber
   equivalences; specializing to `largeCatInfinity.{u} = catInfinity.{u + 1}` for `v = u + 1`) and
   constructs its actual simplicial subcomplex
   `CatInfinitySubcategory.subcomplex : catInfinity.{v}.Subcomplex` via `homotopySubcategory`
   (HTT §1.2.11). We formulate hypotheses `(b)`, `(c)`, and the product and Joyal homotopy pullback
   clauses of `(a)` on `CatInfinitySubcategory`, as well as hypotheses `(i)`–`(iii)`
   (`SatisfiesSectionLimitHypotheses`) on a map `p : X ⟶ S`.
2. **HTT Remark 5.4.7.12**:
   Every coCartesian fibration `p : X ⟶ S` is both a categorical fibration (HTT 3.3.1.7) and a
   locally coCartesian fibration (`isLocallyCocartesianFibration_of_isCocartesianFibration`).
   Consequently, any coCartesian fibration whose strict fibers and associated edge functors lie
   in `C` — in particular any coCartesian fibration satisfying the necessary classification
   condition `IsClassifiedByCocartesianFibration p F` for a functor
   `F : S↑ ⟶ C.subcomplex ⊆ catInfinity` (`satisfiesSectionLimitHypotheses_of_classified`) —
   satisfies hypotheses `(i)`–`(iii)` of Proposition 5.4.7.11.
3. **HTT Remark 5.4.7.13 (first bullet)**:
   For any class `𝒦 : ObjectProperty SSet.{v}` of indexing simplicial sets (in particular any
   indexed family `indexedShapes K`), the subcategories `colimitSubcategory 𝒦` and
   `limitSubcategory 𝒦` of ∞-categories admitting `𝒦`-indexed (co)limits and functors preserving
   them satisfy:
   - hypothesis `(b)` (`Fun(Δ¹, X) ∈ C`, and more generally `Fun(A, X) ∈ C`),
   - hypothesis `(c)` (`F : X ⟶ Fun(Δ¹, Y)` lies in `C` iff both endpoint composites
     `X ⟶ Fun({v}, Y) ≃ Y` lie in `C`, and more generally pointwise for `Fun(A, Y)`), and
   - the small-product and Joyal homotopy pullback stability clauses of hypothesis `(a)` (via
     `ProductColimits`, `ProductLimits`, and HTT Lemmas 5.4.5.2 and 5.4.5.3).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial IsFinal quasicategory_op
  exists_edge_of_homotopyCategory_hom pointCotensorNatIso)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe v u w

namespace HigherToposTheory.ColimitPreservingSubcategoryCriteria

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Private universe-polymorphic opposite homotopy helpers -/

private theorem functionSpaceVertex_eq_curry {B X : SSet.{v}} (F : B ⟶ X) :
    functionSpaceVertexEquiv B X F = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ F)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc]

private theorem functorOppositeIso_vertex {B X : SSet.{v}} (F : B ⟶ X) :
    (functorOppositeIso B X).hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv B X F)) =
      functionSpaceVertexEquiv B.op X.op (opFunctor.map F) := by
  let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{v} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let a : (Δ[0] : SSet.{v}) ⟶ (ihom B).obj X := curry (fst B Δ[0] ≫ F)
  let j := (stdSimplex.opIso.{v} ⦋0⦌).inv
  have ha : SSet.yonedaEquiv (j ≫ opFunctor.map a) =
      opObjEquiv.symm (functionSpaceVertexEquiv B X F) := by
    rw [functionSpaceVertex_eq_curry]
    exact LeanFormalizations.Quasicategories.yonedaEquiv_map_op a
  rw [← ha, ← SSet.yonedaEquiv_comp, functionSpaceVertex_eq_curry]
  apply congrArg SSet.yonedaEquiv
  apply uncurry_injective
  change uncurry ((j ≫ opFunctor.map a) ≫ (expComparison opFunctor B).app X) = _
  rw [Category.assoc, uncurry_natural_left, uncurry_natural_left, uncurry_expComparison,
    ← prodComparison_inv_natural_whiskerLeft_assoc, ← Functor.map_comp, ← uncurry_eq,
    uncurry_curry, uncurry_curry, Functor.map_comp,
    ← CartesianMonoidalCategory.prodComparison_fst_assoc, IsIso.inv_hom_id_assoc,
    whiskerLeft_fst_assoc]

private theorem nonempty_iso_of_op {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (i : HomotopyCategory.mk (opObjEquiv.symm x) ≅ HomotopyCategory.mk (opObjEquiv.symm y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨e, he⟩ :
      ∃ e : X.op.Edge (opObjEquiv.symm x) (opObjEquiv.symm y), HomotopyCategory.homMk e = i.hom :=
    exists_edge_of_homotopyCategory_hom i.hom
  let e' : X.Edge y x := Edge.mk (opObjEquiv e.edge)
    (by simp [SSet.δ_opObjEquiv, e.tgt_eq]) (by simp [SSet.δ_opObjEquiv, e.src_eq])
  have h : opEdge e' = e := Edge.ext (Equiv.symm_apply_apply _ _)
  have h' : IsIso (HomotopyCategory.homMk e') := (isIso_homMk_opEdge_iff e').1 (by
    rw [h, he]
    infer_instance)
  exact ⟨(@asIso _ _ _ _ (HomotopyCategory.homMk e') h').symm⟩

private theorem areHomotopic_of_opFunctor_map {C D : SSet.{v}} [D.Quasicategory] {f f' : C ⟶ D}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map f')) : AreHomotopic f f' := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  refine (areHomotopic_iff_nonempty_iso _ _).2 (nonempty_iso_of_op ?_)
  let k := (mapHomotopyCategory (functorOppositeIso C D).inv).mapIso i
  have hk (g : C ⟶ D) : (functorOppositeIso C D).inv.app (op ⦋0⦌)
      (functionSpaceVertexEquiv C.op D.op (opFunctor.map g)) =
        opObjEquiv.symm (functionSpaceVertexEquiv C D g) := by
    rw [← functorOppositeIso_vertex]
    exact ConcreteCategory.congr_hom ((functorOppositeIso C D).hom_inv_id_app (op ⦋0⦌)) _
  exact eqToIso (congrArg HomotopyCategory.mk (hk f).symm) ≪≫ k ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hk f'))

private theorem areHomotopic_opFunctor_map {C D : SSet.{v}} [D.Quasicategory] {f f' : C ⟶ D}
    (h : AreHomotopic f f') : AreHomotopic (opFunctor.map f) (opFunctor.map f') := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  obtain ⟨e, he⟩ :
      ∃ e : ((ihom C).obj D).Edge (functionSpaceVertexEquiv C D f)
        (functionSpaceVertexEquiv C D f'), HomotopyCategory.homMk e = i.hom :=
    exists_edge_of_homotopyCategory_hom i.hom
  have he' : IsIso (HomotopyCategory.homMk (opEdge e)) :=
    (isIso_homMk_opEdge_iff e).2 (by rw [he]; infer_instance)
  let : ((ihom C).obj D).op.Quasicategory := quasicategory_op
  let j : HomotopyCategory.mk (opObjEquiv.symm (functionSpaceVertexEquiv C D f)) ≅
      HomotopyCategory.mk (opObjEquiv.symm (functionSpaceVertexEquiv C D f')) :=
    (@asIso _ _ _ _ (HomotopyCategory.homMk (opEdge e)) he').symm
  let k := (mapHomotopyCategory (functorOppositeIso C D).hom).mapIso j
  refine (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩
  exact eqToIso (congrArg HomotopyCategory.mk (functorOppositeIso_vertex f).symm) ≪≫ k ≪≫
    eqToIso (congrArg HomotopyCategory.mk (functorOppositeIso_vertex f'))

private theorem isLimitDiagram_comp_iff_of_areHomotopic {K D C : SSet.{v}} [C.Quasicategory]
    {f g : D ⟶ C} (h : AreHomotopic f g) (q : simplicialLeftCone K ⟶ D) :
    IsLimitDiagram (q ≫ f) ↔ IsLimitDiagram (q ≫ g) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite, isLimitDiagram_iff_isColimitDiagram_opposite]
  change IsColimitDiagram ((simplicialLeftConeOpIso K).inv ≫ opFunctor.map (q ≫ f)) ↔
    IsColimitDiagram ((simplicialLeftConeOpIso K).inv ≫ opFunctor.map (q ≫ g))
  have hf : (simplicialLeftConeOpIso K).inv ≫ opFunctor.map (q ≫ f) =
      oppositeLimitConeDiagram q ≫ opFunctor.map f := by
    rw [opFunctor.map_comp, ← Category.assoc]
    rfl
  have hg : (simplicialLeftConeOpIso K).inv ≫ opFunctor.map (q ≫ g) =
      oppositeLimitConeDiagram q ≫ opFunctor.map g := by
    rw [opFunctor.map_comp, ← Category.assoc]
    rfl
  rw [hf, hg]
  exact isColimitDiagram_comp_iff_of_areHomotopic (areHomotopic_opFunctor_map h)
    (oppositeLimitConeDiagram q)

/-! ### Section 1: Homotopy category of `Cat∞` and replete subcategories -/

/-- The `CoherentNerveEdge` extracted from an `Edge` of `catInfinity.{v}`. -/
@[expose] def coherentNerveEdgeOfEdge {x y : catInfinity.{v} _⦋0⦌} (e : catInfinity.{v}.Edge x y) :
    CoherentNerveEdge (show catInfinitySimplicial.{v} from catInfinity.vertexEquiv x)
      (catInfinity.vertexEquiv y) :=
  ⟨SSet.yonedaEquiv.symm e.edge,
    by
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact congrArg catInfinity.vertexEquiv e.src_eq,
    by
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact congrArg catInfinity.vertexEquiv e.tgt_eq⟩

/-- The `Edge` of `catInfinity.{v}` associated to a `CoherentNerveEdge` between vertices. -/
@[expose] def edgeOfCoherentNerveEdge {x y : catInfinity.{v} _⦋0⦌}
    (e : CoherentNerveEdge (show catInfinitySimplicial.{v} from catInfinity.vertexEquiv x)
      (catInfinity.vertexEquiv y)) :
    catInfinity.{v}.Edge x y :=
  Edge.mk (SSet.yonedaEquiv e.val)
    (by
      apply catInfinity.vertexEquiv.injective
      change catInfinity.vertexEquiv (catInfinity.{v}.map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv e.val)) = _
      rw [SSet.yonedaEquiv_naturality]
      exact e.property.1)
    (by
      apply catInfinity.vertexEquiv.injective
      change catInfinity.vertexEquiv (catInfinity.{v}.map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv e.val)) = _
      rw [SSet.yonedaEquiv_naturality]
      exact e.property.2)

/-- The functor represented by an edge of `catInfinity.{v}`. -/
@[expose] def edgeFunctor {x y : catInfinity.{v} _⦋0⦌} (e : catInfinity.{v}.Edge x y) :
    (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1 :=
  catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)
    (coherentNerveEdgeOfEdge e)

/-- The edge of `catInfinity.{v}` representing a functor between the quasicategories at `x`
and `y`. -/
@[expose] def edgeOfFunctor {x y : catInfinity.{v} _⦋0⦌}
    (f : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1) :
    catInfinity.{v}.Edge x y :=
  edgeOfCoherentNerveEdge
    ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm f)

@[simp]
theorem edgeFunctor_edgeOfFunctor {x y : catInfinity.{v} _⦋0⦌}
    (f : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1) :
    edgeFunctor (edgeOfFunctor f) = f := by
  unfold edgeFunctor edgeOfFunctor
  have h : coherentNerveEdgeOfEdge (edgeOfCoherentNerveEdge
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm f)) =
      (catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm f := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply _ _
  rw [h, Equiv.apply_symm_apply]

@[simp]
theorem edgeOfFunctor_edgeFunctor {x y : catInfinity.{v} _⦋0⦌} (e : catInfinity.{v}.Edge x y) :
    edgeOfFunctor (edgeFunctor e) = e := by
  apply Edge.ext
  unfold edgeOfFunctor edgeFunctor edgeOfCoherentNerveEdge coherentNerveEdgeOfEdge
  dsimp only
  have h : ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm
      (catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)
        (coherentNerveEdgeOfEdge e))).val = SSet.yonedaEquiv.symm e.edge := by
    rw [Equiv.symm_apply_apply]
    rfl
  exact (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)

private theorem unitHomEquiv_curry'_eq_functionSpaceVertexEquiv
    {C D : SmallQuasicategory.{v}} (f : C.1 ⟶ D.1) :
    SSet.unitHomEquiv (catInfinity.funSpace C D) (curry' ((SSet.uliftFunctor.{v + 1, v}).map f)) =
      functionSpaceVertexEquiv (catInfinity.lift C) (catInfinity.lift D)
        ((SSet.uliftFunctor.{v + 1, v}).map f) := by
  rw [functionSpaceVertex_eq_curry]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  have hcur : SSet.yonedaEquiv.symm (SSet.unitHomEquiv (catInfinity.funSpace C D)
      (curry' ((SSet.uliftFunctor.{v + 1, v}).map f))) =
      CartesianMonoidalCategory.isTerminalTensorUnit.from Δ[0] ≫
        curry' ((SSet.uliftFunctor.{v + 1, v}).map f) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (curry' ((SSet.uliftFunctor.{v + 1, v}).map f)).app (op ⦋0⦌) PUnit.unit =
      SSet.yonedaEquiv (CartesianMonoidalCategory.isTerminalTensorUnit.from Δ[0] ≫
        curry' ((SSet.uliftFunctor.{v + 1, v}).map f))
    rw [SSet.yonedaEquiv_comp]
    congr 1
  rw [hcur, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (catInfinity.lift C ◁ _) ≫
    MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ (catInfinity.lift C)).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map f)) = _
  rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- Any 2-simplex witness `CompStruct e₀₁ e₁₂ e₀₂` in `catInfinity.{v}` implies that
`edgeFunctor e₀₂` is homotopic to `edgeFunctor e₀₁ ≫ edgeFunctor e₁₂`. -/
theorem areHomotopic_of_compStruct {x y z : catInfinity.{v} _⦋0⦌}
    {e₀₁ : catInfinity.{v}.Edge x y} {e₁₂ : catInfinity.{v}.Edge y z}
    {e₀₂ : catInfinity.{v}.Edge x z} (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    AreHomotopic (edgeFunctor e₀₂) (edgeFunctor e₀₁ ≫ edgeFunctor e₁₂) := by
  let σ : (Δ[2] : SSet.{v + 1}) ⟶ catInfinity.{v} := SSet.yonedaEquiv.symm c.simplex
  let b : (∂Δ[2] : SSet.{v + 1}) ⟶ catInfinity.{v} := (boundary 2).ι ≫ σ
  have hface (i : Fin 3) : boundary.ι i ≫ b =
      SSet.yonedaEquiv.symm (catInfinity.{v}.δ i c.simplex) := by
    change boundary.ι i ≫ (boundary 2).ι ≫ σ = _
    rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      SSet.yonedaEquiv.symm c.simplex) = _
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  have hf : boundary.ι 2 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm
        (edgeFunctor e₀₁)).val := by
    rw [hface 2, c.d₂]
    exact congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply
      (coherentNerveEdgeOfEdge e₀₁)).symm
  have hg : boundary.ι 0 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv y) (catInfinity.vertexEquiv z)).symm
        (edgeFunctor e₁₂)).val := by
    rw [hface 0, c.d₀]
    exact congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply
      (coherentNerveEdgeOfEdge e₁₂)).symm
  have hh : boundary.ι 1 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv z)).symm
        (edgeFunctor e₀₂)).val := by
    rw [hface 1, c.d₁]
    exact congrArg Subtype.val ((catInfinity.edgeEquiv _ _).symm_apply_apply
      (coherentNerveEdgeOfEdge e₀₂)).symm
  obtain ⟨e, he⟩ := (catInfinity.exists_twoSimplex_iff b hf hg hh).1 ⟨σ, rfl⟩
  let : (catInfinity.vertexEquiv z).1.Quasicategory := (catInfinity.vertexEquiv z).2
  apply areHomotopic_of_uliftFunctor_map
  rw [Functor.map_comp]
  apply (areHomotopic_iff_nonempty_iso _ _).2
  have h1 := unitHomEquiv_curry'_eq_functionSpaceVertexEquiv (C := catInfinity.vertexEquiv x)
    (D := catInfinity.vertexEquiv z) (edgeFunctor e₀₂)
  have h2 := unitHomEquiv_curry'_eq_functionSpaceVertexEquiv (C := catInfinity.vertexEquiv x)
    (D := catInfinity.vertexEquiv z) (edgeFunctor e₀₁ ≫ edgeFunctor e₁₂)
  let i : HomotopyCategory.mk
      (SSet.unitHomEquiv (catInfinity.funSpace (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv z))
        (curry' ((SSet.uliftFunctor.{v + 1, v}).map (edgeFunctor e₀₂)))) ≅
      HomotopyCategory.mk
      (SSet.unitHomEquiv (catInfinity.funSpace (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv z))
        (curry' ((SSet.uliftFunctor.{v + 1, v}).map (edgeFunctor e₀₁ ≫ edgeFunctor e₁₂)))) :=
    @asIso _ _ _ _ (HomotopyCategory.homMk e) he
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h1.symm) ≪≫ i ≪≫
    eqToIso (congrArg HomotopyCategory.mk h2)⟩

/-- The degenerate identity edge at `x` in `catInfinity.{v}` represents the identity functor
on `catInfinity.vertexEquiv x`. -/
theorem edgeFunctor_id (x : catInfinity.{v} _⦋0⦌) :
    edgeFunctor (Edge.id x) = 𝟙 (catInfinity.vertexEquiv x).1 := by
  let C := catInfinity.vertexEquiv x
  change (catInfinity.homVertexEquiv C C)
    (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{v}) C C
      (coherentNerveEdgeOfEdge (Edge.id x))) = 𝟙 C.1
  rw [coherentNerveEdgeEquiv_apply]
  apply (catInfinity.homVertexEquiv C C).symm.injective
  rw [Equiv.symm_apply_apply]
  change SSet.unitHomEquiv _ _ = SSet.unitHomEquiv _ (catInfinity.homPointEquiv C C (𝟙 C.1))
  rw [catInfinity.homPointEquiv_id]
  congr 1
  let F : cosimplicialThickening.{v + 1}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{v} :=
    SSet.yonedaEquiv (coherentNerveEdgeOfEdge (Edge.id x)).val
  let p0 : cosimplicialThickening.{v + 1}.obj ⦋0⦌ := SimplicialThickening.mk (ULift.up (0 : Fin 1))
  have hF : F = cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1)) ≫ x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (catInfinity.{v}.σ 0 x)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change coherentIntervalPathIso.hom ≫
    LeanFormalizations.Quasicategories.RightMappingComparison.homMap F _ _ = eId SSet.{v + 1} C
  have hcomp := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
    (F := cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1)))
    (G := x)
    (H := F) hF.symm
    (show (cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1))).obj coherentIntervalSource = p0 from rfl)
    (show (cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1))).obj coherentIntervalTarget = p0 from rfl)
    (coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{v}) x).symm
    (coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{v}) x).symm
    ((coherentNerveEdge_source _).symm.trans (coherentNerveEdgeOfEdge (Edge.id x)).property.1)
    ((coherentNerveEdge_target _).symm.trans (coherentNerveEdgeOfEdge (Edge.id x)).property.2)
  rw [← hcomp, ← Category.assoc]
  have h1 : coherentIntervalPathIso.hom ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap
        (cosimplicialThickening.{v + 1}.map (SimplexCategory.σ (0 : Fin 1)))
        (show (cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1))).obj coherentIntervalSource = p0 from rfl)
        (show (cosimplicialThickening.map (SimplexCategory.σ (0 : Fin 1))).obj coherentIntervalTarget = p0 from rfl) =
      eId SSet.{v + 1} p0 := by
    let : Subsingleton (SimplicialThickening.Path p0.as p0.as) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦
        (by decide : ∀ i : Fin 1, 0 < i → ¬ i < 0) i h₀ h₁
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [h1]
  unfold LeanFormalizations.Quasicategories.RightMappingComparison.homMap
  have hmap : eId SSet.{v + 1} p0 ≫ x.map p0 p0 = eId SSet.{v + 1} (x.obj p0) :=
    x.map_id p0
  rw [← Category.assoc, hmap]
  have hobj : x.obj p0 = C :=
    (coherentNerveVertexEquiv_eval (C := catInfinitySimplicial.{v}) x).symm
  have hcast : ∀ (D : SmallQuasicategory.{v}) (hd : x.obj p0 = D),
      eId SSet.{v + 1} (x.obj p0) ≫
        eqToHom (congrArg₂ (fun a b : catInfinitySimplicial.{v} ↦ a ⟶[SSet.{v + 1}] b) hd hd) =
        eId SSet.{v + 1} D := by
    rintro D rfl
    simp
  exact hcast C hobj

/-- Two edges of `catInfinity.{v}` representing the same morphism in its homotopy category
correspond to homotopic functors. -/
theorem areHomotopic_of_homMk_eq {x y : catInfinity.{v} _⦋0⦌}
    {e₁ e₂ : catInfinity.{v}.Edge x y}
    (h : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂) :
    AreHomotopic (edgeFunctor e₁) (edgeFunctor e₂) := by
  obtain ⟨c⟩ := compStruct_of_homMk_comp_eq (e := e₁) (f := Edge.id y) (g := e₂)
    (by rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  have hc := areHomotopic_of_compStruct c
  rw [edgeFunctor_id, Category.comp_id] at hc
  exact hc.symm

/-- Composition of two edges in `catInfinity.{v}.HomotopyCategory` is represented by the
composite of their functors. -/
theorem homMk_edgeOfFunctor_comp {x y z : catInfinity.{v} _⦋0⦌}
    (f : (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1)
    (g : (catInfinity.vertexEquiv y).1 ⟶ (catInfinity.vertexEquiv z).1) :
    HomotopyCategory.homMk (edgeOfFunctor f) ≫ HomotopyCategory.homMk (edgeOfFunctor g) =
      HomotopyCategory.homMk (edgeOfFunctor (f ≫ g)) := by
  let e₀₁ := edgeOfFunctor f
  let e₁₂ := edgeOfFunctor g
  let e₀₂ := edgeOfFunctor (f ≫ g)
  let : (catInfinity.vertexEquiv z).1.Quasicategory := (catInfinity.vertexEquiv z).2
  let faces : Fin 3 → ((Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v}) := fun i ↦
    match i with
    | ⟨0, _⟩ => SSet.yonedaEquiv.symm e₁₂.edge
    | ⟨1, _⟩ => SSet.yonedaEquiv.symm e₀₂.edge
    | ⟨2, _⟩ => SSet.yonedaEquiv.symm e₀₁.edge
  have hδ (k : Fin 2) (u : catInfinity.{v} _⦋1⦌) :
      SSet.yonedaEquiv (stdSimplex.δ k ≫ SSet.yonedaEquiv.symm u) = catInfinity.{v}.δ k u := by
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ k) ≫ SSet.yonedaEquiv.symm u) = _
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  obtain ⟨b, hb⟩ := HigherToposTheory.AdjointFunctorCategories.glueFaces (n := 0) faces (by
    intro j k hj
    fin_cases j <;> fin_cases k
    · exact (lt_irrefl _ hj).elim
    · apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁₂.edge) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₂.edge)
      rw [hδ, hδ]
      exact e₁₂.tgt_eq.trans e₀₂.tgt_eq.symm
    · apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁₂.edge) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₁.edge)
      rw [hδ, hδ]
      exact e₁₂.src_eq.trans e₀₁.tgt_eq.symm
    · exact absurd hj (by decide)
    · exact (lt_irrefl _ hj).elim
    · apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₂.edge) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₀₁.edge)
      rw [hδ, hδ]
      exact e₀₂.src_eq.trans e₀₁.src_eq.symm
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact (lt_irrefl _ hj).elim)
  have hf : boundary.ι 2 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm f).val := by
    rw [hb 2]
    exact Equiv.symm_apply_apply _ _
  have hg : boundary.ι 0 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv y) (catInfinity.vertexEquiv z)).symm g).val := by
    rw [hb 0]
    exact Equiv.symm_apply_apply _ _
  have hh : boundary.ι 1 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv z)).symm
        (f ≫ g)).val := by
    rw [hb 1]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨σ, hσ⟩ := (catInfinity.exists_twoSimplex_iff b hf hg hh).2
    ⟨Edge.id _, by rw [HomotopyCategory.homMk_id]; infer_instance⟩
  have hd (i : Fin 3) : catInfinity.{v}.δ i (SSet.yonedaEquiv σ) =
      SSet.yonedaEquiv (boundary.ι i ≫ b) := by
    rw [← hσ, boundary.ι_ι_assoc]
    change catInfinity.{v}.δ i (SSet.yonedaEquiv σ) =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ σ)
    rw [← SSet.yonedaEquiv_naturality]
    rfl
  let cs : Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [hd 2, hb 2]; exact Equiv.apply_symm_apply _ _)
      (by rw [hd 0, hb 0]; exact Equiv.apply_symm_apply _ _)
      (by rw [hd 1, hb 1]; exact Equiv.apply_symm_apply _ _)
  exact HomotopyCategory.homMk_comp_homMk cs

/-- A **replete** subcategory specification of `catInfinity.{v}` (with `v = u + 1` giving
`largeCatInfinity.{u} = catInfinity.{u + 1}`), consisting of an equivalence-invariant class of
quasicategories and a homotopy-invariant class of functors closed under identities, composition,
and categorical equivalences. Note that repleteness is an added hypothesis beyond a general
HTT §1.2.11 subcategory (needed so that membership transfers across fiber equivalences). -/
structure CatInfinitySubcategory where
  /-- Membership of a quasicategory in the subcategory. -/
  obj : SSet.{v} → Prop
  /-- Membership of a functor in the subcategory. -/
  hom : ∀ {C D : SSet.{v}}, (C ⟶ D) → Prop
  /-- Object membership is invariant under categorical equivalence between quasicategories. -/
  obj_of_categoricalEquivalence :
    ∀ {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D},
      categoricalEquivalences e → obj C → obj D
  /-- Identity functors on objects of the subcategory are morphisms in the subcategory. -/
  hom_id : ∀ (C : SSet.{v}) [C.Quasicategory], obj C → hom (𝟙 C)
  /-- Morphisms of the subcategory are closed under composition. -/
  hom_comp :
    ∀ {C D E : SSet.{v}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
      {f : C ⟶ D} {g : D ⟶ E},
      obj C → obj D → obj E → hom f → hom g → hom (f ≫ g)
  /-- Morphism membership depends only on the homotopy class of a functor. -/
  hom_of_areHomotopic :
    ∀ {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {f g : C ⟶ D},
      obj C → obj D → AreHomotopic f g → hom f → hom g
  /-- Categorical equivalences between objects of the subcategory are morphisms in the
  subcategory. -/
  hom_of_categoricalEquivalence :
    ∀ {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D},
      obj C → obj D → categoricalEquivalences e → hom e

namespace CatInfinitySubcategory

/-- Object membership is invariant in both directions along a categorical equivalence. -/
theorem obj_iff_of_categoricalEquivalence (C : CatInfinitySubcategory.{v})
    {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B}
    (he : categoricalEquivalences e) : C.obj A ↔ C.obj B := by
  refine ⟨C.obj_of_categoricalEquivalence he, fun hB ↦ ?_⟩
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hr : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨e, hr₂, hr₁⟩
  exact C.obj_of_categoricalEquivalence hr hB

section HomotopySubcategoryModel

private structure HomotopySubcat (C : CatInfinitySubcategory.{v}) : Type (v + 1) where
  obj : catInfinity.{v}.HomotopyCategory
  property : C.obj (catInfinity.vertexEquiv (HomotopyCategory.objEquiv obj)).1

private def HomotopySubcat.Hom {C : CatInfinitySubcategory.{v}}
    (X Y : HomotopySubcat C) : Type (v + 1) :=
  { α : X.obj ⟶ Y.obj //
    ∀ e : catInfinity.{v}.Edge (HomotopyCategory.objEquiv X.obj) (HomotopyCategory.objEquiv Y.obj),
      HomotopyCategory.homMk e = α → C.hom (edgeFunctor e) }

private local instance (C : CatInfinitySubcategory.{v}) : Category.{v + 1} (HomotopySubcat C) where
  Hom := HomotopySubcat.Hom
  id X :=
    ⟨𝟙 X.obj, fun e he ↦ by
      let : (catInfinity.vertexEquiv (HomotopyCategory.objEquiv X.obj)).1.Quasicategory :=
        (catInfinity.vertexEquiv (HomotopyCategory.objEquiv X.obj)).2
      have h' : HomotopyCategory.homMk (Edge.id (HomotopyCategory.objEquiv X.obj)) =
          HomotopyCategory.homMk e := by
        rw [HomotopyCategory.homMk_id, he]
        rfl
      have hhom := areHomotopic_of_homMk_eq h'
      rw [edgeFunctor_id] at hhom
      exact C.hom_of_areHomotopic X.property X.property hhom (C.hom_id _ X.property)⟩
  comp {X Y Z} f g :=
    ⟨f.val ≫ g.val, fun e he ↦ by
      let x := HomotopyCategory.objEquiv X.obj
      let y := HomotopyCategory.objEquiv Y.obj
      let z := HomotopyCategory.objEquiv Z.obj
      let : (catInfinity.vertexEquiv x).1.Quasicategory := (catInfinity.vertexEquiv x).2
      let : (catInfinity.vertexEquiv y).1.Quasicategory := (catInfinity.vertexEquiv y).2
      let : (catInfinity.vertexEquiv z).1.Quasicategory := (catInfinity.vertexEquiv z).2
      obtain ⟨e₁, he₁⟩ : ∃ e₁ : catInfinity.{v}.Edge x y, HomotopyCategory.homMk e₁ = f.val :=
        exists_edge_of_homotopyCategory_hom f.val
      obtain ⟨e₂, he₂⟩ : ∃ e₂ : catInfinity.{v}.Edge y z, HomotopyCategory.homMk e₂ = g.val :=
        exists_edge_of_homotopyCategory_hom g.val
      have hf : C.hom (edgeFunctor e₁) := f.property e₁ he₁
      have hg : C.hom (edgeFunctor e₂) := g.property e₂ he₂
      have hcomp : HomotopyCategory.homMk (edgeOfFunctor (edgeFunctor e₁ ≫ edgeFunctor e₂)) =
          HomotopyCategory.homMk e := by
        rw [← homMk_edgeOfFunctor_comp, edgeOfFunctor_edgeFunctor, edgeOfFunctor_edgeFunctor,
          he₁, he₂, he]
      have hhom := areHomotopic_of_homMk_eq hcomp
      rw [edgeFunctor_edgeOfFunctor] at hhom
      exact C.hom_of_areHomotopic X.property Z.property hhom
        (C.hom_comp X.property Y.property Z.property hf hg)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

private def homotopyInclusion (C : CatInfinitySubcategory.{v}) :
    HomotopySubcat C ⥤ catInfinity.{v}.HomotopyCategory where
  obj := HomotopySubcat.obj
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

private local instance (C : CatInfinitySubcategory.{v}) : (homotopyInclusion C).Faithful :=
  ⟨fun h ↦ Subtype.ext h⟩

private theorem homotopyInclusion_obj_injective (C : CatInfinitySubcategory.{v}) :
    Function.Injective (homotopyInclusion C).obj := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  cases h
  rfl

/-- The actual simplicial subcategory of `catInfinity.{v}` (HTT §1.2.11) cut out by `C` via
`homotopySubcategory`. -/
def subcomplex (C : CatInfinitySubcategory.{v}) : catInfinity.{v}.Subcomplex :=
  homotopySubcategory (homotopyInclusion C)

/-- Every `CatInfinitySubcategory` yields a quasicategory inside `catInfinity.{v}`. -/
theorem quasicategory_subcomplex (C : CatInfinitySubcategory.{v}) :
    (C.subcomplex : SSet.{v + 1}).Quasicategory :=
  quasicategory_homotopySubcategory (homotopyInclusion C) (homotopyInclusion_obj_injective C)

/-- A vertex of `catInfinity.{v}` lies in `C.subcomplex` if and only if the quasicategory it
represents satisfies `C.obj`. -/
theorem mem_subcomplex_vertex_iff (C : CatInfinitySubcategory.{v}) (x : catInfinity.{v} _⦋0⦌) :
    x ∈ C.subcomplex.obj (op ⦋0⦌) ↔ C.obj (catInfinity.vertexEquiv x).1 := by
  change (nerveAdjunction.unit.app catInfinity.{v}).app (op ⦋0⦌) x ∈
    (Subcomplex.range (nerveMap (homotopyInclusion C))).obj (op ⦋0⦌) ↔ _
  constructor
  · rintro ⟨r, hr⟩
    have hobj : (r.obj 0).obj = HomotopyCategory.mk x := by
      have h := congrArg (fun a : ComposableArrows catInfinity.{v}.HomotopyCategory 0 ↦ a.obj 0) hr
      have h0 : ((nerveAdjunction.unit.app catInfinity.{v}).app (op ⦋0⦌) x).obj 0 =
          HomotopyCategory.mk x := nerveAdjunction_unit_vertex x
      exact h.trans h0
    have hx : (catInfinity.vertexEquiv (HomotopyCategory.objEquiv (r.obj 0).obj)).1 =
        (catInfinity.vertexEquiv x).1 := by
      rw [hobj]
      rfl
    exact hx ▸ (r.obj 0).property
  · intro hx
    refine ⟨ComposableArrows.mk₀ ⟨HomotopyCategory.mk x, hx⟩, ?_⟩
    exact ComposableArrows.ext₀ (nerveAdjunction_unit_vertex x).symm

/-- An edge of `catInfinity.{v}` lies in `C.subcomplex` if and only if both endpoints belong to
`C` and the functor it represents satisfies `C.hom`. -/
theorem mem_subcomplex_edge_iff (C : CatInfinitySubcategory.{v}) {x y : catInfinity.{v} _⦋0⦌}
    (e : catInfinity.{v}.Edge x y) :
    e.edge ∈ C.subcomplex.obj (op ⦋1⦌) ↔
      C.obj (catInfinity.vertexEquiv x).1 ∧ C.obj (catInfinity.vertexEquiv y).1 ∧
        C.hom (edgeFunctor e) := by
  change (nerveAdjunction.unit.app catInfinity.{v}).app (op ⦋1⦌) e.edge ∈
    (Subcomplex.range (nerveMap (homotopyInclusion C))).obj (op ⦋1⦌) ↔ _
  rw [nerveAdjunction_unit_edge]
  constructor
  · rintro ⟨r, hr⟩
    have h0 : (r.obj 0).obj = HomotopyCategory.mk x := by
      have h := congrArg (fun a : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ a.obj 0) hr
      have hsrc : (ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' e.edge))).obj 0 =
          HomotopyCategory.mk x := congrArg HomotopyCategory.mk e.src_eq
      exact h.trans hsrc
    have h1 : (r.obj 1).obj = HomotopyCategory.mk y := by
      have h := congrArg (fun a : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ a.obj 1) hr
      have htgt : (ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' e.edge))).obj 1 =
          HomotopyCategory.mk y := congrArg HomotopyCategory.mk e.tgt_eq
      exact h.trans htgt
    have hx : C.obj (catInfinity.vertexEquiv x).1 := by
      have hp := (r.obj 0).property
      rwa [h0] at hp
    have hy : C.obj (catInfinity.vertexEquiv y).1 := by
      have hp := (r.obj 1).property
      rwa [h1] at hp
    refine ⟨hx, hy, ?_⟩
    have h0_obj : HomotopyCategory.objEquiv (r.obj 0).obj = x :=
      congrArg HomotopyCategory.objEquiv h0
    have h1_obj : HomotopyCategory.objEquiv (r.obj 1).obj = y :=
      congrArg HomotopyCategory.objEquiv h1
    let e' : catInfinity.{v}.Edge (HomotopyCategory.objEquiv (r.obj 0).obj)
        (HomotopyCategory.objEquiv (r.obj 1).obj) :=
      e.ofEq h0_obj.symm h1_obj.symm
    let arrow : r.obj 0 ⟶ r.obj 1 := r.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    have he' : HomotopyCategory.homMk e' = arrow.val := by
      have hmap := CategoryTheory.Functor.congr_hom hr (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      change arrow.val =
        eqToHom (congrArg (fun a : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ a.obj 0) hr) ≫
        HomotopyCategory.homMk (Edge.mk' e.edge) ≫
        eqToHom (congrArg (fun a : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ a.obj 1) hr).symm at hmap
      rw [hmap]
      have hmk_eq : ∀ {x₀ y₀ : catInfinity.{v} _⦋0⦌} (u : catInfinity.{v}.Edge x₀ y₀)
          {a b : catInfinity.{v}.HomotopyCategory}
          (ha : a = HomotopyCategory.mk (catInfinity.{v}.δ 1 u.edge))
          (hb : b = HomotopyCategory.mk (catInfinity.{v}.δ 0 u.edge))
          (ha' : x₀ = HomotopyCategory.objEquiv a) (hb' : y₀ = HomotopyCategory.objEquiv b),
          HomotopyCategory.homMk (u.ofEq ha' hb') =
            eqToHom ha ≫ HomotopyCategory.homMk (Edge.mk' u.edge) ≫ eqToHom hb.symm := by
        rintro _ _ ⟨edge, rfl, rfl⟩ a b rfl rfl ha' hb'
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg HomotopyCategory.homMk (Edge.ext rfl)
      exact hmk_eq e
        (h0.trans (congrArg HomotopyCategory.mk e.src_eq.symm))
        (h1.trans (congrArg HomotopyCategory.mk e.tgt_eq.symm))
        h0_obj.symm h1_obj.symm
    have hmem := arrow.property e' he'
    have hfin : ∀ {x₀ y₀ : catInfinity.{v} _⦋0⦌} (u : catInfinity.{v}.Edge x₀ y₀)
        {a b : catInfinity.{v} _⦋0⦌} (ha : x₀ = a) (hb : y₀ = b),
        C.hom (edgeFunctor (u.ofEq ha hb)) → C.hom (edgeFunctor u) := by
      rintro _ _ u _ _ rfl rfl hu
      exact hu
    exact hfin e h0_obj.symm h1_obj.symm hmem
  · rintro ⟨hx, hy, hf⟩
    let X : HomotopySubcat C := ⟨HomotopyCategory.mk x, hx⟩
    let Y : HomotopySubcat C := ⟨HomotopyCategory.mk y, hy⟩
    let : (catInfinity.vertexEquiv (HomotopyCategory.objEquiv X.obj)).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (catInfinity.vertexEquiv (HomotopyCategory.objEquiv Y.obj)).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let α : X ⟶ Y :=
      ⟨HomotopyCategory.homMk e, fun e' he' ↦
        C.hom_of_areHomotopic hx hy (areHomotopic_of_homMk_eq he'.symm) hf⟩
    refine ⟨ComposableArrows.mk₁ α, ?_⟩
    rw [nerveMap_app_mk₁]
    rcases e with ⟨edge, rfl, rfl⟩
    exact ComposableArrows.ext₁ rfl rfl (by
      simp only [α, homotopyInclusion, ComposableArrows.mk₁_map, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      apply congrArg HomotopyCategory.homMk
      rfl)

private def edgeOfOrdinalArrow {n : SimplexCategory} {a b : Fin (n.len + 1)} (f : a ⟶ b) :
    ⦋1⦌ ⟶ n :=
  let F := ComposableArrows.mk₁ f
  SimplexCategory.Hom.mk ⟨F.obj, fun _ _ h ↦ leOfHom (F.map (homOfLE h))⟩

private theorem nerve_map_edgeOfOrdinalArrow {A : Type (v + 1)} [Category.{v + 1} A]
    {n : SimplexCategoryᵒᵖ} (σ : (nerve A).obj n) {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) :
    (nerve A).map (edgeOfOrdinalArrow f).op σ = ComposableArrows.mk₁ (σ.map f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  let F : Fin 2 ⥤ Fin (n.unop.len + 1) :=
    (SimplexCategory.toCat.map (edgeOfOrdinalArrow f)).toFunctor
  have h : F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = f :=
    Subsingleton.elim _ _
  change σ.map (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
    𝟙 (σ.obj a) ≫ σ.map f ≫ 𝟙 (σ.obj b)
  simp only [h, Category.id_comp, Category.comp_id]

/-- An `n`-simplex of `catInfinity.{v}` lies in `C.subcomplex` if and only if every `1`-dimensional
face (including degenerate edges on vertices) lies in `C.subcomplex`. -/
theorem mem_subcomplex_iff_edges (C : CatInfinitySubcategory.{v})
    {n : SimplexCategoryᵒᵖ} (x : catInfinity.{v}.obj n) :
    x ∈ C.subcomplex.obj n ↔
      ∀ e : ⦋1⦌ ⟶ n.unop, catInfinity.{v}.map e.op x ∈ C.subcomplex.obj (op ⦋1⦌) := by
  constructor
  · intro hx e
    exact C.subcomplex.map e.op hx
  · intro hx
    let σ : (nerve catInfinity.{v}.HomotopyCategory).obj n :=
      (nerveAdjunction.unit.app catInfinity.{v}).app n x
    have hedge_range : ∀ {a b : Fin (n.unop.len + 1)} (f : a ⟶ b),
        ComposableArrows.mk₁ (σ.map f) ∈
          (Subcomplex.range (nerveMap (homotopyInclusion C))).obj (op ⦋1⦌) := by
      intro a b f
      let e := edgeOfOrdinalArrow f
      have he : (nerveAdjunction.unit.app catInfinity.{v}).app (op ⦋1⦌)
          (catInfinity.{v}.map e.op x) ∈
            (Subcomplex.range (nerveMap (homotopyInclusion C))).obj (op ⦋1⦌) := hx e
      have hnat : (nerveAdjunction.unit.app catInfinity.{v}).app (op ⦋1⦌)
            (catInfinity.{v}.map e.op x) =
          (nerve catInfinity.{v}.HomotopyCategory).map e.op σ :=
        NatTrans.naturality_apply _ _ _
      rw [hnat, nerve_map_edgeOfOrdinalArrow] at he
      exact he
    have hobj : ∀ a : Fin (n.unop.len + 1),
        C.obj (catInfinity.vertexEquiv (HomotopyCategory.objEquiv (σ.obj a))).1 := by
      intro a
      obtain ⟨r, hr⟩ := hedge_range (𝟙 a)
      have h0 : (r.obj 0).obj = σ.obj a :=
        congrArg (fun u : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ u.obj 0) hr
      exact h0 ▸ (r.obj 0).property
    have hmor : ∀ {a b : Fin (n.unop.len + 1)} (f : a ⟶ b)
        (e' : catInfinity.{v}.Edge (HomotopyCategory.objEquiv (σ.obj a))
          (HomotopyCategory.objEquiv (σ.obj b))),
        HomotopyCategory.homMk e' = σ.map f → C.hom (edgeFunctor e') := by
      intro a b f e' he'
      obtain ⟨r, hr⟩ := hedge_range f
      have h0 : (r.obj 0).obj = σ.obj a :=
        congrArg (fun u : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ u.obj 0) hr
      have h1 : (r.obj 1).obj = σ.obj b :=
        congrArg (fun u : ComposableArrows catInfinity.{v}.HomotopyCategory 1 ↦ u.obj 1) hr
      have h0_obj : HomotopyCategory.objEquiv (r.obj 0).obj =
          HomotopyCategory.objEquiv (σ.obj a) := congrArg HomotopyCategory.objEquiv h0
      have h1_obj : HomotopyCategory.objEquiv (r.obj 1).obj =
          HomotopyCategory.objEquiv (σ.obj b) := congrArg HomotopyCategory.objEquiv h1
      let arrow : r.obj 0 ⟶ r.obj 1 := r.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      have hmap := CategoryTheory.Functor.congr_hom hr (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      change arrow.val = eqToHom h0 ≫ σ.map f ≫ eqToHom h1.symm at hmap
      let e'' : catInfinity.{v}.Edge (HomotopyCategory.objEquiv (r.obj 0).obj)
          (HomotopyCategory.objEquiv (r.obj 1).obj) := e'.ofEq h0_obj.symm h1_obj.symm
      have he'' : HomotopyCategory.homMk e'' = arrow.val := by
        rw [hmap, ← he']
        have htr : ∀ {p q : catInfinity.{v}.HomotopyCategory}
            (u : catInfinity.{v}.Edge (HomotopyCategory.objEquiv p) (HomotopyCategory.objEquiv q))
            {p' q' : catInfinity.{v}.HomotopyCategory}
            (hp : p' = p) (hq : q' = q)
            (hp' : HomotopyCategory.objEquiv p = HomotopyCategory.objEquiv p')
            (hq' : HomotopyCategory.objEquiv q = HomotopyCategory.objEquiv q'),
            HomotopyCategory.homMk (u.ofEq hp' hq') =
              eqToHom hp ≫ HomotopyCategory.homMk u ≫ eqToHom hq.symm := by
          rintro p q u _ _ rfl rfl hp' hq'
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl
        exact htr e' h0 h1 h0_obj.symm h1_obj.symm
      have hmem := arrow.property e'' he''
      have hfin : ∀ {x₀ y₀ : catInfinity.{v} _⦋0⦌} (u : catInfinity.{v}.Edge x₀ y₀)
          {x₁ y₁ : catInfinity.{v} _⦋0⦌} (hx₀ : x₀ = x₁) (hy₀ : y₀ = y₁),
          C.hom (edgeFunctor (u.ofEq hx₀ hy₀)) → C.hom (edgeFunctor u) := by
        rintro _ _ u _ _ rfl rfl hu
        exact hu
      exact hfin e' h0_obj.symm h1_obj.symm hmem
    let r : (nerve (HomotopySubcat C)).obj n :=
      { obj a := ⟨σ.obj a, hobj a⟩
        map f := ⟨σ.map f, fun e' he' ↦ hmor f e' he'⟩
        map_id a := Subtype.ext (σ.map_id a)
        map_comp f g := Subtype.ext (σ.map_comp f g) }
    refine ⟨r, ?_⟩
    change r ⋙ homotopyInclusion C = σ
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b f
    simp [r, homotopyInclusion]

end HomotopySubcategoryModel

/-! ### Section 2: Hypotheses of HTT Proposition 5.4.7.11 -/

/-- **HTT Proposition 5.4.7.11(b).** If `X` belongs to `C`, then `Fun(Δ¹, X)` belongs to `C`. -/
@[expose] def SatisfiesArrowObjectCriterion (C : CatInfinitySubcategory.{v}) : Prop :=
  ∀ (X : SSet.{v}) [X.Quasicategory], C.obj X → C.obj (functorSimplicialSet (Δ[1] : SSet.{v}) X)

/-- **HTT Proposition 5.4.7.11(c).** If `X` and `Y` belong to `C`, then a functor
`F : X ⟶ Fun(Δ¹, Y)` is a morphism in `C` if and only if for every vertex `v` of `Δ¹`, the
composite `X ⟶ Fun(Δ¹, Y) ⟶ Fun({v}, Y) ≃ Y` is a morphism in `C`. -/
@[expose] def SatisfiesArrowMorphismCriterion (C : CatInfinitySubcategory.{v}) : Prop :=
  ∀ (X Y : SSet.{v}) [X.Quasicategory] [Y.Quasicategory], C.obj X → C.obj Y →
    ∀ F : X ⟶ functorSimplicialSet (Δ[1] : SSet.{v}) Y,
      C.hom F ↔ ∀ v : (Δ[1] : SSet.{v}) _⦋0⦌, C.hom (F ≫ evalAtVertex v Y)

/-- Small-product stability clause of **HTT Proposition 5.4.7.11(a)**: every small product of
objects in `C` belongs to `C`, its projections are morphisms in `C`, and a functor into the
product is a morphism in `C` if and only if each projected composite is. -/
@[expose] def SatisfiesProductLimitCriterion (C : CatInfinitySubcategory.{v}) : Prop :=
  ∀ (ι : Type v) (X : ι → SSet.{v}) (_ : ∀ i, (X i).Quasicategory),
    (∀ i, C.obj (X i)) →
      C.obj (∏ᶜ X) ∧
      (∀ i, C.hom (Pi.π X i)) ∧
      ∀ (Z : SSet.{v}) [Z.Quasicategory], C.obj Z → ∀ F : Z ⟶ ∏ᶜ X,
        C.hom F ↔ ∀ i, C.hom (F ≫ Pi.π X i)

/-- Joyal homotopy pullback stability clause of **HTT Proposition 5.4.7.11(a)**: for every Joyal
homotopy Cartesian square of quasicategories whose cospan lies in `C`, the homotopy pullback
belongs to `C`, both projections lie in `C`, and a functor into the homotopy pullback lies in
`C` if and only if both composites with the projections lie in `C`. -/
@[expose] def SatisfiesHomotopyPullbackLimitCriterion (C : CatInfinitySubcategory.{v}) : Prop :=
  ∀ {P X B Y : SSet.{v}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y},
    IsJoyalHomotopyCartesian a b p q →
    C.obj X → C.obj B → C.obj Y → C.hom p → C.hom q →
      C.obj P ∧ C.hom a ∧ C.hom b ∧
      ∀ (Z : SSet.{v}) [Z.Quasicategory], C.obj Z → ∀ F : Z ⟶ P,
        C.hom F ↔ C.hom (F ≫ a) ∧ C.hom (F ≫ b)

end CatInfinitySubcategory

/-- The strict fiber `X_s = X ×_S {s}` of a map `p : X ⟶ S` over a vertex `s` of `S`. -/
abbrev fiber {X S : SSet.{v}} (p : X ⟶ S) (s : S _⦋0⦌) : SSet.{v} :=
  pullback p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S)

/-- **HTT Proposition 5.4.7.11, hypotheses (i)–(iii)** for a map `p : X ⟶ S` relative to a
subcategory `C ⊆ Cat∞`:
- `(i)` `p` is a categorical fibration and a locally coCartesian fibration;
- `(ii)` for each vertex `s` of `S`, the fiber `X_s` belongs to `C`;
- `(iii)` for each edge `e : s ⟶ s'` in `S`, every associated edge transport functor
  `X_s ⟶ X_{s'}` is a morphism in `C`. -/
structure SatisfiesSectionLimitHypotheses (C : CatInfinitySubcategory.{v})
    {X S : SSet.{v}} (p : X ⟶ S) : Prop where
  /-- Hypothesis (i), categorical fibration part (HTT §2.2.5). -/
  isCategoricalFibration : SimplicialMap.IsCategoricalFibration p
  /-- Hypothesis (i), locally coCartesian fibration part. -/
  isLocallyCocartesian : IsLocallyCocartesianFibration p
  /-- Hypothesis (ii): every strict vertex fiber belongs to `C`. -/
  fiber_mem : ∀ s : S _⦋0⦌, C.obj (fiber p s)
  /-- Hypothesis (iii): every functor associated to an edge of `S` is a morphism in `C`. -/
  edgeFunctor_mem :
    ∀ (e : (Δ[1] : SSet.{v}) ⟶ S)
      (f : fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶
        fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
      (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f → C.hom f

theorem SatisfiesSectionLimitHypotheses.categoricalFibrations {C : CatInfinitySubcategory.{v}}
    {X S : SSet.{v}} {p : X ⟶ S} (h : SatisfiesSectionLimitHypotheses C p) :
    SSet.categoricalFibrations p :=
  (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p).1 h.isCategoricalFibration

/-! ### Section 3: HTT Remark 5.4.7.12 — CoCartesian fibrations and classification -/

/-- Every coCartesian fibration is a locally coCartesian fibration (HTT Proposition 2.4.2.3(2)). -/
theorem isLocallyCocartesianFibration_of_isCocartesianFibration {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : IsLocallyCocartesianFibration p := by
  refine ⟨SimplicialMap.IsCategoricalFibration.innerFibration hp.isCategoricalFibration, fun e ↦ ?_⟩
  exact (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
      (IsPullback.of_hasPullback p e) ((isCocartesianFibration_iff_shared p).1 hp))

/-- Any two left-associated functors of a coCartesian interval correspondence between
quasicategories are homotopic (dual of HTT Proposition 5.2.1.4). -/
theorem areHomotopic_of_isAssociatedLeft {C D : SSet.{v}} [D.Quasicategory]
    (M : IntervalCorrespondence C D) (hp : IsCocartesianFibration M.projection)
    {f f' : C ⟶ D} (hf : M.IsAssociatedLeft f) (hf' : M.IsAssociatedLeft f') :
    AreHomotopic f f' := by
  let : D.op.Quasicategory := quasicategory_op
  exact areHomotopic_of_opFunctor_map
    (M.opposite.areHomotopic_of_isAssociatedRight (M.isCartesianFibration_opposite_iff.2 hp)
      ((M.isAssociatedRight_opposite_iff f).2 hf)
      ((M.isAssociatedRight_opposite_iff f').2 hf'))

/-- **HTT Remark 5.4.7.12 (direct coCartesian form).** Let `p : X ⟶ S` be a coCartesian
fibration whose strict vertex fibers belong to `C` and such that each edge of `S` admits an
associated functor in `C`. Then `p` satisfies hypotheses `(i)`–`(iii)` of Proposition 5.4.7.11. -/
theorem satisfiesSectionLimitHypotheses_of_isCocartesianFibration (C : CatInfinitySubcategory.{v})
    {X S : SSet.{v}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌, C.obj (fiber p s))
    (hedge : ∀ e : (Δ[1] : SSet.{v}) ⟶ S,
      ∃ f : fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶
        fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
        (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f ∧ C.hom f) :
    SatisfiesSectionLimitHypotheses C p where
  isCategoricalFibration := hp.isCategoricalFibration
  isLocallyCocartesian := isLocallyCocartesianFibration_of_isCocartesianFibration hp
  fiber_mem := hfib
  edgeFunctor_mem e f hf := by
    let : InnerFibration p :=
      SimplicialMap.IsCategoricalFibration.innerFibration hp.isCategoricalFibration
    let : (fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd p _)
    let : (fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd p _)
    obtain ⟨f₀, hf₀, hmem₀⟩ := hedge e
    have hM : IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
      (isLocallyCocartesianFibration_of_isCocartesianFibration hp).isCocartesianFibration_pullback e
    have hhom := areHomotopic_of_isAssociatedLeft (IntervalCorrespondence.ofEdge p e) hM hf₀ hf
    exact C.hom_of_areHomotopic (hfib _) (hfib _) hhom hmem₀

/-- The vertex of `catInfinity.{v}` assigned by a classifying functor `F : S↑ ⟶ catInfinity.{v}`
to a vertex `s` of `S`. -/
abbrev classifiedVertex {S : SSet.{v}}
    (F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) (s : S _⦋0⦌) :
    catInfinity.{v} _⦋0⦌ :=
  F.app (op ⦋0⦌) (ULift.up s)

/-- The edge of `catInfinity.{v}` assigned by `F : S↑ ⟶ catInfinity.{v}` to an edge `e : Δ¹ ⟶ S`. -/
@[expose] def classifiedEdge {S : SSet.{v}}
    (F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    catInfinity.{v}.Edge
      (classifiedVertex F (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      (classifiedVertex F (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  Edge.mk (F.app (op ⦋1⦌) (show ((SSet.uliftFunctor.{v + 1, v}).obj S) _⦋1⦌ from
      ULift.up (SSet.yonedaEquiv e)))
    (by
      let u : ((SSet.uliftFunctor.{v + 1, v}).obj S) _⦋1⦌ := ULift.up (SSet.yonedaEquiv e)
      have h := NatTrans.naturality_apply F (SimplexCategory.δ (1 : Fin 2)).op u
      change catInfinity.{v}.map (SimplexCategory.δ (1 : Fin 2)).op (F.app (op ⦋1⦌) u) = _
      rw [← h]
      apply congrArg (F.app (op ⦋0⦌))
      apply congrArg ULift.up
      change S.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv e) = _
      rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = _
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (e.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective (by decide)))
    (by
      let u : ((SSet.uliftFunctor.{v + 1, v}).obj S) _⦋1⦌ := ULift.up (SSet.yonedaEquiv e)
      have h := NatTrans.naturality_apply F (SimplexCategory.δ (0 : Fin 2)).op u
      change catInfinity.{v}.map (SimplexCategory.δ (0 : Fin 2)).op (F.app (op ⦋1⦌) u) = _
      rw [← h]
      apply congrArg (F.app (op ⦋0⦌))
      apply congrArg ULift.up
      change S.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv e) = _
      rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = _
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (e.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective (by decide)))

/-- The functor `(catInfinity.vertexEquiv (F(e(0)))).1 ⟶ (catInfinity.vertexEquiv (F(e(1)))).1`
encoded by a classifying functor `F : S↑ ⟶ catInfinity.{v}` on an edge `e : Δ¹ ⟶ S`. -/
@[expose] def classifiedEdgeFunctor {S : SSet.{v}}
    (F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (catInfinity.vertexEquiv (classifiedVertex F (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))).1 ⟶
      (catInfinity.vertexEquiv (classifiedVertex F (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))).1 :=
  edgeFunctor (classifiedEdge F e)

/-- Necessary condition for a coCartesian fibration `p : X ⟶ S` to be classified by a functor
`F : S↑ ⟶ catInfinity.{v}`: `p` is a coCartesian fibration equipped with fiberwise categorical
equivalences `φ s : X_s ≃ F(s)` intertwining associated edge transport functors with `F(e)` up to
homotopy over every `1`-simplex `e`. (This is a necessary condition for straightening/unstraightening
classification rather than a full characterization, since it records only `0`- and `1`-simplex data;
theorems below that assume `IsClassifiedByCocartesianFibration p F` are therefore stronger.) -/
structure IsClassifiedByCocartesianFibration {X S : SSet.{v}} (p : X ⟶ S)
    (F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) : Prop where
  /-- The map `p` is a coCartesian fibration. -/
  isCocartesian : IsCocartesianFibration p
  /-- Fiberwise categorical equivalences intertwining associated edge functors with `F(e)`. -/
  exists_fiberEquivs :
    ∃ φ : ∀ s : S _⦋0⦌, fiber p s ⟶ (catInfinity.vertexEquiv (classifiedVertex F s)).1,
      (∀ s : S _⦋0⦌, categoricalEquivalences (φ s)) ∧
      ∀ (e : (Δ[1] : SSet.{v}) ⟶ S)
        (g : fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⟶
          fiber p (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
        (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g →
        AreHomotopic (g ≫ φ (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
          (φ (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫ classifiedEdgeFunctor F e)

/-- **HTT Remark 5.4.7.12.** If `p : X ⟶ S` is a coCartesian fibration satisfying the necessary
classification condition `IsClassifiedByCocartesianFibration p F` for a functor
`F : S↑ ⟶ catInfinity.{v}` that factors through the replete subcategory
`C.subcomplex ⊆ catInfinity.{v}`, then `p` satisfies hypotheses `(i)` through `(iii)` of
Proposition 5.4.7.11. -/
theorem satisfiesSectionLimitHypotheses_of_classified (C : CatInfinitySubcategory.{v})
    {X S : SSet.{v}} {p : X ⟶ S}
    {F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hclass : IsClassifiedByCocartesianFibration p F)
    (hfac : ∃ G : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (C.subcomplex : SSet.{v + 1}),
      G ≫ C.subcomplex.ι = F) :
    SatisfiesSectionLimitHypotheses C p := by
  obtain ⟨G, hG⟩ := hfac
  obtain ⟨φ, hφ, hcomm⟩ := hclass.exists_fiberEquivs
  have hp := hclass.isCocartesian
  let : InnerFibration p :=
    SimplicialMap.IsCategoricalFibration.innerFibration hp.isCategoricalFibration
  have hvertex_mem (s : S _⦋0⦌) :
      C.obj (catInfinity.vertexEquiv (classifiedVertex F s)).1 := by
    apply (C.mem_subcomplex_vertex_iff (classifiedVertex F s)).1
    have hmem : (G.app (op ⦋0⦌) (ULift.up s)).val = classifiedVertex F s := by
      change (G ≫ C.subcomplex.ι).app (op ⦋0⦌) (ULift.up s) = _
      rw [hG]
    exact hmem ▸ (G.app (op ⦋0⦌) (ULift.up s)).property
  have hfib (s : S _⦋0⦌) : C.obj (fiber p s) := by
    let : (fiber p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    let : (catInfinity.vertexEquiv (classifiedVertex F s)).1.Quasicategory :=
      (catInfinity.vertexEquiv (classifiedVertex F s)).2
    exact (C.obj_iff_of_categoricalEquivalence (hφ s)).2 (hvertex_mem s)
  refine satisfiesSectionLimitHypotheses_of_isCocartesianFibration C hp hfib fun e ↦ ?_
  let s₀ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let : (fiber p s₀).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (fiber p s₁).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  let : (catInfinity.vertexEquiv (classifiedVertex F s₀)).1.Quasicategory :=
    (catInfinity.vertexEquiv (classifiedVertex F s₀)).2
  let : (catInfinity.vertexEquiv (classifiedVertex F s₁)).1.Quasicategory :=
    (catInfinity.vertexEquiv (classifiedVertex F s₁)).2
  have hM : IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    (isLocallyCocartesianFibration_of_isCocartesianFibration hp).isCocartesianFibration_pullback e
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft hM
  refine ⟨g, hg, ?_⟩
  have hedge_mem : C.hom (classifiedEdgeFunctor F e) := by
    have hmem_e : (classifiedEdge F e).edge ∈ C.subcomplex.obj (op ⦋1⦌) := by
      let u : ((SSet.uliftFunctor.{v + 1, v}).obj S) _⦋1⦌ := ULift.up (SSet.yonedaEquiv e)
      have hval : (G.app (op ⦋1⦌) u).val = (classifiedEdge F e).edge := by
        change (G ≫ C.subcomplex.ι).app (op ⦋1⦌) u = _
        rw [hG]
        rfl
      exact hval ▸ (G.app (op ⦋1⦌) u).property
    exact ((C.mem_subcomplex_edge_iff (classifiedEdge F e)).1 hmem_e).2.2
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse (φ s₁)).1 (hφ s₁)
  have hr_eq : categoricalEquivalences r :=
    (categoricalEquivalences_iff_exists_inverse r).2 ⟨φ s₁, hr₂, hr₁⟩
  have hφ₀_hom : C.hom (φ s₀) :=
    C.hom_of_categoricalEquivalence (hfib s₀) (hvertex_mem s₀) (hφ s₀)
  have hr_hom : C.hom r :=
    C.hom_of_categoricalEquivalence (hvertex_mem s₁) (hfib s₁) hr_eq
  have hcomp_hom : C.hom ((φ s₀ ≫ classifiedEdgeFunctor F e) ≫ r) :=
    C.hom_comp (hfib s₀) (hvertex_mem s₁) (hfib s₁)
      (C.hom_comp (hfib s₀) (hvertex_mem s₀) (hvertex_mem s₁) hφ₀_hom hedge_mem) hr_hom
  have hhom : AreHomotopic ((φ s₀ ≫ classifiedEdgeFunctor F e) ≫ r) g := by
    have h1 : AreHomotopic ((φ s₀ ≫ classifiedEdgeFunctor F e) ≫ r) ((g ≫ φ s₁) ≫ r) :=
      (hcomm e g hg).symm.comp_right r
    have h2 : AreHomotopic (φ s₁ ≫ r) (𝟙 (fiber p s₁)) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₁
    have h3 : AreHomotopic ((g ≫ φ s₁) ≫ r) g := by
      have h3' := h2.comp_left g
      rw [Category.comp_id] at h3'
      rwa [Category.assoc]
    exact h1.trans h3
  exact C.hom_of_areHomotopic (hfib s₀) (hfib s₁) hhom hcomp_hom

/-- **HTT Remark 5.4.7.12 (biconditional factorization criterion).** Let `p : X ⟶ S` be a
coCartesian fibration satisfying the necessary classification condition
`IsClassifiedByCocartesianFibration p F` for `F : S↑ ⟶ Cat∞`, and let `C` be a replete subcategory
of `Cat∞`. Then `p` satisfies hypotheses `(i)`–`(iii)` of Proposition 5.4.7.11 relative to `C` if
and only if `F` factors through `C.subcomplex ⊆ Cat∞`. -/
theorem satisfiesSectionLimitHypotheses_iff_factors_through_subcomplex
    (C : CatInfinitySubcategory.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    {F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hclass : IsClassifiedByCocartesianFibration p F) :
    SatisfiesSectionLimitHypotheses C p ↔
      ∃ G : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (C.subcomplex : SSet.{v + 1}),
        G ≫ C.subcomplex.ι = F := by
  refine ⟨fun hsat ↦ ?_, satisfiesSectionLimitHypotheses_of_classified C hclass⟩
  obtain ⟨φ, hφ, hcomm⟩ := hclass.exists_fiberEquivs
  have hp := hclass.isCocartesian
  let : InnerFibration p :=
    SimplicialMap.IsCategoricalFibration.innerFibration hp.isCategoricalFibration
  have hle : Subcomplex.range F ≤ C.subcomplex := by
    rintro ⟨m⟩ _ ⟨⟨s⟩, rfl⟩
    apply (C.mem_subcomplex_iff_edges _).2
    intro u
    have hnat : catInfinity.{v}.map u.op (F.app (op m) (ULift.up s)) =
        F.app (op ⦋1⦌) (ULift.up (S.map u.op s)) :=
      (congrArg (fun g ↦ g (ULift.up s)) (F.naturality u.op)).symm
    rw [hnat]
    let e : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (S.map u.op s)
    have hval : F.app (op ⦋1⦌) (ULift.up (S.map u.op s)) = (classifiedEdge F e).edge := by
      change F.app (op ⦋1⦌) (ULift.up (S.map u.op s)) =
        F.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (S.map u.op s))))
      rw [Equiv.apply_symm_apply]
    rw [hval, C.mem_subcomplex_edge_iff]
    let s₀ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let s₁ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    let : (fiber p s₀).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    let : (fiber p s₁).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
    let : (catInfinity.vertexEquiv (classifiedVertex F s₀)).1.Quasicategory :=
      (catInfinity.vertexEquiv (classifiedVertex F s₀)).2
    let : (catInfinity.vertexEquiv (classifiedVertex F s₁)).1.Quasicategory :=
      (catInfinity.vertexEquiv (classifiedVertex F s₁)).2
    have hv₀ : C.obj (catInfinity.vertexEquiv (classifiedVertex F s₀)).1 :=
      (C.obj_iff_of_categoricalEquivalence (hφ s₀)).1 (hsat.fiber_mem s₀)
    have hv₁ : C.obj (catInfinity.vertexEquiv (classifiedVertex F s₁)).1 :=
      (C.obj_iff_of_categoricalEquivalence (hφ s₁)).1 (hsat.fiber_mem s₁)
    refine ⟨hv₀, hv₁, ?_⟩
    have hM : IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
      (isLocallyCocartesianFibration_of_isCocartesianFibration hp).isCocartesianFibration_pullback e
    obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft hM
    have hg_hom : C.hom g := hsat.edgeFunctor_mem e g hg
    obtain ⟨l, hl₁, hl₂⟩ := (categoricalEquivalences_iff_exists_inverse (φ s₀)).1 (hφ s₀)
    have hl_eq : categoricalEquivalences l :=
      (categoricalEquivalences_iff_exists_inverse l).2 ⟨φ s₀, hl₂, hl₁⟩
    have hl_hom : C.hom l :=
      C.hom_of_categoricalEquivalence hv₀ (hsat.fiber_mem s₀) hl_eq
    have hφ₁_hom : C.hom (φ s₁) :=
      C.hom_of_categoricalEquivalence (hsat.fiber_mem s₁) hv₁ (hφ s₁)
    have hcomp_hom : C.hom (l ≫ g ≫ φ s₁) :=
      C.hom_comp hv₀ (hsat.fiber_mem s₀) hv₁ hl_hom
        (C.hom_comp (hsat.fiber_mem s₀) (hsat.fiber_mem s₁) hv₁ hg_hom hφ₁_hom)
    have hhom : AreHomotopic (l ≫ g ≫ φ s₁) (classifiedEdgeFunctor F e) := by
      have h1 : AreHomotopic (l ≫ g ≫ φ s₁) (l ≫ φ s₀ ≫ classifiedEdgeFunctor F e) :=
        (hcomm e g hg).comp_left l
      have h2 : AreHomotopic (l ≫ φ s₀) (𝟙 (catInfinity.vertexEquiv (classifiedVertex F s₀)).1) :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hl₂
      have h3 : AreHomotopic (l ≫ φ s₀ ≫ classifiedEdgeFunctor F e)
          (classifiedEdgeFunctor F e) := by
        have h3' := h2.comp_right (classifiedEdgeFunctor F e)
        rw [Category.id_comp] at h3'
        rwa [← Category.assoc]
      exact h1.trans h3
    exact C.hom_of_areHomotopic hv₀ hv₁ hhom hcomp_hom
  exact ⟨Subcomplex.lift F hle, Subcomplex.lift_ι F hle⟩

/-- The constant product projection `X ⊗ S ⟶ S` is a coCartesian fibration whenever `X` is a
quasicategory. -/
theorem isCocartesianFibration_productSnd (X S : SSet.{v}) [X.Quasicategory] :
    IsCocartesianFibration (snd X S) := by
  let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{v} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let : X.op.Quasicategory := quasicategory_op
  let e : (X ⊗ S).op ≅ X.op ⊗ S.op := prodComparisonIso opFunctor X S
  have hcart : IsCartesianFibration (snd X.op S.op) :=
    ParametrizedFatUndercategory.isCartesianFibration_productSnd X.op S.op
  have he : e.hom ≫ snd X.op S.op = opFunctor.map (snd X S) :=
    CartesianMonoidalCategory.prodComparison_snd opFunctor X S
  change IsCartesianFibration (opFunctor.map (snd X S))
  rw [← he]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso e.hom) hcart

private theorem isCocartesianEdge_productSnd_const {X S : SSet.{v}} [X.Quasicategory]
    (x : X _⦋0⦌) (f : (Δ[1] : SSet.{v}) ⟶ S) :
    IsCocartesianEdge (snd X S) (lift (SSet.const x) f) := by
  let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{v} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let : X.op.Quasicategory := quasicategory_op
  let e : (X ⊗ S).op ≅ X.op ⊗ S.op := prodComparisonIso opFunctor X S
  have he_snd : e.hom ≫ snd X.op S.op = opFunctor.map (snd X S) :=
    CartesianMonoidalCategory.prodComparison_snd opFunctor X S
  have he_fst : e.hom ≫ fst X.op S.op = opFunctor.map (fst X S) :=
    CartesianMonoidalCategory.prodComparison_fst opFunctor X S
  let u : (Δ[1] : SSet.{v}) ⟶ (X ⊗ S).op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (lift (SSet.const x) f)
  change IsCartesianEdge (opFunctor.map (snd X S)) u
  have hcart : IsCartesianEdge (snd X.op S.op) (u ≫ e.hom) := by
    apply (ParametrizedFatUndercategory.isCartesianEdge_productSnd_iff (u ≫ e.hom)).2
    have hfst : u ≫ e.hom ≫ fst X.op S.op = SSet.const (opObjEquiv.symm x) := by
      rw [he_fst]
      dsimp only [u]
      rw [Category.assoc, ← opFunctor.map_comp, lift_fst]
      ext n a
      rfl
    have hedge : SSet.yonedaEquiv ((u ≫ e.hom) ≫ fst X.op S.op) =
        (Edge.id (opObjEquiv.symm x)).edge := by
      rw [Category.assoc, hfst]
      change X.op.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (opObjEquiv.symm x) =
        X.op.map (SimplexCategory.σ (0 : Fin 1)).op (opObjEquiv.symm x)
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by decide
      rw [hσ]
    rw [hedge]
    have : IsIso (HomotopyCategory.homMk (Edge.id (opObjEquiv.symm x))) := by
      rw [HomotopyCategory.homMk_id]
      infer_instance
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      ((isIso_homMk_iff_nonempty_invStruct (Edge.id (opObjEquiv.symm x))).1 this |>.map
        fun I ↦ I.ofEq rfl)
  have hpb : IsPullback e.hom (opFunctor.map (snd X S)) (snd X.op S.op) (𝟙 S.op) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, he_snd]⟩
  exact isCartesianEdge_of_isPullback hpb u hcart

/-- The constant projection `X ⊗ S ⟶ S` is classified by the constant functor at `X` into
`catInfinity.{v}`. -/
theorem isClassifiedByCocartesianFibration_productSnd (X S : SSet.{v}) [X.Quasicategory] :
    IsClassifiedByCocartesianFibration (snd X S)
      (SSet.const (catInfinity.vertexEquiv.symm ⟨X, inferInstance⟩) :
        (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) := by
  let x₀ : catInfinity.{v} _⦋0⦌ := catInfinity.vertexEquiv.symm ⟨X, inferInstance⟩
  let F : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v} := SSet.const x₀
  have hv (s : S _⦋0⦌) : classifiedVertex F s = x₀ := by
    simp [F, classifiedVertex, SSet.const_app]
  have hX (s : S _⦋0⦌) : (catInfinity.vertexEquiv (classifiedVertex F s)).1 = X := by
    rw [hv s, Equiv.apply_symm_apply]
  refine ⟨isCocartesianFibration_productSnd X S, ?_⟩
  let φ (s : S _⦋0⦌) : fiber (snd X S) s ⟶ (catInfinity.vertexEquiv (classifiedVertex F s)).1 :=
    (ParametrizedFatUndercategory.constantShapeVertexIso X
      (SSet.const s : (Δ[0] : SSet.{v}) ⟶ S)).hom ≫ eqToHom (hX s).symm
  refine ⟨φ, fun s ↦ categoricalEquivalences.of_isIso (φ s), fun e g hg ↦ ?_⟩
  let s₀ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hcl : classifiedEdgeFunctor F e =
      eqToHom ((hX s₀).trans (hX s₁).symm) := by
    unfold classifiedEdgeFunctor
    have h1 : classifiedEdge F e =
        (Edge.id x₀).ofEq (hv s₀).symm (hv s₁).symm := by
      apply Edge.ext
      change catInfinity.{v}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x₀ =
        catInfinity.{v}.map (SimplexCategory.σ (0 : Fin 1)).op x₀
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by decide
      rw [hσ]
    have hEq (u₀ u₁ : catInfinity.{v} _⦋0⦌) (hu₀ : u₀ = x₀) (hu₁ : u₁ = x₀) :
        edgeFunctor ((Edge.id x₀).ofEq hu₀.symm hu₁.symm) =
          eqToHom (congrArg (fun u : catInfinity.{v} _⦋0⦌ ↦ (catInfinity.vertexEquiv u).1)
            (hu₀.trans hu₁.symm)) := by
      subst hu₀ hu₁
      rw [show (Edge.id x₀).ofEq rfl rfl = Edge.id x₀ from Edge.ext rfl]
      exact edgeFunctor_id x₀
    rw [h1, hEq _ _ (hv s₀) (hv s₁)]
  let M := IntervalCorrespondence.ofEdge (snd X S) e
  have hM : IsCocartesianFibration M.projection :=
    (isLocallyCocartesianFibration_of_isCocartesianFibration
      (isCocartesianFibration_productSnd X S)).isCocartesianFibration_pullback e
  let g₀ : fiber (snd X S) s₀ ⟶ fiber (snd X S) s₁ :=
    (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s₀ : Δ[0] ⟶ S)).hom ≫
      (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s₁ : Δ[0] ⟶ S)).inv
  have h0_eq : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const s₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact congrArg (e.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective (by decide))
  have h1_eq : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const s₁ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact congrArg (e.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective (by decide))
  have hg₀ : M.IsAssociatedLeft g₀ := by
    let H : fiber (snd X S) s₀ ⊗ (Δ[1] : SSet.{v}) ⟶ M.total :=
      pullback.lift
        (lift (fst _ _ ≫ (ParametrizedFatUndercategory.constantShapeVertexIso X
            (SSet.const s₀ : Δ[0] ⟶ S)).hom)
          (snd _ _ ≫ e))
        (snd _ _)
        (by simp)
    have hedge_inv_fst (i : Fin 2) :
        (SimplicialCorrespondence.edgeEndpointFiberIso (snd X S) e i).inv ≫
          pullback.fst (pullback.snd (snd X S) e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.fst (snd X S) e = pullback.fst (snd X S) _ := by
      rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (snd X S) e i,
        Iso.inv_hom_id_assoc]
    have hedge_inv_snd (i : Fin 2) :
        (SimplicialCorrespondence.edgeEndpointFiberIso (snd X S) e i).inv ≫
          pullback.fst (pullback.snd (snd X S) e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.snd (snd X S) e = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      rw [pullback.condition, ← Category.assoc, SSet.comp_const]
    have hconst_iso_hom (s : S _⦋0⦌) :
        (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s : Δ[0] ⟶ S)).hom =
          pullback.fst (snd X S) (SSet.const s) ≫ fst X S := rfl
    have hconst_iso_inv_fst (s : S _⦋0⦌) :
        (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s : Δ[0] ⟶ S)).inv ≫
          pullback.fst (snd X S) (SSet.const s) ≫ fst X S = 𝟙 X := by
      rw [← hconst_iso_hom s, Iso.inv_hom_id]
    refine ⟨⟨H, ?_, ?_, ?_⟩, ?_⟩
    · exact pullback.lift_snd _ _ _
    · apply pullback.hom_ext
      · change IntervalCorrespondence.intervalFace (fiber (snd X S) s₀) 0 ≫ H ≫
            pullback.fst (snd X S) e =
          (SimplicialCorrespondence.edgeEndpointFiberIso (snd X S) e 0).inv ≫
            pullback.fst _ _ ≫ pullback.fst (snd X S) e
        rw [hedge_inv_fst 0]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [H, IntervalCorrespondence.intervalFace, Category.assoc, pullback.lift_fst,
            lift_fst, lift_fst_assoc, Category.id_comp, hconst_iso_hom]
          rfl
        · simp only [H, IntervalCorrespondence.intervalFace, Category.assoc, pullback.lift_fst,
            lift_snd, lift_snd_assoc, SSet.const_comp]
          have hcond : pullback.fst (snd X S) (SSet.const s₀ : Δ[0] ⟶ S) ≫ snd X S =
              SSet.const s₀ := by
            rw [pullback.condition, SSet.comp_const]
          exact hcond.symm
      · change IntervalCorrespondence.intervalFace (fiber (snd X S) s₀) 0 ≫ H ≫
            pullback.snd (snd X S) e =
          (SimplicialCorrespondence.edgeEndpointFiberIso (snd X S) e 0).inv ≫
            pullback.fst _ _ ≫ pullback.snd (snd X S) e
        rw [hedge_inv_snd 0]
        simp only [H, IntervalCorrespondence.intervalFace, pullback.lift_snd, lift_snd]
    · apply pullback.hom_ext
      · change IntervalCorrespondence.intervalFace (fiber (snd X S) s₀) 1 ≫ H ≫
            pullback.fst (snd X S) e =
          g₀ ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (snd X S) e 1).inv ≫
            pullback.fst _ _ ≫ pullback.fst (snd X S) e
        rw [hedge_inv_fst 1]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [H, g₀, IntervalCorrespondence.intervalFace, Category.assoc, pullback.lift_fst,
            lift_fst, lift_fst_assoc, Category.id_comp]
          change (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s₀)).hom =
            (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s₀)).hom ≫
            (ParametrizedFatUndercategory.constantShapeVertexIso X (SSet.const s₁)).inv ≫
            pullback.fst (snd X S) (SSet.const s₁) ≫ fst X S
          rw [hconst_iso_inv_fst, Category.comp_id]
        · simp only [H, g₀, IntervalCorrespondence.intervalFace, Category.assoc, pullback.lift_fst,
            lift_snd, lift_snd_assoc, SSet.const_comp]
          have hcond : pullback.fst (snd X S) (SSet.const s₁ : Δ[0] ⟶ S) ≫ snd X S =
              SSet.const s₁ := by
            rw [pullback.condition, SSet.comp_const]
          rw [hcond, SSet.comp_const, SSet.comp_const]
      · change IntervalCorrespondence.intervalFace (fiber (snd X S) s₀) 1 ≫ H ≫
            pullback.snd (snd X S) e =
          g₀ ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (snd X S) e 1).inv ≫
            pullback.fst _ _ ≫ pullback.snd (snd X S) e
        rw [hedge_inv_snd 1, SSet.comp_const]
        simp only [H, IntervalCorrespondence.intervalFace, pullback.lift_snd, lift_snd]
    · intro x
      have hfst : (IntervalCorrespondence.intervalEdge x ≫ H) ≫ pullback.fst (snd X S) e =
          lift (SSet.const (((ParametrizedFatUndercategory.constantShapeVertexIso X
            (SSet.const s₀ : Δ[0] ⟶ S)).hom).app (op ⦋0⦌) x)) e := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [H, IntervalCorrespondence.intervalEdge, Category.assoc, pullback.lift_fst,
            lift_fst]
          rw [lift_fst_assoc, SSet.const_comp]
          rfl
        · simp only [H, IntervalCorrespondence.intervalEdge, Category.assoc, pullback.lift_fst,
            lift_snd]
          rw [lift_snd_assoc, Category.id_comp]
      have hcoc := isCocartesianEdge_productSnd_const
        (((ParametrizedFatUndercategory.constantShapeVertexIso X
          (SSet.const s₀ : Δ[0] ⟶ S)).hom).app (op ⦋0⦌) x) e
      rw [← hfst] at hcoc
      exact isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback (snd X S) e) _ hcoc
  let : (fiber (snd X S) s₁).Quasicategory :=
    letI : InnerFibration (snd X S) :=
      SimplicialMap.IsCategoricalFibration.innerFibration
        (isCocartesianFibration_productSnd X S).isCategoricalFibration
    quasicategory_of_innerFibration (pullback.snd (snd X S) _)
  have hgg₀ : AreHomotopic g g₀ := areHomotopic_of_isAssociatedLeft M hM hg hg₀
  have hEq : g₀ ≫ φ s₁ = φ s₀ ≫ classifiedEdgeFunctor F e := by
    rw [hcl]
    simp only [g₀, φ, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans]
  simpa only [hEq] using hgg₀.comp_right (φ s₁)

/-- **HTT Remark 5.4.7.12 (constant coCartesian fibration corollary).** If `X` is a quasicategory
in `C`, then the constant projection `snd X S : X ⊗ S ⟶ S` satisfies hypotheses `(i)`–`(iii)` of
Proposition 5.4.7.11. -/
theorem satisfiesSectionLimitHypotheses_productSnd (C : CatInfinitySubcategory.{v})
    (X S : SSet.{v}) [X.Quasicategory] (hX : C.obj X) :
    SatisfiesSectionLimitHypotheses C (snd X S) := by
  let x₀ : catInfinity.{v} _⦋0⦌ := catInfinity.vertexEquiv.symm ⟨X, inferInstance⟩
  have hx₀ : x₀ ∈ C.subcomplex.obj (op ⦋0⦌) :=
    (C.mem_subcomplex_vertex_iff x₀).2 (by simpa [x₀] using hX)
  exact satisfiesSectionLimitHypotheses_of_classified C
    (isClassifiedByCocartesianFibration_productSnd X S)
    ⟨SSet.const ⟨x₀, hx₀⟩, by rw [SSet.const_comp]; rfl⟩

/-! ### Section 4: Limit-preserving and colimit-preserving subcategories & Hypotheses (b)–(c) -/

/-- The class of simplicial sets spanned by an indexed family `{K_α}_{α ∈ A}`, as in
HTT Remark 5.4.7.13 (first bullet). -/
@[expose] def indexedShapes {ι : Type w} (K : ι → SSet.{v}) : ObjectProperty SSet.{v} :=
  fun X ↦ ∃ α : ι, X = K α

/-- Every diagram indexed by a shape in `𝒦` extends to a limit diagram in `C`. -/
@[expose] def AdmitsLimitsIndexedBy (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) : Prop :=
  ∀ ⦃K : SSet.{v}⦄, 𝒦 K → ∀ d : K ⟶ C, ∃ q : simplicialLeftCone K ⟶ C,
    simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q

/-- The functor `f : C ⟶ D` preserves every limit diagram indexed by a shape in `𝒦`. -/
@[expose] def PreservesLimitsIndexedBy (𝒦 : ObjectProperty SSet.{v}) {C D : SSet.{v}}
    (f : C ⟶ D) : Prop :=
  ∀ ⦃K : SSet.{v}⦄, 𝒦 K → ∀ q : simplicialLeftCone K ⟶ C,
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

theorem PreservesLimitsIndexedBy.id (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) :
    PreservesLimitsIndexedBy 𝒦 (𝟙 C) := fun K _ q hq ↦
  (congrArg (IsLimitDiagram (K := K)) (Category.comp_id q)).mpr hq

theorem PreservesLimitsIndexedBy.comp {𝒦 : ObjectProperty SSet.{v}} {C D E : SSet.{v}}
    {f : C ⟶ D} {g : D ⟶ E} (hf : PreservesLimitsIndexedBy 𝒦 f)
    (hg : PreservesLimitsIndexedBy 𝒦 g) : PreservesLimitsIndexedBy 𝒦 (f ≫ g) :=
  fun K hK q hq ↦ (congrArg (IsLimitDiagram (K := K)) (Category.assoc q f g)).mp
    (hg hK _ (hf hK q hq))

theorem PreservesLimitsIndexedBy.of_areHomotopic {𝒦 : ObjectProperty SSet.{v}}
    {C D : SSet.{v}} [D.Quasicategory] {f g : C ⟶ D} (h : AreHomotopic f g)
    (hf : PreservesLimitsIndexedBy 𝒦 f) : PreservesLimitsIndexedBy 𝒦 g :=
  fun _ hK q hq ↦ (isLimitDiagram_comp_iff_of_areHomotopic h q).1 (hf hK q hq)

theorem PreservesLimitsIndexedBy.of_categoricalEquivalences (𝒦 : ObjectProperty SSet.{v})
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) : PreservesLimitsIndexedBy 𝒦 e :=
  fun _ _ q hq ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq

theorem AdmitsLimitsIndexedBy.of_categoricalEquivalences {𝒦 : ObjectProperty SSet.{v}}
    {P P' : SSet.{v}} [P.Quasicategory] [P'.Quasicategory] {e : P ⟶ P'}
    (he : categoricalEquivalences e) (hP : AdmitsLimitsIndexedBy 𝒦 P) :
    AdmitsLimitsIndexedBy 𝒦 P' := by
  let : P.op.Quasicategory := quasicategory_op
  let : P'.op.Quasicategory := quasicategory_op
  have heOp : categoricalEquivalences (opFunctor.map e) := (categoricalEquivalences_op_iff e).2 he
  intro K hK d
  have hPop : AdmitsColimitsIndexedBy (fun L ↦ L = K.op) P.op := by
    rintro L rfl d'
    let d₀ : K ⟶ P := SSet.opEquivalence.fullyFaithfulFunctor.preimage d'
    obtain ⟨q, hq, hlim⟩ := hP hK d₀
    refine ⟨oppositeLimitConeDiagram q, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim⟩
    change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
      opFunctor.map q = d'
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← opFunctor.map_comp, hq]
    exact SSet.opEquivalence.fullyFaithfulFunctor.map_preimage d'
  obtain ⟨c, hc, hcol⟩ :=
    AdmitsColimitsIndexedBy.of_categoricalEquivalences heOp hPop (K := K.op) rfl (opFunctor.map d)
  let q : simplicialLeftCone K ⟶ P' :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
  have hqOp : oppositeLimitConeDiagram q = c := by
    change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map q = c
    rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
  refine ⟨q, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hqOp.symm ▸ hcol)⟩
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) = opFunctor.map d
  rw [opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
  exact (congrArg (simplicialRightConeDiagram.app K.op ≫ ·) hqOp).trans hc

/-- **HTT Remark 5.4.7.13 (first bullet, colimit version):** the subcategory of `Cat∞` whose
objects are ∞-categories admitting `𝒦`-indexed colimits and whose morphisms are functors
preserving `𝒦`-indexed colimits. -/
@[expose] def colimitSubcategory (𝒦 : ObjectProperty SSet.{v}) : CatInfinitySubcategory.{v} where
  obj := AdmitsColimitsIndexedBy 𝒦
  hom := PreservesColimitsIndexedBy 𝒦
  obj_of_categoricalEquivalence he h := AdmitsColimitsIndexedBy.of_categoricalEquivalences he h
  hom_id C _ _ := PreservesColimitsIndexedBy.id 𝒦 C
  hom_comp _ _ _ hf hg := hf.comp hg
  hom_of_areHomotopic _ _ h hf := hf.of_areHomotopic h
  hom_of_categoricalEquivalence _ _ he :=
    PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 he

/-- **HTT Remark 5.4.7.13 (first bullet, limit version):** the subcategory of `Cat∞` whose
objects are ∞-categories admitting `𝒦`-indexed limits and whose morphisms are functors
preserving `𝒦`-indexed limits. -/
@[expose] def limitSubcategory (𝒦 : ObjectProperty SSet.{v}) : CatInfinitySubcategory.{v} where
  obj := AdmitsLimitsIndexedBy 𝒦
  hom := PreservesLimitsIndexedBy 𝒦
  obj_of_categoricalEquivalence he h := AdmitsLimitsIndexedBy.of_categoricalEquivalences he h
  hom_id C _ _ := PreservesLimitsIndexedBy.id 𝒦 C
  hom_comp _ _ _ hf hg := hf.comp hg
  hom_of_areHomotopic _ _ h hf := hf.of_areHomotopic h
  hom_of_categoricalEquivalence _ _ he :=
    PreservesLimitsIndexedBy.of_categoricalEquivalences 𝒦 he

/-! #### Hypotheses (b) and (c) for arbitrary functor quasicategories `Fun(A, X)` and `Fun(Δ¹, X)` -/

/-- If `X` admits `𝒦`-indexed colimits, then `Fun(A, X)` admits `𝒦`-indexed colimits for every
simplicial set `A` (HTT Corollary 5.1.2.3). -/
theorem admitsColimitsIndexedBy_functorSimplicialSet {𝒦 : ObjectProperty SSet.{v}}
    (A : SSet.{v}) {X : SSet.{v}} [X.Quasicategory] (hX : AdmitsColimitsIndexedBy 𝒦 X) :
    AdmitsColimitsIndexedBy 𝒦 (functorSimplicialSet A X) := fun _ hK d ↦
  exists_colimitDiagram_functorSimplicialSet d fun a ↦ hX hK (d ≫ evalAtVertex a X)

/-- If `Y` admits `𝒦`-indexed colimits, then a functor `F : X ⟶ Fun(A, Y)` preserves
`𝒦`-indexed colimits if and only if each vertex evaluation `F ≫ evalAtVertex a Y` preserves
`𝒦`-indexed colimits (HTT Corollary 5.1.2.3). -/
theorem preservesColimitsIndexedBy_functorSimplicialSet_iff {𝒦 : ObjectProperty SSet.{v}}
    {A X Y : SSet.{v}} [Y.Quasicategory] (hY : AdmitsColimitsIndexedBy 𝒦 Y)
    (F : X ⟶ functorSimplicialSet A Y) :
    PreservesColimitsIndexedBy 𝒦 F ↔
      ∀ a : A _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (F ≫ evalAtVertex a Y) := by
  constructor
  · intro hF a K hK q hq
    have hqF := hF hK q hq
    have hiff := isColimitDiagram_functorSimplicialSet_iff (q ≫ F) fun b ↦
      hY hK ((simplicialRightConeDiagram.app K ≫ (q ≫ F)) ≫ evalAtVertex b Y)
    rw [← Category.assoc]
    exact hiff.1 hqF a
  · intro hF K hK q hq
    have hiff := isColimitDiagram_functorSimplicialSet_iff (q ≫ F) fun b ↦
      hY hK ((simplicialRightConeDiagram.app K ≫ (q ≫ F)) ≫ evalAtVertex b Y)
    exact hiff.2 fun a ↦ by
      rw [Category.assoc]
      exact hF a hK q hq

/-- If `X` admits `𝒦`-indexed limits, then `Fun(A, X)` admits `𝒦`-indexed limits for every
simplicial set `A` (dual of HTT Corollary 5.1.2.3). -/
theorem admitsLimitsIndexedBy_functorSimplicialSet {𝒦 : ObjectProperty SSet.{v}}
    (A : SSet.{v}) {X : SSet.{v}} [X.Quasicategory] (hX : AdmitsLimitsIndexedBy 𝒦 X) :
    AdmitsLimitsIndexedBy 𝒦 (functorSimplicialSet A X) := fun _ hK d ↦ by
  obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram d fun a ↦ hX hK (d ≫ evalAtVertex a X)
  exact ⟨c, hc, hlim⟩

/-- If `Y` admits `𝒦`-indexed limits, then a functor `F : X ⟶ Fun(A, Y)` preserves
`𝒦`-indexed limits if and only if each vertex evaluation `F ≫ evalAtVertex a Y` preserves
`𝒦`-indexed limits (dual of HTT Corollary 5.1.2.3). -/
theorem preservesLimitsIndexedBy_functorSimplicialSet_iff {𝒦 : ObjectProperty SSet.{v}}
    {A X Y : SSet.{v}} [Y.Quasicategory] (hY : AdmitsLimitsIndexedBy 𝒦 Y)
    (F : X ⟶ functorSimplicialSet A Y) :
    PreservesLimitsIndexedBy 𝒦 F ↔
      ∀ a : A _⦋0⦌, PreservesLimitsIndexedBy 𝒦 (F ≫ evalAtVertex a Y) := by
  constructor
  · intro hF a K hK q hq
    have hqF := hF hK q hq
    have hiff := isLimitDiagram_functor_iff (q ≫ F) fun b ↦
      hY hK ((simplicialLeftConeDiagram.app K ≫ (q ≫ F)) ≫ evalAtVertex b Y)
    rw [← Category.assoc]
    exact hiff.1 hqF a
  · intro hF K hK q hq
    have hiff := isLimitDiagram_functor_iff (q ≫ F) fun b ↦
      hY hK ((simplicialLeftConeDiagram.app K ≫ (q ≫ F)) ≫ evalAtVertex b Y)
    exact hiff.2 fun a ↦ by
      rw [Category.assoc]
      exact hF a hK q hq

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), Hypothesis (b).** -/
theorem colimitSubcategory_satisfiesArrowObjectCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (colimitSubcategory 𝒦).SatisfiesArrowObjectCriterion :=
  fun _ _ hX ↦ admitsColimitsIndexedBy_functorSimplicialSet (Δ[1] : SSet.{v}) hX

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), Hypothesis (c).** -/
theorem colimitSubcategory_satisfiesArrowMorphismCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (colimitSubcategory 𝒦).SatisfiesArrowMorphismCriterion :=
  fun _ _ _ _ _ hY F ↦ preservesColimitsIndexedBy_functorSimplicialSet_iff hY F

/-- **HTT Remark 5.4.7.13 (first bullet, limits), Hypothesis (b).** -/
theorem limitSubcategory_satisfiesArrowObjectCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (limitSubcategory 𝒦).SatisfiesArrowObjectCriterion :=
  fun _ _ hX ↦ admitsLimitsIndexedBy_functorSimplicialSet (Δ[1] : SSet.{v}) hX

/-- **HTT Remark 5.4.7.13 (first bullet, limits), Hypothesis (c).** -/
theorem limitSubcategory_satisfiesArrowMorphismCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (limitSubcategory 𝒦).SatisfiesArrowMorphismCriterion :=
  fun _ _ _ _ _ hY F ↦ preservesLimitsIndexedBy_functorSimplicialSet_iff hY F

private theorem arrowEndpoint_eval_eq (Y : SSet.{v}) (i : Fin 2) :
    (pre (stdSimplex.δ i.rev)).app Y ≫ pointCotensorNatIso.hom.app Y =
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y := by
  have h := arrowEndCotensor_comp_pointCotensor Y i
  rw [arrowEndpoint_eq_evalAtVertex] at h
  have hv : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
      stdSimplex.obj₀Equiv.symm i := by
    apply stdSimplex.obj₀Equiv.injective
    rfl
  rw [hv] at h
  exact h

/-- Explicit two-endpoint form of Hypothesis (c) for colimits, written with the literal printed
composites `X ⟶ Fun(Δ¹, Y) ⟶ Fun({v}, Y) ≃ Y` at `v = 0` and `v = 1`. -/
theorem preservesColimitsIndexedBy_arrow_iff_endpoints {𝒦 : ObjectProperty SSet.{v}}
    {X Y : SSet.{v}} [Y.Quasicategory] (hY : AdmitsColimitsIndexedBy 𝒦 Y)
    (F : X ⟶ functorSimplicialSet (Δ[1] : SSet.{v}) Y) :
    PreservesColimitsIndexedBy 𝒦 F ↔
      PreservesColimitsIndexedBy 𝒦
        (F ≫ (pre (stdSimplex.δ (1 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y) ∧
      PreservesColimitsIndexedBy 𝒦
        (F ≫ (pre (stdSimplex.δ (0 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y) := by
  have heq0 : (pre (stdSimplex.δ (1 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y =
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y := arrowEndpoint_eval_eq Y 0
  have heq1 : (pre (stdSimplex.δ (0 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y =
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y := arrowEndpoint_eval_eq Y 1
  rw [heq0, heq1, preservesColimitsIndexedBy_functorSimplicialSet_iff hY F]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨h0, h1⟩ v
    have hv : v = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) :=
      (stdSimplex.obj₀Equiv.symm_apply_apply v).symm
    rw [hv]
    rcases stdSimplex.obj₀Equiv v with ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1

/-- Explicit two-endpoint form of Hypothesis (c) for limits, written with the literal printed
composites `X ⟶ Fun(Δ¹, Y) ⟶ Fun({v}, Y) ≃ Y` at `v = 0` and `v = 1`. -/
theorem preservesLimitsIndexedBy_arrow_iff_endpoints {𝒦 : ObjectProperty SSet.{v}}
    {X Y : SSet.{v}} [Y.Quasicategory] (hY : AdmitsLimitsIndexedBy 𝒦 Y)
    (F : X ⟶ functorSimplicialSet (Δ[1] : SSet.{v}) Y) :
    PreservesLimitsIndexedBy 𝒦 F ↔
      PreservesLimitsIndexedBy 𝒦
        (F ≫ (pre (stdSimplex.δ (1 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y) ∧
      PreservesLimitsIndexedBy 𝒦
        (F ≫ (pre (stdSimplex.δ (0 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y) := by
  have heq0 : (pre (stdSimplex.δ (1 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y =
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y := arrowEndpoint_eval_eq Y 0
  have heq1 : (pre (stdSimplex.δ (0 : Fin 2))).app Y ≫ pointCotensorNatIso.hom.app Y =
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y := arrowEndpoint_eval_eq Y 1
  rw [heq0, heq1, preservesLimitsIndexedBy_functorSimplicialSet_iff hY F]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨h0, h1⟩ v
    have hv : v = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) :=
      (stdSimplex.obj₀Equiv.symm_apply_apply v).symm
    rw [hv]
    rcases stdSimplex.obj₀Equiv v with ⟨j, hj⟩
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1

/-! ### Section 5: Hypothesis (a) — Small products and Joyal homotopy pullbacks -/

/-! #### Small products -/

/-- Small products of simplicial sets admitting `𝒦`-indexed colimits admit `𝒦`-indexed colimits. -/
theorem admitsColimitsIndexedBy_pi {𝒦 : ObjectProperty SSet.{v}} {ι : Type v}
    {X : ι → SSet.{v}} (hX : ∀ i, AdmitsColimitsIndexedBy 𝒦 (X i)) :
    AdmitsColimitsIndexedBy 𝒦 (∏ᶜ X) := fun K hK d ↦ by
  obtain ⟨c, hc⟩ := exists_isInfinityColimit_pi d fun i ↦ by
    obtain ⟨q, hq, hcol⟩ := hX i hK (d ≫ Pi.π X i)
    refine ⟨(simplicialUndercategoryVertexEquiv (d ≫ Pi.π X i)).symm ⟨q, hq⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcol
  exact ⟨(simplicialUndercategoryVertexEquiv d c).val,
    (simplicialUndercategoryVertexEquiv d c).property,
    (isInfinityColimit_iff_isColimitDiagram d c).1 hc⟩

/-- Every product projection preserves `𝒦`-indexed colimits. -/
theorem preservesColimitsIndexedBy_pi_π {𝒦 : ObjectProperty SSet.{v}} {ι : Type v}
    (X : ι → SSet.{v}) (i : ι) :
    PreservesColimitsIndexedBy 𝒦 (Pi.π X i) := fun _ _ q hq ↦
  (isColimitDiagram_pi_iff q).1 hq i

/-- A functor into a product preserves `𝒦`-indexed colimits if and only if each projected
composite does. -/
theorem preservesColimitsIndexedBy_pi_iff {𝒦 : ObjectProperty SSet.{v}} {ι : Type v}
    {Z : SSet.{v}} {X : ι → SSet.{v}} (F : Z ⟶ ∏ᶜ X) :
    PreservesColimitsIndexedBy 𝒦 F ↔
      ∀ i, PreservesColimitsIndexedBy 𝒦 (F ≫ Pi.π X i) := by
  constructor
  · intro hF i
    exact hF.comp (preservesColimitsIndexedBy_pi_π X i)
  · intro hF K hK q hq
    exact (isColimitDiagram_pi_iff (q ≫ F)).2 fun i ↦ by
      rw [Category.assoc]
      exact hF i hK q hq

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), Hypothesis (a) for small products.** -/
theorem colimitSubcategory_satisfiesProductLimitCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (colimitSubcategory 𝒦).SatisfiesProductLimitCriterion :=
  fun _ X _ hX ↦
    ⟨admitsColimitsIndexedBy_pi hX,
      fun i ↦ preservesColimitsIndexedBy_pi_π X i,
      fun _ _ _ F ↦ preservesColimitsIndexedBy_pi_iff F⟩

/-- Small products of quasicategories admitting `𝒦`-indexed limits admit `𝒦`-indexed limits. -/
theorem admitsLimitsIndexedBy_pi {𝒦 : ObjectProperty SSet.{v}} {ι : Type v}
    {X : ι → SSet.{v}} (hQ : ∀ i, (X i).Quasicategory)
    (hX : ∀ i, AdmitsLimitsIndexedBy 𝒦 (X i)) :
    AdmitsLimitsIndexedBy 𝒦 (∏ᶜ X) := fun _ hK d ↦
  exists_isLimitDiagram_pi hQ d fun i ↦ hX i hK (d ≫ Pi.π X i)

/-- Every product projection of quasicategories preserves `𝒦`-indexed limits. -/
theorem preservesLimitsIndexedBy_pi_π {𝒦 : ObjectProperty SSet.{v}} {ι : Type v}
    {X : ι → SSet.{v}} (hQ : ∀ i, (X i).Quasicategory) (i : ι) :
    PreservesLimitsIndexedBy 𝒦 (Pi.π X i) := fun _ _ q hq ↦
  (isLimitDiagram_pi_iff hQ q).1 hq i

/-- A functor into a product of quasicategories preserves `𝒦`-indexed limits if and only if
each projected composite does. -/
theorem preservesLimitsIndexedBy_pi_iff {𝒦 : ObjectProperty SSet.{v}} {ι : Type v}
    {Z : SSet.{v}} {X : ι → SSet.{v}} (hQ : ∀ i, (X i).Quasicategory) (F : Z ⟶ ∏ᶜ X) :
    PreservesLimitsIndexedBy 𝒦 F ↔
      ∀ i, PreservesLimitsIndexedBy 𝒦 (F ≫ Pi.π X i) := by
  constructor
  · intro hF i
    exact hF.comp (preservesLimitsIndexedBy_pi_π hQ i)
  · intro hF K hK q hq
    exact (isLimitDiagram_pi_iff hQ (q ≫ F)).2 fun i ↦ by
      rw [Category.assoc]
      exact hF i hK q hq

/-- **HTT Remark 5.4.7.13 (first bullet, limits), Hypothesis (a) for small products.** -/
theorem limitSubcategory_satisfiesProductLimitCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (limitSubcategory 𝒦).SatisfiesProductLimitCriterion :=
  fun _ _ hQ hX ↦
    ⟨admitsLimitsIndexedBy_pi hQ hX,
      fun i ↦ preservesLimitsIndexedBy_pi_π hQ i,
      fun _ _ _ F ↦ preservesLimitsIndexedBy_pi_iff hQ F⟩

/-! #### Joyal homotopy pullbacks (HTT Lemmas 5.4.5.2, 5.4.5.3, and 5.4.5.5) -/

private theorem simplicialUndercategoryPostcompTo_eq_postcomp {K X Y : SSet.{v}}
    (f : K ⟶ X) (p : X ⟶ Y) :
    simplicialUndercategoryPostcompTo f p rfl = simplicialUndercategoryPostcomp f p := by
  rfl

private theorem categoricalEquivalences_simplicialUndercategoryPostcompTo {K X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (h : f ≫ p = g)
    (hp : categoricalEquivalences p) :
    categoricalEquivalences (simplicialUndercategoryPostcompTo f p h) := by
  subst g
  exact categoricalEquivalences_simplicialUndercategoryChange f p hp

private theorem categoricalFibrations_simplicialUndercategoryPostcompTo {K X Y : SSet.{v}}
    (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (h : f ≫ p = g) (hp : categoricalFibrations p) :
    categoricalFibrations (simplicialUndercategoryPostcompTo f p h) := by
  subst g
  exact categoricalFibrations_simplicialUndercategoryPostcomp f hp

private theorem simplicialUndercategoryPostcompTo_comp {K X Y Z : SSet.{v}}
    (f : K ⟶ X) {g : K ⟶ Y} {h : K ⟶ Z} (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : f ≫ p = g) (hq : g ≫ q = h) :
    simplicialUndercategoryPostcompTo f p hp ≫ simplicialUndercategoryPostcompTo g q hq =
      simplicialUndercategoryPostcompTo f (p ≫ q) (by rw [← Category.assoc, hp, hq]) := by
  apply (simplicialUndercategoryHomEquiv h _).injective
  apply Subtype.ext
  have h1 := simplicialUndercategoryHomEquiv_postcompTo g q hq
    (simplicialUndercategoryPostcompTo f p hp)
  have h2 := simplicialUndercategoryHomEquiv_postcompTo f p hp (𝟙 _)
  have h3 := simplicialUndercategoryHomEquiv_postcompTo f (p ≫ q)
    (by rw [← Category.assoc, hp, hq]) (𝟙 _)
  rw [Category.id_comp] at h2 h3
  rw [h1, h2, h3, Category.assoc]

/-- Passing to undercategories preserves Joyal homotopy Cartesian squares of quasicategories
(using HTT Lemma 5.4.5.3). -/
theorem simplicialUndercategory_isJoyalHomotopyCartesian
    {K P X B Y : SSet.{v}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) (d : K ⟶ P) :
    IsJoyalHomotopyCartesian
      (simplicialUndercategoryPostcompTo d a rfl)
      (simplicialUndercategoryPostcompTo d b rfl)
      (simplicialUndercategoryPostcompTo (d ≫ a) p rfl)
      (simplicialUndercategoryPostcompTo (d ≫ b) q
        (by rw [Category.assoc, ← sq.w, Category.assoc])) := by
  obtain ⟨sq0, X', B', hB', p', q', i, j, hi, hj, hp', hi_eq, hj_eq, hgap⟩ := sq
  let : InnerFibration p' :=
    SimplicialMap.IsCategoricalFibration.innerFibration
      ((SimplicialMap.isCategoricalFibration_iff_categoricalFibrations p').2 hp')
  let : X'.Quasicategory := quasicategory_of_innerFibration p'
  let pb' := IsPullback.of_hasPullback p' q'
  let : InnerFibration (pullback.snd p' q') :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback pb' ((innerFibration_iff p').1 inferInstance))
  let : (pullback p' q').Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  let dX' : K ⟶ X' := d ≫ a ≫ i
  let dB' : K ⟶ B' := d ≫ b ≫ j
  let dY : K ⟶ Y := (d ≫ a) ≫ p
  have hp'_eq : dX' ≫ p' = dY := by
    simp only [dX', dY, Category.assoc, hi]
  have hq'_eq : dB' ≫ q' = dY := by
    simp only [dB', dY, Category.assoc, hj, sq0.w]
  have hdbq : (d ≫ b) ≫ q = dY := by
    simp only [dY, Category.assoc, sq0.w]
  let gap := joyalPullbackGap sq0 i j hi hj
  have hd_gap_fst : (d ≫ gap) ≫ pullback.fst p' q' = dX' := by
    simp [dX', gap]
  have hd_gap_snd : (d ≫ gap) ≫ pullback.snd p' q' = dB' := by
    simp [dB', gap]
  let iU := simplicialUndercategoryPostcompTo (d ≫ a) i (Category.assoc d a i)
  let jU := simplicialUndercategoryPostcompTo (d ≫ b) j (Category.assoc d b j)
  let p'U := simplicialUndercategoryPostcompTo dX' p' hp'_eq
  let q'U := simplicialUndercategoryPostcompTo dB' q' hq'_eq
  let gapU := simplicialUndercategoryPostcompTo d gap rfl
  have hiU : iU ≫ p'U = simplicialUndercategoryPostcompTo (d ≫ a) p rfl := by
    rw [simplicialUndercategoryPostcompTo_comp]
    congr 1
  have hjU : jU ≫ q'U = simplicialUndercategoryPostcompTo (d ≫ b) q hdbq := by
    rw [simplicialUndercategoryPostcompTo_comp]
    congr 1
  let : (simplicialUndercategory dB').Quasicategory := quasicategory_simplicialUndercategory dB'
  let sqU : CommSq
      (simplicialUndercategoryPostcompTo d a rfl)
      (simplicialUndercategoryPostcompTo d b rfl)
      (simplicialUndercategoryPostcompTo (d ≫ a) p rfl)
      (simplicialUndercategoryPostcompTo (d ≫ b) q hdbq) :=
    simplicialUndercategoryPostcompTo_commSq sq0 rfl rfl rfl hdbq
  let pbU := simplicialUndercategoryPostcompTo_isPullback pb' hd_gap_fst hd_gap_snd hp'_eq hq'_eq
  have hgap_eq : gapU ≫ pbU.isoPullback.hom = joyalPullbackGap sqU iU jU hiU hjU := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbU.isoPullback_hom_fst, joyalPullbackGap_fst,
        simplicialUndercategoryPostcompTo_comp, simplicialUndercategoryPostcompTo_comp]
      congr 1
      exact joyalPullbackGap_fst sq0 i j hi hj
    · rw [Category.assoc, pbU.isoPullback_hom_snd, joyalPullbackGap_snd,
        simplicialUndercategoryPostcompTo_comp, simplicialUndercategoryPostcompTo_comp]
      congr 1
      exact joyalPullbackGap_snd sq0 i j hi hj
  refine ⟨sqU, simplicialUndercategory dX', simplicialUndercategory dB', inferInstance,
    p'U, q'U, iU, jU, hiU, hjU,
    categoricalFibrations_simplicialUndercategoryPostcompTo dX' p' hp'_eq hp',
    categoricalEquivalences_simplicialUndercategoryPostcompTo (d ≫ a) i _ hi_eq,
    categoricalEquivalences_simplicialUndercategoryPostcompTo (d ≫ b) j _ hj_eq, ?_⟩
  rw [← hgap_eq]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_simplicialUndercategoryPostcompTo d gap rfl hgap)
    (categoricalEquivalences.of_isIso _)

/-- **Colimits in Joyal homotopy pullbacks (HTT Lemma 5.4.5.5).** Let `P` be a Joyal homotopy
pullback of `X ⟶ Y ← B` of quasicategories. For any indexing simplicial set `K`, if `X` and `B`
admit `K`-indexed colimits and `p, q` preserve `K`-indexed colimits, then:
1. every diagram `d : K ⟶ P` admits a colimit diagram in `P`, and
2. a cocone `c : K▹ ⟶ P` is a colimit diagram if and only if `c ≫ a` and `c ≫ b` are colimit
   diagrams. -/
theorem colimits_of_isJoyalHomotopyCartesian
    {K P X B Y : SSet.{v}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hB : ∀ d : K ⟶ B, ∃ c : simplicialRightCone K ⟶ B,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hp : ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    (hq : ∀ c : simplicialRightCone K ⟶ B, IsColimitDiagram c → IsColimitDiagram (c ≫ q)) :
    (∀ d : K ⟶ P, ∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) ∧
    (∀ c : simplicialRightCone K ⟶ P,
      IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b)) := by
  have helper (d : K ⟶ P) :
      (∀ v : (simplicialUndercategory d) _⦋0⦌,
        IsInitial (simplicialUndercategory d) v ↔
          IsInitial (simplicialUndercategory (d ≫ a))
            ((simplicialUndercategoryPostcompTo d a rfl).app (op ⦋0⦌) v) ∧
          IsInitial (simplicialUndercategory (d ≫ b))
            ((simplicialUndercategoryPostcompTo d b rfl).app (op ⦋0⦌) v)) ∧
      ∃ v : (simplicialUndercategory d) _⦋0⦌, IsInitial (simplicialUndercategory d) v := by
    let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
    let : (simplicialUndercategory (d ≫ a)).Quasicategory :=
      quasicategory_simplicialUndercategory (d ≫ a)
    let : (simplicialUndercategory (d ≫ b)).Quasicategory :=
      quasicategory_simplicialUndercategory (d ≫ b)
    let : (simplicialUndercategory ((d ≫ a) ≫ p)).Quasicategory :=
      quasicategory_simplicialUndercategory ((d ≫ a) ≫ p)
    have hXinit : ∃ v : (simplicialUndercategory (d ≫ a)) _⦋0⦌,
        IsInitial (simplicialUndercategory (d ≫ a)) v := by
      obtain ⟨c, hc, hcol⟩ := hX (d ≫ a)
      refine ⟨(simplicialUndercategoryVertexEquiv (d ≫ a)).symm ⟨c, hc⟩, ?_⟩
      change IsInfinityColimit (d ≫ a) _
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hcol
    have hBinit : ∃ v : (simplicialUndercategory (d ≫ b)) _⦋0⦌,
        IsInitial (simplicialUndercategory (d ≫ b)) v := by
      obtain ⟨c, hc, hcol⟩ := hB (d ≫ b)
      refine ⟨(simplicialUndercategoryVertexEquiv (d ≫ b)).symm ⟨c, hc⟩, ?_⟩
      change IsInfinityColimit (d ≫ b) _
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hcol
    have hp_init : PreservesInitialObjects (simplicialUndercategoryPostcompTo (d ≫ a) p rfl) := by
      intro v hv
      have hcol : IsColimitDiagram (simplicialUndercategoryVertexEquiv (d ≫ a) v).val :=
        (isInfinityColimit_iff_isColimitDiagram (d ≫ a) v).1 hv
      have hcol' : IsColimitDiagram ((simplicialUndercategoryVertexEquiv (d ≫ a) v).val ≫ p) :=
        hp _ hcol
      change IsInfinityColimit ((d ≫ a) ≫ p) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryPostcompTo_eq_postcomp,
        simplicialUndercategoryVertexEquiv_postcomp]
      exact hcol'
    have hdbq : (d ≫ b) ≫ q = (d ≫ a) ≫ p := by
      simp only [Category.assoc, sq.w]
    have hq_init : PreservesInitialObjects (simplicialUndercategoryPostcompTo (d ≫ b) q hdbq) := by
      intro v hv
      have hcol : IsColimitDiagram (simplicialUndercategoryVertexEquiv (d ≫ b) v).val :=
        (isInfinityColimit_iff_isColimitDiagram (d ≫ b) v).1 hv
      have hcol' : IsColimitDiagram ((simplicialUndercategoryVertexEquiv (d ≫ b) v).val ≫ q) :=
        hq _ hcol
      change IsInfinityColimit ((d ≫ a) ≫ p) _
      rw [isInfinityColimit_iff_isColimitDiagram]
      have hval : (simplicialUndercategoryVertexEquiv ((d ≫ a) ≫ p)
          ((simplicialUndercategoryPostcompTo (d ≫ b) q hdbq).app (op ⦋0⦌) v)).val =
          (simplicialUndercategoryVertexEquiv (d ≫ b) v).val ≫ q := by
        rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialUndercategoryHomEquiv_postcompTo, ← simplicialUndercategoryVertexEquiv_apply_val]
      rw [hval]
      exact hcol'
    exact (simplicialUndercategory_isJoyalHomotopyCartesian sq d).initialObjects
      hXinit hBinit hp_init hq_init
  constructor
  · intro d
    obtain ⟨v, hv⟩ := (helper d).2
    exact ⟨(simplicialUndercategoryVertexEquiv d v).val,
      (simplicialUndercategoryVertexEquiv d v).property,
      (isInfinityColimit_iff_isColimitDiagram d v).1 hv⟩
  · intro c
    let d := simplicialRightConeDiagram.app K ≫ c
    let v : (simplicialUndercategory d) _⦋0⦌ := (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩
    have hv : IsColimitDiagram c ↔ IsInitial (simplicialUndercategory d) v := by
      change IsColimitDiagram c ↔ IsInfinityColimit d v
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    have hva : IsColimitDiagram (c ≫ a) ↔
        IsInitial (simplicialUndercategory (d ≫ a))
          ((simplicialUndercategoryPostcompTo d a rfl).app (op ⦋0⦌) v) := by
      change IsColimitDiagram (c ≫ a) ↔ IsInfinityColimit (d ≫ a) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryPostcompTo_eq_postcomp,
        simplicialUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply]
    have hvb : IsColimitDiagram (c ≫ b) ↔
        IsInitial (simplicialUndercategory (d ≫ b))
          ((simplicialUndercategoryPostcompTo d b rfl).app (op ⦋0⦌) v) := by
      change IsColimitDiagram (c ≫ b) ↔ IsInfinityColimit (d ≫ b) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryPostcompTo_eq_postcomp,
        simplicialUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply]
    rw [hv, hva, hvb]
    exact (helper d).1 v

/-- **HTT Remark 5.4.7.13 (first bullet, colimits), Hypothesis (a) for Joyal homotopy
pullbacks.** -/
theorem colimitSubcategory_satisfiesHomotopyPullbackLimitCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (colimitSubcategory 𝒦).SatisfiesHomotopyPullbackLimitCriterion := by
  intro P X B Y _ _ _ _ a b p q sq hX hB _ hp hq
  have hcolK (K : SSet.{v}) (hK : 𝒦 K) :=
    colimits_of_isJoyalHomotopyCartesian sq (hX hK) (hB hK) (hp hK) (hq hK)
  refine ⟨fun K hK d ↦ (hcolK K hK).1 d,
    fun K hK c hc ↦ ((hcolK K hK).2 c).1 hc |>.1,
    fun K hK c hc ↦ ((hcolK K hK).2 c).1 hc |>.2,
    fun Z _ _ F ↦ ?_⟩
  constructor
  · intro hF
    exact ⟨hF.comp (fun K hK c hc ↦ ((hcolK K hK).2 c).1 hc |>.1),
      hF.comp (fun K hK c hc ↦ ((hcolK K hK).2 c).1 hc |>.2)⟩
  · rintro ⟨hFa, hFb⟩ K hK c hc
    exact ((hcolK K hK).2 (c ≫ F)).2
      ⟨by rw [Category.assoc]; exact hFa hK c hc,
       by rw [Category.assoc]; exact hFb hK c hc⟩

/-- Simplicial opposite preserves Joyal homotopy Cartesian squares of quasicategories. -/
theorem op_isJoyalHomotopyCartesian
    {P X B Y : SSet.{v}} [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) :
    IsJoyalHomotopyCartesian (opFunctor.map a) (opFunctor.map b)
      (opFunctor.map p) (opFunctor.map q) := by
  obtain ⟨sq0, X', B', hB', p', q', i, j, hi, hj, hp', hi_eq, hj_eq, hgap⟩ := sq
  let : B'.op.Quasicategory := quasicategory_op
  let sqOp : CommSq (opFunctor.map a) (opFunctor.map b) (opFunctor.map p) (opFunctor.map q) :=
    ⟨by rw [← opFunctor.map_comp, ← opFunctor.map_comp, sq0.w]⟩
  have hiOp : opFunctor.map i ≫ opFunctor.map p' = opFunctor.map p := by
    rw [← opFunctor.map_comp, hi]
  have hjOp : opFunctor.map j ≫ opFunctor.map q' = opFunctor.map q := by
    rw [← opFunctor.map_comp, hj]
  let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{v} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let pbOp : IsPullback (opFunctor.map (pullback.fst p' q'))
      (opFunctor.map (pullback.snd p' q')) (opFunctor.map p') (opFunctor.map q') :=
    (IsPullback.of_hasPullback p' q').map opFunctor
  have hgapOp : opFunctor.map (joyalPullbackGap sq0 i j hi hj) ≫ pbOp.isoPullback.hom =
      joyalPullbackGap sqOp (opFunctor.map i) (opFunctor.map j) hiOp hjOp := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbOp.isoPullback_hom_fst, joyalPullbackGap_fst, ← opFunctor.map_comp,
        joyalPullbackGap_fst, opFunctor.map_comp]
    · rw [Category.assoc, pbOp.isoPullback_hom_snd, joyalPullbackGap_snd, ← opFunctor.map_comp,
        joyalPullbackGap_snd, opFunctor.map_comp]
  refine ⟨sqOp, X'.op, B'.op, inferInstance, opFunctor.map p', opFunctor.map q',
    opFunctor.map i, opFunctor.map j, hiOp, hjOp,
    (categoricalFibrations_op_iff p').2 hp',
    (categoricalEquivalences_op_iff i).2 hi_eq,
    (categoricalEquivalences_op_iff j).2 hj_eq, ?_⟩
  rw [← hgapOp]
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 hgap)
    (categoricalEquivalences.of_isIso _)

/-- **Limits in Joyal homotopy pullbacks (dual of HTT Lemma 5.4.5.5).** -/
theorem limits_of_isJoyalHomotopyCartesian
    {K P X B Y : SSet.{v}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : ∀ d : K ⟶ X, ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hB : ∀ d : K ⟶ B, ∃ c : simplicialLeftCone K ⟶ B,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hp : ∀ c : simplicialLeftCone K ⟶ X, IsLimitDiagram c → IsLimitDiagram (c ≫ p))
    (hq : ∀ c : simplicialLeftCone K ⟶ B, IsLimitDiagram c → IsLimitDiagram (c ≫ q)) :
    (∀ d : K ⟶ P, ∃ c : simplicialLeftCone K ⟶ P,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c) ∧
    (∀ c : simplicialLeftCone K ⟶ P,
      IsLimitDiagram c ↔ IsLimitDiagram (c ≫ a) ∧ IsLimitDiagram (c ≫ b)) := by
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hcol := colimits_of_isJoyalHomotopyCartesian (op_isJoyalHomotopyCartesian sq) (K := K.op)
    (fun d ↦ by
      let d₀ : K ⟶ X := SSet.opEquivalence.fullyFaithfulFunctor.preimage d
      obtain ⟨c, hc, hlim⟩ := hX d₀
      refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim⟩
      change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
        opFunctor.map c = d
      rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← opFunctor.map_comp, hc]
      exact SSet.opEquivalence.fullyFaithfulFunctor.map_preimage d)
    (fun d ↦ by
      let d₀ : K ⟶ B := SSet.opEquivalence.fullyFaithfulFunctor.preimage d
      obtain ⟨c, hc, hlim⟩ := hB d₀
      refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim⟩
      change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
        opFunctor.map c = d
      rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, ← opFunctor.map_comp, hc]
      exact SSet.opEquivalence.fullyFaithfulFunctor.map_preimage d)
    (fun c hc ↦ by
      let c₀ : simplicialLeftCone K ⟶ X :=
        SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
      have hc₀ : oppositeLimitConeDiagram c₀ = c := by
        change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map c₀ = c
        rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
      have hlim : IsLimitDiagram (c₀ ≫ p) :=
        hp c₀ ((isLimitDiagram_iff_isColimitDiagram_opposite c₀).2 (hc₀.symm ▸ hc))
      have h' := (isLimitDiagram_iff_isColimitDiagram_opposite (c₀ ≫ p)).1 hlim
      change IsColimitDiagram ((simplicialLeftConeOpIso K).inv ≫ opFunctor.map (c₀ ≫ p)) at h'
      rw [opFunctor.map_comp, ← Category.assoc] at h'
      change IsColimitDiagram (oppositeLimitConeDiagram c₀ ≫ opFunctor.map p) at h'
      rwa [hc₀] at h')
    (fun c hc ↦ by
      let c₀ : simplicialLeftCone K ⟶ B :=
        SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
      have hc₀ : oppositeLimitConeDiagram c₀ = c := by
        change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map c₀ = c
        rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
      have hlim : IsLimitDiagram (c₀ ≫ q) :=
        hq c₀ ((isLimitDiagram_iff_isColimitDiagram_opposite c₀).2 (hc₀.symm ▸ hc))
      have h' := (isLimitDiagram_iff_isColimitDiagram_opposite (c₀ ≫ q)).1 hlim
      change IsColimitDiagram ((simplicialLeftConeOpIso K).inv ≫ opFunctor.map (c₀ ≫ q)) at h'
      rw [opFunctor.map_comp, ← Category.assoc] at h'
      change IsColimitDiagram (oppositeLimitConeDiagram c₀ ≫ opFunctor.map q) at h'
      rwa [hc₀] at h')
  constructor
  · intro d
    obtain ⟨c, hc, hcolc⟩ := hcol.1 (opFunctor.map d)
    let c₀ : simplicialLeftCone K ⟶ P :=
      SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
    have hc₀ : oppositeLimitConeDiagram c₀ = c := by
      change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map c₀ = c
      rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage, Iso.inv_hom_id_assoc]
    refine ⟨c₀, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c₀).2 (hc₀.symm ▸ hcolc)⟩
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change opFunctor.map (simplicialLeftConeDiagram.app K ≫ c₀) = opFunctor.map d
    rw [opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
    exact (congrArg (simplicialRightConeDiagram.app K.op ≫ ·) hc₀).trans hc
  · intro c
    rw [isLimitDiagram_iff_isColimitDiagram_opposite c,
      isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ a),
      isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ b)]
    have ha : oppositeLimitConeDiagram (c ≫ a) = oppositeLimitConeDiagram c ≫ opFunctor.map a := by
      change (simplicialLeftConeOpIso K).inv ≫ opFunctor.map (c ≫ a) = _
      rw [opFunctor.map_comp, ← Category.assoc]
      rfl
    have hb : oppositeLimitConeDiagram (c ≫ b) = oppositeLimitConeDiagram c ≫ opFunctor.map b := by
      change (simplicialLeftConeOpIso K).inv ≫ opFunctor.map (c ≫ b) = _
      rw [opFunctor.map_comp, ← Category.assoc]
      rfl
    rw [ha, hb]
    exact hcol.2 (oppositeLimitConeDiagram c)

/-- **HTT Remark 5.4.7.13 (first bullet, limits), Hypothesis (a) for Joyal homotopy
pullbacks.** -/
theorem limitSubcategory_satisfiesHomotopyPullbackLimitCriterion (𝒦 : ObjectProperty SSet.{v}) :
    (limitSubcategory 𝒦).SatisfiesHomotopyPullbackLimitCriterion := by
  intro P X B Y _ _ _ _ a b p q sq hX hB _ hp hq
  have hlimK (K : SSet.{v}) (hK : 𝒦 K) :=
    limits_of_isJoyalHomotopyCartesian sq (hX hK) (hB hK) (hp hK) (hq hK)
  refine ⟨fun K hK d ↦ (hlimK K hK).1 d,
    fun K hK c hc ↦ ((hlimK K hK).2 c).1 hc |>.1,
    fun K hK c hc ↦ ((hlimK K hK).2 c).1 hc |>.2,
    fun Z _ _ F ↦ ?_⟩
  constructor
  · intro hF
    exact ⟨hF.comp (fun K hK c hc ↦ ((hlimK K hK).2 c).1 hc |>.1),
      hF.comp (fun K hK c hc ↦ ((hlimK K hK).2 c).1 hc |>.2)⟩
  · rintro ⟨hFa, hFb⟩ K hK c hc
    exact ((hlimK K hK).2 (c ≫ F)).2
      ⟨by rw [Category.assoc]; exact hFa hK c hc,
       by rw [Category.assoc]; exact hFb hK c hc⟩

end

end HigherToposTheory.ColimitPreservingSubcategoryCriteria
