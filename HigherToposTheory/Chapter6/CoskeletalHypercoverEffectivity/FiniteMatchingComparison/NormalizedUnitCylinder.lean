module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitIdentification
public import HigherToposTheory.Chapter6.SimplicialCoskeleton
public import HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitIdentification

/-!
# The normalized coskeleton unit as a cylinder fixed on the truncation

For the actual right extension of Book #1214 (`SimplicialCoskeleton.RightExtension`) and its
adjunction unit, the normalized unit edge at a simplicial object uncurries to a cylinder of
simplicial objects on the literal opposite simplex nerve. It is constant on the
`k`-truncation, begins at the original object and ends at its coskeleton. Evaluated at `[m]`,
its edge is the evaluated unit followed by an automorphism of the coskeleton in degree `m`.

Countable limits in the target give every pushout of a horn diagram in the opposite
quasicategory, which is the `hPush` premise of the finite matching chain.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite SSet
open scoped Simplicial MonoidalCategory CategoryTheory.Prod CategoryTheory.Join

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

open SemiSimplexCoskeletal SimplicialCoskeleton

noncomputable section

/-- **Pushouts of horns from countable limits.** If the quasicategory `X` admits countable
limits, every horn `Λ²₀` in the opposite quasicategory has a colimit cone. This is the
`hPush` premise of `nonempty_intermediateStageLimit` and `exists_stageChain_homotopic_unit`. -/
theorem hPush_of_admitsCountableLimits {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) :
    ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q := by
  intro d
  have hΔ : LeanFormalizations.Quasicategories.IsKappaSmall (Δ[2] : SSet.{u})
      (Cardinal.aleph.{u} 1) :=
    HasCardinalLT.of_le ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff
      (Δ[2] : SSet.{u})).2 inferInstance) Cardinal.aleph0_lt_aleph_one.le
  have hΛ : LeanFormalizations.Quasicategories.IsKappaSmall (Λ[2, 0] : SSet.{u})
      (Cardinal.aleph.{u} 1) :=
    LeanFormalizations.Quasicategories.IsKappaSmall.of_mono hΔ
      (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι
  exact admitsCountableColimits_op hX hΛ d

/-- Limits of all simplicial shapes (the `AdmitsSmallLimits` hypothesis of the HTT 6.5.3.9
assembly, stated with its literal body) give countable limits. -/
theorem admitsCountableLimits_of_forall_limits {X : SSet.{u}}
    (hX : ∀ {K : SSet.{u}} (D : K ⟶ X), ∃ c : simplicialLeftCone K ⟶ X,
      simplicialJoinInr _ _ ≫ c = D ∧ IsLimitDiagram c) :
    AdmitsCountableLimits X :=
  fun _ d ↦ hX d

/-- **Pushouts of horns from small limits.** The `hPush` premise from limits of all
simplicial shapes. -/
theorem hPush_of_forall_limits {X : SSet.{u}} [X.Quasicategory]
    (hX : ∀ {K : SSet.{u}} (D : K ⟶ X), ∃ c : simplicialLeftCone K ⟶ X,
      simplicialJoinInr _ _ ≫ c = D ∧ IsLimitDiagram c) :
    ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q :=
  hPush_of_admitsCountableLimits (admitsCountableLimits_of_forall_limits hX)

local notation "I" => (Δ[1] : SSet)
local notation "pt" => (Δ[0] : SSet)
local notation "toPt" => SSet.stdSimplex.isTerminalObj₀.from

/-! ### Cylinders of function-space edges -/

/-- The cylinder `B ⊗ Δ[1] ⟶ X` of an edge in the function space `Xᴮ`. -/
def edgeCylinder {B X : SSet.{u}} {a b : ((ihom B).obj X) _⦋0⦌}
    (t : ((ihom B).obj X).Edge a b) : B ⊗ I ⟶ X :=
  uncurry (SSet.yonedaEquiv.symm t.edge)

/-- The cylinder of an edge depends only on its underlying simplex. -/
theorem edgeCylinder_eq_of_edge {B X : SSet.{u}} {a b a' b' : ((ihom B).obj X) _⦋0⦌}
    (t : ((ihom B).obj X).Edge a b) (t' : ((ihom B).obj X).Edge a' b') (h : t.edge = t'.edge) :
    edgeCylinder t = edgeCylinder t' := by
  rw [edgeCylinder, edgeCylinder, h]

/-- The ends of a cylinder commute with whiskering. -/
@[reassoc]
theorem coneEndMap_whiskerRight {A B : SSet.{u}} (f : A ⟶ B) (i : Fin 2) :
    coneEndMap A i ≫ (f ▷ I) = f ≫ coneEndMap B i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

theorem uncurry_const_functionSpaceVertexEquiv {A C T : SSet.{u}} (f : A ⟶ C) :
    uncurry (SSet.const (functionSpaceVertexEquiv A C f) : T ⟶ (ihom A).obj C) = fst A T ≫ f := by
  have h : functionSpaceVertexEquiv A C f = SSet.yonedaEquiv (curry (fst A pt ≫ f)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
      CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc]
  rw [← SSet.comp_const (toPt T), ← SSet.yonedaEquiv_symm_zero, h, Equiv.symm_apply_apply,
    uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]

private theorem lift_const_edgeCylinder {B X : SSet.{u}} {U V : B ⟶ X}
    (t : ((ihom B).obj X).Edge (functionSpaceVertexEquiv B X U) (functionSpaceVertexEquiv B X V))
    (i : Fin 2) (x : ((ihom B).obj X) _⦋0⦌)
    (hx : stdSimplex.δ (1 - i) ≫ SSet.yonedaEquiv.symm t.edge = SSet.const x)
    (W : B ⟶ X) (hW : x = functionSpaceVertexEquiv B X W) :
    coneEndMap B i ≫ edgeCylinder t = W := by
  have hi : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : B ⟶ I) =
      toPt B ≫ stdSimplex.δ (1 - i) := by
    fin_cases i
    · change _ = toPt B ≫ stdSimplex.δ 1
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rfl
    · change _ = toPt B ≫ stdSimplex.δ 0
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rfl
  have hl : coneEndMap B i = lift (𝟙 B) (toPt B) ≫ (B ◁ stdSimplex.δ (1 - i)) := by
    rw [coneEndMap, hi]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hl, Category.assoc, edgeCylinder, ← uncurry_natural_left, hx, hW,
    uncurry_const_functionSpaceVertexEquiv, lift_fst_assoc, Category.id_comp]

/-- The initial end of the cylinder of a function-space edge is its source diagram. -/
theorem coneEndMap_zero_edgeCylinder {B X : SSet.{u}} {U V : B ⟶ X}
    (t : ((ihom B).obj X).Edge (functionSpaceVertexEquiv B X U) (functionSpaceVertexEquiv B X V)) :
    coneEndMap B 0 ≫ edgeCylinder t = U :=
  lift_const_edgeCylinder t 0 _ (by
    rw [show (1 : Fin 2) - 0 = 1 from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, t.src_eq,
      SSet.yonedaEquiv_symm_zero]) U rfl

/-- The final end of the cylinder of a function-space edge is its target diagram. -/
theorem coneEndMap_one_edgeCylinder {B X : SSet.{u}} {U V : B ⟶ X}
    (t : ((ihom B).obj X).Edge (functionSpaceVertexEquiv B X U) (functionSpaceVertexEquiv B X V)) :
    coneEndMap B 1 ≫ edgeCylinder t = V :=
  lift_const_edgeCylinder t 1 _ (by
    rw [show (1 : Fin 2) - 1 = 0 from rfl, stdSimplex.δ_comp_yonedaEquiv_symm, t.tgt_eq,
      SSet.yonedaEquiv_symm_zero]) V rfl

/-- Restriction of the cylinder along `i` is the cylinder of the restricted edge. -/
theorem whiskerRight_edgeCylinder {A B X : SSet.{u}} (i : A ⟶ B) {a b : ((ihom B).obj X) _⦋0⦌}
    (t : ((ihom B).obj X).Edge a b) :
    (i ▷ I) ≫ edgeCylinder t = edgeCylinder (t.map ((pre i).app X)) := by
  rw [edgeCylinder, edgeCylinder, Edge.map_edge]
  have h : SSet.yonedaEquiv.symm (((pre i).app X).app _ t.edge) =
      SSet.yonedaEquiv.symm t.edge ≫ (pre i).app X := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h, uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
    uncurry_eq]

/-- The cylinder of a degenerate edge is constant. -/
theorem edgeCylinder_id {A X : SSet.{u}} (f : A ⟶ X) :
    edgeCylinder (Edge.id (functionSpaceVertexEquiv A X f)) = fst A I ≫ f := by
  rw [edgeCylinder, Edge.id_edge]
  have h : SSet.yonedaEquiv.symm (((ihom A).obj X).σ 0 (functionSpaceVertexEquiv A X f)) =
      SSet.const (functionSpaceVertexEquiv A X f) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h, uncurry_const_functionSpaceVertexEquiv]

/-- Evaluating the cylinder along a vertex gives the evaluated edge. -/
theorem yonedaEquiv_lift_edgeCylinder {B X : SSet.{u}} {a b : ((ihom B).obj X) _⦋0⦌}
    (t : ((ihom B).obj X).Edge a b) (x : B _⦋0⦌) :
    SSet.yonedaEquiv (lift (toPt I ≫ SSet.yonedaEquiv.symm x) (𝟙 I) ≫ edgeCylinder t) =
      (t.map (evalAtVertex x X)).edge := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, edgeCylinder, ← comp_evalAtVertex,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]

/-! ### The two presentations of the simplex index -/

/-- The literal opposite simplex nerve is the opposite of the Book's simplex nerve. -/
abbrev simplexIndexIso : SimplexIndex.{u} ≅ (simplexCategoryNerve.{u}).op :=
  nerveOpIso (AsSmall.{u} SimplexCategory)

/-- The literal `k`-truncated index inside the opposite simplex nerve. -/
abbrev truncatedPrefix (k : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ ⟶ SimplexIndex.{u} :=
  nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op

theorem range_truncatedPrefix_le (k : ℕ) :
    Subcomplex.range (truncatedPrefix.{u} k ≫ simplexIndexIso.hom) ≤
      fullSubcategory _ (diagramDegreeAtMost.{u} (k : ℕ)) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  change ((AsSmall.down.obj (nerveEquiv (SSet.opObjEquiv ((nerveOpIso _).hom.app (op ⦋0⦌)
    ((truncatedPrefix k).app (op ⦋0⦌) x))))).len : WithBot ℕ) ≤ (k : ℕ)
  have h : nerveEquiv (SSet.opObjEquiv ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app
      (op ⦋0⦌) ((truncatedPrefix k).app (op ⦋0⦌) x))) =
      (((truncatedPrefix k).app (op ⦋0⦌) x).obj 0).unop :=
    nerveOpIso_hom_app_obj _ _ _
  rw [h]
  exact WithBot.coe_le_coe.2 (AsSmall.down.obj (x.obj 0).unop).property

/-- The literal truncated index maps into the Book's truncated index. -/
def truncatedPrefixLift (k : ℕ) :
    nerve (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ ⟶ truncatedIndex.{u} (k : ℕ) :=
  Subcomplex.lift _ (range_truncatedPrefix_le k)

@[reassoc]
theorem truncatedPrefixLift_inclusion (k : ℕ) :
    truncatedPrefixLift.{u} k ≫ inclusion (k : ℕ) = truncatedPrefix k ≫ simplexIndexIso.hom :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- The cone point of the original slice cone over `[d]` is the vertex `[d]`. -/
theorem sliceApexVertex_eq_nerveVertex (k d : ℕ) :
    sliceApexVertex.{u} k d = SSet.const (nerveVertex (op (AsSmall.up.obj ⦋d⦌))) := by
  let K := nerve (rightSlice.{u} (semiTruncatedInclusion k) ⦋d⦌ₛ)
  have hInl : simplicialJoinInl pt K ≫ simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Point.{u})) ×ₘ 𝟙 K) =
      SSet.const (nerveVertex (⟨PUnit.unit⟩ : Point.{u})) ≫ simplicialJoinInl (nerve Point.{u}) K :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality _ _
  change ((simplicialJoinInl pt K ≫ simplicialJoinBifunctor.map
      (SSet.const (nerveVertex (⟨PUnit.unit⟩ : Point.{u})) ×ₘ 𝟙 K)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso Point.{u} _).inv) ≫
      nerveMap (rightSliceConeFunctor (semiTruncatedInclusion k) ⦋d⦌ₛ) ≫ semiSimplexInclusion ≫
        𝟙 _ = _
  rw [hInl]
  change SSet.const (nerveVertex (⟨PUnit.unit⟩ : Point.{u})) ≫
      ((simplicialJoinInl (nerve Point.{u})
        (nerve (rightSlice.{u} (semiTruncatedInclusion k) ⦋d⦌ₛ)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso Point.{u} _).inv) ≫
      nerveMap (rightSliceConeFunctor (semiTruncatedInclusion k) ⦋d⦌ₛ) ≫ semiSimplexInclusion ≫
        𝟙 _) = _
  have hJ : simplicialJoinInl (nerve Point.{u})
      (nerve (rightSlice.{u} (semiTruncatedInclusion k) ⦋d⦌ₛ)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso Point.{u} _).inv =
      nerveMap (Join.inclLeft Point.{u} _) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
  rw [hJ, Category.comp_id]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  rfl

/-- The cone point of the original slice cone over `[d]`, on the opposite simplex nerve. -/
theorem yonedaEquiv_sliceApexVertex (k d : ℕ) :
    SSet.yonedaEquiv (sliceApexVertex.{u} k d ≫ simplexIndexIso.hom) =
      SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋d⦌)) := by
  rw [sliceApexVertex_eq_nerveVertex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

/-- Evaluation of a diagram at a constant point is evaluation at that vertex. -/
theorem diagramEvaluation_const {B : SSet.{u}} (x : B _⦋0⦌) (S : SSet.{u}) :
    diagramEvaluation (SSet.const x) S = evalAtVertex x S := by
  rw [diagramEvaluation, LeanFormalizations.Quasicategories.pointCotensorNatIso_hom_app,
    evalAtVertex, LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation]
  have h : (pre (SSet.const x : pt ⟶ B)).app S ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (pt ◁ (pre (SSet.const x : pt ⟶ B)).app S) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, ← uncurry_eq, uncurry_pre, ← Category.assoc]
  congr 1

/-! ### The normalized unit cylinder -/

/-- The target of the unit at a simplicial object is the vertex of its coskeleton. -/
theorem restriction_extension_vertex {X : SSet.{u}} {n : WithBot ℕ} (R : RightExtension n X)
    (U : (simplexCategoryNerve.{u}).op ⟶ X) :
    (restriction n X ≫ R.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) =
      functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X (R.diagram (inclusion n ≫ U)) := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, functionSpaceVertexEquiv_pre,
    RightExtension.diagram, Equiv.apply_symm_apply]

/-- A simplicial object and its actual coskeleton agree on the literal truncation. -/
theorem truncatedPrefix_rightExtension_diagram {X : SSet.{u}} (k : ℕ)
    (R : RightExtension (k : WithBot ℕ) X) (U : (simplexCategoryNerve.{u}).op ⟶ X) :
    truncatedPrefix k ≫ simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U) =
      truncatedPrefix k ≫ simplexIndexIso.hom ≫ U := by
  rw [← truncatedPrefixLift_inclusion_assoc, R.inclusion_diagram,
    truncatedPrefixLift_inclusion_assoc]

/-- **The `hLower` premise.** A simplicial object and its actual coskeleton have the same
lower matching diagrams. -/
theorem sliceDiagram_rightExtension_diagram {X : SSet.{u}} (k : ℕ)
    (R : RightExtension (k : WithBot ℕ) X) (U : (simplexCategoryNerve.{u}).op ⟶ X) (l : ℕ) :
    sliceDiagram k l (simplexIndexIso.hom ≫ U) =
      sliceDiagram k l (simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U)) :=
  sliceDiagram_eq_of_truncatedRestriction (truncatedPrefix_rightExtension_diagram k R U).symm l

/-- The cylinder on the literal opposite simplex nerve of an edge from `U` to the target
of the unit at `U`. -/
def unitEdgeCylinder {X : SSet.{u}} {n : WithBot ℕ} (R : RightExtension n X)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      ((restriction n X ≫ R.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U))) :
    SimplexIndex.{u} ⊗ I ⟶ X :=
  (simplexIndexIso.hom ▷ I) ≫ edgeCylinder (t.ofEq rfl (restriction_extension_vertex R U))

theorem coneEndMap_zero_unitEdgeCylinder {X : SSet.{u}} {n : WithBot ℕ} (R : RightExtension n X)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      ((restriction n X ≫ R.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U))) :
    coneEndMap SimplexIndex.{u} 0 ≫ unitEdgeCylinder R U t = simplexIndexIso.hom ≫ U := by
  rw [unitEdgeCylinder, coneEndMap_whiskerRight_assoc, coneEndMap_zero_edgeCylinder]

theorem coneEndMap_one_unitEdgeCylinder {X : SSet.{u}} {n : WithBot ℕ} (R : RightExtension n X)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      ((restriction n X ≫ R.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U))) :
    coneEndMap SimplexIndex.{u} 1 ≫ unitEdgeCylinder R U t =
      simplexIndexIso.hom ≫ R.diagram (inclusion n ≫ U) := by
  rw [unitEdgeCylinder, coneEndMap_whiskerRight_assoc, coneEndMap_one_edgeCylinder]

theorem cylinderEdgeAt_unitEdgeCylinder {X : SSet.{u}} {n : WithBot ℕ} (R : RightExtension n X)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      ((restriction n X ≫ R.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U))) (k d : ℕ) :
    cylinderEdgeAt (unitEdgeCylinder R U t) k d =
      (t.map (evalAtVertex (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋d⦌))) X)).edge := by
  rw [cylinderEdgeAt, unitEdgeCylinder, ← Category.assoc, lift_whiskerRight, Category.assoc,
    ← SSet.yonedaEquiv.symm_apply_apply (sliceApexVertex k d ≫ simplexIndexIso.hom),
    yonedaEquiv_sliceApexVertex]
  exact yonedaEquiv_lift_edgeCylinder _ _


theorem whiskerRight_unitEdgeCylinder {X : SSet.{u}} (k : ℕ) (R : RightExtension (k : WithBot ℕ) X)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      ((restriction (k : WithBot ℕ) X ≫ R.extension).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)))
    (ht : (t.map (restriction (k : WithBot ℕ) X)).edge =
      (Edge.id ((restriction (k : WithBot ℕ) X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U))).edge) :
    (truncatedPrefix k ▷ I) ≫ unitEdgeCylinder R U t =
      fst _ I ≫ truncatedPrefix k ≫ simplexIndexIso.hom ≫ U := by
  have hEdge : edgeCylinder ((t.ofEq rfl (restriction_extension_vertex R U)).map
      ((pre (inclusion (k : WithBot ℕ))).app X)) =
      edgeCylinder (Edge.id (functionSpaceVertexEquiv _ X (inclusion (k : WithBot ℕ) ≫ U))) := by
    apply edgeCylinder_eq_of_edge
    rw [Edge.map_edge] at ht
    rw [Edge.map_edge]
    change ((pre (inclusion (k : WithBot ℕ))).app X).app (op ⦋1⦌) t.edge = _
    rw [ht, Edge.id_edge, Edge.id_edge, functionSpaceVertexEquiv_pre]
  rw [unitEdgeCylinder, ← Category.assoc, ← comp_whiskerRight, ← truncatedPrefixLift_inclusion,
    comp_whiskerRight, Category.assoc, whiskerRight_edgeCylinder, hEdge, edgeCylinder_id,
    whiskerRight_fst_assoc, truncatedPrefixLift_inclusion_assoc]

/-- The actual coskeleton right extension has an adjunction unit (HTT 5.2.2.8), so the unit
premises below are satisfiable for every `RightExtension`. -/
theorem exists_isUnit_of_rightExtension {X : SSet.{u}} [X.Quasicategory] {n : WithBot ℕ}
    (R : RightExtension n X) :
    letI := functorSimplicialSet_quasicategory (simplexCategoryNerve.{u}).op X
    ∃ η : AdjunctionUnitTransformation (restriction n X) R.extension, η.IsUnit := by
  let := functorSimplicialSet_quasicategory (simplexCategoryNerve.{u}).op X
  let := functorSimplicialSet_quasicategory (truncatedIndex.{u} n) X
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 R.adjunction

/-- **The normalized unit cylinder (HTT 6.5.3.9).** For the actual coskeleton right extension
and its unit, there is an edge `t` from `U` to the unit target whose homotopy class is the
unit followed by an automorphism `w` of the coskeleton. Its cylinder `T` on the literal
opposite simplex nerve is constant on the `k`-truncation, begins at `U`, ends at the
coskeleton, and at the apex `[d]` its edge is the evaluation of `t` at the vertex `[d]`.
These are the `T`, `hT`, `hT₀` and `hT₁` premises of `exists_stageChain_homotopic_unit`. -/
theorem exists_normalizedUnitCylinder {X : SSet.{u}} [X.Quasicategory] (k : ℕ)
    (R : RightExtension (k : WithBot ℕ) X)
    (η : AdjunctionUnitTransformation (restriction (k : WithBot ℕ) X) R.extension)
    (hη : letI := functorSimplicialSet_quasicategory (simplexCategoryNerve.{u}).op X
      η.IsUnit)
    (U : (simplexCategoryNerve.{u}).op ⟶ X) :
    let v := functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X
    let V := (restriction (k : WithBot ℕ) X ≫ R.extension).app (op ⦋0⦌) (v U)
    ∃ (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge (v U) V)
      (w : HomotopyCategory.mk V ⟶ HomotopyCategory.mk V),
      IsIso w ∧ HomotopyCategory.homMk t = HomotopyCategory.homMk (η.component (v U)) ≫ w ∧
      ∃ T : SimplexIndex.{u} ⊗ I ⟶ X,
        (let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op;
          (i ▷ I) ≫ T = fst _ I ≫ i ≫ simplexIndexIso.hom ≫ U) ∧
        coneEndMap SimplexIndex.{u} 0 ≫ T = simplexIndexIso.hom ≫ U ∧
        coneEndMap SimplexIndex.{u} 1 ≫ T =
          simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U) ∧
        ∀ d : ℕ, cylinderEdgeAt T k d =
          (t.map (evalAtVertex
            (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋d⦌))) X)).edge := by
  intro v V
  let : ((ihom (simplexCategoryNerve.{u}).op).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ X
  obtain ⟨hUV, t, w, hw, ht, hClass⟩ :=
    exists_unitRepresentative_fixed_on_truncation (inclusion (k : WithBot ℕ)) R.restriction_eq η hη
      (v U)
  have ht' : (t.map (restriction (k : WithBot ℕ) X)).edge =
      (Edge.id ((restriction (k : WithBot ℕ) X).app (op ⦋0⦌) (v U))).edge := by
    rw [ht]
    rfl
  exact ⟨t, w, hw, hClass, unitEdgeCylinder R U t, whiskerRight_unitEdgeCylinder k R U t ht',
    coneEndMap_zero_unitEdgeCylinder R U t, coneEndMap_one_unitEdgeCylinder R U t,
    cylinderEdgeAt_unitEdgeCylinder R U t k⟩

/-- A factorization in the homotopy category through an automorphism survives any map of
simplicial sets. -/
theorem exists_isIso_homMk_map {Y Z : SSet.{u}} (f : Y ⟶ Z) {a b : Y _⦋0⦌} {t e : Edge a b}
    {w : HomotopyCategory.mk b ⟶ HomotopyCategory.mk b} (hw : IsIso w)
    (h : HomotopyCategory.homMk t = HomotopyCategory.homMk e ≫ w) :
    ∃ w' : HomotopyCategory.mk (f.app (op ⦋0⦌) b) ⟶ HomotopyCategory.mk (f.app (op ⦋0⦌) b),
      IsIso w' ∧ HomotopyCategory.homMk (t.map f) = HomotopyCategory.homMk (e.map f) ≫ w' :=
  ⟨(mapHomotopyCategory f).map w, Functor.map_isIso _ _, by
    rw [← mapHomotopyCategory_map_homMk, h, Functor.map_comp, mapHomotopyCategory_map_homMk]
    rfl⟩

open Classical in
/-- **HTT 6.5.3.9, the finite matching chain for the actual coskeleton unit.** Let `X` be a
quasicategory with countable limits, `R` the actual `k`-coskeleton right extension with unit
`η`, and `U` a simplicial object of `X` on the literal opposite simplex nerve. Assume `U` is
`(k+1)`-coskeletal and its coskeleton is `k`-coskeletal, both on the simplex index. Then the
normalized unit edge `t` (the unit followed by an automorphism `w` of the coskeleton) and a
chain of stage limit cones exist, beginning with the original lower matching cone of the
coskeleton and ending with the original full cone of `U`, whose composite stage edge is
homotopic, with the same endpoints, to the reversed evaluation of `t` at `[m]`; that
evaluation is the evaluated unit at `[m]` followed by an automorphism. The `hLower`,
`hPush`, `T`, `hT`, `hT₀` and `hT₁` premises of `exists_stageChain_homotopic_unit` are
discharged here. -/
theorem exists_stageChain_homotopic_normalizedUnit {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) {k m : ℕ} (R : RightExtension (k : WithBot ℕ) X)
    (η : AdjunctionUnitTransformation (restriction (k : WithBot ℕ) X) R.extension)
    (hη : letI := functorSimplicialSet_quasicategory (simplexCategoryNerve.{u}).op X
      η.IsUnit)
    (U : (simplexCategoryNerve.{u}).op ⟶ X)
    (hU : IsCoskeletal (k + 1) (simplexIndexIso.hom ≫ U))
    (hV : IsCoskeletal k (simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U)))
    (full : Finset (TopFace k m)) (hFullMem : ∀ f, f ∈ full) (hNonempty : full ≠ ∅) :
    let v := functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X
    let V := (restriction (k : WithBot ℕ) X ≫ R.extension).app (op ⦋0⦌) (v U)
    let ev := evalAtVertex (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌))) X
    let : X.op.Quasicategory := quasicategory_op
    ∃ (t : ((ihom (simplexCategoryNerve.{u}).op).obj X).Edge (v U) V)
      (w : HomotopyCategory.mk V ⟶ HomotopyCategory.mk V),
      IsIso w ∧ HomotopyCategory.homMk t = HomotopyCategory.homMk (η.component (v U)) ≫ w ∧
      (∃ w' : HomotopyCategory.mk (ev.app (op ⦋0⦌) V) ⟶ HomotopyCategory.mk (ev.app (op ⦋0⦌) V),
        IsIso w' ∧ HomotopyCategory.homMk (t.map ev) =
          HomotopyCategory.homMk ((η.component (v U)).map ev) ≫ w') ∧
      ∃ c : ∀ s : Finset (TopFace k m), FaceLimitCone (simplexIndexIso.hom ≫ U) (stage s),
        c ∅ = originalEmptyStageLimit hV (sliceDiagram_rightExtension_diagram k R U m) ∧
        c full = originalFullStageLimit hU full hFullMem ∧
        ∃ (hle : stage.{u} (∅ : Finset (TopFace k m)) ≤ stage full) (σ : X.op _⦋1⦌),
          StageEdge hle (c ∅) (c full) σ ∧
          ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram (c ∅).cone))
              (coneApex (oppositeLimitConeDiagram (c full).cone)),
            f.edge = σ ∧
            f'.edge = opObjEquiv.symm (t.map ev).edge ∧
            HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro v V ev _
  obtain ⟨t, w, hw, hClass, T, hT, hT₀, hT₁, hEdge⟩ := exists_normalizedUnitCylinder k R η hη U
  obtain ⟨c, hEmpty, hFull, hle, σ, hσ, f, f', hf, hf', hff'⟩ :=
    exists_stageChain_homotopic_unit hU hV (sliceDiagram_rightExtension_diagram k R U)
      (hPush_of_admitsCountableLimits hX) full hFullMem hNonempty T hT hT₀ hT₁
  exact ⟨t, w, hw, hClass, exists_isIso_homMk_map ev hw hClass, c, hEmpty, hFull, hle, σ, hσ,
    f, f', hf, hEdge m ▸ hf', hff'⟩

end

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
