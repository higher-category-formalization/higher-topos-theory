module

import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.ProductSections
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import HigherToposTheory.Chapter6.CartesianSectionsColimitFormula
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Pairs of spaces as Cartesian sections

Let `S` be the simplicial set with two vertices and no other nondegenerate simplices, and let
`p : spaces × S ⟶ S` be the projection. A Cartesian section of `p` is a pair of spaces, and the
evaluations at the two points of `S` have left adjoints by Kan extension. So Lemma 6.3.3.7 applies
without further hypotheses: it writes the identity functor of the ∞-category of pairs of spaces as
the colimit of the two functors `(X₀, X₁) ↦ L s (X_s)`. The pair consisting of the empty space and
a point shows that the two evaluations differ.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (sectionSpace)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.ParametrizedFatUndercategory (constantShapeVertexIso)
open scoped Simplicial

noncomputable section

private abbrev Two : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)

private abbrev Base : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Two.op

private def point (i : Fin 2) : Base _⦋0⦌ := ULift.up i

private abbrev proj : spaces.{0} ⊗ Base ⟶ Base := snd _ _

private theorem isCartesianFibration_proj : IsCartesianFibration proj := by
  have h : IsPullback (fst spaces.{0} Base) proj (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _) :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀
  exact isCartesianFibration_of_isPullback h (MarkedSSet.isCartesianFibration_toPoint _)

/-- Every simplex of the base is constant. -/
private theorem edge_eq_const (ε : (Δ[1] : SSet.{1}) ⟶ Base) : ∃ s, ε = SSet.const s := by
  refine ⟨ULift.up (SSet.yonedaEquiv ε).down, ?_⟩
  apply SSet.yonedaEquiv.injective
  rfl

private theorem isIso_ι : IsIso (cartesianSections proj).ι := by
  have h : SSet.Subcomplex.range (𝟙 (sectionSpace proj (𝟙 Base))) ≤ cartesianSections proj := by
    rw [range_le_cartesianSections_iff]
    intro v ε
    obtain ⟨s, rfl⟩ := edge_eq_const ε
    rw [SSet.const_comp]
    exact isCartesianFibration_proj.isCartesianEdge_const _
  refine ⟨SSet.Subcomplex.lift (𝟙 _) h, ?_, SSet.Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (cartesianSections proj).ι, Category.assoc, SSet.Subcomplex.lift_ι,
    Category.comp_id, Category.id_comp]

/-- Cartesian sections of the projection are maps `S ⟶ spaces`. -/
private def pairs : (cartesianSections proj : SSet.{1}) ≅ (ihom Base).obj spaces.{0} :=
  have := isIso_ι
  asIso (cartesianSections proj).ι ≪≫ (functorProductSectionIso Base spaces.{0}).symm

private theorem evaluation_eq (s : Base _⦋0⦌) :
    cartesianSectionsEvaluation proj s =
      pairs.hom ≫ evalAtVertex s spaces.{0} ≫ (constantShapeVertexIso _ (SSet.const s)).inv := by
  rw [← functorProductSectionIso_evaluation]
  simp only [pairs, Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
    Iso.inv_hom_id_assoc]
  exact congrArg _ (Category.comp_id _).symm

private instance : ((ihom Base).obj spaces.{0}).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

private theorem isIso_evalAtVertex {A D : SSet.{1}} [∀ d, Subsingleton (A.obj d)] (a : A _⦋0⦌) :
    IsIso (evalAtVertex a D) := by
  have h {K : SSet.{1}} (t : K ⟶ (ihom A).obj D) :
      snd _ _ ≫ t ≫ evalAtVertex a D = uncurry t := by
    rw [comp_evalAtVertex, ← Category.assoc]
    refine Eq.trans (congrArg (· ≫ uncurry t) ?_) (Category.id_comp _)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    ext d x
    exact Subsingleton.elim (α := A.obj d) _ _
  refine ⟨curry (snd _ _), uncurry_injective ?_, ?_⟩
  · rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, ← h, Category.id_comp]
  · rw [comp_evalAtVertex, uncurry_curry, lift_snd]

private theorem exists_leftAdjoint (s : Base _⦋0⦌) :
    ∃ L, IsQuasicategoryLeftAdjoint L (cartesianSectionsEvaluation proj s) := by
  let A : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}).op
  let i : A ⟶ Base := (SSet.uliftFunctor.{1, 0}).map
    (SSet.opFunctor.map (SSet.const (Y := Two) s.down))
  obtain ⟨F, hF⟩ := exists_leftAdjoint_presheafRestriction (SSet.const (Y := Two) s.down)
  have hA (d) : Subsingleton (A.obj d) := by
    have : Subsingleton ((Δ[0] : SSet.{0}).obj d) := by
      obtain ⟨n⟩ := d
      exact ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    exact ⟨fun x y ↦ ULift.down_injective (Subsingleton.elim (α := (Δ[0] : SSet.{0}).obj d) _ _)⟩
  let a : A _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
  have : IsIso (evalAtVertex a spaces.{0}) := isIso_evalAtVertex a
  have : ((ihom A).obj spaces.{0}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : InnerFibration proj := isCartesianFibration_proj.innerFibration
  have : (sectionSpace proj (𝟙 Base)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration proj _
  have : (pullback proj (SSet.const (X := (Δ[0] : SSet.{1})) s)).Quasicategory :=
    SSet.quasicategory_of_innerFibration
      (pullback.snd proj (SSet.const (X := (Δ[0] : SSet.{1})) s))
  let e : pullback proj (SSet.const s) ≅ (ihom A).obj spaces.{0} :=
    constantShapeVertexIso _ (SSet.const s) ≪≫ (asIso (evalAtVertex a spaces.{0})).symm
  have h : cartesianSectionsEvaluation proj s = (pairs.hom ≫ (pre i).app _) ≫ e.inv := by
    have hi : (pre i).app spaces.{0} ≫ evalAtVertex a spaces.{0} = evalAtVertex s spaces.{0} :=
      pre_app_comp_evalAtVertex _ _ _
    rw [evaluation_eq, ← hi]
    rfl
  rw [h]
  exact ⟨_, isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ hF (isQuasicategoryLeftAdjoint_of_iso pairs.symm))⟩

private def spaceAt (i : Fin 2) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin i.val)))

private theorem spaceAt_injective : Function.Injective spaceAt := by
  intro i j h
  apply Fin.ext
  simpa [spaceAt, spaces.vertexEquiv_ofKan] using
    congrArg (fun x ↦ Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h

private def emptyAndPointMap : Base ⟶ spaces.{0} where
  app n := ↾fun i ↦ (SSet.const (X := Base) (spaceAt i.down)).app n i
  naturality m n φ := by
    ext i
    exact ConcreteCategory.congr_hom ((SSet.const (X := Base) (spaceAt i.down)).naturality φ) i

/-- The pair consisting of the empty space and a point. -/
private def emptyAndPoint : (cartesianSections proj : SSet.{1}) _⦋0⦌ :=
  pairs.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ emptyAndPointMap)

/-- The fibre of the projection over a point is the ∞-category of spaces. -/
private def fibreIso (s : Base _⦋0⦌) :
    pullback proj (SSet.const (X := (Δ[0] : SSet.{1})) s) ≅ spaces.{0} :=
  constantShapeVertexIso _ (SSet.const s)

/-- The space at the point `s` of a pair of spaces. -/
private def component (s : Base _⦋0⦌) (x : (cartesianSections proj : SSet.{1}) _⦋0⦌) :
    spaces.{0} _⦋0⦌ :=
  (fibreIso s).hom.app (op ⦋0⦌) ((cartesianSectionsEvaluation proj s).app (op ⦋0⦌) x)

private theorem component_emptyAndPoint (i : Fin 2) :
    component (point i) emptyAndPoint = spaceAt i := by
  have h : pairs.inv ≫ cartesianSectionsEvaluation proj (point i) ≫ (fibreIso (point i)).hom =
      evalAtVertex (point i) spaces.{0} := by
    rw [evaluation_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg _ (fibreIso (point i)).inv_hom_id).trans (Category.comp_id _)
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ emptyAndPointMap)) h).trans
    ?_
  rw [evalAtVertex_app_functionSpaceVertexEquiv]
  simp [emptyAndPointMap, point]

/-- The identity functor of the ∞-category of pairs of spaces is the colimit of the two functors
`L s ∘ ev_s`, and the two evaluations take different values. -/
example : ∃ L : ∀ s, pullback proj (SSet.const s) ⟶ (cartesianSections proj : SSet.{1}),
    (∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation proj s)) ∧
    (∃ c : simplicialJoin Base (Δ[0] : SSet.{1}) ⟶
        (ihom (cartesianSections proj : SSet.{1})).obj (cartesianSections proj : SSet.{1}),
      IsColimitDiagram c ∧
      SSet.yonedaEquiv (simplicialJoinInr Base Δ[0] ≫ c) = functionSpaceVertexEquiv _ _ (𝟙 _) ∧
      ∀ i : Fin 2, AreHomotopic
        ((functionSpaceVertexEquiv _ _).symm
          ((simplicialJoinInl Base Δ[0] ≫ c).app (op ⦋0⦌) (point i)))
        (cartesianSectionsEvaluation proj (point i) ≫ L (point i))) ∧
    component (point 0) emptyAndPoint ≠ component (point 1) emptyAndPoint := by
  choose L hL using exists_leftAdjoint
  obtain ⟨c, hc, hr, hl⟩ :=
    exists_isColimitDiagram_id_cartesianSections proj isCartesianFibration_proj L hL
  refine ⟨L, hL, ⟨c, hc, hr, fun i ↦ hl (point i)⟩, fun h ↦ ?_⟩
  rw [component_emptyAndPoint, component_emptyAndPoint] at h
  exact absurd (spaceAt_injective h) (by decide)

/-- The pair of the empty space and a point is itself the colimit of a diagram with values
`L s (X_s)`. -/
example (L : ∀ s, pullback proj (SSet.const s) ⟶ (cartesianSections proj : SSet.{1}))
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s) (cartesianSectionsEvaluation proj s)) :
    ∃ c : simplicialJoin Base (Δ[0] : SSet.{1}) ⟶ (cartesianSections proj : SSet.{1}),
      IsColimitDiagram c ∧ SSet.yonedaEquiv (simplicialJoinInr Base Δ[0] ≫ c) = emptyAndPoint :=
  let ⟨c, hc, hr, _⟩ :=
    exists_isColimitDiagram_vertex_cartesianSections proj isCartesianFibration_proj L hL _
  ⟨c, hc, hr⟩

end
