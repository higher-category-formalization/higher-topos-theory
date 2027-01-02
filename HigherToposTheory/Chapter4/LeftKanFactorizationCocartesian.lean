module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import all HigherToposTheory.Chapter4.GeneralLeftExtension
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CovariantMappingSimplexFibers
import LeanFormalizations.Quasicategories.CovariantMappingSimplexInitialCylinder
import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarkedEdgeCoordinates
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# CoCartesian fibrancy of left Kan extension factorizations

[HTT Remark 4.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=304),
April 9, 2017, printed p. 286.

The time-one cylinder of a single arrow is the covariant mapping simplex of
its two-object diagram. For opposites of maps of quasicategories, the Book's
Cartesian interval correspondence provides a coCartesian comparison after
opposition. Functorial quasicategory replacement then provides such a comparison
for any simplicial map. The graph factorization over the interval carries
Cartesian lifts to the prescribed total space, and opposition gives the result
for coCartesian lifts.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev P := (Δ[0] : SSet.{u})

private theorem pointSimplex_subsingleton (d : SimplexCategoryᵒᵖ) : Subsingleton (P.{u}.obj d) where
  allEq x y := stdSimplex.objEquiv.injective
    ((SimplexCategory.eq_const_to_zero (stdSimplex.objEquiv x)).trans
      (SimplexCategory.eq_const_to_zero (stdSimplex.objEquiv y)).symm)

private theorem categoricalFibrations_toInterval {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ I) : categoricalFibrations p := by
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  apply categoricalFibrations_of_quasicategoryIsofibrations
  apply (quasicategoryIsofibrations_iff p).2
  refine ⟨(innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) p).2
    inferInstance, ⟨?_⟩⟩
  intro a b sq
  refine CommSq.HasLift.mk' ⟨stdSimplex.isTerminalObj₀.from _ ≫ a, ?_, ?_⟩
  · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (coherentIso.sourceInclusion ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  · apply stdSimplex_hom_ext_on_vertices
    intro x
    have h₀ : b.app (op ⦋0⦌) coherentIso.x₀ = (a ≫ p).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
      have h := congrArg SSet.yonedaEquiv sq.w
      rw [SSet.yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const] at h
      have hPoint : stdSimplex.obj₀Equiv.{u}.symm 0 = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
        (pointSimplex_subsingleton _).elim _ _
      rw [hPoint]
      exact h.symm
    have h₁ : b.app (op ⦋0⦌) coherentIso.x₀ = b.app (op ⦋0⦌) x := by
      let f := b ≫ (stdSimplex.isoNerve.{u} 1).hom
      let e : Edge coherentIso.x₀ x := nerve.homEquiv.symm default
      let e' : Edge (f.app _ coherentIso.x₀) (f.app _ x) := e.map f
      let e'' : Edge (f.app _ x) (f.app _ coherentIso.x₀) :=
        ((nerve.homEquiv (x := x) (y := coherentIso.x₀)).symm default).map f
      have he : nerveEquiv (f.app _ coherentIso.x₀) = nerveEquiv (f.app _ x) :=
        le_antisymm (leOfHom (nerve.homEquiv e')) (leOfHom (nerve.homEquiv e''))
      exact (ConcreteCategory.bijective_of_isIso ((stdSimplex.isoNerve 1).hom.app _)).1
        (nerveEquiv.injective he)
    change (a ≫ p).app (op ⦋0⦌) ((stdSimplex.isTerminalObj₀.from coherentIso).app _ x) = _
    have hUnique : (stdSimplex.isTerminalObj₀.from coherentIso).app _ x =
        stdSimplex.obj₀Equiv.symm 0 := (pointSimplex_subsingleton _).elim _ _
    rw [hUnique, ← h₀, h₁]

/-- The original graph argument adapted
[the pinned Shared Brown factorization](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/CategoricalBrownFactorization.lean)
to the pullback over the interval. Copyright (c) 2026 the lean-formalizations
contributors. Used under Apache-2.0, reproduced in
`LICENSES/lean-formalizations-Apache-2.0.txt`. The present proof uses the general
categorical-fibration transport theorem. -/
private theorem isCartesianFibration_of_equivalence_over_interval {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ I) (q : Y ⟶ I)
    (s : X ⟶ Y) (hs : s ≫ q = p) (he : categoricalEquivalences s)
    (hp : IsCartesianFibration p) : IsCartesianFibration q := by
  exact (CartesianIntervalCorrespondence.isCartesianFibration_iff_of_equivalence_over s q
    (categoricalFibrations_toInterval q)
    (hs.symm ▸ categoricalFibrations_toInterval p) he).1 (hs.symm ▸ hp)

/-! ### The two-object mapping simplex -/

private abbrev intervalVertex (i : Fin 2) : P.{u} ⟶ I.{u} :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

private theorem intervalVertex_eq_const (i : Fin 2) :
    intervalVertex i = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  apply stdSimplex.ext
  intro j
  rfl

private abbrev intervalDiagramMap (A : Fin 2 ⥤ SSet.{u}) : A.obj 0 ⟶ A.obj 1 :=
  A.map (homOfLE (Fin.zero_le 1))

private def pointPrismIso (X : SSet.{u}) : X ≅ X ⊗ P.{u} where
  hom := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  inv := fst _ _
  hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def mappingSimplexVertexIn (A : Fin 2 ⥤ SSet.{u}) (i : Fin 2) :
    A.obj i ⟶ covariantMappingSimplex A :=
  (covariantMappingSimplexZeroIso
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom.toFunctor ⋙ A)).inv ≫
    covariantMappingSimplexMap A (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

private theorem firstProductMap_point (B : Fin 1 ⥤ SSet.{u}) :
    covariantMappingSimplexInitialProductMap B = fst _ P.{u} ≫ (covariantMappingSimplexZeroIso B).inv := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  rw [covariantMappingSimplexInitialProductMap_app]
  change _ = (covariantMappingSimplexZeroIso B).inv.app d x
  rw [covariantMappingSimplexZeroIso_inv_app, SimplexCategory.eq_const_to_zero (stdSimplex.objEquiv t)]
  have h : (homOfLE (Fin.zero_le ((SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom 0))) =
      𝟙 (0 : Fin 1) := Subsingleton.elim _ _
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (B.map (homOfLE (Fin.zero_le (0 : Fin 1)))).app d x = x
  rw [show homOfLE (Fin.zero_le (0 : Fin 1)) = 𝟙 (0 : Fin 1) from Subsingleton.elim _ _,
    B.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isPushout_intervalMappingSimplex (A : Fin 2 ⥤ SSet.{u}) :
    IsPushout (SSet.ι₁ : A.obj 0 ⟶ A.obj 0 ⊗ I.{u}) (intervalDiagramMap A)
      (covariantMappingSimplexInitialProductMap A) (mappingSimplexVertexIn A 1) := by
  let d := SimplexCategory.δ (0 : Fin 2)
  let B := d.toOrderHom.toFunctor ⋙ A
  let e₁ := pointPrismIso (A.obj 0)
  let e₃ : A.obj 1 ≅ covariantMappingSimplex B := (covariantMappingSimplexZeroIso B).symm
  have hd : d = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have h₁ : e₁.hom ≫ (A.obj 0 ◁ stdSimplex.map d) = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e₁, pointPrismIso]
    · change _ = SSet.const (stdSimplex.obj₀Equiv.symm 1)
      rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
      change _ ≫ stdSimplex.δ (0 : Fin 2) = _
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hAttach := covariantMappingSimplexTailAttachment_eq_initialTransition A
  change covariantMappingSimplexProductRestriction A (stdSimplex.map d) ≫
    (isPullback_covariantMappingSimplexMap A d).isoPullback.inv =
    (intervalDiagramMap A ▷ P.{u}) ≫ covariantMappingSimplexInitialProductMap B at hAttach
  refine (isPushout_covariantMappingSimplex_firstCoface A).flip.of_iso'
    e₁ (.refl _) e₃ (.refl _) ?_ ?_ (by simp) ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using h₁
  · rw [hAttach, firstProductMap_point B]
    have hwhisker : intervalDiagramMap A ▷ P.{u} ≫ fst (B.obj (0 : Fin 1)) P.{u} =
        fst (A.obj 0) P.{u} ≫ intervalDiagramMap A :=
      CartesianMonoidalCategory.whiskerRight_fst _ _
    rw [reassoc_of% hwhisker]
    simp [e₁, e₃, pointPrismIso]
  · simp only [Iso.refl_hom, Category.comp_id, e₃, Iso.symm_hom, mappingSimplexVertexIn]
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    rw [NatTrans.comp_app, NatTrans.comp_app]
    change (covariantMappingSimplexMap A d).app j ((covariantMappingSimplexZeroIso B).inv.app j x) =
      (covariantMappingSimplexMap A (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app j
        ((covariantMappingSimplexZeroIso ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom.toFunctor ⋙ A)).inv.app j x)
    rw [covariantMappingSimplexZeroIso_inv_app, covariantMappingSimplexZeroIso_inv_app]
    refine Sigma.ext ?_ (heq_of_eq rfl)
    apply SimplexCategory.Hom.ext
    ext k
    exact rfl

private def intervalMappingSimplexIso (A : Fin 2 ⥤ SSet.{u}) :
    LeftExtensionCylinder (intervalDiagramMap A) ≅ covariantMappingSimplex A :=
  (LeftExtensionCylinder.isPushout _).isoIsPushout _ _ (isPushout_intervalMappingSimplex A)

private theorem mappingSimplexVertexIn_app (A : Fin 2 ⥤ SSet.{u}) (i : Fin 2)
    (d : SimplexCategoryᵒᵖ) (x : (A.obj i).obj d) :
    (mappingSimplexVertexIn A i).app d x =
      (⟨SimplexCategory.const d.unop ⦋1⦌ i, x⟩ : (covariantMappingSimplex A).obj d) := by
  let j := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  change (covariantMappingSimplexMap A j).app d
    ((covariantMappingSimplexZeroIso (j.toOrderHom.toFunctor ⋙ A)).inv.app d x) = _
  rw [covariantMappingSimplexZeroIso_inv_app]
  refine Sigma.ext ?_ (heq_of_eq rfl)
  apply SimplexCategory.Hom.ext
  ext k
  rfl

private theorem firstProductMap_source (A : Fin 2 ⥤ SSet.{u}) :
    SSet.ι₀ ≫ covariantMappingSimplexInitialProductMap A = mappingSimplexVertexIn A 0 := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rw [mappingSimplexVertexIn_app]
  change (covariantMappingSimplexInitialProductMap A).app d
    (x, (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app d x) = _
  rw [covariantMappingSimplexInitialProductMap_app]
  have hb : stdSimplex.objEquiv
      ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : A.obj 0 ⟶ I.{u}).app d x) =
      SimplexCategory.const d.unop ⦋1⦌ 0 := by
    apply SimplexCategory.Hom.ext
    ext k
    rfl
  rw [hb]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (A.map (homOfLE (Fin.zero_le (0 : Fin 2)))).app d x = x
  rw [show homOfLE (Fin.zero_le (0 : Fin 2)) = 𝟙 (0 : Fin 2) from Subsingleton.elim _ _,
    A.map_id]
  rfl

private theorem mappingSimplexVertexIn_projection (A : Fin 2 ⥤ SSet.{u}) (i : Fin 2) :
    mappingSimplexVertexIn A i ≫ covariantMappingSimplexProjection A =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change (covariantMappingSimplexProjection A).app d ((mappingSimplexVertexIn A i).app d x) = _
  rw [mappingSimplexVertexIn_app]
  apply stdSimplex.ext
  intro k
  rfl

private theorem intervalMappingSimplexIso_projection (A : Fin 2 ⥤ SSet.{u}) :
    (intervalMappingSimplexIso A).hom ≫ covariantMappingSimplexProjection A =
      LeftExtensionCylinder.projection (intervalDiagramMap A) := by
  unfold intervalMappingSimplexIso
  apply (LeftExtensionCylinder.isPushout _).hom_ext
  · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom _ _
      (LeftExtensionCylinder.isPushout _) (isPushout_intervalMappingSimplex A),
      covariantMappingSimplexInitialProductMap_projection, LeftExtensionCylinder.prismIn_projection]
  · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom _ _
      (LeftExtensionCylinder.isPushout _) (isPushout_intervalMappingSimplex A),
      mappingSimplexVertexIn_projection, LeftExtensionCylinder.targetIn_projection]

private theorem interval_simplex_edge_cases (f : ⦋1⦌ ⟶ ⦋1⦌) :
    f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨ f = 𝟙 _ ∨ f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
  have h := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rcases Fin.eq_zero_or_eq_succ (f.toOrderHom 0) with a | ⟨i, a⟩
  · rcases Fin.eq_zero_or_eq_succ (f.toOrderHom 1) with b | ⟨j, b⟩
    · exact Or.inl (SimplexCategory.Hom.ext_one_left _ _ a b)
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact Or.inr (Or.inl (SimplexCategory.Hom.ext_one_left _ _ a b))
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have a' : f.toOrderHom 0 = 1 := a
    have b : f.toOrderHom 1 = 1 := le_antisymm (Fin.le_last _) (a' ▸ h)
    exact Or.inr (Or.inr (SimplexCategory.Hom.ext_one_left _ _ a b))

private theorem constant_markedEdge (A : Fin 2 ⥤ SSet.{u}) (i : Fin 2) (x : (A.obj i) _⦋0⦌) :
    SSet.yonedaEquiv.symm (⟨SimplexCategory.const ⦋1⦌ ⦋1⦌ i, (A.obj i).σ 0 x⟩ :
      (covariantMappingSimplex A) _⦋1⦌) =
      (SSet.const x : I.{u} ⟶ A.obj i) ≫ mappingSimplexVertexIn A i := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, mappingSimplexVertexIn_app]
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
    SSet.yonedaEquiv_const]

private theorem crossing_markedEdge (A : Fin 2 ⥤ SSet.{u}) (x : (A.obj 0) _⦋0⦌) :
    SSet.yonedaEquiv.symm (⟨𝟙 ⦋1⦌, (A.obj 0).σ 0 x⟩ : (covariantMappingSimplex A) _⦋1⦌) =
      IntervalCorrespondence.intervalEdge x ≫ covariantMappingSimplexInitialProductMap A := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hEdge : SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x) =
      ((A.obj 0).σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    apply Prod.ext
    · change SSet.yonedaEquiv ((IntervalCorrespondence.intervalEdge x) ≫ fst _ _) = _
      rw [CartesianMonoidalCategory.lift_fst, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    · change SSet.yonedaEquiv ((IntervalCorrespondence.intervalEdge x) ≫ snd _ _) = _
      rw [CartesianMonoidalCategory.lift_snd]
      rfl
  rw [hEdge]
  change _ = (covariantMappingSimplexInitialProductMap A).app (op ⦋1⦌)
    ((A.obj 0).σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  rw [covariantMappingSimplexInitialProductMap_app, Equiv.apply_symm_apply]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (A.obj 0).σ 0 x = (A.map (homOfLE (Fin.zero_le (0 : Fin 2)))).app _ ((A.obj 0).σ 0 x)
  rw [show homOfLE (Fin.zero_le (0 : Fin 2)) = 𝟙 (0 : Fin 2) from Subsingleton.elim _ _, A.map_id]
  rfl

private theorem exists_categoricalComparison_of_associatedLeft (A : Fin 2 ⥤ SSet.{u})
    (M : IntervalCorrespondence (A.obj 0) (A.obj 1)) (hp : IsCocartesianFibration M.projection)
    (H : M.Cylinder M.sourceInclusion (intervalDiagramMap A ≫ M.targetInclusion))
    (hH : ∀ x, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ H.hom)) :
    ∃ j : LeftExtensionCylinder (intervalDiagramMap A) ⟶ M.total,
      categoricalEquivalences j ∧
        j ≫ M.projection = LeftExtensionCylinder.projection (intervalDiagramMap A) ∧
        LeftExtensionCylinder.prismIn (intervalDiagramMap A) ≫ j = H.hom ∧
        LeftExtensionCylinder.targetIn (intervalDiagramMap A) ≫ j = M.targetInclusion := by
  let t := isPushout_intervalMappingSimplex A
  let q := t.desc H.hom M.targetInclusion H.atTarget
  have hPrism : covariantMappingSimplexInitialProductMap A ≫ q = H.hom := t.inl_desc _ _ _
  have hTarget : mappingSimplexVertexIn A 1 ≫ q = M.targetInclusion := t.inr_desc _ _ _
  have hSource : mappingSimplexVertexIn A 0 ≫ q = M.sourceInclusion := by
    rw [← firstProductMap_source, Category.assoc, hPrism]
    exact H.atSource
  have hBase : q ≫ M.projection = covariantMappingSimplexProjection A := by
    apply t.hom_ext
    · rw [← Category.assoc, hPrism, H.over, covariantMappingSimplexInitialProductMap_projection]
    · rw [← Category.assoc, hTarget, mappingSimplexVertexIn_projection]
      rw [IntervalCorrespondence.targetInclusion, Category.assoc, pullback.condition,
        SSet.comp_const, SSet.comp_const]
  have hi := intervalVertex_eq_const.{u}
  have hFst (i : Fin 2) : (pullback.congrHom rfl (hi i)).hom ≫
      pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
      pullback.fst M.projection (intervalVertex i) := by
    simp [pullback.congrHom]
  have hQ : IsCovariantMappingSimplexQuasiEquivalence A M.projection q := by
    refine ⟨(isCocartesianFibration_iff_shared _).1 hp, hBase, ?_, ?_⟩
    · intro e he
      let f := stdSimplex.objEquiv (SSet.yonedaEquiv (e ≫ covariantMappingSimplexProjection A))
      have hf : e ≫ covariantMappingSimplexProjection A = stdSimplex.map f := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
      let k := covariantMappingSimplexMarkedEdgeEquiv A f
      let z : {e : I.{u} ⟶ covariantMappingSimplex A //
          e ∈ covariantMappingSimplexMarkedEdges A ∧ e ≫ covariantMappingSimplexProjection A =
            stdSimplex.map f} := ⟨e, he, hf⟩
      obtain ⟨x, hx⟩ := k.surjective z
      have hEdge : e = (k x).val := (congrArg Subtype.val hx).symm
      let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
      let : InnerFibration M.projection := ⟨((isCocartesianFibration_iff_shared _).1 hp).1⟩
      have hMarked (g : ⦋1⦌ ⟶ ⦋1⦌) (a : (A.obj (g.toOrderHom 0)) _⦋0⦌) :
          LeanFormalizations.Quasicategories.IsCocartesianEdge M.projection
            ((covariantMappingSimplexMarkedEdgeEquiv A g a).val ≫ q) := by
        rcases interval_simplex_edge_cases g with rfl | rfl | rfl
        · have ha := (covariantMappingSimplexMarkedEdgeEquiv_apply_val A
            (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) a).trans (constant_markedEdge A 0 a)
          rw [ha, Category.assoc, hSource, SSet.const_comp]
          exact LeanFormalizations.Quasicategories.isCocartesianEdge_const M.projection _
        · have ha := (covariantMappingSimplexMarkedEdgeEquiv_apply_val A (𝟙 ⦋1⦌) a).trans
            (crossing_markedEdge A a)
          rw [ha, Category.assoc, hPrism]
          exact (isCocartesianEdge_iff_shared _ _).1 (hH a)
        · have ha := (covariantMappingSimplexMarkedEdgeEquiv_apply_val A
            (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) a).trans (constant_markedEdge A 1 a)
          rw [ha, Category.assoc, hTarget, SSet.const_comp]
          exact LeanFormalizations.Quasicategories.isCocartesianEdge_const M.projection _
      exact hEdge.symm ▸ hMarked f x
    · intro i
      fin_cases i
      · have h : covariantMappingSimplexFiberComparison A M.projection q hBase 0 ≫
            (pullback.congrHom rfl (hi 0)).hom = M.source := by
          apply pullback.hom_ext
          · rw [Category.assoc, hFst, covariantMappingSimplexFiberComparison_fst,
              ← Category.assoc, covariantMappingSimplexVertexFiberIso_inv_fst]
            exact hSource
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso _)
          (h.symm ▸ M.sourceEquivalence)
      · have h : covariantMappingSimplexFiberComparison A M.projection q hBase 1 ≫
            (pullback.congrHom rfl (hi 1)).hom = M.target := by
          apply pullback.hom_ext
          · rw [Category.assoc, hFst, covariantMappingSimplexFiberComparison_fst,
              ← Category.assoc, covariantMappingSimplexVertexFiberIso_inv_fst]
            exact hTarget
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso _)
          (h.symm ▸ M.targetEquivalence)
  let e := intervalMappingSimplexIso A
  refine ⟨e.hom ≫ q, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalence_covariantMappingSimplexQuasiEquivalence hQ), ?_, ?_, ?_⟩
  · rw [Category.assoc, hBase, intervalMappingSimplexIso_projection]
  · rw [← Category.assoc]
    change (LeftExtensionCylinder.prismIn (intervalDiagramMap A) ≫
      (intervalMappingSimplexIso A).hom) ≫ q = H.hom
    unfold intervalMappingSimplexIso
    rw [IsPushout.inl_isoIsPushout_hom _ _ (LeftExtensionCylinder.isPushout _)
      (isPushout_intervalMappingSimplex A), hPrism]
  · rw [← Category.assoc]
    change (LeftExtensionCylinder.targetIn (intervalDiagramMap A) ≫
      (intervalMappingSimplexIso A).hom) ≫ q = M.targetInclusion
    unfold intervalMappingSimplexIso
    rw [IsPushout.inr_isoIsPushout_hom _ _ (LeftExtensionCylinder.isPushout _)
      (isPushout_intervalMappingSimplex A), hTarget]

/-- The actual time-one cylinder maps by a categorical equivalence to a coCartesian
interval correspondence whose prescribed transition cylinder is coCartesian. -/
theorem IntervalCorrespondence.exists_categoricalCylinderComparison {C D : SSet.{u}}
    {f : C ⟶ D} (M : IntervalCorrespondence C D) (hp : IsCocartesianFibration M.projection)
    (H : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hH : ∀ x, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ H.hom)) :
    ∃ j : LeftExtensionCylinder f ⟶ M.total, categoricalEquivalences j ∧
      j ≫ M.projection = LeftExtensionCylinder.projection f ∧
      LeftExtensionCylinder.prismIn f ≫ j = H.hom ∧
      LeftExtensionCylinder.targetIn f ≫ j = M.targetInclusion := by
  exact exists_categoricalComparison_of_associatedLeft (ComposableArrows.mk₁ f) M hp H hH

/-! ### The opposite of a Cartesian correspondence -/

private abbrev oppositeIntervalProjection {X : SSet.{u}} (p : X ⟶ I.{u}) : X.op ⟶ I.{u} :=
  SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom

private theorem rev_intervalVertex (i : Fin 2) :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev := by
  apply SimplexCategory.Hom.ext_zero_left
  fin_cases i <;> rfl

private theorem opposite_correspondenceFiber_isPullback {X : SSet.{u}} (p : X ⟶ I.{u}) (i : Fin 2) :
    IsPullback
      (SSet.opFunctor.map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i.rev))))
      (SSet.opFunctor.map (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i.rev))) ≫
        (stdSimplex.opIso ⦋0⦌).hom)
      (oppositeIntervalProjection p) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  have pb := isPullback_oppositeSimplexPullback p (SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev)
  rw [rev_intervalVertex, Fin.rev_rev] at pb
  change IsPullback (SSet.opFunctor.map (pullback.fst p (intervalVertex i.rev)))
    (SSet.opFunctor.map (pullback.snd p (intervalVertex i.rev)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
    (oppositeIntervalProjection p) (intervalVertex i) at pb
  rwa [intervalVertex_eq_const i.rev, intervalVertex_eq_const i] at pb

private def oppositeCorrespondenceFiberIso {X : SSet.{u}} (p : X ⟶ I.{u}) (i : Fin 2) :
    (correspondenceFiber p i.rev).op ≅ correspondenceFiber (oppositeIntervalProjection p) i :=
  (opposite_correspondenceFiber_isPullback p i).isoPullback

private theorem oppositeCorrespondenceFiberIso_fst {X : SSet.{u}} (p : X ⟶ I.{u}) (i : Fin 2) :
    (oppositeCorrespondenceFiberIso p i).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i.rev))) :=
  (opposite_correspondenceFiber_isPullback p i).isoPullback_hom_fst

private def oppositeCorrespondence {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    IntervalCorrespondence D.op C.op where
  total := M.total.op
  projection := oppositeIntervalProjection M.projection
  source := SSet.opFunctor.map M.target ≫ (oppositeCorrespondenceFiberIso M.projection 0).hom
  target := SSet.opFunctor.map M.source ≫ (oppositeCorrespondenceFiberIso M.projection 1).hom
  sourceEquivalence := categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 M.targetEquivalence) (categoricalEquivalences.of_isIso _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_op_iff _).2 M.sourceEquivalence) (categoricalEquivalences.of_isIso _)

private theorem oppositeCorrespondence_source {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    (oppositeCorrespondence M).sourceInclusion = SSet.opFunctor.map M.targetInclusion := by
  change (SSet.opFunctor.map M.target ≫ (oppositeCorrespondenceFiberIso M.projection 0).hom) ≫
    pullback.fst (oppositeIntervalProjection M.projection) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = _
  rw [Category.assoc, oppositeCorrespondenceFiberIso_fst, ← Functor.map_comp]
  rfl

private theorem oppositeCorrespondence_target {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    (oppositeCorrespondence M).targetInclusion = SSet.opFunctor.map M.sourceInclusion := by
  change (SSet.opFunctor.map M.source ≫ (oppositeCorrespondenceFiberIso M.projection 1).hom) ≫
    pullback.fst (oppositeIntervalProjection M.projection) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = _
  rw [Category.assoc, oppositeCorrespondenceFiberIso_fst, ← Functor.map_comp]
  rfl

private theorem oppositeInterval_iff_cartesian {X : SSet.{u}} (p : X ⟶ I.{u}) :
    IsCartesianFibration (oppositeIntervalProjection p) ↔ IsCocartesianFibration p := by
  constructor
  · intro h
    have h' := isCartesianFibration_comp h (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).inv)
    simpa only [oppositeIntervalProjection, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      IsCocartesianFibration] using h'
  · intro h
    exact isCartesianFibration_comp h (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)

private theorem oppositeCorrespondence_cocartesian {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (hp : IsCartesianFibration M.projection) : IsCocartesianFibration (oppositeCorrespondence M).projection := by
  apply (isCocartesianFibration_iff_shared _).2
  exact cocartesianFibrations_comp _ _
    ((cartesianFibrations_iff_op_cocartesianFibrations M.projection).1 ((isCartesianFibration_iff_shared _).1 hp))
    (cocartesianFibrations_of_isIso _)

private theorem opPrismIso_fst (X : SSet.{u}) :
    (LeftExtensionCylinder.oppositePrismIso X).hom ≫ fst X.op I.{u} =
      SSet.opFunctor.map (fst X I.{u}) := by
  simp [LeftExtensionCylinder.oppositePrismIso]

private theorem opPrismIso_snd (X : SSet.{u}) :
    (LeftExtensionCylinder.oppositePrismIso X).hom ≫ snd X.op I.{u} =
      SSet.opFunctor.map (snd X I.{u}) ≫ (stdSimplex.opIso ⦋1⦌).hom := by
  simp [LeftExtensionCylinder.oppositePrismIso]

private theorem opPrismIso_face (X : SSet.{u}) (i : Fin 2) :
    SSet.opFunctor.map (IntervalCorrespondence.intervalFace X i) ≫
      (LeftExtensionCylinder.oppositePrismIso X).hom = IntervalCorrespondence.intervalFace X.op i.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, opPrismIso_fst, ← SSet.opFunctor.map_comp,
      show IntervalCorrespondence.intervalFace X i ≫ fst X I.{u} = 𝟙 X from
        CartesianMonoidalCategory.lift_fst _ _, SSet.opFunctor.map_id]
    exact (CartesianMonoidalCategory.lift_fst _ _).symm
  · rw [Category.assoc, opPrismIso_snd, ← SSet.opFunctor.map_comp_assoc]
    change SSet.opFunctor.map (lift (𝟙 _) (SSet.const _) ≫ snd _ _) ≫ _ =
      lift (𝟙 _) (SSet.const _) ≫ snd _ _
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    ext d x
    exact stdSimplex.ext _ _ (fun _ ↦ rfl)

private theorem opPrismIso_edge {X : SSet.{u}} (x : X _⦋0⦌) :
    opEdgeMap (IntervalCorrespondence.intervalEdge x) ≫ (LeftExtensionCylinder.oppositePrismIso X).hom =
      IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm x) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, opPrismIso_fst, opEdgeMap, Category.assoc, ← SSet.opFunctor.map_comp]
    change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (lift (SSet.const x) (𝟙 _) ≫ fst _ _) =
      lift (SSet.const _) (𝟙 _) ≫ fst _ _
    rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from I.{u}) x, Functor.map_comp, opFunctor_map_const_vertex]
    simp only [SSet.comp_const]
  · rw [Category.assoc, opPrismIso_snd, opEdgeMap, Category.assoc, ← SSet.opFunctor.map_comp_assoc]
    change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (lift (SSet.const x) (𝟙 _) ≫ snd _ _) ≫ _ =
      lift (SSet.const _) (𝟙 _) ≫ snd _ _
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
      SSet.opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]

private theorem oppositeCorrespondence_associatedLeft {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    {g : D ⟶ C} (hg : M.IsAssociatedRight g) :
    (oppositeCorrespondence M).IsAssociatedLeft (SSet.opFunctor.map g) := by
  obtain ⟨H, hH⟩ := hg
  let F := (LeftExtensionCylinder.oppositePrismIso D).inv ≫ SSet.opFunctor.map H.hom
  have h₀ : IntervalCorrespondence.intervalFace D.op 0 ≫ F = (oppositeCorrespondence M).sourceInclusion := by
    have hi := opPrismIso_face D (1 : Fin 2)
    change _ = IntervalCorrespondence.intervalFace D.op 0 at hi
    rw [← hi]
    simp only [F, Category.assoc, Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp, H.atTarget,
      oppositeCorrespondence_source]
  have h₁ : IntervalCorrespondence.intervalFace D.op 1 ≫ F =
      SSet.opFunctor.map g ≫ (oppositeCorrespondence M).targetInclusion := by
    have hi := opPrismIso_face D (0 : Fin 2)
    change _ = IntervalCorrespondence.intervalFace D.op 1 at hi
    rw [← hi]
    simp only [F, Category.assoc, Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp, H.atSource,
      oppositeCorrespondence_target]
  have hBase : F ≫ (oppositeCorrespondence M).projection = snd _ _ := by
    simp only [F, oppositeCorrespondence, oppositeIntervalProjection, Category.assoc,
      ← SSet.opFunctor.map_comp_assoc, H.over, ← opPrismIso_snd,
      Iso.inv_hom_id_assoc]
  refine ⟨⟨F, hBase, h₀, h₁⟩, fun y ↦ ?_⟩
  let x := SSet.opObjEquiv y
  have he : y = SSet.opObjEquiv.symm x := (Equiv.symm_apply_apply _ _).symm
  change IsCocartesianEdge (oppositeIntervalProjection M.projection)
    (IntervalCorrespondence.intervalEdge y ≫ F)
  rw [he, ← opPrismIso_edge x]
  simp only [F, Category.assoc, Iso.hom_inv_id_assoc]
  have hCart := (HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op M.projection _).1 (hH x)
  rw [isCocartesianEdge_iff_shared] at hCart ⊢
  exact isCocartesianEdge_comp _ _ _ hCart
    (isCocartesianEdge_of_leftFibrations _ (rlp_of_isIso _ _) _)

private theorem exists_cocartesianReplacement_of_op {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : ∃ (T : SSet.{u}) (p : T ⟶ I.{u})
      (j : LeftExtensionCylinder (SSet.opFunctor.map g) ⟶ T),
      IsCocartesianFibration p ∧ categoricalEquivalences j ∧
        j ≫ p = LeftExtensionCylinder.projection (SSet.opFunctor.map g) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let N := oppositeCorrespondence M
  let A := ComposableArrows.mk₁ (SSet.opFunctor.map g)
  have hp : IsCocartesianFibration N.projection := oppositeCorrespondence_cocartesian M
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g)
  have hN : N.IsAssociatedLeft (intervalDiagramMap A) := oppositeCorrespondence_associatedLeft M
    (CartesianIntervalCorrespondence.isAssociatedRight g)
  obtain ⟨H, hH⟩ := hN
  obtain ⟨j, hj, hbase, _, _⟩ := exists_categoricalComparison_of_associatedLeft A N hp H hH
  exact ⟨N.total, N.projection, j, hp, hj, hbase⟩

/-! ### Replacement of an arbitrary simplicial arrow -/

private theorem exists_cylinderComparison {K K' L L' : SSet.{u}} (δ : K ⟶ K') (γ : L ⟶ L')
    (a : K ⟶ L) (b : K' ⟶ L') (h : δ ≫ b = a ≫ γ)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b) :
    ∃ j : LeftExtensionCylinder δ ⟶ LeftExtensionCylinder γ,
      categoricalEquivalences j ∧ j ≫ LeftExtensionCylinder.projection γ = LeftExtensionCylinder.projection δ := by
  have hprism : SSet.ι₁ ≫ (a ▷ I.{u}) = a ≫ SSet.ι₁ := SSet.ι₁_comp a
  let j := pushout.map SSet.ι₁ δ SSet.ι₁ γ (a ▷ I.{u}) b a hprism h
  let : Mono (SSet.ι₁ : K ⟶ K ⊗ I.{u}) := mono_of_mono_fac (SSet.ι₁_fst K)
  let : Mono (SSet.ι₁ : L ⟶ L ⊗ I.{u}) := mono_of_mono_fac (SSet.ι₁_fst L)
  have hj : categoricalEquivalences j := categoricalEquivalences_pushout_map_of_mono_left
    _ _ _ _ _ _ _ hprism h ha (ha.whiskerRight _) hb
  refine ⟨j, hj, (LeftExtensionCylinder.isPushout δ).hom_ext ?_ ?_⟩
  · rw [← Category.assoc]
    change (pushout.inl _ δ ≫ pushout.desc _ _ _) ≫ _ = _
    rw [pushout.inl_desc, Category.assoc, LeftExtensionCylinder.prismIn_projection,
      CartesianMonoidalCategory.whiskerRight_snd, LeftExtensionCylinder.prismIn_projection]
  · rw [← Category.assoc]
    change (pushout.inr _ δ ≫ pushout.desc _ _ _) ≫ _ = _
    rw [pushout.inr_desc, Category.assoc, LeftExtensionCylinder.targetIn_projection,
      SSet.comp_const, LeftExtensionCylinder.targetIn_projection]

private theorem exists_cocartesianReplacement {K K' : SSet.{u}} (δ : K ⟶ K') :
    ∃ (T : SSet.{u}) (p : T ⟶ I.{u}) (j : LeftExtensionCylinder δ ⟶ T),
      IsCocartesianFibration p ∧ categoricalEquivalences j ∧ j ≫ p = LeftExtensionCylinder.projection δ := by
  let g := quasicategoryReplacement.map (SSet.opFunctor.map δ)
  let J := SSet.opFunctorCompOpFunctorIso
  let a := J.inv.app K ≫ SSet.opFunctor.map (quasicategoryReplacementUnit.app K.op)
  let b := J.inv.app K' ≫ SSet.opFunctor.map (quasicategoryReplacementUnit.app K'.op)
  have h : δ ≫ b = a ≫ SSet.opFunctor.map g := by
    change δ ≫ (J.inv.app K' ≫ SSet.opFunctor.map (quasicategoryReplacementUnit.app K'.op)) =
      (J.inv.app K ≫ SSet.opFunctor.map (quasicategoryReplacementUnit.app K.op)) ≫ SSet.opFunctor.map g
    have hJ : δ ≫ J.inv.app K' = J.inv.app K ≫ SSet.opFunctor.map (SSet.opFunctor.map δ) :=
      J.inv.naturality δ
    rw [← Category.assoc, hJ]
    simp only [Category.assoc, ← SSet.opFunctor.map_comp]
    exact congrArg (fun f ↦ J.inv.app K ≫ SSet.opFunctor.map f)
      (quasicategoryReplacementUnit.naturality (SSet.opFunctor.map δ))
  have ha : categoricalEquivalences a := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    ((categoricalEquivalences_op_iff _).2 (innerAnodyneExtensions_quasicategoryReplacementUnit _).categoricalEquivalence)
  have hb : categoricalEquivalences b := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    ((categoricalEquivalences_op_iff _).2 (innerAnodyneExtensions_quasicategoryReplacementUnit _).categoricalEquivalence)
  obtain ⟨m, hm, hproj⟩ := exists_cylinderComparison δ (SSet.opFunctor.map g) a b h ha hb
  obtain ⟨T, p, j, hp, hj, hw⟩ := exists_cocartesianReplacement_of_op g
  exact ⟨T, p, m ≫ j, hp, categoricalEquivalences.comp_mem _ _ hm hj, by
    rw [Category.assoc, hw, hproj]⟩

private theorem isCocartesianFibration_of_equivalence_over_interval {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ I.{u}) (q : Y ⟶ I.{u}) (s : X ⟶ Y)
    (hs : s ≫ q = p) (he : categoricalEquivalences s) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration q := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  apply (oppositeInterval_iff_cartesian q).1
  exact isCartesianFibration_of_equivalence_over_interval (oppositeIntervalProjection p) (oppositeIntervalProjection q)
    (SSet.opFunctor.map s) (by rw [oppositeIntervalProjection, ← SSet.opFunctor.map_comp_assoc, hs])
    ((categoricalEquivalences_op_iff _).2 he) ((oppositeInterval_iff_cartesian p).2 hp)

/-- HTT Remark 4.3.3.3. Every presentation of the mapping cylinder by a
quasicategory over the interval has a coCartesian structure map. -/
theorem LeftExtensionCylinder.isCocartesianFibration_of_factorization {K K' Q : SSet.{u}}
    [Q.Quasicategory] (δ : K ⟶ K') (p : Q ⟶ Δ[1]) (i : LeftExtensionCylinder δ ⟶ Q)
    (hi : categoricalEquivalences i) (over : i ≫ p = LeftExtensionCylinder.projection δ) :
    IsCocartesianFibration p := by
  obtain ⟨T, q, j, hq, hj, hjBase⟩ := exists_cocartesianReplacement δ
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp j
  have hLeft : categoricalEquivalences d.i := categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalence_of_rlp_monomorphisms d.hp) (d.fac.symm ▸ hj)
  let q' := d.p ≫ q
  have hLift : LeanFormalizations.Quasicategories.leftFibrations d.p := by
    change leftHornInclusions.rlp d.p
    intro _ _ _ h
    cases h
    exact d.hp _ (monomorphisms.infer_property _)
  have hq' : IsCocartesianFibration q' := (isCocartesianFibration_iff_shared _).2
    (cocartesianFibrations_comp _ _
      (cocartesianFibrations_of_leftFibrations _ hLift) ((isCocartesianFibration_iff_shared _).1 hq))
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration q' := ⟨((isCocartesianFibration_iff_shared _).1 hq').1⟩
  let : d.Z.Quasicategory := quasicategory_of_innerFibration q'
  have sq : CommSq i d.i p q' := ⟨by rw [over, ← Category.assoc _ d.p q, d.fac, hjBase]⟩
  obtain ⟨l⟩ := (((categoricalFibrations_toInterval p) _ ⟨d.hi, hLeft⟩).sq_hasLift sq).exists_lift
  have hl := categoricalEquivalences.of_precomp _ _ hLeft (l.fac_left.symm ▸ hi)
  exact isCocartesianFibration_of_equivalence_over_interval q' p l.l l.fac_right hl hq'

/-- The actual projection of the factorization in Definition 4.3.3.2 is coCartesian. -/
theorem LeftKanExtension.Factorization.isCocartesianFibration_projection {K K' D : SSet.{u}}
    {δ : K ⟶ K'} {F : LeftExtensionCylinder δ ⟶ D} (w : LeftKanExtension.Factorization F) :
    IsCocartesianFibration w.projection := by
  let : w.shape.Quasicategory := w.quasicategory
  exact LeftExtensionCylinder.isCocartesianFibration_of_factorization δ w.projection w.fromCylinder
    w.categoricalEquivalence w.overInterval

end

end HigherToposTheory
