module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonRelativeEdge
public import HigherToposTheory.Chapter5.RelativePointwiseUnit
public import HigherToposTheory.Chapter2.SkeletalCellGluing
import all HigherToposTheory.Chapter2.SkeletalCellGluing
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonNormalization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare

/-!
# Simultaneous symmetric unit on the one-skeleton

Extend the stationary normalization on vertices across all nondegenerate
edges in one pushout. The resulting partial unit extends globally while
fixing its whole restriction. The extending left adjoint is an output.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.IntervalCorrespondence
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {K C : SSet.{u}}

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private theorem liftStep {Y : SSet.{u}} {p : Y ⟶ K} {d : ℕ}
    (h : HasLiftingProperty (boundary.{u} d).ι p) :
    HasLiftingProperty (skeletalStep K d) p := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have cell (x : K.nonDegenerate d) : CommSq (skeletalCellBoundary x ≫ f) (boundary d).ι p
      (skeletalCell x ≫ g) := by
    constructor
    rw [Category.assoc, sq.w, ← Category.assoc, ← skeletalCell_boundary, Category.assoc]
  obtain ⟨F, hF, hx⟩ := exists_skeletal_extension_with_cells f (fun x ↦ (cell x).lift)
    (fun x ↦ (cell x).fac_left)
  refine CommSq.HasLift.mk' ⟨F, hF, ?_⟩
  apply (skeletalCellPushout K d).hom_ext
  · rw [← Category.assoc, show skeletalStep K d ≫ F = f from hF, sq.w]
  · ext c : 1
    change c.ιSigmaStdSimplex ≫ attachSimplex K d ≫ F ≫ p = _
    rw [← Category.assoc c.ιSigmaStdSimplex, ← cellSimplex_eq, ← Category.assoc, hx,
      (cell _).fac_right, cellSimplex_eq, Category.assoc]

private theorem vertexFactor {d : SimplexCategory}
    (x : (K.skeleton 1 : SSet.{u}).obj (op d)) :
    ∃ a : K _⦋0⦌, x.val = K.map (SimplexCategory.const d ⦋0⦌ 0).op a := by
  let v : (Functor.const _).obj (K _⦋0⦌) ⟶ K := {
    app e := K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op
    naturality := by
      intro i j f
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp, ← K.map_comp]
      congr 1 }
  have hv : K.skeleton 1 ≤ Subcomplex.range v := by
    apply iSup_le
    intro i
    fin_cases i
    apply iSup_le
    intro a
    apply (Subcomplex.ofSimplex_le_iff _ _).mpr
    refine ⟨a.val, ?_⟩
    change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a.val = _
    rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, K.map_id]
    rfl
  obtain ⟨a, ha⟩ := hv _ x.property
  exact ⟨a, ha.symm⟩

private theorem normalizedVertices (s : twistedArrow K ⟶ twistedArrow C) :
    CutNormalized (tw (K.skeleton 1).ι ≫ s) := by
  apply cutNormalized_of_simplices
  intro d f
  obtain ⟨a, ha⟩ := vertexFactor (SSet.yonedaEquiv f)
  let i := stdSimplex.map (SimplexCategory.const d ⦋0⦌ 0)
  have e : f ≫ (K.skeleton 1).ι = i ≫ SSet.yonedaEquiv.symm a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact ha
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, e]
  exact (cutNormalized_stdSimplex_zero (tw (SSet.yonedaEquiv.symm a) ≫ s)).restrict i

variable [C.Quasicategory] {Z E : K ⟶ C}

/-- Glue all relative edge normalizations. The entire homotopy on the vertex
skeleton is stationary, not just its pair of endpoints. -/
theorem exists_oneSkeleton_normalization (s : twistedArrow K ⟶ twistedArrow C)
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E) :
    ∃ H, IsCutNormalization (tw (K.skeleton 2).ι ≫ s) H ∧
      tw (Subcomplex.homOfLE (K.skeleton.monotone (Nat.le_succ 1))) ▷ Δ[1] ≫ H =
        fst (twistedArrow (K.skeleton 1)) _ ≫ tw (K.skeleton 1).ι ≫ s := by
  have hl : HasLiftingProperty (boundary 1).ι (forgetCell s) := by
    apply (lifting_iff _).mpr
    intro i
    apply extendsCutNormalizations_stdSimplex_one (Z := i ≫ Z) (E := i ≫ E)
    · rw [Category.assoc, hz, ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.hom_ext
      intro d
      exact (i.naturality (AugmentedSimplexCategory.inl' d.unop d.unop).op).symm
    · rw [Category.assoc, he, Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro y
      apply opObjEquiv.injective
      exact (i.naturality_apply (AugmentedSimplexCategory.inr' d.unop d.unop).op y).symm
  apply (lifting_iff _).mp (liftStep hl) (K.skeleton 2).ι
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, Subcomplex.homOfLE_ι]
  refine ⟨?_, ?_, ?_⟩
  · rw [ι₁_fst_assoc]
  · rw [Category.assoc]
  · rw [ι₀_fst_assoc]
    exact normalizedVertices s

omit [C.Quasicategory] in
/-- The identity component of a twisted cylinder is its actual vertical edge. -/
theorem twistedCylinder_identity (q : K ⊗ Δ[1] ⟶ C) (a : K _⦋0⦌) :
    (twistedCylinder q).app (op ⦋0⦌) (Edge.id a).edge = SSet.yonedaEquiv (intervalEdge a ≫ q) := by
  rw [SSet.yonedaEquiv_comp]
  change q.app (op ⦋1⦌) (_, _) = _
  congr 1
  apply Prod.ext
  · change (Edge.id a).edge = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a
    rw [← SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]
    rfl
  · apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SimplexCategory.Hom.ext
    exact DFunLike.ext _ _ fun i ↦ by fin_cases i <;> rfl

/-- Read back a single cylinder on the one-skeleton, with the original
identity labels and a relative normalization of the original twisted section. -/
theorem exists_oneSkeleton_cylinder (s : twistedArrow K ⟶ twistedArrow C)
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E) :
    let j := (K.skeleton 2).ι
    ∃ (q : SSet.Homotopy (j ≫ Z) (j ≫ E)), ∃ H,
      IsCutNormalization (tw j ≫ s) H ∧ twistedCylinder q.h = ι₀ ≫ H ∧
      tw (Subcomplex.homOfLE (K.skeleton.monotone (Nat.le_succ 1))) ▷ Δ[1] ≫ H =
        fst (twistedArrow (K.skeleton 1)) _ ≫ tw (K.skeleton 1).ι ≫ s ∧
      ∀ a, SSet.yonedaEquiv (intervalEdge a ≫ q.h) =
        s.app (op ⦋0⦌) (Edge.id (j.app (op ⦋0⦌) a)).edge := by
  intro j
  obtain ⟨H, h, hr⟩ := exists_oneSkeleton_normalization s hz he
  have hc := cutCompatible_iff_cutNormalized.mpr h.2.2
  have e := congrArg (ι₀ ≫ ·) h.2.1
  rw [ι₀_fst_assoc, ← Category.assoc] at e
  have hs : (ι₀ ≫ H) ≫ twistedArrowSource C = twistedArrowSource _ ≫ j ≫ Z := by
    rw [← twistedArrowProjection_fst, ← Category.assoc, e, Category.assoc,
      twistedArrowProjection_fst, Category.assoc, hz]
    rfl
  have ht : (ι₀ ≫ H) ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map (j ≫ E) := by
    rw [← twistedArrowProjection_snd, ← Category.assoc, e, Category.assoc,
      twistedArrowProjection_snd, Category.assoc, he]
    rfl
  let q : SSet.Homotopy (j ≫ Z) (j ≫ E) := {
    h := hc.cylinder
    h₀ := hc.source hs
    h₁ := hc.target ht
    rel := ((Subcomplex.isInitialBot (X := (K.skeleton 2 : SSet.{u}))).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have eq : twistedCylinder q.h = ι₀ ≫ H := hc.twistedCylinder_cylinder
  refine ⟨q, H, h, eq, hr, fun a ↦ ?_⟩
  rw [← twistedCylinder_identity, eq]
  let b : (K.skeleton 1 : SSet.{u}) _⦋0⦌ := ⟨a.val, K.mem_skeleton a.val⟩
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) ((Edge.id b).edge, stdSimplex.obj₀Equiv.symm 0)) hr

/-- For a prescribed candidate left adjoint `L`, the end and pointwise units
suffice for a left adjoint agreeing with `L` on every edge. The same global
unit realizes the normalization over the whole one-skeleton. This does not
identify the two functors on higher simplices. -/
theorem exists_oneSkeleton_unit {D : SSet.{u}} [D.Quasicategory] (L : C ⟶ D) (R : D ⟶ C)
    (t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
    (hu : ∀ a : C _⦋0⦌, ∃ e : Edge a ((L ≫ R).app (op ⦋0⦌) a),
      e.edge = MappingEnd.edgeAt t (Edge.id a).edge ∧
      IsPointwiseUnit R (y := L.app (op ⦋0⦌) a) e) :
    let j := (C.skeleton 2).ι
    ∃ (G : C ⟶ D) (η : AdjunctionUnitTransformation G R),
      IsQuasicategoryLeftAdjoint G R ∧ η.IsUnit ∧ j ≫ G = j ≫ L ∧
      (∀ a, (η.component a).edge = MappingEnd.edgeAt t (Edge.id a).edge) ∧
      ∃ (s : twistedArrow C ⟶ twistedArrow C)
        (hz : s ≫ twistedArrowSource C = twistedArrowSource C ≫ 𝟙 C)
        (he : s ≫ twistedArrowTarget C = twistedArrowTarget C ≫ opFunctor.map (L ≫ R)),
        mappingEndPoint s hz he = t ∧ ∃ H, IsCutNormalization (tw j ≫ s) H ∧
          twistedCylinder (j ▷ Δ[1] ≫ η.h) = ι₀ ≫ H ∧
          tw (Subcomplex.homOfLE (C.skeleton.monotone (Nat.le_succ 1))) ▷ Δ[1] ≫ H =
            fst (twistedArrow (C.skeleton 1)) _ ≫ tw (C.skeleton 1).ι ≫ s := by
  intro j
  obtain ⟨s, hz, he, rfl⟩ := pointLift t
  obtain ⟨q, H, hH, hq, hr, ha⟩ := exists_oneSkeleton_cylinder s hz he
  have hj : Function.Surjective (j.app (op ⦋0⦌)) :=
    fun a ↦ ⟨⟨a, C.mem_skeleton a⟩, rfl⟩
  have hp (a : (C.skeleton 2 : SSet.{u}) _⦋0⦌) :
      ∃ e : Edge (j.app (op ⦋0⦌) a) (R.app (op ⦋0⦌) ((j ≫ L).app (op ⦋0⦌) a)),
        SSet.yonedaEquiv.symm e.edge = intervalEdge a ≫ q.h ∧ IsPointwiseUnit R e := by
    obtain ⟨e, hl, h⟩ := hu (j.app (op ⦋0⦌) a)
    refine ⟨e, ?_, h⟩
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hl, mappingEndPoint_edgeAt, ha]
  obtain ⟨G, η, hG, hη, hg, h⟩ := exists_relative_pointwiseUnit R j (j ≫ L) q hj hp
  refine ⟨G, η, hG, hη, hg, fun x ↦ ?_, s, hz, he, rfl, H, hH, ?_, hr⟩
  · obtain ⟨a, rfl⟩ := hj x
    have e : intervalEdge a ≫ j ▷ Δ[1] = intervalEdge (j.app (op ⦋0⦌) a) := by
      rw [intervalEdge, lift_whiskerRight, SSet.const_comp]
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (η.component _).edge,
      η.component_yoneda, ← e, Category.assoc, h, ha, mappingEndPoint_edgeAt]
  · rwa [h]

end

end HigherToposTheory.WeakExponentialLimit
