module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.SpanEdges
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.ConeNaturality
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

/-!
# The finite matching legs are the unit components

Let `T` be a cylinder of simplicial objects from `U` to `V` which is constant on the
`k`-truncation, such as the normalized unit of the coskeleton adjunction. On the original
lower matching slice of `[d]`, the opposite cocones of `V` and of `U` are joined by an actual
undercategory edge whose projection is homotopic to the reversed edge of `T` at `[d]`.

For one face attachment, the right leg of the pushout span is homotopic to the reversed edge
of `T` at `[k + 1]`. Over the full stage, the comparison of the original matching cocones is
homotopic to the reversed edge of `T` at `[m]`. Undercategory edges compose across the
stages (`HasUnderEdge.comp`), so the successor edges compose to it.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite SSet
open HigherToposTheory.DiagramDecomposition
open scoped CategoryTheory.Prod Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

open SemiSimplexCoskeletal

noncomputable section

local notation "pt" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)

/-- The cylinder comparison with prescribed endpoint cones and apex simplex. -/
theorem exists_hasUnderEdge_of_fixedBaseCylinder'
    {K X : SSet.{u}} [X.Quasicategory] (p : K ⟶ X)
    (H : (simplicialJoin pt K) ⊗ I ⟶ X)
    (hBase : (simplicialJoinInr pt K ▷ I) ≫ H = fst K I ≫ p)
    (q₀ q₁ : simplicialLeftCone K ⟶ X)
    (h₀ : coneEndMap (simplicialJoin pt K) 0 ≫ H = q₀)
    (h₁ : coneEndMap (simplicialJoin pt K) 1 ≫ H = q₁)
    (hq₀ : simplicialLeftConeDiagram.app K ≫ q₀ = p)
    (hq₁ : simplicialLeftConeDiagram.app K ≫ q₁ = p) (a : X _⦋1⦌)
    (ha : SSet.yonedaEquiv
      (lift (SSet.stdSimplex.isTerminalObj₀.from I ≫ simplicialJoinInl pt K) (𝟙 I) ≫ H) = a) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ s : X.op _⦋1⦌, HasUnderEdge (opFunctor.map p) (oppositeLimitConeDiagram q₁)
        (oppositeLimitConeDiagram q₀) (oppositeCone_base hq₁) (oppositeCone_base hq₀) s ∧
      ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram q₁))
          (coneApex (oppositeLimitConeDiagram q₀)),
        f.edge = s ∧ f'.edge = opObjEquiv.symm a ∧
        HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  subst h₀ h₁ ha
  exact exists_hasUnderEdge_of_fixedBaseCylinder p H hBase

/-- The vertex `[d]` of the simplex index, as the cone point of the original slice cone. -/
def sliceApexVertex (k d : ℕ) : pt ⟶ SimplexIndex.{u} :=
  simplicialJoinInl pt _ ≫ originalSliceCone k d (𝟙 SimplexIndex.{u})

/-- The edge of a cylinder of simplicial objects at the apex vertex `[d]`. -/
def cylinderEdgeAt {X : SSet.{u}} (T : SimplexIndex.{u} ⊗ I ⟶ X) (k d : ℕ) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.stdSimplex.isTerminalObj₀.from I ≫ sliceApexVertex k d) (𝟙 I) ≫ T)

theorem originalSliceCone_eq_comp {X : SSet.{u}} (k d : ℕ) (U : SimplexIndex.{u} ⟶ X) :
    originalSliceCone k d U = originalSliceCone k d (𝟙 SimplexIndex.{u}) ≫ U := by
  simp only [originalSliceCone, Category.assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **The unit at degree `d`.** For a cylinder `T` from `U` to `V` constant on the
`k`-truncation, the opposite original cocones of `V` and of `U` over the lower matching
slice of `[d]` are joined by an undercategory edge whose projection is homotopic to the
reversed edge of `T` at `[d]`. -/
theorem exists_hasUnderEdge_originalSlice {X : SSet.{u}} [X.Quasicategory] (k d : ℕ)
    {U V : SimplexIndex.{u} ⟶ X} (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    (hLow : sliceDiagram k d U = sliceDiagram k d V) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ s : X.op _⦋1⦌, HasUnderEdge (opFunctor.map (sliceDiagram k d U))
        (oppositeLimitConeDiagram (originalSliceCone k d V))
        (oppositeLimitConeDiagram (originalSliceCone k d U))
        (oppositeCone_base ((originalSliceCone_diagram k d V).trans hLow.symm))
        (oppositeCone_base (originalSliceCone_diagram k d U)) s ∧
      ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram (originalSliceCone k d V)))
          (coneApex (oppositeLimitConeDiagram (originalSliceCone k d U))),
        f.edge = s ∧ f'.edge = opObjEquiv.symm (cylinderEdgeAt T k d) ∧
        HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _
  let r := originalSliceCone k d (𝟙 SimplexIndex.{u})
  have hBase := fixedBaseCylinder_originalSliceCone k d U T hT
  have hEnd (i : Fin 2) :
      coneEndMap (simplicialJoin pt (nerve (rightSlice.{u} (semiTruncatedInclusion k) ⦋d⦌ₛ))) i ≫
        (r ▷ I) ≫ T = r ≫ coneEndMap SimplexIndex.{u} i ≫ T := rfl
  refine exists_hasUnderEdge_of_fixedBaseCylinder' (sliceDiagram k d U) ((r ▷ I) ≫ T) hBase
    _ _ ?_ ?_ (originalSliceCone_diagram k d U) ((originalSliceCone_diagram k d V).trans hLow.symm)
    _ ?_
  · exact (hEnd 0).trans (by rw [hT₀, originalSliceCone_eq_comp k d U])
  · exact (hEnd 1).trans (by rw [hT₁, originalSliceCone_eq_comp k d V])
  · rw [cylinderEdgeAt, sliceApexVertex, ← Category.assoc, lift_whiskerRight, Category.assoc]
    rfl

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The right leg is the unit at degree `k + 1`.** In the comparison data of one face
attachment, built on the original boundary and closed-face cones, the right leg of the
opposite pushout span is homotopic, with the same endpoints, to the reversed edge at `[k + 1]`
of any cylinder `T` from `U` to `V` constant on the `k`-truncation. -/
theorem exists_spanRightLeg_homotopic_unit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    {s : Finset (TopFace k m)} (g : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) (hf : topFace g ∉ s)
    (r : decompositionSSet (spanDiagram (oppositeAttachment.{u} hf)) ⟶ X.op)
    (hm : coneMap (spanDiagram (oppositeAttachment hf)) .mid ≫ r =
      oppositeLimitConeDiagram (originalFaceBoundaryLimit hV (hLower (k + 1)) g).cone)
    (hr : coneMap (spanDiagram (oppositeAttachment hf)) .right ≫ r =
      oppositeLimitConeDiagram (originalClosedFaceLimit hU g).cone) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ f f' : SSet.Edge
        (coneApex (oppositeLimitConeDiagram (originalFaceBoundaryLimit hV (hLower (k + 1)) g).cone))
        (coneApex (restrictRightCone (opFunctor.map
            (Subcomplex.homOfLE (faceAttachment.{u} hf).le₁₃)) ≫
          oppositeLimitConeDiagram (originalClosedFaceLimit hU g).cone)),
      f.edge = SSet.yonedaEquiv
          (spanRightHornEdge ≫ spanHornInclusion (oppositeAttachment hf) ≫ r) ∧
        f'.edge = opObjEquiv.symm (cylinderEdgeAt T k (k + 1)) ∧
        HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _
  let boundary := originalFaceBoundaryLimit hV (hLower (k + 1)) g
  let face := originalClosedFaceLimit hU g
  let h := faceAttachment.{u} hf
  let D := sliceDiagram (k + 1) m U
  let P := stage.{u} (insert (topFace g) s)
  let eB := faceBoundaryIso.{u} k g
  let eF := closedFaceIso.{u} k g
  have hRestrict {A B : (SliceShape.{u} k m).Subcomplex} (hle : A ≤ B) :
      opFunctor.map (Subcomplex.homOfLE hle) ≫ opFunctor.map (B.ι ≫ D) =
        opFunctor.map (A.ι ≫ D) := by
    rw [← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
  -- the span edge
  have hB : simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram boundary.cone =
      (opFunctor.map (Subcomplex.homOfLE h.le₁₂) ≫ opFunctor.map (Subcomplex.homOfLE h.le₂₄)) ≫
        opFunctor.map (P.ι ≫ D) := by
    rw [oppositeCone_base boundary.diagram, Category.assoc, hRestrict h.le₂₄, hRestrict h.le₁₂]
  have hF : simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram face.cone =
      opFunctor.map (Subcomplex.homOfLE h.le₃₄) ≫ opFunctor.map (P.ι ≫ D) := by
    rw [oppositeCone_base face.diagram, hRestrict h.le₃₄]
  have hLeg := exists_underEdge_spanRightLeg (oppositeAttachment hf) (opFunctor.map (P.ι ≫ D)) r
    _ hB _ hF hm hr
  -- the unit edge at `[k + 1]`, restricted to the boundary chart
  obtain ⟨sD, hD, g₁, g₂, hg₁, hg₂, hgg⟩ :=
    exists_hasUnderEdge_originalSlice k (k + 1) T hT hT₀ hT₁ (hLower (k + 1))
  have hD' := hD.restrict (opFunctor.map eB.inv)
  have hp : opFunctor.map eB.inv ≫ opFunctor.map (sliceDiagram k (k + 1) U) =
      (opFunctor.map (Subcomplex.homOfLE h.le₁₂) ≫ opFunctor.map (Subcomplex.homOfLE h.le₂₄)) ≫
        opFunctor.map (P.ι ≫ D) := by
    rw [Category.assoc, hRestrict h.le₂₄, hRestrict h.le₁₂, ← Functor.map_comp,
      ← faceBoundaryIso_diagram k g U, Iso.inv_hom_id_assoc]
  have hqa : restrictRightCone (opFunctor.map eB.inv) ≫
      oppositeLimitConeDiagram (originalSliceCone k (k + 1) V) =
        oppositeLimitConeDiagram boundary.cone := by
    rw [← oppositeLimitConeDiagram_map]
    rfl
  have hWiden : eB.inv ≫ nerveMap (raisedFunctor.{u} (widenSlice (Nat.le_succ k) (k + 1))).op =
      Subcomplex.homOfLE h.le₁₃ ≫ eF.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, faceBoundaryIso_hom_comp_le g h.le₁₃,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hqb : restrictRightCone (opFunctor.map eB.inv) ≫
      oppositeLimitConeDiagram (originalSliceCone k (k + 1) U) =
        restrictRightCone (opFunctor.map (Subcomplex.homOfLE h.le₁₃)) ≫
          oppositeLimitConeDiagram face.cone := by
    rw [← oppositeLimitConeDiagram_map, ← leftCone_widen_originalSliceCone (Nat.le_succ k),
      ← Category.assoc, ← Functor.map_comp, hWiden, Functor.map_comp, Category.assoc,
      oppositeLimitConeDiagram_map]
    rfl
  have hD'' := hasUnderEdge_congr hD' hp hqa hqb
  obtain ⟨f₁, f₂, hf₁, hf₂, hff⟩ := HasUnderEdge.homMk_eq
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 boundary.isLimit) hLeg hD''
  have hx : coneApex (oppositeLimitConeDiagram (originalSliceCone k (k + 1) V)) =
      coneApex (oppositeLimitConeDiagram boundary.cone) := by
    rw [← hqa, coneApex_restrict]
  have hy : coneApex (oppositeLimitConeDiagram (originalSliceCone k (k + 1) U)) =
      coneApex (restrictRightCone (opFunctor.map (Subcomplex.homOfLE h.le₁₃)) ≫
        oppositeLimitConeDiagram face.cone) := by
    rw [← hqb, coneApex_restrict]
  refine ⟨f₁, g₂.ofEq hx hy, hf₁, hg₂, ?_⟩
  have hf₂' : f₂ = g₁.ofEq hx hy := SSet.Edge.ext (hf₂.trans hg₁.symm)
  rw [hff, hf₂']
  exact homMk_ofEq_congr hgg hx hy

set_option backward.isDefEq.respectTransparency false in
/-- The full stage cone is the original `(k + 1)`-bounded slice cone at `[m]`. -/
theorem originalFullStageLimit_cone {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U)
    (s : Finset (TopFace k m)) (hs : ∀ f, f ∈ s) :
    (originalFullStageLimit hU s hs).cone =
      simplicialLeftConeFunctor.map (stage.{u} s).ι ≫ originalSliceCone (k + 1) m U := by
  change simplicialLeftConeFunctor.map (Subcomplex.eqToIso (stage_eq_top_of_forall.{u} s hs) ≪≫
    Subcomplex.topIso _).hom ≫ _ = _
  rw [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]

theorem stage_empty_le {k m : ℕ} (s : Finset (TopFace k m)) (hs : ∀ f, f ∈ s) :
    stage.{u} (∅ : Finset (TopFace k m)) ≤ stage s :=
  le_top.trans_eq (stage_eq_top_of_forall s hs).symm

set_option backward.isDefEq.respectTransparency false in
/-- **The composite is the unit at degree `m`.** Over the empty stage, the opposite
lower matching cocone of `V` at `[m]` and the restriction of the opposite full cocone of `U`
are joined by an undercategory edge whose projection is homotopic to the reversed edge of
`T` at `[m]`. By `HasUnderEdge.homMk_eq`, every such edge, in particular the composite of the
successor edges, has this class. -/
theorem exists_fullStageComparison_homotopic_unit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    (s : Finset (TopFace k m)) (hs : ∀ f, f ∈ s) :
    let : X.op.Quasicategory := quasicategory_op
    let empty := originalEmptyStageLimit hV (hLower m)
    let full := originalFullStageLimit hU s hs
    let D := sliceDiagram (k + 1) m U
    ∃ σ : X.op _⦋1⦌, HasUnderEdge (opFunctor.map ((stage.{u} ∅).ι ≫ D))
        (oppositeLimitConeDiagram empty.cone)
        (restrictRightCone (opFunctor.map (Subcomplex.homOfLE (stage_empty_le s hs))) ≫
          oppositeLimitConeDiagram full.cone)
        (oppositeCone_base empty.diagram)
        ((rightConeDiagram_restrictRightCone_assoc _ _).trans (by
          rw [oppositeCone_base full.diagram, ← Functor.map_comp, ← Category.assoc,
            Subcomplex.homOfLE_ι])) σ ∧
      ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram empty.cone))
          (coneApex (restrictRightCone (opFunctor.map (Subcomplex.homOfLE (stage_empty_le s hs))) ≫
            oppositeLimitConeDiagram full.cone)),
        f.edge = σ ∧ f'.edge = opObjEquiv.symm (cylinderEdgeAt T k m) ∧
        HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _ empty full D
  let e := emptyStageIso.{u} k m
  obtain ⟨sD, hD, g₁, g₂, hg₁, hg₂, hgg⟩ :=
    exists_hasUnderEdge_originalSlice k m T hT hT₀ hT₁ (hLower m)
  have hD' := hD.restrict (opFunctor.map e.inv)
  have hp : opFunctor.map e.inv ≫ opFunctor.map (sliceDiagram k m U) =
      opFunctor.map ((stage.{u} ∅).ι ≫ D) := by
    rw [← Functor.map_comp, ← emptyStageIso_diagram k m U, Iso.inv_hom_id_assoc]
  have hqa : restrictRightCone (opFunctor.map e.inv) ≫
      oppositeLimitConeDiagram (originalSliceCone k m V) = oppositeLimitConeDiagram empty.cone := by
    rw [← oppositeLimitConeDiagram_map]
    rfl
  have hι : e.inv ≫ nerveMap (raisedFunctor.{u} (widenSlice (Nat.le_succ k) m)).op =
      Subcomplex.homOfLE (stage_empty_le s hs) ≫ (stage.{u} s).ι := by
    rw [Subcomplex.homOfLE_ι, Iso.inv_comp_eq, emptyStageIso_hom_ι]
  have hqb : restrictRightCone (opFunctor.map e.inv) ≫
      oppositeLimitConeDiagram (originalSliceCone k m U) =
        restrictRightCone (opFunctor.map (Subcomplex.homOfLE (stage_empty_le s hs))) ≫
          oppositeLimitConeDiagram full.cone := by
    rw [originalFullStageLimit_cone, ← oppositeLimitConeDiagram_map,
      ← oppositeLimitConeDiagram_map, ← leftCone_widen_originalSliceCone (Nat.le_succ k),
      ← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp, hι]
  refine ⟨sD, hasUnderEdge_congr hD' hp hqa hqb, ?_⟩
  have hx : coneApex (oppositeLimitConeDiagram (originalSliceCone k m V)) =
      coneApex (oppositeLimitConeDiagram empty.cone) := by
    rw [← hqa, coneApex_restrict]
  have hy : coneApex (oppositeLimitConeDiagram (originalSliceCone k m U)) =
      coneApex (restrictRightCone (opFunctor.map (Subcomplex.homOfLE (stage_empty_le s hs))) ≫
        oppositeLimitConeDiagram full.cone) := by
    rw [← hqb, coneApex_restrict]
  exact ⟨g₁.ofEq hx hy, g₂.ofEq hx hy, hg₁, hg₂, homMk_ofEq_congr hgg hx hy⟩

/-! ### Successor edges over the stages -/

set_option backward.isDefEq.respectTransparency false in
theorem restrictedOppositeCone_base {X : SSet.{u}} {k m : ℕ} {U : SimplexIndex.{u} ⟶ X}
    {A B : (SliceShape.{u} k m).Subcomplex} (hle : A ≤ B) (c : FaceLimitCone U B) :
    simplicialRightConeDiagram.app _ ≫
        restrictRightCone (opFunctor.map (Subcomplex.homOfLE hle)) ≫
          oppositeLimitConeDiagram c.cone =
      opFunctor.map (A.ι ≫ sliceDiagram (k + 1) m U) :=
  (rightConeDiagram_restrictRightCone_assoc _ _).trans (by
    rw [oppositeCone_base c.diagram, ← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι])

/-- An undercategory edge from the opposite cocone of a stage to the restriction of the
opposite cocone of a larger stage. -/
abbrev StageEdge {X : SSet.{u}} {k m : ℕ} {U : SimplexIndex.{u} ⟶ X}
    {A B : (SliceShape.{u} k m).Subcomplex} (hle : A ≤ B) (cA : FaceLimitCone U A)
    (cB : FaceLimitCone U B) (σ : X.op _⦋1⦌) : Prop :=
  HasUnderEdge (opFunctor.map (A.ι ≫ sliceDiagram (k + 1) m U))
    (oppositeLimitConeDiagram cA.cone)
    (restrictRightCone (opFunctor.map (Subcomplex.homOfLE hle)) ≫ oppositeLimitConeDiagram cB.cone)
    (oppositeCone_base cA.diagram) (restrictedOppositeCone_base hle cB) σ

set_option backward.isDefEq.respectTransparency false in
/-- Stage edges compose. Their projections bound a triangle in the homotopy category of
the opposite quasicategory. -/
theorem StageEdge.comp {X : SSet.{u}} [X.Quasicategory] {k m : ℕ} {U : SimplexIndex.{u} ⟶ X}
    {A B C : (SliceShape.{u} k m).Subcomplex} {hAB : A ≤ B} {hBC : B ≤ C}
    {cA : FaceLimitCone U A} {cB : FaceLimitCone U B} {cC : FaceLimitCone U C}
    {σ τ : X.op _⦋1⦌} (h₁ : StageEdge hAB cA cB σ) (h₂ : StageEdge hBC cB cC τ) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ σ' : X.op _⦋1⦌, StageEdge (hAB.trans hBC) cA cC σ' ∧
      ∃ (f₁ : SSet.Edge (coneApex (oppositeLimitConeDiagram cA.cone))
          (coneApex (oppositeLimitConeDiagram cB.cone)))
        (f₂ : SSet.Edge (coneApex (oppositeLimitConeDiagram cB.cone))
          (coneApex (oppositeLimitConeDiagram cC.cone)))
        (f₃ : SSet.Edge (coneApex (oppositeLimitConeDiagram cA.cone))
          (coneApex (oppositeLimitConeDiagram cC.cone))),
        f₁.edge = σ ∧ f₂.edge = τ ∧ f₃.edge = σ' ∧
        HomotopyCategory.homMk f₁ ≫ HomotopyCategory.homMk f₂ = HomotopyCategory.homMk f₃ := by
  intro _
  let D := sliceDiagram (k + 1) m U
  let i := opFunctor.map (Subcomplex.homOfLE hAB)
  have hp : opFunctor.map (A.ι ≫ D) = i ≫ opFunctor.map (B.ι ≫ D) := by
    rw [← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
  have h₁' := hasUnderEdge_congr h₁ hp rfl rfl
  obtain ⟨σ', h₃, f₁, f₂, f₃, hf₁, hf₂, hf₃, hcomp⟩ := HasUnderEdge.comp i h₁' h₂
  have hqc : restrictRightCone i ≫ restrictRightCone (opFunctor.map (Subcomplex.homOfLE hBC)) ≫
      oppositeLimitConeDiagram cC.cone =
        restrictRightCone (opFunctor.map (Subcomplex.homOfLE (hAB.trans hBC))) ≫
          oppositeLimitConeDiagram cC.cone := by
    rw [restrictRightCone_comp_assoc, ← Functor.map_comp, Subcomplex.homOfLE_comp]
  have hz := coneApex_restrict (opFunctor.map (Subcomplex.homOfLE hBC)) (oppositeLimitConeDiagram cC.cone)
  exact ⟨σ', hasUnderEdge_congr h₃ hp.symm rfl hqc, f₁, f₂.ofEq rfl hz, f₃.ofEq rfl hz, hf₁, hf₂,
    hf₃, homMk_comp_ofEq hcomp rfl rfl hz⟩

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **The successor edge.** In the comparison data of one face attachment, the edge of the
opposite pushout cocone from the prior vertex to the apex is the projection of a stage edge
from the prior cocone to the restricted whole cocone. -/
theorem stageEdge_spanApex {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U : SimplexIndex.{u} ⟶ X} {s : Finset (TopFace k m)} {f : TopFace k m} (hf : f ∉ s)
    (total : FaceLimitCone U (stage (insert f s))) (prior : FaceLimitCone U (stage s))
    (r : decompositionSSet (spanDiagram (oppositeAttachment.{u} hf)) ⟶ X.op)
    (cone : simplicialRightCone (decompositionSSet (spanDiagram (oppositeAttachment hf))) ⟶ X.op)
    (hl : coneMap (spanDiagram (oppositeAttachment hf)) .left ≫ r =
      oppositeLimitConeDiagram prior.cone)
    (hCone : simplicialRightConeDiagram.app _ ≫ cone = r)
    (hWhole : restrictRightCone (prefixInclusion (spanDiagram (oppositeAttachment hf))) ≫ cone =
      oppositeLimitConeDiagram total.cone) :
    StageEdge (faceAttachment.{u} hf).le₂₄ prior total
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        restrictRightCone (coneEndpoint 1 ≫ spanLeftHornEdge) ≫
          restrictRightCone (spanHornInclusion (oppositeAttachment hf)) ≫ cone)) := by
  let D := sliceDiagram (k + 1) m U
  let P := stage.{u} (insert f s)
  have hTotal : simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram total.cone =
      opFunctor.map (P.ι ≫ D) := oppositeCone_base total.diagram
  have hPrior : simplicialRightConeDiagram.app _ ≫ oppositeLimitConeDiagram prior.cone =
      opFunctor.map (Subcomplex.homOfLE (faceAttachment.{u} hf).le₂₄) ≫ opFunctor.map (P.ι ≫ D) := by
    rw [oppositeCone_base prior.diagram, ← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
  have h := exists_underEdge_spanApex (oppositeAttachment hf) (opFunctor.map (P.ι ≫ D)) r cone
    _ hTotal _ hPrior hl hCone hWhole
  have hp : opFunctor.map (Subcomplex.homOfLE (faceAttachment.{u} hf).le₂₄) ≫
      opFunctor.map (P.ι ≫ D) = opFunctor.map ((stage.{u} s).ι ≫ D) := by
    rw [← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
  exact hasUnderEdge_congr h hp rfl rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity stage edge. -/
theorem stageEdge_refl {X : SSet.{u}} {k m : ℕ} {U : SimplexIndex.{u} ⟶ X}
    {A : (SliceShape.{u} k m).Subcomplex} (c : FaceLimitCone U A) :
    ∃ σ : X.op _⦋1⦌, StageEdge (le_refl A) c c σ := by
  have hq : restrictRightCone (opFunctor.map (Subcomplex.homOfLE (le_refl A))) ≫
      oppositeLimitConeDiagram c.cone = oppositeLimitConeDiagram c.cone := by
    rw [Subcomplex.homOfLE_refl, CategoryTheory.Functor.map_id]
    exact (congrArg (· ≫ oppositeLimitConeDiagram c.cone)
      (simplicialJoinBifunctor.map_id (opFunctor.obj A.toSSet, pt))).trans (Category.id_comp _)
  have h : HasUnderEdge (opFunctor.map (A.ι ≫ sliceDiagram (k + 1) m U))
      (oppositeLimitConeDiagram c.cone) (oppositeLimitConeDiagram c.cone)
      (oppositeCone_base c.diagram) (oppositeCone_base c.diagram) _ :=
    ⟨SSet.Edge.id _, rfl⟩
  exact ⟨_, hasUnderEdge_congr h rfl rfl hq.symm⟩

open Classical in
/-- Composing the successor edges along the finite face attachments gives a stage edge
from the initial stage to every stage. -/
theorem exists_stageEdge_of_successors {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U : SimplexIndex.{u} ⟶ X} (c : ∀ s : Finset (TopFace k m), FaceLimitCone U (stage s))
    (hStep : ∀ (s : Finset (TopFace k m)) (f : TopFace k m) (hf : f ∉ s),
      ∃ τ : X.op _⦋1⦌, StageEdge (faceAttachment.{u} hf).le₂₄ (c s) (c (insert f s)) τ)
    (s : Finset (TopFace k m)) :
    ∃ (hle : stage.{u} (∅ : Finset (TopFace k m)) ≤ stage s) (σ : X.op _⦋1⦌),
      StageEdge hle (c ∅) (c s) σ := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨σ, hσ⟩ := stageEdge_refl (c ∅)
    exact ⟨le_refl _, σ, hσ⟩
  | insert f s hf ih =>
    obtain ⟨hle, σ, hσ⟩ := ih
    obtain ⟨τ, hτ⟩ := hStep s f hf
    obtain ⟨σ', hσ', -⟩ := StageEdge.comp hσ hτ
    exact ⟨_, σ', hσ'⟩

open Classical in
/-- **HTT 6.5.3.9, finite matching step.** For any choice of limit cones on the
intermediate stages, beginning with the original lower matching cone of `V` and ending with
the original full cone of `U`, the stage edges composed from the successor edges project to
an edge homotopic, with the same endpoints, to the reversed edge at `[m]` of any cylinder `T`
from `U` to `V` constant on the `k`-truncation. -/
theorem exists_successorComposite_homotopic_unit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    (c : ∀ s : Finset (TopFace k m), FaceLimitCone U (stage s))
    (hStep : ∀ (s : Finset (TopFace k m)) (f : TopFace k m) (hf : f ∉ s),
      ∃ τ : X.op _⦋1⦌, StageEdge (faceAttachment.{u} hf).le₂₄ (c s) (c (insert f s)) τ)
    (s : Finset (TopFace k m)) (hs : ∀ f, f ∈ s)
    (hEmpty : c ∅ = originalEmptyStageLimit hV (hLower m))
    (hFull : c s = originalFullStageLimit hU s hs) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ (hle : stage.{u} (∅ : Finset (TopFace k m)) ≤ stage s) (σ : X.op _⦋1⦌),
      StageEdge hle (c ∅) (c s) σ ∧
      ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram (c ∅).cone))
          (coneApex (oppositeLimitConeDiagram (c s).cone)),
        f.edge = σ ∧ f'.edge = opObjEquiv.symm (cylinderEdgeAt T k m) ∧
        HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _
  obtain ⟨hle, σ, hσ⟩ := exists_stageEdge_of_successors c hStep s
  refine ⟨hle, σ, hσ, ?_⟩
  rw [hEmpty, hFull] at hσ ⊢
  obtain ⟨σ₀, h₀, g₁, g₂, hg₁, hg₂, hgg⟩ :=
    exists_fullStageComparison_homotopic_unit hU hV hLower T hT hT₀ hT₁ s hs
  obtain ⟨f₁, f₂, hf₁, hf₂, hff⟩ := HasUnderEdge.homMk_eq
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1
      (originalEmptyStageLimit hV (hLower m)).isLimit) hσ h₀
  have hz := coneApex_restrict (opFunctor.map (Subcomplex.homOfLE hle))
    (oppositeLimitConeDiagram (originalFullStageLimit hU s hs).cone)
  have hf₂' : f₂ = g₁ := SSet.Edge.ext (hf₂.trans hg₁.symm)
  refine ⟨f₁.ofEq rfl hz, g₂.ofEq rfl hz, hf₁, hg₂, ?_⟩
  rw [hf₂'] at hff
  exact homMk_ofEq_congr (hff.trans hgg) rfl hz

open Classical in
/-- **One face attachment.** For any limit cones on the prior and the new stage, the actual
comparison data built on the original boundary and closed-face cones of the new face
`topFace g` gives a successor stage edge, and its span right leg is homotopic, with the
same endpoints, to the reversed unit edge at `[k + 1]`. -/
theorem exists_faceStep {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    {s : Finset (TopFace k m)} (g : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) (hf : topFace g ∉ s)
    (total : FaceLimitCone U (stage (insert (topFace g) s))) (prior : FaceLimitCone U (stage s)) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ (r : decompositionSSet (spanDiagram (oppositeAttachment.{u} hf)) ⟶ X.op)
      (cone : simplicialRightCone (decompositionSSet (spanDiagram (oppositeAttachment.{u} hf))) ⟶
        X.op),
      IsColimitDiagram (restrictRightCone (spanHornInclusion (oppositeAttachment hf)) ≫ cone) ∧
      StageEdge (faceAttachment.{u} hf).le₂₄ prior total
        (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          restrictRightCone (coneEndpoint 1 ≫ spanLeftHornEdge) ≫
            restrictRightCone (spanHornInclusion (oppositeAttachment hf)) ≫ cone)) ∧
      ∃ f f' : SSet.Edge
          (coneApex (oppositeLimitConeDiagram (originalFaceBoundaryLimit hV (hLower (k + 1)) g).cone))
          (coneApex (restrictRightCone (opFunctor.map
              (Subcomplex.homOfLE (faceAttachment.{u} hf).le₁₃)) ≫
            oppositeLimitConeDiagram (originalClosedFaceLimit hU g).cone)),
        f.edge = SSet.yonedaEquiv
            (spanRightHornEdge ≫ spanHornInclusion (oppositeAttachment hf) ≫ r) ∧
          f'.edge = opObjEquiv.symm (cylinderEdgeAt T k (k + 1)) ∧
          HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _
  obtain ⟨r, cone, -, hm, hl, hr, hCone, hWhole, hColim⟩ := exists_faceAttachmentComparison U hf
    total (originalFaceBoundaryLimit hV (hLower (k + 1)) g) prior (originalClosedFaceLimit hU g)
  exact ⟨r, cone, hColim, stageEdge_spanApex hf total prior r cone hl hCone hWhole,
    exists_spanRightLeg_homotopic_unit hU hV hLower T hT hT₀ hT₁ g hf r hm hr⟩

open Classical in
/-- The successor stage edges exist for every choice of stage limit cones. -/
theorem exists_successorStageEdge {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (c : ∀ s : Finset (TopFace k m), FaceLimitCone U (stage s))
    (s : Finset (TopFace k m)) (f : TopFace k m) (hf : f ∉ s) :
    ∃ τ : X.op _⦋1⦌, StageEdge (faceAttachment.{u} hf).le₂₄ (c s) (c (insert f s)) τ := by
  obtain ⟨g, rfl⟩ := topFace_surjective k m f
  obtain ⟨r, cone, -, -, hl, -, hCone, hWhole, -⟩ := exists_faceAttachmentComparison U hf
    (c (insert (topFace g) s)) (originalFaceBoundaryLimit hV (hLower (k + 1)) g) (c s)
    (originalClosedFaceLimit hU g)
  exact ⟨_, stageEdge_spanApex hf _ _ r cone hl hCone hWhole⟩

open Classical in
/-- **HTT 6.5.3.9, the finite matching chain.** If the opposite quasicategory has the
pushouts of horn diagrams and some top-degree face exists, so that the finite set `full` of
all top-degree faces is nonempty, there are limit cones on all
stages, beginning with the original lower matching cone of `V` and ending with the original
full cone of `U`. The successor stage edges over them compose to a stage edge from the
first to the last cone, whose projection is homotopic, with the same endpoints, to the
reversed unit edge at `[m]`. -/
theorem exists_stageChain_homotopic_unit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    (full : Finset (TopFace k m)) (hFullMem : ∀ f, f ∈ full) (hNonempty : full ≠ ∅)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V) :
    let : X.op.Quasicategory := quasicategory_op
    ∃ c : ∀ s : Finset (TopFace k m), FaceLimitCone U (stage s),
      c ∅ = originalEmptyStageLimit hV (hLower m) ∧
      c full = originalFullStageLimit hU full hFullMem ∧
      ∃ (hle : stage.{u} (∅ : Finset (TopFace k m)) ≤ stage full) (σ : X.op _⦋1⦌),
        StageEdge hle (c ∅) (c full) σ ∧
        ∃ f f' : SSet.Edge (coneApex (oppositeLimitConeDiagram (c ∅).cone))
            (coneApex (oppositeLimitConeDiagram (c full).cone)),
          f.edge = σ ∧ f'.edge = opObjEquiv.symm (cylinderEdgeAt T k m) ∧
          HomotopyCategory.homMk f = HomotopyCategory.homMk f' := by
  intro _
  let c : ∀ s : Finset (TopFace k m), FaceLimitCone U (stage s) := fun s ↦
    if h₀ : s = ∅ then h₀ ▸ originalEmptyStageLimit hV (hLower m)
    else if h₁ : s = full then h₁ ▸ originalFullStageLimit hU full hFullMem
    else Classical.choice (nonempty_intermediateStageLimit hU hV hLower hPush s)
  have hEmpty : c ∅ = originalEmptyStageLimit hV (hLower m) := by
    simp only [c, dite_true]
  have hFull : c full = originalFullStageLimit hU full hFullMem := by
    simp only [c, hNonempty, dite_false, dite_true]
  exact ⟨c, hEmpty, hFull, exists_successorComposite_homotopic_unit hU hV hLower T hT hT₀ hT₁ c
    (exists_successorStageEdge hU hV hLower c) full hFullMem hEmpty hFull⟩

end
end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
