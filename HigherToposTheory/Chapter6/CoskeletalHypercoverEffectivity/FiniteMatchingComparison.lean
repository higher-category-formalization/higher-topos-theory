module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.Index
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.LimitSpan
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.LowerDegree
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.ConePrism
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter5.FactorizationSystems
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# The finite matching comparison for HTT 6.5.3.9

Each attachment is formed in the actual opposite truncated semisimplex
slice over the supplied simplex. Its cone comparison is obtained from
the supplied four limit cones after passing to opposites.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite SSet
open HigherToposTheory.DiagramDecomposition
open scoped CategoryTheory.Prod CategoryTheory.Join Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

open SemiSimplexCoskeletal

noncomputable section

/-- A specified limiting cone on the literal diagram of a face subcomplex. -/
structure FaceLimitCone {k m : ℕ} {X : SSet.{u}} (U : SimplexIndex.{u} ⟶ X)
    (S : (SliceShape.{u} k m).Subcomplex) where
  cone : simplicialLeftCone (S : SSet.{u}) ⟶ X
  diagram : simplicialLeftConeDiagram.app S.toSSet ≫ cone = S.ι ≫ sliceDiagram (k + 1) m U
  isLimit : IsLimitDiagram cone

/-- The actual comma cone of the mounted semisimplicial restriction. -/
def originalSliceCone {X : SSet.{u}} (d m : ℕ) (U : SimplexIndex.{u} ⟶ X) :
    simplicialLeftCone (nerve (rightSlice.{u} (semiTruncatedInclusion d) ⦋m⦌ₛ)) ⟶ X :=
  rightSliceCone (semiTruncatedInclusion d) ⦋m⦌ₛ ≫ semiSimplexInclusion ≫ U

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem originalSliceCone_diagram {X : SSet.{u}} (d m : ℕ) (U : SimplexIndex.{u} ⟶ X) :
    simplicialLeftConeDiagram.app _ ≫ originalSliceCone d m U = sliceDiagram d m U := by
  let K := nerve (rightSlice.{u} (semiTruncatedInclusion d) ⦋m⦌ₛ)
  have hRight : simplicialLeftConeDiagram.app K ≫ simplicialJoinBifunctor.map
      (SSet.const (nerveVertex pt) ×ₘ 𝟙 K) =
      LeanFormalizations.Quasicategories.simplicialJoinInr (nerve Point.{u}) K :=
    (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
      (SSet.const (nerveVertex pt)) (𝟙 K)).trans (Category.id_comp _)
  have hBase : simplicialLeftConeDiagram.app K ≫ rightSliceCone (semiTruncatedInclusion d) ⦋m⦌ₛ =
      nerveMap (rightSliceDiagram (semiTruncatedInclusion d) ⦋m⦌ₛ) := by
    unfold rightSliceCone joinNerveDiagram
    change ((simplicialLeftConeDiagram.app K ≫ simplicialJoinBifunctor.map
      (SSet.const (nerveVertex pt) ×ₘ 𝟙 K)) ≫ (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv) ≫
        nerveMap (rightSliceConeFunctor (semiTruncatedInclusion d) ⦋m⦌ₛ) = _
    rw [hRight, LeanFormalizations.Quasicategories.nerveJoinIso_inr]
    rfl
  rw [originalSliceCone, sliceDiagram, ← Category.assoc, hBase]

set_option backward.isDefEq.respectTransparency false in
/-- A cylinder of simplicial diagrams fixed on the ordinary truncation gives an
actual cone map on the original semisimplicial matching diagram. -/
theorem fixedBaseCylinder_originalSliceCone {X : SSet.{u}} (k m : ℕ)
    (U : SimplexIndex.{u} ⟶ X) (T : SimplexIndex.{u} ⊗ Δ[1] ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ Δ[1]) ≫ T = fst _ (Δ[1] : SSet.{u}) ≫ i ≫ U) :
    let r := originalSliceCone k m (𝟙 SimplexIndex.{u})
    (simplicialLeftConeDiagram.app _ ▷ Δ[1]) ≫ (r ▷ Δ[1]) ≫ T =
      fst _ (Δ[1] : SSet.{u}) ≫ sliceDiagram k m U := by
  let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
  let F : rightSlice.{u} (semiTruncatedInclusion k) ⦋m⦌ₛ ⥤
      (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ :=
    (AsSmall.down ⋙ CostructuredArrow.proj (semiTruncatedInclusion k) ⦋m⦌ₛ ⋙
      toTruncated k ⋙ AsSmall.up).op
  have hSlice {Y : SSet.{u}} (V : SimplexIndex.{u} ⟶ Y) : sliceDiagram k m V = nerveMap F ≫ i ≫ V := rfl
  have hR :
      simplicialLeftConeDiagram.app _ ≫ originalSliceCone k m (𝟙 SimplexIndex.{u}) =
        nerveMap F ≫ i := by
    rw [originalSliceCone_diagram, hSlice (𝟙 SimplexIndex.{u}), Category.comp_id]
  intro r
  rw [← comp_whiskerRight_assoc, hR, comp_whiskerRight_assoc, hT,
    whiskerRight_fst_assoc, hSlice]
  rfl

/-- Pointwise right Kan extension makes each specified mounted comma cone limiting. -/
theorem isLimitDiagram_originalSliceCone {X : SSet.{u}} [X.Quasicategory] {d : ℕ}
    {U : SimplexIndex.{u} ⟶ X} (h : IsCoskeletal d U) (m : ℕ) :
    IsLimitDiagram (originalSliceCone d m U) := by
  have hSemi := (isCoskeletal_iff_isSemiCoskeletal d U).1 h
  exact (isRightKanFrom_iff_rightSlice (semiTruncatedInclusion d) _).1 hSemi ⦋m⦌ₛ

set_option backward.isDefEq.respectTransparency false in
/-- Transport the literal original slice cone to its chart in the ambient slice. -/
def faceLimitCone_of_iso {X : SSet.{u}} {k m d l : ℕ} {U V : SimplexIndex.{u} ⟶ X}
    {S : (SliceShape.{u} k m).Subcomplex}
    (e : nerve (rightSlice.{u} (semiTruncatedInclusion d) ⦋l⦌ₛ) ≅ S.toSSet)
    (h : e.hom ≫ S.ι ≫ sliceDiagram (k + 1) m U = sliceDiagram d l V)
    (hV : IsLimitDiagram (originalSliceCone d l V)) : FaceLimitCone U S where
  cone := simplicialLeftConeFunctor.map e.inv ≫ originalSliceCone d l V
  diagram := by
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality e.inv, Functor.id_map,
      Category.assoc, originalSliceCone_diagram, ← h, Iso.inv_hom_id_assoc]
  isLimit := (isLimitDiagram_iff_of_iso_left e.symm _).2 hV

/-- The closed-face cone is the specified cone of the original diagram
at the domain of the supplied injection. -/
def originalClosedFaceLimit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U : SimplexIndex.{u} ⟶ X} (h : IsCoskeletal (k + 1) U) (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    FaceLimitCone U (closedFace (topFace f)) :=
  faceLimitCone_of_iso (closedFaceIso k f) (closedFaceIso_diagram k f U)
    (isLimitDiagram_originalSliceCone h (k + 1))

/-- When the two diagrams have the same restriction on the lower slice,
the chosen lower-coskeleton cone is a limit on the actual matching boundary. -/
def originalFaceBoundaryLimit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hV : IsCoskeletal k V)
    (h : sliceDiagram k (k + 1) U = sliceDiagram k (k + 1) V)
    (f : ⦋k + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    FaceLimitCone U (faceBoundary (topFace f)) :=
  faceLimitCone_of_iso (faceBoundaryIso k f) ((faceBoundaryIso_diagram k f U).trans h)
    (isLimitDiagram_originalSliceCone hV (k + 1))

/-- The chosen lower-coskeleton cone at the original simplex becomes the
limiting cone on the initial stage. -/
def originalEmptyStageLimit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hV : IsCoskeletal k V)
    (h : sliceDiagram k m U = sliceDiagram k m V) : FaceLimitCone U (stage ∅ : (SliceShape.{u} k m).Subcomplex) :=
  faceLimitCone_of_iso (emptyStageIso k m) ((emptyStageIso_diagram k m U).trans h)
    (isLimitDiagram_originalSliceCone hV m)

open Classical in
/-- The face attachment after applying simplicial opposition. Its order
matches the walking span used by the colimit decomposition theorem. -/
abbrev oppositeAttachment {k m : ℕ} {s : Finset (TopFace k m)}
    {f : TopFace k m} (hf : f ∉ s) :=
  letI : PreservesColimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  (faceAttachment.{u} hf).isPushout.flip.map opFunctor

private theorem oppositeCone_base {k m : ℕ} {X : SSet.{u}} {U : SimplexIndex.{u} ⟶ X}
    {S : (SliceShape.{u} k m).Subcomplex} (c : FaceLimitCone U S) :
    simplicialRightConeDiagram.app (S.toSSet.op) ≫ oppositeLimitConeDiagram c.cone =
      opFunctor.map (S.ι ≫ sliceDiagram (k + 1) m U) := by
  rw [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, c.diagram]

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- For one original face attachment, the induced comparison of the supplied
limit cones is a pullback, expressed as its opposite pushout cone. The whole
limit cone and the three cones on the boundary, face, and prior stage are
the literal restrictions of the comparison data. -/
theorem exists_faceAttachmentComparison {k m : ℕ} {X : SSet.{u}} [X.Quasicategory]
    (U : SimplexIndex.{u} ⟶ X) {s : Finset (TopFace k m)} {f : TopFace k m} (hf : f ∉ s)
    (total : FaceLimitCone U (stage (insert f s)))
    (boundary : FaceLimitCone U (faceBoundary f))
    (prior : FaceLimitCone U (stage s))
    (face : FaceLimitCone U (closedFace f)) :
    ∃ (r : decompositionSSet (spanDiagram (oppositeAttachment.{u} hf)) ⟶ X.op)
      (cone : simplicialRightCone (decompositionSSet (spanDiagram (oppositeAttachment.{u} hf))) ⟶ X.op),
      prefixInclusion (spanDiagram (oppositeAttachment hf)) ≫ r =
        opFunctor.map ((stage (insert f s)).ι ≫ sliceDiagram (k + 1) m U) ∧
      coneMap (spanDiagram (oppositeAttachment hf)) .mid ≫ r = oppositeLimitConeDiagram boundary.cone ∧
      coneMap (spanDiagram (oppositeAttachment hf)) .left ≫ r = oppositeLimitConeDiagram prior.cone ∧
      coneMap (spanDiagram (oppositeAttachment hf)) .right ≫ r = oppositeLimitConeDiagram face.cone ∧
      simplicialRightConeDiagram.app _ ≫ cone = r ∧
      restrictRightCone (prefixInclusion (spanDiagram (oppositeAttachment hf))) ≫ cone =
        oppositeLimitConeDiagram total.cone ∧
      IsColimitDiagram (restrictRightCone (spanHornInclusion (oppositeAttachment hf)) ≫ cone) := by
  let : X.op.Quasicategory := quasicategory_op
  let P := stage.{u} (insert f s)
  let D := sliceDiagram (k + 1) m U
  let p := opFunctor.map (P.ι ≫ D)
  let h := faceAttachment.{u} hf
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : Mono (opFunctor.map (Subcomplex.homOfLE h.le₁₃)) := inferInstance
  have hRestrict {A B : (SliceShape.{u} k m).Subcomplex} (hle : A ≤ B) :
      opFunctor.map (Subcomplex.homOfLE hle) ≫ opFunctor.map (B.ι ≫ D) =
        opFunctor.map (A.ι ≫ D) := by
    rw [← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
  exact exists_spanComparison_of_suppliedColimit (oppositeAttachment hf) p
    (oppositeLimitConeDiagram total.cone) (oppositeCone_base total)
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 total.isLimit)
    (oppositeLimitConeDiagram boundary.cone) (by
      rw [oppositeCone_base, Category.assoc, hRestrict h.le₂₄, hRestrict h.le₁₂])
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 boundary.isLimit)
    (oppositeLimitConeDiagram prior.cone) (by
      rw [oppositeCone_base, hRestrict h.le₂₄])
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 prior.isLimit)
    (oppositeLimitConeDiagram face.cone) (by
      rw [oppositeCone_base, hRestrict h.le₃₄])
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 face.isLimit)

open Classical in
/-- One-face induction reaches the whole truncated diagram. No face of top
degree is added twice. -/
theorem finiteFaceAttachment_induction {k m : ℕ} (P : (SliceShape.{u} k m).Subcomplex → Prop)
    (h₀ : P (stage ∅))
    (hStep : ∀ (s : Finset (TopFace k m)) (f : TopFace k m), f ∉ s → P (stage s) →
      P (stage (insert f s))) : P ⊤ := by
  let : Fintype (TopFace k m) := Fintype.ofFinite _
  have h (s : Finset (TopFace k m)) : P (stage s) := by
    induction s using Finset.induction_on with
    | empty => exact h₀
    | insert f s hf ih => exact hStep s f hf ih
  have hTop : stage.{u} (Finset.univ : Finset (TopFace k m)) = ⊤ :=
    stage_eq_top_of_forall _ Finset.mem_univ
  exact hTop ▸ h Finset.univ

set_option backward.isDefEq.respectTransparency false in
/-- Recover a limit cone from a colimit of the exact opposite diagram. -/
def FaceLimitCone.ofOpposite {X : SSet.{u}} {k m : ℕ}
    {U : SimplexIndex.{u} ⟶ X} {S : (SliceShape.{u} k m).Subcomplex}
    (c : simplicialRightCone S.toSSet.op ⟶ X.op)
    (hc : simplicialRightConeDiagram.app S.toSSet.op ≫ c =
      opFunctor.map (S.ι ≫ sliceDiagram (k + 1) m U))
    (hLim : IsColimitDiagram c) : FaceLimitCone U S := by
  let e := simplicialLeftConeOpIso S.toSSet
  let ff := SSet.opEquivalence.fullyFaithfulFunctor
  let q := ff.preimage (e.hom ≫ c)
  have he : opFunctor.map q = e.hom ≫ c := ff.map_preimage _
  have hOpp : oppositeLimitConeDiagram q = c := by
    change e.inv ≫ opFunctor.map q = c
    rw [he, e.inv_hom_id_assoc]
  refine ⟨q, ff.map_injective ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hOpp.symm ▸ hLim)⟩
  change opFunctor.map (simplicialLeftConeDiagram.app S.toSSet ≫ q) =
    opFunctor.map (S.ι ≫ sliceDiagram (k + 1) m U)
  rw [Functor.map_comp, ← hc, ← hOpp, oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc]

/-- The full stage retains the original supplied cone on the whole
`(k+1)`-bounded semisimplex slice. -/
def originalFullStageLimit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U)
    (s : Finset (TopFace k m)) (hs : ∀ f, f ∈ s) : FaceLimitCone U (stage s) := by
  let h := stage_eq_top_of_forall.{u} s hs
  let e : (stage.{u} s : SSet.{u}) ≅ SliceShape.{u} k m :=
    Subcomplex.eqToIso h ≪≫ Subcomplex.topIso _
  have he : e.hom = (stage.{u} s).ι := by
    dsimp only [e]
    rw [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom, Subcomplex.homOfLE_ι]
  refine faceLimitCone_of_iso e.symm (V := U) ?_ (isLimitDiagram_originalSliceCone hU m)
  rw [Iso.symm_hom, ← he, e.inv_hom_id_assoc]

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Every intermediate stage has a limit. The base stage uses the
supplied lower coskeleton, and each successor takes a pullback using
the actual closed-face and matching cones. -/
theorem nonempty_intermediateStageLimit {X : SSet.{u}} [X.Quasicategory] {k m : ℕ}
    {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    (s : Finset (TopFace k m)) : Nonempty (FaceLimitCone U (stage s)) := by
  let : X.op.Quasicategory := quasicategory_op
  induction s using Finset.induction_on with
  | empty => exact ⟨originalEmptyStageLimit hV (hLower m)⟩
  | insert f s hf ih =>
    obtain ⟨g, rfl⟩ := topFace_surjective k m f
    obtain ⟨prior⟩ := ih
    let face := originalClosedFaceLimit hU g
    let boundary := originalFaceBoundaryLimit hV (hLower (k + 1)) g
    let P := stage.{u} (insert (topFace g) s)
    let D := sliceDiagram (k + 1) m U
    let h := faceAttachment.{u} hf
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let : Mono (opFunctor.map (Subcomplex.homOfLE h.le₁₃)) := inferInstance
    have hRestrict {A B : (SliceShape.{u} k m).Subcomplex} (hle : A ≤ B) :
        opFunctor.map (Subcomplex.homOfLE hle) ≫ opFunctor.map (B.ι ≫ D) =
          opFunctor.map (A.ι ≫ D) := by
      rw [← Functor.map_comp, ← Category.assoc, Subcomplex.homOfLE_ι]
    obtain ⟨q, hq, hqCol⟩ := exists_isColimitDiagram_of_isPushout (oppositeAttachment hf)
      (opFunctor.map (P.ι ≫ D))
      ⟨oppositeLimitConeDiagram boundary.cone, by
          rw [oppositeCone_base, Category.assoc, hRestrict h.le₂₄, hRestrict h.le₁₂],
        (isLimitDiagram_iff_isColimitDiagram_opposite _).1 boundary.isLimit⟩
      ⟨oppositeLimitConeDiagram prior.cone, by
          rw [oppositeCone_base, hRestrict h.le₂₄],
        (isLimitDiagram_iff_isColimitDiagram_opposite _).1 prior.isLimit⟩
      ⟨oppositeLimitConeDiagram face.cone, by
          rw [oppositeCone_base, hRestrict h.le₃₄],
        (isLimitDiagram_iff_isColimitDiagram_opposite _).1 face.isLimit⟩ hPush
    exact ⟨FaceLimitCone.ofOpposite q hq hqCol⟩

open Classical in
/-- Finite composition of the chosen successor comparisons preserves a
multiplicative class in the homotopy category. -/
theorem exists_finiteComposite_mem {k m : ℕ} {C : Type u} [Category C]
    (A : Finset (TopFace k m) → C) (W : MorphismProperty C) [W.IsMultiplicative]
    (step : ∀ (s : Finset (TopFace k m)) (f : TopFace k m), f ∉ s → (A (insert f s) ⟶ A s))
    (hStep : ∀ s f (hf : f ∉ s), W (step s f hf)) (s : Finset (TopFace k m)) :
    ∃ g : A s ⟶ A ∅, W g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨𝟙 _, W.id_mem _⟩
  | insert f s hf ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨step s f hf ≫ g, W.comp_mem _ _ (hStep s f hf) hg⟩

end

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
