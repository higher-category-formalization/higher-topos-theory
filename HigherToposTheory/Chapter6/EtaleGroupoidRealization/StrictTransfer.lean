module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictMate
import all HigherToposTheory.Chapter6.ArrowShapePushoutPullbacks
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse

/-!
HTT 6.3.5.13 (b″), p. 625. Comparison of the slice pushout with the
given shift square, following Keima Akasaka, Hub #4060 comment 8021263839.
The double cone retains the two original squares as faces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
universe u v

namespace HigherToposTheory.ShiftSection
noncomputable section
open RelativeHomotopySequence
set_option backward.isDefEq.respectTransparency false

private abbrev SpanShape := (Λ[2, 0] : SSet.{v})
private abbrev ConeShape := simplicialJoin SpanShape.{v} Δ[0]
private abbrev DoubleShape := simplicialJoin ConeShape.{v} Δ[0]

private def leg {K : SSet.{v}} (x : Δ[0] ⟶ K) : Δ[1] ⟶ simplicialJoin K Δ[0] :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (x ×ₘ 𝟙 _)

private def comparisonFace (x : Δ[0] ⟶ SpanShape.{v}) : Δ[2] ⟶ DoubleShape.{v} :=
  (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (leg x ×ₘ 𝟙 _)

private theorem face_edges (x : Δ[0] ⟶ SpanShape.{v}) :
    stdSimplex.δ 2 ≫ comparisonFace x = leg x ≫ simplicialJoinInl _ _ ∧
    stdSimplex.δ 0 ≫ comparisonFace x = leg (simplicialJoinInr _ _) ∧
    stdSimplex.δ 1 ≫ comparisonFace x = leg x ≫
      simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) := by
  unfold comparisonFace
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, SiteSheaves.δ_two_comp_simplicialJoinStdIso_one_zero_inv,
      simplicialJoinInl_naturality]
  · rw [← Category.assoc, SiteSheaves.δ_zero_comp_simplicialJoinStdIso_one_zero_inv,
      Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
    unfold leg
    rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
      simplicialJoinInr_naturality, Category.id_comp]
  · rw [← Category.assoc, SiteSheaves.δ_one_comp_simplicialJoinStdIso_one_zero_inv,
      Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
    unfold leg
    rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
      simplicialJoinInl_naturality, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private abbrev Sq := (Δ[1] : SSet.{v}) ⊗ Δ[1]
private abbrev horiz (i : Fin 2) : Δ[1] ⟶ Sq.{v} :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))
private abbrev vert (i : Fin 2) : Δ[1] ⟶ Sq.{v} :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private theorem same_span {C : SSet.{v}} {s t : Sq ⟶ C}
    (hf : horiz 0 ≫ s = horiz 0 ≫ t) (hi : vert 0 ≫ s = vert 0 ≫ t) :
    simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ s =
      simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ t := by
  have h₁ : horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
      horiz.{v} 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have h₂ : horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom =
      vert.{v} 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  apply horn₂₀.isPushout.hom_ext
  · simpa only [Category.assoc] using (show
      (horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ s =
      (horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ t by rw [h₁, hf])
  · simpa only [Category.assoc] using (show
      (horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ s =
      (horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom) ≫ t by rw [h₂, hi])

private abbrev point (a : SpanIdx.{v}) : Δ[0] ⟶ SpanShape.{v} :=
  SSet.const (nerveEquiv.symm a) ≫ nerveSpanIsoHorn20.hom

private def Triangle {C : SSet.{v}} (Φ : DoubleShape ⟶ C)
    (a : SpanIdx.{v}) (r r' : Δ[1] ⟶ C) : Prop :=
  let T := comparisonFace (point a) ≫ Φ
  stdSimplex.δ 2 ≫ T = r ∧ stdSimplex.δ 0 ≫ T = CechTruncation.apexEdge Φ ∧
    stdSimplex.δ 1 ≫ T = r'

/-- Both 2-simplices are restrictions of one double cone. Its restrictions
over the two edges of the span supply the 3-simplex coherences. -/
private def Compared {C : SSet.{v}} (s t : Sq ⟶ C) : Prop :=
  ∃ Φ : DoubleShape ⟶ C,
    simplicialJoinInl _ _ ≫ Φ = horn20RightConeIsoSquare.hom ≫ s ∧
    simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ Φ =
      horn20RightConeIsoSquare.hom ≫ t ∧
    IsEquivalenceEdge (CechTruncation.apexEdge Φ) ∧
    Triangle Φ .left (vert 1 ≫ s) (vert 1 ≫ t) ∧
    Triangle Φ .right (horiz 1 ≫ s) (horiz 1 ≫ t)

private theorem comparePushouts {C : SSet.{v}} [C.Quasicategory] {s t : Sq ⟶ C}
    (hs : IsPushoutSquare s) (ht : IsPushoutSquare t)
    (hf : horiz 0 ≫ s = horiz 0 ≫ t) (hi : vert 0 ≫ s = vert 0 ≫ t) :
    Compared s t := by
  obtain ⟨Φ, h₀, h₁⟩ := CechTruncation.exists_of_isColimitDiagram hs _
    (same_span hf hi).symm
  have tri (a : SpanIdx.{v}) (r : Δ[1] ⟶ Sq.{v})
      (hr : r ≫ horn20RightConeIsoSquare.inv = leg (point a)) :
      Triangle Φ a (r ≫ s) (r ≫ t) := by
    obtain ⟨h₂, h₃, h₄⟩ := face_edges (point a)
    unfold Triangle
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [← Category.assoc, h₂, Category.assoc, h₀, ← hr, Category.assoc, Iso.inv_hom_id_assoc]
    · rw [← Category.assoc, h₃]
      rfl
    · rw [← Category.assoc, h₄, Category.assoc, h₁, ← hr, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨Φ, h₀, h₁, ?_, tri .left _ horn20_edge_left, tri .right _ horn20_edge_right⟩
  apply CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram
  · rw [h₀]; exact hs
  · rw [h₁]; exact ht

open EtaleTransition SliceClassification EtaleSliceFunctor ProperGeometricMorphisms
open LeanFormalizations.Quasicategories

/-- Choose the strict slice model once. Every other pushout of its span
receives a comparison preserving both commutativity witnesses. -/
private theorem exists_strictMateComparison
    {X Y : SSet.{u + 1}} [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Y X)
    {U : X _⦋0⦌}
    [(sliceOver U).Quasicategory]
    [(sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1} (sliceOver U) X)
    (η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage)
    (hη : η.IsUnit)
    (ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y)
    (θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage)
    (hθ : θ.IsUnit) :
    ∃ (M : SSet.{u + 1}) (hM : IsInfinityTopos.{u, u + 1} M) (i : X ⟶ M)
      (t : M ⟶ sliceOver U)
      (k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U))
      (hi : IsInverseImageFunctor i) (hk : IsInverseImageFunctor k)
      (w : f.inverseImage ≫ ρ.inverseImage = i ≫ k) (o : M _⦋0⦌) (α : Edge o (i.app (op ⦋0⦌) U)),
      Mono i ∧ trivialKanFibrations t ∧ i ≫ t = π.inverseImage ∧ IsFinal M o ∧
        t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge ∧
        k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge ∧
        IsPushoutSquare (lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
          (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
          (.of_geometricMorphism ρ) hk w) ∧
        IsLeftAdjointableSquare (p' := f.inverseImage) (q' := i) (p := k)
          (q := ρ.inverseImage) (eqToIso (strictComm w)) ∧
        let s := lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
          (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
          (.of_geometricMorphism ρ) hk w
        ∀ t' : Sq ⟶ (LTop.{u} : SSet.{u + 2}), IsPushoutSquare t' →
          horiz 0 ≫ s = horiz 0 ≫ t' → vert 0 ≫ s = vert 0 ≫ t' → Compared s t' := by
  obtain ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo, hm⟩ :=
    exists_strictMate f π η hη ρ θ hθ
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  exact ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo, hm,
    fun _ ht' hf hi' ↦ comparePushouts hpo ht' hf hi'⟩

end
end HigherToposTheory.ShiftSection
