module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.ArrowShapePushoutPullbacks
import all HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse

/-!
HTT 6.3.5.13 (b″), p. 625. The terminal shift comparison follows
Keima Akasaka, Hub #4060 comment 8021263839. Restrict the same double
cone twice, keeping the commutativity simplices of both squares.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
universe v

namespace HigherToposTheory.ShiftSection
noncomputable section
open RelativeHomotopySequence
set_option backward.isDefEq.respectTransparency false

private def coneTriangle {K : SSet.{v}} (e : Δ[1] ⟶ K) :
    Δ[2] ⟶ simplicialJoin K Δ[0] :=
  (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (e ×ₘ 𝟙 _)

private theorem coneTriangle_edges {K : SSet.{v}} (e : Δ[1] ⟶ K) :
    stdSimplex.δ 0 ≫ coneTriangle e = leg (stdSimplex.δ 0 ≫ e) ∧
    stdSimplex.δ 1 ≫ coneTriangle e = leg (stdSimplex.δ 1 ≫ e) ∧
    stdSimplex.δ 2 ≫ coneTriangle e = e ≫ simplicialJoinInl _ _ := by
  unfold coneTriangle leg
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, SiteSheaves.δ_zero_comp_simplicialJoinStdIso_one_zero_inv,
      Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  · rw [← Category.assoc, SiteSheaves.δ_one_comp_simplicialJoinStdIso_one_zero_inv,
      Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
  · rw [← Category.assoc, SiteSheaves.δ_two_comp_simplicialJoinStdIso_one_zero_inv,
      simplicialJoinInl_naturality]

private def doubleSimplex (e : Δ[1] ⟶ SpanShape.{v}) : Δ[3] ⟶ DoubleShape.{v} :=
  (simplicialJoinStdIso 2 0).inv ≫ simplicialJoinBifunctor.map (coneTriangle e ×ₘ 𝟙 _)

private theorem doubleSimplex_faces (e : Δ[1] ⟶ SpanShape.{v}) :
    stdSimplex.δ 0 ≫ doubleSimplex e = comparisonFace (stdSimplex.δ 0 ≫ e) ∧
    stdSimplex.δ 1 ≫ doubleSimplex e = comparisonFace (stdSimplex.δ 1 ≫ e) ∧
    stdSimplex.δ 2 ≫ doubleSimplex e =
      coneTriangle e ≫ simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ∧
    stdSimplex.δ 3 ≫ doubleSimplex e = coneTriangle e ≫ simplicialJoinInl _ _ := by
  have face (i : Fin 3) : stdSimplex.δ i.castSucc ≫ doubleSimplex e =
      coneTriangle (stdSimplex.δ i ≫ coneTriangle e) := by
    unfold doubleSimplex
    rw [← Category.assoc, joinStdIso_face_left, Category.assoc, ← Functor.map_comp,
      prod_comp, Category.id_comp]
    rfl
  obtain ⟨h₀, h₁, h₂⟩ := coneTriangle_edges e
  refine ⟨(face 0).trans ?_, (face 1).trans ?_, (face 2).trans ?_, ?_⟩
  · rw [h₀]; rfl
  · rw [h₁]; rfl
  · rw [h₂, coneTriangle, coneTriangle, Category.assoc, ← Functor.map_comp,
      prod_comp, Category.id_comp]
  · have last : stdSimplex.δ (3 : Fin 4) ≫ (simplicialJoinStdIso.{v} 2 0).inv =
        simplicialJoinInl Δ[2] Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl,
        show AugmentedSimplexCategory.inl' ⦋2⦌ ⦋0⦌ = SimplexCategory.δ (3 : Fin 4) by decide]
      rfl
    rw [doubleSimplex, ← Category.assoc, last, simplicialJoinInl_naturality]

private abbrev across : Δ[2] ⟶ Sq.{v} := lift (stdSimplex.σ 1) (stdSimplex.σ 0)
private abbrev down : Δ[2] ⟶ Sq.{v} := lift (stdSimplex.σ 0) (stdSimplex.σ 1)
private abbrev diagEdge : Δ[1] ⟶ Sq.{v} := lift (𝟙 _) (𝟙 _)

/-- The two nondegenerate triangles of the universal square, including
the same diagonal on both sides. Postcompose with either original square. -/
private theorem squareTriangle_edges :
    stdSimplex.δ 2 ≫ across.{v} = horiz 0 ∧
    stdSimplex.δ 0 ≫ across.{v} = vert 1 ∧
    stdSimplex.δ 1 ≫ across.{v} = diagEdge ∧
    stdSimplex.δ 2 ≫ down.{v} = vert 0 ∧
    stdSimplex.δ 0 ≫ down.{v} = horiz 1 ∧
    stdSimplex.δ 1 ≫ down.{v} = diagEdge := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply CartesianMonoidalCategory.hom_ext <;>
    apply SSet.yonedaEquiv.injective <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem spanEndpoints :
    stdSimplex.δ 0 ≫ horn₂₀.ι₀₁ = point.{v} .left ∧
    stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ = point.{v} .mid ∧
    stdSimplex.δ 0 ≫ horn₂₀.ι₀₂ = point.{v} .right ∧
    stdSimplex.δ 1 ≫ horn₂₀.ι₀₂ = point.{v} .mid := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (cancel_mono (horn 2 0).ι).1 <;>
    apply SSet.yonedaEquiv.injective <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem squareTriangle_ext {a b : Δ[2] ⟶ Sq.{v}}
    (h₂ : stdSimplex.δ 2 ≫ a = stdSimplex.δ 2 ≫ b)
    (h₀ : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b) : a = b := by
  apply (cancel_mono squareIsoNerve.hom).1
  apply nerve_poset_hom_ext
  intro x
  have h (i : Fin 3) (hi : stdSimplex.δ i ≫ a = stdSimplex.δ i ≫ b) (j : Fin 2) :=
    ConcreteCategory.congr_hom (congrArg (fun f ↦ (f ≫ squareIsoNerve.hom).app (op ⦋0⦌)) hi)
      (stdSimplex.obj₀Equiv.symm j)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · exact h 2 h₂ 0
  · exact h 2 h₂ 1
  · exact h 0 h₀ 1

private theorem coneTriangle_square (e : Δ[1] ⟶ SpanShape.{v}) (a : SpanIdx.{v})
    (A : Δ[2] ⟶ Sq.{v}) (r : Δ[1] ⟶ Sq.{v})
    (he : stdSimplex.δ 0 ≫ e = point a)
    (hr : r ≫ horn20RightConeIsoSquare.inv = leg (point a))
    (h₀ : stdSimplex.δ 0 ≫ A = r)
    (h₂ : e ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom = stdSimplex.δ 2 ≫ A) :
    coneTriangle e ≫ horn20RightConeIsoSquare.hom = A := by
  obtain ⟨f₀, _, f₂⟩ := coneTriangle_edges e
  apply squareTriangle_ext
  · rw [← Category.assoc, f₂, Category.assoc, h₂]
  · rw [← Category.assoc, f₀, he, ← hr, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₀]

variable {C : SSet.{v}} {s t : Sq ⟶ C}

/-- The order of the vertices is the span origin, the chosen endpoint,
the first apex and the second apex. -/
private def FourFaces (Φ : DoubleShape ⟶ C) (e : Δ[1] ⟶ SpanShape)
    (a : SpanIdx.{v}) (A : Δ[2] ⟶ Sq) (s t : Sq ⟶ C) : Prop :=
  let D := doubleSimplex e ≫ Φ
  stdSimplex.δ 0 ≫ D = comparisonFace (point a) ≫ Φ ∧
  stdSimplex.δ 1 ≫ D = comparisonFace (point .mid) ≫ Φ ∧
  stdSimplex.δ 2 ≫ D = A ≫ t ∧
  stdSimplex.δ 3 ≫ D = A ≫ s

private theorem fourFaces (Φ : DoubleShape ⟶ C)
    (hs : simplicialJoinInl _ _ ≫ Φ = horn20RightConeIsoSquare.hom ≫ s)
    (ht : simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ Φ =
      horn20RightConeIsoSquare.hom ≫ t)
    (e : Δ[1] ⟶ SpanShape) (a : SpanIdx.{v}) (A : Δ[2] ⟶ Sq)
    (h₀ : stdSimplex.δ 0 ≫ e = point a) (h₁ : stdSimplex.δ 1 ≫ e = point .mid)
    (hA : coneTriangle e ≫ horn20RightConeIsoSquare.hom = A) :
    FourFaces Φ e a A s t := by
  obtain ⟨f₀, f₁, f₂, f₃⟩ := doubleSimplex_faces e
  unfold FourFaces
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, f₀, h₀]
  · rw [← Category.assoc, f₁, h₁]
  · rw [← Category.assoc, f₂, Category.assoc, ht, ← Category.assoc, hA]
  · rw [← Category.assoc, f₃, Category.assoc, hs, ← Category.assoc, hA]

/-- Both comparisons share the face on the actual diagonal, even before
any interpretation of the target in terms of functors. -/
private theorem doubleFaces (Φ : DoubleShape ⟶ C)
    (hs : simplicialJoinInl _ _ ≫ Φ = horn20RightConeIsoSquare.hom ≫ s)
    (ht : simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ Φ =
      horn20RightConeIsoSquare.hom ≫ t) :
    Triangle Φ .mid (diagEdge ≫ s) (diagEdge ≫ t) ∧
    FourFaces Φ horn₂₀.ι₀₁ .left across s t ∧
    FourFaces Φ horn₂₀.ι₀₂ .right down s t := by
  have hd : diagEdge ≫ horn20RightConeIsoSquare.inv = leg (point.{v} .mid) :=
    horn20_edge_cone .mid diagEdge
      (by rw [horn20RightConeIsoSquare_hom_inl]; apply ComposableArrows.ext₀; rfl)
      (by rw [horn20RightConeIsoSquare_hom_inr]; apply ComposableArrows.ext₀; rfl)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h₂, h₀, h₁⟩ := face_edges (point.{v} .mid)
    unfold Triangle
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [← Category.assoc, h₂, Category.assoc, hs, ← hd, Category.assoc, Iso.inv_hom_id_assoc]
    · rw [← Category.assoc, h₀]; rfl
    · rw [← Category.assoc, h₁, Category.assoc, ht, ← hd, Category.assoc, Iso.inv_hom_id_assoc]
  · obtain ⟨he, hm, _, _⟩ := spanEndpoints.{v}
    refine fourFaces Φ hs ht _ _ _ he hm
      (coneTriangle_square _ _ _ (vert 1) he horn20_edge_left squareTriangle_edges.2.1 ?_)
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  · obtain ⟨_, _, he, hm⟩ := spanEndpoints.{v}
    refine fourFaces Φ hs ht _ _ _ he hm
      (coneTriangle_square _ _ _ (horiz 1) he horn20_edge_right squareTriangle_edges.2.2.2.2.1 ?_)
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl

private theorem Compared.doubleFaces (h : Compared s t) :
    ∃ Φ : DoubleShape ⟶ C,
      simplicialJoinInl _ _ ≫ Φ = horn20RightConeIsoSquare.hom ≫ s ∧
      simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ Φ =
        horn20RightConeIsoSquare.hom ≫ t ∧
      IsEquivalenceEdge (CechTruncation.apexEdge Φ) ∧
      Triangle Φ .left (vert 1 ≫ s) (vert 1 ≫ t) ∧
      Triangle Φ .right (horiz 1 ≫ s) (horiz 1 ≫ t) ∧
      Triangle Φ .mid (diagEdge ≫ s) (diagEdge ≫ t) ∧
      FourFaces Φ horn₂₀.ι₀₁ .left across s t ∧
      FourFaces Φ horn₂₀.ι₀₂ .right down s t := by
  obtain ⟨Φ, hs, ht, he, hl, hr⟩ := h
  exact ⟨Φ, hs, ht, he, hl, hr, ShiftSection.doubleFaces Φ hs ht⟩

end
end HigherToposTheory.ShiftSection
