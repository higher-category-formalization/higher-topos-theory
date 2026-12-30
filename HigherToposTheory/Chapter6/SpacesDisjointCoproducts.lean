module

public import HigherToposTheory.Chapter6.DisjointCoproductPullback
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter6.SpacesDescent
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import all HigherToposTheory.Chapter4.PushoutPasting

/-!
# Disjoint coproducts in spaces

[HTT Proposition 6.1.3.19(iii)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573).
The supplied pushout is the target endpoint of a square of arrows. The map
`(x, y, t) ↦ (x, min y t)` defines the whole cube, with `t` the arrow coordinate.
The outgoing Cartesian face provided by Lemma 6.1.3.14 is the original square.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev IntervalPoset := ULift.{u} (Fin 2)

private def firstOnSpan : SpanPoset.{u} ⥤ IntervalPoset.{u} :=
  (show Monotone (fun p : SpanPoset.{u} ↦ (⟨p.down.val.1⟩ : IntervalPoset.{u}))
    from fun _ _ h ↦ h.1).functor

-- Over `i`, the vertex `(i, 0)` is initial in the comma category of the projection.
private theorem firstOnSpan_cofinal : IsCofinal (nerveMap firstOnSpan.{u}) := by
  apply (isCofinal_nerveMap_iff _).2
  intro i
  let p : SpanPoset.{u} := ⟨⟨(i.down, 0), by simp⟩⟩
  let a : StructuredArrow i firstOnSpan.{u} := StructuredArrow.mk (Y := p) (𝟙 i)
  apply isWeaklyContractible_nerve_of_isInitial (c := a)
  refine IsInitial.ofUniqueHom (fun b ↦ StructuredArrow.homMk (homOfLE ?_) (Subsingleton.elim _ _))
    (fun b f ↦ ?_)
  · exact ⟨ULift.up_le.1 (leOfHom b.hom), Fin.zero_le _⟩
  · apply StructuredArrow.hom_ext
    exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem isPushoutSquare_firstProjection {C : SSet.{u}} [C.Quasicategory] (e : I.{u} ⟶ C) :
    IsPushoutSquare (fst I I ≫ e) := by
  let j := stdSimplex.isoNerve.{u} 1
  let hTop : IsTerminal (⟨1⟩ : IntervalPoset.{u}) :=
    IsTerminal.ofUniqueHom (fun i ↦ homOfLE (show i.down ≤ 1 from Fin.le_last _))
      (fun _ _ ↦ Subsingleton.elim _ _)
  let v : (Λ[2, 0] : SSet.{u}) ⟶ nerve IntervalPoset.{u} :=
    horn20IsoNerveSpan.{u}.hom ≫ nerveMap firstOnSpan.{u}
  have hh : IsCofinal horn20IsoNerveSpan.{u}.hom :=
    isCofinal_of_isIso horn20IsoNerveSpan.{u}.hom
  have hv : IsCofinal v := IsCofinal.comp hh firstOnSpan_cofinal.{u}
  have hc := (isColimitDiagram_restrict_iff hv (terminalNerveCone hTop ≫ j.inv ≫ e)).1
    (isColimitDiagram_terminalNerveCone hTop (j.inv ≫ e))
  have hProj : squareIsoNerve.{u}.hom ≫
      nerveMap ((show Monotone (fun p : SquarePoset.{u} ↦ (⟨p.down.1⟩ : IntervalPoset.{u}))
        from fun _ _ h ↦ h.1).functor) = fst I I ≫ j.hom := by
    apply nerve_poset_hom_ext
    intro x
    exact ComposableArrows.ext₀ rfl
  have hShape : horn20RightConeIsoSquare.{u}.hom ≫ fst I I ≫ j.hom =
      simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ terminalNerveCone hTop := by
    rw [← hProj]
    apply nerve_poset_join_hom_ext
    · rw [← Category.assoc (simplicialJoinInl _ _) _ (terminalNerveCone hTop),
        simplicialJoinInl_naturality, Category.assoc v, terminalNerveCone_inl, Category.comp_id]
      simp only [← Category.assoc]
      rw [Category.assoc (simplicialJoinInl _ _) horn20RightConeIsoSquare.hom,
        horn20RightConeIsoSquare_hom_inl, Category.assoc, nerveMap_comp']
      rfl
    · rw [← Category.assoc (simplicialJoinInr _ _) _ (terminalNerveCone hTop),
        simplicialJoinInr_naturality, Category.id_comp, terminalNerveCone_inr]
      simp only [← Category.assoc]
      rw [Category.assoc (simplicialJoinInr _ _) horn20RightConeIsoSquare.hom,
        horn20RightConeIsoSquare_hom_inr, SSet.const_comp]
      apply nerve_poset_hom_ext
      intro x
      exact ComposableArrows.ext₀ rfl
  unfold IsPushoutSquare
  have h := congrArg (· ≫ j.inv ≫ e) hShape
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h hc
  exact h.symm ▸ hc

private theorem isPullbackSquare_firstProjection {C : SSet.{u}} [C.Quasicategory] (e : I.{u} ⟶ C) :
    IsPullbackSquare (fst I I ≫ e) := by
  apply (isPullbackSquare_iff_isPushoutSquare_op _).2
  rw [Functor.map_comp, ← Category.assoc]
  have h : squareOpIso.{u}.inv ≫ opFunctor.map (fst I I) =
      fst I I ≫ (stdSimplex.opIso ⦋1⦌).inv := by
    ext d : 2
    rfl
  rw [h, Category.assoc]
  change IsPushoutSquare (_ : I ⊗ I ⟶ C.op)
  let : C.op.Quasicategory := quasicategory_op
  exact isPushoutSquare_firstProjection ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e)

open OriginalArrowSquare MonomorphismCriteria

private def coproductArrowCube : (I.{u} ⊗ I) ⊗ I ⟶ I ⊗ I :=
  lift (fst (I ⊗ I) I ≫ fst I I)
    (lift (fst (I ⊗ I) I ≫ snd I I) (snd (I ⊗ I) I) ≫ squareMin)

set_option backward.isDefEq.respectTransparency false in
private theorem cube_endpoint_zero :
    SSet.ι₀ ≫ coproductArrowCube.{u} = fst I I ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> apply stdSimplex_hom_ext <;> intro x
  · rfl
  · apply stdSimplex.ext
    intro k
    change min _ (0 : Fin 2) = 0
    exact min_eq_right (Fin.zero_le _)

set_option backward.isDefEq.respectTransparency false in
private theorem cube_endpoint_one :
    SSet.ι₁ ≫ coproductArrowCube.{u} = 𝟙 (I ⊗ I) := by
  apply CartesianMonoidalCategory.hom_ext <;> apply stdSimplex_hom_ext <;> intro x
  · rfl
  · apply stdSimplex.ext
    intro k
    change min _ (1 : Fin 2) = _
    exact min_eq_left (Fin.le_last _)

private theorem cube_horizontal_zero :
    (horizontal.{u} 0 ▷ I) ≫ coproductArrowCube =
      fst I I ≫ horizontal 0 := by
  rw [coproductArrowCube, horizontal, comp_lift, comp_lift]
  congr 1

private theorem cube_vertical_zero :
    (vertical.{u} 0 ▷ I) ≫ coproductArrowCube =
      squareMin ≫ vertical 0 := by
  rw [coproductArrowCube, vertical, comp_lift, comp_lift]
  congr 1

private theorem cube_horizontal_one :
    (horizontal.{u} 1 ▷ I) ≫ coproductArrowCube = 𝟙 (I ⊗ I) := by
  rw [coproductArrowCube, comp_lift, ← lift_fst_snd, horizontal]
  congr 1
  rw [← Category.assoc, comp_lift]
  simp only [whiskerRight_fst_assoc, whiskerRight_snd, lift_snd, SSet.comp_const]
  apply stdSimplex_hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  change min (1 : Fin 2) _ = _
  exact min_eq_right (Fin.le_last _)

-- The comparison from the minimum square to an actual Cartesian lift lies
-- over an identity. Its source and target on the domain endpoint are initial.
private theorem isPullbackSquare_min_of_initial
    (e : I.{u+1} ⟶ spaces.{u})
    (hInit : LeanFormalizations.Quasicategories.IsInitial spaces.{u}
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) :
    IsPullbackSquare (squareMin ≫ e) := by
  let p := arrowEndpoint spaces.{u} 1
  let A := minSquare e
  have hA : A ≫ p = e := minSquare_comp_arrowEndpoint_one e
  have hp := spaces_arrowTarget_isCartesianFibration.{u}
  obtain ⟨B, hEnd, hBase, hB⟩ := hp.2 e (stdSimplex.δ (0 : Fin 2) ≫ A)
    (by rw [Category.assoc, hA])
  obtain ⟨t, ht₀, ht₁, ht⟩ :=
    DisjointCoproductPullback.comparison_to_cartesian_square hp A B hEnd
      (hBase.trans hA.symm) hB
  let d := stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint spaces.{u} 0
  have hEnds := DisjointCoproductPullback.corner_comparison_endpoints t
  have hSource (b : I.{u+1} ⟶ SpaceArrows.{u}) :
      DisjointCoproductPullback.cornerPoint ≫ asCylinder b =
        stdSimplex.δ (1 : Fin 2) ≫ b ≫ arrowEndpoint spaces.{u} 0 := by
    rw [← Category.assoc, arrowEndpoint_of_point (stdSimplex.δ (1 : Fin 2) ≫ b), edgeEndpointPoint_zero]
    have h := DisjointCoproductPullback.cylinder_vertical 0 b
    change vertical 0 ≫ asCylinder b =
      arrowVertexEquiv spaces.{u} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ b)) at h
    rw [← h, ← Category.assoc]
    congr 1
    exact DisjointCoproductPullback.leftSide_source.symm
  have hStart : stdSimplex.δ (1 : Fin 2) ≫ d = stdSimplex.δ (1 : Fin 2) ≫ e := by
    rw [hEnds.1, ht₁, hSource, ← Category.assoc,
      arrowEndpoint_of_point, arrowVertexEquiv_δ_one_minSquare, edgeEndpointPoint_zero]
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.from I)]
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from I) (𝟙 _), Category.id_comp]
  have hStop : stdSimplex.δ (0 : Fin 2) ≫ d =
      stdSimplex.δ (1 : Fin 2) ≫ B ≫ arrowEndpoint spaces.{u} 0 := by
    rw [hEnds.2, ht₀, hSource]
  let b := arrowVertexEquiv spaces.{u} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ B))
  have hStop' : stdSimplex.δ (0 : Fin 2) ≫ d = stdSimplex.δ (1 : Fin 2) ≫ b := by
    rw [hStop, ← Category.assoc, arrowEndpoint_of_point, edgeEndpointPoint_zero]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ b = stdSimplex.δ (1 : Fin 2) ≫ e := by
    rw [← edgeEndpointPoint_one, ← arrowEndpoint_of_point,
      Category.assoc, hBase]
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u+1}) := fun k ↦ by
    let f := initialIsInitial.to ((SimplicialObject.const (Type (u+1))).obj PEmpty)
    let g : (⊥_ SSet.{u+1}).obj k → PEmpty.{u+1} := fun x ↦ (f.app k x).elim
    exact small_of_injective (f := g) (fun x ↦ (f.app k x).elim)
  have hBTarget : LeanFormalizations.Quasicategories.IsInitial spaces.{u}
      (SSet.yonedaEquiv (edgeEndpointPoint b 1)) := by
    rw [edgeEndpointPoint_one, hTarget]
    exact hInit
  have hBSource := isInitial_of_edge_to_isInitial
    (spaces_hasSmallUniversalColimits_original (⊥_ SSet.{u+1})) b
    (by simpa only [edgeEndpointPoint, SSet.yonedaEquiv_const] using hBTarget)
  have hd := DisjointCoproductPullback.isEquivalenceEdge_of_initial_endpoints d
    (by rw [hStart]; exact hInit) (by
      rw [hStop', stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      exact hBSource)
  simpa only [minSquare, uncurry_curry] using
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare (minSquare e)).1 (ht.2 hd)

public section

/-- Every pushout in spaces whose upper-left corner is initial is a pullback of the supplied legs. -/
theorem spaces_hasDisjointCoproducts_original :
    DisjointCoproductPullback.HasDisjointCoproducts spaces.{u} := by
  intro σ hInit hPushout
  let s := horizontalArrowDiagram (coproductArrowCube ≫ σ)
  have hPushoutArrow : IsPushoutSquare s := by
    apply (isPushoutSquare_spaceArrows_iff s).2
    constructor
    · dsimp only [s]
      rw [horizontalArrowDiagram_endpoint_zero, ← Category.assoc, cube_endpoint_zero, Category.assoc]
      exact isPushoutSquare_firstProjection (SSet.ι₀ ≫ σ)
    · dsimp only [s]
      rw [horizontalArrowDiagram_endpoint_one, ← Category.assoc, cube_endpoint_one, Category.id_comp]
      exact hPushout
  have hFace (g : I.{u+1} ⟶ I ⊗ I) :
      Cartesian (g ≫ s) ↔ IsPullbackSquare (((g ▷ I) ≫ coproductArrowCube) ≫ σ) := by
    dsimp only [s]
    rw [← horizontalArrowDiagram_comp, ← Category.assoc]
    exact isCartesianEdge_horizontalArrowDiagram_iff _
  have hNorth : Cartesian (horizontal 0 ≫ s) := (hFace _).2 (by
    rw [cube_horizontal_zero, Category.assoc]
    exact isPullbackSquare_firstProjection (horizontal 0 ≫ σ))
  have hWest : Cartesian (vertical 0 ≫ s) := (hFace _).2 (by
    rw [cube_vertical_zero, Category.assoc]
    apply isPullbackSquare_min_of_initial
    change LeanFormalizations.Quasicategories.IsInitial _ (SSet.yonedaEquiv
      ((stdSimplex.δ (1 : Fin 2) ≫ vertical 0) ≫ σ))
    have h : stdSimplex.δ (1 : Fin 2) ≫ vertical.{u} 0 =
        lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) := by
      simp [OriginalArrowSquare.vertical, comp_lift, stdSimplex.δ_one_eq_const]
    rw [h]
    exact hInit)
  have hSouth := (hFace (horizontal 1)).1 (originalArrowPushout s hPushoutArrow hNorth hWest).1
  rwa [cube_horizontal_one, Category.id_comp] at hSouth

end

end

end HigherToposTheory
