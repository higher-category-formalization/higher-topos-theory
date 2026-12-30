module

public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter6.CartesianEdgeColimits
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.SmallColimitDescent
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Local classes of morphisms and effective epimorphisms

[HTT Proposition 6.2.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=608),
April 9, 2017, printed p. 590. Let `X` be an ∞-topos and let `S` be a class of morphisms of `X`
that is stable under pullbacks and small coproducts. Then `S` is local if and only if it descends
along effective epimorphisms: if the pullback of `f` along an effective epimorphism is in `S`,
then `f` is in `S`.

[HTT Definition 6.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566) calls `S` local
if it is stable under pullbacks and satisfies the equivalent conditions of HTT Lemma 6.1.3.7.
`IsLocalMorphismClass` uses condition (3) of that lemma: `S` is stable under small coproducts, and
for a pushout square in `Fun(Δ¹, X)` whose two edges out of the initial corner are pullback squares
and whose first three corners are in `S`, the two other edges are pullback squares and the last
corner is in `S`. Conditions (1) and (2) of HTT Lemma 6.1.3.7, on the functor that classifies the
morphisms in `S`, are not treated here.

For an ∞-topos, `IsLocalMorphismClass` is equivalent to condition (3) of HTT Lemma 6.1.3.5 for all
small diagrams (`IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable`): the colimit
of a small diagram in `S` whose transition maps are pullback squares is again in `S`, and the
transformation to the colimit consists of pullback squares.

The proof has two parts.

* The arrows and pullback squares form an ∞-category `E` that has small colimits, computed in
  `Fun(Δ¹, X)`. A full subcategory of `E` that is stable under pushouts and coproducts is stable
  under all small colimits, by the cell induction behind HTT 4.4.2.6 and 4.4.2.7.
* For a diagram `K ⟶ E`, the map from the coproduct over the vertices of `K` to the colimit is a
  pullback square over an effective epimorphism, by HTT Lemma 6.2.3.13. Conversely, a morphism is
  the colimit of its pullbacks to the Čech nerve of an effective epimorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section Definitions

variable {X : SSet.{w}}

/-- The coproduct in `Fun(Δ¹, X)` of a `w'`-small family of morphisms in `S` is in `S`. -/
@[expose] def IsCoproductStableArrowClass.{w'} (S : Set ((Δ[1] : SSet.{w}) ⟶ X)) : Prop :=
  ∀ (I : Type w) [Small.{w'} I]
    (a : simplicialRightCone (nerve (Discrete I)) ⟶ (ihom (Δ[1] : SSet.{w})).obj X),
    IsColimitDiagram a →
    (∀ i : I, arrowVertexEquiv X (SSet.yonedaEquiv
      (discreteNerveVertex I i ≫ simplicialRightConeDiagram.app _ ≫ a)) ∈ S) →
    arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ a)) ∈ S

/-- Let `s` be a pushout square in `Fun(Δ¹, X)` with three corners in `S`, such that the two edges
out of the initial corner are pullback squares in `X`. Then the two edges into the last corner are
pullback squares in `X`, and the last corner is in `S`. -/
@[expose] def IsCartesianPushoutStableArrowClass (S : Set ((Δ[1] : SSet.{w}) ⟶ X)) : Prop :=
  ∀ s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{w})).obj X, IsPushoutSquare s →
    IsCartesianEdge (arrowEndpoint X 1) (arrowSquareHorizontal 0 ≫ s) →
    IsCartesianEdge (arrowEndpoint X 1) (arrowSquareVertical 0 ≫ s) →
    arrowVertexEquiv X
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal 0 ≫ s)) ∈ S →
    arrowVertexEquiv X
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal 0 ≫ s)) ∈ S →
    arrowVertexEquiv X
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 0 ≫ s)) ∈ S →
    IsCartesianEdge (arrowEndpoint X 1) (arrowSquareVertical 1 ≫ s) ∧
      IsCartesianEdge (arrowEndpoint X 1) (arrowSquareHorizontal 1 ≫ s) ∧
      arrowVertexEquiv X
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 1 ≫ s)) ∈ S

/-- A class of morphisms is **local** (HTT Definition 6.1.3.8) if it is stable under pullbacks and
satisfies condition (3) of HTT Lemma 6.1.3.7: it is stable under `w'`-small coproducts and under
pushouts along pullback squares. -/
@[expose] def IsLocalMorphismClass.{w'} (S : Set ((Δ[1] : SSet.{w}) ⟶ X)) : Prop :=
  IsPullbackStableArrowClass S ∧ IsCoproductStableArrowClass.{w, w'} S ∧
    IsCartesianPushoutStableArrowClass S

/-- Condition (3) of HTT Lemma 6.1.3.5 for every `w'`-small `K`. Let `α` be a transformation of
colimit cones on `K` whose restriction to `K` is Cartesian and has components in `S`. Then `α` is
Cartesian and its component at the cone point is in `S`. -/
@[expose] def IsCartesianColimitStableArrowClass.{w'} (S : Set ((Δ[1] : SSet.{w}) ⟶ X)) : Prop :=
  ∀ (K : SSet.{w}) [FunctorToTypes.Small.{w'} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{w})).obj X),
    IsColimitDiagram (α ≫ arrowEndpoint X 0) → IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (∀ x : K _⦋0⦌, arrowVertexEquiv X
      ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) x) ∈ S) →
    IsCartesianTransformation α ∧
      arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α)) ∈ S

/-- Condition (2) of HTT Proposition 6.2.3.14. For a pullback square `F : f' ⟶ f` over an effective
epimorphism, if `f'` is in `S`, then `f` is in `S`. -/
@[expose] def DescendsAlongEffectiveEpimorphisms (S : Set ((Δ[1] : SSet.{w}) ⟶ X)) : Prop :=
  ∀ F : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X,
    IsLimitDiagram (arrowCoherentSquare F) →
    IsEffectiveEpimorphism (SSet.Edge.mk' (SSet.yonedaEquiv (F ≫ arrowEndpoint X 1))) →
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈ S →
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ∈ S

end Definitions

namespace LocalMorphismClasses

open CartesianEdgeColimits SmallColimitDescent

/-! ### Full subcategories stable under pushouts and coproducts -/

/-- Let `C` have `κ`-small colimits. A full subcategory of `C` that is stable under pushouts and
`κ`-small coproducts is stable under all `κ`-small colimits. -/
theorem stableUnderColimitsOfShape_of_pushouts_coproducts {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (P : ObjectProperty C.HomotopyCategory)
    (hPush : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u}))
    (hCoprod : ∀ I : Type u, HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I)))
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ) : StableUnderColimitsOfShape P K := by
  let := hC.quasicategory
  rcases le_or_gt κ Cardinal.aleph0 with hκ | hκ
  · let : K.Finite := ⟨(hasCardinalLT_aleph0_iff K.N).1 (hK.of_le hκ)⟩
    obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
    exact finite_dimensional_stability P hC hPush hCoprod hK d
  · exact stability_large_cardinal P hC hκ hPush hCoprod hK

/-- Stability under colimits of shape `B`, in terms of colimit cones. -/
theorem stableUnderColimitsOfShape_iff_cones {C B : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory) :
    StableUnderColimitsOfShape P B ↔
      ∀ c : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C, IsColimitDiagram c →
        (∀ x : B _⦋0⦌, P (HomotopyCategory.mk ((simplicialJoinInl B Δ[0] ≫ c).app (op ⦋0⦌) x))) →
        P (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr B Δ[0] ≫ c))) := by
  constructor
  · intro h c hc hP
    let d := (simplicialUndercategoryVertexEquiv (simplicialJoinInl B Δ[0] ≫ c)).symm ⟨c, rfl⟩
    have hd := h (simplicialJoinInl B Δ[0] ≫ c) (range_le_fullSubcategory_of_vertices P _ hP) d
      ((isInfinityColimit_iff_isColimitDiagram _ d).2 (by rwa [Equiv.apply_symm_apply]))
    have he : SSet.yonedaEquiv (simplicialJoinInr B Δ[0] ≫ c) = Apex _ d := by
      rw [← vertex_apex, Equiv.apply_symm_apply]
      rfl
    rw [he]
    exact hd
  · intro h p hp d hd
    have hb := (simplicialUndercategoryVertexEquiv p d).property
    have := h (simplicialUndercategoryVertexEquiv p d).val
      ((isInfinityColimit_iff_isColimitDiagram p d).1 hd) fun x ↦ by
        rw [show simplicialJoinInl B Δ[0] ≫ (simplicialUndercategoryVertexEquiv p d).val = p
          from hb]
        exact (mem_fullSubcategory_obj_zero P _).1 (hp _ ⟨x, rfl⟩)
    exact (congrArg (fun y ↦ P (HomotopyCategory.mk y)) (vertex_apex p d)).mp this

/-! ### Shapes -/

private theorem small_simplicialSet_discrete (I : Type w) [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve (Discrete I)) := fun d ↦ by
  change Small.{u} (ComposableArrows (Discrete I) d.unop.len)
  refine small_of_injective (β := Fin (d.unop.len + 1) → I)
    (f := fun F i ↦ (F.obj i).as) fun F G h ↦ ?_
  exact CategoryTheory.Functor.ext
    (fun i ↦ Discrete.ext (congrFun h i)) fun _ _ _ ↦ Subsingleton.elim _ _

private theorem exists_eq_discreteNerveVertex {I : Type w} (x : nerve (Discrete I) _⦋0⦌) :
    ∃ i, x = SSet.yonedaEquiv (discreteNerveVertex I i) := by
  let F : ComposableArrows (Discrete I) 0 := x
  have h : SSet.yonedaEquiv (discreteNerveVertex I (F.obj 0).as) =
      ((Functor.const _).obj ⟨(F.obj 0).as⟩ : ComposableArrows (Discrete I) 0) :=
    Equiv.apply_symm_apply _ _
  have hF : F = (Functor.const _).obj ⟨(F.obj 0).as⟩ := ComposableArrows.ext₀ rfl
  exact ⟨(F.obj 0).as, hF.trans h.symm⟩

private theorem small_simplexCategoryNerve_op :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{w}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{w} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{w} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
      ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun := fun F ↦ F ⋙ AsSmall.down
      invFun := fun G ↦ G ⋙ AsSmall.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact small_of_injective e.injective

/-- The base of a square in `Fun(Δ¹, X)` with Cartesian edges out of the initial corner. -/
private theorem isCartesianTransformation_hornBase {X : SSet.{w}} [X.Quasicategory]
    (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{w})).obj X)
    (hh : IsCartesianEdge (arrowEndpoint X 1) (arrowSquareHorizontal 0 ≫ s))
    (hv : IsCartesianEdge (arrowEndpoint X 1) (arrowSquareVertical 0 ≫ s)) :
    IsCartesianTransformation
      (simplicialRightConeDiagram.app Λ[2, 0] ≫ horn20RightConeIsoSquare.hom ≫ s) := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  refine (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ ?_
  rcases horn_edge_cases e with ⟨x, rfl⟩ | rfl | rfl
  · rw [SSet.const_comp]
    exact isCartesianEdge_const _
  · rw [← base_horizontal, Category.assoc, Category.assoc] at hh
    exact hh
  · rw [← base_vertical, Category.assoc, Category.assoc] at hv
    exact hv

/-! ### The corners of a pushout square -/

section Corners

variable {O : SSet.{w}} (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ O)

private theorem corner_upperLeft :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ arrowSquareHorizontal 0 ≫ s) =
      (simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌)
        (hornVertex 0) := by
  rw [← base_horizontal, hornVertex, ← SSet.yonedaEquiv_comp]
  simp only [Category.assoc]

private theorem corner_upperRight :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareHorizontal 0 ≫ s) =
      (simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌)
        (hornVertex 1) := by
  rw [← base_horizontal, hornVertex, ← SSet.yonedaEquiv_comp]
  simp only [Category.assoc]

private theorem corner_lowerLeft :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 0 ≫ s) =
      (simplicialJoinInl _ Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌)
        (hornVertex 2) := by
  rw [← base_vertical, hornVertex, ← SSet.yonedaEquiv_comp]
  simp only [Category.assoc]

private theorem corner_lowerRight :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowSquareVertical 1 ≫ s) =
      SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫
        horn20RightConeIsoSquare.hom ≫ s) := by
  rw [← coneLeg_one, Category.assoc, ← Category.assoc, mixedEdge_target, Category.assoc,
    SSet.const_comp, SSet.yonedaEquiv_const, app_point]

end Corners

/-! ### From local classes to small colimits -/

section Topos

variable {X : SSet.{max (u + 1) v}} {S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)}

/-- A local class in an ∞-topos is stable under all small colimits of Cartesian transformations. -/
theorem isCartesianColimitStable_of_isLocal (hX : IsInfinityTopos.{u, v} X)
    (hS : IsLocalMorphismClass.{max (u + 1) v, u} S) :
    IsCartesianColimitStableArrowClass.{max (u + 1) v, u} S := by
  intro K _ α h₀ h₁ hK hKS
  let : X.Quasicategory := hX.quasicategory_ambient
  let p := arrowEndpoint X 1
  let : InnerFibration p := arrowTarget_innerFibration
  have hColim : PresheafAmbient.AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  have hU := hX.hasSmallUniversalColimits_anyUniverse
  have hPush := hX.hasCartesianArrowPushouts
  have hα : IsColimitDiagram α := (isColimitDiagram_arrow_iff (fun d ↦ hColim d) α).2 ⟨h₀, h₁⟩
  have hcart := (hX.isColimitDiagram_iff_isCartesianTransformation h₁ hK).1 h₀
  refine ⟨hcart, ?_⟩
  let E := cartesianEdgeSubcomplex p
  let : (E : SSet.{max (u + 1) v}).Quasicategory := quasicategory_cartesianEdges (hU K).1
  let : Small.{u} K.N := small_nonDegenerate
  obtain ⟨κ, hκ, hKκ⟩ := HasCardinalLT.exists_regular_cardinal.{u} K.N
  have hO := isKappaClosed_arrow hColim hκ
  have hD (B : SSet.{max (u + 1) v}) (hB : HasCardinalLT B.N κ) := detects hColim hU B hB
  have hH := hasCartesianColimitLegs_horn hPush
  have hE : IsKappaClosed (E : SSet.{max (u + 1) v}) κ := isKappaClosed_cartesianEdges hO hD hH
  let P : ObjectProperty (E : SSet.{max (u + 1) v}).HomotopyCategory :=
    fun x ↦ arrowVertexEquiv X (HomotopyCategory.objEquiv x).val ∈ S
  have hPushP : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{max (u + 1) v}) := by
    refine (stableUnderColimitsOfShape_iff_cones P).2 fun c hc hcS ↦ ?_
    have hcι := isColimitDiagram_comp_cartesianEdges_ι hO hD hH
      (hasCardinalLT_of_finite _ κ hκ.aleph0_le) c hc
    let s := horn20RightConeIsoSquare.inv ≫ c ≫ E.ι
    have hs : horn20RightConeIsoSquare.hom ≫ s = c ≫ E.ι := Iso.hom_inv_id_assoc _ _
    have hedge (e : (Δ[1] : SSet.{max (u + 1) v}) ⟶ Δ[1] ⊗ Δ[1]) : IsCartesianEdge p (e ≫ s) := by
      have := edgesCartesian_comp_ι (horn20RightConeIsoSquare.inv ≫ c) e
      simpa only [Category.assoc] using this
    have hv (i : Fin 3) : arrowVertexEquiv X ((simplicialJoinInl _ Δ[0] ≫
        horn20RightConeIsoSquare.hom ≫ s).app (op ⦋0⦌) (hornVertex i)) ∈ S := by
      rw [hs]
      exact hcS (hornVertex i)
    have h := (hS.2.2 s (by rwa [IsPushoutSquare, hs]) (hedge _) (hedge _)
      (corner_upperLeft s ▸ hv 0) (corner_upperRight s ▸ hv 1) (corner_lowerLeft s ▸ hv 2)).2.2
    rw [corner_lowerRight, hs] at h
    exact h
  have hCoprodP (I : Type (max (u + 1) v)) (hI : HasCardinalLT I κ) :
      StableUnderColimitsOfShape P (nerve (Discrete I)) := by
    refine (stableUnderColimitsOfShape_iff_cones P).2 fun c hc hcS ↦ ?_
    have hcι := isColimitDiagram_comp_cartesianEdges_ι hO hD hH
      (hasCardinalLT_discreteNerve_nonDegenerate hI) c hc
    have : Small.{u} I := hI.small
    exact hS.2.1 I (c ≫ E.ι) hcι fun i ↦ hcS (SSet.yonedaEquiv (discreteNerveVertex I i))
  let α' : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶ (E : SSet.{max (u + 1) v}) :=
    Subcomplex.lift α ((range_le_cartesianEdgeSubcomplex_iff _).2
      ((isCartesianTransformation_iff_cartesianEdges α).1 hcart))
  have hα' : α' ≫ E.ι = α := Subcomplex.lift_ι _ _
  exact (stableUnderColimitsOfShape_iff_cones P).1
    (stableUnderColimitsOfShape_of_pushouts_coproducts hE P hPushP hCoprodP hKκ) α'
    (isColimitDiagram_of_comp_ι (hD K hKκ) α' (hα'.symm ▸ hα)) hKS

/-- Stability under small colimits of Cartesian transformations contains condition (3) of HTT
Lemma 6.1.3.7. -/
theorem isLocal_of_isCartesianColimitStable [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X) (hpb : IsPullbackStableArrowClass S)
    (hS : IsCartesianColimitStableArrowClass.{max (u + 1) v, u} S) :
    IsLocalMorphismClass.{max (u + 1) v, u} S := by
  let p := arrowEndpoint X 1
  let : InnerFibration p := arrowTarget_innerFibration
  refine ⟨hpb, fun I _ a ha haS ↦ ?_, fun s hs hh hv h₀ h₁ h₂ ↦ ?_⟩
  · have := small_simplicialSet_discrete I
    have ha' := (isColimitDiagram_arrow_iff (fun d ↦ hColim d) a).1 ha
    refine (hS _ a ha'.1 ha'.2 (isCartesianTransformation_discrete _) fun x ↦ ?_).2
    obtain ⟨i, rfl⟩ := exists_eq_discreteNerveVertex x
    rw [← SSet.yonedaEquiv_comp]
    exact haS i
  · have := small_horn.{u, max (u + 1) v}
    let c := horn20RightConeIsoSquare.hom ≫ s
    have hc := (isColimitDiagram_arrow_iff (fun d ↦ hColim d) c).1 hs
    have hb : IsCartesianTransformation (simplicialRightConeDiagram.app Λ[2, 0] ≫ c) :=
      isCartesianTransformation_hornBase s hh hv
    have h := hS _ c hc.1 hc.2 hb fun x ↦ by
      obtain ⟨i, rfl⟩ := horn_vertex_cases x
      fin_cases i
      · exact corner_upperLeft s ▸ h₀
      · exact corner_upperRight s ▸ h₁
      · exact corner_lowerLeft s ▸ h₂
    have hα := (isCartesianTransformation_iff_cartesianEdges c).1 h.1
    refine ⟨?_, ?_, ?_⟩
    · have h' := hα (coneLeg (hornVertex 1))
      rwa [← Category.assoc, coneLeg_one] at h'
    · have h' := hα (coneLeg (hornVertex 2))
      rwa [← Category.assoc, coneLeg_two] at h'
    · rw [corner_lowerRight]
      exact h.2

end Topos

/-! ### Descent along effective epimorphisms -/

private theorem homMk_comp_of_faces {C : SSet.{w}} [C.Quasicategory]
    (τ : (Δ[2] : SSet.{w}) ⟶ C) {x y z : C _⦋0⦌} (e₂ : C.Edge x y) (e₀ : C.Edge y z)
    (e₁ : C.Edge x z) (h₂ : e₂.edge = SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))
    (h₀ : e₀.edge = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ))
    (h₁ : e₁.edge = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ)) :
    HomotopyCategory.homMk e₂ ≫ HomotopyCategory.homMk e₀ = HomotopyCategory.homMk e₁ :=
  HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv τ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]))

/-- The map from the vertices of a simplicial set, as a discrete simplicial set. -/
private def verticesMap (K : SSet.{w}) : nerve (Discrete (K _⦋0⦌)) ⟶ K := discreteDiagram id

private theorem verticesMap_app (K : SSet.{w}) (x : K _⦋0⦌) :
    (verticesMap K).app (op ⦋0⦌) (SSet.yonedaEquiv (discreteNerveVertex _ x)) = x := by
  rw [← SSet.yonedaEquiv_comp, verticesMap, discreteNerveVertex_comp_discreteDiagram,
    Equiv.apply_symm_apply]
  rfl

private theorem inr_intervalCone (K : SSet.{w}) (i : Fin 2) :
    simplicialJoinInr K Δ[0] ≫ intervalCone K i =
      stdSimplex.δ i.rev ≫ simplicialJoinInr K Δ[1] :=
  simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ i.rev)

/-- Let `p` be a colimit cone, let `a` be a coproduct cone on its values at the vertices, and let
`β` be a map from `a` to the restriction of `p`. The edge of cone points is an effective
epimorphism. This is HTT Lemma 6.2.3.13. -/
private theorem isEffectiveEpimorphism_of_verticesInterval {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) {K : SSet.{max (u + 1) v}} [FunctorToTypes.Small.{u} K]
    {q : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶ X} (hq : IsColimitDiagram q)
    (β : simplicialJoin (nerve (Discrete (K _⦋0⦌))) (Δ[1] : SSet.{max (u + 1) v}) ⟶ X)
    (hβ : intervalCone _ 1 ≫ β = simplicialJoinBifunctor.map
      (verticesMap K ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ q) :
    IsEffectiveEpimorphism (SSet.Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr _ Δ[1] ≫ β))) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have := small_simplexCategoryNerve_op.{u, max (u + 1) v}
  have hU := hX.hasSmallUniversalColimits_anyUniverse
  have hC (B : SSet.{max (u + 1) v}) [FunctorToTypes.Small.{u} B] (d : B ⟶ X) :=
    exists_isInfinityColimit (fun d : B ⟶ X ↦ hX.admitsSmallColimits d) d
  have hr : simplicialJoinInr K Δ[0] ≫ q =
      stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr _ Δ[1] ≫ β := by
    have h := congrArg (simplicialJoinInr _ Δ[0] ≫ ·) hβ
    simp only [← Category.assoc] at h
    rw [inr_intervalCone, simplicialJoinInr_naturality, Category.id_comp, Category.assoc] at h
    exact h.symm
  let F := simplicialJoinInr _ Δ[1] ≫ β
  let φ : Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F))
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q)) :=
    Edge.mk (SSet.yonedaEquiv F) (stdSimplex.yonedaEquiv_δ_comp _ _).symm
      (by rw [hr, ← stdSimplex.yonedaEquiv_δ_comp])
  have h : IsEffectiveEpimorphism φ := by
    refine isEffectiveEpimorphism_of_forall_joinConeLeg_factors (hU _) (hC _) (hU K) (hC K) hq
      fun x ↦ ?_
    let x' := SSet.yonedaEquiv (discreteNerveVertex _ x)
    let τ := rightTriangle x' (𝟙 (Δ[1] : SSet.{max (u + 1) v})) ≫ β
    have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = F := by
      rw [← Category.assoc, rightTriangle_zero, Category.id_comp]
    have hτ (i : Fin 2) : stdSimplex.δ i.rev.succ ≫ τ = coneLeg x' ≫ intervalCone _ i ≫ β := by
      rw [← Category.assoc, rightTriangle_succ, Category.comp_id, ← interval_leg, Category.assoc]
    have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = coneLeg x ≫ q := by
      refine (hτ 1).trans ?_
      rw [hβ, ← Category.assoc, mixedEdge_map, verticesMap_app]
      rfl
    have hleg : (joinConeLeg q x).edge = SSet.yonedaEquiv (coneLeg x ≫ q) := by
      rw [joinConeLeg_edge, joinConeLegMap,
        show 𝟙 (Δ[0] : SSet.{max (u + 1) v}) = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
          stdSimplex.isTerminalObj₀.hom_ext _ _]
      rfl
    let i : Edge ((simplicialJoinInl K Δ[0] ≫ q).app _ x)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) :=
      Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ)) ?_ ?_
    · exact ⟨HomotopyCategory.homMk i, homMk_comp_of_faces τ i φ _ rfl
        (congrArg SSet.yonedaEquiv hτ₀).symm (hleg.trans (congrArg SSet.yonedaEquiv hτ₁).symm)⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg (fun f ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) (hτ 0)).trans ?_
      rw [← Category.assoc, mixedEdge_source, Category.assoc, interval_base,
        ← interval_base β 1, hβ, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinInl_naturality, SSet.const_comp,
        SSet.yonedaEquiv_const, Category.assoc, NatTrans.comp_app]
      exact congrArg ((simplicialJoinInl K Δ[0] ≫ q).app (op ⦋0⦌)) (verticesMap_app K x)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← hτ₀, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ τ))
        (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _))
  exact h

section Descent

variable {X : SSet.{max (u + 1) v}} {S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)}

/-- In an ∞-topos, a class that is stable under coproducts and descends along effective
epimorphisms is stable under all small colimits of Cartesian transformations. -/
theorem isCartesianColimitStable_of_descends (hX : IsInfinityTopos.{u, v} X)
    (hcop : IsCoproductStableArrowClass.{max (u + 1) v, u} S)
    (hS : DescendsAlongEffectiveEpimorphisms S) :
    IsCartesianColimitStableArrowClass.{max (u + 1) v, u} S := by
  intro K _ α h₀ h₁ hK hKS
  let : X.Quasicategory := hX.quasicategory_ambient
  let p := arrowEndpoint X 1
  let : InnerFibration p := arrowTarget_innerFibration
  have hU := hX.hasSmallUniversalColimits_anyUniverse
  have hcart := (hX.isColimitDiagram_iff_isCartesianTransformation h₁ hK).1 h₀
  refine ⟨hcart, ?_⟩
  let α' : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶ _ := α
  let D := nerve (Discrete (K _⦋0⦌))
  have : Small.{u} (K _⦋0⦌) := inferInstance
  have : FunctorToTypes.Small.{u} D := small_simplicialSet_discrete _
  let θ : simplicialJoin D (Δ[0] : SSet.{max (u + 1) v}) ⟶ _ := simplicialJoinBifunctor.map
    (verticesMap K ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ α'
  obtain ⟨a, had, ha⟩ :
      ∃ a : simplicialJoin D (Δ[0] : SSet.{max (u + 1) v}) ⟶ (ihom (Δ[1] : SSet.{_})).obj X,
        simplicialJoinInl D Δ[0] ≫ a = simplicialJoinInl D Δ[0] ≫ θ ∧ IsColimitDiagram a :=
    exists_colimitDiagram_functorSimplicialSet _ fun _ ↦ hX.admitsSmallColimits _
  obtain ⟨β, hβ₀, hβ₁⟩ :
      ∃ β : simplicialJoin D (Δ[1] : SSet.{max (u + 1) v}) ⟶ (ihom (Δ[1] : SSet.{_})).obj X,
        intervalCone D 0 ≫ β = a ∧ intervalCone D 1 ≫ β = θ :=
    exists_joinInterval_of_isColimitDiagram a θ had rfl ha
  let F := simplicialJoinInr D Δ[1] ≫ β
  have hF : IsCartesianEdge p F :=
    detectsCartesianOnLegs_of_universal (hU D) (fun d ↦ hX.admitsSmallColimits d) β
      (hβ₀.symm ▸ ha) (hβ₁.symm ▸ EdgesCartesian.precomp
        ((isCartesianTransformation_iff_cartesianEdges α).1 hcart) _)
  have hF₁ : stdSimplex.δ (1 : Fin 2) ≫ F = simplicialJoinInr D Δ[0] ≫ a := by
    rw [← hβ₀]
    exact (congrArg (· ≫ β) (inr_intervalCone D 0)).symm
  have hF₀ : stdSimplex.δ (0 : Fin 2) ≫ F = simplicialJoinInr K Δ[0] ≫ α' := by
    have : stdSimplex.δ (0 : Fin 2) ≫ F = simplicialJoinInr D Δ[0] ≫ θ := by
      rw [← hβ₁]
      exact (congrArg (· ≫ β) (inr_intervalCone D 1)).symm
    rw [this, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have h := hS F ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF) ?_ ?_
  · exact (congrArg (fun y ↦ arrowVertexEquiv X (SSet.yonedaEquiv y) ∈ S) hF₀).mp h
  · have := isEffectiveEpimorphism_of_verticesInterval (K := K) hX (q := α' ≫ arrowEndpoint X 1) h₁
      (β ≫ arrowEndpoint X 1) (by rw [← Category.assoc, hβ₁, Category.assoc])
    rwa [← Category.assoc] at this
  · refine (congrArg (fun y ↦ arrowVertexEquiv X (SSet.yonedaEquiv y) ∈ S) hF₁).mpr ?_
    refine hcop _ a ha fun x ↦ ?_
    have hx : discreteNerveVertex _ x ≫ simplicialJoinInl D Δ[0] ≫ a =
        (discreteNerveVertex _ x ≫ verticesMap K) ≫ simplicialJoinInl K Δ[0] ≫ α' := by
      rw [had, Category.assoc, ← Category.assoc (simplicialJoinInl D Δ[0]),
        simplicialJoinInl_naturality, Category.assoc]
    have hx' : SSet.yonedaEquiv (discreteNerveVertex _ x ≫ simplicialJoinInl D Δ[0] ≫ a) =
        (simplicialJoinInl K Δ[0] ≫ α').app (op ⦋0⦌) x := by
      rw [hx, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, verticesMap_app]
    exact (congrArg (fun y ↦ arrowVertexEquiv X y ∈ S) hx').mpr (hKS x)

/-- A class that is stable under pullbacks and under small colimits of Cartesian transformations
descends along effective epimorphisms. -/
theorem descends_of_isCartesianColimitStable [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{max (u + 1) v}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{max (u + 1) v}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hpb : IsPullbackStableArrowClass S)
    (hS : IsCartesianColimitStableArrowClass.{max (u + 1) v, u} S) :
    DescendsAlongEffectiveEpimorphisms S := by
  intro F hF hg hFS
  have := small_simplexCategoryNerve_op.{u, max (u + 1) v}
  obtain ⟨V, hV, hres⟩ := hg
  let N := (simplexCategoryNerve.{max (u + 1) v}).op
  let d := augmentedSimplicialObjectConeEquiv X V
  let a : (Δ[0] : SSet.{max (u + 1) v}) ⟶ N := SSet.const (CechTruncation.degreeVertex 0)
  have : Mono a := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hj : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫
      simplicialObjectAugmentationIso.hom =
        (simplicialJoinStdIso 0 0).hom ≫ augmentationEdgeMap := by
    rw [← CechTruncation.joinEdge_degreeVertex_zero_augmentation, Iso.hom_inv_id_assoc]
  let α := (simplicialJoinStdIso 0 0).hom ≫ F
  have hα : IsCartesianTransformation α :=
    ((isCartesianTransformation_edge_iff hU.1 F).2
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF)).precomp _
  have hαd : α ≫ arrowEndpoint X 1 =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{max (u + 1) v})) ≫ d := by
    dsimp only [α, d]
    rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc _ _ V, hj,
      Category.assoc _ augmentationEdgeMap V, augmentationEdgeMap_comp, hV.2, Category.assoc,
      Edge.mk'_edge, Equiv.symm_apply_apply]
  obtain ⟨β, hβ, hβt, hβα⟩ := exists_isCartesianTransformation_extend hU.1 a d hα hαd
  have hβ₁ : IsColimitDiagram (β ≫ arrowEndpoint X 1) := by rw [hβt]; exact hres
  have hβ₀ : IsColimitDiagram (β ≫ arrowEndpoint X 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β hβ hβ₁
  have hinr : simplicialJoinInr (Δ[0] : SSet.{max (u + 1) v}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hinl : simplicialJoinInl (Δ[0] : SSet.{max (u + 1) v}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    rw [← CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have h₀ : simplicialJoinInr N Δ[0] ≫ β = stdSimplex.δ (0 : Fin 2) ≫ F := by
    rw [← hinr, Category.assoc]
    change _ = _ ≫ α
    rw [← hβα, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have h₁ : (SSet.const (CechTruncation.degreeVertex 0) : (Δ[0] : SSet.{max (u + 1) v}) ⟶ N) ≫
      simplicialJoinInl N Δ[0] ≫ β = stdSimplex.δ (1 : Fin 2) ≫ F := by
    rw [← hinl, Category.assoc]
    change _ = _ ≫ α
    rw [← hβα, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
  rw [← h₀]
  refine (hS N β hβ₀ hβ₁ (hβ.precomp _) fun x ↦ ?_).2
  obtain ⟨g⟩ := CechTruncation.nonempty_edge_degreeVertex_zero x
  have hx := hpb (SSet.yonedaEquiv.symm g.edge ≫ simplicialJoinInl N Δ[0] ≫ β)
    (by rw [← Category.assoc]; exact hβ _) (by
      rw [← Category.assoc, SSet.Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, h₁]
      exact hFS)
  rw [← Category.assoc, SSet.Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.const_comp, SSet.yonedaEquiv_const] at hx
  exact hx

end Descent

end LocalMorphismClasses

open LocalMorphismClasses

variable {X : SSet.{max (u + 1) v}} {S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)}

/-- In an ∞-topos, a pullback-stable class is local if and only if it satisfies condition (3) of HTT
Lemma 6.1.3.5 for every small `K`. -/
theorem IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable
    (hX : IsInfinityTopos.{u, v} X) (hpb : IsPullbackStableArrowClass S) :
    IsLocalMorphismClass.{max (u + 1) v, u} S ↔
      IsCartesianColimitStableArrowClass.{max (u + 1) v, u} S :=
  let : X.Quasicategory := hX.quasicategory_ambient
  ⟨isCartesianColimitStable_of_isLocal hX,
    isLocal_of_isCartesianColimitStable hX.admitsSmallColimits hpb⟩

/-- **HTT Proposition 6.2.3.14.** Let `S` be a class of morphisms in an ∞-topos that is stable under
pullbacks and small coproducts. Then `S` is local if and only if a morphism is in `S` whenever its
pullback along some effective epimorphism is in `S`. -/
theorem IsInfinityTopos.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms
    (hX : IsInfinityTopos.{u, v} X) (hpb : IsPullbackStableArrowClass S)
    (hcop : IsCoproductStableArrowClass.{max (u + 1) v, u} S) :
    IsLocalMorphismClass.{max (u + 1) v, u} S ↔ DescendsAlongEffectiveEpimorphisms S := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have := small_simplexCategoryNerve_op.{u, max (u + 1) v}
  rw [hX.isLocalMorphismClass_iff_isCartesianColimitStable hpb]
  exact ⟨descends_of_isCartesianColimitStable (hX.hasSmallUniversalColimits_anyUniverse _)
    (SmallColimitDescent.exists_isInfinityColimit fun d ↦ hX.admitsSmallColimits d) hpb,
    isCartesianColimitStable_of_descends hX hcop⟩

end

end HigherToposTheory
