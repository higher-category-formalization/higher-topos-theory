module

public import HigherToposTheory.Chapter6.CartesianEdgeColimits
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.CartesianEdgeColimits

/-!
# Descent for small colimits in an ∞-topos

This module proves clause (4) of
[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(April 9, 2017, printed p. 548) for every ∞-topos, and the equivalence (1) ⇔ (4) of that theorem.

Let `α : p ⟶ q` be a transformation of cones `K^▷ ⟶ X` over a small simplicial set `K`, such
that `q` is a colimit cone and `α|K` is Cartesian.

* `IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation`: in an ∞-topos, `p` is a
  colimit cone if and only if `α` is Cartesian.
* `SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent`: for a quasicategory `X`
  with pullbacks and small colimits, this property for all `K` and `α` is equivalent to clause (1),
  that is, small colimits are universal and Cartesian transformations are stable under pushouts.
  The descent property is `HasColimitDescent`
  (`universal_and_cartesianArrowPushouts_iff_hasColimitDescent`), and the universality half is
  `HasColimitDescent.hasSmallUniversalColimits`.
* `IsInfinityTopos.isLimitDiagram_colimitLeg`: `p(x) ≃ colim p ×_{colim q} q(x)`.
* `IsInfinityTopos.isLimitDiagram_coproductLeg`: `p(a) ≃ (∐ p) ×_{∐ q} q(a)` for an arbitrary small
  family of arrows `p(a) ⟶ q(a)`.
* `IsInfinityTopos.exists_isColimitDiagram_pullback`: the pullback of a colimit cone along a map
  into its cone point is a colimit cone.
* `IsInfinityTopos.smallColimits_cartesianTransformations`: the subcategory of `Fun(Δ¹, X)` with
  the Cartesian transformations as morphisms has small colimits, and the inclusion preserves them.

The printed proof goes through clauses (2) and (3), which concern local classes of morphisms and
the classifying functor of `Fun(Δ¹, X) ⟶ X`. The proof here is direct. Universality of colimits
shows that a map out of a colimit in `Fun(Δ¹, X)` is Cartesian if its composites with the legs are
(`detectsCartesianOnLegs_of_universal`), and
`HigherToposTheory.Chapter6.CartesianEdgeColimits` reduces all small colimits to pushouts.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

namespace SmallColimitDescent

open CartesianEdgeColimits

/-! ### Colimits in the arrow quasicategory -/

section Arrow

variable {K X : SSet.{v}} [X.Quasicategory]

private theorem isColimitDiagram_arrow_iff
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj X) :
    IsColimitDiagram α ↔ IsColimitDiagram (α ≫ arrowEndpoint X 0) ∧
      IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
  refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{v})) α
    fun _ ↦ hColim _).trans ?_
  constructor
  · exact fun h ↦ ⟨h (stdSimplex.obj₀Equiv.symm 0), h (stdSimplex.obj₀Equiv.symm 1)⟩
  · rintro ⟨h₀, h₁⟩ s
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact h₀
    · exact h₁

omit [X.Quasicategory] in
private theorem exists_isInfinityColimit
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) (d : K ⟶ X) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨c, hd, hc⟩ := hColim d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hd⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- In a quasicategory with universal colimits of shape `K`, a square out of a colimit of arrows
is a pullback as soon as its composites with the legs are. -/
theorem detectsCartesianOnLegs_of_universal (hU : HasUniversalColimitsOfShape K X)
    (hColim : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c) :
    DetectsCartesianOnLegs (arrowEndpoint X 1) K := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{v})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro β h₀ h₁
  obtain ⟨θ, hθ₁, hθ, hθC⟩ := exists_cartesianTransformation_joinInterval hU.1
    (intervalCone K 1 ≫ β) ((isCartesianTransformation_iff_cartesianEdges _).2 h₁)
    (β ≫ arrowEndpoint X 1) (Category.assoc _ _ _).symm
  have ht : (intervalCone K 0 ≫ θ) ≫ arrowEndpoint X 1 =
      (intervalCone K 0 ≫ β) ≫ arrowEndpoint X 1 := by
    rw [Category.assoc, hθ, Category.assoc]
  have ht' := ((isColimitDiagram_arrow_iff hColim _).1 h₀).2
  have hθ₀ : IsColimitDiagram (intervalCone K 0 ≫ θ) := by
    refine (isColimitDiagram_arrow_iff hColim _).2 ⟨?_, ht.symm ▸ ht'⟩
    exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1
      (exists_isInfinityColimit hColim)).1 hU _
      (hθC.precomp (intervalCone K 0)) (ht.symm ▸ ht')
  obtain ⟨φ, σ, hφ₀, hφ₁, h₂, h₀', h₁'⟩ := exists_apexTriangle β θ hθ₁.symm h₀
  have hi := apexEquivalence_of_colimitCones φ (hφ₀.symm ▸ h₀) (hφ₁.symm ▸ hθ₀)
  have hInr : IsCartesianEdge (arrowEndpoint X 1) (simplicialJoinInr K Δ[1] ≫ φ) :=
    (isCartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct _ _
        ((isIso_homMk_iff_nonempty_invStruct _).1 hi))
  rw [← h₁']
  exact isCartesianEdge_long (h₂.symm ▸ hInr)
    (h₀'.symm ▸ (isCartesianTransformation_iff_cartesianEdges θ).1 hθC _)

end Arrow

/-! ### Pushouts -/

private theorem nerve_edge_ext {P : Type w} [PartialOrder P] {e e' : (Δ[1] : SSet.{w}) ⟶ nerve P}
    (h : ∀ i : Fin 2, stdSimplex.δ i ≫ e = stdSimplex.δ i ≫ e') : e = e' := by
  apply SSet.yonedaEquiv.injective
  have hi (i : Fin 2) : (nerve P).δ i (SSet.yonedaEquiv e) =
      (nerve P).δ i (SSet.yonedaEquiv e') := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h]
  refine CategoryTheory.Functor.ext (fun j ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  fin_cases j
  · exact congrArg (fun F : ComposableArrows P 0 ↦ F.obj 0) (hi 1)
  · exact congrArg (fun F : ComposableArrows P 0 ↦ F.obj 0) (hi 0)

private def hornVertex (i : Fin 3) : (Λ[2, 0] : SSet.{w}) _⦋0⦌ :=
  match i with
  | 0 => SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁)
  | 1 => SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁)
  | 2 => SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂)

private theorem coneLeg_square {x : (Λ[2, 0] : SSet.{w}) _⦋0⦌}
    {e : (Δ[1] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[1]}
    (h₁ : SSet.const x ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
      squareIsoNerve.hom = stdSimplex.δ (1 : Fin 2) ≫ e ≫ squareIsoNerve.hom)
    (h₀ : (stdSimplex.δ (0 : Fin 2) ≫ e ≫ squareIsoNerve.hom :
      (Δ[0] : SSet.{w}) ⟶ _) = SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{w}))) :
    coneLeg x ≫ horn20RightConeIsoSquare.hom = e := by
  rw [← cancel_mono squareIsoNerve.hom]
  refine nerve_edge_ext fun i ↦ ?_
  fin_cases i
  · refine Eq.trans ?_ h₀.symm
    change stdSimplex.δ (0 : Fin 2) ≫ (coneLeg x ≫ _) ≫ _ = _
    rw [Category.assoc, ← Category.assoc, mixedEdge_target, Category.assoc,
      horn20RightConeIsoSquare_hom_inr]
    exact SSet.comp_const _ _
  · refine Eq.trans ?_ h₁
    change stdSimplex.δ (1 : Fin 2) ≫ (coneLeg x ≫ _) ≫ _ = _
    rw [Category.assoc, ← Category.assoc, mixedEdge_source, Category.assoc]

private theorem coneLeg_one :
    coneLeg (hornVertex.{w} 1) ≫ horn20RightConeIsoSquare.hom = arrowSquareVertical 1 := by
  apply coneLeg_square
  · rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  · apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl

private theorem coneLeg_two :
    coneLeg (hornVertex.{w} 2) ≫ horn20RightConeIsoSquare.hom = arrowSquareHorizontal 1 := by
  apply coneLeg_square
  · rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  · apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl

private theorem base_horizontal : horn₂₀.ι₀₁.{w} ≫ simplicialJoinInl _ Δ[0] ≫
    horn20RightConeIsoSquare.hom = arrowSquareHorizontal 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁ <;> rfl

private theorem base_vertical : horn₂₀.ι₀₂.{w} ≫ simplicialJoinInl _ Δ[0] ≫
    horn20RightConeIsoSquare.hom = arrowSquareVertical 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₁ <;> rfl

private theorem horn_vertex_cases (x : (Λ[2, 0] : SSet.{w}) _⦋0⦌) : ∃ i, x = hornVertex i := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective x.val
  refine ⟨i, Subtype.ext (hi.symm.trans ?_)⟩
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases i <;> rfl

private theorem horn_edge_ne_face (e : (Δ[1] : SSet.{w}) ⟶ Λ[2, 0]) :
    e ≫ Λ[2, 0].ι ≠ stdSimplex.δ 0 := by
  intro h
  have hmem : SSet.yonedaEquiv (e ≫ Λ[2, 0].ι) ∈ Λ[2, 0].obj (op ⦋1⦌) := by
    rw [SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv e).2
  rw [h, show stdSimplex.δ 0 = stdSimplex.map (SimplexCategory.δ 0) from rfl,
    SSet.yonedaEquiv_map] at hmem
  exact (SSet.objEquiv_symm_δ_notMem_horn_iff 0 0).2 rfl hmem

/-- The edges of `Λ²₀` are its two legs and the degenerate edges. -/
private theorem horn_edge_cases (e : (Δ[1] : SSet.{w}) ⟶ Λ[2, 0]) :
    (∃ x, e = SSet.const x) ∨ e = horn₂₀.ι₀₁ ∨ e = horn₂₀.ι₀₂ := by
  have hι {a b : (Δ[1] : SSet.{w}) ⟶ Λ[2, 0]} (h : a ≫ Λ[2, 0].ι = b ≫ Λ[2, 0].ι) : a = b :=
    (cancel_mono Λ[2, 0].ι).1 h
  rcases stdSimplex_two_edge_cases (e ≫ Λ[2, 0].ι) with h | h | h | h
  · refine Or.inl ⟨SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e), hι ?_⟩
    rw [stdSimplex_edge_eq_of_apply_eq _ h, ← Category.assoc (stdSimplex.δ 0), comp_eq_const,
      SSet.comp_const, SSet.const_comp, SSet.yonedaEquiv_comp]
  · exact (horn_edge_ne_face e h).elim
  · exact Or.inr (Or.inr (hι (h.trans (horn.ι_ι _ _ _).symm)))
  · exact Or.inr (Or.inl (hι (h.trans (horn.ι_ι _ _ _).symm)))

/-- Clause (1) of HTT Theorem 6.1.3.9 for pushout squares, in terms of cones over `Λ²₀`. -/
theorem hasCartesianColimitLegs_horn {X : SSet.{w}} [X.Quasicategory]
    (hX : HasCartesianArrowPushouts X) :
    HasCartesianColimitLegs (arrowEndpoint X 1) (Λ[2, 0] : SSet.{w}) := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  intro c hc hb
  let s := horn20RightConeIsoSquare.inv ≫ c
  have hs : horn20RightConeIsoSquare.hom ≫ s = c := Iso.hom_inv_id_assoc _ _
  have hh : horn₂₀.ι₀₁.{w} ≫ simplicialJoinInl _ Δ[0] ≫ c = arrowSquareHorizontal 0 ≫ s := by
    rw [← base_horizontal, Category.assoc, Category.assoc, hs]
  have hv : horn₂₀.ι₀₂.{w} ≫ simplicialJoinInl _ Δ[0] ≫ c = arrowSquareVertical 0 ≫ s := by
    rw [← base_vertical, Category.assoc, Category.assoc, hs]
  obtain ⟨h₂, h₁⟩ := hX s (by rwa [IsPushoutSquare, hs]) (hh ▸ hb _) (hv ▸ hb _)
  have h₁' : IsCartesianEdge (arrowEndpoint X 1) (coneLeg (hornVertex 1) ≫ c) := by
    rw [← hs, ← Category.assoc, coneLeg_one]
    exact h₁
  have h₂' : IsCartesianEdge (arrowEndpoint X 1) (coneLeg (hornVertex 2) ≫ c) := by
    rw [← hs, ← Category.assoc, coneLeg_two]
    exact h₂
  refine edgesCartesian_cone hb fun x ↦ ?_
  obtain ⟨i, rfl⟩ := horn_vertex_cases x
  fin_cases i
  · exact isCartesianEdge_leg_of_edge c horn₂₀.ι₀₁ rfl rfl (hb _) h₁'
  · exact h₁'
  · exact h₂'

/-! ### Small colimits -/

private theorem small_horn : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{w}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 0] : (Δ[2] : SSet.{w}).Subcomplex).ι).app (op d)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{w}).obj (op d)) := inferInstance
  let : Finite ((Λ[2, 0] : SSet.{w}).obj (op d)) := Finite.of_injective _ h
  infer_instance

private theorem small_nonDegenerate {K : SSet.{w}} [FunctorToTypes.Small.{u} K] :
    Small.{u} K.N :=
  small_of_injective (β := Σ n : ℕ, K _⦋n⦌) (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
    refine (SSet.N.ext_iff x y).2 ?_
    exact congrArg (fun z : Σ n : ℕ, K _⦋n⦌ ↦ SSet.S.mk z.2) h

section Descent

variable {X : SSet.{w}} [X.Quasicategory]

private theorem isKappaClosed_arrow (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed ((ihom (Δ[1] : SSet.{w})).obj X) κ where
  quasicategory := functorSimplicialSet_quasicategory _ _
  isRegular := hκ
  exists_colimit hK d := by
    have := small_simplicialSet_of_hasCardinalLT hK
    obtain ⟨c, hd, hc⟩ := exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hColim _
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hd⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]

private theorem detects (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hU : HasSmallUniversalColimits.{w, u} X) {κ : Cardinal.{u}} (K : SSet.{w})
    (hK : HasCardinalLT K.N κ) : DetectsCartesianOnLegs (arrowEndpoint X 1) K := by
  have := small_simplicialSet_of_hasCardinalLT hK
  exact detectsCartesianOnLegs_of_universal (hU K) fun d ↦ hColim d

private theorem quasicategory_cartesianEdges (hp : IsCartesianFibration (arrowEndpoint X 1)) :
    (cartesianEdgeSubcomplex (arrowEndpoint X 1)).toSSet.Quasicategory :=
  let : InnerFibration ((cartesianEdgeSubcomplex (arrowEndpoint X 1)).ι ≫ arrowEndpoint X 1) :=
    hp.innerFibration_cartesianEdgeSubcomplex
  quasicategory_of_innerFibration
    ((cartesianEdgeSubcomplex (arrowEndpoint X 1)).ι ≫ arrowEndpoint X 1)

/-- Every transformation of diagrams indexed by a discrete set is Cartesian. -/
theorem isCartesianTransformation_discrete {A : Type w}
    (α : nerve (Discrete A) ⟶ (ihom (Δ[1] : SSet.{w})).obj X) : IsCartesianTransformation α := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  refine (isCartesianTransformation_iff_cartesianEdges α).2 fun e ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, e = SSet.const x := by
    let F : ComposableArrows (Discrete A) 1 := SSet.yonedaEquiv e
    let x : nerve (Discrete A) _⦋0⦌ := ComposableArrows.mk₀ (F.obj 0)
    refine ⟨x, SSet.yonedaEquiv.injective ?_⟩
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    fin_cases j
    · rfl
    · exact (Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE (Fin.zero_le 1))))).symm
  rw [SSet.const_comp]
  exact isCartesianEdge_const _

/-- Under the hypotheses of `isColimitDiagram_iff_isCartesianTransformation`, the subcategory of
`Fun(Δ¹, X)` with all objects and the Cartesian transformations as morphisms has small colimits. -/
theorem admitsSmallColimits_cartesianEdges
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hU : HasSmallUniversalColimits.{w, u} X) (hPush : HasCartesianArrowPushouts X) :
    PresheafAmbient.AdmitsSmallColimits.{u}
      (cartesianEdgeSubcomplex (arrowEndpoint X 1)).toSSet := by
  intro K _ d
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let := quasicategory_cartesianEdges (hU K).1
  let : Small.{u} K.N := small_nonDegenerate
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{u} K.N
  exact (isKappaClosed_cartesianEdges (isKappaClosed_arrow hColim hκ)
    (fun K hK ↦ detects hColim hU K hK) (hasCartesianColimitLegs_horn hPush)).exists_colimitDiagram
      h d

/-- Under the hypotheses of `isColimitDiagram_iff_isCartesianTransformation`, the inclusion into
`Fun(Δ¹, X)` of the subcategory of Cartesian transformations preserves small colimits. -/
theorem preservesSmallColimits_cartesianEdges_ι
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hU : HasSmallUniversalColimits.{w, u} X) (hPush : HasCartesianArrowPushouts X) :
    PresheafAmbient.PreservesSmallColimits.{u}
      (cartesianEdgeSubcomplex (arrowEndpoint X 1)).ι := by
  intro K _ c hc
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let := quasicategory_cartesianEdges (hU K).1
  let : Small.{u} K.N := small_nonDegenerate
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{u} K.N
  exact isColimitDiagram_comp_cartesianEdges_ι (isKappaClosed_arrow hColim hκ)
    (fun K hK ↦ detects hColim hU K hK) (hasCartesianColimitLegs_horn hPush) h c hc

/-- Let `X` have small colimits, let them be universal, and let Cartesian transformations be
stable under pushouts in `Fun(Δ¹, X)`. Then a small colimit cone in `Fun(Δ¹, X)` whose base is
a Cartesian transformation is a Cartesian transformation. -/
theorem isCartesianTransformation_of_isColimitDiagram_arrow
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hU : HasSmallUniversalColimits.{w, u} X) (hPush : HasCartesianArrowPushouts X)
    {K : SSet.{w}} [FunctorToTypes.Small.{u} K]
    {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{w})).obj X} (hα : IsColimitDiagram α)
    (hK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsCartesianTransformation α := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let := quasicategory_cartesianEdges (hU K).1
  let : Small.{u} K.N := small_nonDegenerate
  obtain ⟨κ, hκ, h⟩ := HasCardinalLT.exists_regular_cardinal.{u} K.N
  exact (isCartesianTransformation_iff_cartesianEdges α).2
    (hasCartesianColimitLegs_of_pushouts (isKappaClosed_arrow hColim hκ)
      (fun K hK ↦ detects hColim hU K hK) (hasCartesianColimitLegs_horn hPush) h α hα
      ((isCartesianTransformation_iff_cartesianEdges _).1 hK))

/-- **HTT Theorem 6.1.3.9, (1) ⇒ (4).** Let `X` have small colimits, let them be universal, and
let Cartesian transformations be stable under pushouts in `Fun(Δ¹, X)`. For a transformation
`α : p ⟶ q` of cones `K^▷ ⟶ X` over a small `K`, with `q` a colimit cone and `α|K` Cartesian,
the cone `p` is a colimit cone if and only if `α` is Cartesian. -/
theorem isColimitDiagram_iff_isCartesianTransformation
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hU : HasSmallUniversalColimits.{w, u} X) (hPush : HasCartesianArrowPushouts X)
    (K : SSet.{w}) [FunctorToTypes.Small.{u} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{w})).obj X)
    (hq : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α := by
  have hc (d : K ⟶ X) := hColim d
  refine ⟨fun h ↦ isCartesianTransformation_of_isColimitDiagram_arrow hColim hU hPush
    ((isColimitDiagram_arrow_iff hc α).2 ⟨h, hq⟩) hK, fun h ↦ ?_⟩
  exact (hasUniversalColimitsOfShape_iff_cartesianTransformation (hU K).1
    (exists_isInfinityColimit hc)).1 (hU K) α h hq

/-- **HTT Theorem 6.1.3.9, (1) ⇔ (4).** Let `X` have pullbacks and small colimits. Small colimits
in `X` are universal and Cartesian transformations are stable under pushouts in `Fun(Δ¹, X)` if
and only if `X` satisfies descent for small colimits: for every transformation `α : p ⟶ q` of
cones over a small `K` with `q` a colimit cone and `α|K` Cartesian, `p` is a colimit cone
exactly when `α` is Cartesian. -/
theorem universal_and_cartesianArrowPushouts_iff_descent
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X) :
    HasSmallUniversalColimits.{w, u} X ∧ HasCartesianArrowPushouts X ↔
      ∀ (K : SSet.{w}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{w})).obj X),
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α) := by
  refine ⟨fun h K _ α hq hK ↦ isColimitDiagram_iff_isCartesianTransformation hColim h.1 h.2 K α
    hq hK, fun h ↦ ⟨fun K _ ↦ ?_, fun s hs hh hv ↦ ?_⟩⟩
  · exact HasColimitDescent.hasSmallUniversalColimits hp hColim h K
  · have := small_horn.{u, w}
    have hc (d : (Λ[2, 0] : SSet.{w}) ⟶ X) := hColim d
    let c := horn20RightConeIsoSquare.hom ≫ s
    have hc' := (isColimitDiagram_arrow_iff hc c).1 hs
    have hb : IsCartesianTransformation (simplicialRightConeDiagram.app Λ[2, 0] ≫ c) := by
      refine (isCartesianTransformation_iff_cartesianEdges _).2 fun e ↦ ?_
      let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      rcases horn_edge_cases e with ⟨x, rfl⟩ | rfl | rfl
      · rw [SSet.const_comp]
        exact isCartesianEdge_const _
      · have h' : horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app Λ[2, 0] ≫ c =
            arrowSquareHorizontal 0 ≫ s := by
          rw [← base_horizontal, Category.assoc, Category.assoc]
          rfl
        exact h' ▸ hh
      · have h' : horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app Λ[2, 0] ≫ c =
            arrowSquareVertical 0 ≫ s := by
          rw [← base_vertical, Category.assoc, Category.assoc]
          rfl
        exact h' ▸ hv
    have hα := (isCartesianTransformation_iff_cartesianEdges c).1 ((h _ c hc'.2 hb).1 hc'.1)
    refine ⟨?_, ?_⟩
    · have h' := hα (coneLeg (hornVertex 2))
      rwa [← Category.assoc, coneLeg_two] at h'
    · have h' := hα (coneLeg (hornVertex 1))
      rwa [← Category.assoc, coneLeg_one] at h'

/-- The descent condition of `universal_and_cartesianArrowPushouts_iff_descent` is
`HasColimitDescent`, condition (4) of HTT Theorem 6.1.3.9. -/
theorem universal_and_cartesianArrowPushouts_iff_hasColimitDescent
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u} X) :
    HasSmallUniversalColimits.{w, u} X ∧ HasCartesianArrowPushouts X ↔
      HasColimitDescent.{u, w} X :=
  (universal_and_cartesianArrowPushouts_iff_descent hp hColim).trans Iff.rfl

end Descent

end SmallColimitDescent

/-! ### ∞-topoi -/

section Topos

open SmallColimitDescent

variable {X : SSet.{max (u + 1) v}} {K : SSet.{max (u + 1) v}} [FunctorToTypes.Small.{u} K]
  {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{max (u + 1) v})).obj X}

/-- **Descent in an ∞-topos (HTT Theorem 6.1.3.9(4)).** Let `X` be an ∞-topos and let
`α : p ⟶ q` be a transformation of cones `K^▷ ⟶ X` over a small simplicial set `K`. Suppose that
`q` is a colimit cone and that `α|K` is Cartesian. Then `p` is a colimit cone if and only if `α`
is Cartesian. -/
theorem IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation
    (hX : IsInfinityTopos.{u, v} X) (hq : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α := by
  let : X.Quasicategory := hX.quasicategory_ambient
  exact SmallColimitDescent.isColimitDiagram_iff_isCartesianTransformation hX.admitsSmallColimits
    hX.hasSmallUniversalColimits_anyUniverse hX.hasCartesianArrowPushouts K α hq hK

/-- For a Cartesian transformation `p ⟶ q` of small diagrams in an ∞-topos and a vertex `x` of the
index, the square with corners `p(x)`, `q(x)`, `colim p` and `colim q` is a pullback:
`p(x) ≃ colim p ×_{colim q} q(x)`. -/
theorem IsInfinityTopos.isLimitDiagram_colimitLeg
    (hX : IsInfinityTopos.{u, v} X) (hp : IsColimitDiagram (α ≫ arrowEndpoint X 0))
    (hq : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) (x : K _⦋0⦌) :
    IsLimitDiagram (arrowCoherentSquare (rightConeLeg x ≫ α)) :=
  (hX.isColimitDiagram_iff_isCartesianTransformation hq hK).1 hp _

/-- **Coproducts of arrows in an ∞-topos.** Let `(p(a) ⟶ q(a))` be a small family of arrows in an
∞-topos, with no condition on the arrows. If `α` is a coproduct cone of the family in the arrow
∞-category, then `p(a) ≃ (∐ p) ×_{∐ q} q(a)` for every `a`. -/
theorem IsInfinityTopos.isLimitDiagram_coproductLeg (hX : IsInfinityTopos.{u, v} X)
    {A : Type (max (u + 1) v)} [FunctorToTypes.Small.{u} (nerve (Discrete A))]
    {α : simplicialRightCone (nerve (Discrete A)) ⟶ (ihom (Δ[1] : SSet.{max (u + 1) v})).obj X}
    (hp : IsColimitDiagram (α ≫ arrowEndpoint X 0))
    (hq : IsColimitDiagram (α ≫ arrowEndpoint X 1)) (a : nerve (Discrete A) _⦋0⦌) :
    IsLimitDiagram (arrowCoherentSquare (rightConeLeg a ≫ α)) :=
  let : X.Quasicategory := hX.quasicategory_ambient
  hX.isLimitDiagram_colimitLeg hp hq (isCartesianTransformation_discrete _) a

/-- For a small colimit cone `q` in an ∞-topos and a map `f` into its cone point, the pullback of
`q` along `f` is a colimit cone with cone point the source of `f`. -/
theorem IsInfinityTopos.exists_isColimitDiagram_pullback (hX : IsInfinityTopos.{u, v} X)
    {q : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶ X} (hq : IsColimitDiagram q)
    (f : (Δ[0] : SSet.{max (u + 1) v}) ⟶ (ihom (Δ[1] : SSet.{max (u + 1) v})).obj X)
    (hf : f ≫ arrowEndpoint X 1 = simplicialJoinInr K Δ[0] ≫ q) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{max (u + 1) v}) ⟶
        (ihom (Δ[1] : SSet.{max (u + 1) v})).obj X,
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint X 1 = q ∧
        simplicialJoinInr K Δ[0] ≫ β = f ∧ IsColimitDiagram (β ≫ arrowEndpoint X 0) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  exact exists_isCartesianTransformation_isColimitDiagram
    (hX.hasSmallUniversalColimits_anyUniverse K)
    (exists_isInfinityColimit fun d ↦ hX.admitsSmallColimits d) hq f hf

/-- In an ∞-topos `X`, the subcategory of `Fun(Δ¹, X)` with the Cartesian transformations as
morphisms has small colimits, and its inclusion into `Fun(Δ¹, X)` preserves them. -/
theorem IsInfinityTopos.smallColimits_cartesianTransformations (hX : IsInfinityTopos.{u, v} X) :
    PresheafAmbient.AdmitsSmallColimits.{u}
        (cartesianEdgeSubcomplex (arrowEndpoint X 1)).toSSet ∧
      PresheafAmbient.PreservesSmallColimits.{u}
        (cartesianEdgeSubcomplex (arrowEndpoint X 1)).ι := by
  let : X.Quasicategory := hX.quasicategory_ambient
  exact ⟨admitsSmallColimits_cartesianEdges hX.admitsSmallColimits
      hX.hasSmallUniversalColimits_anyUniverse hX.hasCartesianArrowPushouts,
    preservesSmallColimits_cartesianEdges_ι hX.admitsSmallColimits
      hX.hasSmallUniversalColimits_anyUniverse hX.hasCartesianArrowPushouts⟩

end Topos

end

end HigherToposTheory
