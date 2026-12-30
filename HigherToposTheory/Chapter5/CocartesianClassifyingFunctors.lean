module

public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter3.CatInfinityOppositeInvolution
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Functors that classify coCartesian fibrations

This file completes the treatment of
[HTT Definition 3.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229) (April 9, 2017,
printed p. 211, PDF p. 229). `ClassifiesCartesianFibration` is its first clause, and
`ClassifiesCocartesianFibration` is its second clause with a correction.

## The correction

As printed, `χ : S ⟶ Cat_∞` classifies the coCartesian fibration `p` if `χᵒᵖ` classifies the
Cartesian fibration `pᵒᵖ`. Then `χ(s)` is equivalent to the opposite of the fiber `X_s`. This
contradicts Proposition 3.2.5.21 (3) (Hub #3655). The corrected clause is that `(r ∘ χ)ᵒᵖ`
classifies `pᵒᵖ`, where `r` is the functor `C ↦ Cᵒᵖ` on `Cat_∞`.

* `classifiesCocartesianFibration_comp_catInfinityOpposite_iff`: `χᵒᵖ` classifies `pᵒᵖ`, which is
  the printed clause, if and only if `r ∘ χ` classifies `p` in the corrected sense.
* `ClassifiesCocartesianFibration.exists_fiber_equivalence`: with the corrected clause, `χ(s)` is
  equivalent to the fiber `X_s`.
* `classifiesCocartesianFibration_point_iff` and `classifiesCartesianFibration_op_point_iff`: over a
  point, the vertex `C` of `Cat_∞` classifies `X` if and only if `X` is equivalent to `C`, and with
  the printed clause if and only if `X` is equivalent to `Cᵒᵖ`.

## Base change

`ClassifiesCartesianFibration.of_isPullback` and `ClassifiesCocartesianFibration.of_isPullback`: if
`χ` classifies `p`, then `χ ∘ f` classifies the pullback of `p` along `f`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.PresentableFibrations
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{v + 1, v} := by
  unfold SSet.uliftFunctor
  infer_instance

private instance : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor

variable {X S X' S' : SSet.{v}} {p : X ⟶ S} {p' : X' ⟶ S'} {r : X' ⟶ X} {f : S' ⟶ S}

/-- If `χ` classifies the Cartesian fibration `p`, then `χ ∘ f` classifies the pullback of `p`
along `f`. -/
theorem ClassifiesCartesianFibration.of_isPullback
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hχ : ClassifiesCartesianFibration p χ) (pb : IsPullback r p' p f) :
    ClassifiesCartesianFibration p' ((SSet.uliftFunctor.{v + 1, v}).map f ≫ χ) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let q := ambientUniversalProjection.{v}.hom
  have hq : IsCartesianFibration q := isCartesianFibration_ambientUniversalProjection
  have hqχ := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q χ) hq
  have h : CartesianFibrationsEquivalent (L.map p) (pullback.snd q χ) := hχ.2
  refine ⟨isCartesianFibration_of_isPullback pb hχ.1, ?_⟩
  exact ((CartesianFibrationsEquivalent.of_iso (pb.map L).isoPullback
    (pb.map L).isoPullback_hom_snd).trans
      (h.pullback_snd hχ.classifiesLarge.1 hqχ (L.map f))).trans
    (.of_iso (pullbackLeftPullbackSndIso q χ (L.map f))
      (pullbackLeftPullbackSndIso_hom_snd q χ (L.map f)))

/-- If `χ` classifies the coCartesian fibration `p`, then `χ ∘ f` classifies the pullback of `p`
along `f`. -/
theorem ClassifiesCocartesianFibration.of_isPullback
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration p χ) (pb : IsPullback r p' p f) :
    ClassifiesCocartesianFibration p' ((SSet.uliftFunctor.{v + 1, v}).map f ≫ χ) := by
  have h : ClassifiesCartesianFibration (S := S'.op) (opFunctor.map p')
      (oppositeClassifier ((SSet.uliftFunctor.{v + 1, v}).map f ≫ χ)) :=
    hχ.2.of_isPullback (pb.map opFunctor)
  exact ⟨h.1, h⟩

/-! ### Values -/

private theorem exists_inverse_isCategoricalEquivalence {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] (f : A ⟶ B) (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ g : B ⟶ A, SimplicialMap.IsCategoricalEquivalence g := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact ⟨g, .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩)⟩

/-- If `χ` classifies the coCartesian fibration `p`, then `χ(s)` is equivalent to the fiber of `p`
over `s`. -/
theorem ClassifiesCocartesianFibration.exists_fiber_equivalence
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration p χ) (s : S _⦋0⦌) :
    ∃ F : (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).1 ⟶ strictFiber p s,
      SimplicialMap.IsCategoricalEquivalence F := by
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have (t : (Δ[0] : SSet.{v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  let e : (Δ[1] : SSet.{v}) ⟶ S := SSet.const s
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
    ((isCocartesianFibration_iff_shared _).2 (cocartesianFibrations_of_isPullback
      (IsPullback.of_hasPullback p e) ((isCocartesianFibration_iff_shared p).1 hχ.1)))
  let C := catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))
  have he : classifierEdge χ e = SSet.const (χ.app (op ⦋0⦌) (ULift.up s)) :=
    SSet.const_comp (X := Δ[1]) (Y := (SSet.uliftFunctor.{v + 1, v}).obj S) (ULift.up s) χ
  have hC (i : Fin 2) : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (stdSimplex.δ i ≫ classifierEdge χ e)) = C := by
    rw [he, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (classifierEdge χ e) (hC 1) (hC 0)
  have := C.2
  obtain ⟨a, -, ha, -⟩ := hχ.areEquivalentFunctors e hg hF
  have h : edgeEndpointPoint e 0 = SSet.const s := by
    rw [edgeEndpointPoint_zero, SSet.comp_const]
  have key := exists_inverse_isCategoricalEquivalence a (.of_categoricalEquivalences _ ha)
  rw [h] at key
  exact key

private theorem catInfinityEdgeOf_source {C D : SmallQuasicategory.{v}} (F : C.1 ⟶ D.1) :
    stdSimplex.δ (1 : Fin 2) ≫ catInfinityEdgeOf F =
      SSet.const (catInfinity.vertexEquiv.symm C) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, Equiv.eq_symm_apply]
  exact ((catInfinity.edgeEquiv C D).symm F).property.1

private theorem catInfinityEdgeOf_target {C D : SmallQuasicategory.{v}} (F : C.1 ⟶ D.1) :
    stdSimplex.δ (0 : Fin 2) ≫ catInfinityEdgeOf F =
      SSet.const (catInfinity.vertexEquiv.symm D) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, Equiv.eq_symm_apply]
  exact ((catInfinity.edgeEquiv C D).symm F).property.2

/-- Equivalent ∞-categories give homotopic constant functors to `Cat∞`. -/
theorem areHomotopic_const_catInfinity {T : SSet.{v + 1}} {C D : SmallQuasicategory.{v}}
    (F : C.1 ⟶ D.1) (hF : SimplicialMap.IsCategoricalEquivalence F) :
    AreHomotopic (SSet.const (catInfinity.vertexEquiv.symm C) : T ⟶ catInfinity.{v})
      (SSet.const (catInfinity.vertexEquiv.symm D)) := by
  let H : T ⊗ (Δ[1] : SSet.{v + 1}) ⟶ catInfinity.{v} := snd _ _ ≫ catInfinityEdgeOf F
  refine areHomotopic_of_pointwise_isIso H ?_ ?_ fun x ↦ ?_
  · have h := catInfinityEdgeOf_source F
    rw [← edgeEndpointPoint_zero] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    exact (SSet.const_comp _ _).trans (congrArg _ h')
  · have h := catInfinityEdgeOf_target F
    rw [← edgeEndpointPoint_one] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    exact (SSet.const_comp _ _).trans (congrArg _ h')
  · rw [lift_snd_assoc, Category.id_comp]
    exact (isIso_homMk_catInfinity_iff_categoricalEquivalences F).2 hF.categoricalEquivalences

/-- The functor `C ↦ Cᵒᵖ` sends the constant functor with value `C` to the one with value `Cᵒᵖ`. -/
theorem areHomotopic_const_comp_catInfinityOpposite {T : SSet.{v + 1}}
    (C : SmallQuasicategory.{v}) :
    AreHomotopic ((SSet.const (catInfinity.vertexEquiv.symm C) : T ⟶ catInfinity.{v}) ≫
        catInfinityOpposite)
      (SSet.const (catInfinity.vertexEquiv.symm (oppositeQuasicategory C))) := by
  have h := ((areHomotopic_edge_catInfinityOpposite (C := C) (D := C) (𝟙 C.1)).comp_left
    (stdSimplex.δ (1 : Fin 2))).comp_left (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[0])
  rw [← Category.assoc (stdSimplex.δ 1), catInfinityEdgeOf_source, ← Category.assoc,
    SSet.comp_const] at h
  exact ((congrArg (_ ≫ ·) (catInfinityEdgeOf_source (C := oppositeQuasicategory C)
    (D := oppositeQuasicategory C) (opFunctor.map (𝟙 C.1)))).trans (SSet.comp_const _ _)) ▸ h

/-! ### The literal clause -/

/-- **HTT Definition 3.3.2.2, second clause as printed.** The functor `χᵒᵖ` classifies the Cartesian
fibration `pᵒᵖ` if and only if `C ↦ Cᵒᵖ`, applied to `χ`, classifies the coCartesian fibration `p`.
So the printed clause describes `χ` up to passage to opposite ∞-categories. -/
theorem classifiesCocartesianFibration_comp_catInfinityOpposite_iff
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}} :
    ClassifiesCocartesianFibration p (χ ≫ catInfinityOpposite) ↔
      ClassifiesCartesianFibration (S := S.op) (opFunctor.map p)
        (opFunctor.map χ ≫ catInfinity.oppositeIso.hom) := by
  have h : AreHomotopic (oppositeClassifier (S := S) (χ ≫ catInfinityOpposite))
      (opFunctor.map χ ≫ catInfinity.oppositeIso.hom) := by
    have h₁ := catInfinityOpposite_comp_catInfinityOpposite.comp_left χ
    rw [Category.comp_id, ← Category.assoc] at h₁
    exact h₁.op.comp_right _
  exact ⟨fun hχ ↦ hχ.2.of_areHomotopic h, fun hχ ↦ ⟨hχ.1, hχ.of_areHomotopic h.symm⟩⟩

/-! ### Fibrations over a point -/

/-- The functor from the point to `Cat∞` with value `C`. -/
abbrev pointClassifier (C : SmallQuasicategory.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj (Δ[0] : SSet.{v}) ⟶ catInfinity.{v} :=
  SSet.const (catInfinity.vertexEquiv.symm C)

/-- An ∞-category `X`, as a coCartesian fibration over a point, is classified by the vertex `C` of
`Cat∞` if and only if `X` is equivalent to `C`. -/
theorem classifiesCocartesianFibration_point_iff (X : SSet.{v}) [X.Quasicategory]
    (C : SmallQuasicategory.{v}) :
    ClassifiesCocartesianFibration (stdSimplex.isTerminalObj₀.from X) (pointClassifier C) ↔
      ∃ F : C.1 ⟶ X, SimplicialMap.IsCategoricalEquivalence F := by
  have := C.2
  let p := stdSimplex.isTerminalObj₀.from X
  let s : (Δ[0] : SSet.{v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hs : IsIso (SSet.const s : (Δ[0] : SSet.{v}) ⟶ Δ[0]) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const s) (𝟙 _)]
    infer_instance
  let π : strictFiber p s ⟶ X := pullback.fst p (SSet.const s)
  have hπ : IsIso π :=
    inferInstanceAs (IsIso (pullback.fst p (SSet.const s : (Δ[0] : SSet.{v}) ⟶ Δ[0])))
  have key {χ : (SSet.uliftFunctor.{v + 1, v}).obj (Δ[0] : SSet.{v}) ⟶ catInfinity.{v}}
      (hχ : ClassifiesCocartesianFibration p χ) :
      ∃ F : (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).1 ⟶ X,
        SimplicialMap.IsCategoricalEquivalence F := by
    obtain ⟨F, hF⟩ := hχ.exists_fiber_equivalence s
    exact ⟨F ≫ π, .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
      hF.categoricalEquivalences (categoricalEquivalences.of_isIso _))⟩
  constructor
  · intro h
    have hC : catInfinity.vertexEquiv ((pointClassifier C).app (op ⦋0⦌) (ULift.up s)) = C := by
      have h' : (pointClassifier C).app (op ⦋0⦌) (ULift.up s) = catInfinity.vertexEquiv.symm C := by
        change catInfinity.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
        exact ConcreteCategory.congr_hom (catInfinity.map_id (op ⦋0⦌)) _
      rw [h', Equiv.apply_symm_apply]
    have h' := key h
    rw [hC] at h'
    exact h'
  · rintro ⟨F, hF⟩
    obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration (p := p)
      ((isCocartesianFibration_iff_shared p).2
        (cocartesianFibrations_of_isTerminal p stdSimplex.isTerminalObj₀))
    obtain ⟨G, hG⟩ := key hχ
    let D := catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))
    have := D.2
    obtain ⟨F', hF'⟩ := exists_inverse_isCategoricalEquivalence F hF
    have h := areHomotopic_const_catInfinity (T := (SSet.uliftFunctor.{v + 1, v}).obj Δ[0])
      (C := D) (D := C) (G ≫ F') (.of_categoricalEquivalences _
        (categoricalEquivalences.comp_mem _ _ hG.categoricalEquivalences
          hF'.categoricalEquivalences))
    have hD : pointClassifier D = χ := by
      rw [← cancel_epi (uliftStdIso.{v, v + 1} ⦋0⦌).inv, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
      exact congrArg (χ.app (op ⦋0⦌)) (congrArg ULift.up (stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (α := Fin 1) _ _)))
    exact hχ.of_areHomotopic (hD ▸ h)

/-- With the printed clause of HTT Definition 3.3.2.2, an ∞-category `X` over a point is classified
by the vertex `C` of `Cat∞` if and only if `X` is equivalent to `Cᵒᵖ`. -/
theorem classifiesCartesianFibration_op_point_iff (X : SSet.{v}) [X.Quasicategory]
    (C : SmallQuasicategory.{v}) :
    ClassifiesCartesianFibration (S := (Δ[0] : SSet.{v}).op)
        (opFunctor.map (stdSimplex.isTerminalObj₀.from X))
        (opFunctor.map (pointClassifier C) ≫ catInfinity.oppositeIso.hom) ↔
      ∃ F : C.1.op ⟶ X, SimplicialMap.IsCategoricalEquivalence F := by
  rw [← classifiesCocartesianFibration_comp_catInfinityOpposite_iff,
    ← classifiesCocartesianFibration_point_iff X (oppositeQuasicategory C)]
  exact ⟨fun h ↦ h.of_areHomotopic (areHomotopic_const_comp_catInfinityOpposite C),
    fun h ↦ h.of_areHomotopic (areHomotopic_const_comp_catInfinityOpposite C).symm⟩

end

end HigherToposTheory
