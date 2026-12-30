module

public import HigherToposTheory.Chapter7.InfinityToposConnectivity
public import HigherToposTheory.Chapter7.SheafKSheafEquivalence
public import HigherToposTheory.Chapter7.PostnikovConvergenceCriterion
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits

/-!
# Small limits in an ∞-topos

An ∞-topos `X` (HTT Definition 6.1.0.4) is an accessible left exact localization of a presheaf
∞-category `P(C)`. Limits in `P(C) ≃ Fun(C^op, S)` are computed pointwise from limits in the
∞-category of spaces, and the essential image of the fully faithful right adjoint is closed under
limits, so `X` admits all small limits (HTT Proposition 5.5.3.13 together with HTT Remark 5.5.1.5;
in the ∞-topos case this is the limit part of HTT Theorem 6.1.0.6). Only the existence of the
reflection is used, not its left exactness or accessibility.

As a consequence, the "if" direction of HTT Proposition 5.5.6.26 needs no separate limit hypothesis
in an ∞-topos: if for every tower in `X` conditions (1) and (2) of HTT Proposition 5.5.6.26 are
equivalent, then Postnikov towers in `X` are convergent. This is the reduction with which the proof
of HTT Proposition 7.2.1.10 begins.

## Main results

* `IsInfinityTopos.admitsSmallLimits`: an ∞-topos admits small limits.
* `PostnikovTowers.small_pretowerIndex` and `small_pretowerIndex`: degreewise smallness of the
  pretower shape `N(ℤ_{≥ 0})^op` in arbitrary universes and in the ∞-topos universe.
* `IsInfinityTopos.exists_isLimitDiagram_pretower`: every pretower in an ∞-topos has a limit.
* `IsInfinityTopos.hasConvergentPostnikovTowers_of_postnikovCriterion`: in an ∞-topos the criterion of
  HTT Proposition 5.5.6.26 implies convergence of Postnikov towers.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (pretowerNerve pretowerIndex HasConvergentPostnikovTowers)

universe u v

namespace HigherToposTheory

noncomputable section

/-- **An ∞-topos admits small limits.** Let `X` be an ∞-topos, presented as a reflective
subcategory of a presheaf ∞-category `P(C)` by an adjunction `L ⊣ R` with `R` fully faithful.
Small limits in `P(C) ≃ Fun(C^op, S)` exist and are computed pointwise, and a reflective
subcategory inherits all limits admitted by the ambient ∞-category. -/
theorem IsInfinityTopos.admitsSmallLimits {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : AdmitsSmallLimits.{u + 1, u} X := by
  intro J _ d
  obtain ⟨C, hC, L, R, hAdj, hR, -, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : X.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have hAdj' : IsQuasicategoryLeftAdjoint (e.inv ≫ L) (R ≫ e.hom) :=
    hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp)
  have hR' : SimplicialMap.IsFullyFaithful (R ≫ e.hom) :=
    hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hD (b : J ⟶ D) : ∃ c : simplicialLeftCone J ⟶ D,
      simplicialLeftConeDiagram.app J ≫ c = b ∧ IsLimitDiagram c := by
    obtain ⟨c, hc, hlim, -⟩ := exists_pointwiseLimitDiagram b fun a ↦
      admitsSmallLimits_spaces (b ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hlim⟩
  exact ReflectiveTargetLimits.exists_target_limit hAdj' hR' hD d

/-- The pretower shape `N(ℤ_{≥ 0})^op` in any universe `v` is degreewise `u`-small. -/
theorem PostnikovTowers.small_pretowerIndex : FunctorToTypes.Small.{u} pretowerIndex.{v} := by
  have hN : FunctorToTypes.Small.{u} pretowerNerve.{v} := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      change Small.{u} (ComposableArrows (ULift.{v} ℕ) n)
      have : Small.{0} (ComposableArrows (ULift.{v} ℕ) n) :=
        small_of_injective (f := fun (x : ComposableArrows (ULift.{v} ℕ) n)
          (i : Fin (n + 1)) ↦ (x.obj i).down) fun x y h ↦
            ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)
      exact small_lift.{v, u, 0} (ComposableArrows (ULift.{v} ℕ) n)
  intro d
  let : Small.{u} (pretowerNerve.{v}.obj d) := hN d
  exact small_of_injective (SSet.opObjEquiv (X := pretowerNerve.{v}) (n := d)).injective

/-- The pretower shape `N(ℤ_{≥ 0})^op` is degreewise small in the ∞-topos universe. -/
theorem small_pretowerIndex : FunctorToTypes.Small.{u} pretowerIndex.{u + 1} :=
  PostnikovTowers.small_pretowerIndex.{u, u + 1}

/-- **Pretowers in an ∞-topos have limits.** -/
theorem IsInfinityTopos.exists_isLimitDiagram_pretower {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (G : pretowerIndex.{u + 1} ⟶ X) :
    ∃ c : simplicialLeftCone pretowerIndex.{u + 1} ⟶ X,
      simplicialLeftConeDiagram.app pretowerIndex.{u + 1} ≫ c = G ∧ IsLimitDiagram c :=
  let : FunctorToTypes.Small.{u} pretowerIndex.{u + 1} := small_pretowerIndex
  hX.admitsSmallLimits G

/-- **HTT Proposition 5.5.6.26, "if" direction, in an ∞-topos.** If for every tower in an
∞-topos `X` conditions (1) and (2) of HTT Proposition 5.5.6.26 are equivalent, then Postnikov
towers in `X` are convergent. The limits of Postnikov pretowers required by the criterion exist by
`IsInfinityTopos.exists_isLimitDiagram_pretower`. This is the first step of the proof of HTT
Proposition 7.2.1.10. -/
theorem IsInfinityTopos.hasConvergentPostnikovTowers_of_postnikovCriterion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hC : PostnikovCriterion X) :
    letI := hX.connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers X :=
  letI := hX.connectivityAmbient.quasicategory
  hC.hasConvergentPostnikovTowers fun G _ ↦ hX.exists_isLimitDiagram_pretower G

end

end HigherToposTheory
