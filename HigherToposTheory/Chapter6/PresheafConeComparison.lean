module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.ContravariantColimitRestriction
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Limit cones of presheaves and colimits of represented presheaves

Let `q : K ⋆ Δ⁰ ⟶ C` be a cocone in a small ∞-category, let `j : C ⟶ P(C)` be the Yoneda embedding
([HTT Proposition 5.1.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=339), April 2017),
and let `F` be a presheaf on `C`. Then `F` carries the cone `qᵒᵖ` of `Cᵒᵖ` to a limit cone exactly
when `F` sees `j ∘ q` as a colimit cone, by the Yoneda lemma. If `t` is a colimit cone of `j ∘ q|_K`
in `P(C)`, this means that the comparison map `t(∞) ⟶ j(q(∞))` induces an equivalence
`Map(j(q(∞)), F) ⟶ Map(t(∞), F)`.

* `liftedOppositeCone q`: the cone `qᵒᵖ`, in the universe where presheaves are defined.
* `PresheafConeComparison.isLimitDiagram_liftedOppositeCone_iff_sectionSpaceRestriction`: the
  Yoneda lemma for cones, as a condition on spaces of sections.
* `PresheafConeComparison.exists_colimitComparison`: the comparison map and the criterion.

The private lemmas on opposite cones, representable sections and joins with an interval are copies
of private lemmas of the open pull request #1375 (`Chapter5/ProductPreservingPresheaves.lean` and
`Chapter5/LocalizationMorphismColimits.lean`). They can be replaced by imports when it is merged.

-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The opposite of the lift of a simplicial set to the next universe is the lift of its
opposite. -/
@[expose] def liftedOppositeIso (C : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj C.op ≅ ((SSet.uliftFunctor.{u + 1, u}).obj C).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- The cone in `Cᵒᵖ` opposite to a cocone `q : K ⋆ Δ⁰ ⟶ C`, after lifting `C` to the universe of
its presheaves. A presheaf on `C` is a functor on the target of this cone. -/
@[expose] def liftedOppositeCone {C : SSet.{u}} {K : SSet.{u + 1}}
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    simplicialLeftCone K.op ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C.op :=
  oppositeCoconeDiagram q ≫ (liftedOppositeIso C).inv

namespace PresheafConeComparison

open LocalEquivalences

private abbrev W := simplicialGeometricWeakEquivalences.{u}

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private abbrev underProjection {X : SSet.{u}} (x : X _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private abbrev overProjection {X : SSet.{u}} (x : X _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private theorem leftFibrations_underProjection {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    leftFibrations (underProjection x) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private theorem rightFibrations_overProjection {X : SSet.{u}} [X.Quasicategory] (z : X _⦋0⦌) :
    rightFibrations (overProjection z) :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

private theorem isIso_nativePrecomposition_iff {X : SSet.{u}} [X.Quasicategory] (z : X _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (nativePrecomposition z f) ↔
      W (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) (overProjection z) f) := by
  refine (isIso_reverseEdgeTransport_iff_geometricRestriction _ _ f).trans ?_
  exact (geometric_sectionSpaceRestriction_iff_of_targetIso
    (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))
    (simplicialOvercategoryIsoShared_projection _) f _).symm

private theorem double_op_restrict {K J J' : SSet.{u}} (i : K ⟶ J) (e : J.op ≅ J')
    {i' : K.op ⟶ J'} (h : opFunctor.map i ≫ e.hom = i') :
    i ≫ (opFunctorCompOpFunctorIso.app J).inv ≫ opFunctor.map e.hom =
      (opFunctorCompOpFunctorIso.app K).inv ≫ opFunctor.map i' := by
  subst h
  rw [opFunctor.map_comp]
  exact opFunctorCompOpFunctorIso.inv.naturality_assoc i _

private theorem double_op_diagram {J J' X : SSet.{u}} (e : J.op ≅ J') (q : J ⟶ X) :
    ((opFunctorCompOpFunctorIso.app J).inv ≫ opFunctor.map e.hom) ≫
      opFunctor.map (e.inv ≫ opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app X).hom = q := by
  rw [opFunctor.map_comp, Category.assoc, Category.assoc, ← opFunctor.map_comp_assoc,
    Iso.hom_inv_id, opFunctor.map_id, Category.id_comp]
  have h : opFunctor.map (opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app X).hom =
    (opFunctorCompOpFunctorIso.app J).hom ≫ q := opFunctorCompOpFunctorIso.hom.naturality q
  rw [h, Iso.inv_hom_id_assoc]

/-- The section test for a cocone and an object is the section test for the opposite cone. -/
private theorem overSections_iff_opUnder {K X : SSet.{u}} (z : X _⦋0⦌)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z) q) ↔
      W (sectionSpaceRestriction (simplicialLeftConeDiagram.app K.op)
        (underProjection (opObjEquiv.symm z)) (oppositeCoconeDiagram q)) := by
  let q' := oppositeCoconeDiagram q
  let k := (opFunctorCompOpFunctorIso.app X).hom
  have hw : (pointSliceOppositeIso z).hom ≫ overProjection z =
      opFunctor.map (underProjection (opObjEquiv.symm z)) ≫ k := pointSliceOppositeIso_projection z
  have pb : IsPullback (pointSliceOppositeIso z).hom
      (opFunctor.map (underProjection (opObjEquiv.symm z))) (overProjection z) k :=
    IsPullback.of_horiz_isIso ⟨hw⟩
  let e₀ := oppositeUnderJoinSimplexIso K ⦋0⦌
  let a := (opFunctorCompOpFunctorIso.app K).symm
  let b := (opFunctorCompOpFunctorIso.app (simplicialJoin K (Δ[0] : SSet.{u}))).symm ≪≫
    opFunctor.mapIso e₀
  have hi : simplicialJoinInl K Δ[0] ≫ b.hom =
      a.hom ≫ opFunctor.map (simplicialLeftConeDiagram.app K.op) :=
    double_op_restrict (simplicialJoinInl K (Δ[0] : SSet.{u})) e₀
      (oppositeUnderJoinSimplexIso_fixed K ⦋0⦌)
  have hq : b.hom ≫ opFunctor.map q' ≫ k = q := double_op_diagram e₀ q
  have h₁ := geometric_sectionSpaceRestriction_iff_op (underProjection (opObjEquiv.symm z)) q'
    (simplicialLeftConeDiagram.app K.op)
  have h₂ := LocalEquivalences.geometric_restrict_reparametrize
    (opFunctor.map (underProjection (opObjEquiv.symm z))) (opFunctor.map q') b a _ _ hi
  have h₃ := LocalEquivalences.geometric_restrict_of_baseChange pb (b.hom ≫ opFunctor.map q')
    (simplicialJoinInl K Δ[0])
  rw [Category.assoc, hq] at h₃
  exact (h₁.trans (h₂.trans h₃)).symm

/-- The Yoneda lemma for cones: a presheaf carries a cone in `Cᵒᵖ` to a limit cone exactly when
maps into it satisfy the section test for the represented cone. -/
private theorem isLimitDiagram_presheaf_iff {C : SSet.{u}} {K : SSet.{u + 1}}
    (r : simplicialLeftCone K ⟶ U.{u}.obj C.op) (F : U.{u}.obj C.op ⟶ spaces.{u}) :
    IsLimitDiagram (r ≫ F) ↔
      W (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (underProjection (opObjEquiv.symm (functionSpaceVertexEquiv _ _ F)))
        (r ≫ printedOppositeYonedaEmbedding C)) := by
  let P := printedOppositeYonedaRepresentedFamily C F
  let Q : Over (U.{u}.obj C.op) := Over.mk (pullback.snd pointedSpacesProjection F)
  let : (printedPresheaves C).op.Quasicategory := quasicategory_op
  have hP : leftFibrations P.hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) (leftFibrations_underProjection _)
  have hQ : leftFibrations Q.hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have h₁ := LocalEquivalences.geometric_restrict_of_baseChange
    (IsPullback.of_hasPullback pointedSpacesProjection F) r (simplicialLeftConeDiagram.app K)
  have h₂ := LocalEquivalences.geometric_restrict_of_leftZigzag hP hQ
    (printedOppositeYonedaRepresentedFamily_zigzag_of_original C F) r
    (simplicialLeftConeDiagram.app K)
  have h₃ := LocalEquivalences.geometric_restrict_of_baseChange
    (IsPullback.of_hasPullback
      (underProjection (opObjEquiv.symm (functionSpaceVertexEquiv _ _ F)))
      (printedOppositeYonedaEmbedding C)) r (simplicialLeftConeDiagram.app K)
  exact ((isLimitDiagram_iff_pointedSectionRestriction (r ≫ F)).trans
    (LocalEquivalences.geometric_restrict_iff_of_left
      leftFibrations_pointedSpacesProjection _ _)).trans (h₁.symm.trans (h₂.symm.trans h₃))

/-- The Yoneda lemma for cocones: a presheaf carries the opposite of a cocone in `C` to a limit
cone exactly when maps into it satisfy the section test for the represented cocone. -/
theorem isLimitDiagram_liftedOppositeCone_iff_sectionSpaceRestriction {C : SSet.{u}}
    {K : SSet.{u + 1}}
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}) :
    IsLimitDiagram (liftedOppositeCone q ≫ F) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection
          (SSet.const (functionSpaceVertexEquiv _ _ F) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C))
          (q ≫ printedYonedaEmbedding C)) := by
  have h₁ : liftedOppositeCone q ≫ printedOppositeYonedaEmbedding C =
      oppositeCoconeDiagram (q ≫ printedYonedaEmbedding C) := by
    rw [liftedOppositeCone, show liftedOppositeIso C = liftedOpposite C from rfl,
      printedOppositeYonedaEmbedding, Category.assoc, Iso.inv_hom_id_assoc,
      oppositeCoconeDiagram_postcomp]
  have h₂ := isLimitDiagram_presheaf_iff (liftedOppositeCone q) F
  rw [h₁] at h₂
  exact h₂.trans (overSections_iff_opUnder _ _).symm

section

variable {X : SSet.{u}} [X.Quasicategory]

/-- The restriction maps between spaces of sections, for a composite of maps of diagrams. -/
private theorem geometric_restriction_comp_iff {E S A B D : SSet.{u}} (p : E ⟶ S) (i : A ⟶ B)
    (j : B ⟶ D) (b : D ⟶ S) :
    W (sectionSpaceRestriction (i ≫ j) p b) ↔
      W (sectionSpaceRestriction j p b ≫ sectionSpaceRestriction i p (j ≫ b)) := by
  have h := sectionSpaceRestrictTo_comp p j i (rfl : j ≫ b = j ≫ b) (rfl : i ≫ j ≫ b = i ≫ j ≫ b)
  rw [sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_rfl] at h
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun g ↦ W g) h)).symm
  rw [sectionSpaceRestrictTo_eq]
  exact (W.cancel_right_of_respectsIso _ _).symm

private theorem geometric_restriction_of_isRightAnodyne {E S A B : SSet.{u}} {p : E ⟶ S}
    (hp : rightFibrations p) (b : B ⟶ S) {i : A ⟶ B} (hi : IsRightAnodyne i) :
    W (sectionSpaceRestriction i p b) := by
  have : Mono i := mono_of_isRightAnodyne hi
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact trivialKanFibrations_sectionSpaceRestriction_of_contravariant p hp b i
    (contravariantHEquivalences_of_isRightAnodyne _ hi)

/-- Two cones over the same diagram, the first one a colimit cone, are joined by a diagram on
the join with an interval. -/
private theorem exists_joinInterval {K : SSet.{u}}
    (t s : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (ht : IsColimitDiagram t)
    (h : simplicialJoinInl K Δ[0] ≫ t = simplicialJoinInl K Δ[0] ≫ s) :
    ∃ T : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X,
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T = t ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T = s := by
  let d := simplicialJoinInl K Δ[0] ≫ t
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let c' := (simplicialUndercategoryVertexEquiv d).symm ⟨s, h.symm⟩
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom ht c'
  refine ⟨(simplicialUndercategoryHomEquiv d Δ[1] (SSet.yonedaEquiv.symm e)).val, ?_⟩
  have hface (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d)
      (hi : (simplicialUndercategory d).δ i e =
        (simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) :
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫
        (simplicialUndercategoryHomEquiv d Δ[1] (SSet.yonedaEquiv.symm e)).val = f := by
    rw [← simplicialUndercategoryHomEquiv_naturality]
    have : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e =
        SSet.yonedaEquiv.symm ((simplicialUndercategory d).δ i e) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [this, hi, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]
  exact ⟨hface 1 t rfl he₁, hface 0 s h.symm he₀⟩

/-- Let `T` be a diagram on the join of `K` with an interval, seen as a map of cones, and let `z`
be an object which sees the first cone as a colimit cone. Then `z` sees the second cone as a
colimit cone exactly when it sees the map between the apexes as an equivalence. -/
private theorem joinInterval_test_iff {K : SSet.{u}} (T : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X)
    (z : X _⦋0⦌) (h₁ : W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z)
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T))) :
    W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z)
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T)) ↔
        IsIso (nativePrecomposition z (simplicialJoinInr K Δ[1] ≫ T)) := by
  have hp := rightFibrations_overProjection z
  let E := overProjection z
  let j (i : Fin 2) : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialJoin K Δ[1] :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i)
  have hn (i : Fin 2) : simplicialJoinInr K Δ[0] ≫ j i =
      stdSimplex.δ i ≫ simplicialJoinInr K (Δ[1] : SSet.{u}) := simplicialJoinInr_naturality _ _
  have hl (i : Fin 2) : simplicialJoinInl K Δ[0] ≫ j i = simplicialJoinInl K (Δ[1] : SSet.{u}) :=
    (simplicialJoinInl_naturality _ _).trans (Category.id_comp _)
  have hr (n : ℕ) (b : simplicialJoin K (Δ[n] : SSet.{u}) ⟶ X) :
      W (sectionSpaceRestriction (simplicialJoinInr K Δ[n]) E b) :=
    geometric_restriction_of_isRightAnodyne hp _
      (isRightAnodyne_simplicialJoinInr_of_isWeaklyContractible (isWeaklyContractible_stdSimplex _))
  have hj₀ : W (sectionSpaceRestriction (j 0) E T) :=
    geometric_restriction_of_isRightAnodyne hp _ (isRightAnodyne_simplicialJoin_map_id
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 rightAnodyneExtensions_terminalEndpoint))
  rw [isIso_nativePrecomposition_iff]
  calc
    _ ↔ W (sectionSpaceRestriction (simplicialJoinInl K Δ[0] ≫ j 0) E T) :=
      (W.precomp_iff _ _ hj₀).symm.trans (geometric_restriction_comp_iff _ _ _ _).symm
    _ ↔ W (sectionSpaceRestriction (simplicialJoinInl K Δ[0] ≫ j 1) E T) :=
      Iff.of_eq (congrArg (fun k ↦ W (sectionSpaceRestriction k E T)) ((hl 0).trans (hl 1).symm))
    _ ↔ W (sectionSpaceRestriction (j 1) E T) :=
      (geometric_restriction_comp_iff _ _ _ _).trans (W.postcomp_iff _ _ h₁)
    _ ↔ W (sectionSpaceRestriction (simplicialJoinInr K Δ[0] ≫ j 1) E T) :=
      (W.postcomp_iff _ _ (hr 0 _)).symm.trans (geometric_restriction_comp_iff _ _ _ _).symm
    _ ↔ W (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2) ≫
        simplicialJoinInr K (Δ[1] : SSet.{u})) E T) :=
      Iff.of_eq (congrArg (fun k ↦ W (sectionSpaceRestriction k E T)) (hn 1))
    _ ↔ _ := (geometric_restriction_comp_iff _ _ _ _).trans (W.precomp_iff _ _ (hr 1 T))

private theorem isColimitDiagram_iff_test {K : SSet.{u}}
    (t : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) : IsColimitDiagram t ↔ ∀ z : X _⦋0⦌,
      W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z) t) :=
  (isColimitDiagram_iff_representableSectionRestriction t).trans
    (forall_congr' fun z ↦ geometric_restrict_iff_of_right (rightFibrations_overProjection z) _ _)

omit [X.Quasicategory] in
/-- Let `T : K ⋆ Δ¹ ⟶ X` be a map of cones. Its map of cone points carries the legs of the first
cone to the legs of the second cone. -/
private theorem leg_comp_joinInterval {K : SSet.{u}}
    (T : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ X) (k : K _⦋0⦌) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 0 ≫ σ = simplicialJoinInr K Δ[1] ≫ T ∧
      stdSimplex.δ 1 ≫ σ = joinConeLegMap k ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T ∧
      stdSimplex.δ 2 ≫ σ = joinConeLegMap k ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T := by
  have hface (i : Fin 2) : stdSimplex.δ i.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have hNat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    simp only [CategoryTheory.Functor.map_id] at hNat
    refine Eq.trans ?_ hNat.symm
    refine congrArg (_ ≫ stdSimplex.map ·) ?_
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  have hleg (i : Fin 2) : stdSimplex.δ i.succ ≫ (simplicialJoinStdIso.{u} 0 1).inv ≫
      simplicialJoinBifunctor.map ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
        T = joinConeLegMap k ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ T := by
    rw [← Category.assoc, hface, joinConeLegMap, Category.assoc, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp, prod_comp,
      Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  refine ⟨(simplicialJoinStdIso 0 1).inv ≫
    simplicialJoinBifunctor.map ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 _) ≫ T,
    ?_, hleg 0, hleg 1⟩
  have h : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    refine congrArg stdSimplex.map ?_
    ext j
    fin_cases j <;> rfl
  rw [← Category.assoc, h, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

end

/-- **Limit cones of presheaves and colimit cones of represented presheaves.** Let `q` be a cocone
in `C` of `u`-small shape `K`, and let `j` be the Yoneda embedding. There is a colimit cone `t` of
`j ∘ q|_K` in the presheaves on `C`, and an edge `φ` from its cone point to `j (q ∞)` which carries
the legs of `t` to the legs of `j ∘ q`, such that a presheaf `F` carries `q` to a limit cone
exactly when `φ` induces an equivalence `Map(j (q ∞), F) ⟶ Map(t ∞, F)`. -/
theorem exists_colimitComparison {C : SSet.{u}} {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    ∃ (t : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ presheaves C)
      (φ : (presheaves C).Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ t))
        (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q ≫ printedYonedaEmbedding C))),
      IsColimitDiagram t ∧
      simplicialJoinInl K Δ[0] ≫ t = simplicialJoinInl K Δ[0] ≫ q ≫ printedYonedaEmbedding C ∧
      (∀ k : K _⦋0⦌, ∃ ℓ : (presheaves C).Edge
          ((simplicialJoinInl K Δ[0] ≫ q ≫ printedYonedaEmbedding C).app _ k)
          (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ t)),
        ℓ.edge = (joinConeLeg t k).edge ∧
          homMk ℓ ≫ homMk φ = homMk (joinConeLeg (q ≫ printedYonedaEmbedding C) k)) ∧
      ∀ F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u},
        IsLimitDiagram (liftedOppositeCone q ≫ F) ↔
          IsIso (nativePrecomposition (C := presheaves C) (functionSpaceVertexEquiv _ _ F)
            (SSet.yonedaEquiv.symm φ.edge)) := by
  let s : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ presheaves C := q ≫ printedYonedaEmbedding C
  obtain ⟨t, hts, ht⟩ : ∃ t : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ presheaves C,
      simplicialJoinInl K Δ[0] ≫ t = simplicialJoinInl K Δ[0] ≫ s ∧ IsColimitDiagram t :=
    exists_colimitDiagram_functorSpaces (simplicialJoinInl K Δ[0] ≫ s)
  obtain ⟨T, hT₁, hT₀⟩ : ∃ T : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ presheaves C,
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ T = t ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ T = s :=
    exists_joinInterval t s ht hts
  have hn (i : Fin 2) : stdSimplex.δ i ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ T =
      simplicialJoinInr K Δ[0] ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ T := by
    rw [← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc]
  let φ : (presheaves C).Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ t))
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ s)) :=
    Edge.mk (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ T))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hn, hT₁])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hn, hT₀])
  refine ⟨t, φ, ht, hts, fun k ↦ ?_, fun F ↦ ?_⟩
  · obtain ⟨σ, h₀, h₁, h₂⟩ := leg_comp_joinInterval T k
    rw [hT₀] at h₁
    rw [hT₁] at h₂
    refine ⟨Edge.mk (joinConeLeg t k).edge ((joinConeLeg t k).src_eq.trans
      (congrArg (fun g : K ⟶ _ ↦ g.app _ k) hts)) (joinConeLeg t k).tgt_eq, rfl, ?_⟩
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]
      rfl
  · have h := joinInterval_test_iff T (functionSpaceVertexEquiv _ _ F)
      (hT₁.symm ▸ (isColimitDiagram_iff_test t).1 ht _)
    rw [hT₀] at h
    refine (isLimitDiagram_liftedOppositeCone_iff_sectionSpaceRestriction q F).trans (h.trans ?_)
    exact Iff.of_eq (congrArg (fun g ↦ IsIso (nativePrecomposition (C := presheaves C) _ g))
      (Equiv.symm_apply_apply _ _).symm)

end PresheafConeComparison

end

end HigherToposTheory
