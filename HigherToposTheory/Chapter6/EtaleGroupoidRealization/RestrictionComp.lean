module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSections
import all HigherToposTheory.Chapter6.CartesianSectionsTransport
import HigherToposTheory.Chapter5.LimitConeLegEvaluations
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter6.ToposFibrations

/-!
# Composition of Cartesian section restriction and evaluation on the terminal shift

HTT Theorem 6.3.5.13, groupoid case `(b″)`, printed p. 626 (April 9, 2017):
identifying evaluation at `[0]` with restriction of Cartesian sections along the
terminal shift `shift : Base ⟶ Base` when `shift` factors through a map
`j : simplicialRightCone Base ⟶ Base` sending the cone point to `zeroVertex`.

The terminal shift convention follows Keima Akasaka (`@Yonoha`), Hub #4060
comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension CartesianSections CartesianSectionsTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Composition of `cartesianSectionsRestriction` -/

section Composition

variable {Z S S' S'' : SSet.{v}} (q : Z ⟶ S) (j : S' ⟶ S) (i : S'' ⟶ S')
  (k : S'' ⟶ S) (hk : i ≫ j = k)

/-- The canonical isomorphism between the iterated pullback along `j` then `i`
and the direct pullback along `k = i ≫ j`. -/
private def iteratedPullbackIso :
    pullback (pullback.snd q j) i ≅ pullback q k where
  hom := pullback.lift
    (pullback.fst (pullback.snd q j) i ≫ pullback.fst q j)
    (pullback.snd (pullback.snd q j) i)
    (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, hk])
  inv := pullback.lift
    (pullback.lift (pullback.fst q k) (pullback.snd q k ≫ i)
      (by rw [Category.assoc, hk, pullback.condition]))
    (pullback.snd q k)
    (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp
      · simp [pullback.condition]
    · simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private theorem iteratedPullbackIso_hom_fst :
    (iteratedPullbackIso q j i k hk).hom ≫ pullback.fst q k =
      pullback.fst (pullback.snd q j) i ≫ pullback.fst q j :=
  pullback.lift_fst _ _ _

private theorem iteratedPullbackIso_hom_snd :
    (iteratedPullbackIso q j i k hk).hom ≫ pullback.snd q k =
      pullback.snd (pullback.snd q j) i :=
  pullback.lift_snd _ _ _

/-- The canonical isomorphism on Cartesian sections induced by the iterated
pullback comparison isomorphism over `S''`. -/
private def cartesianSectionsIteratedPullbackIso :
    (cartesianSections (pullback.snd (pullback.snd q j) i) : SSet.{v}) ≅
      (cartesianSections (pullback.snd q k) : SSet.{v}) :=
  cartesianSectionsIsoOfIso
    (pullback.snd (pullback.snd q j) i)
    (pullback.snd q k)
    (iteratedPullbackIso q j i k hk)
    (iteratedPullbackIso_hom_snd q j i k hk)

private theorem cartesianSectionsIteratedPullbackIso_hom_ι :
    (cartesianSectionsIteratedPullbackIso q j i k hk).hom ≫
        (cartesianSections (pullback.snd q k)).ι =
      (cartesianSections (pullback.snd (pullback.snd q j) i)).ι ≫
        sectionSpacePostcompose
          (pullback.snd (pullback.snd q j) i)
          (pullback.snd q k)
          (iteratedPullbackIso q j i k hk).hom
          (iteratedPullbackIso_hom_snd q j i k hk)
          (𝟙 S'') :=
  cartesianSectionsMapOfIso_ι _ _ _ _

end Composition

/-- Restricting Cartesian sections along `j` and then along `i` agrees with
restricting along `k = i ≫ j`, up to the canonical pullback comparison
isomorphism on section spaces. -/
private theorem cartesianSectionsRestriction_comp
    {Z S S' S'' : SSet.{v}} (q : Z ⟶ S) (hq : IsCartesianFibration q)
    (j : S' ⟶ S) (i : S'' ⟶ S') (k : S'' ⟶ S) (hk : i ≫ j = k)
    (hp : IsCartesianFibration (pullback.snd q j)) :
    cartesianSectionsRestriction q hq j ≫
        cartesianSectionsRestriction (pullback.snd q j) hp i ≫
        (cartesianSectionsIteratedPullbackIso q j i k hk).hom =
      cartesianSectionsRestriction q hq k := by
  rw [← cancel_mono (cartesianSections (pullback.snd q k)).ι]
  apply (sectionSpaceHomEquiv (pullback.snd q k) (𝟙 S'') (cartesianSections q : SSet.{v})).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [cartesianSectionsIteratedPullbackIso_hom_ι,
      ← Category.assoc (cartesianSectionsRestriction (pullback.snd q j) hp i),
      ← Category.assoc (cartesianSectionsRestriction q hq j),
      sectionSpaceHomEquiv_comp_postcompose, Category.assoc,
      iteratedPullbackIso_hom_fst,
      sectionSpaceHomEquiv_comp_parameter, Category.assoc, ← Category.assoc _ (pullback.fst _ i),
      cartesianSectionsRestriction_ι_family (pullback.snd q j) hp i,
      Category.assoc (i ▷ (cartesianSections (pullback.snd q j) : SSet.{v})),
      ← Category.assoc (S'' ◁ cartesianSectionsRestriction q hq j)
        (i ▷ (cartesianSections (pullback.snd q j) : SSet.{v})),
      whisker_exchange, Category.assoc,
      ← Category.assoc (S' ◁ cartesianSectionsRestriction q hq j),
      ← sectionSpaceHomEquiv_comp_parameter,
      cartesianSectionsRestriction_ι_family q hq j,
      ← Category.assoc (i ▷ (cartesianSections q : SSet.{v})),
      ← comp_whiskerRight, hk,
      cartesianSectionsRestriction_ι_family q hq k]
  · exact ((sectionSpaceHomEquiv _ _ _ _).property).trans
      ((sectionSpaceHomEquiv _ _ _ _).property).symm

/-! ### Comparison with evaluation at the cone point -/

section ConeComparison

/-- Evaluation of Cartesian sections at the vertex of a right cone is a trivial
Kan fibration (matching `LimitConeLegEvaluations`, lines 247–253). -/
private theorem trivialKanFibrations_cartesianSectionsEvaluation_simplicialRightConeVertex
    {E K : SSet.{v}} (p : E ⟶ simplicialRightCone K) (hp : IsCartesianFibration p) :
    trivialKanFibrations (cartesianSectionsEvaluation p (simplicialRightConeVertex K)) := by
  have hb : SSet.const (X := (Δ[0] : SSet.{v})) (simplicialRightConeVertex K) =
      simplicialRightConePoint.app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have hv : rightAnodyneExtensions
      (SSet.const (X := (Δ[0] : SSet.{v})) (simplicialRightConeVertex K)) := by
    rw [hb]
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_simplicialRightConePoint K)
  exact trivialKanFibrations_cartesianSectionsEvaluation_of_rightAnodyne p hp _ hv

private theorem conePoint_app_eq_of_comp {K S : SSet.{v}}
    (j : simplicialRightCone K ⟶ S) (s₀ : S _⦋0⦌)
    (hv : simplicialRightConePoint.app K ≫ j = SSet.const s₀) :
    j.app (op ⦋0⦌) (simplicialRightConeVertex K) = s₀ := by
  have hb : SSet.const (X := (Δ[0] : SSet.{v})) (simplicialRightConeVertex K) =
      simplicialRightConePoint.app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  rw [← hb] at hv
  have h := congrArg SSet.yonedaEquiv hv
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h

/-- For a Cartesian fibration `q : Z ⟶ S` and a map `j : K▷ ⟶ S` restricting to
`f` on `K` and sending the cone point to `s₀`, if restriction along `K ↪ K▷` is
a categorical equivalence on Cartesian sections of `pullback.snd q j`, then
restriction along `f` agrees with evaluation at `s₀` up to a categorical
equivalence on the codomain (preserving the actual map out of
`cartesianSections q`). -/
private theorem exists_equivalence_cartesianSectionsRestriction_evaluation
    {Z S K : SSet.{v}} (q : Z ⟶ S) (hq : IsCartesianFibration q)
    (j : simplicialRightCone K ⟶ S) (f : K ⟶ S)
    (hf : simplicialRightConeDiagram.app K ≫ j = f)
    (s₀ : S _⦋0⦌) (hs₀ : j.app (op ⦋0⦌) (simplicialRightConeVertex K) = s₀)
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp (simplicialRightConeDiagram.app K))) :
    ∃ e : (cartesianSections (pullback.snd q f) : SSet.{v}) ⟶ pullback q (SSet.const s₀),
      categoricalEquivalences e ∧
      AreHomotopic (cartesianSectionsRestriction q hq f ≫ e)
        (cartesianSectionsEvaluation q s₀) := by
  subst hs₀
  let i : K ⟶ simplicialRightCone K := simplicialRightConeDiagram.app K
  let v := simplicialRightConeVertex K
  have hq_f : IsCartesianFibration (pullback.snd q f) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q f) hq
  let : (cartesianSections q : SSet.{v}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq
  let : (cartesianSections (pullback.snd q j) : SSet.{v}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hp
  let : (cartesianSections (pullback.snd q f) : SSet.{v}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq_f
  let : (pullback q (SSet.const (j.app (op ⦋0⦌) v))).Quasicategory :=
    PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hq _
  let b₁ := cartesianSectionsRestriction (pullback.snd q j) hp i ≫
    (cartesianSectionsIteratedPullbackIso q j i f hf).hom
  have hb₁ : categoricalEquivalences b₁ :=
    categoricalEquivalences.comp_mem _ _ hres (categoricalEquivalences.of_isIso _)
  have hcomp : cartesianSectionsRestriction q hq j ≫ b₁ =
      cartesianSectionsRestriction q hq f :=
    cartesianSectionsRestriction_comp q hq j i f hf hp
  let ev_j := cartesianSectionsEvaluation (pullback.snd q j) v
  let b₂ := ev_j ≫ (strictFiberPullbackIso q j v).hom
  have hev_j : categoricalEquivalences ev_j :=
    categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_cartesianSectionsEvaluation_simplicialRightConeVertex
        (pullback.snd q j) hp)
  have hb₂ : categoricalEquivalences b₂ :=
    categoricalEquivalences.comp_mem _ _ hev_j (categoricalEquivalences.of_isIso _)
  have hev_eq : cartesianSectionsRestriction q hq j ≫ b₂ =
      cartesianSectionsEvaluation q (j.app (op ⦋0⦌) v) :=
    cartesianSectionsRestriction_comp_evaluation q hq j v
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse b₁).1 hb₁
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨b₁, hs₂, hs₁⟩
  refine ⟨s ≫ b₂, categoricalEquivalences.comp_mem _ _ hs hb₂, ?_⟩
  rw [← hcomp, Category.assoc, ← Category.assoc b₁ s b₂]
  have h1 : AreHomotopic (b₁ ≫ s) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁
  have h2 := (h1.comp_right b₂).comp_left (cartesianSectionsRestriction q hq j)
  simpa only [Category.id_comp, Category.assoc, hev_eq] using h2

/-- Under the hypotheses of `exists_equivalence_cartesianSectionsRestriction_evaluation`,
evaluation at `s₀` agrees with restriction along `f` up to a categorical
equivalence on the codomain (preserving the actual map out of
`cartesianSections q`). -/
private theorem exists_equivalence_cartesianSectionsEvaluation_restriction
    {Z S K : SSet.{v}} (q : Z ⟶ S) (hq : IsCartesianFibration q)
    (j : simplicialRightCone K ⟶ S) (f : K ⟶ S)
    (hf : simplicialRightConeDiagram.app K ≫ j = f)
    (s₀ : S _⦋0⦌) (hs₀ : j.app (op ⦋0⦌) (simplicialRightConeVertex K) = s₀)
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp (simplicialRightConeDiagram.app K))) :
    ∃ e : pullback q (SSet.const s₀) ⟶ (cartesianSections (pullback.snd q f) : SSet.{v}),
      categoricalEquivalences e ∧
      AreHomotopic (cartesianSectionsEvaluation q s₀ ≫ e)
        (cartesianSectionsRestriction q hq f) := by
  have hq_f : IsCartesianFibration (pullback.snd q f) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q f) hq
  let : (cartesianSections (pullback.snd q f) : SSet.{v}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq_f
  let : (pullback q (SSet.const s₀)).Quasicategory :=
    PresentableSectionLocalization.quasicategory_strictFiber_of_isCartesianFibration hq s₀
  obtain ⟨e, he, hhom⟩ :=
    exists_equivalence_cartesianSectionsRestriction_evaluation q hq j f hf s₀ hs₀ hp hres
  obtain ⟨e', he'₁, he'₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have he' : categoricalEquivalences e' :=
    (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, he'₂, he'₁⟩
  refine ⟨e', he', ?_⟩
  have h1 : AreHomotopic (cartesianSectionsEvaluation q s₀ ≫ e')
      (cartesianSectionsRestriction q hq f ≫ e ≫ e') := by
    simpa only [Category.assoc] using hhom.symm.comp_right e'
  have h2 : AreHomotopic (cartesianSectionsRestriction q hq f ≫ e ≫ e')
      (cartesianSectionsRestriction q hq f) := by
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he'₁).comp_left
      (cartesianSectionsRestriction q hq f)
    simpa only [Category.comp_id] using h
  exact h1.trans h2

/-- Under the hypotheses of `exists_equivalence_cartesianSectionsRestriction_evaluation`,
restriction along `f` is equivalent as a functor to evaluation at `s₀`. -/
private theorem areEquivalentFunctors_cartesianSectionsRestriction_evaluation
    {Z S K : SSet.{v}} (q : Z ⟶ S) (hq : IsCartesianFibration q)
    (j : simplicialRightCone K ⟶ S) (f : K ⟶ S)
    (hf : simplicialRightConeDiagram.app K ≫ j = f)
    (s₀ : S _⦋0⦌) (hs₀ : j.app (op ⦋0⦌) (simplicialRightConeVertex K) = s₀)
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp (simplicialRightConeDiagram.app K))) :
    AreEquivalentFunctors
      (cartesianSectionsRestriction q hq f)
      (cartesianSectionsEvaluation q s₀) := by
  obtain ⟨e, he, hhom⟩ :=
    exists_equivalence_cartesianSectionsRestriction_evaluation q hq j f hf s₀ hs₀ hp hres
  exact ⟨𝟙 _, e, categoricalEquivalences.id_mem _, he, by simpa using hhom⟩

end ConeComparison

/-! ### Specialization to the terminal shift on `Base` -/

section ShiftSpecialization

/-- For a Cartesian fibration `q : Z ⟶ Base` and `j : Base▷ ⟶ Base` with
`simplicialRightConeDiagram.app Base ≫ j = shift`, restricting along `j` and
then along `simplicialRightConeDiagram.app Base` agrees with restricting along
`shift` up to the canonical pullback comparison isomorphism on section spaces. -/
private theorem cartesianSectionsRestriction_shift_comp
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hp : IsCartesianFibration (pullback.snd q j)) :
    cartesianSectionsRestriction q hq j ≫
        cartesianSectionsRestriction (pullback.snd q j) hp
          (simplicialRightConeDiagram.app Base.{u + 2}) ≫
        (cartesianSectionsIteratedPullbackIso q j
          (simplicialRightConeDiagram.app Base.{u + 2}) shift hj).hom =
      cartesianSectionsRestriction q hq shift :=
  cartesianSectionsRestriction_comp q hq j
    (simplicialRightConeDiagram.app Base.{u + 2}) shift hj hp

/-- Identifying `cartesianSectionsRestriction q hq shift` with
`cartesianSectionsEvaluation q zeroVertex` via a categorical equivalence on the
codomain, keeping the actual map out of `cartesianSections q`. -/
private theorem exists_equivalence_cartesianSectionsRestriction_shift_evaluation
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hv : j.app (op ⦋0⦌) (simplicialRightConeVertex Base.{u + 2}) = zeroVertex.{u})
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp
        (simplicialRightConeDiagram.app Base.{u + 2}))) :
    ∃ e : (cartesianSections (pullback.snd q shift) : SSet.{u + 2}) ⟶
        pullback q (SSet.const zeroVertex.{u}),
      categoricalEquivalences e ∧
      AreHomotopic (cartesianSectionsRestriction q hq shift ≫ e)
        (cartesianSectionsEvaluation q zeroVertex.{u}) :=
  exists_equivalence_cartesianSectionsRestriction_evaluation q hq j shift hj
    zeroVertex.{u} hv hp hres

/-- Identifying `cartesianSectionsEvaluation q zeroVertex` with
`cartesianSectionsRestriction q hq shift` via a categorical equivalence on the
codomain, keeping the actual map out of `cartesianSections q`. -/
private theorem exists_equivalence_cartesianSectionsEvaluation_shift_restriction
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hv : j.app (op ⦋0⦌) (simplicialRightConeVertex Base.{u + 2}) = zeroVertex.{u})
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp
        (simplicialRightConeDiagram.app Base.{u + 2}))) :
    ∃ e : pullback q (SSet.const zeroVertex.{u}) ⟶
        (cartesianSections (pullback.snd q shift) : SSet.{u + 2}),
      categoricalEquivalences e ∧
      AreHomotopic (cartesianSectionsEvaluation q zeroVertex.{u} ≫ e)
        (cartesianSectionsRestriction q hq shift) :=
  exists_equivalence_cartesianSectionsEvaluation_restriction q hq j shift hj
    zeroVertex.{u} hv hp hres

/-- HTT Theorem 6.3.5.13 `(b″)`, p. 626: restriction to the shifted simplicial
object is equivalent as a functor to evaluation at `[0]`. -/
private theorem areEquivalentFunctors_cartesianSectionsRestriction_shift_evaluation
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hv : j.app (op ⦋0⦌) (simplicialRightConeVertex Base.{u + 2}) = zeroVertex.{u})
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp
        (simplicialRightConeDiagram.app Base.{u + 2}))) :
    AreEquivalentFunctors
      (cartesianSectionsRestriction q hq shift)
      (cartesianSectionsEvaluation q zeroVertex.{u}) :=
  areEquivalentFunctors_cartesianSectionsRestriction_evaluation q hq j shift hj
    zeroVertex.{u} hv hp hres

/-- Variant of `exists_equivalence_cartesianSectionsRestriction_shift_evaluation`
taking `simplicialRightConePoint.app Base ≫ j = SSet.const zeroVertex`. -/
private theorem exists_equivalence_cartesianSectionsRestriction_shift_evaluation_of_point
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hv : simplicialRightConePoint.app Base.{u + 2} ≫ j = SSet.const zeroVertex.{u})
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp
        (simplicialRightConeDiagram.app Base.{u + 2}))) :
    ∃ e : (cartesianSections (pullback.snd q shift) : SSet.{u + 2}) ⟶
        pullback q (SSet.const zeroVertex.{u}),
      categoricalEquivalences e ∧
      AreHomotopic (cartesianSectionsRestriction q hq shift ≫ e)
        (cartesianSectionsEvaluation q zeroVertex.{u}) :=
  exists_equivalence_cartesianSectionsRestriction_shift_evaluation q hq j hj
    (conePoint_app_eq_of_comp j zeroVertex.{u} hv) hp hres

/-- Variant of `exists_equivalence_cartesianSectionsEvaluation_shift_restriction`
taking `simplicialRightConePoint.app Base ≫ j = SSet.const zeroVertex`. -/
private theorem exists_equivalence_cartesianSectionsEvaluation_shift_restriction_of_point
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hv : simplicialRightConePoint.app Base.{u + 2} ≫ j = SSet.const zeroVertex.{u})
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp
        (simplicialRightConeDiagram.app Base.{u + 2}))) :
    ∃ e : pullback q (SSet.const zeroVertex.{u}) ⟶
        (cartesianSections (pullback.snd q shift) : SSet.{u + 2}),
      categoricalEquivalences e ∧
      AreHomotopic (cartesianSectionsEvaluation q zeroVertex.{u} ≫ e)
        (cartesianSectionsRestriction q hq shift) :=
  exists_equivalence_cartesianSectionsEvaluation_shift_restriction q hq j hj
    (conePoint_app_eq_of_comp j zeroVertex.{u} hv) hp hres

/-- Variant of `areEquivalentFunctors_cartesianSectionsRestriction_shift_evaluation`
taking `simplicialRightConePoint.app Base ≫ j = SSet.const zeroVertex`. -/
private theorem areEquivalentFunctors_cartesianSectionsRestriction_shift_evaluation_of_point
    {Z : SSet.{u + 2}} (q : Z ⟶ Base.{u + 2}) (hq : IsCartesianFibration q)
    (j : simplicialRightCone Base.{u + 2} ⟶ Base.{u + 2})
    (hj : simplicialRightConeDiagram.app Base.{u + 2} ≫ j = shift)
    (hv : simplicialRightConePoint.app Base.{u + 2} ≫ j = SSet.const zeroVertex.{u})
    (hp : IsCartesianFibration (pullback.snd q j))
    (hres : categoricalEquivalences
      (cartesianSectionsRestriction (pullback.snd q j) hp
        (simplicialRightConeDiagram.app Base.{u + 2}))) :
    AreEquivalentFunctors
      (cartesianSectionsRestriction q hq shift)
      (cartesianSectionsEvaluation q zeroVertex.{u}) :=
  areEquivalentFunctors_cartesianSectionsRestriction_shift_evaluation q hq j hj
    (conePoint_app_eq_of_comp j zeroVertex.{u} hv) hp hres

end ShiftSpecialization

end

end HigherToposTheory.ShiftSection
