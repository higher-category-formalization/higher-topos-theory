module

public import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryInnerFibration
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import LeanFormalizations.Quasicategories.CovariantMappingSimplex
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalence
public import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonGluing
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter4.CartesianPrismExtension
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing
import LeanFormalizations.Quasicategories.CovariantMappingSimplexBaseChangeDetection
import LeanFormalizations.Quasicategories.CovariantMappingSimplexInnerHorn
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryInnerFibration
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Cartesian lifting in relative fat undercategories

[HTT Proposition 4.2.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=262)
states that the postcomposition map is Cartesian and its Cartesian edges are
detected by the projection to the free edge. The proof uses the categorical
equivalence theorem for covariant mapping-simplex quasi-equivalences.

[HTT Remark 4.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=265)
allows universal categorical equivalences from covariant
mapping simplices on the actual parameter pullbacks. The lifting argument
uses those comparisons on the simplex and its horns, and Proposition 3.3.1.7
supplies categorical lifting over the original simplicial base. For a
constant shape, the comparisons can be chosen to be the isomorphisms between
the mapping simplices of constant diagrams and the parameter pullbacks.
-/

public section

open CategoryTheory Limits MorphismProperty SSet MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option maxHeartbeats 600000 in
private theorem exists_lift_of_categoricalComparison
    {A' A B' B X Y : SSet.{u}} {i' : A' ⟶ B'} [Mono i'] {i : A ⟶ B} [Mono i]
    {a : A' ⟶ A} {b : B' ⟶ B} (w : a ≫ i = i' ≫ b)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    {q : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f i q g) (lift : B' ⟶ X) (h₁ : i' ≫ lift = a ≫ f)
    (h₂ : lift ≫ q = b ≫ g)
    (hq : categoricalFibrations q) :
    ∃ l : B ⟶ X, i ≫ l = f ∧ l ≫ q = g := by
  let m := pushout.desc i b w
  let F := pushout.desc f lift h₁.symm
  let d := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp m
  have hm : categoricalEquivalences m := by
    have he := categoricalEquivalences_of_isPushout_of_mono
      (IsPushout.of_hasPushout a i') ha
    apply categoricalEquivalences.of_precomp (pushout.inr a i') m he
    simpa [m] using hb
  have hc : categoricalEquivalences d.i := by
    apply categoricalEquivalences.of_postcomp d.i d.p (categoricalEquivalence_of_rlp_monomorphisms d.hp)
    rwa [d.fac]
  let s₀ : A ⟶ d.Z := pushout.inl a i' ≫ d.i
  let secSq : CommSq s₀ i d.p (𝟙 B) :=
    ⟨by
      change (pushout.inl a i' ≫ d.i) ≫ d.p = _
      rw [Category.comp_id, Category.assoc, d.fac, pushout.inl_desc]⟩
  obtain ⟨sec⟩ := ((d.hp i (inferInstance : Mono i)).sq_hasLift secSq).exists_lift
  let liftSq : CommSq F d.i q (d.p ≫ g) :=
    ⟨by
      rw [← Category.assoc, d.fac]
      apply pushout.hom_ext
      · simpa [F, m] using sq.w
      · simpa [F, m] using h₂⟩
  obtain ⟨lift'⟩ := ((hq d.i ⟨d.hi, hc⟩).sq_hasLift liftSq).exists_lift
  refine ⟨sec.l ≫ lift'.l, ?_, ?_⟩
  · rw [← Category.assoc, sec.fac_left]
    change (pushout.inl a i' ≫ d.i) ≫ lift'.l = f
    rw [Category.assoc, lift'.fac_left, pushout.inl_desc]
  · rw [Category.assoc, lift'.fac_right, ← Category.assoc, sec.fac_right, Category.id_comp]

/-- A lift through a Cartesian fibration descends along categorical
equivalences of a diagram of monomorphisms. This is the relative cylinder
application of HTT Proposition A.2.3.1. -/
theorem exists_lift_cartesianFibration_of_categoricalComparison
    {A' A B' B X Y : SSet.{u}} {i' : A' ⟶ B'} [Mono i'] {i : A ⟶ B} [Mono i]
    {a : A' ⟶ A} {b : B' ⟶ B} (w : a ≫ i = i' ≫ b)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    {q : X ⟶ Y} (hq : IsCartesianFibration q)
    {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f i q g)
    (lift : B' ⟶ X) (h₁ : i' ≫ lift = a ≫ f) (h₂ : lift ≫ q = b ≫ g) :
    ∃ l : B ⟶ X, i ≫ l = f ∧ l ≫ q = g := by
  exact exists_lift_of_categoricalComparison w ha hb sq lift h₁ h₂
    hq.categoricalFibrations_of_arbitrary_base

noncomputable section

open CartesianMonoidalCategory (lift lift_snd_assoc)

/-- The comparison on each actual parameter pullback is a categorical equivalence
after pullback along every simplicial set over the standard simplex. -/
@[expose] def ParametrizedFatUndercategory.HasUniversalMappingSimplexComparisons {S : SSet.{u}}
    (K : Over S) : Prop :=
  ∀ (n : ℕ) (β : (Δ[n] : SSet.{u}) ⟶ S),
    ∃ (D : Fin (n + 1) ⥤ SSet.{u}) (f : covariantMappingSimplex D ⟶
        RelativeFatJoin.pairs K (Over.mk β))
      (overBase : f ≫ RelativeFatJoin.second K (Over.mk β) = covariantMappingSimplexProjection D),
      ∀ T : Over (Δ[n] : SSet.{u}),
        categoricalEquivalences ((simplicialPullbackComparisonNatTrans f overBase).app T)

private theorem categoricalEquivalences_of_all_baseChanges {X Y Z : SSet.{u}}
    {p : X ⟶ Z} {r : Y ⟶ Z} {f : X ⟶ Y} {overBase : f ≫ r = p}
    (h : ∀ T : Over Z, categoricalEquivalences
      ((simplicialPullbackComparisonNatTrans f overBase).app T)) :
    categoricalEquivalences f := by
  let T := Over.mk (𝟙 Z)
  have hc := categoricalEquivalences.comp_mem _ _ (h T)
    (categoricalEquivalences.of_isIso (pullback.snd (𝟙 Z) r))
  change categoricalEquivalences (_ ≫ pullback.snd T.hom r) at hc
  rw [simplicialPullbackComparisonNatTrans_app_snd f overBase T] at hc
  exact categoricalEquivalences.of_precomp (pullback.snd (𝟙 Z) p) f
    (categoricalEquivalences.of_isIso _) hc

namespace RelativeFatJoin

private abbrev prismPushout {A B : SSet.{u}} (i : A ⟶ B) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i (boundary 1).ι

private theorem boundaryCylinder_ext {A Z : SSet.{u}}
    {f g : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ Z}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (a : A.obj d) (v : Fin 2),
      f.app d (a, boundaryEndpointSimplex v) = g.app d (a, boundaryEndpointSimplex v)) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, z⟩
  rw [boundaryOne_is_endpoint z]
  exact h d a _

private theorem boundaryOneFamily_restrict {A B X : SSet.{u}} (i : A ⟶ B)
    (side : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (f₀ f₁ : B ⟶ X)
    (h₀ : SSet.ι₀ ≫ side = i ≫ f₀) (h₁ : SSet.ι₁ ≫ side = i ≫ f₁) :
    (i ▷ (∂Δ[1] : SSet.{u})) ≫ boundaryOneFamily f₀ f₁ =
      (A ◁ (boundary 1).ι) ≫ side := by
  apply boundaryCylinder_ext
  intro d a v
  change (boundaryOneFamily f₀ f₁).app d (i.app d a, boundaryEndpointSimplex v) =
    side.app d (a, (boundaryEndpointSimplex v).val)
  rw [boundaryOneFamily_app_endpoint]
  fin_cases v
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) a).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a).symm

private theorem eq_boundaryOneFamily {B X : SSet.{u}} (f : B ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (f₀ f₁ : B ⟶ X) (h₀ : SSet.ι₀ ≫ f = f₀) (h₁ : SSet.ι₁ ≫ f = f₁) :
    (B ◁ (boundary 1).ι) ≫ f = boundaryOneFamily f₀ f₁ := by
  simpa only [Category.id_comp, id_whiskerRight] using
    (boundaryOneFamily_restrict (𝟙 B) f f₀ f₁
      (h₀.trans (Category.id_comp _).symm) (h₁.trans (Category.id_comp _).symm)).symm

private theorem boundaryOneFamily_comp {A X Y : SSet.{u}} (f₀ f₁ : A ⟶ X) (q : X ⟶ Y) :
    boundaryOneFamily f₀ f₁ ≫ q = boundaryOneFamily (f₀ ≫ q) (f₁ ≫ q) := by
  apply boundaryCylinder_ext
  intro d a v
  change q.app d ((boundaryOneFamily f₀ f₁).app d (a, boundaryEndpointSimplex v)) =
    (boundaryOneFamily (f₀ ≫ q) (f₁ ≫ q)).app d (a, boundaryEndpointSimplex v)
  rw [boundaryOneFamily_app_endpoint, boundaryOneFamily_app_endpoint]
  split <;> rfl

private theorem exists_cylinderLift {A B X Y : SSet.{u}} {i : A ⟶ B} {q : X ⟶ Y}
    (side : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (f₀ f₁ : B ⟶ X)
    (g : B ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (hside : side ≫ q = (i ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = i ≫ f₀) (h₁ : SSet.ι₁ ≫ side = i ≫ f₁)
    (hg₀ : SSet.ι₀ ≫ g = f₀ ≫ q) (hg₁ : SSet.ι₁ ≫ g = f₁ ≫ q)
    (P : (curriedTensor SSet.{u}).PushoutObjObj i (boundary 1).ι)
    (h : ∀ top : P.pt ⟶ X, P.inl ≫ top = boundaryOneFamily f₀ f₁ → P.inr ≫ top = side →
      ∀ w : top ≫ q = P.ι ≫ g, (CommSq.mk w).HasLift) :
    ∃ f : B ⊗ (Δ[1] : SSet.{u}) ⟶ X, (i ▷ Δ[1]) ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = f₁ := by
  let top := P.isPushout.desc (boundaryOneFamily f₀ f₁) side
    (boundaryOneFamily_restrict i side f₀ f₁ h₀ h₁)
  let sq : CommSq top P.ι q g := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc P.inl, P.inl_ι]
      rw [boundaryOneFamily_comp]
      exact (eq_boundaryOneFamily g _ _ hg₀ hg₁).symm
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc P.inr, P.inr_ι]
      exact hside⟩
  obtain ⟨f⟩ := (h top (P.isPushout.inl_desc ..) (P.isPushout.inr_desc ..) sq.w).exists_lift
  have hends : (B ◁ (boundary 1).ι) ≫ f.l = boundaryOneFamily f₀ f₁ := by
    change ((curriedTensor SSet.{u}).obj B).map (boundary 1).ι ≫ f.l = _
    rw [← P.inl_ι, Category.assoc, f.fac_left, P.isPushout.inl_desc]
  have hs : (i ▷ (Δ[1] : SSet.{u})) ≫ f.l = side := by
    change ((curriedTensor SSet.{u}).map i).app (Δ[1] : SSet.{u}) ≫ f.l = side
    rw [← P.inr_ι, Category.assoc, f.fac_left, P.isPushout.inr_desc]
  refine ⟨f.l, hs, f.fac_right, ?_, ?_⟩
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun e : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ X ↦
      e.app d (a, boundaryEndpointSimplex 0)) hends).trans (boundaryOneFamily_app_endpoint f₀ f₁ 0 a)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun e : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ X ↦
      e.app d (a, boundaryEndpointSimplex 1)) hends).trans (boundaryOneFamily_app_endpoint f₀ f₁ 1 a)

private theorem boundaryOneFamily_whisker {A B X : SSet.{u}} (a : A ⟶ B) (f₀ f₁ : B ⟶ X) :
    (a ▷ (∂Δ[1] : SSet.{u})) ≫ boundaryOneFamily f₀ f₁ =
      boundaryOneFamily (a ≫ f₀) (a ≫ f₁) := by
  apply boundaryCylinder_ext
  intro d x v
  change (boundaryOneFamily f₀ f₁).app d (a.app d x, boundaryEndpointSimplex v) =
    (boundaryOneFamily (a ≫ f₀) (a ≫ f₁)).app d (x, boundaryEndpointSimplex v)
  rw [boundaryOneFamily_app_endpoint, boundaryOneFamily_app_endpoint]
  split <;> rfl

set_option maxHeartbeats 600000 in
private theorem exists_cylinderLift_of_categoricalComparison
    {A' A B' B X Y : SSet.{u}} {i' : A' ⟶ B'} [Mono i'] {i : A ⟶ B} [Mono i]
    {a : A' ⟶ A} {b : B' ⟶ B} (w : a ≫ i = i' ≫ b)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    {q : X ⟶ Y} (hq : IsCartesianFibration q)
    (side : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (f₀ f₁ : B ⟶ X)
    (g : B ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (hs : side ≫ q = (i ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = i ≫ f₀) (h₁ : SSet.ι₁ ≫ side = i ≫ f₁)
    (hg₀ : SSet.ι₀ ≫ g = f₀ ≫ q) (hg₁ : SSet.ι₁ ≫ g = f₁ ≫ q)
    (f' : B' ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hs' : (i' ▷ Δ[1]) ≫ f' = (a ▷ Δ[1]) ≫ side)
    (hg' : f' ≫ q = (b ▷ Δ[1]) ≫ g)
    (h₀' : SSet.ι₀ ≫ f' = b ≫ f₀) (h₁' : SSet.ι₁ ≫ f' = b ≫ f₁) :
    ∃ f : B ⊗ (Δ[1] : SSet.{u}) ⟶ X, (i ▷ Δ[1]) ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = f₁ := by
  let P := prismPushout i
  let P' := prismPushout i'
  apply exists_cylinderLift side f₀ f₁ g hs h₀ h₁ hg₀ hg₁ P
  intro top hl hr wt
  let E := (∂Δ[1] : SSet.{u})
  let e := (boundary 1).ι
  have w₀ : (i' ▷ E) ≫ (b ▷ E) = (a ▷ E) ≫ (i ▷ E) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, w]
  have w₁ : (A' ◁ e) ≫ (a ▷ (Δ[1] : SSet.{u})) = (a ▷ E) ≫ (A ◁ e) :=
    (whisker_exchange a e).symm
  let c : P'.pt ⟶ P.pt := pushout.map (i' ▷ E) (A' ◁ e) (i ▷ E) (A ◁ e)
    (b ▷ E) (a ▷ Δ[1]) (a ▷ E) w₀ w₁
  let : Mono (i' ▷ E) := inferInstanceAs (Mono ((tensorRight E).map i'))
  let : Mono (i ▷ E) := inferInstanceAs (Mono ((tensorRight E).map i))
  have hc : categoricalEquivalences c :=
    categoricalEquivalences_pushout_map_of_mono_left _ _ _ _ _ _ _ w₀ w₁
      (ha.whiskerRight E) (hb.whiskerRight E) (ha.whiskerRight Δ[1])
  have hlc : P'.inl ≫ c = (b ▷ E) ≫ P.inl := by
    change pushout.inl (i' ▷ E) (A' ◁ e) ≫ pushout.desc
      ((b ▷ E) ≫ pushout.inl (i ▷ E) (A ◁ e))
      ((a ▷ (Δ[1] : SSet.{u})) ≫ pushout.inr (i ▷ E) (A ◁ e)) _ = _
    exact pushout.inl_desc _ _ _
  have hrc : P'.inr ≫ c = (a ▷ Δ[1]) ≫ P.inr := by
    change pushout.inr (i' ▷ E) (A' ◁ e) ≫ pushout.desc
      ((b ▷ E) ≫ pushout.inl (i ▷ E) (A ◁ e))
      ((a ▷ (Δ[1] : SSet.{u})) ≫ pushout.inr (i ▷ E) (A ◁ e)) _ = _
    exact pushout.inr_desc _ _ _
  have wc : c ≫ P.ι = P'.ι ≫ (b ▷ Δ[1]) := by
    apply P'.hom_ext
    · rw [← Category.assoc, hlc, Category.assoc, P.inl_ι, ← Category.assoc, P'.inl_ι]
      exact whisker_exchange b e
    · rw [← Category.assoc, hrc, Category.assoc, P.inr_ι, ← Category.assoc, P'.inr_ι]
      change (a ▷ _) ≫ (i ▷ _) = (i' ▷ _) ≫ (b ▷ _)
      rw [← comp_whiskerRight, ← comp_whiskerRight, w]
  have htop : P'.ι ≫ f' = c ≫ top := by
    apply P'.hom_ext
    · rw [← Category.assoc, P'.inl_ι, ← Category.assoc, hlc, Category.assoc, hl]
      change (B' ◁ (boundary 1).ι) ≫ f' = _
      rw [boundaryOneFamily_whisker b f₀ f₁]
      exact eq_boundaryOneFamily f' _ _ h₀' h₁'
    · rw [← Category.assoc, P'.inr_ι, ← Category.assoc, hrc, Category.assoc, hr]
      exact hs'
  have : Mono P'.ι := mono_pushoutProduct P'
  have : Mono P.ι := mono_pushoutProduct P
  obtain ⟨f, hf, hf'⟩ := exists_lift_cartesianFibration_of_categoricalComparison
    (i' := P'.ι) (i := P.ι) wc hc
    (hb.whiskerRight Δ[1]) hq (CommSq.mk wt) f' htop hg'
  exact CommSq.HasLift.mk' ⟨f, hf, hf'⟩

private abbrev lastHorn (n : ℕ) := horn.{u} (n + 1) (Fin.last (n + 1))

private abbrev weightedLastHornPrism (T : SSet.{u}) (n : ℕ) :
    (curriedTensor SSet.{u}).PushoutObjObj (T ◁ (lastHorn n).ι) (boundary 1).ι := by
  let H := lastHorn.{u} n
  let B := boundary.{u} 1
  let V := H.unionProd B
  exact
    { pt := T ⊗ (V : SSet.{u})
      inl := (α_ T Δ[n + 1] (B : SSet.{u})).hom ≫ (T ◁ Subcomplex.unionProd.ι₁ H B)
      inr := (α_ T (H : SSet.{u}) Δ[1]).hom ≫ (T ◁ Subcomplex.unionProd.ι₂ H B)
      isPushout := by
        have square := (Subcomplex.unionProd.isPushout H B).map (tensorLeft T)
        refine square.of_iso' (α_ T (H : SSet.{u}) (B : SSet.{u}))
          (α_ T Δ[n + 1] (B : SSet.{u})) (α_ T (H : SSet.{u}) Δ[1]) (Iso.refl _) ?_ ?_ ?_ ?_
        · exact (associator_naturality_middle T H.ι (B : SSet.{u})).symm
        · exact (associator_naturality_right T (H : SSet.{u}) B.ι).symm
        · simp
        · simp
      ι := (T ◁ V.ι) ≫ (α_ T Δ[n + 1] Δ[1]).inv
      inl_ι := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc]
        change (α_ T Δ[n + 1] (B : SSet.{u})).hom ≫
          (T ◁ (Subcomplex.unionProd.ι₁ H B ≫ (H.unionProd B).ι)) ≫ _ = _
        rw [Subcomplex.unionProd.ι₁_ι]
        rw [reassoc_of% (associator_naturality_right T Δ[n + 1] B.ι).symm, Iso.hom_inv_id,
          Category.comp_id]
        rfl
      inr_ι := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc]
        change (α_ T (H : SSet.{u}) Δ[1]).hom ≫
          (T ◁ (Subcomplex.unionProd.ι₂ H B ≫ (H.unionProd B).ι)) ≫ _ = _
        rw [Subcomplex.unionProd.ι₂_ι]
        rw [reassoc_of% (associator_naturality_middle T H.ι Δ[1]).symm, Iso.hom_inv_id,
          Category.comp_id]
        rfl }

private def boundaryTerminal (T : SSet.{u}) : T ⟶ T ⊗ (∂Δ[1] : SSet.{u}) :=
  lift (𝟙 T) (SSet.const (boundaryEndpointSimplex (d := op ⦋0⦌) 1))

private theorem boundaryTerminal_ι (T : SSet.{u}) :
    boundaryTerminal T ≫ (T ◁ (boundary 1).ι) = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [boundaryTerminal]
  · change (SSet.const (boundaryEndpointSimplex (d := op ⦋0⦌) 1) : T ⟶ _) ≫
      (boundary 1).ι = SSet.const (stdSimplex.obj₀Equiv.symm 1)
    rw [SSet.const_comp]
    rfl

private theorem boundaryTerminal_comp_family {T X : SSet.{u}} (f₀ f₁ : T ⟶ X) :
    boundaryTerminal T ≫ boundaryOneFamily f₀ f₁ = f₁ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  change (boundaryOneFamily f₀ f₁).app d (t, boundaryEndpointSimplex 1) = f₁.app d t
  simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using boundaryOneFamily_app_endpoint f₀ f₁ 1 t

private theorem weightedFinalEdge_eq {T : SSet.{u}} (n : ℕ) (a : T _⦋0⦌) :
    lift (SSet.const a) (lastHornBoundaryPrismEdge n) =
      lift (SSet.const a) (MarkedSSet.finalEdge n) ≫ boundaryTerminal (T ⊗ Δ[n + 1]) ≫
        (weightedLastHornPrism T n).inl := by
  let P := weightedLastHornPrism T n
  have : Mono P.ι := by
    change Mono ((T ◁ (lastHornBoundaryPrism (n + 1)).ι) ≫ (α_ T Δ[n + 1] Δ[1]).inv)
    let : Mono (T ◁ (lastHornBoundaryPrism (n + 1)).ι) :=
      inferInstanceAs (Mono ((tensorLeft T).map (lastHornBoundaryPrism (n + 1)).ι))
    infer_instance
  apply (cancel_mono P.ι).1
  have h := P.inl_ι
  change lift (SSet.const a) (lastHornBoundaryPrismEdge n) ≫
        ((T ◁ (lastHornBoundaryPrism (n + 1)).ι) ≫ (α_ T Δ[n + 1] Δ[1]).inv) =
    lift (SSet.const a) (MarkedSSet.finalEdge n) ≫ boundaryTerminal (T ⊗ Δ[n + 1]) ≫ P.inl ≫ P.ι
  rw [h]
  change _ = _ ≫ boundaryTerminal (T ⊗ Δ[n + 1]) ≫ ((T ⊗ Δ[n + 1]) ◁ (boundary 1).ι)
  rw [boundaryTerminal_ι]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

/-- The corrected last-horn prism lemma in the associate tensor convention.
The only required Cartesian edges are on the filled free endpoint. -/
private theorem exists_weightedLastHornCylinderLift
    {T X Y : SSet.{u}} {q : X ⟶ Y} (hq : IsCartesianFibration q) (n : ℕ)
    (side : (T ⊗ (lastHorn n : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (f₀ f₁ : T ⊗ (Δ[n + 1] : SSet.{u}) ⟶ X)
    (g : (T ⊗ (Δ[n + 1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (hside : side ≫ q = ((T ◁ (lastHorn n).ι) ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = (T ◁ (lastHorn n).ι) ≫ f₀)
    (h₁ : SSet.ι₁ ≫ side = (T ◁ (lastHorn n).ι) ≫ f₁)
    (hg₀ : SSet.ι₀ ≫ g = f₀ ≫ q) (hg₁ : SSet.ι₁ ≫ g = f₁ ≫ q)
    (hf : ∀ a : T _⦋0⦌, IsCartesianEdge q
      (lift (SSet.const a) (MarkedSSet.finalEdge n) ≫ f₁)) :
    ∃ f : (T ⊗ (Δ[n + 1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      ((T ◁ (lastHorn n).ι) ▷ Δ[1]) ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = f₁ := by
  let P := weightedLastHornPrism T n
  apply exists_cylinderLift side f₀ f₁ g hside h₀ h₁ hg₀ hg₁ P
  intro top hl _ w
  have hmark (a : T _⦋0⦌) :
      IsCartesianEdge q (lift (SSet.const a) (lastHornBoundaryPrismEdge n) ≫ top) := by
    have he := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ P.pt ↦ f ≫ top) (weightedFinalEdge_eq n a)
    rw [he, Category.assoc, Category.assoc, hl, boundaryTerminal_comp_family]
    exact hf a
  let g' := (α_ T Δ[n + 1] Δ[1]).inv ≫ g
  have hw : top ≫ q = T ◁ (lastHornBoundaryPrism (n + 1)).ι ≫ g' := by
    change top ≫ q = ((T ◁ (lastHornBoundaryPrism (n + 1)).ι) ≫ (α_ T Δ[n + 1] Δ[1]).inv) ≫ g at w
    simpa only [Category.assoc] using w
  obtain ⟨c, hc, hcg⟩ := exists_lift_lastHornBoundaryPrism hq n top g' hw hmark
  refine CommSq.HasLift.mk' ⟨(α_ T Δ[n + 1] Δ[1]).hom ≫ c, ?_, ?_⟩
  · change ((T ◁ (lastHornBoundaryPrism (n + 1)).ι) ≫ (α_ T Δ[n + 1] Δ[1]).inv) ≫
      (α_ T Δ[n + 1] Δ[1]).hom ≫ c = top
    rwa [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, hcg, Iso.hom_inv_id_assoc]

private theorem exists_cylinderLift_of_pushout
    {A' A B' B X Y : SSet.{u}} {j : A' ⟶ B'} {i : A ⟶ B} {k : A' ⟶ A} {b : B' ⟶ B}
    (P : IsPushout k j i b) {q : X ⟶ Y}
    (side : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (f₀ f₁ : B ⟶ X)
    (g : B ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (hside : side ≫ q = (i ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = i ≫ f₀) (h₁ : SSet.ι₁ ≫ side = i ≫ f₁)
    (f' : B' ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hside' : (j ▷ Δ[1]) ≫ f' = (k ▷ Δ[1]) ≫ side)
    (hf' : f' ≫ q = (b ▷ Δ[1]) ≫ g)
    (h₀' : SSet.ι₀ ≫ f' = b ≫ f₀) (h₁' : SSet.ι₁ ≫ f' = b ≫ f₁) :
    ∃ f : B ⊗ (Δ[1] : SSet.{u}) ⟶ X, (i ▷ Δ[1]) ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = f₁ := by
  let Q := P.map (tensorRight (Δ[1] : SSet.{u}))
  let f := Q.desc side f' hside'.symm
  have hA : (i ▷ (Δ[1] : SSet.{u})) ≫ f = side := Q.inl_desc _ _ _
  have hB : (b ▷ (Δ[1] : SSet.{u})) ≫ f = f' := Q.inr_desc _ _ _
  refine ⟨f, hA, ?_, ?_, ?_⟩
  · apply Q.hom_ext
    · change (i ▷ Δ[1]) ≫ f ≫ q = _
      rw [← Category.assoc, hA]
      exact hside
    · change (b ▷ Δ[1]) ≫ f ≫ q = _
      rw [← Category.assoc, hB]
      exact hf'
  · exact P.hom_ext (by rw [← SSet.ι₀_comp_assoc, hA, h₀])
      (by rw [← SSet.ι₀_comp_assoc, hB, h₀'])
  · exact P.hom_ext (by rw [← SSet.ι₁_comp_assoc, hA, h₁])
      (by rw [← SSet.ι₁_comp_assoc, hB, h₁'])

/-- The last-horn cylinder filler for the actual covariant mapping simplex.
The map on the upper endpoint is induced from its projection, so the critical
edge on the initial product is sent to the specified Cartesian edge of the
free simplex. The corrected HTT prism lemma fills that single product. -/
private theorem exists_cylinderLift_covariantMappingSimplex_lastHorn
    {n : ℕ} (D : Fin (n + 2) ⥤ SSet.{u}) {X Y : SSet.{u}} {q : X ⟶ Y}
    (hq : IsCartesianFibration q)
    (side : pullback (covariantMappingSimplexProjection D) (lastHorn n).ι ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (f₀ : covariantMappingSimplex D ⟶ X) (r : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (g : covariantMappingSimplex D ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (hside : side ≫ q =
      (pullback.fst (covariantMappingSimplexProjection D) (lastHorn n).ι ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = pullback.fst _ _ ≫ f₀)
    (h₁ : SSet.ι₁ ≫ side = pullback.fst _ _ ≫ covariantMappingSimplexProjection D ≫ r)
    (hg₀ : SSet.ι₀ ≫ g = f₀ ≫ q) (hg₁ : SSet.ι₁ ≫ g = covariantMappingSimplexProjection D ≫ r ≫ q)
    (hf : IsCartesianEdge q (MarkedSSet.finalEdge n ≫ r)) :
    ∃ f : covariantMappingSimplex D ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      (pullback.fst (covariantMappingSimplexProjection D) (lastHorn n).ι ▷ Δ[1]) ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = covariantMappingSimplexProjection D ≫ r := by
  have hface : stdSimplex.face {0}ᶜ ≤ Subcomplex.range (lastHorn n).ι := by
    intro d z hz
    exact ⟨⟨z, face_le_horn 0 (Fin.last (n + 1)) (by simp) d hz⟩, rfl⟩
  let P := isPushout_covariantMappingSimplex_of_face_zero_le_range D (lastHorn n).ι hface
  let b := covariantMappingSimplexInitialProductMap D
  let u := covariantMappingSimplexProductRestriction D (lastHorn n).ι
  have commute : u ≫ pullback.fst _ _ = (D.obj 0 ◁ (lastHorn n).ι) ≫ b := P.w
  let s := (u ▷ (Δ[1] : SSet.{u})) ≫ side
  let g' := (b ▷ (Δ[1] : SSet.{u})) ≫ g
  let z := covariantMappingSimplexProjection D ≫ r
  have hs : s ≫ q = ((D.obj 0 ◁ (lastHorn n).ι) ▷ Δ[1]) ≫ g' := by
    rw [Category.assoc, hside, ← comp_whiskerRight_assoc, commute, comp_whiskerRight_assoc]
  have hs₀ : SSet.ι₀ ≫ s = (D.obj 0 ◁ (lastHorn n).ι) ≫ (b ≫ f₀) := by
    rw [SSet.ι₀_comp_assoc, h₀, ← Category.assoc, commute, Category.assoc]
  have hs₁ : SSet.ι₁ ≫ s = (D.obj 0 ◁ (lastHorn n).ι) ≫ (b ≫ z) := by
    rw [SSet.ι₁_comp_assoc, h₁, ← Category.assoc, commute, Category.assoc]
  have hg'₀ : SSet.ι₀ ≫ g' = (b ≫ f₀) ≫ q := by rw [SSet.ι₀_comp_assoc, hg₀, Category.assoc]
  have hg'₁ : SSet.ι₁ ≫ g' = (b ≫ z) ≫ q := by
    simp only [g', z, SSet.ι₁_comp_assoc, hg₁, Category.assoc]
  have marked (a : (D.obj 0) _⦋0⦌) :
      IsCartesianEdge q (lift (SSet.const a) (MarkedSSet.finalEdge n) ≫ b ≫ z) := by
    change IsCartesianEdge q (lift (SSet.const a) (MarkedSSet.finalEdge n) ≫
      b ≫ covariantMappingSimplexProjection D ≫ r)
    rw [reassoc_of% covariantMappingSimplexInitialProductMap_projection D, lift_snd_assoc]
    exact hf
  obtain ⟨f', hf', hfg', he₀, he₁⟩ :=
    exists_weightedLastHornCylinderLift hq n s _ _ g' hs hs₀ hs₁ hg'₀ hg'₁ marked
  exact exists_cylinderLift_of_pushout P side f₀ z g hside h₀ h₁ f' hf' hfg' he₀ he₁

/-- The outer cylinder step of HTT 4.2.2.4 from a covariant mapping-simplex
comparison. The comparison is on the actual total space and last-horn
pullback. The corrected prism extension is performed on the initial product
of the mapping simplex, then transported to the original cylinder. -/
theorem exists_cylinderLift_lastHorn_of_covariantMappingSimplexComparison
    {n : ℕ} (D : Fin (n + 2) ⥤ SSet.{u})
    {A B X Y : SSet.{u}} {i : A ⟶ B} [Mono i]
    (p : B ⟶ (Δ[n + 1] : SSet.{u})) (b : covariantMappingSimplex D ⟶ B)
    (a : pullback (covariantMappingSimplexProjection D) (horn (n + 1) (Fin.last (n + 1))).ι ⟶ A)
    (overBase : b ≫ p = covariantMappingSimplexProjection D)
    (w : a ≫ i = pullback.fst _ _ ≫ b)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    {q : X ⟶ Y} (hq : IsCartesianFibration q)
    (side : A ⊗ (Δ[1] : SSet.{u}) ⟶ X) (f₀ : B ⟶ X) (r : (Δ[n + 1] : SSet.{u}) ⟶ X)
    (g : B ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (hs : side ≫ q = (i ▷ Δ[1]) ≫ g)
    (h₀ : SSet.ι₀ ≫ side = i ≫ f₀) (h₁ : SSet.ι₁ ≫ side = i ≫ p ≫ r)
    (hg₀ : SSet.ι₀ ≫ g = f₀ ≫ q) (hg₁ : SSet.ι₁ ≫ g = p ≫ r ≫ q)
    (hf : IsCartesianEdge q (MarkedSSet.finalEdge n ≫ r)) :
    ∃ f : B ⊗ (Δ[1] : SSet.{u}) ⟶ X, (i ▷ Δ[1]) ≫ f = side ∧ f ≫ q = g ∧
      SSet.ι₀ ≫ f = f₀ ∧ SSet.ι₁ ≫ f = p ≫ r := by
  let j := pullback.fst (covariantMappingSimplexProjection D) (lastHorn n).ι
  have : Mono j := (IsPullback.of_hasPullback _ _).mono_fst_of_mono
  let s := (a ▷ (Δ[1] : SSet.{u})) ≫ side
  let g' := (b ▷ (Δ[1] : SSet.{u})) ≫ g
  have hs' : s ≫ q = (j ▷ Δ[1]) ≫ g' := by
    rw [Category.assoc, hs, ← comp_whiskerRight_assoc, w, comp_whiskerRight_assoc]
  have h'₀ : SSet.ι₀ ≫ s = j ≫ (b ≫ f₀) := by
    rw [SSet.ι₀_comp_assoc, h₀, ← Category.assoc, w, Category.assoc]
  have h'₁ : SSet.ι₁ ≫ s = j ≫ covariantMappingSimplexProjection D ≫ r := by
    rw [SSet.ι₁_comp_assoc, h₁, ← Category.assoc, w, Category.assoc, ← Category.assoc b, overBase]
  have hg'₀ : SSet.ι₀ ≫ g' = (b ≫ f₀) ≫ q := by
    rw [SSet.ι₀_comp_assoc, hg₀, Category.assoc]
  have hg'₁ : SSet.ι₁ ≫ g' = covariantMappingSimplexProjection D ≫ r ≫ q := by
    rw [SSet.ι₁_comp_assoc, hg₁, ← Category.assoc b, overBase]
  obtain ⟨f', hs'', hg'', he₀, he₁⟩ :=
    exists_cylinderLift_covariantMappingSimplex_lastHorn D hq s (b ≫ f₀) r g' hs' h'₀ h'₁ hg'₀ hg'₁ hf
  exact exists_cylinderLift_of_categoricalComparison w ha hb hq side f₀ (p ≫ r) g hs h₀ h₁ hg₀
    (by simpa only [Category.assoc] using hg₁) f' hs'' hg'' he₀ (by rwa [← Category.assoc, overBase])

private theorem mono_pairsMapRight {S : SSet.{u}} (K : Over S) {A B : Over S}
    (i : A ⟶ B) [Mono i.left] : Mono (pairsMapRight K A i) := by
  constructor
  intro Z f g h
  apply pullback.hom_ext
  · simpa only [Category.assoc, pairsMapRight_first] using congrArg (· ≫ first K B) h
  · apply (cancel_mono i.left).1
    simpa only [Category.assoc, pairsMapRight_second] using congrArg (· ≫ second K B) h

private theorem exists_lift_mapRight_with_freeLeg
    {S : SSet.{u}} (K : Over S) {A B X Y : Over S} (i : A ⟶ B)
    (q : X ⟶ Y) (a : obj K A ⟶ X) (b : obj K B ⟶ Y)
    (w : a ≫ q = mapRight K A i ≫ b)
    (r : B ⟶ X) (hr : i ≫ r = inrOver K A ≫ a) (hr' : r ≫ q = inrOver K B ≫ b)
    (fill : ∀ (side : cylinder K A ⟶ X.left) (f₀ : pairs K B ⟶ X.left)
        (bottom : cylinder K B ⟶ Y.left),
      side ≫ q.left = (pairsMapRight K A i ▷ Δ[1]) ≫ bottom →
      SSet.ι₀ ≫ side = pairsMapRight K A i ≫ f₀ →
      SSet.ι₁ ≫ side = pairsMapRight K A i ≫ second K B ≫ r.left →
      SSet.ι₀ ≫ bottom = f₀ ≫ q.left →
      SSet.ι₁ ≫ bottom = second K B ≫ r.left ≫ q.left →
      ∃ c : cylinder K B ⟶ X.left,
        (pairsMapRight K A i ▷ Δ[1]) ≫ c = side ∧ c ≫ q.left = bottom ∧
          SSet.ι₀ ≫ c = f₀ ∧ SSet.ι₁ ≫ c = second K B ≫ r.left) :
    ∃ z : obj K B ⟶ X, mapRight K A i ≫ z = a ∧ z ≫ q = b ∧ inrOver K B ≫ z = r := by
  let side := middle K A ≫ a.left
  let bottom := middle K B ≫ b.left
  let left := inl K A ≫ a.left
  have hl : left ≫ q.left = inl K B ≫ b.left := by
    simpa only [Category.assoc, Over.comp_left, inlOver_mapRight_assoc, inlOver_left, left] using
      congrArg (fun e ↦ (inlOver K A ≫ e).left) w
  have hs : side ≫ q.left = (pairsMapRight K A i ▷ Δ[1]) ≫ bottom := by
    simpa only [Category.assoc, Over.comp_left, middleOver_mapRight_assoc, middleOver_left,
      cylinderMapRight_left, side, bottom] using congrArg (fun e ↦ (middleOver K A ≫ e).left) w
  have h₀ : SSet.ι₀ ≫ side = pairsMapRight K A i ≫ (first K B ≫ left) := by
    simp [side, left, ι₀_middle_assoc]
  have h₁ : SSet.ι₁ ≫ side = pairsMapRight K A i ≫ (second K B ≫ r.left) := by
    have e : i.left ≫ r.left = inr K A ≫ a.left := congrArg (·.left) hr
    simp [side, ι₁_middle_assoc, e]
  have hg₀ : SSet.ι₀ ≫ bottom = (first K B ≫ left) ≫ q.left := by
    rw [Category.assoc, hl]
    simp [bottom, ι₀_middle_assoc]
  have hg₁ : SSet.ι₁ ≫ bottom = (second K B ≫ r.left) ≫ q.left := by
    have e : r.left ≫ q.left = inr K B ≫ b.left := congrArg (·.left) hr'
    rw [Category.assoc, e]
    simp [bottom, ι₁_middle_assoc]
  obtain ⟨c, hcs, hcg, hc₀, hc₁⟩ := fill side _ bottom hs h₀ h₁ hg₀
    (by simpa only [Category.assoc] using hg₁)
  let z₀ := desc (X := K) (Y := B) left c r.left hc₀ hc₁
  have hqz : z₀ ≫ q.left = b.left := by
    apply hom_ext (X := K) (Y := B)
    · simpa [z₀] using hl
    · simpa [z₀] using hcg
    · simpa [z₀] using congrArg (·.left) hr'
  let z : obj K B ⟶ X := Over.homMk z₀ (by
    rw [← Over.w q, ← Category.assoc, hqz, Over.w b])
  refine ⟨z, ?_, Over.OverMorphism.ext hqz, ?_⟩
  · apply hom_ext_over (X := K) (Y := A)
    · apply Over.OverMorphism.ext
      simp [z, z₀, left]
    · apply Over.OverMorphism.ext
      simpa [z, z₀, side, Category.assoc] using hcs
    · apply Over.OverMorphism.ext
      simpa [z, z₀, Category.assoc] using congrArg (·.left) hr
  · apply Over.OverMorphism.ext
    simp [z, z₀]

/-- A lift of the prescribed free right leg extends to a lift on the
actual relative fat join when the inclusion of parameter pairs is a
categorical equivalence. -/
theorem exists_lift_mapRight_of_categoricalEquivalence_pairsMapRight
    {S : SSet.{u}} (K : Over S) {A B X Y : Over S} (i : A ⟶ B) [Mono i.left]
    (hi : categoricalEquivalences (pairsMapRight K A i))
    (q : X ⟶ Y) (hq : IsCartesianFibration q.left)
    (a : obj K A ⟶ X) (b : obj K B ⟶ Y) (w : a ≫ q = mapRight K A i ≫ b)
    (r : B ⟶ X) (hr : i ≫ r = inrOver K A ≫ a) (hr' : r ≫ q = inrOver K B ≫ b) :
    ∃ z : obj K B ⟶ X, mapRight K A i ≫ z = a ∧ z ≫ q = b ∧ inrOver K B ≫ z = r := by
  apply exists_lift_mapRight_with_freeLeg K i q a b w r hr hr'
  intro side f₀ bottom hs h₀ h₁ hg₀ hg₁
  let := mono_pairsMapRight K i
  let P := prismPushout (pairsMapRight K A i)
  have hc := categoricalAnodyneExtensions_pushoutObjObjι P (.inl hi)
  exact exists_cylinderLift side f₀ _ bottom hs h₀ h₁ hg₀
    (by simpa only [Category.assoc] using hg₁) P
    (fun _ _ _ w ↦ (hq.categoricalFibrations_of_arbitrary_base _ hc).sq_hasLift (CommSq.mk w))

/-- The last-horn step of HTT 4.2.2.4 on the actual relative fat join, given
a categorical comparison with a covariant mapping simplex on the parameter
pairs and their horn pullback. The prescribed Cartesian free leg is retained. -/
private theorem exists_lift_mapRight_lastHorn_of_comparison
    {S : SSet.{u}} (K : Over S)
    {n : ℕ} (D : Fin (n + 2) ⥤ SSet.{u}) (β : (Δ[n + 1] : SSet.{u}) ⟶ S)
    {A X Y : Over S} (i : A ⟶ Over.mk β) [Mono i.left]
    (compare : covariantMappingSimplex D ⟶ pairs K (Over.mk β))
    (compareHorn : pullback (covariantMappingSimplexProjection D)
      (horn (n + 1) (Fin.last (n + 1))).ι ⟶ pairs K A)
    (overBase : compare ≫ second K (Over.mk β) = covariantMappingSimplexProjection D)
    (square : compareHorn ≫ pairsMapRight K A i = pullback.fst _ _ ≫ compare)
    (hCompare : categoricalEquivalences compare) (hCompareHorn : categoricalEquivalences compareHorn)
    (q : X ⟶ Y) (hq : IsCartesianFibration q.left)
    (a : obj K A ⟶ X) (b : obj K (Over.mk β) ⟶ Y) (w : a ≫ q = mapRight K A i ≫ b)
    (r : Over.mk β ⟶ X) (hr : i ≫ r = inrOver K A ≫ a) (hr' : r ≫ q = inrOver K (Over.mk β) ≫ b)
    (hLast : IsCartesianEdge q.left (MarkedSSet.finalEdge n ≫ r.left)) :
    ∃ z : obj K (Over.mk β) ⟶ X,
      mapRight K A i ≫ z = a ∧ z ≫ q = b ∧ inrOver K (Over.mk β) ≫ z = r := by
  let := mono_pairsMapRight K i
  apply exists_lift_mapRight_with_freeLeg K i q a b w r hr hr'
  intro side f₀ bottom hs h₀ h₁ hg₀ hg₁
  exact exists_cylinderLift_lastHorn_of_covariantMappingSimplexComparison D
    (second K (Over.mk β)) compare compareHorn overBase square hCompareHorn hCompare hq side
    f₀ r.left bottom hs h₀ h₁ hg₀ hg₁ hLast

set_option linter.unusedVariables false in
/-- The cocartesian specialization of last-horn lifting on the actual relative
fat join, with its original comparison and prescribed Cartesian free leg. -/
theorem exists_lift_mapRight_lastHorn_of_covariantMappingSimplexComparison
    {S : SSet.{u}} (K : Over S) (hK : IsCocartesianFibration K.hom)
    {n : ℕ} (D : Fin (n + 2) ⥤ SSet.{u}) (β : (Δ[n + 1] : SSet.{u}) ⟶ S)
    {A X Y : Over S} (i : A ⟶ Over.mk β) [Mono i.left]
    (compare : covariantMappingSimplex D ⟶ pairs K (Over.mk β))
    (compareHorn : pullback (covariantMappingSimplexProjection D)
      (horn (n + 1) (Fin.last (n + 1))).ι ⟶ pairs K A)
    (overBase : compare ≫ second K (Over.mk β) = covariantMappingSimplexProjection D)
    (square : compareHorn ≫ pairsMapRight K A i = pullback.fst _ _ ≫ compare)
    (hCompare : categoricalEquivalences compare) (hCompareHorn : categoricalEquivalences compareHorn)
    (q : X ⟶ Y) (hq : IsCartesianFibration q.left)
    (a : obj K A ⟶ X) (b : obj K (Over.mk β) ⟶ Y) (w : a ≫ q = mapRight K A i ≫ b)
    (r : Over.mk β ⟶ X) (hr : i ≫ r = inrOver K A ≫ a) (hr' : r ≫ q = inrOver K (Over.mk β) ≫ b)
    (hLast : IsCartesianEdge q.left (MarkedSSet.finalEdge n ≫ r.left)) :
    ∃ z : obj K (Over.mk β) ⟶ X,
      mapRight K A i ≫ z = a ∧ z ≫ q = b ∧ inrOver K (Over.mk β) ≫ z = r :=
  exists_lift_mapRight_lastHorn_of_comparison K D β i compare compareHorn overBase square
    hCompare hCompareHorn q hq a b w r hr hr' hLast

/-- Use the empty marked family in the mapping-simplex extension theorem,
since the last-horn argument prescribes no initial parameter values. -/
private theorem exists_quasiEquivalence {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCocartesianFibration p) :
    ∃ (D : Fin (n + 1) ⥤ SSet.{u}) (f : covariantMappingSimplex D ⟶ X),
      IsCovariantMappingSimplexQuasiEquivalence D p f := by
  let emptyFamily := MarkedSSet.flat.obj (⊥_ SSet.{u}) ⊗ MarkedSSet.sharp.obj (Δ[n] : SSet.{u})
  let hEmpty : IsInitial emptyFamily :=
    (initialIsInitial (C := SSet.{u})).isInitialObj
      (MarkedSSet.flat ⋙ tensorRight (MarkedSSet.sharp.obj (Δ[n] : SSet.{u})))
  let s := hEmpty.to (MarkedSSet.naturalCocartesian p hp)
  have hs : s ≫ MarkedSSet.naturalCocartesianHom p hp = CartesianMonoidalCategory.snd _ _ :=
    hEmpty.hom_ext _ _
  obtain ⟨D, _, f, _, hf, _⟩ := MarkedSSet.exists_covariantMappingSimplexApproximation hp s hs
  exact ⟨D, f.hom, hf⟩

/-- Knowing that quasi-equivalences are categorical equivalences over standard
simplexes supplies the strict comparison over any test object. -/
private theorem categoricalEquivalences_pullback_of_quasiEquivalence
    (hEquiv : ∀ {m : ℕ} (D : Fin (m + 1) ⥤ SSet.{u}) {X : SSet.{u}} {p : X ⟶ Δ[m]}
      {f : covariantMappingSimplex D ⟶ X},
      IsCovariantMappingSimplexQuasiEquivalence D p f → categoricalEquivalences f)
    {n : ℕ} {D : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {f : covariantMappingSimplex D ⟶ X}
    (hf : IsCovariantMappingSimplexQuasiEquivalence D p f) (T : Over (Δ[n] : SSet.{u})) :
    categoricalEquivalences ((simplicialPullbackComparisonNatTrans f hf.overBase).app T) :=
  (categoricalEquivalences_covariantMappingSimplexComparison_iff_restrictions D p f hf.overBase).2
    (fun _ g ↦ hEquiv _ (hf.restriction g)) T

private abbrev LastHornLift {S : SSet.{u}} (K : Over S) {X Y : Over S}
    (q : X ⟶ Y) {n : ℕ} (β : (Δ[n + 1] : SSet.{u}) ⟶ S) : Prop :=
    let A := Over.mk ((horn (n + 1) (Fin.last (n + 1))).ι ≫ β)
    let i : A ⟶ Over.mk β := Over.homMk (horn (n + 1) (Fin.last (n + 1))).ι rfl
    ∀ (a : obj K A ⟶ X) (b : obj K (Over.mk β) ⟶ Y),
      a ≫ q = mapRight K A i ≫ b →
      ∀ (r : Over.mk β ⟶ X), i ≫ r = inrOver K A ≫ a →
        r ≫ q = inrOver K (Over.mk β) ≫ b →
        IsCartesianEdge q.left (MarkedSSet.finalEdge n ≫ r.left) →
        ∃ z : obj K (Over.mk β) ⟶ X,
          mapRight K A i ≫ z = a ∧ z ≫ q = b ∧ inrOver K (Over.mk β) ≫ z = r

/-- The universal comparison supplies the last-horn cylinder lift on the
prescribed free leg via its strict pullback to that horn. -/
private theorem lastHornLift_of_universalMappingSimplexComparisons
    {S : SSet.{u}} (K : Over S)
    (hK : ParametrizedFatUndercategory.HasUniversalMappingSimplexComparisons K)
    {n : ℕ} (β : (Δ[n + 1] : SSet.{u}) ⟶ S)
    {X Y : Over S} (q : X ⟶ Y) (hq : IsCartesianFibration q.left) :
    LastHornLift K q β := by
  unfold LastHornLift
  intro A i a b w r hr hr' hLast
  let p := second K (Over.mk β)
  obtain ⟨D, f, overBase, hf⟩ := hK (n + 1) β
  let j := (horn (n + 1) (Fin.last (n + 1))).ι
  let P := covariantMappingSimplexProjection D
  let c : pullback j P ⟶ pullback j p :=
    (simplicialPullbackComparisonNatTrans f overBase).app (Over.mk j)
  let e := pullbackLeftPullbackSndIso K.hom β j
  let g : pullback P j ⟶ pairs K A :=
    (pullbackSymmetry P j).hom ≫ c ≫ (pullbackSymmetry j p).hom ≫ e.hom
  have hc₁ : c ≫ pullback.fst j p = pullback.fst j P :=
    simplicialPullbackComparisonNatTrans_app_fst f overBase (Over.mk j)
  have hc₂ : c ≫ pullback.snd j p = pullback.snd j P ≫ f :=
    simplicialPullbackComparisonNatTrans_app_snd f overBase (Over.mk j)
  have he₁ : e.hom ≫ first K A = pullback.fst p j ≫ first K (Over.mk β) :=
    pullbackLeftPullbackSndIso_hom_fst K.hom β j
  have he₂ : e.hom ≫ second K A = pullback.snd p j :=
    pullbackLeftPullbackSndIso_hom_snd K.hom β j
  have hg₁ : g ≫ first K A = pullback.fst P j ≫ f ≫ first K (Over.mk β) := by
    simp only [g, Category.assoc, he₁, pullbackSymmetry_hom_comp_fst_assoc,
      reassoc_of% hc₂, pullbackSymmetry_hom_comp_snd_assoc]
  have hg₂ : g ≫ second K A = pullback.snd P j := by
    simp only [g, Category.assoc, he₂, pullbackSymmetry_hom_comp_snd, hc₁,
      pullbackSymmetry_hom_comp_fst]
  have square : g ≫ pairsMapRight K A i = pullback.fst P j ≫ f := by
    apply pullback.hom_ext
    · change (g ≫ pairsMapRight K A i) ≫ first K (Over.mk β) = _
      rw [Category.assoc, pairsMapRight_first, hg₁, Category.assoc]
    · change (g ≫ pairsMapRight K A i) ≫ p = (pullback.fst P j ≫ f) ≫ p
      rw [Category.assoc, pairsMapRight_second, ← Category.assoc, hg₂, Category.assoc,
        overBase]
      exact pullback.condition.symm
  have hg : categoricalEquivalences g := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _
      (hf (Over.mk j))
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _) (categoricalEquivalences.of_isIso _)))
  let : Mono i.left := inferInstanceAs (Mono j)
  exact exists_lift_mapRight_lastHorn_of_comparison K D β i f g
    overBase square (categoricalEquivalences_of_all_baseChanges hf) hg q hq a b w r hr hr' hLast

private theorem categoricalEquivalences_pairsMapRight_innerHorn
    {S : SSet.{u}} (K : Over S)
    (hK : ParametrizedFatUndercategory.HasUniversalMappingSimplexComparisons K)
    {n : ℕ} (β : (Δ[n] : SSet.{u}) ⟶ S)
    (k : Fin (n + 1)) (h₀ : 0 < k) (hₙ : k < Fin.last n) :
    let j := (horn n k).ι
    categoricalEquivalences (pairsMapRight K (Over.mk (j ≫ β))
      (Over.homMk j rfl : Over.mk (j ≫ β) ⟶ Over.mk β)) := by
  cases n with
  | zero => omega
  | succ n =>
    intro j
    let A := Over.mk (j ≫ β)
    let B := Over.mk β
    let i : A ⟶ B := Over.homMk j rfl
    let p := second K B
    obtain ⟨D, f, overBase, hf⟩ := hK (n + 1) β
    let e := pullbackLeftPullbackSndIso K.hom β j
    have he : e.hom ≫ pairsMapRight K A i = pullback.fst p j := by
      apply pullback.hom_ext
      · change (e.hom ≫ pairsMapRight K A i) ≫ first K B = _
        rw [Category.assoc, pairsMapRight_first]
        exact pullbackLeftPullbackSndIso_hom_fst _ _ _
      · change (e.hom ≫ pairsMapRight K A i) ≫ p = (pullback.fst p j) ≫ p
        rw [Category.assoc, pairsMapRight_second, ← Category.assoc]
        have hs : e.hom ≫ second K A = pullback.snd p j :=
          pullbackLeftPullbackSndIso_hom_snd _ _ _
        rw [hs]
        exact pullback.condition.symm
    apply categoricalEquivalences.of_precomp e.hom _ (categoricalEquivalences.of_isIso _)
    rw [he]
    exact categoricalEquivalences_pullback_innerHorn_of_covariantMappingSimplexComparison f
      overBase k h₀ hₙ (categoricalEquivalences_of_all_baseChanges hf) (hf (Over.mk j))

end RelativeFatJoin

namespace ParametrizedFatUndercategory

/-- The free endpoint of postcomposition is the image of the original
free endpoint under the same map of targets. -/
theorem projection_postcomp {S : SSet.{u}} {K X Y : Over S}
    (f : K ⟶ X) (q : X ⟶ Y) :
    (postcomp f q).left ≫ (projection (f ≫ q)).left = (projection f).left ≫ q.left := by
  have eq := congrArg (RelativeFatJoin.inrOver K (obj f) ≫ ·)
    (extend_postcomp f q (𝟙 (obj f)))
  simp only [inr_extend, inr_extend_assoc, Category.id_comp] at eq
  exact congrArg (·.left) eq

private theorem freeLeg_commSq {S A B : SSet.{u}} {K X Y : Over S}
    {f : K ⟶ X} {q : X ⟶ Y} {i : A ⟶ B} {a : A ⟶ (obj f).left}
    {b : B ⟶ (obj (f ≫ q)).left} (sq : CommSq a i (postcomp f q).left b) :
    CommSq (a ≫ (projection f).left) i q.left (b ≫ (projection (f ≫ q)).left) :=
  ⟨by rw [Category.assoc, ← projection_postcomp, ← Category.assoc, sq.w, Category.assoc]⟩

private theorem exists_postcomp_lift_of_freeLeg {S A B : SSet.{u}} {K X Y : Over S}
    {f : K ⟶ X} {q : X ⟶ Y} {i : A ⟶ B} {a : A ⟶ (obj f).left}
    {b : B ⟶ (obj (f ≫ q)).left} (sq : CommSq a i (postcomp f q).left b)
    {r : B ⟶ X.left} (hr : i ≫ r = a ≫ (projection f).left)
    (hr' : r ≫ q.left = b ≫ (projection (f ≫ q)).left)
    (fill : ∀ {β : B ⟶ S} (a' : RelativeFatJoin.obj K (Over.mk (i ≫ β)) ⟶ X)
        (b' : RelativeFatJoin.obj K (Over.mk β) ⟶ Y) (r' : Over.mk β ⟶ X),
      let j : Over.mk (i ≫ β) ⟶ Over.mk β := Over.homMk i rfl
      r'.left = r → a' ≫ q = RelativeFatJoin.mapRight K _ j ≫ b' →
        j ≫ r' = RelativeFatJoin.inrOver K _ ≫ a' →
        r' ≫ q = RelativeFatJoin.inrOver K _ ≫ b' →
        ∃ z : RelativeFatJoin.obj K (Over.mk β) ⟶ X,
          RelativeFatJoin.mapRight K _ j ≫ z = a' ∧ z ≫ q = b' ∧
            RelativeFatJoin.inrOver K _ ≫ z = r') :
    ∃ z : B ⟶ (obj f).left, i ≫ z = a ∧ z ≫ (postcomp f q).left = b ∧
      z ≫ (projection f).left = r := by
  let β := b ≫ (obj (f ≫ q)).hom
  let T := Over.mk β
  let U := Over.mk (i ≫ β)
  let j : U ⟶ T := Over.homMk i rfl
  let b' : T ⟶ obj (f ≫ q) := Over.homMk b rfl
  let a' : U ⟶ obj f := Over.homMk a (by
    change a ≫ (obj f).hom = i ≫ b ≫ (obj (f ≫ q)).hom
    rw [← Over.w (postcomp f q), ← Category.assoc, sq.w, Category.assoc])
  let r' : T ⟶ X := Over.homMk r (by
    change r ≫ X.hom = β
    rw [← Over.w q, ← Category.assoc, hr', Category.assoc, Over.w])
  have comm : a' ≫ postcomp f q = j ≫ b' := Over.OverMorphism.ext sq.w
  have eq : extend f a' ≫ q = RelativeFatJoin.mapRight K U j ≫ extend (f ≫ q) b' := by
    rw [← extend_postcomp, comm, extend_naturality]
  obtain ⟨z, hz, hqz, hzr⟩ := fill (extend f a') (extend (f ≫ q) b') r' rfl eq
    (by rw [inr_extend]; exact Over.OverMorphism.ext hr)
    (by rw [inr_extend]; exact Over.OverMorphism.ext hr')
  have hf : RelativeFatJoin.inlOver K T ≫ z = f := by
    rw [← RelativeFatJoin.inlOver_mapRight K U j, Category.assoc, hz, inl_extend]
  let c := (homEquiv f T).symm ⟨z, hf⟩
  have hc : extend f c = z := by
    rw [show extend f c = (homEquiv f T c).val from (homEquiv_apply_val f c).symm]
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
  have left : j ≫ c = a' := by
    apply (homEquiv f U).injective
    apply Subtype.ext
    simpa only [homEquiv_apply_val, extend_naturality, hc] using hz
  have right : c ≫ postcomp f q = b' := by
    apply (homEquiv (f ≫ q) T).injective
    apply Subtype.ext
    simp [extend_postcomp, hc, hqz]
  have freeLeg : c ≫ projection f = r' := by
    rw [← inr_extend, hc, hzr]
  exact ⟨c.left, congrArg (·.left) left, congrArg (·.left) right, congrArg (·.left) freeLeg⟩

section

variable {S : SSet.{u}} {K X Y : Over S}
  (hK : HasUniversalMappingSimplexComparisons K)
  (f : K ⟶ X) (q : X ⟶ Y) (hq : IsCartesianFibration q.left)

include hK hq in
private theorem innerFibration_postcomp :
    InnerFibration (postcomp f q).left := by
  constructor
  rintro _ _ _ ⟨k, h₀, hₙ⟩
  constructor
  intro a b sq
  have : InnerFibration q.left := hq.innerFibration
  let h := mem_innerFibrations q.left _ (horn_ι_mem_innerHornInclusions h₀ hₙ)
  obtain ⟨r⟩ := (h.sq_hasLift (freeLeg_commSq sq)).exists_lift
  obtain ⟨z, hz, hqz, _⟩ := exists_postcomp_lift_of_freeLeg sq r.fac_left r.fac_right (by
    intro β a' b' r' i' _ eq hr hr'
    exact RelativeFatJoin.exists_lift_mapRight_of_categoricalEquivalence_pairsMapRight
      K i' (RelativeFatJoin.categoricalEquivalences_pairsMapRight_innerHorn K hK β k h₀ hₙ)
      q hq a' b' eq r' hr hr')
  exact CommSq.HasLift.mk' ⟨z, hz, hqz⟩

end

section

variable {S : SSet.{u}} {K X Y : Over S}
  (f : K ⟶ X) (q : X ⟶ Y) (hq : IsCartesianFibration q.left)

private theorem isCartesianEdge_postcomp_of_projection
    (hLift : ∀ {n : ℕ} (β : (Δ[n + 1] : SSet.{u}) ⟶ S),
      RelativeFatJoin.LastHornLift K q β)
    {e : (Δ[1] : SSet.{u}) ⟶ (obj f).left}
    (he : IsCartesianEdge q.left (e ≫ (projection f).left)) :
    IsCartesianEdge (postcomp f q).left e := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ e).2
  intro n a b sq he'
  have hEdge : lastOuterHornFinalEdge n ≫ (a ≫ (projection f).left) =
      e ≫ (projection f).left := by rw [← Category.assoc, he']
  obtain ⟨r⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 he
    n (freeLeg_commSq sq) hEdge).exists_lift
  have hLast : IsCartesianEdge q.left (MarkedSSet.finalEdge (0 + n + 1) ≫ r.l) := by
    rw [MarkedSSet.finalEdge, ← lastOuterHornFinalEdge_comp_inclusion n, Category.assoc,
      r.fac_left, hEdge]
    exact he
  obtain ⟨z, hz, hqz, _⟩ := exists_postcomp_lift_of_freeLeg sq r.fac_left r.fac_right (by
    intro β a' b' r' _ hrEq eq hr hr'
    have lift := hLift (n := 0 + n + 1) β
    unfold RelativeFatJoin.LastHornLift at lift
    exact lift a' b' eq r' hr hr' (by rwa [hrEq]))
  exact CommSq.HasLift.mk' ⟨z, hz, hqz⟩

include hq in
private theorem exists_lift_postcomp_of_cartesian_projection
    (hLift : ∀ {n : ℕ} (β : (Δ[n + 1] : SSet.{u}) ⟶ S),
      RelativeFatJoin.LastHornLift K q β)
    (b : (Δ[1] : SSet.{u}) ⟶ (obj (f ≫ q)).left)
    (y : (Δ[0] : SSet.{u}) ⟶ (obj f).left)
    (hy : y ≫ (postcomp f q).left = stdSimplex.δ (0 : Fin 2) ≫ b) :
    ∃ z : (Δ[1] : SSet.{u}) ⟶ (obj f).left, stdSimplex.δ (0 : Fin 2) ≫ z = y ∧
      z ≫ (postcomp f q).left = b ∧ IsCartesianEdge q.left (z ≫ (projection f).left) := by
  let j := (horn.{u} 1 (Fin.last 1)).ι
  let v := horn.ι (Fin.last 1) 0 (by decide)
  let a : (Λ[1, Fin.last 1] : SSet.{u}) ⟶ (obj f).left :=
    stdSimplex.isTerminalObj₀.from _ ≫ y
  have hvj : v ≫ j = stdSimplex.δ (0 : Fin 2) := horn.ι_ι _ _ _
  have hva : v ≫ a = y := by
    change v ≫ stdSimplex.isTerminalObj₀.from _ ≫ y = _
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (v ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  have hom_ext {Z : SSet.{u}} {g g' : (Λ[1, Fin.last 1] : SSet.{u}) ⟶ Z}
      (h : v ≫ g = v ≫ g') : g = g' := by
    apply horn.hom_ext'
    intro i hi
    obtain rfl : i = 0 := by fin_cases i <;> simp_all
    exact h
  have sq₀ : CommSq y (stdSimplex.δ (0 : Fin 2)) (postcomp f q).left b := ⟨hy⟩
  obtain ⟨r, hr, hr', hCart⟩ := hq.2 _ _ (freeLeg_commSq sq₀).w
  have sq : CommSq a j (postcomp f q).left b := ⟨hom_ext (by
    rw [← Category.assoc, hva, ← Category.assoc, hvj, hy])⟩
  have faces : j ≫ r = a ≫ (projection f).left := hom_ext (by
    rw [← Category.assoc, hvj, hr, ← Category.assoc, hva])
  have edgeZero : MarkedSSet.finalEdge.{u} 0 = 𝟙 _ := by
    rw [MarkedSSet.finalEdge, ← stdSimplex.map_id]
    congr 1
    decide
  obtain ⟨z, hz, hqz, hzr⟩ := exists_postcomp_lift_of_freeLeg sq faces hr' (by
    intro β a' b' r' _ hrEq eq ha hb
    have lift := hLift (n := 0) β
    unfold RelativeFatJoin.LastHornLift at lift
    exact lift a' b' eq r' ha hb (by simpa only [hrEq, edgeZero, Category.id_comp] using hCart))
  refine ⟨z, ?_, hqz, by rwa [hzr]⟩
  rw [← hvj, Category.assoc, hz, hva]

include hq in
private theorem isCartesianFibration_postcomp_of_lastHornLift
    (hLift : ∀ {n : ℕ} (β : (Δ[n + 1] : SSet.{u}) ⟶ S),
      RelativeFatJoin.LastHornLift K q β)
    (hInner : InnerFibration (postcomp f q).left) :
    IsCartesianFibration (postcomp f q).left ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (obj f).left,
        IsCartesianEdge (postcomp f q).left e ↔ IsCartesianEdge q.left (e ≫ (projection f).left) := by
  have lifts (y : (Δ[0] : SSet.{u}) ⟶ (obj f).left)
      (b : (Δ[1] : SSet.{u}) ⟶ (obj (f ≫ q)).left)
      (hy : y ≫ (postcomp f q).left = stdSimplex.δ (0 : Fin 2) ≫ b) :
      ∃ z : (Δ[1] : SSet.{u}) ⟶ (obj f).left, stdSimplex.δ (0 : Fin 2) ≫ z = y ∧
        z ≫ (postcomp f q).left = b ∧ IsCartesianEdge (postcomp f q).left z ∧
          IsCartesianEdge q.left (z ≫ (projection f).left) := by
    obtain ⟨z, hz, hqz, hCart⟩ := exists_lift_postcomp_of_cartesian_projection
      f q hq hLift b y hy
    exact ⟨z, hz, hqz, isCartesianEdge_postcomp_of_projection f q hLift hCart, hCart⟩
  have hp : IsCartesianFibration (postcomp f q).left := by
    refine ⟨hInner, fun b y hy ↦ ?_⟩
    obtain ⟨z, hz, hqz, hCart, _⟩ := lifts y b hy
    exact ⟨z, hz, hqz, hCart⟩
  exact ⟨hp, fun _ ↦ ⟨hp.isCartesianEdge_comp_of_forall_exists hq (projection_postcomp f q).symm
    lifts, isCartesianEdge_postcomp_of_projection f q hLift⟩⟩

end

/-- **HTT Remark 4.2.2.6.** The original postcomposition map is a Cartesian
fibration whenever the parameter shape admits universal comparisons from
covariant mapping simplices. Its Cartesian edges are detected on the original
free endpoint. -/
theorem isCartesianFibration_postcomp_of_universalMappingSimplexComparisons
    {S : SSet.{u}} {K X Y : Over S} (hK : HasUniversalMappingSimplexComparisons K)
    (f : K ⟶ X) (q : X ⟶ Y) (hq : IsCartesianFibration q.left) :
    IsCartesianFibration (postcomp f q).left ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (obj f).left,
        IsCartesianEdge (postcomp f q).left e ↔ IsCartesianEdge q.left (e ≫ (projection f).left) :=
  isCartesianFibration_postcomp_of_lastHornLift f q hq
    (fun β ↦ RelativeFatJoin.lastHornLift_of_universalMappingSimplexComparisons K hK β q hq)
    (innerFibration_postcomp hK f q hq)

/-- Every cocartesian parameter shape admits comparisons from mapping simplices,
using the quasi-equivalence on each actual pullback over a standard simplex. -/
theorem hasUniversalMappingSimplexComparisons_of_isCocartesianFibration {S : SSet.{u}} {K : Over S}
    (hK : IsCocartesianFibration K.hom) : HasUniversalMappingSimplexComparisons K := by
  intro n β
  let p := RelativeFatJoin.second K (Over.mk β)
  have hp : IsCocartesianFibration p :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback K.hom β) hK
  obtain ⟨D, f, hf⟩ := RelativeFatJoin.exists_quasiEquivalence hp
  refine ⟨D, f, hf.overBase, ?_⟩
  exact RelativeFatJoin.categoricalEquivalences_pullback_of_quasiEquivalence
    (fun {n} D {X p g} h ↦ categoricalEquivalence_covariantMappingSimplexQuasiEquivalence
      (n := n) (A := D) (X := X) (p := p) (q := g) h) hf

/-- **HTT Proposition 4.2.2.4.** Postcomposition by a Cartesian fibration on
relative fat undercategories with a coCartesian parameter is a Cartesian
fibration. Its Cartesian edges are precisely those whose free-vertex images
are Cartesian for the given fibration. -/
theorem isCartesianFibration_postcomp {S : SSet.{u}} {K X Y : Over S}
    (hK : IsCocartesianFibration K.hom) (f : K ⟶ X) (q : X ⟶ Y)
    (hq : IsCartesianFibration q.left) :
    IsCartesianFibration (postcomp f q).left ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (obj f).left,
        IsCartesianEdge (postcomp f q).left e ↔ IsCartesianEdge q.left (e ≫ (projection f).left) :=
  isCartesianFibration_postcomp_of_universalMappingSimplexComparisons
    (hasUniversalMappingSimplexComparisons_of_isCocartesianFibration hK) f q hq

/-- A parameter shape isomorphic over the base to a constant shape admits
universal comparisons from the mapping simplices of constant diagrams. -/
theorem hasUniversalMappingSimplexComparisons_of_iso_constantShape
    {S : SSet.{u}} {K : Over S} {L : SSet.{u}} (e : K ≅ constantShape L S) :
    HasUniversalMappingSimplexComparisons K := by
  intro n β
  let D : Fin (n + 1) ⥤ SSet.{u} := (Functor.const _).obj L
  let m := covariantMappingSimplexInitialProductMap D
  have componentIso (d : SimplexCategoryᵒᵖ) : IsIso (m.app d) := by
    have value (x : L.obj d) (t : (Δ[n] : SSet.{u}).obj d) :
        m.app d (x, t) = ⟨stdSimplex.objEquiv t, x⟩ := by
      change (covariantMappingSimplexInitialProductMap D).app d (x, t) = _
      rw [covariantMappingSimplexInitialProductMap_app]
      rfl
    apply (CategoryTheory.isIso_iff_bijective _).2
    constructor
    · rintro ⟨x, t⟩ ⟨x', t'⟩ h
      rw [value, value] at h
      obtain ⟨ht, hx⟩ := Sigma.mk.inj_iff.mp h
      exact Prod.ext (eq_of_heq hx) (stdSimplex.objEquiv.injective ht)
    · rintro ⟨t, x⟩
      exact ⟨⟨x, stdSimplex.objEquiv.symm t⟩, by
        rw [value, Equiv.apply_symm_apply]⟩
  let : IsIso m := NatIso.isIso_of_isIso_app m
  let A := Over.mk β
  let b : RelativeFatJoin.pairs (constantShape L S) A ⟶ RelativeFatJoin.pairs K A :=
    pullback.map (constantShape L S).hom β K.hom β e.inv.left (𝟙 _) (𝟙 _)
      (by simp) (by simp)
  let : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).map e.inv))
  let : IsIso b := inferInstanceAs (IsIso (pullback.map (constantShape L S).hom β K.hom β
    e.inv.left (𝟙 _) (𝟙 _) _ _))
  let c := (pairsConstantIso L A).inv
  let f := inv m ≫ c ≫ b
  have hb : b ≫ RelativeFatJoin.second K A = RelativeFatJoin.second (constantShape L S) A := by
    change b ≫ pullback.snd K.hom β = pullback.snd (constantShape L S).hom β
    simp [b]
  have hc : c ≫ RelativeFatJoin.second (constantShape L S) A =
      CartesianMonoidalCategory.snd L Δ[n] := by
    simp [c, A, pairsConstantIso, RelativeFatJoin.second]
  have overBase : f ≫ RelativeFatJoin.second K A = covariantMappingSimplexProjection D := by
    change (inv m ≫ c ≫ b) ≫ RelativeFatJoin.second K A = _
    rw [Category.assoc, Category.assoc, hb, hc]
    change inv m ≫ CartesianMonoidalCategory.snd (D.obj 0) Δ[n] = _
    rw [← covariantMappingSimplexInitialProductMap_projection D, IsIso.inv_hom_id_assoc]
  refine ⟨D, f, overBase, fun T ↦ ?_⟩
  let : IsIso f := inferInstanceAs (IsIso (inv m ≫ c ≫ b))
  have eq : (simplicialPullbackComparisonNatTrans f overBase).app T =
      pullback.map T.hom (covariantMappingSimplexProjection D) T.hom
        (RelativeFatJoin.second K A) (𝟙 _) f (𝟙 _) (by simp) (by simpa using overBase.symm) := by
    apply pullback.hom_ext <;> simp
  rw [eq]
  exact categoricalEquivalences.of_isIso _

/-- The constant-shape case of HTT Remark 4.2.2.6. The shape may be any
simplicial set. Cartesian edges are detected on the actual free endpoint. -/
theorem isCartesianFibration_postcomp_constantShape {S : SSet.{u}} (K : SSet.{u})
    {X Y : Over S} (f : constantShape K S ⟶ X) (q : X ⟶ Y)
    (hq : IsCartesianFibration q.left) :
    IsCartesianFibration (postcomp f q).left ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ (obj f).left,
        IsCartesianEdge (postcomp f q).left e ↔ IsCartesianEdge q.left (e ≫ (projection f).left) :=
  isCartesianFibration_postcomp_of_universalMappingSimplexComparisons
    (hasUniversalMappingSimplexComparisons_of_iso_constantShape (Iso.refl _)) f q hq

end ParametrizedFatUndercategory

end

end HigherToposTheory
