module

public import HigherToposTheory.Chapter5.BicartesianClassificationDuality
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.PrRLimitsUnconditional
public import Mathlib.CategoryTheory.Localization.Predicate
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.UniverseLiftAdjunction
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Duality between `Pr^L` and `Pr^R` (HTT Corollary 5.5.3.4)

This module proves
[HTT Corollary 5.5.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485) (April 9, 2017,
printed p. 467, PDF p. 485) unconditionally:

> For every simplicial set `S`, there is a canonical bijection
> `[S, Pr^L] ≃ [Sᵒᵖ, Pr^R]`,
> where `[S, C]` denotes the collection of equivalence classes of objects of the ∞-category
> `Fun(S, C)`. In particular, there is a canonical isomorphism `Pr^L ≃ (Pr^R)ᵒᵖ` in the homotopy
> category of ∞-categories.

## Main results

1. **Large-universe Proposition 5.5.3.3 (1) & (2)**
   (`ClassifiesLargeCocartesianFibration.isPresentableFibration_iff_factorsThrough_prL`,
   `ClassifiesLargeCartesianFibration.isPresentableFibration_iff_factorsThrough_prR`):
   a coCartesian (resp. Cartesian) fibration `p : X ⟶ S` in `SSet.{u + 2}` classified by
   `χ : S ⟶ Ĉat_∞` (resp. `χ : Sᵒᵖ ⟶ Ĉat_∞`) is a presentable fibration iff `χ` factors through
   `Pr^L` (resp. `Pr^R`).
2. **Same-universe (`SSet.{u + 1}`) presentable fibration classification**
   (`exists_presentableFibration_of_prL`, `exists_presentableFibration_of_prR`,
   `PresentableFibrations.IsPresentableFibration.exists_classifier_prR`,
   `prLBijectionPresentableFibrations`, `prRBijectionPresentableFibrations`):
   for every `S : SSet.{u + 1}`, both `[S↑, Pr^L]` and `[(S↑)ᵒᵖ, Pr^R]` biject canonically with
   equivalence classes of presentable fibrations `X ⟶ S` in `SSet.{u + 1}` (completing the partial
   classification begun in `PresentableFibrationClassifiers`).
3. **HTT Corollary 5.5.3.4, bijection clause** (`prLToPrRBijection`, `prLToPrRBijection_eq_iff`,
   `prLToPrRBijection_naturality`, `prLToPrRBijection_ulift_eq`):
   for every simplicial set `S : SSet.{u + 2}`, there is a canonical bijection
   `[S, Pr^L] ≃ [Sᵒᵖ, Pr^R]`, natural in `S` and compatible with the `SSet.{u + 1}` presentable
   fibration bijections.
4. **HTT Corollary 5.5.3.4, homotopy-category isomorphism** (`prLToPrROp`, `prROpToPrL`,
   `prLToPrROp_comp_prROpToPrL`, `prROpToPrL_comp_prLToPrROp`,
   `isCategoricalEquivalence_prLToPrROp`, `prLIsoPrROpHomotopyCategory`,
   `prLToPrROp_unique_areHomotopic`):
   by Yoneda applied to the natural bijection `[S, Pr^L] ≃ [S, (Pr^R)ᵒᵖ]`, there is a canonical
   categorical equivalence `Pr^L ⟶ (Pr^R)ᵒᵖ`, unique up to homotopy, inducing a canonical
   isomorphism `Pr^L ≅ (Pr^R)ᵒᵖ` in the homotopy category of ∞-categories (the localization of
   `SSet.{u + 2}` at `SSet.categoricalEquivalences`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.PresentableFibrations
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{v + 1, v} := by
  unfold SSet.uliftFunctor
  infer_instance

/-! ### Section 1: Homotopy reflection for `Pr^R` and adjoint transport -/

private theorem mem_edge_of_factorsThrough' {T : SSet.{v + 1}} {χ : T ⟶ catInfinity.{v}}
    {A : (catInfinity.{v}).Subcomplex} (h : FactorsThroughSubcategory χ A)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ T) :
    SSet.yonedaEquiv (e ≫ χ) ∈ A.obj (op ⦋1⦌) := by
  obtain ⟨χ', rfl⟩ := h
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv (e ≫ χ')).2

private theorem simplex_edge' {T : SSet.{v + 1}} (χ : T ⟶ catInfinity.{v}) {n : SimplexCategoryᵒᵖ}
    (t : T.obj n) {k : SimplexCategory} (θ : k ⟶ n.unop) :
    stdSimplex.map θ ≫ SSet.yonedaEquiv.symm (χ.app n t) =
      (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t) ≫ χ := by
  rw [Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem edgeSource_degenerate' {n : SimplexCategory} (i : ⦋0⦌ ⟶ n)
    (s : stdSimplex.obj n ⟶ catInfinity.{v}) :
    catInfinityEdgeSource (stdSimplex.map (SimplexCategory.σ 0 ≫ i) ≫ s) =
      catInfinityVertex (stdSimplex.map i ≫ s) := by
  change catInfinityVertex (edgeEndpointPoint _ 0) = _
  rw [edgeEndpointPoint_zero]
  change catInfinityVertex (stdSimplex.map (SimplexCategory.δ 1) ≫ _) = _
  rw [← Category.assoc, ← stdSimplex.map_comp, ← Category.assoc,
    Subsingleton.elim (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), Category.id_comp]

private theorem factorsThrough_prLAt_iff_edge' {T : SSet.{max u v + 1}}
    (χ : T ⟶ catInfinity.{max u v}) :
    FactorsThroughSubcategory χ prLAt.{u, v} ↔ ∀ e : (Δ[1] : SSet.{max u v + 1}) ⟶ T,
      SSet.yonedaEquiv (e ≫ χ) ∈ prLAt.{u, v}.obj (op ⦋1⦌) := by
  refine ⟨fun h e ↦ mem_edge_of_factorsThrough' h _, fun h ↦ ?_⟩
  refine ⟨SSet.Subcomplex.lift χ ?_, SSet.Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨t, rfl⟩
  have key (θ : ⦋1⦌ ⟶ n.unop) := (mem_prLAt_obj_one_iff.{u, v}
    (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm (χ.app n t))).1 (by
      rw [simplex_edge']
      exact h _)
  exact ⟨fun i ↦ edgeSource_degenerate' i _ ▸ (key (SimplexCategory.σ 0 ≫ i)).1,
    fun θ ↦ (key θ).2.2⟩

private theorem factorsThrough_prRAt_iff_edge' {T : SSet.{max u v + 1}}
    (χ : T ⟶ catInfinity.{max u v}) :
    FactorsThroughSubcategory χ prRAt.{u, v} ↔ ∀ e : (Δ[1] : SSet.{max u v + 1}) ⟶ T,
      SSet.yonedaEquiv (e ≫ χ) ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
  refine ⟨fun h e ↦ mem_edge_of_factorsThrough' h _, fun h ↦ ?_⟩
  refine ⟨SSet.Subcomplex.lift χ ?_, SSet.Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨t, rfl⟩
  have key (θ : ⦋1⦌ ⟶ n.unop) := (mem_prRAt_obj_one_iff.{u, v}
    (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm (χ.app n t))).1 (by
      rw [simplex_edge']
      exact h _)
  exact ⟨fun i ↦ edgeSource_degenerate' i _ ▸ (key (SimplexCategory.σ 0 ≫ i)).1,
    fun θ ↦ (key θ).2.2⟩

private theorem areHomotopic_coherentIso' {K : SSet.{u}} (f g : K ⟶ coherentIso.{u}) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{u}
  obtain ⟨z, H, h₀, h₁⟩ := exists_coherentIsoHomotopy_const_of_isWeaklyContractible
    coherentIso_isWeaklyContractible (𝟙 coherentIso.{u})
  have h : AreHomotopic (SSet.const z) (𝟙 coherentIso.{u}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁)
  have key (f : K ⟶ coherentIso.{u}) : AreHomotopic (SSet.const z) f := by
    simpa only [SSet.comp_const, Category.comp_id] using h.comp_left f
  exact (key f).symm.trans (key g)

private theorem areHomotopic_comp_coherentCylinder' {K T C : SSet.{u}} [C.Quasicategory]
    (H : T ⊗ coherentIso.{u} ⟶ C) (a : K ⟶ T) (f g : K ⟶ coherentIso.{u}) :
    AreHomotopic (lift a f ≫ H) (lift a g ≫ H) := by
  have := coherentIso_kanComplex.{u}
  obtain ⟨G, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_coherentIso' f g))
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder (lift (fst _ _ ≫ a) G ≫ H) ?_ ?_)
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₀]
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₁]

/-- Functors to `Pr^R` are homotopic if they are homotopic as functors to `Cat∞`. -/
theorem areHomotopic_of_comp_prRAt_ι {T : SSet.{max u v + 1}}
    {f g : T ⟶ (prRAt.{u, v} : SSet.{max u v + 1})}
    (h : AreHomotopic (f ≫ prRAt.{u, v}.ι) (g ≫ prRAt.{u, v}.ι)) : AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ :=
    exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH : FactorsThroughSubcategory H prRAt.{u, v} := by
    refine (factorsThrough_prRAt_iff_edge' H).2 fun e ↦ ?_
    let e₀ : (Δ[1] : SSet.{max u v + 1}) ⟶ T ⊗ coherentIso :=
      lift (e ≫ fst _ _) (SSet.const coherentIso.x₀)
    have he₀ : e₀ ≫ H = (e ≫ fst _ _) ≫ f ≫ prRAt.{u, v}.ι := by
      rw [← h₀, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    have hhom : AreHomotopic (e ≫ H) (e₀ ≫ H) := by
      have he : lift (e ≫ fst _ _) (e ≫ snd _ _) = e := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have h := areHomotopic_comp_coherentCylinder' H (e ≫ fst _ _) (e ≫ snd _ _)
        (SSet.const coherentIso.x₀)
      rwa [he] at h
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max u v}) (F : C.1 ⟶ D.1),
      e ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨C', D', F', hF'⟩ : ∃ (C D : SmallQuasicategory.{max u v}) (F : C.1 ⟶ D.1),
      e₀ ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hFF : AreEquivalentFunctors F F' :=
      .of_catInfinityEdgeOf_areHomotopic (by rwa [← hF, ← hF'])
    have := C.2
    have := D.2
    have := C'.2
    have := D'.2
    have hmem : SSet.yonedaEquiv (e₀ ≫ H) ∈ prRAt.{u, v}.obj (op ⦋1⦌) := by
      rw [he₀]
      exact mem_edge_of_factorsThrough' ⟨f, rfl⟩ _
    obtain ⟨a, b, ha, hb, -⟩ := id hFF
    rw [hF', mem_prRAt_edgeEquiv_symm_iff.{u, v} F'] at hmem
    have hC : IsPresentableQuasicategory.{u, max u v} C.1 :=
      (isPresentableQuasicategory_iff_of_categoricalEquivalences ha).2 hmem.1
    have hD : IsPresentableQuasicategory.{u, max u v} D.1 :=
      (isPresentableQuasicategory_iff_of_categoricalEquivalences hb).2 hmem.2.1
    rw [hF, mem_prRAt_edgeEquiv_symm_iff.{u, v} F]
    exact ⟨hC, hD, (hFF.isAccessibleFunctor_iff hC hD).2 hmem.2.2.1,
      (hFF.preservesSmallLimits_iff.{u}).2 hmem.2.2.2⟩
  obtain ⟨H', rfl⟩ := hH
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← cancel_mono (prRAt.{u, v}).ι, Category.assoc, h₀]
  · rw [← cancel_mono (prRAt.{u, v}).ι, Category.assoc, h₁]

private theorem exists_rightAdjoint_of_areEquivalent {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f')
    (hf' : ∃ g' : B' ⟶ A', IsQuasicategoryLeftAdjoint f' g') :
    ∃ g : B ⟶ A, IsQuasicategoryLeftAdjoint f g := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨g', hg'⟩ := hf'
  obtain ⟨a', ha₁, ha₂⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have ha₁' : AreHomotopic (a ≫ a') (𝟙 A) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₁
  have ha₂' : AreHomotopic (a' ≫ a) (𝟙 A') := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₂
  refine ⟨b ≫ g' ≫ a', hg'.of_categoricalEquivalences ha hb hab ?_⟩
  simpa only [Category.assoc, Category.comp_id] using (ha₂'.comp_left (b ≫ g'))

private theorem AreEquivalentFunctors.exists_rightAdjoint_iff {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    (∃ g : B ⟶ A, IsQuasicategoryLeftAdjoint f g) ↔
      (∃ g' : B' ⟶ A', IsQuasicategoryLeftAdjoint f' g') :=
  ⟨exists_rightAdjoint_of_areEquivalent h.symm, exists_rightAdjoint_of_areEquivalent h⟩

private theorem exists_leftAdjoint_of_areEquivalent {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {g : B ⟶ A} {g' : B' ⟶ A'} (h : AreEquivalentFunctors g g')
    (hg' : ∃ f' : A' ⟶ B', IsQuasicategoryLeftAdjoint f' g') :
    ∃ f : A ⟶ B, IsQuasicategoryLeftAdjoint f g := by
  obtain ⟨b, a, hb, ha, hab⟩ := h
  obtain ⟨f', hf'⟩ := hg'
  obtain ⟨b', hb₁, hb₂⟩ := (categoricalEquivalences_iff_exists_inverse b).1 hb
  have hb₂' : AreHomotopic (b' ≫ b) (𝟙 B') := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb₂
  refine ⟨a ≫ f' ≫ b', hf'.of_categoricalEquivalences ha hb ?_ hab⟩
  simpa only [Category.assoc, Category.comp_id] using (hb₂'.comp_left (a ≫ f'))

private theorem AreEquivalentFunctors.exists_leftAdjoint_iff {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {g : B ⟶ A} {g' : B' ⟶ A'} (h : AreEquivalentFunctors g g') :
    (∃ f : A ⟶ B, IsQuasicategoryLeftAdjoint f g) ↔
      (∃ f' : A' ⟶ B', IsQuasicategoryLeftAdjoint f' g') :=
  ⟨exists_leftAdjoint_of_areEquivalent h.symm, exists_leftAdjoint_of_areEquivalent h⟩

private theorem exists_rightAdjoint_ulift_iff {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) :
    (∃ G, IsQuasicategoryLeftAdjoint ((SSet.uliftFunctor.{v + 1, v}).map F) G) ↔
      ∃ G₀ : D ⟶ C, IsQuasicategoryLeftAdjoint F G₀ := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨G₀, rfl⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective G
    exact ⟨G₀, isQuasicategoryLeftAdjoint_of_uliftFunctor_map hG⟩
  · rintro ⟨G₀, hG₀⟩
    exact ⟨(SSet.uliftFunctor.{v + 1, v}).map G₀, hG₀.uliftFunctor_map⟩

private theorem exists_leftAdjoint_ulift_iff {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (G : D ⟶ C) :
    (∃ F, IsQuasicategoryLeftAdjoint F ((SSet.uliftFunctor.{v + 1, v}).map G)) ↔
      ∃ F₀ : C ⟶ D, IsQuasicategoryLeftAdjoint F₀ G := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨F₀, rfl⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective F
    exact ⟨F₀, isQuasicategoryLeftAdjoint_of_uliftFunctor_map hF⟩
  · rintro ⟨F₀, hF₀⟩
    exact ⟨(SSet.uliftFunctor.{v + 1, v}).map F₀, hF₀.uliftFunctor_map⟩

/-! ### Section 2: HTT Proposition 5.5.3.3 (1) & (2) in `SSet.{u + 2}` -/

private theorem oppositeEdge_oppositeEdge' {T : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ T) :
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) =
      e ≫ opFunctorCompOpFunctorIso.inv.app T := by
  have h : (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
      opFunctorCompOpFunctorIso.inv.app Δ[1] := by
    ext ⟨⟨n⟩⟩ x
    apply stdSimplex.ext
    intro i
    change ((x : Δ[1] _⦋n⦌) i.rev.rev).rev.rev = (x : Δ[1] _⦋n⦌) i
    rw [Fin.rev_rev, Fin.rev_rev]
  rw [opFunctor.map_comp, ← Category.assoc, h]
  exact (opFunctorCompOpFunctorIso.inv.naturality e).symm

private theorem oppositeOfClassifier_edge' {T : SSet.{v + 1}} (χ : T.op ⟶ catInfinity.{v})
    (e : (Δ[1] : SSet.{v + 1}) ⟶ T) :
    e ≫ oppositeOfClassifier χ =
      ((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫ χ)) ≫
        catInfinity.oppositeIso.hom := by
  rw [oppositeOfClassifier, ← Category.assoc, ← oppositeEdge_oppositeEdge' e]
  simp only [Functor.map_comp, Category.assoc]

/-- **HTT Proposition 5.5.3.3 (2) in `SSet.{u + 2}`.** A large coCartesian fibration `p : X ⟶ S`
classified by `χ : S ⟶ Ĉat_∞` is a presentable fibration if and only if `χ` factors through
`Pr^L`. -/
theorem ClassifiesLargeCocartesianFibration.isPresentableFibration_iff_factorsThrough_prL
    {X S : SSet.{u + 2}} {p : X ⟶ S} {χ : S ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesLargeCocartesianFibration p χ) :
    IsPresentableFibration.{u, u + 2} p ↔ FactorsThroughSubcategory χ prL.{u} := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  have (t : (Δ[0] : SSet.{u + 2}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
      SSet.yonedaEquiv (e ≫ χ) ∈ prL.{u}.obj (op ⦋1⦌) ↔
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 0)) ∧
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 1)) ∧
        ∃ g', IsQuasicategoryLeftAdjoint g g' := by
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        e ≫ χ = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have := C.2
    have := D.2
    have : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
    have : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
    have hEq := hχ.areEquivalentFunctors_edge e hg hF
    obtain ⟨a, b, ha, hb, -⟩ := id hEq
    have h0 : IsPresentableQuasicategory.{u, u + 1} C.1 ↔
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 0)) :=
      (IsPresentableQuasicategory.ulift_iff.{u, u + 1} C.1).symm.trans
        (isPresentableQuasicategory_iff_of_categoricalEquivalences ha).symm
    have h1 : IsPresentableQuasicategory.{u, u + 1} D.1 ↔
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 1)) :=
      (IsPresentableQuasicategory.ulift_iff.{u, u + 1} D.1).symm.trans
        (isPresentableQuasicategory_iff_of_categoricalEquivalences hb).symm
    rw [hF, mem_prLAt_edgeEquiv_symm_iff.{u, u + 1} F]
    refine ⟨fun ⟨hC, hD, hCol⟩ ↦ ⟨h0.1 hC, h1.1 hD,
      (hEq.exists_rightAdjoint_iff).2 ((exists_rightAdjoint_ulift_iff F).2
        (ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable hC hD.1.1 hCol))⟩,
      fun ⟨hP0, hP1, hAdj⟩ ↦ ⟨h0.2 hP0, h1.2 hP1, ?_⟩⟩
    obtain ⟨G₀, hG₀⟩ := (exists_rightAdjoint_ulift_iff F).1 ((hEq.exists_rightAdjoint_iff).1 hAdj)
    exact preservesSmallColimits_of_isQuasicategoryLeftAdjoint hG₀
  have exists_g (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
  rw [isPresentableFibration_iff_of_cocartesian_associatedLeft_hasRightAdjoint hχ.1,
    factorsThrough_prLAt_iff_edge']
  constructor
  · intro ⟨hfib, hadj⟩ e
    obtain ⟨g, hg⟩ := exists_g e
    exact (key e g hg).2 ⟨hfib _, hfib _, hadj e g hg⟩
  · intro h
    refine ⟨fun s ↦ ?_, fun e g hg ↦ ((key e g hg).1 (h e)).2.2⟩
    obtain ⟨g, hg⟩ := exists_g (SSet.const s)
    have h₀ := ((key _ g hg).1 (h _)).1
    rwa [edgeEndpointPoint_zero, SSet.comp_const] at h₀

/-- **HTT Proposition 5.5.3.3 (1) in `SSet.{u + 2}`.** A large Cartesian fibration `p : X ⟶ S`
classified by `χ : Sᵒᵖ ⟶ Ĉat_∞` (via `oppositeOfClassifier χ`) is a presentable fibration if and
only if `χ` factors through `Pr^R`. -/
theorem ClassifiesLargeCartesianFibration.isPresentableFibration_iff_factorsThrough_prR
    {X S : SSet.{u + 2}} {p : X ⟶ S} {χ : S.op ⟶ largeCatInfinity.{u}}
    (hχ : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ)) :
    IsPresentableFibration.{u, u + 2} p ↔ FactorsThroughSubcategory χ prR.{u} := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hp : InnerFibration p := hχ.1.innerFibration
  have (t : (Δ[0] : SSet.{u + 2}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
      SSet.yonedaEquiv (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫ χ) ∈
          prR.{u}.obj (op ⦋1⦌) ↔
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 1)) ∧
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 0)) ∧
        ∃ f, IsQuasicategoryLeftAdjoint f g := by
    let eOp : (Δ[1] : SSet.{u + 2}) ⟶ S.op := (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        eOp ≫ χ = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have := C.2
    have := D.2
    have : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
    have : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
    have hEq : AreEquivalentFunctors g (L.map F) :=
      hχ.areEquivalentFunctors_edge e hg hF
    obtain ⟨a, b, ha, hb, -⟩ := id hEq
    have h0 : IsPresentableQuasicategory.{u, u + 1} C.1 ↔
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 1)) :=
      (IsPresentableQuasicategory.ulift_iff.{u, u + 1} C.1).symm.trans
        (isPresentableQuasicategory_iff_of_categoricalEquivalences ha).symm
    have h1' : IsPresentableQuasicategory.{u, u + 1} D.1 ↔
        IsPresentableQuasicategory.{u, u + 2} (pullback p (edgeEndpointPoint e 0)) :=
      (IsPresentableQuasicategory.ulift_iff.{u, u + 1} D.1).symm.trans
        (isPresentableQuasicategory_iff_of_categoricalEquivalences hb).symm
    rw [show ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫ χ = catInfinityEdgeOf F from hF,
      mem_prRAt_edgeEquiv_symm_iff.{u, u + 1} F]
    refine ⟨fun ⟨hC, hD, hAcc, hLim⟩ ↦ ⟨h0.1 hC, h1'.1 hD,
      (hEq.exists_leftAdjoint_iff).2 ((exists_leftAdjoint_ulift_iff F).2
        ((PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
          F hC hD).2 ⟨hAcc, hLim⟩))⟩,
      fun ⟨hP1, hP0, hAdj⟩ ↦ ⟨h0.2 hP1, h1'.2 hP0, ?_⟩⟩
    exact (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
      F (h0.2 hP1) (h1'.2 hP0)).1 ((exists_leftAdjoint_ulift_iff F).1 ((hEq.exists_leftAdjoint_iff).1 hAdj))
  have exists_g (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hχ.1)
  rw [isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint hχ.1,
    factorsThrough_prRAt_iff_edge']
  constructor
  · intro ⟨hfib, hadj⟩ e'
    obtain ⟨e, rfl⟩ : ∃ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e = e' := by
      refine ⟨((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e') ≫
        opFunctorCompOpFunctorIso.hom.app S, ?_⟩
      rw [opFunctor.map_comp, ← Category.assoc, oppositeEdge_oppositeEdge' e', Category.assoc]
      have hId : opFunctorCompOpFunctorIso.inv.app S.op ≫
          opFunctor.map (opFunctorCompOpFunctorIso.hom.app S) = 𝟙 S.op := by ext d x; rfl
      rw [hId, Category.comp_id]
    obtain ⟨g, hg⟩ := exists_g e
    exact (key e g hg).2 ⟨hfib _, hfib _, hadj e g hg⟩
  · intro h
    refine ⟨fun s ↦ ?_, fun e g hg ↦ ((key e g hg).1 (h _)).2.2⟩
    obtain ⟨g, hg⟩ := exists_g (SSet.const s)
    have h₀ := ((key _ g hg).1 (h _)).2.1
    rwa [edgeEndpointPoint_zero, SSet.comp_const] at h₀

/-! ### Section 3: Same-universe (`SSet.{u + 1}`) presentable fibration classification -/

private theorem oppositeOfClassifier_surjective {T : SSet.{v + 1}}
    (ψ : T ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ χ : T.op ⟶ catInfinity.{v}, oppositeOfClassifier χ = ψ := by
  refine ⟨opFunctor.map (ψ ≫ catInfinity.oppositeIso.inv) ≫
    opFunctorCompOpFunctorIso.hom.app catInfinity.{v}, ?_⟩
  rw [oppositeOfClassifier, opFunctor.map_comp, ← Category.assoc]
  have h1 : opFunctorCompOpFunctorIso.inv.app T ≫
      opFunctor.map (opFunctor.map (ψ ≫ catInfinity.oppositeIso.inv)) ≫
      opFunctor.map (opFunctorCompOpFunctorIso.hom.app catInfinity.{v}) =
      ψ ≫ catInfinity.oppositeIso.inv := by
    ext d x; rfl
  rw [← Category.assoc, Category.assoc (opFunctorCompOpFunctorIso.inv.app T), h1,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every presentable fibration in `SSet.{u + 1}` is classified, as a Cartesian fibration, by a
functor to `Pr^R`, unique up to homotopy of functors to `Pr^R`. -/
theorem PresentableFibrations.IsPresentableFibration.exists_classifier_prR
    {X S : SSet.{u + 1}} {p : X ⟶ S} (hp : IsPresentableFibration.{u, u + 1} p) :
    ∃ χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ (prR.{u} : SSet.{u + 2}),
      ClassifiesCartesianFibration p (cartesianClassifier (χ ≫ prR.{u}.ι)) ∧
        ∀ χ' : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ (prR.{u} : SSet.{u + 2}),
          ClassifiesCartesianFibration p (cartesianClassifier (χ' ≫ prR.{u}.ι)) ↔
            AreHomotopic χ χ' := by
  obtain ⟨ψ, hψ⟩ := exists_classifiesCartesianFibration hp.isCartesian
  obtain ⟨χ₀, rfl⟩ := oppositeOfClassifier_surjective ψ
  obtain ⟨χ, rfl⟩ := hψ.isPresentableFibration_iff_factorsThrough_prR.1 hp
  exact ⟨χ, hψ, fun χ' ↦
    ⟨fun h ↦ areHomotopic_of_comp_prRAt_ι.{u, u + 1}
        (areHomotopic_oppositeOfClassifier_iff.1 (hψ.areHomotopic h)),
     fun h ↦ hψ.of_areHomotopic (areHomotopic_oppositeOfClassifier_iff.2 (h.comp_right _))⟩⟩

/-- Every functor `S↑ ⟶ Pr^L` classifies a presentable fibration `X ⟶ S` in the same universe
`SSet.{u + 1}`. -/
theorem exists_presentableFibration_of_prL {S : SSet.{u + 1}}
    (χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ (prL.{u} : SSet.{u + 2})) :
    ∃ (X : SSet.{u + 1}) (p : X ⟶ S),
      IsPresentableFibration.{u, u + 1} p ∧
        ClassifiesCocartesianFibration p (χ ≫ prL.{u}.ι) := by
  obtain ⟨X, p, hχ⟩ := exists_small_classifiesCocartesianFibration (χ ≫ prL.{u}.ι)
  exact ⟨X, p, hχ.isPresentableFibration_iff_factorsThrough_prL.2 ⟨χ, rfl⟩, hχ⟩

/-- Every functor `(S↑)ᵒᵖ ⟶ Pr^R` classifies a presentable fibration `X ⟶ S` in the same universe
`SSet.{u + 1}`. -/
theorem exists_presentableFibration_of_prR {S : SSet.{u + 1}}
    (χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ (prR.{u} : SSet.{u + 2})) :
    ∃ (X : SSet.{u + 1}) (p : X ⟶ S),
      IsPresentableFibration.{u, u + 1} p ∧
        ClassifiesCartesianFibration p (cartesianClassifier (χ ≫ prR.{u}.ι)) := by
  obtain ⟨X, p, hχ⟩ := exists_small_classifiesCartesianFibration
    (cartesianClassifier (χ ≫ prR.{u}.ι))
  exact ⟨X, p, hχ.isPresentableFibration_iff_factorsThrough_prR.2 ⟨χ, rfl⟩, hχ⟩

/-- A presentable fibration over `S : SSet.{u + 1}` in the same universe `SSet.{u + 1}`. -/
structure PresentableFibrationOver (S : SSet.{u + 1}) where
  total : SSet.{u + 1}
  hom : total ⟶ S
  isPresentable : IsPresentableFibration.{u, u + 1} hom

/-- Two presentable fibrations over `S` are equivalent if they are equivalent as Cartesian
fibrations (equivalently, by bicartesian equivalence duality, as coCartesian fibrations). -/
@[expose] def PresentableFibrationsEquivalent {S : SSet.{u + 1}}
    (p q : PresentableFibrationOver.{u} S) : Prop :=
  CartesianFibrationsEquivalent p.hom q.hom

/-- Equivalence of presentable fibrations agrees with equivalence of opposite Cartesian fibrations
(i.e. coCartesian fibrations). -/
theorem presentableFibrationsEquivalent_iff_op {S : SSet.{u + 1}}
    (p q : PresentableFibrationOver.{u} S) :
    PresentableFibrationsEquivalent p q ↔
      CartesianFibrationsEquivalent (opFunctor.map p.hom) (opFunctor.map q.hom) :=
  cartesianFibrationsEquivalent_op_iff p.isPresentable.isCartesian p.isPresentable.isCocartesian
    q.isPresentable.isCartesian q.isPresentable.isCocartesian

/-- Setoid of presentable fibrations over `S : SSet.{u + 1}` up to equivalence. -/
@[expose] def presentableFibrationSetoid (S : SSet.{u + 1}) :
    Setoid (PresentableFibrationOver.{u} S) where
  r := PresentableFibrationsEquivalent
  iseqv :=
    ⟨fun p ↦ .refl p.hom,
     fun {p q} h ↦ h.symm p.isPresentable.isCartesian q.isPresentable.isCartesian,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Equivalence classes of presentable fibrations over `S : SSet.{u + 1}`. -/
abbrev PresentableFibrationClasses (S : SSet.{u + 1}) :=
  Quotient (presentableFibrationSetoid.{u} S)

private theorem presentableFibrationsEquivalent_of_prL {S : SSet.{u + 1}}
    {p q : PresentableFibrationOver.{u} S}
    {χp χq : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ (prL.{u} : SSet.{u + 2})}
    (hp : ClassifiesCocartesianFibration p.hom (χp ≫ prL.{u}.ι))
    (hq : ClassifiesCocartesianFibration q.hom (χq ≫ prL.{u}.ι)) :
    PresentableFibrationsEquivalent p q ↔ AreHomotopic χp χq := by
  constructor
  · intro heq
    have heqOp := (presentableFibrationsEquivalent_iff_op p q).1 heq
    have hq' := hq.of_cartesianFibrationsEquivalent_op p.isPresentable.isCocartesian heqOp
    exact areHomotopic_of_comp_prLAt_ι.{u, u + 1} (hp.areHomotopic hq')
  · intro hhom
    have hp' := hp.of_areHomotopic (hhom.comp_right prL.{u}.ι)
    exact (presentableFibrationsEquivalent_iff_op p q).2
      (hp'.cartesianFibrationsEquivalent_op hq)

private theorem presentableFibrationsEquivalent_of_prR {S : SSet.{u + 1}}
    {p q : PresentableFibrationOver.{u} S}
    {χp χq : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ (prR.{u} : SSet.{u + 2})}
    (hp : ClassifiesCartesianFibration p.hom (cartesianClassifier (χp ≫ prR.{u}.ι)))
    (hq : ClassifiesCartesianFibration q.hom (cartesianClassifier (χq ≫ prR.{u}.ι))) :
    PresentableFibrationsEquivalent p q ↔ AreHomotopic χp χq := by
  constructor
  · intro heq
    have hq' := hq.of_cartesianFibrationsEquivalent p.isPresentable.isCartesian heq
    exact areHomotopic_of_comp_prRAt_ι.{u, u + 1}
      (areHomotopic_oppositeOfClassifier_iff.1 (hp.areHomotopic hq'))
  · intro hhom
    have hp' := hp.of_areHomotopic (areHomotopic_oppositeOfClassifier_iff.2 (hhom.comp_right _))
    exact hp'.cartesianFibrationsEquivalent hq

/-- For every `S : SSet.{u + 1}`, `[S↑, Pr^L]` bijects canonically with equivalence classes of
presentable fibrations over `S` (HTT Proposition 5.5.3.3 (2) / proof of Corollary 5.5.3.4). -/
def prLBijectionPresentableFibrations (S : SSet.{u + 1}) :
    (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet ((SSet.uliftFunctor.{u + 2, u + 1}).obj S) (prL.{u} : SSet.{u + 2})) ≃
      PresentableFibrationClasses.{u} S := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let toClass (p : PresentableFibrationOver.{u} S) :=
    SSet.functionSpaceIsoClass (p.isPresentable.exists_classifier_prL.choose)
  let invFun : PresentableFibrationClasses.{u} S →
      (hoFunctor ⋙ isomorphismClasses).obj (functorSimplicialSet (L.obj S) (prL.{u} : SSet.{u + 2})) :=
    Quotient.lift toClass fun p q hpq ↦ by
      change SSet.functionSpaceIsoClass _ = SSet.functionSpaceIsoClass _
      rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
      exact (presentableFibrationsEquivalent_of_prL
        p.isPresentable.exists_classifier_prL.choose_spec.1
        q.isPresentable.exists_classifier_prL.choose_spec.1).1 hpq
  refine (Equiv.ofBijective invFun ⟨?_, ?_⟩).symm
  · intro a b hab
    induction a using Quotient.inductionOn with | _ p =>
    induction b using Quotient.inductionOn with | _ q =>
      apply Quotient.sound
      exact (presentableFibrationsEquivalent_of_prL
        p.isPresentable.exists_classifier_prL.choose_spec.1
        q.isPresentable.exists_classifier_prL.choose_spec.1).2
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hab)
  · intro z
    obtain ⟨χ, rfl⟩ := SSet.functionSpaceIsoClass_surjective (L.obj S) (prL.{u} : SSet.{u + 2}) z
    obtain ⟨X, p, hp, hχ⟩ := exists_presentableFibration_of_prL χ
    let P : PresentableFibrationOver.{u} S := ⟨X, p, hp⟩
    refine ⟨Quotient.mk _ P, ?_⟩
    change SSet.functionSpaceIsoClass (P.isPresentable.exists_classifier_prL.choose) =
      SSet.functionSpaceIsoClass χ
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    exact (P.isPresentable.exists_classifier_prL.choose_spec.2 χ).1 hχ

/-- Evaluation of `prLBijectionPresentableFibrations` on a classifier of a presentable fibration. -/
theorem prLBijectionPresentableFibrations_apply_eq {S : SSet.{u + 1}}
    (p : PresentableFibrationOver.{u} S)
    {χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ (prL.{u} : SSet.{u + 2})}
    (hχ : ClassifiesCocartesianFibration p.hom (χ ≫ prL.{u}.ι)) :
    prLBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χ) = Quotient.mk _ p := by
  refine (Equiv.eq_symm_apply _).1 ?_
  change SSet.functionSpaceIsoClass χ = SSet.functionSpaceIsoClass _
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
  exact ((p.isPresentable.exists_classifier_prL.choose_spec.2 χ).1 hχ).symm

/-- For every `S : SSet.{u + 1}`, `[(S↑)ᵒᵖ, Pr^R]` bijects canonically with equivalence classes of
presentable fibrations over `S` (HTT Proposition 5.5.3.3 (1) / proof of Corollary 5.5.3.4). -/
def prRBijectionPresentableFibrations (S : SSet.{u + 1}) :
    (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op
          (prR.{u} : SSet.{u + 2})) ≃
      PresentableFibrationClasses.{u} S := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let toClass (p : PresentableFibrationOver.{u} S) :=
    SSet.functionSpaceIsoClass (p.isPresentable.exists_classifier_prR.choose)
  let invFun : PresentableFibrationClasses.{u} S →
      (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet (L.obj S).op (prR.{u} : SSet.{u + 2})) :=
    Quotient.lift toClass fun p q hpq ↦ by
      change SSet.functionSpaceIsoClass _ = SSet.functionSpaceIsoClass _
      rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
      exact (presentableFibrationsEquivalent_of_prR
        p.isPresentable.exists_classifier_prR.choose_spec.1
        q.isPresentable.exists_classifier_prR.choose_spec.1).1 hpq
  refine (Equiv.ofBijective invFun ⟨?_, ?_⟩).symm
  · intro a b hab
    induction a using Quotient.inductionOn with | _ p =>
    induction b using Quotient.inductionOn with | _ q =>
      apply Quotient.sound
      exact (presentableFibrationsEquivalent_of_prR
        p.isPresentable.exists_classifier_prR.choose_spec.1
        q.isPresentable.exists_classifier_prR.choose_spec.1).2
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hab)
  · intro z
    obtain ⟨χ, rfl⟩ := SSet.functionSpaceIsoClass_surjective (L.obj S).op (prR.{u} : SSet.{u + 2}) z
    obtain ⟨X, p, hp, hχ⟩ := exists_presentableFibration_of_prR χ
    let P : PresentableFibrationOver.{u} S := ⟨X, p, hp⟩
    refine ⟨Quotient.mk _ P, ?_⟩
    change SSet.functionSpaceIsoClass (P.isPresentable.exists_classifier_prR.choose) =
      SSet.functionSpaceIsoClass χ
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    exact (P.isPresentable.exists_classifier_prR.choose_spec.2 χ).1 hχ

/-- Evaluation of `prRBijectionPresentableFibrations` on a classifier of a presentable fibration. -/
theorem prRBijectionPresentableFibrations_apply_eq {S : SSet.{u + 1}}
    (p : PresentableFibrationOver.{u} S)
    {χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S).op ⟶ (prR.{u} : SSet.{u + 2})}
    (hχ : ClassifiesCartesianFibration p.hom (oppositeOfClassifier (χ ≫ prR.{u}.ι))) :
    prRBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χ) = Quotient.mk _ p := by
  refine (Equiv.eq_symm_apply _).1 ?_
  change SSet.functionSpaceIsoClass χ = SSet.functionSpaceIsoClass _
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
  exact ((p.isPresentable.exists_classifier_prR.choose_spec.2 χ).1 hχ).symm

/-! ### Section 4: HTT Corollary 5.5.3.4 — Canonical bijection `[S, Pr^L] ≃ [Sᵒᵖ, Pr^R]` -/

/-- Two classifying maps `χL : S ⟶ Pr^L` and `χR : Sᵒᵖ ⟶ Pr^R` (for any `S : SSet.{u + 2}`) are
paired when they classify the same (automatically presentable) fibration `p : X ⟶ S` as a
coCartesian and Cartesian fibration respectively. -/
@[expose] def PrLPrRRelated {S : SSet.{u + 2}}
    (χL : S ⟶ (prL.{u} : SSet.{u + 2})) (χR : S.op ⟶ (prR.{u} : SSet.{u + 2})) : Prop :=
  ∃ (X : SSet.{u + 2}) (p : X ⟶ S),
    ClassifiesLargeCocartesianFibration p (χL ≫ prL.{u}.ι) ∧
    ClassifiesLargeCartesianFibration p (oppositeOfClassifier (χR ≫ prR.{u}.ι))

private theorem exists_prLPrRRelated_right {S : SSet.{u + 2}}
    (χL : S ⟶ (prL.{u} : SSet.{u + 2})) :
    ∃ χR : S.op ⟶ (prR.{u} : SSet.{u + 2}), PrLPrRRelated χL χR := by
  obtain ⟨X, p, hL⟩ := exists_large_classifiesCocartesianFibration (χL ≫ prL.{u}.ι)
  have hp : IsPresentableFibration.{u, u + 2} p :=
    hL.isPresentableFibration_iff_factorsThrough_prL.2 ⟨χL, rfl⟩
  have hEss : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ S, IsEssentiallySmallQuasicategory.{u + 1} (pullback p s) :=
    fun s ↦ (isEssentiallySmallQuasicategory_iff_exists_ulift _).2 (hL.exists_fiber_equivalence s)
  obtain ⟨ψ, hψ⟩ := (exists_classifiesLargeCartesianFibration_iff hp.isCartesian).2 hEss
  obtain ⟨χR', rfl⟩ := oppositeOfClassifier_surjective ψ
  obtain ⟨χR, rfl⟩ := hψ.isPresentableFibration_iff_factorsThrough_prR.1 hp
  exact ⟨χR, X, p, hL, hψ⟩

private theorem exists_prLPrRRelated_left {S : SSet.{u + 2}}
    (χR : S.op ⟶ (prR.{u} : SSet.{u + 2})) :
    ∃ χL : S ⟶ (prL.{u} : SSet.{u + 2}), PrLPrRRelated χL χR := by
  obtain ⟨X, p, hR⟩ := exists_large_classifiesCartesianFibration
    (oppositeOfClassifier (χR ≫ prR.{u}.ι))
  have hp : IsPresentableFibration.{u, u + 2} p :=
    hR.isPresentableFibration_iff_factorsThrough_prR.2 ⟨χR, rfl⟩
  have hEss : ∀ s : (Δ[0] : SSet.{u + 2}) ⟶ S, IsEssentiallySmallQuasicategory.{u + 1} (pullback p s) :=
    fun s ↦ (isEssentiallySmallQuasicategory_iff_exists_ulift _).2 ⟨_, hR.exists_fiber_equivalence s⟩
  obtain ⟨χL', hL⟩ := (exists_classifiesLargeCocartesianFibration_iff hp.isCocartesian).2 hEss
  obtain ⟨χL, rfl⟩ := hL.isPresentableFibration_iff_factorsThrough_prL.1 hp
  exact ⟨χL, X, p, hL, hR⟩

private theorem prLPrRRelated_unique_right {S : SSet.{u + 2}}
    {χL₁ χL₂ : S ⟶ (prL.{u} : SSet.{u + 2})} {χR₁ χR₂ : S.op ⟶ (prR.{u} : SSet.{u + 2})}
    (h₁ : PrLPrRRelated χL₁ χR₁) (h₂ : PrLPrRRelated χL₂ χR₂) (hL : AreHomotopic χL₁ χL₂) :
    AreHomotopic χR₁ χR₂ := by
  obtain ⟨X₁, p₁, hL₁, hR₁⟩ := h₁
  obtain ⟨X₂, p₂, hL₂, hR₂⟩ := h₂
  have hp₁ : IsPresentableFibration.{u, u + 2} p₁ :=
    hL₁.isPresentableFibration_iff_factorsThrough_prL.2 ⟨χL₁, rfl⟩
  have hp₂ : IsPresentableFibration.{u, u + 2} p₂ :=
    hL₂.isPresentableFibration_iff_factorsThrough_prL.2 ⟨χL₂, rfl⟩
  have hL₁' := hL₁.of_areHomotopic (hL.comp_right prL.{u}.ι)
  have heqOp := hL₁'.cartesianFibrationsEquivalent_op hL₂
  have heq : CartesianFibrationsEquivalent p₁ p₂ :=
    (cartesianFibrationsEquivalent_op_iff hp₁.isCartesian hp₁.isCocartesian
      hp₂.isCartesian hp₂.isCocartesian).2 heqOp
  have hR₁' := hR₂.of_cartesianFibrationsEquivalent hp₁.isCartesian heq
  exact areHomotopic_of_comp_prRAt_ι.{u, u + 1}
    (areHomotopic_oppositeOfClassifier_iff.1 (hR₁.areHomotopic hR₁'))

private theorem prLPrRRelated_unique_left {S : SSet.{u + 2}}
    {χL₁ χL₂ : S ⟶ (prL.{u} : SSet.{u + 2})} {χR₁ χR₂ : S.op ⟶ (prR.{u} : SSet.{u + 2})}
    (h₁ : PrLPrRRelated χL₁ χR₁) (h₂ : PrLPrRRelated χL₂ χR₂) (hR : AreHomotopic χR₁ χR₂) :
    AreHomotopic χL₁ χL₂ := by
  obtain ⟨X₁, p₁, hL₁, hR₁⟩ := h₁
  obtain ⟨X₂, p₂, hL₂, hR₂⟩ := h₂
  have hp₁ : IsPresentableFibration.{u, u + 2} p₁ :=
    hL₁.isPresentableFibration_iff_factorsThrough_prL.2 ⟨χL₁, rfl⟩
  have hp₂ : IsPresentableFibration.{u, u + 2} p₂ :=
    hL₂.isPresentableFibration_iff_factorsThrough_prL.2 ⟨χL₂, rfl⟩
  have hR₁' := hR₁.of_areHomotopic (areHomotopic_oppositeOfClassifier_iff.2 (hR.comp_right prR.{u}.ι))
  have heq := hR₁'.cartesianFibrationsEquivalent hR₂
  have heqOp : CartesianFibrationsEquivalent (opFunctor.map p₁) (opFunctor.map p₂) :=
    (cartesianFibrationsEquivalent_op_iff hp₁.isCartesian hp₁.isCocartesian
      hp₂.isCartesian hp₂.isCocartesian).1 heq
  have hL₁' := hL₂.of_cartesianFibrationsEquivalent_op hp₁.isCocartesian heqOp
  exact areHomotopic_of_comp_prLAt_ι.{u, u + 1} (hL₁.areHomotopic hL₁')

private theorem prLPrRRelated_pullback {S' S : SSet.{u + 2}} (f : S' ⟶ S)
    {χL : S ⟶ (prL.{u} : SSet.{u + 2})} {χR : S.op ⟶ (prR.{u} : SSet.{u + 2})}
    (h : PrLPrRRelated χL χR) :
    PrLPrRRelated (f ≫ χL) (opFunctor.map f ≫ χR) := by
  obtain ⟨X, p, hL, hR⟩ := h
  refine ⟨pullback p f, pullback.snd p f, ?_, ?_⟩
  · have h1 := hL.of_isPullback (IsPullback.of_hasPullback p f)
    rwa [Category.assoc]
  · have h2 := hR.of_isPullback (IsPullback.of_hasPullback p f)
    have heq : f ≫ oppositeOfClassifier (χR ≫ prR.{u}.ι) =
        oppositeOfClassifier ((opFunctor.map f ≫ χR) ≫ prR.{u}.ι) := by
      ext d x; rfl
    rwa [heq] at h2

/-- **HTT Corollary 5.5.3.4 (canonical bijection).** For every simplicial set `S : SSet.{u + 2}`,
there is a canonical bijection `[S, Pr^L] ≃ [Sᵒᵖ, Pr^R]`, where `[S, C]` is the type of
equivalence classes of objects of `Fun(S, C)`. -/
def prLToPrRBijection (S : SSet.{u + 2}) :
    (hoFunctor ⋙ isomorphismClasses).obj (functorSimplicialSet S (prL.{u} : SSet.{u + 2})) ≃
      (hoFunctor ⋙ isomorphismClasses).obj (functorSimplicialSet S.op (prR.{u} : SSet.{u + 2})) := by
  let toFun : (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet S (prL.{u} : SSet.{u + 2})) →
      (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet S.op (prR.{u} : SSet.{u + 2})) := fun z ↦
    SSet.functionSpaceIsoClass
      (exists_prLPrRRelated_right (SSet.functionSpaceIsoClass_surjective S _ z).choose).choose
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro z₁ z₂ h
    have hz₁ := (SSet.functionSpaceIsoClass_surjective S (prL.{u} : SSet.{u + 2}) z₁).choose_spec
    have hz₂ := (SSet.functionSpaceIsoClass_surjective S (prL.{u} : SSet.{u + 2}) z₂).choose_spec
    have hR : AreHomotopic
        (exists_prLPrRRelated_right (SSet.functionSpaceIsoClass_surjective S _ z₁).choose).choose
        (exists_prLPrRRelated_right (SSet.functionSpaceIsoClass_surjective S _ z₂).choose).choose :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h
    have hL := prLPrRRelated_unique_left
      (exists_prLPrRRelated_right _).choose_spec
      (exists_prLPrRRelated_right _).choose_spec hR
    rw [← hz₁, ← hz₂]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hL
  · intro w
    obtain ⟨χR, rfl⟩ := SSet.functionSpaceIsoClass_surjective S.op (prR.{u} : SSet.{u + 2}) w
    obtain ⟨χL, hRel⟩ := exists_prLPrRRelated_left χR
    refine ⟨SSet.functionSpaceIsoClass χL, ?_⟩
    change SSet.functionSpaceIsoClass _ = SSet.functionSpaceIsoClass χR
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    have hEq := (SSet.functionSpaceIsoClass_surjective S (prL.{u} : SSet.{u + 2})
      (SSet.functionSpaceIsoClass χL)).choose_spec
    exact prLPrRRelated_unique_right
      (exists_prLPrRRelated_right _).choose_spec hRel
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hEq)

/-- Characterization of `prLToPrRBijection` via simultaneous classification of a presentable
fibration over `S`. -/
theorem prLToPrRBijection_eq_iff {S : SSet.{u + 2}}
    (χL : S ⟶ (prL.{u} : SSet.{u + 2})) (χR : S.op ⟶ (prR.{u} : SSet.{u + 2})) :
    prLToPrRBijection S (SSet.functionSpaceIsoClass χL) = SSet.functionSpaceIsoClass χR ↔
      PrLPrRRelated χL χR := by
  have hChoice := (SSet.functionSpaceIsoClass_surjective S (prL.{u} : SSet.{u + 2})
    (SSet.functionSpaceIsoClass χL)).choose_spec
  have hHomL : AreHomotopic
      (SSet.functionSpaceIsoClass_surjective S (prL.{u} : SSet.{u + 2})
        (SSet.functionSpaceIsoClass χL)).choose χL :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hChoice
  have hRel := (exists_prLPrRRelated_right
    (SSet.functionSpaceIsoClass_surjective S (prL.{u} : SSet.{u + 2})
      (SSet.functionSpaceIsoClass χL)).choose).choose_spec
  constructor
  · intro hEq
    have hHomR : AreHomotopic
        (exists_prLPrRRelated_right _).choose χR :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hEq
    obtain ⟨X, p, hL, hR⟩ := hRel
    exact ⟨X, p, hL.of_areHomotopic (hHomL.comp_right _),
      hR.of_areHomotopic (areHomotopic_oppositeOfClassifier_iff.2 (hHomR.comp_right _))⟩
  · intro hRel'
    change SSet.functionSpaceIsoClass _ = SSet.functionSpaceIsoClass χR
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    exact prLPrRRelated_unique_right hRel hRel' hHomL

/-- **Naturality of `prLToPrRBijection`.** For every `f : S' ⟶ S` in `SSet.{u + 2}`,
`prLToPrRBijection` intertwines precomposition with `f` and precomposition with `fᵒᵖ`. -/
theorem prLToPrRBijection_naturality {S' S : SSet.{u + 2}} (f : S' ⟶ S)
    (χL : S ⟶ (prL.{u} : SSet.{u + 2})) (χR : S.op ⟶ (prR.{u} : SSet.{u + 2}))
    (h : prLToPrRBijection S (SSet.functionSpaceIsoClass χL) = SSet.functionSpaceIsoClass χR) :
    prLToPrRBijection S' (SSet.functionSpaceIsoClass (f ≫ χL)) =
      SSet.functionSpaceIsoClass (opFunctor.map f ≫ χR) :=
  (prLToPrRBijection_eq_iff _ _).2 (prLPrRRelated_pullback f ((prLToPrRBijection_eq_iff _ _).1 h))

/-- Compatibility of `prLToPrRBijection` with the `SSet.{u + 1}` presentable-fibration bijections
`prLBijectionPresentableFibrations` and `prRBijectionPresentableFibrations`. -/
theorem prLToPrRBijection_ulift_eq (S : SSet.{u + 1})
    (z : (hoFunctor ⋙ isomorphismClasses).obj
      (functorSimplicialSet ((SSet.uliftFunctor.{u + 2, u + 1}).obj S) (prL.{u} : SSet.{u + 2}))) :
    prLToPrRBijection ((SSet.uliftFunctor.{u + 2, u + 1}).obj S) z =
      (prRBijectionPresentableFibrations S).symm (prLBijectionPresentableFibrations S z) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨χL, rfl⟩ := SSet.functionSpaceIsoClass_surjective (L.obj S) (prL.{u} : SSet.{u + 2}) z
  obtain ⟨X, p, hp, hL⟩ := exists_presentableFibration_of_prL χL
  let P : PresentableFibrationOver.{u} S := ⟨X, p, hp⟩
  have hEqP : prLBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χL) =
      Quotient.mk _ P := by
    apply (prLBijectionPresentableFibrations S).symm.injective
    have hSymm : (prLBijectionPresentableFibrations S).symm
        (prLBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χL)) =
        SSet.functionSpaceIsoClass χL :=
      (prLBijectionPresentableFibrations S).symm_apply_apply _
    rw [hSymm]
    change SSet.functionSpaceIsoClass χL =
      SSet.functionSpaceIsoClass (P.isPresentable.exists_classifier_prL.choose)
    rw [← areHomotopic_iff_functionSpaceIsoClass_eq]
    exact ((P.isPresentable.exists_classifier_prL.choose_spec.2 χL).1 hL).symm
  rw [hEqP]
  let χR := P.isPresentable.exists_classifier_prR.choose
  have hR : ClassifiesCartesianFibration p (cartesianClassifier (χR ≫ prR.{u}.ι)) :=
    P.isPresentable.exists_classifier_prR.choose_spec.1
  change prLToPrRBijection (L.obj S) (SSet.functionSpaceIsoClass χL) =
    SSet.functionSpaceIsoClass χR
  rw [prLToPrRBijection_eq_iff]
  exact ⟨L.obj X, L.map p, (classifiesCocartesianFibration_iff_large hp.isCocartesian _).1 hL,
    hR.classifiesLarge⟩

/-! ### Section 5: HTT Corollary 5.5.3.4 — Canonical isomorphism `Pr^L ≃ (Pr^R)ᵒᵖ` in `hCat_∞` -/

/-- Natural bijection `[S, Pr^L] ≃ [S, (Pr^R)ᵒᵖ]` obtained by composing `prLToPrRBijection` with
`opFunctorIsoClassesEquiv`. -/
def prLToPrROpBijection (S : SSet.{u + 2}) :
    (hoFunctor ⋙ isomorphismClasses).obj (functorSimplicialSet S (prL.{u} : SSet.{u + 2})) ≃
      (hoFunctor ⋙ isomorphismClasses).obj
        (functorSimplicialSet S ((prR.{u} : SSet.{u + 2})).op) :=
  (prLToPrRBijection S).trans (opFunctorIsoClassesEquiv S (prR.{u} : SSet.{u + 2}))

/-- Evaluation of `prLToPrROpBijection` as `opFunctorIsoClassesEquiv ∘ prLToPrRBijection`. -/
theorem prLToPrROpBijection_apply {S : SSet.{u + 2}}
    (x : (hoFunctor ⋙ isomorphismClasses).obj
      (functorSimplicialSet S (prL.{u} : SSet.{u + 2}))) :
    prLToPrROpBijection S x =
      opFunctorIsoClassesEquiv S (prR.{u} : SSet.{u + 2}) (prLToPrRBijection S x) := by
  rfl

/-- Naturality of `prLToPrROpBijection` in `f : S' ⟶ S`. -/
theorem prLToPrROpBijection_naturality {S' S : SSet.{u + 2}} (f : S' ⟶ S)
    (χL : S ⟶ (prL.{u} : SSet.{u + 2})) (ψ : S ⟶ ((prR.{u} : SSet.{u + 2})).op)
    (h : prLToPrROpBijection S (SSet.functionSpaceIsoClass χL) = SSet.functionSpaceIsoClass ψ) :
    prLToPrROpBijection S' (SSet.functionSpaceIsoClass (f ≫ χL)) =
      SSet.functionSpaceIsoClass (f ≫ ψ) := by
  let χR : S.op ⟶ (prR.{u} : SSet.{u + 2}) :=
    opFunctor.map ψ ≫ opFunctorCompOpFunctorIso.hom.app (prR.{u} : SSet.{u + 2})
  have hψ : opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map χR = ψ := by ext d x; rfl
  have h1 : prLToPrRBijection S (SSet.functionSpaceIsoClass χL) = SSet.functionSpaceIsoClass χR := by
    apply (opFunctorIsoClassesEquiv S (prR.{u} : SSet.{u + 2})).injective
    rw [opFunctorIsoClassesEquiv_apply, hψ]
    exact h
  have h2 := prLToPrRBijection_naturality f χL χR h1
  change opFunctorIsoClassesEquiv S' _ (prLToPrRBijection S' (SSet.functionSpaceIsoClass (f ≫ χL))) = _
  rw [h2, opFunctorIsoClassesEquiv_apply]
  have hfψ : opFunctorCompOpFunctorIso.inv.app S' ≫ opFunctor.map (opFunctor.map f ≫ χR) =
      f ≫ ψ := by
    ext d x; rfl
  rw [hfψ]

/-- The canonical map `Pr^L ⟶ (Pr^R)ᵒᵖ` representing `prLToPrROpBijection` at `𝟙 Pr^L`
(HTT Corollary 5.5.3.4). -/
def prLToPrROp : (prL.{u} : SSet.{u + 2}) ⟶ ((prR.{u} : SSet.{u + 2})).op :=
  (SSet.functionSpaceIsoClass_surjective (prL.{u} : SSet.{u + 2}) ((prR.{u} : SSet.{u + 2})).op
    (prLToPrROpBijection (prL.{u} : SSet.{u + 2})
      (SSet.functionSpaceIsoClass (𝟙 (prL.{u} : SSet.{u + 2}))))).choose

/-- The canonical inverse map `(Pr^R)ᵒᵖ ⟶ Pr^L` representing `(prLToPrROpBijection)⁻¹` at
`𝟙 (Pr^R)ᵒᵖ`. -/
def prROpToPrL : ((prR.{u} : SSet.{u + 2})).op ⟶ (prL.{u} : SSet.{u + 2}) :=
  (SSet.functionSpaceIsoClass_surjective ((prR.{u} : SSet.{u + 2})).op (prL.{u} : SSet.{u + 2})
    ((prLToPrROpBijection ((prR.{u} : SSet.{u + 2})).op).symm
      (SSet.functionSpaceIsoClass (𝟙 ((prR.{u} : SSet.{u + 2})).op)))).choose

private theorem prLToPrROp_spec :
    prLToPrROpBijection (prL.{u} : SSet.{u + 2})
        (SSet.functionSpaceIsoClass (𝟙 (prL.{u} : SSet.{u + 2}))) =
      SSet.functionSpaceIsoClass prLToPrROp.{u} :=
  (SSet.functionSpaceIsoClass_surjective (prL.{u} : SSet.{u + 2}) ((prR.{u} : SSet.{u + 2})).op
    _).choose_spec.symm

private theorem prROpToPrL_spec :
    prLToPrROpBijection ((prR.{u} : SSet.{u + 2})).op
        (SSet.functionSpaceIsoClass prROpToPrL.{u}) =
      SSet.functionSpaceIsoClass (𝟙 ((prR.{u} : SSet.{u + 2})).op) := by
  have h := (SSet.functionSpaceIsoClass_surjective ((prR.{u} : SSet.{u + 2})).op
    (prL.{u} : SSet.{u + 2})
    ((prLToPrROpBijection ((prR.{u} : SSet.{u + 2})).op).symm
      (SSet.functionSpaceIsoClass (𝟙 ((prR.{u} : SSet.{u + 2})).op)))).choose_spec
  change SSet.functionSpaceIsoClass prROpToPrL.{u} =
    (prLToPrROpBijection ((prR.{u} : SSet.{u + 2})).op).symm
      (SSet.functionSpaceIsoClass (𝟙 ((prR.{u} : SSet.{u + 2})).op)) at h
  exact (congrArg (prLToPrROpBijection ((prR.{u} : SSet.{u + 2})).op) h).trans
    (Equiv.apply_symm_apply _ _)

/-- For every simplicial set `S : SSet.{u + 2}` and `χ : S ⟶ Pr^L`, `prLToPrROpBijection S` is
given by postcomposition with `prLToPrROp`. -/
theorem prLToPrROpBijection_eq_postcomp {S : SSet.{u + 2}} (χ : S ⟶ (prL.{u} : SSet.{u + 2})) :
    prLToPrROpBijection S (SSet.functionSpaceIsoClass χ) =
      SSet.functionSpaceIsoClass (χ ≫ prLToPrROp.{u}) := by
  have h := prLToPrROpBijection_naturality χ (𝟙 (prL.{u} : SSet.{u + 2})) prLToPrROp.{u}
    prLToPrROp_spec
  rwa [Category.comp_id] at h

/-- `prROpToPrL ≫ prLToPrROp` is homotopic to `𝟙 (Pr^R)ᵒᵖ`. -/
theorem prROpToPrL_comp_prLToPrROp :
    AreHomotopic (prROpToPrL.{u} ≫ prLToPrROp.{u}) (𝟙 ((prR.{u} : SSet.{u + 2})).op) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, ← prLToPrROpBijection_eq_postcomp]
  exact prROpToPrL_spec

/-- `prLToPrROp ≫ prROpToPrL` is homotopic to `𝟙 Pr^L`. -/
theorem prLToPrROp_comp_prROpToPrL :
    AreHomotopic (prLToPrROp.{u} ≫ prROpToPrL.{u}) (𝟙 (prL.{u} : SSet.{u + 2})) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  apply (prLToPrROpBijection (prL.{u} : SSet.{u + 2})).injective
  have h := prLToPrROpBijection_naturality prLToPrROp.{u} prROpToPrL.{u}
    (𝟙 ((prR.{u} : SSet.{u + 2})).op) prROpToPrL_spec
  rw [Category.comp_id] at h
  exact h.trans prLToPrROp_spec.symm

/-- **HTT Corollary 5.5.3.4 (categorical equivalence).** `prLToPrROp : Pr^L ⟶ (Pr^R)ᵒᵖ` is a
categorical equivalence of ∞-categories. -/
theorem categoricalEquivalences_prLToPrROp :
    SSet.categoricalEquivalences prLToPrROp.{u} := by
  have : ((prR.{u} : SSet.{u + 2})).op.Quasicategory := quasicategory_op
  exact (categoricalEquivalences_iff_exists_inverse prLToPrROp.{u}).2
    ⟨prROpToPrL.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 prLToPrROp_comp_prROpToPrL,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 prROpToPrL_comp_prLToPrROp⟩

/-- **HTT Corollary 5.5.3.4 (`SimplicialMap.IsCategoricalEquivalence`).** -/
theorem isCategoricalEquivalence_prLToPrROp :
    SimplicialMap.IsCategoricalEquivalence prLToPrROp.{u} :=
  .of_categoricalEquivalences _ categoricalEquivalences_prLToPrROp

/-- **HTT Corollary 5.5.3.4 (isomorphism in the homotopy category of ∞-categories).**
The canonical isomorphism `Pr^L ≅ (Pr^R)ᵒᵖ` in the homotopy category of ∞-categories
(the localization of `SSet.{u + 2}` at `SSet.categoricalEquivalences`). -/
def prLIsoPrROpHomotopyCategory :
    (MorphismProperty.Q SSet.categoricalEquivalences.{u + 2}).obj (prL.{u} : SSet.{u + 2}) ≅
      (MorphismProperty.Q SSet.categoricalEquivalences.{u + 2}).obj
        ((prR.{u} : SSet.{u + 2})).op :=
  haveI : IsIso ((MorphismProperty.Q SSet.categoricalEquivalences.{u + 2}).map prLToPrROp.{u}) :=
    Localization.inverts (MorphismProperty.Q SSet.categoricalEquivalences.{u + 2})
      SSet.categoricalEquivalences.{u + 2} prLToPrROp.{u} categoricalEquivalences_prLToPrROp
  asIso ((MorphismProperty.Q SSet.categoricalEquivalences.{u + 2}).map prLToPrROp.{u})

/-- Uniqueness up to homotopy: any map `F : Pr^L ⟶ (Pr^R)ᵒᵖ` inducing `prLToPrROpBijection` is
homotopic to `prLToPrROp`. -/
theorem prLToPrROp_unique_areHomotopic
    (F : (prL.{u} : SSet.{u + 2}) ⟶ ((prR.{u} : SSet.{u + 2})).op)
    (hF : ∀ (S : SSet.{u + 2}) (χ : S ⟶ (prL.{u} : SSet.{u + 2})),
      prLToPrROpBijection S (SSet.functionSpaceIsoClass χ) =
        SSet.functionSpaceIsoClass (χ ≫ F)) :
    AreHomotopic F prLToPrROp.{u} := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  have h := hF (prL.{u} : SSet.{u + 2}) (𝟙 (prL.{u} : SSet.{u + 2}))
  rw [Category.id_comp] at h
  exact h.symm.trans prLToPrROp_spec

private theorem exists_adjoint_of_areEquivalentFunctors_ulift
    {A B : SSet.{v + 1}} [A.Quasicategory] [B.Quasicategory]
    {C D C' D' : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    [C'.Quasicategory] [D'.Quasicategory]
    {gL : A ⟶ B} {gR : B ⟶ A} {F : C ⟶ D} {G : D' ⟶ C'}
    (hAdj : IsQuasicategoryLeftAdjoint gL gR)
    (hEqL : AreEquivalentFunctors gL (SSet.uliftFunctor.{v + 1, v}.map F))
    (hEqR : AreEquivalentFunctors gR (SSet.uliftFunctor.{v + 1, v}.map G)) :
    ∃ (a : C ⟶ C') (b : D ⟶ D') (F' : C' ⟶ D'),
      SSet.categoricalEquivalences a ∧ SSet.categoricalEquivalences b ∧
      AreHomotopic (a ≫ F') (F ≫ b) ∧ IsQuasicategoryLeftAdjoint F' G := by
  let L := SSet.uliftFunctor.{v + 1, v}
  have : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have : (L.obj C').Quasicategory := (quasicategory_ulift_iff C').2 inferInstance
  have : (L.obj D').Quasicategory := (quasicategory_ulift_iff D').2 inferInstance
  obtain ⟨u₀, u₁, hu₀, hu₁, hSquareL⟩ := hEqL
  obtain ⟨v₁, v₀, hv₁, hv₀, hSquareR⟩ := hEqR
  obtain ⟨u₀', hu₀L, hu₀R⟩ := (categoricalEquivalences_iff_exists_inverse u₀).1 hu₀
  obtain ⟨u₁', hu₁L, hu₁R⟩ := (categoricalEquivalences_iff_exists_inverse u₁).1 hu₁
  have hu₀' : SSet.categoricalEquivalences u₀' :=
    (categoricalEquivalences_iff_exists_inverse u₀').2 ⟨u₀, hu₀R, hu₀L⟩
  have hu₁' : SSet.categoricalEquivalences u₁' :=
    (categoricalEquivalences_iff_exists_inverse u₁').2 ⟨u₁, hu₁R, hu₁L⟩
  obtain ⟨v₀', hv₀L, hv₀R⟩ := (categoricalEquivalences_iff_exists_inverse v₀).1 hv₀
  obtain ⟨v₁', hv₁L, hv₁R⟩ := (categoricalEquivalences_iff_exists_inverse v₁).1 hv₁
  have hv₀' : SSet.categoricalEquivalences v₀' :=
    (categoricalEquivalences_iff_exists_inverse v₀').2 ⟨v₀, hv₀R, hv₀L⟩
  have hv₁' : SSet.categoricalEquivalences v₁' :=
    (categoricalEquivalences_iff_exists_inverse v₁').2 ⟨v₁, hv₁R, hv₁L⟩
  obtain ⟨a, ha⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective (u₀' ≫ v₀)
  obtain ⟨b, hb⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective (u₁' ≫ v₁)
  obtain ⟨F', hF'⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective (v₀' ≫ gL ≫ v₁)
  have haCat : SSet.categoricalEquivalences a :=
    (categoricalEquivalences_uliftFunctor_map_iff a).1
      (ha ▸ SSet.categoricalEquivalences.comp_mem _ _ hu₀' hv₀)
  have hbCat : SSet.categoricalEquivalences b :=
    (categoricalEquivalences_uliftFunctor_map_iff b).1
      (hb ▸ SSet.categoricalEquivalences.comp_mem _ _ hu₁' hv₁)
  have hv₀L' : AreHomotopic (v₀ ≫ v₀') (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₀L
  have hv₁L' : AreHomotopic (v₁ ≫ v₁') (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁L
  have hv₁R' : AreHomotopic (v₁' ≫ v₁) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv₁R
  have hAdjF'L : IsQuasicategoryLeftAdjoint (L.map F') (L.map G) := by
    rw [hF']
    refine hAdj.of_categoricalEquivalences hv₀' hv₁' ?_ ?_
    · have h1 := hv₁L'.comp_left (v₀' ≫ gL)
      simpa only [Category.assoc, Category.comp_id] using h1
    · have hA := (hSquareR.symm.comp_right v₀').comp_left v₁'
      have hL1 : AreHomotopic (v₁' ≫ (v₁ ≫ L.map G) ≫ v₀') (L.map G ≫ v₀') := by
        simpa only [Category.assoc, Category.id_comp] using (hv₁R'.comp_right (L.map G ≫ v₀'))
      have hR1 : AreHomotopic (v₁' ≫ (gR ≫ v₀) ≫ v₀') (v₁' ≫ gR) := by
        simpa only [Category.assoc, Category.comp_id] using (hv₀L'.comp_left (v₁' ≫ gR))
      exact hL1.symm.trans (hA.trans hR1)
  have hSq : AreHomotopic (L.map (a ≫ F')) (L.map (F ≫ b)) := by
    rw [L.map_comp, L.map_comp, ha, hb, hF']
    have hu₀R' : AreHomotopic (u₀' ≫ u₀) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hu₀R
    have hu₁L' : AreHomotopic (u₁ ≫ u₁') (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hu₁L
    have h1 : AreHomotopic ((u₀' ≫ v₀) ≫ v₀' ≫ gL ≫ v₁) (u₀' ≫ gL ≫ v₁) := by
      have := (hv₀L'.comp_left u₀').comp_right (gL ≫ v₁)
      simpa only [Category.assoc, Category.id_comp, Category.comp_id] using this
    have h2 : AreHomotopic (u₀' ≫ gL ≫ v₁) (L.map F ≫ u₁' ≫ v₁) := by
      have hA := (hSquareL.comp_left u₀').comp_right (u₁' ≫ v₁)
      have hL2 : AreHomotopic (u₀' ≫ (gL ≫ u₁) ≫ u₁' ≫ v₁) (u₀' ≫ gL ≫ v₁) := by
        have := (hu₁L'.comp_left (u₀' ≫ gL)).comp_right v₁
        simpa only [Category.assoc, Category.comp_id] using this
      have hR2 : AreHomotopic (u₀' ≫ (u₀ ≫ L.map F) ≫ u₁' ≫ v₁) (L.map F ≫ u₁' ≫ v₁) := by
        have := hu₀R'.comp_right (L.map F ≫ u₁' ≫ v₁)
        simpa only [Category.assoc, Category.id_comp] using this
      exact hL2.symm.trans (hA.trans hR2)
    exact h1.trans h2
  exact ⟨a, b, F', haCat, hbCat, areHomotopic_of_uliftFunctor_map hSq,
    isQuasicategoryLeftAdjoint_of_uliftFunctor_map hAdjF'L⟩

/-- Action of `prLToPrROp` on morphisms: for any morphism `F : C ⟶ D` in `Pr^L`, the image of `F`
under `prLToPrROp` (viewed as a morphism `G : D' ⟶ C'` in `Pr^R`) forms an adjoint pair with `F`
up to equivalences `C ≃ C'` and `D ≃ D'`. -/
theorem prLToPrROp_edge_isQuasicategoryLeftAdjoint
    {C D : SmallQuasicategory.{u + 1}} (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1)
    {F : C.1 ⟶ D.1} (hF : PresheafAmbient.PreservesSmallColimits.{u, u + 1} F) :
    let eL : (Δ[1] : SSet.{u + 2}) ⟶ (prL.{u} : SSet.{u + 2}) :=
      Subcomplex.lift (catInfinityEdgeOf F) (by
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
        exact (mem_prLAt_edgeEquiv_symm_iff.{u, u + 1} F).2 ⟨hC, hD, hF⟩)
    let eR : (Δ[1] : SSet.{u + 2}) ⟶ (prR.{u} : SSet.{u + 2}) :=
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (eL ≫ prLToPrROp.{u}) ≫ opFunctorCompOpFunctorIso.hom.app _
    ∀ {D' C' : SmallQuasicategory.{u + 1}} {G : D'.1 ⟶ C'.1},
      eR ≫ prR.{u}.ι = catInfinityEdgeOf G →
      ∃ (a : C.1 ⟶ C'.1) (b : D.1 ⟶ D'.1) (F' : C'.1 ⟶ D'.1),
        SSet.categoricalEquivalences a ∧ SSet.categoricalEquivalences b ∧
        AreHomotopic (a ≫ F') (F ≫ b) ∧ IsQuasicategoryLeftAdjoint F' G := by
  intro eL eR D' C' G hG
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have := C.2; have := D.2; have := C'.2; have := D'.2
  have : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  have : (L.obj C'.1).Quasicategory := (quasicategory_ulift_iff C'.1).2 C'.2
  have : (L.obj D'.1).Quasicategory := (quasicategory_ulift_iff D'.1).2 D'.2
  let χR : (Δ[1] : SSet.{u + 2}).op ⟶ (prR.{u} : SSet.{u + 2}) :=
    opFunctor.map (eL ≫ prLToPrROp.{u}) ≫ opFunctorCompOpFunctorIso.hom.app _
  have hRel : PrLPrRRelated eL χR := by
    rw [← prLToPrRBijection_eq_iff]
    apply (opFunctorIsoClassesEquiv (Δ[1] : SSet.{u + 2}) (prR.{u} : SSet.{u + 2})).injective
    have hψ : opFunctorCompOpFunctorIso.inv.app Δ[1] ≫ opFunctor.map χR = eL ≫ prLToPrROp.{u} := by
      ext d x; rfl
    rw [opFunctorIsoClassesEquiv_apply, hψ]
    exact prLToPrROpBijection_eq_postcomp eL
  obtain ⟨X, p, hL, hR⟩ := hRel
  have hp : IsPresentableFibration.{u, u + 2} p :=
    hL.isPresentableFibration_iff_factorsThrough_prL.2 ⟨eL, rfl⟩
  have hpIn : InnerFibration p := hp.isCartesian.innerFibration
  have (t : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  let M := IntervalCorrespondence.ofEdge p (𝟙 (Δ[1] : SSet.{u + 2}))
  have hMCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p (𝟙 _)) hp.isCartesian
  have hMCocart : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p (𝟙 _)) hp.isCocartesian
  obtain ⟨gL, hgL⟩ := M.exists_isAssociatedLeft hMCocart
  obtain ⟨gR, hgR⟩ := M.exists_isAssociatedRight hMCart
  have hAdj_g : IsQuasicategoryLeftAdjoint gL gR :=
    ⟨⟨M, inferInstance, inferInstance, hMCart, hMCocart⟩, hgL, hgR⟩
  have heL_eq : 𝟙 (Δ[1] : SSet.{u + 2}) ≫ (eL ≫ prL.{u}.ι) = catInfinityEdgeOf F := by
    rw [Category.id_comp]; exact Subcomplex.lift_ι _ _
  have heR_eq : ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
      (χR ≫ prR.{u}.ι) = catInfinityEdgeOf G := by
    rw [opFunctor.map_id, Category.comp_id, ← Category.assoc]
    exact hG
  have hEqL : AreEquivalentFunctors gL (L.map F) :=
    hL.areEquivalentFunctors_edge (𝟙 _) hgL heL_eq
  have hEqR : AreEquivalentFunctors gR (L.map G) :=
    hR.areEquivalentFunctors_edge (𝟙 _) hgR heR_eq
  exact exists_adjoint_of_areEquivalentFunctors_ulift hAdj_g hEqL hEqR

end

end HigherToposTheory
