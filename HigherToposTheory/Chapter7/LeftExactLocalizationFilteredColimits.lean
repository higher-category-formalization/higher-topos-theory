module

public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter7.ToposFilteredColimits

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Left exact filtered colimits in localizations and topoi

This file formalizes
[HTT Definition 7.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787),
adjunction and `IsLocalizationFunctor` corollaries of
[HTT Example 7.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787), and the finite-`n`
and presentability statements of
[HTT Example 7.3.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=788)
(April 9, 2017, printed pp. 769–770), building on
`HigherToposTheory.Chapter7.FilteredColimitsOfLocalizations` and
`HigherToposTheory.Chapter7.ToposFilteredColimits`:

- **HTT Definition 7.3.4.2** (`IsPresentableWithLeftExactFilteredColimits`): pairs
  `IsPresentableQuasicategory.{u, v}` (where the ambient universe `v` contains the smallness
  universe `u`, e.g. `v = u + 1`; in the compact-generation form of HTT Proposition 5.4.2.2(3),
  equivalent to literal Ind accessibility at `u + 1` by
  `isPresentableQuasicategory_iff_isIndAccessible`, with the general ambient comparison open) with `FilteredColimitsAreLeftExact.{v, u}`, proves equivalence with
  `HasLeftExactFilteredColimits` under small colimits and finite limits, and proves invariance
  under categorical equivalences and simplicial universe lifts (assuming
  `AdmitsFiniteColimits C.op` pending Cor. 5.5.2.4).
- **HTT Example 7.3.4.6 (adjunction and `IsLocalizationFunctor` forms)**
  (`areHomotopic_colimitFunctor_localization`, `LeftExactColimit.exists_localization`,
  `HasLeftExactFilteredColimits.of_leftExactLocalization`,
  `IsLocalizationFunctor.hasLeftExactFilteredColimits`): derives the adjunction,
  `IsLocalizationFunctor`, and `fullVertexImage` forms from
  `IsQuasicategoryLeftAdjoint.leftExactColimitSection_of_reflective` and
  `IsQuasicategoryLeftAdjoint.admitsFiniteColimits_op_of_reflective`, and proves without left
  exactness or finite-limit hypotheses that every colimit functor `Fun(I, D) ⟶ D` on a
  localization `L ⊣ R` is homotopic to `Fun(I, D) →[R_*] Fun(I, C) →[colim] C →[L] D`.
- **HTT Example 7.3.4.7 (`0 ≤ n ≤ ∞`)** (`IsNTopos.hasLeftExactFilteredColimits`,
  `IsNTopos.filteredColimitsAreLeftExact`, `IsNTopos.isPresentableQuasicategory`,
  `IsNTopos.isPresentableWithLeftExactFilteredColimits`,
  `IsInfinityTopos.isPresentableWithLeftExactFilteredColimits`): every `n`-topos for finite `n`
  has left exact filtered colimits in any ambient universe `max (u + 1) v`, and at ambient universe
  `u + 1` both finite `n`-topoi and `∞`-topoi satisfy
  `IsPresentableWithLeftExactFilteredColimits.{u, u + 1}`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder
  isEquivalenceCylinder_iff)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-! ### Private helpers on homotopies, universe lifts, and transpose families -/

section Helpers

private theorem isColimitDiagram_of_pointwise {K S C : SSet.{u}} [C.Quasicategory]
    {q : simplicialRightCone K ⟶ (ihom S).obj C}
    (hq : ∀ s : S _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex s C)) : IsColimitDiagram q :=
  (isColimitDiagram_functorSimplicialSet_iff q fun s ↦
    ⟨q ≫ evalAtVertex s C, (Category.assoc _ _ _).symm, hq s⟩).2 hq

private theorem isLeftExact_of_categoricalEquivalences {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) : IsLeftExact e := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isCategoricalEquivalence
    Cardinal.isRegular_aleph0
    (.of_categoricalEquivalences _ ((SSet.categoricalEquivalences_op_iff e).2 he)))

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv {A C : SSet.{u}} (F : A ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A C F)) =
      fst A (Δ[0] : SSet.{u}) ≫ F := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using
    LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]

private def transposeFamily {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) :
    I ⟶ (ihom T).obj C :=
  curry ((β_ T I).hom ≫ uncurry f)

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_twice {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) :
    transposeFamily (transposeFamily f) = f := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, transposeFamily, uncurry_curry, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_apply {I T C : SSet.{u}} (f : T ⟶ (ihom I).obj C) (x : T _⦋0⦌) :
    transposeFamily f ≫ evalAtVertex x C = (functionSpaceVertexEquiv I C).symm (f.app (op ⦋0⦌) x) := by
  apply (functionSpaceVertexEquiv I C).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  have h1 : uncurry (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) x)) =
      (I ◁ SSet.yonedaEquiv.symm x) ≫ uncurry f := by
    rw [← uncurry_natural_left, SSet.yonedaEquiv_symm_comp]
  rw [uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, h1, comp_evalAtVertex,
    transposeFamily, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      CartesianMonoidalCategory.whiskerLeft_snd, lift_fst]
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem transposeFamily_pre {I J T C : SSet.{u}} (i : I ⟶ J) (f : J ⟶ (ihom T).obj C) :
    transposeFamily (i ≫ f) = transposeFamily f ≫ (pre i).app C := by
  apply uncurry_injective
  rw [transposeFamily, uncurry_curry, uncurry_pre_app, transposeFamily, uncurry_curry,
    uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem isomorphic_colimitConeApex_of_same_base {I C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone I ⟶ C} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (hb : simplicialRightConeDiagram.app I ≫ q = simplicialRightConeDiagram.app I ≫ r) :
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex q) ≅
      SSet.HomotopyCategory.mk (colimitConeApex r)) := by
  let b := simplicialRightConeDiagram.app I ≫ r
  let e := simplicialUndercategoryVertexEquiv b
  let x := e.symm ⟨q, hb⟩
  let y := e.symm ⟨r, rfl⟩
  have hx : IsInfinityColimit b x := (isInfinityColimit_iff_isColimitDiagram b x).2
    (by simpa [x, e] using hq)
  have hy : IsInfinityColimit b y := (isInfinityColimit_iff_isColimitDiagram b y).2
    (by simpa [y, e] using hr)
  obtain ⟨hx'⟩ := ((isInfinityColimit_iff_isHInitial b x).1 hx).isInitial_homotopyCategory
  obtain ⟨hy'⟩ := ((isInfinityColimit_iff_isHInitial b y).1 hy).isInitial_homotopyCategory
  let p := simplicialUndercategoryProjection b
  have happ (w : (simplicialUndercategory b) _⦋0⦌) :
      p.app (op ⦋0⦌) w = colimitConeApex (e w).val := by
    have h := (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm w) p).symm
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ p) =
      SSet.yonedaEquiv (simplicialJoinInr I Δ[0] ≫ (simplicialUndercategoryVertexEquiv b w).val)
    rw [simplicialUndercategoryProjection_homEquiv, simplicialUndercategoryVertexEquiv_apply_val]
    rfl
  have hxApex : p.app (op ⦋0⦌) x = colimitConeApex q := by simp [happ, x, e]
  have hyApex : p.app (op ⦋0⦌) y = colimitConeApex r := by simp [happ, y, e]
  let hIso := (SSet.mapHomotopyCategory p).mapIso (hx'.uniqueUpToIso hy')
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hxApex.symm) ≪≫ hIso ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk hyApex)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem diagramVertexEquiv_eq {I C : SSet.{u}} (x : ((ihom I).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv I C).symm x = functorSimplicialSetVertexEquiv I C x := by
  apply (functorSimplicialSetVertexEquiv I C).symm.injective
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_apex_transpose {K C T : SSet.{u}} [C.Quasicategory]
    {s : functorSimplicialSet K C ⟶ (colimitDiagrams K C : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction K C = 𝟙 _)
    (q : simplicialRightCone K ⟶ (ihom T).obj C)
    (hq : ∀ x : T _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex x C)) :
    AreHomotopic ((functionSpaceVertexEquiv T C).symm (colimitConeApex q))
      (transposeFamily (simplicialRightConeDiagram.app K ≫ q) ≫ colimitFunctorFromSection s) := by
  let p := simplicialRightConeDiagram.app K ≫ q
  let t : T ⟶ (ihom K).obj C := transposeFamily p
  let g : T ⟶ (ihom (simplicialRightCone K)).obj C := t ≫ s ≫ (colimitDiagrams K C).ι
  let r : simplicialRightCone K ⟶ (ihom T).obj C := transposeFamily g
  let : ((ihom T).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : IsColimitDiagram r := by
    refine isColimitDiagram_of_pointwise fun x ↦ ?_
    dsimp only [r]
    rw [transposeFamily_apply, diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1 ((t ≫ s).app (op ⦋0⦌) x).property
  have hb : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r := by
    have hg : g ≫ (pre (simplicialRightConeDiagram.app K)).app C = t := by
      dsimp only [g]
      rw [Category.assoc, Category.assoc]
      change t ≫ s ≫ (colimitDiagrams K C).ι ≫
        (pre (simplicialJoinInl K (Δ[0] : SSet.{u}))).app C = t
      rw [← colimitDiagramRestriction_eq, hs]
      exact Category.comp_id t
    have h := transposeFamily_pre (simplicialRightConeDiagram.app K) r
    dsimp only [r] at h ⊢
    rw [transposeFamily_twice, hg] at h
    have h' := congrArg (fun f ↦ transposeFamily f) h
    dsimp only [t] at h'
    rw [transposeFamily_twice, transposeFamily_twice] at h'
    exact h'.symm
  have hrApex : (functionSpaceVertexEquiv T C).symm (colimitConeApex r) =
      t ≫ colimitFunctorFromSection s := by
    rw [colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice,
      colimitFunctor_eq_apex]
    simp only [g, Category.assoc]
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base (isColimitDiagram_of_pointwise hq) hr hb
  change AreHomotopic _ (t ≫ colimitFunctorFromSection s)
  rw [← hrApex, AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_isEquivalenceCylinder {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (hH : IsEquivalenceCylinder H)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) : AreHomotopic f g := by
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  have hIso : SSet.functionSpaceIsoClass (ι₀ ≫ H) = SSet.functionSpaceIsoClass (ι₁ ≫ H) :=
    functionSpaceIsoClass_eq_of_cylinder H fun t ↦
      (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff H).1 hH t)
  rw [h₀, h₁] at hIso
  exact (areHomotopic_iff_functionSpaceIsoClass_eq f g).2 hIso

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_ihom_map_of_isEquivalenceCylinder {I A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (hH : IsEquivalenceCylinder H)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) :
    AreHomotopic ((ihom I).map f) ((ihom I).map g) := by
  let : ((ihom I).obj B).Quasicategory := functorSimplicialSet_quasicategory I B
  let H' : ((ihom I).obj A) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom I).obj B :=
    curry ((α_ I ((ihom I).obj A) Δ[1]).inv ≫ (uncurry (𝟙 ((ihom I).obj A)) ▷ Δ[1]) ≫ H)
  have h₀' : ι₀ ≫ H' = (ihom I).map f := by
    apply uncurry_injective
    dsimp only [H']
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom I).map f),
      uncurry_natural_right, ← h₀, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  have h₁' : ι₁ ≫ H' = (ihom I).map g := by
    apply uncurry_injective
    dsimp only [H']
    rw [uncurry_natural_left, uncurry_curry, ← Category.id_comp ((ihom I).map g),
      uncurry_natural_right, ← h₁, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  have hH' : IsEquivalenceCylinder H' := by
    refine (isEquivalenceCylinder_iff H').2 fun x ↦ ?_
    let F : I ⟶ A := (functionSpaceVertexEquiv I A).symm x
    have hEdge : uncurry (SSet.yonedaEquiv.symm (cylinderEdge H' x)) = (F ▷ Δ[1]) ≫ H := by
      have hcy : SSet.yonedaEquiv.symm (cylinderEdge H' x) =
          lift (SSet.const x) (𝟙 Δ[1]) ≫ H' := by
        rw [cylinderEdge, Equiv.symm_apply_apply]
      dsimp only [H'] at hcy ⊢
      rw [hcy, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
    have hCyl : IsEquivalenceCylinder ((F ▷ Δ[1]) ≫ H) := by
      refine (isEquivalenceCylinder_iff _).2 fun i ↦ ?_
      have heq : cylinderEdge ((F ▷ Δ[1]) ≫ H) i = cylinderEdge H (F.app (op ⦋0⦌) i) := by
        rw [cylinderEdge, cylinderEdge, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
      rw [heq]
      exact (isEquivalenceCylinder_iff H).1 hH (F.app (op ⦋0⦌) i)
    have hCyl' : IsEquivalenceCylinder (uncurry (SSet.yonedaEquiv.symm (cylinderEdge H' x))) :=
      hEdge.symm ▸ hCyl
    rw [IsEquivalenceCylinder, MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply] at hCyl'
    exact hCyl'
  exact areHomotopic_of_isEquivalenceCylinder H' hH' h₀' h₁'

private theorem small_shrink {K : SSet.{max u v w}} [hK : FunctorToTypes.Small.{u} K] :
    ∃ _ : FunctorToTypes.Small.{max u v} K,
      FunctorToTypes.Small.{u} (FunctorToTypes.shrink.{max u v} K) := by
  have h : FunctorToTypes.Small.{max u v} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{max u v}.symm)
  exact ⟨h, fun d ↦ small_of_injective
    (((IndAmbient.shrinkLiftIso.{max u v, w} K).app d).toEquiv.injective.comp ULift.up_injective)⟩

private theorem admitsFiniteColimits_uliftFunctor {C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C) :
    AdmitsFiniteColimits ((SSet.uliftFunctor.{w, v}).obj C) := by
  intro K hK p
  let : ((SSet.uliftFunctor.{w, v}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : FunctorToTypes.Small.{v} K := fun _ ↦ inferInstance
  let J : SSet.{v} := FunctorToTypes.shrink.{v} K
  let e := IndAmbient.shrinkLiftIso.{v, w} K
  have hJ : J.Finite := by
    rw [← isKappaSmall_aleph0_iff.{v, 0}, ← isKappaSmall_ulift_iff.{v, w}]
    exact ((isKappaSmall_aleph0_iff K).2 hK).of_mono e.hom
  let ff := fullyFaithfulSSetULift.{v, w}
  obtain ⟨c, hc, hcolim⟩ := hC J (ff.preimage (e.hom ≫ p))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{v, w} c, ?_,
    (isColimitDiagram_iff_of_iso e.symm _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{v, w} c).2 hcolim)⟩
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{v, w} c = e.hom ≫ p :=
    (IndAmbient.liftCone_diagram.{v, w} c).trans
      ((congrArg (SSet.uliftFunctor.{w, v}).map hc).trans (ff.map_preimage _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ IndAmbient.liftCone.{v, w} c)
      (simplicialRightConeDiagram.naturality e.inv).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))

end Helpers

/-! ### Section 1: HTT Definition 7.3.4.2 and basic invariance -/

/-- **HTT Definition 7.3.4.2** (April 9, 2017, printed p. 769).
A presentable ∞-category `C : SSet.{v}` (at smallness universe `u`, HTT Definition 5.5.0.1; the
ambient simplicial universe `v` should contain `u`, e.g. `v = u + 1`, so that `u`-small colimits
are non-degenerate) whose colimit functors over every `u`-small filtered indexing ∞-category `I`
all preserve finite limits. -/
@[expose] def IsPresentableWithLeftExactFilteredColimits (C : SSet.{v}) : Prop :=
  IsPresentableQuasicategory.{u, v} C ∧ FilteredColimitsAreLeftExact.{v, u} C

/-- Any presentable ∞-category satisfying HTT Definition 7.3.4.2 has a chosen left exact colimit
functor for every small filtered indexing ∞-category. -/
theorem IsPresentableWithLeftExactFilteredColimits.hasLeftExactFilteredColimits {C : SSet.{v}}
    [C.Quasicategory] (h : IsPresentableWithLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{v, u} C :=
  hasLeftExactFilteredColimits_of_admitsSmallColimits h.1.2 h.2

/-- In a quasicategory with small colimits and finite limits, the universal condition of HTT
Definition 7.3.4.2 (`FilteredColimitsAreLeftExact`) is equivalent to the existential condition
(`HasLeftExactFilteredColimits`). -/
theorem filteredColimitsAreLeftExact_iff_hasLeftExactFilteredColimits {C : SSet.{v}}
    [C.Quasicategory] (hColim : AdmitsSmallColimits.{u, v} C) (hLim : AdmitsFiniteColimits C.op) :
    FilteredColimitsAreLeftExact.{v, u} C ↔ HasLeftExactFilteredColimits.{v, u} C :=
  ⟨hasLeftExactFilteredColimits_of_admitsSmallColimits hColim,
    fun h ↦ h.filteredColimitsAreLeftExact hLim⟩

/-- Enlarging the ambient simplicial universe at a fixed smallness universe preserves
`HasLeftExactFilteredColimits`. Derived from `LeftExactColimit.nonempty_ulift`. -/
theorem HasLeftExactFilteredColimits.ulift {C : SSet.{max u v}} [C.Quasicategory]
    (h : HasLeftExactFilteredColimits.{max u v, u} C) :
    HasLeftExactFilteredColimits.{max u v w, u} ((SSet.uliftFunctor.{w, max u v}).obj C) := by
  intro I _ hI
  obtain ⟨_, _⟩ := small_shrink.{u, v, w} (K := I)
  let J : SSet.{max u v} := FunctorToTypes.shrink.{max u v} I
  let e := IndAmbient.shrinkLiftIso.{max u v, w} I
  have hJ : IsFiltered J := by
    have h1 := (isKappaFiltered_iff_of_iso e Cardinal.aleph0.{max u v w}).2 hI
    rw [isKappaFiltered_iff_shared,
      LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff.{max u v, w},
      ← isKappaFiltered_iff_shared] at h1
    have h2 := (isKappaFiltered_lift_iff.{max u v, max u v, max u v w} J
      Cardinal.aleph0.{max u v}).1
    rw [Cardinal.lift_aleph0] at h2
    exact h2 h1
  obtain ⟨M⟩ := h J hJ
  exact M.nonempty_ulift e

/-- Enlarging the ambient simplicial universe at a fixed smallness universe preserves
`FilteredColimitsAreLeftExact` (under small colimits and finite limits). -/
theorem FilteredColimitsAreLeftExact.ulift {C : SSet.{max u v}} [C.Quasicategory]
    (hColim : AdmitsSmallColimits.{u, max u v} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{max u v, u} C) :
    FilteredColimitsAreLeftExact.{max u v w, u} ((SSet.uliftFunctor.{w, max u v}).obj C) := by
  let : C.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{w, max u v}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  exact ((hasLeftExactFilteredColimits_of_admitsSmallColimits hColim h).ulift.{u, v, w}).filteredColimitsAreLeftExact
    (admitsFiniteColimits_uliftFunctor.{max u v, w} hLim)

/-- One-step simplicial universe lift preserves `IsPresentableWithLeftExactFilteredColimits`
(in the presence of finite limits). -/
theorem IsPresentableWithLeftExactFilteredColimits.ulift {C : SSet.{max u v}} [C.Quasicategory]
    (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, max u v} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) :=
  ⟨(IsPresentableQuasicategory.ulift_iff.{u, v} C).2 h.1,
    h.2.ulift.{u, v, max u v + 1} h.1.2 hLim⟩

/-! ### Section 2: HTT Example 7.3.4.6 (Left exact localizations) -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 7.3.4.6, homotopy comparison on a fixed shape.**
Given a localization `L ⊣ R` (`R` fully faithful) and a left exact colimit functor on `C` of shape
`I`, every colimit functor `Fun(I, D) ⟶ D` is homotopic to the composite
`Fun(I, D) →[R_*] Fun(I, C) →[colim] C →[L] D` (without requiring `L` to be left exact or `C` to
have finite limits). -/
theorem areHomotopic_colimitFunctor_localization {I C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (M : LeftExactColimit I C)
    {s : functorSimplicialSet I D ⟶ (colimitDiagrams I D : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction I D = 𝟙 _) :
    AreHomotopic (colimitFunctorFromSection s)
      ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  let g : (ihom I).obj D ⟶ (ihom (simplicialRightCone I)).obj D :=
    (ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I C).ι ≫
      (ihom (simplicialRightCone I)).map L
  let r : simplicialRightCone I ⟶ (ihom ((ihom I).obj D)).obj D := transposeFamily g
  have hr (x : ((ihom I).obj D) _⦋0⦌) : IsColimitDiagram (r ≫ evalAtVertex x D) := by
    have hPost : r ≫ evalAtVertex x D =
        (functorSimplicialSetVertexEquiv (simplicialRightCone I) C
          ((M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).val)) ≫ L := by
      dsimp only [r, g]
      rw [transposeFamily_apply, diagramVertexEquiv_eq]
      change functorSimplicialSetVertexEquiv (simplicialRightCone I) D
        (((ihom (simplicialRightCone I)).map L).app (op ⦋0⦌)
          ((M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).val)) = _
      rw [← diagramVertexEquiv_eq, ← diagramVertexEquiv_eq]
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv (simplicialRightCone I) C).surjective
        ((M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).val)
      rw [← hF, functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hPost]
    exact hAdj.isColimitDiagram_comp _
      ((mem_colimitDiagrams_vertex _).1 (M.chooseCone.app (op ⦋0⦌) _).property)
  have hbase : transposeFamily (simplicialRightConeDiagram.app I ≫ r) = (ihom I).map (R ≫ L) := by
    rw [transposeFamily_pre, transposeFamily_twice]
    dsimp only [g]
    have hnat : (ihom (simplicialRightCone I)).map L ≫
        (pre (simplicialRightConeDiagram.app I)).app D =
        (pre (simplicialRightConeDiagram.app I)).app C ≫ (ihom I).map L :=
      ((pre (simplicialRightConeDiagram.app I)).naturality L).symm
    have hM : M.chooseCone ≫ (colimitDiagrams I C).ι ≫
        (pre (simplicialRightConeDiagram.app I)).app C = 𝟙 ((ihom I).obj C) := by
      change M.chooseCone ≫ (colimitDiagrams I C).ι ≫
        (pre (simplicialJoinInl I (Δ[0] : SSet.{u}))).app C = 𝟙 (functorSimplicialSet I C)
      rw [← colimitDiagramRestriction_eq]
      exact M.restrict_chooseCone
    calc
      ((ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I C).ι ≫
          (ihom (simplicialRightCone I)).map L) ≫
        (pre (simplicialRightConeDiagram.app I)).app D
          = (ihom I).map R ≫ (M.chooseCone ≫ (colimitDiagrams I C).ι ≫
              (pre (simplicialRightConeDiagram.app I)).app C) ≫ (ihom I).map L := by
            simp only [Category.assoc, hnat]
      _ = (ihom I).map (R ≫ L) := by
            rw [hM, Category.id_comp, Functor.map_comp]
  have hapex : (functionSpaceVertexEquiv _ D).symm (colimitConeApex r) =
      (ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L := by
    rw [colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice]
    dsimp only [g]
    rw [Category.assoc, Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex,
      ← Category.assoc ((colimitDiagrams I C).ι), ← Category.assoc M.chooseCone,
      ← colimitFunctor_eq_apex M.chooseCone]
  have h1 := areHomotopic_apex_transpose hs r hr
  rw [hapex, hbase] at h1
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hCyl : IsEquivalenceCylinder η.opCounit.h := by
    have h := η.isEquivalenceCylinder_whisker_opCounit hη hR (𝟙 D)
    simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using h
  have hRL : AreHomotopic ((ihom I).map (R ≫ L)) (𝟙 ((ihom I).obj D)) := by
    have h := areHomotopic_ihom_map_of_isEquivalenceCylinder (I := I) η.opCounit.h hCyl
      η.opCounit.h₀ η.opCounit.h₁
    rwa [CategoryTheory.Functor.map_id] at h
  have h2 : AreHomotopic ((ihom I).map (R ≫ L) ≫ colimitFunctorFromSection s)
      (colimitFunctorFromSection s) := by
    simpa only [Category.id_comp] using hRL.comp_right (colimitFunctorFromSection s)
  exact (h1.trans h2).symm

/-- **HTT Example 7.3.4.6, shape-local form.**
If `C` has finite limits and a left exact colimit functor `M` of shape `I`, and `L ⊣ R` is a left
exact localization (`R` fully faithful, `L` left exact), then `D` has a left exact colimit functor
of shape `I`, homotopic to `Fun(I, D) →[R_*] Fun(I, C) →[colim] C →[L] D`. Derived directly from
`IsQuasicategoryLeftAdjoint.leftExactColimitSection_of_reflective`. -/
theorem LeftExactColimit.exists_localization {I C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (hL : IsLeftExact L)
    (hC : AdmitsFiniteColimits C.op) (M : LeftExactColimit I C) :
    ∃ N : LeftExactColimit I D,
      AreHomotopic (colimitFunctorFromSection N.chooseCone)
        ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) := by
  obtain ⟨t, ht, hLex, H, hH, h₀, h₁⟩ :=
    hAdj.leftExactColimitSection_of_reflective hR hL hC M.chooseCone M.restrict_chooseCone
      M.leftExact
  exact ⟨⟨t, ht, hLex⟩, (areHomotopic_of_isEquivalenceCylinder H hH h₀ h₁).symm⟩

/-- **HTT Example 7.3.4.6.** If `C` has finite limits and left exact filtered colimits, and
`L : C ⟶ D` is a left exact localization (left adjoint to a fully faithful functor `R : D ⟶ C`),
then `D` also satisfies `HasLeftExactFilteredColimits`. -/
theorem HasLeftExactFilteredColimits.of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) : HasLeftExactFilteredColimits.{u, v} D := by
  intro I _ hI
  obtain ⟨M⟩ := h I hI
  obtain ⟨N, -⟩ := M.exists_localization hAdj hR hL hC
  exact ⟨N⟩

/-- **HTT Example 7.3.4.6** phrased with `FilteredColimitsAreLeftExact`. -/
theorem FilteredColimitsAreLeftExact.of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D :=
  ((hasLeftExactFilteredColimits_of_admitsSmallColimits hColim h).of_leftExactLocalization
    hAdj hR hL hLim).filteredColimitsAreLeftExact
    (hAdj.admitsFiniteColimits_op_of_reflective hR hL hLim)

/-- **HTT Example 7.3.4.6** phrased directly with the Book's `IsLocalizationFunctor` predicate. -/
theorem IsLocalizationFunctor.hasLeftExactFilteredColimits {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) : HasLeftExactFilteredColimits.{u, v} D := by
  obtain ⟨R, hAdj, hR⟩ := hLoc
  exact h.of_leftExactLocalization hAdj hR hL hC

/-- **HTT Example 7.3.4.6** for `IsLocalizationFunctor` and `FilteredColimitsAreLeftExact`. -/
theorem IsLocalizationFunctor.filteredColimitsAreLeftExact {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L)
    (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D := by
  obtain ⟨R, hAdj, hR⟩ := hLoc
  exact h.of_leftExactLocalization hAdj hR hL hColim hLim

/-- **Categorical equivalence invariance** of `HasLeftExactFilteredColimits` (in the presence of
finite limits). -/
theorem HasLeftExactFilteredColimits.of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : AdmitsFiniteColimits C.op) (h : HasLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{u, v} D := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩
  have hAdj : IsQuasicategoryLeftAdjoint e s :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
  have hff : SimplicialMap.IsFullyFaithful s :=
    ((SimplicialMap.isGeometricEquivalence_iff s).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences s hs)).1
  exact h.of_leftExactLocalization hAdj hff (isLeftExact_of_categoricalEquivalences he) hC

/-- **HTT Example 7.3.4.6, vertex-image subcategory form.**
For a left exact localization `L ⊣ R`, the full subcategory `fullVertexImage R ⊆ C` spanned by the
image of `R` (categorically equivalent to both `D` and the essential image of `R`) also satisfies
`HasLeftExactFilteredColimits`. -/
theorem HasLeftExactFilteredColimits.fullVertexImage_of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{u, v} (fullVertexImage R : SSet.{u}) := by
  have hD := hAdj.admitsFiniteColimits_op_of_reflective hR hL hC
  have he : categoricalEquivalences (toFullVertexImage R) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff R).2 hR).categoricalEquivalences
  exact (h.of_leftExactLocalization hAdj hR hL hC).of_categoricalEquivalences he hD

/-- **Categorical equivalence invariance** of `FilteredColimitsAreLeftExact` (under finite limits
and small colimits). -/
theorem FilteredColimitsAreLeftExact.of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩
  have hAdj : IsQuasicategoryLeftAdjoint e s :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
  have hff : SimplicialMap.IsFullyFaithful s :=
    ((SimplicialMap.isGeometricEquivalence_iff s).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences s hs)).1
  exact h.of_leftExactLocalization hAdj hff (isLeftExact_of_categoricalEquivalences he) hColim hLim

/-- **HTT Example 7.3.4.6, vertex-image subcategory form** for `FilteredColimitsAreLeftExact`. -/
theorem FilteredColimitsAreLeftExact.fullVertexImage_of_leftExactLocalization {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hColim : AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) :
    FilteredColimitsAreLeftExact.{u, v} (fullVertexImage R : SSet.{u}) := by
  have hDColim : AdmitsSmallColimits.{v, u} D := fun {_} _ d ↦
    IsLocalizationFunctor.hasColimitsOfShape ⟨R, hAdj, hR⟩ (fun p ↦ hColim p) d
  have hDLim := hAdj.admitsFiniteColimits_op_of_reflective hR hL hLim
  have he : categoricalEquivalences (toFullVertexImage R) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff R).2 hR).categoricalEquivalences
  exact (h.of_leftExactLocalization hAdj hR hL hColim hLim).of_categoricalEquivalences he
    hDColim hDLim

/-- **Categorical equivalence invariance** of HTT Definition 7.3.4.2
(`IsPresentableWithLeftExactFilteredColimits`) in the presence of finite limits. -/
theorem IsPresentableWithLeftExactFilteredColimits.of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, v} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, v} D :=
  ⟨h.1.of_categoricalEquivalences he, h.2.of_categoricalEquivalences he h.1.2 hLim⟩

end FunctorFilteredColimits

/-! ### Section 3: HTT Example 7.3.4.7 (`n`-topoi and `∞`-topoi) -/

open FunctorFilteredColimits

private theorem isInfinityTopos_presheaves_local (C : SSet.{u}) [hC : C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) := by
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  have h : AreHomotopic (𝟙 P ≫ 𝟙 P) (𝟙 P) := by
    rw [Category.comp_id]
    exact AreHomotopic.refl (𝟙 P)
  have hIso := categoricalEquivalences.of_isIso (𝟙 P)
  refine ⟨C, hC, 𝟙 P, 𝟙 P, isQuasicategoryLeftAdjoint_of_areHomotopic_id h h,
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hIso)).1,
    FunctorFilteredColimits.isLeftExact_of_categoricalEquivalences hIso,
    Cardinal.aleph0, inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ p ↦ admitsSmallColimits_presheaves C p, fun {K} _ _ c hc ↦
      (congrArg (IsColimitDiagram (K := K))
        ((congrArg (c ≫ ·) (Category.comp_id _)).trans (Category.comp_id c))).mpr hc⟩

/-- **HTT Example 7.3.4.7 (`0 ≤ n < ∞`).** Filtered colimits in an `n`-topos are left exact
(`HasLeftExactFilteredColimits`). -/
theorem IsNTopos.hasLeftExactFilteredColimits {n : ℕ} {X : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) : HasLeftExactFilteredColimits.{max (u + 1) v, u} X := by
  obtain ⟨C, _, L, R, hAdj, hR, hL, _⟩ := hX
  have : X.Quasicategory := hL.2.1
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hTruncColim :
      HasLeftExactFilteredColimits.{max (u + 1) v, u}
        (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C) : SSet.{max (u + 1) v}) :=
    hasLeftExactFilteredColimits_truncatedObjects hP
      (PresheafAmbient.hasLeftExactFilteredColimits_presheaves.{u, v} C) ((n : ℤ) - 1)
  exact hTruncColim.of_leftExactLocalization hAdj hR hL
    (admitsFiniteColimits_op_truncatedObjects hP ((n : ℤ) - 1))

/-- **HTT Example 7.3.4.7 (`0 ≤ n < ∞`, HTT Definition 7.3.4.2 form).** Every small filtered
colimit functor `Fun(I, X) ⟶ X` in an `n`-topos is left exact. -/
theorem IsNTopos.filteredColimitsAreLeftExact {n : ℕ} {X : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) : FilteredColimitsAreLeftExact.{max (u + 1) v, u} X :=
  have := hX.quasicategory
  hX.hasLeftExactFilteredColimits.filteredColimitsAreLeftExact hX.admitsFiniteColimits_op

set_option backward.isDefEq.respectTransparency false in
/-- **An `n`-topos is presentable** (at ambient universe `u + 1`). Composes the `n`-topos
presentation `L : τ≤n-1 𝒫(C) ⟶ X ⊣ R` with the truncation reflection `τ_{n-1} : 𝒫(C) ⟶ τ≤n-1 𝒫(C)`
(`isReflectiveSubcategory_truncated`) and applies
`IsQuasicategoryLeftAdjoint.isKappaAccessibleQuasicategory` at the presentation's regular cardinal
`κ` using `PresheafAmbient.truncatedClosedUnderFilteredColimits`. -/
theorem IsNTopos.isPresentableQuasicategory {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) : IsPresentableQuasicategory.{u, u + 1} X := by
  obtain ⟨C, hCq, L, R, hAdj, hR, hL, κ, hκ⟩ := hX
  let : C.Quasicategory := hCq
  let : X.Quasicategory := hL.2.1
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  let k : ℤ := (n : ℤ) - 1
  let i : (truncatedObjects k P).toSSet ⟶ P := (truncatedObjects k P).ι
  let : P.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (printedPresheaves C)).2
      (functorSimplicialSet_quasicategory _ _)
  let : (truncatedObjects k P).toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hPcol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P := admitsSmallColimits_presheaves C
  obtain ⟨τ, hAdjτ⟩ :=
    (isInfinityTopos_presheaves_local C).isReflectiveSubcategory_truncated (n := k) (by omega)
  have hi : SimplicialMap.IsFullyFaithful i :=
    isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k P)
  have hAdjComp : IsQuasicategoryLeftAdjoint (τ ≫ L) (R ≫ i) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjτ hAdj
  have hRi : SimplicialMap.IsFullyFaithful (R ≫ i) :=
    HigherToposTheory.SimplicialMap.IsFullyFaithful.comp hR hi
  have hXcol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X := fun {_} _ d ↦
    IsLocalizationFunctor.hasColimitsOfShape ⟨R ≫ i, hAdjComp, hRi⟩ (fun p ↦ hPcol p) d
  have hCont : IsKappaContinuousOfSize.{u, u + 1} ((τ ≫ L) ≫ (R ≫ i)) κ := by
    refine ⟨inferInstance, inferInstance, hκ.isRegular, fun _ p ↦ hPcol p, fun {K} _ hK c hc ↦ ?_⟩
    have hc₁ := hAdjτ.isColimitDiagram_comp c hc
    have hc₂ := hκ.preserves_colimit hK (c ≫ τ) hc₁
    have hc₃ := TruncatedClosedUnderFilteredColimits.isColimitDiagram_comp_ι
      (PresheafAmbient.truncatedClosedUnderFilteredColimits.{u, u + 1} C k κ)
      hK ((c ≫ τ) ≫ (L ≫ R)) hc₂ (hPcol _)
    exact (congrArg (IsColimitDiagram (K := K))
      (by simp only [Category.assoc]; rfl)).mp hc₃
  let e : printedPresheaves C ≅ P :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have he := categoricalEquivalences.of_isIso e.hom
  have hloc : IsLocallySmallQuasicategory.{u, u + 1} P :=
    (isLocallySmallQuasicategory_printedPresheaves C).of_categoricalEquivalences he
  have hPacc : IsKappaAccessibleQuasicategory.{u + 1, u, u} P κ :=
    isKappaAccessibleQuasicategory_of_categoricalEquivalences he
      (isKappaAccessibleQuasicategory_printedPresheaves C hκ.isRegular)
  exact ⟨⟨hloc.of_isFullyFaithful hRi, κ,
    hAdjComp.isKappaAccessibleQuasicategory hRi hloc hPcol hPacc hCont⟩, hXcol⟩

/-- **HTT Example 7.3.4.7 (`0 ≤ n < ∞`, combined with HTT Definition 7.3.4.2).** Every `n`-topos
at ambient universe `u + 1` is presentable and has left exact filtered colimits. -/
theorem IsNTopos.isPresentableWithLeftExactFilteredColimits {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) : IsPresentableWithLeftExactFilteredColimits.{u, u + 1} X :=
  ⟨hX.isPresentableQuasicategory, hX.filteredColimitsAreLeftExact⟩

/-- **HTT Example 7.3.4.7 (`n = ∞`, combined with HTT Definition 7.3.4.2).** Every `∞`-topos at
ambient universe `u + 1` is presentable and has left exact filtered colimits. -/
theorem IsInfinityTopos.isPresentableWithLeftExactFilteredColimits {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsPresentableWithLeftExactFilteredColimits.{u, u + 1} X :=
  ⟨hX.isPresentableQuasicategory, hX.filteredColimitsAreLeftExact⟩

end

end HigherToposTheory
