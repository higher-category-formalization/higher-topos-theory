module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
public import HigherToposTheory.Chapter5.PresheafColimitAdjunction
public import HigherToposTheory.Chapter5.AdjointFunctorPairings
public import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
public import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.ToposAdjointFunctors
public import HigherToposTheory.Chapter6.LeftExactLocalizations
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter7.InfinityToposPoints

import all HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction

/-!
# Large-universe sheaves on an ∞-topos and induced geometric morphisms

This module formalizes the core constructions and theorems of
[HTT Notation 6.3.5.16 and Remarks 6.3.5.17–6.3.5.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=644)
(April 9, 2017, printed pp. 626–628).

Given a quasicategory (in particular an ∞-topos) `X : SSet.{u + 1}` in universe `u`, let
`U := SSet.uliftFunctor.{u + 2, u + 1}` and let `spaces.{u + 1} : SSet.{u + 2}` be the
∞-category `Ŝ` of `(u + 1)`-small spaces.

## Main definitions and results

* **Notation 6.3.5.16 & pointwise limits**:
  - `PreservesSmallLimits.{u, v}`: preservation of `u`-small limit diagrams in ambient universe `v`.
  - `largeSheaves X`: the full subcategory `Shv_{Ŝ}(X) ⊆ printedPresheaves X` spanned by
    functors `U(Xᵒᵖ) ⟶ spaces.{u + 1}` preserving `u`-small limits.
  - `exists_limitDiagram_largeSheaves`, `isLimitDiagram_largeSheaves_iff`,
    `isLimitDiagram_largeSheaves_ι_iff`, `admitsFiniteColimits_op_largeSheaves`,
    `isLeftExact_largeSheaves_ι`: `largeSheaves X` admits all `(u + 1)`-small limits, computed
    pointwise in `printedPresheaves X`, and `(largeSheaves X).ι` is left exact and preserves and
    reflects all `(u + 1)`-small limits.

* **Universe-enlargement embedding (Remark 6.3.5.17(b))**:
  - `smallToLargeSheaves X : U.obj X ⟶ largeSheaves X`: factorization of `printedYonedaEmbedding X`
    through `largeSheaves X`.
  - `smallToLargeSheaves_isFullyFaithful`, `isLimitDiagram_smallToLargeSheaves`,
    `preservesSmallLimits_smallToLargeSheaves`, `isLeftExact_smallToLargeSheaves`:
    unconditionally fully faithful and preserves all limits (in particular `u`-small and finite
    limits) for every quasicategory `X`.

* **Unconditional Remarks 6.3.5.17(a) & (b) for presheaf ∞-topoi and `spaces`**:
  - `presheafLargeSheavesRestriction C : largeSheaves (printedPresheaves C) ⟶ printedPresheaves (L(C))`
    is unconditionally a categorical equivalence (`categoricalEquivalences_presheafLargeSheavesRestriction`)
    via HTT Theorem 5.1.5.6 (`PresheafAmbient.categoricalEquivalences_yonedaRestriction`).
  - `isInfinityTopos_largeSheaves_presheaves C`: `largeSheaves (printedPresheaves C)` is an
    ∞-topos in universe `u + 1` (Remark 6.3.5.17(a) unconditionally for presheaf ∞-topoi).
  - `preservesSmallColimits_smallToLargeSheaves_presheaves C`: `smallToLargeSheaves` preserves
    all `u`-small colimits (Remark 6.3.5.17(b) unconditionally for presheaf ∞-topoi).
  - `spacesLargeSheavesRestriction`, `categoricalEquivalences_spacesLargeSheavesRestriction`,
    `isInfinityTopos_largeSheaves_spaces`, `preservesSmallColimits_smallToLargeSheaves_spaces`:
    explicit identification `Shv_{Ŝ}(S) ≃ Ŝ`.

* **Induced direct image and Remark 6.3.5.18**:
  - `largeDirectImage f : largeSheaves Y ⟶ largeSheaves X` for any `f : GeometricMorphism.{u, u + 1} Y X`,
    strictly functorial (`largeDirectImage_id`, `largeDirectImage_comp`), preserving all
    `(u + 1)`-small limits (`preservesSmallLimits_largeDirectImage`, `isLeftExact_largeDirectImage`),
    and compatible with `smallToLargeSheaves` and `f.pushforward`
    (`areHomotopic_largeDirectImage_smallToLargeSheaves`).
  - **Essential geometric morphisms** (`f_! ⊣ f^*`, including étale geometric morphisms and
    adjunctions between presheaf ∞-topoi): the explicit left-exact left adjoint
    `largeInverseImageOfLeftAdjoint`, adjunction
    `isQuasicategoryLeftAdjoint_largeInverseImageOfLeftAdjoint`, left exactness
    `isLeftExact_largeInverseImageOfLeftAdjoint`, and Yoneda square
    `areHomotopic_smallToLargeSheaves_largeInverseImageOfLeftAdjoint` are proved unconditionally;
    `largeGeometricMorphismOfLeftAdjoint` packages these into a `GeometricMorphism` assuming
    `largeSheaves X` and `largeSheaves Y` are `(u + 1)`-∞-topoi (discharged unconditionally for
    presheaf ∞-topoi in `presheafGeometricMorphismOfAdjunction` and
    `exists_largeGeometricMorphism_of_adjunction`).

Note on concurrent PRs: PR `#1442` also defines `PreservesSmallLimits` and `Shv_{Ŝ}(X)` with
pointwise limits.
  - **Arbitrary ∞-topoi & presentation assembly**:
    `largeSheavesPresentationRes`, `largeSheavesPresentationRes_isFullyFaithful`,
    `areHomotopic_smallToLargeSheaves_presentationRes`,
    `preservesSmallColimits_smallToLargeSheaves_of_leftAdjoint`, and
    `isInfinityTopos_largeSheaves_of_accessibleLocalization`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.LargeUniverseToposSheaves

noncomputable section

/-! ### Internal helpers -/

private theorem uncurry_pre_app' {A B D : SSet.{w}} (f : A ⟶ B) :
    uncurry ((pre f).app D) = (f ▷ (ihom B).obj D) ≫ (ihom.ev B).app D := by
  rw [← Category.id_comp ((pre f).app D), uncurry_pre_app, uncurry_id_eq_ev]

private theorem pre_comp_app {A B C D : SSet.{w}} (f : A ⟶ B) (g : B ⟶ C) :
    (pre (f ≫ g)).app D = (pre g).app D ≫ (pre f).app D := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_pre_app', uncurry_pre_app',
    ← Category.assoc, MonoidalCategory.comp_whiskerRight]

private theorem pre_id_app (A D : SSet.{w}) :
    (pre (𝟙 A)).app D = 𝟙 ((ihom A).obj D) := by
  apply uncurry_injective
  rw [uncurry_pre_app', uncurry_id_eq_ev, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Isomorphism on functor simplicial sets induced by an isomorphism on the source. -/
@[expose] def preIso {A B : SSet.{w}} (e : A ≅ B) (D : SSet.{w}) :
    (ihom B).obj D ≅ (ihom A).obj D where
  hom := (pre e.hom).app D
  inv := (pre e.inv).app D
  hom_inv_id := by rw [← pre_comp_app, e.inv_hom_id, pre_id_app]
  inv_hom_id := by rw [← pre_comp_app, e.hom_inv_id, pre_id_app]

private theorem pre_comp_evalAtVertex {A B D : SSet.{w}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (pre f).app D ≫ evalAtVertex a D = evalAtVertex (f.app (op ⦋0⦌) a) D := by
  rw [comp_evalAtVertex, uncurry_pre_app', ← Category.assoc]
  have h : lift (SSet.const a) (𝟙 ((ihom B).obj D)) ≫ (f ▷ (ihom B).obj D) =
      lift (SSet.const (f.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj D)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [h, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

private theorem isFullyFaithful_comp {A B C : SSet.{w}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  unfold SimplicialMap.IsFullyFaithful SimplicialFunctor.IsFullyFaithful at *
  rw [Functor.map_comp]
  intro x y
  have := hf x y
  have := hg ((coherentRealization.map f).obj x) ((coherentRealization.map f).obj y)
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫ (coherentRealization.map g).map _ _))
  rw [Functor.map_comp]
  infer_instance

private theorem isFullyFaithful_of_comp_isFullyFaithful {A B C : SSet.{w}}
    {f : A ⟶ B} {g : B ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  intro x y
  have h1 : IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map (f ≫ g)).map x y)) := hfg x y
  rw [coherentRealization.map_comp] at h1
  let m₁ := simplicialGeometricWeakEquivalences.Q.map ((coherentRealization.map f).map x y)
  let m₂ := simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map g).map ((coherentRealization.map f).obj x)
      ((coherentRealization.map f).obj y))
  have h1' : IsIso (m₁ ≫ m₂) := by
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      ((coherentRealization.map f).map x y ≫
        (coherentRealization.map g).map ((coherentRealization.map f).obj x)
          ((coherentRealization.map f).obj y))) at h1
    rwa [Functor.map_comp] at h1
  have : IsIso m₂ := hg ((coherentRealization.map f).obj x) ((coherentRealization.map f).obj y)
  exact IsIso.of_isIso_comp_right m₁ m₂

private theorem areHomotopic_of_comp_fullSubcategory_ι {K C : SSet.{w}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    {f g : K ⟶ (fullSubcategory C P : SSet.{w})}
    (h : AreHomotopic (f ≫ (fullSubcategory C P).ι) (g ≫ (fullSubcategory C P).ι)) :
    AreHomotopic f g := by
  let S := fullSubcategory C P
  let : (S : SSet.{w}).Quasicategory := fullSubcategory_quasicategory P
  let : ((ihom K).obj (S : SSet.{w})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFF : SimplicialMap.IsFullyFaithful ((ihom K).map S.ι) := by
    let : IsIso (toFullVertexImage ((ihom K).map S.ι)) :=
      isIso_toFullVertexImage_ihom_fullSubcategory K P
    rw [← toFullVertexImage_ι ((ihom K).map S.ι)]
    have h1 : SimplicialMap.IsFullyFaithful (toFullVertexImage ((ihom K).map S.ι)) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    have h2 : SimplicialMap.IsFullyFaithful (fullVertexImage ((ihom K).map S.ι)).ι :=
      isFullyFaithful_fullSubcategory_ι _
    exact isFullyFaithful_comp h1 h2
  obtain ⟨hFull⟩ := hFF.ordinary
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
  obtain ⟨iso⟩ := h
  have hsrc : (SSet.mapHomotopyCategory ((ihom K).map S.ι)).obj
      (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K (S : SSet.{w}) f)) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K C (f ≫ S.ι)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_post f S.ι).symm
  have htgt : (SSet.mapHomotopyCategory ((ihom K).map S.ι)).obj
      (SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K (S : SSet.{w}) g)) =
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K C (g ≫ S.ι)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_post g S.ι).symm
  exact ⟨hFull.preimageIso (eqToIso hsrc ≪≫ iso ≪≫ eqToIso htgt.symm)⟩

private theorem small_op {K : SSet.{v}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op :=
  fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))

private theorem small_u_to_succ {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u + 1} K := fun d ↦ by
  let : Small.{u} (K.obj d) := hK d
  exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `functorSimplicialSetOpIso` with respect to precomposition. -/
private theorem functorSimplicialSetOpIso_pre {A B D : SSet.{w}} (f : A ⟶ B) :
    SSet.opFunctor.map ((pre f).app D) ≫ (functorSimplicialSetOpIso A D).hom =
      (functorSimplicialSetOpIso B D).hom ≫ (pre (SSet.opFunctor.map f)).app D.op := by
  let j := SSet.opFunctorCompOpFunctorIso.{w}
  let : PreservesLimits SSet.opFunctor.{w} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let eA : ((ihom A).obj D).op ≅ (ihom A.op).obj D.op := functorSimplicialSetOpIso A D
  let eB : ((ihom B).obj D).op ≅ (ihom B.op).obj D.op := functorSimplicialSetOpIso B D
  have hUncurry (X : SSet.{w}) :
      let eX : ((ihom X).obj D).op ≅ (ihom X.op).obj D.op := functorSimplicialSetOpIso X D
      SSet.opFunctor.map (uncurry eX.hom) ≫ (j.app D).hom =
        CartesianMonoidalCategory.prodComparison SSet.opFunctor X.op ((ihom X).obj D).op ≫
          ((j.app X).hom ▷ ((ihom X).obj D).op.op) ≫
          (X ◁ (j.app ((ihom X).obj D)).hom) ≫ (ihom.ev X).app D := by
    intro eX
    have hMate := conjugateEquiv_counit
      (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction X))
      ((ihom.adjunction X.op).comp SSet.opEquivalence.toAdjunction)
      (oppositeTensorLeftIso X).hom D
    rw [uncurry_eq, Functor.map_comp, Category.assoc]
    rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
    change SSet.opFunctor.map (X.op ◁ eX.hom) ≫
      SSet.opFunctor.map ((ihom.ev X.op).app D.op) ≫ (j.app D).hom =
      (CartesianMonoidalCategory.prodComparison SSet.opFunctor X.op ((ihom X).obj D).op ≫
        ((j.app X).hom ▷ ((ihom X).obj D).op.op)) ≫
        (X ◁ (j.app ((ihom X).obj D)).hom) ≫ (ihom.ev X).app D at hMate
    simpa only [Category.assoc] using hMate
  change SSet.opFunctor.map ((pre f).app D) ≫ eA.hom = eB.hom ≫ (pre (SSet.opFunctor.map f)).app D.op
  apply uncurry_injective
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (j.app D).hom).1
  change SSet.opFunctor.map (uncurry (SSet.opFunctor.map ((pre f).app D) ≫ eA.hom)) ≫
      (j.app D).hom =
    SSet.opFunctor.map (uncurry (eB.hom ≫ (pre (SSet.opFunctor.map f)).app D.op)) ≫ (j.app D).hom
  rw [uncurry_natural_left, Functor.map_comp, Category.assoc, hUncurry A]
  rw [uncurry_pre_app, Functor.map_comp, Category.assoc, hUncurry B]
  have hProd : SSet.opFunctor.map (A.op ◁ SSet.opFunctor.map ((pre f).app D)) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op =
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom B).obj D).op ≫
        (A.op.op ◁ SSet.opFunctor.map (SSet.opFunctor.map ((pre f).app D))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        CartesianMonoidalCategory.whiskerLeft_fst, ← Functor.map_comp]
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, ← Functor.map_comp]
      rfl
  have hProd2 : SSet.opFunctor.map (SSet.opFunctor.map f ▷ ((ihom B).obj D).op) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor B.op ((ihom B).obj D).op =
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom B).obj D).op ≫
        (SSet.opFunctor.map (SSet.opFunctor.map f) ▷ ((ihom B).obj D).op.op) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
        CartesianMonoidalCategory.whiskerRight_fst, ← Functor.map_comp]
      rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
        CartesianMonoidalCategory.whiskerRight_snd, ← Functor.map_comp]
  rw [← Category.assoc, hProd, Category.assoc]
  rw [← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map f ▷ _)), hProd2]
  simp only [Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem pre_op_comp_functorSimplicialSetOpIso_comp_pre {A B A' B' D : SSet.{w}}
    (f : A ⟶ B) (jA : A.op ≅ A') (jB : B.op ≅ B') (g : A' ⟶ B')
    (hNat : SSet.opFunctor.map f ≫ jB.hom = jA.hom ≫ g) :
    SSet.opFunctor.map ((pre f).app D) ≫
        ((functorSimplicialSetOpIso A D : ((ihom A).obj D).op ≅ (ihom A.op).obj D.op) ≪≫
          preIso jA.symm D.op).hom =
      ((functorSimplicialSetOpIso B D : ((ihom B).obj D).op ≅ (ihom B.op).obj D.op) ≪≫
          preIso jB.symm D.op).hom ≫
        (pre g).app D.op := by
  change SSet.opFunctor.map ((pre f).app D) ≫
      ((functorSimplicialSetOpIso A D).hom ≫ (pre jA.inv).app D.op) =
    ((functorSimplicialSetOpIso B D).hom ≫ (pre jB.inv).app D.op) ≫ (pre g).app D.op
  rw [← Category.assoc, functorSimplicialSetOpIso_pre, Category.assoc, Category.assoc]
  congr 1
  rw [← pre_comp_app, ← pre_comp_app]
  congr 2
  rw [Iso.inv_comp_eq, ← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Action of `functorSimplicialSetOpIso` on vertices (functor maps). -/
private theorem functorSimplicialSetOpIso_hom_vertex {A D : SSet.{w}} (F : A ⟶ D) :
    (functorSimplicialSetOpIso A D).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (SSet.functionSpaceVertexEquiv A D F)) =
      SSet.functionSpaceVertexEquiv A.op D.op (SSet.opFunctor.map F) := by
  let j := SSet.opFunctorCompOpFunctorIso.{w}
  let : PreservesLimits SSet.opFunctor.{w} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  let eA : ((ihom A).obj D).op ≅ (ihom A.op).obj D.op := functorSimplicialSetOpIso A D
  apply (SSet.functionSpaceVertexEquiv A.op D.op).symm.injective
  rw [Equiv.symm_apply_apply]
  let v : ((ihom A).obj D).op _⦋0⦌ := opObjEquiv.symm (SSet.functionSpaceVertexEquiv A D F)
  have hSlice : lift (𝟙 A.op) (SSet.const v) ≫ uncurry eA.hom =
      (SSet.functionSpaceVertexEquiv A.op D.op).symm (eA.hom.app (op ⦋0⦌) v) := by
    obtain ⟨G, hG⟩ := (SSet.functionSpaceVertexEquiv A.op D.op).surjective (eA.hom.app (op ⦋0⦌) v)
    rw [← hG, Equiv.symm_apply_apply]
    have hv : SSet.yonedaEquiv.symm v ≫ eA.hom =
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A.op D.op G) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hG]
    have hs : lift (𝟙 A.op) (SSet.const v) =
        lift (𝟙 A.op) (stdSimplex.isTerminalObj₀.from A.op) ≫ A.op ◁ SSet.yonedaEquiv.symm v := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hs, Category.assoc, ← uncurry_natural_left, hv]
    have hU : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A.op D.op G)) =
        fst A.op (Δ[0] : SSet.{w}) ≫ G := by
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [h0, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint G Δ[0]
    rw [hU, lift_fst_assoc, Category.id_comp]
  change (SSet.functionSpaceVertexEquiv A.op D.op).symm (eA.hom.app (op ⦋0⦌) v) = SSet.opFunctor.map F
  rw [← hSlice]
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (j.app D).hom).1
  change SSet.opFunctor.map (lift (𝟙 A.op) (SSet.const v) ≫ uncurry eA.hom) ≫ (j.app D).hom =
    SSet.opFunctor.map (SSet.opFunctor.map F) ≫ (j.app D).hom
  rw [Functor.map_comp, Category.assoc]
  have hUncurry :
      SSet.opFunctor.map (uncurry eA.hom) ≫ (j.app D).hom =
        CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op ≫
          ((j.app A).hom ▷ ((ihom A).obj D).op.op) ≫
          (A ◁ (j.app ((ihom A).obj D)).hom) ≫ (ihom.ev A).app D := by
    have hMate := conjugateEquiv_counit
      (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction A))
      ((ihom.adjunction A.op).comp SSet.opEquivalence.toAdjunction)
      (oppositeTensorLeftIso A).hom D
    rw [uncurry_eq, Functor.map_comp, Category.assoc]
    rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
    change SSet.opFunctor.map (A.op ◁ eA.hom) ≫
      SSet.opFunctor.map ((ihom.ev A.op).app D.op) ≫ (j.app D).hom =
      (CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op ≫
        ((j.app A).hom ▷ ((ihom A).obj D).op.op)) ≫
        (A ◁ (j.app ((ihom A).obj D)).hom) ≫ (ihom.ev A).app D at hMate
    simpa only [Category.assoc] using hMate
  rw [hUncurry]
  have hPoint : SSet.opFunctor.map (lift (𝟙 A.op) (SSet.const v)) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op ≫
      ((j.app A).hom ▷ ((ihom A).obj D).op.op) ≫ (A ◁ (j.app ((ihom A).obj D)).hom) =
      (j.app A).hom ≫ lift (𝟙 A) (SSet.const (SSet.functionSpaceVertexEquiv A D F)) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hfst1 := CartesianMonoidalCategory.whiskerLeft_fst A (j.app ((ihom A).obj D)).hom
      have hfst2 : ((j.app A).hom ▷ ((ihom A).obj D).op.op) ≫
          fst A ((SSet.opFunctor ⋙ SSet.opFunctor).obj ((ihom A).obj D)) =
          fst ((SSet.opFunctor ⋙ SSet.opFunctor).obj A) ((ihom A).obj D).op.op ≫ (j.app A).hom :=
        CartesianMonoidalCategory.whiskerRight_fst (j.app A).hom _
      have hfst3 : CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op ≫
          fst ((SSet.opFunctor ⋙ SSet.opFunctor).obj A) ((ihom A).obj D).op.op =
          SSet.opFunctor.map (fst A.op ((ihom A).obj D).op) :=
        CartesianMonoidalCategory.prodComparison_fst _ _ _
      have hlift : lift (𝟙 A) (SSet.const (SSet.functionSpaceVertexEquiv A D F)) ≫
          fst A ((𝟭 SSet).obj ((ihom A).obj D)) = 𝟙 A :=
        CartesianMonoidalCategory.lift_fst _ _
      rw [Category.assoc, Category.assoc, Category.assoc, hfst1, hfst2,
        ← Category.assoc (CartesianMonoidalCategory.prodComparison _ _ _), hfst3,
        ← SSet.opFunctor.map_comp_assoc, CartesianMonoidalCategory.lift_fst, SSet.opFunctor.map_id,
        Category.id_comp, Category.assoc, hlift]
      exact (Category.comp_id _).symm
    · have hsnd1 := CartesianMonoidalCategory.whiskerLeft_snd A (j.app ((ihom A).obj D)).hom
      have hsnd2 : ((j.app A).hom ▷ ((ihom A).obj D).op.op) ≫
          snd A ((SSet.opFunctor ⋙ SSet.opFunctor).obj ((ihom A).obj D)) =
          snd ((SSet.opFunctor ⋙ SSet.opFunctor).obj A) ((ihom A).obj D).op.op :=
        CartesianMonoidalCategory.whiskerRight_snd (j.app A).hom _
      have hsnd3 : CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op ≫
          snd ((SSet.opFunctor ⋙ SSet.opFunctor).obj A) ((ihom A).obj D).op.op =
          SSet.opFunctor.map (snd A.op ((ihom A).obj D).op) :=
        CartesianMonoidalCategory.prodComparison_snd _ _ _
      rw [Category.assoc, Category.assoc, Category.assoc, hsnd1,
        ← Category.assoc ((j.app A).hom ▷ _), hsnd2,
        ← Category.assoc (CartesianMonoidalCategory.prodComparison _ _ _), hsnd3,
        ← SSet.opFunctor.map_comp_assoc, CartesianMonoidalCategory.lift_snd,
        Category.assoc, CartesianMonoidalCategory.lift_snd]
      ext n s
      rfl
  have hPointEv := congrArg (· ≫ (ihom.ev A).app D) hPoint
  simp only [Category.assoc] at hPointEv
  rw [hPointEv]
  have hEvalF : lift (𝟙 A) (SSet.const (SSet.functionSpaceVertexEquiv A D F)) ≫ (ihom.ev A).app D = F := by
    have hs : lift (𝟙 A) (SSet.const (SSet.functionSpaceVertexEquiv A D F)) =
        lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
          A ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A D F) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hs, Category.assoc, ← uncurry_eq]
    have hU : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A D F)) =
        fst A (Δ[0] : SSet.{w}) ≫ F := by
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [h0, Category.id_comp] using
        LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F Δ[0]
    rw [hU, lift_fst_assoc, Category.id_comp]
  rw [hEvalF]
  exact (j.hom.naturality F).symm

/-! ### Section 1: Small-limit-preserving functors and `largeSheaves X` -/

/-- Preservation of `u`-small limit diagrams in an ambient simplicial universe `v`.
This is the exact dual of `PresheafAmbient.PreservesSmallColimits`. -/
@[expose] def PreservesSmallLimits {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

theorem preservesSmallLimits_id (B : SSet.{v}) : PreservesSmallLimits.{u} (𝟙 B) := by
  intro K _ q hq
  exact (congrArg IsLimitDiagram (Category.comp_id q)).mpr hq

theorem preservesSmallLimits_comp {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesSmallLimits.{u} f) (hg : PreservesSmallLimits.{u} g) :
    PreservesSmallLimits.{u} (f ≫ g) := by
  intro K _ q hq
  exact (congrArg IsLimitDiagram (Category.assoc q f g)).mp (hg (q ≫ f) (hf q hq))

theorem preservesSmallLimits_of_areHomotopic {B C : SSet.{v}} [C.Quasicategory]
    {f g : B ⟶ C} (h : AreHomotopic f g) (hf : PreservesSmallLimits.{u} f) :
    PreservesSmallLimits.{u} g := by
  intro K _ q hq
  exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hf q hq)

theorem preservesSmallLimits_iff_of_areHomotopic {B C : SSet.{v}} [C.Quasicategory]
    {f g : B ⟶ C} (h : AreHomotopic f g) :
    PreservesSmallLimits.{u} f ↔ PreservesSmallLimits.{u} g :=
  ⟨preservesSmallLimits_of_areHomotopic h, preservesSmallLimits_of_areHomotopic h.symm⟩

/-- A functor preserves `u`-small limits if and only if its opposite preserves `u`-small colimits. -/
theorem preservesSmallLimits_iff_op_preservesSmallColimits {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] (f : B ⟶ C) :
    PreservesSmallLimits.{u} f ↔
      PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map f) := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  constructor
  · intro hf K hK q hq
    let : FunctorToTypes.Small.{u} K.op := @small_op K hK
    let eK : (simplicialLeftCone K.op).op ≅ simplicialRightCone K :=
      simplicialLeftConeOpIso K.op ≪≫
        simplicialRightConeFunctor.mapIso (SSet.opFunctorCompOpFunctorIso.app K)
    let : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let q' : simplicialLeftCone K.op ⟶ B := SSet.opFunctor.preimage (eK.hom ≫ q)
    have hq'_op : oppositeLimitConeDiagram q' =
        simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).hom ≫ q := by
      dsimp only [oppositeLimitConeDiagram, q']
      rw [Functor.map_preimage]
      simp [eK, Category.assoc]
    have hq'Lim : IsLimitDiagram q' := by
      apply (isLimitDiagram_iff_isColimitDiagram_opposite q').2
      rw [hq'_op]
      exact (isColimitDiagram_restrict_iff
        (isCofinal_of_isIso (SSet.opFunctorCompOpFunctorIso.app K).hom) q).1 hq
    have hLimF : IsLimitDiagram (q' ≫ f) := hf q' hq'Lim
    have hColimF : IsColimitDiagram (oppositeLimitConeDiagram (q' ≫ f)) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite (q' ≫ f)).1 hLimF
    have hComp : oppositeLimitConeDiagram (q' ≫ f) =
        simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).hom ≫
          (q ≫ SSet.opFunctor.map f) := by
      dsimp only [oppositeLimitConeDiagram]
      rw [SSet.opFunctor.map_comp, ← Category.assoc]
      change oppositeLimitConeDiagram q' ≫ SSet.opFunctor.map f = _
      rw [hq'_op, Category.assoc]
    rw [hComp] at hColimF
    exact (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (SSet.opFunctorCompOpFunctorIso.app K).hom) _).2 hColimF
  · intro hf K hK q hq
    let : FunctorToTypes.Small.{u} K.op := @small_op K hK
    apply (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ f)).2
    have hqCol : IsColimitDiagram (oppositeLimitConeDiagram q) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
    have hEq : oppositeLimitConeDiagram (q ≫ f) =
        oppositeLimitConeDiagram q ≫ SSet.opFunctor.map f := by
      simp only [oppositeLimitConeDiagram, SSet.opFunctor.map_comp, Category.assoc]
    rw [hEq]
    exact hf (oppositeLimitConeDiagram q) hqCol

/-- The underlying presheaf functor `U(Xᵒᵖ) ⟶ spaces.{u + 1}` represented by a vertex of
`printedPresheaves X`. -/
abbrev presheafMap (X : SSet.{u + 1}) (F : (printedPresheaves X) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op ⟶ spaces.{u + 1} :=
  (SSet.functionSpaceVertexEquiv _ _).symm F

/-- **HTT Notation 6.3.5.16 & Remark 6.3.5.17.**
For a simplicial set `X : SSet.{u + 1}` (in particular an ∞-topos in universe `u`),
`largeSheaves X` is the full subcategory `Shv_{Ŝ}(X) ⊆ Fun(U(Xᵒᵖ), Ŝ)` spanned by those
functors `U(Xᵒᵖ) ⟶ spaces.{u + 1}` that preserve all `u`-small limits. -/
@[expose] def largeSheaves (X : SSet.{u + 1}) : (printedPresheaves X).Subcomplex :=
  fullSubcategory (printedPresheaves X) (fun F ↦
    PreservesSmallLimits.{u} (presheafMap X (SSet.HomotopyCategory.objEquiv F)))

instance largeSheaves_quasicategory (X : SSet.{u + 1}) :
    (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory :=
  fullSubcategory_quasicategory _

private theorem areHomotopic_of_comp_largeSheaves_ι {K : SSet.{u + 2}} {X : SSet.{u + 1}}
    {f g : K ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (h : AreHomotopic (f ≫ (largeSheaves.{u} X).ι) (g ≫ (largeSheaves.{u} X).ι)) :
    AreHomotopic f g := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact areHomotopic_of_comp_fullSubcategory_ι
    (fun F ↦ PreservesSmallLimits.{u} (presheafMap X (SSet.HomotopyCategory.objEquiv F))) h

@[simp]
theorem mem_largeSheaves_obj_zero (X : SSet.{u + 1}) (F : (printedPresheaves X) _⦋0⦌) :
    F ∈ (largeSheaves.{u} X).obj (op ⦋0⦌) ↔
      PreservesSmallLimits.{u} (presheafMap X F) :=
  (mem_fullSubcategory_obj_zero _ _).trans (by rfl)

/-- A pointwise limit of `u`-small-limit-preserving functors into `spaces.{u + 1}` again preserves
`u`-small limits. -/
theorem preservesSmallLimits_of_pointwise_limitDiagram {X : SSet.{u + 1}} {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ printedPresheaves X)
    (hq : ∀ x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex x spaces.{u + 1}))
    (hs : ∀ k : K _⦋0⦌,
      PreservesSmallLimits.{u} (presheafMap X
        ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    PreservesSmallLimits.{u}
      (presheafMap X (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro L hL c hc
  exact isLimitDiagram_comp_of_pointwise c q (fun x ↦ hq _) (fun k ↦ hs k c hc)

set_option backward.isDefEq.respectTransparency false in
/-- A cone in `largeSheaves X` is a limit cone if all of its evaluations in `spaces.{u + 1}` are
limit cones. -/
theorem isLimitDiagram_largeSheaves_of_evaluation {X : SSet.{u + 1}} {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2}))
    (h : ∀ x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌,
      IsLimitDiagram (q ≫ (largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1})) :
    IsLimitDiagram q := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q
    (isLimitDiagram_functor_of_pointwise _ fun x ↦ by
      rw [Category.assoc]
      exact h x)

set_option backward.isDefEq.respectTransparency false in
/-- Every `(u + 1)`-small diagram in `largeSheaves X` admits a limit cone, computed pointwise in
`printedPresheaves X`. -/
theorem exists_limitDiagram_largeSheaves {X : SSet.{u + 1}} {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u + 1} K]
    (p : K ⟶ (largeSheaves.{u} X : SSet.{u + 2})) :
    ∃ q : simplicialLeftCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌,
          IsLimitDiagram (q ≫ (largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1}) := by
  obtain ⟨c, hc, -, hval⟩ := exists_pointwiseLimitDiagram (p ≫ (largeSheaves.{u} X).ι) fun x ↦ by
    obtain ⟨r, hr, -, hlim⟩ := exists_limitDiagram_spaces
      ((p ≫ (largeSheaves.{u} X).ι) ≫ evalAtVertex x spaces.{u + 1})
    exact ⟨r, hr, hlim⟩
  have hbase (k : K _⦋0⦌) :
      PreservesSmallLimits.{u} (presheafMap X
        ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [hc]
    exact (mem_largeSheaves_obj_zero X _).1 (p.app (op ⦋0⦌) k).property
  have hrange : Subcomplex.range c ≤ largeSheaves.{u} X := by
    unfold largeSheaves
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact preservesSmallLimits_of_pointwise_limitDiagram c hval hbase
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
  let q := Subcomplex.lift c hrange
  have hqι : q ≫ (largeSheaves.{u} X).ι = c := Subcomplex.lift_ι c hrange
  have hval' (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) :
      IsLimitDiagram (q ≫ (largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1}) := by
    rw [← Category.assoc, hqι]
    exact hval x
  refine ⟨q, ?_, isLimitDiagram_largeSheaves_of_evaluation q hval', hval'⟩
  apply (cancel_mono (largeSheaves.{u} X).ι).1
  rw [Category.assoc, hqι, hc]

/-- A `(u + 1)`-small cone in `largeSheaves X` is a limit cone if and only if its evaluations in
`spaces.{u + 1}` are all limit cones. -/
theorem isLimitDiagram_largeSheaves_iff {X : SSet.{u + 1}} {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u + 1} K]
    (q : simplicialLeftCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2})) :
    IsLimitDiagram q ↔ ∀ x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌,
      IsLimitDiagram (q ≫ (largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1}) := by
  refine ⟨fun hq x ↦ ?_, isLimitDiagram_largeSheaves_of_evaluation q⟩
  obtain ⟨r, hr, hlim, hval⟩ := exists_limitDiagram_largeSheaves (K := K)
    (simplicialLeftConeDiagram.app K ≫ q)
  exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hlim (hval x)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion `(largeSheaves X).ι : largeSheaves X ⟶ printedPresheaves X` both preserves and
reflects all `(u + 1)`-small limits. -/
theorem isLimitDiagram_largeSheaves_ι_iff {X : SSet.{u + 1}} {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u + 1} K]
    (q : simplicialLeftCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2})) :
    IsLimitDiagram (q ≫ (largeSheaves.{u} X).ι) ↔ IsLimitDiagram q := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine ⟨isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q, fun hq ↦ ?_⟩
  exact isLimitDiagram_functor_of_pointwise _ fun x ↦ by
    rw [Category.assoc]
    exact (isLimitDiagram_largeSheaves_iff q).1 hq x

/-- `largeSheaves X` admits all finite limits (stated in the Book convention as finite colimits
in the opposite). -/
theorem admitsFiniteColimits_op_largeSheaves (X : SSet.{u + 1}) :
    AdmitsFiniteColimits (largeSheaves.{u} X : SSet.{u + 2}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ inferInstance
  obtain ⟨q, hq, hlim, -⟩ := exists_limitDiagram_largeSheaves p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- The inclusion `(largeSheaves X).ι : largeSheaves X ⟶ printedPresheaves X` is left exact. -/
theorem isLeftExact_largeSheaves_ι (X : SSet.{u + 1}) :
    IsLeftExact (largeSheaves.{u} X).ι := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_largeSheaves X) _).2 fun K _ q hq ↦ ?_
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ inferInstance
  exact (isLimitDiagram_largeSheaves_ι_iff q).2 hq

/-! ### Section 2: The universe-enlargement embedding `smallToLargeSheaves` -/

theorem printedYonedaEmbedding_range_le_largeSheaves (X : SSet.{u + 1}) [X.Quasicategory] :
    Subcomplex.range (printedYonedaEmbedding X) ≤ largeSheaves.{u} X := by
  unfold largeSheaves
  apply range_le_fullSubcategory_of_vertices
  intro x
  obtain ⟨y, rfl⟩ := ULift.up_surjective x
  have hv : (printedYonedaEmbedding X).app (op ⦋0⦌) (ULift.up y) =
      SSet.functionSpaceVertexEquiv _ _ (printedYonedaPresheaf y) :=
    printedYonedaPresheaf_asVertex y
  change PreservesSmallLimits.{u}
    ((SSet.functionSpaceVertexEquiv _ _).symm ((printedYonedaEmbedding X).app (op ⦋0⦌) (ULift.up y)))
  rw [hv, Equiv.symm_apply_apply]
  intro K _ q hq
  exact isLimitDiagram_printedYonedaPresheaf q hq y

/-- **Universe-enlargement Yoneda embedding `X ↪ Shv_{Ŝ}(X)`** (HTT Remark 6.3.5.17).
Because every representable presheaf `Xᵒᵖ ⟶ Ŝ` preserves all limits, the large Yoneda
embedding `printedYonedaEmbedding X` factors through `largeSheaves X`. -/
@[expose] def smallToLargeSheaves (X : SSet.{u + 1}) [X.Quasicategory] :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
  Subcomplex.lift (printedYonedaEmbedding X) (printedYonedaEmbedding_range_le_largeSheaves X)

@[reassoc (attr := simp)]
theorem smallToLargeSheaves_ι (X : SSet.{u + 1}) [X.Quasicategory] :
    smallToLargeSheaves.{u} X ≫ (largeSheaves.{u} X).ι = printedYonedaEmbedding X :=
  Subcomplex.lift_ι _ _

/-- The universe-enlargement embedding `smallToLargeSheaves X : U(X) ⟶ Shv_{Ŝ}(X)` is
unconditionally fully faithful for every quasicategory `X`. -/
theorem smallToLargeSheaves_isFullyFaithful (X : SSet.{u + 1}) [X.Quasicategory] :
    SimplicialMap.IsFullyFaithful (smallToLargeSheaves.{u} X) := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFFι : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  apply isFullyFaithful_of_comp_isFullyFaithful hFFι
  rw [smallToLargeSheaves_ι]
  exact printedYonedaEmbedding_isFullyFaithful X

/-- `smallToLargeSheaves X` preserves ALL existing limit cones in `U(X)` (of arbitrary shape). -/
theorem isLimitDiagram_smallToLargeSheaves (X : SSet.{u + 1}) [X.Quasicategory]
    {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ smallToLargeSheaves.{u} X) := by
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFFι : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  apply isLimitDiagram_of_fullyFaithful hFFι
  have hEq : (q ≫ smallToLargeSheaves.{u} X) ≫ (largeSheaves.{u} X).ι =
      q ≫ printedYonedaEmbedding X := by
    rw [Category.assoc, smallToLargeSheaves_ι]
  exact (congrArg IsLimitDiagram hEq).mpr (isLimitDiagram_printedYoneda_of_lifted q hq)

/-- `smallToLargeSheaves X` preserves all `u`-small limits. -/
theorem preservesSmallLimits_smallToLargeSheaves (X : SSet.{u + 1}) [X.Quasicategory] :
    PreservesSmallLimits.{u} (smallToLargeSheaves.{u} X) :=
  fun q hq ↦ isLimitDiagram_smallToLargeSheaves X q hq

/-- `smallToLargeSheaves X` preserves all `(u + 1)`-small limits. -/
theorem preservesLargeLimits_smallToLargeSheaves (X : SSet.{u + 1}) [X.Quasicategory] :
    PreservesSmallLimits.{u + 1} (smallToLargeSheaves.{u} X) :=
  fun q hq ↦ isLimitDiagram_smallToLargeSheaves X q hq

/-- If `X` admits finite limits, `smallToLargeSheaves X` is left exact. -/
theorem isLeftExact_smallToLargeSheaves (X : SSet.{u + 1}) [X.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) :
    IsLeftExact (smallToLargeSheaves.{u} X) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  let : X.op.Quasicategory := quasicategory_op
  have hUX : AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op := by
    intro K hK p
    let : (((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op).Quasicategory := quasicategory_op
    let : FunctorToTypes.Small.{u + 1} K := fun d ↦ inferInstance
    let J : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
    let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
    have hJ : J.Finite := by
      rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1, 0},
        ← LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u + 1, u + 2}]
      exact ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK).of_mono e.hom
    let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
    obtain ⟨c, hc, hcolim⟩ := hX J (ff.preimage (e.hom ≫ p))
    refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u + 1, u + 2} c, ?_,
      (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c).2 hcolim)⟩
    have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{u + 1, u + 2} c = e.hom ≫ p :=
      (IndAmbient.liftCone_diagram.{u + 1, u + 2} c).trans
        ((congrArg (SSet.uliftFunctor.{u + 2, u + 1}).map hc).trans (ff.map_preimage _))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ IndAmbient.liftCone.{u + 1, u + 2} c)
        (simplicialRightConeDiagram.naturality e.inv).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc p))))
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hUX _).2
    fun _ _ q hq ↦ isLimitDiagram_smallToLargeSheaves X q hq

/-! ### Section 3: Unconditional Remark 6.3.5.17 for presheaf ∞-topoi and `spaces` -/

/-- Restriction of large sheaves on `printedPresheaves C` along the Yoneda embedding
`printedYonedaEmbedding C : L(C) ⟶ printedPresheaves C`. -/
@[expose] def presheafLargeSheavesRestriction (C : SSet.{u}) :
    (largeSheaves.{u} (printedPresheaves C) : SSet.{u + 2}) ⟶
      printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C) :=
  (largeSheaves.{u} (printedPresheaves C)).ι ≫
    (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (SSet.opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1}

private theorem admitsSmallColimits_spaces_op :
    PresheafAmbient.AdmitsSmallColimits.{u} (spaces.{u + 1}).op := by
  let : (spaces.{u + 1}).op.Quasicategory := quasicategory_op
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K := @small_u_to_succ K hK
  let : FunctorToTypes.Small.{u + 1} K.op := small_op
  let : SSet.opFunctor.{u + 2}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let d' : K.op ⟶ spaces.{u + 1} :=
    SSet.opFunctor.map d ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}).hom
  obtain ⟨c, hc, -, hlim⟩ := exists_limitDiagram_spaces d'
  let q : simplicialRightCone K ⟶ (spaces.{u + 1}).op :=
    simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
      oppositeLimitConeDiagram c
  refine ⟨q, ?_, ?_⟩
  · dsimp only [q, oppositeLimitConeDiagram]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    change (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
      (simplicialRightConeDiagram.app K.op.op ≫ (simplicialLeftConeOpIso K.op).inv) ≫
        SSet.opFunctor.map c = d
    rw [simplicialLeftConeOpIso_inv_diagram, ← SSet.opFunctor.map_comp, hc]
    dsimp only [d']
    rw [SSet.opFunctor.map_comp, ← Category.assoc]
    have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality d
    change (SSet.opFunctorCompOpFunctorIso.app K).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map d) =
      d ≫ (SSet.opFunctorCompOpFunctorIso.app (spaces.{u + 1}).op).inv at hnat
    rw [hnat, Category.assoc]
    have hinv : (SSet.opFunctorCompOpFunctorIso.app (spaces.{u + 1}).op).inv ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}).hom =
        𝟙 (spaces.{u + 1}).op := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [hinv, Category.comp_id]
  · exact (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (SSet.opFunctorCompOpFunctorIso.app K).inv) _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim)

private theorem functorSimplicialSetOpIso_trans_preIso_hom_vertex {A A' D : SSet.{w}}
    (jA : A.op ≅ A') (F : A ⟶ D) :
    ((functorSimplicialSetOpIso A D : ((ihom A).obj D).op ≅ (ihom A.op).obj D.op) ≪≫
      preIso jA.symm D.op).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (SSet.functionSpaceVertexEquiv A D F)) =
      SSet.functionSpaceVertexEquiv A' D.op (jA.inv ≫ SSet.opFunctor.map F) := by
  change ((pre jA.inv).app D.op).app (op ⦋0⦌)
    ((functorSimplicialSetOpIso A D).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (SSet.functionSpaceVertexEquiv A D F))) = _
  rw [functorSimplicialSetOpIso_hom_vertex, functionSpaceVertexEquiv_pre]

private theorem opObjEquiv_symm_opFunctor_map_comp_j {X Y : SSet.{w}} (f : X ⟶ Y.op)
    (x : X.op _⦋0⦌) :
    opObjEquiv.symm ((SSet.opFunctor.map f ≫
      (SSet.opFunctorCompOpFunctorIso.app Y).hom).app (op ⦋0⦌) x) =
      f.app (op ⦋0⦌) (opObjEquiv x) := rfl

private theorem opFunctorCompOpFunctorIso_inv_comp_map_hom (Y : SSet.{w}) :
    (SSet.opFunctorCompOpFunctorIso.app Y.op).inv ≫
      SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app Y).hom = 𝟙 Y.op := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s; rfl

private theorem iso_hom_app_comp_inv_app {X Y Z : SSet.{w}} (i : X ⟶ Y) (e : Z ≅ Y)
    (x : X _⦋0⦌) :
    e.hom.app (op ⦋0⦌) ((i ≫ e.inv).app (op ⦋0⦌) x) = i.app (op ⦋0⦌) x := by
  have h : (i ≫ e.inv) ≫ e.hom = i := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x

private theorem mem_fullSubcategory_obj_iff_vertices {C : SSet.{w}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (d : SimplexCategoryᵒᵖ) (s : C.obj d) :
    s ∈ (fullSubcategory C P).obj d ↔
      ∀ a : ⦋0⦌ ⟶ d.unop, C.map a.op s ∈ (fullSubcategory C P).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj]
  exact forall_congr' fun a ↦ (mem_fullSubcategory_obj_zero P _).symm

private theorem isIso_subcomplex_op_lift {X Y : SSet.{w}} (S : X.Subcomplex) (T : Y.Subcomplex)
    (e : X.op ≅ Y)
    (hMem : ∀ v : X _⦋0⦌,
      v ∈ S.obj (op ⦋0⦌) ↔ e.hom.app (op ⦋0⦌) (opObjEquiv.symm v) ∈ T.obj (op ⦋0⦌))
    (hS : ∀ (d : SimplexCategoryᵒᵖ) (s : X.obj d),
      s ∈ S.obj d ↔ ∀ a : ⦋0⦌ ⟶ d.unop, X.map a.op s ∈ S.obj (op ⦋0⦌))
    (hT : ∀ (d : SimplexCategoryᵒᵖ) (s : Y.obj d),
      s ∈ T.obj d ↔ ∀ a : ⦋0⦌ ⟶ d.unop, Y.map a.op s ∈ T.obj (op ⦋0⦌)) :
    ∃ (eSub : (S : SSet.{w}).op ⟶ (T : SSet.{w})),
      IsIso eSub ∧ eSub ≫ T.ι = SSet.opFunctor.map S.ι ≫ e.hom := by
  have hRangeFwd : Subcomplex.range (SSet.opFunctor.map S.ι ≫ e.hom) ≤ T := by
    intro d y ⟨x, hx⟩
    rw [← hx, hT]
    intro a
    have hnat : Y.map a.op ((SSet.opFunctor.map S.ι ≫ e.hom).app d x) =
        (SSet.opFunctor.map S.ι ≫ e.hom).app (op ⦋0⦌) ((S : SSet.{w}).op.map a.op x) :=
      (ConcreteCategory.congr_hom ((SSet.opFunctor.map S.ι ≫ e.hom).naturality a.op) x).symm
    rw [hnat]
    obtain ⟨y', hy'⟩ := opObjEquiv.symm.surjective ((S : SSet.{w}).op.map a.op x)
    rw [← hy']
    exact (hMem y'.val).1 y'.property
  let gBwd : (T : SSet.{w}).op ⟶ X :=
    SSet.opFunctor.map (T.ι ≫ e.inv) ≫ (SSet.opFunctorCompOpFunctorIso.app X).hom
  have hRangeBwd' : Subcomplex.range gBwd ≤ S := by
    intro d y ⟨x, hx⟩
    rw [← hx, hS]
    intro a
    have hnat : X.map a.op (gBwd.app d x) = gBwd.app (op ⦋0⦌) ((T : SSet.{w}).op.map a.op x) :=
      (ConcreteCategory.congr_hom (gBwd.naturality a.op) x).symm
    rw [hnat]
    let z : (T : SSet.{w}).op _⦋0⦌ := (T : SSet.{w}).op.map a.op x
    let t : (T : SSet.{w}) _⦋0⦌ := opObjEquiv z
    let v : X _⦋0⦌ := gBwd.app (op ⦋0⦌) z
    have hvEq : e.hom.app (op ⦋0⦌) (opObjEquiv.symm v) = t.val := by
      dsimp only [v, gBwd]
      rw [opObjEquiv_symm_opFunctor_map_comp_j (T.ι ≫ e.inv) z]
      exact iso_hom_app_comp_inv_app T.ι e t
    exact (hMem v).2 (hvEq.symm ▸ t.property)
  let eSubFwd : (S : SSet.{w}).op ⟶ (T : SSet.{w}) :=
    Subcomplex.lift (SSet.opFunctor.map S.ι ≫ e.hom) hRangeFwd
  let eSubBwd' : (T : SSet.{w}).op ⟶ (S : SSet.{w}) := Subcomplex.lift gBwd hRangeBwd'
  let eSubBwd : (T : SSet.{w}) ⟶ (S : SSet.{w}).op :=
    (SSet.opFunctorCompOpFunctorIso.app (T : SSet.{w})).inv ≫ SSet.opFunctor.map eSubBwd'
  have hSubFwd_ι : eSubFwd ≫ T.ι = SSet.opFunctor.map S.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hSubBwd_ι : eSubBwd ≫ SSet.opFunctor.map S.ι = T.ι ≫ e.inv := by
    dsimp only [eSubBwd]
    rw [Category.assoc, ← SSet.opFunctor.map_comp, Subcomplex.lift_ι]
    dsimp only [gBwd]
    rw [SSet.opFunctor.map_comp, ← Category.assoc]
    have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality (T.ι ≫ e.inv)
    change (SSet.opFunctorCompOpFunctorIso.app (T : SSet.{w})).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (T.ι ≫ e.inv)) =
      (T.ι ≫ e.inv) ≫ (SSet.opFunctorCompOpFunctorIso.app X.op).inv at hnat
    rw [hnat, Category.assoc, opFunctorCompOpFunctorIso_inv_comp_map_hom, Category.comp_id]
  have : Mono (SSet.opFunctor.map S.ι) := by
    let : SSet.opFunctor.{w}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    infer_instance
  have hIsoSub : IsIso eSubFwd := by
    refine ⟨⟨eSubBwd, ?_, ?_⟩⟩
    · apply (cancel_mono (SSet.opFunctor.map S.ι)).1
      rw [Category.assoc, hSubBwd_ι, ← Category.assoc, hSubFwd_ι, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp]
    · apply (cancel_mono T.ι).1
      rw [Category.assoc, hSubFwd_ι, ← Category.assoc, hSubBwd_ι, Category.assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨eSubFwd, hIsoSub, hSubFwd_ι⟩

private def presheafLargeSheavesDomIso (C : SSet.{u}) :
    (printedPresheaves (printedPresheaves C)).op ≅
      (ihom (PresheafAmbient.presheaves.{u, u + 2} C)).obj (spaces.{u + 1}).op :=
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let P := printedPresheaves C
  let A := U.obj P.op
  let jP : A.op ≅ PresheafAmbient.presheaves.{u, u + 2} C :=
    U.mapIso (SSet.opFunctorCompOpFunctorIso.app P)
  (functorSimplicialSetOpIso A spaces.{u + 1} :
    ((ihom A).obj spaces.{u + 1}).op ≅ (ihom A.op).obj (spaces.{u + 1}).op) ≪≫
    preIso jP.symm (spaces.{u + 1}).op

private def presheafLargeSheavesCodIso (C : SSet.{u}) :
    (printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C)).op ≅
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        ((SSet.uliftFunctor.{u + 1, u}).obj C))).obj (spaces.{u + 1}).op :=
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let L := SSet.uliftFunctor.{u + 1, u}
  let B := U.obj (L.obj C).op
  let jC : B.op ≅ U.obj (L.obj C) :=
    U.mapIso (SSet.opFunctorCompOpFunctorIso.app (L.obj C))
  (functorSimplicialSetOpIso B spaces.{u + 1} :
    ((ihom B).obj spaces.{u + 1}).op ≅ (ihom B.op).obj (spaces.{u + 1}).op) ≪≫
    preIso jC.symm (spaces.{u + 1}).op

private theorem presheafLargeSheaves_heComm (C : SSet.{u}) :
    SSet.opFunctor.map ((pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (SSet.opFunctor.map (printedYonedaEmbedding C)))).app spaces.{u + 1}) ≫
        (presheafLargeSheavesCodIso.{u} C).hom =
      (presheafLargeSheavesDomIso.{u} C).hom ≫
        (pre (PresheafAmbient.yoneda.{u, u + 2} C)).app (spaces.{u + 1}).op := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let L := SSet.uliftFunctor.{u + 1, u}
  let P := printedPresheaves C
  let A := U.obj P.op
  let B := U.obj (L.obj C).op
  let f : B ⟶ A := U.map (SSet.opFunctor.map (printedYonedaEmbedding C))
  let jP : A.op ≅ PresheafAmbient.presheaves.{u, u + 2} C :=
    U.mapIso (SSet.opFunctorCompOpFunctorIso.app P)
  let jC : B.op ≅ U.obj (L.obj C) :=
    U.mapIso (SSet.opFunctorCompOpFunctorIso.app (L.obj C))
  have hjNat : SSet.opFunctor.map f ≫ jP.hom = jC.hom ≫ PresheafAmbient.yoneda.{u, u + 2} C :=
    (U.map_comp _ _).symm.trans ((congrArg U.map
      (SSet.opFunctorCompOpFunctorIso.hom.naturality (printedYonedaEmbedding C))).trans
        (U.map_comp _ _))
  exact pre_op_comp_functorSimplicialSetOpIso_comp_pre f jC jP
    (PresheafAmbient.yoneda.{u, u + 2} C) hjNat

private theorem categoricalEquivalences_of_op_comm_square
    {X Y X' Y' : SSet.{w}} (g : X ⟶ Y) (g' : X' ⟶ Y')
    (eX : X.op ⟶ X') [IsIso eX] (eY : Y.op ≅ Y')
    (hSq : SSet.opFunctor.map g ≫ eY.hom = eX ≫ g')
    (hg' : SSet.categoricalEquivalences g') :
    SSet.categoricalEquivalences g := by
  apply (SSet.categoricalEquivalences_op_iff g).1
  have hComp : SSet.categoricalEquivalences (SSet.opFunctor.map g ≫ eY.hom) := by
    rw [hSq]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso eX) hg'
  exact SSet.categoricalEquivalences.of_postcomp _ eY.hom
    (SSet.categoricalEquivalences.of_isIso eY.hom) hComp

private theorem mem_largeSheaves_presheaves_iff (C : SSet.{u})
    (v : (printedPresheaves (printedPresheaves C)) _⦋0⦌) :
    v ∈ (largeSheaves.{u} (printedPresheaves C)).obj (op ⦋0⦌) ↔
      (presheafLargeSheavesDomIso.{u} C).hom.app (op ⦋0⦌) (opObjEquiv.symm v) ∈
        (PresheafAmbient.colimitPreservingFunctors.{u, u + 2} C (spaces.{u + 1}).op).obj
          (op ⦋0⦌) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let P := printedPresheaves C
  let A := U.obj P.op
  let jP : A.op ≅ PresheafAmbient.presheaves.{u, u + 2} C :=
    U.mapIso (SSet.opFunctorCompOpFunctorIso.app P)
  let : A.Quasicategory := (quasicategory_ulift_iff P.op).2 quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : (PresheafAmbient.presheaves.{u, u + 2} C).Quasicategory := inferInstance
  let : (spaces.{u + 1}).op.Quasicategory := quasicategory_op
  obtain ⟨F, rfl⟩ := (SSet.functionSpaceVertexEquiv A spaces.{u + 1}).surjective v
  have hev : (presheafLargeSheavesDomIso.{u} C).hom.app (op ⦋0⦌)
        (opObjEquiv.symm (SSet.functionSpaceVertexEquiv A spaces.{u + 1} F)) =
      SSet.functionSpaceVertexEquiv _ _ (jP.inv ≫ SSet.opFunctor.map F) :=
    functorSimplicialSetOpIso_trans_preIso_hom_vertex jP F
  rw [mem_largeSheaves_obj_zero, hev]
  change PreservesSmallLimits.{u}
      ((SSet.functionSpaceVertexEquiv A spaces.{u + 1}).symm
        (SSet.functionSpaceVertexEquiv A spaces.{u + 1} F)) ↔
    SSet.functionSpaceVertexEquiv _ _ (jP.inv ≫ SSet.opFunctor.map F) ∈
      (fullSubcategory _ _).obj (op ⦋0⦌)
  rw [mem_fullSubcategory_obj_zero]
  change PreservesSmallLimits.{u}
      ((SSet.functionSpaceVertexEquiv A spaces.{u + 1}).symm
        (SSet.functionSpaceVertexEquiv A spaces.{u + 1} F)) ↔
    PresheafAmbient.PreservesSmallColimits.{u}
      ((SSet.functionSpaceVertexEquiv _ _).symm
        (SSet.functionSpaceVertexEquiv _ _ (jP.inv ≫ SSet.opFunctor.map F)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    preservesSmallLimits_iff_op_preservesSmallColimits F]
  constructor
  · intro hF K _ q hq
    have h1 : IsColimitDiagram (q ≫ jP.inv) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso jP.inv) q).2 hq
    exact (congrArg IsColimitDiagram (Category.assoc q jP.inv _)).mp (hF (q ≫ jP.inv) h1)
  · intro hF K _ q hq
    have h1 : IsColimitDiagram (q ≫ jP.hom) :=
      (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso jP.hom) q).2 hq
    have h2 := hF (q ≫ jP.hom) h1
    have hEq : (q ≫ jP.hom) ≫ jP.inv ≫ SSet.opFunctor.map F = q ≫ SSet.opFunctor.map F := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (congrArg IsColimitDiagram hEq).mp h2

/-- **HTT Theorem 5.1.5.6 applied to `Shv_{Ŝ}(P(C))` (Remark 6.3.5.17(a) step 1).**
For every small simplicial set `C : SSet.{u}`, restriction along the Yoneda embedding
induces an unconditional categorical equivalence
`largeSheaves (printedPresheaves C) ≃ printedPresheaves (L(C))`. -/
theorem categoricalEquivalences_presheafLargeSheavesRestriction (C : SSet.{u}) :
    SSet.categoricalEquivalences (presheafLargeSheavesRestriction.{u} C) := by
  let P := printedPresheaves C
  let : (spaces.{u + 1}).op.Quasicategory := quasicategory_op
  let : (printedPresheaves P).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (PresheafAmbient.presheaves.{u, u + 2} C)).obj (spaces.{u + 1}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨eSubFwd, hIsoSub, hSubFwd_ι⟩ := isIso_subcomplex_op_lift (largeSheaves.{u} P)
    (PresheafAmbient.colimitPreservingFunctors.{u, u + 2} C (spaces.{u + 1}).op)
    (presheafLargeSheavesDomIso.{u} C) (mem_largeSheaves_presheaves_iff C)
    (fun d s ↦ mem_fullSubcategory_obj_iff_vertices
      (fun F ↦ PreservesSmallLimits.{u} (presheafMap P (SSet.HomotopyCategory.objEquiv F))) d s)
    (fun d s ↦ mem_fullSubcategory_obj_iff_vertices
      (fun F ↦ PresheafAmbient.PreservesSmallColimits.{u}
        ((SSet.functionSpaceVertexEquiv (PresheafAmbient.presheaves.{u, u + 2} C)
          (spaces.{u + 1}).op).symm (SSet.HomotopyCategory.objEquiv F))) d s)
  have hSq : SSet.opFunctor.map (presheafLargeSheavesRestriction.{u} C) ≫
        (presheafLargeSheavesCodIso.{u} C).hom =
      eSubFwd ≫ PresheafAmbient.yonedaRestriction.{u, u + 2} C (spaces.{u + 1}).op :=
    (congrArg (· ≫ (presheafLargeSheavesCodIso.{u} C).hom)
        (SSet.opFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (SSet.opFunctor.map (largeSheaves.{u} P).ι ≫ ·)
            (presheafLargeSheaves_heComm.{u} C)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (pre (PresheafAmbient.yoneda.{u, u + 2} C)).app (spaces.{u + 1}).op)
              hSubFwd_ι.symm).trans
              ((Category.assoc _ _ _).trans
                (congrArg (eSubFwd ≫ ·)
                  (PresheafAmbient.yonedaRestriction_eq.{u, u + 2} C (spaces.{u + 1}).op).symm))))))
  exact categoricalEquivalences_of_op_comm_square (presheafLargeSheavesRestriction.{u} C)
    (PresheafAmbient.yonedaRestriction.{u, u + 2} C (spaces.{u + 1}).op)
    eSubFwd (presheafLargeSheavesCodIso.{u} C) hSq
    (PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, u + 2} C
      admitsSmallColimits_spaces_op)

/-- **HTT Remark 6.3.5.17(a) unconditionally for every presheaf ∞-topos `printedPresheaves C`.**
`largeSheaves (printedPresheaves C)` is an ∞-topos in universe `u + 1`. -/
theorem isInfinityTopos_largeSheaves_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u + 1, u + 2}
      (largeSheaves.{u} (printedPresheaves C) : SSet.{u + 2}) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have hP : IsInfinityTopos.{u + 1, u + 2}
      (printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C)) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl _)
  exact IsInfinityTopos.of_categoricalEquivalences_target
    (categoricalEquivalences_presheafLargeSheavesRestriction C) hP

/-- Compatibility of `smallToLargeSheaves` with `presheafLargeSheavesRestriction` and
`presheavesValueLift` (from `areHomotopic_presheafYonedaRestriction`). -/
theorem areHomotopic_smallToLargeSheaves_presheafRestriction (C : SSet.{u}) [C.Quasicategory] :
    AreHomotopic
      (smallToLargeSheaves.{u} (printedPresheaves C) ≫ presheafLargeSheavesRestriction.{u} C)
      (presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C)) := by
  dsimp only [presheafLargeSheavesRestriction]
  rw [← Category.assoc, smallToLargeSheaves_ι]
  exact areHomotopic_presheafYonedaRestriction C

set_option backward.isDefEq.respectTransparency false in
/-- `presheavesValueLift D` preserves all `u`-small colimits for any `D : SSet.{u + 1}`. -/
theorem preservesSmallColimits_presheavesValueLift (D : SSet.{u + 1}) :
    PresheafAmbient.PreservesSmallColimits.{u} (presheavesValueLift D) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : ((ihom D.op).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U.obj ((ihom D.op).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  intro K hK q hq
  let hSmallK : FunctorToTypes.Small.{u + 1} K := @small_u_to_succ K hK
  let : FunctorToTypes.Small.{u + 1} ((𝟭 SSet.{u + 2}).obj K) := hSmallK
  apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ presheavesValueLift D) (fun s ↦ by
    obtain ⟨c', hc', hcol⟩ := exists_colimitDiagram_spaces
      ((simplicialRightConeDiagram.app K ≫ q ≫ presheavesValueLift D) ≫
        evalAtVertex s spaces.{u + 1})
    exact ⟨c', hc', hcol⟩)).2
  intro s
  have hEval : presheavesValueLift D ≫ evalAtVertex s spaces.{u + 1} =
      U.map (evalAtVertex s.down spaces.{u}) ≫ spacesValueUniverseLift.{u} := by
    unfold presheavesValueLift
    rw [Category.assoc, ihom_map_comp_evalAtVertex]
    have hExp : simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
        evalAtVertex s (U.obj spaces.{u}) = U.map (evalAtVertex s.down spaces.{u}) := by
      rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
      have hLift : lift (SSet.const s) (𝟙 (U.obj ((ihom D.op).obj spaces.{u}))) ≫
          Functor.LaxMonoidal.μ U D.op ((ihom D.op).obj spaces.{u}) =
          U.map (lift (SSet.const s.down) (𝟙 ((ihom D.op).obj spaces.{u}))) := by
        symm
        rw [← IsIso.comp_inv_eq]
        apply CartesianMonoidalCategory.hom_ext
        · have hfst : inv (Functor.LaxMonoidal.μ U D.op ((ihom D.op).obj spaces.{u})) ≫
              fst _ _ = U.map (fst _ _) := by
            rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
          rw [Category.assoc, hfst, ← U.map_comp, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_fst]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t; rfl
        · have hsnd : inv (Functor.LaxMonoidal.μ U D.op ((ihom D.op).obj spaces.{u})) ≫
              snd _ _ = U.map (snd _ _) := by
            rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
          rw [Category.assoc, hsnd, ← U.map_comp, CartesianMonoidalCategory.lift_snd,
            U.map_id, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc, hLift, ← U.map_comp]
      exact congrArg U.map ((comp_evalAtVertex s.down (𝟙 ((ihom D.op).obj spaces.{u}))).symm.trans
        (Category.id_comp _))
    rw [← Category.assoc, hExp]
  rw [Category.assoc, hEval, ← Category.assoc]
  apply preservesSmallColimits_spacesValueUniverseLift (q ≫ U.map (evalAtVertex s.down spaces.{u}))
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  let : FunctorToTypes.Small.{u + 1} K := hSmallK
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let q₀ := IndAmbient.descendCone.{u + 1, u + 2} (t ≫ q)
  have hLift : IndAmbient.liftCone.{u + 1, u + 2} q₀ = t ≫ q := IndAmbient.liftCone_descendCone _
  have he := isCofinal_of_isIso e.hom
  have hq₀ : IsColimitDiagram q₀ :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} q₀).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff he q).1 hq)
  have hq₀Eval : IsColimitDiagram (q₀ ≫ evalAtVertex s.down spaces.{u}) :=
    (isColimitDiagram_functorSpaces_iff q₀).1 hq₀ s.down
  apply (isColimitDiagram_restrict_iff he _).2
  change IsColimitDiagram (t ≫ q ≫ U.map (evalAtVertex s.down spaces.{u}))
  rw [← Category.assoc, ← hLift]
  have hLiftComp : IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ U.map (evalAtVertex s.down spaces.{u}) =
      IndAmbient.liftCone.{u + 1, u + 2} (q₀ ≫ evalAtVertex s.down spaces.{u}) := by
    unfold IndAmbient.liftCone
    rw [Category.assoc, U.map_comp]
  rw [hLiftComp]
  exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 hq₀Eval

/-- **HTT Remark 6.3.5.17(b) unconditionally for every presheaf ∞-topos `printedPresheaves C`.**
The universe-enlargement embedding `smallToLargeSheaves (printedPresheaves C)` preserves all
`u`-small colimits. -/
theorem preservesSmallColimits_smallToLargeSheaves_presheaves (C : SSet.{u}) [C.Quasicategory] :
    PresheafAmbient.PreservesSmallColimits.{u}
      (smallToLargeSheaves.{u} (printedPresheaves C)) := by
  let : (printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  intro K _ q hq
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences_presheafLargeSheavesRestriction C) _).1
  exact (congrArg IsColimitDiagram
    (Category.assoc q (smallToLargeSheaves.{u} (printedPresheaves C))
      (presheafLargeSheavesRestriction.{u} C))).mpr
    ((isColimitDiagram_iff_of_areHomotopic
      ((areHomotopic_smallToLargeSheaves_presheafRestriction C).comp_left q)).2
      (preservesSmallColimits_presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C) q hq))

/-! #### Special case `X = spaces.{u}` -/

theorem preservesSmallLimits_ulift_op_iso {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] (e : X ≅ Y) :
    PreservesSmallLimits.{u}
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map e.hom)) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).Quasicategory :=
    (quasicategory_ulift_iff X.op).2 quasicategory_op
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.op).Quasicategory :=
    (quasicategory_ulift_iff Y.op).2 quasicategory_op
  intro K _ q hq
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso _) q).2 hq

/-- Induced isomorphism `largeSheaves Y ≅ largeSheaves X` from an isomorphism `X ≅ Y`. -/
@[expose] def largeSheavesIsoOfIso {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ≅ Y) :
    (largeSheaves.{u} Y : SSet.{u + 2}) ≅ (largeSheaves.{u} X : SSet.{u + 2}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let pFwd := (largeSheaves.{u} Y).ι ≫ (pre (U.map (SSet.opFunctor.map e.hom))).app spaces.{u + 1}
  let pBwd := (largeSheaves.{u} X).ι ≫ (pre (U.map (SSet.opFunctor.map e.inv))).app spaces.{u + 1}
  have hFwd : Subcomplex.range pFwd ≤ largeSheaves.{u} X := by
    unfold largeSheaves
    apply range_le_fullSubcategory_of_vertices
    intro y
    obtain ⟨F, hF⟩ := (SSet.functionSpaceVertexEquiv _ _).surjective y.val
    have hPresF : PreservesSmallLimits.{u} F := by
      intro K _ q hq
      have hy := (mem_largeSheaves_obj_zero Y y.val).1 y.property q hq
      simpa only [presheafMap, ← hF, Equiv.symm_apply_apply] using hy
    change PreservesSmallLimits.{u} ((SSet.functionSpaceVertexEquiv _ _).symm
      (((pre (U.map (SSet.opFunctor.map e.hom))).app spaces.{u + 1}).app (op ⦋0⦌) y.val))
    rw [← hF, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact preservesSmallLimits_comp (preservesSmallLimits_ulift_op_iso.{u} e) hPresF
  have hBwd : Subcomplex.range pBwd ≤ largeSheaves.{u} Y := by
    unfold largeSheaves
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨F, hF⟩ := (SSet.functionSpaceVertexEquiv _ _).surjective x.val
    have hPresF : PreservesSmallLimits.{u} F := by
      intro K _ q hq
      have hx := (mem_largeSheaves_obj_zero X x.val).1 x.property q hq
      simpa only [presheafMap, ← hF, Equiv.symm_apply_apply] using hx
    change PreservesSmallLimits.{u} ((SSet.functionSpaceVertexEquiv _ _).symm
      (((pre (U.map (SSet.opFunctor.map e.inv))).app spaces.{u + 1}).app (op ⦋0⦌) x.val))
    rw [← hF, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact preservesSmallLimits_comp (preservesSmallLimits_ulift_op_iso.{u} e.symm) hPresF
  refine
    { hom := Subcomplex.lift pFwd hFwd
      inv := Subcomplex.lift pBwd hBwd
      hom_inv_id := by
        apply (cancel_mono (largeSheaves.{u} Y).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        dsimp only [pBwd]
        rw [← Category.assoc, Subcomplex.lift_ι]
        dsimp only [pFwd]
        rw [Category.assoc, ← pre_comp_app, ← U.map_comp, ← SSet.opFunctor.map_comp,
          e.inv_hom_id, SSet.opFunctor.map_id, U.map_id, pre_id_app, Category.comp_id]
      inv_hom_id := by
        apply (cancel_mono (largeSheaves.{u} X).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        dsimp only [pFwd]
        rw [← Category.assoc, Subcomplex.lift_ι]
        dsimp only [pBwd]
        rw [Category.assoc, ← pre_comp_app, ← U.map_comp, ← SSet.opFunctor.map_comp,
          e.hom_inv_id, SSet.opFunctor.map_id, U.map_id, pre_id_app, Category.comp_id] }

/-- Restriction `Shv_{Ŝ}(S) ⟶ Ŝ` via `presheaves.pointIso : P(Δ⁰) ≅ S`. -/
@[expose] def spacesLargeSheavesRestriction :
    (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  let e : printedPresheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := presheaves.pointIso
  let e' : printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})) ≅
      spaces.{u + 1} :=
    preIso ((SSet.uliftFunctor.{u + 2, u + 1}).mapIso
      (SSet.opFunctor.mapIso (uliftStdIso.{u, u + 1} ⦋0⦌).symm)) spaces.{u + 1} ≪≫
      presheaves.pointIso
  (largeSheaves.{u} spaces.{u}).ι ≫
    (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map e.hom))).app spaces.{u + 1} ≫
    (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (SSet.opFunctor.map (printedYonedaEmbedding (Δ[0] : SSet.{u}))))).app spaces.{u + 1} ≫
    e'.hom

/-- **Explicit categorical equivalence `Shv_{Ŝ}(S) ≃ Ŝ`.** -/
theorem categoricalEquivalences_spacesLargeSheavesRestriction :
    SSet.categoricalEquivalences spacesLargeSheavesRestriction.{u} := by
  let e : printedPresheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := presheaves.pointIso
  let e' : printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u})) ≅
      spaces.{u + 1} :=
    preIso ((SSet.uliftFunctor.{u + 2, u + 1}).mapIso
      (SSet.opFunctor.mapIso (uliftStdIso.{u, u + 1} ⦋0⦌).symm)) spaces.{u + 1} ≪≫
      presheaves.pointIso
  have hEq : spacesLargeSheavesRestriction.{u} =
      (largeSheavesIsoOfIso e).hom ≫ presheafLargeSheavesRestriction.{u} (Δ[0] : SSet.{u}) ≫
        e'.hom := by
    dsimp only [spacesLargeSheavesRestriction, presheafLargeSheavesRestriction, largeSheavesIsoOfIso]
    simp only [Category.assoc]
    rw [Subcomplex.lift_ι_assoc]
    simp only [Category.assoc]
    rfl
  rw [hEq]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_presheafLargeSheavesRestriction (Δ[0] : SSet.{u}))
      (SSet.categoricalEquivalences.of_isIso _))

/-- **`Shv_{Ŝ}(S)` is unconditionally an ∞-topos in universe `u + 1`.** -/
theorem isInfinityTopos_largeSheaves_spaces :
    IsInfinityTopos.{u + 1, u + 2} (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) :=
  IsInfinityTopos.of_categoricalEquivalences_target
    categoricalEquivalences_spacesLargeSheavesRestriction.{u}
    HigherToposTheory.isInfinityTopos_spaces.{u + 1}

/-- **`smallToLargeSheaves spaces.{u}` unconditionally preserves all `u`-small colimits.** -/
theorem preservesSmallColimits_smallToLargeSheaves_spaces :
    PresheafAmbient.PreservesSmallColimits.{u} (smallToLargeSheaves.{u} spaces.{u}) := by
  let e : printedPresheaves (Δ[0] : SSet.{u}) ≅ spaces.{u} := presheaves.pointIso
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (printedPresheaves (Δ[0] : SSet.{u})).Quasicategory := inferInstance
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves (Δ[0] : SSet.{u}))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hAdjE : IsQuasicategoryLeftAdjoint e.hom e.inv := isQuasicategoryLeftAdjoint_of_iso e
  have hSq : AreHomotopic
      (smallToLargeSheaves.{u} spaces.{u} ≫ (largeSheavesIsoOfIso e).hom)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map e.inv ≫
        smallToLargeSheaves.{u} (printedPresheaves (Δ[0] : SSet.{u}))) := by
    apply areHomotopic_of_comp_largeSheaves_ι
    rw [Category.assoc, Category.assoc, smallToLargeSheaves_ι]
    dsimp only [largeSheavesIsoOfIso]
    rw [Subcomplex.lift_ι, ← Category.assoc, smallToLargeSheaves_ι]
    exact hAdjE.areHomotopic_printedYonedaEmbedding
  intro K _ q hq
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (largeSheavesIsoOfIso e).hom) _).1
  refine (congrArg IsColimitDiagram
    (Category.assoc q (smallToLargeSheaves.{u} spaces.{u}) (largeSheavesIsoOfIso e).hom)).mpr ?_
  apply (isColimitDiagram_iff_of_areHomotopic (hSq.comp_left q)).2
  refine (congrArg IsColimitDiagram
    (Category.assoc q ((SSet.uliftFunctor.{u + 2, u + 1}).map e.inv)
      (smallToLargeSheaves.{u} (printedPresheaves (Δ[0] : SSet.{u}))))).mp ?_
  exact preservesSmallColimits_smallToLargeSheaves_presheaves (Δ[0] : SSet.{u}) _
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso ((SSet.uliftFunctor.{u + 2, u + 1}).map e.inv)) q).2 hq)

/-! ### Section 4: Precomposition on `largeSheaves` and `largeDirectImage` (HTT Remark 6.3.5.18) -/

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a `u`-small-colimit-preserving functor `φ : X ⟶ Y` via `U(φᵒᵖ)` preserves
`u`-small limits. -/
theorem preservesSmallLimits_ulift_op_of_preservesSmallColimits {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory] {φ : X ⟶ Y}
    (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ) :
    PreservesSmallLimits.{u}
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map φ)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let : (U.obj X.op).Quasicategory := (quasicategory_ulift_iff X.op).2 inferInstance
  let : (U.obj Y.op).Quasicategory := (quasicategory_ulift_iff Y.op).2 inferInstance
  let : (U.obj X.op).op.Quasicategory := quasicategory_op
  let : (U.obj Y.op).op.Quasicategory := quasicategory_op
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (U.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj X).Quasicategory := quasicategory_op
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj Y).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 1}).obj X).Quasicategory := ‹X.Quasicategory›
  let : ((𝟭 SSet.{u + 1}).obj Y).Quasicategory := ‹Y.Quasicategory›
  let : (U.obj ((SSet.opFunctor ⋙ SSet.opFunctor).obj X)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj ((SSet.opFunctor ⋙ SSet.opFunctor).obj Y)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj ((𝟭 SSet.{u + 1}).obj X)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj ((𝟭 SSet.{u + 1}).obj Y)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  rw [preservesSmallLimits_iff_op_preservesSmallColimits]
  intro K hK q hq
  let : FunctorToTypes.Small.{u + 1} K := @small_u_to_succ K hK
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let q' : simplicialRightCone K ⟶ U.obj X :=
    q ≫ U.map (SSet.opFunctorCompOpFunctorIso.app X).hom
  let q₀ := IndAmbient.descendCone.{u + 1, u + 2} (t ≫ q')
  have hLift : IndAmbient.liftCone.{u + 1, u + 2} q₀ = t ≫ q' := IndAmbient.liftCone_descendCone _
  have he := isCofinal_of_isIso e.hom
  have hq' : IsColimitDiagram q' :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (U.map (SSet.opFunctorCompOpFunctorIso.app X).hom)) q).2 hq
  have hq₀ : IsColimitDiagram q₀ :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} q₀).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff he q').1 hq')
  have hq₀φ : IsColimitDiagram (q₀ ≫ φ) := hφ q₀ hq₀
  have hLiftφ : IsColimitDiagram (IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ U.map φ) := by
    have hEq : IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ U.map φ =
        IndAmbient.liftCone.{u + 1, u + 2} (q₀ ≫ φ) := by
      unfold IndAmbient.liftCone
      rw [Category.assoc, U.map_comp]
    rw [hEq]
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 hq₀φ
  have hNat : SSet.opFunctor.map (U.map (SSet.opFunctor.map φ)) ≫
      U.map (SSet.opFunctorCompOpFunctorIso.app Y).hom =
      U.map (SSet.opFunctorCompOpFunctorIso.app X).hom ≫ U.map φ :=
    (U.map_comp _ _).symm.trans ((congrArg U.map
      (SSet.opFunctorCompOpFunctorIso.hom.naturality φ)).trans (U.map_comp _ _))
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (U.map (SSet.opFunctorCompOpFunctorIso.app Y).hom)) _).1
  apply (isColimitDiagram_restrict_iff he _).2
  have hEq2 : t ≫ (q ≫ SSet.opFunctor.map (U.map (SSet.opFunctor.map φ))) ≫
      U.map (SSet.opFunctorCompOpFunctorIso.app Y).hom =
      IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ U.map φ := by
    rw [Category.assoc, hNat, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ U.map φ) hLift.symm
  exact (congrArg IsColimitDiagram hEq2).mpr hLiftφ

/-- Precomposition along `U(φᵒᵖ)` maps `largeSheaves Y` into `largeSheaves X` whenever
`φ : X ⟶ Y` preserves `u`-small colimits. -/
theorem range_pre_le_largeSheaves {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : X ⟶ Y) (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ) :
    Subcomplex.range ((largeSheaves.{u} Y).ι ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map φ))).app spaces.{u + 1}) ≤
      largeSheaves.{u} X := by
  unfold largeSheaves
  apply range_le_fullSubcategory_of_vertices
  intro y
  obtain ⟨F, hF⟩ := (SSet.functionSpaceVertexEquiv _ _).surjective y.val
  have hPresF : PreservesSmallLimits.{u} F := by
    intro K _ q hq
    have hy := (mem_largeSheaves_obj_zero Y y.val).1 y.property q hq
    simpa only [presheafMap, ← hF, Equiv.symm_apply_apply] using hy
  change PreservesSmallLimits.{u} ((SSet.functionSpaceVertexEquiv _ _).symm
    (((pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map φ))).app
      spaces.{u + 1}).app (op ⦋0⦌) y.val))
  rw [← hF, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact preservesSmallLimits_comp
    (preservesSmallLimits_ulift_op_of_preservesSmallColimits.{u} hφ) hPresF

/-- Restriction of `pre(U(φᵒᵖ))` to `largeSheaves Y ⟶ largeSheaves X` for any
`u`-small-colimit-preserving functor `φ : X ⟶ Y`. -/
@[expose] def largeSheavesPrecomp {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : X ⟶ Y) (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ) :
    (largeSheaves.{u} Y : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
  Subcomplex.lift
    ((largeSheaves.{u} Y).ι ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map φ))).app spaces.{u + 1})
    (range_pre_le_largeSheaves φ hφ)

@[reassoc (attr := simp)]
theorem largeSheavesPrecomp_ι {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : X ⟶ Y) (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ) :
    largeSheavesPrecomp.{u} φ hφ ≫ (largeSheaves.{u} X).ι =
      (largeSheaves.{u} Y).ι ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map φ))).app spaces.{u + 1} :=
  Subcomplex.lift_ι _ _

theorem largeSheavesPrecomp_id (X : SSet.{u + 1}) [X.Quasicategory]
    (h : PresheafAmbient.PreservesSmallColimits.{u} (𝟙 X)) :
    largeSheavesPrecomp.{u} (𝟙 X) h = 𝟙 (largeSheaves.{u} X : SSet.{u + 2}) := by
  apply (cancel_mono (largeSheaves.{u} X).ι).1
  rw [largeSheavesPrecomp_ι, Category.id_comp, SSet.opFunctor.map_id,
    (SSet.uliftFunctor.{u + 2, u + 1}).map_id, pre_id_app, Category.comp_id]

theorem largeSheavesPrecomp_comp {X Y Z : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    [Z.Quasicategory] (φ : X ⟶ Y) (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ)
    (ψ : Y ⟶ Z) (hψ : PresheafAmbient.PreservesSmallColimits.{u} ψ)
    (hφψ : PresheafAmbient.PreservesSmallColimits.{u} (φ ≫ ψ)) :
    largeSheavesPrecomp.{u} (φ ≫ ψ) hφψ =
      largeSheavesPrecomp.{u} ψ hψ ≫ largeSheavesPrecomp.{u} φ hφ := by
  apply (cancel_mono (largeSheaves.{u} X).ι).1
  rw [largeSheavesPrecomp_ι, Category.assoc, largeSheavesPrecomp_ι, ← Category.assoc,
    largeSheavesPrecomp_ι, Category.assoc, ← pre_comp_app,
    ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, ← SSet.opFunctor.map_comp]

/-- `largeSheavesPrecomp φ hφ` unconditionally preserves ALL `(u + 1)`-small limits. -/
theorem preservesSmallLimits_largeSheavesPrecomp {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] (φ : X ⟶ Y) (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ) :
    PreservesSmallLimits.{u + 1} (largeSheavesPrecomp.{u} φ hφ) := by
  intro K _ q hq
  apply isLimitDiagram_largeSheaves_of_evaluation
  intro x
  have hEq : (q ≫ largeSheavesPrecomp.{u} φ hφ) ≫ (largeSheaves.{u} X).ι ≫
      evalAtVertex x spaces.{u + 1} =
      q ≫ (largeSheaves.{u} Y).ι ≫
        evalAtVertex (((SSet.uliftFunctor.{u + 2, u + 1}).map
          (SSet.opFunctor.map φ)).app (op ⦋0⦌) x) spaces.{u + 1} := by
    rw [Category.assoc, ← Category.assoc (largeSheavesPrecomp.{u} φ hφ), largeSheavesPrecomp_ι,
      Category.assoc, pre_comp_evalAtVertex]
  exact (congrArg IsLimitDiagram hEq).mpr ((isLimitDiagram_largeSheaves_iff q).1 hq _)

/-- `largeSheavesPrecomp φ hφ` is unconditionally left exact. -/
theorem isLeftExact_largeSheavesPrecomp {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] (φ : X ⟶ Y) (hφ : PresheafAmbient.PreservesSmallColimits.{u} φ) :
    IsLeftExact (largeSheavesPrecomp.{u} φ hφ) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_largeSheaves Y) _).2 fun K _ q hq ↦ ?_
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ inferInstance
  exact preservesSmallLimits_largeSheavesPrecomp.{u} φ hφ q hq

/-- The identity geometric morphism on an ∞-topos `X`. -/
@[expose] def idGeometricMorphism {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    GeometricMorphism.{u, v} X X where
  sourceTopos := hX
  targetTopos := hX
  pushforward := 𝟙 X
  inverseImage := 𝟙 X
  adjunction := by
    let : X.Quasicategory := hX.quasicategory
    exact isQuasicategoryLeftAdjoint_of_iso (Iso.refl X)
  leftExact := by
    let : X.Quasicategory := hX.quasicategory
    let : X.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map (𝟙 X)))

/-- **HTT Remark 6.3.5.18: induced direct image `f̂_* : Shv_{Ŝ}(Y) ⟶ Shv_{Ŝ}(X)`.**
For any geometric morphism `f : GeometricMorphism.{u, u + 1} Y X` (with inverse image
`f.inverseImage : X ⟶ Y` left adjoint to `f.pushforward : Y ⟶ X`), precomposition with
`U((f^*)ᵒᵖ)` defines a functor `largeDirectImage f : largeSheaves Y ⟶ largeSheaves X`. -/
@[expose] def largeDirectImage {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    (largeSheaves.{u} Y : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2}) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  exact largeSheavesPrecomp.{u} f.inverseImage (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq)

@[reassoc (attr := simp)]
theorem largeDirectImage_ι {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X) :
    largeDirectImage.{u} f ≫ (largeSheaves.{u} X).ι =
      (largeSheaves.{u} Y).ι ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (SSet.opFunctor.map f.inverseImage))).app spaces.{u + 1} := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  dsimp only [largeDirectImage]
  exact Subcomplex.lift_ι _ _

/-- Strict functoriality of `largeDirectImage` on the identity geometric morphism. -/
theorem largeDirectImage_id {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    largeDirectImage.{u} (idGeometricMorphism hX) = 𝟙 (largeSheaves.{u} X : SSet.{u + 2}) := by
  let : X.Quasicategory := hX.quasicategory
  apply (cancel_mono (largeSheaves.{u} X).ι).1
  rw [largeDirectImage_ι, Category.id_comp]
  dsimp only [idGeometricMorphism]
  rw [SSet.opFunctor.map_id, (SSet.uliftFunctor.{u + 2, u + 1}).map_id, pre_id_app,
    Category.comp_id]

/-- Strict functoriality of `largeDirectImage` on composition of geometric morphisms. -/
theorem largeDirectImage_comp {X Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) (g : GeometricMorphism.{u, u + 1} Z Y) :
    largeDirectImage.{u} (g.comp f) =
      largeDirectImage.{u} g ≫ largeDirectImage.{u} f := by
  apply (cancel_mono (largeSheaves.{u} X).ι).1
  rw [largeDirectImage_ι, Category.assoc, largeDirectImage_ι, ← Category.assoc,
    largeDirectImage_ι, Category.assoc, ← pre_comp_app,
    ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, ← SSet.opFunctor.map_comp]
  rfl

/-- `largeDirectImage f` unconditionally preserves all `(u + 1)`-small limits. -/
theorem preservesSmallLimits_largeDirectImage {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    PreservesSmallLimits.{u + 1} (largeDirectImage.{u} f) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  intro K _ q hq
  exact preservesSmallLimits_largeSheavesPrecomp.{u} f.inverseImage
    (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq) q hq

/-- `largeDirectImage f` is unconditionally left exact. -/
theorem isLeftExact_largeDirectImage {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    IsLeftExact (largeDirectImage.{u} f) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  exact isLeftExact_largeSheavesPrecomp.{u} f.inverseImage
    (fun q hq ↦ f.adjunction.isColimitDiagram_comp q hq)

/-- Unconditional compatibility of `largeDirectImage f` with `smallToLargeSheaves` and
`f.pushforward`: `j_Y ≫ f̂_* ≃ U(f_*) ≫ j_X` (from HTT Remark 5.2.6.4). -/
theorem areHomotopic_largeDirectImage_smallToLargeSheaves {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) :
    let : X.Quasicategory := f.targetTopos.quasicategory
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    AreHomotopic
      (smallToLargeSheaves.{u} Y ≫ largeDirectImage.{u} f)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map f.pushforward ≫ smallToLargeSheaves.{u} X) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  apply areHomotopic_of_comp_largeSheaves_ι
  rw [Category.assoc, largeDirectImage_ι, ← Category.assoc, smallToLargeSheaves_ι,
    Category.assoc, smallToLargeSheaves_ι]
  exact f.adjunction.areHomotopic_printedYonedaEmbedding

/-! ### Section 5: Arbitrary ∞-topos presentation & Remark 6.3.5.17 assembly -/

/-- `SSet.uliftFunctor` preserves coCartesian edges (dual of `isCartesianEdge_ulift`). -/
private theorem isCocartesianEdge_ulift {X Y : SSet.{v}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{v}) ⟶ X)
    (he : IsCocartesianEdge p e) :
    IsCocartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{v, v + 1} m 0
  let B := uliftStdIso.{v, v + 1} ⦋m⦌
  let C := uliftStdIso.{v, v + 1} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m 0).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hInit : C.hom ≫ LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v + 1} n =
      L.map (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v} n) ≫ A.hom := by
    apply (cancel_mono (horn m 0).ι).1
    rw [Category.assoc, Category.assoc, uliftHornIso_ι, ← Functor.map_comp_assoc,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
      LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
    rfl
  have hd : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← hInit, Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨k⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ L.map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

/-- `SSet.uliftFunctor` preserves quasicategory adjunctions. -/
theorem isQuasicategoryLeftAdjoint_uliftFunctor_map {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint F G) :
    IsQuasicategoryLeftAdjoint ((SSet.uliftFunctor.{v + 1, v}).map F)
      ((SSet.uliftFunctor.{v + 1, v}).map G) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨M, hMF, hMG⟩ := adj
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor; infer_instance
  let pL : L.obj M.total ⟶ (Δ[1] : SSet.{v + 1}) :=
    L.map M.projection ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom
  have hpL_cart : IsCartesianFibration pL :=
    isCartesianFibration_comp_iso (L.map M.projection) (uliftStdIso.{v, v + 1} ⦋1⦌)
      (isCartesianFibration_ulift M.projection M.cartesian)
  have hpL_cocart : IsCartesianFibration (SSet.opFunctor.map pL) := by
    change IsCartesianFibration
      (SSet.opFunctor.map (L.map M.projection ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom))
    rw [SSet.opFunctor.map_comp]
    exact isCartesianFibration_comp_iso _ (SSet.opFunctor.mapIso (uliftStdIso.{v, v + 1} ⦋1⦌))
      (isCartesianFibration_ulift (SSet.opFunctor.map M.projection) M.cocartesian)
  let fiberIso (i : Fin 2) : L.obj (correspondenceFiber M.projection i) ≅
      correspondenceFiber pL i := by
    have pb := (IsPullback.of_hasPullback M.projection
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{v}) ⟶ Δ[1])).map L
    have pb' : IsPullback (L.map (pullback.fst M.projection _))
        (L.map (pullback.snd M.projection _) ≫ (uliftStdIso.{v, v + 1} ⦋0⦌).hom)
        pL (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{v + 1}) ⟶ Δ[1]) :=
      pb.of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋0⦌) (uliftStdIso.{v, v + 1} ⦋1⦌)
        (by simp) (by simp) (by simp [pL]) (by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl)
    exact pb'.isoPullback
  let M_L : QuasicategoryAdjunction (L.obj C) (L.obj D) :=
    { total := L.obj M.total
      projection := pL
      source := L.map M.source ≫ (fiberIso 0).hom
      target := L.map M.target ≫ (fiberIso 1).hom
      sourceEquivalence := SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence)
        (SSet.categoricalEquivalences.of_isIso _)
      targetEquivalence := SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.targetEquivalence)
        (SSet.categoricalEquivalences.of_isIso _)
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := hpL_cart
      cocartesian := hpL_cocart }
  have hSrcInc : M_L.sourceInclusion = L.map M.sourceInclusion := by
    change (L.map M.source ≫ (fiberIso 0).hom) ≫ pullback.fst pL _ = _
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← L.map_comp]
  have hTgtInc : M_L.targetInclusion = L.map M.targetInclusion := by
    change (L.map M.target ≫ (fiberIso 1).hom) ≫ pullback.fst pL _ = _
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← L.map_comp]
  refine ⟨M_L, ?_, ?_⟩
  · obtain ⟨cyl, hcocart⟩ := hMF
    refine ⟨⟨(uliftIntervalProdIso C).hom ≫ L.map cyl.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (uliftIntervalProdIso C).hom ≫ L.map cyl.hom ≫ L.map M.projection ≫
        (uliftStdIso.{v, v + 1} ⦋1⦌).hom = snd _ _
      rw [← L.map_comp_assoc, cyl.over, uliftIntervalProdIso_snd]
    · have hAt0 : ι₀ ≫ cyl.hom = M.sourceInclusion := cyl.atSource
      change (ι₀ ≫ (uliftIntervalProdIso C).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₀, ← L.map_comp, hAt0, hSrcInc]
    · have hAt1 : ι₁ ≫ cyl.hom = F ≫ M.targetInclusion := cyl.atTarget
      change (ι₁ ≫ (uliftIntervalProdIso C).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₁, ← L.map_comp, hAt1, L.map_comp, hTgtInc]
    · obtain ⟨x₀, rfl⟩ := ULift.up_surjective x
      have hEdge : IntervalCorrespondence.intervalEdge (ULift.up.{v + 1} x₀) ≫
          (uliftIntervalProdIso C).hom =
          (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge x₀) :=
        uliftIntervalProdIso_intervalEdge C x₀
      rw [← Category.assoc, hEdge, Category.assoc, ← L.map_comp]
      exact (isCocartesianEdge_comp_iso_iff (L.map M.projection) (uliftStdIso.{v, v + 1} ⦋1⦌) _).2
        (isCocartesianEdge_ulift M.projection _ (hcocart x₀))
  · obtain ⟨cyl, hcart⟩ := hMG
    refine ⟨⟨(uliftIntervalProdIso D).hom ≫ L.map cyl.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · change (uliftIntervalProdIso D).hom ≫ L.map cyl.hom ≫ L.map M.projection ≫
        (uliftStdIso.{v, v + 1} ⦋1⦌).hom = snd _ _
      rw [← L.map_comp_assoc, cyl.over, uliftIntervalProdIso_snd]
    · have hAt0 : ι₀ ≫ cyl.hom = G ≫ M.sourceInclusion := cyl.atSource
      change (ι₀ ≫ (uliftIntervalProdIso D).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₀, ← L.map_comp, hAt0, L.map_comp, hSrcInc]
    · have hAt1 : ι₁ ≫ cyl.hom = M.targetInclusion := cyl.atTarget
      change (ι₁ ≫ (uliftIntervalProdIso D).hom) ≫ L.map cyl.hom = _
      rw [uliftIntervalProdIso_ι₁, ← L.map_comp, hAt1, hTgtInc]
    · obtain ⟨y₀, rfl⟩ := ULift.up_surjective y
      have hEdge : IntervalCorrespondence.intervalEdge (ULift.up.{v + 1} y₀) ≫
          (uliftIntervalProdIso D).hom =
          (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge y₀) :=
        uliftIntervalProdIso_intervalEdge D y₀
      rw [← Category.assoc, hEdge, Category.assoc, ← L.map_comp]
      exact isCartesianEdge_comp (L.map M.projection) (uliftStdIso.{v, v + 1} ⦋1⦌).hom _
        (isCartesianEdge_ulift M.projection _ (hcart y₀)) (isCartesianEdge_of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
/-- `SSet.uliftFunctor` preserves `SimplicialMap.IsFullyFaithful`. -/
theorem isFullyFaithful_uliftFunctor_map {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {R : C ⟶ D} (hR : SimplicialMap.IsFullyFaithful R) :
    SimplicialMap.IsFullyFaithful ((SSet.uliftFunctor.{v + 1, v}).map R) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let P := essentialImageProperty R
  let S := essentialImageSubcategory R
  let : (S : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hFac : L.map R = L.map (toEssentialImage R) ≫ L.map S.ι := by
    rw [← L.map_comp, toEssentialImage_ι]
  rw [hFac]
  have h1 : SimplicialMap.IsFullyFaithful (L.map (toEssentialImage R)) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences_toEssentialImage hR)))).1
  let P' : ObjectProperty (L.obj D).HomotopyCategory :=
    fun x ↦ P (SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv x).down)
  let S' := fullSubcategory (L.obj D) P'
  have hObj (d : SimplexCategoryᵒᵖ) (x : D.obj d) :
      x ∈ S.obj d ↔ ULift.up.{v + 1} x ∈ S'.obj d := by
    dsimp only [S, S', essentialImageSubcategory]
    rw [mem_fullSubcategory_obj P, mem_fullSubcategory_obj P']
    rfl
  let eSub : L.obj (S : SSet.{v}) ≅ (S' : SSet.{v + 1}) :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨ULift.up x.down.val, (hObj d _).1 x.down.property⟩
        invFun := fun x ↦ ULift.up ⟨x.val.down, (hObj d _).2 x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
  have heSub : eSub.hom ≫ S'.ι = L.map S.ι := rfl
  rw [← heSub]
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have h2 : SimplicialMap.IsFullyFaithful eSub.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eSub.hom)).1
  exact isFullyFaithful_comp h1
    (isFullyFaithful_comp h2 (isFullyFaithful_fullSubcategory_ι P'))

/-- The restriction functor `largeSheaves X ⟶ printedPresheaves (L(C))` induced by a
presentation `L₀ ⊣ R₀` of `X` as a localization of `printedPresheaves C`. -/
@[expose] def largeSheavesPresentationRes {C : SSet.{u}} {X : SSet.{u + 1}}
    [X.Quasicategory] {L₀ : printedPresheaves C ⟶ X} {R₀ : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L₀ R₀) :
    (largeSheaves.{u} X : SSet.{u + 2}) ⟶
      printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C) :=
  largeSheavesPrecomp.{u} L₀ (fun q hq ↦ hAdj.isColimitDiagram_comp q hq) ≫
    presheafLargeSheavesRestriction.{u} C

/-- **Unconditional full faithfulness of `largeSheavesPresentationRes hAdj`.**
For any localization `L₀ : printedPresheaves C ⟶ X` (`L₀ ⊣ R₀` with `R₀` fully faithful),
restriction along `U((j_C ≫ L₀)ᵒᵖ)` embeds `largeSheaves X` fully faithfully into
`printedPresheaves (L(C))`. -/
theorem largeSheavesPresentationRes_isFullyFaithful {C : SSet.{u}} {X : SSet.{u + 1}}
    [X.Quasicategory] {L₀ : printedPresheaves C ⟶ X} {R₀ : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L₀ R₀) (hR : SimplicialMap.IsFullyFaithful R₀) :
    SimplicialMap.IsFullyFaithful (largeSheavesPresentationRes.{u} hAdj) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let P := printedPresheaves C
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (spaces.{u + 1}).op.Quasicategory := quasicategory_op
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves P).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves X).op.Quasicategory := quasicategory_op
  let : (printedPresheaves P).op.Quasicategory := quasicategory_op
  let : ((ihom (U.obj X)).obj (spaces.{u + 1}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj P)).obj (spaces.{u + 1}).op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hLocU : IsLocalizationFunctor (U.map L₀) :=
    ⟨U.map R₀, isQuasicategoryLeftAdjoint_uliftFunctor_map hAdj,
      isFullyFaithful_uliftFunctor_map hR⟩
  have hPreFF : SimplicialMap.IsFullyFaithful ((pre (U.map L₀)).app (spaces.{u + 1}).op) :=
    hLocU.precomposition_isFullyFaithful (spaces.{u + 1}).op
  let jP : (U.obj P.op).op ≅ U.obj P := U.mapIso (SSet.opFunctorCompOpFunctorIso.app P)
  let jX : (U.obj X.op).op ≅ U.obj X := U.mapIso (SSet.opFunctorCompOpFunctorIso.app X)
  let eX : (printedPresheaves X).op ≅ (ihom (U.obj X)).obj (spaces.{u + 1}).op :=
    (functorSimplicialSetOpIso (U.obj X.op) spaces.{u + 1} :
      ((ihom (U.obj X.op)).obj spaces.{u + 1}).op ≅
        (ihom (U.obj X.op).op).obj (spaces.{u + 1}).op) ≪≫
      preIso jX.symm (spaces.{u + 1}).op
  let eP : (printedPresheaves P).op ≅ (ihom (U.obj P)).obj (spaces.{u + 1}).op :=
    (functorSimplicialSetOpIso (U.obj P.op) spaces.{u + 1} :
      ((ihom (U.obj P.op)).obj spaces.{u + 1}).op ≅
        (ihom (U.obj P.op).op).obj (spaces.{u + 1}).op) ≪≫
      preIso jP.symm (spaces.{u + 1}).op
  have hjNat : SSet.opFunctor.map (U.map (SSet.opFunctor.map L₀)) ≫ jX.hom =
      jP.hom ≫ U.map L₀ :=
    (U.map_comp _ _).symm.trans ((congrArg U.map
      (SSet.opFunctorCompOpFunctorIso.hom.naturality L₀)).trans (U.map_comp _ _))
  have hSq : SSet.opFunctor.map ((pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1}) ≫
      eP.hom = eX.hom ≫ (pre (U.map L₀)).app (spaces.{u + 1}).op :=
    pre_op_comp_functorSimplicialSetOpIso_comp_pre
      (U.map (SSet.opFunctor.map L₀)) jP jX (U.map L₀) hjNat
  have hOpFF : SimplicialMap.IsFullyFaithful
      (SSet.opFunctor.map ((pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1})) := by
    apply isFullyFaithful_of_comp_isFullyFaithful
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.hom)).1
    rw [hSq]
    exact isFullyFaithful_comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eX.hom)).1 hPreFF
  have hPreSpacesFF : SimplicialMap.IsFullyFaithful
      ((pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1}) := by
    have hOpOp := SimplicialMap.isFullyFaithful_op hOpFF
    have hnat : SSet.opFunctor.map (SSet.opFunctor.map
          ((pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1})) ≫
          (SSet.opFunctorCompOpFunctorIso.app (printedPresheaves P)).hom =
        (SSet.opFunctorCompOpFunctorIso.app (printedPresheaves X)).hom ≫
          (pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1} :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality
        ((pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1})
    have h1 : SimplicialMap.IsFullyFaithful
        ((SSet.opFunctorCompOpFunctorIso.app (printedPresheaves X)).hom ≫
          (pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1}) := by
      rw [← hnat]
      exact isFullyFaithful_comp hOpOp
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1
    have h2 : (pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1} =
        (SSet.opFunctorCompOpFunctorIso.app (printedPresheaves X)).inv ≫
          ((SSet.opFunctorCompOpFunctorIso.app (printedPresheaves X)).hom ≫
            (pre (U.map (SSet.opFunctor.map L₀))).app spaces.{u + 1}) := by
      rw [Iso.inv_hom_id_assoc]
    rw [h2]
    exact isFullyFaithful_comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1 h1
  have hSubFF : SimplicialMap.IsFullyFaithful
      (largeSheavesPrecomp.{u} L₀ (fun q hq ↦ hAdj.isColimitDiagram_comp q hq)) :=
    isFullyFaithful_restrict_fullSubcategories hPreSpacesFF (largeSheavesPrecomp_ι _ _)
  exact isFullyFaithful_comp hSubFF
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences_presheafLargeSheavesRestriction C))).1

set_option backward.isDefEq.respectTransparency false in
/-- Unconditional compatibility of `smallToLargeSheaves X` with `largeSheavesPresentationRes`
and `presheavesValueLift`: `j_X ≫ R̂ ≃ U(R₀) ≫ presheavesValueLift`. -/
theorem areHomotopic_smallToLargeSheaves_presentationRes {C : SSet.{u}} [C.Quasicategory]
    {X : SSet.{u + 1}} [X.Quasicategory]
    {L₀ : printedPresheaves C ⟶ X} {R₀ : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L₀ R₀) :
    AreHomotopic
      (smallToLargeSheaves.{u} X ≫ largeSheavesPresentationRes.{u} hAdj)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map R₀ ≫
        presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C)) := by
  let : (printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves (printedPresheaves C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h1 : AreHomotopic
      (smallToLargeSheaves.{u} X ≫
        largeSheavesPrecomp.{u} L₀ (fun q hq ↦ hAdj.isColimitDiagram_comp q hq))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map R₀ ≫
        smallToLargeSheaves.{u} (printedPresheaves C)) := by
    apply areHomotopic_of_comp_largeSheaves_ι
    rw [Category.assoc, largeSheavesPrecomp_ι, ← Category.assoc, smallToLargeSheaves_ι,
      Category.assoc, smallToLargeSheaves_ι]
    exact hAdj.areHomotopic_printedYonedaEmbedding
  dsimp only [largeSheavesPresentationRes]
  rw [← Category.assoc]
  exact (h1.comp_right (presheafLargeSheavesRestriction.{u} C)).trans
    ((areHomotopic_smallToLargeSheaves_presheafRestriction C).comp_left _)

/-- **HTT Remark 6.3.5.17(a) assembly modulo accessible localization (HTT Proposition 5.5.4.15).**
If `largeSheavesPresentationRes hAdj : largeSheaves X ⟶ printedPresheaves (L(C))` admits an
accessible left adjoint `L̂` whose inverted arrows are pullback-stable, then `L̂` is left exact
(by HTT Proposition 6.2.1.1) and `largeSheaves X` is an ∞-topos in universe `u + 1`. -/
theorem isInfinityTopos_largeSheaves_of_accessibleLocalization {C : SSet.{u}} [C.Quasicategory]
    {X : SSet.{u + 1}} [X.Quasicategory]
    {L₀ : printedPresheaves C ⟶ X} {R₀ : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L₀ R₀) (hR : SimplicialMap.IsFullyFaithful R₀)
    (LHat : printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C) ⟶
      (largeSheaves.{u} X : SSet.{u + 2}))
    (hLHat : IsQuasicategoryLeftAdjoint LHat (largeSheavesPresentationRes.{u} hAdj))
    (hPB : IsPullbackStableArrowClass (invertedArrows LHat))
    {τ : Cardinal.{u + 1}} (hτ : τ.IsRegular)
    (hCont : ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K], IsKappaFiltered K τ →
      ∀ c : simplicialRightCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2}),
        IsColimitDiagram c → IsColimitDiagram (c ≫ largeSheavesPresentationRes.{u} hAdj)) :
    IsLeftExact LHat ∧ IsInfinityTopos.{u + 1, u + 2} (largeSheaves.{u} X : SSet.{u + 2}) := by
  let D := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : D.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFF : SimplicialMap.IsFullyFaithful (largeSheavesPresentationRes.{u} hAdj) :=
    largeSheavesPresentationRes_isFullyFaithful hAdj hR
  have hFinite : ∀ (A : SSet.{u + 2}) [A.Finite] (p : A ⟶ printedPresheaves D),
      ∃ c, IsInfinityLimit p c := by
    intro A _ p
    let : FunctorToTypes.Small.{u + 1} A := fun d ↦ inferInstance
    obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves p).1
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  have hLeftExact : IsLeftExact LHat :=
    (isLeftExact_iff_isPullbackStable_invertedArrows LHat hFinite ⟨_, hLHat, hFF⟩).2 hPB
  refine ⟨hLeftExact, ?_⟩
  let e : PresheafAmbient.presheaves.{u + 1, u + 2} D ≅ printedPresheaves D :=
    uliftFunctorSelfIso.{u + 2} (printedPresheaves D)
  exact isInfinityTopos_of_presheafEquivalence (categoricalEquivalences.of_isIso e.hom)
    hLHat hFF hLeftExact hτ hCont

/-- **HTT Remark 6.3.5.17(b) assembly from a reflection `LHat ⊣ largeSheavesPresentationRes hAdj`
with a commuting square.**
Given a left adjoint `LHat` to `largeSheavesPresentationRes hAdj` together with the hypothesis
`hSq` that `presheavesValueLift ≫ LHat ≃ U(L₀) ≫ smallToLargeSheaves X` commutes up to homotopy,
`smallToLargeSheaves X` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_smallToLargeSheaves_of_leftAdjoint {C : SSet.{u}} [C.Quasicategory]
    {X : SSet.{u + 1}} [X.Quasicategory]
    {L₀ : printedPresheaves C ⟶ X} {R₀ : X ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L₀ R₀) (hR : SimplicialMap.IsFullyFaithful R₀)
    (LHat : printedPresheaves ((SSet.uliftFunctor.{u + 1, u}).obj C) ⟶
      (largeSheaves.{u} X : SSet.{u + 2}))
    (hLHat : IsQuasicategoryLeftAdjoint LHat (largeSheavesPresentationRes.{u} hAdj))
    (hSq : AreHomotopic
      (presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C) ≫ LHat)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map L₀ ≫ smallToLargeSheaves.{u} X)) :
    PresheafAmbient.PreservesSmallColimits.{u} (smallToLargeSheaves.{u} X) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let P := printedPresheaves C
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hAdjU : IsQuasicategoryLeftAdjoint (U.map L₀) (U.map R₀) :=
    isQuasicategoryLeftAdjoint_uliftFunctor_map hAdj
  have hRU : SimplicialMap.IsFullyFaithful (U.map R₀) :=
    isFullyFaithful_uliftFunctor_map hR
  have hCounit : AreHomotopic (U.map R₀ ≫ U.map L₀) (𝟙 (U.obj X)) :=
    hAdjU.areHomotopic_counit hRU
  have hCompPres : PresheafAmbient.PreservesSmallColimits.{u}
      (U.map L₀ ≫ smallToLargeSheaves.{u} X) := by
    intro K _ c hc
    apply (isColimitDiagram_iff_of_areHomotopic (hSq.comp_left c)).1
    exact (congrArg IsColimitDiagram (Category.assoc c _ LHat)).mp
      (hLHat.isColimitDiagram_comp _
        (preservesSmallColimits_presheavesValueLift ((SSet.uliftFunctor.{u + 1, u}).obj C) c hc))
  intro K hK q hq
  let : FunctorToTypes.Small.{u + 1} K := @small_u_to_succ K hK
  -- Build a `u`-small colimit cone `c` in `U(P(C))` with base `q|_K ≫ U(R₀)`.
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let d₀ : J ⟶ P := ff.preimage (e.hom ≫ simplicialRightConeDiagram.app K ≫ q ≫ U.map R₀)
  obtain ⟨c₀, hc₀, hc₀Col⟩ := (exists_limitAndColimitDiagrams_presheaves d₀).2
  let c : simplicialRightCone K ⟶ U.obj P :=
    simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u + 1, u + 2} c₀
  have hcBase : simplicialRightConeDiagram.app K ≫ c =
      simplicialRightConeDiagram.app K ≫ q ≫ U.map R₀ := by
    have h1 : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{u + 1, u + 2} c₀ =
        e.hom ≫ simplicialRightConeDiagram.app K ≫ q ≫ U.map R₀ :=
      (IndAmbient.liftCone_diagram.{u + 1, u + 2} c₀).trans
        ((congrArg U.map hc₀).trans (ff.map_preimage _))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ IndAmbient.liftCone.{u + 1, u + 2} c₀)
        (simplicialRightConeDiagram.naturality e.inv).symm).trans
          ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h1).trans (e.inv_hom_id_assoc _))))
  have hcCol : IsColimitDiagram c :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c₀).2 hc₀Col)
  have hcL : IsColimitDiagram (c ≫ U.map L₀) := hAdjU.isColimitDiagram_comp c hcCol
  have hqRL : IsColimitDiagram (q ≫ U.map R₀ ≫ U.map L₀) := by
    exact (isColimitDiagram_iff_of_areHomotopic (hCounit.comp_left q)).2
      ((congrArg IsColimitDiagram (Category.comp_id q)).mpr hq)
  have hBaseEq : simplicialRightConeDiagram.app K ≫ (c ≫ U.map L₀) =
      simplicialRightConeDiagram.app K ≫ (q ≫ U.map R₀ ≫ U.map L₀) := by
    rw [← Category.assoc, hcBase, Category.assoc, Category.assoc]
  have hRLImg : IsColimitDiagram ((q ≫ U.map R₀ ≫ U.map L₀) ≫ smallToLargeSheaves.{u} X) :=
    isColimitDiagram_comp_of_base_eq (smallToLargeSheaves.{u} X) hBaseEq.symm hqRL hcL
      ((congrArg IsColimitDiagram (Category.assoc c (U.map L₀) (smallToLargeSheaves.{u} X))).mpr
        (hCompPres c hcCol))
  have hHomFinal : AreHomotopic
      ((q ≫ U.map R₀ ≫ U.map L₀) ≫ smallToLargeSheaves.{u} X)
      (q ≫ smallToLargeSheaves.{u} X) := by
    have h := (hCounit.comp_left q).comp_right (smallToLargeSheaves.{u} X)
    rwa [Category.comp_id] at h
  exact (isColimitDiagram_iff_of_areHomotopic hHomFinal).1 hRLImg

/-! ### Section 6: HTT Remark 6.3.5.18 — Left Adjoint `f̂^*` & Induced Geometric Morphisms -/

/-- **Unconditional Remark 6.3.5.18 for essential geometric morphisms (`f_! ⊣ f^*`).**
Whenever `f.inverseImage : X ⟶ Y` admits a left adjoint `f_shriek : Y ⟶ X` (for example,
every étale geometric morphism `X_{/U} ⟶ X`, every equivalence, and every adjunction between
presheaf ∞-topoi), precomposition with `U(f_shriekᵒᵖ)` defines an explicit functor
`largeSheaves X ⟶ largeSheaves Y`. -/
@[expose] def largeInverseImageOfLeftAdjoint {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {f_shriek : Y ⟶ X}
    (hShriek : IsQuasicategoryLeftAdjoint f_shriek f.inverseImage) :
    (largeSheaves.{u} X : SSet.{u + 2}) ⟶ (largeSheaves.{u} Y : SSet.{u + 2}) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  exact largeSheavesPrecomp.{u} f_shriek (fun q hq ↦ hShriek.isColimitDiagram_comp q hq)

@[reassoc (attr := simp)]
theorem largeInverseImageOfLeftAdjoint_ι {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {f_shriek : Y ⟶ X}
    (hShriek : IsQuasicategoryLeftAdjoint f_shriek f.inverseImage) :
    largeInverseImageOfLeftAdjoint.{u} f hShriek ≫ (largeSheaves.{u} Y).ι =
      (largeSheaves.{u} X).ι ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (SSet.opFunctor.map f_shriek))).app spaces.{u + 1} := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  dsimp only [largeInverseImageOfLeftAdjoint]
  exact Subcomplex.lift_ι _ _

/-- Precomposition on `printedPresheaves` preserves all small colimits. -/
theorem preservesSmallColimits_pre_printedPresheaves {A B : SSet.{u}}
    (g : A ⟶ B) :
    PresheafUniversalProperty.PreservesSmallColimits
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app spaces.{u}) := by
  intro K hK q hq
  let : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) := hK
  apply (isColimitDiagram_functorSimplicialSet_iff _ fun a ↦ by
    obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_spaces
      ((simplicialRightConeDiagram.app K ≫ _) ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hcol⟩).2
  intro a
  have hEq : (q ≫ (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app spaces.{u}) ≫
      evalAtVertex a spaces.{u} =
      q ≫ evalAtVertex (((SSet.uliftFunctor.{u + 1, u}).map
        (SSet.opFunctor.map g)).app (op ⦋0⦌) a) spaces.{u} := by
    rw [Category.assoc, pre_comp_evalAtVertex]
  exact (congrArg IsColimitDiagram hEq).mpr ((isColimitDiagram_functorSpaces_iff q).1 hq _)

/-- **Unconditional adjunction `f̂^* ⊣ f̂_*` when `f_! ⊣ f^*`.**
Proved in two steps via HTT Proposition 5.2.6.3 (`isQuasicategoryLeftAdjoint_presheafPushforward`)
and restriction to full subcategories (`IsQuasicategoryLeftAdjoint.restrict_fullSubcategories`). -/
theorem isQuasicategoryLeftAdjoint_largeInverseImageOfLeftAdjoint {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {f_shriek : Y ⟶ X}
    (hShriek : IsQuasicategoryLeftAdjoint f_shriek f.inverseImage) :
    IsQuasicategoryLeftAdjoint
      (largeInverseImageOfLeftAdjoint.{u} f hShriek) (largeDirectImage.{u} f) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  let : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hAdjPre : IsQuasicategoryLeftAdjoint
      ((pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map f_shriek))).app spaces.{u + 1})
      ((pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map f.inverseImage))).app spaces.{u + 1}) :=
    isQuasicategoryLeftAdjoint_presheafPushforward f.inverseImage
      (preservesSmallColimits_pre_printedPresheaves f_shriek)
      hShriek.areHomotopic_printedYonedaEmbedding
  exact hAdjPre.restrict_fullSubcategories
    (largeInverseImageOfLeftAdjoint_ι f hShriek) (largeDirectImage_ι f)

/-- `largeInverseImageOfLeftAdjoint f hShriek` is unconditionally left exact (in fact preserves
all `(u + 1)`-small limits). -/
theorem isLeftExact_largeInverseImageOfLeftAdjoint {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {f_shriek : Y ⟶ X}
    (hShriek : IsQuasicategoryLeftAdjoint f_shriek f.inverseImage) :
    IsLeftExact (largeInverseImageOfLeftAdjoint.{u} f hShriek) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  exact isLeftExact_largeSheavesPrecomp.{u} f_shriek
    (fun q hq ↦ hShriek.isColimitDiagram_comp q hq)

/-- **Unconditional Yoneda square of HTT Remark 6.3.5.18 when `f_! ⊣ f^*`**:
`smallToLargeSheaves X ≫ f̂^* ≃ U(f^*) ≫ smallToLargeSheaves Y`. -/
theorem areHomotopic_smallToLargeSheaves_largeInverseImageOfLeftAdjoint {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {f_shriek : Y ⟶ X}
    (hShriek : IsQuasicategoryLeftAdjoint f_shriek f.inverseImage) :
    let : X.Quasicategory := f.targetTopos.quasicategory
    let : Y.Quasicategory := f.sourceTopos.quasicategory
    AreHomotopic
      (smallToLargeSheaves.{u} X ≫ largeInverseImageOfLeftAdjoint.{u} f hShriek)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ smallToLargeSheaves.{u} Y) := by
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  apply areHomotopic_of_comp_largeSheaves_ι
  rw [Category.assoc, largeInverseImageOfLeftAdjoint_ι, ← Category.assoc, smallToLargeSheaves_ι,
    Category.assoc, smallToLargeSheaves_ι]
  exact hShriek.areHomotopic_printedYonedaEmbedding

/-- **Induced geometric morphism in universe `u + 1`** for any essential geometric morphism
`f : GeometricMorphism Y X` (`f_! ⊣ f^*`) whose `largeSheaves` are `(u + 1)`-∞-topoi. -/
@[expose] def largeGeometricMorphismOfLeftAdjoint {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X) {f_shriek : Y ⟶ X}
    (hShriek : IsQuasicategoryLeftAdjoint f_shriek f.inverseImage)
    (hX : IsInfinityTopos.{u + 1, u + 2} (largeSheaves.{u} X : SSet.{u + 2}))
    (hY : IsInfinityTopos.{u + 1, u + 2} (largeSheaves.{u} Y : SSet.{u + 2})) :
    GeometricMorphism.{u + 1, u + 2}
      (largeSheaves.{u} Y : SSet.{u + 2}) (largeSheaves.{u} X : SSet.{u + 2}) where
  sourceTopos := hY
  targetTopos := hX
  pushforward := largeDirectImage.{u} f
  inverseImage := largeInverseImageOfLeftAdjoint.{u} f hShriek
  adjunction := isQuasicategoryLeftAdjoint_largeInverseImageOfLeftAdjoint f hShriek
  leftExact := isLeftExact_largeInverseImageOfLeftAdjoint f hShriek

/-- Precomposition on presheaves preserves all finite limits (is left exact). -/
theorem isLeftExact_pre_printedPresheaves {A B : SSet.{u}} (g : A ⟶ B) :
    IsLeftExact
      ((pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app spaces.{u}) := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFinB : AdmitsFiniteColimits (printedPresheaves B).op := by
    refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
    let : FunctorToTypes.Small.{u} K := fun d ↦ inferInstance
    obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves p).1
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩, ?_⟩
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hFinB _).2 fun K _ q hq ↦ ?_
  apply isLimitDiagram_functor_of_pointwise
  intro a
  have hEq : (q ≫ (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app spaces.{u}) ≫
      evalAtVertex a spaces.{u} =
      q ≫ evalAtVertex (((SSet.uliftFunctor.{u + 1, u}).map
        (SSet.opFunctor.map g)).app (op ⦋0⦌) a) spaces.{u} := by
    rw [Category.assoc, pre_comp_evalAtVertex]
  exact (congrArg IsLimitDiagram hEq).mpr ((isLimitDiagram_functor_iff q fun x ↦ by
    let : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 1}).obj K) := fun d ↦
      show Small.{u} (K.obj d) from inferInstance
    obtain ⟨c, hc, -, hlim⟩ := exists_limitDiagram_spaces
      ((simplicialLeftConeDiagram.app K ≫ q) ≫ evalAtVertex x spaces.{u})
    exact ⟨c, hc, hlim⟩).1 hq _)

/-- **Concrete presheaf geometric morphism from an adjunction `h ⊣ g` between small
quasicategories `C, D : SSet.{u}`.**
Here `inverseImage = pre(L(hᵒᵖ)) : P(C) ⟶ P(D)` and `pushforward = pre(L(gᵒᵖ)) : P(D) ⟶ P(C)`. -/
@[expose] def presheafGeometricMorphismOfAdjunction {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {h : D ⟶ C} {g : C ⟶ D}
    (hAdj : IsQuasicategoryLeftAdjoint h g) :
    GeometricMorphism.{u, u + 1} (printedPresheaves D) (printedPresheaves C) where
  sourceTopos := isInfinityTopos_of_iso_presheaves (Iso.refl _)
  targetTopos := isInfinityTopos_of_iso_presheaves (Iso.refl _)
  pushforward := (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map g))).app spaces.{u}
  inverseImage := (pre ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map h))).app spaces.{u}
  adjunction :=
    isQuasicategoryLeftAdjoint_presheafPushforward g
      (preservesSmallColimits_pre_printedPresheaves h)
      hAdj.areHomotopic_printedYonedaEmbedding
  leftExact := isLeftExact_pre_printedPresheaves h

/-- **100% unconditional Remark 6.3.5.18 geometric morphism for any adjunction `h ⊣ g` between
small quasicategories!**
Because `inverseImage = pre(L(hᵒᵖ))` itself admits a left adjoint `P(h)` (by HTT 5.2.6.3),
`largeDirectImage (presheafGeometricMorphismOfAdjunction hAdj)` admits an explicit left-exact
left adjoint fitting into the commutative Yoneda square, producing a genuine
`GeometricMorphism.{u + 1, u + 2} (largeSheaves (printedPresheaves D)) (largeSheaves (printedPresheaves C))`. -/
theorem exists_largeGeometricMorphism_of_adjunction {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {h : D ⟶ C} {g : C ⟶ D}
    (hAdj : IsQuasicategoryLeftAdjoint h g) :
    ∃ F : GeometricMorphism.{u + 1, u + 2}
        (largeSheaves.{u} (printedPresheaves D) : SSet.{u + 2})
        (largeSheaves.{u} (printedPresheaves C) : SSet.{u + 2}),
      F.pushforward = largeDirectImage.{u} (presheafGeometricMorphismOfAdjunction hAdj) ∧
      AreHomotopic
        (smallToLargeSheaves.{u} (printedPresheaves C) ≫ F.inverseImage)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (presheafGeometricMorphismOfAdjunction hAdj).inverseImage ≫
            smallToLargeSheaves.{u} (printedPresheaves D)) := by
  obtain ⟨Ph, hPhAdj, -, -⟩ := exists_presheafRestriction_leftAdjoint h
  let f := presheafGeometricMorphismOfAdjunction hAdj
  exact ⟨largeGeometricMorphismOfLeftAdjoint f hPhAdj
      (isInfinityTopos_largeSheaves_presheaves C)
      (isInfinityTopos_largeSheaves_presheaves D),
    rfl,
    areHomotopic_smallToLargeSheaves_largeInverseImageOfLeftAdjoint f hPhAdj⟩

end

end HigherToposTheory.LargeUniverseToposSheaves
