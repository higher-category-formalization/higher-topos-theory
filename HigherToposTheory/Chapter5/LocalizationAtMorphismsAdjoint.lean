module

public import HigherToposTheory.Chapter5.LocalizationAtMorphisms

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# When inverting morphisms gives a localization functor

Let `f : C ⟶ D` be a functor of ∞-categories which is obtained by inverting a collection `S` of
morphisms of `C`, in the sense of `IsLocalizationAt S f`.
[HTT Warning 5.2.7.3, printed p. 365](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383)
(April 9, 2017) says that `f` need not be a localization in the sense of Definition 5.2.7.2, i.e.
need not have a fully faithful right adjoint, but that it is one in many cases. This file shows that
the only condition is the existence of a right adjoint, which is then automatically fully faithful.

* `IsLocalizationAt.isLocalizationFunctor_iff_exists_rightAdjoint`: if `f` is obtained by inverting
  `S`, then `f` is a localization functor if and only if it has a right adjoint.
* `IsLocalizationAt.isFullyFaithful_rightAdjoint`: every right adjoint of such an `f` is fully
  faithful.
* `IsLocalizationAt.isLocalizationFunctor_of_isLocalizationAt`: the property of being a
  localization functor depends only on `S`. It suffices to find one localization functor which is
  obtained by inverting `S`. For a presentable ∞-category `C` and a strongly saturated class `S` of
  small generation there is one by Proposition 5.5.4.15, see
  `Chapter5/SmallSetLocalizationUniversalProperty.lean`.
* `IsQuasicategoryLeftAdjoint.isFullyFaithful_right_of_precomposition` is the general statement. It
  only uses the functor `h Fun(D, D) ⟶ h Fun(C, D)` given by precomposition with `f`: it has to be
  full and to reflect isomorphisms.
* `IsQuasicategoryLeftAdjoint.isFullyFaithful_right_iff_precomposition` and
  `isLocalizationFunctor_iff_exists_rightAdjoint_and_precomposition`: a left adjoint `f` is a
  localization functor if and only if precomposition with `f` is fully faithful on `Fun(D, D)`.

The converse direction, that a localization functor is obtained by inverting the morphisms which it
sends to equivalences, is `IsLocalizationFunctor.isLocalizationAt`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality
  homotopyPostcomp homEdge_homotopyPostcomp exists_counit areHomotopic_of_homotopy
  exists_homotopy_comp)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom quasicategory_op)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Natural transformations after precomposition -/

private theorem homMk_eq_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌} {e₁ e₂ : Edge a b}
    {e₁' e₂' : Edge a' b'} (h₁ : e₁.edge = e₁'.edge) (h₂ : e₂.edge = e₂'.edge)
    (h : homMk e₁ = homMk e₂) : homMk e₁' = homMk e₂' := by
  obtain rfl : a = a' := e₁.src_eq.symm.trans ((congrArg (X.δ 1) h₁).trans e₁'.src_eq)
  obtain rfl : b = b' := e₁.tgt_eq.symm.trans ((congrArg (X.δ 0) h₁).trans e₁'.tgt_eq)
  rwa [← Edge.ext h₁, ← Edge.ext h₂]

/-- A natural transformation as an edge of the functor quasicategory. -/
private def functorEdge {K Y : SSet.{u}} {F G : K ⟶ Y} (H : SSet.Homotopy F G) :
    Edge (X := (ihom K).obj Y) ((functorSimplicialSetVertexEquiv K Y).symm F)
      ((functorSimplicialSetVertexEquiv K Y).symm G) :=
  (functorSimplicialSetEdgeEquiv F G).symm H

/-- Evaluating the edge of a natural transformation at a vertex gives its component. -/
private theorem edge_map_evalAtVertex {K Y : SSet.{u}} {F G : K ⟶ Y} (H : SSet.Homotopy F G)
    (x : K _⦋0⦌) : ((functorEdge H).map (evalAtVertex x Y)).edge =
      (homEdge H x).edge := by
  apply SSet.yonedaEquiv.symm.injective
  refine Eq.trans ?_ (homEdge_yoneda H x).symm
  refine (SSet.yonedaEquiv_symm_comp (functorEdge H).edge (evalAtVertex x Y)).symm.trans
    ((comp_evalAtVertex x _).trans (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·) ?_))
  exact Equiv.apply_symm_apply (functorSimplicialSetSimplexEquiv K Y ⦋1⦌) H.h

set_option backward.isDefEq.respectTransparency false in
private theorem pre_comp_evalAtVertex {A B Y : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (pre f).app Y ≫ evalAtVertex a Y = evalAtVertex (f.app (op ⦋0⦌) a) Y := by
  have h : uncurry ((pre f).app Y) = (f ▷ (ihom B).obj Y) ≫ (ihom.ev B).app Y := by
    rw [← Category.id_comp ((pre f).app Y), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (f.app (op ⦋0⦌) a) Y),
    comp_evalAtVertex]
  simp only [uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.lift_fst, SSet.const_comp]
  · simp

section Precomposition

variable {A B Y : SSet.{u}} [Y.Quasicategory] (f : A ⟶ B) {F G : B ⟶ Y}

omit [Y.Quasicategory] in
private theorem pre_vertex (F : B ⟶ Y) :
    ((pre f).app Y).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv B Y).symm F) =
      (functorSimplicialSetVertexEquiv A Y).symm (f ≫ F) := by
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact functionSpaceVertexEquiv_pre f F

omit [Y.Quasicategory] in
/-- The component at `a` of the restriction of `θ` along `f` is the component of `θ` at `f(a)`. -/
private theorem edge_map_pre_evalAtVertex (θ : SSet.Homotopy F G) (a : A _⦋0⦌) :
    (((functorEdge θ).map ((pre f).app Y)).map (evalAtVertex a Y)).edge =
      (homEdge θ (f.app (op ⦋0⦌) a)).edge := by
  refine Eq.trans ?_ (edge_map_evalAtVertex θ (f.app (op ⦋0⦌) a))
  exact ConcreteCategory.congr_hom (congr_app (pre_comp_evalAtVertex (Y := Y) f a) (op ⦋1⦌))
    (functorEdge θ).edge

/-- If precomposition with `f` is full on homotopy categories, then every natural transformation
between restrictions along `f` agrees, at every object, with the restriction of a natural
transformation. -/
private theorem exists_homotopy_of_full_precomposition
    (hf : (mapHomotopyCategory ((pre f).app Y)).Full) (H : SSet.Homotopy (f ≫ F) (f ≫ G)) :
    ∃ θ : SSet.Homotopy F G, ∀ a : A _⦋0⦌,
      (homMk (homEdge θ (f.app (op ⦋0⦌) a)) : HomotopyCategory.mk ((f ≫ F).app (op ⦋0⦌) a) ⟶
        HomotopyCategory.mk ((f ≫ G).app (op ⦋0⦌) a)) = homMk (homEdge H a) := by
  let : ((ihom B).obj Y).Quasicategory := functorSimplicialSet_quasicategory B Y
  let e := functorEdge H
  let e' : Edge (((pre f).app Y).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv B Y).symm F))
      (((pre f).app Y).app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv B Y).symm G)) :=
    Edge.mk e.edge (e.src_eq.trans (pre_vertex f F).symm) (e.tgt_eq.trans (pre_vertex f G).symm)
  obtain ⟨t, ht⟩ := hf.map_surjective
    (X := HomotopyCategory.mk ((functorSimplicialSetVertexEquiv B Y).symm F))
    (Y := HomotopyCategory.mk ((functorSimplicialSetVertexEquiv B Y).symm G)) (homMk e')
  obtain ⟨s, rfl⟩ := exists_edge_of_homotopyCategory_hom t
  obtain ⟨θ, rfl⟩ : ∃ θ : SSet.Homotopy F G, functorEdge θ = s :=
    (functorSimplicialSetEdgeEquiv F G).symm.surjective s
  refine ⟨θ, fun a ↦ ?_⟩
  exact homMk_eq_of_edge_eq (edge_map_pre_evalAtVertex f θ a) (edge_map_evalAtVertex H a)
    (congrArg (mapHomotopyCategory (evalAtVertex a Y)).map ht)

/-- If precomposition with `f` reflects isomorphisms on homotopy categories, then a natural
transformation is invertible as soon as its components at the objects `f(a)` are. -/
private theorem isIso_homEdge_of_precomposition
    [(mapHomotopyCategory ((pre f).app Y)).ReflectsIsomorphisms] (θ : SSet.Homotopy F G)
    (h : ∀ a : A _⦋0⦌, IsIso (homMk (homEdge θ (f.app (op ⦋0⦌) a)))) (b : B _⦋0⦌) :
    IsIso (homMk (homEdge θ b)) := by
  let e := functorEdge θ
  have h₁ : IsIso ((mapHomotopyCategory ((pre f).app Y)).map (homMk e)) :=
    (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun a ↦
      isIso_homMk_of_edge_eq _ _ (edge_map_pre_evalAtVertex f θ a).symm (h a)
  have h₂ : IsIso (homMk e) := isIso_of_reflects_iso _ (mapHomotopyCategory ((pre f).app Y))
  exact isIso_homMk_of_edge_eq (e.map (evalAtVertex b Y)) _ (edge_map_evalAtVertex θ b)
    ((mapHomotopyCategory (evalAtVertex b Y)).map_isIso (homMk e))

end Precomposition

/-! ### Right adjoints -/

private theorem isFullyFaithful_of_iso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

private theorem isFullyFaithful_of_op {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful (opFunctor.map f)) :
    SimplicialMap.IsFullyFaithful f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have h := ((isFullyFaithful_of_iso (opFunctorCompOpFunctorIso.inv.app X)).comp
    (SimplicialMap.isFullyFaithful_op hf)).comp
      (isFullyFaithful_of_iso (opFunctorCompOpFunctorIso.hom.app Y))
  have hn : f ≫ opFunctorCompOpFunctorIso.inv.app Y = opFunctorCompOpFunctorIso.inv.app X ≫
      opFunctor.map (opFunctor.map f) := opFunctorCompOpFunctorIso.inv.naturality f
  rw [← hn, Category.assoc, Iso.inv_hom_id_app] at h
  exact h

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

/-- **Homotopies of the counit.** A right adjoint `g` of `f` is fully faithful if and only if
`g ≫ f` is homotopic to the identity. The homotopy is arbitrary: it need not be the counit. -/
theorem IsQuasicategoryLeftAdjoint.isFullyFaithful_right_iff_areHomotopic_id
    (h : IsQuasicategoryLeftAdjoint f g) :
    SimplicialMap.IsFullyFaithful g ↔ AreHomotopic (g ≫ f) (𝟙 D) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  refine ⟨h.areHomotopic_counit, fun h' ↦ isFullyFaithful_of_op
    (h.op.isFullyFaithful_iff_areHomotopic_id.2 ?_)⟩
  have h₁ := h'.op
  rwa [opFunctor.map_comp, opFunctor.map_id] at h₁

/-- Let `e : w ⟶ d` and `t : d ⟶ w` be morphisms such that `t ≫ e` is invertible and `e ≫ t` is
the identity. Then `e` is an isomorphism. -/
private theorem isIso_of_comp_eq_id {A : Type*} [Category* A] {w d : A} {e : w ⟶ d} {t : d ⟶ w}
    (h : e ≫ t = 𝟙 _) (h' : IsIso (t ≫ e)) : IsIso e := by
  have : IsSplitMono e := IsSplitMono.mk' ⟨t, h⟩
  have : IsSplitEpi e := IsSplitEpi.mk' ⟨inv (t ≫ e) ≫ t, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  exact isIso_of_mono_of_isSplitEpi e

/-- Let `a` be a morphism with the first triangle identity `F(a) ≫ q = 𝟙`, where `q` and `e` are
components of a counit. If `F(-) ≫ e` is injective, then `F` sends the second triangle composite
`a ≫ G(e)` to the identity. -/
private theorem map_comp_map_eq_id {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {G : B ⥤ A} {d : B} {e : F.obj (G.obj d) ⟶ d}
    {q : F.obj (G.obj (F.obj (G.obj d))) ⟶ F.obj (G.obj d)}
    {a : G.obj d ⟶ G.obj (F.obj (G.obj d))} (ha : F.map a ≫ q = 𝟙 _)
    (hn : F.map (G.map e) ≫ e = q ≫ e)
    (he : Function.Injective fun φ : G.obj d ⟶ G.obj d ↦ F.map φ ≫ e) :
    F.map a ≫ F.map (G.map e) = 𝟙 _ := by
  rw [← F.map_comp, ← F.map_id]
  congr 1
  apply he
  dsimp only
  rw [F.map_comp, Category.assoc, hn, ← Category.assoc, ha, F.map_id]

/-- **Fully faithful right adjoints and precomposition.** Let `f : C ⟶ D` have a right adjoint `g`.
Suppose that precomposition with `f`, as a functor from `h Fun(D, D)` to `h Fun(C, D)`, is full and
reflects isomorphisms. Then `g` is fully faithful.

By fullness, the transformation `f(η)` from `f` to `f ≫ g ≫ f` comes from a transformation `θ` from
the identity of `D` to `g ≫ f`. Let `ε` be the counit. The components of `θ ≫ ε` at the objects
`f(c)` are identities, so `θ ≫ ε` is invertible. By naturality, `ε ≫ θ` is `f` applied to the
second triangle composite, hence the identity. So `ε` is invertible. -/
theorem IsQuasicategoryLeftAdjoint.isFullyFaithful_right_of_precomposition
    (h : IsQuasicategoryLeftAdjoint f g) [(mapHomotopyCategory ((pre f).app D)).Full]
    [(mapHomotopyCategory ((pre f).app D)).ReflectsIsomorphisms] :
    SimplicialMap.IsFullyFaithful g := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  obtain ⟨ε, h₁, hε⟩ := exists_counit η hη
  obtain ⟨θ, hθ⟩ := exists_homotopy_of_full_precomposition f inferInstance (F := 𝟙 D) (G := g ≫ f)
    (homotopyPostcomp f η)
  have hθ' (c : C _⦋0⦌) : homMk (homEdge θ (f.app (Opposite.op ⦋0⦌) c)) =
      homMk ((homEdge η c).map f) :=
    (hθ c).trans (congrArg homMk (homEdge_homotopyPostcomp f η c))
  obtain ⟨κ, hκ⟩ := exists_homotopy_comp θ ε
  have hκ' (d : D _⦋0⦌) : IsIso (homMk (homEdge κ d)) := by
    refine isIso_homEdge_of_precomposition f κ (fun c ↦ ?_) d
    rw [← hκ, hθ']
    exact (h₁ c).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  refine h.isFullyFaithful_right_iff_areHomotopic_id.2 (areHomotopic_of_homotopy ε fun d ↦ ?_)
  let x := g.app (Opposite.op ⦋0⦌) d
  refine isIso_of_comp_eq_id (t := homMk (homEdge θ d)) ?_ ((hκ d).symm ▸ hκ' d)
  refine (homEdge_naturality θ (homEdge ε d)).trans ((congrArg (· ≫ _) (hθ' x)).trans ?_)
  exact map_comp_map_eq_id (F := mapHomotopyCategory f) (G := mapHomotopyCategory g)
    (d := HomotopyCategory.mk d) (a := homMk (homEdge η x)) (h₁ x)
    (homEdge_naturality ε (homEdge ε d)) (hε x d).1

/-- Let `f : C ⟶ D` have a right adjoint `g`. Then `g` is fully faithful if and only if
precomposition with `f` is a fully faithful functor from `Fun(D, D)` to `Fun(C, D)`. -/
theorem IsQuasicategoryLeftAdjoint.isFullyFaithful_right_iff_precomposition
    (h : IsQuasicategoryLeftAdjoint f g) :
    SimplicialMap.IsFullyFaithful g ↔ SimplicialMap.IsFullyFaithful ((pre f).app D) := by
  refine ⟨fun hg ↦ IsLocalizationFunctor.precomposition_isFullyFaithful ⟨g, h, hg⟩ D,
    fun hf ↦ ?_⟩
  obtain ⟨ff⟩ := hf.ordinary
  let := ff.full
  let := ff.faithful
  exact h.isFullyFaithful_right_of_precomposition

/-- **Localization functors among left adjoints.** A functor `f : C ⟶ D` is a localization functor
if and only if it has a right adjoint and precomposition with `f` is a fully faithful functor from
`Fun(D, D)` to `Fun(C, D)`. -/
theorem isLocalizationFunctor_iff_exists_rightAdjoint_and_precomposition :
    IsLocalizationFunctor f ↔ (∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g) ∧
      SimplicialMap.IsFullyFaithful ((pre f).app D) :=
  ⟨fun hf ↦ ⟨hf.imp fun _ h ↦ h.1, hf.precomposition_isFullyFaithful D⟩,
    fun ⟨⟨g, h⟩, hf⟩ ↦ ⟨g, h, h.isFullyFaithful_right_iff_precomposition.2 hf⟩⟩

/-! ### Inverting morphisms -/

section Inverting

variable {S : ∀ ⦃x y : C _⦋0⦌⦄, C.Edge x y → Prop}

/-- Let `f` be obtained by inverting a collection of morphisms. Then every right adjoint of `f` is
fully faithful. -/
theorem IsLocalizationAt.isFullyFaithful_rightAdjoint (hf : IsLocalizationAt S f)
    (h : IsQuasicategoryLeftAdjoint f g) : SimplicialMap.IsFullyFaithful g :=
  h.isFullyFaithful_right_iff_precomposition.2 (hf.2 D).1

/-- **HTT Warning 5.2.7.3, the converse.** Let `f : C ⟶ D` be obtained by inverting a collection of
morphisms. Then `f` is a localization in the sense of Definition 5.2.7.2 if and only if it has a
right adjoint. -/
theorem IsLocalizationAt.isLocalizationFunctor_iff_exists_rightAdjoint
    (hf : IsLocalizationAt S f) :
    IsLocalizationFunctor f ↔ ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g :=
  ⟨fun h ↦ h.imp fun _ h ↦ h.1, fun ⟨g, h⟩ ↦ ⟨g, h, hf.isFullyFaithful_rightAdjoint h⟩⟩

private theorem areHomotopic_of_iso {A E : SSet.{u}} [E.Quasicategory] {a b : A ⟶ E}
    (e : HomotopyCategory.mk (functionSpaceVertexEquiv A E a) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv A E b)) : AreHomotopic a b :=
  (areHomotopic_iff_functionSpaceIsoClass_eq a b).2 (Quotient.sound ⟨e⟩)

omit [C.Quasicategory] in
/-- A functor which inverts `S` factors through the localization at `S`, up to homotopy. -/
private theorem exists_factorization {D E : SSet.{u}} [E.Quasicategory] {f : C ⟶ D}
    (hf : IsLocalizationAt S f) {p : C ⟶ E} (hp : InvertsMorphisms S p) :
    ∃ k : D ⟶ E, AreHomotopic (f ≫ k) p := by
  obtain ⟨G, ⟨e⟩⟩ := ((hf.2 E).2 p).2 hp
  induction G using HomotopyCategory.rec with | mk G => ?_
  obtain ⟨k, rfl⟩ := (functionSpaceVertexEquiv D E).surjective G
  refine ⟨k, areHomotopic_of_iso (eqToIso ?_ ≪≫ e)⟩
  exact congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre f k).symm

omit [C.Quasicategory] in
/-- Functors on the localization at `S` which are homotopic after restriction are homotopic. -/
private theorem areHomotopic_of_precomposition {D E : SSet.{u}} [E.Quasicategory] {f : C ⟶ D}
    (hf : IsLocalizationAt S f) {a b : D ⟶ E} (h : AreHomotopic (f ≫ a) (f ≫ b)) :
    AreHomotopic a b := by
  obtain ⟨ff⟩ := (hf.2 E).1.ordinary
  obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hv (k : D ⟶ E) := congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre f k)
  exact areHomotopic_of_iso (ff.preimageIso (eqToIso (hv a) ≪≫ e ≪≫ eqToIso (hv b).symm))

omit [C.Quasicategory] in
/-- **Uniqueness.** Two functors `f : C ⟶ D` and `f' : C ⟶ D'` obtained by inverting the same
collection of morphisms differ by an equivalence of ∞-categories, up to homotopy. -/
theorem IsLocalizationAt.exists_comparison {D' : SSet.{u}} [D'.Quasicategory] {f' : C ⟶ D'}
    (hf : IsLocalizationAt S f) (hf' : IsLocalizationAt S f') :
    ∃ (k : D ⟶ D') (k' : D' ⟶ D), AreHomotopic (f ≫ k) f' ∧ AreHomotopic (f' ≫ k') f ∧
      AreHomotopic (k ≫ k') (𝟙 D) ∧ AreHomotopic (k' ≫ k) (𝟙 D') := by
  obtain ⟨k, hk⟩ := exists_factorization hf hf'.1
  obtain ⟨k', hk'⟩ := exists_factorization hf' hf.1
  refine ⟨k, k', hk, hk', areHomotopic_of_precomposition hf ?_,
    areHomotopic_of_precomposition hf' ?_⟩
  · rw [← Category.assoc, Category.comp_id]
    exact (hk.comp_right k').trans hk'
  · rw [← Category.assoc, Category.comp_id]
    exact (hk'.comp_right k).trans hk

/-- Whether the functor obtained by inverting `S` is a localization in the sense of
Definition 5.2.7.2 depends only on `S`: if this holds for one such functor `f'`, then it holds for
every other one. -/
theorem IsLocalizationAt.isLocalizationFunctor_of_isLocalizationAt {D' : SSet.{u}}
    [D'.Quasicategory] {f' : C ⟶ D'} (hf : IsLocalizationAt S f) (hf' : IsLocalizationAt S f')
    (h : IsLocalizationFunctor f') : IsLocalizationFunctor f := by
  obtain ⟨g', h', -⟩ := h
  obtain ⟨k, k', -, hk', h₁, h₂⟩ := hf.exists_comparison hf'
  exact hf.isLocalizationFunctor_iff_exists_rightAdjoint.2 ⟨k ≫ g',
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ h'
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁)).of_areHomotopic_left hk'⟩

end Inverting

end

end HigherToposTheory
