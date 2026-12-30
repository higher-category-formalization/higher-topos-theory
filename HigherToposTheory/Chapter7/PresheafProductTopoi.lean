module

public import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
public import HigherToposTheory.Chapter6.GeometricMorphismDuality
public import HigherToposTheory.Chapter6.PresheafLeftExactness
public import HigherToposTheory.Chapter6.AdjunctionUniverseLift
public import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
public import HigherToposTheory.Chapter5.PresheafRestrictionYoneda
public import HigherToposTheory.Chapter7.ProductLeftExactInverse
public import HigherToposTheory.Chapter7.ProductFiniteLimits
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.PresheafToposCotensors
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter6.FunctorFamilies
public import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import all HigherToposTheory.Chapter6.GeometricMorphismCategories
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Presheaves on a product as a product of ∞-topoi (HTT Lemma 7.3.3.5)

[HTT Lemma 7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783) (April 9, 2017,
printed p. 765). Let `C` and `D` be small ∞-categories which admit finite limits, with final
objects `1_C` and `1_D`, and let `𝒳` be an ∞-topos. The projections
`p_* : P(C × D) ⟶ P(C × {1_D}) = P(C)` and `q_* : P(C × D) ⟶ P({1_C} × D) = P(D)` induce a
categorical equivalence `Fun_*(𝒳, P(C × D)) ⟶ Fun_*(𝒳, P(C)) × Fun_*(𝒳, P(D))`.

* `isGeometricPushforward_presheafRestriction_productSliceLeft` and `..._Right`: `p_*` and `q_*`
  are geometric morphisms. Their inverse images are the left Kan extensions along the slices,
  which are left exact (`isLeftExact_presheafExtension`).
* `presheafProductPostcomposition`: the comparison functor, `f_* ↦ (p_* ∘ f_*, q_* ∘ f_*)`
  (`presheafProductPostcomposition_vertex`).
* `categoricalEquivalences_presheafProductPostcomposition`: **HTT Lemma 7.3.3.5**.
* `hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafProductPostcomposition`: the
  statement on mapping spaces, i.e. `P(C × D)` is a product of `P(C)` and `P(D)` in `RTop`.

The proof follows the printed one. By the adjoint duality `Fun^*(M, 𝒳) ≃ Fun_*(𝒳, M)ᵒᵖ`
(HTT Proposition 5.2.6.2 and Remark 6.3.1.11), in the composition-compatible form
`areHomotopic_geometricPostcomposition_algebraicPrecomposition`, the statement is equivalent to
precomposition `Fun^*(P(C × D), 𝒳) ⟶ Fun^*(P(C), 𝒳) × Fun^*(P(D), 𝒳)` being an equivalence
(`categoricalEquivalences_lift_geometricPostcomposition_iff`). By HTT Proposition 6.2.3.20
(`presheafYonedaRestriction`) this is the comparison `[C × D, 𝒳] ⟶ [C, 𝒳] × [D, 𝒳]` of the
printed proof, which is an equivalence by `categoricalEquivalences_productLeftExactRestriction`
(`categoricalEquivalences_lift_algebraicPrecomposition`).

**Erratum.** The printed proof deduces the last equivalence from HTT Proposition 4.3.2.15 along
`K = (C₀ × D) ∪ (C × D₀)`, which is not a full subcategory of `C × D`, so the cited statement
does not apply as printed (Hub issue #3732). The core used here avoids this by an explicit inverse
`(f, g) ↦ ((c, d) ↦ g(d) × f(c))`; the statement of the lemma is unchanged.

The closing sentence of the printed lemma, that `P(C × D)` is a product of `P(C)` and `P(D)` in
`RTop`, is the same equivalence on mapping spaces, the largest Kan complexes of `Fun_*`:
`hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafProductPostcomposition`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresheafProductTopoi

noncomputable section

open PresheafAmbient


/-! ### Evaluating postcomposition and precomposition at a vertex -/

section Evaluation

set_option backward.isDefEq.respectTransparency false

open AdjointFunctorCategories (vert_decode δ₀)

/-- The functor named by a vertex `v` of `Fun(X, M)` is evaluation at `v`. -/
theorem lift_const_ev {X M : SSet.{u}} (v : (functorSimplicialSet X M) _⦋0⦌) :
    lift (𝟙 X) (SSet.const v) ≫ (ihom.ev X).app M = functorSimplicialSetVertexEquiv X M v := by
  have hv : SSet.yonedaEquiv.symm v = (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  conv_rhs => rw [← Equiv.apply_symm_apply SSet.yonedaEquiv v, vert_decode, uncurry_eq, hv]
  rw [← Category.assoc]
  congr 1

theorem lift_const_ev' {T X M : SSet.{u}} (a : T ⟶ X) (v : (functorSimplicialSet X M) _⦋0⦌) :
    lift a (SSet.const v) ≫ (ihom.ev X).app M = a ≫ functorSimplicialSetVertexEquiv X M v := by
  rw [← lift_const_ev, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
    SSet.comp_const]

/-- Internal composition with a fixed first factor is restriction. -/
theorem lift_const_internalComp {S X M Y : SSet.{u}} (v : (functorSimplicialSet X M) _⦋0⦌)
    (f : S ⟶ functorSimplicialSet M Y) :
    lift (SSet.const v) f ≫ internalComp X M Y =
      f ≫ (pre (functorSimplicialSetVertexEquiv X M v)).app Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, internalComp, uncurry_curry, uncurry_natural_left, uncurry_pre,
    ← Category.assoc, ← Category.assoc]
  congr 1

/-- Internal composition with a fixed second factor is postcomposition. -/
theorem lift_internalComp_const {S X M Y : SSet.{u}} (f : S ⟶ functorSimplicialSet Y M)
    (w : (functorSimplicialSet M X) _⦋0⦌) :
    lift f (SSet.const w) ≫ internalComp Y M X =
      f ≫ (ihom Y).map (functorSimplicialSetVertexEquiv M X w) := by
  apply uncurry_injective
  rw [uncurry_natural_left, internalComp, uncurry_curry, uncurry_natural_right, uncurry_eq,
    ← Category.assoc]
  rw [← lift_const_ev']
  congr 1

/-- Evaluating `algebraicPrecomposition` at a vertex `k` is restriction along `eL(k)`. -/
@[reassoc]
theorem algebraicPrecomposition_evalAtVertex {K X M : SSet.{u}}
    (eL : K ⟶ (algebraicMorphisms X M : SSet.{u})) (Y : SSet.{u}) (k : K _⦋0⦌) :
    algebraicPrecomposition eL Y ≫ evalAtVertex k _ ≫ (algebraicMorphisms X Y).ι =
      (algebraicMorphisms M Y).ι ≫
        (pre (algebraicVertexFunctor (eL.app (op ⦋0⦌) k))).app Y := by
  rw [← ihom_map_comp_evalAtVertex, ← Category.assoc, comp_evalAtVertex]
  have h : algebraicPrecomposition eL Y ≫ (ihom K).map (algebraicMorphisms X Y).ι =
      curry (lift (fst K _ ≫ eL ≫ (algebraicMorphisms X M).ι)
        (snd K _ ≫ (algebraicMorphisms M Y).ι) ≫ internalComp X M Y) := by
    unfold algebraicPrecomposition
    rw [← curry_natural_right, Subcomplex.lift_ι]
  rw [h, uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
    Category.id_comp, ← Category.assoc, SSet.const_comp, SSet.const_comp,
    lift_const_internalComp]
  rfl

/-- Evaluating `geometricPostcomposition` at a vertex `k` is postcomposition with `e(k)`. -/
theorem geometricPostcomposition_evalAtVertex {K M X : SSet.{u}}
    (e : K ⟶ (geometricMorphisms M X : SSet.{u})) (Y : SSet.{u}) (k : K _⦋0⦌) :
    geometricPostcomposition e Y ≫ evalAtVertex k _ ≫ (geometricMorphisms Y X).ι =
      (geometricMorphisms Y M).ι ≫
        (ihom Y).map (geometricVertexFunctor (e.app (op ⦋0⦌) k)) := by
  rw [← ihom_map_comp_evalAtVertex, ← Category.assoc, comp_evalAtVertex]
  have h : geometricPostcomposition e Y ≫ (ihom K).map (geometricMorphisms Y X).ι =
      curry (lift (snd K _ ≫ (geometricMorphisms Y M).ι)
        (fst K _ ≫ e ≫ (geometricMorphisms M X).ι) ≫ internalComp Y M X) := by
    unfold geometricPostcomposition
    rw [← curry_natural_right, Subcomplex.lift_ι]
  rw [h, uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
    Category.id_comp, ← Category.assoc, SSet.const_comp, SSet.const_comp,
    lift_internalComp_const]
  rfl

end Evaluation


/-! ### Two targets at once -/

section TwoTargets

set_option backward.isDefEq.respectTransparency false

open AdjointFunctorCategories

/-- **Two-target duality.** For two paired families `eᵢ : Kᵢ ⟶ Fun_*(M, Xᵢ)` and
`eLᵢ : Kᵢᵒᵖ ⟶ Fun^*(Xᵢ, M)` witnessed by `pᵢ : Kᵢᵒᵖ ⟶ Paired Xᵢ M`, the joint postcomposition
`Fun_*(Y, M) ⟶ Fun(K₁, Fun_*(Y, X₁)) × Fun(K₂, Fun_*(Y, X₂))` is a categorical equivalence if and
only if the joint precomposition
`Fun^*(M, Y) ⟶ Fun(K₁ᵒᵖ, Fun^*(X₁, Y)) × Fun(K₂ᵒᵖ, Fun^*(X₂, Y))` is one. -/
theorem categoricalEquivalences_lift_geometricPostcomposition_iff
    {K₁ K₂ X₁ X₂ M Y : SSet.{u}} [X₁.Quasicategory] [X₂.Quasicategory] [M.Quasicategory]
    [Y.Quasicategory]
    (e₁ : K₁ ⟶ (geometricMorphisms M X₁ : SSet.{u}))
    (eL₁ : K₁.op ⟶ (algebraicMorphisms X₁ M : SSet.{u}))
    (p₁ : K₁.op ⟶ Paired X₁ M)
    (hpL₁ : p₁ ≫ leftEndpoint X₁ M = eL₁ ≫ algebraicToFunLeft X₁ M)
    (hpR₁ : p₁ ≫ rightEndpoint X₁ M = SSet.opFunctor.map (e₁ ≫ geometricToFunRight M X₁))
    (e₂ : K₂ ⟶ (geometricMorphisms M X₂ : SSet.{u}))
    (eL₂ : K₂.op ⟶ (algebraicMorphisms X₂ M : SSet.{u}))
    (p₂ : K₂.op ⟶ Paired X₂ M)
    (hpL₂ : p₂ ≫ leftEndpoint X₂ M = eL₂ ≫ algebraicToFunLeft X₂ M)
    (hpR₂ : p₂ ≫ rightEndpoint X₂ M = SSet.opFunctor.map (e₂ ≫ geometricToFunRight M X₂)) :
    SSet.categoricalEquivalences
        (lift (geometricPostcomposition e₁ Y) (geometricPostcomposition e₂ Y)) ↔
      SSet.categoricalEquivalences
        (lift (algebraicPrecomposition eL₁ Y) (algebraicPrecomposition eL₂ Y)) := by
  let : (algebraicMorphisms X₁ Y : SSet.{u}).Quasicategory :=
    algebraicMorphisms_quasicategory X₁ Y
  let : (algebraicMorphisms X₂ Y : SSet.{u}).Quasicategory :=
    algebraicMorphisms_quasicategory X₂ Y
  let : (geometricMorphisms Y X₁ : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y X₁
  let : (geometricMorphisms Y X₂ : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y X₂
  let : (geometricMorphisms Y X₁ : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (geometricMorphisms Y X₂ : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let T₁ := functorSimplicialSet K₁.op (geometricMorphisms Y X₁ : SSet.{u}).op
  let T₂ := functorSimplicialSet K₂.op (geometricMorphisms Y X₂ : SSet.{u}).op
  let : T₁.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : T₂.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (T₁ ⊗ T₂).Quasicategory := SSet.quasicategory_of_innerFibration (snd T₁ T₂)
  let B₁ := (⊥ : (FunLeft M Y : SSet.{u}).Subcomplex)
  obtain ⟨sMY, hsMY, -⟩ := TwistedAttachment.relativeComparison B₁.ι
    (Subcomplex.isInitialBot.to (Paired M Y)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦMY, hΦMY, hEqΦMY, _⟩ := exists_algebraicToGeometricEquivalence_of_section sMY hsMY
  let B₂ := (⊥ : (FunLeft X₁ Y : SSet.{u}).Subcomplex)
  obtain ⟨s₁, hs₁, -⟩ := TwistedAttachment.relativeComparison B₂.ι
    (Subcomplex.isInitialBot.to (Paired X₁ Y)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨Φ₁, hΦ₁, hEqΦ₁, _⟩ := exists_algebraicToGeometricEquivalence_of_section s₁ hs₁
  let B₃ := (⊥ : (FunLeft X₂ Y : SSet.{u}).Subcomplex)
  obtain ⟨s₂, hs₂, -⟩ := TwistedAttachment.relativeComparison B₃.ι
    (Subcomplex.isInitialBot.to (Paired X₂ Y)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨Φ₂, hΦ₂, hEqΦ₂, _⟩ := exists_algebraicToGeometricEquivalence_of_section s₂ hs₂
  have h₁ := areHomotopic_geometricPostcomposition_algebraicPrecomposition e₁ eL₁ p₁ hpL₁ hpR₁
    sMY hsMY ΦMY hΦMY s₁ hs₁ Φ₁ hΦ₁
  have h₂ := areHomotopic_geometricPostcomposition_algebraicPrecomposition e₂ eL₂ p₂ hpL₂ hpR₂
    sMY hsMY ΦMY hΦMY s₂ hs₂ Φ₂ hΦ₂
  have hHom := AreHomotopic.lift h₁ h₂
  let i₁ := (functorSimplicialSetOpIso K₁ (geometricMorphisms Y X₁ : SSet.{u})).hom
  let i₂ := (functorSimplicialSetOpIso K₂ (geometricMorphisms Y X₂ : SSet.{u})).hom
  have hBot : lift (ΦMY ≫ SSet.opFunctor.map (geometricPostcomposition e₁ Y) ≫ i₁)
      (ΦMY ≫ SSet.opFunctor.map (geometricPostcomposition e₂ Y) ≫ i₂) =
      ΦMY ≫ SSet.opFunctor.map (lift (geometricPostcomposition e₁ Y)
        (geometricPostcomposition e₂ Y)) ≫ (opTensorIso _ _).hom ≫ (i₁ ⊗ₘ i₂) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, opTensorIso, ← Functor.map_comp_assoc,
        CartesianMonoidalCategory.lift_fst_assoc]
    · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd, opTensorIso, ← Functor.map_comp_assoc,
        CartesianMonoidalCategory.lift_snd_assoc]
  have hTop : lift (algebraicPrecomposition eL₁ Y ≫ (ihom K₁.op).map Φ₁)
      (algebraicPrecomposition eL₂ Y ≫ (ihom K₂.op).map Φ₂) =
      lift (algebraicPrecomposition eL₁ Y) (algebraicPrecomposition eL₂ Y) ≫
        ((ihom K₁.op).map Φ₁ ⊗ₘ (ihom K₂.op).map Φ₂) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hBot, hTop] at hHom
  have hΦ := (hEqΦ₁.ihom_map K₁.op).tensorHom (hEqΦ₂.ihom_map K₂.op)
  have hI : SSet.categoricalEquivalences ((opTensorIso _ _).hom ≫ (i₁ ⊗ₘ i₂)) :=
    SSet.categoricalEquivalences.of_isIso _
  rw [← SSet.categoricalEquivalences_op_iff]
  constructor
  · intro h
    have h' := (categoricalEquivalences_iff_of_areHomotopic hHom).1
      (SSet.categoricalEquivalences.comp_mem _ _ hEqΦMY
        (SSet.categoricalEquivalences.comp_mem _ _ h hI))
    exact SSet.categoricalEquivalences.of_postcomp _ _ hΦ h'
  · intro h
    have h' := (categoricalEquivalences_iff_of_areHomotopic hHom).2
      (SSet.categoricalEquivalences.comp_mem _ _ h hΦ)
    have h'' := SSet.categoricalEquivalences.of_precomp _ _ hEqΦMY h'
    exact SSet.categoricalEquivalences.of_postcomp _ _ hI h''

end TwoTargets

/-! ### Evaluation at the point -/

section Point

set_option backward.isDefEq.respectTransparency false

/-- The unique vertex of `Δ[0]`. -/
abbrev pointVertex : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

/-- The unique vertex of `Δ[0]ᵒᵖ`. -/
abbrev opPointVertex : (Δ[0] : SSet.{u}).op _⦋0⦌ := SSet.opObjEquiv.symm pointVertex

theorem hom_ext_stdSimplex_zero {T : SSet.{u}} (f g : T ⟶ (Δ[0] : SSet.{u})) : f = g :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

theorem hom_ext_stdSimplex_zero_op {T : SSet.{u}} (f g : T ⟶ (Δ[0] : SSet.{u}).op) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  apply SSet.opObjEquiv.injective
  have : Subsingleton ((Δ[0] : SSet.{u}).obj d) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨n⟩ := d
    exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact Subsingleton.elim _ _

/-- Evaluation at a vertex of a simplicial set with at most one map from every simplicial set
is an isomorphism. -/
theorem isIso_evalAtVertex_of_hom_ext {K C : SSet.{u}} (x : K _⦋0⦌)
    (hK : ∀ {T : SSet.{u}} (f g : T ⟶ K), f = g) : IsIso (evalAtVertex x C) := by
  let F := (ihom K).obj C
  let e := evalAtVertex x C
  let g : C ⟶ F := curry (snd K C)
  have h : e = lift (SSet.const x) (𝟙 F) ≫ (ihom.ev K).app C := by
    rw [← Category.id_comp e]
    exact (comp_evalAtVertex x (𝟙 F)).trans (by rw [uncurry_id_eq_ev])
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_id_eq_ev]
    dsimp only [g]
    rw [uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
    change snd K F ≫ e = _
    have hs : snd K F ≫ lift (SSet.const x) (𝟙 F) = 𝟙 (K ⊗ F) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hK _ _
      · simp
    rw [h, ← Category.assoc, hs, Category.id_comp]
  · rw [show g ≫ e = lift (SSet.const x) (𝟙 C) ≫ uncurry g from comp_evalAtVertex x g]
    dsimp only [g]
    rw [uncurry_curry, CartesianMonoidalCategory.lift_snd]

instance (C : SSet.{u}) : IsIso (evalAtVertex (pointVertex.{u}) C) :=
  isIso_evalAtVertex_of_hom_ext _ hom_ext_stdSimplex_zero

instance (C : SSet.{u}) : IsIso (evalAtVertex (opPointVertex.{u}) C) :=
  isIso_evalAtVertex_of_hom_ext _ hom_ext_stdSimplex_zero_op

end Point

/-! ### Postcomposition with one pushforward -/

section Postcomposition

set_option backward.isDefEq.respectTransparency false

variable {M X : SSet.{u}}

/-- The vertex of `Fun_*(M, X)` named by a geometric pushforward `g`. -/
def geometricPushforwardVertex (g : M ⟶ X) (hg : IsGeometricPushforward g) :
    (geometricMorphisms M X : SSet.{u}) _⦋0⦌ :=
  ⟨(functorSimplicialSetVertexEquiv M X).symm g,
    (mem_geometricMorphisms_vertex _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- Postcomposition with a geometric pushforward `g : M ⟶ X`, as a functor
`Fun_*(Y, M) ⟶ Fun_*(Y, X)`. -/
def geometricPushforwardPostcomposition (g : M ⟶ X) (hg : IsGeometricPushforward g)
    (Y : SSet.{u}) :
    (geometricMorphisms Y M : SSet.{u}) ⟶ (geometricMorphisms Y X : SSet.{u}) :=
  geometricPostcomposition (SSet.const (geometricPushforwardVertex g hg)) Y ≫
    evalAtVertex pointVertex _

/-- `geometricPushforwardPostcomposition g` is the restriction of `Fun(Y, M) ⟶ Fun(Y, X)`,
`f ↦ f ≫ g`. -/
theorem geometricPushforwardPostcomposition_ι (g : M ⟶ X) (hg : IsGeometricPushforward g)
    (Y : SSet.{u}) :
    geometricPushforwardPostcomposition g hg Y ≫ (geometricMorphisms Y X).ι =
      (geometricMorphisms Y M).ι ≫ (ihom Y).map g := by
  rw [geometricPushforwardPostcomposition, Category.assoc, geometricPostcomposition_evalAtVertex]
  congr 2

/-- On vertices, `geometricPushforwardPostcomposition g` is `f ↦ f ≫ g`. -/
theorem geometricPushforwardPostcomposition_vertex (g : M ⟶ X) (hg : IsGeometricPushforward g)
    {Y : SSet.{u}} (f : (geometricMorphisms Y M : SSet.{u}) _⦋0⦌) :
    geometricVertexFunctor ((geometricPushforwardPostcomposition g hg Y).app (op ⦋0⦌) f) =
      geometricVertexFunctor f ≫ g := by
  have h := congrArg (fun φ ↦ functorSimplicialSetVertexEquiv Y X (φ.app (op ⦋0⦌) f))
    (geometricPushforwardPostcomposition_ι g hg Y)
  change functorSimplicialSetVertexEquiv Y X _ = functorSimplicialSetVertexEquiv Y M f.val ≫ g
  refine h.trans ?_
  obtain ⟨φ, hφ⟩ : ∃ φ, SSet.functionSpaceVertexEquiv Y M φ = f.val :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  change functorSimplicialSetVertexEquiv Y X (((ihom Y).map g).app _ f.val) = _
  rw [← hφ, SSet.functionSpaceVertexEquiv_post,
    functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm,
    functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

end Postcomposition

/-! ### Restriction and extension of presheaves in the ambient universe -/

section Projections

variable {A B : SSet.{u}}

/-- Restriction of presheaves along `f : A ⟶ B`, `P(B) ⟶ P(A)`, in the ambient universe. -/
abbrev presheafRestriction (f : A ⟶ B) :
    PresheafAmbient.presheaves.{u, v} B ⟶ PresheafAmbient.presheaves.{u, v} A :=
  ambientLift.{u, v}.map (presheaves.restrict f)

/-- The chosen left adjoint of `presheafRestriction f`: left Kan extension along `f`. -/
abbrev presheafExtension (f : A ⟶ B) :
    PresheafAmbient.presheaves.{u, v} A ⟶ PresheafAmbient.presheaves.{u, v} B :=
  ambientLift.{u, v}.map (presheaves.pushforward f)

private theorem quasicategory_printedPresheaves (A : SSet.{u}) :
    (presheaves A).Quasicategory :=
  presheaves.quasicategory A

theorem quasicategory_presheaves (A : SSet.{u}) :
    (PresheafAmbient.presheaves.{u, v} A).Quasicategory :=
  (quasicategory_ulift_iff _).2 (functorSimplicialSet_quasicategory _ _)

variable [A.Quasicategory] [B.Quasicategory]

omit [A.Quasicategory] [B.Quasicategory] in
/-- Left Kan extension is left adjoint to restriction (HTT Proposition 5.2.6.3). -/
theorem isQuasicategoryLeftAdjoint_presheafExtension (f : A ⟶ B) :
    IsQuasicategoryLeftAdjoint (presheafExtension.{u, v} f) (presheafRestriction.{u, v} f) := by
  let := quasicategory_printedPresheaves A
  let := quasicategory_printedPresheaves B
  exact (presheaves.pushforward_isLeftAdjoint f).ulift

/-- Left Kan extension carries the Yoneda embedding of `A` to that of `B` along `f`. -/
theorem areHomotopic_yoneda_comp_presheafExtension (f : A ⟶ B) :
    AreHomotopic (PresheafAmbient.yoneda.{u, v} A ≫ presheafExtension.{u, v} f)
      (ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        PresheafAmbient.yoneda.{u, v} B) := by
  let := quasicategory_printedPresheaves B
  have h := AreHomotopic.uliftFunctor_map.{u + 1, v}
    (presheaves.pushforward_printedYoneda_square (f := f))
  exact (congrArg₂ AreHomotopic (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)).mp h

omit [A.Quasicategory] [B.Quasicategory] in
/-- Left Kan extension preserves small colimits. -/
theorem preservesSmallColimits_presheafExtension (f : A ⟶ B) :
    PreservesSmallColimits.{u} (presheafExtension.{u, v} f) := by
  let := quasicategory_presheaves.{u, v} A
  let := quasicategory_presheaves.{u, v} B
  intro K _ c hc
  exact (isQuasicategoryLeftAdjoint_presheafExtension f).isColimitDiagram_comp c hc

/-- Left Kan extension along a left exact functor between ∞-categories with finite limits is left
exact (HTT Proposition 6.1.5.2). -/
theorem isLeftExact_presheafExtension (hA : AdmitsFiniteColimits A.op)
    (hB : AdmitsFiniteColimits B.op) {f : A ⟶ B} (hf : IsLeftExact f) :
    IsLeftExact (presheafExtension.{u, v} f) := by
  let := quasicategory_presheaves.{u, v} B
  refine isLeftExact_of_yoneda_presheaves hA (preservesSmallColimits_presheafExtension f) ?_
  refine IsLeftExact.of_homotopic ?_ (areHomotopic_yoneda_comp_presheafExtension f).symm
  refine IsKappaLeftExact.comp ?_ (isLeftExact_yoneda hB)
  exact (isLeftExact_ulift_iff _).2 ((isLeftExact_ulift_iff _).2 hf)

/-- Restriction along a left exact functor between ∞-categories with finite limits is the
pushforward of a geometric morphism. -/
theorem isGeometricPushforward_presheafRestriction (hA : AdmitsFiniteColimits A.op)
    (hB : AdmitsFiniteColimits B.op) {f : A ⟶ B} (hf : IsLeftExact f) :
    IsGeometricPushforward (presheafRestriction.{u, v} f) :=
  ⟨presheafExtension f, isQuasicategoryLeftAdjoint_presheafExtension f,
    isLeftExact_presheafExtension hA hB hf⟩

/-- The left Kan extension is the inverse image of that geometric morphism. -/
theorem isAlgebraicMorphismMap_presheafExtension (hA : AdmitsFiniteColimits A.op)
    (hB : AdmitsFiniteColimits B.op) {f : A ⟶ B} (hf : IsLeftExact f) :
    IsAlgebraicMorphismMap (presheafExtension.{u, v} f) :=
  ⟨⟨presheafRestriction f, isQuasicategoryLeftAdjoint_presheafExtension f⟩,
    isLeftExact_presheafExtension hA hB hf⟩

end Projections

/-! ### Yoneda restriction of inverse image functors (HTT Proposition 6.2.3.20) -/

section YonedaRestriction

set_option backward.isDefEq.respectTransparency false

variable {Y : SSet.{max (u + 1) v}}

/-- For an ∞-topos `Y`, `Fun^*(P(A), Y)` is spanned by the left exact functors preserving small
colimits (adjoint functor theorem for the ∞-topos `P(A)`). -/
theorem algebraicMorphisms_presheaves_eq (hY : IsInfinityTopos.{u, v} Y) (A : SSet.{u})
    [A.Quasicategory] :
    algebraicMorphisms (PresheafAmbient.presheaves.{u, v} A) Y =
      PresheafAmbient.leftExactColimitFunctors.{u} (PresheafAmbient.presheaves.{u, v} A) Y := by
  have hP := InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u, v} A
  unfold algebraicMorphisms PresheafAmbient.leftExactColimitFunctors
  congr 1
  funext x
  apply propext
  rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm]
  constructor
  · rintro ⟨⟨g, hadj⟩, hlex⟩
    exact ⟨fun {_} _ c hc ↦ hadj.isColimitDiagram_comp c hc, hlex⟩
  · rintro ⟨hcolim, hlex⟩
    exact ⟨hP.exists_rightAdjoint hY hcolim, hlex⟩

/-- The two descriptions of the left exact functors agree. -/
theorem leftExactFunctors_eq (B Z : SSet.{w}) :
    PresheafAmbient.leftExactFunctors B Z = HigherToposTheory.leftExactFunctors B Z := by
  unfold PresheafAmbient.leftExactFunctors HigherToposTheory.leftExactFunctors
  congr 1

/-- **HTT Proposition 6.2.3.20** (trivial topology) in the form used below: composition with the
Yoneda embedding, `Fun^*(P(A), Y) ⟶ [A, Y]`. -/
def presheafYonedaRestriction (hY : IsInfinityTopos.{u, v} Y) {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) :
    (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} A) Y : SSet.{max (u + 1) v}) ⟶
      (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} A) Y :
        SSet.{max (u + 1) v}) :=
  let : Y.Quasicategory := hY.quasicategory_ambient
  (Subcomplex.eqToIso (algebraicMorphisms_presheaves_eq hY A)).hom ≫
    PresheafAmbient.leftExactYonedaCorestriction.{u, v} hA Y ≫
      (Subcomplex.eqToIso (leftExactFunctors_eq (ambientSmall.{u, v} A) Y)).hom

@[reassoc]
theorem presheafYonedaRestriction_ι (hY : IsInfinityTopos.{u, v} Y) {A : SSet.{u}}
    [A.Quasicategory] (hA : AdmitsFiniteColimits A.op) :
    presheafYonedaRestriction hY hA ≫
        (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} A) Y).ι =
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} A) Y).ι ≫
        (pre (PresheafAmbient.yoneda.{u, v} A)).app Y := by
  let : Y.Quasicategory := hY.quasicategory_ambient
  rw [presheafYonedaRestriction]
  simp only [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  rfl

theorem categoricalEquivalences_presheafYonedaRestriction (hY : IsInfinityTopos.{u, v} Y)
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op) :
    categoricalEquivalences (presheafYonedaRestriction hY hA) := by
  let : Y.Quasicategory := hY.quasicategory_ambient
  obtain ⟨hCol, hUniv, hDis, hEff⟩ := SiteSheafUniversalProperty.giraud hY
  have hJ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (PresheafAmbient.isCategoricalEquivalence_leftExactYonedaCorestriction.{u, v} hA hCol hUniv
      hDis hEff)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hJ (categoricalEquivalences.of_isIso _))

end YonedaRestriction

/-! ### Restriction of left exact functors -/

section LeftExactPrecomposition

set_option backward.isDefEq.respectTransparency false

theorem leftExactFunctorsPrecomp_comp {A B E : SSet.{w}} (Z : SSet.{w}) (i : A ⟶ B) (j : B ⟶ E)
    (hi : IsLeftExact i) (hj : IsLeftExact j) (hij : IsLeftExact (i ≫ j)) :
    leftExactFunctorsPrecomp Z (i ≫ j) hij =
      leftExactFunctorsPrecomp Z j hj ≫ leftExactFunctorsPrecomp Z i hi := by
  apply (cancel_mono (HigherToposTheory.leftExactFunctors A Z).ι).1
  rw [leftExactFunctorsPrecomp_ι, Category.assoc, leftExactFunctorsPrecomp_ι, ← Category.assoc,
    leftExactFunctorsPrecomp_ι, Category.assoc, MonoidalClosed.pre_map, NatTrans.comp_app]

theorem leftExactFunctorsPrecomp_eq_id {A : SSet.{w}} (Z : SSet.{w}) {i : A ⟶ A} (h : i = 𝟙 A)
    (hi : IsLeftExact i) : leftExactFunctorsPrecomp Z i hi = 𝟙 _ := by
  subst h
  apply (cancel_mono (HigherToposTheory.leftExactFunctors A Z).ι).1
  rw [leftExactFunctorsPrecomp_ι, MonoidalClosed.pre_id, NatTrans.id_app]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Restriction along an isomorphism is an isomorphism of categories of left exact functors. -/
theorem isIso_leftExactFunctorsPrecomp {A B : SSet.{w}} (Z : SSet.{w}) (i : A ≅ B)
    (hi : IsLeftExact i.hom) (hi' : IsLeftExact i.inv) :
    IsIso (leftExactFunctorsPrecomp Z i.hom hi) := by
  refine ⟨⟨leftExactFunctorsPrecomp Z i.inv hi', ?_, ?_⟩⟩
  · exact (leftExactFunctorsPrecomp_comp Z i.inv i.hom hi' hi
      (IsKappaLeftExact.comp hi' hi)).symm.trans
      (leftExactFunctorsPrecomp_eq_id Z i.inv_hom_id _)
  · exact (leftExactFunctorsPrecomp_comp Z i.hom i.inv hi hi'
      (IsKappaLeftExact.comp hi hi')).symm.trans
      (leftExactFunctorsPrecomp_eq_id Z i.hom_inv_id _)

end LeftExactPrecomposition

/-! ### Products in the ambient universe -/

section AmbientProducts

set_option backward.isDefEq.respectTransparency false

/-- `ambientSmall A × ambientSmall B ≅ ambientSmall (A × B)`. -/
def ambientSmallProdIso (A B : SSet.{u}) :
    ambientSmall.{u, v} A ⊗ ambientSmall.{u, v} B ≅ ambientSmall.{u, v} (A ⊗ B) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (ULift.up (x.1.down.down, x.2.down.down))
      invFun := fun x ↦ (ULift.up (ULift.up x.down.down.1), ULift.up (ULift.up x.down.down.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- A vertex of `A`, regarded in the ambient universe. -/
abbrev ambientVertex {A : SSet.{u}} (a : A _⦋0⦌) : (ambientSmall.{u, v} A) _⦋0⦌ :=
  ULift.up (ULift.up a)

theorem productSliceLeft_ambientSmallProdIso (A : SSet.{u}) {B : SSet.{u}} (b : B _⦋0⦌) :
    productSliceLeft (ambientSmall.{u, v} A) (ambientVertex.{u, v} b) ≫
        (ambientSmallProdIso.{u, v} A B).hom =
      ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map (productSliceLeft A b)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem productSliceRight_ambientSmallProdIso {A : SSet.{u}} (a : A _⦋0⦌) (B : SSet.{u}) :
    productSliceRight (ambientVertex.{u, v} a) (ambientSmall.{u, v} B) ≫
        (ambientSmallProdIso.{u, v} A B).hom =
      ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map (productSliceRight a B)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem quasicategory_ambientSmall (A : SSet.{u}) [A.Quasicategory] :
    (ambientSmall.{u, v} A).Quasicategory :=
  (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 inferInstance)

theorem isLeftExact_ambientLift {A B : SSet.{u}} {f : A ⟶ B} (hf : IsLeftExact f) :
    IsLeftExact (ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map f)) :=
  (isLeftExact_ulift_iff _).2 ((isLeftExact_ulift_iff _).2 hf)

end AmbientProducts


/-- The precomposition half of the square relating `Fun^*` to `[-, Y]`. -/
theorem algebraicPrecomposition_presheafYonedaRestriction_ι {Y : SSet.{max (u + 1) v}}
    (hY : IsInfinityTopos.{u, v} Y) {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {M : SSet.{max (u + 1) v}}
    (eL : (Δ[0] : SSet.{max (u + 1) v}).op ⟶
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} A) M : SSet.{max (u + 1) v})) :
    ((algebraicPrecomposition eL Y ≫ evalAtVertex opPointVertex _) ≫
        presheafYonedaRestriction hY hA) ≫
        (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} A) Y).ι =
      (algebraicMorphisms M Y).ι ≫ (pre (PresheafAmbient.yoneda.{u, v} A ≫
        algebraicVertexFunctor (eL.app (op ⦋0⦌) opPointVertex))).app Y := by
  have h := algebraicPrecomposition_evalAtVertex_assoc eL Y opPointVertex
    ((pre (PresheafAmbient.yoneda.{u, v} A)).app Y)
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  refine Eq.trans ?_ h
  calc _ = algebraicPrecomposition eL Y ≫ evalAtVertex opPointVertex _ ≫
        (presheafYonedaRestriction hY hA ≫
          (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} A) Y).ι) := rfl
    _ = _ := by rw [presheafYonedaRestriction_ι]; rfl

/-- The restriction half of the square relating `Fun^*` to `[-, Y]`. -/
theorem presheafYonedaRestriction_leftExactFunctorsPrecomp_ι {Y : SSet.{max (u + 1) v}}
    (hY : IsInfinityTopos.{u, v} Y) {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (hB : AdmitsFiniteColimits B.op) (i : A ⟶ B)
    (hi : IsLeftExact (ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map i))) :
    (presheafYonedaRestriction hY hB ≫ leftExactFunctorsPrecomp Y _ hi) ≫
        (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} A) Y).ι =
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} B) Y).ι ≫
        (pre (ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map i) ≫
          PresheafAmbient.yoneda.{u, v} B)).app Y := by
  rw [Category.assoc, leftExactFunctorsPrecomp_ι, MonoidalClosed.pre_map, NatTrans.comp_app]
  calc _ = (presheafYonedaRestriction hY hB ≫
        (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} B) Y).ι) ≫
          (pre (ambientLift.{u, v}.map ((SSet.uliftFunctor.{u + 1, u}).map i))).app Y := rfl
    _ = _ := by rw [presheafYonedaRestriction_ι]; rfl

/-! ### HTT Lemma 7.3.3.5, inverse image form -/

section Main

set_option backward.isDefEq.respectTransparency false

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
  {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
  {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y)

include hC hD hc₀ hd₀ hY in
/-- **Inverse image form of HTT Lemma 7.3.3.5.** Let `eL₁` and `eL₂` name functors homotopic to
the left Kan extensions `P(C) ⟶ P(C × D)` and `P(D) ⟶ P(C × D)` along the slices
`C × {1_D}` and `{1_C} × D`. Then precomposition
`Fun^*(P(C × D), Y) ⟶ Fun^*(P(C), Y) × Fun^*(P(D), Y)` is a categorical equivalence. -/
theorem categoricalEquivalences_lift_algebraicPrecomposition
    (eL₁ : (Δ[0] : SSet.{max (u + 1) v}).op ⟶
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} C)
        (PresheafAmbient.presheaves.{u, v} (C ⊗ D)) : SSet.{max (u + 1) v}))
    (h₁ : AreHomotopic (algebraicVertexFunctor (eL₁.app (op ⦋0⦌) opPointVertex))
      (presheafExtension.{u, v} (productSliceLeft C d₀)))
    (eL₂ : (Δ[0] : SSet.{max (u + 1) v}).op ⟶
      (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D)
        (PresheafAmbient.presheaves.{u, v} (C ⊗ D)) : SSet.{max (u + 1) v}))
    (h₂ : AreHomotopic (algebraicVertexFunctor (eL₂.app (op ⦋0⦌) opPointVertex))
      (presheafExtension.{u, v} (productSliceRight c₀ D))) :
    categoricalEquivalences
      (lift (algebraicPrecomposition eL₁ Y) (algebraicPrecomposition eL₂ Y)) := by
  let : Y.Quasicategory := hY.quasicategory_ambient
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  let := quasicategory_presheaves.{u, v} C
  let := quasicategory_presheaves.{u, v} D
  let := quasicategory_presheaves.{u, v} (C ⊗ D)
  let := quasicategory_ambientSmall.{u, v} C
  let := quasicategory_ambientSmall.{u, v} D
  let := quasicategory_ambientSmall.{u, v} (C ⊗ D)
  let : (ambientSmall.{u, v} C ⊗ ambientSmall.{u, v} D).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let := functorSimplicialSet_quasicategory (ambientSmall.{u, v} C) Y
  let := functorSimplicialSet_quasicategory (ambientSmall.{u, v} D) Y
  let := quasicategory_leftExactFunctors (ambientSmall.{u, v} C) Y
  let := quasicategory_leftExactFunctors (ambientSmall.{u, v} D) Y
  let LC := (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} C) Y : SSet)
  let LD := (HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} D) Y : SSet)
  let : (LC ⊗ LD).Quasicategory := SSet.quasicategory_of_innerFibration (snd LC LD)
  have hCD : AdmitsFiniteColimits (C ⊗ D).op := admitsFiniteColimits_op_prod hC hD
  have hC' := admitsFiniteColimits_op_yonedaSource.{u, v} hC
  have hD' := admitsFiniteColimits_op_yonedaSource.{u, v} hD
  have hc₀' : IsFinal (ambientSmall.{u, v} C) (ambientVertex.{u, v} c₀) :=
    isFinal_ulift_iff.2 (isFinal_ulift_iff.2 hc₀)
  have hd₀' : IsFinal (ambientSmall.{u, v} D) (ambientVertex.{u, v} d₀) :=
    isFinal_ulift_iff.2 (isFinal_ulift_iff.2 hd₀)
  let JC := presheafYonedaRestriction hY hC
  let JD := presheafYonedaRestriction hY hD
  let J := presheafYonedaRestriction hY hCD
  have hiC := isLeftExact_ambientLift.{u, v} (isLeftExact_productSliceLeft hC hd₀)
  have hiD := isLeftExact_ambientLift.{u, v} (isLeftExact_productSliceRight hD hc₀)
  let R₁ := leftExactFunctorsPrecomp Y _ hiC
  let R₂ := leftExactFunctorsPrecomp Y _ hiD
  -- The two squares relating precomposition with restriction along the slices
  have hsq₁ : AreHomotopic ((algebraicPrecomposition eL₁ Y ≫ evalAtVertex opPointVertex _) ≫ JC)
      (J ≫ R₁) := by
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
      (A := HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} C) Y) ⟨_, rfl⟩ ?_
    rw [algebraicPrecomposition_presheafYonedaRestriction_ι hY hC eL₁,
      presheafYonedaRestriction_leftExactFunctorsPrecomp_ι hY hCD _ hiC]
    refine AreHomotopic.comp_left _ (PresheafToposCotensors.areHomotopic_pre_app ?_ Y)
    exact (h₁.comp_left _).trans (areHomotopic_yoneda_comp_presheafExtension _)
  have hsq₂ : AreHomotopic ((algebraicPrecomposition eL₂ Y ≫ evalAtVertex opPointVertex _) ≫ JD)
      (J ≫ R₂) := by
    refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
      (A := HigherToposTheory.leftExactFunctors (ambientSmall.{u, v} D) Y) ⟨_, rfl⟩ ?_
    rw [algebraicPrecomposition_presheafYonedaRestriction_ι hY hD eL₂,
      presheafYonedaRestriction_leftExactFunctorsPrecomp_ι hY hCD _ hiD]
    refine AreHomotopic.comp_left _ (PresheafToposCotensors.areHomotopic_pre_app ?_ Y)
    exact (h₂.comp_left _).trans (areHomotopic_yoneda_comp_presheafExtension _)
  -- Restriction along both slices is the comparison functor of the core
  let φ := ambientSmallProdIso.{u, v} C D
  have hφ := isLeftExact_of_isIso φ.hom
  have hφ' := isLeftExact_of_isIso φ.inv
  have hR : lift R₁ R₂ = leftExactFunctorsPrecomp Y φ.hom hφ ≫
      productLeftExactRestriction hC' hD' hc₀' hd₀' Y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, productLeftExactRestriction, Category.assoc,
        CartesianMonoidalCategory.lift_fst,
        ← leftExactFunctorsPrecomp_comp]
      congr 1
      exact IsKappaLeftExact.comp (isLeftExact_productSliceLeft hC' hd₀') hφ
    · rw [CartesianMonoidalCategory.lift_snd, productLeftExactRestriction, Category.assoc,
        CartesianMonoidalCategory.lift_snd,
        ← leftExactFunctorsPrecomp_comp]
      congr 1
      exact IsKappaLeftExact.comp (isLeftExact_productSliceRight hD' hc₀') hφ
  have hcore := categoricalEquivalences_productLeftExactRestriction hC' hD' hc₀' hd₀'
    hY.admitsFiniteColimits_op
  have := isIso_leftExactFunctorsPrecomp Y φ hφ hφ'
  have hRR : categoricalEquivalences (J ≫ lift R₁ R₂) := by
    rw [hR]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_presheafYonedaRestriction hY hCD)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hcore)
  have hHom := AreHomotopic.lift hsq₁ hsq₂
  rw [← CartesianMonoidalCategory.comp_lift] at hHom
  have hJJ := (categoricalEquivalences_presheafYonedaRestriction hY hC).tensorHom
    (categoricalEquivalences_presheafYonedaRestriction hY hD)
  have hL : lift ((algebraicPrecomposition eL₁ Y ≫ evalAtVertex opPointVertex _) ≫ JC)
      ((algebraicPrecomposition eL₂ Y ≫ evalAtVertex opPointVertex _) ≫ JD) =
      lift (algebraicPrecomposition eL₁ Y) (algebraicPrecomposition eL₂ Y) ≫
        (evalAtVertex opPointVertex _ ⊗ₘ evalAtVertex opPointVertex _) ≫
        (JC ⊗ₘ JD) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hL] at hHom
  have h3 := (categoricalEquivalences_iff_of_areHomotopic hHom).2 hRR
  rw [← Category.assoc] at h3
  have h4 := categoricalEquivalences.of_postcomp _ _ hJJ h3
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso _) h4

end Main

/-! ### HTT Lemma 7.3.3.5 -/

section Headline

set_option backward.isDefEq.respectTransparency false

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
  {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)

include hC hD hd₀ in
/-- The projection `p_* : P(C × D) ⟶ P(C × {1_D}) = P(C)` of HTT Lemma 7.3.3.5, restriction
along the slice `C × {1_D}`, is a geometric morphism. -/
theorem isGeometricPushforward_presheafRestriction_productSliceLeft :
    IsGeometricPushforward (presheafRestriction.{u, v} (productSliceLeft C d₀)) := by
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  exact isGeometricPushforward_presheafRestriction hC (admitsFiniteColimits_op_prod hC hD)
    (isLeftExact_productSliceLeft hC hd₀)

include hC hD hc₀ in
/-- The projection `q_* : P(C × D) ⟶ P({1_C} × D) = P(D)` of HTT Lemma 7.3.3.5, restriction
along the slice `{1_C} × D`, is a geometric morphism. -/
theorem isGeometricPushforward_presheafRestriction_productSliceRight :
    IsGeometricPushforward (presheafRestriction.{u, v} (productSliceRight c₀ D)) := by
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  exact isGeometricPushforward_presheafRestriction hD (admitsFiniteColimits_op_prod hC hD)
    (isLeftExact_productSliceRight hD hc₀)

/-- **The comparison functor of HTT Lemma 7.3.3.5.** Composition with `p_*` and `q_*`,
`Fun_*(Y, P(C × D)) ⟶ Fun_*(Y, P(C)) × Fun_*(Y, P(D))`. -/
def presheafProductPostcomposition (Y : SSet.{max (u + 1) v}) :
    (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} (C ⊗ D)) : SSet.{max (u + 1) v}) ⟶
      (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} C) : SSet.{max (u + 1) v}) ⊗
        (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} D) : SSet.{max (u + 1) v}) :=
  lift (geometricPushforwardPostcomposition _
      (isGeometricPushforward_presheafRestriction_productSliceLeft hC hD hd₀) Y)
    (geometricPushforwardPostcomposition _
      (isGeometricPushforward_presheafRestriction_productSliceRight hC hD hc₀) Y)

/-- On vertices, the comparison functor is `f_* ↦ (p_* ∘ f_*, q_* ∘ f_*)`. -/
theorem presheafProductPostcomposition_vertex {Y : SSet.{max (u + 1) v}}
    (f : (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} (C ⊗ D)) :
      SSet.{max (u + 1) v}) _⦋0⦌) :
    geometricVertexFunctor ((presheafProductPostcomposition hC hD hc₀ hd₀ Y).app (op ⦋0⦌) f).1 =
        geometricVertexFunctor f ≫ presheafRestriction.{u, v} (productSliceLeft C d₀) ∧
      geometricVertexFunctor ((presheafProductPostcomposition hC hD hc₀ hd₀ Y).app (op ⦋0⦌) f).2 =
        geometricVertexFunctor f ≫ presheafRestriction.{u, v} (productSliceRight c₀ D) :=
  ⟨geometricPushforwardPostcomposition_vertex _ _ f,
    geometricPushforwardPostcomposition_vertex _ _ f⟩

/-- A pairing vertex whose right endpoint is `g` has a left endpoint left adjoint to `g`. -/
theorem isQuasicategoryLeftAdjoint_of_paired {X M : SSet.{u}} [X.Quasicategory]
    [M.Quasicategory] {g : M ⟶ X} (hg : IsGeometricPushforward g)
    (eL : (Δ[0] : SSet.{u}).op ⟶ (algebraicMorphisms X M : SSet.{u}))
    (p : (Δ[0] : SSet.{u}).op ⟶ AdjointFunctorCategories.Paired X M)
    (hpL : p ≫ AdjointFunctorCategories.leftEndpoint X M = eL ≫ algebraicToFunLeft X M)
    (hpR : p ≫ AdjointFunctorCategories.rightEndpoint X M = SSet.opFunctor.map
      (SSet.const (geometricPushforwardVertex g hg) ≫ geometricToFunRight M X)) :
    IsQuasicategoryLeftAdjoint (algebraicVertexFunctor (eL.app (op ⦋0⦌) opPointVertex)) g := by
  have h0 := paired_vertex_adjoint (C := X) (D := M) (p.app (op ⦋0⦌) opPointVertex)
  change IsQuasicategoryLeftAdjoint
    (functorSimplicialSetVertexEquiv X M
      ((p ≫ AdjointFunctorCategories.leftEndpoint X M).app (op ⦋0⦌) opPointVertex).val)
    (functorSimplicialSetVertexEquiv M X (SSet.opObjEquiv
      ((p ≫ AdjointFunctorCategories.rightEndpoint X M).app (op ⦋0⦌) opPointVertex)).val) at h0
  rw [hpL, hpR] at h0
  have hl : ((eL ≫ algebraicToFunLeft X M).app (op ⦋0⦌) opPointVertex).val =
      (eL.app (op ⦋0⦌) opPointVertex).val :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) opPointVertex)
      (by rw [Category.assoc, algebraicToFunLeft_ι] :
        (eL ≫ algebraicToFunLeft X M) ≫ (AdjointFunctorCategories.FunLeft X M).ι =
          eL ≫ (algebraicMorphisms X M).ι)
  have hr : (SSet.opObjEquiv ((SSet.opFunctor.map (SSet.const (geometricPushforwardVertex g hg) ≫
      geometricToFunRight M X)).app (op ⦋0⦌) opPointVertex)).val =
        (geometricPushforwardVertex g hg).val :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) (SSet.opObjEquiv opPointVertex))
      (by rw [Category.assoc, geometricToFunRight_ι] :
        (SSet.const (geometricPushforwardVertex g hg) ≫ geometricToFunRight M X) ≫
            (AdjointFunctorCategories.FunRight M X).ι =
          SSet.const (geometricPushforwardVertex g hg) ≫ (geometricMorphisms M X).ι)
  rw [hl, hr] at h0
  have h1 : IsQuasicategoryLeftAdjoint (algebraicVertexFunctor (eL.app (op ⦋0⦌) opPointVertex))
      (functorSimplicialSetVertexEquiv M X ((functorSimplicialSetVertexEquiv M X).symm g)) := h0
  rwa [Equiv.apply_symm_apply] at h1

variable {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y)

include hY in
/-- **HTT Lemma 7.3.3.5.** Let `C` and `D` be small ∞-categories which admit finite limits, with
final objects `1_C = c₀` and `1_D = d₀`, and let `Y` be an ∞-topos. The projections
`p_* : P(C × D) ⟶ P(C)` and `q_* : P(C × D) ⟶ P(D)` (restriction along `C × {1_D}` and
`{1_C} × D`) are geometric morphisms, and composition with them induces a categorical
equivalence `Fun_*(Y, P(C × D)) ⟶ Fun_*(Y, P(C)) × Fun_*(Y, P(D))`. -/
theorem categoricalEquivalences_presheafProductPostcomposition :
    categoricalEquivalences (presheafProductPostcomposition hC hD hc₀ hd₀ Y) := by
  let : Y.Quasicategory := hY.quasicategory_ambient
  let := quasicategory_presheaves.{u, v} C
  let := quasicategory_presheaves.{u, v} D
  let := quasicategory_presheaves.{u, v} (C ⊗ D)
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  have hg₁ := isGeometricPushforward_presheafRestriction_productSliceLeft.{u, v} hC hD hd₀
  have hg₂ := isGeometricPushforward_presheafRestriction_productSliceRight.{u, v} hC hD hc₀
  obtain ⟨eL₁, p₁, hpL₁, hpR₁⟩ := exists_paired_of_geometric
    (SSet.const (geometricPushforwardVertex _ hg₁) : (Δ[0] : SSet.{max (u + 1) v}) ⟶ _)
  obtain ⟨eL₂, p₂, hpL₂, hpR₂⟩ := exists_paired_of_geometric
    (SSet.const (geometricPushforwardVertex _ hg₂) : (Δ[0] : SSet.{max (u + 1) v}) ⟶ _)
  have h₁ :=
    (isQuasicategoryLeftAdjoint_of_paired hg₁ eL₁ p₁ hpL₁ hpR₁).areHomotopic_leftAdjoint_of_universe
    (isQuasicategoryLeftAdjoint_presheafExtension _)
  have h₂ :=
    (isQuasicategoryLeftAdjoint_of_paired hg₂ eL₂ p₂ hpL₂ hpR₂).areHomotopic_leftAdjoint_of_universe
    (isQuasicategoryLeftAdjoint_presheafExtension _)
  have hAlg := categoricalEquivalences_lift_algebraicPrecomposition hC hD hc₀ hd₀ hY eL₁ h₁ eL₂ h₂
  have hGeo := (categoricalEquivalences_lift_geometricPostcomposition_iff (Y := Y) _ eL₁ p₁ hpL₁
    hpR₁ _ eL₂ p₂ hpL₂ hpR₂).2 hAlg
  have hEq : presheafProductPostcomposition hC hD hc₀ hd₀ Y =
      lift (geometricPostcomposition (SSet.const (geometricPushforwardVertex _ hg₁)) Y)
        (geometricPostcomposition (SSet.const (geometricPushforwardVertex _ hg₂)) Y) ≫
        (evalAtVertex pointVertex _ ⊗ₘ evalAtVertex pointVertex _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [presheafProductPostcomposition,
      geometricPushforwardPostcomposition]
  rw [hEq]
  exact categoricalEquivalences.comp_mem _ _ hGeo (categoricalEquivalences.of_isIso _)

include hY in
/-- **HTT Lemma 7.3.3.5, mapping spaces.** On the largest Kan complexes, which are the mapping
spaces `Map_{RTop}(Y, -)` of HTT Definition 6.3.1.5, the comparison functor is a simplicial
homotopy equivalence `Map(Y, P(C × D)) ≃ (Fun_*(Y, P(C)) × Fun_*(Y, P(D)))^≃`. This is the
closing sentence of the printed lemma: `P(C × D)` is a product of `P(C)` and `P(D)` in `RTop`. -/
theorem hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafProductPostcomposition :
    HasSimplicialHomotopyInverse
      (equivalenceCoreMap (presheafProductPostcomposition hC hD hc₀ hd₀ Y)) := by
  let : Y.Quasicategory := hY.quasicategory_ambient
  let := quasicategory_presheaves.{u, v} C
  let := quasicategory_presheaves.{u, v} D
  let := quasicategory_presheaves.{u, v} (C ⊗ D)
  let := geometricMorphisms_quasicategory Y (PresheafAmbient.presheaves.{u, v} (C ⊗ D))
  let GC := (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} C) : SSet.{max (u + 1) v})
  let GD := (geometricMorphisms Y (PresheafAmbient.presheaves.{u, v} D) : SSet.{max (u + 1) v})
  let : GC.Quasicategory := geometricMorphisms_quasicategory _ _
  let : GD.Quasicategory := geometricMorphisms_quasicategory _ _
  let : (GC ⊗ GD).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  exact hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    (categoricalEquivalences_presheafProductPostcomposition hC hD hc₀ hd₀ hY)

end Headline

end

end HigherToposTheory.PresheafProductTopoi
