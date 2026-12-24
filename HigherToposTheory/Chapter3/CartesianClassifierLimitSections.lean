module

public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Limits in `Cat∞` as Cartesian sections

[HTT Corollary 3.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 9, 2017, printed p. 216): for a diagram `p : K → Cat∞ᵒᵖ` and a
Cartesian fibration `X → K` classified by `p`, the limit of `p` in `Cat∞` is
equivalent to the quasicategory `Map♭_K(K♯, X♮)` of Cartesian sections.

The proof follows the printed one. Extend `p` to a colimit cone
`p̄ : K▷ → Cat∞ᵒᵖ` and let `Z → K▷` be the literal classifier pullback. By
HTT Proposition 3.3.3.1 the restriction of Cartesian sections from `K▷` to `K`
is a categorical equivalence. Restriction to the cone point is a trivial Kan
fibration because the cone point inclusion is right anodyne. The fiber of `Z`
over the cone point is the value of `p̄` there. Finally, the restricted
classifier pullback over `K` is Cartesian equivalent to `X`, and the flat
mapping functor `Map♭_K(K♯, -)` preserves Cartesian equivalences between
fibrant objects.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace MarkedSSet

variable {B : SSet.{v}}

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_flatMapOverFunctor_map (A : MarkedSSetOver B) {X Y : MarkedSSetOver B}
    (f : X ⟶ Y) (hf : (cofibrationsOver B).rlp f) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp ((flatMapOverFunctor A).map f) := by
  intro K M i hi
  have hi' : cofibrationsOver B ((flatTensorOver A).map i) := by
    change cofibrations ((flatTensorOver A).map i).left
    apply (cofibrations_iff _).2
    rw [flatTensorOver_map_hom]
    let : Mono i := hi
    exact (tensorRight A.left.obj).map_mono i
  exact ((flatTensorParameterAdjunction A).hasLiftingProperty_iff i f).1 (hf _ hi')

open HomotopicalAlgebra in
/-- The flat mapping functor `Map♭_B(A, -)` carries Cartesian equivalences between
fibrant objects to categorical equivalences. -/
theorem categoricalEquivalences_markedMapOverPostcomp (A : MarkedSSetOver B)
    {X Y : MarkedSSetOver B} (hx : markedAnodyne.rlp X.hom) (hy : markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    categoricalEquivalences (markedMapOverPostcomp A f).hom := by
  change categoricalEquivalences ((flatMapOverFunctor A).map f)
  let R := flatMapOverFunctor A
  obtain ⟨M, _, hC, hW, hF, _⟩ := exists_cartesianModelCategory B
  let := M
  let : IsFibrant X := (isFibrant_cartesian_iff hF X).2 hx
  let : IsFibrant Y := (isFibrant_cartesian_iff hF Y).2 hy
  let : WeakEquivalence f := (weakEquivalence_iff f).2 (by rw [hW]; exact hf)
  let fac := Classical.choice (inferInstance : Nonempty (FibrantBrownFactorization f))
  have htriv : ∀ {P Q : MarkedSSetOver B} (k : P ⟶ Q), Fibration k → WeakEquivalence k →
      categoricalEquivalences (R.map k) := by
    intro P Q k hkF hkW
    have hk : trivialFibrations (MarkedSSetOver B) k := (mem_trivialFibrations_iff _).2 ⟨hkF, hkW⟩
    rw [← cofibrations_rlp, hC] at hk
    exact categoricalEquivalence_of_rlp_monomorphisms (rlp_flatMapOverFunctor_map A k hk)
  have hr : categoricalEquivalences (R.map fac.r) := htriv _ inferInstance inferInstance
  have hp : categoricalEquivalences (R.map fac.p) := htriv _ inferInstance inferInstance
  have hir : R.map fac.i ≫ R.map fac.r = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, fac.i_r, CategoryTheory.Functor.map_id]
  have hi := categoricalEquivalences.of_postcomp (R.map fac.i) (R.map fac.r) hr
    (hir.symm ▸ categoricalEquivalences.id_mem _)
  rw [← fac.fac, CategoryTheory.Functor.map_comp]
  exact categoricalEquivalences.comp_mem _ _ hi hp

/-- Over the point, the parameter slice maps out of the maximally marked point are
the marked maps out of the parameter. -/
private def pointParameterSliceEquiv (W : MarkedSSetOver (Δ[0] : SSet.{v})) (P : MarkedSSet.{v}) :
    (diagramParameter (sharpDiagram (𝟙 (Δ[0] : SSet.{v}))) P ⟶ W) ≃ (P ⟶ W.left) where
  toFun f := lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ f.left
  invFun g := Over.homMk (snd _ _ ≫ g) (isTerminalSharpPoint.hom_ext _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    change snd _ _ ≫ lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ f.left = f.left
    have h : snd (sharp.obj (Δ[0] : SSet.{v})) P ≫ lift (isTerminalSharpPoint.from P) (𝟙 P) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (isTerminalSharpPoint.hom_ext _ _)
        (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.id_comp])
    exact (reassoc_of% h) f.left
  right_inv g := by
    change lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ snd _ _ ≫ g = g
    rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- Sections over the point of a marked object over the point form that marked object. -/
def markedMapOverPointIso (W : MarkedSSetOver (Δ[0] : SSet.{v})) :
    markedMapOver (sharpDiagram (𝟙 (Δ[0] : SSet.{v}))) W ≅ W.left :=
  isoOfNaturalHomEquiv
    (fun P ↦ (markedMapSliceHomEquiv _ W P).trans (pointParameterSliceEquiv W P))
    (fun {P Q} k f ↦ by
      simp only [Equiv.trans_apply]
      rw [markedMapSliceHomEquiv_parameter]
      change lift (isTerminalSharpPoint.from P) (𝟙 P) ≫ (𝟙 _ ⊗ₘ k) ≫ _ =
        k ≫ lift (isTerminalSharpPoint.from Q) (𝟙 Q) ≫ _
      rw [← Category.assoc, ← Category.assoc]
      congr 1)

end MarkedSSet

/-- The literal classifier pullback is classified by its diagram. -/
theorem cartesianFibrationClassifiedBy_cartesianClassifierPullback {S : SSet.{u + 1}}
    (p : S ⟶ catInfinity.{u}.op) :
    CartesianFibrationClassifiedBy (cartesianClassifierPullback p) p :=
  Relation.EqvGen.refl _

private theorem evaluatedLabel_eq {S : SSet.{u + 1}} (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :
    evaluatedLabel p s = op (catInfinity.vertexEquiv (opObjEquiv (p.app (op ⦋0⦌) s))) := by
  have h := coherentTranspose_vertex (ambientClassifierLabel p) s
  rw [Equiv.apply_symm_apply] at h
  rw [← catInfinity.oppositeIso_vertex, Equiv.symm_apply_apply]
  exact ((Equiv.eq_symm_apply _).1 h).symm

/-- The restriction of the literal classifier pullback over a right cone to
the original simplicial set is the classifier pullback of the restricted diagram. -/
def cartesianClassifierPullbackRestrictionIso {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ catInfinity.{u}.op) :
    (Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).obj
        (cartesianClassifierPullback q) ≅
      cartesianClassifierPullback (simplicialRightConeDiagram.app K ≫ q) :=
  ((Over.pullbackComp (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))
      (MarkedSSet.sharp.map (q ≫ catInfinity.oppositeIso.hom))).app
        ambientMarkedUniversalProjection).symm ≪≫
    eqToIso (congrArg (fun m ↦ (Over.pullback m).obj ambientMarkedUniversalProjection)
      (by rw [← Functor.map_comp, Category.assoc]))

section ConePoint

variable (K : SSet.{v})

/-- The cone point `{v} ⟶ K▷`. -/
abbrev rightConePointMap : (Δ[0] : SSet.{v}) ⟶ simplicialRightCone K :=
  SSet.const (simplicialRightConeVertex K)

/-- The inclusion `{v}♯ ⟶ (K▷)♯` over `(K▷)♯`. -/
@[expose] def rightConePointSection :
    MarkedSSet.sharpDiagram (rightConePointMap K) ⟶
      MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)) :=
  Over.homMk (MarkedSSet.sharp.map (rightConePointMap K)) (by
    change MarkedSSet.sharp.map _ ≫ MarkedSSet.sharp.map (𝟙 _) = MarkedSSet.sharp.map _
    rw [MarkedSSet.sharp.map_id, Category.comp_id])

theorem markedAnodyne_rightConePointSection :
    MarkedSSet.markedAnodyne (rightConePointSection K).left := by
  have hb : rightConePointMap K = simplicialRightConePoint.app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  change MarkedSSet.markedAnodyne (MarkedSSet.sharp.map (rightConePointMap K))
  rw [hb]
  exact MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint K))

end ConePoint

/-- The first steps of the printed proof of HTT Corollary 3.3.3.2: for a cone
`p̄ : K▷ → Cat∞ᵒᵖ` with classifier pullback `X' → K▷`, the value `p̄(v)` of the cone at its
vertex maps to `Map♭_{K▷}({v}♯, X')`, the fiber of `X'` over the cone point. It is the
comparison of `p̄(v)` with the fiber of the evaluation fibration over `v`, followed by the
identifications of that fiber with the pullback of `X'` along the cone point, with sections of
that pullback over the point, and with sections of `X'` over `{v}♯`. It is a categorical
equivalence (`categoricalEquivalences_limitValueToConeVertexSections`). -/
def limitValueToConeVertexSections {K : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) :
    catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K)))) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (rightConePointMap K))
        (cartesianClassifierPullback pbar) : SSet.{u + 1}) :=
  eqToHom (congrArg (fun x ↦ (ambientMarkedValue x).obj)
      (evaluatedLabel_eq pbar (simplicialRightConeVertex K))).symm ≫
    valueToEvaluationVertexFiber pbar (simplicialRightConeVertex K) ≫
    (MarkedSSet.forget.mapIso ((Over.forget _).mapIso
      ((Over.pullback (MarkedSSet.sharp.map (rightConePointMap K))).mapIso
        (cartesianClassifierPullbackIso pbar)).symm)).hom ≫
    (MarkedSSet.forget.mapIso (MarkedSSet.markedMapOverPointIso
      ((Over.pullback (MarkedSSet.sharp.map (rightConePointMap K))).obj
        (cartesianClassifierPullback pbar))).symm).hom ≫
    (MarkedSSet.forget.mapIso (MarkedSSet.markedSectionPullbackIso (rightConePointMap K)
      (cartesianClassifierPullback pbar)).symm).hom

/-- The value of a cone at its vertex is categorically equivalent to the fiber of its
classifier pullback over the cone point. -/
theorem categoricalEquivalences_limitValueToConeVertexSections {K : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) :
    categoricalEquivalences (limitValueToConeVertexSections pbar) := by
  let v := simplicialRightConeVertex K
  let b := rightConePointMap K
  let Z := cartesianClassifierPullback pbar
  let W := (Over.pullback (MarkedSSet.sharp.map b)).obj Z
  let e₀ : catInfinity.lift (catInfinity.vertexEquiv (opObjEquiv (pbar.app (op ⦋0⦌) v))) ≅
      (ambientMarkedValue (evaluatedLabel pbar v)).obj :=
    eqToIso (congrArg (fun x ↦ (ambientMarkedValue x).obj) (evaluatedLabel_eq pbar v)).symm
  let i₁ := MarkedSSet.forget.mapIso ((Over.forget _).mapIso
    ((Over.pullback (MarkedSSet.sharp.map b)).mapIso (cartesianClassifierPullbackIso pbar)).symm)
  let i₂ := MarkedSSet.forget.mapIso (MarkedSSet.markedMapOverPointIso W).symm
  let i₃ := MarkedSSet.forget.mapIso (MarkedSSet.markedSectionPullbackIso b Z).symm
  have h₀ := categoricalEquivalences.of_isIso e₀.hom
  have h₁ := categoricalEquivalences.of_isIso i₁.hom
  have h₂ := categoricalEquivalences.of_isIso i₂.hom
  have h₃ := categoricalEquivalences.of_isIso i₃.hom
  exact categoricalEquivalences.comp_mem _ _ h₀ (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalence_valueToEvaluationVertexFiber pbar v)
    (categoricalEquivalences.comp_mem _ _ h₁ (categoricalEquivalences.comp_mem _ _ h₂ h₃)))

/-- HTT Corollary 3.3.3.2. Let `p : K → Cat∞ᵒᵖ` be a diagram and `X → K` a
naturally marked Cartesian fibration classified by `p`. For any limit of `p` in
`Cat∞`, given as a colimit cone `p̄ : K▷ → Cat∞ᵒᵖ` extending `p`, the value of
`p̄` at the cone point is categorically equivalent to the quasicategory
`Map♭_K(K♯, X♮)` of Cartesian sections. In particular the two are isomorphic in
the homotopy category `hCat∞`. -/
theorem exists_categoricalEquivalence_limit_cartesianSections
    {K : SSet.{u + 1}} (p : K ⟶ catInfinity.{u}.op) (X : MarkedSSetOver K)
    (hX : MarkedSSet.markedAnodyne.rlp X.hom) (hp : CartesianFibrationClassifiedBy X p)
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hpbar : simplicialRightConeDiagram.app K ≫ pbar = p)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K)))) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K)) X : SSet.{u + 1}),
      categoricalEquivalences f := by
  subst hpbar
  let ι := simplicialRightConeDiagram.app K
  let Z := cartesianClassifierPullback pbar
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp pbar
  -- HTT Proposition 3.3.3.1: restriction of sections from `K▷` to `K`.
  have hθ : categoricalEquivalences (MarkedSSet.markedSectionRestriction ι Z).hom :=
    (isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar Z hZ
      (Relation.EqvGen.refl _)).1 hlim
  -- Restriction to the cone point is a trivial Kan fibration.
  have hev := MarkedSSet.trivialKanFibrations_flatMapOverPrecomp (rightConePointSection K)
    (markedAnodyne_rightConePointSection K) hZ
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hev
  obtain ⟨sec, _, hsec, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hev
  have hsecE : categoricalEquivalences sec :=
    categoricalEquivalences.of_postcomp sec _ (categoricalEquivalence_of_rlp_monomorphisms hev)
      (hsec.symm ▸ categoricalEquivalences.id_mem _)
  -- The restricted classifier pullback is Cartesian equivalent to `X`.
  let T := cartesianClassifierTransport (ι ≫ pbar) X hX hp
  have hT := MarkedSSet.categoricalEquivalences_markedMapOverPostcomp
    (MarkedSSet.sharpDiagram (𝟙 K)) (cartesianClassifierPullback_rlp _) hX T
    (isCartesianEquivalence_cartesianClassifierTransport (ι ≫ pbar) X hX hp)
  let i₄ := (MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 K))).mapIso
    (cartesianClassifierPullbackRestrictionIso pbar)
  refine ⟨limitValueToConeVertexSections pbar ≫ sec ≫
      (MarkedSSet.markedSectionRestriction ι Z).hom ≫ i₄.hom ≫
        (MarkedSSet.markedMapOverPostcomp _ T).hom, ?_⟩
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_limitValueToConeVertexSections pbar)
    (categoricalEquivalences.comp_mem _ _ hsecE (categoricalEquivalences.comp_mem _ _ hθ
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso i₄.hom) hT)))

/-! ### Naturality

The printed proof identifies `lim(p)` with `Map♭_K(K♯, X♮)` through the two maps
`Map♭_K(K♯, X♮) ← Map♭_{K▷}((K▷)♯, X') → Map♭_{K▷}({v}♯, X')`, where `X' → K▷` is
classified by the limit cone. Both maps are strictly natural in `X'`, so the resulting
isomorphism in the homotopy category `hCat∞` (the localization of `SSet` at the categorical
equivalences) is natural in maps of fibrations over `K▷`. -/

namespace MarkedSSet

variable {A B S : SSet.{v}}

/-- Pre- and postcomposition on the slice mapping objects commute. -/
theorem markedMapOverPrecomp_comp_postcomp {X X' Y Y' : MarkedSSetOver S} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    markedMapOverPrecomp f Y ≫ markedMapOverPostcomp X g =
      markedMapOverPostcomp X' g ≫ markedMapOverPrecomp f Y' := by
  apply (markedMapOverEquiv X Y' _).injective
  apply Subtype.ext
  have hpre := markedMapOverEquiv_comp_precomp f Y (𝟙 (markedMapOver X' Y))
  have hpost := markedMapOverEquiv_comp_postcomp X' g (𝟙 (markedMapOver X' Y))
  rw [Category.id_comp] at hpre hpost
  rw [markedMapOverEquiv_comp_postcomp, hpre, markedMapOverEquiv_comp_precomp, hpost,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The identification of sections over `b` with sections of the pullback along `b` is
natural in the marked object. -/
theorem markedSectionPullbackIso_naturality (b : B ⟶ S) {Z Z' : MarkedSSetOver S}
    (φ : Z ⟶ Z') :
    (markedSectionPullbackIso b Z).hom ≫
        markedMapOverPostcomp _ ((Over.pullback (sharp.map b)).map φ) =
      markedMapOverPostcomp _ φ ≫ (markedSectionPullbackIso b Z').hom := by
  apply (markedMapOverEquiv _ _ _).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [markedMapOverEquiv_comp_postcomp, Category.assoc]
    have h₁ := markedSectionPullbackIso_family b Z (𝟙 _)
    have h₂ := markedSectionPullbackIso_family b Z' (markedMapOverPostcomp _ φ)
    rw [Category.id_comp] at h₁
    rw [h₂, ← Category.id_comp (markedMapOverPostcomp _ φ), markedMapOverEquiv_comp_postcomp,
      ← h₁, Category.assoc]
    congr 1
    simp
  · have h₁ := (markedMapOverEquiv _ _ _
      ((markedSectionPullbackIso b Z).hom ≫
        markedMapOverPostcomp _ ((Over.pullback (sharp.map b)).map φ))).2
    have h₂ := (markedMapOverEquiv _ _ _
      (markedMapOverPostcomp _ φ ≫ (markedSectionPullbackIso b Z').hom)).2
    exact h₁.trans h₂.symm

/-- Restriction of sections along `i` is natural in the marked object. -/
theorem markedSectionRestriction_naturality (i : A ⟶ B) {Z Z' : MarkedSSetOver B}
    (φ : Z ⟶ Z') :
    markedSectionRestriction i Z ≫
        markedMapOverPostcomp _ ((Over.pullback (sharp.map i)).map φ) =
      markedMapOverPostcomp _ φ ≫ markedSectionRestriction i Z' := by
  rw [markedSectionRestriction, markedSectionRestriction, Category.assoc,
    markedSectionPullbackIso_naturality, ← Category.assoc, markedMapOverPrecomp_comp_postcomp,
    Category.assoc]

end MarkedSSet

section Naturality

variable (K : SSet.{v})

/-- Condition (2) of HTT Proposition 3.3.3.1 together with fibrancy: a marked Cartesian
fibrant object over `K▷` whose Cartesian sections restrict to `K` by a categorical
equivalence. By HTT Proposition 3.3.3.1 these are the fibrations classified by limit
cones (`limitSectionCondition_of_isLimitDiagram`). -/
@[expose] def LimitSectionCondition : ObjectProperty (MarkedSSetOver (simplicialRightCone K)) :=
  fun Z ↦ MarkedSSet.markedAnodyne.rlp Z.hom ∧
    categoricalEquivalences
      (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z).hom

/-- The full subcategory of `(Set⁺_Δ)/(K▷)♯` on the objects satisfying
`LimitSectionCondition`, with all maps over `K▷` as morphisms. -/
abbrev LimitSectionFibrations := (LimitSectionCondition K).FullSubcategory

/-- `X' ↦ Map♭_{K▷}((K▷)♯, X')`. -/
def coneSectionsFunctor : LimitSectionFibrations K ⥤ SSet.{v} :=
  (LimitSectionCondition K).ι ⋙
    MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K)))

/-- `X' ↦ Map♭_{K▷}({v}♯, X')`, the fiber of `X'` over the cone point
(`MarkedSSet.markedSectionPullbackIso` and `MarkedSSet.markedMapOverPointIso`). For the
classifier pullback of a cone `p̄` it is categorically equivalent to the value `p̄(v)` of the
cone at its vertex, i.e. `lim(p)`, through `limitValueToConeVertexSections`. -/
def coneVertexSectionsFunctor : LimitSectionFibrations K ⥤ SSet.{v} :=
  (LimitSectionCondition K).ι ⋙ MarkedSSet.flatMapOverFunctor
    (MarkedSSet.sharpDiagram (rightConePointMap K))

/-- `X' ↦ Map♭_K(K♯, X' ×_{K▷} K)`, the Cartesian sections of the restriction to `K`. -/
def restrictedSectionsFunctor : LimitSectionFibrations K ⥤ SSet.{v} :=
  (LimitSectionCondition K).ι ⋙
    Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K)) ⋙
      MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 K))

/-- Evaluation at the cone point, `Map♭_{K▷}((K▷)♯, X') → Map♭_{K▷}({v}♯, X')`. -/
def coneVertexEvaluation : coneSectionsFunctor K ⟶ coneVertexSectionsFunctor K where
  app Z := MarkedSSet.flatMapOverPrecomp (rightConePointSection K) Z.obj
  naturality _ _ φ := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.markedMapOverPrecomp_comp_postcomp (rightConePointSection K) φ.hom).symm

/-- Restriction to `K`, `Map♭_{K▷}((K▷)♯, X') → Map♭_K(K♯, X' ×_{K▷} K)`. -/
def coneSectionRestriction : coneSectionsFunctor K ⟶ restrictedSectionsFunctor K where
  app Z := (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z.obj).hom
  naturality _ _ φ := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.markedSectionRestriction_naturality (simplicialRightConeDiagram.app K) φ.hom).symm

/-! Unfolding equations for the functors and transformations above, usable from importing
modules (the definitions themselves stay unexposed). -/

theorem coneSectionsFunctor_obj (Z : LimitSectionFibrations K) :
    (coneSectionsFunctor K).obj Z =
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K))) Z.obj :
        SSet.{v}) :=
  by rfl

theorem coneVertexSectionsFunctor_obj (Z : LimitSectionFibrations K) :
    (coneVertexSectionsFunctor K).obj Z =
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (rightConePointMap K)) Z.obj : SSet.{v}) :=
  by rfl

theorem restrictedSectionsFunctor_obj (Z : LimitSectionFibrations K) :
    (restrictedSectionsFunctor K).obj Z =
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K))
        ((Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).obj Z.obj) :
        SSet.{v}) :=
  by rfl

/-! The morphism actions, as equalities of arrows (as for the components below) and, through
the object equations, as equalities of morphisms. They identify the naturality squares of
`limitSectionsNatIso` with postcomposition of sections. -/

theorem coneSectionsFunctor_map {Z Z' : LimitSectionFibrations K} (φ : Z ⟶ Z') :
    Arrow.mk ((coneSectionsFunctor K).map φ) =
      Arrow.mk (MarkedSSet.markedMapOverPostcomp
        (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K))) φ.hom).hom :=
  by rfl

theorem coneVertexSectionsFunctor_map {Z Z' : LimitSectionFibrations K} (φ : Z ⟶ Z') :
    Arrow.mk ((coneVertexSectionsFunctor K).map φ) =
      Arrow.mk (MarkedSSet.markedMapOverPostcomp
        (MarkedSSet.sharpDiagram (rightConePointMap K)) φ.hom).hom :=
  by rfl

theorem restrictedSectionsFunctor_map {Z Z' : LimitSectionFibrations K} (φ : Z ⟶ Z') :
    Arrow.mk ((restrictedSectionsFunctor K).map φ) =
      Arrow.mk (MarkedSSet.markedMapOverPostcomp (MarkedSSet.sharpDiagram (𝟙 K))
        ((Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).map
          φ.hom)).hom :=
  by rfl

@[simp]
theorem coneSectionsFunctor_map_eq {Z Z' : LimitSectionFibrations K} (φ : Z ⟶ Z') :
    (coneSectionsFunctor K).map φ =
      eqToHom (coneSectionsFunctor_obj K Z) ≫
        (MarkedSSet.markedMapOverPostcomp
          (MarkedSSet.sharpDiagram (𝟙 (simplicialRightCone K))) φ.hom).hom ≫
        eqToHom (coneSectionsFunctor_obj K Z').symm := by
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (coneSectionsFunctor_map K φ)
  exact h

@[simp]
theorem coneVertexSectionsFunctor_map_eq {Z Z' : LimitSectionFibrations K} (φ : Z ⟶ Z') :
    (coneVertexSectionsFunctor K).map φ =
      eqToHom (coneVertexSectionsFunctor_obj K Z) ≫
        (MarkedSSet.markedMapOverPostcomp
          (MarkedSSet.sharpDiagram (rightConePointMap K)) φ.hom).hom ≫
        eqToHom (coneVertexSectionsFunctor_obj K Z').symm := by
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (coneVertexSectionsFunctor_map K φ)
  exact h

@[simp]
theorem restrictedSectionsFunctor_map_eq {Z Z' : LimitSectionFibrations K} (φ : Z ⟶ Z') :
    (restrictedSectionsFunctor K).map φ =
      eqToHom (restrictedSectionsFunctor_obj K Z) ≫
        (MarkedSSet.markedMapOverPostcomp (MarkedSSet.sharpDiagram (𝟙 K))
          ((Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).map
            φ.hom)).hom ≫
        eqToHom (restrictedSectionsFunctor_obj K Z').symm := by
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (restrictedSectionsFunctor_map K φ)
  exact h

/-- The component of `coneVertexEvaluation` is precomposition with the cone point inclusion
(stated as an equality of arrows, since its endpoints are only propositionally the `Map♭`
objects outside this module). -/
theorem coneVertexEvaluation_app (Z : LimitSectionFibrations K) :
    Arrow.mk ((coneVertexEvaluation K).app Z) =
      Arrow.mk (MarkedSSet.flatMapOverPrecomp (rightConePointSection K) Z.obj) :=
  by rfl

/-- The component of `coneSectionRestriction` is restriction of Cartesian sections to `K`. -/
theorem coneSectionRestriction_app (Z : LimitSectionFibrations K) :
    Arrow.mk ((coneSectionRestriction K).app Z) =
      Arrow.mk (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z.obj).hom :=
  by rfl

theorem categoricalEquivalences_coneVertexEvaluation (Z : LimitSectionFibrations K) :
    categoricalEquivalences ((coneVertexEvaluation K).app Z) := by
  have h := MarkedSSet.trivialKanFibrations_flatMapOverPrecomp (rightConePointSection K)
    (markedAnodyne_rightConePointSection K) Z.property.1
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact categoricalEquivalence_of_rlp_monomorphisms h

theorem categoricalEquivalences_coneSectionRestriction (Z : LimitSectionFibrations K) :
    categoricalEquivalences ((coneSectionRestriction K).app Z) :=
  Z.property.2

/-- HTT Corollary 3.3.3.2, naturality. The isomorphism in `hCat∞` between the fiber over the
cone point and the Cartesian sections over `K`, given by the inverse of evaluation at the
cone point followed by restriction to `K`, is natural in maps of fibrations over `K▷`. -/
def limitSectionsNatIso :
    coneVertexSectionsFunctor K ⋙ categoricalEquivalences.Q ≅
      restrictedSectionsFunctor K ⋙ categoricalEquivalences.Q :=
  NatIso.ofComponents
    (fun Z ↦ (Localization.isoOfHom categoricalEquivalences.Q categoricalEquivalences _
        (categoricalEquivalences_coneVertexEvaluation K Z)).symm ≪≫
      Localization.isoOfHom categoricalEquivalences.Q categoricalEquivalences _
        (categoricalEquivalences_coneSectionRestriction K Z))
    (fun {Z Z'} φ ↦ by
      let Q := categoricalEquivalences.Q (C := SSet.{v})
      let e := Localization.isoOfHom Q categoricalEquivalences _
        (categoricalEquivalences_coneVertexEvaluation K Z)
      let e' := Localization.isoOfHom Q categoricalEquivalences _
        (categoricalEquivalences_coneVertexEvaluation K Z')
      have hev : e.hom ≫ Q.map ((coneVertexSectionsFunctor K).map φ) =
          Q.map ((coneSectionsFunctor K).map φ) ≫ e'.hom := by
        change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
        rw [← Q.map_comp, ← Q.map_comp, (coneVertexEvaluation K).naturality]
      have hres := congrArg Q.map ((coneSectionRestriction K).naturality φ)
      simp only [Functor.map_comp] at hres
      change Q.map ((coneVertexSectionsFunctor K).map φ) ≫ e'.inv ≫
          Q.map ((coneSectionRestriction K).app Z') =
        (e.inv ≫ Q.map ((coneSectionRestriction K).app Z)) ≫
          Q.map ((restrictedSectionsFunctor K).map φ)
      rw [Category.assoc, ← hres, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, hev, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])

/-- The component of `limitSectionsNatIso` is characterized by evaluation at the cone point
and restriction to `K`. -/
theorem limitSectionsNatIso_hom_app (Z : LimitSectionFibrations K) :
    categoricalEquivalences.Q.map ((coneVertexEvaluation K).app Z) ≫
        (limitSectionsNatIso K).hom.app Z =
      categoricalEquivalences.Q.map ((coneSectionRestriction K).app Z) := by
  change _ ≫ (Localization.isoOfHom categoricalEquivalences.Q categoricalEquivalences _
    (categoricalEquivalences_coneVertexEvaluation K Z)).inv ≫ _ = _
  rw [← Category.assoc]
  erw [Localization.isoOfHom_hom_inv_id]
  rw [Category.id_comp]
  rfl

end Naturality

/-- By HTT Proposition 3.3.3.1, a fibrant object over `K▷` classified by a limit cone in
`Cat∞` satisfies `LimitSectionCondition`, so it is an object of `LimitSectionFibrations`. -/
theorem limitSectionCondition_of_isLimitDiagram {K : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver (simplicialRightCone K))
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z pbar)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) :
    LimitSectionCondition K Z :=
  ⟨hZ, (isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction pbar Z hZ hp).1 hlim⟩

/-- The classifier pullback of a limit cone, as an object of `LimitSectionFibrations`. -/
@[expose] def limitConeFibration {K : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) : LimitSectionFibrations K :=
  ⟨cartesianClassifierPullback pbar, limitSectionCondition_of_isLimitDiagram pbar _
    (cartesianClassifierPullback_rlp pbar) (Relation.EqvGen.refl _) hlim⟩

/-- HTT Corollary 3.3.3.2, the identification of the limit with the value at the cone point.
For a limit cone `p̄ : K▷ → Cat∞ᵒᵖ` with classifier pullback `X' → K▷`, the isomorphism in
`hCat∞` from `p̄(v)` to `Map♭_K(K♯, X' ×_{K▷} K)` given by
`limitValueToConeVertexSections` followed by the component of `limitSectionsNatIso` at `X'`
(`limitValueSectionsIso_hom`). -/
def limitValueSectionsIso {K : SSet.{u + 1}} (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) :
    categoricalEquivalences.Q.obj (catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K))))) ≅
      categoricalEquivalences.Q.obj (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K))
        ((Over.pullback (MarkedSSet.sharp.map (simplicialRightConeDiagram.app K))).obj
          (cartesianClassifierPullback pbar)) : SSet.{u + 1}) :=
  Localization.isoOfHom categoricalEquivalences.Q categoricalEquivalences _
      (categoricalEquivalences_limitValueToConeVertexSections pbar) ≪≫
    (limitSectionsNatIso K).app (limitConeFibration pbar hlim)

theorem limitValueSectionsIso_hom {K : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) :
    (limitValueSectionsIso pbar hlim).hom =
      categoricalEquivalences.Q.map (limitValueToConeVertexSections pbar) ≫
        eqToHom (congrArg categoricalEquivalences.Q.obj
          (coneVertexSectionsFunctor_obj K (limitConeFibration pbar hlim)).symm) ≫
        (limitSectionsNatIso K).hom.app (limitConeFibration pbar hlim) ≫
        eqToHom (congrArg categoricalEquivalences.Q.obj
          (restrictedSectionsFunctor_obj K (limitConeFibration pbar hlim))) := by
  change _ = _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _
  exact (congrArg (fun g ↦ categoricalEquivalences.Q.map (limitValueToConeVertexSections pbar) ≫ g)
    ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- HTT Corollary 3.3.3.2 in the homotopy category `hCat∞`, through the naturality
isomorphism: for `X → K` classified by `p` and a limit cone `p̄` extending `p`,
`limitValueSectionsIso` followed by the Cartesian equivalence from the restricted classifier
pullback to `X` identifies `lim(p) = p̄(v)` with `Map♭_K(K♯, X♮)`. -/
def limitCartesianSectionsIso {K : SSet.{u + 1}} (p : K ⟶ catInfinity.{u}.op)
    (X : MarkedSSetOver K) (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (hp : CartesianFibrationClassifiedBy X p)
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hpbar : simplicialRightConeDiagram.app K ≫ pbar = p)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar)) :
    categoricalEquivalences.Q.obj (catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K))))) ≅
      categoricalEquivalences.Q.obj
        (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K)) X : SSet.{u + 1}) :=
  limitValueSectionsIso pbar hlim ≪≫
    Localization.isoOfHom categoricalEquivalences.Q categoricalEquivalences _
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso
        ((MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 K))).map
          (cartesianClassifierPullbackRestrictionIso pbar).hom))
        (MarkedSSet.categoricalEquivalences_markedMapOverPostcomp
          (MarkedSSet.sharpDiagram (𝟙 K)) (cartesianClassifierPullback_rlp _) hX
          (cartesianClassifierTransport _ X hX (hpbar ▸ hp))
          (isCartesianEquivalence_cartesianClassifierTransport _ X hX (hpbar ▸ hp))))

/-- `IsLimitDiagram` is invariant under postcomposition with an isomorphism of the target. -/
theorem isLimitDiagram_comp_iso_iff {K X Y : SSet.{u}} (e : X ≅ Y)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    IsLimitDiagram (f ≫ e.hom) ↔ IsLimitDiagram f := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let p' := p ≫ e.hom
  have hp_eq : p' ≫ e.inv = p := by
    dsimp only [p']; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hEqTo : ∀ {q₁ q₂ : K ⟶ X} (h : q₁ = q₂) {T : SSet.{u}}
      (m : T ⟶ simplicialOvercategory q₁),
      (simplicialOvercategoryHomEquiv q₂ T
        (m ≫ (eqToIso (congrArg simplicialOvercategory h)).hom)).val =
        (simplicialOvercategoryHomEquiv q₁ T m).val := by
    rintro q₁ _ rfl T m; simp
  let iso : simplicialOvercategory p ≅ simplicialOvercategory p' :=
    { hom := simplicialOvercategoryPostcomp p e.hom
      inv := simplicialOvercategoryPostcomp p' e.inv ≫
        (eqToIso (congrArg simplicialOvercategory hp_eq)).hom
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv p _).injective
        apply Subtype.ext
        rw [← Category.assoc, hEqTo hp_eq, simplicialOvercategoryHomEquiv_postcomp,
          ← Category.id_comp (simplicialOvercategoryPostcomp p e.hom),
          simplicialOvercategoryHomEquiv_postcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv p' _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_postcomp, hEqTo hp_eq,
          ← Category.id_comp (simplicialOvercategoryPostcomp p' e.inv),
          simplicialOvercategoryHomEquiv_postcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let c : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩
  let c' : (simplicialOvercategory p') _⦋0⦌ := (simplicialOvercategoryVertexEquiv p').symm
    ⟨f ≫ e.hom, (Category.assoc _ _ _).symm⟩
  have hApp : iso.hom.app (op ⦋0⦌) c = c' := by
    apply (simplicialOvercategoryVertexEquiv p').injective
    apply Subtype.ext
    dsimp only [iso, c, c']
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hLim' : ∀ (q : K ⟶ Y) (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom = q),
      IsInfinityLimit (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom)
        ((simplicialOvercategoryVertexEquiv _).symm ⟨f ≫ e.hom, rfl⟩) ↔
      IsInfinityLimit q ((simplicialOvercategoryVertexEquiv q).symm ⟨f ≫ e.hom, hq⟩) := by
    rintro _ rfl; rfl
  change IsInfinityLimit (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f ≫ e.hom) _ ↔ _
  rw [hLim' p' (Category.assoc _ _ _).symm]
  change IsFinal (simplicialOvercategory p') c' ↔ IsFinal (simplicialOvercategory p) c
  rw [← hApp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso iso⟩
  have h' := h.map_iso iso.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) c
  change iso.inv.app (op ⦋0⦌) (iso.hom.app (op ⦋0⦌) c) = c at he
  rwa [Iso.symm_hom, he] at h'

/-- The limit condition of HTT Corollary 3.3.3.2 phrased in `Cat∞` itself: the opposite of a
cocone `K▷ → Cat∞ᵒᵖ`, read in `Cat∞` through `(Cat∞ᵒᵖ)ᵒᵖ ≅ Cat∞`, is a limit diagram exactly
when the cocone's opposite is a limit diagram in `(Cat∞ᵒᵖ)ᵒᵖ`. -/
theorem isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff {K : SSet.{u + 1}}
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) :
    IsLimitDiagram (oppositeCoconeDiagram pbar ≫
        (SSet.opFunctorCompOpFunctorIso.app catInfinity.{u}).hom) ↔
      IsLimitDiagram (oppositeCoconeDiagram pbar) :=
  isLimitDiagram_comp_iso_iff _ _

/-- HTT Corollary 3.3.3.2 with the limit cone given in `Cat∞` itself. -/
theorem exists_categoricalEquivalence_limit_cartesianSections_of_catInfinity
    {K : SSet.{u + 1}} (p : K ⟶ catInfinity.{u}.op) (X : MarkedSSetOver K)
    (hX : MarkedSSet.markedAnodyne.rlp X.hom) (hp : CartesianFibrationClassifiedBy X p)
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (hpbar : simplicialRightConeDiagram.app K ≫ pbar = p)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar ≫
      (SSet.opFunctorCompOpFunctorIso.app catInfinity.{u}).hom)) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex K)))) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 K)) X : SSet.{u + 1}),
      categoricalEquivalences f :=
  exists_categoricalEquivalence_limit_cartesianSections p X hX hp pbar hpbar
    ((isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff pbar).1 hlim)

end

end HigherToposTheory
