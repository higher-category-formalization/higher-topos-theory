module

public import HigherToposTheory.Chapter7.ProductFinalBoundaryWedge
public import HigherToposTheory.Chapter7.ProductLeftExactComparison
public import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
public import HigherToposTheory.Chapter5.DiagonalCofinal
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.InternalHomPushout
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

import all HigherToposTheory.Chapter5.AdjointFunctorPairings
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# From the wedge to the product of left exact functor categories

In the proof of [HTT Lemma 7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783)
(printed p. 765) the comparison functor `[C × D, X] → [C, X] × [D, X]` is factored through
functors on the wedge `W = ({1_C} × D) ∪ (C × {1_D}) ⊆ C × D`. This file treats the last
step of that factorization.

* `isPushout_productWedge`: `W` is the pushout of `C ← Δ⁰ → D` along the final vertices.
  Hence `Fun(W, X) = Fun(C, X) ×_{Fun(Δ⁰, X)} Fun(D, X)`.
* `wedgeLeftExactFunctors c₀ d₀ X ⊆ Fun(W, X)` consists of the functors whose restrictions to
  `C × {d₀}` and `{c₀} × D` are left exact, and `wedgeLeftExactRestriction` is the
  restriction `Fun(W, X)' → [C, X] × [D, X]`.
* **`categoricalEquivalences_wedgeLeftExactRestriction`**: this restriction is a categorical
  equivalence when `C` and `D` admit finite limits and `X` has a final object. The fibre
  product over the contractible Kan complex of final objects of `X` is compared with the
  product, using the homotopy invariance of pullbacks along isofibrations
  (`categoricalEquivalences_of_pullbackMap`).
* `productWedgeRestriction : [C × D, X] → Fun(W, X)'` and
  `productWedgeRestriction_comp_wedgeLeftExactRestriction`: the comparison functor
  `productLeftExactRestriction` of HTT Lemma 7.3.3.5 factors through `Fun(W, X)'`, so it is a
  categorical equivalence iff `productWedgeRestriction` is
  (`categoricalEquivalences_productLeftExactRestriction_iff`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (IsFinal pointCotensorNatIso pointCotensorNatIso_hom_app)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Generalities -/

/-- The standard `0`-simplex has a unique `n`-simplex for every `n`. -/
theorem stdSimplex_zero_eq {n : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj n) : a = b := by
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

theorem yonedaEquiv_symm_eq_const' {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm x = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

theorem const_eq_comp_yonedaEquiv_symm {A X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.const x : A ⟶ X) = stdSimplex.isTerminalObj₀.from A ≫ SSet.yonedaEquiv.symm x := by
  rw [yonedaEquiv_symm_eq_const', SSet.comp_const]

theorem prod_inf_prod' {X Y : SSet.{u}} (A A' : X.Subcomplex) (B B' : Y.Subcomplex) :
    A.prod B ⊓ A'.prod B' = (A ⊓ A').prod (B ⊓ B') := by
  ext n x
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
  · rintro ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
    exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩

instance {C D : SSet.{u}} (d : D _⦋0⦌) : Mono (productSliceLeft C d) :=
  mono_of_mono_fac (CartesianMonoidalCategory.lift_fst (𝟙 C) (SSet.const d))

instance {C D : SSet.{u}} (c : C _⦋0⦌) : Mono (productSliceRight c D) :=
  mono_of_mono_fac (CartesianMonoidalCategory.lift_snd (SSet.const c) (𝟙 D))

theorem range_productSliceLeft (C : SSet.{u}) {D : SSet.{u}} (d : D _⦋0⦌) :
    Subcomplex.range (productSliceLeft C d) = (⊤ : C.Subcomplex).prod (vertexSubcomplex d) := by
  ext n ⟨x, y⟩
  constructor
  · rintro ⟨a, h⟩
    have h₁ : a = x := congrArg Prod.fst h
    have h₂ : (SSet.const d : C ⟶ D).app n a = y := congrArg Prod.snd h
    subst h₁
    refine ⟨trivial, (stdSimplex.isTerminalObj₀.from C).app n a, ?_⟩
    rw [← h₂, const_eq_comp_yonedaEquiv_symm]
    rfl
  · rintro ⟨-, s, hs⟩
    change (SSet.yonedaEquiv.symm d).app n s = y at hs
    refine ⟨x, Prod.ext rfl ?_⟩
    change (SSet.const d : C ⟶ D).app n x = y
    rw [const_eq_comp_yonedaEquiv_symm]
    change (SSet.yonedaEquiv.symm d).app n ((stdSimplex.isTerminalObj₀.from C).app n x) = y
    rw [stdSimplex_zero_eq ((stdSimplex.isTerminalObj₀.from C).app n x) s, hs]

theorem range_productSliceRight {C : SSet.{u}} (c : C _⦋0⦌) (D : SSet.{u}) :
    Subcomplex.range (productSliceRight c D) = (vertexSubcomplex c).prod (⊤ : D.Subcomplex) := by
  ext n ⟨x, y⟩
  constructor
  · rintro ⟨a, h⟩
    have h₁ : (SSet.const c : D ⟶ C).app n a = x := congrArg Prod.fst h
    have h₂ : a = y := congrArg Prod.snd h
    subst h₂
    refine ⟨⟨(stdSimplex.isTerminalObj₀.from D).app n a, ?_⟩, trivial⟩
    rw [← h₁, const_eq_comp_yonedaEquiv_symm]
    rfl
  · rintro ⟨⟨s, hs⟩, -⟩
    change (SSet.yonedaEquiv.symm c).app n s = x at hs
    refine ⟨y, Prod.ext ?_ rfl⟩
    change (SSet.const c : D ⟶ C).app n y = x
    rw [const_eq_comp_yonedaEquiv_symm]
    change (SSet.yonedaEquiv.symm c).app n ((stdSimplex.isTerminalObj₀.from D).app n y) = x
    rw [stdSimplex_zero_eq ((stdSimplex.isTerminalObj₀.from D).app n y) s, hs]

theorem range_yonedaEquiv_symm_comp_productSliceLeft {C D : SSet.{u}} (c : C _⦋0⦌)
    (d : D _⦋0⦌) :
    Subcomplex.range (SSet.yonedaEquiv.symm c ≫ productSliceLeft C d) =
      (vertexSubcomplex c).prod (vertexSubcomplex d) := by
  ext n ⟨x, y⟩
  constructor
  · rintro ⟨a, h⟩
    have h₁ : (SSet.yonedaEquiv.symm c).app n a = x := congrArg Prod.fst h
    have h₂ : (SSet.const d : C ⟶ D).app n ((SSet.yonedaEquiv.symm c).app n a) = y :=
      congrArg Prod.snd h
    refine ⟨⟨a, h₁⟩, ⟨(stdSimplex.isTerminalObj₀.from C).app n
      ((SSet.yonedaEquiv.symm c).app n a), ?_⟩⟩
    rw [← h₂, const_eq_comp_yonedaEquiv_symm]
    rfl
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    change (SSet.yonedaEquiv.symm d).app n t = y at ht
    refine ⟨s, Prod.ext hs ?_⟩
    change (SSet.const d : C ⟶ D).app n ((SSet.yonedaEquiv.symm c).app n s) = y
    rw [const_eq_comp_yonedaEquiv_symm]
    change (SSet.yonedaEquiv.symm d).app n
      ((stdSimplex.isTerminalObj₀.from C).app n ((SSet.yonedaEquiv.symm c).app n s)) = y
    rw [stdSimplex_zero_eq ((stdSimplex.isTerminalObj₀.from C).app n _) t, ht]

theorem productSliceLeft_le_productWedge {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    Subcomplex.range (productSliceLeft C d₀) ≤ productWedge c₀ d₀ := by
  rw [range_productSliceLeft]
  exact le_sup_right

theorem productSliceRight_le_productWedge {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    Subcomplex.range (productSliceRight c₀ D) ≤ productWedge c₀ d₀ := by
  rw [range_productSliceRight]
  exact le_sup_left

/-- The inclusion `C ≃ C × {d₀} ⊆ W` of the first leg of the wedge. -/
abbrev wedgeInl {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    C ⟶ (productWedge c₀ d₀ : SSet.{u}) :=
  (productWedge c₀ d₀).lift (productSliceLeft C d₀) (productSliceLeft_le_productWedge c₀ d₀)

/-- The inclusion `D ≃ {c₀} × D ⊆ W` of the second leg of the wedge. -/
abbrev wedgeInr {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    D ⟶ (productWedge c₀ d₀ : SSet.{u}) :=
  (productWedge c₀ d₀).lift (productSliceRight c₀ D) (productSliceRight_le_productWedge c₀ d₀)

/-- **The wedge is a pushout.** `({c₀} × D) ∪ (C × {d₀})` is the pushout of
`C ← Δ⁰ → D` along `c₀` and `d₀`. -/
theorem isPushout_productWedge {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    IsPushout (SSet.yonedaEquiv.symm c₀ : (Δ[0] : SSet.{u}) ⟶ C) (SSet.yonedaEquiv.symm d₀)
      (wedgeInl c₀ d₀) (wedgeInr c₀ d₀) := by
  have w : CommSq (SSet.yonedaEquiv.symm c₀ : (Δ[0] : SSet.{u}) ⟶ C) (SSet.yonedaEquiv.symm d₀)
      (productSliceLeft C d₀) (productSliceRight c₀ D) := ⟨by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst, Category.comp_id, SSet.comp_const,
        yonedaEquiv_symm_eq_const']
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.comp_const,
        yonedaEquiv_symm_eq_const']⟩
  have hsup : Subcomplex.range (productSliceLeft C d₀) ⊔ Subcomplex.range (productSliceRight c₀ D) =
      productWedge c₀ d₀ := by
    rw [range_productSliceLeft, range_productSliceRight, sup_comm]
  have hinf : Subcomplex.range (productSliceLeft C d₀) ⊓ Subcomplex.range (productSliceRight c₀ D) =
      Subcomplex.range (SSet.yonedaEquiv.symm c₀ ≫ productSliceLeft C d₀) := by
    rw [range_productSliceLeft, range_productSliceRight,
      range_yonedaEquiv_symm_comp_productSliceLeft, prod_inf_prod', top_inf_eq, inf_top_eq]
  exact Subcomplex.isPushout_of_range_sup_inf w hsup hinf

/-- Lifting properties descend along a monomorphism of the target. -/
theorem hasLiftingProperty_of_comp_mono {A B X Y Z : SSet.{u}} (j : A ⟶ B) (p : X ⟶ Y)
    (i : Y ⟶ Z) [Mono i] [HasLiftingProperty j (p ≫ i)] : HasLiftingProperty j p := by
  constructor
  intro f g sq
  have sq' : CommSq f j (p ≫ i) (g ≫ i) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  have : sq'.HasLift := inferInstance
  obtain ⟨l⟩ := this.exists_lift
  exact CommSq.HasLift.mk' ⟨l.l, l.fac_left, (cancel_mono i).1 (by rw [Category.assoc, l.fac_right])⟩

theorem quasicategoryIsofibrations_of_comp_mono {X Y Z : SSet.{u}} (p : X ⟶ Y) (i : Y ⟶ Z)
    [Mono i] (h : quasicategoryIsofibrations (p ≫ i)) : quasicategoryIsofibrations p := by
  rw [quasicategoryIsofibrations_iff] at h ⊢
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨(SSet.innerFibration_iff _).2 fun _ _ j hj ↦ ?_,
    hasLiftingProperty_of_comp_mono _ p i⟩
  have := (SSet.innerFibration_iff _).1 h₁ j hj
  exact hasLiftingProperty_of_comp_mono j p i

theorem range_preimage_inf_ι_comp_le_left {P A B : SSet.{u}} (πA : P ⟶ A) (πB : P ⟶ B)
    (LA : A.Subcomplex) (LB : B.Subcomplex) :
    Subcomplex.range ((LA.preimage πA ⊓ LB.preimage πB).ι ≫ πA) ≤ LA := by
  rintro n _ ⟨x, rfl⟩
  exact x.2.1

theorem range_preimage_inf_ι_comp_le_right {P A B : SSet.{u}} (πA : P ⟶ A) (πB : P ⟶ B)
    (LA : A.Subcomplex) (LB : B.Subcomplex) :
    Subcomplex.range ((LA.preimage πA ⊓ LB.preimage πB).ι ≫ πB) ≤ LB := by
  rintro n _ ⟨x, rfl⟩
  exact x.2.2

/-- **Restricting a pullback square to subcomplexes.** If `P = A ×_S B` and `LA ⊆ A`,
`LB ⊆ B` map into `LS ⊆ S`, then `LA ×_{LS} LB` is the subcomplex of `P` of simplices
whose projections lie in `LA` and `LB`. -/
theorem isPullback_restrict {P A B S : SSet.{u}} {πA : P ⟶ A} {πB : P ⟶ B} {g : A ⟶ S}
    {f : B ⟶ S} (sq : IsPullback πA πB g f) (LA : A.Subcomplex) (LB : B.Subcomplex)
    (LS : S.Subcomplex) (hg : Subcomplex.range (LA.ι ≫ g) ≤ LS)
    (hf : Subcomplex.range (LB.ι ≫ f) ≤ LS) :
    IsPullback
      (Subcomplex.lift ((LA.preimage πA ⊓ LB.preimage πB).ι ≫ πA)
        (range_preimage_inf_ι_comp_le_left πA πB LA LB))
      (Subcomplex.lift ((LA.preimage πA ⊓ LB.preimage πB).ι ≫ πB)
        (range_preimage_inf_ι_comp_le_right πA πB LA LB))
      (Subcomplex.lift (LA.ι ≫ g) hg) (Subcomplex.lift (LB.ι ≫ f) hf) := by
  let P' := LA.preimage πA ⊓ LB.preimage πB
  have hcomm : Subcomplex.lift (P'.ι ≫ πA) (range_preimage_inf_ι_comp_le_left πA πB LA LB) ≫
      Subcomplex.lift (LA.ι ≫ g) hg =
      Subcomplex.lift (P'.ι ≫ πB) (range_preimage_inf_ι_comp_le_right πA πB LA LB) ≫
        Subcomplex.lift (LB.ι ≫ f) hf := by
    apply (cancel_mono LS.ι).1
    simp only [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, sq.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) fun s ↦ ?_)
  have hs : (s.fst ≫ LA.ι) ≫ g = (s.snd ≫ LB.ι) ≫ f := by
    have := congrArg (· ≫ LS.ι) s.condition
    simpa only [Category.assoc, Subcomplex.lift_ι] using this
  let l₀ : s.pt ⟶ P := sq.lift _ _ hs
  have hl₀A : l₀ ≫ πA = s.fst ≫ LA.ι := sq.lift_fst _ _ hs
  have hl₀B : l₀ ≫ πB = s.snd ≫ LB.ι := sq.lift_snd _ _ hs
  let l : s.pt ⟶ (P' : SSet.{u}) := Subcomplex.lift l₀ (by
    rintro n _ ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · change πA.app n (l₀.app n z) ∈ LA.obj n
      rw [← NatTrans.comp_app_apply, hl₀A]
      exact (s.fst.app n z).2
    · change πB.app n (l₀.app n z) ∈ LB.obj n
      rw [← NatTrans.comp_app_apply, hl₀B]
      exact (s.snd.app n z).2)
  have hl : l ≫ P'.ι = l₀ := Subcomplex.lift_ι _ _
  refine ⟨l, ?_, ?_, ?_⟩
  · apply (cancel_mono LA.ι).1
    simp only [PullbackCone.mk_fst, Category.assoc, Subcomplex.lift_ι]
    rw [← Category.assoc, hl, hl₀A]
  · apply (cancel_mono LB.ι).1
    simp only [PullbackCone.mk_snd, Category.assoc, Subcomplex.lift_ι]
    rw [← Category.assoc, hl, hl₀B]
  · intro m hm₁ hm₂
    have h₁ := congrArg (· ≫ LA.ι) hm₁
    have h₂ := congrArg (· ≫ LB.ι) hm₂
    simp only [PullbackCone.mk_fst, PullbackCone.mk_snd, Category.assoc,
      Subcomplex.lift_ι] at h₁ h₂
    apply (cancel_mono P'.ι).1
    rw [hl]
    apply sq.hom_ext
    · rw [hl₀A, Category.assoc, h₁]
    · rw [hl₀B, Category.assoc, h₂]

private theorem functorDiagonal_comp_pointCotensorNatIso_hom (X : SSet.{u}) :
    functorDiagonal (Δ[0] : SSet.{u}) X ≫ pointCotensorNatIso.hom.app X = 𝟙 X := by
  rw [pointCotensorNatIso_hom_app, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    Category.comp_id]
  have h : lift (functorDiagonal (Δ[0] : SSet.{u}) X ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (functorDiagonal (Δ[0] : SSet.{u}) X) =
      lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫
        ((Δ[0] : SSet.{u}) ◁ functorDiagonal (Δ[0] : SSet.{u}) X) := by
    rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    congr 1
  rw [h, Category.assoc, ← uncurry_eq, uncurry_functorDiagonal]
  exact CartesianMonoidalCategory.lift_snd _ _

/-- On vertices, the isomorphism `Fun(Δ⁰, X) ≅ X` takes the value of a functor. -/
theorem pointCotensorNatIso_hom_app_vertex {X : SSet.{u}}
    (G : (functorSimplicialSet (Δ[0] : SSet.{u}) X) _⦋0⦌) :
    (pointCotensorNatIso.hom.app X).app (op ⦋0⦌) G =
      SSet.yonedaEquiv (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u}) X G) := by
  have hinv : pointCotensorNatIso.inv.app X = functorDiagonal (Δ[0] : SSet.{u}) X := by
    rw [← cancel_mono (pointCotensorNatIso.hom.app X), Iso.inv_hom_id_app]
    exact (functorDiagonal_comp_pointCotensorNatIso_hom X).symm
  have hG : (functorDiagonal (Δ[0] : SSet.{u}) X).app (op ⦋0⦌)
      ((pointCotensorNatIso.hom.app X).app (op ⦋0⦌) G) = G := by
    rw [← hinv]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointCotensorNatIso.hom_inv_id_app X) (op ⦋0⦌)) G
  have key := (congrArg (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u}) X) hG).symm.trans
    ((functorSimplicialSetVertexEquiv_functorDiagonal _ _
      ((pointCotensorNatIso.hom.app X).app (op ⦋0⦌) G)).trans (yonedaEquiv_symm_eq_const' _).symm)
  rw [key, Equiv.apply_symm_apply]

/-- Precomposition `Fun(B, X) → Fun(A, X)`, typed with `functorSimplicialSet`. -/
def preF {A B : SSet.{u}} (i : A ⟶ B) (X : SSet.{u}) :
    functorSimplicialSet B X ⟶ functorSimplicialSet A X :=
  (pre i).app X

theorem preF_comp {A B E : SSet.{u}} (i : A ⟶ B) (j : B ⟶ E) (X : SSet.{u}) :
    preF j X ≫ preF i X = preF (i ≫ j) X := by
  change (pre j ≫ pre i).app X = (pre (i ≫ j)).app X
  rw [pre_map]

theorem functorSimplicialSetVertexEquiv_preF {A B X : SSet.{u}} (i : A ⟶ B)
    (x : (functorSimplicialSet B X) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A X ((preF i X).app (op ⦋0⦌) x) =
      i ≫ functorSimplicialSetVertexEquiv B X x :=
  functorSimplicialSetVertexEquiv_pre i x

theorem leftExactFunctorsPrecomp_ι' {A B : SSet.{u}} (X : SSet.{u}) (i : A ⟶ B)
    (hi : IsLeftExact i) :
    leftExactFunctorsPrecomp X i hi ≫ (leftExactFunctors A X).ι =
      (leftExactFunctors B X).ι ≫ preF i X :=
  leftExactFunctorsPrecomp_ι X i hi

theorem quasicategoryIsofibrations_preF {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (X : SSet.{u})
    [X.Quasicategory] : quasicategoryIsofibrations (preF i X) :=
  LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono i X

theorem isPullback_preF_of_isPushout {A B E F : SSet.{u}} {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ F}
    {j : E ⟶ F} (h : IsPushout f g i j) (X : SSet.{u}) :
    IsPullback (preF i X) (preF j X) (preF f X) (preF g X) :=
  LeanFormalizations.Quasicategories.isPullback_pre_of_isPushout h X

/-! ### Final objects of a functor category on a point -/

/-- The full subcategory of `Fun(Δ⁰, X)` on the functors whose value is final. -/
abbrev finalPointFunctors (X : SSet.{u}) : (functorSimplicialSet (Δ[0] : SSet.{u}) X).Subcomplex :=
  fullSubcategory _ fun v ↦ IsFinal X
    ((pointCotensorNatIso.hom.app X).app (op ⦋0⦌) (HomotopyCategory.objEquiv v))

/-- `finalPointFunctors X ≅ X₀`. -/
def finalPointFunctorsIso (X : SSet.{u}) :
    (finalPointFunctors X : SSet.{u}) ≅ (finalObjectsSubcategory X : SSet.{u}) :=
  let e : functorSimplicialSet (Δ[0] : SSet.{u}) X ≅ X := pointCotensorNatIso.app X
  { hom := Subcomplex.lift ((finalPointFunctors X).ι ≫ e.hom)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        rw [stronglyFinal_iff_isFinal]
        exact (mem_fullSubcategory_obj_zero _ _).1 x.2)
    inv := Subcomplex.lift ((finalObjectsSubcategory X).ι ≫ e.inv)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        change IsFinal X (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x.1))
        rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]
        exact (stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 x.2))
    hom_inv_id := by
      apply (cancel_mono (finalPointFunctors X).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      apply (cancel_mono (finalObjectsSubcategory X).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp] }

private theorem quasicategory_terminal : (⊤_ SSet.{u}).Quasicategory := by
  let : IsIso (terminal.from (⊤_ SSet.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  exact (SSet.quasicategory_iff_innerFibration _).2
    ((SSet.innerFibration_iff _).2 (SSet.innerFibrations.of_isIso _))

/-- If `X` has a final object, `finalPointFunctors X` is contractible. -/
theorem categoricalEquivalences_finalPointFunctors_terminal {X : SSet.{u}}
    (hX : ∃ x : X _⦋0⦌, IsFinal X x) :
    categoricalEquivalences (terminal.from (finalPointFunctors X : SSet.{u})) := by
  obtain ⟨x, hx⟩ := hX
  have h := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨SSet.HomotopyCategory.mk x, (stronglyFinal_iff_isFinal _).2 hx⟩).2
  have e : terminal.from (finalPointFunctors X : SSet.{u}) =
      (finalPointFunctorsIso X).hom ≫ terminal.from (finalObjectsSubcategory X : SSet.{u}) :=
    terminal.hom_ext _ _
  rw [e]
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  apply categoricalEquivalence_of_rlp_monomorphisms
  rw [SSet.rlp_monomorphisms]
  exact h

/-! ### Left exact functors -/

/-- `[Y, X] ⊆ Fun(Y, X)` is closed under equivalence, so its inclusion is a categorical
fibration. -/
theorem categoricalFibrations_leftExactFunctors_ι {Y : SSet.{u}} [Y.Quasicategory]
    (hY : AdmitsFiniteColimits Y.op) (X : SSet.{u}) [X.Quasicategory] :
    categoricalFibrations (leftExactFunctors Y X).ι := by
  let := functorSimplicialSet_quasicategory Y X
  refine categoricalFibrations_fullSubcategory _ fun {v w} e hv ↦ ?_
  refine isLeftExact_of_areHomotopic_of_finiteLimits hY ?_ hv
  refine ⟨eqToIso ?_ ≪≫ e ≪≫ eqToIso ?_⟩
  · rw [Equiv.symm_apply_apply]
    exact (HomotopyCategory.objEquiv.symm_apply_apply v).symm.trans rfl
  · rw [Equiv.symm_apply_apply]
    exact HomotopyCategory.objEquiv.symm_apply_apply w

theorem isFinal_of_isLeftExact {Y X : SSet.{u}} [Y.Quasicategory] [X.Quasicategory]
    (hY : AdmitsFiniteColimits Y.op) {F : Y ⟶ X} (hF : IsLeftExact F) {y : Y _⦋0⦌}
    (hy : IsFinal Y y) : IsFinal X (F.app (op ⦋0⦌) y) :=
  isFinal_map_of_preservesFiniteLimitDiagrams
    ((isLeftExact_iff_preservesFiniteLimitDiagrams hY F).1 hF) hy

/-- Evaluation at a final object sends `[Y, X]` into `finalPointFunctors X`. -/
theorem range_leftExactFunctors_preF_le_finalPointFunctors {Y : SSet.{u}} [Y.Quasicategory]
    (hY : AdmitsFiniteColimits Y.op) (X : SSet.{u}) [X.Quasicategory] {y : Y _⦋0⦌}
    (hy : IsFinal Y y) :
    Subcomplex.range ((leftExactFunctors Y X).ι ≫
      preF (SSet.yonedaEquiv.symm y : (Δ[0] : SSet.{u}) ⟶ Y) X) ≤ finalPointFunctors X := by
  apply range_le_fullSubcategory_of_vertices
  intro F
  change IsFinal X ((pointCotensorNatIso.hom.app X).app (op ⦋0⦌)
    ((preF (SSet.yonedaEquiv.symm y : (Δ[0] : SSet.{u}) ⟶ Y) X).app (op ⦋0⦌) F.1))
  rw [pointCotensorNatIso_hom_app_vertex, functorSimplicialSetVertexEquiv_preF, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  exact isFinal_of_isLeftExact hY ((mem_leftExactFunctors_iff F.1).1 F.2) hy

/-- Evaluation at a final object, `[Y, X] → finalPointFunctors X`. -/
abbrev leftExactFunctorsEval {Y : SSet.{u}} [Y.Quasicategory] (hY : AdmitsFiniteColimits Y.op)
    (X : SSet.{u}) [X.Quasicategory] {y : Y _⦋0⦌} (hy : IsFinal Y y) :
    (leftExactFunctors Y X : SSet.{u}) ⟶ (finalPointFunctors X : SSet.{u}) :=
  Subcomplex.lift _ (range_leftExactFunctors_preF_le_finalPointFunctors hY X hy)

theorem quasicategoryIsofibrations_leftExactFunctorsEval {Y : SSet.{u}} [Y.Quasicategory]
    (hY : AdmitsFiniteColimits Y.op) (X : SSet.{u}) [X.Quasicategory] {y : Y _⦋0⦌}
    (hy : IsFinal Y y) : quasicategoryIsofibrations (leftExactFunctorsEval hY X hy) := by
  apply quasicategoryIsofibrations_of_comp_mono _ (finalPointFunctors X).ι
  rw [Subcomplex.lift_ι]
  let := functorSimplicialSet_quasicategory Y X
  exact quasicategoryIsofibrations.comp_mem _ _
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations_leftExactFunctors_ι hY X))
    (quasicategoryIsofibrations_preF _ X)

/-! ### Functors on the wedge -/

variable {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) (X : SSet.{u})

/-- `Fun(W, X)'`: functors on the wedge `W = ({c₀} × D) ∪ (C × {d₀})` whose restrictions to
`C × {d₀}` and `{c₀} × D` are left exact. -/
abbrev wedgeLeftExactFunctors :
    (functorSimplicialSet (productWedge c₀ d₀ : SSet.{u}) X).Subcomplex :=
  (leftExactFunctors C X).preimage (preF (wedgeInl c₀ d₀) X) ⊓
    (leftExactFunctors D X).preimage (preF (wedgeInr c₀ d₀) X)

theorem mem_wedgeLeftExactFunctors_iff
    (G : (functorSimplicialSet (productWedge c₀ d₀ : SSet.{u}) X) _⦋0⦌) :
    G ∈ (wedgeLeftExactFunctors c₀ d₀ X).obj (op ⦋0⦌) ↔
      IsLeftExact (wedgeInl c₀ d₀ ≫ functorSimplicialSetVertexEquiv _ X G) ∧
        IsLeftExact (wedgeInr c₀ d₀ ≫ functorSimplicialSetVertexEquiv _ X G) := by
  change _ ∈ (leftExactFunctors C X).obj (op ⦋0⦌) ∧ _ ∈ (leftExactFunctors D X).obj (op ⦋0⦌) ↔ _
  rw [mem_leftExactFunctors_iff, mem_leftExactFunctors_iff, functorSimplicialSetVertexEquiv_preF,
    functorSimplicialSetVertexEquiv_preF]

/-- The restriction `Fun(W, X)' → [C, X] × [D, X]` along the two legs of the wedge. -/
def wedgeLeftExactRestriction :
    (wedgeLeftExactFunctors c₀ d₀ X : SSet.{u}) ⟶
      (leftExactFunctors C X : SSet.{u}) ⊗ (leftExactFunctors D X : SSet.{u}) :=
  lift
    (Subcomplex.lift ((wedgeLeftExactFunctors c₀ d₀ X).ι ≫ preF (wedgeInl c₀ d₀) X)
      (range_preimage_inf_ι_comp_le_left _ _ _ _))
    (Subcomplex.lift ((wedgeLeftExactFunctors c₀ d₀ X).ι ≫ preF (wedgeInr c₀ d₀) X)
      (range_preimage_inf_ι_comp_le_right _ _ _ _))

variable {c₀ d₀}

/-- **The wedge step of HTT Lemma 7.3.3.5.** If `C` and `D` admit finite limits, `c₀` and `d₀`
are final and `X` has a final object, restriction `Fun(W, X)' → [C, X] × [D, X]` is a
categorical equivalence. -/
theorem categoricalEquivalences_wedgeLeftExactRestriction [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) (hc₀ : IsFinal C c₀)
    (hd₀ : IsFinal D d₀) [X.Quasicategory] (hX : ∃ x : X _⦋0⦌, IsFinal X x) :
    categoricalEquivalences (wedgeLeftExactRestriction c₀ d₀ X) := by
  let := quasicategory_leftExactFunctors C X
  let := quasicategory_leftExactFunctors D X
  let := functorSimplicialSet_quasicategory (Δ[0] : SSet.{u}) X
  let : (finalPointFunctors X : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let := quasicategory_terminal.{u}
  have sq := isPullback_restrict (isPullback_preF_of_isPushout (isPushout_productWedge c₀ d₀) X)
    (leftExactFunctors C X) (leftExactFunctors D X) (finalPointFunctors X)
    (range_leftExactFunctors_preF_le_finalPointFunctors hC X hc₀)
    (range_leftExactFunctors_preF_le_finalPointFunctors hD X hd₀)
  have sq' : IsPullback (fst (leftExactFunctors C X : SSet.{u}) (leftExactFunctors D X : SSet.{u}))
      (snd _ _) (terminal.from _) (terminal.from _) :=
    IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _)
      terminalIsTerminal
  exact categoricalEquivalences_of_pullbackMap sq sq'
    (quasicategoryIsofibrations_leftExactFunctorsEval hD X hd₀)
    (SSet.quasicategoryIsofibrations_terminal_from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    (categoricalEquivalences.id_mem _) (categoricalEquivalences_finalPointFunctors_terminal hX)
    (categoricalEquivalences.id_mem _)
    (by rw [Category.comp_id]; exact CartesianMonoidalCategory.lift_fst _ _)
    (by rw [Category.comp_id]; exact CartesianMonoidalCategory.lift_snd _ _)

/-! ### Factorization of the comparison functor -/

variable (c₀ d₀)

theorem range_leftExactFunctors_preF_productWedge_le [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) (hc₀ : IsFinal C c₀)
    (hd₀ : IsFinal D d₀) :
    Subcomplex.range ((leftExactFunctors (C ⊗ D) X).ι ≫ preF (productWedge c₀ d₀).ι X) ≤
      wedgeLeftExactFunctors c₀ d₀ X := by
  rintro n _ ⟨F, rfl⟩
  have hL := ((leftExactFunctorsPrecomp X (productSliceLeft C d₀)
    (isLeftExact_productSliceLeft hC hd₀)).app n F).2
  have hR := ((leftExactFunctorsPrecomp X (productSliceRight c₀ D)
    (isLeftExact_productSliceRight hD hc₀)).app n F).2
  refine ⟨?_, ?_⟩
  · change (preF (wedgeInl c₀ d₀) X).app n ((preF (productWedge c₀ d₀).ι X).app n F.1) ∈
      (leftExactFunctors C X).obj n
    rw [← NatTrans.comp_app_apply, preF_comp, Subcomplex.lift_ι]
    exact hL
  · change (preF (wedgeInr c₀ d₀) X).app n ((preF (productWedge c₀ d₀).ι X).app n F.1) ∈
      (leftExactFunctors D X).obj n
    rw [← NatTrans.comp_app_apply, preF_comp, Subcomplex.lift_ι]
    exact hR

/-- Restriction `[C × D, X] → Fun(W, X)'` to the wedge. -/
abbrev productWedgeRestriction [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op) (hc₀ : IsFinal C c₀)
    (hd₀ : IsFinal D d₀) :
    (leftExactFunctors (C ⊗ D) X : SSet.{u}) ⟶ (wedgeLeftExactFunctors c₀ d₀ X : SSet.{u}) :=
  Subcomplex.lift _ (range_leftExactFunctors_preF_productWedge_le c₀ d₀ X hC hD hc₀ hd₀)

/-- The comparison functor of HTT Lemma 7.3.3.5 is restriction to the wedge followed by
`wedgeLeftExactRestriction`. -/
theorem productWedgeRestriction_comp_wedgeLeftExactRestriction [C.Quasicategory]
    [D.Quasicategory] (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    (hc₀ : IsFinal C c₀) (hd₀ : IsFinal D d₀) :
    productWedgeRestriction c₀ d₀ X hC hD hc₀ hd₀ ≫ wedgeLeftExactRestriction c₀ d₀ X =
      productLeftExactRestriction hC hD hc₀ hd₀ X := by
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono (leftExactFunctors C X).ι).1
    rw [productLeftExactRestriction, CartesianMonoidalCategory.lift_fst,
      leftExactFunctorsPrecomp_ι', wedgeLeftExactRestriction, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.lift_fst_assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, preF_comp, Subcomplex.lift_ι]
  · apply (cancel_mono (leftExactFunctors D X).ι).1
    rw [productLeftExactRestriction, CartesianMonoidalCategory.lift_snd,
      leftExactFunctorsPrecomp_ι', wedgeLeftExactRestriction, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.lift_snd_assoc, Subcomplex.lift_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, preF_comp, Subcomplex.lift_ι]

/-- **Reduction of HTT Lemma 7.3.3.5 to the wedge.** The comparison functor
`[C × D, X] → [C, X] × [D, X]` is a categorical equivalence if and only if restriction
`[C × D, X] → Fun(W, X)'` to the wedge is one. -/
theorem categoricalEquivalences_productLeftExactRestriction_iff [C.Quasicategory]
    [D.Quasicategory] (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    (hc₀ : IsFinal C c₀) (hd₀ : IsFinal D d₀) [X.Quasicategory]
    (hX : ∃ x : X _⦋0⦌, IsFinal X x) :
    categoricalEquivalences (productLeftExactRestriction hC hD hc₀ hd₀ X) ↔
      categoricalEquivalences (productWedgeRestriction c₀ d₀ X hC hD hc₀ hd₀) := by
  rw [← productWedgeRestriction_comp_wedgeLeftExactRestriction c₀ d₀ X hC hD hc₀ hd₀]
  have h := categoricalEquivalences_wedgeLeftExactRestriction X hC hD hc₀ hd₀ hX
  exact ⟨fun h' ↦ categoricalEquivalences.of_postcomp _ _ h h',
    fun h' ↦ categoricalEquivalences.comp_mem _ _ h' h⟩

end

end HigherToposTheory
