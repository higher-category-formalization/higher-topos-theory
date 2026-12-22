module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter6.FiberwiseEquivalences
public import HigherToposTheory.Chapter6.LTop
public import HigherToposTheory.Chapter6.ToposRepresentability

import HigherToposTheory.Chapter5.FactorizationHelpers
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter6.LTop

/-!
# Interface for HTT §6.3.5.19–6.3.5.25 and a checked reduction of HTT Lemma 6.3.5.25

This module sets up an *interface-relative* version of the definitions of HTT §6.3.5 leading to
[HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(April 9, 2017, printed pp. 628–631, PDF pp. 646–649) and proves a **conditional reduction** of
that lemma. It does **not** prove HTT Lemma 6.3.5.25, and the definitions below are not HTT
Notation 6.3.5.19, Example 6.3.5.20 or Definition 6.3.5.22 themselves: they are relative to the
interface `ToposEtaleSheafData` (and `ToposSheafNaturality`), which stands for §6.3.5 inputs that
are still `planned` on Book `main`.

- `LTopEdgeFunctor`: the underlying inverse-image functor of an edge of `LTop` (unconditional).
- Relative to `D : ToposEtaleSheafData`: `restrictToTopos`, `IsToposSheaf`, `sheavesOnLTop`,
  `sheavesOnLTopRestriction` (modelled on Notation 6.3.5.19), `representableToposSheaf`,
  `IsRepresentableToposSheaf` (modelled on Example 6.3.5.20).
- Relative to comparison data `N : ToposSheafNaturality D`: `IsUniversalMorphism` (modelled on
  Definition 6.3.5.22; the square sides are pinned to `\hat{f}^*(α_X)`, `α_Y` and per-sheaf
  comparison maps), with the sanity check `not_isUniversalMorphism_of_isIso_of_not_isIso`.
- `isRepresentable_etale_of_isUniversalMorphism`: Steps 1–3 of the printed proof (the fiber
  `F₀ = F_X ×_{G_X} 1` has essentially small values and is representable by some `U ∈ X`, via
  Prop 5.5.2.2 for ∞-topoi) and the final assembly (pullback pasting with universality, left
  exactness of `\hat{f}^*`, and the fiberwise equivalence criterion) are proved. Steps 4–5 —
  construction of `β : e_{X_{/U}} ⟶ F` over `α` and the identification of the fibers of
  `e_{X_{/U}}(Y) ⟶ G(Y)` with `\hat{f}^*F₀` (Prop 6.3.5.5, Cor 6.3.5.6, Rem 6.3.5.7) — are
  **assumed** through the hypothesis `EtaleSliceDescentData.comparisonOfRepresenting`.

## Inputs still assumed

Prop 6.3.5.1, Prop 6.3.5.5, Cor 6.3.5.6, Rem 6.3.5.7, Rem 6.3.5.10, Prop 6.3.5.14 and
Rem 6.3.5.18, together with the canonical comparison maps of Lemma 6.3.5.21 used in
Definition 6.3.5.22, enter only as fields of `ToposEtaleSheafData`, `ToposSheafNaturality` and
`EtaleSliceDescentData`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev V := SSet.uliftFunctor.{u + 2, u + 1}

/-! ### Vertices of `LTop` -/

/-- The underlying `SmallQuasicategory.{u + 1}` of a vertex of `LTop.{u}`. -/
def LTopObj (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv X.val

/-- Every vertex of `LTop.{u}` is an ∞-topos (`IsInfinityTopos.{u, u + 1}`). -/
theorem LTopObj_isInfinityTopos (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (LTopObj X).1 :=
  (mem_LTop_vertex_iff X.val).1 X.property

/-- The quasicategory instance on `(LTopObj X).1`. -/
instance quasicategory_LTopObj (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (LTopObj X).1.Quasicategory :=
  (LTopObj X).2

/-! ### Underlying inverse-image functors of edges of `LTop` -/

/-- The source of the underlying functor of an edge `f : X ⟶ Y` of `LTop.{u}` is `LTopObj X`. -/
theorem LTopEdge_obj_zero {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    catInfinitySimplexObj f.edge.val 0 = LTopObj X := by
  have h := congrArg (fun x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦ catInfinity.vertexEquiv x.val) f.src_eq
  refine Eq.trans ?_ h
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext k; fin_cases k; rfl
  dsimp only [catInfinitySimplexObj]
  rw [hδ]
  rfl

/-- The target of the underlying functor of an edge `f : X ⟶ Y` of `LTop.{u}` is `LTopObj Y`. -/
theorem LTopEdge_obj_one {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    catInfinitySimplexObj f.edge.val 1 = LTopObj Y := by
  have h := congrArg (fun x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦ catInfinity.vertexEquiv x.val) f.tgt_eq
  refine Eq.trans ?_ h
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext k; fin_cases k; rfl
  dsimp only [catInfinitySimplexObj]
  rw [hδ]
  rfl

/-- The underlying functor `f^* : X ⟶ Y` (an inverse image of a geometric morphism, HTT
Definition 6.3.1.5) of an edge `f : X ⟶ Y` of `LTop.{u}`. -/
def LTopEdgeFunctor {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) : (LTopObj X).1 ⟶ (LTopObj Y).1 :=
  eqToHom (congrArg Subtype.val (LTopEdge_obj_zero f)).symm ≫
    catInfinitySimplexFunctor f.edge.val (i := 0) (j := 1) (by decide) ≫
      eqToHom (congrArg Subtype.val (LTopEdge_obj_one f))

/-- Precomposition with `f^*` on large-space-valued presheaves,
`F ↦ F ∘ (f^*)ᵒᵖ : Fun(Yᵒᵖ, Ŝ) ⟶ Fun(Xᵒᵖ, Ŝ)`; on sheaves this is the functor
`\hat{f}_*` of HTT Remark 6.3.5.18. -/
def LTopEdgePrecomposition {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (LTopObj Y).1).op).obj spaces.{u + 1} ⟶
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj (LTopObj X).1).op).obj spaces.{u + 1} :=
  (pre (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map (LTopEdgeFunctor f)))).app
    spaces.{u + 1}

/-! ### Interface for the upstream §6.3.5 inputs (assumed, not proved) -/

/-- **Interface (not proved here)** for the upstream §6.3.5 inputs used to state
`Shv(\widehat{LTop}ᵒᵖ)` and Lemma 6.3.5.25. Its fields are hypotheses standing for results that are
still `planned` on Book `main`:
- **Prop 6.3.5.1 / Rem 6.3.5.10** (`χ_X : Xᵒᵖ ≃ (LTop_ét)_{X/}`): `etaleSliceFunctor X : (X↑)ᵒᵖ ⟶ LTop`.
  It is pinned *objectwise*: for every `U ∈ X` its value is categorically equivalent to the slice
  `X_{/U}` (`etaleSliceFunctor_obj`), and a final object of `X` is sent to `X` itself
  (`etaleSliceFunctor_final`). Its action on morphisms (the étale pullback functors
  `X_{/V} ⟶ X_{/U}`) is **not** pinned, because `χ_X` is not yet available.
- **Prop 6.3.5.14**: `representableFunctor X : LTop ⟶ Ŝ` (standing for `e_X`) whose restrictions
  along every `etaleSliceFunctor Y` preserve small limits. It is not pinned to the corepresentable
  functor of `X`.
- **Rem 6.3.5.18**: for every `f : X ⟶ Y` in `LTop`, a left-exact functor
  `largePullback f : Shv_{Ŝ}(X) ⟶ Shv_{Ŝ}(Y)` which is left adjoint to `largePushforward f`, and
  `largePushforward f` is pinned to be precomposition with the underlying inverse image
  `LTopEdgeFunctor f` (`largePushforward_ι`), i.e. `\hat{f}_*`. So `largePullback f` is `\hat{f}^*`
  up to the uniqueness of adjoints.

Because the functoriality of `etaleSliceFunctor` and the functor `e_X` are only constrained as
above, the constructions below that depend on `D` are interface-relative versions of HTT
Notation 6.3.5.19 and Example 6.3.5.20, not those notions themselves. -/
structure ToposEtaleSheafData where
  /-- Stand-in for `X↑ᵒᵖ ≃ (LTop_ét)_{X/} ⟶ LTop` (Rem 6.3.5.10), sending `U ∈ X` to `X_{/U}`. -/
  etaleSliceFunctor (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj (LTopObj X).1).op ⟶ (LTop.{u} : SSet.{u + 2})
  /-- Objectwise pinning: the value of `etaleSliceFunctor X` at `U ∈ X` is categorically
  equivalent to the slice `X_{/U}`. -/
  etaleSliceFunctor_obj (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) (U : (LTopObj X).1 _⦋0⦌) :
    ∃ e : simplicialOvercategoryAtSimplex U ⟶
        (LTopObj ((etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U)))).1,
      SimplicialMap.IsCategoricalEquivalence e
  /-- Evaluation of `etaleSliceFunctor X` at a final object of `X` lands at `X`. -/
  etaleSliceFunctor_final (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ (tX : (LTopObj X).1 _⦋0⦌), IsFinal (LTopObj X).1 tX ∧
      (etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up tX)) = X
  /-- Stand-in for the functor `e_X : LTop ⟶ Ŝ` of Example 6.3.5.20. -/
  representableFunctor (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (LTop.{u} : SSet.{u + 2}) ⟶ largeSpaces.{u}
  /-- Stand-in for Proposition 6.3.5.14: the restrictions of `representableFunctor X` along every
  `etaleSliceFunctor Y` preserve small limits. -/
  representableFunctor_isSheaf (X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    PreservesSmallLimits.{u, u + 2} (etaleSliceFunctor Y ≫ representableFunctor X)
  /-- Remark 6.3.5.18: `\hat{f}^* : Shv_{Ŝ}(X) ⟶ Shv_{Ŝ}(Y)` for every `f : X ⟶ Y` in `LTop`. -/
  largePullback {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}) ⟶
      (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2})
  /-- Remark 6.3.5.18: `\hat{f}^*` is left exact. -/
  isLeftExact_largePullback {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    IsLeftExact (largePullback f)
  /-- Remark 6.3.5.18: `\hat{f}_* : Shv_{Ŝ}(Y) ⟶ Shv_{Ŝ}(X)`. -/
  largePushforward {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2}) ⟶
      (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2})
  /-- Remark 6.3.5.18: `\hat{f}_*` is given by composition with the inverse image `f^*`. -/
  largePushforward_ι {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    largePushforward f ≫ (largeSpaceSheaves.{u} (LTopObj X).1).ι =
      (largeSpaceSheaves.{u} (LTopObj Y).1).ι ≫ LTopEdgePrecomposition f
  /-- Remark 6.3.5.18: `\hat{f}^*` is left adjoint to `\hat{f}_*`. -/
  largePullback_adjoint {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    IsQuasicategoryLeftAdjoint (largePullback f) (largePushforward f)

/-! ### Interface-relative `Shv(\widehat{LTop}ᵒᵖ)` (modelled on HTT Notation 6.3.5.19) -/

/-- Modelled on HTT Notation 6.3.5.19 (relative to `D`). Given `F : LTop ⟶ largeSpaces` and an ∞-topos `X`, the restricted
functor `F_X : (X↑)ᵒᵖ ⟶ largeSpaces` is the composition `etaleSliceFunctor X ≫ F`. -/
def restrictToTopos (D : ToposEtaleSheafData.{u}) (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (F : (LTop.{u} : SSet.{u + 2}) ⟶ largeSpaces.{u}) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj (LTopObj X).1).op ⟶ largeSpaces.{u} :=
  D.etaleSliceFunctor X ≫ F

/-- Modelled on HTT Notation 6.3.5.19 (relative to `D`). A functor `F : LTop ⟶ largeSpaces` is a sheaf if for every
∞-topos `X`, the restriction `F_X` preserves `u`-small limits. -/
def IsToposSheaf (D : ToposEtaleSheafData.{u})
    (F : (LTop.{u} : SSet.{u + 2}) ⟶ largeSpaces.{u}) : Prop :=
  ∀ X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌, PreservesSmallLimits.{u, u + 2} (restrictToTopos D X F)

/-- Modelled on HTT Notation 6.3.5.19: the full subcategory of `Fun(LTop, largeSpaces)` spanned by
the functors that are sheaves relative to `D`. It is `Shv(\widehat{LTop}ᵒᵖ)` when
`D.etaleSliceFunctor` is the functor `χ_X` of Remark 6.3.5.10, which is not available on Book
`main`; `D` pins it only objectwise. -/
@[expose] def sheavesOnLTop (D : ToposEtaleSheafData.{u}) :
    ((ihom (LTop.{u} : SSet.{u + 2})).obj largeSpaces.{u}).Subcomplex :=
  fullSubcategory ((ihom (LTop.{u} : SSet.{u + 2})).obj largeSpaces.{u})
    (fun v ↦ IsToposSheaf D ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv v)))

/-- `Shv(\widehat{LTop}ᵒᵖ)` is a quasicategory. -/
instance quasicategory_sheavesOnLTop (D : ToposEtaleSheafData.{u}) :
    (sheavesOnLTop D : SSet.{u + 2}).Quasicategory :=
  let : ((ihom (LTop.{u} : SSet.{u + 2})).obj largeSpaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  fullSubcategory_quasicategory _

/-- Evaluation of a sheaf in `Shv(\widehat{LTop}ᵒᵖ)` at an ∞-topos `X : LTop _⦋0⦌`. -/
def sheavesOnLTopEvaluation (D : ToposEtaleSheafData.{u}) (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (sheavesOnLTop D : SSet.{u + 2}) ⟶ largeSpaces.{u} :=
  (sheavesOnLTop D).ι ≫ evalAtVertex X largeSpaces.{u}

/-- The restriction functor `R_X : Shv(\widehat{LTop}ᵒᵖ) ⟶ Shv_{Ŝ}(X)` sending `F ↦ F_X`
(modelled on HTT Notation 6.3.5.19 / Lemma 6.3.5.21, relative to `D`). -/
def sheavesOnLTopRestriction (D : ToposEtaleSheafData.{u}) (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (sheavesOnLTop D : SSet.{u + 2}) ⟶ (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}) :=
  Subcomplex.lift ((sheavesOnLTop D).ι ≫ (pre (D.etaleSliceFunctor X)).app largeSpaces.{u}) (by
    apply range_le_fullSubcategory_of_vertices
    intro F
    have hF : IsToposSheaf D ((functionSpaceVertexEquiv _ _).symm F.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 F.property
    have hpre : ((pre (D.etaleSliceFunctor X)).app largeSpaces.{u}).app (op ⦋0⦌) F.val =
        functionSpaceVertexEquiv _ _
          (D.etaleSliceFunctor X ≫ (functionSpaceVertexEquiv _ _).symm F.val) := by
      have h := functionSpaceVertexEquiv_pre (D.etaleSliceFunctor X)
        ((functionSpaceVertexEquiv _ _).symm F.val)
      simpa only [Equiv.apply_symm_apply] using h
    change PreservesSmallLimits.{u, u + 2} ((functionSpaceVertexEquiv _ _).symm
      (((pre (D.etaleSliceFunctor X)).app largeSpaces.{u}).app (op ⦋0⦌) F.val))
    rw [hpre, Equiv.symm_apply_apply]
    exact hF X)

private theorem pre_comp_evalAtVertex {A B C : SSet.{v}} (p : A ⟶ B) (a : A _⦋0⦌) :
    (pre p).app C ≫ evalAtVertex a C = evalAtVertex (p.app (op ⦋0⦌) a) C := by
  rw [comp_evalAtVertex]
  have hun : uncurry ((pre p).app C) = (p ▷ _) ≫ (ihom.ev _).app C := by
    have h := MonoidalClosed.uncurry_pre_app C (𝟙 ((ihom B).obj C)) p
    rw [Category.id_comp, uncurry_id_eq_ev] at h
    exact h
  rw [hun, ← Category.assoc]
  have hlift : CartesianMonoidalCategory.lift (SSet.const a) (𝟙 ((ihom B).obj C)) ≫
      (p ▷ ((ihom B).obj C)) =
      CartesianMonoidalCategory.lift (SSet.const (p.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj C)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    · simp
  rw [hlift]
  have h1 := comp_evalAtVertex (p.app (op ⦋0⦌) a) (𝟙 ((ihom B).obj C))
  rw [Category.id_comp, uncurry_id_eq_ev] at h1
  exact h1.symm

/-- Evaluation of `R_X(F)` at `U ∈ X` equals evaluation of `F` at the étale slice `X_{/U}`. -/
theorem sheavesOnLTopRestriction_eval (D : ToposEtaleSheafData.{u})
    (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) (U : (LTopObj X).1 _⦋0⦌) :
    sheavesOnLTopRestriction D X ≫ largeSpaceSheavesEvaluation.{u} (LTopObj X).1 U =
      sheavesOnLTopEvaluation D ((D.etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U))) := by
  have hι : sheavesOnLTopRestriction D X ≫ (largeSpaceSheaves.{u} (LTopObj X).1).ι =
      (sheavesOnLTop D).ι ≫ (pre (D.etaleSliceFunctor X)).app largeSpaces.{u} :=
    Subcomplex.lift_ι _ _
  have hL : largeSpaceSheavesEvaluation.{u} (LTopObj X).1 U =
      (largeSpaceSheaves.{u} (LTopObj X).1).ι ≫
        evalAtVertex (opObjEquiv.symm (ULift.up U)) largeSpaces.{u} := rfl
  rw [hL, ← Category.assoc, hι, Category.assoc, pre_comp_evalAtVertex]
  rfl

/-- Modelled on HTT Example 6.3.5.20 (relative to `D`): the sheaf `e_X ∈ Shv(\widehat{LTop}ᵒᵖ)` associated
to an ∞-topos `X`. -/
def representableToposSheaf (D : ToposEtaleSheafData.{u}) (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ (D.representableFunctor X),
    (mem_fullSubcategory_obj_zero _ _).2 (by
      intro Y
      change PreservesSmallLimits.{u, u + 2} (D.etaleSliceFunctor Y ≫
        (functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ (D.representableFunctor X)))
      rw [Equiv.symm_apply_apply]
      exact D.representableFunctor_isSheaf X Y)⟩

/-- Modelled on HTT Example 6.3.5.20 (relative to `D`): a sheaf `F ∈ Shv(\widehat{LTop}ᵒᵖ)` is representable by an ∞-topos
`X` if `e_X ≃ F` in `Shv(\widehat{LTop}ᵒᵖ)`. -/
def IsRepresentableToposSheaf (D : ToposEtaleSheafData.{u})
    (F : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌) (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk (representableToposSheaf D X) ≅ SSet.HomotopyCategory.mk F)

/-- Pointwise equivalence detection in `Shv(\widehat{LTop}ᵒᵖ)`: an edge `β : F ⟶ G` is an
equivalence iff its evaluation `β(Y) : F(Y) ⟶ G(Y)` at every ∞-topos `Y` is an equivalence in
`largeSpaces.{u}`. -/
theorem isIso_homMk_sheavesOnLTop_iff (D : ToposEtaleSheafData.{u})
    {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (β : (sheavesOnLTop D : SSet.{u + 2}).Edge F G) :
    IsIso (homMk β) ↔
      ∀ Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌,
        IsIso (homMk (β.map (sheavesOnLTopEvaluation D Y))) := by
  let : ((ihom (LTop.{u} : SSet.{u + 2})).obj largeSpaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hff : SimplicialMap.IsFullyFaithful (sheavesOnLTop D).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ff⟩ := hff.ordinary
  have hι_iff : IsIso (homMk β) ↔ IsIso (homMk (β.map (sheavesOnLTop D).ι)) := by
    constructor
    · intro h
      let : IsIso (homMk β) := h
      exact (mapHomotopyCategory (sheavesOnLTop D).ι).map_isIso (homMk β)
    · intro h
      let : IsIso ((mapHomotopyCategory (sheavesOnLTop D).ι).map (homMk β)) := h
      exact ff.isIso_of_isIso_map (homMk β)
  rw [hι_iff]
  have hpw := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
    (β.map (sheavesOnLTop D).ι)
  rw [hpw]
  refine forall_congr' fun Y ↦ ?_
  exact ⟨fun h ↦ isIso_homMk_of_edge_eq _ _ (by rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]; rfl) h,
    fun h ↦ isIso_homMk_of_edge_eq _ _ (by rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]; rfl) h⟩

/-! ### Universal morphisms (interface-relative form of HTT Definition 6.3.5.22) -/

/-- Comparison data for the squares of HTT Definition 6.3.5.22. For every sheaf `F` and every
`f : X ⟶ Y` in `LTop` it supplies a comparison map `comparison F f : \hat{f}^*(F_X) ⟶ F_Y` in
`Shv_{Ŝ}(Y)`, which depends on `F` and `f` only (not on any morphism `α`). For every
`α : F ⟶ G` it supplies a commutative square `naturalitySquare α f` in `Shv_{Ŝ}(Y)` whose sides are
pinned (`naturalitySquare_sides`):
```
\hat{f}^*(F_X) --\hat{f}^*(α_X)--> \hat{f}^*(G_X)
      |                                 |
 comparison F f                   comparison G f
      v                                 v
     F_Y  ------------α_Y----------->  G_Y
```
In HTT the comparison maps are the canonical maps adjoint to `F_X ⟶ \hat{f}_* F_Y` induced by the
functoriality of `F` along `X_{/U} ⟶ Y_{/f^*U}`. That canonical map needs the functoriality of the
étale slice functor (Rem 6.3.5.10, Lem 6.3.5.21), which is not available on Book `main`, so here the
comparison maps are supplied data. -/
structure ToposSheafNaturality (D : ToposEtaleSheafData.{u}) where
  /-- The comparison map `\hat{f}^*(F_X) ⟶ F_Y` in `Shv_{Ŝ}(Y)`. -/
  comparison (F : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌)
    {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2}).Edge
      ((D.largePullback f).app (op ⦋0⦌) ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) F))
      ((sheavesOnLTopRestriction D Y).app (op ⦋0⦌) F)
  /-- The commutative square of HTT Definition 6.3.5.22 for `α : F ⟶ G` and `f : X ⟶ Y`. -/
  naturalitySquare {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G)
    {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2})
  /-- The sides of `naturalitySquare α f` are `comparison F f`, `\hat{f}^*(α_X)`, `α_Y`, and
  `comparison G f`. -/
  naturalitySquare_sides {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G)
    {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y) :
    IsSquareWithSides (naturalitySquare α f) (comparison F f)
      ((α.map (sheavesOnLTopRestriction D X)).map (D.largePullback f))
      (α.map (sheavesOnLTopRestriction D Y)) (comparison G f)

/-- Interface-relative form of **HTT Definition 6.3.5.22**: `α : F ⟶ G` is universal (relative to
the comparison data `N`) if for every `f : X ⟶ Y` in `LTop` the square
`\hat{f}^*(F_X) ⟶ \hat{f}^*(G_X)` over `F_Y ⟶ G_Y` (with sides pinned by
`ToposSheafNaturality.naturalitySquare_sides`) is a pullback square in `Shv_{Ŝ}(Y)`. It is HTT's
notion when `N.comparison` consists of the canonical comparison maps, which are not constructed
here. The predicate is not automatic: see `not_isUniversalMorphism_of_isIso_of_not_isIso`. -/
def IsUniversalMorphism (D : ToposEtaleSheafData.{u}) (N : ToposSheafNaturality D)
    {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G) : Prop :=
  ∀ {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y),
    IsPullbackSquare (N.naturalitySquare α f)

/-- A universal morphism pulls equivalences back: if `α_Y` is an equivalence in `Shv_{Ŝ}(Y)`,
then so is `\hat{f}^*(α_X)`. -/
theorem IsUniversalMorphism.isIso_largePullback_of_isIso {D : ToposEtaleSheafData.{u}}
    {N : ToposSheafNaturality D} {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    {α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G} (hα : IsUniversalMorphism D N α)
    {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y)
    (hY : IsIso (homMk (α.map (sheavesOnLTopRestriction D Y)))) :
    IsIso (homMk ((α.map (sheavesOnLTopRestriction D X)).map (D.largePullback f))) :=
  isIso_homMk_of_pullback_bottom_isIso (hα f) (N.naturalitySquare_sides α f) hY

/-- **Sanity check: universality is a genuine condition.** If for some `f : X ⟶ Y` the map
`α_Y` is an equivalence but `\hat{f}^*(α_X)` is not, then `α` is not universal (for any choice of
comparison data `N`). -/
theorem not_isUniversalMorphism_of_isIso_of_not_isIso {D : ToposEtaleSheafData.{u}}
    (N : ToposSheafNaturality D) {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    {α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G}
    {X Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (f : (LTop.{u} : SSet.{u + 2}).Edge X Y)
    (hY : IsIso (homMk (α.map (sheavesOnLTopRestriction D Y))))
    (hX : ¬ IsIso (homMk ((α.map (sheavesOnLTopRestriction D X)).map (D.largePullback f)))) :
    ¬ IsUniversalMorphism D N α :=
  fun hα ↦ hX (hα.isIso_largePullback_of_isIso f hY)

/-- Condition (2) of **HTT Lemma 6.3.5.25**: for every ∞-topos `Y`, every homotopy fiber of
`α(Y) : F(Y) ⟶ G(Y)` in `largeSpaces.{u}` is essentially `u`-small. -/
def HasEssentiallySmallHomotopyFibers (D : ToposEtaleSheafData.{u})
    {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G) : Prop :=
  ∀ (Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) (fib t : largeSpaces.{u} _⦋0⦌)
    (_ : IsFinal largeSpaces.{u} t) (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ largeSpaces.{u})
    (fibt : Edge fib t) (fibF : Edge fib ((sheavesOnLTopEvaluation D Y).app (op ⦋0⦌) F))
    (tG : Edge t ((sheavesOnLTopEvaluation D Y).app (op ⦋0⦌) G)),
    IsPullbackSquare s →
      IsSquareWithSides s fibt fibF tG (α.map (sheavesOnLTopEvaluation D Y)) →
      IsEssentiallySmallSpace.{u} (spaces.vertexEquiv fib).obj

/-! ### Assumed Steps 4–5 of the proof of Lemma 6.3.5.25 (Prop 6.3.5.5, Cor 6.3.5.6, Rem 6.3.5.7) -/

/-- **Hypothesis package (not proved here).** The data used in Steps 1, 4 and 5 of the printed
proof of HTT Lemma 6.3.5.25. Step 1 is only a choice of a pullback (always available in
`Shv_{Ŝ}(X)`); the field `comparisonOfRepresenting` assumes the substance of Steps 4–5, namely
the existence of `β` and the fiberwise equivalence, which need Prop 6.3.5.5, Cor 6.3.5.6 and
Rem 6.3.5.7:
- **Step 1**: the equivalence `e_X ≃ G` yields a global section `η : 1_{Shv_{Ŝ}(X)} ⟶ G_X` and
  a pullback square `F₀ = F_X ×_{G_X} 1_{Shv_{Ŝ}(X)}` in `Shv_{Ŝ}(X)`.
- **Step 4** (Prop 6.3.5.5 / Cor 6.3.5.6): once `F₀` is represented by `U ∈ X`, the tautological
  point `η' ∈ F₀(U)` induces a morphism `β : e_{X_{/U}} ⟶ F` in `Shv(\widehat{LTop}ᵒᵖ)` lying
  over `α : F ⟶ G`.
- **Step 5** (Rem 6.3.5.7 & Rem 6.3.5.18): for every ∞-topos `Y` and every point `y` of `G(Y)`,
  we obtain a geometric morphism `f : X ⟶ Y` (inducing the global section `y : 1 ⟶ G_Y`) and the
  pasting diagram comparing `F'' = R_Y(F) ×_{R_Y(G)} 1` with `\hat{f}^*(F₀)` (which is represented
  by `f^*(U)` and identified with `F' = R_Y(e_{X_{/U}}) ×_{R_Y(G)} 1`), together with the fiber
  comparison prism over `y` in `largeSpaces.{u}`. -/
structure EtaleSliceDescentData (D : ToposEtaleSheafData.{u}) (N : ToposSheafNaturality D)
    {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G)
    (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (hG : IsRepresentableToposSheaf D G X) where
  /-- A final object `1` of `Shv_{Ŝ}(X)`. -/
  finalX : (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}) _⦋0⦌
  isFinal_finalX : IsFinal (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}) finalX
  /-- The global section `η : 1 ⟶ G_X` induced by the equivalence `e_X ≃ G`. -/
  sectionX : (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}).Edge finalX
    ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) G)
  /-- The pullback `F₀ = F_X ×_{G_X} 1` in `Shv_{Ŝ}(X)` together with its pullback square. -/
  fiberSheafX : (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}) _⦋0⦌
  fiberSquareX : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶
    (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2})
  fiberToFinalX : (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}).Edge fiberSheafX finalX
  fiberToFX : (largeSpaceSheaves.{u} (LTopObj X).1 : SSet.{u + 2}).Edge fiberSheafX
    ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) F)
  isPullbackSquare_fiberSquareX : IsPullbackSquare fiberSquareX
  isSquareWithSides_fiberSquareX :
    IsSquareWithSides fiberSquareX fiberToFinalX fiberToFX sectionX
      (α.map (sheavesOnLTopRestriction D X))
  /-- **Steps 4–5 (Prop 6.3.5.5, Rem 6.3.5.7, Rem 6.3.5.18):** Given a representing object `U ∈ X`
  for `F₀`, we obtain the étale slice comparison `β : e_{X_{/U}} ⟶ F` over `α : F ⟶ G`, and for
  every ∞-topos `Y` and point `y` of `G(Y)`, the pasting prism in `Shv_{Ŝ}(Y)` whose right square
  is `N.naturalitySquare α f` and whose left-exact comparison `F'' ≃ \hat{f}^*(F₀)` certifies that
  the induced map on homotopy fibers over `y` is an equivalence in `largeSpaces.{u}`. -/
  comparisonOfRepresenting (U : (LTopObj X).1 _⦋0⦌)
    (hRep : AreHomotopic
      ((uliftOpIso.{u + 1, u + 2} (LTopObj X).1).hom ≫
        (functionSpaceVertexEquiv _ _).symm fiberSheafX.val)
      (printedCovariantYonedaRestriction (opObjEquiv.symm U))) :
    ∃ (β : (sheavesOnLTop D : SSet.{u + 2}).Edge
        (representableToposSheaf D ((D.etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U)))) F)
      (γ : (sheavesOnLTop D : SSet.{u + 2}).Edge
        (representableToposSheaf D ((D.etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U)))) G),
      homMk β ≫ homMk α = homMk γ ∧
      ∀ (Y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
        (y : (spaces.vertexEquiv ((sheavesOnLTopEvaluation D Y).app (op ⦋0⦌) G)).obj _⦋0⦌),
        ∃ (f : (LTop.{u} : SSet.{u + 2}).Edge X Y)
          (σShv : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶
            (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2}))
          (F'' tY : (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2}) _⦋0⦌)
          (_ : IsFinal (largeSpaceSheaves.{u} (LTopObj Y).1 : SSet.{u + 2}) tY)
          (pYt : Edge F'' tY)
          (pYLf : Edge F'' ((D.largePullback f).app (op ⦋0⦌) ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) F)))
          (tYLg : Edge tY ((D.largePullback f).app (op ⦋0⦌) ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) G))),
          rightSquareInclusion ≫ σShv = N.naturalitySquare α f ∧
          IsPullbackSquare (outerSquareInclusion ≫ σShv) ∧
          IsSquareWithSides (squareSwapIso.hom ≫ leftSquareInclusion ≫ σShv)
            pYt pYLf tYLg ((α.map (sheavesOnLTopRestriction D X)).map (D.largePullback f)) ∧
          (∀ u : Edge tY ((D.largePullback f).app (op ⦋0⦌) finalX),
            homMk u ≫ homMk (sectionX.map (D.largePullback f)) = homMk tYLg) ∧
          -- Once `F'' ≃ \hat{f}^*(F₀)` is proved by pullback pasting + left exactness of `\hat{f}^*`,
          -- Remark 6.3.5.7 identifies `\hat{f}^*(F₀)` with the fiber of `e_{X_{/U}}(Y) → G(Y)` over `y`.
          (∀ eComp : Edge F'' ((D.largePullback f).app (op ⦋0⦌) fiberSheafX),
            IsIso (homMk eComp) →
            ∃ (fibE fibF t : largeSpaces.{u} _⦋0⦌) (_ : IsFinal largeSpaces.{u} t)
              (σ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ largeSpaces.{u})
              (fEF : Edge fibE fibF) (fFt : Edge fibF t)
              (fEE : Edge fibE ((sheavesOnLTopEvaluation D Y).app (op ⦋0⦌)
                (representableToposSheaf D ((D.etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U))))))
              (fFF : Edge fibF ((sheavesOnLTopEvaluation D Y).app (op ⦋0⦌) F))
              (tG : Edge t ((sheavesOnLTopEvaluation D Y).app (op ⦋0⦌) G)),
              IsPullbackSquare (rightSquareInclusion ≫ σ) ∧
              IsPullbackSquare (outerSquareInclusion ≫ σ) ∧
              IsSquareWithSides (leftSquareInclusion ≫ σ) fEF fEE fFF
                (β.map (sheavesOnLTopEvaluation D Y)) ∧
              IsSquareWithSides (rightSquareInclusion ≫ σ) fFt fFF tG
                (α.map (sheavesOnLTopEvaluation D Y)) ∧
              IsIso (homMk fEF) ∧
              ∀ m, mapπ₀ (spacesHom tG).hom m = π₀.mk y)

/-! ### Checked reduction of HTT Lemma 6.3.5.25 -/

/-- **Checked reduction of HTT Lemma 6.3.5.25** (not the full lemma). Let `α : F ⟶ G` be a
morphism in the interface-relative `sheavesOnLTop D` and assume that `G` is representable by an
∞-topos `X`. Suppose:
1. `α` is universal relative to `N` (`IsUniversalMorphism D N α`).
2. For every ∞-topos `Y`, the homotopy fibers of `F(Y) ⟶ G(Y)` are essentially `u`-small
   (`HasEssentiallySmallHomotopyFibers D α`).
3. (**assumed**) The Steps 4–5 package `descent : EtaleSliceDescentData D N α X hG`.

Then there is an object `U ∈ X` such that `F` is representable by `D.etaleSliceFunctor X` at `U`
(the stand-in for `X_{/U}`). The proof checks Steps 1–3 of the printed proof and the final
pasting/fiberwise argument; Steps 4–5 come from `descent.comparisonOfRepresenting`. -/
theorem isRepresentable_etale_of_isUniversalMorphism
    (D : ToposEtaleSheafData.{u}) (N : ToposSheafNaturality D)
    {F G : (sheavesOnLTop D : SSet.{u + 2}) _⦋0⦌}
    (α : (sheavesOnLTop D : SSet.{u + 2}).Edge F G)
    (X : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (hG : IsRepresentableToposSheaf D G X)
    (hUniv : IsUniversalMorphism D N α)
    (hSmall : HasEssentiallySmallHomotopyFibers D α)
    (descent : EtaleSliceDescentData D N α X hG) :
    ∃ U : (LTopObj X).1 _⦋0⦌,
      IsRepresentableToposSheaf D F
        ((D.etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up U))) := by
  -- Step 1–2: Show that `F₀ = F_X ×_{G_X} 1_{Shv_{Ŝ}(X)}` has essentially `u`-small values.
  have hF₀_small : ∀ x : (LTopObj X).1 _⦋0⦌,
      IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv
          ((largeSpaceSheavesEvaluation.{u} (LTopObj X).1 x).app (op ⦋0⦌) descent.fiberSheafX)).obj := by
    intro x
    let evX := largeSpaceSheavesEvaluation.{u} (LTopObj X).1 x
    have hpb_x : IsPullbackSquare (descent.fiberSquareX ≫ evX) :=
      (isPullbackSquare_largeSpaceSheaves_iff (LTopObj X).1 descent.fiberSquareX).1
        descent.isPullbackSquare_fiberSquareX x
    have hfin_x : IsFinal largeSpaces.{u} (evX.app (op ⦋0⦌) descent.finalX) :=
      (isFinal_largeSpaceSheaves_iff (LTopObj X).1 descent.finalX).1 descent.isFinal_finalX x
    let Yx := (D.etaleSliceFunctor X).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up x))
    have hev_eq : sheavesOnLTopRestriction D X ≫ evX = sheavesOnLTopEvaluation D Yx :=
      sheavesOnLTopRestriction_eval D X x
    have hSides_x : IsSquareWithSides (descent.fiberSquareX ≫ evX)
        (descent.fiberToFinalX.map evX) (descent.fiberToFX.map evX)
        (descent.sectionX.map evX) ((α.map (sheavesOnLTopRestriction D X)).map evX) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
          ← descent.isSquareWithSides_fiberSquareX.left, Equiv.apply_symm_apply]; rfl
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
          ← descent.isSquareWithSides_fiberSquareX.top, Equiv.apply_symm_apply]; rfl
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
          ← descent.isSquareWithSides_fiberSquareX.bottom, Equiv.apply_symm_apply]; rfl
      · apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp,
          ← descent.isSquareWithSides_fiberSquareX.right, Equiv.apply_symm_apply]; rfl
    have hF_eq : evX.app (op ⦋0⦌) ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) F) =
        (sheavesOnLTopEvaluation D Yx).app (op ⦋0⦌) F := by
      have h := congrArg (fun k : (sheavesOnLTop D : SSet.{u + 2}) ⟶ largeSpaces.{u} ↦
        k.app (op ⦋0⦌) F) hev_eq
      exact h
    have hG_eq : evX.app (op ⦋0⦌) ((sheavesOnLTopRestriction D X).app (op ⦋0⦌) G) =
        (sheavesOnLTopEvaluation D Yx).app (op ⦋0⦌) G := by
      have h := congrArg (fun k : (sheavesOnLTop D : SSet.{u + 2}) ⟶ largeSpaces.{u} ↦
        k.app (op ⦋0⦌) G) hev_eq
      exact h
    have hα_edge : ((α.map (sheavesOnLTopRestriction D X)).map evX).edge =
        (α.map (sheavesOnLTopEvaluation D Yx)).edge := by
      have h := congrArg (fun k : (sheavesOnLTop D : SSet.{u + 2}) ⟶ largeSpaces.{u} ↦
        k.app (op ⦋1⦌) α.edge) hev_eq
      exact h
    refine hSmall Yx (evX.app (op ⦋0⦌) descent.fiberSheafX) (evX.app (op ⦋0⦌) descent.finalX)
      hfin_x (descent.fiberSquareX ≫ evX) (descent.fiberToFinalX.map evX)
      ((descent.fiberToFX.map evX).ofEq rfl hF_eq)
      ((descent.sectionX.map evX).ofEq rfl hG_eq) hpb_x ?_
    exact ⟨hSides_x.left, hSides_x.top, hSides_x.bottom, by rw [← hα_edge]; exact hSides_x.right⟩
  -- Step 3: Apply HTT Proposition 5.5.2.2 (`exists_representingObject_largeSpaceSheaf_of_essentiallySmall`)
  -- to obtain a representing object `U ∈ X` for `F₀`.
  have hF₀_lim : PreservesSmallLimits.{u, u + 2}
      ((functionSpaceVertexEquiv _ _).symm descent.fiberSheafX.val) :=
    (mem_sheavesOn_vertex _ _ _).1 descent.fiberSheafX.property
  obtain ⟨U, hRep⟩ := exists_representingObject_largeSpaceSheaf_of_essentiallySmall
    (LTopObj_isInfinityTopos X)
    ((functionSpaceVertexEquiv _ _).symm descent.fiberSheafX.val)
    hF₀_lim (fun x ↦ by
      have hx := hF₀_small x
      have hev : (largeSpaceSheavesEvaluation.{u} (LTopObj X).1 x).app (op ⦋0⦌) descent.fiberSheafX =
          ((functionSpaceVertexEquiv _ _).symm descent.fiberSheafX.val).app (op ⦋0⦌)
            (opObjEquiv.symm (ULift.up x)) :=
        sheavesOnEvaluation_app_vertex _ _ descent.fiberSheafX (ULift.up x)
      rwa [hev] at hx)
  refine ⟨U, ?_⟩
  -- Step 4–5: Obtain `β : e_{X_{/U}} ⟶ F` and prove `IsIso (homMk β)` pointwise and fiberwise.
  obtain ⟨β, γ, hβα, hDesc⟩ := descent.comparisonOfRepresenting U hRep
  have hβ_iso : IsIso (homMk β) := by
    rw [isIso_homMk_sheavesOnLTop_iff]
    intro Y
    have hcomp_Y : homMk (β.map (sheavesOnLTopEvaluation D Y)) ≫
        homMk (α.map (sheavesOnLTopEvaluation D Y)) =
        homMk (γ.map (sheavesOnLTopEvaluation D Y)) := by
      change (mapHomotopyCategory (sheavesOnLTopEvaluation D Y)).map (homMk β) ≫
          (mapHomotopyCategory (sheavesOnLTopEvaluation D Y)).map (homMk α) =
          (mapHomotopyCategory (sheavesOnLTopEvaluation D Y)).map (homMk γ)
      rw [← CategoryTheory.Functor.map_comp, hβα]
    refine isIso_homMk_of_fiber_equivalences_spaces
      (β.map (sheavesOnLTopEvaluation D Y))
      (γ.map (sheavesOnLTopEvaluation D Y))
      (α.map (sheavesOnLTopEvaluation D Y)) hcomp_Y fun y ↦ ?_
    obtain ⟨f, σShv, F'', tY, htY, pYt, pYLf, tYLg, hRightEq, hOuterPb, hLeftSides, hBot, hFibOfComp⟩ :=
      hDesc Y y
    have hRightPb : IsPullbackSquare (rightSquareInclusion ≫ σShv) := by
      rw [hRightEq]
      exact hUniv f
    -- Pullback pasting + left exactness of `\hat{f}^*` yields `F'' ≃ \hat{f}^*(F₀)`!
    obtain ⟨-, eComp, heComp_iso, -⟩ :=
      isIso_homMk_pullback_comparison_of_leftExact
        (D.isLeftExact_largePullback f)
        descent.isPullbackSquare_fiberSquareX
        descent.isSquareWithSides_fiberSquareX
        descent.isFinal_finalX
        hRightPb hOuterPb htY hLeftSides hBot
    exact hFibOfComp eComp heComp_iso
  exact ⟨asIso (homMk β)⟩

end

end HigherToposTheory
