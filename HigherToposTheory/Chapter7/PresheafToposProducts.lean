module

public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.GiraudFiniteLimitPresentation
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.PresheafProductTopoi
public import HigherToposTheory.Chapter7.RTopMappingSpaces
public import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.EquivalenceCoreAdjunction
import HigherToposTheory.Chapter4.FatJoin
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter5.YonedaValueUniverse
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.ClosedSubtoposPullback
import all HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.ToposSpaceTensoring
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Presheaves with values in an ∞-topos as a product of ∞-topoi (HTT Lemma 7.3.3.8)

Formalization of **HTT Lemma 7.3.3.8** (Lurie, *Higher Topos Theory*, April 9, 2017,
[PDF pp. 784–785](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=784), printed pp. 766–767):

Let `C` be a small ∞-category which admits finite limits and contains a final object `1_C = c₀`,
let `X` and `Y` be ∞-topoi, and let `p_* : X ⟶ S` be a geometric morphism (essentially unique by
HTT Proposition 6.3.4.1). Then the maps
```
P(C)  <--P_*--  P(C; X)  --e_{1_C}-->  X
```
induce a categorical equivalence of ∞-categories
```
Fun_*(Y, P(C; X)) ⟶ Fun_*(Y, X) × Fun_*(Y, P(C))
```
(`categoricalEquivalences_presheafToposProductComparison`). In particular, on mapping spaces (the
largest Kan complexes, which compute mapping spaces in `RTop`), the induced map is a homotopy
equivalence (`hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafToposProductComparison`), so
`P(C; X)` is a product of `P(C)` and `X` in the ∞-category `RTop` of ∞-topoi.

Here `e_{1_C} : P(C; X) ⟶ X` (`evalAtFinal C c₀ X`) denotes evaluation at `1_C ∈ C`, and
`P_* : P(C; X) ⟶ P(C)` (`presheavesPostcomp C p_*`) is given by composition with `p_*`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse leftFibrations quasicategory_ulift_iff
    arrowEndpoint categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open HigherToposTheory.PresheafProductTopoi
  (geometricPushforwardPostcomposition geometricPushforwardPostcomposition_ι
    geometricPushforwardPostcomposition_vertex geometricPushforwardVertex)
open HigherToposTheory.FilteredDiagonalBaseChange (diagonalFunctor diagonalFunctor_comp_evalAtVertex)
open HigherToposTheory.ToposSpaceTensoring
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.PresheafToposProducts

noncomputable section

/-! ### Section 0: Small edge and evaluation helpers -/

section Helpers

set_option backward.isDefEq.respectTransparency false

private theorem isIso_homMk_ofEq_iff' {C : SSet.{v}} {x y x' y' : C _⦋0⦌}
    (e : SSet.Edge x y) (hx : x = x') (hy : y = y') :
    IsIso (homMk (e.ofEq hx hy)) ↔ IsIso (homMk e) := by
  subst hx; subst hy; rfl

private theorem isEquivalenceEdge_of_edge' {C : SSet.{v}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : SSet.Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (homMk e) := by
  unfold IsEquivalenceEdge
  have h1 : Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) =
      e.ofEq (by simp [e.src_eq]) (by simp [e.tgt_eq]) := by
    apply Edge.ext
    exact Equiv.apply_symm_apply _ _
  rw [h1, isIso_homMk_ofEq_iff']

private theorem isEquivalenceEdge_iff_isIso_edgeOfSimplicialMap {C : SSet.{v}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{v}) ⟶ C) :
    IsEquivalenceEdge f ↔ IsIso (homMk (edgeOfSimplicialMap f)) := by
  have h := isEquivalenceEdge_of_edge' (edgeOfSimplicialMap f)
  have hf : SSet.yonedaEquiv.symm (edgeOfSimplicialMap f).edge = f :=
    Equiv.symm_apply_apply _ _
  rwa [hf] at h

private theorem pre_comp_evalAtVertex {I J C : SSet.{v}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex t C = evalAtVertex (i.app (op ⦋0⦌) t) C := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc,
    show lift (SSet.const t) (𝟙 ((ihom I).obj C)) ≫ (i ▷ (ihom I).obj C) =
        lift (SSet.const (i.app (op ⦋0⦌) t)) (𝟙 ((ihom I).obj C)) by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      · simp]
  rw [← Category.id_comp (evalAtVertex _ C), comp_evalAtVertex, uncurry_id_eq_ev]

private theorem evalAtVertex_app_vertexEquiv {Y D : SSet.{v}} (y : Y _⦋0⦌)
    (v : (functorSimplicialSet Y D) _⦋0⦌) :
    (evalAtVertex y D).app (op ⦋0⦌) v = (functorSimplicialSetVertexEquiv Y D v).app (op ⦋0⦌) y := by
  have h1 := congrArg (SSet.yonedaEquiv (n := ⦋0⦌))
    (const_functorVertex_comp_evalAtVertex (K := (Δ[0] : SSet.{v})) (A := Y) (X := D)
      (functorSimplicialSetVertexEquiv Y D v) y)
  rw [Equiv.symm_apply_apply, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h1
  exact h1

end Helpers

/-! ### Section 1: Evaluation at a final object and `P(C; X)` as an ∞-topos -/

section InitialEvalAdjunction

set_option backward.isDefEq.respectTransparency false

/-- Every map out of `Δ[0]` is a monomorphism. -/
private theorem mono_const_stdSimplex_zero {A : SSet.{v}} (a₀ : A _⦋0⦌) :
    Mono (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y _
  exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- For an initial object `a₀` of a quasicategory `A`, there is a cylinder `W : A ⊗ Δ[1] ⟶ A`
from `const a₀` to `𝟙 A` which is constant on `a₀`. -/
private theorem exists_initial_cylinder {A : SSet.{v}} [A.Quasicategory] {a₀ : A _⦋0⦌}
    (ha₀ : IsInitial A a₀) :
    ∃ W : A ⊗ (Δ[1] : SSet.{v}) ⟶ A,
      SSet.ι₀ ≫ W = SSet.const a₀ ∧
      SSet.ι₁ ≫ W = 𝟙 A ∧
      (SSet.const a₀ ▷ (Δ[1] : SSet.{v})) ≫ W = fst (Δ[0] : SSet.{v}) Δ[1] ≫ SSet.const a₀ := by
  let p := simplicialUndercategoryProjection (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A)
  have hp : trivialKanFibrations p :=
    (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection a₀).1 ha₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  let v₀ : (simplicialUndercategory (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (SSet.const a₀)).symm
      ⟨SSet.const a₀, SSet.comp_const _ _⟩
  have hv₀_val : (simplicialUndercategoryHomEquiv (SSet.const a₀) Δ[0]
      (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ _)).val = SSet.const a₀ := by
    have h1 : (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ _) = SSet.yonedaEquiv.symm v₀ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    rw [h1, ← simplicialUndercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val
      ((simplicialUndercategoryVertexEquiv (SSet.const a₀)).apply_symm_apply _)
  have hv₀_proj : (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ _) ≫ p = SSet.const a₀ := by
    change SSet.const v₀ ≫ simplicialUndercategoryProjection (SSet.const a₀) = SSet.const a₀
    rw [simplicialUndercategoryProjection_homEquiv (SSet.const a₀)
      (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ _), hv₀_val, SSet.comp_const]
  have hMono : Mono (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A) := mono_const_stdSimplex_zero a₀
  have sq : CommSq (SSet.const v₀ : (Δ[0] : SSet.{v}) ⟶ _) (SSet.const a₀) p (𝟙 A) :=
    ⟨by rw [hv₀_proj, Category.comp_id]⟩
  obtain ⟨l⟩ := (hp (SSet.const a₀) hMono).sq_hasLift sq |>.exists_lift
  let s : A ⟶ simplicialUndercategory (SSet.const a₀) := l.l
  have hs_proj : s ≫ p = 𝟙 A := l.fac_right
  have hs_pt : SSet.const a₀ ≫ s = SSet.const v₀ := l.fac_left
  let c : simplicialJoin (Δ[0] : SSet.{v}) A ⟶ A :=
    (simplicialUndercategoryHomEquiv (SSet.const a₀) A s).val
  have hc_inl : simplicialJoinInl (Δ[0] : SSet.{v}) A ≫ c = SSet.const a₀ :=
    (simplicialUndercategoryHomEquiv (SSet.const a₀) A s).property
  have hc_inr : simplicialJoinInr (Δ[0] : SSet.{v}) A ≫ c = 𝟙 A :=
    (simplicialUndercategoryProjection_homEquiv (SSet.const a₀) s).symm.trans hs_proj
  have hc_pt : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{v}) ×ₘ (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A)) ≫ c =
      SSet.const a₀ := by
    rw [← simplicialUndercategoryHomEquiv_naturality, hs_pt]
    exact hv₀_val
  let φ : A ⊗ (Δ[1] : SSet.{v}) ⟶ ((Δ[0] : SSet.{v}) ⊗ A) ⊗ Δ[1] :=
    (lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A)) ▷ (Δ[1] : SSet.{v})
  let W : A ⊗ (Δ[1] : SSet.{v}) ⟶ A := φ ≫ fatJoinCylinderComparison Δ[0] A ≫ c
  refine ⟨W, ?_, ?_, ?_⟩
  · have h0 : SSet.ι₀ ≫ φ = lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ SSet.ι₀ := rfl
    rw [← Category.assoc, h0, Category.assoc,
      ← Category.assoc SSet.ι₀ (fatJoinCylinderComparison Δ[0] A),
      ι₀_fatJoinCylinderComparison, Category.assoc, hc_inl, lift_fst_assoc, SSet.comp_const]
  · have h1 : SSet.ι₁ ≫ φ = lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ SSet.ι₁ := rfl
    rw [← Category.assoc, h1, Category.assoc,
      ← Category.assoc SSet.ι₁ (fatJoinCylinderComparison Δ[0] A),
      ι₁_fatJoinCylinderComparison, Category.assoc, hc_inr, Category.comp_id, lift_snd]
  · have hnat : (SSet.const a₀ ▷ (Δ[1] : SSet.{v})) ≫ φ =
        ((lift (𝟙 (Δ[0] : SSet.{v})) (𝟙 (Δ[0] : SSet.{v}))) ▷ (Δ[1] : SSet.{v})) ≫
          ((𝟙 (Δ[0] : SSet.{v}) ⊗ₘ SSet.const a₀) ▷ (Δ[1] : SSet.{v})) := by
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, hnat, Category.assoc,
      ← Category.assoc ((𝟙 (Δ[0] : SSet.{v}) ⊗ₘ SSet.const a₀) ▷ (Δ[1] : SSet.{v})),
      fatJoinCylinderComparison_naturality, Category.assoc, hc_pt, SSet.comp_const, SSet.comp_const]
    exact (SSet.comp_const _ _).symm

/-- **Constant diagram is left adjoint to evaluation at an initial object.**
For any quasicategory `A` with an initial object `a₀` and any quasicategory `X`,
`diagonalFunctor A X : X ⟶ Fun(A, X)` is left adjoint to `evalAtVertex a₀ X`. -/
theorem isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex
    {A X : SSet.{v}} [A.Quasicategory] [X.Quasicategory] {a₀ : A _⦋0⦌} (ha₀ : IsInitial A a₀) :
    IsQuasicategoryLeftAdjoint (diagonalFunctor A X) (evalAtVertex a₀ X) := by
  let : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory A X
  obtain ⟨W, hW₀, hW₁, hWa₀⟩ := exists_initial_cylinder ha₀
  have hsq : diagonalFunctor A X ≫ evalAtVertex a₀ X = 𝟙 X :=
    diagonalFunctor_comp_evalAtVertex A X a₀
  have heval : evalAtVertex a₀ X =
      (pre (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A)).app X ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X := by
    rw [pre_comp_evalAtVertex]
    congr 1
    change a₀ = A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a₀
    rw [SimplexCategory.const_eq_id, op_id, A.map_id_apply]
  have hdiag : (pre (stdSimplex.isTerminalObj₀.from A)).app X =
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X ≫ diagonalFunctor A X := by
    apply uncurry_injective
    rw [uncurry_pre, uncurry_natural_left, diagonalFunctor, uncurry_curry]
    have hs : snd (Δ[0] : SSet.{v}) ((ihom (Δ[0] : SSet.{v})).obj X) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    have hev0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev (Δ[0] : SSet.{v})).app X = evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X := by
      rw [← Category.id_comp (evalAtVertex _ X), comp_evalAtVertex, uncurry_id_eq_ev]
    calc (stdSimplex.isTerminalObj₀.from A ▷ (ihom (Δ[0] : SSet.{v})).obj X) ≫
            (ihom.ev (Δ[0] : SSet.{v})).app X
        = (stdSimplex.isTerminalObj₀.from A ▷ (ihom (Δ[0] : SSet.{v})).obj X) ≫
            (snd (Δ[0] : SSet.{v}) _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) ≫
            (ihom.ev (Δ[0] : SSet.{v})).app X := by rw [hs, Category.id_comp]
      _ = (stdSimplex.isTerminalObj₀.from A ▷ (ihom (Δ[0] : SSet.{v})).obj X ≫
            snd (Δ[0] : SSet.{v}) _) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X := by
          rw [Category.assoc (snd _ _), hev0, ← Category.assoc]
      _ = (A ◁ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X) ≫ snd A X := by
          rw [whiskerRight_snd, whiskerLeft_snd]
  have hdiag_const : (pre (SSet.const a₀ : A ⟶ A)).app X =
      evalAtVertex a₀ X ≫ diagonalFunctor A X := by
    have hcomp : (SSet.const a₀ : A ⟶ A) = stdSimplex.isTerminalObj₀.from A ≫ SSet.const a₀ :=
      (SSet.comp_const _ _).symm
    rw [hcomp, pre_map, NatTrans.comp_app, hdiag, ← Category.assoc, ← heval]
  have hdiag_id : diagonalFunctor A X =
      diagonalFunctor (Δ[0] : SSet.{v}) X ≫ (pre (stdSimplex.isTerminalObj₀.from A)).app X := by
    rw [hdiag, ← Category.assoc, diagonalFunctor_comp_evalAtVertex, Category.id_comp]
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨IrreducibleSpaceShape.strictIdentityUnit hsq,
      IrreducibleSpaceShape.splitAdjunctionUnit_isUnit hsq (IrreducibleSpaceShape.preCylinder W X)
        ?_ ?_ ?_ ?_⟩
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl, hW₀, hdiag_const]
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl, hW₁, pre_id, NatTrans.id_app]
  · rw [hdiag_id, comp_whiskerRight, Category.assoc, IrreducibleSpaceShape.pre_preCylinder,
      show W ≫ stdSimplex.isTerminalObj₀.from A =
          fst A (Δ[1] : SSet.{v}) ≫ stdSimplex.isTerminalObj₀.from A from
        stdSimplex.isTerminalObj₀.hom_ext _ _,
      IrreducibleSpaceShape.preCylinder_fst, whiskerRight_fst_assoc]
  · rw [heval, ← Category.assoc, IrreducibleSpaceShape.preCylinder_pre, hWa₀,
      IrreducibleSpaceShape.preCylinder_fst, Category.assoc]

/-- The lifted opposite vertex corresponding to a vertex `c` of `C`. -/
abbrev opLiftVertex {C : SSet.{u}} (c : C _⦋0⦌) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌ :=
  ULift.up (SSet.opObjEquiv.symm c)

/-- A final object of `C` becomes an initial object of `ULift(Cᵒᵖ)`. -/
theorem isInitial_opLiftVertex_of_isFinal {C : SSet.{u}} [C.Quasicategory] {c₀ : C _⦋0⦌}
    (hc₀ : IsFinal C c₀) :
    IsInitial ((SSet.uliftFunctor.{u + 1, u}).obj C.op) (opLiftVertex c₀) := by
  have : C.op.Quasicategory := quasicategory_op
  have hInit : IsInitial C.op (SSet.opObjEquiv.symm c₀) :=
    (isFinal_iff_isInitial_op c₀).1 hc₀
  exact (isInitial_ulift_iff (X := C.op) (x := SSet.opObjEquiv.symm c₀)).2 hInit

/-- The evaluation map `e_c : P(C; X) ⟶ X` at a vertex `c` of `C`. -/
abbrev evalAtFinal (C : SSet.{u}) (c : C _⦋0⦌) (X : SSet.{u + 1}) :
    presheavesWith.{u + 1, u} X C ⟶ X :=
  evalAtVertex (opLiftVertex c) X

/-- Postcomposition `P_* : P(C; X) ⟶ P(C)` with a functor `p_* : X ⟶ S`. -/
abbrev presheavesPostcomp (C : SSet.{u}) {X : SSet.{u + 1}} (pR : X ⟶ spaces.{u}) :
    presheavesWith.{u + 1, u} X C ⟶ presheaves C :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map pR

/-- `P(C; X)` is an ∞-topos for every ∞-topos `X` and every small ∞-category `C`. -/
theorem isInfinityTopos_presheavesWith {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheavesWith.{u + 1, u} X C) := by
  have : C.op.Quasicategory := quasicategory_op
  exact FilteredDiagonalBaseChange.isInfinityTopos_functorSimplicialSet_ulift hX C.op

/-- The constant presheaf functor `X ⟶ P(C; X)` is left adjoint to evaluation at a final object
`1_C ∈ C`. -/
theorem isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtFinal
    (C : SSet.{u}) [C.Quasicategory] {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    (X : SSet.{u + 1}) [X.Quasicategory] :
    IsQuasicategoryLeftAdjoint
      (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X)
      (evalAtFinal C c₀ X) := by
  have : C.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  exact isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex
    (isInitial_opLiftVertex_of_isFinal hc₀)

/-- Evaluation at a final object `e_{1_C} : P(C; X) ⟶ X` is a geometric morphism whenever `X`
admits finite limits (in particular, whenever `X` is an ∞-topos). -/
theorem isGeometricPushforward_evalAtFinal (C : SSet.{u}) [C.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {X : SSet.{u + 1}} [X.Quasicategory]
    (hFin : AdmitsFiniteColimits X.op) :
    IsGeometricPushforward (evalAtFinal C c₀ X) :=
  ⟨diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X,
    isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtFinal C hc₀ X,
    FilteredDiagonalBaseChange.isLeftExact_diagonalFunctor _ X hFin⟩

/-- Postcomposition `P_* : P(C; X) ⟶ P(C)` with a geometric pushforward `p_* : X ⟶ S` is a
geometric pushforward. -/
theorem isGeometricPushforward_presheavesPostcomp (C : SSet.{u}) {X : SSet.{u + 1}}
    [X.Quasicategory] {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) :
    IsGeometricPushforward (presheavesPostcomp C pR) := by
  obtain ⟨pL, hadj, hlex⟩ := hpR
  exact ⟨(ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map pL,
    FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hadj _,
    FilteredDiagonalBaseChange.isLeftExact_ihom_map
      isInfinityTopos_spaces.{u}.admitsFiniteColimits_op hlex⟩

/-- The evaluation geometric morphism `e_{1_C} : P(C; X) ⟶ X` packaged as a `GeometricMorphism`. -/
def evalAtFinalGeometricMorphism (C : SSet.{u}) [C.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    GeometricMorphism.{u, u + 1} (presheavesWith.{u + 1, u} X C) X :=
  have := hX.quasicategory_ambient
  ⟨isInfinityTopos_presheavesWith hX C, hX, evalAtFinal C c₀ X,
    diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X,
    isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtFinal C hc₀ X,
    FilteredDiagonalBaseChange.isLeftExact_diagonalFunctor _ X hX.admitsFiniteColimits_op⟩

/-- The postcomposition geometric morphism `P_* : P(C; X) ⟶ P(C)` packaged as a
`GeometricMorphism`. -/
def presheavesPostcompGeometricMorphism (C : SSet.{u}) [C.Quasicategory] {X : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    GeometricMorphism.{u, u + 1} (presheavesWith.{u + 1, u} X C) (presheaves C) :=
  have := p.sourceTopos.quasicategory_ambient
  ⟨isInfinityTopos_presheavesWith p.sourceTopos C,
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C,
    presheavesPostcomp C p.pushforward,
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map p.inverseImage,
    FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map p.adjunction _,
    FilteredDiagonalBaseChange.isLeftExact_ihom_map
      isInfinityTopos_spaces.{u}.admitsFiniteColimits_op p.leftExact⟩

end InitialEvalAdjunction

/-! ### Section 2: Yoneda corepresentability of evaluation on `P(C)` -/

section YonedaCorepresentability

set_option backward.isDefEq.respectTransparency false

/-- **HTT Lemma 5.1.5.2 in `IsCorepresentedInSmallSpaces` form.**
On `P(C)`, evaluation at `c ∈ C` is corepresented by the representable presheaf `j(c)`. -/
theorem isCorepresentedInSmallSpaces_evalAtVertex {C : SSet.{u}} (c : C _⦋0⦌) :
    IsCorepresentedInSmallSpaces (printedYonedaVertex c)
      (evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let q := evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}
  unfold IsCorepresentedInSmallSpaces
  refine AreHomotopic.symm ?_
  apply areHomotopic_of_leftFibrationCovariantZigzag
  refine Relation.EqvGen.trans _ _ _
    (printedCovariantYonedaRestriction_pointUnder_zigzag (printedYonedaVertex c)) ?_
  let e₁ : Over.mk (simplicialUndercategoryProjection
      (SSet.const (ULift.up (printedYonedaVertex c)) :
        (Δ[0] : SSet.{u + 2}) ⟶ U.obj (presheaves C))) ≅
      (Over.post U).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedYonedaVertex c) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C))) :=
    (Over.isoMk (liftedPointUnderIso' (printedYonedaVertex c))
      (liftedPointUnderIso'_projection (printedYonedaVertex c))).symm
  have hz₁ : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up (printedYonedaVertex c)) :
          (Δ[0] : SSet.{u + 2}) ⟶ U.obj (presheaves C))))
      ((Over.post U).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedYonedaVertex c) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C)))) :=
    LeftFibrationCovariantZigzag.of_iso e₁
      ((leftFibrations_ulift_iff _).2 (leftFibrations_pointUnder (printedYonedaVertex c)))
  have hz₂ : LeftFibrationCovariantZigzag
      ((Over.post U).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedYonedaVertex c) : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C))))
      ((Over.post U).obj (Over.mk (pullback.snd pointedSpacesProjection q))) :=
    zigzag_ulift' (printedYonedaEvaluation_corepresentable c)
  have hz₃ : LeftFibrationCovariantZigzag
      ((Over.post U).obj (Over.mk (pullback.snd pointedSpacesProjection q)))
      (Over.mk (pullback.snd pointedSpacesProjection.{u + 1}
        (U.map q ≫ spacesValueUniverseLift.{u}))) :=
    LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso.{u} q)
      (leftFibrations.of_isPullback
        (IsPullback.of_hasPullback pointedSpacesProjection.{u + 1} _)
        leftFibrations_pointedSpacesProjection)
  exact Relation.EqvGen.trans _ _ _ hz₁ (Relation.EqvGen.trans _ _ _ hz₂ hz₃)

end YonedaCorepresentability

/-! ### Section 3: Currying and swap isomorphisms for `P(C; P(D))` -/

section PresheafIsos

set_option backward.isDefEq.respectTransparency false

/-- `ULift((C ⊗ D)ᵒᵖ) ≅ ULift(Cᵒᵖ) ⊗ ULift(Dᵒᵖ)`. -/
def opLiftProdIso (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D).op ≅
      (SSet.uliftFunctor.{u + 1, u}).obj C.op ⊗ (SSet.uliftFunctor.{u + 1, u}).obj D.op :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ (ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x.down).1),
        ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x.down).2))
      invFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm
        (SSet.opObjEquiv x.1.down, SSet.opObjEquiv x.2.down))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- Currying isomorphism `(ihom A).obj ((ihom B).obj Z) ≅ (ihom (B ⊗ A)).obj Z`,
matching `uncurry : (T ⟶ (ihom A).obj ((ihom B).obj Z)) ≃ (A ⊗ T ⟶ (ihom B).obj Z) ≃ (B ⊗ (A ⊗ T) ⟶ Z)`. -/
def ihomCurrySwapIso (A B Z : SSet.{v}) :
    (ihom A).obj ((ihom B).obj Z) ≅ (ihom (B ⊗ A)).obj Z where
  hom := curry ((α_ B A _).hom ≫ uncurry (uncurry (𝟙 ((ihom A).obj ((ihom B).obj Z)))))
  inv := curry (curry ((α_ B A _).inv ≫ uncurry (𝟙 ((ihom (B ⊗ A)).obj Z))))
  hom_inv_id := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hnat : (B ◁ (A ◁ curry ((α_ B A _).hom ≫
          uncurry (uncurry (𝟙 ((ihom A).obj ((ihom B).obj Z))))))) ≫
          (α_ B A ((ihom (B ⊗ A)).obj Z)).inv =
        (α_ B A ((ihom A).obj ((ihom B).obj Z))).inv ≫
          ((B ⊗ A) ◁ curry ((α_ B A _).hom ≫
            uncurry (uncurry (𝟙 ((ihom A).obj ((ihom B).obj Z)))))) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [← Category.assoc, hnat, Category.assoc, ← uncurry_natural_left, Category.comp_id,
      uncurry_curry, Iso.inv_hom_id_assoc]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hnat : ((B ⊗ A) ◁ curry (curry ((α_ B A _).inv ≫ uncurry (𝟙 ((ihom (B ⊗ A)).obj Z))))) ≫
          (α_ B A ((ihom A).obj ((ihom B).obj Z))).hom =
        (α_ B A ((ihom (B ⊗ A)).obj Z)).hom ≫
          (B ◁ (A ◁ curry (curry ((α_ B A _).inv ≫ uncurry (𝟙 ((ihom (B ⊗ A)).obj Z)))))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hnat, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left,
      Category.comp_id, uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]

/-- Isomorphism `P(C; P(D)) ≅ P(C ⊗ D)`. -/
def presheavesWithPresheavesIsoProd (C D : SSet.{u}) :
    presheavesWith.{u + 1, u} (presheaves D) C ≅ presheaves (C ⊗ D) :=
  ihomCurrySwapIso _ _ spaces.{u} ≪≫
    (internalHom.mapIso ((opLiftProdIso C D ≪≫ β_ _ _).op)).app spaces.{u}

/-- Swap isomorphism `P(C; P(D)) ≅ P(D; P(C))`. -/
def presheavesWithPresheavesSwapIso (C D : SSet.{u}) :
    presheavesWith.{u + 1, u} (presheaves D) C ≅ presheavesWith.{u + 1, u} (presheaves C) D :=
  ihomCurrySwapIso _ _ spaces.{u} ≪≫
    (internalHom.mapIso (β_ _ _).op).app spaces.{u} ≪≫
    (ihomCurrySwapIso _ _ spaces.{u}).symm

/-- `presheavesWithPresheavesIsoProd` intertwines `(ihom C').map (evalAtFinal D d₀ S)` with
`presheaves.restrict (productSliceLeft C d₀)`. -/
theorem presheavesWithPresheavesIsoProd_left (C : SSet.{u}) {D : SSet.{u}} (d₀ : D _⦋0⦌) :
    (presheavesWithPresheavesIsoProd C D).hom ≫
        presheaves.restrict (productSliceLeft C d₀) =
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map (evalAtFinal D d₀ spaces.{u}) := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let P := (ihom C').obj ((ihom D').obj spaces.{u})
  change ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫
      (pre ((opLiftProdIso C D).hom ≫ (β_ C' D').hom)).app spaces.{u}) ≫
      presheaves.restrict (productSliceLeft C d₀) =
    (ihom C').map (evalAtVertex (opLiftVertex d₀) spaces.{u})
  apply uncurry_injective
  rw [presheaves.restrict_uncurry, uncurry_pre_app, ← Category.assoc, ← comp_whiskerRight]
  have hcomp : presheaves.oppositeLift (productSliceLeft C d₀) ≫ (opLiftProdIso C D).hom ≫
      (β_ C' D').hom = lift (SSet.const (opLiftVertex d₀)) (𝟙 C') := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [hcomp]
  dsimp only [ihomCurrySwapIso]
  rw [uncurry_curry, ← Category.id_comp ((ihom C').map _), uncurry_natural_right, uncurry_id_eq_ev,
    comp_evalAtVertex, ← Category.assoc]
  rw [show lift (SSet.const (opLiftVertex d₀)) (𝟙 C') ▷ P ≫ (α_ D' C' P).hom =
      lift (SSet.const (opLiftVertex d₀)) (𝟙 (C' ⊗ P)) by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl]

/-- `presheavesWithPresheavesIsoProd` intertwines `evalAtFinal C c₀ (presheaves D)` with
`presheaves.restrict (productSliceRight c₀ D)`. -/
theorem presheavesWithPresheavesIsoProd_right {C : SSet.{u}} (c₀ : C _⦋0⦌) (D : SSet.{u}) :
    (presheavesWithPresheavesIsoProd C D).hom ≫
        presheaves.restrict (productSliceRight c₀ D) =
      evalAtFinal C c₀ (presheaves D) := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let P := (ihom C').obj ((ihom D').obj spaces.{u})
  change ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫
      (pre ((opLiftProdIso C D).hom ≫ (β_ C' D').hom)).app spaces.{u}) ≫
      presheaves.restrict (productSliceRight c₀ D) =
    evalAtVertex (opLiftVertex c₀) ((ihom D').obj spaces.{u})
  apply uncurry_injective
  rw [presheaves.restrict_uncurry, uncurry_pre_app, ← Category.assoc, ← comp_whiskerRight]
  have hcomp : presheaves.oppositeLift (productSliceRight c₀ D) ≫ (opLiftProdIso C D).hom ≫
      (β_ C' D').hom = lift (𝟙 D') (SSet.const (opLiftVertex c₀)) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [hcomp]
  dsimp only [ihomCurrySwapIso]
  rw [uncurry_curry, ← Category.assoc,
    ← Category.id_comp (evalAtVertex (opLiftVertex c₀) ((ihom D').obj spaces.{u})),
    comp_evalAtVertex, uncurry_natural_left]
  congr 1

/-- `presheavesWithPresheavesSwapIso` intertwines `evalAtFinal C c (presheaves D)` with
`(ihom D').map (evalAtFinal C c spaces.{u})` for every vertex `c` of `C`. -/
theorem presheavesWithPresheavesSwapIso_eval (C D : SSet.{u}) (c : C _⦋0⦌) :
    (presheavesWithPresheavesSwapIso C D).hom ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).map (evalAtFinal C c spaces.{u}) =
      evalAtFinal C c (presheaves D) := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let P := (ihom C').obj ((ihom D').obj spaces.{u})
  change ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫
      (pre (β_ C' D').hom).app spaces.{u} ≫
      (ihomCurrySwapIso D' C' spaces.{u}).inv) ≫
      (ihom D').map (evalAtVertex (opLiftVertex c) spaces.{u}) =
    evalAtVertex (opLiftVertex c) ((ihom D').obj spaces.{u})
  apply uncurry_injective
  rw [uncurry_natural_right]
  have h1 : uncurry ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫
        (pre (β_ C' D').hom).app spaces.{u} ≫
        (ihomCurrySwapIso D' C' spaces.{u}).inv) =
      (D' ◁ ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫ (pre (β_ C' D').hom).app spaces.{u})) ≫
        curry ((α_ C' D' _).inv ≫ uncurry (𝟙 ((ihom (C' ⊗ D')).obj spaces.{u}))) := by
    rw [← Category.assoc, uncurry_natural_left]
    dsimp only [ihomCurrySwapIso]
    rw [uncurry_curry]
  rw [h1, Category.assoc, comp_evalAtVertex, uncurry_curry]
  have hL : (D' ◁ ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫ (pre (β_ C' D').hom).app spaces.{u})) ≫
      lift (SSet.const (opLiftVertex c)) (𝟙 (D' ⊗ (ihom (C' ⊗ D')).obj spaces.{u})) ≫
      (α_ C' D' ((ihom (C' ⊗ D')).obj spaces.{u})).inv ≫
      uncurry (𝟙 ((ihom (C' ⊗ D')).obj spaces.{u})) =
      lift (SSet.const (opLiftVertex c)) (𝟙 (D' ⊗ P)) ≫
        (α_ C' D' P).inv ≫
        ((C' ⊗ D') ◁ ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫ (pre (β_ C' D').hom).app spaces.{u})) ≫
        uncurry (𝟙 ((ihom (C' ⊗ D')).obj spaces.{u})) := by
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [hL, ← uncurry_natural_left, Category.comp_id, uncurry_pre_app]
  dsimp only [ihomCurrySwapIso]
  rw [uncurry_curry,
    ← Category.id_comp (evalAtVertex (opLiftVertex c) ((ihom D').obj spaces.{u})),
    comp_evalAtVertex, uncurry_natural_left, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1

end PresheafIsos

/-! ### Section 4: The locality and essential-image argument -/

section LocalityArgument

set_option backward.isDefEq.respectTransparency false

/-- In any category, a morphism between binary products whose projections match two isomorphisms
is itself an isomorphism. -/
private theorem isIso_of_isHoProduct_square {C : SSet.{v}}
    {p₀ p₁ a₀ a₁ b₀ b₁ : C _⦋0⦌}
    {pr₁0 : HomotopyCategory.mk p₀ ⟶ HomotopyCategory.mk a₀}
    {pr₂0 : HomotopyCategory.mk p₀ ⟶ HomotopyCategory.mk b₀}
    {pr₁1 : HomotopyCategory.mk p₁ ⟶ HomotopyCategory.mk a₁}
    {pr₂1 : HomotopyCategory.mk p₁ ⟶ HomotopyCategory.mk b₁}
    (h₀ : SliceClassification.IsHoProduct pr₁0 pr₂0)
    (h₁ : SliceClassification.IsHoProduct pr₁1 pr₂1)
    {f : HomotopyCategory.mk p₀ ⟶ HomotopyCategory.mk p₁}
    {g₁ : HomotopyCategory.mk a₀ ⟶ HomotopyCategory.mk a₁}
    {g₂ : HomotopyCategory.mk b₀ ⟶ HomotopyCategory.mk b₁}
    [IsIso g₁] [IsIso g₂]
    (hf₁ : f ≫ pr₁1 = pr₁0 ≫ g₁) (hf₂ : f ≫ pr₂1 = pr₂0 ≫ g₂) :
    IsIso f := by
  obtain ⟨k, hk⟩ := (h₀ p₁).2 (pr₁1 ≫ inv g₁, pr₂1 ≫ inv g₂)
  have hk₁ : k ≫ pr₁0 = pr₁1 ≫ inv g₁ := congrArg Prod.fst hk
  have hk₂ : k ≫ pr₂0 = pr₂1 ≫ inv g₂ := congrArg Prod.snd hk
  refine ⟨k, ?_, ?_⟩
  · apply (h₀ p₀).1
    refine Prod.ext ?_ ?_
    · change (f ≫ k) ≫ pr₁0 = 𝟙 _ ≫ pr₁0
      rw [Category.assoc, hk₁, ← Category.assoc, hf₁, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · change (f ≫ k) ≫ pr₂0 = 𝟙 _ ≫ pr₂0
      rw [Category.assoc, hk₂, ← Category.assoc, hf₂, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · apply (h₁ p₁).1
    refine Prod.ext ?_ ?_
    · change (k ≫ f) ≫ pr₁1 = 𝟙 _ ≫ pr₁1
      rw [Category.assoc, hf₁, ← Category.assoc, hk₁, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · change (k ≫ f) ≫ pr₂1 = 𝟙 _ ≫ pr₂1
      rw [Category.assoc, hf₂, ← Category.assoc, hk₂, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]

/-- A binary product limit cone in `Y` gives an `IsHoProduct` witness in `Y.HomotopyCategory`
for its two projection edges. -/
private theorem isHoProduct_of_isLimitDiagram_binaryProduct {Y : SSet.{v}} [Y.Quasicategory]
    {d : simplicialLeftCone binaryProductShape.{v} ⟶ Y} (hd : IsLimitDiagram d)
    {p a b : Y _⦋0⦌}
    (hp : limitConeApex d = p)
    (ha : (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ d = SSet.const a)
    (hb : (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) ≫
        simplicialLeftConeDiagram.app binaryProductShape.{v} ≫ d = SSet.const b)
    (e₁ : Edge p a) (e₂ : Edge p b)
    (he₁ : e₁.edge = SSet.yonedaEquiv (leftProjectionConeEdge ≫ d))
    (he₂ : e₂.edge = SSet.yonedaEquiv (rightProjectionConeEdge ≫ d)) :
    SliceClassification.IsHoProduct (homMk e₁) (homMk e₂) := by
  let e := ToposSpaceTensoring.binaryProductShapeIsoNerveBool.{v}
  let q : simplicialJoin (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ⟶ Y :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.inv) ≫ d
  have hq : IsProductDiagram q := (isLimitDiagram_iff_of_iso e.symm d).1 hd
  have hApex : limitConeApex q = p := by
    dsimp only [limitConeApex, q]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    exact hp
  have hVal0 : (simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫ q).app
      (op ⦋0⦌) (discreteVertex (ULift.up false)) = a := by
    have h1 := congrArg SSet.yonedaEquiv (show (SSet.const (discreteVertex (ULift.up false)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
        (simplicialJoinInr (Δ[0] : SSet.{v}) _ ≫ q) = SSet.const a from by
      dsimp only [q]
      rw [← Category.assoc _ _ d, ← Category.assoc _ _ d,
        Category.assoc (SSet.const _), simplicialJoinInr_naturality,
        ← Category.assoc _ _ d, ← Category.assoc (SSet.const _) e.inv,
        ToposSpaceTensoring.binaryProductShapeIsoNerveBool_inv_const_false]
      exact ha)
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h1
  have hVal1 : (simplicialJoinInr (Δ[0] : SSet.{v}) (nerve (Discrete (ULift.{v} Bool))) ≫ q).app
      (op ⦋0⦌) (discreteVertex (ULift.up true)) = b := by
    have h1 := congrArg SSet.yonedaEquiv (show (SSet.const (discreteVertex (ULift.up true)) :
        (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool))) ≫
        (simplicialJoinInr (Δ[0] : SSet.{v}) _ ≫ q) = SSet.const b from by
      dsimp only [q]
      rw [← Category.assoc _ _ d, ← Category.assoc _ _ d,
        Category.assoc (SSet.const _), simplicialJoinInr_naturality,
        ← Category.assoc _ _ d, ← Category.assoc (SSet.const _) e.inv,
        ToposSpaceTensoring.binaryProductShapeIsoNerveBool_inv_const_true]
      exact hb)
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h1
  have hLeg0 : (limitConeLeg q (discreteVertex (ULift.up false))).edge = e₁.edge := by
    rw [limitConeLeg_edge, he₁]
    dsimp only [leftProjectionConeEdge, q]
    congr 1
    rw [← Category.assoc, ← Category.assoc, Category.assoc ((simplicialJoinStdIso 0 0).inv),
      ← Functor.map_comp, show (𝟙 (Δ[0] : SSet.{v}) ×ₘ
        (SSet.const (discreteVertex (ULift.up false)) :
          (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool)))) ≫ (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.inv) =
        𝟙 (Δ[0] : SSet.{v}) ×ₘ (coprod.inl : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) from
      Prod.ext (Category.id_comp _)
        ToposSpaceTensoring.binaryProductShapeIsoNerveBool_inv_const_false,
      Category.assoc]
  have hLeg1 : (limitConeLeg q (discreteVertex (ULift.up true))).edge = e₂.edge := by
    rw [limitConeLeg_edge, he₂]
    dsimp only [rightProjectionConeEdge, q]
    congr 1
    rw [← Category.assoc, ← Category.assoc, Category.assoc ((simplicialJoinStdIso 0 0).inv),
      ← Functor.map_comp, show (𝟙 (Δ[0] : SSet.{v}) ×ₘ
        (SSet.const (discreteVertex (ULift.up true)) :
          (Δ[0] : SSet.{v}) ⟶ nerve (Discrete (ULift.{v} Bool)))) ≫ (𝟙 (Δ[0] : SSet.{v}) ×ₘ e.inv) =
        𝟙 (Δ[0] : SSet.{v}) ×ₘ (coprod.inr : (Δ[0] : SSet.{v}) ⟶ binaryProductShape.{v}) from
      Prod.ext (Category.id_comp _)
        ToposSpaceTensoring.binaryProductShapeIsoNerveBool_inv_const_true,
      Category.assoc]
  have hTrans : ∀ {x x' y y' : Y _⦋0⦌} (hx : x = x') (hy : y = y')
      (u : Edge x y) (u' : Edge x' y'), u.edge = u'.edge →
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk u ≫
        eqToHom (congrArg HomotopyCategory.mk hy) = homMk u' := by
    intro x x' y y' hx hy u u' hu
    subst hx hy
    rw [Edge.ext hu, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hEq0 := hTrans hApex hVal0 (limitConeLeg q (discreteVertex (ULift.up false))) e₁ hLeg0
  have hEq1 := hTrans hApex hVal1 (limitConeLeg q (discreteVertex (ULift.up true))) e₂ hLeg1
  intro w
  constructor
  · intro g₁ g₂ hg
    have hg0 : (g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up false))) =
        (g₂ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up false))) := by
      have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hVal0.symm)) (congrArg Prod.fst hg)
      simpa only [← hEq0, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
    have hg1 : (g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up true))) =
        (g₂ ≫ eqToHom (congrArg HomotopyCategory.mk hApex.symm)) ≫
        homMk (limitConeLeg q (discreteVertex (ULift.up true))) := by
      have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hVal1.symm)) (congrArg Prod.snd hg)
      simpa only [← hEq1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
    have huniq := hq.hom_ext fun u ↦ by
      rcases u with ⟨u⟩
      cases u
      · exact hg0
      · exact hg1
    have := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hApex)) huniq
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
  · rintro ⟨f₀, f₁⟩
    obtain ⟨g, hg⟩ := hq.exists_comp_leg fun u ↦
      match u with
      | ULift.up false => f₀ ≫ eqToHom (congrArg HomotopyCategory.mk hVal0.symm)
      | ULift.up true => f₁ ≫ eqToHom (congrArg HomotopyCategory.mk hVal1.symm)
    refine ⟨g ≫ eqToHom (congrArg HomotopyCategory.mk hApex), Prod.ext ?_ ?_⟩
    · dsimp only
      rw [← hEq0, ← Category.assoc, ← Category.assoc, Category.assoc g, eqToHom_trans,
        eqToHom_refl, Category.comp_id, hg (ULift.up false), Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    · dsimp only
      rw [← hEq1, ← Category.assoc, ← Category.assoc, Category.assoc g, eqToHom_trans,
        eqToHom_refl, Category.comp_id, hg (ULift.up true), Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]

/-- Naturality in `hY` for any square `sq : Δ[1] ⊗ Δ[1] ⟶ Y`. -/
private theorem square_homotopyCategory_comm {Y : SSet.{v}} [Y.Quasicategory]
    (sq : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Y) :
    homMk (edgeOfSimplicialMap (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 (Δ[1] : SSet.{v})) ≫ sq)) ≫
      homMk (edgeOfSimplicialMap (lift (𝟙 (Δ[1] : SSet.{v}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq)) =
    homMk (edgeOfSimplicialMap (lift (𝟙 (Δ[1] : SSet.{v}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq)) ≫
      homMk (edgeOfSimplicialMap (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (𝟙 (Δ[1] : SSet.{v})) ≫ sq)) := by
  let i₀ : (Δ[1] : SSet.{v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i₁ : (Δ[1] : SSet.{v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let f001 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨![0, 0, 1], by decide⟩
  let f011 : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩
  let δ01 : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
    lift (stdSimplex.map f001) (stdSimplex.map f011)
  let δ10 : (Δ[2] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) ⊗ Δ[1] :=
    lift (stdSimplex.map f011) (stdSimplex.map f001)
  have hdiag : stdSimplex.δ (1 : Fin 3) ≫ δ01 = stdSimplex.δ (1 : Fin 3) ≫ δ10 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [δ01, δ10, Category.assoc, lift_fst]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map f001 =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map f011
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext i; fin_cases i <;> rfl
    · simp only [δ01, δ10, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map f011 =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map f001
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1; ext i; fin_cases i <;> rfl
  have hconst (j : Fin 2) (g : ⦋1⦌ ⟶ ⦋1⦌) (hg : ∀ t : Fin 2, g.toOrderHom t = j) :
      stdSimplex.map g = (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[1] : SSet.{v}) ⟶ Δ[1]) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.objEquiv.injective; ext k
    change (g.toOrderHom ((stdSimplex.objEquiv x).toOrderHom k) : ℕ) = (j : ℕ)
    rw [hg]
  have h01_d2 : stdSimplex.δ (2 : Fin 3) ≫ δ01 = lift (SSet.const i₀) (𝟙 (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [δ01, Category.assoc, lift_fst]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map f001 = _
      rw [← CategoryTheory.Functor.map_comp]
      exact hconst 0 _ fun t ↦ by fin_cases t <;> rfl
    · simp only [δ01, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map f011 = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (2 : Fin 3) ≫ f011 = 𝟙 ⦋1⦌ by
        ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
  have h01_d0 : stdSimplex.δ (0 : Fin 3) ≫ δ01 = lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₁) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [δ01, Category.assoc, lift_fst]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map f001 = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ f001 = 𝟙 ⦋1⦌ by
        ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
    · simp only [δ01, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map f011 = _
      rw [← CategoryTheory.Functor.map_comp]
      exact hconst 1 _ fun t ↦ by fin_cases t <;> rfl
  have h10_d2 : stdSimplex.δ (2 : Fin 3) ≫ δ10 = lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [δ10, Category.assoc, lift_fst]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map f011 = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (2 : Fin 3) ≫ f011 = 𝟙 ⦋1⦌ by
        ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
    · simp only [δ10, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map f001 = _
      rw [← CategoryTheory.Functor.map_comp]
      exact hconst 0 _ fun t ↦ by fin_cases t <;> rfl
  have h10_d0 : stdSimplex.δ (0 : Fin 3) ≫ δ10 = lift (SSet.const i₁) (𝟙 (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [δ10, Category.assoc, lift_fst]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map f011 = _
      rw [← CategoryTheory.Functor.map_comp]
      exact hconst 1 _ fun t ↦ by fin_cases t <;> rfl
    · simp only [δ10, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map f001 = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ f001 = 𝟙 ⦋1⦌ by
        ext i; fin_cases i <;> rfl, CategoryTheory.Functor.map_id]
  let x00 : Y _⦋0⦌ := sq.app (op ⦋0⦌) (i₀, i₀)
  let x01 : Y _⦋0⦌ := sq.app (op ⦋0⦌) (i₀, i₁)
  let x10 : Y _⦋0⦌ := sq.app (op ⦋0⦌) (i₁, i₀)
  let x11 : Y _⦋0⦌ := sq.app (op ⦋0⦌) (i₁, i₁)
  have hConstApp (j k : (Δ[1] : SSet.{v}) _⦋0⦌) :
      (SSet.const j : (Δ[1] : SSet.{v}) ⟶ Δ[1]).app (op ⦋0⦌) k = j := by
    change (Δ[1] : SSet.{v}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op j = j
    rw [SimplexCategory.const_eq_id, op_id, (Δ[1] : SSet.{v}).map_id_apply]
  have h00_01_src : ((lift (SSet.const i₀) (𝟙 (Δ[1] : SSet.{v})) ≫ sq).app (op ⦋0⦌)) i₀ = x00 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext (hConstApp i₀ i₀) rfl)
  have h00_01_tgt : ((lift (SSet.const i₀) (𝟙 (Δ[1] : SSet.{v})) ≫ sq).app (op ⦋0⦌)) i₁ = x01 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext (hConstApp i₀ i₁) rfl)
  have h01_11_src : ((lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₁) ≫ sq).app (op ⦋0⦌)) i₀ = x01 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext rfl (hConstApp i₁ i₀))
  have h01_11_tgt : ((lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₁) ≫ sq).app (op ⦋0⦌)) i₁ = x11 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext rfl (hConstApp i₁ i₁))
  have h00_10_src : ((lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₀) ≫ sq).app (op ⦋0⦌)) i₀ = x00 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext rfl (hConstApp i₀ i₀))
  have h00_10_tgt : ((lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₀) ≫ sq).app (op ⦋0⦌)) i₁ = x10 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext rfl (hConstApp i₀ i₁))
  have h10_11_src : ((lift (SSet.const i₁) (𝟙 (Δ[1] : SSet.{v})) ≫ sq).app (op ⦋0⦌)) i₀ = x10 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext (hConstApp i₁ i₀) rfl)
  have h10_11_tgt : ((lift (SSet.const i₁) (𝟙 (Δ[1] : SSet.{v})) ≫ sq).app (op ⦋0⦌)) i₁ = x11 :=
    congrArg (sq.app (op ⦋0⦌)) (Prod.ext (hConstApp i₁ i₁) rfl)
  let e_00_01 : Edge x00 x01 :=
    (edgeOfSimplicialMap (lift (SSet.const i₀) (𝟙 (Δ[1] : SSet.{v})) ≫ sq)).ofEq h00_01_src h00_01_tgt
  let e_01_11 : Edge x01 x11 :=
    (edgeOfSimplicialMap (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₁) ≫ sq)).ofEq h01_11_src h01_11_tgt
  let e_00_10 : Edge x00 x10 :=
    (edgeOfSimplicialMap (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const i₀) ≫ sq)).ofEq h00_10_src h00_10_tgt
  let e_10_11 : Edge x10 x11 :=
    (edgeOfSimplicialMap (lift (SSet.const i₁) (𝟙 (Δ[1] : SSet.{v})) ≫ sq)).ofEq h10_11_src h10_11_tgt
  let e_diag : Edge x00 x11 :=
    (edgeOfSimplicialMap (stdSimplex.δ (1 : Fin 3) ≫ δ01 ≫ sq)).ofEq
      (by
        change sq.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 3) ≫ δ01).app (op ⦋0⦌) i₀) = x00
        congr 1)
      (by
        change sq.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 3) ≫ δ01).app (op ⦋0⦌) i₁) = x11
        congr 1)
  have hc1 : Edge.CompStruct e_00_01 e_01_11 e_diag :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (δ01 ≫ sq))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h01_d2]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h01_d0]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
  have hc2 : Edge.CompStruct e_00_10 e_10_11 e_diag :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (δ10 ≫ sq))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h10_d2]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h10_d0]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hdiag, Category.assoc]; rfl)
  have hEq : homMk e_00_01 ≫ homMk e_01_11 = homMk e_00_10 ≫ homMk e_10_11 :=
    (HomotopyCategory.homMk_comp_homMk hc1).trans (HomotopyCategory.homMk_comp_homMk hc2).symm
  have hOfEq : ∀ {a b a' b' : Y _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b'),
      homMk (e.ofEq ha hb) =
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk hb) := by
    intro a b a' b' e ha hb
    subst ha hb
    cases e
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [hOfEq, hOfEq, hOfEq, hOfEq] at hEq
  have hEq' := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk h00_01_src) ≫ k ≫
    eqToHom (congrArg HomotopyCategory.mk h01_11_tgt.symm)) hEq
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
    using hEq'

/-- Rewriting the endpoints of an `Edge` corresponds to conjugating `homMk` by `eqToHom`. -/
private theorem homMk_edge_ofEq {Y : SSet.{v}} [Y.Quasicategory]
    {a b a' b' : Y _⦋0⦌} (e : Edge a b) (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  cases e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Transporting `homMk (edgeOfSimplicialMap f)` along an equality `f = g`. -/
private theorem homMk_edgeOfSimplicialMap_eq {Y : SSet.{v}} [Y.Quasicategory]
    {f g : (Δ[1] : SSet.{v}) ⟶ Y} (h : f = g) :
    homMk (edgeOfSimplicialMap f) =
      eqToHom (congrArg (fun k ↦ HomotopyCategory.mk (edgeSource k)) h) ≫
        homMk (edgeOfSimplicialMap g) ≫
        eqToHom (congrArg (fun k ↦ HomotopyCategory.mk (edgeTarget k)) h.symm) := by
  subst h
  simp

/-- Identifying `homMk (edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge))` with `homMk e`. -/
private theorem homMk_edgeOfSimplicialMap_yonedaEquiv_symm {Y : SSet.{v}} [Y.Quasicategory]
    {a b : Y _⦋0⦌} (e : Edge a b) :
    ∃ (hs : edgeSource (SSet.yonedaEquiv.symm e.edge) = a)
      (ht : edgeTarget (SSet.yonedaEquiv.symm e.edge) = b),
      homMk (edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge)) =
        eqToHom (congrArg HomotopyCategory.mk hs) ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk ht.symm) := by
  have hs : edgeSource (SSet.yonedaEquiv.symm e.edge) = a := by
    have h1 := (edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge)).src_eq.symm
    have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge := Equiv.apply_symm_apply _ _
    exact h1.trans ((congrArg _ h2).trans e.src_eq)
  have ht : edgeTarget (SSet.yonedaEquiv.symm e.edge) = b := by
    have h1 := (edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge)).tgt_eq.symm
    have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge := Equiv.apply_symm_apply _ _
    exact h1.trans ((congrArg _ h2).trans e.tgt_eq)
  refine ⟨hs, ht, ?_⟩
  have h1 : edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge) = e.ofEq hs.symm ht.symm := by
    apply Edge.ext
    exact Equiv.apply_symm_apply _ _
  rw [h1, homMk_edge_ofEq]

/-- Postcomposing the presheaf tensoring cone with a left exact functor yields a homotopy-category
binary product at each vertex `v`. -/
private theorem isHoProduct_presheafTensoring_map
    {D : SSet.{u}} {Z : SSet.{u + 1}} (pZ : GeometricMorphism.{u, u + 1} Z spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (Z ⊗ spaces.{u}) Z}
    (hc : IsTensoringCone pZ.inverseImage c) (x : Z _⦋0⦌)
    {Y : SSet.{u + 1}} [Y.Quasicategory]
    {qL : presheavesWith.{u + 1, u} Z D ⟶ Y} (hqL : IsLeftExact qL)
    (hprodZ : ∀ d : binaryProductShape.{u + 1} ⟶ Z,
      ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ Z,
        simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c')
    (v : ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).obj spaces.{u}) _⦋0⦌) :
    have := pZ.sourceTopos.quasicategory_ambient
    let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
    let hPC : IsTensoringCone ((ihom D').map pZ.inverseImage) (presheafTensoringCone D' c) :=
      hc.isTensoringCone_presheafTensoringCone D' hprodZ
    SliceClassification.IsHoProduct
      (homMk ((leftProjectionEdge hPC (constPresheafWith D x) v).map (qL : (ihom D').obj Z ⟶ Y)))
      (homMk ((rightProjectionEdge hPC (constPresheafWith D x) v).map (qL : (ihom D').obj Z ⟶ Y))) := by
  have := pZ.sourceTopos.quasicategory_ambient
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let B : SSet.{u + 1} := (ihom D').obj Z
  let qL₀ : B ⟶ Y := qL
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hBFin : AdmitsFiniteColimits B.op :=
    FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom D' Z
      pZ.sourceTopos.admitsFiniteColimits_op
  let hPC : IsTensoringCone ((ihom D').map pZ.inverseImage) (presheafTensoringCone D' c) :=
    hc.isTensoringCone_presheafTensoringCone D' hprodZ
  let xD : B _⦋0⦌ := constPresheafWith D x
  let rL : (ihom D').obj spaces.{u} ⟶ B := (ihom D').map pZ.inverseImage
  have hLimCone : IsLimitDiagram ((presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B) ≫ qL₀) := by
    have hev : presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B =
        presheafTensoringProductCone D' c xD v :=
      presheafTensoringCone_eval D' c xD v
    rw [hev]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hBFin qL₀).1 hqL
      binaryProductShape.{u + 1} _ (hc.isLimit_presheafTensoringProductCone D' hprodZ xD v)
  refine isHoProduct_of_isLimitDiagram_binaryProduct hLimCone ?_ ?_ ?_ _ _ ?_ ?_
  · exact congrArg (qL₀.app (op ⦋0⦌)) (eval_apex (presheafTensoringCone D' c) xD v)
  · have h1 := hPC.eval_diagram_inl xD v
    calc (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫
          (presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B) ≫ qL₀
        = (coprod.inl ≫ simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫
            presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B) ≫ qL₀ := by
          simp only [Category.assoc]
      _ = SSet.const xD ≫ qL₀ := congrArg (· ≫ qL₀) h1
      _ = SSet.const (qL₀.app (op ⦋0⦌) xD) := SSet.const_comp _ _
  · have h1 := hPC.eval_diagram_inr xD v
    calc (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) ≫
          simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫
          (presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B) ≫ qL₀
        = (coprod.inr ≫ simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫
            presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B) ≫ qL₀ := by
          simp only [Category.assoc]
      _ = SSet.const (rL.app (op ⦋0⦌) v) ≫ qL₀ := congrArg (· ≫ qL₀) h1
      _ = SSet.const (qL₀.app (op ⦋0⦌) (rL.app (op ⦋0⦌) v)) := SSet.const_comp _ _
  · change qL₀.app (op ⦋1⦌) (SSet.yonedaEquiv
        (leftProjectionConeEdge ≫ presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
  · change qL₀.app (op ⦋1⦌) (SSet.yonedaEquiv
        (rightProjectionConeEdge ≫ presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]

/-- Evaluating the vertical slice of a transposed projection arrow at a vertex `k` recovers the
corresponding projection cone edge evaluated at `σ(k) = a`. -/
private theorem projectionSquare_vertical_edge {A B : SSet.{v}}
    (cone : simplicialLeftCone binaryProductShape.{v} ⟶ functorSimplicialSet A B)
    (coneEdge : (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone binaryProductShape.{v})
    (σ : (Δ[1] : SSet.{v}) ⟶ A) (k : (Δ[1] : SSet.{v}) _⦋0⦌) (a : A _⦋0⦌)
    (hσ : (SSet.const k : (Δ[1] : SSet.{v}) ⟶ Δ[1]) ≫ σ = SSet.const a) :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const k) ≫
        uncurry (σ ≫ transposeMap (coneEdge ≫ cone)) =
      coneEdge ≫ cone ≫ evalAtVertex a B := by
  rw [comp_evalAtVertex, ← Category.assoc, uncurry_natural_left, ← Category.assoc]
  have h3 : lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const k) ≫ ((Δ[1] : SSet.{v}) ◁ σ) =
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const a) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, hσ, lift_snd]
  rw [h3]
  unfold transposeMap
  rw [uncurry_curry, ← Category.assoc, uncurry_natural_left, ← Category.assoc]
  congr 1

/-- Transporting `homMk (edgeOfSimplicialMap f)` along `f = g` and endpoint equalities. -/
private theorem homMk_edgeOfSimplicialMap_eq_conj {Y : SSet.{v}} [Y.Quasicategory]
    {f g : (Δ[1] : SSet.{v}) ⟶ Y} {a b : Y _⦋0⦌}
    (h : f = g) (ha : edgeSource g = a) (hb : edgeTarget g = b) :
    homMk (edgeOfSimplicialMap f) =
      eqToHom (congrArg HomotopyCategory.mk ((congrArg edgeSource h).trans ha)) ≫
        (eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
          homMk (edgeOfSimplicialMap g) ≫
          eqToHom (congrArg HomotopyCategory.mk hb)) ≫
        eqToHom (congrArg HomotopyCategory.mk ((congrArg edgeTarget h).trans hb).symm) := by
  subst h ha hb
  simp

private theorem edgeSource_yonedaEquiv_symm {Y : SSet.{v}} {a b : Y _⦋0⦌} (e : Edge a b) :
    edgeSource (SSet.yonedaEquiv.symm e.edge) = a := by
  have h1 := (edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge)).src_eq.symm
  have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge := Equiv.apply_symm_apply _ _
  exact h1.trans ((congrArg _ h2).trans e.src_eq)

private theorem edgeTarget_yonedaEquiv_symm {Y : SSet.{v}} {a b : Y _⦋0⦌} (e : Edge a b) :
    edgeTarget (SSet.yonedaEquiv.symm e.edge) = b := by
  have h1 := (edgeOfSimplicialMap (SSet.yonedaEquiv.symm e.edge)).tgt_eq.symm
  have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge := Equiv.apply_symm_apply _ _
  exact h1.trans ((congrArg _ h2).trans e.tgt_eq)

/-- Transporting `homMk (edgeOfSimplicialMap f)` along `f = SSet.yonedaEquiv.symm e.edge`. -/
private theorem homMk_edgeOfSimplicialMap_eq_edge {Y : SSet.{v}} [Y.Quasicategory]
    {f : (Δ[1] : SSet.{v}) ⟶ Y} {a b : Y _⦋0⦌} (e : Edge a b)
    (h : f = SSet.yonedaEquiv.symm e.edge) :
    homMk (edgeOfSimplicialMap f) =
      eqToHom (congrArg HomotopyCategory.mk
        ((congrArg edgeSource h).trans (edgeSource_yonedaEquiv_symm e))) ≫
        homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((congrArg edgeTarget h).trans (edgeTarget_yonedaEquiv_symm e)).symm) := by
  obtain ⟨_, _, heq⟩ := homMk_edgeOfSimplicialMap_yonedaEquiv_symm e
  rw [homMk_edgeOfSimplicialMap_eq h, heq]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Transporting a commutative square in any category along object equalities on its four corners. -/
private theorem square_eq_of_eqToHom {C : Type*} [Category C]
    {a0 a1 b0 b1 a0' a1' b0' b1' : C}
    {f : a0 ⟶ a1} {g : b0 ⟶ b1} {p0 : a0 ⟶ b0} {p1 : a1 ⟶ b1}
    {f' : a0' ⟶ a1'} {g' : b0' ⟶ b1'} {p0' : a0' ⟶ b0'} {p1' : a1' ⟶ b1'}
    (h0 : a0' = a0) (h1 : a1' = a1) (k0 : b0' = b0) (k1 : b1' = b1)
    (hf : f' = eqToHom h0 ≫ f ≫ eqToHom h1.symm)
    (hg : g' = eqToHom k0 ≫ g ≫ eqToHom k1.symm)
    (hp0 : p0' = eqToHom h0 ≫ p0 ≫ eqToHom k0.symm)
    (hp1 : p1' = eqToHom h1 ≫ p1 ≫ eqToHom k1.symm)
    (hsq : f' ≫ p1' = p0' ≫ g') :
    f ≫ p1 = p0 ≫ g := by
  subst h0 h1 k0 k1
  rw [hf, hg, hp0, hp1] at hsq
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hsq

/-- Given a binary product cone in `Fun(A, B)` whose left factor is constant and whose right factor
is `r`, postcomposition with a left exact functor `qL : B ⟶ Y` carries every edge `s` inverted by
`r ≫ qL` to an equivalence edge in `Y`. -/
private theorem isEquivalenceEdge_of_tensorLeft_leftExact
    {D : SSet.{u}} {Z : SSet.{u + 1}} (pZ : GeometricMorphism.{u, u + 1} Z spaces.{u})
    {c : simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (Z ⊗ spaces.{u}) Z}
    (hc : IsTensoringCone pZ.inverseImage c) (x : Z _⦋0⦌)
    {Y : SSet.{u + 1}} [Y.Quasicategory]
    {qL : presheavesWith.{u + 1, u} Z D ⟶ Y} (hqL : IsLeftExact qL)
    {s : (Δ[1] : SSet.{u + 1}) ⟶ presheaves D}
    (hs : IsEquivalenceEdge (s ≫ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).map
        pZ.inverseImage ≫ qL)) :
    IsEquivalenceEdge (s ≫
      ToposSpaceTensoring.tensorLeft (presheavesTensoring D (tensoringFunctor c))
        (constPresheafWith D x) ≫ qL) := by
  have := pZ.sourceTopos.quasicategory_ambient
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let B : SSet.{u + 1} := (ihom D').obj Z
  let PS : SSet.{u + 1} := (ihom D').obj spaces.{u}
  let qL₀ : B ⟶ Y := qL
  let s₀ : (Δ[1] : SSet.{u + 1}) ⟶ PS := s
  let : B.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hprodZ : ∀ d : binaryProductShape.{u + 1} ⟶ Z,
      ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ Z,
        simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c' := by
    intro d
    obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      pZ.sourceTopos.admitsFiniteColimits_op binaryProductShape.{u + 1} d
    exact ⟨(simplicialOvercategoryVertexEquiv d c').val,
      (simplicialOvercategoryVertexEquiv d c').property,
      (isInfinityLimit_iff_isLimitDiagram d c').1 hc'⟩
  have hPC : IsTensoringCone ((ihom D').map pZ.inverseImage) (presheafTensoringCone D' c) :=
    hc.isTensoringCone_presheafTensoringCone D' hprodZ
  let xD : B _⦋0⦌ := constPresheafWith D x
  let F : PS ⟶ B := ToposSpaceTensoring.tensorLeft (presheavesTensoring D (tensoringFunctor c)) xD
  let rL : PS ⟶ B := (ihom D').map pZ.inverseImage
  have hHoProd (v : PS _⦋0⦌) :
      SliceClassification.IsHoProduct
        (homMk ((leftProjectionEdge hPC xD v).map qL₀))
        (homMk ((rightProjectionEdge hPC xD v).map qL₀)) :=
    isHoProduct_presheafTensoring_map pZ hc x hqL hprodZ v
  let σ : (Δ[1] : SSet.{u + 1}) ⟶ B ⊗ PS := lift (SSet.const xD) s₀
  let sq₁ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y :=
    uncurry (σ ≫ leftProjectionArrow (presheafTensoringCone D' c)) ≫ qL₀
  let sq₂ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y :=
    uncurry (σ ≫ rightProjectionArrow (presheafTensoringCone D' c)) ≫ qL₀
  let v₀ : PS _⦋0⦌ := edgeSource s₀
  let v₁ : PS _⦋0⦌ := edgeTarget s₀
  have hTensorEq : tensoringFunctor (presheafTensoringCone D' c) =
      presheavesTensoring D (tensoringFunctor c) :=
    tensoringFunctor_presheafTensoringCone D' c
  have hsq_first {arr : B ⊗ PS ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj B} (j : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          uncurry (σ ≫ arr) ≫ qL₀ =
        σ ≫ (arr ≫ arrowEndpoint B j) ≫ qL₀ := by
    rw [← Category.assoc, ← comp_evalAtVertex]
    rfl
  have hsq₁_top : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq₁ =
      s₀ ≫ F ≫ qL₀ := by
    rw [hsq_first 0, leftProjectionArrow_source, hTensorEq]
    dsimp only [σ, F, ToposSpaceTensoring.tensorLeft]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id]
  have hsq₁_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq₁ =
      SSet.const (qL₀.app (op ⦋0⦌) xD) := by
    rw [hsq_first 1]
    have ht := hPC.leftProjectionArrow_target
    change σ ≫ (leftProjectionArrow (presheafTensoringCone D' c) ≫
        arrowEndpoint ((ihom D').obj Z) 1) ≫ qL₀ = _
    rw [ht]
    dsimp only [σ]
    rw [← Category.assoc, lift_fst, SSet.const_comp]
  have hsq₂_top : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq₂ =
      s₀ ≫ F ≫ qL₀ := by
    rw [hsq_first 0, rightProjectionArrow_source, hTensorEq]
    dsimp only [σ, F, ToposSpaceTensoring.tensorLeft]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const, Category.comp_id]
  have hsq₂_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq₂ =
      s₀ ≫ rL ≫ qL₀ := by
    rw [hsq_first 1]
    have ht := hPC.rightProjectionArrow_target
    change σ ≫ (rightProjectionArrow (presheafTensoringCone D' c) ≫
        arrowEndpoint ((ihom D').obj Z) 1) ≫ qL₀ = _
    rw [ht]
    dsimp only [σ]
    rw [← Category.assoc, lift_snd_assoc, Category.assoc]
  have hsq_second_vert {k : (Δ[1] : SSet.{u + 1}) _⦋0⦌} {v : PS _⦋0⦌}
      (hv : s₀.app (op ⦋0⦌) k = v) :
      (SSet.const k : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) ≫ σ = SSet.const (xD, v) := by
    dsimp only [σ]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, SSet.const_comp]
      rfl
    · rw [Category.assoc, lift_snd, SSet.const_comp, hv, SSet.const_comp]
      rfl
  have hsq_left_edge {k : (Δ[1] : SSet.{u + 1}) _⦋0⦌} {v : PS _⦋0⦌}
      (hv : s₀.app (op ⦋0⦌) k = v) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const k) ≫ sq₁ =
        SSet.yonedaEquiv.symm ((leftProjectionEdge hPC xD v).map qL₀).edge := by
    have hmap : ((leftProjectionEdge hPC xD v).map qL₀).edge =
        qL₀.app (op ⦋1⦌) (leftProjectionEdge hPC xD v).edge := rfl
    rw [hmap, ← SSet.yonedaEquiv_symm_comp]
    have hsymm : SSet.yonedaEquiv.symm (leftProjectionEdge hPC xD v).edge =
        leftProjectionConeEdge ≫ presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B :=
      Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hsymm]
    dsimp only [sq₁]
    rw [← Category.assoc]
    exact congrArg (· ≫ qL₀) (projectionSquare_vertical_edge (presheafTensoringCone D' c)
      leftProjectionConeEdge σ k (xD, v) (hsq_second_vert hv))
  have hsq_right_edge {k : (Δ[1] : SSet.{u + 1}) _⦋0⦌} {v : PS _⦋0⦌}
      (hv : s₀.app (op ⦋0⦌) k = v) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const k) ≫ sq₂ =
        SSet.yonedaEquiv.symm ((rightProjectionEdge hPC xD v).map qL₀).edge := by
    have hmap : ((rightProjectionEdge hPC xD v).map qL₀).edge =
        qL₀.app (op ⦋1⦌) (rightProjectionEdge hPC xD v).edge := rfl
    rw [hmap, ← SSet.yonedaEquiv_symm_comp]
    have hsymm : SSet.yonedaEquiv.symm (rightProjectionEdge hPC xD v).edge =
        rightProjectionConeEdge ≫ presheafTensoringCone D' c ≫ evalAtVertex (xD, v) B :=
      Equiv.symm_apply_apply SSet.yonedaEquiv _
    rw [hsymm]
    dsimp only [sq₂]
    rw [← Category.assoc]
    exact congrArg (· ≫ qL₀) (projectionSquare_vertical_edge (presheafTensoringCone D' c)
      rightProjectionConeEdge σ k (xD, v) (hsq_second_vert hv))
  have hv₀ : s₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀ := rfl
  have hv₁ : s₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₁ := rfl
  have hEq1 := square_homotopyCategory_comm sq₁
  have hEq2 := square_homotopyCategory_comm sq₂
  have hIsoConst : IsIso (homMk (edgeOfSimplicialMap
      (SSet.const (qL₀.app (op ⦋0⦌) xD) : (Δ[1] : SSet.{u + 1}) ⟶ Y))) :=
    (isEquivalenceEdge_iff_isIso_edgeOfSimplicialMap _).1 (isEquivalenceEdge_const _)
  have hIsoR : IsIso (homMk (edgeOfSimplicialMap (s₀ ≫ rL ≫ qL₀))) :=
    (isEquivalenceEdge_iff_isIso_edgeOfSimplicialMap _).1 hs
  change IsEquivalenceEdge (s₀ ≫ F ≫ qL₀)
  rw [isEquivalenceEdge_iff_isIso_edgeOfSimplicialMap]
  have ha₀ : edgeSource (s₀ ≫ F ≫ qL₀) =
      qL₀.app (op ⦋0⦌) ((tensoringFunctor (presheafTensoringCone D' c)).app (op ⦋0⦌) (xD, v₀)) := by
    rw [hTensorEq]
    change qL₀.app (op ⦋0⦌) (F.app (op ⦋0⦌) v₀) = _
    dsimp only [F, ToposSpaceTensoring.tensorLeft]
    congr 1
  have ha₁ : edgeTarget (s₀ ≫ F ≫ qL₀) =
      qL₀.app (op ⦋0⦌) ((tensoringFunctor (presheafTensoringCone D' c)).app (op ⦋0⦌) (xD, v₁)) := by
    rw [hTensorEq]
    change qL₀.app (op ⦋0⦌) (F.app (op ⦋0⦌) v₁) = _
    dsimp only [F, ToposSpaceTensoring.tensorLeft]
    congr 1
  have hcSrc : edgeSource (SSet.const (qL₀.app (op ⦋0⦌) xD) : (Δ[1] : SSet.{u + 1}) ⟶ Y) =
      qL₀.app (op ⦋0⦌) xD := by
    change Y.map (SimplexCategory.const _ _ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id_apply]
  have hcTgt : edgeTarget (SSet.const (qL₀.app (op ⦋0⦌) xD) : (Δ[1] : SSet.{u + 1}) ⟶ Y) =
      qL₀.app (op ⦋0⦌) xD := by
    change Y.map (SimplexCategory.const _ _ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id_apply]
  let f : HomotopyCategory.mk (qL₀.app (op ⦋0⦌)
        ((tensoringFunctor (presheafTensoringCone D' c)).app (op ⦋0⦌) (xD, v₀))) ⟶
      HomotopyCategory.mk (qL₀.app (op ⦋0⦌)
        ((tensoringFunctor (presheafTensoringCone D' c)).app (op ⦋0⦌) (xD, v₁))) :=
    eqToHom (congrArg HomotopyCategory.mk ha₀.symm) ≫
      homMk (edgeOfSimplicialMap (s₀ ≫ F ≫ qL₀)) ≫
      eqToHom (congrArg HomotopyCategory.mk ha₁)
  suffices IsIso f by
    have hf : homMk (edgeOfSimplicialMap (s₀ ≫ F ≫ qL₀)) =
        eqToHom (congrArg HomotopyCategory.mk ha₀) ≫ f ≫
          eqToHom (congrArg HomotopyCategory.mk ha₁.symm) := by
      simp [f]
    rw [hf]
    infer_instance
  let g₁ : HomotopyCategory.mk (qL₀.app (op ⦋0⦌) xD) ⟶ HomotopyCategory.mk (qL₀.app (op ⦋0⦌) xD) :=
    eqToHom (congrArg HomotopyCategory.mk hcSrc.symm) ≫
      homMk (edgeOfSimplicialMap (SSet.const (qL₀.app (op ⦋0⦌) xD) : (Δ[1] : SSet.{u + 1}) ⟶ Y)) ≫
      eqToHom (congrArg HomotopyCategory.mk hcTgt)
  let g₂ : HomotopyCategory.mk (qL₀.app (op ⦋0⦌) (rL.app (op ⦋0⦌) v₀)) ⟶
      HomotopyCategory.mk (qL₀.app (op ⦋0⦌) (rL.app (op ⦋0⦌) v₁)) :=
    homMk (edgeOfSimplicialMap (s₀ ≫ rL ≫ qL₀))
  have : IsIso g₁ := by dsimp only [g₁]; infer_instance
  have : IsIso g₂ := hIsoR
  refine isIso_of_isHoProduct_square (hHoProd v₀) (hHoProd v₁) (f := f) (g₁ := g₁) (g₂ := g₂) ?_ ?_
  · exact square_eq_of_eqToHom
      (congrArg HomotopyCategory.mk ((congrArg edgeSource hsq₁_top).trans ha₀))
      (congrArg HomotopyCategory.mk ((congrArg edgeTarget hsq₁_top).trans ha₁))
      (congrArg HomotopyCategory.mk ((congrArg edgeSource hsq₁_bot).trans hcSrc))
      (congrArg HomotopyCategory.mk ((congrArg edgeTarget hsq₁_bot).trans hcTgt))
      (homMk_edgeOfSimplicialMap_eq_conj hsq₁_top ha₀ ha₁)
      (homMk_edgeOfSimplicialMap_eq_conj hsq₁_bot hcSrc hcTgt)
      (homMk_edgeOfSimplicialMap_eq_edge _ (hsq_left_edge hv₀))
      (homMk_edgeOfSimplicialMap_eq_edge _ (hsq_left_edge hv₁))
      hEq1
  · exact square_eq_of_eqToHom
      (congrArg HomotopyCategory.mk ((congrArg edgeSource hsq₂_top).trans ha₀))
      (congrArg HomotopyCategory.mk ((congrArg edgeTarget hsq₂_top).trans ha₁))
      (congrArg HomotopyCategory.mk (congrArg edgeSource hsq₂_bot))
      (congrArg HomotopyCategory.mk (congrArg edgeTarget hsq₂_bot))
      (homMk_edgeOfSimplicialMap_eq_conj hsq₂_top ha₀ ha₁)
      (homMk_edgeOfSimplicialMap_eq hsq₂_bot)
      (homMk_edgeOfSimplicialMap_eq_edge _ (hsq_right_edge hv₀))
      (homMk_edgeOfSimplicialMap_eq_edge _ (hsq_right_edge hv₁))
      hEq2

/-- If `f ⊣ g` and `g` lands pointwise in the essential image of a right adjoint `G` with left
adjoint `L`, then `f` inverts every arrow inverted by `L`. -/
private theorem isEquivalenceEdge_comp_of_essImage_rightAdjoint
    {A B Y : SSet.{v}} [A.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {L : A ⟶ B} {G : B ⟶ A} (hLG : IsQuasicategoryLeftAdjoint L G)
    {f : A ⟶ Y} {g : Y ⟶ A} (hfg : IsQuasicategoryLeftAdjoint f g)
    (hEss : ∀ y : Y _⦋0⦌, ∃ b : B _⦋0⦌,
      Nonempty (HomotopyCategory.mk (g.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) b)))
    {s : (Δ[1] : SSet.{v}) ⟶ A} (hs : IsEquivalenceEdge (s ≫ L)) :
    IsEquivalenceEdge (s ≫ f) := by
  obtain ⟨adjLG⟩ := hLG.nonempty_adjunction
  obtain ⟨adjfg⟩ := hfg.nonempty_adjunction
  let e := edgeOfSimplicialMap s
  have hEdgeMap : ∀ {Z : SSet.{v}} (k : A ⟶ Z), SSet.yonedaEquiv.symm (e.map k).edge = s ≫ k := by
    intro Z k
    change SSet.yonedaEquiv.symm (k.app (op ⦋1⦌) (SSet.yonedaEquiv s)) = s ≫ k
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  have hLs : IsIso ((mapHomotopyCategory L).map (homMk e)) := by
    have h : IsIso (homMk (e.map L)) := (isEquivalenceEdge_of_edge' (e.map L)).1 (by rwa [hEdgeMap])
    exact h
  suffices hfs : IsIso ((mapHomotopyCategory f).map (homMk e)) by
    have h : IsEquivalenceEdge (SSet.yonedaEquiv.symm (e.map f).edge) :=
      (isEquivalenceEdge_of_edge' (e.map f)).2 hfs
    rwa [hEdgeMap] at h
  have hBij (y : Y.HomotopyCategory) :
      Function.Bijective (fun h : (mapHomotopyCategory f).obj (HomotopyCategory.mk (edgeTarget s)) ⟶ y ↦
        (mapHomotopyCategory f).map (homMk e) ≫ h) := by
    obtain ⟨b, ⟨iso⟩⟩ := hEss (HomotopyCategory.objEquiv y)
    have hy : HomotopyCategory.mk (HomotopyCategory.objEquiv y) = y :=
      HomotopyCategory.objEquiv.symm_apply_apply y
    have h2 : Function.Bijective (fun k : HomotopyCategory.mk (edgeTarget s) ⟶
          (mapHomotopyCategory g).obj y ↦ homMk e ≫ k) := by
      have iso' : (mapHomotopyCategory g).obj y ≅ (mapHomotopyCategory G).obj (HomotopyCategory.mk b) :=
        (eqToIso (by rw [← hy]; rfl)) ≪≫ iso
      have h3 : Function.Bijective (fun k : HomotopyCategory.mk (edgeTarget s) ⟶
            (mapHomotopyCategory G).obj (HomotopyCategory.mk b) ↦ homMk e ≫ k) := by
        have h4 : Function.Bijective (fun k : (mapHomotopyCategory L).obj (HomotopyCategory.mk (edgeTarget s)) ⟶
              HomotopyCategory.mk b ↦ (mapHomotopyCategory L).map (homMk e) ≫ k) :=
          ⟨fun _ _ h ↦ (cancel_epi ((mapHomotopyCategory L).map (homMk e))).1 h,
            fun k ↦ ⟨inv ((mapHomotopyCategory L).map (homMk e)) ≫ k, by simp⟩⟩
        have hcomp : (fun k : HomotopyCategory.mk (edgeTarget s) ⟶
              (mapHomotopyCategory G).obj (HomotopyCategory.mk b) ↦ homMk e ≫ k) =
            (adjLG.homEquiv _ _) ∘
              (fun k ↦ (mapHomotopyCategory L).map (homMk e) ≫ k) ∘
              (adjLG.homEquiv _ _).symm := by
          funext k
          change homMk e ≫ k =
            adjLG.homEquiv _ _ ((mapHomotopyCategory L).map (homMk e) ≫ (adjLG.homEquiv _ _).symm k)
          rw [adjLG.homEquiv_naturality_left, Equiv.apply_symm_apply]
        rw [hcomp]
        exact (adjLG.homEquiv _ _).bijective.comp (h4.comp (adjLG.homEquiv _ _).symm.bijective)
      have hPostHom : Function.Bijective (fun k : HomotopyCategory.mk (edgeTarget s) ⟶
            (mapHomotopyCategory g).obj y ↦ k ≫ iso'.hom) :=
        ⟨fun _ _ h ↦ (cancel_mono iso'.hom).1 h, fun k ↦ ⟨k ≫ iso'.inv, by simp⟩⟩
      have hPostInv : Function.Bijective (fun k : HomotopyCategory.mk (edgeSource s) ⟶
            (mapHomotopyCategory G).obj (HomotopyCategory.mk b) ↦ k ≫ iso'.inv) :=
        ⟨fun _ _ h ↦ (cancel_mono iso'.inv).1 h, fun k ↦ ⟨k ≫ iso'.hom, by simp⟩⟩
      have hcomp2 : (fun k : HomotopyCategory.mk (edgeTarget s) ⟶
            (mapHomotopyCategory g).obj y ↦ homMk e ≫ k) =
          (fun k ↦ k ≫ iso'.inv) ∘ (fun k ↦ homMk e ≫ k) ∘ (fun k ↦ k ≫ iso'.hom) := by
        funext k
        simp [Category.assoc]
      rw [hcomp2]
      exact hPostInv.comp (h3.comp hPostHom)
    have hcomp0 : (fun h : (mapHomotopyCategory f).obj (HomotopyCategory.mk (edgeTarget s)) ⟶ y ↦
          (mapHomotopyCategory f).map (homMk e) ≫ h) =
        (adjfg.homEquiv _ y).symm ∘
          (fun k : HomotopyCategory.mk (edgeTarget s) ⟶ (mapHomotopyCategory g).obj y ↦ homMk e ≫ k) ∘
          (adjfg.homEquiv _ y) := by
      funext h
      change (mapHomotopyCategory f).map (homMk e) ≫ h =
        (adjfg.homEquiv _ y).symm (homMk e ≫ adjfg.homEquiv _ y h)
      rw [← adjfg.homEquiv_naturality_left, Equiv.symm_apply_apply]
    rw [hcomp0]
    exact (adjfg.homEquiv _ y).symm.bijective.comp (h2.comp (adjfg.homEquiv _ y).bijective)
  obtain ⟨inv_f, hleft⟩ := (hBij ((mapHomotopyCategory f).obj (HomotopyCategory.mk (edgeSource s)))).2 (𝟙 _)
  dsimp only at hleft
  refine ⟨inv_f, hleft, ?_⟩
  apply (hBij ((mapHomotopyCategory f).obj (HomotopyCategory.mk (edgeTarget s)))).1
  dsimp only
  rw [← Category.assoc, hleft, Category.id_comp, Category.comp_id]

/-- **Key locality step of HTT Lemma 7.3.3.8.**
Let `C` and `D` be small ∞-categories with a final object `c₀ ∈ C`, let `L ⊣ G : X ⟶ P(D)` be a
localization with `G` fully faithful, and let `q_* : Y ⟶ P(C; P(D))` be a geometric morphism such
that `q_* ≫ e_{c₀}` lands pointwise in the essential image of `G`. Then for every `y ∈ Y` and every
`c ∈ C`, `q_*(y)(c) ∈ P(D)` lies in the essential image of `G`. -/
private theorem mem_essImage_eval_of_evalAtFinal_essImage
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {qL : presheavesWith.{u + 1, u} (presheaves D) C ⟶ Y}
    {qR : Y ⟶ presheavesWith.{u + 1, u} (presheaves D) C}
    (hqAdj : IsQuasicategoryLeftAdjoint qL qR) (hqL : IsLeftExact qL)
    (hEss : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR ≫ evalAtFinal C c₀ (presheaves D)).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)))
    (y : Y _⦋0⦌) (c : C _⦋0⦌) :
    ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR ≫ evalAtFinal C c (presheaves D)).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
  let sw := presheavesWithPresheavesSwapIso C D
  let qL' : presheavesWith.{u + 1, u} (presheaves C) D ⟶ Y := sw.inv ≫ qL
  let qR' : Y ⟶ presheavesWith.{u + 1, u} (presheaves C) D := qR ≫ sw.hom
  have hqAdj' : IsQuasicategoryLeftAdjoint qL' qR' := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso sw.symm) hqAdj
    simpa only [qL', qR', Iso.symm_hom, Iso.symm_inv] using h
  have hqL' : IsLeftExact qL' := (isLeftExact_of_isIso sw.inv).comp hqL
  let pZ : GeometricMorphism.{u, u + 1} (presheaves C) spaces.{u} :=
    evalAtFinalGeometricMorphism C hc₀ isInfinityTopos_spaces.{u}
  let cT := tensoringCone_geometricMorphism pZ
  have hcT : IsTensoringCone pZ.inverseImage cT := isTensoringCone_tensoringCone_geometricMorphism pZ
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let F : presheaves D ⟶ presheavesWith.{u + 1, u} (presheaves C) D :=
    ToposSpaceTensoring.tensorLeft (presheavesTensoring D (tensoringFunctor cT))
      (constPresheafWith D (printedYonedaVertex c))
  let Gc : presheavesWith.{u + 1, u} (presheaves C) D ⟶ presheaves D :=
    (ihom D').map (evalAtFinal C c spaces.{u})
  have hFc : IsQuasicategoryLeftAdjoint F Gc :=
    isQuasicategoryLeftAdjoint_presheavesTensorLeft D pZ hcT
      (isCorepresentedInSmallSpaces_evalAtVertex c)
  have hFqAdj : IsQuasicategoryLeftAdjoint (F ≫ qL') (qR' ≫ Gc) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hFc hqAdj'
  let rL : presheaves D ⟶ presheavesWith.{u + 1, u} (presheaves C) D :=
    (ihom D').map pZ.inverseImage
  let rR : presheavesWith.{u + 1, u} (presheaves C) D ⟶ presheaves D :=
    (ihom D').map pZ.pushforward
  have hrAdj : IsQuasicategoryLeftAdjoint rL rR :=
    FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map pZ.adjunction D'
  have hrqAdj : IsQuasicategoryLeftAdjoint (rL ≫ qL') (qR' ≫ rR) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hrAdj hqAdj'
  have hEss' : ∀ y' : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR' ≫ rR).app (op ⦋0⦌) y') ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
    intro y'
    have hEq : qR' ≫ rR = qR ≫ evalAtFinal C c₀ (presheaves D) := by
      dsimp only [qR', rR, pZ, evalAtFinalGeometricMorphism]
      rw [Category.assoc, presheavesWithPresheavesSwapIso_eval]
    rw [hEq]
    exact hEss y'
  have hEqc : qR' ≫ Gc = qR ≫ evalAtFinal C c (presheaves D) := by
    dsimp only [qR', Gc]
    rw [Category.assoc, presheavesWithPresheavesSwapIso_eval]
  rw [← hEqc, ← isLocal_invertedArrows_iff_mem_essImage hLG hG]
  have hSub : invertedArrows L ⊆ invertedArrows (F ≫ qL') := fun s hs ↦ by
    have hs' : IsEquivalenceEdge (s ≫ L) := (isIso_homMk_iff_nonempty_invStruct _).2 hs
    have hFs : IsEquivalenceEdge (s ≫ F ≫ qL') :=
      isEquivalenceEdge_of_tensorLeft_leftExact pZ hcT (printedYonedaVertex c) hqL'
        (isEquivalenceEdge_comp_of_essImage_rightAdjoint hLG hrqAdj hEss' hs')
    exact (isIso_homMk_iff_nonempty_invStruct _).1
      (by unfold IsEquivalenceEdge at hFs; simpa only [Category.assoc] using hFs)
  exact IsSLocalObject.anti hSub (isLocal_invertedArrows_rightAdjoint hFqAdj y)

end LocalityArgument

/-! ### Section 5: Factorization through `G^C` and HTT Lemma 7.3.3.8 -/

section MainTheorem

set_option backward.isDefEq.respectTransparency false

/-- A right adjoint whose domain admits finite limits is left exact. -/
private theorem isLeftExact_of_isRightAdjoint {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    (hB : AdmitsFiniteColimits B.op) {L : A ⟶ B} {G : B ⟶ A}
    (hAdj : IsQuasicategoryLeftAdjoint L G) : IsLeftExact G :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams hB G).2 fun _ _ c hc ↦ hAdj.isLimitDiagram_comp c hc

/-- Any ∞-category admitting finite limits has a final object (limit of the empty diagram). -/
private theorem exists_isFinal_of_admitsFiniteColimits_op {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : ∃ t : C _⦋0⦌, IsFinal C t := by
  let E : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (PEmpty.{u + 1})
  have : (⊥_ SSet.{u}).Finite := by
    have : IsEmpty (⊥_ SSet.{u}).N :=
      ⟨fun x ↦ ((initial.to E).app (op ⦋x.dim⦌) x.simplex).elim⟩
    exact ⟨inferInstance⟩
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit C.op).1 hC
    (⊥_ SSet.{u}) (initial.to C.op)
  have hinit : IsInitial C.op (SSet.yonedaEquiv
      (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialUndercategoryVertexEquiv (initial.to C.op) c).val)) :=
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).1
      ((isInfinityColimit_iff_isColimitDiagram _ c).1 hc)
  let v := SSet.yonedaEquiv
      (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialUndercategoryVertexEquiv (initial.to C.op) c).val)
  refine ⟨SSet.opObjEquiv v, (isFinal_iff_isInitial_op (SSet.opObjEquiv v)).2 ?_⟩
  rwa [Equiv.symm_apply_apply]

/-- Evaluating a constant vertex `Fv` at a constant vertex `k` via `(ihom.ev K).app A` equals the
constant map at `evalAtVertex k A Fv`. -/
private theorem lift_const_const_comp_ev {K A T : SSet.{v}} (k : K _⦋0⦌)
    (Fv : ((ihom K).obj A) _⦋0⦌) :
    lift (SSet.const k) (SSet.const Fv) ≫ (ihom.ev K).app A =
      (SSet.const ((evalAtVertex k A).app (op ⦋0⦌) Fv) : T ⟶ A) := by
  have h2 := comp_evalAtVertex k (SSet.const Fv : T ⟶ (ihom K).obj A)
  rw [SSet.const_comp] at h2
  rw [h2, uncurry_eq, ← Category.assoc]
  congr 1

/-- Postcomposition `(ihom K).map` preserves homotopy of functors. -/
private theorem areHomotopic_ihom_map (K : SSet.{v}) {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((ihom K).map f) ((ihom K).map g) := by
  let : ((ihom K).obj B).Quasicategory := functorSimplicialSet_quasicategory K B
  let : (functorSimplicialSet ((ihom K).obj A) ((ihom K).obj B)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨e, h₀, h₁, he⟩ := (areHomotopic_iff_exists_equivalenceEdge f g).1 h
  let H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B := uncurry (SSet.yonedaEquiv.symm e)
  let HK : (ihom K).obj A ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom K).obj B :=
    curry ((α_ K ((ihom K).obj A) (Δ[1] : SSet.{v})).inv ≫
      ((ihom.ev K).app A ▷ (Δ[1] : SSet.{v})) ≫ H)
  have hH₀ : (A ◁ stdSimplex.δ (1 : Fin 2)) ≫ H = fst A Δ[0] ≫ f := by
    have hEq : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        SSet.const ((functorSimplicialSetVertexEquiv A B).symm f) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h₀, SSet.yonedaEquiv_const]
    have h2 := congrArg uncurry hEq
    rw [uncurry_natural_left, uncurry_const_functorVertex] at h2
    exact h2
  have hH₁ : (A ◁ stdSimplex.δ (0 : Fin 2)) ≫ H = fst A Δ[0] ≫ g := by
    have hEq : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        SSet.const ((functorSimplicialSetVertexEquiv A B).symm g) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h₁, SSet.yonedaEquiv_const]
    have h2 := congrArg uncurry hEq
    rw [uncurry_natural_left, uncurry_const_functorVertex] at h2
    exact h2
  refine (areHomotopic_iff_exists_equivalenceEdge ((ihom K).map f) ((ihom K).map g)).2
    ⟨SSet.yonedaEquiv (curry HK), ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hc : SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv _ _).symm ((ihom K).map f)) =
        SSet.const ((functorSimplicialSetVertexEquiv _ _).symm ((ihom K).map f)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [hc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functorVertex]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry,
      ← Category.id_comp ((ihom K).map f), uncurry_natural_right, uncurry_id_eq_ev]
    rw [← Category.assoc, associator_inv_naturality_right, Category.assoc,
      ← Category.assoc _ ((ihom.ev K).app A ▷ Δ[1]),
      show ((K ⊗ (ihom K).obj A) ◁ stdSimplex.δ (1 : Fin 2)) ≫ ((ihom.ev K).app A ▷ Δ[1]) =
        ((ihom.ev K).app A ▷ Δ[0]) ≫ (A ◁ stdSimplex.δ (1 : Fin 2)) by
          apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl,
      Category.assoc, hH₀]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hc : SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv _ _).symm ((ihom K).map g)) =
        SSet.const ((functorSimplicialSetVertexEquiv _ _).symm ((ihom K).map g)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [hc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functorVertex]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry,
      ← Category.id_comp ((ihom K).map g), uncurry_natural_right, uncurry_id_eq_ev]
    rw [← Category.assoc, associator_inv_naturality_right, Category.assoc,
      ← Category.assoc _ ((ihom.ev K).app A ▷ Δ[1]),
      show ((K ⊗ (ihom K).obj A) ◁ stdSimplex.δ (0 : Fin 2)) ≫ ((ihom.ev K).app A ▷ Δ[1]) =
        ((ihom.ev K).app A ▷ Δ[0]) ≫ (A ◁ stdSimplex.δ (0 : Fin 2)) by
          apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl,
      Category.assoc, hH₁]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
  · have hEqv : IsEquivalenceEdge (curry HK) := by
      rw [isEquivalenceEdge_iff_pointwise]
      intro Fv
      rw [isEquivalenceEdge_iff_pointwise]
      intro k
      have hpt : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
          uncurry (lift (SSet.const Fv) (𝟙 (Δ[1] : SSet.{v})) ≫ uncurry (curry HK)) =
          lift (SSet.const ((evalAtVertex k A).app (op ⦋0⦌) Fv)) (𝟙 (Δ[1] : SSet.{v})) ≫
            uncurry (SSet.yonedaEquiv.symm e) := by
        rw [uncurry_curry, uncurry_natural_left]
        dsimp only [HK, H]
        rw [uncurry_curry, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ uncurry (SSet.yonedaEquiv.symm e)) ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
          have hpair : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
              (K ◁ lift (SSet.const Fv) (𝟙 (Δ[1] : SSet.{v}))) ≫
              (α_ K ((ihom K).obj A) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj A) Δ[1] =
              lift (SSet.const k) (SSet.const Fv) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          calc (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
                (K ◁ lift (SSet.const Fv) (𝟙 (Δ[1] : SSet.{v}))) ≫
                (α_ K ((ihom K).obj A) Δ[1]).inv) ≫ fst (K ⊗ (ihom K).obj A) Δ[1] ≫
                (ihom.ev K).app A
              = (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
                (K ◁ lift (SSet.const Fv) (𝟙 (Δ[1] : SSet.{v}))) ≫
                (α_ K ((ihom K).obj A) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj A) Δ[1]) ≫
                (ihom.ev K).app A := by simp only [Category.assoc]
            _ = lift (SSet.const k) (SSet.const Fv) ≫ (ihom.ev K).app A :=
                congrArg (· ≫ (ihom.ev K).app A) hpair
            _ = SSet.const ((evalAtVertex k A).app (op ⦋0⦌) Fv) :=
                lift_const_const_comp_ev k Fv
            _ = lift (SSet.const ((evalAtVertex k A).app (op ⦋0⦌) Fv)) (𝟙 (Δ[1] : SSet.{v})) ≫
                fst A Δ[1] := (lift_fst _ _).symm
        · simp
      rw [hpt]
      exact (isEquivalenceEdge_iff_pointwise (SSet.yonedaEquiv.symm e)).1
        (by unfold IsEquivalenceEdge; rwa [Equiv.apply_symm_apply]) _
    have hEqv' : IsEquivalenceEdge (SSet.yonedaEquiv.symm
        (Edge.mk' (SSet.yonedaEquiv (curry HK))).edge) := by
      change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry HK)))
      rwa [Equiv.symm_apply_apply]
    exact (isEquivalenceEdge_of_edge' (Edge.mk' (SSet.yonedaEquiv (curry HK)))).1 hEqv'

/-- Pointwise identification of the natural transformation induced on `Fun(K, P)` from a homotopy
`h : P ⊗ Δ[1] ⟶ P`. -/
private theorem pointwise_ihom_homotopy_edge {K P Y : SSet.{v}} (qR : Y ⟶ (ihom K).obj P)
    (h : P ⊗ (Δ[1] : SSet.{v}) ⟶ P) (y : Y _⦋0⦌) (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
        uncurry (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v})) ≫
          uncurry (curry (curry ((K ◁ (qR ▷ (Δ[1] : SSet.{v}))) ≫
            (α_ K ((ihom K).obj P) (Δ[1] : SSet.{v})).inv ≫
            ((ihom.ev K).app P ▷ (Δ[1] : SSet.{v})) ≫ h)))) =
      IntervalCorrespondence.intervalEdge ((evalAtVertex k P).app (op ⦋0⦌) (qR.app (op ⦋0⦌) y)) ≫
        h := by
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ h) ?_
  apply CartesianMonoidalCategory.hom_ext
  · have hpair : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
        (K ◁ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v}))) ≫
        (K ◁ (qR ▷ (Δ[1] : SSet.{v}))) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
        fst (K ⊗ (ihom K).obj P) Δ[1] =
        lift (SSet.const k) (SSet.const (qR.app (op ⦋0⦌) y)) := by
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
      apply Prod.ext
      · rfl
      · exact congrFun (congrArg (fun (f : (Δ[1] : SSet.{v}) ⟶ (ihom K).obj P) ↦
          (f.app n : _ → _)) (SSet.const_comp y qR)) x
    calc (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
          (K ◁ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v}))) ≫
          (K ◁ (qR ▷ (Δ[1] : SSet.{v}))) ≫
          (α_ K ((ihom K).obj P) Δ[1]).inv ≫ ((ihom.ev K).app P ▷ Δ[1])) ≫ fst P Δ[1]
        = (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{v})) ≫
          (K ◁ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v}))) ≫
          (K ◁ (qR ▷ (Δ[1] : SSet.{v}))) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
          fst (K ⊗ (ihom K).obj P) Δ[1]) ≫ (ihom.ev K).app P := by
            apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
      _ = lift (SSet.const k) (SSet.const (qR.app (op ⦋0⦌) y)) ≫
          (ihom.ev K).app P := congrArg (· ≫ (ihom.ev K).app P) hpair
      _ = (SSet.const ((evalAtVertex k P).app (op ⦋0⦌) (qR.app (op ⦋0⦌) y)) :
            (Δ[1] : SSet.{v}) ⟶ P) :=
          lift_const_const_comp_ev (T := (Δ[1] : SSet.{v})) k (qR.app (op ⦋0⦌) y)
      _ = IntervalCorrespondence.intervalEdge
            ((evalAtVertex k P).app (op ⦋0⦌) (qR.app (op ⦋0⦌) y)) ≫ fst P Δ[1] :=
          (lift_fst _ _).symm
  · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Pointwise homotopy `qR ≃ (qR ≫ L^C) ≫ G^C` when every value `qR(y)(c)` lies in the essential
image of a localization right adjoint `G : X ⟶ P(D)`. -/
private theorem areHomotopic_comp_localization_ihom
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (qR : Y ⟶ presheavesWith.{u + 1, u} (presheaves D) C)
    (hEssAll : ∀ (y : Y _⦋0⦌) (c : C _⦋0⦌), ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR ≫ evalAtFinal C c (presheaves D)).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x))) :
    AreHomotopic qR
      ((qR ≫ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map L) ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map G) := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let PD := presheaves D
  let PCD := (ihom C').obj PD
  let LC : PCD ⟶ (ihom C').obj X := (ihom C').map L
  let GC : (ihom C').obj X ⟶ PCD := (ihom C').map G
  let qR₀ : Y ⟶ PCD := qR
  let q'R : Y ⟶ (ihom C').obj X := qR₀ ≫ LC
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hLG
  let H : Y ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PCD :=
    curry ((C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫ (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫
      ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h)
  have hH₀ : SSet.ι₀ ≫ H = qR₀ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (C' ◁ SSet.ι₀) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
        (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1})) =
        uncurry qR₀ ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst]
        have hpair : (C' ◁ SSet.ι₀) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
            (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ fst (C' ⊗ PCD) Δ[1] = C' ◁ qR₀ := by
          apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
        calc (C' ◁ SSet.ι₀) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
              (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ fst (C' ⊗ PCD) Δ[1] ≫ (ihom.ev C').app PD
            = ((C' ◁ SSet.ι₀) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
              (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ fst (C' ⊗ PCD) Δ[1]) ≫
              (ihom.ev C').app PD := by simp only [Category.assoc]
          _ = (C' ◁ qR₀) ≫ (ihom.ev C').app PD := congrArg (· ≫ (ihom.ev C').app PD) hpair
          _ = uncurry qR₀ := (uncurry_eq qR₀).symm
          _ = (uncurry qR₀ ≫ SSet.ι₀) ≫ fst PD Δ[1] := by simp [SSet.ι₀]
      · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
    calc (C' ◁ SSet.ι₀) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
          (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫
          ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
        = ((C' ◁ SSet.ι₀) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
          (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫
          ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1}))) ≫ η.h := by simp only [Category.assoc]
      _ = (uncurry qR₀ ≫ SSet.ι₀) ≫ η.h := congrArg (· ≫ η.h) h1
      _ = uncurry qR₀ := by rw [Category.assoc, η.h₀, Category.comp_id]
  have hH₁ : SSet.ι₁ ≫ H = q'R ≫ GC := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : (C' ◁ SSet.ι₁) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
        (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1})) =
        uncurry qR₀ ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, whiskerRight_fst]
        have hpair : (C' ◁ SSet.ι₁) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
            (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ fst (C' ⊗ PCD) Δ[1] = C' ◁ qR₀ := by
          apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
        calc (C' ◁ SSet.ι₁) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
              (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ fst (C' ⊗ PCD) Δ[1] ≫ (ihom.ev C').app PD
            = ((C' ◁ SSet.ι₁) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
              (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫ fst (C' ⊗ PCD) Δ[1]) ≫
              (ihom.ev C').app PD := by simp only [Category.assoc]
          _ = (C' ◁ qR₀) ≫ (ihom.ev C').app PD := congrArg (· ≫ (ihom.ev C').app PD) hpair
          _ = uncurry qR₀ := (uncurry_eq qR₀).symm
          _ = (uncurry qR₀ ≫ SSet.ι₁) ≫ fst PD Δ[1] := by simp [SSet.ι₁]
      · apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
    calc (C' ◁ SSet.ι₁) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
          (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫
          ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
        = ((C' ◁ SSet.ι₁) ≫ (C' ◁ (qR₀ ▷ (Δ[1] : SSet.{u + 1}))) ≫
          (α_ C' PCD (Δ[1] : SSet.{u + 1})).inv ≫
          ((ihom.ev C').app PD ▷ (Δ[1] : SSet.{u + 1}))) ≫ η.h := by simp only [Category.assoc]
      _ = (uncurry qR₀ ≫ SSet.ι₁) ≫ η.h := congrArg (· ≫ η.h) h1
      _ = uncurry qR₀ ≫ (L ≫ G) := by rw [Category.assoc, η.h₁]
      _ = uncurry (q'R ≫ GC) := by
          dsimp only [q'R, LC, GC]
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp, uncurry_natural_right]
  let : (functorSimplicialSet Y PCD).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (areHomotopic_iff_exists_equivalenceEdge qR₀ (q'R ≫ GC)).2
    ⟨SSet.yonedaEquiv (curry H), ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hc : SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv Y PCD).symm qR₀) =
        SSet.const ((functorSimplicialSetVertexEquiv Y PCD).symm qR₀) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [hc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functorVertex,
      show (Y ◁ stdSimplex.δ (1 : Fin 2)) = fst Y Δ[0] ≫ SSet.ι₀ by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, stdSimplex.δ_one_eq_const],
      Category.assoc, hH₀]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hc : SSet.yonedaEquiv.symm ((functorSimplicialSetVertexEquiv Y PCD).symm (q'R ≫ GC)) =
        SSet.const ((functorSimplicialSetVertexEquiv Y PCD).symm (q'R ≫ GC)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [hc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_const_functorVertex,
      show (Y ◁ stdSimplex.δ (0 : Fin 2)) = fst Y Δ[0] ≫ SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, stdSimplex.δ_zero_eq_const],
      Category.assoc, hH₁]
  · have hEqv : IsEquivalenceEdge (curry H) := by
      rw [isEquivalenceEdge_iff_pointwise]
      intro y
      rw [isEquivalenceEdge_iff_pointwise]
      intro c'
      let c : C _⦋0⦌ := SSet.opObjEquiv c'.down
      have hc' : c' = opLiftVertex c := by
        cases c' with
        | up x => exact congrArg ULift.up (Equiv.symm_apply_apply SSet.opObjEquiv x).symm
      rw [hc']
      have hEdge : lift (SSet.const (opLiftVertex c)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          uncurry (lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ uncurry (curry H)) =
          SSet.yonedaEquiv.symm
            (η.component ((qR₀ ≫ evalAtFinal C c PD).app (op ⦋0⦌) y)).edge := by
        rw [AdjunctionUnitTransformation.component_yoneda]
        exact pointwise_ihom_homotopy_edge qR₀ η.h y (opLiftVertex c)
      rw [hEdge, isEquivalenceEdge_of_edge',
        ← isLocal_invertedArrows_iff_isIso_unit hLG hG η hη,
        isLocal_invertedArrows_iff_mem_essImage hLG hG]
      exact hEssAll y c
    have hEqv' : IsEquivalenceEdge (SSet.yonedaEquiv.symm
        (Edge.mk' (SSet.yonedaEquiv (curry H))).edge) := by
      change IsEquivalenceEdge (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H)))
      rwa [Equiv.symm_apply_apply]
    exact (isEquivalenceEdge_of_edge' (Edge.mk' (SSet.yonedaEquiv (curry H)))).1 hEqv'

/-- If `q_* : Y ⟶ P(C; P(D))` is a geometric morphism whose values `q_*(y)(c)` all lie in the
essential image of a localization right adjoint `G : X ⟶ P(D)` (with left adjoint `L`), then
`q'_* := q_* ≫ L^C : Y ⟶ P(C; X)` is a geometric morphism with `q'_* ≫ G^C ≃ q_*`. -/
private theorem exists_factorization_of_essImage
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hXFin : AdmitsFiniteColimits X.op)
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {qL : presheavesWith.{u + 1, u} (presheaves D) C ⟶ Y}
    {qR : Y ⟶ presheavesWith.{u + 1, u} (presheaves D) C}
    (hqAdj : IsQuasicategoryLeftAdjoint qL qR) (hqL : IsLeftExact qL)
    (hEssAll : ∀ (y : Y _⦋0⦌) (c : C _⦋0⦌), ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR ≫ evalAtFinal C c (presheaves D)).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x))) :
    ∃ q'R : Y ⟶ presheavesWith.{u + 1, u} X C,
      IsGeometricPushforward q'R ∧
      AreHomotopic (q'R ≫ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map G) qR := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let PD := presheaves D
  let PCD := (ihom C').obj PD
  let LC : PCD ⟶ (ihom C').obj X := (ihom C').map L
  let GC : (ihom C').obj X ⟶ PCD := (ihom C').map G
  let qR₀ : Y ⟶ PCD := qR
  let q'R : Y ⟶ (ihom C').obj X := qR₀ ≫ LC
  have hHom : AreHomotopic qR₀ (q'R ≫ GC) :=
    areHomotopic_comp_localization_ihom hLG hG qR hEssAll
  -- Step 2: `q'R` is a geometric pushforward with left exact left adjoint `GC ≫ qL`
  have hLCGC : IsQuasicategoryLeftAdjoint LC GC :=
    FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hLG C'
  have hGC_ff : SimplicialMap.IsFullyFaithful GC :=
    FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hG
  have hGC_lex : IsLeftExact GC :=
    FilteredDiagonalBaseChange.isLeftExact_ihom_map hXFin (isLeftExact_of_isRightAdjoint hXFin hLG)
  obtain ⟨e, he_ι, he_eq⟩ := exists_equivalence_to_essentialImage_of_localization hLCGC hGC_ff
    (NaturallyEquivalent.refl _)
  have hqAdj_e : IsQuasicategoryLeftAdjoint qL ((q'R ≫ e) ≫ (essentialImageSubcategory (LC ≫ GC)).ι) := by
    rw [Category.assoc, he_ι]
    exact hqAdj.of_areHomotopic_right hHom
  have hAdj_sub : IsQuasicategoryLeftAdjoint ((essentialImageSubcategory (LC ≫ GC)).ι ≫ qL) (q'R ≫ e) :=
    hqAdj_e.restrict
  have hAdj_q' : IsQuasicategoryLeftAdjoint (GC ≫ qL) q'R := by
    let : (essentialImageSubcategory (LC ≫ GC) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    obtain ⟨eInv, heL, heR⟩ := (categoricalEquivalences_iff_exists_inverse e).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences e).1 he_eq)
    have heAdj' : IsQuasicategoryLeftAdjoint e eInv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heL)
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heR)
    have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _ heAdj' hAdj_sub
    rw [← Category.assoc, he_ι] at hcomp
    refine hcomp.of_areHomotopic_right ?_
    have h1 : AreHomotopic (q'R ≫ e ≫ eInv) (q'R ≫ 𝟙 _) :=
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heL).comp_left q'R
    rw [Category.comp_id, ← Category.assoc] at h1
    exact h1
  exact ⟨q'R, ⟨GC ≫ qL, hAdj_q', hGC_lex.comp hqL⟩, hHom.symm⟩

/-- **The comparison functor of HTT Lemma 7.3.3.8.**
Composition with `e_{1_C} : P(C; X) ⟶ X` and `P_* : P(C; X) ⟶ P(C)`,
`Fun_*(Y, P(C; X)) ⟶ Fun_*(Y, X) × Fun_*(Y, P(C))`. -/
def presheafToposProductComparison (C : SSet.{u}) [C.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) (Y : SSet.{u + 1}) :
    (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}) ⟶
      (geometricMorphisms Y X : SSet.{u + 1}) ⊗
        (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) :=
  have := hX.quasicategory_ambient
  lift (geometricPushforwardPostcomposition (evalAtFinal C c₀ X)
      (isGeometricPushforward_evalAtFinal C hc₀ hX.admitsFiniteColimits_op) Y)
    (geometricPushforwardPostcomposition (presheavesPostcomp C pR)
      (isGeometricPushforward_presheavesPostcomp C hpR) Y)

/-- On vertices, `presheafToposProductComparison` is `f_* ↦ (e_{1_C} ∘ f_*, P_* ∘ f_*)`. -/
theorem presheafToposProductComparison_vertex (C : SSet.{u}) [C.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) {Y : SSet.{u + 1}}
    (f : (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}) _⦋0⦌) :
    geometricVertexFunctor ((presheafToposProductComparison C hc₀ hX hpR Y).app (op ⦋0⦌) f).1 =
        geometricVertexFunctor f ≫ evalAtFinal C c₀ X ∧
      geometricVertexFunctor ((presheafToposProductComparison C hc₀ hX hpR Y).app (op ⦋0⦌) f).2 =
        geometricVertexFunctor f ≫ presheavesPostcomp C pR :=
  ⟨geometricPushforwardPostcomposition_vertex _ _ f,
    geometricPushforwardPostcomposition_vertex _ _ f⟩

/-- A categorical equivalence between quasicategories is fully faithful and essentially surjective. -/
private theorem isFullyFaithful_and_essSurj_of_categoricalEquivalences
    {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : SSet.categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f ∧ (mapHomotopyCategory f).EssSurj := by
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse] at hf
  exact ⟨(SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).2
    hf.2, hf.1⟩

/-- Right-cancellation of full faithfulness: if `g` and `f ≫ g` are fully faithful, so is `f`. -/
private theorem isFullyFaithful_of_comp_right {A B C : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C} (hg : SimplicialMap.IsFullyFaithful g)
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap] at hg hfg ⊢
  intro x y
  have h1 := hfg x y
  have h2 := hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h1
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_of_comp_right h2 h1

/-- Product of two fully faithful maps between quasicategories is fully faithful. -/
private theorem isFullyFaithful_tensorHom {A₁ B₁ A₂ B₂ : SSet.{v}}
    [A₁.Quasicategory] [B₁.Quasicategory] [A₂.Quasicategory] [B₂.Quasicategory]
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (hf₁ : SimplicialMap.IsFullyFaithful f₁) (hf₂ : SimplicialMap.IsFullyFaithful f₂) :
    SimplicialMap.IsFullyFaithful (f₁ ⊗ₘ f₂) := by
  let : (A₁ ⊗ A₂).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  let : (B₁ ⊗ B₂).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  rw [← isCategoricalEquivalence_toFullVertexImage_iff] at hf₁ hf₂ ⊢
  let j : (fullVertexImage f₁ : SSet.{v}) ⊗ (fullVertexImage f₂ : SSet.{v}) ⟶
      (fullVertexImage (f₁ ⊗ₘ f₂) : SSet.{v}) :=
    Subcomplex.lift ((fullVertexImage f₁).ι ⊗ₘ (fullVertexImage f₂).ι)
      (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
        obtain ⟨x₁, hx₁⟩ := (mem_fullSubcategory_obj_zero _ z.1.val).1 z.1.property
        obtain ⟨x₂, hx₂⟩ := (mem_fullSubcategory_obj_zero _ z.2.val).1 z.2.property
        exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩)
  have hEq : toFullVertexImage (f₁ ⊗ₘ f₂) =
      (toFullVertexImage f₁ ⊗ₘ toFullVertexImage f₂) ≫ j := by
    apply (cancel_mono (fullVertexImage (f₁ ⊗ₘ f₂)).ι).1
    rw [toFullVertexImage_ι, Category.assoc, Subcomplex.lift_ι, tensorHom_comp_tensorHom,
      toFullVertexImage_ι, toFullVertexImage_ι]
  let jInv : (fullVertexImage (f₁ ⊗ₘ f₂) : SSet.{v}) ⟶
      (fullVertexImage f₁ : SSet.{v}) ⊗ (fullVertexImage f₂ : SSet.{v}) :=
    { app := fun _ ↦ ↾fun x ↦
        (⟨x.val.1, fun i ↦ by
            obtain ⟨⟨a₁, a₂⟩, ha⟩ := x.property i
            exact ⟨a₁, congrArg Prod.fst ha⟩⟩,
         ⟨x.val.2, fun i ↦ by
            obtain ⟨⟨a₁, a₂⟩, ha⟩ := x.property i
            exact ⟨a₂, congrArg Prod.snd ha⟩⟩)
      naturality := fun _ _ _ ↦ rfl }
  have hIso : IsIso j :=
    ⟨⟨jInv,
      by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl),
      by ext n x; rfl⟩⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hf₁ hf₂ ⊢
  rw [hEq]
  exact SSet.categoricalEquivalences.comp_mem _ _ (hf₁.tensorHom hf₂)
    (SSet.categoricalEquivalences.of_isIso j)

/-- Postcomposition with a fully faithful geometric pushforward induces a fully faithful functor
`Fun_*(Y, A) ⟶ Fun_*(Y, B)`. -/
private theorem isFullyFaithful_geometricPushforwardPostcomposition
    {Y A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {g : A ⟶ B} (hg : IsGeometricPushforward g) (hff : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (geometricPushforwardPostcomposition g hg Y) := by
  let : (geometricMorphisms Y A : SSet.{v}).Quasicategory := geometricMorphisms_quasicategory Y A
  let : (geometricMorphisms Y B : SSet.{v}).Quasicategory := geometricMorphisms_quasicategory Y B
  let : (functorSimplicialSet Y A).Quasicategory := functorSimplicialSet_quasicategory Y A
  let : (functorSimplicialSet Y B).Quasicategory := functorSimplicialSet_quasicategory Y B
  have h1 : SimplicialMap.IsFullyFaithful ((geometricMorphisms Y A).ι ≫ (ihom Y).map g) :=
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hff)
  rw [← geometricPushforwardPostcomposition_ι g hg Y] at h1
  exact isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι _) h1

/-- Postcomposition `Fun_*(Y, A) ⟶ Fun_*(Y, B)` is homotopy invariant in the geometric pushforward. -/
private theorem areHomotopic_geometricPushforwardPostcomposition
    {Y A B : SSet.{v}} [B.Quasicategory]
    {g₁ g₂ : A ⟶ B} (hg₁ : IsGeometricPushforward g₁) (hg₂ : IsGeometricPushforward g₂)
    (h : AreHomotopic g₁ g₂) :
    AreHomotopic (geometricPushforwardPostcomposition g₁ hg₁ Y)
      (geometricPushforwardPostcomposition g₂ hg₂ Y) := by
  let : (functorSimplicialSet Y B).Quasicategory := functorSimplicialSet_quasicategory Y B
  refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
    (A := geometricMorphisms Y B) ⟨_, rfl⟩ ?_
  rw [geometricPushforwardPostcomposition_ι, geometricPushforwardPostcomposition_ι]
  exact (areHomotopic_ihom_map Y h).comp_left (geometricMorphisms Y A).ι

/-- Explicit transparent isomorphism `PresheafAmbient.presheaves.{u, u + 1} A ≅ presheaves A`. -/
private def presheavesUliftIso (A : SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} A ≅ presheaves A :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (fun _ ↦ rfl)

/-- The presheaf case `X = P(D)` of HTT Lemma 7.3.3.8, reduced to
HTT Lemma 7.3.3.5 (`PresheafProductTopoi.categoricalEquivalences_presheafProductPostcomposition`). -/
private theorem categoricalEquivalences_presheafToposProductComparison_presheaves
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    SSet.categoricalEquivalences
      (presheafToposProductComparison C hc₀
        (isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D)
        (isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op)
        Y) := by
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  let φ : presheavesWith.{u + 1, u} (presheaves D) C ≅ PresheafAmbient.presheaves.{u, u + 1} (C ⊗ D) :=
    presheavesWithPresheavesIsoProd C D ≪≫ (presheavesUliftIso (C ⊗ D)).symm
  let eC : presheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
    (presheavesUliftIso C).symm
  let eD' : presheaves D ≅ PresheafAmbient.presheaves.{u, u + 1} D :=
    (presheavesUliftIso D).symm
  let : (PresheafAmbient.presheaves.{u, u + 1} (C ⊗ D)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (PresheafAmbient.presheaves.{u, u + 1} D).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hφ_geom : IsGeometricPushforward φ.hom :=
    ⟨φ.inv, isQuasicategoryLeftAdjoint_of_iso φ.symm, isLeftExact_of_isIso φ.inv⟩
  have hφ_inv_geom : IsGeometricPushforward φ.inv :=
    ⟨φ.hom, isQuasicategoryLeftAdjoint_of_iso φ, isLeftExact_of_isIso φ.hom⟩
  have heC_geom : IsGeometricPushforward eC.hom :=
    ⟨eC.inv, isQuasicategoryLeftAdjoint_of_iso eC.symm, isLeftExact_of_isIso eC.inv⟩
  have heC_inv_geom : IsGeometricPushforward eC.inv :=
    ⟨eC.hom, isQuasicategoryLeftAdjoint_of_iso eC, isLeftExact_of_isIso eC.hom⟩
  have heD'_geom : IsGeometricPushforward eD'.hom :=
    ⟨eD'.inv, isQuasicategoryLeftAdjoint_of_iso eD'.symm, isLeftExact_of_isIso eD'.inv⟩
  have heD'_inv_geom : IsGeometricPushforward eD'.inv :=
    ⟨eD'.hom, isQuasicategoryLeftAdjoint_of_iso eD', isLeftExact_of_isIso eD'.hom⟩
  let iTop : (geometricMorphisms Y (presheavesWith.{u + 1, u} (presheaves D) C) : SSet.{u + 1}) ≅
      (geometricMorphisms Y (PresheafAmbient.presheaves.{u, u + 1} (C ⊗ D)) : SSet.{u + 1}) :=
    { hom := geometricPushforwardPostcomposition φ.hom hφ_geom Y
      inv := geometricPushforwardPostcomposition φ.inv hφ_inv_geom Y
      hom_inv_id := by
        apply (cancel_mono (geometricMorphisms Y _).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (geometricMorphisms Y _).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
  let iBotC : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) ≅
      (geometricMorphisms Y (PresheafAmbient.presheaves.{u, u + 1} C) : SSet.{u + 1}) :=
    { hom := geometricPushforwardPostcomposition eC.hom heC_geom Y
      inv := geometricPushforwardPostcomposition eC.inv heC_inv_geom Y
      hom_inv_id := by
        apply (cancel_mono (geometricMorphisms Y _).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (geometricMorphisms Y _).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
  let iBotD : (geometricMorphisms Y (presheaves D) : SSet.{u + 1}) ≅
      (geometricMorphisms Y (PresheafAmbient.presheaves.{u, u + 1} D) : SSet.{u + 1}) :=
    { hom := geometricPushforwardPostcomposition eD'.hom heD'_geom Y
      inv := geometricPushforwardPostcomposition eD'.inv heD'_inv_geom Y
      hom_inv_id := by
        apply (cancel_mono (geometricMorphisms Y _).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (geometricMorphisms Y _).ι).1
        rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
          geometricPushforwardPostcomposition_ι, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
  have h7335 : SSet.categoricalEquivalences
      (PresheafProductTopoi.presheafProductPostcomposition.{u, u + 1} hC hD hc₀ hd₀ Y) :=
    PresheafProductTopoi.categoricalEquivalences_presheafProductPostcomposition hC hD hc₀ hd₀ hY
  have hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  let evD : presheaves D ⟶ spaces.{u} := evalAtFinal D d₀ spaces.{u}
  have hevD : IsGeometricPushforward evD :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  have hFac : presheafToposProductComparison C hc₀ hPD_topos hevD Y =
      iTop.hom ≫
        PresheafProductTopoi.presheafProductPostcomposition.{u, u + 1} hC hD hc₀ hd₀ Y ≫
        (β_ _ _).hom ≫ (iBotD.inv ⊗ₘ iBotC.inv) := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [presheafToposProductComparison]
      simp only [Category.assoc, tensorHom_fst, braiding_hom_fst_assoc,
        PresheafProductTopoi.presheafProductPostcomposition, lift_snd_assoc, lift_fst]
      apply (cancel_mono (geometricMorphisms Y (presheaves D)).ι).1
      dsimp only [iTop, iBotD]
      rw [geometricPushforwardPostcomposition_ι, Category.assoc, Category.assoc,
        geometricPushforwardPostcomposition_ι,
        ← Category.assoc (geometricPushforwardPostcomposition
          (PresheafProductTopoi.presheafRestriction (productSliceRight c₀ D)) _ Y),
        geometricPushforwardPostcomposition_ι, Category.assoc,
        ← Category.assoc (geometricPushforwardPostcomposition φ.hom hφ_geom Y),
        geometricPushforwardPostcomposition_ι, Category.assoc,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 2
      have hnat : (presheavesUliftIso (C ⊗ D)).inv ≫
          PresheafProductTopoi.presheafRestriction.{u, u + 1} (productSliceRight c₀ D) ≫
          (presheavesUliftIso D).hom = presheaves.restrict (productSliceRight c₀ D) := rfl
      rw [show φ.hom ≫ PresheafProductTopoi.presheafRestriction.{u, u + 1} (productSliceRight c₀ D) ≫
          eD'.inv = (presheavesWithPresheavesIsoProd C D).hom ≫
            presheaves.restrict (productSliceRight c₀ D) by
        dsimp only [φ, eD', Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
        rw [Category.assoc, ← hnat]]
      exact (presheavesWithPresheavesIsoProd_right c₀ D).symm
    · dsimp only [presheafToposProductComparison]
      simp only [Category.assoc, tensorHom_snd, braiding_hom_snd_assoc,
        PresheafProductTopoi.presheafProductPostcomposition, lift_fst_assoc, lift_snd]
      apply (cancel_mono (geometricMorphisms Y (presheaves C)).ι).1
      dsimp only [iTop, iBotC]
      rw [geometricPushforwardPostcomposition_ι, Category.assoc, Category.assoc,
        geometricPushforwardPostcomposition_ι,
        ← Category.assoc (geometricPushforwardPostcomposition
          (PresheafProductTopoi.presheafRestriction (productSliceLeft C d₀)) _ Y),
        geometricPushforwardPostcomposition_ι, Category.assoc,
        ← Category.assoc (geometricPushforwardPostcomposition φ.hom hφ_geom Y),
        geometricPushforwardPostcomposition_ι, Category.assoc,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 2
      have hnat : (presheavesUliftIso (C ⊗ D)).inv ≫
          PresheafProductTopoi.presheafRestriction.{u, u + 1} (productSliceLeft C d₀) ≫
          (presheavesUliftIso C).hom = presheaves.restrict (productSliceLeft C d₀) := rfl
      rw [show φ.hom ≫ PresheafProductTopoi.presheafRestriction.{u, u + 1} (productSliceLeft C d₀) ≫
          eC.inv = (presheavesWithPresheavesIsoProd C D).hom ≫
            presheaves.restrict (productSliceLeft C d₀) by
        dsimp only [φ, eC, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
        rw [Category.assoc, ← hnat]]
      exact (presheavesWithPresheavesIsoProd_left C d₀).symm
  change SSet.categoricalEquivalences (presheafToposProductComparison C hc₀ hPD_topos hevD Y)
  rw [hFac]
  have : IsIso iTop.hom := Iso.isIso_hom iTop
  have : IsIso (iBotD.inv ⊗ₘ iBotC.inv) := (iBotD.symm ⊗ᵢ iBotC.symm).isIso_hom
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso iTop.hom)
    (SSet.categoricalEquivalences.comp_mem _ _ h7335
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.of_isIso (iBotD.inv ⊗ₘ iBotC.inv))))

/-- Given a strictly commutative square `t ≫ vR = vL ≫ b` with `vR` fully faithful, an
isomorphism `vL(a) ≅ q₀` together with `b(q₀) ≅ vR(z)` lifts to `t(a) ≅ z`. -/
private theorem nonempty_iso_of_comm_sq
    {A B C D : SSet.{v}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {t : A ⟶ B} {vR : B ⟶ D} {vL : A ⟶ C} {b : C ⟶ D}
    (hSq : t ≫ vR = vL ≫ b) (hvR_ff : SimplicialMap.IsFullyFaithful vR)
    {a : HomotopyCategory A} {z : HomotopyCategory B} {q₀ : HomotopyCategory C}
    (ivL : (mapHomotopyCategory vL).obj a ≅ q₀)
    (iq : (mapHomotopyCategory b).obj q₀ ≅ (mapHomotopyCategory vR).obj z) :
    Nonempty ((mapHomotopyCategory t).obj a ≅ z) := by
  obtain ⟨hvR_ord⟩ := hvR_ff.ordinary
  have hSqObj : (mapHomotopyCategory vR).obj ((mapHomotopyCategory t).obj a) =
      (mapHomotopyCategory b).obj ((mapHomotopyCategory vL).obj a) := by
    have h1 := congrArg (fun k ↦ (SSet.hoFunctor.map k).toFunctor.obj a) hSq
    rw [SSet.hoFunctor.map_comp, SSet.hoFunctor.map_comp] at h1
    exact h1
  exact ⟨hvR_ord.preimageIso (eqToIso hSqObj ≪≫ (mapHomotopyCategory b).mapIso ivL ≪≫ iq)⟩

/-- Postcomposition `P(C; A) ⟶ P(C; B)` with an arbitrary functor `f : A ⟶ B`. -/
private def presheavesWithPostcomp (C : SSet.{u}) {A B : SSet.{u + 1}} (f : A ⟶ B) :
    presheavesWith.{u + 1, u} A C ⟶ presheavesWith.{u + 1, u} B C :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map f

/-- Strict commutativity of the localization square comparing `presheafToposProductComparison`
for `X` and `P(D)`. -/
private theorem presheafToposProductComparison_localization_sq
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {G : X ⟶ presheaves D} {evD : presheaves D ⟶ spaces.{u}}
    (hpR' : IsGeometricPushforward (G ≫ evD))
    (hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D))
    (hev_geom : IsGeometricPushforward evD)
    (hG_geom : IsGeometricPushforward G)
    (hGC_geom : IsGeometricPushforward (presheavesWithPostcomp C G)) :
    presheafToposProductComparison C hc₀ hX hpR' Y ≫
        (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
          𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1})) =
      geometricPushforwardPostcomposition (presheavesWithPostcomp C G) hGC_geom Y ≫
        presheafToposProductComparison C hc₀ hPD_topos hev_geom Y := by
  have := hX.quasicategory_ambient
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [presheafToposProductComparison]
    rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, lift_fst]
    apply (cancel_mono (geometricMorphisms Y (presheaves D)).ι).1
    rw [Category.assoc, geometricPushforwardPostcomposition_ι, ← Category.assoc,
      geometricPushforwardPostcomposition_ι, Category.assoc,
      Category.assoc, geometricPushforwardPostcomposition_ι,
      ← Category.assoc (geometricPushforwardPostcomposition (presheavesWithPostcomp C G) hGC_geom Y),
      geometricPushforwardPostcomposition_ι, Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 2
  · dsimp only [presheafToposProductComparison]
    rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, Category.assoc, lift_snd]
    apply (cancel_mono (geometricMorphisms Y (presheaves C)).ι).1
    rw [geometricPushforwardPostcomposition_ι, Category.assoc,
      geometricPushforwardPostcomposition_ι,
      ← Category.assoc (geometricPushforwardPostcomposition (presheavesWithPostcomp C G) hGC_geom Y),
      geometricPushforwardPostcomposition_ι, Category.assoc,
      ← CategoryTheory.Functor.map_comp]
    congr 2

/-- Extracting pointwise membership in the essential image of `G` at `c₀` from an isomorphism in
`h(Fun_*(Y, P(D)) × Fun_*(Y, P(C)))`. -/
private theorem essImage_evalAtFinal_of_comparison_iso
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}}
    {G : X ⟶ presheaves D} {evD : presheaves D ⟶ spaces.{u}}
    (hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D))
    (hev_geom : IsGeometricPushforward evD) (hG_geom : IsGeometricPushforward G)
    {q₀ : HomotopyCategory (geometricMorphisms Y (presheavesWith.{u + 1, u} (presheaves D) C) : SSet.{u + 1})}
    {z : HomotopyCategory ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))}
    (iq : (mapHomotopyCategory (presheafToposProductComparison C hc₀ hPD_topos hev_geom Y)).obj q₀ ≅
      (mapHomotopyCategory (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
        𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))).obj z)
    (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk
          ((geometricVertexFunctor (HomotopyCategory.objEquiv q₀) ≫
            evalAtFinal C c₀ (presheaves D)).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
  let qV := HomotopyCategory.objEquiv q₀
  let zu : (geometricMorphisms Y X : SSet.{u + 1}) _⦋0⦌ ×
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv z
  let w := zu.1
  have hz : HomotopyCategory.mk zu = z := HomotopyCategory.objEquiv.symm_apply_apply z
  let pr₁ := fst (geometricMorphisms Y (presheaves D) : SSet.{u + 1})
    (geometricMorphisms Y (presheaves C) : SSet.{u + 1})
  let i1 := (mapHomotopyCategory (pr₁ ≫ (geometricMorphisms Y (presheaves D)).ι ≫
      evalAtVertex y (presheaves D))).mapIso iq
  have hsrc : (mapHomotopyCategory (pr₁ ≫ (geometricMorphisms Y (presheaves D)).ι ≫
        evalAtVertex y (presheaves D))).obj
        ((mapHomotopyCategory (presheafToposProductComparison C hc₀ hPD_topos hev_geom Y)).obj q₀) =
      HomotopyCategory.mk ((geometricVertexFunctor qV ≫
        evalAtFinal C c₀ (presheaves D)).app (op ⦋0⦌) y) := by
    have hq₀ : HomotopyCategory.mk qV = q₀ := HomotopyCategory.objEquiv.symm_apply_apply q₀
    rw [← hq₀]
    change HomotopyCategory.mk ((evalAtVertex y (presheaves D)).app (op ⦋0⦌)
      (((presheafToposProductComparison C hc₀ hPD_topos hev_geom Y).app (op ⦋0⦌) qV).1.val)) = _
    rw [evalAtVertex_app_vertexEquiv]
    have hvb := (presheafToposProductComparison_vertex C hc₀ hPD_topos hev_geom qV).1
    exact congrArg (fun f ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) y)) hvb
  have htgt : (mapHomotopyCategory (pr₁ ≫ (geometricMorphisms Y (presheaves D)).ι ≫
        evalAtVertex y (presheaves D))).obj
        ((mapHomotopyCategory (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
          𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))).obj z) =
      HomotopyCategory.mk (G.app (op ⦋0⦌) ((geometricVertexFunctor w).app (op ⦋0⦌) y)) := by
    rw [← hz]
    change HomotopyCategory.mk ((evalAtVertex y (presheaves D)).app (op ⦋0⦌)
      ((geometricPushforwardPostcomposition G hG_geom Y).app (op ⦋0⦌) w).val) = _
    rw [evalAtVertex_app_vertexEquiv]
    have hvw := geometricPushforwardPostcomposition_vertex G hG_geom w
    exact congrArg (fun f ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) y)) hvw
  exact ⟨(geometricVertexFunctor w).app (op ⦋0⦌) y,
    ⟨(eqToIso hsrc).symm ≪≫ i1 ≪≫ eqToIso htgt⟩⟩

/-- Lifting a homotopy `q'R ≫ g ≃ qR` between geometric morphisms into an isomorphism in
`h(Fun_*(Y, B))`. -/
private theorem iso_geometricPushforwardPostcomposition_of_areHomotopic
    {Y A B : SSet.{v}} [B.Quasicategory]
    {g : A ⟶ B} (hg : IsGeometricPushforward g)
    {q'R : Y ⟶ A} (hq'R : IsGeometricPushforward q'R)
    {q₀ : HomotopyCategory (geometricMorphisms Y B : SSet.{v})}
    (hHom : AreHomotopic (q'R ≫ g) (geometricVertexFunctor (HomotopyCategory.objEquiv q₀))) :
    Nonempty ((mapHomotopyCategory (geometricPushforwardPostcomposition g hg Y)).obj
      (HomotopyCategory.mk (geometricPushforwardVertex q'R hq'R)) ≅ q₀) := by
  let : (functorSimplicialSet Y B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (geometricMorphisms Y B : SSet.{v}).Quasicategory := geometricMorphisms_quasicategory _ _
  let qV := HomotopyCategory.objEquiv q₀
  have hq₀ : HomotopyCategory.mk qV = q₀ := HomotopyCategory.objEquiv.symm_apply_apply q₀
  rw [← hq₀]
  have hι : SimplicialMap.IsFullyFaithful (geometricMorphisms Y B).ι :=
    isFullyFaithful_fullSubcategory_ι (C := functorSimplicialSet Y B)
      (fun f ↦ ClosedComplementSubtopos.IsGeometricMorphism _)
  obtain ⟨hFull⟩ := hι.ordinary
  let q'V := geometricPushforwardVertex q'R hq'R
  have hV1 : ((geometricMorphisms Y B).ι).app (op ⦋0⦌)
      ((geometricPushforwardPostcomposition g hg Y).app (op ⦋0⦌) q'V) =
      (functorSimplicialSetVertexEquiv _ _).symm (q'R ≫ g) := by
    apply (functorSimplicialSetVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    change geometricVertexFunctor ((geometricPushforwardPostcomposition g hg Y).app (op ⦋0⦌) q'V) =
      q'R ≫ g
    rw [geometricPushforwardPostcomposition_vertex]
    have hq'V : geometricVertexFunctor q'V = q'R := Equiv.apply_symm_apply _ _
    rw [hq'V]
  have hV2 : ((geometricMorphisms Y B).ι).app (op ⦋0⦌) qV =
      (functorSimplicialSetVertexEquiv _ _).symm (geometricVertexFunctor qV) :=
    (Equiv.symm_apply_apply _ _).symm
  obtain ⟨eFun⟩ := hHom
  have hSrc : (mapHomotopyCategory (geometricMorphisms Y B).ι).obj
      ((mapHomotopyCategory (geometricPushforwardPostcomposition g hg Y)).obj
        (HomotopyCategory.mk q'V)) =
      HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y B).symm (q'R ≫ g)) :=
    congrArg HomotopyCategory.mk hV1
  have hTgt : (mapHomotopyCategory (geometricMorphisms Y B).ι).obj (HomotopyCategory.mk qV) =
      HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y B).symm (geometricVertexFunctor qV)) :=
    congrArg HomotopyCategory.mk hV2
  exact ⟨hFull.preimageIso (eqToIso hSrc ≪≫ eFun ≪≫ (eqToIso hTgt).symm)⟩

/-- Essential surjectivity of the comparison functor in the localization square. -/
private theorem essSurj_presheafToposProductComparison_of_localization
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D} {evD : presheaves D ⟶ spaces.{u}}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hpR' : IsGeometricPushforward (G ≫ evD))
    (hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D))
    (hev_geom : IsGeometricPushforward evD)
    (hG_geom : IsGeometricPushforward G)
    (hGC_geom : IsGeometricPushforward (presheavesWithPostcomp C G))
    (hSq : presheafToposProductComparison C hc₀ hX hpR' Y ≫
        (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
          𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1})) =
      geometricPushforwardPostcomposition (presheavesWithPostcomp C G) hGC_geom Y ≫
        presheafToposProductComparison C hc₀ hPD_topos hev_geom Y)
    (hvR_ff : SimplicialMap.IsFullyFaithful
      (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
        𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1})))
    (hb_ess : (mapHomotopyCategory
      (presheafToposProductComparison C hc₀ hPD_topos hev_geom Y)).EssSurj) :
    (mapHomotopyCategory (presheafToposProductComparison C hc₀ hX hpR' Y)).EssSurj := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y X : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} (presheaves D) C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves D) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y (presheaves D) : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨q₀, ⟨iq⟩⟩ := hb_ess.mem_essImage
    ((mapHomotopyCategory (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
      𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))).obj z)
  let qV := HomotopyCategory.objEquiv q₀
  obtain ⟨qL, hqAdj, hqL⟩ := (mem_geometricMorphisms_vertex qV.val).1 qV.property
  have hEss_c₀ := essImage_evalAtFinal_of_comparison_iso hc₀ hPD_topos hev_geom hG_geom iq
  have hEssAll := mem_essImage_eval_of_evalAtFinal_essImage hc₀ hLG hG hqAdj hqL hEss_c₀
  obtain ⟨q'R, hq'R_geom, hq'Hom⟩ :=
    exists_factorization_of_essImage hX.admitsFiniteColimits_op hLG hG hqAdj hqL hEssAll
  obtain ⟨ivL⟩ := iso_geometricPushforwardPostcomposition_of_areHomotopic hGC_geom hq'R_geom hq'Hom
  exact ⟨HomotopyCategory.mk (geometricPushforwardVertex q'R hq'R_geom),
    nonempty_iso_of_comm_sq hSq hvR_ff ivL iq⟩

/-- Given a finite-limit-preserving localization `L ⊣ G : X ⟶ P(D)` with `D` admitting finite
limits and final object `d₀`, the comparison functor of HTT Lemma 7.3.3.8 for `pR' = G ≫ e_{d₀}`
is a categorical equivalence. -/
private theorem categoricalEquivalences_presheafToposProductComparison_of_localization
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hpR' : IsGeometricPushforward (G ≫ (evalAtFinal D d₀ spaces.{u} : presheaves D ⟶ spaces.{u}))) :
    SSet.categoricalEquivalences
      (presheafToposProductComparison C hc₀ hX hpR' Y) := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y X : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} (presheaves D) C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves D) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y (presheaves D) : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let evD : presheaves D ⟶ spaces.{u} := evalAtFinal D d₀ spaces.{u}
  have hPD_topos : IsInfinityTopos.{u, u + 1} (presheaves D) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  have hG_geom : IsGeometricPushforward G := ⟨L, hLG, hL⟩
  have hev_geom : IsGeometricPushforward evD :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  have hGC_geom : IsGeometricPushforward (presheavesWithPostcomp C G) :=
    ⟨(ihom C').map L, FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hLG C',
      FilteredDiagonalBaseChange.isLeftExact_ihom_map hPD_topos.admitsFiniteColimits_op hL⟩
  let t := presheafToposProductComparison C hc₀ hX hpR' Y
  let b := presheafToposProductComparison C hc₀ hPD_topos hev_geom Y
  let vL := geometricPushforwardPostcomposition (presheavesWithPostcomp C G) hGC_geom Y
  let vR := geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
    𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1})
  have hSq : t ≫ vR = vL ≫ b :=
    presheafToposProductComparison_localization_sq hc₀ hX hpR'
      hPD_topos hev_geom hG_geom hGC_geom
  have hb : SSet.categoricalEquivalences b :=
    categoricalEquivalences_presheafToposProductComparison_presheaves hC hD hc₀ hd₀ hY
  have hvL_ff : SimplicialMap.IsFullyFaithful vL :=
    isFullyFaithful_geometricPushforwardPostcomposition hGC_geom
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hG)
  have hvR_ff : SimplicialMap.IsFullyFaithful vR :=
    isFullyFaithful_tensorHom (isFullyFaithful_geometricPushforwardPostcomposition hG_geom hG)
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (𝟙 _))).1
  have ⟨hb_ff, hb_ess⟩ := isFullyFaithful_and_essSurj_of_categoricalEquivalences hb
  have ht_ff : SimplicialMap.IsFullyFaithful t :=
    isFullyFaithful_of_comp_right hvR_ff (hSq.symm ▸ SimplicialMap.IsFullyFaithful.comp hvL_ff hb_ff)
  have ht_ess : (mapHomotopyCategory t).EssSurj :=
    essSurj_presheafToposProductComparison_of_localization hc₀ hX hY hLG hG hpR'
      hPD_topos hev_geom hG_geom hGC_geom hSq hvR_ff hb_ess
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  exact ⟨ht_ess,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap t).1 ht_ff⟩

/-- **HTT Lemma 7.3.3.8.**
Let `C` be a small ∞-category which admits finite limits and contains a final object `1_C = c₀`,
let `X` and `Y` be ∞-topoi, and let `p_* : X ⟶ S` be a geometric morphism. Then the maps
`e_{1_C} : P(C; X) ⟶ X` and `P_* : P(C; X) ⟶ P(C)` induce a categorical equivalence of ∞-categories
`Fun_*(Y, P(C; X)) ⟶ Fun_*(Y, X) × Fun_*(Y, P(C))`. -/
theorem categoricalEquivalences_presheafToposProductComparison
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) :
    SSet.categoricalEquivalences (presheafToposProductComparison C hc₀ hX hpR Y) := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y X : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  -- Step 1: Present `X` as an accessible left exact localization `L ⊣ G : X ⟶ P(D)` with `D`
  -- admitting finite limits (HTT Proposition 6.1.5.3).
  obtain ⟨_, hUniv, hDisj, hEff⟩ := SiteSheafUniversalProperty.giraud hX
  have hPres : IsPresentableQuasicategory.{u, u + 1} X := hX.isPresentableQuasicategory
  obtain ⟨⟨D, hD_qcat, hD, L₀, G₀, hAdj₀, hG₀, hL₀, _⟩, _⟩ :=
    exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory hPres hUniv hDisj hEff
  let : D.Quasicategory := hD_qcat
  let eD : PresheafAmbient.presheaves.{u, 0} D ≅ presheaves D :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)
  let : (PresheafAmbient.presheaves.{u, 0} D).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let L : presheaves D ⟶ X := eD.inv ≫ L₀
  let G : X ⟶ presheaves D := G₀ ≫ eD.hom
  have hLG : IsQuasicategoryLeftAdjoint L G := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eD.symm) hAdj₀
    simpa only [L, G, Iso.symm_hom, Iso.symm_inv] using h
  have hG : SimplicialMap.IsFullyFaithful G :=
    SimplicialMap.IsFullyFaithful.comp hG₀
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eD.hom)).1
  have hL : IsLeftExact L := (isLeftExact_of_isIso eD.inv).comp hL₀
  obtain ⟨d₀, hd₀⟩ := exists_isFinal_of_admitsFiniteColimits_op hD
  -- Step 2: By HTT Proposition 6.3.4.1, `pR ≃ G ≫ evalAtFinal D d₀ spaces.{u}`
  let pR' : X ⟶ spaces.{u} := G ≫ evalAtFinal D d₀ spaces.{u}
  have hev_geom : IsGeometricPushforward (evalAtFinal D d₀ spaces.{u}) :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  have hpR' : IsGeometricPushforward pR' := by
    obtain ⟨gL, hgAdj, hgLex⟩ := hev_geom
    exact ⟨gL ≫ L, isQuasicategoryLeftAdjoint_comp _ _ _ _ hgAdj hLG, hgLex.comp hL⟩
  have hpHom : AreHomotopic pR pR' := by
    obtain ⟨pL, hpAdj, hpLex⟩ := hpR
    obtain ⟨pL', hpAdj', hpLex'⟩ := hpR'
    exact areHomotopic_pushforward_to_spaces
      ⟨hX, isInfinityTopos_spaces.{u}, pR, pL, hpAdj, hpLex⟩
      ⟨hX, isInfinityTopos_spaces.{u}, pR', pL', hpAdj', hpLex'⟩
  have hCompHom : AreHomotopic (presheafToposProductComparison C hc₀ hX hpR Y)
      (presheafToposProductComparison C hc₀ hX hpR' Y) :=
    AreHomotopic.lift (AreHomotopic.refl _)
      (areHomotopic_geometricPushforwardPostcomposition _ _ (areHomotopic_ihom_map _ hpHom))
  rw [categoricalEquivalences_iff_of_areHomotopic hCompHom]
  exact categoricalEquivalences_presheafToposProductComparison_of_localization
    hC hD hc₀ hd₀ hX hY hLG hG hL hpR'

/-- **HTT Lemma 7.3.3.8, mapping spaces (`RTop` product).**
On the largest Kan complexes, which compute the mapping spaces `Map_{RTop}(Y, -)` of
HTT Definition 6.3.1.5, the comparison functor induces a simplicial homotopy equivalence
`Map(Y, P(C; X)) ≃ (Fun_*(Y, X) × Fun_*(Y, P(C)))^≃`. In particular, `P(C; X)` is a product of
`P(C)` and `X` in `RTop`. -/
theorem hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafToposProductComparison
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) :
    HasSimplicialHomotopyInverse
      (equivalenceCoreMap (presheafToposProductComparison C hc₀ hX hpR Y)) := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  let := geometricMorphisms_quasicategory Y (presheavesWith.{u + 1, u} X C)
  let GX := (geometricMorphisms Y X : SSet.{u + 1})
  let GP := (geometricMorphisms Y (presheaves C) : SSet.{u + 1})
  let : GX.Quasicategory := geometricMorphisms_quasicategory _ _
  let : GP.Quasicategory := geometricMorphisms_quasicategory _ _
  let : (GX ⊗ GP).Quasicategory := SSet.quasicategory_of_innerFibration (snd _ _)
  exact ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences_presheafToposProductComparison hC hc₀ hX hY hpR)).hasSimplicialHomotopyInverse_equivalenceCoreMap

/-- **HTT Lemma 7.3.3.8 for `funGeometricMorphisms`.**
The same categorical equivalence stated directly on `funGeometricMorphisms.{u, u + 1}`, the
`Fun_*(Y, -)` subcomplexes of HTT Definition 6.3.1.10. -/
def funGeometricMorphismsProductComparison (C : SSet.{u}) [C.Quasicategory]
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {X Y : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) :
    (funGeometricMorphisms.{u, u + 1} Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}) ⟶
      (funGeometricMorphisms.{u, u + 1} Y X : SSet.{u + 1}) ⊗
        (funGeometricMorphisms.{u, u + 1} Y (presheaves C) : SSet.{u + 1}) :=
  (funGeometricMorphismsIsoClosedComplement hY (isInfinityTopos_presheavesWith hX C)).hom ≫
    presheafToposProductComparison C hc₀ hX hpR Y ≫
    ((funGeometricMorphismsIsoClosedComplement hY hX).inv ⊗ₘ
      (funGeometricMorphismsIsoClosedComplement hY
        (isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C)).inv)

theorem categoricalEquivalences_funGeometricMorphismsProductComparison
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) :
    SSet.categoricalEquivalences (funGeometricMorphismsProductComparison C hc₀ hX hY hpR) := by
  unfold funGeometricMorphismsProductComparison
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_presheafToposProductComparison hC hc₀ hX hY hpR)
      (SSet.categoricalEquivalences.of_isIso _))

end MainTheorem

end

end HigherToposTheory.PresheafToposProducts
