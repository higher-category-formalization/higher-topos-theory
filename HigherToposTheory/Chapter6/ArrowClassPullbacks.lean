module

public import HigherToposTheory.Chapter5.FactorizationLocalization
public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
public import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem

import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter2.MinimalInnerFibrations

/-!
# Factorization systems with a pullback-stable left class

Let `(L, R)` be a factorization system in an ∞-category `C` with pullbacks. The right class is
stable under pullback (HTT Proposition 5.2.8.6). We assume that `L` is stable under pullback as
well, and study pullback squares between arrows of `R`. All statements are about the homotopy
category: a square is a morphism `φ` between objects of `Fun(Δ¹, C)`, with upper side `sourceMap φ`
and lower side `targetMap φ`, and it is a pullback square if `φ` is Cartesian for evaluation at the
target.

A morphism `y : b ⟶ c` *extends arrows of `R`* (`EdgeClass.ExtendsArrows`) if every arrow of `R`
with target `b` is a pullback along `y` of an arrow of `R` with target `c`.

* `EdgeClass.isCartesianHom_of_extendsArrows`: a square between arrows of `R` whose horizontal sides
  belong to `L` is a pullback square, if its lower side extends arrows of `R`.
* `EdgeClass.extendsArrows_of_isMonoHom`: monomorphisms extend arrows of `R`. Factor the composite
  of `r : x ⟶ b` with the monomorphism `m : b ⟶ c` as `r' ∘ l`. The map from `r` to the pullback of
  `r'` along `m` belongs to `R` by cancellation, and to `L` because its composite with a
  monomorphism is `l`. So it is an equivalence.
* `EdgeClass.homMem_left_of_comp_extendsArrows`: if `g` and `g ∘ f` belong to `L`, and `g` extends
  arrows of `R`, then `f` belongs to `L`.

The last statement fails without the assumption on `g`. For the effective epimorphisms and the
monomorphisms of spaces take `f` to be the inclusion of a point in the two-point space `z`, and `g`
the map from `z` to the point.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (compStruct_of_homMk_comp_eq evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace EdgeClass

open SliceClassification

section Factor

variable {E S : SSet.{u}} [E.Quasicategory] [S.Quasicategory] {p : E ⟶ S}

/-- The universal property of a Cartesian morphism in the homotopy category: a morphism with the
same target factors through it as soon as its image does. The factorization lies over the given one.
It is not unique in general. -/
theorem IsCartesianHom.exists_factor {a b c : E _⦋0⦌}
    {φ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (hφ : IsCartesianHom p φ)
    (ρ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (j : HomotopyCategory.mk (p.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (p.app (op ⦋0⦌) b))
    (h : (mapHomotopyCategory p).map ρ = j ≫ (mapHomotopyCategory p).map φ) :
    ∃ ψ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b,
      ψ ≫ φ = ρ ∧ (mapHomotopyCategory p).map ψ = j := by
  obtain ⟨F, rfl, hF⟩ := hφ
  obtain ⟨Q, rfl⟩ := exists_homMk_eq ρ
  obtain ⟨J, rfl⟩ := exists_homMk_eq j
  obtain ⟨s⟩ := compStruct_of_homMk_comp_eq (e := J) (f := F.map p) (g := Q.map p) h.symm
  obtain ⟨σ, h₀, h₁, hσ⟩ := hF.exists_triangle (SSet.yonedaEquiv.symm Q.edge)
    (by rw [Q.δ_zero_yonedaEquiv_symm, F.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm s.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁, SSet.yonedaEquiv_symm_comp]; rfl)
  let t := SSet.yonedaEquiv σ
  have h₀' : E.δ (0 : Fin 3) t = F.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  have h₁' : E.δ (1 : Fin 3) t = Q.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let P : Edge a b := Edge.mk (E.δ (2 : Fin 3) t)
    ((E.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) t).trans ((congrArg _ h₁').trans Q.src_eq))
    ((E.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).trans ((congrArg _ h₀').trans F.src_eq))
  refine ⟨homMk P, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t rfl h₀' h₁'), ?_⟩
  refine congrArg homMk (Edge.ext ?_)
  change p.app (op ⦋1⦌) (E.δ (2 : Fin 3) t) = J.edge
  rw [← s.d₂, ← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hσ,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

end Factor

section Cocartesian

variable {C : SSet.{u}} [C.Quasicategory]

/-- A square is cocartesian for evaluation at the target exactly when its upper side is an
equivalence. -/
theorem isCocartesianEdge_arrowTarget_iff (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C) :
    IsCocartesianEdge (arrowEndpoint C 1) F ↔ IsEquivalenceEdge (F ≫ arrowEndpoint C 0) := by
  let : C.op.Quasicategory := quasicategory_op
  let k := lift (arrowEndpoint C 1) (arrowEndpoint C 0)
  have h := ((isBifibration_iff_bifibrationOp k).1
    (isBifibration_arrowEndpoint C)).isCartesianEdge_snd_iff
      (LeanFormalizations.Quasicategories.opEdgeMap F)
  have ht : bifibrationOp k ≫ snd C.op C.op = opFunctor.map (arrowEndpoint C 1) := by
    rw [bifibrationOp_snd]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_fst _ _)
  have hs : bifibrationOp k ≫ fst C.op C.op = opFunctor.map (arrowEndpoint C 0) := by
    rw [bifibrationOp_fst]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_snd _ _)
  have h' : IsCartesianEdge (bifibrationOp k ≫ snd C.op C.op)
        (LeanFormalizations.Quasicategories.opEdgeMap F) ↔
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (LeanFormalizations.Quasicategories.opEdgeMap F ≫ bifibrationOp k ≫ fst C.op C.op)))) := h
  rw [ht, hs, ← LeanFormalizations.Quasicategories.opEdgeMap_comp] at h'
  exact h'.trans isEquivalenceEdge_op_iff

/-- The dual of `IsCartesianEdge.exists_triangle`. -/
private theorem exists_triangle_of_isCocartesianEdge {X S : SSet.{u}} {p : X ⟶ S}
    {g : (Δ[1] : SSet.{u}) ⟶ X} (hg : IsCocartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ f) (c : (Δ[2] : SSet.{u}) ⟶ S)
    (hc₂ : stdSimplex.δ 2 ≫ c = g ≫ p) (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧ σ ≫ p = c := by
  let H := horn₂₀.isPushout.{u}
  let d := H.desc g f hfg
  have hd₂ : horn₂₀.ι₀₁ ≫ d = g := H.inl_desc _ _ _
  have hd₁ : horn₂₀.ι₀₂ ≫ d = f := H.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]⟩
  have hm : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ d = g := by
    rw [firstOuterHornInitialEdge_zero]
    exact hd₂
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p g).1 hg 0 sq hm).exists_lift
  have hl : (horn 2 (0 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hl]
    exact hd₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

/-- The universal property of a coCartesian edge in the homotopy category. -/
private theorem exists_factor_of_isCocartesianEdge {E S : SSet.{u}} [E.Quasicategory]
    [S.Quasicategory] {p : E ⟶ S} {a b c : E _⦋0⦌} {F : Edge a b}
    (hF : IsCocartesianEdge p (SSet.yonedaEquiv.symm F.edge))
    (ρ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (j : HomotopyCategory.mk (p.app (op ⦋0⦌) b) ⟶ HomotopyCategory.mk (p.app (op ⦋0⦌) c))
    (h : (mapHomotopyCategory p).map ρ = (mapHomotopyCategory p).map (homMk F) ≫ j) :
    ∃ ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c,
      homMk F ≫ ψ = ρ ∧ (mapHomotopyCategory p).map ψ = j := by
  obtain ⟨Q, rfl⟩ := exists_homMk_eq ρ
  obtain ⟨J, rfl⟩ := exists_homMk_eq j
  obtain ⟨s⟩ := compStruct_of_homMk_comp_eq (e := F.map p) (f := J) (g := Q.map p) h.symm
  obtain ⟨σ, h₂, h₁, hσ⟩ := exists_triangle_of_isCocartesianEdge hF (SSet.yonedaEquiv.symm Q.edge)
    (by rw [Q.δ_one_yonedaEquiv_symm, F.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm s.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁, SSet.yonedaEquiv_symm_comp]; rfl)
  let t := SSet.yonedaEquiv σ
  have h₂' : E.δ (2 : Fin 3) t = F.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have h₁' : E.δ (1 : Fin 3) t = Q.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let P : Edge b c := Edge.mk (E.δ (0 : Fin 3) t)
    ((E.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).symm.trans
      ((congrArg _ h₂').trans F.tgt_eq))
    ((E.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).symm.trans
      ((congrArg _ h₁').trans Q.tgt_eq))
  refine ⟨homMk P, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t h₂' rfl h₁'), ?_⟩
  refine congrArg homMk (Edge.ext ?_)
  change p.app (op ⦋1⦌) (E.δ (0 : Fin 3) t) = J.edge
  rw [← s.d₀, ← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hσ,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

end Cocartesian

private theorem exists_isIso_comp_of_edge_eq_right {X : SSet.{u}} {a a' b : X _⦋0⦌} {f : Edge a b}
    {g : Edge a' b} (h : f.edge = g.edge) :
    ∃ j : HomotopyCategory.mk a ⟶ HomotopyCategory.mk a', IsIso j ∧ homMk f = j ≫ homMk g := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans g.src_eq)
  obtain rfl : f = g := Edge.ext h
  exact ⟨𝟙 _, inferInstance, (Category.id_comp _).symm⟩

private theorem exists_isIso_comp_of_edge_eq_left {X : SSet.{u}} {a b b' : X _⦋0⦌} {f : Edge a b}
    {g : Edge a b'} (h : f.edge = g.edge) :
    ∃ j : HomotopyCategory.mk b ⟶ HomotopyCategory.mk b', IsIso j ∧ homMk f ≫ j = homMk g := by
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans g.tgt_eq)
  obtain rfl : f = g := Edge.ext h
  exact ⟨𝟙 _, inferInstance, Category.comp_id _⟩

section Arrows

attribute [local instance] arrowTarget_innerFibration

variable {C : SSet.{u}} [C.Quasicategory] {L R : Set ((Δ[1] : SSet.{u}) ⟶ C)}

set_option quotPrecheck false in
local notation "Arr" => ((ihom (Δ[1] : SSet)).obj C)

omit [C.Quasicategory] in
private theorem evaluatedEdge_yoneda (v : Arr _⦋0⦌) :
    SSet.yonedaEquiv.symm (evaluatedEdge v).edge = edgeOfArrowVertex v := by
  rw [evaluatedEdge_edge_eq, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  rfl

/-- An arrow belongs to the left class exactly when its class in the homotopy category does. -/
theorem homMem_left_arrowClass_iff (F : IsFactorizationSystem L R) (v : Arr _⦋0⦌) :
    HomMem L (arrowClass v) ↔ edgeOfArrowVertex v ∈ L := by
  rw [homMem_left_iff F, evaluatedEdge_yoneda]

/-- An arrow belongs to the right class exactly when its class in the homotopy category does. -/
theorem homMem_right_arrowClass_iff (F : IsFactorizationSystem L R) (v : Arr _⦋0⦌) :
    HomMem R (arrowClass v) ↔ edgeOfArrowVertex v ∈ R := by
  rw [homMem_right_iff F, evaluatedEdge_yoneda]

omit [C.Quasicategory] in
private theorem arrowVertexEquiv_δ_rev (F : (Δ[1] : SSet.{u}) ⟶ Arr) (i : Fin 2) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F)) =
      swapFamily F ≫ arrowEndpoint C i := by
  have h := swapFamily_evaluation F (stdSimplex.obj₀Equiv.symm i)
  have h' : SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg _ ?_
    fin_cases i <;> decide
  rw [h']
  exact h.symm

/-- A pullback-stable class contains the upper side of a pullback square if it contains the lower
one. -/
theorem comp_arrowEndpoint_zero_mem {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) {F : (Δ[1] : SSet.{u}) ⟶ Arr}
    (hF : IsCartesianEdge (arrowEndpoint C 1) F) (h : F ≫ arrowEndpoint C 1 ∈ S) :
    F ≫ arrowEndpoint C 0 ∈ S := by
  have hsq : IsCartesianEdge (arrowEndpoint C 1) (swapFamily F) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, swapFamily, uncurry_curry,
      isPullbackSquare_swap, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact hF
  have := hS (swapFamily F) ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hsq)
  have hv (i : Fin 2) := arrowVertexEquiv_δ_rev (swapFamily F) i
  rw [swapFamily_swapFamily] at hv
  exact (hv 0) ▸ this ((hv 1).symm ▸ h)

/-- The right class of a factorization system is stable under pullback. -/
theorem isPullbackStableArrowClass_right (F : IsFactorizationSystem L R) :
    IsPullbackStableArrowClass R := by
  intro G hG h
  have e (i : Fin 2) : SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ G) =
      G.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg _ ?_
    fin_cases i <;> decide
  rw [F.right_eq_rightOrthogonal] at h ⊢
  have e₁ : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ G) = _ := e 1
  have e₀ : SSet.yonedaEquiv (stdSimplex.δ 1 ≫ G) = _ := e 0
  rw [e₁] at h
  rw [e₀]
  exact mem_rightOrthogonal_of_isPullback (S := L) hG h

omit [C.Quasicategory] in
private theorem arrow_mem_of_isCartesianEdge [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) {v w : Arr _⦋0⦌} {Q : Edge v w}
    (hQ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm Q.edge))
    (h : edgeOfArrowVertex w ∈ S) : edgeOfArrowVertex v ∈ S := by
  have := hS _ ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hQ)
  rw [Q.δ_zero_yonedaEquiv_symm, Q.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at this
  exact this h

private theorem mem_edgeSource_of_isCartesianEdge {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) {F : (Δ[1] : SSet.{u}) ⟶ Arr}
    (hF : IsCartesianEdge (arrowEndpoint C 1) F) (h : edgeOfArrowVertex (edgeTarget F) ∈ S) :
    edgeOfArrowVertex (edgeSource F) ∈ S := by
  have := hS F ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hF)
  rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  exact this h

/-- Base changes of arrows in a pullback-stable left class belong to it. -/
theorem homMem_left_arrowClass_of_isCartesianHom (F : IsFactorizationSystem L R)
    (hL : IsPullbackStableArrowClass L) {v w : Arr _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) (h : HomMem L (arrowClass w)) :
    HomMem L (arrowClass v) := by
  obtain ⟨Q, rfl, hQ⟩ := hφ
  rw [homMem_left_arrowClass_iff F] at h ⊢
  exact arrow_mem_of_isCartesianEdge hL hQ h

/-- Base changes of arrows in the right class belong to it. -/
theorem homMem_right_arrowClass_of_isCartesianHom (F : IsFactorizationSystem L R)
    {v w : Arr _⦋0⦌} {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) (h : HomMem R (arrowClass w)) :
    HomMem R (arrowClass v) := by
  obtain ⟨Q, rfl, hQ⟩ := hφ
  rw [homMem_right_arrowClass_iff F] at h ⊢
  exact arrow_mem_of_isCartesianEdge (isPullbackStableArrowClass_right F) hQ h

/-- The upper side of a pullback square belongs to a pullback-stable left class if the lower side
does. -/
theorem homMem_left_sourceMap (F : IsFactorizationSystem L R)
    (hL : IsPullbackStableArrowClass L) {v w : Arr _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) (h : HomMem L (targetMap φ)) :
    HomMem L (sourceMap φ) := by
  obtain ⟨Q, rfl, hQ⟩ := hφ
  have h₁ := (homMem_left_iff F (Q.map (arrowEndpoint C 1))).1 h
  refine (homMem_left_iff F (Q.map (arrowEndpoint C 0))).2 ?_
  have e₁ := SSet.yonedaEquiv_symm_comp Q.edge (arrowEndpoint C 1)
  have e₀ := SSet.yonedaEquiv_symm_comp Q.edge (arrowEndpoint C 0)
  have h₂ := comp_arrowEndpoint_zero_mem hL hQ (by rw [e₁]; exact h₁)
  rw [e₀] at h₂
  exact h₂

/-- An arrow which is a base change of an isomorphism is an isomorphism. -/
theorem isIso_arrowClass_of_isCartesianHom {v w : Arr _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) (h : IsIso (homMk (evaluatedEdge w))) :
    IsIso (homMk (evaluatedEdge v)) := by
  obtain ⟨Q, rfl, hQ⟩ := hφ
  replace h := (isEquivalenceEdge_edge_iff (evaluatedEdge w)).2 h
  refine (isEquivalenceEdge_edge_iff (evaluatedEdge v)).1 ?_
  rw [evaluatedEdge_yoneda] at h ⊢
  have := isEquivalenceEdge_source_of_isCartesianEdge hQ
  rw [Q.δ_zero_yonedaEquiv_symm, Q.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at this
  exact this h

/-- Every arrow has a pullback along every map into its target. -/
theorem exists_isCartesianHom (hC : IsCartesianFibration (arrowEndpoint C 1)) (w : Arr _⦋0⦌)
    {b : C _⦋0⦌} (y : HomotopyCategory.mk b ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app _ w)) :
    ∃ (v : Arr _⦋0⦌) (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
      (j : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk b),
      IsIso j ∧ IsCartesianHom (arrowEndpoint C 1) φ ∧ targetMap φ = j ≫ y := by
  obtain ⟨Y, rfl⟩ := exists_homMk_eq y
  obtain ⟨F, h₀, h₁, hF⟩ := hC.2 (SSet.yonedaEquiv.symm Y.edge) (SSet.yonedaEquiv.symm w) (by
    rw [Y.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp])
  have hw : SimplicialObject.δ Arr (0 : Fin 2) (SSet.yonedaEquiv F) = w := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  let Q : Edge (SimplicialObject.δ Arr (1 : Fin 2) (SSet.yonedaEquiv F)) w :=
    Edge.mk (SSet.yonedaEquiv F) rfl hw
  obtain ⟨j, hj, hQ⟩ := exists_isIso_comp_of_edge_eq_right (f := Q.map (arrowEndpoint C 1)) (g := Y)
    (by
      change (arrowEndpoint C 1).app (op ⦋1⦌) (SSet.yonedaEquiv F) = _
      rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply])
  exact ⟨_, homMk Q, j, hj, ⟨Q, rfl, by rwa [show SSet.yonedaEquiv.symm Q.edge = F from
    Equiv.symm_apply_apply _ _]⟩, hQ⟩

/-- The data of a coCartesian morphism of arrows with a given source. -/
private theorem exists_isCocartesianEdge (v : Arr _⦋0⦌) {c : C _⦋0⦌}
    (y : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk c) :
    ∃ (m : Arr _⦋0⦌) (N : Edge v m)
      (j : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) m) ⟶ HomotopyCategory.mk c),
      IsIso j ∧ IsCocartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm N.edge) ∧
        IsIso (sourceMap (homMk N)) ∧ targetMap (homMk N) ≫ j = y := by
  obtain ⟨Y, rfl⟩ := exists_homMk_eq y
  obtain ⟨F, h₀, h₁, hF⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    (isCocartesianFibration_arrowEndpoint_one C)).2 (SSet.yonedaEquiv.symm Y.edge)
      (SSet.yonedaEquiv.symm v) (by rw [Y.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp])
  have hv : SimplicialObject.δ Arr (1 : Fin 2) (SSet.yonedaEquiv F) = v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  let N : Edge v (SimplicialObject.δ Arr (0 : Fin 2) (SSet.yonedaEquiv F)) :=
    Edge.mk (SSet.yonedaEquiv F) hv rfl
  have hN : SSet.yonedaEquiv.symm N.edge = F := Equiv.symm_apply_apply _ _
  obtain ⟨j, hj, hQ⟩ := exists_isIso_comp_of_edge_eq_left (f := N.map (arrowEndpoint C 1)) (g := Y)
    (by
      change (arrowEndpoint C 1).app (op ⦋1⦌) (SSet.yonedaEquiv F) = _
      rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply])
  refine ⟨_, N, j, hj, by rwa [hN], ?_, hQ⟩
  have h := (isCocartesianEdge_arrowTarget_iff F).1 hF
  rw [← hN, SSet.yonedaEquiv_symm_comp] at h
  exact (isEquivalenceEdge_edge_iff (N.map (arrowEndpoint C 0))).1 h

/-- A `2`-simplex whose last edge is an equivalence gives an isomorphism in the homotopy
category. -/
private theorem exists_isIso_of_triangle {X : SSet.{u}} [X.Quasicategory] {a b c : X _⦋0⦌}
    {E : Edge a b} {G : Edge a c} {σ : (Δ[2] : SSet.{u}) ⟶ X}
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm E.edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm G.edge)
    (h₀ : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    ∃ ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c, IsIso ψ ∧ homMk E ≫ ψ = homMk G := by
  let t := SSet.yonedaEquiv σ
  have h₂' : X.δ (2 : Fin 3) t = E.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have h₁' : X.δ (1 : Fin 3) t = G.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let P : Edge b c := Edge.mk (X.δ (0 : Fin 3) t)
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).symm.trans
      ((congrArg _ h₂').trans E.tgt_eq))
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).symm.trans
      ((congrArg _ h₁').trans G.tgt_eq))
  refine ⟨homMk P, isIso_homMk_of_edge_eq _ _ ?_ h₀,
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t h₂' rfl h₁')⟩
  exact stdSimplex.yonedaEquiv_δ_comp _ _

private theorem edgeTarget_yonedaEquiv_symm {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    edgeTarget (SSet.yonedaEquiv.symm e.edge) = b := by
  have h := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
  rwa [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

private theorem edgeSource_yonedaEquiv_symm {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    edgeSource (SSet.yonedaEquiv.symm e.edge) = a := by
  have h := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
  rwa [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

/-- **Uniqueness of factorizations.** Let `φ` and `φ'` be morphisms from the arrow `v` to arrows `w`
and `w'` of the right class, whose upper sides belong to the left class. If their lower sides agree
up to an isomorphism `k` between the targets of `w` and `w'`, then `φ` and `φ'` agree up to an
isomorphism of arrows. This follows from
[HTT Lemma 5.2.8.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=392). -/
theorem exists_isIso_comp_eq (F : IsFactorizationSystem L R) {v w w' : Arr _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    {φ' : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w'}
    (hw : HomMem R (arrowClass w)) (hw' : HomMem R (arrowClass w'))
    (hφ : HomMem L (sourceMap φ)) (hφ' : HomMem L (sourceMap φ'))
    (k : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) w) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) w'))
    [IsIso k] (h : targetMap φ ≫ k = targetMap φ') :
    ∃ ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk w', IsIso ψ ∧ φ ≫ ψ = φ' := by
  obtain ⟨m, N, j, hj, hN, hNs, hNt⟩ := exists_isCocartesianEdge v (targetMap φ)
  obtain ⟨ε, hε, hεt⟩ := exists_factor_of_isCocartesianEdge hN φ j hNt.symm
  obtain ⟨ε', hε', hεt'⟩ := exists_factor_of_isCocartesianEdge hN φ' (j ≫ k)
    ((h.symm.trans (congrArg (· ≫ k) hNt.symm)).trans (Category.assoc _ _ _))
  have key {z : Arr _⦋0⦌} (hz : HomMem R (arrowClass z))
      {χ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk z} (hχ : HomMem L (sourceMap χ))
      {η : HomotopyCategory.mk m ⟶ HomotopyCategory.mk z} (hη : homMk N ≫ η = χ)
      (hηt : IsIso (targetMap η)) {G : Edge m z} (hG : homMk G = η) :
      IsRightClassArrowSquare L R (SSet.yonedaEquiv.symm G.edge) := by
    subst hG hη
    have hs : HomMem L (sourceMap (homMk G)) := by
      refine ((homMem_left_of_isIso F (sourceMap (homMk N))).left_iff F _).2 ?_
      have hcomp : sourceMap (homMk N ≫ homMk G) = sourceMap (homMk N) ≫ sourceMap (homMk G) :=
        Functor.map_comp _ _ _
      rwa [← hcomp]
    refine ⟨?_, ?_, ?_⟩
    · rw [edgeTarget_yonedaEquiv_symm]
      exact (homMem_right_arrowClass_iff F z).1 hz
    · rw [SSet.yonedaEquiv_symm_comp]
      exact (homMem_left_iff F (G.map (arrowEndpoint C 0))).1 hs
    · rw [SSet.yonedaEquiv_symm_comp]
      exact (isEquivalenceEdge_edge_iff (G.map (arrowEndpoint C 1))).2 hηt
  obtain ⟨G, hG⟩ := exists_homMk_eq ε
  obtain ⟨G', hG'⟩ := exists_homMk_eq ε'
  have h₁ := key hw hφ hε (by rw [targetMap, hεt]; exact hj) hG
  have h₂ := key hw' hφ' hε' (by rw [targetMap, hεt']; infer_instance) hG'
  obtain ⟨σ, hσ₂, hσ₁, hσ₀⟩ := exists_triangle_of_isLocalizationMorphism _
    ((F.rightClassLocalization.2 _).2 h₁) ((F.rightClassLocalization.2 _).2 h₂) (by
      rw [edgeSource_yonedaEquiv_symm, edgeSource_yonedaEquiv_symm])
  obtain ⟨ψ, hψ, hψ'⟩ := exists_isIso_of_triangle hσ₂ hσ₁ hσ₀
  exact ⟨ψ, hψ, by rw [← hε, ← hε', ← hG, ← hG', Category.assoc, hψ']⟩

/-! ### Transposed squares -/

omit [C.Quasicategory] in
/-- The lower side of a composite of squares. -/
theorem targetMap_comp {v w z : Arr _⦋0⦌} (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk z) :
    targetMap (φ ≫ ψ) = targetMap φ ≫ targetMap ψ :=
  Functor.map_comp _ _ _

omit [C.Quasicategory] in
/-- The upper side of a composite of squares. -/
theorem sourceMap_comp {v w z : Arr _⦋0⦌} (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk z) :
    sourceMap (φ ≫ ψ) = sourceMap φ ≫ sourceMap ψ :=
  Functor.map_comp _ _ _

private theorem exists_edge_of_triangle {X : SSet.{u}} {a b c : X _⦋0⦌}
    {e : Edge a b} {f : Edge b c} {σ : (Δ[2] : SSet.{u}) ⟶ X}
    (h₂ : SSet.yonedaEquiv.symm e.edge = stdSimplex.δ (2 : Fin 3) ≫ σ)
    (h₀ : SSet.yonedaEquiv.symm f.edge = stdSimplex.δ (0 : Fin 3) ≫ σ) :
    ∃ G : Edge a c, G.edge = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ) ∧
      homMk e ≫ homMk f = homMk G := by
  let t := SSet.yonedaEquiv σ
  have h₂' : X.δ (2 : Fin 3) t = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₂, Equiv.apply_symm_apply]
  have h₀' : X.δ (0 : Fin 3) t = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← h₀, Equiv.apply_symm_apply]
  let G : Edge a c := Edge.mk (X.δ (1 : Fin 3) t)
    ((X.δ_comp_δ_apply (show (1 : Fin 2) ≤ 1 by decide) t).symm.trans
      ((congrArg _ h₂').trans e.src_eq))
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).trans
      ((congrArg _ h₀').trans f.tgt_eq))
  exact ⟨G, (stdSimplex.yonedaEquiv_δ_comp _ _).symm,
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t h₂' h₀' rfl)⟩


omit [C.Quasicategory] in
private theorem edgeSource_swapFamily (F : (Δ[1] : SSet.{u}) ⟶ Arr) :
    edgeSource (swapFamily F) = arrowVertex (F ≫ arrowEndpoint C 0) := by
  have h := swapFamily_evaluation (swapFamily F) (stdSimplex.obj₀Equiv.symm 0)
  rw [swapFamily_swapFamily] at h
  exact (arrowVertex_edgeOfArrowVertex _).symm.trans (congrArg arrowVertex h.symm)

omit [C.Quasicategory] in
private theorem edgeTarget_swapFamily (F : (Δ[1] : SSet.{u}) ⟶ Arr) :
    edgeTarget (swapFamily F) = arrowVertex (F ≫ arrowEndpoint C 1) := by
  have h := swapFamily_evaluation (swapFamily F) (stdSimplex.obj₀Equiv.symm 1)
  rw [swapFamily_swapFamily] at h
  exact (arrowVertex_edgeOfArrowVertex _).symm.trans (congrArg arrowVertex h.symm)

/-- A square, read as a morphism between its two other sides. -/
private def swapEdge (F : (Δ[1] : SSet.{u}) ⟶ Arr) :
    Edge (arrowVertex (F ≫ arrowEndpoint C 0)) (arrowVertex (F ≫ arrowEndpoint C 1)) :=
  Edge.mk (SSet.yonedaEquiv (swapFamily F))
    ((edgeSource_eq_d1 _).symm.trans (edgeSource_swapFamily F))
    ((edgeTarget_eq_d0 _).symm.trans (edgeTarget_swapFamily F))

private theorem isCartesianHom_swapEdge {F : (Δ[1] : SSet.{u}) ⟶ Arr}
    (hF : IsCartesianEdge (arrowEndpoint C 1) F) :
    IsCartesianHom (arrowEndpoint C 1) (homMk (swapEdge F)) := by
  refine ⟨_, rfl, ?_⟩
  rw [show SSet.yonedaEquiv.symm (swapEdge F).edge = swapFamily F from
    Equiv.symm_apply_apply _ _, isCartesianEdge_arrowTarget_iff_isPullbackSquare, swapFamily,
    uncurry_curry, isPullbackSquare_swap, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  exact hF

omit [C.Quasicategory] in
private theorem swapEdge_map_edge (F : (Δ[1] : SSet.{u}) ⟶ Arr) (i : Fin 2) :
    ((swapEdge F).map (arrowEndpoint C i)).edge = SSet.yonedaEquiv
      (edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
  change (arrowEndpoint C i).app (op ⦋1⦌) (SSet.yonedaEquiv (swapFamily F)) = _
  rw [← SSet.yonedaEquiv_comp]
  exact congrArg _ (swapFamily_evaluation F (stdSimplex.obj₀Equiv.symm i))

/-- Let `s ∘ t` be a factorization of an arrow `c` with `t` in the left class and `s` in the right
class. If a base change of `c` belongs to the right class, then the corresponding base change of `t`
is an equivalence. Here `P`, `Q` and `T` are the three pullback squares which define the base
changes of `c`, `s` and `t`. -/
theorem isEquivalenceEdge_of_baseChange_mem_right (F : IsFactorizationSystem L R)
    (hL : IsPullbackStableArrowClass L) {P Q T : (Δ[1] : SSet.{u}) ⟶ Arr}
    (hP : IsCartesianEdge (arrowEndpoint C 1) P) (hQ : IsCartesianEdge (arrowEndpoint C 1) Q)
    (hT : IsCartesianEdge (arrowEndpoint C 1) T)
    (hQP : Q ≫ arrowEndpoint C 1 = P ≫ arrowEndpoint C 1)
    (hTQ : T ≫ arrowEndpoint C 1 = Q ≫ arrowEndpoint C 0) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h₂ : stdSimplex.δ 2 ≫ σ = edgeOfArrowVertex (edgeTarget T))
    (h₀ : stdSimplex.δ 0 ≫ σ = edgeOfArrowVertex (edgeTarget Q))
    (h₁ : stdSimplex.δ 1 ≫ σ = edgeOfArrowVertex (edgeTarget P))
    (hTL : edgeOfArrowVertex (edgeTarget T) ∈ L) (hQR : edgeOfArrowVertex (edgeTarget Q) ∈ R)
    (hPR : edgeOfArrowVertex (edgeSource P) ∈ R) :
    IsEquivalenceEdge (edgeOfArrowVertex (edgeSource T)) := by
  have hTL₀ : edgeOfArrowVertex (edgeSource T) ∈ L :=
    mem_edgeSource_of_isCartesianEdge hL hT hTL
  have hQR₀ : edgeOfArrowVertex (edgeSource Q) ∈ R :=
    mem_edgeSource_of_isCartesianEdge (isPullbackStableArrowClass_right F) hQ hQR
  obtain ⟨p, hp, hpC⟩ : ∃ p : Edge (arrowVertex (P ≫ arrowEndpoint C 0))
      (arrowVertex (Q ≫ arrowEndpoint C 1)), p.edge = SSet.yonedaEquiv (swapFamily P) ∧
        IsCartesianHom (arrowEndpoint C 1) (homMk p) := by
    rw [hQP]
    exact ⟨swapEdge P, rfl, isCartesianHom_swapEdge hP⟩
  obtain ⟨t, ht, htC⟩ : ∃ t : Edge (arrowVertex (T ≫ arrowEndpoint C 0))
      (arrowVertex (Q ≫ arrowEndpoint C 0)), t.edge = SSet.yonedaEquiv (swapFamily T) ∧
        IsCartesianHom (arrowEndpoint C 1) (homMk t) := by
    rw [← hTQ]
    exact ⟨swapEdge T, rfl, isCartesianHom_swapEdge hT⟩
  let q := swapEdge Q
  have hqC : IsCartesianHom (arrowEndpoint C 1) (homMk q) := isCartesianHom_swapEdge hQ
  have he {a b : Arr _⦋0⦌} (e : Edge a b) (K : (Δ[1] : SSet.{u}) ⟶ Arr)
      (h : e.edge = SSet.yonedaEquiv (swapFamily K)) (i : Fin 2) :
      SSet.yonedaEquiv.symm (e.map (arrowEndpoint C i)).edge =
        edgeOfArrowVertex (K.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    rw [Equiv.symm_apply_eq, ← swapEdge_map_edge]
    exact congrArg ((arrowEndpoint C i).app (op ⦋1⦌)) h
  obtain ⟨G, hG, hG'⟩ := exists_edge_of_triangle (σ := σ)
    (e := t.map (arrowEndpoint C 1)) (f := q.map (arrowEndpoint C 1))
    (by rw [he t T ht 1]; exact h₂.symm) (by rw [he q Q rfl 1]; exact h₀.symm)
  obtain ⟨j, hj, hj'⟩ := exists_isIso_comp_of_edge_eq_right (f := G)
    (g := p.map (arrowEndpoint C 1)) (by
      rw [hG, h₁]
      exact (SSet.yonedaEquiv.symm_apply_eq.1 (he p P hp 1)).symm)
  obtain ⟨ψ, hψ, hψt⟩ := IsCartesianHom.exists_factor hpC (homMk t ≫ homMk q) j
    ((targetMap_comp _ _).trans (hG'.trans hj'))
  have hψC : IsCartesianHom (arrowEndpoint C 1) ψ := by
    rw [← IsCartesianHom.comp_iff hpC, hψ, IsCartesianHom.comp_iff hqC]
    exact htC
  have hψi : IsIso ψ := hψC.isIso (hψt ▸ hj)
  have hψs : IsIso (sourceMap ψ) := inferInstanceAs (IsIso ((mapHomotopyCategory _).map ψ))
  have h₃ : HomMem R (sourceMap (homMk t) ≫ sourceMap (homMk q)) := by
    rw [← sourceMap_comp, ← hψ, sourceMap_comp, homMem_right_isIso_comp_iff F]
    refine (homMem_right_iff F (p.map (arrowEndpoint C 0))).2 ?_
    rw [he p P hp 0]
    exact hPR
  have h₄ : HomMem R (sourceMap (homMk q)) := by
    refine (homMem_right_iff F (q.map (arrowEndpoint C 0))).2 ?_
    rw [he q Q rfl 0]
    exact hQR₀
  have h₅ : HomMem R (sourceMap (homMk t)) := (h₄.right_iff F _).2 h₃
  have h₆ : HomMem L (sourceMap (homMk t)) := by
    refine (homMem_left_iff F (t.map (arrowEndpoint C 0))).2 ?_
    rw [he t T ht 0]
    exact hTL₀
  have h₇ := (isEquivalenceEdge_edge_iff (t.map (arrowEndpoint C 0))).2 (HomMem.isIso F h₆ h₅)
  rwa [he t T ht 0] at h₇

/-! ### Extensions of arrows of the right class -/

private theorem exists_isIso_square_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (G : Edge a' b')
    (F : Edge a b) (h : G.edge = F.edge) :
    ∃ (i : HomotopyCategory.mk a ⟶ HomotopyCategory.mk a')
      (j : HomotopyCategory.mk b ⟶ HomotopyCategory.mk b'),
      IsIso i ∧ IsIso j ∧ i ≫ homMk G = homMk F ≫ j := by
  obtain rfl : a = a' := F.src_eq.symm.trans ((congrArg _ h.symm).trans G.src_eq)
  obtain rfl : b = b' := F.tgt_eq.symm.trans ((congrArg _ h.symm).trans G.tgt_eq)
  obtain rfl : G = F := Edge.ext h
  exact ⟨𝟙 _, 𝟙 _, inferInstance, inferInstance, by rw [Category.id_comp, Category.comp_id]⟩

/-- Every morphism of the homotopy category is represented by an object of `Fun(Δ¹, C)`. -/
theorem exists_arrowClass_eq {a b : C _⦋0⦌} (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    ∃ (v : Arr _⦋0⦌)
      (i : HomotopyCategory.mk a ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) v))
      (j : HomotopyCategory.mk b ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v)),
      IsIso i ∧ IsIso j ∧ i ≫ arrowClass v = f ≫ j := by
  obtain ⟨F, rfl⟩ := exists_homMk_eq f
  let v : Arr _⦋0⦌ := arrowVertex (SSet.yonedaEquiv.symm F.edge)
  have hv : (evaluatedEdge v).edge = F.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [evaluatedEdge_yoneda, edgeOfArrowVertex_arrowVertex]
  exact ⟨v, exists_isIso_square_of_edge_eq _ _ hv⟩

/-- A morphism `y` *extends arrows of the class* `R` if every arrow of `R` over the source of `y`
(up to an isomorphism `j`) is a pullback along `y` of an arrow of `R` over the target of `y` (up to
an isomorphism `k`). -/
def ExtendsArrows (R : Set ((Δ[1] : SSet.{u}) ⟶ C)) {b c : C _⦋0⦌}
    (y : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) : Prop :=
  ∀ (v : Arr _⦋0⦌)
    (j : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk b),
    IsIso j → HomMem R (arrowClass v) →
    ∃ (w : Arr _⦋0⦌) (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
      (k : HomotopyCategory.mk c ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) w)),
      IsIso k ∧ HomMem R (arrowClass w) ∧ IsCartesianHom (arrowEndpoint C 1) φ ∧
        targetMap φ = j ≫ y ≫ k

/-- Isomorphisms extend arrows of every class. -/
theorem extendsArrows_of_isIso {b c : C _⦋0⦌}
    (y : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) [IsIso y] : ExtendsArrows R y := by
  intro v j hj hv
  refine ⟨v, 𝟙 _, inv (j ≫ y), inferInstance, hv, isCartesianHom_of_isIso inferInstance, ?_⟩
  rw [← Category.assoc, IsIso.hom_inv_id]
  exact CategoryTheory.Functor.map_id _ _

/-- Composites of morphisms which extend arrows of `R` do so too. -/
theorem ExtendsArrows.comp {b c d : C _⦋0⦌} {y : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c}
    {z : HomotopyCategory.mk c ⟶ HomotopyCategory.mk d} (hy : ExtendsArrows R y)
    (hz : ExtendsArrows R z) : ExtendsArrows R (y ≫ z) := by
  intro v j hj hv
  obtain ⟨w, φ, k, hk, hw, hφ, hφt⟩ := hy v j hj hv
  obtain ⟨w', φ', k', hk', hw', hφ', hφt'⟩ := hz w (inv k) inferInstance hw
  refine ⟨w', φ ≫ φ', k', hk', hw', (IsCartesianHom.comp_iff hφ').2 hφ, ?_⟩
  rw [targetMap_comp, hφt, hφt']
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- **Recognition of pullback squares.** Suppose that the left class of a factorization system is
stable under pullback. A square between two arrows of the right class whose horizontal sides belong
to the left class is a pullback square, provided that its lower side extends arrows of the right
class. -/
theorem isCartesianHom_of_extendsArrows (F : IsFactorizationSystem L R)
    (hL : IsPullbackStableArrowClass L) {v w : Arr _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hv : HomMem R (arrowClass v)) (hw : HomMem R (arrowClass w))
    (hs : HomMem L (sourceMap φ)) (ht : HomMem L (targetMap φ))
    (hext : ExtendsArrows R (targetMap φ)) : IsCartesianHom (arrowEndpoint C 1) φ := by
  obtain ⟨w', χ, k, hk, hw', hχ, hχt⟩ := hext v (𝟙 _) inferInstance hv
  rw [Category.id_comp] at hχt
  obtain ⟨ψ, hψ, hψ'⟩ := exists_isIso_comp_eq F hw hw' hs
    (homMem_left_sourceMap F hL hχ (by rwa [hχt, homMem_left_comp_isIso_iff F])) k hχt.symm
  rwa [← IsCartesianHom.comp_iff (isCartesianHom_of_isIso hψ), hψ']

/-! ### Monomorphisms -/

/-- A morphism of the homotopy category represented by a monomorphism of `C`. -/
def IsMonoHom {x y : C _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : Prop :=
  ∃ f : Edge x y, homMk f = φ ∧ IsMonomorphism f

private theorem isMonomorphism_iff_of_homMk_eq {x y : C _⦋0⦌} {f g : Edge x y}
    (h : homMk f = homMk g) (hf : IsMonomorphism f) : IsMonomorphism g := by
  refine (isTruncatedMorphism_iff_of_homMk_comp_eq (f := Edge.id x) (g := f) (h := g)
    (by rw [HomotopyCategory.homMk_id, Category.id_comp, h]) hf).1 ?_
  refine IsTruncatedMorphism.mono ?_ ((isTruncatedMorphism_neg_two_iff_isIso _).2 ?_)
  · decide
  · rw [HomotopyCategory.homMk_id]; infer_instance

private theorem isMonomorphism_congr_edge {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) : IsMonomorphism e ↔ IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- Isomorphisms are represented by monomorphisms. -/
theorem isMonoHom_of_isIso {x y : C _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    [IsIso φ] : IsMonoHom φ := by
  obtain ⟨f, rfl⟩ := exists_homMk_eq φ
  exact ⟨f, rfl, IsTruncatedMorphism.mono (by decide)
    ((isTruncatedMorphism_neg_two_iff_isIso _).2 inferInstance)⟩

/-- Composites of monomorphisms are monomorphisms. -/
theorem IsMonoHom.comp {x y z : C _⦋0⦌} {φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y}
    {ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (hφ : IsMonoHom φ) (hψ : IsMonoHom ψ) :
    IsMonoHom (φ ≫ ψ) := by
  obtain ⟨f, rfl, hf⟩ := hφ
  obtain ⟨g, rfl, hg⟩ := hψ
  obtain ⟨h, hh⟩ := exists_homMk_eq (homMk f ≫ homMk g)
  exact ⟨h, hh, (isTruncatedMorphism_iff_of_homMk_comp_eq hh.symm hg).1 hf⟩

private theorem isEquivalenceEdge_terminal_comp (g : (Δ[0] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (stdSimplex.isTerminalObj₀.from Δ[1] ≫ g) :=
  isEquivalenceEdge_comp_const _ g

omit [C.Quasicategory] in
private theorem minSquare_comp_arrowEndpoint_zero (f : (Δ[1] : SSet.{u}) ⟶ C) :
    minSquare f ≫ arrowEndpoint C 0 =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1 ≫ f := by
  rw [MonomorphismCriteria.curry_arrowEndpoint_eq, minSquare, uncurry_curry, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- A monomorphism of `C` is a monomorphism of the homotopy category. -/
theorem IsMonoHom.mono (hC : IsCartesianFibration (arrowEndpoint C 1)) {x y : C _⦋0⦌}
    {φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y} (hφ : IsMonoHom φ) : Mono φ := by
  obtain ⟨f, rfl, hf⟩ := hφ
  let M := minSquare (SSet.yonedaEquiv.symm f.edge)
  have hM : IsCartesianEdge (arrowEndpoint C 1) M :=
    (isMonomorphism_iff_isCartesianEdge_minSquare hC f).1 hf
  let Q : Edge (SimplicialObject.δ Arr (1 : Fin 2) (SSet.yonedaEquiv M))
      (SimplicialObject.δ Arr (0 : Fin 2) (SSet.yonedaEquiv M)) :=
    Edge.mk (SSet.yonedaEquiv M) rfl rfl
  have hQ : SSet.yonedaEquiv.symm Q.edge = M := Equiv.symm_apply_apply _ _
  have hQC : IsCartesianHom (arrowEndpoint C 1) (homMk Q) := ⟨Q, rfl, by rwa [hQ]⟩
  have hd : IsIso (arrowClass (SimplicialObject.δ Arr (1 : Fin 2) (SSet.yonedaEquiv M))) := by
    refine (isEquivalenceEdge_edge_iff (evaluatedEdge _)).1 ?_
    rw [evaluatedEdge_yoneda, ← stdSimplex.yonedaEquiv_δ_comp]
    change IsEquivalenceEdge (arrowVertexEquiv C _)
    rw [arrowVertexEquiv_δ_one_minSquare]
    exact isEquivalenceEdge_terminal_comp _
  have hs : IsIso (SliceClassification.sourceMap (homMk Q)) := by
    refine (isEquivalenceEdge_edge_iff (Q.map (arrowEndpoint C 0))).1 ?_
    have h₁ := SSet.yonedaEquiv_symm_comp Q.edge (arrowEndpoint C 0)
    rw [hQ, minSquare_comp_arrowEndpoint_zero] at h₁
    rw [show (Q.map (arrowEndpoint C 0)).edge = (arrowEndpoint C 0).app (op ⦋1⦌) Q.edge from rfl,
      ← h₁]
    exact isEquivalenceEdge_terminal_comp _
  obtain ⟨i, j, hi, hj, h⟩ := exists_isIso_square_of_edge_eq
    (evaluatedEdge (SimplicialObject.δ Arr (0 : Fin 2) (SSet.yonedaEquiv M))) f (by
      apply SSet.yonedaEquiv.symm.injective
      rw [evaluatedEdge_yoneda, ← stdSimplex.yonedaEquiv_δ_comp]
      exact arrowVertexEquiv_δ_zero_minSquare _)
  let s := SliceClassification.sourceMap (homMk Q)
  have key (t : C _⦋0⦌) (a b : HomotopyCategory.mk t ⟶ HomotopyCategory.mk x)
      (hab : a ≫ homMk f = b ≫ homMk f) : a = b := by
    obtain ⟨k, hk₁, hk₂⟩ := hQC.exists_hom (a ≫ i ≫ inv s ≫ arrowClass _) (b ≫ i) (by
      simp only [Category.assoc]
      rw [← sourceMap_comp_arrowClass, IsIso.inv_hom_id_assoc, h, ← Category.assoc, hab,
        Category.assoc])
    have hk : k = a ≫ i ≫ inv s := by
      rw [← cancel_mono (arrowClass _), hk₁]
      simp only [Category.assoc]
    rw [hk] at hk₂
    simp only [Category.assoc, s, IsIso.inv_hom_id, Category.comp_id] at hk₂
    exact (cancel_mono i).1 hk₂
  exact ⟨fun {t} a b hab ↦ key (HomotopyCategory.objEquiv t) a b hab⟩

/-- The upper side of a pullback square is a monomorphism if the lower side is. -/
theorem IsMonoHom.sourceMap {v w : Arr _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) (h : IsMonoHom (targetMap φ)) :
    IsMonoHom (sourceMap φ) := by
  obtain ⟨Q, rfl, hQ⟩ := hφ
  obtain ⟨f, hf, hf'⟩ := h
  have h₁ := isMonomorphism_iff_of_homMk_eq (g := Q.map (arrowEndpoint C 1)) hf hf'
  refine ⟨Q.map (arrowEndpoint C 0), rfl, ?_⟩
  have e (i : Fin 2) : SSet.yonedaEquiv (SSet.yonedaEquiv.symm Q.edge ≫ arrowEndpoint C i) =
      (Q.map (arrowEndpoint C i)).edge := by
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]; rfl
  exact (isMonomorphism_congr_edge (Edge.mk' _) (Q.map (arrowEndpoint C 0)) (e 0)).1
    (comp_arrowEndpoint_zero_mem (isPullbackStableArrowClass_monomorphismArrows C) hQ
      ((isMonomorphism_congr_edge (Edge.mk' _) (Q.map (arrowEndpoint C 1)) (e 1)).2 h₁))

/-- If `m` is a monomorphism and `m ∘ u` belongs to a pullback-stable left class, then so does
`u`. -/
theorem homMem_left_of_comp_isMonoHom (hC : IsCartesianFibration (arrowEndpoint C 1))
    (F : IsFactorizationSystem L R) (hL : IsPullbackStableArrowClass L) {x y z : C _⦋0⦌}
    {u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y}
    {m : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (hm : IsMonoHom m)
    (h : HomMem L (u ≫ m)) : HomMem L u := by
  obtain ⟨w, i, j, hi, hj, hw⟩ := exists_arrowClass_eq (u ≫ m)
  obtain ⟨v, φ, k, hk, hφ, hφt⟩ := exists_isCartesianHom hC w (m ≫ j)
  have hwL : HomMem L (arrowClass w) := by
    rwa [(homMem_left_of_isIso F i).left_iff F, hw, homMem_left_comp_isIso_iff F]
  have hv := homMem_left_arrowClass_of_isCartesianHom F hL hφ hwL
  have hs : IsMonoHom (SliceClassification.sourceMap φ) := by
    refine IsMonoHom.sourceMap hφ ?_
    rw [hφt]
    exact (isMonoHom_of_isIso k).comp (hm.comp (isMonoHom_of_isIso j))
  obtain ⟨t, ht₁, ht₂⟩ := hφ.exists_hom (u ≫ inv k) i (by
    rw [hφt, hw]; simp only [Category.assoc, IsIso.inv_hom_id_assoc])
  have := hs.mono hC
  have : IsSplitEpi (SliceClassification.sourceMap φ) :=
    ⟨⟨inv i ≫ t, by rw [Category.assoc, ht₂, IsIso.inv_hom_id]⟩⟩
  have := isIso_of_mono_of_isSplitEpi (SliceClassification.sourceMap φ)
  have : IsIso t := by
    have : IsIso (t ≫ SliceClassification.sourceMap φ) := by rw [ht₂]; exact hi
    exact IsIso.of_isIso_comp_right t (SliceClassification.sourceMap φ)
  rw [← homMem_left_comp_isIso_iff F u (inv k), ← ht₁]
  exact ((homMem_left_of_isIso F t).left_iff F _).1 hv

/-- **Monomorphisms of the left class extend arrows of the right class.** -/
theorem extendsArrows_of_isMonoHom (hC : IsCartesianFibration (arrowEndpoint C 1))
    (F : IsFactorizationSystem L R) (hL : IsPullbackStableArrowClass L) {b c : C _⦋0⦌}
    {m : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (hm : IsMonoHom m) :
    ExtendsArrows R m := by
  intro v j hj hv
  obtain ⟨z, l, r, hl, hr, hlr⟩ := exists_factorization F (arrowClass v ≫ j ≫ m)
  obtain ⟨w, i, k, hi, hk, hw⟩ := exists_arrowClass_eq r
  obtain ⟨φ, hφs, hφt⟩ := exists_arrowHom (v := v) (w := w) (l ≫ i) (j ≫ m ≫ k) (by
    rw [Category.assoc, hw, ← Category.assoc, hlr]; simp only [Category.assoc])
  have hwR : HomMem R (arrowClass w) := by
    rwa [← homMem_right_isIso_comp_iff F i, hw, ← (homMem_right_of_isIso F k).right_iff F]
  refine ⟨w, φ, k, hk, hwR, ?_, hφt⟩
  obtain ⟨p, χ, n, hn, hχ, hχt⟩ := exists_isCartesianHom hC w (m ≫ k)
  obtain ⟨ψ, hψ, hψt⟩ := IsCartesianHom.exists_factor hχ φ (j ≫ inv n) (by
    refine hφt.trans ?_
    change _ = (j ≫ inv n) ≫ targetMap χ
    rw [hχt]; simp only [Category.assoc, IsIso.inv_hom_id_assoc])
  replace hψt : targetMap ψ = j ≫ inv n := hψt
  have hψi : IsIso (targetMap ψ) := by rw [hψt]; infer_instance
  have h₁ : HomMem R (sourceMap ψ) := by
    rw [(homMem_right_arrowClass_of_isCartesianHom F hχ hwR).right_iff F, sourceMap_comp_arrowClass,
      ← (homMem_right_of_isIso F (targetMap ψ)).right_iff F]
    exact hv
  have h₂ : HomMem L (sourceMap ψ) := by
    refine homMem_left_of_comp_isMonoHom hC F hL (m := sourceMap χ) (IsMonoHom.sourceMap hχ ?_) ?_
    · rw [hχt]
      exact (isMonoHom_of_isIso n).comp (hm.comp (isMonoHom_of_isIso k))
    · rwa [← sourceMap_comp, hψ, hφs, homMem_left_comp_isIso_iff F]
  have : IsIso ψ := isIso_arrowHom ψ (HomMem.isIso F h₂ h₁) hψi
  rw [← hψ, IsCartesianHom.comp_iff hχ]
  exact isCartesianHom_of_isIso this

/-- **Right cancellation in the left class.** If `g` belongs to the pullback-stable left class and
extends arrows of the right class, and `g ∘ f` belongs to the left class, then so does `f`. -/
theorem homMem_left_of_comp_extendsArrows
    (F : IsFactorizationSystem L R) (hL : IsPullbackStableArrowClass L) {x y z : C _⦋0⦌}
    {f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y}
    {g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (hg : HomMem L g)
    (hext : ExtendsArrows R g) (h : HomMem L (f ≫ g)) : HomMem L f := by
  obtain ⟨t, l, r, hl, hr, rfl⟩ := exists_factorization F f
  obtain ⟨v, i, j, hi, hj, hv⟩ := exists_arrowClass_eq r
  have hvR : HomMem R (arrowClass v) := by
    rwa [← homMem_right_isIso_comp_iff F i, hv, ← (homMem_right_of_isIso F j).right_iff F]
  obtain ⟨w, φ, k, hk, hw, hφ, hφt⟩ := hext v (inv j) inferInstance hvR
  have h₁ : HomMem L (sourceMap φ) := homMem_left_sourceMap F hL hφ (by
    rw [hφt, ← (homMem_left_of_isIso F (inv j)).left_iff F, homMem_left_comp_isIso_iff F]
    exact hg)
  have h₂ : HomMem L (arrowClass w) := by
    rw [h₁.left_iff F, sourceMap_comp_arrowClass, hφt, (homMem_left_of_isIso F i).left_iff F,
      ← Category.assoc, hv, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
      homMem_left_comp_isIso_iff F, hl.left_iff F, ← Category.assoc]
    exact h
  have h₃ := isIso_arrowClass_of_isCartesianHom hφ (HomMem.isIso F h₂ hw)
  have : IsIso r := by
    have : IsIso (r ≫ j) := by rw [← hv]; infer_instance
    exact IsIso.of_isIso_comp_right r j
  exact (homMem_left_comp_isIso_iff F l r).2 hl

end Arrows

end EdgeClass

end

end HigherToposTheory
