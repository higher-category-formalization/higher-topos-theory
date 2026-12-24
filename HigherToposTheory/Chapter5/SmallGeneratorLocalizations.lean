module

public import HigherToposTheory.Chapter5.AccessibleCompactRanks
public import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

import all HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter1.RealizedKanComparison
import all HigherToposTheory.Chapter2.StrongFinality
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransport
import LeanFormalizations.Quasicategories.RightFibrationLocalizedTransport

/-!
# Accessibility of localizations from small generators

This module treats a localization given by an adjunction `L ⊣ G`; the endofunctor form of
HTT Proposition 5.5.4.2 is in `HigherToposTheory.Chapter5.AccessibleLocalizations`.

This module proves [HTT Proposition 5.5.4.2(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491)
and the accessibility implication `(iii) ⇒ (ii)` of
[HTT Proposition 5.5.4.2(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=492)
(April 9, 2017, printed pp. 473–476):

* `isLocal_invertedArrows_iff_isIso_unit` and `isLocal_invertedArrows_iff_mem_essImage`:
  for a localization `L ⊣ G` (`G` fully faithful), an object `z` is `invertedArrows L`-local
  exactly when the adjunction unit at `z` is an equivalence, equivalently when `z` lies in
  the essential image of `G`.
* `isLocal_colimitApex_of_isKappaCompactObject`: if every morphism in `S₀` has `κ`-compact
  domain and codomain, then `S₀`-local objects are stable under small `κ`-filtered colimits.
* `isSmallKappaContinuous_of_smallLocalGenerators` and
  `isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated`: if `X` is `κ₀`-accessible
  and admits small colimits, and `invertedArrows L` is determined by a small subset `S₀`
  (in particular, if `invertedArrows L` is strongly saturated of small generation), then
  there exists a regular cardinal `κ ≥ κ₀` at which `G`, `L`, and `L ≫ G` are all
  `κ`-continuous.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem homMk_ofEq {C : SSet.{u}} {x y x' y' : C _⦋0⦌} (e : C.Edge x y)
    (hx : x = x') (hy : y = y') :
    HomotopyCategory.homMk (e.ofEq hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
        HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx; subst hy; simp; rfl

private theorem const_app_zero {C : SSet.{u}} (x : C _⦋0⦌) :
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  simp

private theorem simplicialJoinStdIso_δ_zero :
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) ?_)
  congr 1; ext i; fin_cases i <;> rfl

private theorem simplicialJoinStdIso_δ_one :
    simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) ?_)
  congr 1; ext i; fin_cases i <;> rfl

private theorem stdSimplex_map_inl'_0_0 :
    (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.δ (1 : Fin 2) := by
  congr 1; ext i; fin_cases i; rfl

private theorem stdSimplex_map_inr'_0_0 :
    (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.δ (0 : Fin 2) := by
  congr 1; ext i; fin_cases i; rfl

private theorem stdSimplex_map_inl'_1_0 :
    (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ (2 : Fin 3) := by
  congr 1; ext i; fin_cases i <;> rfl

private theorem eqToIso_simplicialOvercategoryProjection {K X : SSet.{u}} {p q : K ⟶ X}
    (h : p = q) :
    (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection q =
      simplicialOvercategoryProjection p := by
  subst h; exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfArrowVertex_transposeFamily {I C : SSet.{v}}
    (F : (Δ[1] : SSet.{v}) ⟶ (ihom I).obj C) (x : I _⦋0⦌) :
    edgeOfArrowVertex ((transposeFamily F).app (op ⦋0⦌) x) = F ≫ evalAtVertex x C := by
  have hx : SSet.yonedaEquiv.symm ((transposeFamily F).app (op ⦋0⦌) x) =
      SSet.const x ≫ transposeFamily F := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  rw [edgeOfArrowVertex, hx, uncurry_natural_left]
  dsimp only [transposeFamily]
  rw [uncurry_curry, comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem isIso_toKanHomotopyCategory_map_of_trivialKanFibrations {A B : SSet.{u}}
    {m : A ⟶ B} (hm : trivialKanFibrations m) : IsIso (toKanHomotopyCategory.map m) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hm
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).1
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms m hm))

/-! ### Invariance of locality under isomorphism in the homotopy category -/

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_of_homotopyCategory_map {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsEquivalenceEdge f) : IsEquivalenceEdge (f ≫ F) := by
  let a := Edge.mk' (SSet.yonedaEquiv f)
  let b := Edge.mk' (SSet.yonedaEquiv (f ≫ F))
  have he : (a.map F).edge = b.edge := (SSet.yonedaEquiv_comp f F).symm
  let : IsIso (HomotopyCategory.homMk a) := hf
  apply isIso_homMk_of_edge_eq (a.map F) b he
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact (SSet.mapHomotopyCategory F).map_isIso (HomotopyCategory.homMk a)

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_representedEdge_of_isEquivalenceEdge {C : SSet.{u}}
    [C.Quasicategory] (z : C _⦋0⦌) {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsEquivalenceEdge f) :
    IsEquivalenceEdge (representedEdge z f) := by
  let : C.op.Quasicategory := quasicategory_op
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let e := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp f)
  have he : IsEquivalenceEdge e := by
    have ho : IsEquivalenceEdge (edgeOp f) := isEquivalenceEdge_op_iff.2 hf
    have hc := (edge_mem_equivalenceCore_iff_isIso_homMk _).2 ho
    have hu : (ULift.up (SSet.yonedaEquiv (edgeOp f)) : (L.obj C.op) _⦋1⦌) ∈
        (equivalenceCore (L.obj C.op)).obj (op ⦋1⦌) :=
      (mem_equivalenceCore_uliftFunctor_iff _).2 hc
    have heq : SSet.yonedaEquiv e = ULift.up (SSet.yonedaEquiv (edgeOp f)) := by
      with_unfolding_all rfl
    let eEdge := Edge.mk' (X := L.obj C.op) (ULift.up (SSet.yonedaEquiv (edgeOp f)))
    have h' : IsIso (HomotopyCategory.homMk eEdge) :=
      (edge_mem_equivalenceCore_iff_isIso_homMk eEdge).1 hu
    exact isIso_homMk_of_edge_eq eEdge (Edge.mk' (SSet.yonedaEquiv e)) heq.symm h'
  change IsEquivalenceEdge (e ≫ representedBy z)
  exact isEquivalenceEdge_of_homotopyCategory_map (representedBy z) he

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceEdge_representedEdge_of_iso {C : SSet.{u}} [C.Quasicategory]
    {z z' : C _⦋0⦌} (e : HomotopyCategory.mk z ≅ HomotopyCategory.mk z')
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsEquivalenceEdge (representedEdge z f) ↔ IsEquivalenceEdge (representedEdge z' f) := by
  let : C.op.Quasicategory := quasicategory_op
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  obtain ⟨(g : C.Edge z z'), hg⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let gMap : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm g.edge
  have hgIso : IsEquivalenceEdge gMap := by
    have heq : (Edge.mk' (SSet.yonedaEquiv gMap)).edge = g.edge := Equiv.apply_symm_apply _ _
    have : IsIso (HomotopyCategory.homMk g) := hg.symm ▸ e.isIso_hom
    exact isIso_homMk_of_edge_eq g _ heq.symm this
  let eOp : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C.op :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp f)
  let eG : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map gMap
  have heG : IsEquivalenceEdge eG := by
    have hc := (edge_mem_equivalenceCore_iff_isIso_homMk _).2 hgIso
    have hu : (ULift.up (SSet.yonedaEquiv gMap) : (L.obj C) _⦋1⦌) ∈
        (equivalenceCore (L.obj C)).obj (op ⦋1⦌) :=
      (mem_equivalenceCore_uliftFunctor_iff _).2 hc
    have heq : SSet.yonedaEquiv eG = ULift.up (SSet.yonedaEquiv gMap) := by
      with_unfolding_all rfl
    let gEdge := Edge.mk' (X := L.obj C) (ULift.up (SSet.yonedaEquiv gMap))
    exact isIso_homMk_of_edge_eq gEdge (Edge.mk' (SSet.yonedaEquiv eG)) heq.symm
      ((edge_mem_equivalenceCore_iff_isIso_homMk gEdge).1 hu)
  let Ψ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    transposeFamily (eOp ≫ covariantYonedaFamily C ≫ (pre eG).app spaces.{u})
  have hΨ_eval (x : C _⦋0⦌) (i : Fin 2)
      (hi : eG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = (ULift.up x : (L.obj C) _⦋0⦌)) :
      edgeOfArrowVertex (Ψ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = representedEdge x f := by
    rw [edgeOfArrowVertex_transposeFamily, Category.assoc, Category.assoc, Category.assoc,
      evalAtVertex_pre, hi]
    dsimp only [representedEdge, representedBy, eOp, covariantYonedaFamily]
    rw [Category.assoc (printedYonedaEmbedding C.op), evalAtVertex_pre]
    congr 3
  have hΨ_vert (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      IsEquivalenceEdge (Ψ ≫ evalAtVertex v spaces.{u}) := by
    have h1 : Ψ ≫ evalAtVertex v spaces.{u} =
        eG ≫ (functionSpaceVertexEquiv (L.obj C) spaces.{u}).symm
          ((eOp ≫ covariantYonedaFamily C).app (op ⦋0⦌) v) := by
      dsimp only [Ψ]
      rw [transposeFamily_apply]
      change (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm
        (((pre eG).app spaces.{u}).app (op ⦋0⦌) ((eOp ≫ covariantYonedaFamily C).app (op ⦋0⦌) v)) = _
      obtain ⟨h, hh⟩ := (functionSpaceVertexEquiv (L.obj C) spaces.{u}).surjective
        ((eOp ≫ covariantYonedaFamily C).app (op ⦋0⦌) v)
      rw [← hh, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [h1]
    exact isEquivalenceEdge_of_homotopyCategory_map _ heG
  -- In the square `uncurry Ψ : Δ[1] ⊗ Δ[1] ⟶ spaces.{u}`, the two vertical edges
  -- `Ψ ≫ evalAtVertex 0` and `Ψ ≫ evalAtVertex 1` are equivalences, so the two horizontal
  -- edges `representedEdge z f` and `representedEdge z' f` are equivalences together!
  let sq := uncurry Ψ
  have h0 : eG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = ULift.up z := by
    change ULift.up (gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = ULift.up z
    rw [← g.src_eq]
    have hsrc : gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = C.δ 1 g.edge := by
      have hv : gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ gMap) := by
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      rw [hv, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact congrArg ULift.up hsrc
  have h1 : eG.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = ULift.up z' := by
    change ULift.up (gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = ULift.up z'
    rw [← g.tgt_eq]
    have htgt : gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = C.δ 0 g.edge := by
      have hv : gMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ gMap) := by
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      rw [hv, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact congrArg ULift.up htgt
  -- Extract the two triangles of `Δ[1] ⊗ Δ[1]` (the diagonal splits the square into two 2-simplices).
  let s₀ : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 2 then 1 else 0,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
  let s₁ : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 2 then 1 else 0,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i.val = 0 then 0 else 1,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩))
  have hs₀_d₂ : stdSimplex.δ (2 : Fin 3) ≫ s₀ ≫ sq = representedEdge z f := by
    rw [← hΨ_eval z 0 h0, edgeOfArrowVertex, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
      uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hs₀_d₀ : stdSimplex.δ (0 : Fin 3) ≫ s₀ ≫ sq =
      Ψ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u} := by
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hs₁_d₂ : stdSimplex.δ (2 : Fin 3) ≫ s₁ ≫ sq =
      Ψ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u} := by
    rw [comp_evalAtVertex, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hs₁_d₀ : stdSimplex.δ (0 : Fin 3) ≫ s₁ ≫ sq = representedEdge z' f := by
    rw [← hΨ_eval z' 1 h1, edgeOfArrowVertex, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
      uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hdiag : stdSimplex.δ (1 : Fin 3) ≫ s₀ ≫ sq = stdSimplex.δ (1 : Fin 3) ≫ s₁ ≫ sq := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hSat := (LocalEquivalences.isLeast_isStronglySaturated_equivalences
    (fun {K} hK d ↦ exists_colimitDiagram_spaces (K := K) d)).1
  have ht₀ := hSat.twoOfThree (s₀ ≫ sq)
  have ht₁ := hSat.twoOfThree (s₁ ≫ sq)
  rw [hs₀_d₂, hs₀_d₀] at ht₀
  rw [hs₁_d₂, hs₁_d₀, ← hdiag] at ht₁
  exact ⟨fun hz ↦ ht₁.2.1 (hΨ_vert _) (ht₀.1 hz (hΨ_vert _)),
    fun hz' ↦ ht₀.2.2 (hΨ_vert _) (ht₁.1 (hΨ_vert _) hz')⟩

/-- Locality for a class of arrows is invariant under isomorphism in the homotopy category. -/
theorem isLocal_iff_of_iso {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {z z' : C _⦋0⦌}
    (e : HomotopyCategory.mk z ≅ HomotopyCategory.mk z') :
    IsLocal S z ↔ IsLocal S z' :=
  forall_congr' fun f ↦ imp_congr_right fun _ ↦ isEquivalenceEdge_representedEdge_of_iso e f

/-! ### HTT Proposition 5.5.4.2(1): S-local objects are the essential image of G -/

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_reverseEdgeTransport_of_trivialKanFibrations {E₁ E₂ S : SSet.{u}}
    {p₁ : E₁ ⟶ S} {p₂ : E₂ ⟶ S} (hp₁ : rightFibrations p₁) (hp₂ : rightFibrations p₂)
    (t : E₁ ⟶ E₂) (ht : trivialKanFibrations t) (htp : t ≫ p₂ = p₁)
    (f : (Δ[1] : SSet.{u}) ⟶ S) :
    IsIso (KanHomotopyCategory.reverseEdgeTransport p₁ hp₁ f) ↔
      IsIso (KanHomotopyCategory.reverseEdgeTransport p₂ hp₂ f) := by
  rw [← KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff,
    ← KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff]
  let m : pullback p₁ f ⟶ pullback p₂ f :=
    pullback.lift (pullback.fst p₁ f ≫ t) (pullback.snd p₁ f)
      (by rw [Category.assoc, htp, pullback.condition])
  let m₀ : pullback p₁ (stdSimplex.δ (0 : Fin 2) ≫ f) ⟶
      pullback p₂ (stdSimplex.δ (0 : Fin 2) ≫ f) :=
    pullback.lift (pullback.fst p₁ _ ≫ t) (pullback.snd p₁ _)
      (by rw [Category.assoc, htp, pullback.condition])
  have hm : trivialKanFibrations m := by
    have hpb : IsPullback (pullback.fst p₁ f) m t (pullback.fst p₂ f) := by
      refine IsPullback.of_bot ?_ (by simp [m]) (IsPullback.of_hasPullback p₂ f)
      simpa only [m, pullback.lift_snd, htp] using IsPullback.of_hasPullback p₁ f
    exact trivialKanFibrations.of_isPullback hpb ht
  have hm₀ : trivialKanFibrations m₀ := by
    have hpb : IsPullback (pullback.fst p₁ (stdSimplex.δ (0 : Fin 2) ≫ f)) m₀ t
        (pullback.fst p₂ (stdSimplex.δ (0 : Fin 2) ≫ f)) := by
      refine IsPullback.of_bot ?_ (by simp [m₀]) (IsPullback.of_hasPullback p₂ _)
      simpa only [m₀, pullback.lift_snd, htp] using IsPullback.of_hasPullback p₁ _
    exact trivialKanFibrations.of_isPullback hpb ht
  have hcomm : m₀ ≫ edgeVertexFiberInclusion p₂ f 0 = edgeVertexFiberInclusion p₁ f 0 ≫ m := by
    apply pullback.hom_ext <;> simp [m, m₀, Category.assoc]
  have hmap : toKanHomotopyCategory.map m₀ ≫
      toKanHomotopyCategory.map (edgeVertexFiberInclusion p₂ f 0) =
      toKanHomotopyCategory.map (edgeVertexFiberInclusion p₁ f 0) ≫
      toKanHomotopyCategory.map m := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  have hisoM : IsIso (toKanHomotopyCategory.map m) :=
    isIso_toKanHomotopyCategory_map_of_trivialKanFibrations hm
  have hisoM₀ : IsIso (toKanHomotopyCategory.map m₀) :=
    isIso_toKanHomotopyCategory_map_of_trivialKanFibrations hm₀
  have hloc (E : SSet.{u}) (p : E ⟶ S) (hp : rightFibrations p) :
      IsIso (KanHomotopyCategory.localizedEdgeVertexInclusion p hp f 0) ↔
        IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion p f 0)) := by
    rw [KanHomotopyCategory.localizedEdgeVertexInclusion_eq_map]
    let A := KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ f)
    let : A.obj.KanComplex := A.isKan
    have hunit : IsIso (KanHomotopyCategory.classOf (X := A)
        (Y := replacementClassObj (pullback p (stdSimplex.δ (0 : Fin 2) ≫ f)))
        (kanReplacementUnit.app (pullback p (stdSimplex.δ (0 : Fin 2) ≫ f)))) :=
      (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
        (hasSimplicialHomotopyInverse_kanReplacementUnit A.obj)
    exact @isIso_comp_left_iff _ _ _ _ _ _ _ hunit
  rw [hloc E₁ p₁ hp₁, hloc E₂ p₂ hp₂]
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map m₀), hmap, isIso_comp_right_iff]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_reverseEdgeTransport_pullback {E X Y : SSet.{u}}
    {p : E ⟶ Y} (hp : rightFibrations p) (L : X ⟶ Y) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (KanHomotopyCategory.reverseEdgeTransport (pullback.snd p L)
        (rightFibrations.pullback_snd p L hp) f) ↔
      IsIso (KanHomotopyCategory.reverseEdgeTransport p hp (f ≫ L)) := by
  rw [← KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff,
    ← KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff]
  have hloc {A B : SSet.{u}} (q : A ⟶ B) (hq : rightFibrations q) (g : (Δ[1] : SSet.{u}) ⟶ B) :
      IsIso (KanHomotopyCategory.localizedEdgeVertexInclusion q hq g 0) ↔
        IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion q g 0)) := by
    rw [KanHomotopyCategory.localizedEdgeVertexInclusion_eq_map]
    let V := KanHomotopyCategory.rightVertexFiber q hq (stdSimplex.δ (0 : Fin 2) ≫ g)
    let : V.obj.KanComplex := V.isKan
    have hunit : IsIso (KanHomotopyCategory.classOf (X := V)
        (Y := replacementClassObj (pullback q (stdSimplex.δ (0 : Fin 2) ≫ g)))
        (kanReplacementUnit.app (pullback q (stdSimplex.δ (0 : Fin 2) ≫ g)))) :=
      (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
        (hasSimplicialHomotopyInverse_kanReplacementUnit V.obj)
    exact @isIso_comp_left_iff _ _ _ _ _ _ _ hunit
  rw [hloc, hloc]
  let pb1 := (IsPullback.of_hasPullback (pullback.snd p L) f).paste_horiz
    (IsPullback.of_hasPullback p L)
  let pb0 : IsPullback
      (pullback.fst (pullback.snd p L) (stdSimplex.δ (0 : Fin 2) ≫ f) ≫ pullback.fst p L)
      (pullback.snd (pullback.snd p L) (stdSimplex.δ (0 : Fin 2) ≫ f))
      p (stdSimplex.δ (0 : Fin 2) ≫ f ≫ L) := by
    have h := (IsPullback.of_hasPullback (pullback.snd p L) (stdSimplex.δ (0 : Fin 2) ≫ f)).paste_horiz
      (IsPullback.of_hasPullback p L)
    rwa [Category.assoc] at h
  let e1 : pullback (pullback.snd p L) f ≅ pullback p (f ≫ L) := pb1.isoPullback
  let e0 : pullback (pullback.snd p L) (stdSimplex.δ (0 : Fin 2) ≫ f) ≅
      pullback p (stdSimplex.δ (0 : Fin 2) ≫ f ≫ L) := pb0.isoPullback
  have hcomm : edgeVertexFiberInclusion (pullback.snd p L) f 0 ≫ e1.hom =
      e0.hom ≫ edgeVertexFiberInclusion p (f ≫ L) 0 := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, edgeVertexFiberInclusion_fst]
      change (edgeVertexFiberInclusion (pullback.snd p L) f 0 ≫
          pb1.isoPullback.hom) ≫ pullback.fst p (f ≫ L) =
        pb0.isoPullback.hom ≫ pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ f ≫ L)
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst,
        ← Category.assoc, edgeVertexFiberInclusion_fst]
    · rw [Category.assoc, Category.assoc, edgeVertexFiberInclusion_snd]
      change (edgeVertexFiberInclusion (pullback.snd p L) f 0 ≫
          pb1.isoPullback.hom) ≫ pullback.snd p (f ≫ L) =
        (pb0.isoPullback.hom ≫ pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ f ≫ L)) ≫
          stdSimplex.δ (0 : Fin 2)
      rw [Category.assoc, IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd,
        edgeVertexFiberInclusion_snd]
  have hmap : toKanHomotopyCategory.map (edgeVertexFiberInclusion (pullback.snd p L) f 0) ≫
      toKanHomotopyCategory.map e1.hom =
      toKanHomotopyCategory.map e0.hom ≫
      toKanHomotopyCategory.map (edgeVertexFiberInclusion p (f ≫ L) 0) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map e1.hom), hmap, isIso_comp_left_iff]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a localization (or any adjunction `L ⊣ G`), every object in the image of the right
adjoint `G` is `invertedArrows L`-local. -/
theorem isLocal_invertedArrows_rightAdjoint {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G) (y : Y _⦋0⦌) :
    IsLocal (invertedArrows L) (G.app (op ⦋0⦌) y) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hAdj
  let py := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)
  have hpyRep : IsRepresentableRightFibration py := isRepresentableRightFibration_pointOvercategory y
  have hpbRep : IsRepresentableRightFibration (pullback.snd py L) :=
    (exists_rightAdjoint_iff_pullback_preservesRepresentability L).1 ⟨G, hAdj⟩
      (IsPullback.of_hasPullback py L) hpyRep
  obtain ⟨hp', e, heFinal⟩ := hpbRep
  let E := pullback py L
  let p' : E ⟶ X := pullback.snd py L
  let t : E ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y) := pullback.fst py L
  have : SSet.InnerFibration p' :=
    ⟨rightFibrations_le_innerFibrations _ ((isRightFibration_iff_rightFibrations p').1 hp')⟩
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration p'
  let x₀ : X _⦋0⦌ := p'.app (op ⦋0⦌) e
  -- Step 1: `x₀` is `invertedArrows L`-local via the zigzag of trivial Kan fibrations
  -- `X_{/x₀} ← E_{/e} → E = pullback py L`.
  have hx₀Local : IsLocal (invertedArrows L) x₀ := by
    rw [isLocal_iff_nativePrecomposition]
    intro f hf
    have hfEquiv : IsEquivalenceEdge (f ≫ L) := (isIso_homMk_iff_nonempty_invStruct _).2 hf
    have hyIso : IsIso (nativePrecomposition y (f ≫ L)) :=
      (isIso_nativePrecomposition_iff_representedEdge y (f ≫ L)).2
        (isEquivalenceEdge_representedEdge_of_isEquivalenceEdge y hfEquiv)
    -- Compare `leftJoinExtensionsProjection (const z)` with `simplicialOvercategoryProjection (const z)`.
    have hIsoRight {A : SSet.{u}} [A.Quasicategory] (z : A _⦋0⦌) (g : (Δ[1] : SSet.{u}) ⟶ A) :
        IsIso (nativePrecomposition z g) ↔
          IsIso (KanHomotopyCategory.reverseEdgeTransport
            (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ A))
            ((isRightFibration_iff_rightFibrations _).1
              (isRightFibration_simplicialOvercategoryProjection _)) g) := by
      let iso := simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ A)
      exact (isIso_reverseEdgeTransport_of_trivialKanFibrations
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _))
        (rightFibrations_leftJoinExtensionsProjection _)
        iso.hom (trivialKanFibrations.of_isIso iso.hom)
        (simplicialOvercategoryIsoShared_projection _) g).symm
    rw [hIsoRight x₀ f]
    rw [hIsoRight y (f ≫ L)] at hyIso
    have hEiso : IsIso (KanHomotopyCategory.reverseEdgeTransport p'
        ((isRightFibration_iff_rightFibrations p').1 hp') f) :=
      (isIso_reverseEdgeTransport_pullback
        ((isRightFibration_iff_rightFibrations py).1 hpyRep.1) L f).2 hyIso
    let pe := simplicialOvercategoryProjection (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E)
    have hpeTriv : trivialKanFibrations pe :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection e).1 heFinal
    have hpeComp : rightFibrations (pe ≫ p') :=
      rightFibrations.comp_mem _ _
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _))
        ((isRightFibration_iff_rightFibrations _).1 hp')
    have hEeIso : IsIso (KanHomotopyCategory.reverseEdgeTransport (pe ≫ p') hpeComp f) :=
      (isIso_reverseEdgeTransport_of_trivialKanFibrations hpeComp
        ((isRightFibration_iff_rightFibrations p').1 hp') pe hpeTriv rfl f).2 hEiso
    let post := simplicialOvercategoryPostcomp (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) p'
    have hpostTriv : trivialKanFibrations post :=
      trivialKanFibrations_pointOvercategoryPostcomp hp' (SSet.const e)
    have hxEq : (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ≫ p' = SSet.const x₀ := by
      rw [SSet.const_comp]
    let eCast : simplicialOvercategory ((SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ≫ p') ≅
        simplicialOvercategory (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) :=
      eqToIso (congrArg simplicialOvercategory hxEq)
    have hpostTriv' : trivialKanFibrations (post ≫ eCast.hom) :=
      trivialKanFibrations.comp_mem _ _ hpostTriv (trivialKanFibrations.of_isIso eCast.hom)
    have hpostProj : (post ≫ eCast.hom) ≫
        simplicialOvercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ X) = pe ≫ p' := by
      rw [Category.assoc, eqToIso_simplicialOvercategoryProjection hxEq]
      exact simplicialOvercategoryPostcomp_projection (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) p'
    exact (isIso_reverseEdgeTransport_of_trivialKanFibrations hpeComp
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)) (post ≫ eCast.hom)
        hpostTriv' hpostProj f).1 hEeIso
  -- Step 2: Show `HomotopyCategory.mk x₀ ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) y)` in `hX`.
  let adj := ordinaryAdjunction η hη
  let edgeOfOver (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) _⦋0⦌) :
      Y.Edge (py.app (op ⦋0⦌) v) y := by
    let d := (simplicialOvercategoryVertexEquiv (SSet.const y) v).val
    let e' : (Δ[1] : SSet.{u}) ⟶ Y := (simplicialJoinStdIso 0 0).inv ≫ d
    refine Edge.mk (SSet.yonedaEquiv e') ?_ ?_
    · change Y.δ 1 (SSet.yonedaEquiv e') = py.app (op ⦋0⦌) v
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, ← stdSimplex_map_inl'_0_0]
        exact (simplicialJoinStdIso_inl 0 0).symm
      rw [← Category.assoc, hsrc]
      have hp := simplicialOvercategoryProjection_homEquiv (SSet.const y) (SSet.yonedaEquiv.symm v)
      have hp' := congrArg SSet.yonedaEquiv hp
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hp'
      exact hp'.symm
    · change Y.δ 0 (SSet.yonedaEquiv e') = y
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, ← stdSimplex_map_inr'_0_0]
        exact (simplicialJoinStdIso_inr 0 0).symm
      rw [← Category.assoc, htgt, (simplicialOvercategoryVertexEquiv (SSet.const y) v).property,
        SSet.yonedaEquiv_const]
  have hteSrc : py.app (op ⦋0⦌) (t.app (op ⦋0⦌) e) = L.app (op ⦋0⦌) x₀ := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) e
    simpa [t, p', x₀] using h
  let ε₀ : (SSet.mapHomotopyCategory L).obj (HomotopyCategory.mk x₀) ⟶ HomotopyCategory.mk y :=
    eqToHom (congrArg HomotopyCategory.mk hteSrc.symm) ≫
      HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) e))
  let u : HomotopyCategory.mk x₀ ⟶ (SSet.mapHomotopyCategory G).obj (HomotopyCategory.mk y) :=
    adj.homEquiv (HomotopyCategory.mk x₀) (HomotopyCategory.mk y) ε₀
  -- Build a vertex `e'` of `E` over `G y` representing `adj.counit.app (mk y)`.
  obtain ⟨(cEdge : Y.Edge (L.app (op ⦋0⦌) (G.app (op ⦋0⦌) y)) y), hcEdge⟩ :=
    exists_edge_of_homotopyCategory_hom (adj.counit.app (HomotopyCategory.mk y))
  let cCone : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Y :=
    (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm cEdge.edge
  have hcConeProp : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ cCone = SSet.const y := by
    dsimp only [cCone]
    rw [← Category.assoc, simplicialJoinStdIso_inr, stdSimplex_map_inr'_0_0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact cEdge.tgt_eq
  let vC : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const y)).symm ⟨cCone, hcConeProp⟩
  have hvCEdge : (edgeOfOver vC).edge = cEdge.edge := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (SSet.const y) vC).val) = cEdge.edge
    dsimp only [vC]
    rw [Equiv.apply_symm_apply]
    dsimp only [cCone]
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have hvCProj : py.app (op ⦋0⦌) vC = L.app (op ⦋0⦌) (G.app (op ⦋0⦌) y) := by
    rw [← (edgeOfOver vC).src_eq, hvCEdge, cEdge.src_eq]
  have hvCMap : (SSet.const vC : (Δ[0] : SSet.{u}) ⟶ _) ≫ py =
      (SSet.const (G.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ X) ≫ L := by
    rw [SSet.const_comp, SSet.const_comp, hvCProj]
  let e' : E _⦋0⦌ :=
    (pullback.lift (SSet.const vC) (SSet.const (G.app (op ⦋0⦌) y)) hvCMap).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  have he'p : p'.app (op ⦋0⦌) e' = G.app (op ⦋0⦌) y := by
    change ((pullback.lift _ _ _ ≫ p').app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [pullback.lift_snd]
    exact const_app_zero _
  have he't : t.app (op ⦋0⦌) e' = vC := by
    change ((pullback.lift _ _ _ ≫ t).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [pullback.lift_fst]
    exact const_app_zero _
  have he'Eq : eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) e').symm) ≫
      HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) e')) =
      (SSet.mapHomotopyCategory L).map (eqToHom (congrArg HomotopyCategory.mk he'p)) ≫
      adj.counit.app (HomotopyCategory.mk y) := by
    rw [← hcEdge]
    have h1 : (edgeOfOver (t.app (op ⦋0⦌) e')).edge = cEdge.edge := by
      rw [he't]; exact hvCEdge
    have hsrc : py.app (op ⦋0⦌) (t.app (op ⦋0⦌) e') = L.app (op ⦋0⦌) (G.app (op ⦋0⦌) y) := by
      rw [he't, hvCProj]
    have hof := homMk_ofEq (edgeOfOver (t.app (op ⦋0⦌) e')) hsrc rfl
    have hEqEdge : (edgeOfOver (t.app (op ⦋0⦌) e')).ofEq hsrc rfl = cEdge := Edge.ext h1
    rw [hEqEdge] at hof
    rw [hof]
    simp only [← Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- From any edge `a : E.Edge a₀ a₁`, extract the commuting triangle in `hY`.
  have hOverEdge {a₀ a₁ : E _⦋0⦌} (a : E.Edge a₀ a₁) :
      (SSet.mapHomotopyCategory L).map (HomotopyCategory.homMk (a.map p')) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) a₁).symm) ≫
        HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) a₁)) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) a₀).symm) ≫
        HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) a₀)) := by
    let aT : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y) :=
      SSet.yonedaEquiv.symm (a.map t).edge
    let tri : (Δ[2] : SSet.{u}) ⟶ Y :=
      (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] aT).val
    have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm ((a.map p').map L).edge := by
      dsimp only [tri]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, ← stdSimplex_map_inl'_1_0]
        exact (simplicialJoinStdIso_inl 1 0).symm
      rw [← Category.assoc, h1, ← simplicialOvercategoryProjection_homEquiv (SSet.const y) aT]
      dsimp only [aT]
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        Category.assoc]
      exact congrArg (SSet.yonedaEquiv.symm a.edge ≫ ·) (pullback.condition (f := py) (g := L))
    have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (edgeOfOver (t.app (op ⦋0⦌) a₁)).edge := by
      change stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] aT).val =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          (simplicialOvercategoryVertexEquiv (SSet.const y) (t.app (op ⦋0⦌) a₁)).val))
      rw [Equiv.symm_apply_apply]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact simplicialJoinStdIso_δ_zero.symm
      rw [← Category.assoc, h0, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
      congr 1
      have ha1 : stdSimplex.δ (0 : Fin 2) ≫ aT = SSet.yonedaEquiv.symm (t.app (op ⦋0⦌) a₁) := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (a.map t).tgt_eq
      rw [ha1, simplicialOvercategoryVertexEquiv_apply_val]
    have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (edgeOfOver (t.app (op ⦋0⦌) a₀)).edge := by
      change stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫
          (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] aT).val =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          (simplicialOvercategoryVertexEquiv (SSet.const y) (t.app (op ⦋0⦌) a₀)).val))
      rw [Equiv.symm_apply_apply]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact simplicialJoinStdIso_δ_one.symm
      rw [← Category.assoc, h1, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
      congr 1
      have ha0 : stdSimplex.δ (1 : Fin 2) ≫ aT = SSet.yonedaEquiv.symm (t.app (op ⦋0⦌) a₀) := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (a.map t).src_eq
      rw [ha0, simplicialOvercategoryVertexEquiv_apply_val]
    let hSrc0 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) a₀
    let hSrc1 := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) a₁
    have hcomp : Edge.CompStruct
        (((a.map p').map L).ofEq rfl hSrc1.symm)
        (edgeOfOver (t.app (op ⦋0⦌) a₁))
        ((edgeOfOver (t.app (op ⦋0⦌) a₀)).ofEq hSrc0 rfl) :=
      ⟨SSet.yonedaEquiv tri,
        by change Y.δ 2 (SSet.yonedaEquiv tri) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hd₂, Equiv.apply_symm_apply]; rfl,
        by change Y.δ 0 (SSet.yonedaEquiv tri) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hd₀, Equiv.apply_symm_apply]; rfl,
        by change Y.δ 1 (SSet.yonedaEquiv tri) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hd₁, Equiv.apply_symm_apply]; rfl⟩
    have hmk := HomotopyCategory.homMk_comp_homMk hcomp
    have hof1 : HomotopyCategory.homMk (((a.map p').map L).ofEq rfl hSrc1.symm) =
        (SSet.mapHomotopyCategory L).map (HomotopyCategory.homMk (a.map p')) ≫
          eqToHom (congrArg HomotopyCategory.mk hSrc1.symm) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      simpa using homMk_ofEq ((a.map p').map L) rfl hSrc1.symm
    have hof0 : HomotopyCategory.homMk ((edgeOfOver (t.app (op ⦋0⦌) a₀)).ofEq hSrc0 rfl) =
        eqToHom (congrArg HomotopyCategory.mk hSrc0.symm) ≫
          HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) a₀)) := by
      simpa using homMk_ofEq (edgeOfOver (t.app (op ⦋0⦌) a₀)) hSrc0 rfl
    rw [hof1, hof0, Category.assoc] at hmk
    exact hmk
  -- Use finality of `e` in `E` to obtain `v_E : e' → e`.
  have hTermE : IsTerminal (HomotopyCategory.mk e) :=
    (SimplicialMap.isHFinal_of_isFinal heFinal).isTerminal_homotopyCategory.some
  obtain ⟨(vE : E.Edge e' e), hvE⟩ := exists_edge_of_homotopyCategory_hom (hTermE.from (HomotopyCategory.mk e'))
  let v : (SSet.mapHomotopyCategory G).obj (HomotopyCategory.mk y) ⟶ HomotopyCategory.mk x₀ :=
    eqToHom (congrArg HomotopyCategory.mk he'p.symm) ≫ HomotopyCategory.homMk (vE.map p')
  have hu_eq : (SSet.mapHomotopyCategory L).map u ≫ adj.counit.app (HomotopyCategory.mk y) = ε₀ := by
    dsimp only [u]
    change (adj.homEquiv (HomotopyCategory.mk x₀) (HomotopyCategory.mk y)).symm
        ((adj.homEquiv (HomotopyCategory.mk x₀) (HomotopyCategory.mk y)) ε₀) = ε₀
    exact Equiv.symm_apply_apply _ _
  have hvu : v ≫ u = 𝟙 ((SSet.mapHomotopyCategory G).obj (HomotopyCategory.mk y)) := by
    apply (adj.homEquiv ((SSet.mapHomotopyCategory G).obj (HomotopyCategory.mk y)) (HomotopyCategory.mk y)).symm.injective
    rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply, Functor.map_comp,
      Category.assoc, hu_eq, CategoryTheory.Functor.map_id, Category.id_comp]
    have htri := hOverEdge vE
    dsimp only [v, ε₀]
    rw [Functor.map_comp, Category.assoc, htri, he'Eq, ← Category.assoc, ← Functor.map_comp,
      eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  -- Lift `u : x₀ → G y` to an edge `uE : e → e'` in `E`, so `u ≫ v = 𝟙`.
  obtain ⟨(uEdge : X.Edge x₀ (p'.app (op ⦋0⦌) e')), huEdge⟩ :=
    exists_edge_of_homotopyCategory_hom (u ≫ eqToHom (congrArg HomotopyCategory.mk he'p.symm))
  have huL : (SSet.mapHomotopyCategory L).map (HomotopyCategory.homMk uEdge) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) e').symm) ≫
      HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) e')) = ε₀ := by
    rw [he'Eq, ← Category.assoc, ← Functor.map_comp, huEdge, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
    exact hu_eq
  have huComp : HomotopyCategory.homMk ((uEdge.map L).ofEq rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := py) (g := L)) (op ⦋0⦌)) e').symm) ≫
      HomotopyCategory.homMk (edgeOfOver (t.app (op ⦋0⦌) e')) =
      HomotopyCategory.homMk ((edgeOfOver (t.app (op ⦋0⦌) e)).ofEq hteSrc rfl) := by
    rw [homMk_ofEq, homMk_ofEq]
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, SSet.mapHomotopyCategory_map_homMk,
      Category.assoc] using huL
  obtain ⟨triU⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq huComp
  let triUMap : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Y :=
    (simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm triU.simplex
  have htriUProp : simplicialJoinInr (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ triUMap = SSet.const y := by
    dsimp only [triUMap]
    rw [← Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hlast : simplicialJoinInr (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso 1 0).hom = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hlast, Category.assoc, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, triU.d₀]
    exact (edgeOfOver (t.app (op ⦋0⦌) e')).tgt_eq
  let uT : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y) :=
    (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1]).symm ⟨triUMap, htriUProp⟩
  have huTProj : uT ≫ py = SSet.yonedaEquiv.symm uEdge.edge ≫ L := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [uT, triUMap]
    rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inl, stdSimplex_map_inl'_1_0]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, triU.d₂, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  let uEMap : (Δ[1] : SSet.{u}) ⟶ E :=
    pullback.lift uT (SSet.yonedaEquiv.symm uEdge.edge) huTProj
  have huE_src : E.δ 1 (SSet.yonedaEquiv uEMap) = e := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      apply (simplicialOvercategoryVertexEquiv (SSet.const y)).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
      have h1 : (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0]
          (stdSimplex.δ (1 : Fin 2) ≫ uT)).val =
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫ triUMap := by
        rw [simplicialOvercategoryHomEquiv_naturality]
        dsimp only [uT]
        rw [Equiv.apply_symm_apply]
      rw [h1]
      dsimp only [triUMap]
      have hjoin : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) =
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫
            (simplicialJoinStdIso 1 0).hom :=
        simplicialJoinStdIso_δ_one.symm
      rw [← Category.assoc, ← hjoin, Category.assoc]
      have hface : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm triU.simplex =
          SSet.yonedaEquiv.symm (edgeOfOver (t.app (op ⦋0⦌) e)).edge := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, triU.d₁]
        rfl
      rw [hface]
      change (simplicialJoinStdIso 0 0).hom ≫
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
            (simplicialOvercategoryVertexEquiv (SSet.const y) (t.app (op ⦋0⦌) e)).val)) = _
      rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, uEdge.src_eq,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have huE_tgt : E.δ 0 (SSet.yonedaEquiv uEMap) = e' := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      apply (simplicialOvercategoryVertexEquiv (SSet.const y)).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
      have h0 : (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0]
          (stdSimplex.δ (0 : Fin 2) ≫ uT)).val =
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫ triUMap := by
        rw [simplicialOvercategoryHomEquiv_naturality]
        dsimp only [uT]
        rw [Equiv.apply_symm_apply]
      rw [h0]
      dsimp only [triUMap]
      have hjoin : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) =
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫
            (simplicialJoinStdIso 1 0).hom :=
        simplicialJoinStdIso_δ_zero.symm
      rw [← Category.assoc, ← hjoin, Category.assoc]
      have hface : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm triU.simplex =
          SSet.yonedaEquiv.symm (edgeOfOver (t.app (op ⦋0⦌) e')).edge := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, triU.d₀]
      rw [hface]
      change (simplicialJoinStdIso 0 0).hom ≫
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
            (simplicialOvercategoryVertexEquiv (SSet.const y) (t.app (op ⦋0⦌) e')).val)) = _
      rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, uEdge.tgt_eq,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let uE : E.Edge e e' := Edge.mk (SSet.yonedaEquiv uEMap) huE_src huE_tgt
  have hEndE : HomotopyCategory.homMk uE ≫ HomotopyCategory.homMk vE = 𝟙 (HomotopyCategory.mk e) :=
    hTermE.hom_ext _ _
  have huv : u ≫ v = 𝟙 (HomotopyCategory.mk x₀) := by
    have hmap := congrArg (SSet.mapHomotopyCategory p').map hEndE
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk] at hmap
    have huEp : (uE.map p').edge = uEdge.edge := by
      change p'.app (op ⦋1⦌) (SSet.yonedaEquiv uEMap) = uEdge.edge
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have hEqU : HomotopyCategory.homMk (uE.map p') = HomotopyCategory.homMk uEdge := by
      exact congrArg HomotopyCategory.homMk (Edge.ext huEp)
    rw [hEqU, huEdge, Category.assoc] at hmap
    exact hmap
  let iso : HomotopyCategory.mk x₀ ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) y) := ⟨u, v, huv, hvu⟩
  exact (isLocal_iff_of_iso iso).1 hx₀Local

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If `z` is `invertedArrows L`-local for a localization `L ⊣ G`, then the adjunction unit
at `z` is an equivalence in `X`. -/
theorem isIso_unit_of_isLocal_invertedArrows {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X}
    (hG : SimplicialMap.IsFullyFaithful G) (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit)
    {z : X _⦋0⦌} (hz : IsLocal (invertedArrows L) z) :
    IsIso (HomotopyCategory.homMk (η.component z)) := by
  let u : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (η.component z).edge
  have hz0 : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z := by
    have hv : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ u) := by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [hv, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (η.component z).src_eq
  have hz1 : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (L ≫ G).app (op ⦋0⦌) z := by
    have hv : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rw [hv, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (η.component z).tgt_eq
  have hδ1u : stdSimplex.δ (1 : Fin 2) ≫ u = SSet.const z := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, hz0]
  have hδ0u : stdSimplex.δ (0 : Fin 2) ≫ u = SSet.const ((L ≫ G).app (op ⦋0⦌) z) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, hz1]
  have huMem : u ∈ invertedArrows L := by
    have h := unit_inverted_by_localization η hη hG z
    have heq : ((η.component z).map L).edge = (Edge.mk' (SSet.yonedaEquiv (u ≫ L))).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (isIso_homMk_iff_nonempty_invStruct _).1 (isIso_homMk_of_edge_eq _ _ heq h)
  have hNatIso : IsIso (nativePrecomposition z u) :=
    (isLocal_iff_nativePrecomposition (invertedArrows L) z).1 hz u huMem
  let p := leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)
  have hp : rightFibrations p := rightFibrations_leftJoinExtensionsProjection _
  obtain ⟨s, hs, _⟩ := exists_rightFibrationEdgeFiberTransportHomotopy p hp u
  let t : (KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ u)).obj ⟶
      (KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ u)).obj :=
    s ≫ edgeSectionEvaluation p u 1
  have htClass : nativePrecomposition z u = KanHomotopyCategory.classOf t :=
    KanHomotopyCategory.reverseEdgeTransport_eq_of_terminalSection p hp u s hs
  rw [htClass] at hNatIso
  have htInv := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse t).1 hNatIso
  obtain ⟨t', _, ⟨hRight⟩⟩ := htInv
  -- Extract a vertex `idVtx` of `pullback p (δ 1 ≫ u)` representing `Edge.id z`.
  let idOver : (leftJoinExtensions (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
    Under.homMk (SSet.const z) (by rw [SSet.comp_const]; rfl)
  have hidProj : (SSet.const idOver : (Δ[0] : SSet.{u}) ⟶ _) ≫ p = stdSimplex.δ (1 : Fin 2) ≫ u := by
    rw [hδ1u]
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const z) = z
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  let idVtx : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ u)) _⦋0⦌ :=
    (pullback.lift (SSet.const idOver) (𝟙 (Δ[0] : SSet.{u}))
      (by simpa only [Category.id_comp] using hidProj)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let rVtx : (pullback p (stdSimplex.δ (0 : Fin 2) ≫ u)) _⦋0⦌ := t'.app (op ⦋0⦌) idVtx
  let trVtx : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ u)) _⦋0⦌ := t.app (op ⦋0⦌) rVtx
  -- From `hRight : SSet.Homotopy (t' ≫ t) (𝟙 _)`, get a 1-simplex in the fiber over `z`
  -- connecting `t rVtx` to `idVtx`, and from `s rVtx` get a 2-simplex witnessing `η_z ≫ r = t rVtx`.
  let extractEdge (w : (leftJoinExtensions (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌) :
      X.Edge (p.app (op ⦋0⦌) w) z := by
    let e' : (Δ[1] : SSet.{u}) ⟶ X := (simplicialJoinStdIso 0 0).inv ≫ w.right
    refine Edge.mk (SSet.yonedaEquiv e') ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have hsrc : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, ← stdSimplex_map_inl'_0_0]; exact (simplicialJoinStdIso_inl 0 0).symm
      rw [← Category.assoc, hsrc]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      have htgt : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, ← stdSimplex_map_inr'_0_0]; exact (simplicialJoinStdIso_inr 0 0).symm
      rw [← Category.assoc, htgt]
      have hw : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ w.right = SSet.const z := w.w
      rw [hw, SSet.yonedaEquiv_const]
  have hTri {a₀ a₁ : (leftJoinExtensions (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
      (e : (leftJoinExtensions (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Edge a₀ a₁) :
      HomotopyCategory.homMk (e.map p) ≫ HomotopyCategory.homMk (extractEdge a₁) =
        HomotopyCategory.homMk (extractEdge a₀) := by
    let eMap : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const z) := SSet.yonedaEquiv.symm e.edge
    let d := ((simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[1]
      (Under.mk (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).symm eMap
    let tri : (Δ[2] : SSet.{u}) ⟶ X := (simplicialJoinStdIso 1 0).inv ≫ d.right
    have hd₂ : stdSimplex.δ (2 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (e.map p).edge := by
      dsimp only [tri]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, ← stdSimplex_map_inl'_1_0]; exact (simplicialJoinStdIso_inl 1 0).symm
      rw [← Category.assoc, h1, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      have hproj := simplicialJoinUnderRight_homEquiv_projection d
      dsimp only [d] at hproj
      rw [Equiv.apply_symm_apply] at hproj
      exact hproj.symm
    have hd₀ : stdSimplex.δ (0 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (extractEdge a₁).edge := by
      change stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫ d.right =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ a₁.right))
      rw [Equiv.symm_apply_apply]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact simplicialJoinStdIso_δ_zero.symm
      rw [← Category.assoc, h0, Category.assoc]
      have ha1 : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.yonedaEquiv.symm a₁ := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e.tgt_eq
      have hnat : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ d.right =
          a₁.right := by
        let adjU := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
        have h := congrArg Under.Hom.right
          ((adjU.homEquiv_naturality_left_symm (X' := Δ[0]) (X := Δ[1])
            (Y := Under.mk (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))
            (stdSimplex.δ (0 : Fin 2)) eMap).symm.trans (congrArg _ ha1))
        have hpt : (adjU.homEquiv Δ[0] (Under.mk (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).symm
            (SSet.yonedaEquiv.symm a₁) = a₁ := by
          apply (adjU.homEquiv Δ[0] _).injective
          rw [Equiv.apply_symm_apply]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Under.UnderMorphism.ext
          have h' := simplicialJoinUnderRight_homEquiv_app_right a₁ (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
          have hv : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          have hx : ∀ {W : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ W), SSet.yonedaEquiv g =
              g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
            intro W g
            conv_lhs => rw [← Category.id_comp g, ← hv]
            rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
          rw [hx, h', hv]
          exact (congrArg (· ≫ a₁.right) (simplicialJoinBifunctor.map_id
            ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u}))) |>.trans (Category.id_comp _)).symm
        exact h.trans (congrArg Under.Hom.right hpt)
      rw [hnat]
    have hd₁ : stdSimplex.δ (1 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (extractEdge a₀).edge := by
      change stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv ≫ d.right =
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ a₀.right))
      rw [Equiv.symm_apply_apply]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact simplicialJoinStdIso_δ_one.symm
      rw [← Category.assoc, h1, Category.assoc]
      have ha0 : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.yonedaEquiv.symm a₀ := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e.src_eq
      have hnat : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ d.right =
          a₀.right := by
        let adjU := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
        have h := congrArg Under.Hom.right
          ((adjU.homEquiv_naturality_left_symm (X' := Δ[0]) (X := Δ[1])
            (Y := Under.mk (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))
            (stdSimplex.δ (1 : Fin 2)) eMap).symm.trans (congrArg _ ha0))
        have hpt : (adjU.homEquiv Δ[0] (Under.mk (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).symm
            (SSet.yonedaEquiv.symm a₀) = a₀ := by
          apply (adjU.homEquiv Δ[0] _).injective
          rw [Equiv.apply_symm_apply]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Under.UnderMorphism.ext
          have h' := simplicialJoinUnderRight_homEquiv_app_right a₀ (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
          have hv : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u}) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          have hx : ∀ {W : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ W), SSet.yonedaEquiv g =
              g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
            intro W g
            conv_lhs => rw [← Category.id_comp g, ← hv]
            rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
          rw [hx, h', hv]
          exact (congrArg (· ≫ a₀.right) (simplicialJoinBifunctor.map_id
            ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u}))) |>.trans (Category.id_comp _)).symm
        exact h.trans (congrArg Under.Hom.right hpt)
      rw [hnat]
    exact HomotopyCategory.homMk_comp_homMk ⟨SSet.yonedaEquiv tri,
      by change X.δ 2 (SSet.yonedaEquiv tri) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hd₂, Equiv.apply_symm_apply]; rfl,
      by change X.δ 0 (SSet.yonedaEquiv tri) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hd₀, Equiv.apply_symm_apply]; rfl,
      by change X.δ 1 (SSet.yonedaEquiv tri) = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hd₁, Equiv.apply_symm_apply]; rfl⟩
  have hFibProj1 (v : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ u)) _⦋0⦌) :
      p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) v) = z := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := p) (g := stdSimplex.δ (1 : Fin 2) ≫ u)) (op ⦋0⦌)) v
    change p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) v) =
      (stdSimplex.δ (1 : Fin 2) ≫ u).app (op ⦋0⦌) ((pullback.snd p _).app (op ⦋0⦌) v) at h1
    rw [h1]
    have hv : (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) v =
        stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hv, hδ1u]
    exact const_app_zero z
  have hFibProj0 (v : (pullback p (stdSimplex.δ (0 : Fin 2) ≫ u)) _⦋0⦌) :
      p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) v) =
        (L ≫ G).app (op ⦋0⦌) z := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := p) (g := stdSimplex.δ (0 : Fin 2) ≫ u)) (op ⦋0⦌)) v
    change p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) v) =
      (stdSimplex.δ (0 : Fin 2) ≫ u).app (op ⦋0⦌) ((pullback.snd p _).app (op ⦋0⦌) v) at h1
    rw [h1]
    have hv : (pullback.snd p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) v =
        stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hv, hδ0u]
    exact const_app_zero _
  -- 1-simplex from `t rVtx` to `idVtx` in the fiber over `z`:
  let hRightEdge := Edge.ofSimplicialObjectHomotopy hRight.toSimplicialObjectHomotopy idVtx
  let eFib := hRightEdge.map (pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u))
  have hConstEdge : SSet.yonedaEquiv (SSet.const z : (Δ[1] : SSet.{u}) ⟶ X) = (Edge.id z).edge := by
    change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z = X.σ 0 z
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op z) (by ext i; fin_cases i <;> rfl)
  have hFibBase : (eFib.map p).edge = (Edge.id z).edge := by
    have hcomp : pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u) ≫ p =
        pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ u) ≫ stdSimplex.δ (1 : Fin 2) ≫ u :=
      pullback.condition
    change p.app (op ⦋1⦌) ((pullback.fst p _).app (op ⦋1⦌) hRightEdge.edge) = _
    have h1 : (SSet.yonedaEquiv.symm hRightEdge.edge ≫ pullback.fst p _ ≫ p) =
        SSet.const z := by
      rw [hcomp, ← Category.assoc]
      have hconst : SSet.yonedaEquiv.symm hRightEdge.edge ≫ pullback.snd p _ =
          stdSimplex.isTerminalObj₀.from Δ[1] := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hconst, hδ1u, SSet.comp_const]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2.trans hConstEdge
  have hIdEdge : (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) idVtx)).edge =
      (Edge.id z).edge := by
    have h1 : (pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) idVtx = idOver := by
      change ((pullback.lift _ _ _ ≫ pullback.fst p _).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [pullback.lift_fst]
      exact const_app_zero idOver
    rw [h1]
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ SSet.const z) = _
    rw [SSet.comp_const]
    exact hConstEdge
  have hSecSrc : p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx) = z :=
    hFibProj1 trVtx
  have hSecTgt : p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) rVtx) =
      (L ≫ G).app (op ⦋0⦌) z :=
    hFibProj0 rVtx
  have htRetract0 : HomotopyCategory.homMk
      ((extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx)).ofEq
        hSecSrc rfl) = 𝟙 (HomotopyCategory.mk z) := by
    have htri : HomotopyCategory.homMk (eFib.map p) ≫
        HomotopyCategory.homMk (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) idVtx)) =
        HomotopyCategory.homMk (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx)) :=
      hTri eFib
    have htgt_eq : p.app (op ⦋0⦌) ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) idVtx) = z :=
      hFibProj1 idVtx
    have he1 : (eFib.map p).ofEq hSecSrc htgt_eq = Edge.id z := Edge.ext hFibBase
    have he2 : (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) idVtx)).ofEq
        htgt_eq rfl = Edge.id z := Edge.ext hIdEdge
    have hA := homMk_ofEq (eFib.map p) hSecSrc htgt_eq
    have hB := homMk_ofEq (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) idVtx))
      htgt_eq rfl
    have hC := homMk_ofEq (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx))
      hSecSrc rfl
    rw [he1, HomotopyCategory.homMk_id] at hA
    rw [he2, HomotopyCategory.homMk_id] at hB
    rw [hC, ← htri]
    have hcomp := congrArg₂ (· ≫ ·) hA hB
    simpa only [Category.id_comp, Category.comp_id, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl] using hcomp.symm
  -- 1-simplex `s rVtx` in `leftJoinExtensions (const z)` over `u` from `t rVtx` to `rVtx`:
  let sLine : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions (SSet.const z) :=
    lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      (sectionSpaceHomEquiv p u (Δ[0] : SSet.{u}) ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ s)).val
  have hsLine_proj : sLine ≫ p = u := by
    dsimp only [sLine]
    rw [Category.assoc, (sectionSpaceHomEquiv p u Δ[0] ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ s)).property,
      lift_fst_assoc, Category.id_comp]
  have hsLine_src : (leftJoinExtensions (SSet.const z)).δ 1 (SSet.yonedaEquiv sLine) =
      (pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx := by
    have h := edgeSectionEvaluation_fst_eq_family p u 1 ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ s)
    have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    conv_lhs => rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    have hlhs : (((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ s) ≫ edgeSectionEvaluation p u 1 ≫
        pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx := by
      change (pullback.fst p _).app (op ⦋0⦌) (t.app (op ⦋0⦌) ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
      rw [const_app_zero]
    rw [← hlhs, h1]
    rfl
  have hsLine_tgt : (leftJoinExtensions (SSet.const z)).δ 0 (SSet.yonedaEquiv sLine) =
      (pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) rVtx := by
    have h := edgeSectionEvaluation_fst_eq_family p u 0 ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ s)
    have hs0 : ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ s) ≫ edgeSectionEvaluation p u 0 ≫
        pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u) =
        (SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u) := by
      rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp]
    rw [hs0] at h
    have h1 := congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    conv_lhs => rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
    have hlhs : ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _) ≫ pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        (pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) rVtx := by
      change (pullback.fst p _).app (op ⦋0⦌) ((SSet.const rVtx : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [const_app_zero]
    rw [← hlhs, h1]
    rfl
  let eSec := Edge.mk (SSet.yonedaEquiv sLine) hsLine_src hsLine_tgt
  have hSecTri := hTri eSec
  have hSecProj : (eSec.map p).edge = (η.component z).edge := by
    change p.app (op ⦋1⦌) (SSet.yonedaEquiv sLine) = (η.component z).edge
    rw [← SSet.yonedaEquiv_comp, hsLine_proj, Equiv.apply_symm_apply]
  let r : HomotopyCategory.mk ((L ≫ G).app (op ⦋0⦌) z) ⟶ HomotopyCategory.mk z :=
    HomotopyCategory.homMk ((extractEdge ((pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) rVtx)).ofEq
      hSecTgt rfl)
  have hRetract : HomotopyCategory.homMk (η.component z) ≫ r = 𝟙 (HomotopyCategory.mk z) := by
    have hA : (eSec.map p).ofEq hSecSrc hSecTgt = η.component z := Edge.ext hSecProj
    have hAmk := homMk_ofEq (eSec.map p) hSecSrc hSecTgt
    rw [hA] at hAmk
    have hRmk := homMk_ofEq (extractEdge ((pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) rVtx))
      hSecTgt rfl
    have h0mk := homMk_ofEq (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx))
      hSecSrc rfl
    calc
      HomotopyCategory.homMk (η.component z) ≫ r
        = eqToHom (congrArg HomotopyCategory.mk hSecSrc.symm) ≫
            HomotopyCategory.homMk (eSec.map p) ≫
            HomotopyCategory.homMk (extractEdge ((pullback.fst p (stdSimplex.δ (0 : Fin 2) ≫ u)).app (op ⦋0⦌) rVtx)) := by
          dsimp only [r]
          rw [hAmk, hRmk]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            Category.comp_id]
      _ = eqToHom (congrArg HomotopyCategory.mk hSecSrc.symm) ≫
            HomotopyCategory.homMk (extractEdge ((pullback.fst p (stdSimplex.δ (1 : Fin 2) ≫ u)).app (op ⦋0⦌) trVtx)) := by
          rw [hSecTri]
      _ = 𝟙 (HomotopyCategory.mk z) := by
          simpa only [eqToHom_refl, Category.comp_id] using h0mk.symm.trans htRetract0
  -- Purely categorical retract step in `hX`: `f := η_z` has `f ≫ r = 𝟙`, and by naturality
  -- `r ≫ f = η_{GLz} ≫ (L ⋙ G).map r` is a composite of two isomorphisms, hence an idempotent iso = `𝟙`!
  let adj := ordinaryAdjunction η hη
  obtain ⟨ff⟩ := hG.ordinary
  let : (SSet.mapHomotopyCategory G).Full := ff.full
  let : (SSet.mapHomotopyCategory G).Faithful := ff.faithful
  let F : X.HomotopyCategory ⥤ X.HomotopyCategory :=
    SSet.mapHomotopyCategory L ⋙ SSet.mapHomotopyCategory G
  let f : HomotopyCategory.mk z ⟶ F.obj (HomotopyCategory.mk z) :=
    HomotopyCategory.homMk (η.component z)
  let r' : F.obj (HomotopyCategory.mk z) ⟶ HomotopyCategory.mk z := r
  have hf_eq : f = adj.unit.app (HomotopyCategory.mk z) := (ordinaryAdjunction_unit_app η hη z).symm
  have hGLz_iso : IsIso (adj.unit.app (F.obj (HomotopyCategory.mk z))) := by
    change IsIso (adj.unit.app ((SSet.mapHomotopyCategory G).obj
      ((SSet.mapHomotopyCategory L).obj (HomotopyCategory.mk z))))
    infer_instance
  have hLGf_iso : IsIso (F.map f) := by
    have : IsIso ((SSet.mapHomotopyCategory L).map f) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact unit_inverted_by_localization η hη hG z
    change IsIso ((SSet.mapHomotopyCategory G).map ((SSet.mapHomotopyCategory L).map f))
    infer_instance
  have hLGr_iso : IsIso (F.map r') := by
    have hcomp : F.map f ≫ F.map r' = 𝟙 (F.obj (HomotopyCategory.mk z)) := by
      rw [← F.map_comp, hRetract, F.map_id]
    have hinv : F.map r' = inv (F.map f) := by
      rw [← Category.id_comp (F.map r'), ← IsIso.inv_hom_id (F.map f),
        Category.assoc, hcomp, Category.comp_id]
    rw [hinv]
    infer_instance
  have hnat : r' ≫ f = adj.unit.app (F.obj (HomotopyCategory.mk z)) ≫ F.map r' := by
    rw [hf_eq]
    exact adj.unit.naturality r'
  have hrf_iso : IsIso (r' ≫ f) := hnat ▸ inferInstance
  have hrf_idemp : (r' ≫ f) ≫ (r' ≫ f) = r' ≫ f := by
    rw [Category.assoc, ← Category.assoc f r' f, hRetract, Category.id_comp]
  have hrf_id : r' ≫ f = 𝟙 _ := by
    have := congrArg (· ≫ inv (r' ≫ f)) hrf_idemp
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using this
  exact ⟨⟨r', hRetract, hrf_id⟩⟩

/-- **HTT Proposition 5.5.4.2(1)** (unit form): an object `z` is `invertedArrows L`-local
if and only if the adjunction unit at `z` is an equivalence. -/
theorem isLocal_invertedArrows_iff_isIso_unit {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit)
    (z : X _⦋0⦌) :
    IsLocal (invertedArrows L) z ↔ IsIso (HomotopyCategory.homMk (η.component z)) := by
  refine ⟨isIso_unit_of_isLocal_invertedArrows hG η hη, fun hIso ↦ ?_⟩
  let iso : HomotopyCategory.mk z ≅ HomotopyCategory.mk ((L ≫ G).app (op ⦋0⦌) z) :=
    asIso (HomotopyCategory.homMk (η.component z))
  exact (isLocal_iff_of_iso iso).2 (isLocal_invertedArrows_rightAdjoint hAdj (L.app (op ⦋0⦌) z))

/-- **HTT Proposition 5.5.4.2(1)** (essential image form): an object `z` is
`invertedArrows L`-local if and only if it belongs to the essential image of `G`. -/
theorem isLocal_invertedArrows_iff_mem_essImage {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) (z : X _⦋0⦌) :
    IsLocal (invertedArrows L) z ↔
      ∃ y : Y _⦋0⦌, Nonempty (HomotopyCategory.mk z ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) y)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hAdj
  rw [isLocal_invertedArrows_iff_isIso_unit hAdj hG η hη z]
  constructor
  · intro hIso
    exact ⟨L.app (op ⦋0⦌) z, ⟨asIso (HomotopyCategory.homMk (η.component z))⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact (isLocal_invertedArrows_iff_isIso_unit hAdj hG η hη z).1
      ((isLocal_iff_of_iso e).2 (isLocal_invertedArrows_rightAdjoint hAdj y))

/-! ### Small generation implies equal local objects -/

/-- If `S₀` generates `S` as a strongly saturated class in a quasicategory with small colimits,
then an object is `S`-local if and only if it is `S₀`-local (by HTT Lemma 5.5.4.11). -/
theorem isLocal_iff_of_stronglySaturatedClosure_eq {X : SSet.{u}} [X.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    {S₀ S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hSub : S₀ ⊆ S)
    (hGen : stronglySaturatedClosure.{u, w} S₀ = S) (z : X _⦋0⦌) :
    IsLocal S z ↔ IsLocal S₀ z := by
  refine ⟨fun hz f hf ↦ hz f (hSub hf), fun hz f hf ↦ ?_⟩
  have hSat : IsStronglySaturated.{u, w} {g | IsLocalEquivalence S₀ g} :=
    isStronglySaturated_isLocalEquivalence (fun K hK p ↦ let := hK; hColim p) S₀
  have hIncl : S₀ ⊆ {g | IsLocalEquivalence S₀ g} := fun g hg y hy ↦ hy g hg
  have hClos : S ⊆ {g | IsLocalEquivalence S₀ g} :=
    hGen ▸ (stronglySaturatedClosure_subset_iff hSat).2 hIncl
  exact hClos hf z hz

/-! ### Stability of S₀-local objects under κ-filtered colimits -/

set_option backward.isDefEq.respectTransparency false in
/-- If an arrow `s : a → b` has `κ`-compact domain and codomain, then `s`-locality is stable
under small `κ`-filtered colimits. -/
theorem isLocal_colimitApex_of_isKappaCompactObject {X : SSet.{u}} [X.Quasicategory]
    {κ : Cardinal.{v}} {s : (Δ[1] : SSet.{u}) ⟶ X}
    (hSrc : IsKappaCompactObject.{u, v, w} κ (edgeSource s))
    (hTgt : IsKappaCompactObject.{u, v, w} κ (edgeTarget s))
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (representedEdge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) s)) :
    IsEquivalenceEdge (representedEdge (colimitConeApex c) s) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let K' : SSet.{u + 1} := L.obj K
  let : FunctorToTypes.Small.{u} K' := fun _ ↦ small_of_injective (f := ULift.down) ULift.down_injective
  let d : simplicialRightCone K' ⟶ L.obj X := (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ L.map c
  let eOp : (Δ[1] : SSet.{u + 1}) ⟶ L.obj X.op :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (edgeOp s)
  let α : simplicialRightCone K' ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    transposeFamily (eOp ≫ covariantYonedaFamily X ≫ (pre d).app spaces.{u})
  have hα_colim : IsColimitDiagram α := by
    apply colimitDiagram_of_pointwise
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hev : α ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) spaces.{u} =
        (functionSpaceVertexEquiv (simplicialRightCone K') spaces.{u}).symm
          ((eOp ≫ covariantYonedaFamily X ≫ (pre d).app spaces.{u}).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm i)) :=
      transposeFamily_apply _ _
    rw [hev]
    fin_cases i
    · have h0 : eOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = ULift.up (opObjEquiv.symm (edgeTarget s)) := by
        change ULift.up ((edgeOp s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        congr 1
      change IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K') spaces.{u}).symm
        (((pre d).app spaces.{u}).app (op ⦋0⦌)
          ((covariantYonedaFamily X).app (op ⦋0⦌) (eOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))))
      rw [h0, covariantYonedaFamily_vertex, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact hTgt.2 hK c hc
    · have h1 : eOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = ULift.up (opObjEquiv.symm (edgeSource s)) := by
        change ULift.up ((edgeOp s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
        congr 1
      change IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K') spaces.{u}).symm
        (((pre d).app spaces.{u}).app (op ⦋0⦌)
          ((covariantYonedaFamily X).app (op ⦋0⦌) (eOp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))))
      rw [h1, covariantYonedaFamily_vertex, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact hSrc.2 hK c hc
  have hα_edge (x : (simplicialRightCone K') _⦋0⦌) (z : X _⦋0⦌)
      (hx : d.app (op ⦋0⦌) x = (ULift.up z : (L.obj X) _⦋0⦌)) :
      edgeOfArrowVertex (α.app (op ⦋0⦌) x) = representedEdge z s := by
    rw [edgeOfArrowVertex_transposeFamily, Category.assoc, Category.assoc, Category.assoc,
      evalAtVertex_pre, hx]
    dsimp only [representedEdge, representedBy, eOp, covariantYonedaFamily]
    rw [Category.assoc (printedYonedaEmbedding X.op), evalAtVertex_pre]
    congr 3
  have hSat := (LocalEquivalences.isLeast_isStronglySaturated_equivalences
    (fun {A} hA p ↦ exists_colimitDiagram_spaces (K := A) p)).1
  have hα_base : ∀ k : K' _⦋0⦌,
      IsEquivalenceEdge (edgeOfArrowVertex ((simplicialRightConeDiagram.app K' ≫ α).app (op ⦋0⦌) k)) := by
    intro k
    have hd_k : d.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K').app (op ⦋0⦌) k) =
        (ULift.up ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k.down) : (L.obj X) _⦋0⦌) := by
      change ((simplicialRightConeDiagram.app K' ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
        L.map c).app (op ⦋0⦌)) k = _
      have hbase : simplicialRightConeDiagram.app K' ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv =
          L.map (simplicialRightConeDiagram.app K) := by
        rw [Iso.comp_inv_eq]
        exact (uliftJoinStdIso_inl.{u, u + 1} K ⦋0⦌).symm
      rw [← Category.assoc, hbase, ← L.map_comp]
      rfl
    change IsEquivalenceEdge (edgeOfArrowVertex (α.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app K').app (op ⦋0⦌) k)))
    rw [hα_edge _ _ hd_k]
    exact hBase k.down
  have hApex := hSat.colimit inferInstance hα_colim hα_base
  have hd_apex : d.app (op ⦋0⦌) (simplicialRightConeVertex K') =
      (ULift.up (colimitConeApex c) : (L.obj X) _⦋0⦌) := by
    have hpt : simplicialRightConePoint.app K' ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (simplicialRightConePoint.app K) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      change LeanFormalizations.Quasicategories.simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          L.map (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
          (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom
      have hinr : L.map (LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{u})) ≫
          (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) := by
        rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
        exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _)
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom
      rw [hinr, Iso.inv_hom_id_assoc]
    have hv : simplicialRightConeVertex K' =
        (simplicialRightConePoint.app K').app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [simplicialRightConeVertex, ← Category.id_comp (simplicialRightConePoint.app K'),
        SSet.yonedaEquiv_comp]
      exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    rw [hv]
    change ((simplicialRightConePoint.app K' ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
      L.map c).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [← Category.assoc, hpt, Category.assoc, ← L.map_comp]
    change ULift.up ((simplicialRightConePoint.app K ≫ c).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [colimitConeApex_eq_app_coneApex]
    rfl
  rwa [hα_edge _ _ hd_apex] at hApex

/-! ### Accessibility of localizations (HTT Proposition 5.5.4.2(3), (iii) ⇒ (ii)) -/

set_option backward.isDefEq.respectTransparency false in
/-- If `invertedArrows L`-local objects are stable under small `κ`-filtered colimits in `X`,
then the right adjoint `G`, the left adjoint `L`, and the localization endofunctor `L ≫ G`
are all small `κ`-continuous. -/
theorem isSmallKappaContinuous_of_localObjects_stable {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hStable : ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (_hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ X), IsColimitDiagram c →
      (∀ k : K _⦋0⦌, IsLocal (invertedArrows L) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
      IsLocal (invertedArrows L) (colimitConeApex c)) :
    IsSmallKappaContinuous.{u, v, w} G κ ∧
      IsSmallKappaContinuous.{u, v, w} L κ ∧
      IsSmallKappaContinuous.{u, v, w} (L ≫ G) κ := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hAdj
  obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hDomX : HasSmallKappaFilteredColimits.{u, v, w} X κ :=
    ⟨inferInstance, hκ, fun {K} _ _ p ↦ hColim p⟩
  have hDomY : HasSmallKappaFilteredColimits.{u, v, w} Y κ :=
    ⟨inferInstance, hκ, fun {K} _ _ q ↦
      IsLocalizationFunctor.hasColimitsOfShape ⟨G, hAdj, hG⟩ (fun p ↦ hColim p) q⟩
  have hLcont : IsSmallKappaContinuous.{u, v, w} L κ :=
    ⟨hDomX, inferInstance, fun _ c hc ↦ hAdj.isColimitDiagram_comp c hc⟩
  have hGcont : IsSmallKappaContinuous.{u, v, w} G κ := by
    refine ⟨hDomY, inferInstance, fun {K} _ hK q hq ↦ ?_⟩
    obtain ⟨pBar, hpbase, hpcolim⟩ := hColim (K := K) ((simplicialRightConeDiagram.app K ≫ q) ≫ G)
    have hpBaseLocal : ∀ k : K _⦋0⦌,
        IsLocal (invertedArrows L) ((simplicialRightConeDiagram.app K ≫ pBar).app (op ⦋0⦌) k) := by
      intro k
      rw [hpbase]
      exact isLocal_invertedArrows_rightAdjoint hAdj _
    have hpApexLocal : IsLocal (invertedArrows L) (colimitConeApex pBar) :=
      hStable hK pBar hpcolim hpBaseLocal
    have hpUnitIso : IsIso (HomotopyCategory.homMk (η.component (colimitConeApex pBar))) :=
      (isLocal_invertedArrows_iff_isIso_unit hAdj hG η hη _).1 hpApexLocal
    obtain ⟨W, hW₀, hW₁⟩ := exists_joinInterval_of_isColimitDiagram pBar (q ≫ G) hpbase
      (Category.assoc _ _ _).symm hpcolim
    have hWL₀ : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ (W ≫ L)) := by
      rw [← Category.assoc, hW₀]
      exact hAdj.isColimitDiagram_comp pBar hpcolim
    have hWL₁ : IsColimitDiagram (joinIntervalConeInclusion K 1 ≫ (W ≫ L)) := by
      rw [← Category.assoc, hW₁, Category.assoc]
      exact (ηop.isColimitDiagram_comp_opCounit_iff hηop hG q).2 hq
    have hApexL : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ (W ≫ L))))) :=
      apexEquivalence_of_colimitCones (W ≫ L) hWL₀ hWL₁
    let a : (Δ[1] : SSet.{u}) ⟶ X := simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ W
    let eA := Edge.mk' (SSet.yonedaEquiv a)
    have hApexLG : IsIso ((SSet.mapHomotopyCategory (L ≫ G)).map (HomotopyCategory.homMk eA)) := by
      have hL_iso : IsIso ((SSet.mapHomotopyCategory L).map (HomotopyCategory.homMk eA)) := by
        rw [SSet.mapHomotopyCategory_map_homMk]
        have heq : (eA.map L).edge =
            (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ (W ≫ L)))).edge := by
          rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
        exact isIso_homMk_of_edge_eq _ _ heq.symm hApexL
      change IsIso ((SSet.mapHomotopyCategory G).map ((SSet.mapHomotopyCategory L).map
        (HomotopyCategory.homMk eA)))
      infer_instance
    -- Both source and target of `eA` are `invertedArrows L`-local, so `η` is an iso at both!
    have hSrcEq : X.δ 1 (SSet.yonedaEquiv a) = colimitConeApex pBar := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u}) =
          simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ joinIntervalConeInclusion K 0 := by
        exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))).symm
      rw [h0, Category.assoc, hW₀]; rfl
    have hTgtEq : X.δ 0 (SSet.yonedaEquiv a) = G.app (op ⦋0⦌) (colimitConeApex q) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u}) =
          simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ joinIntervalConeInclusion K 1 := by
        exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).symm
      rw [h1, Category.assoc, hW₁, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl
    let adj := ordinaryAdjunction η hη
    have hSrcUnit : IsIso (adj.unit.app (HomotopyCategory.mk (X.δ 1 (SSet.yonedaEquiv a)))) := by
      rw [ordinaryAdjunction_unit_app, hSrcEq]
      exact hpUnitIso
    have hTgtUnit : IsIso (adj.unit.app (HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv a)))) := by
      rw [ordinaryAdjunction_unit_app, hTgtEq]
      exact (isLocal_invertedArrows_iff_isIso_unit hAdj hG η hη _).1
        (isLocal_invertedArrows_rightAdjoint hAdj (colimitConeApex q))
    have hnat : HomotopyCategory.homMk eA ≫
        adj.unit.app (HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv a))) =
        adj.unit.app (HomotopyCategory.mk (X.δ 1 (SSet.yonedaEquiv a))) ≫
          (SSet.mapHomotopyCategory (L ≫ G)).map (HomotopyCategory.homMk eA) :=
      adj.unit.naturality (HomotopyCategory.homMk eA)
    have heA_iso : IsIso (HomotopyCategory.homMk eA) := by
      have : IsIso (HomotopyCategory.homMk eA ≫
          adj.unit.app (HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv a)))) :=
        hnat.symm ▸ inferInstance
      exact IsIso.of_isIso_comp_right (HomotopyCategory.homMk eA)
        (adj.unit.app (HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv a))))
    have hColim1 := (colimitCones_iff_of_apexEquivalence W heA_iso).1 (by rwa [hW₀])
    rwa [hW₁] at hColim1
  exact ⟨hGcont, hLcont, hLcont.comp_functor hGcont⟩

/-- **HTT Proposition 5.5.4.2(3), `(iii) ⇒ (ii)`.** If `X` is `κ₀`-accessible and admits small
colimits, `L ⊣ G` is a localization, and there exists a small subset `S₀ ⊆ invertedArrows L`
such that every `S₀`-local object is `invertedArrows L`-local, then there exists a regular
cardinal `κ ≥ κ₀` at which `G`, `L`, and `L ≫ G` are all small `κ`-continuous. -/
theorem isSmallKappaContinuous_of_smallLocalGenerators [UnivLE.{w, u}]
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {κ₀ : Cardinal.{w}} (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    {S₀ : Set ((Δ[1] : SSet.{u}) ⟶ X)} [Small.{w} S₀]
    (hSub : S₀ ⊆ invertedArrows L)
    (hLocal : ∀ z : X _⦋0⦌, IsLocal S₀ z → IsLocal (invertedArrows L) z) :
    ∃ κ : Cardinal.{w}, κ₀ ≤ κ ∧
      IsSmallKappaContinuous.{u, w, w} G κ ∧
      IsSmallKappaContinuous.{u, w, w} L κ ∧
      IsSmallKappaContinuous.{u, w, w} (L ≫ G) κ := by
  let endpoints : S₀ ⊕ S₀ → X _⦋0⦌ := Sum.elim (fun s ↦ edgeSource s.1) (fun s ↦ edgeTarget s.1)
  obtain ⟨κ, hκ₀_le, hκ_reg, hComp⟩ :=
    exists_forall_isKappaCompactObject_of_small hAcc endpoints
  refine ⟨κ, hκ₀_le, isSmallKappaContinuous_of_localObjects_stable hAdj hG hColim hκ_reg ?_⟩
  intro K _ hK c hc hBase
  apply hLocal
  intro s hs
  exact isLocal_colimitApex_of_isKappaCompactObject
    (hComp (Sum.inl ⟨s, hs⟩)) (hComp (Sum.inr ⟨s, hs⟩)) hK c hc
    (fun k ↦ hBase k s (hSub hs))

/-- A localization of an accessible quasicategory with small colimits whose inverted arrows
form a strongly saturated class of small generation is accessible (`G`, `L`, and `L ≫ G` are
all small `κ`-continuous for some regular cardinal `κ`). -/
theorem isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated [UnivLE.{w, u}]
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {κ₀ : Cardinal.{w}} (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ₀)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hGen : IsSmallGeneratedStronglySaturated.{u, w} (invertedArrows L)) :
    ∃ κ : Cardinal.{w}, κ₀ ≤ κ ∧
      IsSmallKappaContinuous.{u, w, w} G κ ∧
      IsSmallKappaContinuous.{u, w, w} L κ ∧
      IsSmallKappaContinuous.{u, w, w} (L ≫ G) κ := by
  obtain ⟨S₀, hSmall, hSub, hClos⟩ := hGen
  let : Small.{w} S₀ := hSmall
  exact isSmallKappaContinuous_of_smallLocalGenerators hAdj hG hAcc hColim hSub
    (fun z hz ↦ (isLocal_iff_of_stronglySaturatedClosure_eq hColim hSub hClos z).2 hz)

/-- Converting `IsSmallKappaContinuous` to `IsKappaContinuousOfSize` (as used in
`IsInfinityTopos`). -/
theorem IsSmallKappaContinuous.toIsKappaContinuousOfSize {C D : SSet.{u}} {F : C ⟶ D}
    {κ : Cardinal.{w}} (h : IsSmallKappaContinuous.{u, w, w} F κ) :
    IsKappaContinuousOfSize.{w, u} F κ where
  sourceQuasicategory := h.domain.quasicategory
  targetQuasicategory := h.codomain
  isRegular := h.domain.isRegular
  exists_colimit hK d := h.domain.exists_colimit hK d
  preserves_colimit hK c hc := h.preserves_colimit hK c hc

end

end HigherToposTheory
