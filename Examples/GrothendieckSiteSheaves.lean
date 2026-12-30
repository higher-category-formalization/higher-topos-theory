module

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
import HigherToposTheory.Chapter7.ClosedComplementLocality
import Mathlib.CategoryTheory.Sites.Spaces

/-!
# Concrete positive and negative examples for Grothendieck site sheaves (HTT 6.2.2.6)

Three concrete sites exercising `HigherToposTheory.Chapter6.GrothendieckSiteSheaves`:

1. **Trivial topology** on any small ∞-category `C`: every presheaf (including `ofSieve ⊥` and
   every representable `j(c)`) is a sheaf, and `SiteSheaves.sheavesOnSite (trivialInfinityGrothendieckTopology C) = ⊤`.
2. **Open-cover topology** on the nerve of `Opens T` for any topological space `T` (in particular
   the one-point space `PUnit`):
   - **Positive witnesses**: both the terminal presheaf `ofSieve ⊤` and the initial sheaf
     `emptyCoverSheaf (opensTopology T)` (`*` on `∅`, `∅` on nonempty opens) are sheaves.
   - **Negative witness**: the empty presheaf `ofSieve ⊥` is **not** a sheaf, because `∅` is
     covered by the empty sieve; hence `SiteSheaves.sheavesOnSite (opensTopology T) ≠ ⊤`.
3. **Dense topology** on `nerve (Fin 2)` (`0 ≤ 1`), where **no** object is covered by the empty
   sieve, while `1` is covered by the non-empty proper principal sieve `{0 ≤ 1}`:
   - **Genuine covering monomorphism**: `yonedaArrow (0 ≤ 1) : j(0) ⟶ j(1)` is a monomorphism in
     `presheaves (nerve (Fin 2))` belonging to `SiteSheaves.coveringSubobjectMaps denseTopology`.
   - **Positive witnesses**: both `ofSieve ⊥` (empty everywhere) and `ofSieve ⊤` (point everywhere)
     are sheaves for `denseTopology`.
   - **Negative witness**: `ofSieve zeroSieve` (value `*` at `0`, `∅` at `1`) is **not** a sheaf
     for `denseTopology`, witnessed directly by `yonedaArrow (0 ≤ 1)`; hence
     `SiteSheaves.sheavesOnSite denseTopology ≠ ⊤`.
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.GrothendieckSiteSheaves
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.Examples.GrothendieckSiteSheaves

/-! ### Example 1: Trivial Grothendieck topology -/

/-- For the trivial topology on any small ∞-category `C`, the empty presheaf is a sheaf. -/
theorem isSheaf_trivial_ofSieve_bot (C : SSet.{u}) [C.Quasicategory] :
    IsSheaf (trivialInfinityGrothendieckTopology C) (presheaves.ofSieve (⊥ : InfinitySieve C)) :=
  isSheaf_trivial _

/-- For the trivial topology on any small ∞-category `C`, every representable presheaf is a
sheaf. -/
theorem isSheaf_trivial_printedYonedaVertex (C : SSet.{u}) [C.Quasicategory] (c : C _⦋0⦌) :
    IsSheaf (trivialInfinityGrothendieckTopology C) (printedYonedaVertex c) :=
  isSheaf_trivial _

/-- For the trivial topology, `Shv(C) = P(C)` as subcomplexes of `presheaves C`. -/
theorem sheavesOnSite_trivial_eq_top (C : SSet.{u}) [C.Quasicategory] :
    SiteSheaves.sheavesOnSite (trivialInfinityGrothendieckTopology C) = ⊤ :=
  sheavesOnSite_trivial

/-! ### Example 2: Open-cover topology on `nerve (Opens T)` -/

/-- The open-cover ∞-Grothendieck topology on `nerve (Opens T)`. -/
noncomputable abbrev opensTopology (T : Type u) [TopologicalSpace T] :
    InfinityGrothendieckTopology (nerve (Opens T)) :=
  (infinityGrothendieckTopologyNerveEquiv (Opens T)).symm (Opens.grothendieckTopology T)

/-- Positive witness: the terminal presheaf `ofSieve ⊤` is a sheaf for `opensTopology T`. -/
theorem isSheaf_opens_ofSieve_top (T : Type u) [TopologicalSpace T] :
    IsSheaf (opensTopology T) (presheaves.ofSieve (⊤ : InfinitySieve (nerve (Opens T)))) :=
  isSheaf_ofSieve_top (opensTopology T)

/-- Positive witness: the initial sheaf `emptyCoverSheaf (opensTopology T)` is a sheaf for
`opensTopology T`. -/
theorem isSheaf_opens_emptyCoverSheaf (T : Type u) [TopologicalSpace T] :
    IsSheaf (opensTopology T) (SiteSheaves.emptyCoverSheaf (opensTopology T)).val :=
  (mem_sheavesOnSite_iff_isSheaf (opensTopology T) _).1
    (SiteSheaves.emptyCoverSheaf (opensTopology T)).property

private theorem not_isWeaklyContractible_emptySpace :
    ¬ IsWeaklyContractible presheaves.emptySpace.{u}.obj := by
  intro hContr
  let : presheaves.emptySpace.{u}.obj.KanComplex := presheaves.emptySpace.{u}.property
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hInv : HasSimplicialHomotopyInverse
      (stdSimplex.isTerminalObj₀.from presheaves.emptySpace.{u}.obj) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hContr)
  obtain ⟨g, -, -⟩ := hInv
  exact PEmpty.elim (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

/-- Negative witness: the empty presheaf `ofSieve ⊥` is **not** a sheaf for `opensTopology T`,
because the empty open set `⊥` is covered by the empty sieve. -/
theorem not_isSheaf_opens_ofSieve_bot (T : Type u) [TopologicalSpace T] :
    ¬ IsSheaf (opensTopology T) (presheaves.ofSieve (⊥ : InfinitySieve (nerve (Opens T)))) := by
  intro hSheaf
  have hBotCover :
      (⊥ : ObjectSieve (ComposableArrows.mk₀ (⊥ : Opens T) : (nerve (Opens T)) _⦋0⦌)) ∈
        (opensTopology T).sieves (ComposableArrows.mk₀ (⊥ : Opens T)) := by
    have hMem : (SiteSheaves.emptyCoverSieve (opensTopology T)).obj
        (HomotopyCategory.mk (ComposableArrows.mk₀ (⊥ : Opens T) : (nerve (Opens T)) _⦋0⦌)) := by
      rw [SiteSheaves.emptyCoverSieve_nerve_iff]
      intro x hx
      exact hx.elim
    exact (SiteSheaves.emptyCoverSieve_obj_mk (opensTopology T) _).1 hMem
  have hContr := SiteSheaves.isWeaklyContractible_kanValue_of_isLocal
    (J := opensTopology T) (W := SiteSheaves.coveringSubobjectMaps (opensTopology T))
    (fun c hc ↦ by
      obtain ⟨w, hMono, hCorr⟩ := SiteSheaves.exists_correspondsToSieve_bot c
      exact ⟨w, ⟨hMono, c, ⊥, hc, hCorr⟩, hCorr⟩)
    hSheaf hBotCover
  rw [presheaves.kanValue_ofSieve] at hContr
  have hNotMem : ¬ (⊥ : InfinitySieve (nerve (Opens T))).obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ (⊥ : Opens T) : (nerve (Opens T)) _⦋0⦌)) :=
    InfinitySieve.bot_obj _
  rw [ite_eq_right hNotMem] at hContr
  exact not_isWeaklyContractible_emptySpace hContr

/-- `Shv(Opens T)` is a strict subcomplex of `P(Opens T)`. -/
theorem sheavesOnSite_opens_ne_top (T : Type u) [TopologicalSpace T] :
    SiteSheaves.sheavesOnSite (opensTopology T) ≠ ⊤ := by
  intro hEq
  apply not_isSheaf_opens_ofSieve_bot T
  rw [← mem_sheavesOnSite_iff_isSheaf, hEq]
  trivial

/-- Concrete specialization on the one-point topological space `PUnit`: `emptyCoverSheaf` is a
sheaf while `ofSieve ⊥` is not. -/
theorem opens_punit_separation :
    IsSheaf (opensTopology PUnit.{u + 1})
        (SiteSheaves.emptyCoverSheaf (opensTopology PUnit.{u + 1})).val ∧
      ¬ IsSheaf (opensTopology PUnit.{u + 1})
        (presheaves.ofSieve (⊥ : InfinitySieve (nerve (Opens PUnit.{u + 1})))) :=
  ⟨isSheaf_opens_emptyCoverSheaf PUnit.{u + 1}, not_isSheaf_opens_ofSieve_bot PUnit.{u + 1}⟩

/-! ### Example 3: Dense topology on `nerve (Fin 2)` (no empty covering sieves) -/

/-- The dense Grothendieck topology on the two-element poset `Fin 2` (`0 ≤ 1`): on `0` only the
maximal sieve covers; on `1` any sieve containing `0 ≤ 1` covers. -/
def denseOrdinaryTopology : CategoryTheory.GrothendieckTopology (Fin 2) where
  sieves x := match x with
    | 0 => {S | S = ⊤}
    | 1 => {S | S.arrows (homOfLE (by decide : (0 : Fin 2) ≤ 1))}
  top_mem' x := by fin_cases x <;> trivial
  pullback_stable' {X Y} S f hS := by
    -- Here `f : Y ⟶ X`, `S : Sieve X`, goal `S.pullback f ∈ sieves Y`.
    fin_cases X <;> fin_cases Y
    · change S = ⊤ at hS
      change S.pullback f = ⊤
      rw [hS, Sieve.pullback_top]
    · exact absurd (leOfHom f) (by decide)
    · change S.arrows (homOfLE (by decide : (0 : Fin 2) ≤ 1)) at hS
      change S.pullback f = ⊤
      ext Z g
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change S.arrows (g ≫ f)
      fin_cases Z
      · have hgf : g ≫ f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
        rw [hgf]
        exact hS
      · exact absurd (leOfHom g) (by decide)
    · change S.arrows (homOfLE (by decide : (0 : Fin 2) ≤ 1)) at hS
      change S.arrows (homOfLE (by decide : (0 : Fin 2) ≤ 1) ≫ f)
      have hcomp : homOfLE (by decide : (0 : Fin 2) ≤ 1) ≫ f =
          homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
      rw [hcomp]
      exact hS
  transitive' {X} S hS R hR := by
    fin_cases X
    · change S = ⊤ at hS
      have hid : S.arrows (𝟙 (0 : Fin 2)) := by rw [hS]; trivial
      have h : R.pullback (𝟙 (0 : Fin 2)) = ⊤ := hR hid
      rw [Sieve.pullback_id] at h
      exact h
    · have h01 : S.arrows (homOfLE (by decide : (0 : Fin 2) ≤ 1)) := hS
      have h0 : R.pullback (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = ⊤ := hR h01
      have hid : (R.pullback (homOfLE (by decide : (0 : Fin 2) ≤ 1))).arrows (𝟙 (0 : Fin 2)) := by
        rw [h0]; trivial
      change R.arrows (𝟙 (0 : Fin 2) ≫ homOfLE (by decide : (0 : Fin 2) ≤ 1)) at hid
      rw [Category.id_comp] at hid
      exact hid

/-- The dense ∞-Grothendieck topology on `nerve (Fin 2)`. -/
noncomputable def denseTopology : InfinityGrothendieckTopology (nerve (Fin 2)) :=
  (infinityGrothendieckTopologyNerveEquiv (Fin 2)).symm denseOrdinaryTopology

/-- No object of `nerve (Fin 2)` is covered by the empty sieve in `denseTopology`. -/
theorem not_bot_mem_denseTopology (c : (nerve (Fin 2)) _⦋0⦌) :
    (⊥ : ObjectSieve c) ∉ denseTopology.sieves c := by
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective c
  intro hMem
  have hOrd : (⊥ : Sieve a) ∈ denseOrdinaryTopology a :=
    (SiteSheaves.emptyCoverSieve_nerve_iff denseOrdinaryTopology a).1
      ((SiteSheaves.emptyCoverSieve_obj_mk denseTopology _).2 hMem)
  fin_cases a
  · have hid : (⊥ : Sieve (0 : Fin 2)).arrows (𝟙 (0 : Fin 2)) := by
      rw [hOrd]; trivial
    exact hid
  · exact hOrd

/-- Positive witness: unlike `opensTopology`, the empty presheaf `ofSieve ⊥` **is** a sheaf for
`denseTopology`. -/
theorem isSheaf_dense_ofSieve_bot :
    IsSheaf denseTopology (presheaves.ofSieve (⊥ : InfinitySieve (nerve (Fin 2)))) := by
  have hEmpty : SiteSheaves.emptyCoverSieve denseTopology = ⊥ := by
    ext x
    obtain ⟨c, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    change (SiteSheaves.emptyCoverSieve denseTopology).obj (HomotopyCategory.mk c) ↔ False
    rw [SiteSheaves.emptyCoverSieve_obj_mk]
    exact ⟨not_bot_mem_denseTopology c, False.elim⟩
  have hSheaf : IsSheaf denseTopology (SiteSheaves.emptyCoverSheaf denseTopology).val :=
    (mem_sheavesOnSite_iff_isSheaf denseTopology _).1
      (SiteSheaves.emptyCoverSheaf denseTopology).property
  change IsSheaf denseTopology (presheaves.ofSieve (SiteSheaves.emptyCoverSieve denseTopology)) at hSheaf
  rwa [hEmpty] at hSheaf

/-- Positive witness: the terminal presheaf `ofSieve ⊤` is a sheaf for `denseTopology`. -/
theorem isSheaf_dense_ofSieve_top :
    IsSheaf denseTopology (presheaves.ofSieve (⊤ : InfinitySieve (nerve (Fin 2)))) :=
  isSheaf_ofSieve_top denseTopology

/-- The non-degenerate edge `0 ⟶ 1` in `nerve (Fin 2)`. -/
noncomputable def denseEdge : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem denseEdge_vertex_zero :
    edgeVertex denseEdge 0 = ComposableArrows.mk₀ (0 : Fin 2) := by
  rw [← edge_δ_one]
  change (nerve (Fin 2)).δ 1 (SSet.yonedaEquiv denseEdge) = ComposableArrows.mk₀ 0
  rw [denseEdge, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

private theorem denseEdge_vertex_one :
    edgeVertex denseEdge 1 = ComposableArrows.mk₀ (1 : Fin 2) := by
  rw [← edge_δ_zero]
  change (nerve (Fin 2)).δ 0 (SSet.yonedaEquiv denseEdge) = ComposableArrows.mk₀ 1
  rw [denseEdge, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

private theorem counit_obj_mk₀_fin2 (a : Fin 2) :
    (nerveAdjunction.counit.app (Cat.of (Fin 2))).toFunctor.obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ a : (nerve (Fin 2)) _⦋0⦌)) = a := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveAdjunction.right_triangle_components (Cat.of (Fin 2))) (op ⦋0⦌))
    (ComposableArrows.mk₀ a : (nerve (Fin 2)) _⦋0⦌))
  change (nerveAdjunction.counit.app (Cat.of (Fin 2))).toFunctor.obj
    (nerveEquiv ((nerveAdjunction.unit.app (nerve (Fin 2))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a : (nerve (Fin 2)) _⦋0⦌))) = a at h
  exact (congrArg (nerveAdjunction.counit.app (Cat.of (Fin 2))).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve (Fin 2)) (ComposableArrows.mk₀ a))).symm.trans h

private theorem isTruncatedObject_fin2 (c : (nerve (Fin 2)) _⦋0⦌) :
    IsTruncatedObject (-1) c := by
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective c
  intro x
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hIso := ordinaryNerveRightMappingIso a b
  by_cases hle : a ≤ b
  · refine (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso hIso.hom) (-1)).2 ?_
    have hTerm : IsTerminal (ordinaryNerveHomConstant a b) :=
      Functor.isTerminalConst _ (IsTerminal.ofUniqueHom
        (fun _ ↦ ↾fun _ ↦ ULift.up (homOfLE hle))
        (fun _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          exact congrArg ULift.up (Subsingleton.elim _ _)))
    have : IsIso (stdSimplex.isTerminalObj₀.from (ordinaryNerveHomConstant a b)) :=
      isIso_of_isTerminal hTerm stdSimplex.isTerminalObj₀ _
    have hContr : IsWeaklyContractible (ordinaryNerveHomConstant a b) :=
      simplicialGeometricWeakEquivalences.of_isIso _
    have hNeg2 : IsHomotopyTruncated (-2) (ordinaryNerveHomConstant a b) := by
      simpa only [IsHomotopyTruncated, le_refl, ite_true] using hContr
    exact hNeg2.mono (by decide)
  · change IsHomotopyTruncated (-1) (ordinaryNerveRightMappingSpace a b)
    have hEmpty : IsEmpty ((ordinaryNerveRightMappingSpace a b) _⦋0⦌) :=
      ⟨fun v ↦ hle (leOfHom (hIso.hom.app (op ⦋0⦌) v).down)⟩
    have : (ordinaryNerveRightMappingSpace a b).KanComplex :=
      rightMappingSpace_kanComplex _ _
    exact isHomotopyTruncated_of_isEmpty (by decide)

private theorem isTruncatedObject_printedYonedaVertex_fin2 (c : (nerve (Fin 2)) _⦋0⦌) :
    IsTruncatedObject (-1) (printedYonedaVertex c) := by
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective c
  refine presheaves.isTruncatedObject_of_subterminalValues _ fun x ↦ ?_
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  let ca : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ a
  let cb : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ b
  have := (presheaves.kanValue (C := nerve (Fin 2))
      (printedYonedaVertex cb) ca).property
  by_cases hle : a ≤ b
  · -- When `a ≤ b`, `kanValue (j b) a` is weakly contractible, hence `(-1)`-truncated.
    have hContr : IsWeaklyContractible (presheaves.kanValue (C := nerve (Fin 2))
        (printedYonedaVertex cb) ca).obj := by
      rw [← presheaves.isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff,
        ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
      have : ((SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2)))).Quasicategory :=
        (quasicategory_ulift_iff _).2 inferInstance
      have hTrUlift : IsHomotopyTruncated (-1)
          (HigherToposTheory.rightMappingSpace (C := SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2)))
            (ULift.up ca) (ULift.up cb)) :=
        IsTruncatedObject.uliftFunctor (isTruncatedObject_fin2 cb) (ULift.up ca)
      have hFF := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
        (printedYonedaEmbedding (nerve (Fin 2)))).1
        (printedYonedaEmbedding_isFullyFaithful (nerve (Fin 2)))
        (ULift.up ca) (ULift.up cb)
      have hFFWeq : simplicialGeometricWeakEquivalences
          (HigherToposTheory.rightMappingSpaceMap
            (printedYonedaEmbedding (nerve (Fin 2))) (ULift.up ca) (ULift.up cb)) :=
        simplicialGeometricWeakEquivalences_of_homotopyInverse hFF
      have hTrMap : IsHomotopyTruncated (-1)
          (LeanFormalizations.Quasicategories.rightMappingSpace
            (printedYonedaVertex ca) (printedYonedaVertex cb)) :=
        (isHomotopyTruncated_iff_of_geometricWeakEquivalence
          (simplicialGeometricWeakEquivalences.of_isIso
            (rightMappingSpaceIso (printedYonedaVertex ca) (printedYonedaVertex cb)).hom) (-1)).1
          ((isHomotopyTruncated_iff_of_geometricWeakEquivalence hFFWeq (-1)).1 hTrUlift)
      have : (LeanFormalizations.Quasicategories.rightMappingSpace
          (printedYonedaVertex ca) (printedYonedaVertex cb)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      rcases isHomotopyTruncated_neg_one_iff.1 hTrMap with hInit | hInv
      · exfalso
        obtain ⟨hInit'⟩ := hInit
        let eAB : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) :=
          SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE hle))
        have hSrc : edgeVertex eAB 0 = ca := by
          rw [← edge_δ_one]
          change (nerve (Fin 2)).δ 1 (SSet.yonedaEquiv eAB) = ca
          dsimp only [eAB]
          rw [Equiv.apply_symm_apply]
          exact ComposableArrows.ext₀ rfl
        have hTgt : edgeVertex eAB 1 = cb := by
          rw [← edge_δ_zero]
          change (nerve (Fin 2)).δ 0 (SSet.yonedaEquiv eAB) = cb
          dsimp only [eAB]
          rw [Equiv.apply_symm_apply]
          exact ComposableArrows.ext₀ rfl
        let pt := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
          (printedYonedaVertex ca) (printedYonedaVertex cb)).symm
          ((edgeOfMap (SiteSheaves.yonedaArrow eAB)).ofEq
            (by rw [SiteSheaves.yonedaArrow_vertex, hSrc])
            (by rw [SiteSheaves.yonedaArrow_vertex, hTgt]))
        exact PEmpty.elim ((hInit'.to presheaves.emptySpace.{1}.obj).app (op ⦋0⦌) pt)
      · exact simplicialGeometricWeakEquivalences_of_homotopyInverse hInv
    have hNeg2 : IsHomotopyTruncated (-2) (presheaves.kanValue (C := nerve (Fin 2))
        (printedYonedaVertex cb) ca).obj := by
      let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
      exact isHomotopyTruncated_neg_two_iff.2
        ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
          ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hContr))
    exact hNeg2.mono (by decide)
  · -- When `¬ a ≤ b`, `kanValue (j b) a` is empty, hence `(-1)`-truncated.
    have : IsEmpty ((presheaves.kanValue (C := nerve (Fin 2))
        (printedYonedaVertex cb) ca).obj _⦋0⦌) := by
      refine not_nonempty_iff.1 fun hne ↦ hle ?_
      obtain ⟨g⟩ := (presheaves.nonempty_kanValue_iff_nonempty_edge _ _).1 hne
      obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := nerve (Fin 2))).ordinary
      have : (SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2))).Quasicategory :=
        (quasicategory_ulift_iff _).2 inferInstance
      let xU : (SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2))) _⦋0⦌ := ULift.up ca
      let yU : (SSet.uliftFunctor.{1, 0}.obj (nerve (Fin 2))) _⦋0⦌ := ULift.up cb
      obtain ⟨u, -⟩ := exists_edge_of_homotopyCategory_hom
        (ff.preimage (X := HomotopyCategory.mk xU) (Y := HomotopyCategory.mk yU)
          (HomotopyCategory.homMk g))
      let eDown : (nerve (Fin 2)).Edge ca cb :=
        Edge.mk u.edge.down (congrArg ULift.down u.src_eq) (congrArg ULift.down u.tgt_eq)
      let F := (nerveAdjunction.counit.app (Cat.of (Fin 2))).toFunctor
      have hHom : a ⟶ b :=
        eqToHom (counit_obj_mk₀_fin2 a).symm ≫ F.map (HomotopyCategory.homMk eDown) ≫
          eqToHom (counit_obj_mk₀_fin2 b)
      exact leOfHom hHom
    exact isHomotopyTruncated_of_isEmpty (by decide)

/-- The Yoneda image `j(0 ⟶ 1) : j(0) ⟶ j(1)` is a monomorphism in `presheaves (nerve (Fin 2))`
belonging to `SiteSheaves.coveringSubobjectMaps denseTopology`. -/
theorem yonedaArrow_denseEdge_mem_coveringSubobjectMaps :
    SiteSheaves.yonedaArrow denseEdge ∈ SiteSheaves.coveringSubobjectMaps denseTopology := by
  rw [mem_coveringSubobjectMaps_iff_sieveOfMap]
  have hMono : IsMonomorphism (edgeOfMap (SiteSheaves.yonedaArrow denseEdge)) := by
    have hSrc : IsTruncatedObject (-1) (edgeVertex (SiteSheaves.yonedaArrow denseEdge) 0) := by
      rw [SiteSheaves.yonedaArrow_vertex]
      exact isTruncatedObject_printedYonedaVertex_fin2 _
    have hTgt : IsTruncatedObject (-1) (edgeVertex (SiteSheaves.yonedaArrow denseEdge) 1) := by
      rw [SiteSheaves.yonedaArrow_vertex]
      exact isTruncatedObject_printedYonedaVertex_fin2 _
    exact (isTruncatedObject_source_iff_isTruncatedMorphism hTgt
      (edgeOfMap (SiteSheaves.yonedaArrow denseEdge))).1 hSrc
  let c₁ : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ (1 : Fin 2)
  refine ⟨hMono, c₁, by rw [SiteSheaves.yonedaArrow_vertex, denseEdge_vertex_one], ?_⟩
  let e : (nerve (Fin 2)).HomotopyCategory ≌ Fin 2 :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of (Fin 2))))
  let R : ObjectSieve c₁ := sieveOfMap c₁ (SiteSheaves.yonedaArrow denseEdge)
    (by rw [SiteSheaves.yonedaArrow_vertex, denseEdge_vertex_one])
  let S : Sieve (HomotopyCategory.mk c₁) := (sieveEquivObjectSieve c₁).symm R
  have hMemOfEq : ∀ {x : Fin 2} (hx : x = 1) (T : Sieve x),
      T.arrows (homOfLE (by omega : (0 : Fin 2) ≤ x)) → T ∈ denseOrdinaryTopology x := by
    rintro _ rfl T hT
    exact hT
  have hMem : Sieve.functorPullback e.inverse
      (S.pullback (e.unitInv.app (HomotopyCategory.mk c₁))) ∈
      denseOrdinaryTopology (e.functor.obj (HomotopyCategory.mk c₁)) := by
    refine hMemOfEq (counit_obj_mk₀_fin2 1) _ ?_
    change S.arrows
      (e.inverse.map (homOfLE (by omega : (0 : Fin 2) ≤ e.functor.obj (HomotopyCategory.mk c₁))) ≫
        e.unitInv.app (HomotopyCategory.mk c₁))
    have hIso0 : HomotopyCategory.mk (ComposableArrows.mk₀ (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌) ≅
        e.inverse.obj 0 :=
      (e.unitIso.app (HomotopyCategory.mk (ComposableArrows.mk₀ (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌))) ≪≫
        e.inverse.mapIso (eqToIso (counit_obj_mk₀_fin2 0))
    have hMemEdge :
        S.arrows (HomotopyCategory.homMk ((edgeOfMap denseEdge).ofEq denseEdge_vertex_zero
            denseEdge_vertex_one)) := by
      let v : (simplicialOvercategory (SSet.const c₁ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌ :=
        (simplicialOvercategoryVertexEquiv _).symm
          ⟨(simplicialJoinStdIso 0 0).hom ≫ denseEdge, by
            have h : simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
                stdSimplex.δ (0 : Fin 2) := by
              rw [simplicialJoinStdIso_inr 0 0]
              change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
              congr 1; ext i; fin_cases i; rfl
            rw [← Category.assoc, h, edgeVertex_δ_zero, denseEdge_vertex_one]⟩
      have hvEdge : overVertexEdge c₁ v = denseEdge := by
        rw [overVertexEdge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
      have hvMem : R.obj (HomotopyCategory.mk v) := by
        refine (sieveOfMap_yonedaArrow denseEdge denseEdge_vertex_one v).2 ?_
        have aux : ∀ (f₁ f₂ : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2))
            (hf₁ : edgeVertex f₁ 1 = c₁) (hf₂ : edgeVertex f₂ 1 = c₁), f₁ = f₂ →
            ∃ h : HomotopyCategory.mk (edgeVertex f₁ 0) ⟶ HomotopyCategory.mk (edgeVertex f₂ 0),
              h ≫ HomotopyCategory.homMk ((edgeOfMap f₂).ofEq rfl hf₂) =
                HomotopyCategory.homMk ((edgeOfMap f₁).ofEq rfl hf₁) := by
          rintro f _ hf₁ hf₂ rfl
          exact ⟨𝟙 _, Category.id_comp _⟩
        exact aux (overVertexEdge c₁ v) denseEdge (overVertexEdge_target c₁ v)
          denseEdge_vertex_one hvEdge
      have hMap : (sieveEquivObjectSieve c₁) S = R := OrderIso.apply_symm_apply _ _
      rw [← hMap] at hvMem
      change S.arrows (HomotopyCategory.homMk (overVertexEdgeStruct c₁ v)) at hvMem
      have hSrcEq : (simplicialOvercategoryProjection (SSet.const c₁)).app (op ⦋0⦌) v =
          ComposableArrows.mk₀ (0 : Fin 2) := by
        rw [← overVertexEdge_source, hvEdge, denseEdge_vertex_zero]
      have hEqHom : HomotopyCategory.homMk ((edgeOfMap denseEdge).ofEq denseEdge_vertex_zero
          denseEdge_vertex_one) =
        eqToHom (congrArg HomotopyCategory.mk hSrcEq.symm) ≫
          HomotopyCategory.homMk (overVertexEdgeStruct c₁ v) := by
        have aux : ∀ {a : (nerve (Fin 2)) _⦋0⦌} (ha : a = ComposableArrows.mk₀ (0 : Fin 2))
            (e₁ : (nerve (Fin 2)).Edge a c₁)
            (e₂ : (nerve (Fin 2)).Edge (ComposableArrows.mk₀ (0 : Fin 2)) c₁),
            e₁.edge = e₂.edge →
            HomotopyCategory.homMk e₂ = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
              HomotopyCategory.homMk e₁ := by
          rintro _ rfl e₁ e₂ he
          rw [Edge.ext he, eqToHom_refl, Category.id_comp]
        exact aux hSrcEq _ _ (congrArg SSet.yonedaEquiv hvEdge)
      rw [hEqHom]
      exact Sieve.downward_closed _ hvMem _
    have hThin : e.inverse.map (homOfLE (by omega : (0 : Fin 2) ≤ e.functor.obj (HomotopyCategory.mk c₁))) ≫
        e.unitInv.app (HomotopyCategory.mk c₁) =
      hIso0.inv ≫ HomotopyCategory.homMk ((edgeOfMap denseEdge).ofEq denseEdge_vertex_zero
        denseEdge_vertex_one) := by
      apply e.functor.map_injective
      exact Subsingleton.elim _ _
    rw [hThin]
    exact Sieve.downward_closed _ hMemEdge _
  exact hMem

/-- The sieve `{0}` on `nerve (Fin 2)`. -/
noncomputable def zeroSieve : InfinitySieve (nerve (Fin 2)) where
  obj x := nerveEquiv (HomotopyCategory.objEquiv x) = 0
  closed {x y} f hy := by
    let F := (nerveAdjunction.counit.app (Cat.of (Fin 2))).toFunctor
    obtain ⟨u, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective u
    obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective v
    have hHom : a ⟶ b :=
      eqToHom (counit_obj_mk₀_fin2 a).symm ≫ F.map f ≫ eqToHom (counit_obj_mk₀_fin2 b)
    have hle : a ≤ b := leOfHom hHom
    change b = 0 at hy
    change a = 0
    rw [hy] at hle
    exact le_antisymm hle (Fin.zero_le _)

/-- Negative witness (with **no** empty covering sieves): the presheaf `ofSieve zeroSieve` (value
`*` at `0`, `∅` at `1`) is **not** a sheaf for `denseTopology`, witnessed by the non-empty proper
covering monomorphism `j(0 ⟶ 1) : j(0) ⟶ j(1)`. -/
theorem not_isSheaf_dense_ofSieve_zero :
    ¬ IsSheaf denseTopology (presheaves.ofSieve zeroSieve) := by
  intro hSheaf
  have hIso := (isSheaf_iff_nativePrecomposition denseTopology _).1 hSheaf
    (SiteSheaves.yonedaArrow denseEdge) yonedaArrow_denseEdge_mem_coveringSubobjectMaps
  let p := leftJoinExtensionsProjection
    (SSet.const (X := (Δ[0] : SSet.{1})) (presheaves.ofSieve zeroSieve))
  let hp := rightFibrations_leftJoinExtensionsProjection
    (SSet.const (X := (Δ[0] : SSet.{1})) (presheaves.ofSieve zeroSieve))
  obtain ⟨g, -⟩ := Quot.mk_surjective
    (inv (LocalEquivalences.nativePrecomposition (presheaves.ofSieve zeroSieve)
      (SiteSheaves.yonedaArrow denseEdge)))
  have h0Mem : zeroSieve.obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)) := rfl
  have h0Nonempty : Nonempty ((presheaves.kanValue (presheaves.ofSieve zeroSieve)
      (ComposableArrows.mk₀ (0 : Fin 2))).obj _⦋0⦌) :=
    SiteSheaves.nonempty_kanValue_ofSieve_iff.2 h0Mem
  obtain ⟨e0⟩ := (presheaves.nonempty_kanValue_iff_nonempty_edge _ _).1 h0Nonempty
  have hv0 : edgeVertex (SiteSheaves.yonedaArrow denseEdge) 0 =
      printedYonedaVertex (ComposableArrows.mk₀ (0 : Fin 2)) := by
    rw [SiteSheaves.yonedaArrow_vertex, denseEdge_vertex_zero]
  have hv1 : edgeVertex (SiteSheaves.yonedaArrow denseEdge) 1 =
      printedYonedaVertex (ComposableArrows.mk₀ (1 : Fin 2)) := by
    rw [SiteSheaves.yonedaArrow_vertex, denseEdge_vertex_one]
  let pt0 : (KanHomotopyCategory.rightVertexFiber p hp
      (stdSimplex.δ (1 : Fin 2) ≫ SiteSheaves.yonedaArrow denseEdge)).obj _⦋0⦌ := by
    rw [edgeVertex_δ_one, hv0]
    exact (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _).symm e0
  have hpt1 := g.app (op ⦋0⦌) pt0
  rw [edgeVertex_δ_zero, hv1] at hpt1
  let e1 := (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _) hpt1
  have h1Nonempty : Nonempty ((presheaves.kanValue (presheaves.ofSieve zeroSieve)
      (ComposableArrows.mk₀ (1 : Fin 2))).obj _⦋0⦌) :=
    (presheaves.nonempty_kanValue_iff_nonempty_edge _ _).2 ⟨e1⟩
  have h1Mem : zeroSieve.obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ (1 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)) :=
    SiteSheaves.nonempty_kanValue_ofSieve_iff.1 h1Nonempty
  change (1 : Fin 2) = 0 at h1Mem
  exact absurd h1Mem (by decide)

/-- `Shv(Fin 2, denseTopology)` is a strict subcomplex of `P(nerve (Fin 2))`. -/
theorem sheavesOnSite_dense_ne_top : SiteSheaves.sheavesOnSite denseTopology ≠ ⊤ := by
  intro hEq
  apply not_isSheaf_dense_ofSieve_zero
  rw [← mem_sheavesOnSite_iff_isSheaf, hEq]
  trivial

end HigherToposTheory.Examples.GrothendieckSiteSheaves
