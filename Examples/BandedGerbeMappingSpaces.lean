module

import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import Mathlib.Data.ZMod.Basic
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Moving witnesses for `BandedGerbeMappingSpaces` (HTT Lemma 7.2.2.24)

Concrete moving (non-final, multi-component, non-skeletal) witnesses exercising
`HigherToposTheory.Chapter7.BandedGerbeMappingSpaces`:

1. **Multi-component discrete mapping space in `N(B(ℤ/2))` (Section 1)**:
   For the nontrivial connected groupoid `SingleObj (Multiplicative (ZMod 2))`,
   `leftMappingSpace starZ2 starZ2` is `0`-truncated (`isHomotopyTruncated_zero_leftMappingSpace_nerve`),
   its `π₀` has two distinct path components corresponding to `0 ≠ 1` in `ℤ/2` via
   `leftMappingSpaceComponentsEquiv`, and each individual path component is contractible
   (`rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero`).
2. **Moving `1`-gerbe `B(ℤ/2)` and nontrivial discrete `xBool` in `spaces.{0}` (Section 3)**:
   In the genuine `∞`-topos `spaces.{0}`, `xB2 = B(ℤ/2)` is a non-final, non-`0`-truncated
   `1`-gerbe (`IsGerbe 1 xB2`), and `xBool` is a two-point discrete object with two distinct
   endomorphisms `𝟙` and `swap` in `h(spaces.{0})`. On the binary product `xB2 × xBool` in
   `spaces.{0}`, `isNConnective_one_snd_of_isNConnectiveObject_one` shows `π₂ : xB2 × xBool ⟶ xBool`
   is `1`-connective, `constantSliceHomEquiv` identifies endomorphisms of `xB2 × xBool` over `xB2`
   with endomorphisms of `xBool`, and `constantSliceEnd_eq_id_iff` strictly separates the identity
   slice endomorphism from the non-identity swap endomorphism (computed explicitly via
   `exists_section_of_product_snd` and `constantSliceHomEquiv_eq_of_section` along `1 ⟶ B(ℤ/2)`).
3. **Instantiating HTT Lemma 7.2.2.24 on `B(ℤ/2)` relative to Proposition 7.2.2.12 (Section 4)**:
   On the concrete moving data `(u = basepoint : 1 ⟶ B(ℤ/2), x = B(ℤ/2), A = xBool)` in
   `spaces.{0}`, any `BandedGerbeEMInput` into `Grp(Disc(spaces.{0}))` satisfies
   `hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp`, proving that precomposition with
   `basepoint` restricted to the identity-band summand `Map^φ(B(ℤ/2), B(ℤ/2))` is a simplicial
   homotopy equivalence onto `Map(1, B(ℤ/2))`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.UndercategoryMappingFiber
  Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal componentSubcomplex leftMappingSpace
    leftMappingSpace_kanComplex)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.BandedGerbeMappingSpaces

noncomputable section

/-! ### 1. Multi-component discrete mapping space in `N(B(ℤ/2))` -/

/-- The multiplicative group `ℤ/2`. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The unique vertex of `nerve (SingleObj Z2)`. -/
abbrev starZ2 : (nerve (SingleObj Z2)) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star Z2)

/-- `leftMappingSpace starZ2 starZ2` in `nerve (SingleObj Z2)` is `0`-truncated, has two distinct
path components (corresponding to `1 ≠ ofAdd 1` in `ℤ/2`), and every component subcomplex is
contractible (lifts against all monomorphisms). -/
theorem witness_nerveZ2_mappingSpace :
    IsHomotopyTruncated 0 (leftMappingSpace starZ2 starZ2) ∧
      ∃ c₀ c₁ : π₀ (leftMappingSpace starZ2 starZ2),
        c₀ ≠ c₁ ∧
          (monomorphisms SSet.{0}).rlp
            (terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex
              (X := leftMappingSpace starZ2 starZ2) (· = c₀) : SSet.{0})) ∧
          (monomorphisms SSet.{0}).rlp
            (terminal.from (LeanFormalizations.Quasicategories.componentSubcomplex
              (X := leftMappingSpace starZ2 starZ2) (· = c₁) : SSet.{0})) := by
  have : (leftMappingSpace starZ2 starZ2).KanComplex := leftMappingSpace_kanComplex starZ2 starZ2
  have htrunc : IsHomotopyTruncated 0 (leftMappingSpace starZ2 starZ2) :=
    isHomotopyTruncated_zero_leftMappingSpace_nerve starZ2 starZ2
  let E := nerveHomotopyEquiv (SingleObj Z2)
  let e := leftMappingSpaceComponentsEquiv (C := nerve (SingleObj Z2)) starZ2 starZ2
  let x := HomotopyCategory.mk starZ2
  let g₀ : E.functor.obj x ⟶ E.functor.obj x := (1 : Z2)
  let g₁ : E.functor.obj x ⟶ E.functor.obj x := (Multiplicative.ofAdd (1 : ZMod 2) : Z2)
  let m₀ : x ⟶ x := E.unitIso.hom.app x ≫ E.inverse.map g₀ ≫ E.unitIso.inv.app x
  let m₁ : x ⟶ x := E.unitIso.hom.app x ≫ E.inverse.map g₁ ≫ E.unitIso.inv.app x
  let c₀ := e.symm m₀
  let c₁ := e.symm m₁
  refine ⟨htrunc, c₀, c₁, ?_,
    rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero htrunc c₀,
    rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero htrunc c₁⟩
  intro h
  have hm : m₀ = m₁ := e.symm.injective h
  have hinv : E.inverse.map g₀ = E.inverse.map g₁ := by
    have h1 := congrArg (fun f ↦ E.unitIso.inv.app x ≫ f ≫ E.unitIso.hom.app x) hm
    simp only [m₀, m₁, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
      Functor.comp_obj, Category.comp_id] at h1
    exact h1
  have hg : g₀ = g₁ := E.inverse.map_injective hinv
  have hZ2 : (1 : Z2) = Multiplicative.ofAdd (1 : ZMod 2) := hg
  have hadd : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd hZ2
  exact absurd hadd (by decide)

/-! ### 2. Moving `1`-gerbe `B(ℤ/2)` and nontrivial discrete `xBool` in `spaces.{0}` -/

/-- The swap involution `false ↔ true` on the two-point discrete Kan complex `discBool`. -/
def swapBool : discBool ⟶ discBool :=
  (Functor.const _).map (TypeCat.ofHom (fun b : Bool ↦ !b))

/-- `xB2 = B(ℤ/2)` is a `1`-gerbe in `spaces.{0}`. -/
theorem isGerbe_one_xB2 : IsGerbe 1 xB2 :=
  ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff (spacesEdge basepoint)).1
    isEilenbergMacLaneObject_pointedB2).2

/-- `xBool` is `0`-truncated (discrete) in `spaces.{0}`. -/
theorem isTruncatedObject_zero_xBool : IsTruncatedObject 0 xBool :=
  isTruncatedObject_ofKan_discreteKan Bool

/-- The swap morphism `swapBool` is not homotopic to the identity in `spaces.{0}`. -/
theorem homMk_swapBool_ne_id :
    homMk (spacesEdge swapBool) ≠ 𝟙 (HomotopyCategory.mk xBool) := by
  intro h
  have hπ₀ := congrArg spacesπ₀.map h
  rw [spacesπ₀_map_spacesEdge, spacesπ₀.map_id] at hπ₀
  have hpt : SSet.mapπ₀ swapBool (SSet.π₀.mk false) = SSet.π₀.mk false :=
    ConcreteCategory.congr_hom hπ₀ (SSet.π₀.mk false)
  have hlift := congrArg (SSet.π₀.lift (X := discBool) (fun b : Bool ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hpt
  exact Bool.false_ne_true hlift.symm

/-- Helper: extract an edge leg from a cone `q : Δ[0] ⋆ S ⟶ C`. -/
private theorem exists_edge_leg {C S : SSet.{1}} {p : S ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{1}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = p)
    (i : (Δ[0] : SSet.{1}) ⟶ S) {z : C _⦋0⦌} (hi : i ≫ p = SSet.const z) :
    ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) S ≫ q)) z,
      SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ i) ≫ q := by
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) := by
    rw [← sourcePoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) := by
    rw [← targetPoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
  refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ i) ≫ q)) ?_ ?_,
      Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₁, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₀, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, hq, hi, SSet.yonedaEquiv_const]

/-- **Moving `1`-connectivity rigidity witness on `B(ℤ/2) × xBool` in `spaces.{0}`.**
On the genuine `1`-gerbe `xB2 = B(ℤ/2)` (which is neither final nor `0`-truncated) and the
two-point discrete object `xBool`, the binary product `xB2 × xBool` exists in `spaces.{0}`, its
second projection `π₂ : xB2 × xBool ⟶ xBool` is `1`-connective, and `constantSliceEnd_eq_id_iff`
strictly separates the identity endomorphism of `xB2 × xBool` over `xB2` from the non-identity
swap endomorphism `α_swap` (which is also computed by restriction along the basepoint section
`1 ⟶ B(ℤ/2)`). -/
theorem witness_spaces_B2_connectivityRigidity :
    ¬ IsFinal spaces.{0} xB2 ∧
      ¬ IsTruncatedObject 0 xB2 ∧
      IsGerbe 1 xB2 ∧
      ∃ (qA : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0})
        (hqA : simplicialJoinInr _ _ ≫ qA =
          coprod.desc (SSet.const xB2) (SSet.const xBool))
        (hlimA : IsLimitDiagram qA)
        (πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA)) xB2)
        (πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA)) xBool)
        (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qA)
        (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qA),
        let : (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
          quasicategory_simplicialOvercategory _
        IsNConnective 1 πA₂ ∧
        ∃ (α_swap : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶
            HomotopyCategory.mk (overcategoryVertex πA₁)),
          α_swap ≠ 𝟙 _ ∧
            constantSliceHomEquiv isInfinityTopos_spaces.{0}
              (isNConnectiveObject_one_of_isGerbe_succ isGerbe_one_xB2)
              isTruncatedObject_zero_xBool hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ α_swap =
              homMk (spacesEdge swapBool) ∧
            ∃ (s : HomotopyCategory.mk xBool ⟶
                HomotopyCategory.mk (SSet.yonedaEquiv
                  (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA))),
              s ≫ homMk πA₂ = 𝟙 _ ∧
                s ≫ sliceSourceHom α_swap ≫ homMk πA₂ = homMk (spacesEdge swapBool) := by
  have hC := isInfinityTopos_spaces.{0}.connectivityAmbient
  have : (twoPoints : SSet.{1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨qA, hqA, hlimA⟩ := hC.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const xB2) (SSet.const xBool))
  obtain ⟨πA₁, hA₁⟩ := exists_edge_leg qA hqA coprod.inl (coprod.inl_desc _ _)
  obtain ⟨πA₂, hA₂⟩ := exists_edge_leg qA hqA coprod.inr (coprod.inr_desc _ _)
  let : (simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h1conn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) xB2 :=
    isNConnectiveObject_one_of_isGerbe_succ isGerbe_one_xB2
  have hπ₂ : IsNConnective 1 πA₂ :=
    isNConnective_one_snd_of_isNConnectiveObject_one isInfinityTopos_spaces.{0}
      h1conn hqA hlimA hA₁ hA₂
  let eEquiv := constantSliceHomEquiv isInfinityTopos_spaces.{0} h1conn
    isTruncatedObject_zero_xBool hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂
  let α_swap := eEquiv.symm (homMk (spacesEdge swapBool))
  have hα_val : eEquiv α_swap = homMk (spacesEdge swapBool) := eEquiv.apply_symm_apply _
  have hα_ne : α_swap ≠ 𝟙 _ := by
    rw [Ne, constantSliceEnd_eq_id_iff isInfinityTopos_spaces.{0} h1conn
      isTruncatedObject_zero_xBool hqA hlimA hA₁ hA₂]
    change eEquiv α_swap ≠ 𝟙 _
    rw [hα_val]
    exact homMk_swapBool_ne_id
  -- Construct a section `s : xBool ⟶ xB2 × xBool` from the basepoint `1 ⟶ B(ℤ/2)`.
  obtain ⟨s, _, hs⟩ := exists_section_of_product_snd hqA hlimA hA₁ hA₂
    (spacesEdge (toPt discBool ≫ basepoint))
  have hs_eval : s ≫ sliceSourceHom α_swap ≫ homMk πA₂ = homMk (spacesEdge swapBool) := by
    rw [← constantSliceHomEquiv_eq_of_section isInfinityTopos_spaces.{0} h1conn
      isTruncatedObject_zero_xBool hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ s hs α_swap]
    exact hα_val
  exact ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2, isGerbe_one_xB2,
    qA, hqA, hlimA, πA₁, πA₂, hA₁, hA₂, hπ₂, α_swap, hα_ne, hα_val, s, hs, hs_eval⟩

/-! ### 3. Instantiating HTT Lemma 7.2.2.24 on `B(ℤ/2)` in `spaces.{0}` -/

/-- The basepoint arrow `u : ArrowShape ⟶ spaces.{0}` for `1 ⟶ B(ℤ/2)`. -/
def basepointArrowB2 : ArrowShape.{1} ⟶ spaces.{0} :=
  arrowCone (SSet.yonedaEquiv.symm (spacesEdge basepoint).edge)

theorem isFinal_source_basepointArrowB2 :
    IsFinal spaces.{0} (SSet.yonedaEquiv (sourcePoint ≫ basepointArrowB2)) := by
  have h : SSet.yonedaEquiv (sourcePoint ≫ basepointArrowB2) = spaces.ofKan (KanCat.of pt) := by
    unfold basepointArrowB2 arrowCone
    rw [← Category.assoc, sourcePoint_arrowShapeIso, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact (spacesEdge basepoint).src_eq
  rw [h]
  exact isFinal_pt

theorem isGerbe_target_basepointArrowB2 :
    IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)) := by
  have h : SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2) = xB2 := by
    unfold basepointArrowB2 arrowCone
    rw [← Category.assoc, targetPoint_arrowShapeIso, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact (spacesEdge basepoint).tgt_eq
  rw [h]
  exact isGerbe_one_xB2

/-- `xBool` viewed as a `0`-simplex of `truncatedObjects 0 spaces.{0}`. -/
def discreteXBool : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨xBool, (mem_fullSubcategory_obj_zero _ _).2 isTruncatedObject_zero_xBool⟩

/-- **Instantiating HTT Lemma 7.2.2.24 (`n = 1`, `Grp(Disc(spaces))`) on `B(ℤ/2)`.**
On the moving `1`-gerbe `B(ℤ/2)` with `A = xBool` in `spaces.{0}`, given the Proposition 7.2.2.12(2)
equivalence into `Grp(Disc(spaces.{0}))` (`BandedGerbeEMInput`), precomposition with the basepoint
`1 ⟶ B(ℤ/2)` restricted to the identity-band summand `Map^φ(B(ℤ/2), B(ℤ/2))` is a simplicial
homotopy equivalence onto `Map(1, B(ℤ/2))`. -/
theorem witness_lemma_7_2_2_24_B2
    {qA : simplicialJoin (Δ[0] : SSet.{1}) (twoPoints : SSet.{1}) ⟶ spaces.{0}}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2)))
        (SSet.const discreteXBool.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ basepointArrowB2))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{1}) twoPoints ≫ qA))
      discreteXBool.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ qA) :
    letI : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
      ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    ∀ (inp : BandedGerbeEMInput isInfinityTopos_spaces.{0} 0 basepointArrowB2 xB2
        isFinal_source_basepointArrowB2 isGerbe_target_basepointArrowB2 isGerbe_one_xB2
        discreteXBool hqA hlimA hA₁ hA₂
        (Grp (discreteObjectsCategory spaces.{0}))
        (Grp.forget (discreteObjectsCategory spaces.{0}))),
      HasSimplicialHomotopyInverse
        (summandPrecompositionMap basepointArrowB2 (SSet.const xB2)
          (compositionSummandOfHomPred basepointArrowB2 xB2 inp.homPred)) := by
  let : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  intro inp
  exact hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp isInfinityTopos_spaces.{0}
    basepointArrowB2 xB2 isFinal_source_basepointArrowB2 isGerbe_target_basepointArrowB2
    isGerbe_one_xB2 discreteXBool hqA hlimA hA₁ hA₂ inp

end

end HigherToposTheory.Examples.BandedGerbeMappingSpaces
