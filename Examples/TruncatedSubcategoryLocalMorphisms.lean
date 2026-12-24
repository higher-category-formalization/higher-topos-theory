module

import HigherToposTheory

/-!
# Examples for HTT Proposition 6.4.4.7 (`TruncatedSubcategoryLocalMorphisms`)

Concrete positive and boundary witnesses exercising
`HigherToposTheory.TruncatedSubcategoryLocalMorphisms`:

1. **Positive witnesses on the `∞`-topos of spaces (`spaces.{0}`)**:
   - Locality of `(n - 2)`-truncated morphisms in `τ≤n spaces.{0}` for `n = 0, 1, 2`
     (`proposition_6_4_4_7`), and of all morphisms in `spaces.{0}` (`proposition_6_4_4_7_top`).
   - Sharper `n`-topos locality (`proposition_6_4_4_7_nTopos`): `(-2)`-truncated morphisms in the
     `0`-topos `τ≤(-1) spaces.{0}` and `(-1)`-truncated morphisms in the `1`-topos
     `τ≤0 spaces.{0}` are local.
   - Exact arrow/slice pullback identifications (`truncatedArrowPullbackIso`, `truncatedSliceIso`)
     and HTT Lemma 7.2.1.13 (`categoricalEquivalences_slicePullback_truncated`) on `spaces.{0}`.
2. **Boundary witness 1 (sharpness of `k ≤ m` in domain truncation)**:
   - In `spaces.{0}`, the map `discreteKan Bool ⟶ onePointSpace` is `0`-truncated with
     `(-1)`-truncated codomain `onePointSpace`, yet its domain `discreteKan Bool` is NOT
     `(-1)`-truncated (`m = -1, k = 0`).
3. **Boundary witness 2 (sharpness of `k ≤ m - 1` in locality)**:
   - In the `0`-topos `nerve (Fin 2)` (equivalent to `τ≤(-1) spaces.{0}`), every morphism is
     `(-1)`-truncated, yet `truncatedEdges (nerve (Fin 2)) (-1)` is NOT local (`m = -1, k = -1`):
     the pushout of `(∅ → ∅) → (* → *)` and `(∅ → ∅) → (∅ → *)` in `nerve (Fin 2)` is `* → *`,
     whose eastern comparison square `(∅ → *) → (* → *)` fails to be Cartesian.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite SSet HigherToposTheory
open HigherToposTheory.TruncatedSubcategoryLocalMorphisms
open LeanFormalizations.Quasicategories
  (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.TruncatedSubcategoryLocalMorphisms

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Positive witnesses on `spaces.{0}` -/

/-- `(-2)`-truncated morphisms (equivalences) in `τ≤0 spaces.{0}` are local. -/
example :
    let : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 1}
      (truncatedEdges (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}) (-2)) :=
  proposition_6_4_4_7 isInfinityTopos_spaces.{0} 0

/-- `(-1)`-truncated morphisms (monomorphisms) in `τ≤1 spaces.{0}` are local. -/
example :
    let : (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 1}
      (truncatedEdges (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}) (-1)) :=
  proposition_6_4_4_7 isInfinityTopos_spaces.{0} 1

/-- `0`-truncated morphisms in `τ≤2 spaces.{0}` are local. -/
example :
    let : (truncatedObjects (2 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 1}
      (truncatedEdges (truncatedObjects (2 : ℤ) spaces.{0} : SSet.{1}) 0) :=
  proposition_6_4_4_7 isInfinityTopos_spaces.{0} 2

/-- All morphisms in `spaces.{0}` are local (`n = ∞`). -/
example :
    HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 1} (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0})) :=
  proposition_6_4_4_7_top isInfinityTopos_spaces.{0}

/-- Sharper `1`-topos witness: `(-1)`-truncated morphisms in `τ≤0 spaces.{0}` are local. -/
example :
    let : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 1}
      (truncatedEdges (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}) (-1)) :=
  proposition_6_4_4_7_nTopos isInfinityTopos_spaces.{0} 1

/-- Sharper `0`-topos witness: `(-2)`-truncated morphisms in `τ≤(-1) spaces.{0}` are local. -/
example :
    let : (truncatedObjects (-1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 1}
      (truncatedEdges (truncatedObjects (-1 : ℤ) spaces.{0} : SSet.{1}) (-2)) :=
  proposition_6_4_4_7_nTopos isInfinityTopos_spaces.{0} 0

/-- Exact arrow pullback identification `𝒪^{-1}_{τ≤0 spaces} ≅ 𝒪^{-1}_{spaces} ×_{spaces} τ≤0 spaces`
commuting with target evaluation. -/
example :
    let : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let hLim : AdmitsFiniteColimits spaces.{0}.op :=
      IsInfinityTopos.admitsFiniteColimits_op isInfinityTopos_spaces.{0}
    (truncatedArrowPullbackIso hLim (m := 0) (k := -1) (by decide)).hom ≫
        pullback.snd (truncatedArrowTarget spaces.{0} (-1)) (truncatedObjects 0 spaces.{0}).ι =
      truncatedArrowTarget (truncatedObjects 0 spaces.{0} : SSet.{1}) (-1) :=
  truncatedArrowPullbackIso_hom_snd
    (IsInfinityTopos.admitsFiniteColimits_op isInfinityTopos_spaces.{0}) (by decide)

/-- Exact slice identification `τ≤(-1)((τ≤0 spaces)_{/pt}) ≅ τ≤(-1)(spaces_{/pt})`. -/
example :
    let : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let pt : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}) _⦋0⦌ :=
      ⟨spaces.ofKan onePointSpace.{0},
        (mem_fullSubcategory_obj_zero _ _).2
          (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace.{0}).mono
            (by decide))⟩
    Nonempty
      ((truncatedObjects (-1) (simplicialOvercategory (SSet.const pt :
          (Δ[0] : SSet.{1}) ⟶ (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}))) : SSet.{1}) ≅
        (truncatedObjects (-1) (simplicialOvercategory (SSet.const pt.val :
          (Δ[0] : SSet.{1}) ⟶ spaces.{0})) : SSet.{1})) :=
  ⟨truncatedSliceIso (IsInfinityTopos.admitsFiniteColimits_op isInfinityTopos_spaces.{0})
    (m := 0) (k := -1) (by decide) _⟩

/-- HTT Lemma 7.2.1.13 instantiated on `spaces.{0}` at `m = 0, k = -1`: base change along any
`1`-connective morphism induces a categorical equivalence on `(-1)`-truncated slice objects. -/
example (f : (Δ[1] : SSet.{1}) ⟶ spaces.{0})
    (hf : IsNConnective (connectivityDegreeOfInt 1) (Edge.mk' (SSet.yonedaEquiv f)))
    (g : simplicialOvercategory (edgeEndpointPoint f 1) ⟶
      simplicialOvercategory (edgeEndpointPoint f 0))
    (hg : (slicePullbackCorrespondence f).IsAssociatedRight g) :
    let : (simplicialOvercategory (edgeEndpointPoint f 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint f 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ hTrunc : ∀ x, IsTruncatedObject (-1) x → IsTruncatedObject (-1) (g.app (op ⦋0⦌) x),
      SSet.categoricalEquivalences (truncatedObjectsMap g (-1) hTrunc) :=
  categoricalEquivalences_slicePullback_truncated isInfinityTopos_spaces.{0}
    (m := 0) (k := -1) (by decide) (by decide) (by decide) f hf g hg

/-! ### 2. Boundary witness 1: sharpness of `k ≤ m` in domain truncation -/

/-- At `m = -1, k = 0` in `spaces.{0}`, the map `discreteKan Bool ⟶ discreteKan Unit` is
`0`-truncated with `(-1)`-truncated codomain, yet its domain `discreteKan Bool` is NOT
`(-1)`-truncated. Thus `k ≤ m` in `isTruncatedObject_source_of_isTruncatedMorphism` is sharp. -/
example :
    let u := spaces.ofKan (discreteKan Bool)
    let v := spaces.ofKan (discreteKan Unit)
    let f : Edge u v :=
      (Edge.mk' (discreteSpaces.{0}.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ ()))))).ofEq
        (by
          dsimp only [u]
          rw [← discreteSpaces_vertex Bool]
          have h0 : ((nerve (Type 0)).map (SimplexCategory.δ (1 : Fin 2)).op)
              (ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ ()))) =
              nerveEquiv.symm Bool := ComposableArrows.ext₀ rfl
          rw [← h0]
          exact (ConcreteCategory.congr_hom
            (discreteSpaces.{0}.naturality (SimplexCategory.δ (1 : Fin 2)).op)
            (ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ ())))).symm)
        (by
          dsimp only [v]
          rw [← discreteSpaces_vertex Unit]
          have h0 : ((nerve (Type 0)).map (SimplexCategory.δ (0 : Fin 2)).op)
              (ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ ()))) =
              nerveEquiv.symm Unit := ComposableArrows.ext₀ rfl
          rw [← h0]
          exact (ConcreteCategory.congr_hom
            (discreteSpaces.{0}.naturality (SimplexCategory.δ (0 : Fin 2)).op)
            (ComposableArrows.mk₁ (TypeCat.ofHom (fun _ : Bool ↦ ())))).symm)
    IsTruncatedMorphism 0 f ∧ IsTruncatedObject (-1) v ∧ ¬ IsTruncatedObject (-1) u := by
  have hv1 : IsTruncatedObject (-1) (spaces.ofKan (discreteKan Unit)) := by
    rw [isTruncatedObject_spaces_iff (-1) (discreteKan Unit).obj, isHomotopyTruncated_neg_one_iff]
    right
    let g : (Δ[0] : SSet.{0}) ⟶ (discreteKan Unit).obj := SSet.const ()
    have hgf : stdSimplex.isTerminalObj₀.from (discreteKan Unit).obj ≫ g = 𝟙 _ := by
      ext d x; cases x; rfl
    have hfg : g ≫ stdSimplex.isTerminalObj₀.from (discreteKan Unit).obj = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨g, ⟨by rw [hgf]; exact .refl _⟩, ⟨by rw [hfg]; exact .refl _⟩⟩
  have hu0 : IsTruncatedObject 0 (spaces.ofKan (discreteKan Bool)) :=
    isTruncatedObject_ofKan_discreteKan Bool
  refine ⟨?_, hv1, fun hu1 ↦ ?_⟩
  · exact (isTruncatedObject_source_iff_isTruncatedMorphism (hv1.mono (by decide)) _).1 hu0
  · rw [isTruncatedObject_spaces_iff (-1) (discreteKan Bool).obj] at hu1
    have hSubTop : Subsingleton (ZerothHomotopy |(discreteKan Bool).obj|) := by
      simpa only [IsHomotopyTruncated, show ¬ (-1 : ℤ) ≤ -2 by decide, ite_false,
        show (-1 : ℤ) < 0 by decide, true_implies] using hu1.1
    have hSub : Subsingleton (π₀ (discreteKan Bool).obj) :=
      (realizationComponentEquiv (discreteKan Bool).obj).subsingleton
    have hSubBool : Subsingleton Bool := (π₀DiscreteKanEquiv Bool).symm.subsingleton
    exact Bool.false_ne_true (Subsingleton.elim false true)

/-! ### 3. Boundary witness 2: sharpness of `k ≤ m - 1` in locality -/

/-- The monotone map `(e, (a, b)) ↦ a ∨ (e ∧ b)` on `Fin 2 × (Fin 2 × Fin 2) → Fin 2`, realized
as a simplicial map `Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) ⟶ nerve (Fin 2)`. Its four arrow corners are
`(0,0) ↦ (0 → 0)`, `(1,0) ↦ (1 → 1)`, `(0,1) ↦ (0 → 1)`, `(1,1) ↦ (1 → 1)`. -/
private def nonLocalSquareUncurry :
    (Δ[1] : SSet.{0}) ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ nerve (Fin 2) where
  app d := TypeCat.ofHom fun x ↦
    let σe := stdSimplex.objEquiv x.1
    let σa := stdSimplex.objEquiv x.2.1
    let σb := stdSimplex.objEquiv x.2.2
    { obj := fun i ↦ if σa i = 1 ∨ (σe i = 1 ∧ σb i = 1) then (1 : Fin 2) else 0
      map := fun {i j} hij ↦ homOfLE (by
        have hle : i ≤ j := leOfHom hij
        have he : σe.toOrderHom i ≤ σe.toOrderHom j := σe.toOrderHom.monotone hle
        have ha : σa.toOrderHom i ≤ σa.toOrderHom j := σa.toOrderHom.monotone hle
        have hb : σb.toOrderHom i ≤ σb.toOrderHom j := σb.toOrderHom.monotone hle
        split_ifs with h₁ h₂
        · exact le_rfl
        · exfalso
          apply h₂
          rcases h₁ with ha1 | ⟨he1, hb1⟩
          · left; exact le_antisymm (Fin.le_last _) (ha1 ▸ ha)
          · right; exact ⟨le_antisymm (Fin.le_last _) (he1 ▸ he),
              le_antisymm (Fin.le_last _) (hb1 ▸ hb)⟩
        · exact Fin.zero_le _
        · exact le_rfl) }
  naturality _ _ _ := by
    ext x
    rfl

private def nonLocalSquare :
    (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{0})).obj (nerve (Fin 2)) :=
  curry nonLocalSquareUncurry

private theorem all_edges_neg_one_truncated_nerveFin2
    (f : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2)) :
    f ∈ truncatedEdges (nerve (Fin 2)) (-1) := by
  have hMap : ∀ x y : (nerve (Fin 2)) _⦋0⦌,
      IsHomotopyTruncated (0 - 1) (rightMappingSpace x y) := by
    have hTfae := tfae_categoricalEquivalence_isNCategory (C := nerve (Fin 2)) (n := 0) (by decide)
    have h2 : ∃ (D : SSet.{0}) (f : D ⟶ nerve (Fin 2)),
        IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
      ⟨nerve (Fin 2), 𝟙 _, isNCategory_zero_nerve (Fin 2),
        .of_categoricalEquivalences _ (SSet.categoricalEquivalences.id_mem _)⟩
    exact (hTfae.out 2 3).1 h2
  have hObj (y : (nerve (Fin 2)) _⦋0⦌) : IsTruncatedObject (-1) y := fun x ↦ hMap x y
  change IsTruncatedMorphism (-1) (Edge.mk' (SSet.yonedaEquiv f))
  exact (isTruncatedObject_source_iff_isTruncatedMorphism (hObj _) _).1 (hObj _)

private theorem squareCorner_nonLocalEndpoint (i a b : Fin 2) :
    squareCorner (nonLocalSquare ≫ arrowEndpoint (nerve (Fin 2)) i) a b =
      if a = 1 ∨ (i = 1 ∧ b = 1) then (1 : Fin 2) else 0 := by
  dsimp only [squareCorner, nonLocalSquare]
  rw [curry_arrowEndpoint]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

private theorem squareCorner_nonLocalHoriz (i e a : Fin 2) :
    squareCorner (uncurry (TruncatedSubcategoryLocalMorphisms.squareHorizontal i ≫ nonLocalSquare)) e a =
      if a = 1 ∨ (e = 1 ∧ i = 1) then (1 : Fin 2) else 0 := by
  dsimp only [squareCorner, nonLocalSquare]
  rw [uncurry_natural_left, uncurry_curry]
  fin_cases i <;> fin_cases e <;> fin_cases a <;> rfl

private theorem squareCorner_nonLocalVert (i e b : Fin 2) :
    squareCorner (uncurry (TruncatedSubcategoryLocalMorphisms.squareVertical i ≫ nonLocalSquare)) e b =
      if i = 1 ∨ (e = 1 ∧ b = 1) then (1 : Fin 2) else 0 := by
  dsimp only [squareCorner, nonLocalSquare]
  rw [uncurry_natural_left, uncurry_curry]
  fin_cases i <;> fin_cases e <;> fin_cases b <;> rfl

/-- **Sharpness of `k ≤ m - 1`**: in the `0`-topos `nerve (Fin 2)` (equivalent to
`τ≤(-1) spaces.{0}`), every morphism is `(-1)`-truncated, yet the class of `(-1)`-truncated
morphisms is NOT local (the pushout of Cartesian maps `(0 → 0) → (1 → 1)` and `(0 → 0) → (0 → 1)`
is `1 → 1`, whose eastern comparison square `(0 → 1) → (1 → 1)` fails to be Cartesian). -/
example :
    ¬ HigherToposTheory.TruncatedSubcategoryLocalMorphisms.IsLocalMorphismClass.{0, 0} (truncatedEdges (nerve (Fin 2)) (-1)) := by
  intro hLoc
  have hPush0 : IsPushoutSquare (nonLocalSquare ≫ arrowEndpoint (nerve (Fin 2)) 0) := by
    rw [isPushoutSquare_nerve_iff, squareCorner_nonLocalEndpoint, squareCorner_nonLocalEndpoint,
      squareCorner_nonLocalEndpoint]
    refine ⟨?_, fun w hw ↦ hw (by simp)⟩
    rintro x (rfl | rfl) <;> decide
  have hPush1 : IsPushoutSquare (nonLocalSquare ≫ arrowEndpoint (nerve (Fin 2)) 1) := by
    rw [isPushoutSquare_nerve_iff, squareCorner_nonLocalEndpoint, squareCorner_nonLocalEndpoint,
      squareCorner_nonLocalEndpoint]
    refine ⟨?_, fun w hw ↦ hw (by simp)⟩
    rintro x (rfl | rfl) <;> decide
  have hN : IsCartesianEdge (arrowEndpoint (nerve (Fin 2)) 1)
      (TruncatedSubcategoryLocalMorphisms.squareHorizontal 0 ≫ nonLocalSquare) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, isPullbackSquare_nerve_iff,
      squareCorner_nonLocalHoriz, squareCorner_nonLocalHoriz, squareCorner_nonLocalHoriz]
    refine ⟨?_, fun w hw ↦ hw (by simp)⟩
    rintro x (rfl | rfl) <;> decide
  have hW : IsCartesianEdge (arrowEndpoint (nerve (Fin 2)) 1)
      (TruncatedSubcategoryLocalMorphisms.squareVertical 0 ≫ nonLocalSquare) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, isPullbackSquare_nerve_iff,
      squareCorner_nonLocalVert, squareCorner_nonLocalVert, squareCorner_nonLocalVert]
    refine ⟨?_, fun w hw ↦ hw (by simp)⟩
    rintro x (rfl | rfl) <;> decide
  obtain ⟨hS, -, -⟩ := hLoc.2.2 nonLocalSquare hPush0 hPush1 hN hW
    (all_edges_neg_one_truncated_nerveFin2 _)
    (all_edges_neg_one_truncated_nerveFin2 _)
    (all_edges_neg_one_truncated_nerveFin2 _)
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, isPullbackSquare_nerve_iff,
    squareCorner_nonLocalHoriz, squareCorner_nonLocalHoriz, squareCorner_nonLocalHoriz] at hS
  have hLe : (1 : Fin 2) ≤ 0 := hS.2 (by rintro x (rfl | rfl) <;> decide)
  exact absurd hLe (by decide)

end

end HigherToposTheory.Examples.TruncatedSubcategoryLocalMorphisms
