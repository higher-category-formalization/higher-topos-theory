module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.ConvergentPostnikovEquivalenceCriterion
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LocalHomotopyDimensionPostnikov
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import all Examples.AlgebraicGeometricMorphisms
import all Examples.PresheafHomotopyDimension

/-!
# Examples for HTT Remark 6.3.6.8 via Proposition 7.2.1.10 (local finite homotopy dimension)

Concrete positive moving witnesses and negative controls for the §7.2.1 finite-homotopy-dimension
theorems wired into `HigherToposTheory.Chapter6.ConvergentPostnikovEquivalenceCriterion`:

1. **Moving geometric automorphism on `P(Fin 3)` (no `hConv` hypothesis):** the transposition of
   points `0` and `1` induces a non-identity geometric automorphism `f` of `presheaves (Fin 3)`
   (`f.inverseImage ≠ 𝟙 _`). By HTT Example 7.2.1.9
   (`isLocallyOfHomotopyDimensionLE_zero_presheaves`), `presheaves (Fin 3)` is unconditionally
   locally of homotopy dimension `≤ 0`, so:
   - `GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj`,
   - `GeometricMorphism.categoricalEquivalences_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE`,
   - `GeometricMorphism.categoricalEquivalences_pushforward_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE`
   all apply unconditionally with no convergence assumption.
2. **Moving geometric automorphism on `P(a ← x → b)` with asymmetric bounds `m = 0, n = 1`:** the
   presheaf ∞-topos `presheaves span` is locally of homotopy dimension `≤ 0` (and `≤ 1` by
   `IsLocallyOfHomotopyDimensionLE.mono`), while failing global homotopy dimension `≤ 0`
   (`not_hasHomotopyDimensionLE_zero_span`). The involution swapping `a` and `b` gives a
   non-identity geometric automorphism `g` (`g.inverseImage ≠ 𝟙 _`) witnessed unconditionally by
   the finite-homotopy-dimension equivalence criterion.
3. **Conditional `1`-truncated forms (isolating the Proposition 6.3.6.6 boundary):**
   `GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE` (relative to
   `TruncatedEssentialSurjectivity`) and
   `GeometricMorphism.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_hasGerbeDelooping`
   (relative to `HasGerbeDelooping`) apply to `f` with no `HasConvergentPostnikovTowers`
   hypothesis.
4. **Negative control for the §7.2.1 hypothesis:** the ∞-topos of sheaves on the infinite
   pseudosphere `sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0}` fails
   `IsLocallyOfHomotopyDimensionLE _ n` for every `n : WithBot ℕ`
   (`not_isLocallyOfHomotopyDimensionLE_sheavesOfSpace_pseudoSphere`).
5. **Negative control for truncated essential surjectivity:** conjugating the constant-arrow
   geometric morphism `π : Diagrams 1 ⟶ Diagrams 0` from `Examples.AlgebraicGeometricMorphisms`
   gives a geometric morphism `q : presheaves (Δ[1]) ⟶ presheaves (Δ[0])` between two ∞-topoi
   that are unconditionally locally of homotopy dimension `≤ 0`, whose inverse image `q^*` is
   fully faithful (`SimplicialMap.IsFullyFaithful q.inverseImage`), yet `q` is not an equivalence
   (`¬ categoricalEquivalences q.pushforward`) and fails the `τ≤k`-equivalence criterion.
-/

open CategoryTheory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheoryExamples.PresheafHomotopyDimension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

noncomputable section

namespace HigherToposTheoryExamples.HomotopyDimensionEquivalenceCriterion

/-! ### 1. Moving geometric automorphism of `P(Fin 3)` -/

private abbrev Index : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Fin 3)
private abbrev LiftedIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Index.op
private abbrev P : SSet.{1} := presheaves Index

private theorem isInfinityTopos_presheaves (C : SSet.{0}) [C.Quasicategory] :
    IsInfinityTopos.{0, 1} (presheaves C) :=
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

private theorem isInfinityTopos_P : IsInfinityTopos.{0, 1} P := by
  let : Index.Quasicategory := inferInstance
  exact isInfinityTopos_presheaves Index

private def indexIso (σ : Equiv.Perm (Fin 3)) : LiftedIndex ≅ LiftedIndex :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso (Equiv.ulift.trans (σ.trans Equiv.ulift.symm)))
    (by intros; rfl)

private def reindex (σ : Equiv.Perm (Fin 3)) : P ≅ P where
  hom := (pre (indexIso σ).hom).app spaces
  inv := (pre (indexIso σ).inv).app spaces
  hom_inv_id := by
    change (pre (indexIso σ).hom).app spaces ≫ (pre (indexIso σ).inv).app spaces =
      𝟙 ((ihom LiftedIndex).obj spaces)
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by
    change (pre (indexIso σ).inv).app spaces ≫ (pre (indexIso σ).hom).app spaces =
      𝟙 ((ihom LiftedIndex).obj spaces)
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private def permute (σ : Equiv.Perm (Fin 3)) : GeometricMorphism.{0, 1} P P where
  sourceTopos := isInfinityTopos_P
  targetTopos := isInfinityTopos_P
  pushforward := (reindex σ).hom
  inverseImage := (reindex σ).inv
  adjunction := isQuasicategoryLeftAdjoint_of_iso (reindex σ).symm
  leftExact := isLeftExact_of_isIso (reindex σ).inv

private abbrev f : GeometricMorphism.{0, 1} P P := permute (Equiv.swap 0 1)

private def spaceAt (i : Fin 3) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin i.val)))

private theorem spaceAt_injective : Function.Injective spaceAt := by
  intro i j h
  apply Fin.ext
  simpa [spaceAt, spaces.vertexEquiv_ofKan] using
    congrArg (fun x ↦ Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h

private def probeDiagram : LiftedIndex ⟶ spaces.{0} where
  app n := ↾fun i ↦ (SSet.const (X := LiftedIndex) (spaceAt i.down)).app n i
  naturality m n φ := by
    ext i
    exact ConcreteCategory.congr_hom
      ((SSet.const (X := LiftedIndex) (spaceAt i.down)).naturality φ) i

private def probe : P _⦋0⦌ := functionSpaceVertexEquiv LiftedIndex spaces probeDiagram

private def value (i : Fin 3) (x : P _⦋0⦌) : spaces.{0} _⦋0⦌ :=
  ((functionSpaceVertexEquiv LiftedIndex spaces).symm x).app (op ⦋0⦌) (ULift.up i)

private theorem f_inverseImage_ne_id : f.inverseImage ≠ 𝟙 P := by
  have hInv : value 0 (f.inverseImage.app (op ⦋0⦌) probe) = spaceAt 1 := by
    change value 0 (((pre (indexIso (Equiv.swap 0 1)).inv).app spaces).app (op ⦋0⦌) probe) = _
    rw [probe, functionSpaceVertexEquiv_pre]
    change spaceAt ((Equiv.swap 0 1).symm 0) = spaceAt 1
    congr 1
  have hZero : value 0 probe = spaceAt 0 := by
    simp [value, probe, probeDiagram]
  intro h
  rw [h] at hInv
  exact absurd (spaceAt_injective (hZero.symm.trans hInv)) (by decide)

private theorem f_geomEquiv :
    SimplicialMap.IsFullyFaithful f.inverseImage ∧
      SimplicialMap.IsEssentiallySurjective f.inverseImage :=
  (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (reindex (Equiv.swap 0 1)).inv)

/-- **Unconditional positive witness (HTT Remark 6.3.6.8 + Proposition 7.2.1.10):**
`f : P(Fin 3) → P(Fin 3)` is a non-identity geometric automorphism between ∞-topoi unconditionally
locally of homotopy dimension `≤ 0`, certified as an equivalence with no `hConv` parameter. -/
example :
    f.inverseImage ≠ 𝟙 P ∧
      categoricalEquivalences f.inverseImage ∧
      categoricalEquivalences f.pushforward :=
  ⟨f_inverseImage_ne_id,
    f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj
      (isLocallyOfHomotopyDimensionLE_zero_presheaves Index)
      (isLocallyOfHomotopyDimensionLE_zero_presheaves Index)
      f_geomEquiv.1
      fun _ _ _ ↦ f_geomEquiv.2.mem_essImage _⟩

/-- **Unconditional `τ≤k`-equivalence characterization:** for `f : P(Fin 3) → P(Fin 3)`,
`f_*` is a categorical equivalence iff `f^*` induces equivalences on `τ≤k` for all `k : ℕ`,
exercising both directions without assuming `hConv` or `IsFullyFaithful` separately. -/
example :
    (categoricalEquivalences f.pushforward ↔
      ∀ k : ℕ, categoricalEquivalences
        (truncatedObjectsMap f.inverseImage (k : ℤ) (f.isTruncatedObject_inverseImage k))) ∧
    (∀ k : ℕ, categoricalEquivalences
      (truncatedObjectsMap f.inverseImage (k : ℤ) (f.isTruncatedObject_inverseImage k))) ∧
    categoricalEquivalences f.pushforward := by
  have hDim := isLocallyOfHomotopyDimensionLE_zero_presheaves Index
  have hIff :=
    f.categoricalEquivalences_pushforward_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE
      hDim hDim
  have hPush : categoricalEquivalences f.pushforward :=
    (f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj hDim hDim
      f_geomEquiv.1 fun _ _ _ ↦ f_geomEquiv.2.mem_essImage _).2
  have hTrunc := hIff.1 hPush
  exact ⟨hIff, hTrunc, hIff.2 hTrunc⟩

/-- **Conditional `1`-truncated form relative to HTT Proposition 6.3.6.6** (no `hConv` hypothesis):
only essential surjectivity on `1`-truncated objects is used. -/
example (h6366 : TruncatedEssentialSurjectivity.{0, 1}) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE h6366
    (isLocallyOfHomotopyDimensionLE_zero_presheaves Index)
    (isLocallyOfHomotopyDimensionLE_zero_presheaves Index)
    f_geomEquiv.1 fun _ _ ↦ f_geomEquiv.2.mem_essImage _

/-- **Conditional `1`-truncated form relative to `HasGerbeDelooping`** (no `hConv` hypothesis). -/
example (hDeloop : HasGerbeDelooping P) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_hasGerbeDelooping
    (isLocallyOfHomotopyDimensionLE_zero_presheaves Index)
    (isLocallyOfHomotopyDimensionLE_zero_presheaves Index)
    f_geomEquiv.1 (fun _ _ ↦ f_geomEquiv.2.mem_essImage _) hDeloop

/-! ### 2. Moving geometric automorphism of `P(a ← x → b)` with asymmetric bounds `m = 0, n = 1` -/

private def swapSpanOrderIso : Span ≃o Span where
  toFun s := ⟨Bool.not '' s.1, s.2.image Bool.not⟩
  invFun s := ⟨Bool.not '' s.1, s.2.image Bool.not⟩
  left_inv s := by
    apply Subtype.ext
    ext b
    simp [Set.mem_image]
  right_inv s := by
    apply Subtype.ext
    ext b
    simp [Set.mem_image]
  map_rel_iff' := by
    intro s t
    change Bool.not '' s.1 ⊆ Bool.not '' t.1 ↔ s.1 ⊆ t.1
    exact Set.image_subset_image_iff fun a b h ↦ by cases a <;> cases b <;> simp_all

private def swapSpanDualFunctor : Spanᵒᵈ ⥤ Spanᵒᵈ :=
  swapSpanOrderIso.dual.monotone.functor

private def swapSpanNerveHom : span ⟶ span :=
  nerveMap swapSpanDualFunctor

private theorem swapSpanNerveHom_comp : swapSpanNerveHom ≫ swapSpanNerveHom = 𝟙 span := by
  ext n x i b
  change b ∈ Bool.not '' (Bool.not '' (OrderDual.ofDual (x.obj i)).1) ↔
    b ∈ (OrderDual.ofDual (x.obj i)).1
  simp [Set.mem_image]

private def swapSpanIndexIso : SpanIndex ≅ SpanIndex where
  hom := (SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map swapSpanNerveHom)
  inv := (SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map swapSpanNerveHom)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      swapSpanNerveHom_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      swapSpanNerveHom_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

private def swapSpanPresheaves : presheaves span ≅ presheaves span where
  hom := (pre swapSpanIndexIso.hom).app spaces.{0}
  inv := (pre swapSpanIndexIso.inv).app spaces.{0}
  hom_inv_id := by
    change (pre swapSpanIndexIso.hom).app spaces.{0} ≫ (pre swapSpanIndexIso.inv).app spaces.{0} =
      𝟙 ((ihom SpanIndex).obj spaces.{0})
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by
    change (pre swapSpanIndexIso.inv).app spaces.{0} ≫ (pre swapSpanIndexIso.hom).app spaces.{0} =
      𝟙 ((ihom SpanIndex).obj spaces.{0})
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private def swapSpanGeom : GeometricMorphism.{0, 1} (presheaves span) (presheaves span) where
  sourceTopos := isInfinityTopos_presheaves span
  targetTopos := isInfinityTopos_presheaves span
  pushforward := swapSpanPresheaves.hom
  inverseImage := swapSpanPresheaves.inv
  adjunction := isQuasicategoryLeftAdjoint_of_iso swapSpanPresheaves.symm
  leftExact := isLeftExact_of_isIso swapSpanPresheaves.inv

private def trueIndicator : ULift.{1} Span ⥤ Type where
  obj s := {b : Bool // b ∈ s.down.1 ∧ b = true}
  map f := ↾fun x ↦ ⟨x.1, (leOfHom f : _ ≤ _) x.2.1, x.2.2⟩

private def spanProbe : (presheaves span) _⦋0⦌ :=
  functionSpaceVertexEquiv SpanIndex spaces.{0} (toSpan ≫ discreteSpacesDiagram trueIndicator)

private theorem swapSpanGeom_inverseImage_ne_id : swapSpanGeom.inverseImage ≠ 𝟙 (presheaves span) := by
  let sFalse : Span := ⟨{false}, Set.singleton_nonempty false⟩
  let sTrue : Span := ⟨{true}, Set.singleton_nonempty true⟩
  have hSwapFalse : swapSpanIndexIso.inv.app (op ⦋0⦌) (spanVertex sFalse) = spanVertex sTrue := by
    apply congrArg ULift.up
    apply ComposableArrows.ext₀
    change OrderDual.toDual (swapSpanOrderIso.symm sFalse) = OrderDual.toDual sTrue
    congr 1
    apply Subtype.ext
    ext b
    cases b <;> simp [swapSpanOrderIso, sFalse, sTrue]
  have hVal (s : Span) :
      ((functionSpaceVertexEquiv SpanIndex spaces.{0}).symm spanProbe).app (op ⦋0⦌) (spanVertex s) =
        spaces.ofKan (discreteKan (trueIndicator.obj (ULift.up s))) := by
    rw [spanProbe, Equiv.symm_apply_apply]
    change (discreteSpacesDiagram trueIndicator).app (op ⦋0⦌) (toSpan.app (op ⦋0⦌) (spanVertex s)) = _
    have hp : toSpan.app (op ⦋0⦌) (spanVertex s) = nerveEquiv.symm (ULift.up s) := by
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact ULift.ext (toSpan_spanVertex s)
    rw [hp]
    exact discreteSpacesDiagram_vertex trueIndicator (ULift.up s)
  intro h
  have hApp := congrArg
    (fun φ : presheaves span ⟶ presheaves span ↦
      ((functionSpaceVertexEquiv SpanIndex spaces.{0}).symm (φ.app (op ⦋0⦌) spanProbe)).app
        (op ⦋0⦌) (spanVertex sFalse)) h
  have hLHS :
      ((functionSpaceVertexEquiv SpanIndex spaces.{0}).symm
        (swapSpanGeom.inverseImage.app (op ⦋0⦌) spanProbe)).app (op ⦋0⦌) (spanVertex sFalse) =
        spaces.ofKan (discreteKan (trueIndicator.obj (ULift.up sTrue))) := by
    change ((functionSpaceVertexEquiv SpanIndex spaces.{0}).symm
      (((pre swapSpanIndexIso.inv).app spaces.{0}).app (op ⦋0⦌) spanProbe)).app (op ⦋0⦌)
        (spanVertex sFalse) = _
    rw [spanProbe, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    change (toSpan ≫ discreteSpacesDiagram trueIndicator).app (op ⦋0⦌)
      (swapSpanIndexIso.inv.app (op ⦋0⦌) (spanVertex sFalse)) = _
    rw [hSwapFalse]
    simpa [spanProbe] using hVal sTrue
  have hRHS :
      ((functionSpaceVertexEquiv SpanIndex spaces.{0}).symm
        ((𝟙 (presheaves span) : presheaves span ⟶ presheaves span).app (op ⦋0⦌) spanProbe)).app
        (op ⦋0⦌) (spanVertex sFalse) =
        spaces.ofKan (discreteKan (trueIndicator.obj (ULift.up sFalse))) :=
    hVal sFalse
  rw [hLHS, hRHS] at hApp
  have hCard := congrArg (fun x ↦ Nonempty (π₀ (spaces.vertexEquiv x).obj)) hApp
  have hTrueNonempty :
      Nonempty (π₀ (spaces.vertexEquiv
        (spaces.ofKan (discreteKan (trueIndicator.obj (ULift.up sTrue))))).obj) :=
    ⟨(π₀DiscreteKanEquiv _).symm ⟨true, Set.mem_singleton true, rfl⟩⟩
  have hFalseEmpty :
      ¬ Nonempty (π₀ (spaces.vertexEquiv
        (spaces.ofKan (discreteKan (trueIndicator.obj (ULift.up sFalse))))).obj) := by
    rintro ⟨c⟩
    have hmem := (π₀DiscreteKanEquiv _ c).2
    have h1 : (π₀DiscreteKanEquiv _ c).1 = false := Set.mem_singleton_iff.1 hmem.1
    exact Bool.false_ne_true (h1.symm.trans hmem.2)
  exact hFalseEmpty (hCard ▸ hTrueNonempty)

/-- **Unconditional positive witness on `P(a ← x → b)` with asymmetric bounds `m = 0, n = 1`:**
`P(a ← x → b)` fails global homotopy dimension `≤ 0`, yet is locally of homotopy dimension `≤ 0`
(hence `≤ 1`), and its non-identity swap automorphism `swapSpanGeom` is certified as an equivalence
unconditionally. -/
example :
    swapSpanGeom.inverseImage ≠ 𝟙 (presheaves span) ∧
      (∃ t, IsFinal (presheaves span) t ∧ ¬ HasHomotopyDimensionLE (presheaves span) t 0) ∧
      categoricalEquivalences swapSpanGeom.inverseImage ∧
      categoricalEquivalences swapSpanGeom.pushforward := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves span
  have hDim0 : IsLocallyOfHomotopyDimensionLE.{0} (presheaves span) (0 : ℕ) :=
    isLocallyOfHomotopyDimensionLE_zero_presheaves span
  have hDim1 : IsLocallyOfHomotopyDimensionLE.{0} (presheaves span) (1 : ℕ) :=
    hDim0.mono (by decide)
  have hGeom := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso swapSpanPresheaves.inv)
  have hEq := swapSpanGeom.categoricalEquivalences_of_isLocallyOfHomotopyDimensionLE_of_essSurj
    hDim0 hDim1 hGeom.1 fun _ _ _ ↦ hGeom.2.mem_essImage _
  exact ⟨swapSpanGeom_inverseImage_ne_id, ⟨t, ht, not_hasHomotopyDimensionLE_zero_span ht⟩,
    hEq.1, hEq.2⟩

/-! ### 3. Negative control: failing local finite homotopy dimension (`PseudoSphere`) -/

/-- The §7.2.1 local finite homotopy dimension hypothesis is nontrivial: sheaves on the infinite
pseudosphere fail `IsLocallyOfHomotopyDimensionLE _ n` for every `n : WithBot ℕ`. -/
example :
    ∀ n : WithBot ℕ,
      ¬ IsLocallyOfHomotopyDimensionLE.{0}
        (sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0} : SSet.{1}) n :=
  not_isLocallyOfHomotopyDimensionLE_sheavesOfSpace_pseudoSphere

/-! ### 4. Negative control: fully faithful `q^*` between locally-0-dimensional ∞-topoi failing `τ≤k` -/

private def diagramsIsoPresheaves (n : ℕ) :
    HigherToposTheory.Examples.AlgebraicGeometricMorphisms.Diagrams.{0} n ≅
      presheaves (Δ[n] : SSet.{0}) :=
  let e : HigherToposTheory.Examples.AlgebraicGeometricMorphisms.chain.{0} n ≅
      (SSet.uliftFunctor.{1, 0}).obj (Δ[n] : SSet.{0}).op :=
    (stdSimplex.isoNerve.{1} n).symm ≪≫
      (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋n⦌).symm ≪≫
        (SSet.uliftFunctor.{1, 0}).mapIso (stdSimplex.opIso.{0} ⦋n⦌).symm
  ((internalHom.mapIso e.op).app spaces.{0}).symm

/-- **Negative control for essential surjectivity on truncated objects:**
there is a geometric morphism `q : presheaves (Δ[1]) → presheaves (Δ[0])` between two ∞-topoi
that are unconditionally locally of homotopy dimension `≤ 0`, such that `q^*` is fully faithful,
yet `q` is not an equivalence and fails the `τ≤k`-equivalence criterion. -/
example :
    ∃ q : GeometricMorphism.{0, 1} (presheaves (Δ[1] : SSet.{0})) (presheaves (Δ[0] : SSet.{0})),
      IsLocallyOfHomotopyDimensionLE.{0} (presheaves (Δ[1] : SSet.{0})) 0 ∧
      IsLocallyOfHomotopyDimensionLE.{0} (presheaves (Δ[0] : SSet.{0})) 0 ∧
      SimplicialMap.IsFullyFaithful q.inverseImage ∧
      ¬ categoricalEquivalences q.pushforward ∧
      ¬ (∀ k : ℕ, categoricalEquivalences
        (truncatedObjectsMap q.inverseImage (k : ℤ) (q.isTruncatedObject_inverseImage k))) := by
  obtain ⟨π, hπInv, hπNotAlg⟩ :=
    HigherToposTheory.Examples.AlgebraicGeometricMorphisms.exists_not_isAlgebraic.{0}
  let e1 := diagramsIsoPresheaves 1
  let e0 := diagramsIsoPresheaves 0
  have hAdj : IsQuasicategoryLeftAdjoint
      (e0.inv ≫ π.inverseImage ≫ e1.hom) (e1.inv ≫ π.pushforward ≫ e0.hom) := by
    have h1 := isQuasicategoryLeftAdjoint_comp _ _ _ _ π.adjunction
      (isQuasicategoryLeftAdjoint_of_iso e1)
    have h2 := isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_iso e0.symm) h1
    simpa only [Category.assoc, Iso.symm_hom, Iso.symm_inv] using h2
  have hLE : IsLeftExact (e0.inv ≫ π.inverseImage ≫ e1.hom) :=
    (isLeftExact_of_isIso e0.inv).comp (π.leftExact.comp (isLeftExact_of_isIso e1.hom))
  let q : GeometricMorphism.{0, 1} (presheaves (Δ[1] : SSet.{0})) (presheaves (Δ[0] : SSet.{0})) :=
    { sourceTopos := isInfinityTopos_presheaves (Δ[1] : SSet.{0})
      targetTopos := isInfinityTopos_presheaves (Δ[0] : SSet.{0})
      pushforward := e1.inv ≫ π.pushforward ≫ e0.hom
      inverseImage := e0.inv ≫ π.inverseImage ≫ e1.hom
      adjunction := hAdj
      leftExact := hLE }
  have hDim1 := isLocallyOfHomotopyDimensionLE_zero_presheaves (Δ[1] : SSet.{0})
  have hDim0 := isLocallyOfHomotopyDimensionLE_zero_presheaves (Δ[0] : SSet.{0})
  have hFFπ : SimplicialMap.IsFullyFaithful π.inverseImage := by
    rw [hπInv]
    exact HigherToposTheory.Examples.AlgebraicGeometricMorphisms.isFullyFaithful_constant
  have hFFq : SimplicialMap.IsFullyFaithful q.inverseImage := by
    have h0 := ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e0.inv)).1
    have h1 := ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e1.hom)).1
    exact h0.comp (hFFπ.comp h1)
  have hNotPush : ¬ categoricalEquivalences q.pushforward := by
    intro hqPush
    have hqInv : categoricalEquivalences q.inverseImage :=
      q.categoricalEquivalences_inverseImage_iff_pushforward.2 hqPush
    have hπEq : categoricalEquivalences π.inverseImage := by
      have hcomp : e0.hom ≫ q.inverseImage ≫ e1.inv = π.inverseImage := by
        simp [q, Category.assoc]
      rw [← hcomp]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e0.hom)
        (categoricalEquivalences.comp_mem _ _ hqInv (categoricalEquivalences.of_isIso e1.inv))
    exact hπNotAlg ((π.isAlgebraic_iff_categoricalEquivalences hFFπ).2 hπEq)
  have hNotTrunc :
      ¬ (∀ k : ℕ, categoricalEquivalences
        (truncatedObjectsMap q.inverseImage (k : ℤ) (q.isTruncatedObject_inverseImage k))) :=
    fun h ↦ hNotPush
      ((q.categoricalEquivalences_pushforward_iff_forall_truncatedObjectsMap_of_isLocallyOfHomotopyDimensionLE
        hDim1 hDim0).2 h)
  exact ⟨q, hDim1, hDim0, hFFq, hNotPush, hNotTrunc⟩

end HigherToposTheoryExamples.HomotopyDimensionEquivalenceCriterion
