module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.Standardization
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresentation
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# HTT Proposition A.3.6.15 in a combinatorial model category

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed pp. 902–903. After making the input standard, the printed proof replaces the
combinatorial model category `M` by a combinatorial simplicial model category `N` with a
right Quillen equivalence `G : M → N` (Dugger's theorem, reference [19] of HTT), using
Remark A.3.6.4.

We apply `G` to the standard replacement of the input. The diagonal weak exponentials are
preserved by Remark A.3.6.4, the homotopy colimit (iv) by the derived right adjoint, and the
conclusion is reflected by it. Condition (∗) of Definition A.3.6.5 is not invariant under
Quillen equivalences (HTT Remark A.3.6.7 is refuted as printed), so hypothesis (iii) is
transported in its homotopy-invariant form, which it implies; Proposition A.3.6.10 holds in
`N` under this form (`isWeakExponential_iff_mappingPullback_of_homotopyProduct`).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories

universe u v w

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### The image of the input under a functor -/

section Postcompose

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{u} M] {N : Type w}
  [Category.{u} N]

/-- The input diagrams and evaluation spans after applying a functor `G`. -/
@[expose] def ModelDiagram.postcompose (d : ModelDiagram A M) (G : M ⥤ N) : ModelDiagram A N where
  X := G.obj d.X
  Y := d.Y ⋙ G
  Z := d.Z ⋙ G
  P := d.P ⋙ G
  fst := Functor.whiskerRight d.fst G
  snd := Functor.whiskerRight d.snd G
  eval :=
    { app := fun i ↦ G.map (d.eval.app i)
      naturality := fun i j f ↦ by
        have h := d.eval.naturality f
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h
        simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
          Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          ← CategoryTheory.Functor.map_comp, h] }

end Postcompose

/-! ### Transfer along a Quillen equivalence -/

section Transfer

variable {M : Type v} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
  {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]
  (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
  {N : Type w} [Category.{u} N] [ModelCategory N] [IsLocallyPresentable.{u} N]
  [EnrichedOrdinaryCategory SSet.{u} N] [HasLimitsOfSize.{u, u} N]
  {I' J' : MorphismProperty N} [IsSmall.{u} I'] [IsSmall.{u} J']
  (hI' : I'.rlp = trivialFibrations N) (hJ' : J'.rlp = fibrations N)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G}

include hI hJ hI' hJ' hT in
/-- **HTT Proposition A.3.6.15, change of model.** Let `L ⊣ G` be a Quillen equivalence
from a combinatorial simplicial model category `N` to a combinatorial model category `M`.
Then A.3.6.15 holds in `M`, with hypothesis (iii) in its homotopy-invariant form. -/
theorem isHomotopyLimit_zCone_of_quillenEquivalence (q : IsQuillenAdjunction adj)
    (eqv : q.WeakEquivalenceCriterion) {A : Type u} [PartialOrder A] [OrderTop A]
    [HasLimitsOfShape (BelowTop A)ᵒᵖ M] (d : ModelDiagram A M)
    (hprod : ∀ i, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (hexp : ∀ a, ExhibitsWeakExponential (prod.lift (d.fst.app (diagonal a))
      (d.snd.app (diagonal a))) (d.eval.app (diagonal a)))
    (hmul : ∀ Y : M, IsFibrant Y → HomotopyProductPreservesHomotopyColimits.{u} Y)
    (hcol : ModelIsHomotopyColimit d.yCocone) :
    IsHomotopyLimit d.zCone := by
  let : HasLimitsOfSize.{u, u} M := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨d', hX, hY, hZ, hp, hE, hC, hL⟩ := d.exists_standardReplacement hI hJ hprod
  refine hL ?_
  have hq : q.leftDerived.IsEquivalence := q.left_isEquivalence_iff_criterion.2 eqv
  have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
  let d'' := d'.postcompose G
  have hX'' : IsFibrant d''.X := by
    let := hX
    exact q.isFibrant_obj _
  have hY'' (a : A) : IsFibrant (d''.Y.obj a) := by
    let := hY a
    exact q.isFibrant_obj _
  have hZ'' (a : A) : IsFibrant (d''.Z.obj (op a)) := by
    let := hZ a
    exact q.isFibrant_obj _
  have hlift (i : Index A) : prod.lift (d''.fst.app i) (d''.snd.app i) =
      G.map (prod.lift (d'.fst.app i) (d'.snd.app i)) ≫ prodComparison G _ _ := by
    change prod.lift (G.map (d'.fst.app i)) (G.map (d'.snd.app i)) = _
    apply prod.hom_ext <;> simp [← CategoryTheory.Functor.map_comp]
  have hp'' (i : Index A) : trivialFibrations N (prod.lift (d''.fst.app i) (d''.snd.app i)) := by
    rw [hlift]
    have h : trivialFibrations N (G.map (prod.lift (d'.fst.app i) (d'.snd.app i))) := by
      rw [← cofibrations_rlp]
      intro A B j hj
      apply (adj.hasLiftingProperty_iff j _).mp
      have hE := hp i
      rw [← cofibrations_rlp] at hE
      exact hE _ (q.map_cofibration j hj)
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 h
  have hmul'' : ∀ Y : N, IsFibrant Y → HomotopyProductPreservesHomotopyColimits.{u} Y :=
    (forall_homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence q
      (IsCombinatorialModelCategory.of_rlp hI' hJ') (IsCombinatorialModelCategory.of_rlp hI hJ)
      hq).1 hmul
  have hpb (a : A) (h : StandardDiagonal d'' a) {W V : N} [IsCofibrant W] [IsCofibrant V]
      (r : V ⟶ W ⨯ d''.Y.obj a) (hr : PresentsHomotopyProduct (r ≫ prod.fst) (r ≫ prod.snd)) :
      HasSimplicialHomotopyInverse ((d''.standardSpan a h).mappingPullbackComparison T r) := by
    let E' := d'.standardSpan a ⟨hX, hY a, hZ a, hp _⟩
    have h₁ := (E'.exhibitsWeakExponential_map_iff q hq).1 (hE a (hexp a))
    have h₂ : ExhibitsWeakExponential (d''.standardSpan a h).projection
        (d''.standardSpan a h).evaluation := by
      change ExhibitsWeakExponential (prod.lift (d''.fst.app (diagonal a))
        (d''.snd.app (diagonal a))) (G.map (d'.eval.app (diagonal a)))
      rw [hlift]
      exact h₁
    exact ((d''.standardSpan a h).exhibitsWeakExponential_iff_mappingPullback_of_homotopyProduct
      T hT (hmul'' _ (hY'' a))).1 h₂ r hr
  have hcol'' : ModelIsHomotopyColimit d''.yCocone := by
    have : IsFibrant d'.yCocone.pt := hY ⊤
    exact (hC hcol).rightQuillen_map q eqv hI hJ hI' hJ' (fun j ↦ hY _)
  have hlim'' : IsHomotopyLimit d''.zCone :=
    isHomotopyLimit_zCone_of_standard hI' hJ' T hT d'' hX'' hY'' hZ'' hp'' hpb
      (fun C _ hC ↦ hmul'' C hC) hcol''
  apply isHomotopyLimit_of_quillen_map q eqv hI hJ hI' hJ' d'.zCone
  rw [d'.zCone_eq_topCone, topCone_mapCone]
  rw [d''.zCone_eq_topCone] at hlim''
  let η := toFibReplacement hJ
  let φ : d'.Z ⋙ G ⟶ d'.Z ⋙ fibReplacement hJ ⋙ G :=
    { app := fun a ↦ G.map (η.app (d'.Z.obj a))
      naturality := fun a b f ↦ by
        have h := η.naturality (d'.Z.map f)
        simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map] at h
        simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
          ← CategoryTheory.Functor.map_comp, h] }
  have hφ (a : Aᵒᵖ) : WeakEquivalence (φ.app a) := by
    have : IsFibrant ((𝟭 M).obj (d'.Z.obj a)) := hZ a.unop
    let := fibReplacement_fibrant hJ (d'.Z.obj a)
    let := toFibReplacement_weakEquivalence hJ (d'.Z.obj a)
    exact q.map_fibrant_weakEquivalence (η.app (d'.Z.obj a))
  exact (isHomotopyLimit_topCone_iff hI' hJ' φ hφ).1 hlim''

end Transfer

/-! ### The printed statement -/

section Combinatorial

variable {M : Type v} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
  {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]
  (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)

include hI hJ in
/-- **HTT Proposition A.3.6.15**, with hypothesis (iii) in its homotopy-invariant form. Let
`M` be a combinatorial model category and `A` a partially ordered set with a largest element.
Given `X`, `Y : A → M`, `Z : Aᵒᵖ → M`, `P` on the pairs `b ≤ a` and natural spans
`Z(a) × Y(b) ← P(a, b) → X` such that

* (i) every span presents `P(a, b)` as a homotopy product of `Z(a)` and `Y(b)`;
* (ii) every diagonal span exhibits `Z(a)` as a weak exponential of `X` by `Y(a)`;
* (iii) homotopy products with every fibrant object preserve homotopy colimits;
* (iv) `Y` exhibits `Y(⊤)` as a homotopy colimit of its restriction to `a ≠ ⊤`,

the diagram `Z` exhibits `Z(⊤)` as a homotopy limit of its restriction. -/
theorem isHomotopyLimit_zCone_of_homotopyProductPreserves {A : Type u} [PartialOrder A]
    [OrderTop A] [HasLimitsOfShape (BelowTop A)ᵒᵖ M] (d : ModelDiagram A M)
    (hprod : ∀ i, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (hexp : ∀ a, ExhibitsWeakExponential (prod.lift (d.fst.app (diagonal a))
      (d.snd.app (diagonal a))) (d.eval.app (diagonal a)))
    (hmul : ∀ Y : M, IsFibrant Y → HomotopyProductPreservesHomotopyColimits.{u} Y)
    (hcol : ModelIsHomotopyColimit d.yCocone) :
    IsHomotopyLimit d.zCone := by
  obtain ⟨C, sC, F, m, -, hTc, -, -, -, hI', ⟨R, sR, hR⟩, q, eqv⟩ :=
    Dugger.exists_unconditionalDuggerPresentation hI hJ
  let := sC
  let := m
  let := sR
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
    Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : IsLocallyPresentable.{u} SSet.{u} := kanQuillen_isLocallyPresentable
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := kanQuillen_boundary_isSmall
  exact isHomotopyLimit_zCone_of_quillenEquivalence hI hJ hI' hR
    (Dugger.projectivePresheafTensorCotensor Cᵒᵖ) hTc q eqv d hprod hexp hmul hcol

include hI hJ in
/-- **HTT Proposition A.3.6.15.** Let `M` be a combinatorial model category and `A` a
partially ordered set with a largest element. Given `X`, `Y : A → M`, `Z : Aᵒᵖ → M`, `P` on
the pairs `b ≤ a` and natural spans `Z(a) × Y(b) ← P(a, b) → X` such that

* (i) every span presents `P(a, b)` as a homotopy product of `Z(a)` and `Y(b)`;
* (ii) every diagonal span exhibits `Z(a)` as a weak exponential of `X` by `Y(a)`
  (Definition A.3.6.1);
* (iii) multiplication in `M` preserves homotopy colimits (Definition A.3.6.5);
* (iv) `Y` exhibits `Y(⊤)` as a homotopy colimit of its restriction to `a ≠ ⊤`,

the diagram `Z` exhibits `Z(⊤)` as a homotopy limit of its restriction. -/
theorem isHomotopyLimit_zCone {A : Type u} [PartialOrder A] [OrderTop A]
    [HasLimitsOfShape (BelowTop A)ᵒᵖ M] (d : ModelDiagram A M)
    (hprod : ∀ i, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (hexp : ∀ a, ExhibitsWeakExponential (prod.lift (d.fst.app (diagonal a))
      (d.snd.app (diagonal a))) (d.eval.app (diagonal a)))
    (hmul : MultiplicationPreservesHomotopyColimitsForAll.{u} M)
    (hcol : ModelIsHomotopyColimit d.yCocone) :
    IsHomotopyLimit d.zCone :=
  isHomotopyLimit_zCone_of_homotopyProductPreserves hI hJ d hprod hexp
    (fun Y hY ↦ by
      let := hY
      exact (hmul Y hY).homotopyProduct (IsCombinatorialModelCategory.of_rlp hI hJ))
    hcol

/-- **HTT Proposition A.3.6.15** for the model hypotheses of the input, when every `Y(a)`
is fibrant (so that the strict weak-exponential test gives Definition A.3.6.1). -/
theorem ModelHypotheses.isHomotopyLimit_zCone_of_fibrantY {A : Type u} [PartialOrder A]
    [OrderTop A] [HasLimitsOfShape (BelowTop A)ᵒᵖ M] {d : ModelDiagram A M}
    (H : ModelHypotheses.{u, v, u, u} d) (hY : ∀ a, IsFibrant (d.Y.obj a)) :
    IsHomotopyLimit d.zCone := by
  obtain ⟨I', J', hSI, hSJ, hI', hJ'⟩ := H.generators
  let := hSI
  let := hSJ
  refine isHomotopyLimit_zCone hI' hJ' d H.product (fun a ↦ ?_) H.multiplication H.colimit
  have : IsFibrant ((second ⋙ d.Y).obj (diagonal a)) := hY a
  exact (H.weakExponential a).exhibitsWeakExponential

end Combinatorial

end

end HigherToposTheory.WeakExponentialLimit
