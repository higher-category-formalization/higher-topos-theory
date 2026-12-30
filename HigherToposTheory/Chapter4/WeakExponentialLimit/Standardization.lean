module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.LowerIdealAssembly
public import HigherToposTheory.Chapter4.WeakExponentialLimit.InvariantMappingPullback
public import HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
public import HigherToposTheory.Chapter1.WeakExponentialInvariance
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelInput

/-!
# Standardization of the input of HTT Proposition A.3.6.15

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed p. 903: "Making fibrant replacements if necessary, we may assume that each diagram
`σ_{a,b}` is standard." We make all spans standard simultaneously, on the original index:

* replace `X`, `Y` and `Z` by their functorial fibrant replacements;
* factor the composite `P → Z' × Y'` in the projective model structure on diagrams indexed
  by the pairs `b ≤ a`, as a trivial cofibration `P → P'` followed by a fibration, which is
  objectwise a trivial fibration by hypothesis (i);
* extend the evaluation along `P → P'`, using that the constant diagram at `X'` is
  projectively fibrant.

The diagonal weak exponentials (Definition A.3.6.1, invariant by Remark A.3.6.3), the
homotopy colimit (iv) and the conclusion are invariant under this replacement. Together with
the lower-ideal argument for standard data this proves A.3.6.15 for arbitrary data in a
combinatorial simplicial model category.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories

universe u v

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Q[" M "]" => MorphismProperty.Q (weakEquivalences M)

/-! ### Definition A.3.6.1 from the localized test -/

section Localized

variable {N : Type v} [Category.{u} N] [ModelCategory N]

/-- The localized weak-exponential test gives Definition A.3.6.1 for the map to the
strict product. -/
theorem LocalizedWeakExponential.exhibitsWeakExponential {P Z Y X : N} {p : P ⟶ Z}
    {q : P ⟶ Y} {e : P ⟶ X} (h : LocalizedWeakExponential p q e) :
    ExhibitsWeakExponential (prod.lift p q) e := by
  obtain ⟨h, hw⟩ := h
  unfold ExhibitsWeakExponential
  rw [prod.lift_fst, prod.lift_snd]
  refine ⟨h, isExponentialEvaluation_of_cover h _ fun D ↦ ?_⟩
  obtain ⟨W, _, ⟨i⟩⟩ := exists_fibrant_iso_localization D
  obtain ⟨V, a, b, ⟨hab⟩, hb⟩ := hw W
  exact ⟨_, i.symm, BinaryFan.mk a b, hab, hb⟩

/-- When the second factor is fibrant, the strict weak-exponential test of the input gives
Definition A.3.6.1. -/
theorem ModelWeakExponential.exhibitsWeakExponential {P Z Y X : N} [IsFibrant Y]
    {p : P ⟶ Z} {q : P ⟶ Y} {e : P ⟶ X} (h : ModelWeakExponential p q e) :
    ExhibitsWeakExponential (prod.lift p q) e :=
  h.localized.exhibitsWeakExponential

end Localized

/-! ### The pointwise products on the evaluation index -/

section Products

variable {N : Type v} [Category.{u} N] [HasBinaryProducts N] {A : Type u} [PartialOrder A]

/-- The pointwise products `Z(a) × Y(b)` on the index of pairs `b ≤ a`. -/
@[expose] def pairProductDiagram (Z : Aᵒᵖ ⥤ N) (Y : A ⥤ N) : Index A ⥤ N where
  obj i := Z.obj (first.obj i) ⨯ Y.obj (second.obj i)
  map f := prod.map (Z.map (first.map f)) (Y.map (second.map f))
  map_id i := by
    simp only [CategoryTheory.Functor.map_id, prod.map_id_id]
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp, prod.map_map]

/-- The first projection of the pointwise products. -/
@[expose] def pairProductFst (Z : Aᵒᵖ ⥤ N) (Y : A ⥤ N) : pairProductDiagram Z Y ⟶ first ⋙ Z where
  app i := prod.fst
  naturality i j f := by
    change prod.map _ _ ≫ prod.fst = _
    rw [prod.map_fst]
    rfl

/-- The second projection of the pointwise products. -/
@[expose] def pairProductSnd (Z : Aᵒᵖ ⥤ N) (Y : A ⥤ N) : pairProductDiagram Z Y ⟶ second ⋙ Y where
  app i := prod.snd
  naturality i j f := by
    change prod.map _ _ ≫ prod.snd = _
    rw [prod.map_snd]
    rfl

end Products

/-! ### The standard replacement -/

section Replacement

variable {N : Type v} [Category.{u} N] [ModelCategory N] [IsLocallyPresentable.{u} N]
  [HasLimitsOfSize.{u, u} N]
  {I G : MorphismProperty N} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations N) (hG : G.rlp = fibrations N)

include hI hG in
/-- **Standardization in the proof of HTT Proposition A.3.6.15.** Input data whose spans
present homotopy products (hypothesis (i)) is replaced by standard data on the same index:
`X`, `Y` and `Z` become fibrant and every `P(a, b) → Z(a) × Y(b)` a trivial fibration. The
diagonal weak exponentials and the homotopy colimit (iv) pass to the replacement, and the
conclusion for the replacement gives the conclusion for the original cone of `Z`. -/
theorem ModelDiagram.exists_standardReplacement {A : Type u} [PartialOrder A] [OrderTop A]
    (d : ModelDiagram A N) (hprod : ∀ i, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i)) :
    ∃ d' : ModelDiagram A N, IsFibrant d'.X ∧ (∀ a, IsFibrant (d'.Y.obj a)) ∧
      (∀ a, IsFibrant (d'.Z.obj (op a))) ∧
      (∀ i, trivialFibrations N (prod.lift (d'.fst.app i) (d'.snd.app i))) ∧
      (∀ a, ExhibitsWeakExponential (prod.lift (d.fst.app (diagonal a)) (d.snd.app (diagonal a)))
          (d.eval.app (diagonal a)) →
        ExhibitsWeakExponential (prod.lift (d'.fst.app (diagonal a)) (d'.snd.app (diagonal a)))
          (d'.eval.app (diagonal a))) ∧
      (ModelIsHomotopyColimit d.yCocone → ModelIsHomotopyColimit d'.yCocone) ∧
      (IsHomotopyLimit d'.zCone → IsHomotopyLimit d.zCone) := by
  let R := fibReplacement hG
  let η := toFibReplacement hG
  have hη (X : N) : WeakEquivalence (η.app X) := toFibReplacement_weakEquivalence hG X
  have hR (X : N) : IsFibrant (R.obj X) := fibReplacement_fibrant hG X
  let Z' := d.Z ⋙ R
  let Y' := d.Y ⋙ R
  let g : d.P ⟶ pairProductDiagram Z' Y' :=
    { app := fun i ↦ prod.lift (d.fst.app i ≫ η.app _) (d.snd.app i ≫ η.app _)
      naturality := fun i j f ↦ by
        have h₁ := d.fst.naturality f
        have h₂ := d.snd.naturality f
        have h₃ := η.naturality (d.Z.map (first.map f))
        have h₄ := η.naturality (d.Y.map (second.map f))
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h₁ h₂ h₃ h₄
        apply prod.hom_ext
        · simp only [pairProductDiagram, Z', Y', R, Functor.comp_map, Category.assoc, prod.lift_fst,
            prod.lift_map, reassoc_of% h₁, h₃]
        · simp only [pairProductDiagram, Z', Y', R, Functor.comp_map, Category.assoc, prod.lift_snd,
            prod.lift_map, reassoc_of% h₂, h₄] }
  have hg (i : Index A) : WeakEquivalence (g.app i) := by
    have : IsFibrant (Z'.obj (first.obj i)) := hR _
    have : IsFibrant (Y'.obj (second.obj i)) := hR _
    exact (presentsHomotopyProduct_iff_weakEquivalence _ _).1
      ((presentsHomotopyProduct_iff_of_weakEquivalence (𝟙 _) (η.app _) (η.app _)
        (by simp) (by simp)).1 (hprod i))
  let := projectiveDiagramModelCategory (Index A) N I G hI hG
  obtain ⟨hfib, hweak, hcof⟩ := projectiveDiagramModelCategory_classes (J := Index A) I G hI hG
  let fac := factorizationData (trivialCofibrations (Index A ⥤ N)) (fibrations (Index A ⥤ N)) g
  have hi (i : Index A) : WeakEquivalence (fac.i.app i) :=
    (diagramWeakEquivalences_iff _).1 (hweak.le _ fac.hi.2) i
  have hpf (i : Index A) : fibrations N (fac.p.app i) :=
    (fibration_iff _).1 ((projectiveFibrations_iff _).1 (hfib.le _ fac.hp) i)
  have hpw (i : Index A) : WeakEquivalence (fac.p.app i) := by
    have e : fac.i.app i ≫ fac.p.app i = g.app i := congr_app fac.fac i
    exact weakEquivalence_of_precomp_of_fac e
  -- Extend the evaluation along the trivial cofibration `P → P'`.
  let cX := (Functor.const (Index A)).obj (R.obj d.X)
  have : Cofibration fac.i := (cofibration_iff _).2 fac.hi.1
  have : WeakEquivalence fac.i := (weakEquivalence_iff _).2 fac.hi.2
  have : Fibration (terminal.from cX) := by
    rw [fibration_iff, hfib]
    intro j
    exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal ((terminal.from cX).app j)
      (IsTerminal.isTerminalObj ((evaluation _ N).obj j) _ terminalIsTerminal)).1 (hR d.X))
  let sq : CommSq (d.eval ≫ (Functor.const (Index A)).map (η.app d.X)) fac.i
      (terminal.from cX) (terminal.from fac.Z) := ⟨terminal.hom_ext _ _⟩
  let d' : ModelDiagram A N :=
    { X := R.obj d.X
      Y := Y'
      Z := Z'
      P := fac.Z
      fst := fac.p ≫ pairProductFst Z' Y'
      snd := fac.p ≫ pairProductSnd Z' Y'
      eval := sq.lift }
  have hkey (i : Index A) : prod.lift (d'.fst.app i) (d'.snd.app i) = fac.p.app i := by
    apply prod.hom_ext <;> simp [d', pairProductFst, pairProductSnd]
  refine ⟨d', hR _, fun a ↦ hR _, fun a ↦ hR _, fun i ↦ ?_, fun a h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hkey]
    exact ⟨hpf i, (weakEquivalence_iff _).1 (hpw i)⟩
  · refine (exhibitsWeakExponential_iff_of_weakEquivalence (fac.i.app (diagonal a))
      (η.app _) (η.app _) (η.app d.X) ?_ ?_).1 h
    · rw [hkey, ← NatTrans.comp_app, fac.fac, prod.lift_map]
      rfl
    · exact (congr_app sq.fac_left (diagonal a)).symm
  · exact ModelIsHomotopyColimit.fibReplacement_map hG h
  · rw [d.zCone_eq_topCone]
    rw [d'.zCone_eq_topCone] at h
    exact (isHomotopyLimit_topCone_iff hI hG (d.Z.rightUnitor.inv ≫ Functor.whiskerLeft d.Z η)
      (fun a ↦ by simpa using hη _)).2 h

end Replacement

/-! ### HTT Proposition A.3.6.15 in a combinatorial simplicial model category -/

section Simplicial

variable {N : Type v} [Category.{u} N] [ModelCategory N] [EnrichedOrdinaryCategory SSet.{u} N]
  [IsLocallyPresentable.{u} N] [HasLimitsOfSize.{u, u} N]
  {I G : MorphismProperty N} [IsSmall.{u} I] [IsSmall.{u} G]
  (hI : I.rlp = trivialFibrations N) (hG : G.rlp = fibrations N)
  (T : SimplicialTensorCotensor (C := N)) (hT : T.IsModelCompatible)

include hI hG hT in
/-- **HTT Proposition A.3.6.15 in a combinatorial simplicial model category**, for
arbitrary input data. Assume

* (i) every `P(a, b) → Z(a), Y(b)` presents a homotopy product;
* (ii) every diagonal `Z(a) × Y(a) ← P(a, a) → X` exhibits `Z(a)` as a weak exponential of
  `X` by `Y(a)` (Definition A.3.6.1);
* (iii) homotopy products with every fibrant object preserve homotopy colimits (the
  homotopy-invariant form of Definition A.3.6.5, implied by condition (∗));
* (iv) the cocone of `Y` at the greatest element is a homotopy colimit.

Then the cone of `Z` at the greatest element is a homotopy limit. -/
theorem isHomotopyLimit_zCone_of_exhibitsWeakExponential {A : Type u} [PartialOrder A]
    [OrderTop A] (d : ModelDiagram A N)
    (hprod : ∀ i, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (hexp : ∀ a, ExhibitsWeakExponential (prod.lift (d.fst.app (diagonal a))
      (d.snd.app (diagonal a))) (d.eval.app (diagonal a)))
    (hmul : ∀ Y : N, IsFibrant Y → HomotopyProductPreservesHomotopyColimits.{u} Y)
    (hcol : ModelIsHomotopyColimit d.yCocone) :
    IsHomotopyLimit d.zCone := by
  obtain ⟨d', hX, hY, hZ, hp, hE, hC, hL⟩ := d.exists_standardReplacement hI hG hprod
  refine hL (isHomotopyLimit_zCone_of_standard hI hG T hT d' hX hY hZ hp ?_
    (fun C _ hC ↦ hmul C hC) (hC hcol))
  intro a h W V _ _ q hq
  exact ((d'.standardSpan a h).exhibitsWeakExponential_iff_mappingPullback_of_homotopyProduct
    T hT (hmul _ (hY a))).1 (hE a (hexp a)) q hq

include hI hG hT in
/-- **HTT Proposition A.3.6.15 in a combinatorial simplicial model category**, with
hypothesis (iii) the condition (∗) of Definition A.3.6.5 for every fibrant object, as
printed. -/
theorem isHomotopyLimit_zCone_of_multiplication {A : Type u} [PartialOrder A]
    [OrderTop A] (d : ModelDiagram A N)
    (hprod : ∀ i, PresentsHomotopyProduct (d.fst.app i) (d.snd.app i))
    (hexp : ∀ a, ExhibitsWeakExponential (prod.lift (d.fst.app (diagonal a))
      (d.snd.app (diagonal a))) (d.eval.app (diagonal a)))
    (hmul : ∀ Y : N, IsFibrant Y → MultiplicationPreservesHomotopyColimits.{u} Y)
    (hcol : ModelIsHomotopyColimit d.yCocone) :
    IsHomotopyLimit d.zCone :=
  isHomotopyLimit_zCone_of_exhibitsWeakExponential hI hG T hT d hprod hexp
    (fun Y hY ↦ by
      let := hY
      exact (hmul Y hY).homotopyProduct (IsCombinatorialModelCategory.of_rlp hI hG))
    hcol

include hT in
/-- The model hypotheses of the input, when every `Y(a)` is fibrant, prove HTT Proposition
A.3.6.15 in a combinatorial simplicial model category; no other fibrancy is assumed. -/
theorem isHomotopyLimit_zCone_of_modelHypotheses_of_fibrantY {A : Type u} [PartialOrder A]
    [OrderTop A] (d : ModelDiagram A N) (H : ModelHypotheses.{u, v, u, u} d)
    (hY : ∀ a, IsFibrant (d.Y.obj a)) :
    IsHomotopyLimit d.zCone := by
  obtain ⟨I', G', hSI, hSG, hI', hG'⟩ := H.generators
  let := hSI
  let := hSG
  refine isHomotopyLimit_zCone_of_multiplication hI' hG' T hT d H.product (fun a ↦ ?_)
    H.multiplication H.colimit
  have : IsFibrant ((second ⋙ d.Y).obj (diagonal a)) := hY a
  exact (H.weakExponential a).exhibitsWeakExponential

end Simplicial

end

end HigherToposTheory.WeakExponentialLimit
