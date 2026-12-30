module

public import HigherToposTheory.Chapter6.RealizationRelativeOuterSkeleton
public import HigherToposTheory.Chapter6.RealizationOuterDegeneracyFiltration
import HigherToposTheory.Chapter1.HomotopyPushout
import HigherToposTheory.Chapter1.GeometricKanComparison

/-! The outer skeleton preserves weak equivalences in the prescribed rows.
The induction adjoins split degeneracy images in order of their source degree. -/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

noncomputable section

local instance outerSkeletonWeakEquivalenceKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

local instance outerSkeletonWeakEquivalenceKanModelTwoOutOfThree : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem cofibration_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] : Cofibration f :=
  (modelCategoryQuillen.cofibration_iff f).2 inferInstance

private theorem sSet_cofibrant (X : SSet.{u}) : IsCofibrant X :=
  (isCofibrant_iff X).2 (cofibration_of_mono _)

private def WeakOnSubcomplex {X Y : SSet.{u}} (q : X ⟶ Y) (A : X.Subcomplex) (B : Y.Subcomplex) : Prop :=
  ∃ f : (A : SSet.{u}) ⟶ (B : SSet.{u}), f ≫ B.ι = A.ι ≫ q ∧ simplicialGeometricWeakEquivalences f

/-- Gluing the actual spans of subcomplexes preserves the supplied weak
equivalences at the two pieces and at their intersection. -/
private theorem weakOnSubcomplex_sup {X Y : SSet.{u}} (q : X ⟶ Y)
    {A B : X.Subcomplex} {A' B' : Y.Subcomplex}
    (hA : WeakOnSubcomplex q A A') (hB : WeakOnSubcomplex q B B')
    (hI : WeakOnSubcomplex q (A ⊓ B) (A' ⊓ B')) :
    WeakOnSubcomplex q (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨a, ha, hwa⟩ := hA
  obtain ⟨b, hb, hwb⟩ := hB
  obtain ⟨c, hc, hwc⟩ := hI
  have hF : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := { inf_eq := rfl, sup_eq := rfl }
  have hG : Subcomplex.BicartSq (A' ⊓ B') A' B' (A' ⊔ B') := { inf_eq := rfl, sup_eq := rfl }
  let R : CofibrantSpanResolution (Subcomplex.homOfLE hG.le₁₂) (Subcomplex.homOfLE hG.le₁₃) :=
    { apex := (A ⊓ B : X.Subcomplex)
      left := A
      right := B
      i := Subcomplex.homOfLE hF.le₁₂
      j := Subcomplex.homOfLE hF.le₁₃
      π := c
      π₀ := a
      π₁ := b
      i_π₀ := by
        apply (cancel_mono A'.ι).1
        rw [Category.assoc, Category.assoc, ha, Subcomplex.homOfLE_ι_assoc, Subcomplex.homOfLE_ι, hc]
      j_π₁ := by
        apply (cancel_mono B'.ι).1
        rw [Category.assoc, Category.assoc, hb, Subcomplex.homOfLE_ι_assoc, Subcomplex.homOfLE_ι, hc]
      cofibrant_apex := sSet_cofibrant _
      cofibration_i := cofibration_of_mono _
      cofibration_j := cofibration_of_mono _
      weakEquivalence_π := (weakEquivalence_iff _).2 hwc
      weakEquivalence_π₀ := (weakEquivalence_iff _).2 hwa
      weakEquivalence_π₁ := (weakEquivalence_iff _).2 hwb }
  let : Cofibration (Subcomplex.homOfLE hG.le₁₃) := cofibration_of_mono _
  have hout := isHomotopyPushout_of_isPushout hG.isPushout (Or.inl ⟨sSet_cofibrant _, sSet_cofibrant _⟩)
  have hw := (isHomotopyPushout_iff hG.isPushout.toCommSq R).1 hout
  let e := hF.isPushout.isoPushout
  let f := e.hom ≫ R.comparison hG.isPushout.toCommSq
  have hl : Subcomplex.homOfLE hF.le₂₄ ≫ f = a ≫ Subcomplex.homOfLE hG.le₂₄ := by
    change Subcomplex.homOfLE hF.le₂₄ ≫ e.hom ≫ R.comparison hG.isPushout.toCommSq = _
    rw [← Category.assoc, IsPushout.inl_isoPushout_hom]
    exact R.inl_comparison hG.isPushout.toCommSq
  have hr : Subcomplex.homOfLE hF.le₃₄ ≫ f = b ≫ Subcomplex.homOfLE hG.le₃₄ := by
    change Subcomplex.homOfLE hF.le₃₄ ≫ e.hom ≫ R.comparison hG.isPushout.toCommSq = _
    rw [← Category.assoc, IsPushout.inr_isoPushout_hom]
    exact R.inr_comparison hG.isPushout.toCommSq
  refine ⟨f, ?_, ?_⟩
  · apply hF.isPushout.hom_ext
    · rw [← Category.assoc, hl, Category.assoc, Subcomplex.homOfLE_ι, ha, Subcomplex.homOfLE_ι_assoc]
    · rw [← Category.assoc, hr, Category.assoc, Subcomplex.homOfLE_ι, hb, Subcomplex.homOfLE_ι_assoc]
  · exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) ((weakEquivalence_iff _).1 hw)

private theorem weakOnSubcomplex_image {X Y X' Y' : SSet.{u}}
    (q : X' ⟶ Y') (f : X ⟶ X') (g : Y ⟶ Y') [Mono f] [Mono g]
    {A : X.Subcomplex} {B : Y.Subcomplex}
    (a : (A : SSet.{u}) ⟶ (B : SSet.{u}))
    (w : (A.ι ≫ f) ≫ q = a ≫ B.ι ≫ g) (ha : simplicialGeometricWeakEquivalences a) :
    WeakOnSubcomplex q (A.image f) (B.image g) := by
  let u := A.toImage f
  let v := B.toImage g
  let : Mono u := mono_of_mono_fac (Subcomplex.toImage_ι A f)
  let : Mono v := mono_of_mono_fac (Subcomplex.toImage_ι B g)
  let : IsIso u := isIso_of_mono_of_epi u
  let : IsIso v := isIso_of_mono_of_epi v
  refine ⟨inv u ≫ a ≫ v, ?_, simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ ha (simplicialGeometricWeakEquivalences.of_isIso _))⟩
  calc
    _ = inv u ≫ a ≫ B.ι ≫ g := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun t ↦ inv u ≫ a ≫ t) (Subcomplex.toImage_ι B g)
    _ = inv u ≫ (A.ι ≫ f) ≫ q := by rw [← w]
    _ = _ := by
      have hu : inv u ≫ (A.ι ≫ f) = (A.image f).ι :=
        (asIso u).inv_comp_eq.mpr (Subcomplex.toImage_ι A f).symm
      rw [← Category.assoc, hu]

private theorem weakOnSubcomplex_bot {X Y : SSet.{u}} (q : X ⟶ Y) :
    WeakOnSubcomplex q ⊥ ⊥ := by
  let e := (Subcomplex.isInitialBot (X := X)).uniqueUpToIso (Subcomplex.isInitialBot (X := Y))
  exact ⟨e.hom, Subcomplex.isInitialBot.hom_ext _ _, simplicialGeometricWeakEquivalences.of_isIso _⟩

private theorem weakOnSubcomplex_top {X Y : SSet.{u}} (q : X ⟶ Y)
    (hq : simplicialGeometricWeakEquivalences q) : WeakOnSubcomplex q ⊤ ⊤ := by
  let e₀ := Subcomplex.topIso X
  let e₁ := Subcomplex.topIso Y
  refine ⟨e₀.hom ≫ q ≫ e₁.inv, ?_, simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.comp_mem _ _
      hq (simplicialGeometricWeakEquivalences.of_isIso _))⟩
  change e₀.hom ≫ q ≫ e₁.inv ≫ e₁.hom = e₀.hom ≫ q
  rw [Iso.inv_hom_id, Category.comp_id]

private theorem mono_degeneracy {m k : ℕ} (F : Diagram.{u}) (e : OuterEpi m k) :
    Mono (F.map e.val.op) := by
  let : Epi e.val := e.property
  let : IsSplitEpi e.val := isSplitEpi_of_epi _
  have h : F.map e.val.op ≫ F.map (section_ e.val).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, IsSplitEpi.id, op_id]
    exact CategoryTheory.Functor.map_id _ _
  exact mono_of_mono_fac h

private theorem weakOnSubcomplex_degeneracy_image {F G : Diagram.{u}} (q : F ⟶ G)
    {m k : ℕ} (e : OuterEpi m k) {A : (F.obj (op ⦋k⦌)).Subcomplex}
    {B : (G.obj (op ⦋k⦌)).Subcomplex} (h : WeakOnSubcomplex (q.app (op ⦋k⦌)) A B) :
    WeakOnSubcomplex (q.app (op ⦋m⦌)) (A.image (F.map e.val.op)) (B.image (G.map e.val.op)) := by
  obtain ⟨v, hv, hw⟩ := h
  let : Mono (F.map e.val.op) := mono_degeneracy F e
  let : Mono (G.map e.val.op) := mono_degeneracy G e
  refine weakOnSubcomplex_image _ _ _ v ?_ hw
  calc
    _ = A.ι ≫ (F.map e.val.op ≫ q.app (op ⦋m⦌)) := Category.assoc _ _ _
    _ = A.ι ≫ (q.app (op ⦋k⦌) ≫ G.map e.val.op) := congrArg (A.ι ≫ ·) (q.naturality e.val.op)
    _ = _ := by rw [← Category.assoc, ← hv, Category.assoc]

/-- Weak equivalences in the rows strictly below `k` induce weak equivalences
on the actual lower skeleton in every outer row. -/
private theorem weakOnSubcomplex_lowerOuterRow {F G : Diagram.{u}} (q : F ⟶ G) (k : ℕ)
    (hq : ∀ d : ℕ, d < k → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌))) (m : ℕ) :
    WeakOnSubcomplex (q.app (op ⦋m⦌)) (lowerOuterRow F m k) (lowerOuterRow G m k) := by
  induction k generalizing m with
  | zero =>
      rw [lowerOuterRow_zero, lowerOuterRow_zero]
      exact weakOnSubcomplex_bot _
  | succ k ih =>
      classical
      have hsmall (j : ℕ) := ih (fun d hd ↦ hq d (Nat.lt_succ_of_lt hd)) j
      have hThis : ∀ T : Finset (OuterEpi m k),
          WeakOnSubcomplex (q.app (op ⦋m⦌)) (partialOuterRow F (T : Set (OuterEpi m k)))
            (partialOuterRow G (T : Set (OuterEpi m k))) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
            rw [Finset.coe_empty, partialOuterRow_empty, partialOuterRow_empty]
            exact hsmall m
        | @insert e T he ihT =>
            have hnew : WeakOnSubcomplex (q.app (op ⦋m⦌))
                (Subcomplex.range (F.map e.val.op)) (Subcomplex.range (G.map e.val.op)) := by
              simpa only [Subcomplex.image_top] using weakOnSubcomplex_degeneracy_image q e
                (weakOnSubcomplex_top (q.app (op ⦋k⦌)) (hq k (Nat.lt_succ_self k)))
            have hinter : WeakOnSubcomplex (q.app (op ⦋m⦌))
                (Subcomplex.range (F.map e.val.op) ⊓ partialOuterRow F (T : Set (OuterEpi m k)))
                (Subcomplex.range (G.map e.val.op) ⊓ partialOuterRow G (T : Set (OuterEpi m k))) := by
              rw [inf_partialOuterRow_eq_image_lowerOuterRow F _ e he,
                inf_partialOuterRow_eq_image_lowerOuterRow G _ e he]
              exact weakOnSubcomplex_degeneracy_image q e (hsmall k)
            rw [Finset.coe_insert, partialOuterRow_insert, partialOuterRow_insert]
            exact weakOnSubcomplex_sup _ hnew ihT hinter
      let _ : Fintype (OuterEpi m k) := Fintype.ofFinite _
      simpa only [Finset.coe_univ, ← lowerOuterRow_succ] using hThis Finset.univ

/-- The filtration by outer epimorphisms generates exactly the subcomplex
generated by all maps from rows through the cutoff. -/
theorem lowerOuterRow_eq_outerSkeletonRow (F : Diagram.{u}) (m n : ℕ) :
    lowerOuterRow F m (n + 1) = outerSkeletonRow F n (op ⦋m⦌) := by
  ext r x
  rw [mem_lowerOuterRow]
  change _ ↔ ∃ (d : SimplexCategoryᵒᵖ), d.unop.len ≤ n ∧
    ∃ (a : d ⟶ op ⦋m⦌) (y : (F.obj d).obj r), (F.map a).app r y = x
  constructor
  · rintro ⟨l, e, y, hy⟩
    exact ⟨op ⦋l.1⦌, Nat.le_of_lt_succ l.2, e.val.op, y, hy⟩
  · rintro ⟨d, hd, a, y, hy⟩
    let j := image a.unop
    let h := factorThruImage a.unop
    let e : ⦋m⦌ ⟶ ⦋j.len⦌ := h
    let : Epi e := inferInstanceAs (Epi h)
    let b : d ⟶ op ⦋j.len⦌ := (image.ι a.unop).op
    have hd' : j.len < n + 1 :=
      Nat.lt_succ_of_le ((SimplexCategory.len_le_of_mono (image.ι a.unop)).trans hd)
    have he : b ≫ e.op = a := Quiver.Hom.unop_inj (image.fac a.unop)
    refine ⟨⟨j.len, hd'⟩, ⟨e, inferInstance⟩, (F.map b).app r y, ?_⟩
    calc
      _ = (F.map (b ≫ e.op)).app r y :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp b e.op) r) y).symm
      _ = _ := by rw [he]; exact hy

/-- The original weak equivalences through degree `n` induce a weak
equivalence on the actual outer `n)-skeleton in every row. -/
theorem outerSkeletonRowMap_weak {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (hq : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌)))
    (d : SimplexCategoryᵒᵖ) : simplicialGeometricWeakEquivalences (outerSkeletonRowMap q n d) := by
  have hd : op ⦋d.unop.len⦌ = d := by rw [SimplexCategory.mk_len, op_unop]
  obtain ⟨f, hf, hw⟩ : WeakOnSubcomplex (q.app d) (outerSkeletonRow F n d) (outerSkeletonRow G n d) := by
    have h := weakOnSubcomplex_lowerOuterRow q (n + 1)
      (fun m hm ↦ hq m (Nat.le_of_lt_succ hm)) d.unop.len
    rw [lowerOuterRow_eq_outerSkeletonRow, lowerOuterRow_eq_outerSkeletonRow, hd] at h
    exact h
  have he : f = outerSkeletonRowMap q n d :=
    (cancel_mono (outerSkeletonRow G n d).ι).1 (hf.trans (outerSkeletonRowMap_ι q n d).symm)
  exact he ▸ hw

end

end HigherToposTheory.RealizationConnectivity
