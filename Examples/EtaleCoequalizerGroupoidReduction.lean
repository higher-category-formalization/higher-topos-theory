module

import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.EtaleParallelPairCommaIndex
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
import HigherToposTheory.Chapter6.EtaleCoproducts
import HigherToposTheory.Chapter6.EtaleOverCoproducts
import HigherToposTheory.Chapter6.EtaleToposSubcategory
import HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.TerminalShiftGroupoidCriterion
import HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.GeometricMorphismClasses
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.OpenSubsetSlices
import all Examples.EtaleToposSubcategory

/-!
# Examples for étale parallel-pair coequalizer reduction to groupoid realizations

Discriminating witnesses and negative controls for
`HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction`:

* **Moving étale parallel pair (`𝒮 ⇉ 𝒮 ⊔ 𝒮`):** the two coproduct legs
  `leg false, leg true : 𝒮 ⟶ 𝒮 ⊔ 𝒮` of the coproduct of two copies of the ∞-topos
  of spaces `𝒮` in `RTop^ét` are non-homotopic (`homMk leg₀ ≠ homMk leg₁`). We assemble
  them into a parallel pair `parallelPairDiagram leg₀ leg₁ : nerve PositiveIndex ⟶ RTop`,
  verify its factorization through `RTop^ét` via `range_positive_le_rTopEt_iff`, form its
  unconditional two-endpoint left Kan extension in `RTop^ét` via
  `exists_leftKanExtension_positiveIndexMap_rTopEt` and
  `range_le_rTopEt_of_isLeftKan_positiveIndexMap`, extend it to a coequalizer diagram
  `U : index ⟶ RTop` via `admitsCountableColimits_rTop`, and apply
  `exists_etaleSimplicialResolution_of_coequalizer`,
  `etaleCoequalizerLeg_of_etaleRealizationLeg`, and `terminalShift_rTopEt_realizes`.
* **Satisfiability of `EtaleGroupoidResolution` and terminal-shift Cartesianness:**
  the constant simplicial object `constSpaces` at `𝒮` in `RTop^ét` is a groupoid object
  in `RTop`, satisfies `isCartesianTransformation_terminalShift_rTopEt`, admits an
  explicit `EtaleGroupoidResolution`, and satisfies
  `etaleRealizationLeg_iff_of_etaleGroupoidResolution`.
* **Negative non-étale contrast:** using the non-étale geometric morphism from
  `Examples.EtaleToposSubcategory.exists_notMem_rTopEt`, the parallel pair
  `parallelPairDiagram (Edge.mk' eBad) (Edge.mk' eBad)` fails
  `Subcomplex.range D ≤ rTopEt` (via `range_positive_le_rTopEt_iff`), and no homotopic
  arrow in `Fun(Δ¹, RTop)` lies in `RTop^ét` (via `edge_mem_rTopEt_iff_of_areHomotopic`).
* **Negative non-groupoid contrast:** the simplicial 2-sphere `nonGroupoidSphere` in
  `nerve (AsSmall Type)` fails `IsGroupoidObject` and fails to have a Cartesian
  terminal-shift transformation (`isGroupoidObject_iff_isCartesianTransformation_terminalShift`),
  contrasting with the groupoid hypothesis of
  `isCartesianTransformation_terminalShift_rTopEt` and `EtaleGroupoidResolution`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.AugmentedParallelPair
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.EtaleCoequalizerGroupoidReduction

/-! ### 1. Parallel-pair diagrams from any two parallel edges -/

private def isOne (a : PositiveIndex.{2}) : Bool :=
  match AsSmall.down.obj a.obj.unop with
  | .degreeOne => true
  | _ => false

private theorem isOne_zero : isOne (zero.{2}) = false := rfl
private theorem isOne_one : isOne (one.{2}) = true := rfl

private theorem positiveIndex_zero_to_one_empty {a b : PositiveIndex.{2}}
    (ha : isOne a = false) (hb : isOne b = true) (f : a ⟶ b) : False := by
  rcases positiveIndex_cases a with rfl | rfl <;> rcases positiveIndex_cases b with rfl | rfl
  · exact Bool.noConfusion hb
  · exact zero_to_one_false f
  · exact Bool.noConfusion ha
  · exact Bool.noConfusion ha

private theorem positiveIndex_endo_eq_id {a b : PositiveIndex.{2}}
    (hab : isOne a = isOne b) (f : a ⟶ b) :
    ∃ h : a = b, f = eqToHom h := by
  rcases positiveIndex_cases a with rfl | rfl <;> rcases positiveIndex_cases b with rfl | rfl
  · refine ⟨rfl, ?_⟩
    apply InducedCategory.hom_ext; apply Quiver.Hom.unop_inj; apply ULift.ext; apply Subtype.ext
    exact (SimplexCategory.hom_zero_zero _).trans (SimplexCategory.hom_zero_zero _).symm
  · exact Bool.noConfusion hab
  · exact Bool.noConfusion hab
  · exact ⟨rfl, one_to_one_eq_id f⟩

private def cutMap {n : ℕ} (σ : (nerve PositiveIndex.{2}) _⦋n⦌) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if isOne (σ.obj i) then 0 else 1, by
    intro i j hij
    by_cases hi : isOne (σ.obj i) = true
    · simp only [hi, ↓reduceIte]; exact Fin.zero_le _
    · have hi' : isOne (σ.obj i) = false := Bool.eq_false_iff.2 hi
      by_cases hj : isOne (σ.obj j) = true
      · exact (positiveIndex_zero_to_one_empty hi' hj (σ.map (homOfLE hij))).elim
      · have hj' : isOne (σ.obj j) = false := Bool.eq_false_iff.2 hj
        simp [hi', hj']⟩

private def selectEdge {C : SSet.{2}} {x y : C _⦋0⦌} (e₀ e₁ : C.Edge x y) {n : ℕ}
    (σ : (nerve PositiveIndex.{2}) _⦋n⦌) : C _⦋1⦌ :=
  open Classical in
  if isOne (σ.obj 0) = true ∧ isOne (σ.obj (Fin.last n)) = false then
    if ((AsSmall.down.map (positiveToSimplex.map
        (σ.map (homOfLE (Fin.zero_le (Fin.last n))))).unop).toOrderHom 0).val = 0
    then e₀.edge else e₁.edge
  else e₀.edge

/-- Assemble any two parallel edges `e₀, e₁ : Edge x y` in a simplicial set `C` into a
parallel-pair diagram `nerve PositiveIndex ⟶ C`. -/
private def parallelPairDiagram {C : SSet.{2}} {x y : C _⦋0⦌} (e₀ e₁ : C.Edge x y) :
    nerve PositiveIndex.{2} ⟶ C where
  app n := TypeCat.ofHom fun σ ↦ C.map (cutMap σ).op (selectEdge e₀ e₁ σ)
  naturality m n f := by
    ext σ
    change C.map (cutMap (σ.whiskerLeft f.unop.toOrderHom.monotone.functor)).op
        (selectEdge e₀ e₁ (σ.whiskerLeft f.unop.toOrderHom.monotone.functor)) =
      C.map f (C.map (cutMap σ).op (selectEdge e₀ e₁ σ))
    have hcut : cutMap (σ.whiskerLeft f.unop.toOrderHom.monotone.functor) = f.unop ≫ cutMap σ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
    rw [hcut, op_comp, CategoryTheory.Functor.map_comp]
    change C.map f (C.map (cutMap σ).op _) = C.map f (C.map (cutMap σ).op _)
    by_cases h : isOne ((σ.whiskerLeft f.unop.toOrderHom.monotone.functor).obj 0) = true ∧
        isOne ((σ.whiskerLeft f.unop.toOrderHom.monotone.functor).obj (Fin.last _)) = false
    · have h0 : isOne (σ.obj 0) = true := by
        by_contra hc
        exact positiveIndex_zero_to_one_empty (Bool.eq_false_iff.2 hc) h.1
          (σ.map (homOfLE (Fin.zero_le _)))
      have hlast : isOne (σ.obj (Fin.last _)) = false := by
        by_contra hc
        exact positiveIndex_zero_to_one_empty h.2 (Bool.eq_true_of_not_eq_false hc)
          (σ.map (homOfLE (Fin.le_last _)))
      let i0 : Fin (m.unop.len + 1) := 0
      let i1 : Fin (m.unop.len + 1) := f.unop.toOrderHom 0
      let i2 : Fin (m.unop.len + 1) := f.unop.toOrderHom (Fin.last n.unop.len)
      let i3 : Fin (m.unop.len + 1) := Fin.last m.unop.len
      have h01 : i0 ≤ i1 := Fin.zero_le _
      have h12 : i1 ≤ i2 := f.unop.toOrderHom.monotone (Fin.zero_le _)
      have h23 : i2 ≤ i3 := Fin.le_last _
      obtain ⟨hEq0, hf0⟩ := positiveIndex_endo_eq_id (h0.trans h.1.symm) (σ.map (homOfLE h01))
      obtain ⟨hEq1, hf1⟩ := positiveIndex_endo_eq_id (h.2.trans hlast.symm) (σ.map (homOfLE h23))
      have hmap : σ.map (homOfLE (Fin.zero_le (Fin.last m.unop.len))) =
          eqToHom hEq0 ≫ σ.map (homOfLE h12) ≫ eqToHom hEq1 := by
        have hcomp : σ.map (homOfLE (Fin.zero_le (Fin.last m.unop.len))) =
            σ.map (homOfLE h01) ≫ σ.map (homOfLE h12) ≫ σ.map (homOfLE h23) :=
          (σ.map_comp (homOfLE h01) (homOfLE h12 ≫ homOfLE h23)).trans
            (congrArg (σ.map (homOfLE h01) ≫ ·) (σ.map_comp (homOfLE h12) (homOfLE h23)))
        exact hcomp.trans (by rw [hf0, hf1]; rfl)
      have hsel : selectEdge e₀ e₁ (σ.whiskerLeft f.unop.toOrderHom.monotone.functor) =
          selectEdge e₀ e₁ σ := by
        simp only [selectEdge, h, h0, hlast, and_self, ↓reduceIte]
        have hval_aux {a a' b b' : PositiveIndex.{2}} (ha : a = a') (hb : b' = b) (g : a' ⟶ b') :
            ((AsSmall.down.map (positiveToSimplex.map (eqToHom ha ≫ g ≫ eqToHom hb)).unop).toOrderHom
              0).val =
              ((AsSmall.down.map (positiveToSimplex.map g).unop).toOrderHom 0).val := by
          subst ha hb
          simp
        have hval : ((AsSmall.down.map (positiveToSimplex.map
            (σ.map (homOfLE h12))).unop).toOrderHom 0).val =
          ((AsSmall.down.map (positiveToSimplex.map
            (σ.map (homOfLE (Fin.zero_le (Fin.last m.unop.len))))).unop).toOrderHom 0).val := by
          rw [hmap]
          exact (hval_aux hEq0 hEq1 _).symm
        change (if ((AsSmall.down.map (positiveToSimplex.map
            (σ.map (homOfLE h12))).unop).toOrderHom 0).val = 0
            then e₀.edge else e₁.edge) = _
        rw [hval]
      rw [hsel]
    · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
      change C.map (f.unop ≫ cutMap σ).op _ = C.map (f.unop ≫ cutMap σ).op _
      have hconst : (∃ k : Fin 2, f.unop ≫ cutMap σ =
          SimplexCategory.const _ ⦋0⦌ 0 ≫ SimplexCategory.δ k) := by
        by_cases h1 : isOne ((σ.whiskerLeft f.unop.toOrderHom.monotone.functor).obj 0) = true
        · have h2 : isOne ((σ.whiskerLeft f.unop.toOrderHom.monotone.functor).obj (Fin.last _)) =
              true := by
            by_contra hc
            exact h ⟨h1, Bool.eq_false_iff.2 hc⟩
          refine ⟨1, ?_⟩
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          have hi : isOne (σ.obj (f.unop.toOrderHom i)) = true := by
            by_contra hc
            exact positiveIndex_zero_to_one_empty (Bool.eq_false_iff.2 hc) h2
              (σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.le_last i))))
          change (if isOne (σ.obj (f.unop.toOrderHom i)) then (0 : Fin 2) else 1) = 0
          simp [hi]
        · have h1' : isOne ((σ.whiskerLeft f.unop.toOrderHom.monotone.functor).obj 0) = false :=
            Bool.eq_false_iff.2 h1
          refine ⟨0, ?_⟩
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          have hi : isOne (σ.obj (f.unop.toOrderHom i)) = false := by
            by_contra hc
            exact positiveIndex_zero_to_one_empty h1' (Bool.eq_true_of_not_eq_false hc)
              (σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le i))))
          change (if isOne (σ.obj (f.unop.toOrderHom i)) then (0 : Fin 2) else 1) = 1
          simp [hi]
      obtain ⟨k, hk⟩ := hconst
      rw [hk, op_comp, CategoryTheory.Functor.map_comp]
      change C.map (SimplexCategory.const _ ⦋0⦌ 0).op (C.δ k _) =
        C.map (SimplexCategory.const _ ⦋0⦌ 0).op (C.δ k _)
      congr 1
      have hval (s : C _⦋1⦌) (hs : s = e₀.edge ∨ s = e₁.edge) :
          C.δ k s = C.δ k e₀.edge := by
        rcases hs with rfl | rfl
        · rfl
        · fin_cases k
          · exact e₁.tgt_eq.trans e₀.tgt_eq.symm
          · exact e₁.src_eq.trans e₀.src_eq.symm
      have hmem {k' : ℕ} (τ : (nerve PositiveIndex.{2}) _⦋k'⦌) :
          selectEdge e₀ e₁ τ = e₀.edge ∨ selectEdge e₀ e₁ τ = e₁.edge := by
        unfold selectEdge
        split_ifs <;> simp
      exact (hval _ (hmem _)).trans (hval _ (hmem _)).symm

private theorem parallelPairDiagram_endpoint {C : SSet.{2}} {x y : C _⦋0⦌}
    (e₀ e₁ : C.Edge x y) (e : Fin 2) :
    (parallelPairDiagram e₀ e₁).app (op ⦋1⦌) (ComposableArrows.mk₁ (endpoint e)) =
      if e = 0 then e₀.edge else e₁.edge := by
  change C.map (cutMap (ComposableArrows.mk₁ (endpoint e))).op
    (selectEdge e₀ e₁ (ComposableArrows.mk₁ (endpoint e))) = _
  have hcut : cutMap (ComposableArrows.mk₁ (endpoint e)) = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  rw [hcut, op_id, CategoryTheory.Functor.map_id]
  change selectEdge e₀ e₁ (ComposableArrows.mk₁ (endpoint e)) = _
  simp only [selectEdge]
  have h1 : isOne ((ComposableArrows.mk₁ (endpoint.{2} e)).obj 0) = true := rfl
  have h0 : isOne ((ComposableArrows.mk₁ (endpoint.{2} e)).obj (Fin.last 1)) = false := rfl
  simp only [h1, h0, and_self, ↓reduceIte]
  fin_cases e <;> rfl

/-! ### 2. Positive moving witness: the two coproduct legs `𝒮 ⇉ 𝒮 ⊔ 𝒮` in `RTop^ét` -/

private def spacesVertex : (rTopEt.{0} : SSet.{2}) _⦋0⦌ :=
  ⟨toposVertex isInfinityTopos_spaces, mem_rTopEt_vertex _⟩

private theorem vertexCarrier_spacesVertex : vertexCarrier spacesVertex.1.1 = spaces.{0} :=
  congrArg Subtype.val (Equiv.apply_symm_apply catInfinity.vertexEquiv.{1}
    (toSmallQuasicategory isInfinityTopos_spaces))

private abbrev point : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace
private abbrev empty : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace

private theorem edgePushforward_of_edge_eq {v₁ v₂ w₁ w₂ : (rTop.{0} : SSet.{2}) _⦋0⦌}
    (hv : v₁ = v₂) (hw : w₁ = w₂) (e₁ : Edge v₁ w₁) (e₂ : Edge v₂ w₂)
    (he : e₁.edge = e₂.edge) :
    edgePushforward e₁ =
      eqToHom (congrArg (fun v : (rTop.{0} : SSet.{2}) _⦋0⦌ ↦ vertexCarrier v.1) hv) ≫
        edgePushforward e₂ ≫
          eqToHom (congrArg (fun v : (rTop.{0} : SSet.{2}) _⦋0⦌ ↦ vertexCarrier v.1) hw.symm) := by
  subst hv hw
  have hE : e₁ = e₂ := Edge.ext he
  subst hE
  simp

private theorem nonempty_iso_of_areHomotopic_const_spaces {x y : spaces.{0} _⦋0⦌}
    (h : AreHomotopic (SSet.const x : (Δ[0] : SSet.{1}) ⟶ spaces.{0}) (SSet.const y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  let : ((ihom (Δ[0] : SSet.{1})).obj spaces.{0}).Quasicategory :=
    HigherToposTheory.quasicategory_ihom _ _
  obtain ⟨eIso⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let evPt := PointwiseIsomorphisms.evaluation (Δ[0] : SSet.{1}) spaces.{0}
    (stdSimplex.obj₀Equiv.symm 0)
  have hEvVal (z : spaces.{0} _⦋0⦌) :
      evPt.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (SSet.const z)) = z := by
    let p : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[0] : SSet.{1})).obj spaces.{0} :=
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (SSet.const z))
    have hcomp : p ≫ evPt = SSet.const z := by
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) =
          𝟙 (Δ[0] : SSet.{1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
      have hl : CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{1})) p =
          CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{1})) (𝟙 (Δ[0] : SSet.{1})) ≫
            ((Δ[0] : SSet.{1}) ◁ p) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have hFve : functionSpaceVertexEquiv (Δ[0] : SSet.{1}) spaces.{0} (SSet.const z) =
          SSet.yonedaEquiv (MonoidalClosed.curry
            (CartesianMonoidalCategory.fst (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) ≫ SSet.const z)) := by
        simp only [functionSpaceVertexEquiv, Equiv.trans_apply,
          MonoidalClosed.curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
          MonoidalClosed.curry', ← MonoidalClosed.curry_natural_left,
          CartesianMonoidalCategory.rightUnitor_hom]
        rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      have hUnc : MonoidalClosed.uncurry p =
          CartesianMonoidalCategory.fst (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1}) ≫
            SSet.const z := by
        dsimp only [p]
        rw [hFve, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
      change p ≫ CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev (Δ[0] : SSet.{1})).app spaces.{0} = _
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id,
        hconst, hl, Category.assoc, ← MonoidalClosed.uncurry_eq, hUnc,
        CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    have hy := congrArg SSet.yonedaEquiv hcomp
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at hy
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hEvVal x).symm) ≪≫
    (mapHomotopyCategory evPt).mapIso eIso ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hEvVal y))⟩

private theorem exists_leftKanExtension_of_eq
    {D₁ D₂ : nerve PositiveIndex.{2} ⟶ (rTop.{0} : SSet.{2})}
    (hEq : D₁ = D₂)
    (h : ∃ (e : LeftExtension positiveIndexMap.{2} D₁)
        (X : SimplicialObjectIn (rTopEt.{0} : SSet.{2})),
      e.IsLeftKan ∧ X ≫ rTopEt.{0}.ι = e.target) :
    ∃ (e : LeftExtension positiveIndexMap.{2} D₂)
      (X : SimplicialObjectIn (rTopEt.{0} : SSet.{2})),
      e.IsLeftKan ∧ X ≫ rTopEt.{0}.ι = e.target := by
  subst hEq; exact h

set_option backward.isDefEq.respectTransparency false in
/-- The two coproduct legs `𝒮 ⇉ 𝒮 ⊔ 𝒮` in `RTop^ét` are non-homotopic in `RTop`, admit an
étale two-endpoint left Kan extension in `RTop^ét`, extend to a coequalizer diagram in `RTop`
with an étale simplicial resolution, and reduce the étaleness of their coequalizer leg to the
zeroth leg of étale geometric realizations. -/
theorem movingEtaleParallelPair_coequalizerReduction :
    ∃ (q : simplicialJoin (nerve (Discrete (ULift.{2} Bool))) (Δ[0] : SSet.{2}) ⟶
          (rTopEt.{0} : SSet.{2}))
      (leg₀ leg₁ : (rTop.{0} : SSet.{2}).Edge spacesVertex.1 (colimitConeApex q).1),
      homMk leg₀ ≠ homMk leg₁ ∧
      Subcomplex.range (parallelPairDiagram leg₀ leg₁) ≤ rTopEt.{0} ∧
      (∃ (e : LeftExtension positiveIndexMap.{2} (parallelPairDiagram leg₀ leg₁))
          (X : SimplicialObjectIn (rTopEt.{0} : SSet.{2})),
        e.IsLeftKan ∧ X ≫ rTopEt.{0}.ι = e.target ∧
        Subcomplex.range e.target ≤ rTopEt.{0} ∧
        IsGeometricRealization
          (AugmentedSimplicialObjectIn.forget (SimplicialObjectIn.terminalShift (X ≫ rTopEt.{0}.ι)))
          (SimplicialObjectIn.terminalShift (X ≫ rTopEt.{0}.ι))) ∧
      (∃ U : AugmentedParallelPair.index.{2} ⟶ (rTop.{0} : SSet.{2}),
        IsCoequalizerDiagram U ∧
        nerveMap positiveInclusion.{2} ≫ U = parallelPairDiagram leg₀ leg₁ ∧
        (∃ (X : SimplicialObjectIn (rTopEt.{0} : SSet.{2}))
            (V : AugmentedSimplicialObjectIn (rTop.{0} : SSet.{2})),
          IsGeometricRealization (X ≫ rTopEt.{0}.ι) V ∧
          AreHomotopic (augmentationIndex.{2} ≫ U)
            (augmentedSimplicialObjectAugmentation.{2} ≫ V)) ∧
        ((∀ (X : SimplicialObjectIn (rTopEt.{0} : SSet.{2}))
            (V : AugmentedSimplicialObjectIn (rTop.{0} : SSet.{2})),
          IsGeometricRealization (X ≫ rTopEt.{0}.ι) V →
          SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{2} ≫ V) ∈
            rTopEt.{0}.obj (op ⦋1⦌)) →
          SSet.yonedaEquiv (augmentationIndex.{2} ≫ U) ∈ rTopEt.{0}.obj (op ⦋1⦌))) := by
  let : (rTop.{0} : SSet.{2}).Quasicategory := quasicategory_rTop
  let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  let : spaces.{0}.op.Quasicategory := quasicategory_op
  obtain ⟨q, hb, hq⟩ := admitsSmallCoproducts_rTopEt.{0} (ULift.{2} Bool) fun _ ↦ spacesVertex
  have hqR : IsCoproductDiagram (q ≫ rTopEt.{0}.ι) := preservesSmallCoproducts_rTopEt_ι _ q hq
  have hSrc (b : Bool) :
      (colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌) (discreteVertex (ULift.up b)) =
        spacesVertex.1 := by
    change ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) (discreteVertex (ULift.up b))).1 = _
    rw [hb, discreteDiagram_app_zero]
  have hApex : colimitConeApex (q ≫ rTopEt.{0}.ι) = (colimitConeApex q).1 := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ q ≫ rTopEt.{0}.ι) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  let leg (b : Bool) : (rTop.{0} : SSet.{2}).Edge spacesVertex.1 (colimitConeApex q).1 :=
    Edge.mk (colimitConeLeg (q ≫ rTopEt.{0}.ι) (discreteVertex (ULift.up b))).edge
      (by rw [Edge.src_eq, hSrc b]) (by rw [Edge.tgt_eq, hApex])
  have hLegEt (b : Bool) : (leg b).edge ∈ rTopEt.{0}.obj (op ⦋1⦌) :=
    hqR.leg_mem_rTopEt (ULift.up b)
  -- Show the two legs are genuinely distinct (non-homotopic in `RTop`).
  have hNe : homMk (leg false) ≠ homMk (leg true) := by
    intro hEq
    let σ : ULift.{1} Bool ≃ ULift.{2} Bool := Equiv.ulift.trans Equiv.ulift.symm
    choose Φ hΦ using fun i : ULift.{1} Bool ↦
      exists_geometricMorphism_edgePushforward
        (colimitConeLeg (q ≫ rTopEt.{0}.ι) (discreteVertex (σ i)))
    obtain ⟨ψ, -, hπ⟩ := hqR.exists_equivalence_pi σ Φ hΦ
    have hLegIso : AreHomotopic
        (edgePushforward (colimitConeLeg (q ≫ rTopEt.{0}.ι) (discreteVertex (ULift.up false))))
        (eqToHom (by rw [hSrc false, hSrc true]) ≫
          edgePushforward (colimitConeLeg (q ≫ rTopEt.{0}.ι) (discreteVertex (ULift.up true)))) := by
      have hF : AreHomotopic (edgePushforward (leg false)) (edgePushforward (leg true)) :=
        (homMk_eq_homMk_rTop_iff (leg false) (leg true)).1 hEq
      have heq (b : Bool) :
          edgePushforward (colimitConeLeg (q ≫ rTopEt.{0}.ι) (discreteVertex (ULift.up b))) =
            eqToHom (congrArg (fun v : (rTop.{0} : SSet.{2}) _⦋0⦌ ↦ vertexCarrier v.1) (hSrc b)) ≫
              edgePushforward (leg b) ≫
                eqToHom (congrArg (fun v : (rTop.{0} : SSet.{2}) _⦋0⦌ ↦ vertexCarrier v.1) hApex.symm) :=
        edgePushforward_of_edge_eq (hSrc b) hApex _ (leg b) rfl
      rw [heq false, heq true]
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using
        (hF.comp_left _).comp_right _
    have hσ (b : Bool) : σ (ULift.up b) = ULift.up b := rfl
    let e01 : vertexCarrier ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌)
          (discreteVertex (σ (ULift.up false)))).1 ≅
        vertexCarrier ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌)
          (discreteVertex (σ (ULift.up true)))).1 :=
      eqToIso (by rw [hσ, hσ, hSrc false, hSrc true])
    have hΦHom : AreHomotopic (Φ (ULift.up false)).pushforward
        (e01.hom ≫ (Φ (ULift.up true)).pushforward) := by
      rw [hΦ (ULift.up false), hΦ (ULift.up true)]
      exact hLegIso
    have := (Φ (ULift.up false)).sourceTopos.quasicategory_ambient
    have := (Φ (ULift.up true)).sourceTopos.quasicategory_ambient
    have := (Φ (ULift.up false)).targetTopos.quasicategory_ambient
    have hAdjIso : IsQuasicategoryLeftAdjoint e01.inv e01.hom :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [e01.inv_hom_id]; exact AreHomotopic.refl _)
        (by rw [e01.hom_inv_id]; exact AreHomotopic.refl _)
    have hAdjComp : IsQuasicategoryLeftAdjoint ((Φ (ULift.up true)).inverseImage ≫ e01.inv)
        (e01.hom ≫ (Φ (ULift.up true)).pushforward) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ (Φ (ULift.up true)).adjunction hAdjIso
    have hInvHom : AreHomotopic (Φ (ULift.up false)).inverseImage
        ((Φ (ULift.up true)).inverseImage ≫ e01.inv) :=
      (Φ (ULift.up false)).adjunction.areHomotopic_of_commonRightAdjoint
        (hAdjComp.of_areHomotopic_right hΦHom.symm)
    have hPiHom : AreHomotopic
        (Pi.π (fun j : ULift.{1} Bool ↦ vertexCarrier
          ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌) (discreteVertex (σ j))).1)
          (ULift.up false))
        (Pi.π (fun j : ULift.{1} Bool ↦ vertexCarrier
          ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌) (discreteVertex (σ j))).1)
          (ULift.up true) ≫ e01.inv) := by
      have h0 := (hπ (ULift.up false)).symm
      have h1 := (hπ (ULift.up true)).comp_right e01.inv
      have h2 : AreHomotopic (ψ.inverseImage ≫ (Φ (ULift.up false)).inverseImage)
          ((ψ.inverseImage ≫ (Φ (ULift.up true)).inverseImage) ≫ e01.inv) := by
        simpa only [Category.assoc] using hInvHom.comp_left ψ.inverseImage
      exact (h0.trans h2).trans h1
    let eC (b : Bool) : vertexCarrier ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌)
          (discreteVertex (σ (ULift.up b)))).1 ≅ spaces.{0} :=
      eqToIso (by rw [hσ, hSrc b]; exact vertexCarrier_spacesVertex)
    let uPt : (Δ[0] : SSet.{1}) ⟶ ∏ᶜ fun j : ULift.{1} Bool ↦ vertexCarrier
        ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌) (discreteVertex (σ j))).1 :=
      Pi.lift fun j ↦ match j with
        | ULift.up false => SSet.const ((eC false).inv.app (op ⦋0⦌) point)
        | ULift.up true => SSet.const ((eC true).inv.app (op ⦋0⦌) empty)
    have hPE : AreHomotopic (SSet.const point : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
        (SSet.const empty) := by
      have h1 := (hPiHom.comp_left uPt).comp_right (eC false).hom
      have hL : (uPt ≫ Pi.π (fun j : ULift.{1} Bool ↦ vertexCarrier
          ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌) (discreteVertex (σ j))).1)
          (ULift.up false)) ≫ (eC false).hom = SSet.const point := by
        rw [Pi.lift_comp_π]
        dsimp only
        rw [SSet.const_comp]
        have hv : (eC false).hom.app (op ⦋0⦌) ((eC false).inv.app (op ⦋0⦌) point) = point := by
          rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]; rfl
        rw [hv]
      have hR : (uPt ≫ Pi.π (fun j : ULift.{1} Bool ↦ vertexCarrier
          ((colimitConeDiagram (q ≫ rTopEt.{0}.ι)).app (op ⦋0⦌) (discreteVertex (σ j))).1)
          (ULift.up true) ≫ e01.inv) ≫ (eC false).hom = SSet.const empty := by
        rw [← Category.assoc uPt, Pi.lift_comp_π]
        dsimp only
        rw [Category.assoc]
        have heqE : e01.inv ≫ (eC false).hom = (eC true).hom := by
          dsimp only [e01, eC]; simp
        rw [heqE, SSet.const_comp]
        have hv : (eC true).hom.app (op ⦋0⦌) ((eC true).inv.app (op ⦋0⦌) empty) = empty := by
          rw [← NatTrans.comp_app_apply, Iso.inv_hom_id]; rfl
        rw [hv]
      rwa [hL, hR] at h1
    obtain ⟨iPE⟩ := nonempty_iso_of_areHomotopic_const_spaces hPE
    let cPt : spacesπ₀.obj (HomotopyCategory.mk point) := by
      rw [spacesπ₀_obj, spaces.vertexEquiv_ofKan]
      exact π₀.mk PUnit.unit
    have hImg : spacesπ₀.obj (HomotopyCategory.mk empty) :=
      (spacesπ₀.mapIso iPE).hom cPt
    rw [spacesπ₀_obj, spaces.vertexEquiv_ofKan] at hImg
    obtain ⟨x, -⟩ := π₀.mk_surjective hImg
    exact PEmpty.elim x
  -- Build the étale parallel pair and invoke all reduction theorems.
  let D := parallelPairDiagram (leg false) (leg true)
  have hRangeD : Subcomplex.range D ≤ rTopEt.{0} := by
    refine (range_positive_le_rTopEt_iff D).2 fun e ↦ ?_
    rw [parallelPairDiagram_endpoint]
    fin_cases e
    · exact hLegEt false
    · exact hLegEt true
  let DEt : nerve PositiveIndex.{2} ⟶ (rTopEt.{0} : SSet.{2}) := Subcomplex.lift D hRangeD
  obtain ⟨eKan', X, heKan', hX'⟩ := exists_leftKanExtension_of_eq (Subcomplex.lift_ι D hRangeD)
    (exists_leftKanExtension_positiveIndexMap_rTopEt DEt)
  have hRangeKan : Subcomplex.range eKan'.target ≤ rTopEt.{0} :=
    range_le_rTopEt_of_isLeftKan_positiveIndexMap hRangeD eKan' heKan'
  have hShift := (terminalShift_rTopEt_realizes X).1
  -- Extend `D` to a coequalizer diagram in `RTop` via `admitsCountableColimits_rTop`.
  have hPos : LeanFormalizations.Quasicategories.IsKappaSmall
      (nerve PositiveIndex.{2}) (Cardinal.aleph.{2} 1) := by
    have hCone : LeanFormalizations.Quasicategories.IsKappaSmall
        (simplicialRightCone (nerve PositiveIndex.{2})) (Cardinal.aleph.{2} 1) :=
      countablySmall_index.of_mono coequalizerConeIndexIso.hom
    exact @LeanFormalizations.Quasicategories.IsKappaSmall.of_mono _ _ _ hCone
      (simplicialJoinInl _ (Δ[0] : SSet.{2}))
      (LeanFormalizations.Quasicategories.mono_inl _ _)
  obtain ⟨qCo, hqCoBase, hqCoColim⟩ := admitsCountableColimits_rTop.{0} hPos D
  let U : AugmentedParallelPair.index.{2} ⟶ (rTop.{0} : SSet.{2}) :=
    coequalizerConeIndexIso.{2}.inv ≫ qCo
  have hUCo : IsCoequalizerDiagram U := by
    change IsColimitDiagram (coequalizerConeIndex ≫ U)
    rw [← coequalizerConeIndexIso_hom]
    dsimp only [U]
    rwa [Iso.hom_inv_id_assoc]
  have hUBase : nerveMap positiveInclusion.{2} ≫ U = D := by
    have hinl : simplicialRightConeDiagram.app (nerve PositiveIndex.{2}) ≫
        coequalizerConeIndexIso.{2}.hom = nerveMap positiveInclusion.{2} := by
      rw [coequalizerConeIndexIso_hom]
      exact nerveCoconeDiagram_inl coequalizerCocone.{2}
    rw [← hinl]
    change (simplicialRightConeDiagram.app (nerve PositiveIndex.{2}) ≫
      coequalizerConeIndexIso.{2}.hom) ≫ coequalizerConeIndexIso.{2}.inv ≫ qCo = D
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hqCoBase
  have hUEt : Subcomplex.range (nerveMap positiveInclusion.{2} ≫ U) ≤ rTopEt.{0} := by
    rwa [hUBase]
  obtain ⟨Xres, Vres, hVres, hHom⟩ := exists_etaleSimplicialResolution_of_coequalizer hUCo hUEt
  exact ⟨q, leg false, leg true, hNe, hRangeD,
    ⟨eKan', X, heKan', hX', hRangeKan, hShift⟩,
    ⟨U, hUCo, hUBase, ⟨Xres, Vres, hVres, hHom⟩,
      fun hReal ↦ etaleCoequalizerLeg_of_etaleRealizationLeg hReal hUCo hUEt⟩⟩

/-! ### 3. Satisfiability of `EtaleGroupoidResolution` and terminal-shift Cartesianness -/

private def constSpaces : SimplicialObjectIn (rTopEt.{0} : SSet.{2}) :=
  SSet.const spacesVertex

set_option backward.isDefEq.respectTransparency false in
/-- The constant simplicial object at `𝒮` in `RTop^ét` is a groupoid object in `RTop`,
has a Cartesian terminal shift with étale components, and yields a concrete satisfiability
witness for `EtaleGroupoidResolution` whose zeroth leg lies in `RTop^ét`. -/
theorem constSpaces_groupoidResolution_and_terminalShift :
    let V := SimplicialObjectIn.terminalShift (constSpaces ≫ rTopEt.{0}.ι)
    IsCartesianTransformation (SimplicialObjectIn.terminalShiftTransformation
        (constSpaces ≫ rTopEt.{0}.ι)) ∧
      ∃ _ : EtaleGroupoidResolution constSpaces V,
        SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{2} ≫ V) ∈
          rTopEt.{0}.obj (op ⦋1⦌) := by
  let : (rTop.{0} : SSet.{2}).Quasicategory := quasicategory_rTop
  have hConstEq : constSpaces ≫ rTopEt.{0}.ι = SSet.const spacesVertex.1 :=
    SSet.const_comp _ _
  have hGpd : IsGroupoidObject (constSpaces ≫ rTopEt.{0}.ι) := by
    rw [hConstEq]
    exact isGroupoidObject_const spacesVertex.1
  have hCart := (isCartesianTransformation_terminalShift_rTopEt hGpd).1
  let V := SimplicialObjectIn.terminalShift (constSpaces ≫ rTopEt.{0}.ι)
  have hVReal : IsGeometricRealization (constSpaces ≫ rTopEt.{0}.ι) V := by
    have h1 := (terminalShift_rTopEt_realizes constSpaces).1
    have hForget : AugmentedSimplicialObjectIn.forget V = constSpaces ≫ rTopEt.{0}.ι := by
      rw [SimplicialObjectIn.terminalShift_forget, hConstEq, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]
    rwa [hForget] at h1
  let compEdge : (Δ[1] : SSet.{2}) ⟶ augmentedSimplicialObjectCategory (rTop.{0} : SSet.{2}) :=
    SSet.const (functionSpaceVertexEquiv _ _ V)
  have hConstIso (v : augmentedSimplicialObjectIndex.{2} _⦋0⦌) :
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (compEdge ≫ PointwiseIsomorphisms.evaluation
          augmentedSimplicialObjectIndex.{2} (rTop.{0} : SSet.{2}) v)))) := by
    have hEq : SSet.yonedaEquiv (compEdge ≫ PointwiseIsomorphisms.evaluation
        augmentedSimplicialObjectIndex.{2} (rTop.{0} : SSet.{2}) v) =
        (Edge.id ((PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{2}
          (rTop.{0} : SSet.{2}) v).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ V))).edge := by
      rw [SSet.const_comp]
      exact congrArg (fun α : ⦋1⦌ ⟶ ⦋0⦌ ↦ (rTop.{0} : SSet.{2}).map α.op _) (by decide)
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct
      (Edge.id ((PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex.{2}
        (rTop.{0} : SSet.{2}) v).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ V)))).1
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq hEq.symm⟩
  let R : EtaleGroupoidResolution constSpaces V :=
    { target := constSpaces
      realization := V
      isGroupoid := hGpd
      isRealization := hVReal
      comparison := compEdge
      src_eq := SSet.comp_const _ _
      tgt_eq := SSet.comp_const _ _
      isIso_degreeZero := hConstIso _
      isIso_augmentation := hConstIso _ }
  have hLeg : SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{2} ≫ V) ∈
      rTopEt.{0}.obj (op ⦋1⦌) :=
    (etaleRealizationLeg_iff_of_etaleGroupoidResolution R).2
      ((terminalShift_rTopEt_realizes constSpaces).2.2 _
        ⟨SSet.yonedaEquiv augmentedSimplicialObjectAugmentation.{2}, by
          rw [← SSet.yonedaEquiv_comp]⟩)
  exact ⟨hCart, R, hLeg⟩

/-! ### 4. Negative non-étale and non-groupoid contrasts -/

/-- **Negative non-étale contrast:** a parallel pair built from a non-étale geometric morphism
in `RTop` fails `Subcomplex.range D ≤ rTopEt` (via `range_positive_le_rTopEt_iff`), and no
arrow homotopic to it in `Fun(Δ¹, RTop)` belongs to `RTop^ét` (via
`edge_mem_rTopEt_iff_of_areHomotopic`). -/
theorem nonEtaleParallelPair_negativeControl :
    ∃ (eBad : (rTop.{0} : SSet.{2}) _⦋1⦌)
      (D : nerve PositiveIndex.{2} ⟶ (rTop.{0} : SSet.{2})),
      ¬ Subcomplex.range D ≤ rTopEt.{0} ∧
      ∀ g : (Δ[1] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}),
        AreHomotopic (SSet.yonedaEquiv.symm eBad) g →
          SSet.yonedaEquiv g ∉ rTopEt.{0}.obj (op ⦋1⦌) := by
  obtain ⟨eBad, heBad⟩ := EtaleToposSubcategory.exists_notMem_rTopEt.{0}
  let D := parallelPairDiagram (Edge.mk' eBad) (Edge.mk' eBad)
  refine ⟨eBad, D, ?_, fun g hHom hg ↦ ?_⟩
  · intro hLe
    have h0 := (range_positive_le_rTopEt_iff D).1 hLe 0
    rw [parallelPairDiagram_endpoint] at h0
    exact heBad h0
  · have h1 := (edge_mem_rTopEt_iff_of_areHomotopic hHom).2 hg
    rw [Equiv.apply_symm_apply] at h1
    exact heBad h1

private abbrev SphereCell (a : SimplexCategory) : Type :=
  Option {f : a ⟶ ⦋2⦌ // Function.Surjective f.toOrderHom}

private def restrictSphereCell {a b : SimplexCategory} (g : b ⟶ a) (x : SphereCell a) :
    SphereCell b :=
  open Classical in
  x.bind fun f ↦
    if h : Function.Surjective (g ≫ f.val).toOrderHom then some ⟨g ≫ f.val, h⟩ else none

private theorem sphereCell_eq_none {n : ℕ} (hn : n < 2) (x : SphereCell ⦋n⦌) : x = none := by
  rcases x with _ | ⟨f, hf⟩
  · rfl
  · have h : Fintype.card (Fin 3) ≤ Fintype.card (Fin (n + 1)) :=
      Fintype.card_le_of_surjective f.toOrderHom hf
    simp only [Fintype.card_fin] at h
    omega

private def sphereCells : TerminalShift.Index.{1} ⥤ AsSmall.{1} Type where
  obj a := AsSmall.up.obj (SphereCell (AsSmall.down.obj a.unop))
  map f := AsSmall.up.map (TypeCat.ofHom (restrictSphereCell (AsSmall.down.map f.unop)))
  map_id a := by
    apply ULift.ext; apply ConcreteCategory.hom_ext; intro x
    rcases x with _ | ⟨f, hf⟩
    · rfl
    · change restrictSphereCell (𝟙 _) (some ⟨f, hf⟩) = some ⟨f, hf⟩
      simp [restrictSphereCell, hf]
  map_comp f g := by
    apply ULift.ext; apply ConcreteCategory.hom_ext; intro x
    rcases x with _ | ⟨h, hh⟩
    · rfl
    · change restrictSphereCell (AsSmall.down.map g.unop ≫ AsSmall.down.map f.unop) (some ⟨h, hh⟩) =
        restrictSphereCell (AsSmall.down.map g.unop)
          (restrictSphereCell (AsSmall.down.map f.unop) (some ⟨h, hh⟩))
      by_cases hf : Function.Surjective (AsSmall.down.map f.unop ≫ h).toOrderHom
      · have h1 : restrictSphereCell (AsSmall.down.map f.unop) (some ⟨h, hh⟩) =
            some ⟨AsSmall.down.map f.unop ≫ h, hf⟩ := dite_eq_left hf
        rw [h1]
        by_cases hgf : Function.Surjective
            (AsSmall.down.map g.unop ≫ AsSmall.down.map f.unop ≫ h).toOrderHom
        · have hgf' : Function.Surjective
              ((AsSmall.down.map g.unop ≫ AsSmall.down.map f.unop) ≫ h).toOrderHom := by
            rwa [Category.assoc]
          change (if h : _ then some _ else none) = (if h : _ then some _ else none)
          rw [dite_eq_left hgf', dite_eq_left hgf]
          exact congrArg some (Subtype.ext (Category.assoc _ _ _))
        · have hgf' : ¬ Function.Surjective
              ((AsSmall.down.map g.unop ≫ AsSmall.down.map f.unop) ≫ h).toOrderHom := by
            rwa [Category.assoc]
          change (if h : _ then some _ else none) = (if h : _ then some _ else none)
          rw [dite_eq_right hgf', dite_eq_right hgf]
      · have h1 : restrictSphereCell (AsSmall.down.map f.unop) (some ⟨h, hh⟩) = none :=
          dite_eq_right hf
        rw [h1]
        have hgf' : ¬ Function.Surjective
            ((AsSmall.down.map g.unop ≫ AsSmall.down.map f.unop) ≫ h).toOrderHom := by
          intro hsurj
          exact hf fun w ↦ by
            obtain ⟨u, hu⟩ := hsurj w
            exact ⟨(AsSmall.down.map g.unop).toOrderHom u, hu⟩
        change (if h : _ then some _ else none) = none
        rw [dite_eq_right hgf']

private def nonGroupoidSphere : SimplicialObjectIn (nerve (AsSmall.{1} Type)) :=
  TerminalShift.indexIso.inv ≫ nerveMap sphereCells

set_option backward.isDefEq.respectTransparency false in
/-- **Negative non-groupoid contrast:** dropping `IsGroupoidObject` breaks the Cartesian
terminal-shift property (`isGroupoidObject_iff_isCartesianTransformation_terminalShift`):
the simplicial 2-sphere `nonGroupoidSphere` is not a groupoid object and its terminal shift
is not a Cartesian transformation. -/
theorem nonGroupoidSphere_not_cartesianShift :
    ¬ IsGroupoidObject nonGroupoidSphere ∧
      ¬ IsCartesianTransformation nonGroupoidSphere.terminalShiftTransformation := by
  suffices h : ¬ IsGroupoidObject nonGroupoidSphere from
    ⟨h, fun hC ↦ h ((SimplicialObjectIn.isGroupoidObject_iff_isCartesianTransformation_terminalShift
      nonGroupoidSphere).2 hC)⟩
  intro hGpd
  have hCart := (isCartesianTransformation_iff_cartesianEdges _).1
    ((SimplicialObjectIn.isGroupoidObject_iff_isCartesianTransformation_terminalShift _).1 hGpd)
  let vertexZero : (op (AsSmall.up.obj ⦋1⦌) : TerminalShift.Index.{1}) ⟶
      op (AsSmall.up.obj ⦋0⦌) :=
    (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2))).op
  let testEdge : (Δ[1] : SSet.{1}) ⟶ (simplexCategoryNerve.{1}).op :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ vertexZero : nerve TerminalShift.Index.{1} _⦋1⦌) ≫
      TerminalShift.indexIso.hom
  have hEdgeCart := hCart testEdge
  have hTgt : (testEdge ≫ nonGroupoidSphere.terminalShiftTransformation) ≫ arrowEndpoint _ 1 =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (sphereCells.map vertexZero) :
        nerve (AsSmall.{1} Type) _⦋1⦌) := by
    rw [Category.assoc, SimplicialObjectIn.terminalShiftTransformation_target]
    dsimp only [testEdge, nonGroupoidSphere]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerveMap_app_mk₁ sphereCells vertexZero
  have hSrc : (testEdge ≫ nonGroupoidSphere.terminalShiftTransformation) ≫ arrowEndpoint _ 0 =
      SSet.yonedaEquiv.symm
        (ComposableArrows.mk₁ (sphereCells.map (TerminalShift.indexShift.map vertexZero)) :
          nerve (AsSmall.{1} Type) _⦋1⦌) := by
    rw [Category.assoc, SimplicialObjectIn.terminalShiftTransformation_source,
      SimplicialObjectIn.terminalShift_forget]
    dsimp only [testEdge, nonGroupoidSphere]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, NatTrans.comp_app_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, nerveMap_app_mk₁, nerveMap_app_mk₁]
  have hTargetIso : IsIso (sphereCells.map vertexZero) := by
    have : IsIso (TypeCat.ofHom (restrictSphereCell (SimplexCategory.δ (1 : Fin 2)))) :=
      (isIso_iff_bijective _).2
        ⟨fun x y _ ↦ (sphereCell_eq_none (by decide) x).trans
          (sphereCell_eq_none (by decide) y).symm,
          fun y ↦ ⟨none, (sphereCell_eq_none (by decide) y).symm⟩⟩
    exact inferInstanceAs (IsIso (AsSmall.up.map
      (TypeCat.ofHom (restrictSphereCell (SimplexCategory.δ (1 : Fin 2))))))
  have hNerveIso {D : Type 1} [Category.{1} D] {x y : D} (f : x ⟶ y) :
      IsEquivalenceEdge ((@SSet.yonedaEquiv (nerve D) ⦋1⦌).symm (ComposableArrows.mk₁ f)) ↔
        IsIso f := by
    constructor
    · intro h
      have hl := hasLiftingProperty_of_isOrthogonal_nerve
        (isOrthogonal_of_isEquivalenceEdge_left (g := (@SSet.yonedaEquiv (nerve D) ⦋1⦌).symm
          (ComposableArrows.mk₁ f)) h)
      have sq : CommSq (𝟙 x) f f (𝟙 y) := ⟨by simp⟩
      have := hl.sq_hasLift sq
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    · intro h
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      have I : (nerve.edgeMk f).InvStruct :=
        { inv := nerve.edgeMk (inv f)
          homInvId := by
            rw [← nerve.edgeMk_id]
            exact ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (by simp)).some
          invHomId := by
            rw [← nerve.edgeMk_id]
            exact ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (by simp)).some }
      exact ⟨I.ofEq (Equiv.apply_symm_apply _ _).symm⟩
  have hc : IsEquivalenceEdge (testEdge ≫ nonGroupoidSphere.terminalShiftTransformation) := by
    have : InnerFibration (arrowEndpoint (nerve (AsSmall.{1} Type)) 1) := arrowTarget_innerFibration
    rw [IsEquivalenceEdge, isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint _ 1),
      SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
    refine ⟨hEdgeCart, isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv
      ((testEdge ≫ nonGroupoidSphere.terminalShiftTransformation) ≫ arrowEndpoint _ 1))) _ ?_ ?_⟩
    · rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp]
    · rw [hTgt]
      exact (hNerveIso _).2 hTargetIso
  have hs := map_equivalenceEdge (arrowEndpoint _ 0) _ hc
  rw [hSrc, hNerveIso] at hs
  have hb := (isIso_iff_bijective
    (AsSmall.down.map (sphereCells.map (TerminalShift.indexShift.map vertexZero)))).1 inferInstance
  let top : SphereCell ⦋2⦌ := some ⟨𝟙 _, Function.surjective_id⟩
  have ht : top = none := hb.injective
    ((sphereCell_eq_none (n := 1) (by decide) _).trans
      (sphereCell_eq_none (n := 1) (by decide) _).symm)
  exact Option.some_ne_none _ ht

end HigherToposTheory.Examples.EtaleCoequalizerGroupoidReduction

end
