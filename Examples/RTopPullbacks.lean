module

import HigherToposTheory.Chapter6.RTopPullbacks
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving pullback squares in `RTop` via Observations (a) and (b) of HTT Proposition 6.3.4.6

Let `Line = ℝ`, `HalfLine = (-∞, 1] ⊂ ℝ` (the closed complement of `U = (1, ∞)`),
`ZeroPt = {0} ⊂ HalfLine` (the closed complement of `V = ℝ ∖ {0}`), `Two = {false, true}`
mapping into `HalfLine` via `false ↦ 0`, `true ↦ 1`, and `TruePt = {true} ⊂ Two` (the closed
complement of `OFalse = {false}`).

1. The closed immersion `iU_* : Shv((-∞, 1]) ⟶ Shv(ℝ)` is a fully faithful geometric morphism
   (`isFullyFaithful_iU`), hence a monomorphism in `RTop` (`isMonomorphism_rTopSide_iU`), and is
   **not** an equivalence (`not_isIso_rTopSide_iU`, witnessed by the point `2 ∈ ℝ`).
2. Both legs `pZ_* : Shv({false, true}) ⟶ Shv((-∞, 1])` and `k_* : Shv({0}) ⟶ Shv((-∞, 1])` of
   the cospan over `Shv((-∞, 1])` are **not** equivalences in `RTop` (`not_isIso_rTopSide_pZ`,
   witnessed by `-1 ∈ (-∞, 1]`; `not_isIso_rTopSide_k`, witnessed by `1 ∈ (-∞, 1]`).
3. Postcomposing the cospan with `iU_*` gives `(p_* : Shv({false, true}) ⟶ Shv(ℝ),
   iV_* : Shv({0}) ⟶ Shv(ℝ))`, which admits a pullback square in `RTop` by HTT Proposition 7.3.2.12.
   Observation (a) of HTT Proposition 6.3.4.6 (`exists_isPullbackSquare_rTop_of_target_localization`)
   therefore unconditionally produces a pullback square for `(pZ_*, k_*)` in `RTop`
   (`exists_isPullbackSquare_halfLine`).
4. The closed immersion `jTrue_* : Shv({true}) ⟶ Shv({false, true})` is a fully faithful
   geometric morphism (`isFullyFaithful_jTrue`) and is **not** an equivalence
   (`not_isIso_rTopSide_jTrue`, witnessed by `false ∈ {false, true}`). Unconditional Observation (b)
   of HTT Proposition 6.3.4.6 (`exists_isPullbackSquare_rTop_of_source_localization_one`, using
   HTT Proposition 6.2.1.2 from `main`) therefore produces a pullback square in `RTop` for the
   restricted cospan `(jTrue_* ≫ pZ_*, k_*)` over `Shv((-∞, 1])`
   (`exists_isPullbackSquare_truePt_halfLine`).
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.RTopPullbacks
open scoped Simplicial

namespace RTopPullbacksExamples

noncomputable section

/-- The discrete space with two points. -/
abbrev Two : Type 1 := ULift.{1} Bool

/-- The real line. -/
abbrev Line : Type 1 := ULift.{1} ℝ

/-- The space with one point. -/
abbrev Pt : Type 1 := PUnit.{2}

instance : Small.{0} Two := inferInstance
instance : Small.{0} Line := inferInstance
instance : Small.{0} Pt := inferInstance

/-- The open ray `(1, ∞)` in `ℝ`. -/
def U : Opens Line := ⟨{x | (1 : ℝ) < x.down}, isOpen_lt continuous_const continuous_uliftDown⟩

/-- The complement of `0` in `ℝ`. -/
def V : Opens Line := ⟨{x | x.down ≠ 0}, isOpen_ne.preimage continuous_uliftDown⟩

/-- The complement of `{0, 1}` in `ℝ`. -/
def W : Opens Line :=
  ⟨{x | x.down ≠ 0} ∩ {x | x.down ≠ (1 : ℝ)},
    (isOpen_ne.preimage continuous_uliftDown).inter
      ((isOpen_ne (x := (1 : ℝ))).preimage continuous_uliftDown)⟩

/-- The closed half-line `(-∞, 1] ⊂ ℝ`. -/
abbrev HalfLine : Type 1 := ↥(U : Set Line)ᶜ

/-- The closed singleton `{0} ⊂ ℝ`. -/
abbrev ZeroPt : Type 1 := ↥(V : Set Line)ᶜ

instance : Small.{0} HalfLine := inferInstance
instance : Small.{0} ZeroPt := inferInstance

/-- The inclusion `(-∞, 1] ↪ ℝ`. -/
def iU : C(HalfLine, Line) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `{0} ↪ ℝ`. -/
def iV : C(ZeroPt, Line) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `{0} ↪ (-∞, 1]`. -/
def k : C(ZeroPt, HalfLine) :=
  ⟨fun x ↦ ⟨x.1, by
      have hx : x.1.down = 0 := not_ne_iff.mp x.2
      change ¬ ((1 : ℝ) < x.1.down)
      rw [hx]; norm_num⟩,
    Continuous.subtype_mk continuous_subtype_val (fun x ↦ by
      have hx : x.1.down = 0 := not_ne_iff.mp x.2
      change ¬ ((1 : ℝ) < x.1.down)
      rw [hx]; norm_num)⟩

/-- The map `{false, true} ⟶ (-∞, 1]` sending `false ↦ 0` and `true ↦ 1`. -/
def pZ : C(Two, HalfLine) :=
  ⟨fun b ↦ ⟨⟨if b.down then 1 else 0⟩, by
      cases b.down <;> change ¬ ((1 : ℝ) < _) <;> norm_num⟩,
    continuous_of_discreteTopology⟩

/-- The composite `{false, true} ⟶ ℝ`. -/
def p : C(Two, Line) := iU.comp pZ

theorem iU_comp_k : iU.comp k = iV := by
  ext x; rfl

/-- Any continuous map between `0`-small topological spaces induces a geometric morphism between
their sheaf ∞-topoi. -/
def toposMap {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B] [Small.{0} A] [Small.{0} B]
    (q : C(A, B)) :
    GeometricMorphism.{0, 1}
      (sheavesOfSpace A spaces.{0} : SSet.{1}) (sheavesOfSpace B spaces.{0} : SSet.{1}) where
  sourceTopos := isInfinityTopos_sheavesOfSpace A
  targetTopos := isInfinityTopos_sheavesOfSpace B
  pushforward := sheafDirectImage q spaces.{0}
  inverseImage := sheafPullback q
  adjunction := sheafPullback_isLeftAdjoint q
  leftExact := isLeftExact_sheafPullback q

/-- The closed immersion `Shv((-∞, 1]) ⟶ Shv(ℝ)` has a fully faithful pushforward. -/
theorem isFullyFaithful_iU : SimplicialMap.IsFullyFaithful (toposMap iU).pushforward := by
  let : (sheavesOfSpace HalfLine spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace HalfLine).quasicategory
  let : (sheavesOfSpace Line spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Line).quasicategory
  obtain ⟨-, e, he, heι⟩ := isClosedImmersion_sheafDirectImage_compl.{0} U
  have hFFe : SimplicialMap.IsFullyFaithful e :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap e).2
      ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he).2
  have hFFι : SimplicialMap.IsFullyFaithful
      (closedSubtopos (sheavesOfSpace Line spaces.{0} : SSet.{1}) (openSubterminal U)).ι :=
    closedSubtopos_inclusion_isFullyFaithful (openSubterminal U)
  change SimplicialMap.IsFullyFaithful (sheafDirectImage iU spaces.{0})
  unfold iU
  rw [← heι]
  exact hFFe.comp hFFι

/-- `iU_* : Shv((-∞, 1]) ⟶ Shv(ℝ)` is a monomorphism in `RTop`. -/
theorem isMonomorphism_rTopSide_iU :
    IsMonomorphism (rTopSide (toposMap iU)) :=
  isMonomorphism_rTopSide_of_isFullyFaithful (toposMap iU) isFullyFaithful_iU

/-- Helper: if `toposMap q` were an equivalence in `RTop`, then every continuous point of `B`
would factor through any closed subtopos containing the range of `(toposMap q).pushforward`. -/
private theorem not_isIso_rTopSide_of_witness
    {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B] [Small.{0} A] [Small.{0} B]
    (q : C(A, B)) (O : Opens Line) (jB : C(B, Line)) (pt : C(Pt, B))
    (hRange : O.comap (jB.comp q) = ⊥) (hMiss : O.comap (jB.comp pt) ≠ ⊥) :
    ¬ IsIso (homMk (rTopSide (toposMap q))) := by
  let : (rTop.{0} : SSet.{2}).Quasicategory := quasicategory_rTop
  intro hIso
  have hCat : categoricalEquivalences (toposMap q).pushforward := by
    have hIso' : IsIso (homMk (Edge.mk' (rTopSide (toposMap q)).edge)) := by
      have aux : ∀ {a b : (rTop.{0} : SSet.{2}) _⦋0⦌} (e : Edge a b),
          IsIso (homMk e) → IsIso (homMk (Edge.mk' e.edge)) := by
        rintro a b ⟨e, rfl, rfl⟩ h; exact h
      exact aux _ hIso
    have h1 := (isIso_homMk_rTop_iff (rTopSide (toposMap q)).edge).1 hIso'
    have hy : (SSet.yonedaEquiv (geometricMorphismEdge (toposMap q))).1 =
        SSet.yonedaEquiv (geometricMorphismEdge (toposMap q) ≫ rTop.{0}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    change categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv
      (geometricMorphismEdge (toposMap q))).1) at h1
    rw [hy] at h1
    obtain ⟨hSrc, hTgt, heq⟩ := edgeFunctor_geometricMorphismEdge (toposMap q)
    rw [heq] at h1
    have hComp := categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hSrc).symm))
      (categoricalEquivalences.comp_mem _ _ h1
        (categoricalEquivalences.of_isIso (eqToHom (congrArg Subtype.val hTgt))))
    have hCancel : ∀ {X₁ X₂ Y₁ Y₂ : SSet.{1}} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₂ ⟶ Y₂),
        eqToHom hX.symm ≫ (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY = f := by
      rintro _ _ _ _ rfl rfl f; simp
    exact hCancel (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt)
      (toposMap q).pushforward ▸ hComp
  let : (sheavesOfSpace A spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace A).quasicategory
  let : (sheavesOfSpace B spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace B).quasicategory
  let : (sheavesOfSpace Line spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Line).quasicategory
  have : (mapHomotopyCategory (sheafDirectImage q spaces.{0})).EssSurj :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hCat).isEquivalence_mapHomotopyCategory.essSurj
  have hAllPt : Subcomplex.range (sheafDirectImage (jB.comp pt) spaces.{0}) ≤
      closedSubtopos (sheavesOfSpace Line spaces.{0} : SSet.{1}) (openSubterminal O) := by
    refine range_le_fullSubcategory_of_vertices _ _ fun G ↦ ?_
    let ptObj : (sheavesOfSpace B spaces.{0} : SSet.{1}) _⦋0⦌ :=
      (sheafDirectImage pt spaces.{0}).app (op ⦋0⦌) G
    let F : (sheavesOfSpace A spaces.{0} : SSet.{1}) _⦋0⦌ :=
      SSet.HomotopyCategory.objEquiv
        ((mapHomotopyCategory (sheafDirectImage q spaces.{0})).objPreimage
          (HomotopyCategory.mk ptObj))
    let iso : HomotopyCategory.mk ((sheafDirectImage q spaces.{0}).app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk ptObj :=
      (mapHomotopyCategory (sheafDirectImage q spaces.{0})).objObjPreimageIso
        (HomotopyCategory.mk ptObj)
    have hIsoLine : HomotopyCategory.mk ((sheafDirectImage (jB.comp q) spaces.{0}).app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk ((sheafDirectImage (jB.comp pt) spaces.{0}).app (op ⦋0⦌) G) := by
      rw [sheafDirectImage_comp, sheafDirectImage_comp]
      exact (mapHomotopyCategory (sheafDirectImage jB spaces.{0})).mapIso iso
    have hInClosed : (sheafDirectImage (jB.comp q) spaces.{0}).app (op ⦋0⦌) F ∈
        (closedSubtopos (sheavesOfSpace Line spaces.{0} : SSet.{1}) (openSubterminal O)).obj (op ⦋0⦌) :=
      ((range_sheafDirectImage_le_closedSubtopos_iff (jB.comp q) O).2 hRange) (op ⦋0⦌) ⟨F, rfl⟩
    exact (isClosedUnderIsomorphisms_isTrivialOn (openSubterminal O)).of_iso hIsoLine
      ((mem_fullSubcategory_obj_zero _ _).1 hInClosed)
  exact hMiss ((range_sheafDirectImage_le_closedSubtopos_iff (jB.comp pt) O).1 hAllPt)

/-- `iU_* : Shv((-∞, 1]) ⟶ Shv(ℝ)` is NOT an equivalence in `RTop` (witnessed by `2 ∈ ℝ`). -/
theorem not_isIso_rTopSide_iU : ¬ IsIso (homMk (rTopSide (toposMap iU))) := by
  let pt2 : C(Pt, Line) := ⟨fun _ ↦ ⟨2⟩, continuous_const⟩
  refine not_isIso_rTopSide_of_witness iU U (ContinuousMap.id Line) pt2 ?_ ?_
  · ext x
    change (1 : ℝ) < x.1.down ↔ False
    simp only [iff_false]
    exact x.2
  · intro h
    have : PUnit.unit ∈ U.comap ((ContinuousMap.id Line).comp pt2) := by
      change (1 : ℝ) < 2; norm_num
    rw [h] at this; exact this

/-- `k_* : Shv({0}) ⟶ Shv((-∞, 1])` is NOT an equivalence in `RTop` (witnessed by `1 ∈ (-∞, 1]`). -/
theorem not_isIso_rTopSide_k : ¬ IsIso (homMk (rTopSide (toposMap k))) := by
  let pt1 : C(Pt, HalfLine) :=
    ⟨fun _ ↦ ⟨⟨1⟩, by change ¬ ((1 : ℝ) < 1); norm_num⟩, continuous_const⟩
  refine not_isIso_rTopSide_of_witness k V iU pt1 ?_ ?_
  · ext x
    change x.1.down ≠ 0 ↔ False
    simp only [iff_false]
    exact x.2
  · intro h
    have : PUnit.unit ∈ V.comap (iU.comp pt1) := by
      change (1 : ℝ) ≠ 0; norm_num
    rw [h] at this; exact this

/-- `pZ_* : Shv({false, true}) ⟶ Shv((-∞, 1])` is NOT an equivalence in `RTop`
(witnessed by `-1 ∈ (-∞, 1]`). -/
theorem not_isIso_rTopSide_pZ : ¬ IsIso (homMk (rTopSide (toposMap pZ))) := by
  let ptNeg1 : C(Pt, HalfLine) :=
    ⟨fun _ ↦ ⟨⟨-1⟩, by change ¬ ((1 : ℝ) < -1); norm_num⟩, continuous_const⟩
  refine not_isIso_rTopSide_of_witness pZ W iU ptNeg1 ?_ ?_
  · ext b
    cases b.down <;> simp [W, iU, pZ]
  · intro h
    have : PUnit.unit ∈ W.comap (iU.comp ptNeg1) := by
      change (-1 : ℝ) ≠ 0 ∧ (-1 : ℝ) ≠ 1; constructor <;> norm_num
    rw [h] at this; exact this

/-- **Moving pullback square in `RTop` via Observation (a) of HTT Proposition 6.3.4.6.**
The cospan `(pZ_* : Shv({false, true}) ⟶ Shv((-∞, 1]), k_* : Shv({0}) ⟶ Shv((-∞, 1]))` — whose
legs are non-equivalences and whose target sits inside `Shv(ℝ)` via the non-equivalence
monomorphism `iU_*` — unconditionally admits a pullback square in `RTop`. -/
theorem exists_isPullbackSquare_halfLine :
    ∃ (w : (rTop.{0} : SSet.{2}) _⦋0⦌)
      (wx : Edge w (toposVertex (toposMap pZ).sourceTopos))
      (wy : Edge w (toposVertex (toposMap k).sourceTopos))
      (s : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ (rTop.{0} : SSet.{2})),
      IsPullbackSquare s ∧
        IsSquareWithSides s wx wy (rTopSide (toposMap pZ)) (rTopSide (toposMap k)) := by
  let : (rTop.{0} : SSet.{2}).Quasicategory := quasicategory_rTop
  refine exists_isPullbackSquare_rTop_of_target_localization
    (toposMap pZ) (toposMap k) (toposMap iU) isFullyFaithful_iU ?_
  -- Postcomposing with `iU_*` yields `(p_*, iV_*)` over `Shv(ℝ)`.
  let sV : SubterminalClass (sheavesOfSpace Line spaces.{0} : SSet.{1}) :=
    ⟦⟨openSubterminal V, isTruncatedObject_openSubterminal V⟩⟧
  obtain ⟨iW, jV, r, σ, -, hjV, -, hTop, hBot, hLeft, hRight, -, hPB⟩ :=
    exists_isPullbackSquare_closedSubtopos (toposMap p) sV
  have hSq : IsSquareWithSides σ (rTopSide r) (rTopSide iW) (rTopSide jV) (rTopSide (toposMap p)) :=
    ⟨(rTopSide_edge _).trans hTop.symm, (rTopSide_edge _).trans hLeft.symm,
     (rTopSide_edge _).trans hRight.symm, (rTopSide_edge _).trans hBot.symm⟩
  -- Transport the `jV` leg along the equivalence `Shv({0}) ≃ Shv(ℝ)/V`.
  obtain ⟨-, eV, heV, heVι⟩ := isClosedImmersion_sheafDirectImage_compl.{0} V
  obtain ⟨eVgm, heVgm, -, -⟩ :=
    exists_geometricMorphism_of_equivalence (isInfinityTopos_sheavesOfSpace ZeroPt)
      jV.sourceTopos heV
  have hIsoE : IsIso (homMk (rTopSide eVgm)) :=
    isIso_homMk_rTopSide_of_categoricalEquivalences eVgm (heVgm.symm ▸ heV)
  have hCompV : homMk (rTopSide eVgm) ≫ homMk (rTopSide jV) =
      homMk (rTopSide ((toposMap k).comp (toposMap iU))) :=
    homMk_rTopSide_comp eVgm jV ((toposMap k).comp (toposMap iU)) (by
      change AreHomotopic (eVgm.pushforward ≫ jV.pushforward)
        (sheafDirectImage k spaces.{0} ≫ sheafDirectImage iU spaces.{0})
      rw [heVgm, hjV, ← sheafDirectImage_comp, iU_comp_k]
      change AreHomotopic (eV ≫ (closedSubtopos _ (openSubterminal V)).ι) _
      rw [heVι]
      exact AreHomotopic.refl _)
  have hEqP : homMk (rTopSide (toposMap p)) =
      homMk (rTopSide ((toposMap pZ).comp (toposMap iU))) := by
    have h1 := homMk_rTopSide_comp (toposMap pZ) (toposMap iU) (toposMap p) (by
      change AreHomotopic (sheafDirectImage pZ spaces.{0} ≫ sheafDirectImage iU spaces.{0})
        (sheafDirectImage (iU.comp pZ) spaces.{0})
      rw [sheafDirectImage_comp]
      exact AreHomotopic.refl _)
    have h2 := homMk_rTopSide_comp (toposMap pZ) (toposMap iU)
      ((toposMap pZ).comp (toposMap iU)) (AreHomotopic.refl _)
    exact h1.symm.trans h2
  have hTr1 := exists_isPullbackSquare_of_isIso_left hIsoE hCompV ⟨_, _, _, σ, hPB, hSq⟩
  exact exists_isPullbackSquare_of_homMk_eq_left hEqP (exists_isPullbackSquare_swap hTr1)

/-- The open singleton `{false}` in `Two`. -/
def OFalse : Opens Two := ⟨{b | b.down = false}, isOpen_discrete _⟩

/-- The closed singleton `{true} ⊂ Two`. -/
abbrev TruePt : Type 1 := ↥(OFalse : Set Two)ᶜ

instance : Small.{0} TruePt := inferInstance

/-- The closed inclusion `{true} ↪ {false, true}`. -/
def jTrue : C(TruePt, Two) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The open ray `(-∞, 1)` in `ℝ`. -/
def OZero : Opens Line := ⟨{x | x.down < (1 : ℝ)}, isOpen_lt continuous_uliftDown continuous_const⟩

/-- The closed immersion `Shv({true}) ⟶ Shv({false, true})` has a fully faithful pushforward. -/
theorem isFullyFaithful_jTrue : SimplicialMap.IsFullyFaithful (toposMap jTrue).pushforward := by
  let : (sheavesOfSpace TruePt spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace TruePt).quasicategory
  let : (sheavesOfSpace Two spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Two).quasicategory
  obtain ⟨-, e, he, heι⟩ := isClosedImmersion_sheafDirectImage_compl.{0} OFalse
  have hFFe : SimplicialMap.IsFullyFaithful e :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap e).2
      ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).1 he).2
  have hFFι : SimplicialMap.IsFullyFaithful
      (closedSubtopos (sheavesOfSpace Two spaces.{0} : SSet.{1}) (openSubterminal OFalse)).ι :=
    closedSubtopos_inclusion_isFullyFaithful (openSubterminal OFalse)
  change SimplicialMap.IsFullyFaithful (sheafDirectImage jTrue spaces.{0})
  unfold jTrue
  rw [← heι]
  exact hFFe.comp hFFι

/-- `jTrue_* : Shv({true}) ⟶ Shv({false, true})` is NOT an equivalence in `RTop`
(witnessed by `false ∈ {false, true}`). -/
theorem not_isIso_rTopSide_jTrue : ¬ IsIso (homMk (rTopSide (toposMap jTrue))) := by
  let ptFalse : C(Pt, Two) := ⟨fun _ ↦ ⟨false⟩, continuous_const⟩
  refine not_isIso_rTopSide_of_witness jTrue OZero p ptFalse ?_ ?_
  · ext x
    have hx : x.1.down = true := by
      cases h : x.1.down
      · exact False.elim (x.2 h)
      · rfl
    change (if x.1.down then (1 : ℝ) else 0) < 1 ↔ False
    rw [hx]
    simp
  · intro h
    have : PUnit.unit ∈ OZero.comap (p.comp ptFalse) := by
      change (0 : ℝ) < 1; norm_num
    rw [h] at this; exact this

/-- **Moving pullback square in `RTop` via unconditional Observation (b) of HTT Proposition 6.3.4.6.**
Restricting the left leg of `exists_isPullbackSquare_halfLine` along the non-equivalence closed
immersion `jTrue_* : Shv({true}) ↪ Shv({false, true})` unconditionally produces a pullback square
for `(jTrue_* ≫ pZ_*, k_*)` over `Shv((-∞, 1])` in `RTop`. -/
theorem exists_isPullbackSquare_truePt_halfLine :
    ∃ (w : (rTop.{0} : SSet.{2}) _⦋0⦌)
      (wx : Edge w (toposVertex (toposMap jTrue).sourceTopos))
      (wy : Edge w (toposVertex (toposMap k).sourceTopos))
      (s : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ (rTop.{0} : SSet.{2})),
      IsPullbackSquare s ∧
        IsSquareWithSides s wx wy
          (rTopSide ((toposMap jTrue).comp (toposMap pZ))) (rTopSide (toposMap k)) :=
  exists_isPullbackSquare_rTop_of_source_localization_one
    (toposMap jTrue) isFullyFaithful_jTrue (toposMap pZ) (toposMap k)
    exists_isPullbackSquare_halfLine

end

end RTopPullbacksExamples
