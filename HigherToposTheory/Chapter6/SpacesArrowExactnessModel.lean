module

public import HigherToposTheory.Chapter6.SpacesArrowShapeModel
public import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
public import HigherToposTheory.Chapter6.SpacesRelativeZeroTruncation
public import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.LeftAnodynePrism
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex

/-!
# Strict Kan comparison and fibrewise `π₀` functor in `spaces.{u}`

This module builds the bridge between the native arrow-shape relative homotopy sequence
`RelativeHomotopySeq (spacesEdgeOfHom p)` in `pointSlice spaces.{u} (spaces.ofKan X)` and
the strict Kan-slice long exact sequence `strictKan_longExactSequence` of
`OriginalHemisphereSpacesExactness`:

1. **`fibration_uliftMap`**: `SSet.uliftFunctor.{u + 1, u}` preserves Kan fibrations.
2. **Strict Kan model dictionary**: for a Kan fibration `p : X ⟶ Y` and
   `q = stdSimplex.isTerminalObj₀.from Y : Y ⟶ Δ[0]`, canonical `Over X` isomorphisms
   identifying `strictArrowShapeModel p i` for the five arrow shapes (`dom`, `pull`, `hemiSrc`,
   `hemiTgt`, `fibArrow`) with the five strict Kan models of `OriginalHemisphereKanExactness`,
   compatible with all five transition maps and all five basepoints.
3. **Fibrewise `π₀` functor on `pointSlice spaces.{u} x`**:
   for every vertex `W` of `pointSlice spaces.{u} x`, its homotopy fiber `pointSliceFiber W b`
   over `b : Δ[0] ⟶ sectionSpace spacesProj (SSet.const x)`, the functorial map `fiberπ₀Map m b`
   on `π₀` for every edge `m : Edge W₁ W₂`, invariance under homotopy, and base-change fiber
   weak-equivalence comparison (`weakEquivalence_fiberComparison_over_base`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_fst whiskerLeft_snd
  whiskerRight_fst whiskerRight_snd)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance kanQuillenModelCategory_exact : ModelCategory SSet.{v} := kanQuillenModelCategory

/-! ### Section 1: `ULift` preserves Kan fibrations and section-space fibration helpers -/

section FibrationHelpers

private theorem pre_comp_app' {A B C Y : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    (MonoidalClosed.pre g).app Y ≫ (MonoidalClosed.pre f).app Y =
      (MonoidalClosed.pre (f ≫ g)).app Y := by
  apply uncurry_injective
  rw [uncurry_pre_app, ← Category.id_comp ((MonoidalClosed.pre g).app Y), uncurry_pre_app,
    ← Category.id_comp ((MonoidalClosed.pre (f ≫ g)).app Y), uncurry_pre_app,
    ← Category.assoc, ← comp_whiskerRight]

private theorem constantFamily_pre' {A B Y : SSet.{v}} (k : A ⟶ B) :
    constantFamily B Y ≫ (MonoidalClosed.pre k).app Y = constantFamily A Y := by
  dsimp only [constantFamily]
  rw [pre_comp_app']
  exact congrArg (fun h ↦ (MonoidalClosed.pre h).app Y) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `SSet.uliftFunctor.{u + 1, u}` preserves Kan fibrations. -/
theorem fibration_uliftMap {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration ((SSet.uliftFunctor.{u + 1, u}).map p) := by
  have hKan := (fibration_iff p).1 inferInstance
  have hLR := kanFibrations_eq_left_inf_right.le _ hKan
  have hR : rightFibrations ((SSet.uliftFunctor.{u + 1, u}).map p) := rightFibrations_ulift hLR.2
  have hL : leftFibrations ((SSet.uliftFunctor.{u + 1, u}).map p) := by
    apply (leftFibrations_iff_op_rightFibrations _).2
    change rightFibrations ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map p))
    exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hLR.1)
  exact (fibration_iff _).2 (kanFibrations_eq_left_inf_right.ge _ ⟨hL, hR⟩)

/-- For any Kan complex `Z`, the unique map `Z ⟶ Δ[0]` is a Kan fibration. -/
theorem fibration_from_terminal {Z : SSet.{v}} [Z.KanComplex] :
    Fibration (stdSimplex.isTerminalObj₀.from Z) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  constructor
  intro f _ _
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling (n := n) (i := k) f
  exact ⟨⟨l, hl.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- Restriction of sections of a left fibration along a monomorphism is a Kan fibration. -/
theorem fibration_sectionSpaceRestriction_left {A B E S : SSet.{v}}
    {p : E ⟶ S} (hp : leftFibrations p) (k : A ⟶ B) [Mono k] (g : B ⟶ S) :
    Fibration (sectionSpaceRestriction k p g) := by
  let : (sectionSpace p (k ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  apply fibration_of_leftFibrations_of_kanComplex
  obtain ⟨_, -, -, hpb⟩ := isPullback_sectionSpaceRestriction k p g
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom k p)
  exact leftFibrations.of_isPullback hpb (leftFibrations_internalHomComparison hp _)

/-- Variant of `fibration_sectionSpaceRestriction_left` for `sectionSpaceRestrictTo`. -/
theorem fibration_sectionSpaceRestrictTo_left {A B E S : SSet.{v}}
    {p : E ⟶ S} (hp : leftFibrations p) (k : A ⟶ B) [Mono k]
    {g : B ⟶ S} {g' : A ⟶ S} (hg : k ≫ g = g') :
    Fibration (sectionSpaceRestrictTo p k hg) := by
  subst hg
  exact fibration_sectionSpaceRestriction_left hp k g

/-- Restriction of sections of a left fibration along a left anodyne map is a trivial Kan fibration. -/
theorem trivialKanFibrations_sectionSpaceRestriction_leftAnodyne {E S A B : SSet.{v}}
    {j : A ⟶ B} (hj : IsLeftAnodyne j) (p : E ⟶ S) (hp : leftFibrations p) (q : B ⟶ S) :
    trivialKanFibrations (sectionSpaceRestriction j p q) := by
  let comparison := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom j p
  obtain ⟨_, _, _, hpb⟩ := isPullback_sectionSpaceRestriction j p q comparison
  have htriv : trivialKanFibrations ((op (Arrow.mk j)) ⋔ Arrow.mk p).hom :=
    trivialKanFibrations_pullbackHom hj p ((isLeftFibration_iff_leftFibrations p).2 hp)
  have hEq : comparison.π = ((op (Arrow.mk j)) ⋔ Arrow.mk p).hom := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
      simp only [pullback.lift_fst]; rfl
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
      simp only [pullback.lift_snd]; rfl
  exact trivialKanFibrations.of_isPullback hpb (hEq.symm ▸ htriv)

/-- Variant of `trivialKanFibrations_sectionSpaceRestriction_leftAnodyne` giving `WeakEquivalence`. -/
theorem weakEquivalence_sectionSpaceRestrictTo_leftAnodyne {E S A B : SSet.{v}}
    {j : A ⟶ B} (hj : IsLeftAnodyne j) (p : E ⟶ S) (hp : leftFibrations p)
    {q : B ⟶ S} {q' : A ⟶ S} (hq : j ≫ q = q') :
    WeakEquivalence (sectionSpaceRestrictTo p j hq) := by
  subst hq
  let : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_left hp q
  let : (sectionSpace p (j ≫ q)).KanComplex := kanComplex_sectionSpace_left hp (j ≫ q)
  have hTriv := trivialKanFibrations_sectionSpaceRestriction_leftAnodyne hj p hp q
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  exact (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hTriv))

/-- Any `HasSimplicialHomotopyInverse` map is a `WeakEquivalence` in `kanQuillenModelCategory`. -/
theorem weakEquivalence_of_hasSimplicialHomotopyInverse {A B : SSet.{v}} (f : A ⟶ B)
    (hf : HasSimplicialHomotopyInverse f) : WeakEquivalence f :=
  (weakEquivalence_iff f).2 (simplicialGeometricWeakEquivalences_of_homotopyInverse hf)

/-- Weak equivalence for `sectionSpaceRestrictTo` from `HasSimplicialHomotopyInverse` on
`sectionSpaceRestriction`. -/
theorem weakEquivalence_sectionSpaceRestrictTo_of_homotopyInverse {E S A B : SSet.{v}}
    (p : E ⟶ S) (j : A ⟶ B) {q : B ⟶ S} {q' : A ⟶ S} (hq : j ≫ q = q')
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction j p q)) :
    WeakEquivalence (sectionSpaceRestrictTo p j hq) := by
  subst hq
  exact weakEquivalence_of_hasSimplicialHomotopyInverse _ h

/-- For a limit cone `q : Δ[0] ★ K ⟶ spaces.{u}`, restricting sections of `spacesProj` to the base
`K` is a `WeakEquivalence`. -/
theorem weakEquivalence_sectionSpaceRestrictTo_base_of_isLimit {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) (hqLim : IsLimitDiagram q)
    {d : K ⟶ spaces.{u}} (hd : simplicialJoinInr (Δ[0] : SSet.{u + 1}) K ≫ q = d) :
    WeakEquivalence
      (sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K) hd) := by
  have hPt : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection q) :=
    (isLimitDiagram_iff_pointedSectionRestriction q).1 hqLim
  have hPoint : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace.{u}) :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace.{u}).symm
  have hSpaces : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K) spacesProj.{u} q) :=
    (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (undercategoryToFixedSource_sectionEquivalence hPoint) q
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) K)).1 hPt
  exact weakEquivalence_sectionSpaceRestrictTo_of_homotopyInverse spacesProj.{u} _ hd hSpaces

end FibrationHelpers

/-! ### Section 2: Strict Kan model dictionary (`strictArrowShapeModel` ↔ `OriginalHemisphereKanExactness`) -/

section StrictModelDictionary

variable {X Y : SSet.{v}} (p : X ⟶ Y)

/-- `(ihom K).obj Δ[0]` is terminal in `SSet.{v}`. -/
def isTerminal_ihom_point (K : SSet.{v}) :
    IsTerminal ((ihom K).obj (Δ[0] : SSet.{v})) :=
  IsTerminal.ofUniqueHom (fun _ ↦ curry (stdSimplex.isTerminalObj₀.from _))
    fun _ _ ↦ uncurry_injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Evaluation of `strictArrowShapeModel p i` at a vertex `a₀ : Δ[0] ⟶ A`. -/
abbrev strictArrowEval {A B : SSet.{v}} (i : A ⟶ B) (a₀ : (Δ[0] : SSet.{v}) ⟶ A) :
    strictArrowShapeModel p i ⟶ X :=
  pullback.fst ((ihom A).map p) ((MonoidalClosed.pre i).app Y) ≫
    (MonoidalClosed.pre a₀).app X ≫ pointCotensorNatIso.hom.app X

/-- The `Over X` object corresponding to `strictArrowShapeModel p i` evaluated at `a₀`. -/
abbrev strictArrowOver {A B : SSet.{v}} (i : A ⟶ B) (a₀ : (Δ[0] : SSet.{v}) ⟶ A) : Over X :=
  Over.mk (strictArrowEval p i a₀)

/-- Constant basepoint section `𝟙 X ⟶ strictArrowOver p i a₀` in `Over X`. -/
def strictArrowPoint {A B : SSet.{v}} (i : A ⟶ B) (a₀ : (Δ[0] : SSet.{v}) ⟶ A) :
    strictUnitOver X ⟶ strictArrowOver p i a₀ :=
  Over.homMk
    (pointCotensorNatIso.inv.app X ≫
      pullback.lift (constantFamily A X) ((ihom (Δ[0] : SSet.{v})).map p ≫ constantFamily B Y)
        (by
          rw [Category.assoc, constantFamily_pre']
          exact ((MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from A)).naturality p).symm))
    (by
      change (pointCotensorNatIso.inv.app X ≫ pullback.lift _ _ _) ≫
        (pullback.fst _ _ ≫ (MonoidalClosed.pre a₀).app X ≫ pointCotensorNatIso.hom.app X) = 𝟙 X
      rw [Category.assoc, pullback.lift_fst_assoc, ← Category.assoc (constantFamily A X)]
      have hConst : constantFamily A X ≫ (MonoidalClosed.pre a₀).app X = 𝟙 _ := by
        change (MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from A)).app X ≫
          (MonoidalClosed.pre a₀).app X = 𝟙 _
        rw [pre_comp_app', stdSimplex.isTerminalObj₀.hom_ext (a₀ ≫ _) (𝟙 _),
          MonoidalClosed.pre_id, NatTrans.id_app]
      rw [hConst, Category.id_comp]
      exact Iso.inv_hom_id_app pointCotensorNatIso X)

/-- Functoriality of `strictArrowOver p` in `Over X` along a square `f ≫ i = i' ≫ g` preserving
the chosen evaluation point `a₀' ≫ f = a₀`. -/
def strictArrowOverMap {A' B' A B : SSet.{v}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (f : A' ⟶ A) (g : B' ⟶ B) (w : f ≫ i = i' ≫ g)
    {a₀' : (Δ[0] : SSet.{v}) ⟶ A'} {a₀ : (Δ[0] : SSet.{v}) ⟶ A} (ha : a₀' ≫ f = a₀) :
    strictArrowOver p i a₀ ⟶ strictArrowOver p i' a₀' :=
  Over.homMk (strictArrowShapeMap p f g w) (by
    change strictArrowShapeMap p f g w ≫ pullback.fst _ _ ≫ (MonoidalClosed.pre a₀').app X ≫
        pointCotensorNatIso.hom.app X =
      pullback.fst _ _ ≫ (MonoidalClosed.pre a₀).app X ≫ pointCotensorNatIso.hom.app X
    rw [strictArrowShapeMap_fst_assoc, ← Category.assoc ((MonoidalClosed.pre f).app X),
      pre_comp_app', ha])

theorem strictArrowPoint_map {A' B' A B : SSet.{v}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (f : A' ⟶ A) (g : B' ⟶ B) (w : f ≫ i = i' ≫ g)
    {a₀' : (Δ[0] : SSet.{v}) ⟶ A'} {a₀ : (Δ[0] : SSet.{v}) ⟶ A} (ha : a₀' ≫ f = a₀) :
    strictArrowPoint p i a₀ ≫ strictArrowOverMap p f g w ha = strictArrowPoint p i' a₀' := by
  apply Over.OverMorphism.ext
  simp only [strictArrowPoint, strictArrowOverMap, Over.comp_left, Over.homMk_left, Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, strictArrowShapeMap_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    exact constantFamily_pre' f
  · rw [Category.assoc, strictArrowShapeMap_snd, pullback.lift_snd_assoc, pullback.lift_snd,
      Category.assoc, constantFamily_pre' g]

/-- For `q : Z ⟶ Δ[0]`, `pullback.fst : relativeCotensor q K ⟶ (ihom K).obj Z` is an isomorphism. -/
def relativeCotensorTerminalIso {Z : SSet.{v}} (q : Z ⟶ (Δ[0] : SSet.{v})) (K : SSet.{v}) :
    relativeCotensor q K ≅ (ihom K).obj Z where
  hom := pullback.fst ((ihom K).map q) (constantFamily K (Δ[0] : SSet.{v}))
  inv := pullback.lift (𝟙 ((ihom K).obj Z))
    ((isTerminal_ihom_point (Δ[0] : SSet.{v})).from _)
    ((isTerminal_ihom_point K).hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

/-- The canonical map `Y ⟶ Δ[0]` used to invoke `OriginalHemisphereKanExactness` on a single
Kan fibration `p : X ⟶ Y`. -/
abbrev terminalBase (Y : SSet.{v}) : Y ⟶ (Δ[0] : SSet.{v}) :=
  stdSimplex.isTerminalObj₀.from Y

/-- Dictionary 1 (`dom`): `strictArrowOver p (𝟙 (Equator n))` ≅ `strictEquatorOver (p ≫ q) n`. -/
def domStrictIso (n : ℕ) :
    strictArrowOver p (𝟙 (Equator.{v} n)) (SSet.const (boundaryLastVertex n)) ≅
      strictEquatorOver (p ≫ terminalBase Y) n :=
  Over.isoMk
    ({ hom := pullback.fst ((ihom (Equator n)).map p) ((MonoidalClosed.pre (𝟙 (Equator n))).app Y) ≫
         (relativeCotensorTerminalIso (p ≫ terminalBase Y) (Equator n)).inv
       inv := (relativeCotensorTerminalIso (p ≫ terminalBase Y) (Equator n)).hom ≫
         pullback.lift (𝟙 _) ((ihom (Equator n)).map p) (by
           rw [Category.id_comp, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id])
       hom_inv_id := by
         rw [Category.assoc, Iso.inv_hom_id_assoc]
         apply pullback.hom_ext
         · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
         · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
           calc pullback.fst ((ihom (Equator n)).map p) ((MonoidalClosed.pre (𝟙 (Equator n))).app Y) ≫
                  (ihom (Equator n)).map p
               = pullback.snd ((ihom (Equator n)).map p) ((MonoidalClosed.pre (𝟙 (Equator n))).app Y) ≫
                  (MonoidalClosed.pre (𝟙 (Equator n))).app Y := pullback.condition
             _ = pullback.snd _ _ ≫ 𝟙 _ := by
                  exact congrArg (pullback.snd _ _ ≫ ·) (by rw [MonoidalClosed.pre_id, NatTrans.id_app])
             _ = pullback.snd _ _ := Category.comp_id _
       inv_hom_id := by
         rw [Category.assoc, pullback.lift_fst_assoc, Category.id_comp, Iso.hom_inv_id] })
    (by
      dsimp only [relativeCotensorTerminalIso, strictArrowEval, strictEquatorOver,
        relativeEvaluation, pointEvaluation, Over.mk_hom]
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Category.id_comp])

theorem domStrictIso_point (n : ℕ) :
    strictArrowPoint p (𝟙 (Equator.{v} n)) (SSet.const (boundaryLastVertex n)) ≫
      (domStrictIso p n).hom = strictEquatorPoint (p ≫ terminalBase Y) n := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, domStrictIso, Over.isoMk_hom_left, strictArrowPoint,
    strictEquatorPoint, Over.homMk_left, Category.assoc]
  rw [pullback.lift_fst_assoc]
  congr 1
  apply pullback.hom_ext
  · dsimp only [relativeCotensorTerminalIso]
    rw [Category.assoc, pullback.lift_fst, Category.comp_id, relativeCotensorPoint_fst]
  · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _

/-- Dictionary 2 (`pull`): `strictArrowOver p (SSet.const v_n)` ≅ `strictPulledBackEquatorOver p q n`. -/
def pullStrictIso (n : ℕ) :
    strictArrowOver p (SSet.const (boundaryLastVertex.{v} n)) (𝟙 (Δ[0] : SSet.{v})) ≅
      strictPulledBackEquatorOver p (terminalBase Y) n :=
  Over.isoMk
    ({ hom := pullback.lift
         (pullback.snd ((ihom (Δ[0] : SSet.{v})).map p)
           ((MonoidalClosed.pre (SSet.const (boundaryLastVertex n))).app Y) ≫
           (relativeCotensorTerminalIso (terminalBase Y) (Equator n)).inv)
         (pullback.fst ((ihom (Δ[0] : SSet.{v})).map p)
           ((MonoidalClosed.pre (SSet.const (boundaryLastVertex n))).app Y) ≫
           pointCotensorNatIso.hom.app X)
         (by
           change (pullback.snd _ _ ≫ (relativeCotensorTerminalIso _ _).inv) ≫
             (relativeEvaluation (terminalBase Y) (SSet.const (boundaryLastVertex n)) ≫
               pointCotensorNatIso.hom.app Y) =
             (pullback.fst _ _ ≫ pointCotensorNatIso.hom.app X) ≫ p
           dsimp only [relativeEvaluation, pointEvaluation, relativeCotensorTerminalIso]
           rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Category.id_comp,
             ← Category.assoc, ← pullback.condition, Category.assoc,
             pointCotensorNatIso.hom.naturality p]
           rfl)
       inv := pullback.lift
         (pullback.snd (strictEquatorOver (terminalBase Y) n).hom p ≫
           pointCotensorNatIso.inv.app X)
         (pullback.fst (strictEquatorOver (terminalBase Y) n).hom p ≫
           (relativeCotensorTerminalIso (terminalBase Y) (Equator n)).hom)
         (by
           have hCond : pullback.fst (strictEquatorOver (terminalBase Y) n).hom p ≫
               (strictEquatorOver (terminalBase Y) n).hom =
               pullback.snd (strictEquatorOver (terminalBase Y) n).hom p ≫ p :=
             pullback.condition
           rw [Category.assoc, ← pointCotensorNatIso.inv.naturality p]
           change (pullback.snd (strictEquatorOver (terminalBase Y) n).hom p ≫ p) ≫
             pointCotensorNatIso.inv.app Y = _
           rw [← hCond]
           change (pullback.fst (strictEquatorOver (terminalBase Y) n).hom p ≫
               (pullback.fst _ _ ≫ (MonoidalClosed.pre (SSet.const (boundaryLastVertex n))).app Y) ≫
                 pointCotensorNatIso.hom.app Y) ≫
               pointCotensorNatIso.inv.app Y =
             (pullback.fst (strictEquatorOver (terminalBase Y) n).hom p ≫
               pullback.fst _ _) ≫ (MonoidalClosed.pre (SSet.const (boundaryLastVertex n))).app Y
           rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.assoc])
       hom_inv_id := by
         apply pullback.hom_ext
         · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc,
             Iso.hom_inv_id_app, Category.comp_id, Category.id_comp]
         · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.assoc,
             Iso.inv_hom_id, Category.comp_id, Category.id_comp]
       inv_hom_id := by
         apply pullback.hom_ext
         · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc,
             Iso.hom_inv_id, Category.comp_id, Category.id_comp]
         · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.assoc,
             Iso.inv_hom_id_app]
           simp only [Functor.id_obj, Category.comp_id, Category.id_comp] })
    (by
      dsimp only [strictPulledBackEquatorOver, Over.pullback, strictArrowEval, Over.mk_hom]
      rw [pullback.lift_snd, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp])

theorem pullStrictIso_point (n : ℕ) :
    strictArrowPoint p (SSet.const (boundaryLastVertex.{v} n)) (𝟙 (Δ[0] : SSet.{v})) ≫
      (pullStrictIso p n).hom = strictPulledBackEquatorPoint p (terminalBase Y) n := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [strictArrowPoint, pullStrictIso, strictPulledBackEquatorPoint, Over.comp_left,
      Over.isoMk_hom_left, Over.homMk_left, Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id, relativeCotensorPoint_fst]
      rw [← Category.assoc (pointCotensorNatIso.inv.app X),
        ← pointCotensorNatIso.inv.naturality p, Category.assoc]
      rfl
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _
  · simp only [strictArrowPoint, pullStrictIso, strictPulledBackEquatorPoint, Over.comp_left,
      Over.isoMk_hom_left, Over.homMk_left, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
    have hId : constantFamily (Δ[0] : SSet.{v}) X = 𝟙 _ := by
      change (MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from Δ[0])).app X = 𝟙 _
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
        MonoidalClosed.pre_id, NatTrans.id_app]
    rw [hId, Category.id_comp, Iso.inv_hom_id_app]
    rfl

/-- Dictionary 3 (`hemiSrc`): `strictArrowOver p (lowerSphere i)` ≅ `strictHemisphereSourceOver p q i`. -/
def hemiSrcStrictIso (i : ℕ) :
    strictArrowOver p (lowerSphere.{v} i) (lowerPoint.{v} i) ≅
      strictHemisphereSourceOver p (terminalBase Y) i :=
  Over.isoMk
    ({ hom := pullback.lift
         (pullback.fst ((ihom (Lower i)).map p) ((MonoidalClosed.pre (lowerSphere i)).app Y))
         (pullback.snd ((ihom (Lower i)).map p) ((MonoidalClosed.pre (lowerSphere i)).app Y) ≫
           (relativeCotensorTerminalIso (terminalBase Y) (Sphere i)).inv)
         (by
           dsimp only [relativeCotensorTerminalIso]
           rw [Category.assoc, pullback.lift_fst_assoc, Category.id_comp, pullback.condition])
       inv := pullback.lift
         (pullback.fst _ _)
         (pullback.snd _ _ ≫ (relativeCotensorTerminalIso (terminalBase Y) (Sphere i)).hom)
         (by
           dsimp only [relativeCotensorTerminalIso]
           rw [Category.assoc, pullback.condition])
       hom_inv_id := by
         apply pullback.hom_ext
         · simp
         · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
             Iso.inv_hom_id, Category.comp_id, Category.id_comp]
       inv_hom_id := by
         apply pullback.hom_ext
         · simp
         · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
             Iso.hom_inv_id, Category.comp_id, Category.id_comp] })
    (by
      dsimp only [strictHemisphereSourceOver, liftedSphereLastEvaluation, pointEvaluation,
        strictArrowEval, Over.mk_hom]
      rw [← Category.assoc, pullback.lift_fst_assoc, Category.assoc])

theorem hemiSrcStrictIso_point (i : ℕ) :
    strictArrowPoint p (lowerSphere.{v} i) (lowerPoint.{v} i) ≫
      (hemiSrcStrictIso p i).hom = strictHemisphereSourcePoint p (terminalBase Y) i := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, hemiSrcStrictIso, Over.isoMk_hom_left, strictArrowPoint,
    strictHemisphereSourcePoint, Over.homMk_left, Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [liftedSpherePoint]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, liftedSpherePoint]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id, relativeCotensorPoint_fst]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _

/-- Dictionary 4 (`hemiTgt`): `strictArrowOver p (equatorUpper i)` ≅ `strictHemisphereTargetOver p q i`. -/
def hemiTgtStrictIso (i : ℕ) :
    strictArrowOver p (equatorUpper.{v} i) (SSet.const (boundaryLastVertex i)) ≅
      strictHemisphereTargetOver p (terminalBase Y) i :=
  Over.isoMk
    ({ hom := pullback.lift
         (pullback.fst ((ihom (Equator i)).map p) ((MonoidalClosed.pre (equatorUpper i)).app Y))
         (pullback.snd ((ihom (Equator i)).map p) ((MonoidalClosed.pre (equatorUpper i)).app Y) ≫
           (relativeCotensorTerminalIso (terminalBase Y) (Upper i)).inv)
         (by
           dsimp only [relativeCotensorTerminalIso]
           rw [Category.assoc, pullback.lift_fst_assoc, Category.id_comp, pullback.condition])
       inv := pullback.lift
         (pullback.fst _ _)
         (pullback.snd _ _ ≫ (relativeCotensorTerminalIso (terminalBase Y) (Upper i)).hom)
         (by
           dsimp only [relativeCotensorTerminalIso]
           rw [Category.assoc, pullback.condition])
       hom_inv_id := by
         apply pullback.hom_ext
         · simp
         · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
             Iso.inv_hom_id, Category.comp_id, Category.id_comp]
       inv_hom_id := by
         apply pullback.hom_ext
         · simp
         · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
             Iso.hom_inv_id, Category.comp_id, Category.id_comp] })
    (by
      dsimp only [strictHemisphereTargetOver, liftedEquatorOverLastEvaluation, pointEvaluation,
        strictArrowEval, Over.mk_hom]
      rw [← Category.assoc, pullback.lift_fst_assoc, Category.assoc])

theorem hemiTgtStrictIso_point (i : ℕ) :
    strictArrowPoint p (equatorUpper.{v} i) (SSet.const (boundaryLastVertex i)) ≫
      (hemiTgtStrictIso p i).hom = strictHemisphereTargetPoint p (terminalBase Y) i := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, hemiTgtStrictIso, Over.isoMk_hom_left, strictArrowPoint,
    strictHemisphereTargetPoint, Over.homMk_left, Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp [liftedEquatorOverPoint]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, liftedEquatorOverPoint]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id, relativeCotensorPoint_fst]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _

/-- Dictionary 5 (`fibArrow`): `strictArrowOver p (from (Equator i))` is literally
`strictEquatorOver p i` on the nose! -/
def fibArrowStrictIso (i : ℕ) :
    strictArrowOver p (stdSimplex.isTerminalObj₀.from (Equator.{v} i))
        (SSet.const (boundaryLastVertex i)) ≅
      strictEquatorOver p i :=
  Iso.refl _

theorem fibArrowStrictIso_point (i : ℕ) :
    strictArrowPoint p (stdSimplex.isTerminalObj₀.from (Equator.{v} i))
        (SSet.const (boundaryLastVertex i)) ≫ (fibArrowStrictIso p i).hom =
      strictEquatorPoint p i := by
  apply Over.OverMorphism.ext
  rw [fibArrowStrictIso, Iso.refl_hom, Category.comp_id]
  simp only [strictArrowPoint, strictEquatorPoint, Over.homMk_left]
  congr 1
  apply pullback.hom_ext
  · simp [relativeCotensorPoint]
  · rw [pullback.lift_snd, relativeCotensorPoint, pullback.lift_snd]
    have hId : constantFamily (Δ[0] : SSet.{v}) Y = 𝟙 _ := by
      change (MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from Δ[0])).app Y = 𝟙 _
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
        MonoidalClosed.pre_id, NatTrans.id_app]
    rw [hId, Category.comp_id]

/-! #### Compatibility of the 5 transition maps in `Over X` -/

theorem strictArrowOverMap_pullToDom (n : ℕ) :
    (domStrictIso p n).inv ≫
      strictArrowOverMap p (SSet.const (boundaryLastVertex n)) (𝟙 (Equator n))
        (by simp) (Category.id_comp _) ≫
      (pullStrictIso p n).hom =
    strictPostcomposeMap p (terminalBase Y) n := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, domStrictIso, pullStrictIso, strictArrowOverMap,
      strictPostcomposeMap, Over.isoMk_hom_left, Over.isoMk_inv_left, Over.homMk_left,
      Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, strictArrowShapeMap_snd_assoc]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      rw [Category.assoc, Category.assoc, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp,
        pullback.lift_fst, Category.comp_id, relativeCotensorPostcompose_fst]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _
  · simp only [Over.comp_left, domStrictIso, pullStrictIso, strictArrowOverMap,
      strictPostcomposeMap, Over.isoMk_hom_left, Over.isoMk_inv_left, Over.homMk_left,
      Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, strictArrowShapeMap_fst_assoc,
      Category.id_comp]
    rfl

theorem strictArrowOverMap_fibArrowToHemiTgt (i : ℕ) :
    (fibArrowStrictIso p i).inv ≫
      strictArrowOverMap p (𝟙 (Equator i)) (stdSimplex.isTerminalObj₀.from (Upper i))
        (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (Category.comp_id _) ≫
      (hemiTgtStrictIso p i).hom =
    strictTargetComparison p (terminalBase Y) i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, fibArrowStrictIso, hemiTgtStrictIso, strictArrowOverMap,
      strictTargetComparison, Iso.refl_inv, Over.id_left, strictArrowOver, Over.mk_left,
      Over.isoMk_hom_left, Over.homMk_left, targetComparisonOver, Category.id_comp,
      Category.assoc, pullback.lift_fst, strictArrowShapeMap_fst, MonoidalClosed.pre_id,
      NatTrans.id_app, Category.comp_id]
  · simp only [Over.comp_left, fibArrowStrictIso, hemiTgtStrictIso, strictArrowOverMap,
      strictTargetComparison, Iso.refl_inv, Over.id_left, strictArrowOver, Over.mk_left,
      Over.isoMk_hom_left, Over.homMk_left, targetComparisonOver, Category.id_comp,
      Category.assoc, pullback.lift_snd, strictArrowShapeMap_snd_assoc]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id, relativeCotensorPoint_fst]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _

theorem strictArrowOverMap_fibArrow_to_dom (i : ℕ) :
    (fibArrowStrictIso p i).inv ≫
      strictArrowOverMap p (𝟙 (Equator i)) (stdSimplex.isTerminalObj₀.from (Upper i))
        (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (Category.comp_id _) ≫
      strictArrowOverMap p (i' := 𝟙 (Equator i)) (i := equatorUpper i)
        (𝟙 (Equator i)) (equatorUpper i)
        (by simp) (Category.comp_id _) ≫
      (domStrictIso p i).hom =
    strictInclusionMap p (terminalBase Y) i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, fibArrowStrictIso, domStrictIso, strictArrowOverMap,
      strictInclusionMap, Iso.refl_inv, Over.id_left, strictArrowOver, Over.mk_left,
      Over.isoMk_hom_left, Over.homMk_left, Category.id_comp, Category.assoc,
      strictArrowShapeMap_fst_assoc, MonoidalClosed.pre_id, NatTrans.id_app,
      relativeCotensorMapBase_fst]
    dsimp only [relativeCotensorTerminalIso]
    rw [pullback.lift_fst, Category.comp_id]
  · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _

theorem strictArrowOverMap_pullToHemiSrc (i : ℕ) :
    (hemiSrcStrictIso p i).inv ≫
      strictArrowOverMap p (lowerPoint i) (𝟙 (Sphere i))
        (by rw [Category.comp_id]; exact equatorLastVertex_lowerSphere i)
        (Category.id_comp _) ≫
      (pullStrictIso p (i + 1)).hom =
    strictSourcePullbackComparison p (terminalBase Y) i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, hemiSrcStrictIso, pullStrictIso, strictArrowOverMap,
      strictSourcePullbackComparison, Over.isoMk_hom_left, Over.isoMk_inv_left,
      Over.homMk_left, sourceComparison, Category.assoc, pullback.lift_fst,
      strictArrowShapeMap_snd_assoc, pullback.lift_snd_assoc, MonoidalClosed.pre_id,
      NatTrans.id_app, Category.id_comp]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
      change _ = _ ≫ _ ≫ (pullbackSymmetry p (normalizedSphereEvaluation (terminalBase Y) i)).hom ≫
        pullback.fst (normalizedSphereEvaluation (terminalBase Y) i) p ≫ _
      rw [pullbackSymmetry_hom_comp_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        pullback.lift_snd_assoc]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _
  · simp only [Over.comp_left, hemiSrcStrictIso, pullStrictIso, strictArrowOverMap,
      strictSourcePullbackComparison, Over.isoMk_hom_left, Over.isoMk_inv_left,
      Over.homMk_left, sourceComparison, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_snd, strictArrowShapeMap_fst_assoc]
    change _ = _ ≫ _ ≫ (pullbackSymmetry p (normalizedSphereEvaluation (terminalBase Y) i)).hom ≫
      pullback.snd (normalizedSphereEvaluation (terminalBase Y) i) p
    rw [pullbackSymmetry_hom_comp_snd, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc]
    rfl

theorem strictArrowOverMap_hemiTgtToHemiSrc (i : ℕ) :
    (hemiSrcStrictIso p i).inv ≫
      strictArrowOverMap p (equatorLower i) (upperSphere i)
        ((isPushout_hemispheres i).w) rfl ≫
      (hemiTgtStrictIso p i).hom =
    strictBoundaryRestriction p (terminalBase Y) i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, hemiSrcStrictIso, hemiTgtStrictIso, strictArrowOverMap,
      strictBoundaryRestriction, Over.isoMk_hom_left, Over.isoMk_inv_left, Over.homMk_left,
      restrictionOver, Category.assoc, pullback.lift_fst, strictArrowShapeMap_fst,
      pullback.lift_fst_assoc]
  · simp only [Over.comp_left, hemiSrcStrictIso, hemiTgtStrictIso, strictArrowOverMap,
      strictBoundaryRestriction, Over.isoMk_hom_left, Over.isoMk_inv_left, Over.homMk_left,
      restrictionOver, Category.assoc, pullback.lift_snd, strictArrowShapeMap_snd_assoc,
      pullback.lift_snd_assoc]
    apply pullback.hom_ext
    · dsimp only [relativeCotensorTerminalIso]
      simp only [Category.assoc, pullback.lift_fst, Category.comp_id, relativeCotensorRestrict_fst]
    · exact (isTerminal_ihom_point (Δ[0] : SSet.{v})).hom_ext _ _

/-- All five `strictArrowOver p` objects are Kan fibrations over `X` when `p` is a Kan fibration
between Kan complexes. -/
theorem fibration_strictArrowOver_dom [Y.KanComplex] [Fibration p] (n : ℕ) :
    Fibration (strictArrowOver p (𝟙 (Equator.{v} n)) (SSet.const (boundaryLastVertex n))).hom := by
  let : Fibration (terminalBase Y) := fibration_from_terminal
  let : Fibration (p ≫ terminalBase Y) := inferInstance
  have hF : Fibration (strictEquatorOver (p ≫ terminalBase Y) n).hom :=
    fibration_strictEquatorOver (p ≫ terminalBase Y) n
  have hW : (domStrictIso p n).hom.left ≫ (strictEquatorOver (p ≫ terminalBase Y) n).hom =
      (strictArrowOver p (𝟙 (Equator.{v} n)) (SSet.const (boundaryLastVertex n))).hom :=
    Over.w (domStrictIso p n).hom
  rw [← hW]
  have : IsIso (domStrictIso p n).hom.left :=
    ⟨(domStrictIso p n).inv.left, congrArg Over.Hom.left (domStrictIso p n).hom_inv_id,
      congrArg Over.Hom.left (domStrictIso p n).inv_hom_id⟩
  exact inferInstance

theorem fibration_strictArrowOver_pull [Y.KanComplex] [Fibration p] (n : ℕ) :
    Fibration (strictArrowOver p (SSet.const (boundaryLastVertex.{v} n)) (𝟙 (Δ[0] : SSet.{v}))).hom := by
  let : Fibration (terminalBase Y) := fibration_from_terminal
  have hF : Fibration (strictPulledBackEquatorOver p (terminalBase Y) n).hom :=
    fibration_strictPulledBackEquatorOver p (terminalBase Y) n
  have hW : (pullStrictIso p n).hom.left ≫ (strictPulledBackEquatorOver p (terminalBase Y) n).hom =
      (strictArrowOver p (SSet.const (boundaryLastVertex.{v} n)) (𝟙 (Δ[0] : SSet.{v}))).hom :=
    Over.w (pullStrictIso p n).hom
  rw [← hW]
  have : IsIso (pullStrictIso p n).hom.left :=
    ⟨(pullStrictIso p n).inv.left, congrArg Over.Hom.left (pullStrictIso p n).hom_inv_id,
      congrArg Over.Hom.left (pullStrictIso p n).inv_hom_id⟩
  exact inferInstance

theorem fibration_strictArrowOver_hemiSrc [Y.KanComplex] [Fibration p] (i : ℕ) :
    Fibration (strictArrowOver p (lowerSphere.{v} i) (lowerPoint.{v} i)).hom := by
  let : Fibration (terminalBase Y) := fibration_from_terminal
  have hF : Fibration (strictHemisphereSourceOver p (terminalBase Y) i).hom :=
    fibration_strictHemisphereSourceOver p (terminalBase Y) i
  have hW : (hemiSrcStrictIso p i).hom.left ≫ (strictHemisphereSourceOver p (terminalBase Y) i).hom =
      (strictArrowOver p (lowerSphere.{v} i) (lowerPoint.{v} i)).hom :=
    Over.w (hemiSrcStrictIso p i).hom
  rw [← hW]
  have : IsIso (hemiSrcStrictIso p i).hom.left :=
    ⟨(hemiSrcStrictIso p i).inv.left, congrArg Over.Hom.left (hemiSrcStrictIso p i).hom_inv_id,
      congrArg Over.Hom.left (hemiSrcStrictIso p i).inv_hom_id⟩
  exact inferInstance

theorem fibration_strictArrowOver_hemiTgt [Y.KanComplex] [Fibration p] (i : ℕ) :
    Fibration (strictArrowOver p (equatorUpper.{v} i) (SSet.const (boundaryLastVertex i))).hom := by
  let : Fibration (terminalBase Y) := fibration_from_terminal
  have hF : Fibration (strictHemisphereTargetOver p (terminalBase Y) i).hom :=
    fibration_strictHemisphereTargetOver p (terminalBase Y) i
  have hW : (hemiTgtStrictIso p i).hom.left ≫ (strictHemisphereTargetOver p (terminalBase Y) i).hom =
      (strictArrowOver p (equatorUpper.{v} i) (SSet.const (boundaryLastVertex i))).hom :=
    Over.w (hemiTgtStrictIso p i).hom
  rw [← hW]
  have : IsIso (hemiTgtStrictIso p i).hom.left :=
    ⟨(hemiTgtStrictIso p i).inv.left, congrArg Over.Hom.left (hemiTgtStrictIso p i).hom_inv_id,
      congrArg Over.Hom.left (hemiTgtStrictIso p i).inv_hom_id⟩
  exact inferInstance

theorem fibration_strictArrowOver_fibArrow [Fibration p] (i : ℕ) :
    Fibration (strictArrowOver p (stdSimplex.isTerminalObj₀.from (Equator.{v} i))
      (SSet.const (boundaryLastVertex i))).hom :=
  fibration_strictEquatorOver p i

end StrictModelDictionary

/-! ### Section 3: Fibrewise `π₀` functor on `pointSlice spaces.{u} x` -/

section PointSliceFiberFunctor

/-- The base section space `sectionSpace spacesProj (SSet.const x)` over a vertex `x ∈ spaces.{u}`. -/
abbrev spacesBaseSections (x : spaces.{u} _⦋0⦌) : SSet.{u + 1} :=
  sectionSpace spacesProj.{u} (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})

instance kanComplex_spacesBaseSections (x : spaces.{u} _⦋0⦌) :
    (spacesBaseSections x).KanComplex :=
  kanComplex_sectionSpace_left (leftFibrations_fixedSourceArrowsTarget _) _

/-- Canonical isomorphism `spacesBaseSections x ≅ cylinderMappingFiber * x`. -/
def spacesBaseSectionsIso (x : spaces.{u} _⦋0⦌) :
    spacesBaseSections x ≅ cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) x :=
  pointSectionSpaceIso spacesProj.{u} (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ≪≫
    fixedSourceTargetFiberIso (spaces.ofKan onePointSpace.{u}) x

/-- For any vertex `W` of `pointSlice spaces.{u} x`, its section space over `spacesBaseSections x`. -/
abbrev pointSliceFiberOver {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    Over (spacesBaseSections x) :=
  Over.mk (sectionSpaceRestrictTo spacesProj.{u}
    (g := SSet.yonedaEquiv.symm (overVertexEdgeStruct x W).edge)
    (stdSimplex.δ (0 : Fin 2)) (by
      rw [(overVertexEdgeStruct x W).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]))

instance fibration_pointSliceFiberOver {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    Fibration (pointSliceFiberOver W).hom :=
  fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _)
    (stdSimplex.δ (0 : Fin 2))
    (by rw [(overVertexEdgeStruct x W).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])

/-- The homotopy fiber of `W ∈ pointSlice spaces.{u} x` over `b : Δ[0] ⟶ spacesBaseSections x`. -/
abbrev pointSliceFiber {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) : SSet.{u + 1} :=
  kanFiber (pointSliceFiberOver W) b

instance kanComplex_pointSliceFiber {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    (pointSliceFiber W b).KanComplex :=
  kanFiber_kanComplex_of_fibration (pointSliceFiberOver W) b

/-- Naturality of `simplicialJoinStdIso p 0` on faces `δ k : Δ[p] ⟶ Δ[p + 1]`. -/
private theorem joinStdIso_face_left {p : ℕ} (k : Fin (p + 2)) :
    stdSimplex.δ k.castSucc ≫ (simplicialJoinStdIso (p + 1) 0).inv =
      (simplicialJoinStdIso p 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{v})) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have hNat : simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      (simplicialJoinStdIso (p + 1) 0).hom =
      (simplicialJoinStdIso p 0).hom ≫ stdSimplex.δ k.castSucc := by
    have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality
      (SimplexCategory.δ k) (𝟙 ⦋0⦌)
    have h0 : stdSimplex.map (𝟙 (⦋0⦌ : SimplexCategory)) = 𝟙 (Δ[0] : SSet.{v}) :=
      stdSimplex.map_id ⦋0⦌
    rw [h0] at h
    refine h.trans ?_
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i
    change (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌)).toOrderHom i =
      (SimplexCategory.δ k.castSucc).toOrderHom i
    by_cases hi : i.val ≤ p
    · let i' : Fin (p + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
      have hiEq : i = i'.castSucc := Fin.ext rfl
      rw [hiEq, joinPointMap_castSucc]
      change Fin.castAdd 1 (k.succAbove i') = (Fin.castAdd 1 k).succAbove (Fin.castAdd 1 i')
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castAdd, Fin.val_castSucc]
      split_ifs <;> (ext; simp)
    · have hEq : i = Fin.last (p + 1) := Fin.ext (by simp [Fin.last]; omega)
      subst hEq
      have hLast : (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌)).toOrderHom
          (Fin.last (p + 1)) = Fin.last (p + 2) := by
        simpa using (joinPointMap_last (SimplexCategory.δ k))
      rw [hLast]
      change Fin.last (p + 2) = (Fin.castAdd 1 k).succAbove (Fin.last (p + 1))
      have hk := k.isLt
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castAdd, Fin.val_castSucc, Fin.val_last]
      split_ifs
      · exfalso; omega
      · ext; simp
  rw [hNat, Iso.inv_hom_id_assoc]

/-- The canonical 2-simplex `Δ[2] ⟶ spaces.{u}` classified by an edge `m : Edge W₁ W₂` in
`pointSlice spaces.{u} x`. -/
def edgeSimplexInSpaces {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (simplicialJoinStdIso 1 0).inv ≫
    (simplicialOvercategoryHomEquiv (SSet.const x) Δ[1] (SSet.yonedaEquiv.symm m.edge)).val

theorem δ_one_edgeSimplexInSpaces {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) :
    stdSimplex.δ (1 : Fin 3) ≫ edgeSimplexInSpaces m =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct x W₁).edge := by
  dsimp only [edgeSimplexInSpaces]
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
    joinStdIso_face_left (1 : Fin 2)
  rw [← Category.assoc, h1, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm m.edge = SSet.yonedaEquiv.symm W₁ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact m.src_eq
  rw [hSrc, ← simplicialOvercategoryVertexEquiv_apply_val]
  have hV := simplicialOvercategoryVertexEquiv_overcategoryVertex (overVertexEdgeStruct x W₁)
  rw [overcategoryVertex_overVertexEdgeStruct] at hV
  rw [hV, Iso.inv_hom_id_assoc]

theorem δ_zero_edgeSimplexInSpaces {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) :
    stdSimplex.δ (0 : Fin 3) ≫ edgeSimplexInSpaces m =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct x W₂).edge := by
  dsimp only [edgeSimplexInSpaces]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
    joinStdIso_face_left (0 : Fin 2)
  rw [← Category.assoc, h0, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm m.edge = SSet.yonedaEquiv.symm W₂ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact m.tgt_eq
  rw [hTgt, ← simplicialOvercategoryVertexEquiv_apply_val]
  have hV := simplicialOvercategoryVertexEquiv_overcategoryVertex (overVertexEdgeStruct x W₂)
  rw [overcategoryVertex_overVertexEdgeStruct] at hV
  rw [hV, Iso.inv_hom_id_assoc]

theorem vertex2_edgeSimplexInSpaces {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) :
    (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
      edgeSimplexInSpaces m = SSet.const x := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [h, Category.assoc, δ_one_edgeSimplexInSpaces,
    (overVertexEdgeStruct x W₁).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- The intermediate `Over (spacesBaseSections x)` object for an edge `m : Edge W₁ W₂`. -/
abbrev edgeSectionOver {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) : Over (spacesBaseSections x) :=
  Over.mk (sectionSpaceRestrictTo spacesProj.{u}
    (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2])
    (vertex2_edgeSimplexInSpaces m))

instance fibration_edgeSectionOver {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) : Fibration (edgeSectionOver m).hom := by
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) :=
    SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _
    (vertex2_edgeSimplexInSpaces m)

private theorem sectionSpaceRestrictTo_comp_eq {E S A B C : SSet.{v}}
    (p : E ⟶ S) (f : A ⟶ B) (g : B ⟶ C) {q : C ⟶ S} {q' : B ⟶ S} {q'' : A ⟶ S}
    (hg : g ≫ q = q') (hf : f ≫ q' = q'') :
    sectionSpaceRestrictTo p g hg ≫ sectionSpaceRestrictTo p f hf =
      sectionSpaceRestrictTo p (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  apply pullback.hom_ext
  · simp only [sectionSpaceRestrictTo, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      pre_comp_app']
  · simp only [sectionSpaceRestrictTo, Category.assoc, pullback.lift_snd]

/-- Left leg `edgeSectionOver m ⟶ pointSliceFiberOver W₁` in `Over (spacesBaseSections x)`. -/
def edgeSectionSrcMap {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) : edgeSectionOver m ⟶ pointSliceFiberOver W₁ :=
  Over.homMk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 3))
    (δ_one_edgeSimplexInSpaces m)) (by
      dsimp only [pointSliceFiberOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]
      congr 1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)

/-- Right leg `edgeSectionOver m ⟶ pointSliceFiberOver W₂` in `Over (spacesBaseSections x)`. -/
def edgeSectionTgtMap {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) : edgeSectionOver m ⟶ pointSliceFiberOver W₂ :=
  Over.homMk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 3))
    (δ_zero_edgeSimplexInSpaces m)) (by
      dsimp only [pointSliceFiberOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]
      congr 1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)

private theorem isLeftAnodyne_initialVertex_stdSimplex (n : ℕ) :
    IsLeftAnodyne (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) :
      (Δ[0] : SSet.{v}) ⟶ Δ[n]) :=
  (isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_initialVertex_stdSimplex n)

/-- `edgeSectionSrcMap m` is a `WeakEquivalence` (by 2-out-of-3 against the initial vertex `0`). -/
theorem weakEquivalence_edgeSectionSrcMap {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) : WeakEquivalence (edgeSectionSrcMap m).left := by
  let v0₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  let v0₂ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
  have hComp : v0₁ ≫ stdSimplex.δ (1 : Fin 3) = v0₂ := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  let w₁ : spaces.{u} _⦋0⦌ := (simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W₁
  have hq1 : v0₁ ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct x W₁).edge = SSet.const w₁ := by
    have : v0₁ = stdSimplex.δ (1 : Fin 2) := stdSimplex.δ_one_eq_const.symm
    rw [this, (overVertexEdgeStruct x W₁).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hq2 : v0₂ ≫ edgeSimplexInSpaces m = SSet.const w₁ := by
    rw [← hComp, Category.assoc, δ_one_edgeSimplexInSpaces, hq1]
  have hW1 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u} v0₁ hq1) :=
    weakEquivalence_sectionSpaceRestrictTo_leftAnodyne (isLeftAnodyne_initialVertex_stdSimplex 1)
      spacesProj.{u} (leftFibrations_fixedSourceArrowsTarget _) hq1
  have hW2 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u} v0₂ hq2) :=
    weakEquivalence_sectionSpaceRestrictTo_leftAnodyne (isLeftAnodyne_initialVertex_stdSimplex 2)
      spacesProj.{u} (leftFibrations_fixedSourceArrowsTarget _) hq2
  have hFac : (edgeSectionSrcMap m).left ≫ sectionSpaceRestrictTo spacesProj.{u} v0₁ hq1 =
      sectionSpaceRestrictTo spacesProj.{u} v0₂ hq2 := by
    change sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 3))
        (δ_one_edgeSimplexInSpaces m) ≫
      sectionSpaceRestrictTo spacesProj.{u} v0₁ hq1 = _
    rw [sectionSpaceRestrictTo_comp_eq]
    congr 1
  exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
    ((weakEquivalence_iff _).1 hW1) (hFac ▸ (weakEquivalence_iff _).1 hW2))

theorem weakEquivalence_kanFiberMap_edgeSectionSrcMap {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    WeakEquivalence (kanFiberMap (edgeSectionSrcMap m) b) := by
  let : Fibration (edgeSectionOver m).hom := fibration_edgeSectionOver m
  let : Fibration (pointSliceFiberOver W₁).hom := fibration_pointSliceFiberOver W₁
  let : WeakEquivalence (edgeSectionSrcMap m).left := weakEquivalence_edgeSectionSrcMap m
  exact weakEquivalence_pullback_comparison b (edgeSectionOver m).hom (pointSliceFiberOver W₁).hom
    (edgeSectionSrcMap m)

/-- Any `WeakEquivalence` in `kanQuillenModelCategory` induces a bijection on `π₀`. -/
theorem bijective_mapπ₀_of_weakEquivalence {A B : SSet.{v}} (f : A ⟶ B) [WeakEquivalence f] :
    Function.Bijective (mapπ₀ f) :=
  (isIso_iff_bijective (π₀Functor.map f)).mp
    (simplicialGeometricWeakEquivalences_invertedBy_components f ((weakEquivalence_iff f).1 inferInstance))

/-- The canonical fibrewise map `π₀(F_{W₁, b}) → π₀(F_{W₂, b})` induced by an edge `m : Edge W₁ W₂`
in `pointSlice spaces.{u} x`. -/
def fiberπ₀Map {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    π₀ (pointSliceFiber W₁ b) → π₀ (pointSliceFiber W₂ b) :=
  let : WeakEquivalence (kanFiberMap (edgeSectionSrcMap m) b) :=
    weakEquivalence_kanFiberMap_edgeSectionSrcMap m b
  mapπ₀ (kanFiberMap (edgeSectionTgtMap m) b) ∘
    (Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
      (kanFiberMap (edgeSectionSrcMap m) b))).symm

theorem fiberπ₀Map_apply {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂) (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x)
    (c : π₀ (kanFiber (edgeSectionOver m) b)) :
    fiberπ₀Map m b (mapπ₀ (kanFiberMap (edgeSectionSrcMap m) b) c) =
      mapπ₀ (kanFiberMap (edgeSectionTgtMap m) b) c := by
  simp [fiberπ₀Map, Function.comp_apply]

set_option maxHeartbeats 400000 in
/-- `fiberπ₀Map (Edge.id W) b = id`. -/
theorem fiberπ₀Map_id {x : spaces.{u} _⦋0⦌}
    (W : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    fiberπ₀Map (Edge.id W) b = id := by
  have hDeg : edgeSimplexInSpaces (Edge.id W) =
      stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (overVertexEdgeStruct x W).edge := by
    dsimp only [edgeSimplexInSpaces]
    have hId : (SSet.yonedaEquiv.symm (Edge.id W).edge : (Δ[1] : SSet.{u + 1}) ⟶ _) =
        stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm W := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
        ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) W, stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
    rw [hId, simplicialOvercategoryHomEquiv_naturality, ← simplicialOvercategoryVertexEquiv_apply_val]
    have hV := simplicialOvercategoryVertexEquiv_overcategoryVertex (overVertexEdgeStruct x W)
    rw [overcategoryVertex_overVertexEdgeStruct] at hV
    rw [hV, ← Category.assoc, ← Category.assoc]
    congr 1
    have hVert (r : Fin 3) :
        (SSet.const (stdSimplex.obj₀Equiv.symm r) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
          ((simplicialJoinStdIso 1 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from Δ[1] ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
          (simplicialJoinStdIso 0 0).hom =
        (SSet.const (stdSimplex.obj₀Equiv.symm r) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
          stdSimplex.σ (0 : Fin 2) := by
      fin_cases r
      · change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ _ = _
        have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :
            (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ (simplicialJoinStdIso 1 0).inv =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
              simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] := by
          rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [← Category.assoc, ← Category.assoc, h0, Category.assoc, Category.assoc,
          ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
          Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      · change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ _ = _
        have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :
            (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ (simplicialJoinStdIso 1 0).inv =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
              simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] := by
          rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc,
          ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
          Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      · change (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ _ = _
        have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) :
            (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ (simplicialJoinStdIso 1 0).inv =
            simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [← Category.assoc, ← Category.assoc, h2, simplicialJoinInr_naturality,
          Category.id_comp, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    have hj := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦
      stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) (hVert j)
    have hEval (g : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1]) :
        stdSimplex.obj₀Equiv (SSet.yonedaEquiv
          ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ g)) =
        (SSet.yonedaEquiv g) j := by
      have hC : SSet.yonedaEquiv
          ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ g) =
          g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) := by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rw [hC]
      have hM := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op)
        (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u + 1})))
      change g.app (op ⦋0⦌) ((Δ[2] : SSet.{u + 1}).map _ _) =
        (Δ[1] : SSet.{u + 1}).map _ (g.app (op ⦋2⦌) _) at hM
      have hL : (Δ[2] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op
          (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u + 1}))) = stdSimplex.obj₀Equiv.symm j := rfl
      rw [hL] at hM
      rw [hM]; rfl
    rw [hEval, hEval] at hj
    exact hj
  let sec : pointSliceFiberOver W ⟶ edgeSectionOver (Edge.id W) :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.σ (0 : Fin 2)) hDeg.symm) (by
      dsimp only [pointSliceFiberOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]
      congr 1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
  have hSrc : sec ≫ edgeSectionSrcMap (Edge.id W) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    simp only [sec, edgeSectionSrcMap, Over.comp_left, Over.homMk_left, Over.id_left]
    rw [sectionSpaceRestrictTo_comp_eq]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    apply pullback.hom_ext
    · simp only [sectionSpaceRestrictTo, pullback.lift_fst, h1, MonoidalClosed.pre_id,
        NatTrans.id_app, Category.comp_id, pointSliceFiberOver, Over.mk_left, Category.id_comp]
    · simp only [sectionSpaceRestrictTo, pullback.lift_snd, pointSliceFiberOver, Over.mk_left,
        Category.id_comp]
  have hTgt : sec ≫ edgeSectionTgtMap (Edge.id W) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    simp only [sec, edgeSectionTgtMap, Over.comp_left, Over.homMk_left, Over.id_left]
    rw [sectionSpaceRestrictTo_comp_eq]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    apply pullback.hom_ext
    · simp only [sectionSpaceRestrictTo, pullback.lift_fst, h0, MonoidalClosed.pre_id,
        NatTrans.id_app, Category.comp_id, pointSliceFiberOver, Over.mk_left, Category.id_comp]
    · simp only [sectionSpaceRestrictTo, pullback.lift_snd, pointSliceFiberOver, Over.mk_left,
        Category.id_comp]
  funext c
  have hL : mapπ₀ (kanFiberMap (edgeSectionSrcMap (Edge.id W)) b) (mapπ₀ (kanFiberMap sec b) c) = c := by
    rw [← mapπ₀_comp_apply]
    have : kanFiberMap sec b ≫ kanFiberMap (edgeSectionSrcMap (Edge.id W)) b = 𝟙 _ := by
      change ((Over.pullback b).map sec ≫ (Over.pullback b).map _).left = _
      rw [← CategoryTheory.Functor.map_comp, hSrc, CategoryTheory.Functor.map_id]; rfl
    rw [this, mapπ₀_id_apply]
  have hR : mapπ₀ (kanFiberMap (edgeSectionTgtMap (Edge.id W)) b) (mapπ₀ (kanFiberMap sec b) c) = c := by
    rw [← mapπ₀_comp_apply]
    have : kanFiberMap sec b ≫ kanFiberMap (edgeSectionTgtMap (Edge.id W)) b = 𝟙 _ := by
      change ((Over.pullback b).map sec ≫ (Over.pullback b).map _).left = _
      rw [← CategoryTheory.Functor.map_comp, hTgt, CategoryTheory.Functor.map_id]; rfl
    rw [this, mapπ₀_id_apply]
  calc fiberπ₀Map (Edge.id W) b c
      = fiberπ₀Map (Edge.id W) b (mapπ₀ (kanFiberMap (edgeSectionSrcMap (Edge.id W)) b)
          (mapπ₀ (kanFiberMap sec b) c)) := congrArg _ hL.symm
    _ = mapπ₀ (kanFiberMap (edgeSectionTgtMap (Edge.id W)) b) (mapπ₀ (kanFiberMap sec b) c) :=
          fiberπ₀Map_apply (Edge.id W) b _
    _ = c := hR

set_option maxHeartbeats 600000 in
/-- Functoriality of `fiberπ₀Map` on any composition triangle `Edge.CompStruct m₁ m₂ m₃`. -/
theorem fiberπ₀Map_comp {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ W₃ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {m₁ : Edge W₁ W₂} {m₂ : Edge W₂ W₃} {m₃ : Edge W₁ W₃}
    (σ : Edge.CompStruct m₁ m₂ m₃) (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    fiberπ₀Map m₃ b = fiberπ₀Map m₂ b ∘ fiberπ₀Map m₁ b := by
  let τ : (Δ[3] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (simplicialJoinStdIso 2 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const x) Δ[2] (SSet.yonedaEquiv.symm σ.simplex)).val
  have hFace {U V : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
      (k : Fin 3) (e : Edge U V)
      (hk : (simplicialOvercategory (SSet.const x)).δ k σ.simplex = e.edge) :
      stdSimplex.δ (k.castSucc) ≫ τ = edgeSimplexInSpaces e := by
    dsimp only [τ, edgeSimplexInSpaces]
    rw [← Category.assoc, joinStdIso_face_left k, Category.assoc,
      ← simplicialOvercategoryHomEquiv_naturality]
    have hD : stdSimplex.δ k ≫ SSet.yonedaEquiv.symm σ.simplex = SSet.yonedaEquiv.symm e.edge := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hk
    rw [hD]
  have h2 : stdSimplex.δ (2 : Fin 4) ≫ τ = edgeSimplexInSpaces m₁ := hFace 2 m₁ σ.d₂
  have h0 : stdSimplex.δ (0 : Fin 4) ≫ τ = edgeSimplexInSpaces m₂ := hFace 0 m₂ σ.d₀
  have h1 : stdSimplex.δ (1 : Fin 4) ≫ τ = edgeSimplexInSpaces m₃ := hFace 1 m₃ σ.d₁
  have hv3 : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) ≫ τ =
      SSet.const x := by
    have h : (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ stdSimplex.δ (2 : Fin 4) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [h, Category.assoc, h2, vertex2_edgeSimplexInSpaces]
  let TOver : Over (spacesBaseSections x) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u}
      (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) hv3)
  have hFibT : Fibration TOver.hom := by
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3]) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hv3
  let r₁ : TOver ⟶ edgeSectionOver m₁ :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (2 : Fin 4)) h2) (by
      dsimp only [TOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1)
  let r₂ : TOver ⟶ edgeSectionOver m₂ :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 4)) h0) (by
      dsimp only [TOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1)
  let r₃ : TOver ⟶ edgeSectionOver m₃ :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 4)) h1) (by
      dsimp only [TOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1)
  have h03 : r₁ ≫ edgeSectionSrcMap m₁ = r₃ ≫ edgeSectionSrcMap m₃ := by
    apply Over.OverMorphism.ext
    simp only [r₁, r₃, edgeSectionSrcMap, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  have h13 : r₁ ≫ edgeSectionTgtMap m₁ = r₂ ≫ edgeSectionSrcMap m₂ := by
    apply Over.OverMorphism.ext
    simp only [r₁, r₂, edgeSectionTgtMap, edgeSectionSrcMap, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  have h23 : r₂ ≫ edgeSectionTgtMap m₂ = r₃ ≫ edgeSectionTgtMap m₃ := by
    apply Over.OverMorphism.ext
    simp only [r₂, r₃, edgeSectionTgtMap, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    congr 1
  have hWeR₁ : WeakEquivalence r₁.left := by
    let v0₂ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
    let v0₃ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[3] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4))
    have hComp : v0₂ ≫ stdSimplex.δ (2 : Fin 4) = v0₃ := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hq2 : v0₂ ≫ edgeSimplexInSpaces m₁ =
        SSet.const ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W₁) := by
      have hV : v0₂ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hV, Category.assoc, δ_one_edgeSimplexInSpaces,
        (overVertexEdgeStruct x W₁).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have hq3 : v0₃ ≫ τ =
        SSet.const ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) W₁) := by
      rw [← hComp, Category.assoc, h2, hq2]
    have hW2 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u} v0₂ hq2) :=
      weakEquivalence_sectionSpaceRestrictTo_leftAnodyne (isLeftAnodyne_initialVertex_stdSimplex 2)
        spacesProj.{u} (leftFibrations_fixedSourceArrowsTarget _) hq2
    have hW3 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u} v0₃ hq3) :=
      weakEquivalence_sectionSpaceRestrictTo_leftAnodyne (isLeftAnodyne_initialVertex_stdSimplex 3)
        spacesProj.{u} (leftFibrations_fixedSourceArrowsTarget _) hq3
    have hFac : r₁.left ≫ sectionSpaceRestrictTo spacesProj.{u} v0₂ hq2 =
        sectionSpaceRestrictTo spacesProj.{u} v0₃ hq3 := by
      change sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (2 : Fin 4)) h2 ≫ _ = _
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
      ((weakEquivalence_iff _).1 hW2) (hFac ▸ (weakEquivalence_iff _).1 hW3))
  have hWeComp : WeakEquivalence (kanFiberMap (r₁ ≫ edgeSectionSrcMap m₁) b) := by
    let : Fibration TOver.hom := hFibT
    let : WeakEquivalence r₁.left := hWeR₁
    let : WeakEquivalence (edgeSectionSrcMap m₁).left := weakEquivalence_edgeSectionSrcMap m₁
    let : WeakEquivalence (r₁ ≫ edgeSectionSrcMap m₁).left := by
      rw [Over.comp_left]; exact inferInstance
    exact weakEquivalence_pullback_comparison b TOver.hom (pointSliceFiberOver W₁).hom
      (r₁ ≫ edgeSectionSrcMap m₁)
  funext c
  obtain ⟨t, ht⟩ := (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (r₁ ≫ edgeSectionSrcMap m₁) b)).2 c
  have hApply {A B : Over (spacesBaseSections x)} (f : TOver ⟶ A) (g : A ⟶ B)
      (u : π₀ (kanFiber TOver b)) :
      mapπ₀ (kanFiberMap g b) (mapπ₀ (kanFiberMap f b) u) = mapπ₀ (kanFiberMap (f ≫ g) b) u := by
    rw [← mapπ₀_comp_apply]; congr 1
    change ((Over.pullback b).map f ≫ (Over.pullback b).map g).left = _
    rw [← Functor.map_comp]
  rw [← ht]
  calc fiberπ₀Map m₃ b (mapπ₀ (kanFiberMap (r₁ ≫ edgeSectionSrcMap m₁) b) t)
      = fiberπ₀Map m₃ b (mapπ₀ (kanFiberMap (r₃ ≫ edgeSectionSrcMap m₃) b) t) := by rw [h03]
    _ = fiberπ₀Map m₃ b (mapπ₀ (kanFiberMap (edgeSectionSrcMap m₃) b) (mapπ₀ (kanFiberMap r₃ b) t)) := by
          rw [hApply]
    _ = mapπ₀ (kanFiberMap (edgeSectionTgtMap m₃) b) (mapπ₀ (kanFiberMap r₃ b) t) :=
          fiberπ₀Map_apply m₃ b _
    _ = mapπ₀ (kanFiberMap (r₃ ≫ edgeSectionTgtMap m₃) b) t := hApply _ _ _
    _ = mapπ₀ (kanFiberMap (r₂ ≫ edgeSectionTgtMap m₂) b) t := by rw [h23]
    _ = mapπ₀ (kanFiberMap (edgeSectionTgtMap m₂) b) (mapπ₀ (kanFiberMap r₂ b) t) :=
          (hApply _ _ _).symm
    _ = fiberπ₀Map m₂ b (mapπ₀ (kanFiberMap (edgeSectionSrcMap m₂) b) (mapπ₀ (kanFiberMap r₂ b) t)) :=
          (fiberπ₀Map_apply m₂ b _).symm
    _ = fiberπ₀Map m₂ b (mapπ₀ (kanFiberMap (r₂ ≫ edgeSectionSrcMap m₂) b) t) := by rw [hApply]
    _ = fiberπ₀Map m₂ b (mapπ₀ (kanFiberMap (r₁ ≫ edgeSectionTgtMap m₁) b) t) := by rw [h13]
    _ = fiberπ₀Map m₂ b (mapπ₀ (kanFiberMap (edgeSectionTgtMap m₁) b) (mapπ₀ (kanFiberMap r₁ b) t)) := by
          rw [hApply]
    _ = fiberπ₀Map m₂ b (fiberπ₀Map m₁ b (mapπ₀ (kanFiberMap (edgeSectionSrcMap m₁) b)
          (mapπ₀ (kanFiberMap r₁ b) t))) := by rw [fiberπ₀Map_apply]
    _ = (fiberπ₀Map m₂ b ∘ fiberπ₀Map m₁ b) (mapπ₀ (kanFiberMap (r₁ ≫ edgeSectionSrcMap m₁) b) t) := by
          rw [Function.comp_apply, hApply]

/-- `fiberπ₀Map m b` depends only on the homotopy class `homMk m`. -/
theorem fiberπ₀Map_eq_of_homMk_eq {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    {m₁ m₂ : Edge W₁ W₂}
    (h : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
           quasicategory_simplicialOvercategory _
         homMk m₁ = homMk m₂)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    fiberπ₀Map m₁ b = fiberπ₀Map m₂ b := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hId : homMk (Edge.id W₁) ≫ homMk m₂ = homMk m₁ := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, h]
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq hId
  rw [fiberπ₀Map_comp σ b, fiberπ₀Map_id W₁ b, Function.comp_id]

/-- An equivalence in `pointSlice spaces.{u} x` induces a bijection on `π₀` of every fiber. -/
theorem fiberπ₀Map_bijective_of_isIso {x : spaces.{u} _⦋0⦌}
    {W₁ W₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂)
    (hm : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
            quasicategory_simplicialOvercategory _
          IsIso (homMk m))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections x) :
    Function.Bijective (fiberπ₀Map m b) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : IsIso (homMk m) := hm
  obtain ⟨mInvRaw, hmInv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk m))
  let mInv : Edge W₂ W₁ := mInvRaw
  obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq
    (by rw [hmInv, IsIso.hom_inv_id, ← HomotopyCategory.homMk_id] :
      homMk m ≫ homMk mInv = homMk (Edge.id W₁))
  obtain ⟨σ₂⟩ := compStruct_of_homMk_comp_eq
    (by rw [hmInv, IsIso.inv_hom_id, ← HomotopyCategory.homMk_id] :
      homMk mInv ≫ homMk m = homMk (Edge.id W₂))
  have hL : fiberπ₀Map mInv b ∘ fiberπ₀Map m b = _root_.id := by
    rw [← fiberπ₀Map_comp σ₁ b, fiberπ₀Map_id]
  have hR : fiberπ₀Map m b ∘ fiberπ₀Map mInv b = _root_.id := by
    rw [← fiberπ₀Map_comp σ₂ b, fiberπ₀Map_id]
  exact ⟨Function.LeftInverse.injective (congrFun hL),
    Function.RightInverse.surjective (congrFun hR)⟩

end PointSliceFiberFunctor

/-! ### Section 4: Cone-to-strict-Kan fibrewise `π₀` comparison -/

section ConeComparison

variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]

/-- The lifted morphism `ulift X ⟶ ulift Y` associated to `spacesEdgeOfHom p`. -/
abbrev liftedSpacesHom (p : X ⟶ Y) :
    (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan X)).obj ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan Y)).obj :=
  (SSet.uliftFunctor.{u + 1, u}).map (spacesHom (spacesEdgeOfHom p)).hom

/-- The canonical map `spacesBaseSections (spaces.ofKan X) ⟶ lifted X` induced by
`E : ArrowFiberEquivalence (spacesEdgeOfHom p)`. -/
def baseSectionsToLiftedXMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) :
    spacesBaseSections (spaces.ofKan X) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan X)).obj :=
  let e := spacesEdgeOfHom p
  let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  (spacesBaseSectionsIso (spaces.ofKan X)).hom ≫
    (spacesEdgeZeroFiberIso e).inv ≫
    vertexFiberMap π_e (arrowFiberProj (liftedSpacesHom p))
      E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) ≫
    (arrowFiberZeroIso (liftedSpacesHom p)).hom

omit [Fibration p.hom] in
/-- `baseSectionsToLiftedXMap p E` agrees with restricting `sectionSpace spacesProj` via
`sectionSpacePullbackIso`, `sectionSpacePostcompose E.hom`, `pointSectionSpaceIso`, and
`arrowFiberZeroIso`. -/
theorem baseSectionsToLiftedXMap_eq_postcompose (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) :
    let e := spacesEdgeOfHom p
    let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
    let p' := liftedSpacesHom p
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const (spaces.ofKan X) := by
      rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
        (stdSimplex.δ (1 : Fin 2))).hom ≫
      (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom ≫
      baseSectionsToLiftedXMap p E =
    sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) ≫
      (pointSectionSpaceIso (arrowFiberProj p') (stdSimplex.δ (1 : Fin 2))).hom ≫
      (arrowFiberZeroIso p').hom := by
  intro e π_e p' hSrc
  have hL : (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
        (stdSimplex.δ (1 : Fin 2))).hom ≫
      (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom ≫
      (spacesBaseSectionsIso (spaces.ofKan X)).hom ≫
      (spacesEdgeZeroFiberIso e).inv =
      (pointSectionSpaceIso π_e (stdSimplex.δ (1 : Fin 2))).hom := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [spacesEdgeZeroFiberIso_inv_fst, pointSectionSpaceIso_hom_fst_assoc]
        have hEq1 : (spacesBaseSectionsIso (spaces.ofKan X)).hom ≫
            cylinderToFixedSource (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X) =
            (pointSectionSpaceIso spacesProj.{u}
              (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).hom ≫
              pullback.fst spacesProj.{u} (SSet.const (spaces.ofKan X)) := by
          dsimp only [spacesBaseSectionsIso, Iso.trans_hom, cylinderToFixedSource]
          rw [Category.assoc, Iso.hom_inv_id_assoc]
        rw [hEq1]
        apply NatTrans.ext; funext k
        apply ConcreteCategory.hom_ext; intro w
        have hW : SSet.yonedaEquiv.symm w ≫
            ((sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
              (stdSimplex.δ (1 : Fin 2))).hom ≫
            (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom ≫
            (pointSectionSpaceIso spacesProj.{u}
              (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).hom ≫
            pullback.fst spacesProj.{u} (SSet.const (spaces.ofKan X))) =
            SSet.yonedaEquiv.symm w ≫
            (pullback.fst ((ihom (Δ[0] : SSet.{u + 1})).map π_e) _ ≫
              pointCotensorNatIso.hom.app _ ≫
              pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)) := by
          rw [pointSectionSpaceIso_hom_fst]
          have hT : (SSet.yonedaEquiv.symm w ≫
              (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
                (stdSimplex.δ (1 : Fin 2))).hom ≫
              (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom) ≫
              pullback.fst ((ihom (Δ[0] : SSet.{u + 1})).map spacesProj.{u})
                (functionSpaceDiagramPoint (SSet.const (spaces.ofKan X))) =
              SSet.yonedaEquiv.symm w ≫
                pullback.fst ((ihom (Δ[0] : SSet.{u + 1})).map π_e)
                  (functionSpaceDiagramPoint (stdSimplex.δ (1 : Fin 2))) ≫
                (ihom (Δ[0] : SSet.{u + 1})).map
                  (pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)) := by
            apply uncurry_injective
            rw [← Category.assoc (SSet.yonedaEquiv.symm w) (pullback.fst _ _), uncurry_natural_right]
            have hCast : ∀ {g₁ g₂ : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (hg : g₁ = g₂)
                (s : (Δ[k.unop.len] : SSet.{u + 1}) ⟶ sectionSpace spacesProj.{u} g₁),
                (sectionSpaceHomEquiv spacesProj.{u} g₂ _
                  (s ≫ (eqToIso (congrArg (sectionSpace spacesProj.{u}) hg)).hom)).val =
                (sectionSpaceHomEquiv spacesProj.{u} g₁ _ s).val := by
              rintro g₁ _ rfl s; simp
            have hVal : (sectionSpaceHomEquiv spacesProj.{u}
                (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) _
                (SSet.yonedaEquiv.symm w ≫
                  (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
                    (stdSimplex.δ (1 : Fin 2))).hom)).val =
                (sectionSpaceHomEquiv π_e (stdSimplex.δ (1 : Fin 2)) _ (SSet.yonedaEquiv.symm w)).val ≫
                  pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) :=
              sectionSpacePullbackIso_hom_val spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
                (stdSimplex.δ (1 : Fin 2)) k w
            have hEq : (sectionSpaceHomEquiv spacesProj.{u}
                (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) _
                (SSet.yonedaEquiv.symm w ≫
                  (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
                    (stdSimplex.δ (1 : Fin 2))).hom ≫
                  (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom)).val =
                (sectionSpaceHomEquiv π_e (stdSimplex.δ (1 : Fin 2)) _ (SSet.yonedaEquiv.symm w)).val ≫
                  pullback.fst spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) := by
              rw [← Category.assoc, hCast hSrc, hVal]
            exact hEq
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
            Category.assoc (SSet.yonedaEquiv.symm w), hT, Category.assoc, Category.assoc,
            pointCotensorNatIso.hom.naturality]
          rfl
        have hApp := congrArg SSet.yonedaEquiv hW
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply] at hApp
        exact hApp
      · simp only [Category.assoc, pullback.condition]
        simp only [← Category.assoc]
        exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPost : (pointSectionSpaceIso π_e (stdSimplex.δ (1 : Fin 2))).hom ≫
      vertexFiberMap π_e (arrowFiberProj p') E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) =
      sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) ≫
      (pointSectionSpaceIso (arrowFiberProj p') (stdSimplex.δ (1 : Fin 2))).hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, vertexFiberMap, pullback.lift_fst, pointSectionSpaceIso_hom_fst,
        pointSectionSpaceIso_hom_fst_assoc, sectionSpacePostcompose, pullback.lift_fst_assoc,
        pointCotensorNatIso.hom.naturality]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  calc (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
          (stdSimplex.δ (1 : Fin 2))).hom ≫
        (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom ≫
        baseSectionsToLiftedXMap p E
      = ((sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
          (stdSimplex.δ (1 : Fin 2))).hom ≫
          (eqToIso (congrArg (sectionSpace spacesProj.{u}) hSrc)).hom ≫
          (spacesBaseSectionsIso (spaces.ofKan X)).hom ≫
          (spacesEdgeZeroFiberIso e).inv) ≫
        vertexFiberMap π_e (arrowFiberProj p') E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) ≫
        (arrowFiberZeroIso p').hom := by
          dsimp only [baseSectionsToLiftedXMap]; simp only [Category.assoc]; rfl
    _ = ((pointSectionSpaceIso π_e (stdSimplex.δ (1 : Fin 2))).hom ≫
          vertexFiberMap π_e (arrowFiberProj p') E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2))) ≫
        (arrowFiberZeroIso p').hom := by rw [hL, Category.assoc]
    _ = _ := by rw [hPost, Category.assoc]

omit [Fibration p.hom] in
/-- `baseSectionsToLiftedXMap p E` is a `WeakEquivalence`. -/
theorem weakEquivalence_baseSectionsToLiftedXMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) :
    WeakEquivalence (baseSectionsToLiftedXMap p E) := by
  let : X.obj.KanComplex := X.property
  let : (cylinderMappingFiber (spaces.ofKan onePointSpace.{u}) (spaces.ofKan X)).KanComplex :=
    cylinderMappingFiber_kanComplex _ _
  let : ((SSet.uliftFunctor.{u + 1, u}).obj X.obj).KanComplex := inferInstance
  have hEquiv := E.zero_homotopy
  have hL : HasSimplicialHomotopyInverse (liftedSpaceToCylinder X) :=
    liftedSpaceToCylinder_inverse X
  have hComp : HasSimplicialHomotopyInverse
      (liftedSpaceToCylinder X ≫ (spacesEdgeZeroFiberIso (spacesEdgeOfHom p)).inv ≫
        vertexFiberMap _ _ E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) ≫
        (arrowFiberZeroIso _).hom) := by
    obtain ⟨H⟩ := hEquiv
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩ ▸ inferInstance)
  have hRight : HasSimplicialHomotopyInverse
      ((spacesEdgeZeroFiberIso (spacesEdgeOfHom p)).inv ≫
        vertexFiberMap _ _ E.hom.left E.hom.w (stdSimplex.δ (1 : Fin 2)) ≫
        (arrowFiberZeroIso _).hom) := by
    have h1 := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hL
    have h2 := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hComp
    rw [Functor.map_comp] at h2
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (liftedSpaceToCylinder X)) _)
  exact weakEquivalence_of_hasSimplicialHomotopyInverse _
    (hasSimplicialHomotopyInverse_comp_of_kan
      (hasSimplicialHomotopyInverse_of_isIso (spacesBaseSectionsIso (spaces.ofKan X)).hom) hRight)

set_option maxHeartbeats 600000 in
/-- For any Kan fibration `q : M ⟶ Z` and weak equivalence `g : B ⟶ Z`, a weak equivalence `f : N ⟶ M`
over `g` (`f ≫ q = r ≫ g` with `r : N ⟶ B` a Kan fibration) induces a weak equivalence on fibers
over every `b : Δ[0] ⟶ B`. -/
theorem weakEquivalence_fiberComparison_over_base {N M B Z : SSet.{v}}
    {r : N ⟶ B} {q : M ⟶ Z} [Fibration r] [Fibration q]
    (f : N ⟶ M) (g : B ⟶ Z) (hw : f ≫ q = r ≫ g)
    [WeakEquivalence f] [WeakEquivalence g] (b : (Δ[0] : SSet.{v}) ⟶ B) :
    WeakEquivalence (pullback.lift (pullback.fst r b ≫ f) (pullback.snd r b)
      (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc, hw, ← Category.assoc, pullback.condition, Category.assoc]) :
      kanFiber (Over.mk r) b ⟶ kanFiber (Over.mk q) (b ≫ g)) := by
  let pb : Over B := Over.mk (pullback.snd q g)
  have hFibPb : Fibration pb.hom :=
    (fibration_iff _).2 ((fibrations _).of_isPullback (IsPullback.of_hasPullback q g) (mem_fibrations _))
  have hWeFst : WeakEquivalence (pullback.fst q g) :=
    (isRightProper_iff SSet.{v}).1 KanModelStructure.rightProper
      (IsPullback.of_hasPullback q g).flip inferInstance inferInstance
  let u : Over.mk r ⟶ pb :=
    Over.homMk (pullback.lift f r hw) (pullback.lift_snd f r hw)
  have hWeU : WeakEquivalence u.left := by
    have hFac : u.left ≫ pullback.fst q g = f := pullback.lift_fst f r hw
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{v}).of_postcomp _ _
      ((weakEquivalence_iff _).1 hWeFst) (hFac ▸ (weakEquivalence_iff _).1 inferInstance))
  have hWeFiberU : WeakEquivalence (kanFiberMap u b) :=
    weakEquivalence_pullback_comparison b r pb.hom u
  let isoFib : kanFiber pb b ≅ kanFiber (Over.mk q) (b ≫ g) :=
    { hom := pullback.lift (pullback.fst pb.hom b ≫ pullback.fst q g) (pullback.snd pb.hom b)
        (by
          dsimp only [Over.mk_hom]
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          change (pullback.fst pb.hom b ≫ pb.hom) ≫ g = _
          rw [pullback.condition, Category.assoc])
      inv := pullback.lift
        (pullback.lift (pullback.fst q (b ≫ g)) (pullback.snd q (b ≫ g) ≫ b)
          (by rw [pullback.condition, Category.assoc]))
        (pullback.snd q (b ≫ g))
        (pullback.lift_snd _ _ _)
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp
          · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
              ← Category.assoc]
            change (pullback.lift _ _ _ ≫ pullback.snd (Over.mk q).hom (b ≫ g)) ≫ b = _
            rw [pullback.lift_snd, Category.id_comp]
            exact (pullback.condition (f := pb.hom) (g := b)).symm
        · simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp }
  have hComp : kanFiberMap u b ≫ isoFib.hom =
      pullback.lift (pullback.fst r b ≫ f) (pullback.snd r b)
        (by
          dsimp only [Over.mk_hom]
          rw [Category.assoc, hw, ← Category.assoc, pullback.condition, Category.assoc]) := by
    apply pullback.hom_ext
    · dsimp only [kanFiberMap, Over.pullback, isoFib, u]
      simp only [Over.homMk_left, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]; rfl
    · dsimp only [kanFiberMap, Over.pullback, isoFib, u]
      simp only [Over.homMk_left, Category.assoc, pullback.lift_snd]; rfl
  rw [← hComp]
  let : IsIso isoFib.hom := isoFib.isIso_hom
  exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{v}).comp_mem _ _
    ((weakEquivalence_iff _).1 hWeFiberU) ((weakEquivalences SSet.{v}).of_isIso isoFib.hom))

end ConeComparison

end

end HigherToposTheory.RelativeHomotopySequence
