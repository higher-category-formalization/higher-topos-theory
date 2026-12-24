module

public import HigherToposTheory.Chapter5.ColimitsHomotopyPullbacks
public import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
public import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.StrictFilteredRightCones
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.FilteredStageUnion
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import Mathlib.CategoryTheory.Limits.Types.Filtered
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SliceEquivalences
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Filtered colimits and compact objects in Joyal homotopy pullbacks

[HTT Lemma 5.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=455)
(April 9, 2017, printed pp. 437–438). Colimit existence and preservation follow
from the corresponding assertions on the original undercategories. For
compactness, pull back each of the four original left fibrations to the
principal lower ideals of the cofinal poset and apply functorial Kan
replacement to the resulting strict square. The stage colimit and its
comparison to the apex are formed over the given cone. The printed Yoneda
functor then compares the original point slice with its space-valued
classifier and recovers the source compactness test in large spaces.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial
set_option autoImplicit false

universe u v w

namespace HigherToposTheory

section OriginalComparisons

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B}
  {p : A ⟶ S} {q : B ⟶ S} {κ : Cardinal.{v}}

/-- The original apex admits small `κ`-filtered colimits and the two original
projections preserve them. The cardinal has an independent universe. -/
theorem IsJoyalHomotopyPullback.kappaContinuous_projections [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) :
    IsKappaContinuous a κ ∧ IsKappaContinuous b κ := by
  let : A.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : S.Quasicategory := hp.codomain
  have hcart := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  have colimits {K : SSet.{u}} (hK : IsKappaFiltered K κ) (f : K ⟶ P) :=
    hcart.colimitDiagrams (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK) f
  let apex : HasKappaFilteredColimits P κ :=
    ⟨inferInstance, hp.domain.isRegular, fun hK f ↦ (colimits hK f).2⟩
  have projects {K : SSet.{u}} (hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ P) (hc : IsColimitDiagram c) :
      IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) :=
    ((colimits hK (simplicialRightConeDiagram.app K ≫ c)).1 c rfl).1 hc
  exact ⟨⟨apex, inferInstance, fun hK c hc ↦ (projects hK c hc).1⟩,
    ⟨apex, inferInstance, fun hK c hc ↦ (projects hK c hc).2⟩⟩

/-- Clause (1) of HTT Lemma 5.4.5.7 for the actual Joyal homotopy pullback. -/
theorem IsJoyalHomotopyPullback.hasKappaFilteredColimits [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) :
    HasKappaFilteredColimits P κ :=
  (h.kappaContinuous_projections sq hp hq).1.domain

/-- The colimit argument for a diagram whose simplices are in a smaller
universe than the ambient square. The input shape is filtered before lifting,
and the original ambient categories and projections are used without lifting
or replacing them. -/
theorem IsJoyalHomotopyPullback.colimitDiagrams_ulift
    {X Y Z W : SSet.{max u w}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    [W.Quasicategory] {l : X ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ W} {t : Z ⟶ W}
    (sq : CommSq l r s t) (h : IsJoyalHomotopyPullback sq)
    {K : SSet.{w}} {κ₀ : Cardinal.{v}} (hK : IsKappaFiltered K κ₀)
    (hY : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ f : SSet.uliftFunctor.{u, w}.obj J ⟶ Y,
        ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Y,
          simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c)
    (hZ : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ f : SSet.uliftFunctor.{u, w}.obj J ⟶ Z,
        ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Z,
          simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c)
    (hs : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Y,
        IsColimitDiagram c → IsColimitDiagram (c ≫ s))
    (ht : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Z,
        IsColimitDiagram c → IsColimitDiagram (c ≫ t))
    (f : SSet.uliftFunctor.{u, w}.obj K ⟶ X) :
    (∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj K) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ c = f →
        (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ l) ∧ IsColimitDiagram (c ≫ r))) ∧
    ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj K) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c :=
  ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h).colimitDiagrams
    (hY hK) (hZ hK) (hs hK) (ht hK) f

section MappingDiagrams

variable {C D T : SSet.{u}}

end MappingDiagrams

section MappingSquare

variable {T : SSet.{u}}
  {x : (Δ[0] : SSet.{u}) ⟶ P} {xA : (Δ[0] : SSet.{u}) ⟶ A}
  {xB : (Δ[0] : SSet.{u}) ⟶ B} {xS : (Δ[0] : SSet.{u}) ⟶ S}
  {c : T ⟶ P} {cA : T ⟶ A} {cB : T ⟶ B} {cS : T ⟶ S}
  (ha : x ≫ a = xA) (hb : x ≫ b = xB) (hp : xA ≫ p = xS) (hq : xB ≫ q = xS)
  (ca : c ≫ a = cA) (cb : c ≫ b = cB) (cp : cA ≫ p = cS) (cq : cB ≫ q = cS)

include ha hb hp hq ca cb cp cq in
/-- For the original Joyal homotopy pullback, the square of mapping diagrams
on a quasicategory is Joyal homotopy Cartesian. In particular this compares
the four original maps after restricting to any vertex of a right cone. -/
theorem IsJoyalHomotopyCartesian.corepresentingLeftFibration
    [A.Quasicategory] [B.Quasicategory] [P.Quasicategory] [S.Quasicategory] [T.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) :
    IsJoyalHomotopyCartesian (corepresentingLeftFibrationMap a ha ca).left
      (corepresentingLeftFibrationMap b hb cb).left (corepresentingLeftFibrationMap p hp cp).left
      (corepresentingLeftFibrationMap q hq cq).left := by
  obtain ⟨A', B', hB', p', q', i, j, hi, hj, hp', ei, ej, egap⟩ := h.exists_replacement
  let : B'.Quasicategory := hB'
  let : InnerFibration p' := ((quasicategoryIsofibrations_iff p').1
    (categoricalFibrations_le_quasicategoryIsofibrations p' hp')).1
  let : A'.Quasicategory := quasicategory_of_innerFibration p'
  let changeA := corepresentingLeftFibrationMap i (x := xA) (c := cA) rfl rfl
  let changeB := corepresentingLeftFibrationMap j (x := xB) (c := cB) rfl rfl
  let k := joyalPullbackGap h.toCommSq i j hi hj
  let changeP := corepresentingLeftFibrationMap k (x := x) (c := c) rfl rfl
  let t := corepresentingLeftFibration_commSq ha hb hp hq ca cb cp cq h.toCommSq
  let sq := CommSq.mk (congrArg Over.Hom.left t.w)
  have fA : (xA ≫ i) ≫ p' = xS := by rw [Category.assoc, hi, hp]
  have fB : (xB ≫ j) ≫ q' = xS := by rw [Category.assoc, hj, hq]
  have dA : (cA ≫ i) ≫ p' = cS := by rw [Category.assoc, hi, cp]
  have dB : (cB ≫ j) ≫ q' = cS := by rw [Category.assoc, hj, cq]
  let left := corepresentingLeftFibrationMap p' fA dA
  let right := corepresentingLeftFibrationMap q' fB dB
  have eA : changeA.left ≫ left.left = (corepresentingLeftFibrationMap p hp cp).left :=
    congrArg Over.Hom.left (corepresentingLeftFibrationMap_comp hi rfl fA hp rfl dA cp)
  have eB : changeB.left ≫ right.left = (corepresentingLeftFibrationMap q hq cq).left :=
    congrArg Over.Hom.left (corepresentingLeftFibrationMap_comp hj rfl fB hq rfl dB cq)
  let : (HigherToposTheory.corepresentingLeftFibration (xB ≫ j) (cB ≫ j)).left.Quasicategory :=
    quasicategory_corepresentingLeftFibration _ _
  refine ⟨sq, _, _, inferInstance, left.left, right.left, changeA.left, changeB.left, eA, eB,
    categoricalFibrations_corepresentingLeftFibrationMap hp' fA dA,
    categoricalEquivalences_corepresentingLeftFibrationMap ei rfl rfl,
    categoricalEquivalences_corepresentingLeftFibrationMap ej rfl rfl, ?_⟩
  have hx1 : (x ≫ k) ≫ pullback.fst p' q' = xA ≫ i := by
    rw [Category.assoc, joyalPullbackGap_fst, ← Category.assoc, ha]
  have hx2 : (x ≫ k) ≫ pullback.snd p' q' = xB ≫ j := by
    rw [Category.assoc, joyalPullbackGap_snd, ← Category.assoc, hb]
  have hc1 : (c ≫ k) ≫ pullback.fst p' q' = cA ≫ i := by
    rw [Category.assoc, joyalPullbackGap_fst, ← Category.assoc, ca]
  have hc2 : (c ≫ k) ≫ pullback.snd p' q' = cB ≫ j := by
    rw [Category.assoc, joyalPullbackGap_snd, ← Category.assoc, cb]
  let strict := corepresentingLeftFibration_isPullback hx1 hx2 fA fB hc1 hc2 dA dB
    (IsPullback.of_hasPullback p' q')
  let : InnerFibration (pullback.snd p' q') := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.pullback_snd _ _ hp'))).1
  let : (pullback p' q').Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  have hk : joyalPullbackGap sq changeA.left changeB.left eA eB =
      changeP.left ≫ strict.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, strict.isoPullback_hom_fst]
      exact (congrArg Over.Hom.left
        ((corepresentingLeftFibrationMap_comp (joyalPullbackGap_fst h.toCommSq i j hi hj)
          rfl hx1 (by rw [← Category.assoc, ha]) rfl hc1 (by rw [← Category.assoc, ca])).trans
          (corepresentingLeftFibrationMap_comp rfl ha rfl (by rw [← Category.assoc, ha])
            ca rfl (by rw [← Category.assoc, ca])).symm)).symm
    · rw [joyalPullbackGap_snd, Category.assoc, strict.isoPullback_hom_snd]
      exact (congrArg Over.Hom.left
        ((corepresentingLeftFibrationMap_comp (joyalPullbackGap_snd h.toCommSq i j hi hj)
          rfl hx2 (by rw [← Category.assoc, hb]) rfl hc2 (by rw [← Category.assoc, cb])).trans
          (corepresentingLeftFibrationMap_comp rfl hb rfl (by rw [← Category.assoc, hb])
            cb rfl (by rw [← Category.assoc, cb])).symm)).symm
  rw [hk]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_corepresentingLeftFibrationMap egap rfl rfl)
    (categoricalEquivalences.of_isIso _)

end MappingSquare

section CorepresentingConeComparison

variable {K C D : SSet.{u}}

end CorepresentingConeComparison

/-- The geometric test on the actual corepresenting left fibration agrees
with the colimit test for a space-valued cone classifying that fibration. -/
theorem isColimitDiagram_iff_geometric_corepresentingConeComparison
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (x : (Δ[0] : SSet.{u + 1}) ⟶ C) (c : simplicialRightCone K ⟶ C)
    (d : simplicialRightCone K ⟶ spaces.{u})
    (hd : LeftFibrationCovariantZigzag (corepresentingLeftFibration x c)
      (Over.mk (pullback.snd pointedSpacesProjection d))) :
    IsColimitDiagram d ↔ simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let E := corepresentingLeftFibration x c
  have hE := (isLeftFibration_iff_leftFibrations E.hom).1
    (isLeftFibration_corepresentingLeftFibration x c)
  exact (classifiedLeftFibrationColimitConditions_tfae d E.hom hE hd).out 1 3

section ProjectiveComparison

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
attribute [local instance] simplicialGeometricModelCategory

private theorem kanWeakEquivalence_of_categoricalEquivalences {U V : SSet.{u}}
    {f : U ⟶ V} (h : categoricalEquivalences f) : WeakEquivalence f :=
  (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences h))

private theorem categoricalEquivalences_of_kanWeakEquivalence {U V : SSet.{u}}
    [U.KanComplex] [V.KanComplex] {f : U ⟶ V} [WeakEquivalence f] : categoricalEquivalences f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        ((weakEquivalence_iff f).1 inferInstance)))

private theorem categoricalFibrations_of_kanFibration {U V : SSet.{u}}
    (f : U ⟶ V) [Fibration f] : categoricalFibrations f := by
  intro W Z i hi
  let : Mono i := hi.1
  let : WeakEquivalence i := kanWeakEquivalence_of_categoricalEquivalences hi.2
  let : Cofibration i := (cofibration_iff _).2 hi.1
  infer_instance

/-- On Kan complexes the original Joyal homotopy pullback square is a
Kan–Quillen homotopy pullback, with the same legs and common base. -/
theorem IsJoyalHomotopyCartesian.isKanHomotopyPullback
    [A.KanComplex] [B.KanComplex] [S.KanComplex] (h : IsJoyalHomotopyCartesian a b p q) :
    IsHomotopyPullback h.toCommSq := by
  let L := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) p
  let R := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) q
  let : Fibration L.p := (fibration_iff _).2 L.hp
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : L.Z.KanComplex := isFibrant_of_fibration L.p
  let : R.Z.KanComplex := isFibrant_of_fibration R.p
  let : WeakEquivalence L.i := ((mem_trivialCofibrations_iff _).1 L.hi).2
  let : WeakEquivalence R.i := ((mem_trivialCofibrations_iff _).1 R.hi).2
  let E : FibrantCospanResolution p q :=
    { base := S
      left := L.Z
      right := R.Z
      f := L.p
      g := R.p
      k := 𝟙 S
      i := L.i
      j := R.i
      i_f := L.fac.trans (Category.comp_id _).symm
      j_g := R.fac.trans (Category.comp_id _).symm
      fibrant_base := inferInstance
      fibration_f := inferInstance
      fibration_g := inferInstance
      weakEquivalence_k := inferInstance
      weakEquivalence_i := inferInstance
      weakEquivalence_j := inferInstance }
  have hgap : E.comparison h.toCommSq = joyalPullbackGap h.toCommSq L.i R.i L.fac R.fac := by
    apply pullback.hom_ext
    · exact (E.comparison_fst _).trans (joyalPullbackGap_fst _ _ _ _ _).symm
    · exact (E.comparison_snd _).trans (joyalPullbackGap_snd _ _ _ _ _).symm
  refine (isHomotopyPullback_iff h.toCommSq E).2 ?_
  rw [hgap]
  apply kanWeakEquivalence_of_categoricalEquivalences
  exact (isJoyalHomotopyCartesian_iff_of_fibrantCospan h.toCommSq L.i R.i L.fac R.fac
    (categoricalFibrations_of_kanFibration L.p)
    categoricalEquivalences_of_kanWeakEquivalence categoricalEquivalences_of_kanWeakEquivalence).1 h

/-- At each vertex of the given diagram, the four literal mapping-space
maps form a Kan–Quillen homotopy pullback. Restricting the cone here means
precomposition with its vertex map. -/
theorem IsJoyalHomotopyCartesian.corepresentingLeftFibrationAtVertex
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q)
    (x : (Δ[0] : SSet.{u}) ⟶ P) {T : SSet.{u}} (c : T ⟶ P) (t : Δ[0] ⟶ T) :
    IsHomotopyPullback (CommSq.mk (congrArg Over.Hom.left
      (corepresentingLeftFibration_commSq (x := x) (c := t ≫ c) rfl rfl
        (by simp only [Category.assoc, h.w]) rfl rfl rfl
        (by simp only [Category.assoc, h.w]) rfl h.toCommSq).w)) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have kan {D : SSet.{u}} [D.Quasicategory] (a₀ b₀ : (Δ[0] : SSet.{u}) ⟶ D) :
      (HigherToposTheory.corepresentingLeftFibration a₀ b₀).left.KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection a₀)) b₀
  let : (HigherToposTheory.corepresentingLeftFibration (x ≫ a) ((t ≫ c) ≫ a)).left.KanComplex := kan _ _
  let : (HigherToposTheory.corepresentingLeftFibration (x ≫ b) ((t ≫ c) ≫ b)).left.KanComplex := kan _ _
  let : (HigherToposTheory.corepresentingLeftFibration ((x ≫ b) ≫ q) (((t ≫ c) ≫ b) ≫ q)).left.KanComplex :=
    kan _ _
  exact (h.corepresentingLeftFibration (x := x) (c := t ≫ c) rfl rfl
    (by simp only [Category.assoc, h.w]) rfl rfl rfl (by simp only [Category.assoc, h.w])
    rfl).isKanHomotopyPullback

variable {I : Type u} [SmallCategory I]
  {F G H L : I ⥤ SSet.{u}} {f : F ⟶ G} {g : F ⟶ H} {p₀ : G ⟶ L} {q₀ : H ⟶ L}

/-- Objectwise Kan–Quillen tests on the given legs give the projective
Kan–Quillen test on the same square of strict diagrams. -/
theorem isProjectiveKanQuillenHomotopyPullback_of_objectwise
    (sq : CommSq f g p₀ q₀)
    (h : ∀ i : I, IsHomotopyPullback (sq.map ((evaluation I SSet.{u}).obj i))) :
    IsProjectiveKanQuillenHomotopyPullback sq := by
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne p₀ q₀
  apply (isProjectiveKanQuillenHomotopyPullback_iff sq).2
  apply (isProjectiveKanHomotopyPullback_iff_gap sq D).2
  intro i
  let R : FibrantCospanResolution (p₀.app i) (q₀.app i) :=
    { base := D.base.obj i
      left := D.left.obj i
      right := D.right.obj i
      f := D.leftLeg.app i
      g := D.rightLeg.app i
      k := D.baseUnit.app i
      i := D.leftUnit.app i
      j := D.rightUnit.app i
      i_f := NatTrans.congr_app D.left_comm i
      j_g := NatTrans.congr_app D.right_comm i
      fibrant_base := D.kan_base i
      fibration_f := D.fibration_left i
      fibration_g := D.fibration_right i
      weakEquivalence_k := (weakEquivalence_iff _).2 (D.weak_base i)
      weakEquivalence_i := (weakEquivalence_iff _).2 (D.weak_left i)
      weakEquivalence_j := (weakEquivalence_iff _).2 (D.weak_right i) }
  let ev := (evaluation I SSet.{u}).obj i
  let e := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
  have eq : (D.gap sq).app i ≫ e.isoPullback.hom = R.comparison (sq.map ev) := by
    apply pullback.hom_ext
    · rw [Category.assoc, e.isoPullback_hom_fst]
      exact (NatTrans.congr_app (pullback.lift_fst _ _ _) i).trans
        (R.comparison_fst (sq.map ev)).symm
    · rw [Category.assoc, e.isoPullback_hom_snd]
      exact (NatTrans.congr_app (pullback.lift_snd _ _ _) i).trans
        (R.comparison_snd (sq.map ev)).symm
  have hw := (isHomotopyPullback_iff (sq.map ev) R).1 (h i)
  have hcomp : WeakEquivalence ((D.gap sq).app i ≫ e.isoPullback.hom) := eq ▸ hw
  have hgap : WeakEquivalence ((D.gap sq).app i) :=
    weakEquivalence_of_postcomp ((D.gap sq).app i) e.isoPullback.hom
  exact (weakEquivalence_iff _).1 hgap

end ProjectiveComparison

end OriginalComparisons

end HigherToposTheory
end

public noncomputable section

namespace HigherToposTheory

open CategoryTheory Limits MorphismProperty SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)
open scoped Simplicial SSet.modelCategoryQuillen
set_option autoImplicit false

universe u v
attribute [local instance] simplicialGeometricModelCategory

namespace CorepresentingStages

variable {J : Type u} [PartialOrder J]

variable {T : SSet.{u}} (r : nerve J ⟶ T)

variable [CategoryTheory.IsFiltered J]

/-- The projective test computes the geometric weak equivalence on the same
base-to-cone inclusion. -/
theorem isProjectiveKanHomotopyColimit_iff_baseInclusion (E : Over T) :
    IsProjectiveKanHomotopyColimit (strictCone r E) ↔
      simplicialGeometricWeakEquivalences (pullback.fst E.hom r) :=
  (isProjectiveKanHomotopyColimit_iff _).trans (withTerminalComparison_iff_baseInclusion r E)

section FiberComparison

variable {C D : SSet.{u}}

end FiberComparison

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}

/-- The strict common square is obtained by applying the stage construction
to the indicated original square of left fibrations. -/
abbrev corepresentingSquare (sq : CommSq a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) :=
  strictConeSquare (coneBase J)
    (corepresentingLeftFibration_commSq (x := x) (c := c) rfl rfl
      (by simp only [Category.assoc, sq.w]) rfl rfl rfl
      (by simp only [Category.assoc, sq.w]) rfl sq)

set_option maxHeartbeats 1000000 in
omit [CategoryTheory.IsFiltered J] in
/-- Each stage square is a Kan–Quillen homotopy pullback, by comparison
with the four original mapping spaces at the terminal vertex of that stage. -/
theorem corepresentingSquare_objectwise
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) (j : WithTerminal J) :
    IsHomotopyPullback ((corepresentingSquare h.toCommSq x c).map
      ((evaluation (WithTerminal J) SSet.{u}).obj j)) := by
  let U := (stages (coneBase J)).obj j
  let v₀ := stageVertex j
  let t := v₀ ≫ U.hom
  have hweak {C : SSet.{u}} [C.Quasicategory] (y : (Δ[0] : SSet.{u}) ⟶ C)
      (d : simplicialRightCone (nerve J) ⟶ C) :=
    fiberToStage_weak U v₀ (stageVertex_cofinal j) y d
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have kan {C : SSet.{u}} [C.Quasicategory] (y z : (Δ[0] : SSet.{u}) ⟶ C) :
      (corepresentingLeftFibration y z).left.KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection y)) z
  let : (corepresentingLeftFibration (x ≫ a) (t ≫ (c ≫ a))).left.KanComplex := kan _ _
  let : (corepresentingLeftFibration (x ≫ b) (t ≫ (c ≫ b))).left.KanComplex := kan _ _
  let : (corepresentingLeftFibration ((x ≫ b) ≫ q) (t ≫ ((c ≫ b) ≫ q))).left.KanComplex := kan _ _
  let H := h.corepresentingLeftFibration (x := x) (c := t ≫ c)
    (cA := t ≫ (c ≫ a)) (cB := t ≫ (c ≫ b)) (cS := t ≫ ((c ≫ b) ≫ q))
    rfl rfl (by simp only [Category.assoc, h.w]) rfl
    (Category.assoc _ _ _) (Category.assoc _ _ _)
    (by simp only [Category.assoc, h.w]) (Category.assoc _ _ _)
  exact isHomotopyPullback_of_weakComparison H.toCommSq _
    (fiberToStage_naturality U v₀ a (x := x) (c := c) rfl rfl)
    (fiberToStage_naturality U v₀ b (x := x) (c := c) rfl rfl)
    (fiberToStage_naturality U v₀ p (x := x ≫ a) (c := c ≫ a) (y := (x ≫ b) ≫ q)
      (d := (c ≫ b) ≫ q) (by simp only [Category.assoc, h.w]) (by simp only [Category.assoc, h.w]))
    (fiberToStage_naturality U v₀ q (x := x ≫ b) (c := c ≫ b) rfl rfl)
    (hweak x c) (hweak (x ≫ a) (c ≫ a)) (hweak (x ≫ b) (c ≫ b))
    (hweak ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)) H.isKanHomotopyPullback

omit [CategoryTheory.IsFiltered J] in
/-- The actual four stage diagrams have the projective homotopy pullback
property on their original legs. -/
theorem corepresentingSquare_projective
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) :
    IsProjectiveKanQuillenHomotopyPullback (corepresentingSquare h.toCommSq x c) :=
  isProjectiveKanQuillenHomotopyPullback_of_objectwise _
    (corepresentingSquare_objectwise h x c)

section StrictKan

open LeanFormalizations.Quasicategories
  (filteredColimitKanReplacement filteredColimitKanReplacementUnit
   kanComplex_filteredColimitKanReplacement anodyneExtensions_filteredColimitKanReplacementUnit)

omit [CategoryTheory.IsFiltered J] in
/-- Applying the functorial Kan replacement to the common strict square
gives a single projective homotopy pullback square of Kan-valued diagrams. -/
theorem corepresentingKanSquare_projective
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P) :
    IsProjectiveKanQuillenHomotopyPullback ((corepresentingSquare h.toCommSq x c).map
      ((Functor.whiskeringRight (WithTerminal J) SSet.{u} SSet.{u}).obj filteredColimitKanReplacement)) := by
  apply isProjectiveKanQuillenHomotopyPullback_of_objectwise
  intro j
  exact isHomotopyPullback_of_weakComparison _ _
    (filteredColimitKanReplacementUnit.naturality _)
    (filteredColimitKanReplacementUnit.naturality _)
    (filteredColimitKanReplacementUnit.naturality _)
    (filteredColimitKanReplacementUnit.naturality _)
    (kanUnit_weak _) (kanUnit_weak _) (kanUnit_weak _) (kanUnit_weak _)
    (corepresentingSquare_objectwise h x c j)

end StrictKan

/-- The filtered comparison for the original square of left fibrations over a
right cone on a filtered poset. -/
theorem geometric_of_poset
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (c : simplicialRightCone (nerve J) ⟶ P)
    (hA : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (c ≫ a)).left)
    (hB : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (c ≫ b)).left)
    (hS : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let r := coneBase J
  apply (strictKanComparison_iff r (corepresentingLeftFibration x c)).1
  exact (isProjectiveKanHomotopyColimit_iff _).1 <|
    isProjectiveKanHomotopyColimit_of_homotopyPullback _
      (corepresentingKanSquare_projective h x c)
      ((isProjectiveKanHomotopyColimit_iff _).2 ((strictKanComparison_iff r _).2 hA))
      ((isProjectiveKanHomotopyColimit_iff _).2 ((strictKanComparison_iff r _).2 hB))
      ((isProjectiveKanHomotopyColimit_iff _).2 ((strictKanComparison_iff r _).2 hS))

end CorepresentingStages
section Compactness

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
variable {κ : Cardinal.{v}}

/-- The geometric colimit comparison for each of the four left fibrations
uses the original `κ`-filtered cone and the original postcomposition maps. -/
theorem IsJoyalHomotopyCartesian.corepresentingConeComparison_geometric
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u}) ⟶ P)
    {K : SSet.{u}} (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ P)
    (hA : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (c ≫ a)).left)
    (hB : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (c ≫ b)).left)
    (hS : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hK
  let r := simplicialRightConeFunctor.map i
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  apply CorepresentingStages.geometric_of_poset h
  · exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ a) d).left) (Category.assoc r c a)).mpr
        ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hA)
  · exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ b) d).left) (Category.assoc r c b)).mpr
        ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hB)
  · have e : ((r ≫ c) ≫ b) ≫ q = r ≫ ((c ≫ b) ≫ q) := by simp only [Category.assoc]
    exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) d).left) e).mpr
        ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hS)

/-- The geometric criterion for a `κ`-compact object. The colimit comparison
is tested on the total spaces of the actual point undercategory over each
`κ`-filtered colimit cone. -/
@[expose] def IsKappaCompact {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}}, IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
      simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left

/-- Clause (2) of HTT Lemma 5.4.5.7 in the geometric compactness criterion.
The compactness assumptions are applied to the three original colimit
cones before cofinal reindexing. -/
theorem IsJoyalHomotopyPullback.isKappaCompact [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) (x : (Δ[0] : SSet.{u}) ⟶ P)
    (hA : IsKappaCompact (x ≫ a) κ) (hB : IsKappaCompact (x ≫ b) κ)
    (hS : IsKappaCompact ((x ≫ b) ≫ q) κ) : IsKappaCompact x κ := by
  let : A.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : S.Quasicategory := hp.codomain
  intro K hK c hc
  obtain ⟨ha, hb⟩ := h.kappaContinuous_projections sq hp hq
  have hcA := ha.preserves_colimit hK c hc
  have hcB := hb.preserves_colimit hK c hc
  have hs := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  exact hs.corepresentingConeComparison_geometric x hK c
      (hA hK _ hcA) (hB hK _ hcB) (hS hK _ (hq.preserves_colimit hK _ hcB))

/-- When space-valued classifiers of the four actual mapping diagrams are
given, the geometric argument proves the colimit statement for those
classifiers on the same original cone. -/
theorem IsJoyalHomotopyCartesian.isColimitDiagram_corepresentingClassifiers
    {P A B S : SSet.{u + 1}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) (x : (Δ[0] : SSet.{u + 1}) ⟶ P)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ P)
    (dP dA dB dS : simplicialRightCone K ⟶ spaces.{u})
    (eP : LeftFibrationCovariantZigzag (HigherToposTheory.corepresentingLeftFibration x c)
      (Over.mk (pullback.snd pointedSpacesProjection dP)))
    (eA : LeftFibrationCovariantZigzag (HigherToposTheory.corepresentingLeftFibration (x ≫ a) (c ≫ a))
      (Over.mk (pullback.snd pointedSpacesProjection dA)))
    (eB : LeftFibrationCovariantZigzag (HigherToposTheory.corepresentingLeftFibration (x ≫ b) (c ≫ b))
      (Over.mk (pullback.snd pointedSpacesProjection dB)))
    (eS : LeftFibrationCovariantZigzag
      (HigherToposTheory.corepresentingLeftFibration ((x ≫ b) ≫ q) ((c ≫ b) ≫ q))
      (Over.mk (pullback.snd pointedSpacesProjection dS)))
    (hA : IsColimitDiagram dA) (hB : IsColimitDiagram dB) (hS : IsColimitDiagram dS) :
    IsColimitDiagram dP :=
  (isColimitDiagram_iff_geometric_corepresentingConeComparison x c dP eP).2
    (h.corepresentingConeComparison_geometric x hK c
      ((isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ dA eA).1 hA)
      ((isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ dB eB).1 hB)
      ((isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ dS eS).1 hS))

end Compactness

section SpaceValuedCompactness

universe shape

open LeanFormalizations.Quasicategories (uliftStdIso uliftJoinStdIso uliftJoinStdIso_inl
  uliftJoinExtensionsIso uliftJoinIso uliftJoinIso_inr joinExtensionsProjection quasicategory_ulift_iff)
open scoped CategoryTheory.Prod

private abbrev spaceUniverseLift := SSet.uliftFunctor.{u + 1, u}

-- The projection calculation generalizes the corresponding comparison for
-- spacesValueUniverseLift to a lift from any simplicial universe.
set_option backward.isDefEq.respectTransparency false in
private theorem liftedJoinProjection {J C : SSet.{u}} (p : J ⟶ C) :
    (uliftJoinExtensionsIso.{u, u + 1} p).hom ≫ joinExtensionsProjection (spaceUniverseLift.map p) =
      spaceUniverseLift.map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u, u + 1} J d.unop
  let T := SSet.stdSimplex.{u}.obj d.unop
  let δ := uliftStdIso.{u, u + 1} d.unop
  have h : spaceUniverseLift.map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) ≫ e.hom =
      δ.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInr
        (spaceUniverseLift.obj J) (SSet.stdSimplex.obj d.unop) := by
    change spaceUniverseLift.map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) ≫
      ((uliftJoinIso.{u, u + 1} J T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u, u + 1} J T)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _) δ.hom)
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    e.inv ≫ spaceUniverseLift.map s.down.right) = _
  have h' : LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ e.inv =
      δ.inv ≫ spaceUniverseLift.map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h', Category.assoc, ← spaceUniverseLift.map_comp]
  rfl

/-- The original point, viewed in the larger simplicial universe. -/
abbrev liftCorepresentingPoint {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C :=
  (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map x

private def liftedPointSliceIso {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    spaceUniverseLift.obj (simplicialUndercategory x) ≅ simplicialUndercategory (liftCorepresentingPoint x) :=
  spaceUniverseLift.mapIso (simplicialUndercategoryIsoShared x) ≪≫ uliftJoinExtensionsIso x ≪≫
    (simplicialUndercategoryIsoShared (spaceUniverseLift.map x)).symm ≪≫
    simplicialUndercategoryIsoOfIso (uliftStdIso.{u, u + 1} ⦋0⦌).symm (spaceUniverseLift.map x)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointSliceIso_projection {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (liftedPointSliceIso x).hom ≫ simplicialUndercategoryProjection (liftCorepresentingPoint x) =
      spaceUniverseLift.map (simplicialUndercategoryProjection x) := by
  have h := simplicialUndercategoryIsoShared_projection (spaceUniverseLift.map x)
  rw [← Iso.eq_inv_comp] at h
  have hr : (simplicialUndercategoryIsoOfIso (uliftStdIso.{u, u + 1} ⦋0⦌).symm (spaceUniverseLift.map x)).hom ≫
        simplicialUndercategoryProjection (liftCorepresentingPoint x) =
      simplicialUndercategoryProjection (spaceUniverseLift.map x) :=
    simplicialUndercategoryIsoOfIso_projection _ _
  simp only [liftedPointSliceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hr, ← h, liftedJoinProjection]
  change spaceUniverseLift.map (simplicialUndercategoryIsoShared x).hom ≫ spaceUniverseLift.map (joinExtensionsProjection x) = _
  rw [← spaceUniverseLift.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedCorepresentingSquare {C T : SSet.{u}} {V : SSet.{u + 1}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) (e : spaceUniverseLift.obj T ≅ V) :
    IsPullback (spaceUniverseLift.map (pullback.fst (simplicialUndercategoryProjection x) c) ≫
        (liftedPointSliceIso x).hom)
      (spaceUniverseLift.map (corepresentingLeftFibration x c).hom ≫ e.hom)
      (simplicialUndercategoryProjection (liftCorepresentingPoint x)) (e.inv ≫ spaceUniverseLift.map c) := by
  let : PreservesLimitsOfShape WalkingCospan spaceUniverseLift.{u} := by
    unfold spaceUniverseLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let t := (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).map spaceUniverseLift.{u}
  exact (t.of_iso (Iso.refl _) (liftedPointSliceIso x) e (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm
    ((Category.comp_id _).trans (liftedPointSliceIso_projection x).symm)
    ((Category.comp_id _).trans (e.hom_inv_id_assoc _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem liftedConeBase_geometric_iff {K C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (liftCorepresentingPoint x) (liftCorepresentingCone c)).left ↔
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : PreservesLimitsOfShape WalkingCospan spaceUniverseLift.{u} := by
    unfold spaceUniverseLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let e := uliftJoinStdIso.{u, u + 1} K ⦋0⦌
  let i := simplicialRightConeDiagram.app K
  let i' := simplicialRightConeDiagram.app (spaceUniverseLift.obj K)
  let E := corepresentingLeftFibration x c
  let E' := corepresentingLeftFibration (liftCorepresentingPoint x) (liftCorepresentingCone c)
  let t := liftedCorepresentingSquare x c e
  let j := t.isoPullback
  have hj : j.hom ≫ E'.hom = spaceUniverseLift.map E.hom ≫ e.hom := t.isoPullback_hom_snd
  have hi : spaceUniverseLift.map i ≫ e.hom = i' := uliftJoinStdIso_inl K ⦋0⦌
  let s := (IsPullback.of_hasPullback E.hom i).map spaceUniverseLift.{u}
  let s' := s.of_iso (Iso.refl _) j (Iso.refl _) e
    (Category.id_comp _).symm (Category.id_comp _).symm hj.symm
    (hi.trans (Category.id_comp _).symm)
  have eq : s'.isoPullback.hom ≫ pullback.fst E'.hom i' =
      spaceUniverseLift.map (pullback.fst E.hom i) ≫ j.hom := s'.isoPullback_hom_fst
  change simplicialGeometricWeakEquivalences (pullback.fst E'.hom i') ↔
    simplicialGeometricWeakEquivalences (pullback.fst E.hom i)
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso s'.isoPullback.hom,
    eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

private def restrictedCorepresentingIso {C T U : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : T ⟶ C) (i : U ⟶ T) :
    corepresentingLeftFibration x (i ≫ c) ≅
      (Over.pullback i).obj (corepresentingLeftFibration x c) :=
  (Over.pullbackComp i c).app (Over.mk (simplicialUndercategoryProjection x))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the actual Yoneda functor classifies the original point slice on every
diagram of the lifted ambient quasicategory. -/
theorem corepresentingSpaces_classifies {C : SSet.{u}} [C.Quasicategory] {T : SSet.{u + 1}}
    [T.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    LeftFibrationCovariantZigzag (corepresentingLeftFibration (liftCorepresentingPoint x) c)
      (Over.mk (pullback.snd pointedSpacesProjection (c ≫ corepresentingSpaces x))) := by
  let v := SSet.yonedaEquiv x
  let f := realizationSingularCovariantPresentation C
  let y := SSet.const (f.app (Opposite.op ⦋0⦌) (ULift.up v)) (X := Δ[0])
  have hx : liftCorepresentingPoint x ≫ f = y := by
    have hv : SSet.yonedaEquiv (liftCorepresentingPoint x) = ULift.up v := by
      have ex : SSet.const v = x := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const v)
      change SSet.yonedaEquiv (liftCorepresentingPoint x) = ULift.up (SSet.yonedaEquiv x)
      rw [← ex, SSet.yonedaEquiv_const]
      have h : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ spaceUniverseLift.map (SSet.const v) = SSet.const (ULift.up v) := by
        apply SSet.yonedaEquiv.injective
        rfl
      rw [liftCorepresentingPoint, h, SSet.yonedaEquiv_const]
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const])
  let : (spaceUniverseLift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let B := realizationSingularCategory C.op
  let hKan (a b : coherentYonedaLift B) : (a ⟶[SSet.{u + 1}] b).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C.op) a.down b.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let m := corepresentingLeftFibrationMap f (c := c) hx rfl
  have hM := categoricalEquivalences_corepresentingLeftFibrationMap
    (realizationSingularCovariantPresentation_isCategoricalEquivalence C).categoricalEquivalences hx
    (rfl : c ≫ f = c ≫ f)
  have hl {D : SSet.{u + 1}} [D.Quasicategory] (z : Δ[0] ⟶ D) (d : T ⟶ D) :
      LeanFormalizations.Quasicategories.leftFibrations (corepresentingLeftFibration z d).hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration z d)
  let e := restrictedCorepresentingIso y f c ≪≫
    (Over.pullback c).mapIso (realizationSingularCovariantYonedaPullbackIso v) ≪≫
    ((Over.pullbackComp c (realizationSingularCovariantYoneda v)).app
      (Over.mk pointedSpacesProjection)).symm
  have he : (Over.mk (pullback.snd pointedSpacesProjection (c ≫ realizationSingularCovariantYoneda v)))
      = (Over.mk (pullback.snd pointedSpacesProjection (c ≫ corepresentingSpaces x))) := by
    rw [corepresentingSpaces, printedCovariantYonedaRestriction_eq]
  rw [← he]
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨hl _ _, hl _ _, m,
      covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hM⟩)
    (LeftFibrationCovariantZigzag.of_iso e (hl _ _))

/-- The actual comparison for any space-valued classifier of the lifted point slice. -/
theorem isColimitDiagram_iff_geometric_liftedCorepresentingCone {K C : SSet.{u}}
    [C.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C)
    (d : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u})
    (hd : LeftFibrationCovariantZigzag
      (corepresentingLeftFibration (liftCorepresentingPoint x) (liftCorepresentingCone c))
      (Over.mk (pullback.snd pointedSpacesProjection d))) :
    IsColimitDiagram d ↔ simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : (spaceUniverseLift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : FunctorToTypes.Small.{u} (spaceUniverseLift.obj K) := fun _ ↦
    inferInstanceAs (Small.{u} (ULift.{u + 1} _))
  exact (isColimitDiagram_iff_geometric_corepresentingConeComparison _ _ d hd).trans
    (liftedConeBase_geometric_iff x c)

/-- Existence of `κ`-filtered colimits with indexing shapes small in universe `shape`. -/
@[expose] def CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits
    (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ f : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c

/-- Given a quasicategory and a regular cardinal, the cone-existence predicate
supplies exactly the colimit field of the size-bounded structure. -/
theorem CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HigherToposTheory.HasSmallKappaFilteredColimits.{u, v, shape} C κ ↔
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C κ :=
  ⟨fun h ↦ h.exists_colimit, fun h ↦ ⟨inferInstance, hκ, h⟩⟩

/-- Preservation of the original small `κ`-filtered colimit cones. -/
@[expose] def PreservesSmallKappaFilteredColimits {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ f)

/-- The space-valued compactness of HTT 5.3.4.5, tested on small `κ`-filtered
colimit cones and using large spaces in the universe of the ambient category. -/
@[expose] def IsSmallKappaCompact {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{shape} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
      IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x)

/-- In the ambient shape universe, the geometric Book criterion is
equivalent to preservation by the actual space-valued corepresentable. -/
theorem isSmallKappaCompact_iff_isKappaCompact {C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (κ : Cardinal.{v}) :
    IsSmallKappaCompact.{u, v, u} x κ ↔ IsKappaCompact x κ := by
  constructor
  · intro h K hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff x c).1 (h hK c hc)
  · intro h K _ hK c hc
    let : K.Quasicategory := hK.1
    exact (isColimitDiagram_corepresentingSpaces_iff x c).2 (h hK c hc)

/-- The space-valued test agrees with the Book's native compactness
`IsKappaCompactObject` once small `κ`-filtered colimits exist. -/
theorem isSmallKappaCompact_iff_isKappaCompactObject {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HigherToposTheory.HasSmallKappaFilteredColimits.{u, v, shape} C κ)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsSmallKappaCompact.{u, v, shape} x κ ↔
      IsKappaCompactObject.{u, v, shape} κ (SSet.yonedaEquiv x) :=
  (isKappaCompactObject_iff_corepresentingSpaces hC x).symm

/-- HTT Lemma 5.4.5.7. In the original Joyal homotopy Cartesian square, the
apex admits small `κ`-filtered colimits. An object of the apex is `κ`-compact
if its two projections and their common image are `κ`-compact. Here `shape`
bounds the indexing shapes and `u` bounds the ambient categories and the
values of the corepresentable functors. The regular cardinal is independent
of both bounds. Each `κ`-filtered shape includes its regularity witness. -/
theorem IsJoyalHomotopyCartesian.smallKappaFilteredColimits_and_compactObjects
    {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    {κ : Cardinal.{v}} (h : IsJoyalHomotopyCartesian a b p q)
    (_hκ : κ.IsRegular)
    (hA : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} A κ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u, v, shape} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u, v, shape} q κ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} P κ ∧
      ∀ x : (Δ[0] : SSet.{u}) ⟶ P,
        IsSmallKappaCompact.{u, v, shape} (x ≫ a) κ →
        IsSmallKappaCompact.{u, v, shape} (x ≫ b) κ →
        IsSmallKappaCompact.{u, v, shape} ((x ≫ b) ≫ q) κ →
        IsSmallKappaCompact.{u, v, shape} x κ := by
  have colimits {K : SSet.{u}} [FunctorToTypes.Small.{shape} K] (hK : IsKappaFiltered K κ)
      (f : K ⟶ P) := h.colimitDiagrams (hA hK) (hB hK) (hp hK) (hq hK) f
  refine ⟨fun hK f ↦ (colimits hK f).2, ?_⟩
  intro x hxA hxB hxS K _ hK c hc
  let : K.Quasicategory := hK.1
  obtain ⟨hcA, hcB⟩ := ((colimits hK (simplicialRightConeDiagram.app K ≫ c)).1 c rfl).1 hc
  have hcS := hq hK (c ≫ b) hcB
  apply (isColimitDiagram_corepresentingSpaces_iff x c).2
  exact h.corepresentingConeComparison_geometric x hK c
    ((isColimitDiagram_corepresentingSpaces_iff _ _).1 (hxA hK _ hcA))
    ((isColimitDiagram_corepresentingSpaces_iff _ _).1 (hxB hK _ hcB))
    ((isColimitDiagram_corepresentingSpaces_iff _ _).1 (hxS hK _ hcS))

end SpaceValuedCompactness

end HigherToposTheory
