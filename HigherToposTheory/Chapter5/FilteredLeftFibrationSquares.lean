module

public import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
import all LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

open CorepresentingStages CompactDiagramComparison

attribute [local instance] simplicialGeometricModelCategory

variable {T : SSet.{u}}

private theorem fibration_of_categoricalFibrations_of_kan {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] {p : X ⟶ Y} (hp : categoricalFibrations p) :
    Fibration p := by
  let := equivalenceCore_inclusion_isIso_of_kanComplex X
  let := equivalenceCore_inclusion_isIso_of_kanComplex Y
  let : Fibration (equivalenceCoreMap p) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p
      (categoricalFibrations_le_quasicategoryIsofibrations _ hp)
  have h : equivalenceCoreMap p ≫ (equivalenceCore Y).ι = (equivalenceCore X).ι ≫ p :=
    equivalenceCoreMap_ι _
  have h' : Fibration ((equivalenceCore X).ι ≫ p) := by
    rw [← h]
    infer_instance
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp.cancel_left_of_respectsIso (equivalenceCore X).ι p).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1 h'))

private abbrev strictFamilyFiber (E : Over T) (t : (Δ[0] : SSet.{u}) ⟶ T) :=
  ((Over.pullback t).obj E).left

private def strictFamilyFiberToStage (E U : Over T) (v : (Δ[0] : SSet.{u}) ⟶ U.left) :
    strictFamilyFiber E (v ≫ U.hom) ⟶ stageTotal U E :=
  pullback.lift (pullback.snd E.hom (v ≫ U.hom) ≫ v)
    (pullback.fst E.hom (v ≫ U.hom))
    ((Category.assoc _ _ _).trans (pullback.condition (f := E.hom) (g := v ≫ U.hom)).symm)

private theorem strictFamilyFiberToStage_weak (E U : Over T) (v : (Δ[0] : SSet.{u}) ⟶ U.left)
    (hE : leftFibrations E.hom) (hv : IsCofinal v) :
    simplicialGeometricWeakEquivalences (strictFamilyFiberToStage E U v) := by
  let V := Over.mk (v ≫ U.hom)
  let i : V ⟶ U := Over.homMk v rfl
  let e := pullbackSymmetry E.hom V.hom
  let m := ((Over.pullback E.hom).map i).left
  have hproj := leftFibrations.pullback_fst U.hom E.hom hE
  have hm := hv.of_isPullback_isSmooth (isPullback_overPullbackMap E.hom i).flip
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj))
  have he : strictFamilyFiberToStage E U v = e.hom ≫ m := by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst U.hom E.hom = _
      have h := baseMap_fst E i
      exact (pullback.lift_fst _ _ _).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (e.hom ≫ ·) h).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ v) (pullback.lift_fst _ _ _))))).symm
    · change pullback.lift _ _ _ ≫ pullback.snd U.hom E.hom = _
      exact (pullback.lift_snd _ _ _).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (e.hom ≫ ·) (baseMap_snd E i)).trans
            (pullback.lift_snd _ _ _))).symm
  rw [he]
  exact simplicialGeometricWeakEquivalences_of_isCofinal ((isCofinal_of_isIso _).comp hm)

private theorem strictFamilyFiberToStage_naturality {E E' U : Over T} (m : E ⟶ E')
    (v : (Δ[0] : SSet.{u}) ⟶ U.left) :
    ((Over.pullback (v ≫ U.hom)).map m).left ≫ strictFamilyFiberToStage E' U v =
      strictFamilyFiberToStage E U v ≫ stageMap U m := by
  let t := v ≫ U.hom
  have h₀ : ((Over.pullback t).map m).left ≫ pullback.fst E'.hom t =
      pullback.fst E.hom t ≫ m.left := pullback.lift_fst _ _ _
  have h₁ : ((Over.pullback t).map m).left ≫ pullback.snd E'.hom t =
      pullback.snd E.hom t := Over.w _
  let a := ((Over.pullback t).map m).left
  let b := strictFamilyFiberToStage E U v
  let b' := strictFamilyFiberToStage E' U v
  let c := stageMap U m
  have hb₀ : b ≫ pullback.fst U.hom E.hom = pullback.snd E.hom t ≫ v :=
    pullback.lift_fst _ _ _
  have hb₁ : b ≫ pullback.snd U.hom E.hom = pullback.fst E.hom t :=
    pullback.lift_snd _ _ _
  have hb₀' : b' ≫ pullback.fst U.hom E'.hom = pullback.snd E'.hom t ≫ v :=
    pullback.lift_fst _ _ _
  have hb₁' : b' ≫ pullback.snd U.hom E'.hom = pullback.fst E'.hom t :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change (a ≫ b') ≫ pullback.fst U.hom E'.hom = (b ≫ c) ≫ pullback.fst U.hom E'.hom
    rw [Category.assoc, hb₀', ← Category.assoc, h₁, Category.assoc b, stageMap_fst, hb₀]
  · change (a ≫ b') ≫ pullback.snd U.hom E'.hom = (b ≫ c) ≫ pullback.snd U.hom E'.hom
    rw [Category.assoc, hb₁', h₀, Category.assoc b, stageMap_snd, ← Category.assoc, hb₁]

variable {J : Type u} [PartialOrder J]

/-- A strict pullback square of left fibrations over a right cone has a
homotopy-pullback square on the original principal-ideal stages. Only one
leg of the square is required to be a categorical fibration. -/
theorem strictConeSquare_objectwise_of_leftFibrations
    {E₀ E₁ E₂ E₃ : Over (simplicialRightCone (nerve J))}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : IsPullback a b p q) (h₀ : leftFibrations E₀.hom) (h₁ : leftFibrations E₁.hom)
    (h₂ : leftFibrations E₂.hom) (h₃ : leftFibrations E₃.hom) (hp : categoricalFibrations p.left)
    (j : WithTerminal J) :
    IsHomotopyPullback ((strictConeSquare (coneBase J) sq.toCommSq).map
      ((evaluation (WithTerminal J) SSet.{u}).obj j)) := by
  let U := (stages (coneBase J)).obj j
  let v := stageVertex j
  let t := v ≫ U.hom
  let P := Over.pullback t
  let F := P ⋙ Over.forget Δ[0]
  let s := F.map_isPullback sq
  have hKan (E : Over (simplicialRightCone (nerve J))) (hE : leftFibrations E.hom) :
      (strictFamilyFiber E t).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact kanComplex_pullback_of_leftFibrations _ hE t
  let : (F.obj E₁).KanComplex := hKan E₁ h₁
  let : (F.obj E₂).KanComplex := hKan E₂ h₂
  let : (F.obj E₃).KanComplex := hKan E₃ h₃
  let : Fibration (F.map p) := fibration_of_categoricalFibrations_of_kan
    (categoricalFibrations.of_isPullback (isPullback_overPullbackMap t p).flip hp)
  have hs : IsHomotopyPullback s.toCommSq :=
    isHomotopyPullback_of_isPullback s (Or.inl ⟨inferInstance, inferInstance⟩)
  exact isHomotopyPullback_of_weakComparison s.toCommSq _
    (strictFamilyFiberToStage_naturality a v) (strictFamilyFiberToStage_naturality b v)
    (strictFamilyFiberToStage_naturality p v) (strictFamilyFiberToStage_naturality q v)
    (strictFamilyFiberToStage_weak E₀ U v h₀ (stageVertex_cofinal j))
    (strictFamilyFiberToStage_weak E₁ U v h₁ (stageVertex_cofinal j))
    (strictFamilyFiberToStage_weak E₂ U v h₂ (stageVertex_cofinal j))
    (strictFamilyFiberToStage_weak E₃ U v h₃ (stageVertex_cofinal j)) hs

/-- The inclusion of the total space over the original filtered diagram into
the total space over its original cone. -/
abbrev filteredFamilyComparison {T : SSet.{u}} (r : nerve J ⟶ T) (E : Over T) :=
  pullback.fst E.hom r

/-- The original filtered inclusion is invariant under an over-base
categorical equivalence of left fibrations. -/
theorem filteredFamilyComparison_iff_of_categoricalEquivalence
    [CategoryTheory.IsFiltered J] [(simplicialRightCone (nerve J)).Quasicategory]
    {E E' : Over (simplicialRightCone (nerve J))} (m : E ⟶ E')
    (hE : leftFibrations E.hom) (hE' : leftFibrations E'.hom)
    (hm : categoricalEquivalences m.left) :
    simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E) ↔
      simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E') := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let r := coneBase J
  have hs (j : WithTerminal J) : W ((strictConeMap r m).app j) := by
    let U := (stages r).obj j
    let v := stageVertex j
    let t := v ≫ U.hom
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have ht : W ((Over.pullback t).map m).left := by
      have hEq : ((Over.pullback t).map m).left = kanPullbackMapOver m.left (Over.w m) t := by
        apply pullback.hom_ext
        · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
        · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
      rw [hEq]
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_pullbackMap_of_leftFibrations hE hE' m.left (Over.w m) t hm)
    have h := strictFamilyFiberToStage_naturality m v
    have h₁ : W (((Over.pullback t).map m).left ≫ strictFamilyFiberToStage E' U v) :=
      W.comp_mem _ _ ht (strictFamilyFiberToStage_weak E' U v hE' (stageVertex_cofinal j))
    have h₂ : W (strictFamilyFiberToStage E U v ≫ stageMap U m) := h ▸ h₁
    exact (W.precomp_iff _ _ (strictFamilyFiberToStage_weak E U v hE (stageVertex_cofinal j))).1 h₂
  rw [← withTerminalComparison_iff_baseInclusion r E,
    ← withTerminalComparison_iff_baseInclusion r E']
  exact withTerminalComparison_weakEquivalence_iff (strictConeMap r m) hs

/-- The original filtered comparison is closed under a strict pullback
square of left fibrations along a categorical fibration. -/
theorem filteredFamilyComparison_of_leftFibrationPullback [CategoryTheory.IsFiltered J]
    {E₀ E₁ E₂ E₃ : Over (simplicialRightCone (nerve J))}
    {a : E₀ ⟶ E₁} {b : E₀ ⟶ E₂} {p : E₁ ⟶ E₃} {q : E₂ ⟶ E₃}
    (sq : IsPullback a b p q) (h₀ : leftFibrations E₀.hom) (h₁ : leftFibrations E₁.hom)
    (h₂ : leftFibrations E₂.hom) (h₃ : leftFibrations E₃.hom) (hp : categoricalFibrations p.left)
    (hc₁ : simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E₁))
    (hc₂ : simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E₂))
    (hc₃ : simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E₃)) :
    simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E₀) := by
  let r := coneBase J
  let s := strictConeSquare r sq.toCommSq
  apply (withTerminalComparison_iff_baseInclusion r E₀).1
  exact withTerminalComparison_weakEquivalence_of_homotopyPullback s
    (strictConeSquare_objectwise_of_leftFibrations sq h₀ h₁ h₂ h₃ hp)
    ((withTerminalComparison_iff_baseInclusion r E₁).2 hc₁)
    ((withTerminalComparison_iff_baseInclusion r E₂).2 hc₂)
    ((withTerminalComparison_iff_baseInclusion r E₃).2 hc₃)

/-- A strict pullback of quasicategories along a categorical fibration
preserves the original geometric cone comparison at a specified point. -/
theorem geometric_corepresenting_of_isPullback
    {P A B S : SSet.{u}} [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (sq : IsPullback a b p q) (hp : categoricalFibrations p)
    {K : SSet.{u}} {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ)
    (x : (Δ[0] : SSet.{u}) ⟶ P) (c : simplicialRightCone K ⟶ P)
    (hA : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (c ≫ a)).left)
    (hB : simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (c ≫ b)).left)
    (hS : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((c ≫ b) ≫ q)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hK
  let r := simplicialRightConeFunctor.map i
  let d := r ≫ c
  let : (simplicialRightCone (nerve J)).Quasicategory :=
    quasicategory_simplicialJoin (nerve J) (Δ[0] : SSet.{u})
  have hx : (x ≫ a) ≫ p = (x ≫ b) ≫ q := by rw [Category.assoc, Category.assoc, sq.w]
  have hd : (d ≫ a) ≫ p = (d ≫ b) ≫ q := by simp only [Category.assoc, sq.w]
  let s := corepresentingLeftFibration_isPullback (x := x) (c := d)
    rfl rfl hx rfl rfl rfl hd rfl sq
  have H : IsPullback (corepresentingLeftFibrationMap a (x := x) (c := d) rfl rfl)
      (corepresentingLeftFibrationMap b rfl rfl)
      (corepresentingLeftFibrationMap p hx hd) (corepresentingLeftFibrationMap q rfl rfl) := by
    apply IsPullback.of_map_of_faithful (Over.forget (simplicialRightCone (nerve J)))
    exact s
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  apply filteredFamilyComparison_of_leftFibrationPullback H
  · exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration x d)
  · exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration (x ≫ a) (d ≫ a))
  · exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration (x ≫ b) (d ≫ b))
  · exact (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_corepresentingLeftFibration ((x ≫ b) ≫ q) ((d ≫ b) ≫ q))
  · exact categoricalFibrations_corepresentingLeftFibrationMap hp hx hd
  · change simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ a) (d ≫ a)).left
    rw [show d ≫ a = r ≫ (c ≫ a) from Category.assoc _ _ _]
    exact (geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hA
  · change simplicialGeometricWeakEquivalences (corepresentingConeComparison (x ≫ b) (d ≫ b)).left
    rw [show d ≫ b = r ≫ (c ≫ b) from Category.assoc _ _ _]
    exact (geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hB
  · change simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((x ≫ b) ≫ q) ((d ≫ b) ≫ q)).left
    rw [show (d ≫ b) ≫ q = r ≫ ((c ≫ b) ≫ q) by simp only [d, Category.assoc]]
    exact (geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 hS

end

end HigherToposTheory
