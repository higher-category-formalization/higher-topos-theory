module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter1.PerfectIsomorphisms
public import HigherToposTheory.Chapter2.CovariantModelStructure

import HigherToposTheory.Chapter1.AccessibleGeometricEquivalences
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

import HigherToposTheory.Chapter3.MarkedAnodyne
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Covariant equivalences and perfectness

[HTT Proposition 2.1.4.7(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=87)
(April 2017, printed p. 69) uses preservation of filtered colimits by the actual
relative left cone. The cone preserves connected colimits, since the join with
a fixed point preserves them and each cocone on the constant base diagram
specifies a single map from the base.

For filtered-colimit stability of the equivalences, attach all left horns over
the fixed base to obtain a filtered-colimit-preserving left fibration replacement.
The printed covariant equivalences between left fibrations are detected by the
geometric weak equivalences on actual vertex fibers. Accessibility of the
resulting small family of tests supplies the small generating family required
for perfectness.
-/

public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.CategoryTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (leftFibrations leftHornInclusions leftAnodyneExtensions)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual pushout defining the relative left cone commutes with
connected colimits in the slice. -/
theorem preservesConnectedColimitsOfShape_simplicialRelativeLeftConeFunctor
    (S : SSet.{u}) (J : Type v) [Category.{w} J] [IsConnected J] [Small.{u} J] :
    PreservesColimitsOfShape J (simplicialRelativeLeftConeFunctor S) := by
  let R := simplicialRelativeLeftConeFunctor S
  let L := simplicialLeftConeFunctor.{u}
  let U := Over.forget S
  let : PreservesColimitsOfShape J L :=
    LeanFormalizations.Quasicategories.simplicialJoinLeft_preservesConnectedColimits J
      (Δ[0] : SSet.{u})
  constructor
  intro F
  constructor
  intro c hc
  let hcU := isColimitOfPreserves U hc
  let hcL := isColimitOfPreserves L hcU
  let hcS := isColimitConstCocone J S
  have legMap {A B : Over S} (f : A ⟶ B) :
      simplicialRelativeLeftConeLeg A.hom ≫ R.map f =
        L.map f.left ≫ simplicialRelativeLeftConeLeg B.hom :=
    simplicialRelativeLeftConeLeg_map f.left (Over.w f)
  have baseMap {A B : Over S} (f : A ⟶ B) :
      simplicialRelativeLeftConeBase A.hom ≫ R.map f = simplicialRelativeLeftConeBase B.hom :=
    simplicialRelativeLeftConeBase_map f.left (Over.w f)
  let joinCocone (s : Cocone (F ⋙ R)) : Cocone ((F ⋙ U) ⋙ L) :=
    { pt := s.pt
      ι :=
      { app j := simplicialRelativeLeftConeLeg (F.obj j).hom ≫ s.ι.app j
        naturality j k f := by
          change L.map (F.map f).left ≫ simplicialRelativeLeftConeLeg (F.obj k).hom ≫
            s.ι.app k = (simplicialRelativeLeftConeLeg (F.obj j).hom ≫ s.ι.app j) ≫ 𝟙 s.pt
          have h : R.map (F.map f) ≫ s.ι.app k = s.ι.app j := s.w f
          erw [Category.comp_id, ← Category.assoc, ← legMap, Category.assoc, h] } }
  let baseCocone (s : Cocone (F ⋙ R)) : Cocone ((Functor.const J).obj S) :=
    { pt := s.pt
      ι :=
      { app j := simplicialRelativeLeftConeBase (F.obj j).hom ≫ s.ι.app j
        naturality j k f := by
          change 𝟙 S ≫ (simplicialRelativeLeftConeBase (F.obj k).hom ≫ s.ι.app k) =
            (simplicialRelativeLeftConeBase (F.obj j).hom ≫ s.ι.app j) ≫ 𝟙 s.pt
          have h : R.map (F.map f) ≫ s.ι.app k = s.ι.app j := s.w f
          erw [Category.id_comp, Category.comp_id, ← baseMap (F.map f), Category.assoc, h] } }
  have joinFac (s : Cocone (F ⋙ R)) (j : J) :
      L.map (c.ι.app j).left ≫ hcL.desc (joinCocone s) =
        simplicialRelativeLeftConeLeg (F.obj j).hom ≫ s.ι.app j :=
    hcL.fac (joinCocone s) j
  have baseFac (s : Cocone (F ⋙ R)) (j : J) :
      hcS.desc (baseCocone s) = simplicialRelativeLeftConeBase (F.obj j).hom ≫ s.ι.app j := by
    have h := hcS.fac (baseCocone s) j
    change 𝟙 S ≫ hcS.desc (baseCocone s) = _ at h
    simpa only [Category.id_comp] using h
  have compatible (s : Cocone (F ⋙ R)) :
      simplicialJoinInr (Δ[0] : SSet.{u}) c.pt.left ≫ hcL.desc (joinCocone s) =
        c.pt.hom ≫ hcS.desc (baseCocone s) := by
    apply hcU.hom_ext
    intro j
    change (c.ι.app j).left ≫ _ = (c.ι.app j).left ≫ c.pt.hom ≫ _
    have hj : simplicialJoinInr Δ[0] (F.obj j).left ≫ L.map (c.ι.app j).left =
        (c.ι.app j).left ≫ simplicialJoinInr Δ[0] c.pt.left :=
      simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) (c.ι.app j).left
    have hw : (c.ι.app j).left ≫ c.pt.hom = (F.obj j).hom := Over.w (c.ι.app j)
    have hPush : simplicialJoinInr Δ[0] (F.obj j).left ≫
        simplicialRelativeLeftConeLeg (F.obj j).hom =
      (F.obj j).hom ≫ simplicialRelativeLeftConeBase (F.obj j).hom := pushout.condition
    have hb := congrArg ((F.obj j).hom ≫ ·) (baseFac s j)
    calc
      _ = simplicialJoinInr Δ[0] (F.obj j).left ≫
            (simplicialRelativeLeftConeLeg (F.obj j).hom ≫ s.ι.app j) := by
          exact ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hj.symm).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (joinFac s j)))))
      _ = (F.obj j).hom ≫
            (simplicialRelativeLeftConeBase (F.obj j).hom ≫ s.ι.app j) :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hPush).trans (Category.assoc _ _ _))
      _ = _ := hb.symm.trans ((congrArg (· ≫ _) hw.symm).trans (Category.assoc _ _ _))
  let desc (s : Cocone (F ⋙ R)) : simplicialRelativeLeftCone c.pt.hom ⟶ s.pt :=
    pushout.desc (hcL.desc (joinCocone s)) (hcS.desc (baseCocone s)) (compatible s)
  have legDesc (s : Cocone (F ⋙ R)) :
      simplicialRelativeLeftConeLeg c.pt.hom ≫ desc s = hcL.desc (joinCocone s) :=
    pushout.inl_desc _ _ _
  have baseDesc (s : Cocone (F ⋙ R)) :
      simplicialRelativeLeftConeBase c.pt.hom ≫ desc s = hcS.desc (baseCocone s) :=
    pushout.inr_desc _ _ _
  refine ⟨⟨desc, ?_, ?_⟩⟩
  · intro s j
    change R.map (c.ι.app j) ≫ desc s = s.ι.app j
    apply pushout.hom_ext
    · change simplicialRelativeLeftConeLeg (F.obj j).hom ≫ (R.map (c.ι.app j) ≫ desc s) =
        simplicialRelativeLeftConeLeg (F.obj j).hom ≫ s.ι.app j
      erw [← Category.assoc, legMap, Category.assoc, legDesc, joinFac]
    · change simplicialRelativeLeftConeBase (F.obj j).hom ≫ (R.map (c.ι.app j) ≫ desc s) =
        simplicialRelativeLeftConeBase (F.obj j).hom ≫ s.ι.app j
      erw [← Category.assoc, baseMap, baseDesc, baseFac s j]
  · intro s m hm
    change ∀ j, R.map (c.ι.app j) ≫ m = s.ι.app j at hm
    apply pushout.hom_ext
    · change simplicialRelativeLeftConeLeg c.pt.hom ≫ m =
        simplicialRelativeLeftConeLeg c.pt.hom ≫ desc s
      erw [legDesc]
      apply hcL.hom_ext
      intro j
      change L.map (c.ι.app j).left ≫ simplicialRelativeLeftConeLeg c.pt.hom ≫ m =
        L.map (c.ι.app j).left ≫ hcL.desc (joinCocone s)
      calc
        _ = simplicialRelativeLeftConeLeg (F.obj j).hom ≫ R.map (c.ι.app j) ≫ m :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ m) (legMap (c.ι.app j)).symm).trans (Category.assoc _ _ _))
        _ = _ := (congrArg (_ ≫ ·) (hm j)).trans (joinFac s j).symm
    · change simplicialRelativeLeftConeBase c.pt.hom ≫ m =
        simplicialRelativeLeftConeBase c.pt.hom ≫ desc s
      let j := Classical.arbitrary J
      calc
        _ = simplicialRelativeLeftConeBase (F.obj j).hom ≫ R.map (c.ι.app j) ≫ m :=
          (congrArg (· ≫ m) (baseMap (c.ι.app j)).symm).trans (Category.assoc _ _ _)
        _ = _ := (congrArg (_ ≫ ·) (hm j)).trans ((baseFac s j).symm.trans (baseDesc s).symm)

noncomputable section

private theorem isFinitelyPresentable_of_over_left {C : Type*} [Category.{u} C]
    [HasColimitsOfSize.{u, u} C] {S : C} (X : Over S)
    [IsFinitelyPresentable.{u} X.left] : IsFinitelyPresentable.{u} X := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let F := Over.forget S
  let : IsFinitelyPresentable.{u} (F.obj X) := inferInstanceAs (IsFinitelyPresentable.{u} X.left)
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ⟨?_, ?_⟩
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0
      (isColimitOfPreserves F hc) (F.map g)
    have hf' : f ≫ (c.ι.app j).left = g.left := hf
    have hw : f ≫ (D.obj j).hom = X.hom :=
      calc
        _ = f ≫ ((c.ι.app j).left ≫ c.pt.hom) :=
          congrArg (f ≫ ·) (Over.w (c.ι.app j)).symm
        _ = g.left ≫ c.pt.hom := by rw [← Category.assoc, hf']
        _ = _ := Over.w g
    exact ⟨j, Over.homMk f hw, Over.OverMorphism.ext hf'⟩
  · intro j f g h
    obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0
      (isColimitOfPreserves F hc) (F.map f) (F.map g)
      (congrArg CommaMorphism.left h)
    exact ⟨k, a, Over.OverMorphism.ext ha⟩

private abbrev LeftHornOverIndex (S : SSet.{u}) :=
  Σ n : ℕ, {i : Fin (n + 2) // i < Fin.last (n + 1)} × ((Δ[n + 1] : SSet.{u}) ⟶ S)

private abbrev leftHornOver {S : SSet.{u}} (j : LeftHornOverIndex S) :
    Over.mk ((Λ[j.1 + 1, j.2.1.val]).ι ≫ j.2.2) ⟶ Over.mk j.2.2 :=
  Over.homMk _ rfl

private instance (S : SSet.{u}) (j : LeftHornOverIndex S) :
    IsFinitelyPresentable.{u} (Over.mk ((Λ[j.1 + 1, j.2.1.val]).ι ≫ j.2.2)) := by
  let : IsFinitelyPresentable.{u} (Over.mk ((Λ[j.1 + 1, j.2.1.val]).ι ≫ j.2.2)).left :=
    inferInstanceAs (IsFinitelyPresentable.{u} (Λ[j.1 + 1, j.2.1.val] : SSet.{u}))
  exact isFinitelyPresentable_of_over_left _

private abbrev leftFibrationReplacement (S : SSet.{u}) : Over S ⥤ Over S :=
  terminalCellReplacement (leftHornOver (S := S))

private abbrev leftFibrationReplacementUnit (S : SSet.{u}) :
    𝟭 (Over S) ⟶ leftFibrationReplacement S :=
  terminalCellReplacementUnit (leftHornOver (S := S))

private theorem leftFibrations_leftFibrationReplacement {S : SSet.{u}} (P : Over S) :
    leftFibrations ((leftFibrationReplacement S).obj P).hom := by
  let V := (leftFibrationReplacement S).obj P
  intro _ _ i hi
  rcases hi with ⟨j, hj⟩
  apply hasLiftingProperty_left_of_forall_over _ (Over.homMk V.hom (Category.comp_id _) :
    V ⟶ Over.mk (𝟙 S))
  intro g
  have h : HasLiftingProperty (leftHornOver ⟨_, ⟨j, hj⟩, g⟩) (terminal.from V) :=
    hasLiftingProperty_terminalCellReplacement (leftHornOver (S := S)) P ⟨_, ⟨j, hj⟩, g⟩
  constructor
  intro top bottom _
  let sq : CommSq top (leftHornOver ⟨_, ⟨j, hj⟩, g⟩) (terminal.from V) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l, l.fac_left, Over.mkIdTerminal.hom_ext _ _⟩

private theorem leftAnodyneExtensions_leftFibrationReplacementUnit {S : SSet.{u}} (X : Over S) :
    leftAnodyneExtensions ((leftFibrationReplacementUnit S).app X).left := by
  let W := (leftFibrations.{u}).llp.inverseImage (Over.forget S)
  let : IsWeaklySaturated.{u} W :=
    isWeaklySaturated_inverseImage (Over.forgetAdjStar S) (leftFibrations.{u}).llp
  change W ((leftFibrationReplacementUnit S).app X)
  have h : ofHoms (leftHornOver (S := S)) ≤ W := by
    rintro _ _ _ ⟨j⟩
    exact le_llp_rlp leftHornInclusions _ ⟨j.2.1.val, j.2.1.property⟩
  have h' : (coproducts.{u} (ofHoms (leftHornOver (S := S)))).pushouts ≤ W :=
    pushouts_le_iff.2 (coproducts_le_iff.2 h)
  let : IsStableUnderTransfiniteComposition.{0} W :=
    IsStableUnderTransfiniteComposition.shrink₀ W
  exact W.transfiniteCompositionsOfShape_le ℕ _
    (transfiniteCompositionsOfShape_monotone ℕ h' _
      ⟨(terminalCellReplacementUnitCells (leftHornOver (S := S)) X).transfiniteCompositionOfShape
        (leftHornOver (S := S))⟩)

/-- The printed covariant equivalences are the inverse image of categorical
equivalences under the actual relative left cone functor. -/
theorem covariantHEquivalences_eq_inverseImage (S : SSet.{u}) :
    covariantHEquivalences S =
      SSet.categoricalEquivalences.inverseImage (simplicialRelativeLeftConeFunctor S) := by
  ext X Y f
  change covariantHEquivalences S f ↔
    SSet.categoricalEquivalences ((simplicialRelativeLeftConeFunctor S).map f)
  rw [covariantHEquivalences_iff, simplicialRelativeLeftConeFunctor_map]
  exact SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _

/-- The printed covariant equivalences of HTT Definition 2.1.4.5 (W) are exactly the
variant `covariantEquivalences` that tests the map of left cones with the shared
`SSet.categoricalEquivalences`. Both directions of HTT Proposition 2.2.5.8 are used. -/
theorem covariantHEquivalences_eq_covariantEquivalences (S : SSet.{u}) :
    covariantHEquivalences S = covariantEquivalences S := by
  ext X Y f
  rw [covariantHEquivalences_iff, covariantEquivalences_iff]
  exact SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _

/-- The printed covariant fibrations of HTT Definition 2.1.4.5 (F) are exactly the variant
`covariantFibrations` that lifts against the monomorphisms in `covariantEquivalences`. -/
theorem covariantHFibrations_eq_covariantFibrations (S : SSet.{u}) :
    covariantHFibrations S = covariantFibrations S := by
  ext X Y p
  rw [covariantHFibrations_iff, covariantFibrations_iff,
    covariantHEquivalences_eq_covariantEquivalences]

private theorem covariantHEquivalences_iff_leftFibrationReplacement {S : SSet.{u}}
    {X Y : Over S} (f : X ⟶ Y) :
    covariantHEquivalences S f ↔ covariantHEquivalences S ((leftFibrationReplacement S).map f) := by
  let F := simplicialRelativeLeftConeFunctor S
  let R := leftFibrationReplacement S
  let η := leftFibrationReplacementUnit S
  have unit (P : Over S) : covariantHEquivalences S (η.app P) :=
    covariantHEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
      (leftAnodyneExtensions_leftFibrationReplacementUnit P))
  rw [covariantHEquivalences_eq_inverseImage S] at unit ⊢
  change SSet.categoricalEquivalences (F.map f) ↔ SSet.categoricalEquivalences (F.map (R.map f))
  have hX : SSet.categoricalEquivalences (F.map (η.app X)) := unit X
  have hY : SSet.categoricalEquivalences (F.map (η.app Y)) := unit Y
  have h :
      F.map f ≫ F.map (η.app Y) = F.map (η.app X) ≫ F.map (R.map f) := by
    rw [← F.map_comp, ← F.map_comp]
    exact F.congr_map (η.naturality f)
  constructor
  · intro hf
    apply SSet.categoricalEquivalences.of_precomp _ _ hX
    rw [← h]
    exact SSet.categoricalEquivalences.comp_mem _ _ hf hY
  · intro hf
    apply SSet.categoricalEquivalences.of_postcomp _ _ hY
    rw [h]
    exact SSet.categoricalEquivalences.comp_mem _ _ hX hf

/-- A filtered colimit of actual slice arrows that are covariant
equivalences is a covariant equivalence (HTT 2.1.4.7, step (1)). -/
theorem covariantHEquivalences_of_isColimit_of_filtered {S : SSet.{u}}
    {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ Arrow (Over S)}
    {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, covariantHEquivalences S (D.obj j).hom) :
    covariantHEquivalences S c.pt.hom := by
  let R := leftFibrationReplacement S
  let : PreservesColimitsOfShape J R :=
    preservesColimitsOfShape_terminalCellReplacement (leftHornOver (S := S))
  apply (covariantHEquivalences_iff_leftFibrationReplacement c.pt.hom).2
  apply (covariantHEquivalences_iff_geometric_vertexFibres _
    (leftFibrations_leftFibrationReplacement c.pt.left)
    (leftFibrations_leftFibrationReplacement c.pt.right)).2
  intro v
  let : (Over.pullback v).IsLeftAdjoint :=
    LeanFormalizations.Quasicategories.simplicialSlicePullback_isLeftAdjoint v
  let P := R ⋙ Over.pullback v ⋙ Over.forget _
  let τ := Functor.whiskerRight (Functor.whiskerLeft D Arrow.leftToRight) P
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  exact isIso_toKanHomotopyCategory_map_of_filtered_isColimit τ
    (isColimitOfPreserves (Arrow.leftFunc ⋙ P) hc)
    (isColimitOfPreserves (Arrow.rightFunc ⋙ P) hc)
    (P.map c.pt.hom)
    (fun j ↦ by
      change P.map (c.ι.app j).left ≫ P.map c.pt.hom =
        P.map (D.obj j).hom ≫ P.map (c.ι.app j).right
      rw [← P.map_comp, ← P.map_comp]
      exact P.congr_map (Arrow.w (c.ι.app j)))
    (fun j ↦
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        ((covariantHEquivalences_iff_geometric_vertexFibres _
          (leftFibrations_leftFibrationReplacement (D.obj j).left)
          (leftFibrations_leftFibrationReplacement (D.obj j).right)).1
          ((covariantHEquivalences_iff_leftFibrationReplacement _).1 (h j)) v))

/-- Perfectness of the printed covariant equivalences is equivalent to
accessibility of their full subcategory in the arrow category. The same small
generating family works in both directions, using directed-poset reindexing
for the accessibility presentations. -/
theorem isPerfectMorphismClass_covariantHEquivalences_iff_accessible (S : SSet.{u}) :
    IsPerfectMorphismClass.{u} (covariantHEquivalences S) ↔
      IsAccessibleSubcategory.{u} (fun A : Arrow (Over S) ↦ covariantHEquivalences S A.hom) := by
  constructor
  · intro h
    let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    refine ⟨Cardinal.aleph0, inferInstance, (isKappaAccessibleSubcategory_iff_posets _ _).2
      ⟨?_, ?_⟩⟩
    · intro J _ hJ
      let : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
      exact ⟨fun _ ⟨p⟩ ↦ h.filteredColimits p.isColimit p.prop_diag_obj⟩
    · obtain ⟨Q, hQ, hW, hGen⟩ := h.smallGenerator
      refine ⟨Q, hQ, hW, fun A hA ↦ ?_⟩
      obtain ⟨J, hJ, hFiltered, hA⟩ := hGen A hA
      let : PartialOrder J := hJ
      exact ⟨J, hJ, (isCardinalFiltered_aleph0_iff J).2 hFiltered, hA⟩
  · rintro ⟨κ, _, hκ⟩
    refine ⟨?_, ?_, fun hc h ↦ covariantHEquivalences_of_isColimit_of_filtered hc h, ?_⟩
    · rw [covariantHEquivalences_eq_inverseImage]
      exact isomorphisms_le_of_containsIdentities _
    · rw [covariantHEquivalences_eq_inverseImage]
      infer_instance
    · obtain ⟨Q, hQ, hW, hGen⟩ := ((isKappaAccessibleSubcategory_iff_posets _ _).1 hκ).2
      refine ⟨Q, hQ, hW, fun A hA ↦ ?_⟩
      obtain ⟨J, hJ, hFiltered, hA⟩ := hGen A hA
      let : PartialOrder J := hJ
      exact ⟨J, hJ, isFiltered_of_isCardinalFiltered J κ, hA⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The full subcategory of printed covariant equivalences in the actual
arrow category of the slice is accessible. -/
theorem isAccessibleSubcategory_covariantHEquivalences (S : SSet.{u}) :
    IsAccessibleSubcategory.{u} (fun A : Arrow (Over S) ↦ covariantHEquivalences S A.hom) := by
  let : IsCardinalAccessibleCategory (Over S) Cardinal.aleph0.{u} :=
    Comma.isCardinalAccessibleCategory (𝟭 SSet.{u}) (Functor.fromPUnit S) Cardinal.aleph0.{u}
  let R := leftFibrationReplacement S
  let V := (Δ[0] : SSet.{u}) ⟶ S
  let P (v : V) := R ⋙ Over.pullback v ⋙ Over.forget _
  let T (v : V) := (P v).mapArrow
  let (v : V) : PreservesFilteredColimitsOfSize.{u, u} (T v) :=
    { preserves_filtered_colimits := fun J _ _ ↦ by
        let : PreservesColimitsOfShape J R :=
          preservesColimitsOfShape_terminalCellReplacement (leftHornOver (S := S))
        let : (Over.pullback v).IsLeftAdjoint :=
          LeanFormalizations.Quasicategories.simplicialSlicePullback_isLeftAdjoint v
        let : PreservesColimitsOfShape J (P v) := by
          dsimp only [P]
          infer_instance
        refine ⟨fun {_} ↦ ⟨fun {_} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
        · exact isColimitOfPreserves (Arrow.leftFunc ⋙ P v) h
        · exact isColimitOfPreserves (Arrow.rightFunc ⋙ P v) h }
  have hTest : (fun A : Arrow (Over S) ↦ covariantHEquivalences S A.hom) =
      (fun A : Arrow (Over S) ↦ ∀ v : V, simplicialGeometricWeakEquivalences ((T v).obj A).hom) := by
    funext A
    apply propext
    exact (covariantHEquivalences_iff_leftFibrationReplacement A.hom).trans
      (covariantHEquivalences_iff_geometric_vertexFibres _
        (leftFibrations_leftFibrationReplacement A.left)
        (leftFibrations_leftFibrationReplacement A.right))
  rw [hTest]
  exact isAccessibleSubcategory_of_geometricWeakEquivalenceTests T

/-- The printed covariant equivalences form a perfect morphism class over
every simplicial base, as required in HTT Proposition 2.1.4.7(1). -/
theorem isPerfectMorphismClass_covariantHEquivalences (S : SSet.{u}) :
    IsPerfectMorphismClass.{u} (covariantHEquivalences S) :=
  (isPerfectMorphismClass_covariantHEquivalences_iff_accessible S).2
    (isAccessibleSubcategory_covariantHEquivalences S)

end

end HigherToposTheory
