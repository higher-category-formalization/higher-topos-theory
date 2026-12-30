module

import HigherToposTheory.Chapter3.DirectSpacesLimitSectionCriterion
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter4.StrictKanLimitRecognition
import HigherToposTheory.Chapter7.InjectivelyFibrantMapping

/-!
# Moving example for the direct proof of Corollary 3.3.3.3 (HTT Remark 3.3.3.5)

Consider the nonconstant diagram `F : Fin 2 ⥤ SSet.{0}` sending `0` to the two-point discrete
Kan complex `Bool` and `1` to the one-point Kan complex `PUnit`. Its two vertices in `spaces.{0}`
are distinct.

* With apex `Bool` (the limit of `F`), `strictKanConeNerve` is a limit diagram in `spaces.{0}`,
  and `isLimitDiagram_iff_pointedSectionRestriction_viaStraightening` /
  `isLimitDiagram_iff_classifiedSectionRestriction_small_viaStraightening` certify that
  restricting sections of the classified left fibration along `N(Fin 2) ↪ N(Fin 2)◁` is a
  simplicial homotopy equivalence.
* With apex `∅` over the same nonconstant diagram `F`, `strictKanConeNerve` is not a limit
  diagram, and the direct theorem certifies that restricting sections fails to be a simplicial
  homotopy equivalence.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace DirectSpacesLimitSectionCriterionExamples

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev twoSSet : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev ptSSet : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev emptySSet : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty

private def twoToPt : twoSSet ⟶ ptSSet where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

private def fromEmpty (Y : SSet.{0}) : emptySSet ⟶ Y where
  app _ := ↾fun x ↦ PEmpty.elim x
  naturality _ _ _ := by
    ext x
    exact PEmpty.elim x

/-- A nonconstant diagram `Fin 2 ⥤ SSet.{0}` of Kan complexes: `0 ↦ Bool`, `1 ↦ PUnit`. -/
private def movingDiag : Fin 2 ⥤ SSet.{0} where
  obj i := match i with
    | ⟨0, _⟩ => twoSSet
    | ⟨1, _⟩ => ptSSet
  map {i j} f := match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 twoSSet
    | ⟨0, _⟩, ⟨1, _⟩ => twoToPt
    | ⟨1, _⟩, ⟨1, _⟩ => 𝟙 ptSSet
    | ⟨1, _⟩, ⟨0, _⟩ => False.elim (Nat.not_succ_le_zero 0 (leOfHom f))
  map_id i := by
    fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hf : i.1 ≤ j.1 := leOfHom f
    have hg : j.1 ≤ k.1 := leOfHom g
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hf hg <;> exact (Category.comp_id _).symm

private theorem movingDiag_kan (i : Fin 2) : (movingDiag.obj i).KanComplex := by
  fin_cases i
  · exact inferInstanceAs twoSSet.KanComplex
  · exact inferInstanceAs ptSSet.KanComplex

private def zero_isInitial : IsInitial (0 : Fin 2) :=
  IsInitial.ofUniqueHom (fun i ↦ homOfLE (Nat.zero_le i.1)) fun _ _ ↦ Subsingleton.elim _ _

/-- For any diagram `H : Fin 2 ⥤ SSet.{0}`, evaluation at the initial object `0` is a limit cone. -/
private abbrev evalZeroCone (H : Fin 2 ⥤ SSet.{0}) : Cone H where
  pt := H.obj 0
  π :=
    { app i := H.map (zero_isInitial.to i)
      naturality i j f := by
        change 𝟙 (H.obj 0) ≫ H.map (zero_isInitial.to j) = H.map (zero_isInitial.to i) ≫ H.map f
        rw [Category.id_comp, ← H.map_comp]
        congr 1 }

private def evalZeroIsLimit (H : Fin 2 ⥤ SSet.{0}) : IsLimit (evalZeroCone H) where
  lift s := s.π.app 0
  fac s i := by
    change s.π.app 0 ≫ H.map (zero_isInitial.to i) = s.π.app i
    exact s.w (zero_isInitial.to i)
  uniq s m hm := by
    have h0 := hm 0
    change m ≫ H.map (zero_isInitial.to 0) = s.π.app 0 at h0
    rw [zero_isInitial.hom_ext (zero_isInitial.to 0) (𝟙 0), H.map_id, Category.comp_id] at h0
    exact h0

/-- The limiting cone over `movingDiag` with apex `twoSSet`. -/
private abbrev limCone : Cone movingDiag := evalZeroCone movingDiag

/-- The non-limiting cone over `movingDiag` with apex `emptySSet`. -/
private abbrev badCone : Cone movingDiag where
  pt := emptySSet
  π :=
    { app i := fromEmpty (movingDiag.obj i)
      naturality i j f := by
        ext d x
        exact PEmpty.elim x }

private theorem limCone_isHomotopyLimit : IsHomotopyLimit limCone := by
  let : IsLocallyPresentable.{0} SSet.{0} := KanModelStructure.combinatorial.{0}.1
  let : MorphismProperty.IsSmall.{0} modelCategoryQuillen.I.{0} :=
    KanModelStructure.combinatorial.{0}.2.1
  have hIrlp : modelCategoryQuillen.I.{0}.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement hIrlp
    modelCategoryQuillen.fibrations_eq.symm movingDiag
  rw [isHomotopyLimit_kanQuillen_iff limCone R (evalZeroIsLimit R.diagram)]
  have hlift : (evalZeroIsLimit R.diagram).lift ((Cone.postcompose R.hom).obj limCone) =
      R.hom.app 0 := by
    change movingDiag.map (zero_isInitial.to 0) ≫ R.hom.app 0 = R.hom.app 0
    rw [zero_isInitial.hom_ext (zero_isInitial.to 0) (𝟙 0), movingDiag.map_id, Category.id_comp]
  rw [hlift]
  exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 R.weakEquivalence 0)

private theorem badCone_not_isHomotopyLimit : ¬ IsHomotopyLimit badCone := by
  let : IsLocallyPresentable.{0} SSet.{0} := KanModelStructure.combinatorial.{0}.1
  let : MorphismProperty.IsSmall.{0} modelCategoryQuillen.I.{0} :=
    KanModelStructure.combinatorial.{0}.2.1
  have hIrlp : modelCategoryQuillen.I.{0}.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement hIrlp
    modelCategoryQuillen.fibrations_eq.symm movingDiag
  rw [isHomotopyLimit_kanQuillen_iff badCone R (evalZeroIsLimit R.diagram)]
  intro hwe
  let : (R.diagram.obj 0).KanComplex := kanComplex_obj_of_isInjectivelyFibrant R.fibrant 0
  let : emptySSet.KanComplex := inferInstanceAs emptySSet.KanComplex
  let f : emptySSet ⟶ R.diagram.obj 0 :=
    (evalZeroIsLimit R.diagram).lift ((Cone.postcompose R.hom).obj badCone)
  have hinv : HasSimplicialHomotopyInverse f :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hwe)
  obtain ⟨g, _, _⟩ := hinv
  exact PEmpty.elim (g.app (op ⦋0⦌) ((R.hom.app 0).app (op ⦋0⦌) true))

private abbrev qLim := strictKanConeNerve limCone movingDiag_kan (movingDiag_kan 0)
private abbrev qBad := strictKanConeNerve badCone movingDiag_kan (inferInstanceAs emptySSet.KanComplex)

/-- The underlying diagram `movingDiag` is genuinely nonconstant in `spaces.{0}`: its values at
`0` and `1` are distinct vertices of `spaces.{0}`. -/
theorem movingDiag_vertices_ne :
    (strictKanDiagramNerve movingDiag movingDiag_kan).app (op ⦋0⦌)
        (ULift.up (ComposableArrows.mk₀ (0 : Fin 2))) ≠
      (strictKanDiagramNerve movingDiag movingDiag_kan).app (op ⦋0⦌)
        (ULift.up (ComposableArrows.mk₀ (1 : Fin 2))) := by
  intro h
  have h0 := strictKanDiagramNerve_vertex movingDiag movingDiag_kan (0 : Fin 2)
  have h1 := strictKanDiagramNerve_vertex movingDiag movingDiag_kan (1 : Fin 2)
  have hof : spaces.ofKan ⟨twoSSet, movingDiag_kan 0⟩ = spaces.ofKan ⟨ptSSet, movingDiag_kan 1⟩ := by
    exact h0.symm.trans (h.trans h1)
  have hkan : (⟨twoSSet, movingDiag_kan 0⟩ : KanCat.{0}) = ⟨ptSSet, movingDiag_kan 1⟩ := by
    simpa only [spaces.vertexEquiv_ofKan] using congrArg spaces.vertexEquiv hof
  have hobj : twoSSet = ptSSet := congrArg (fun x : KanCat.{0} ↦ x.obj) hkan
  have hsub : Subsingleton (twoSSet _⦋0⦌) := by
    rw [hobj]
    exact inferInstanceAs (Subsingleton PUnit)
  exact Bool.false_ne_true (hsub.elim false true)

/-- Positive moving witness: on the nonconstant diagram `movingDiag`, the limiting cone `qLim` is
a limit diagram and its pointed-spaces section restriction has a simplicial homotopy inverse by
`isLimitDiagram_iff_pointedSectionRestriction_viaStraightening` (and on the pulled-back left
fibration by `isLimitDiagram_iff_classifiedSectionRestriction_small_viaStraightening`). -/
theorem movingLimitWitness :
    IsLimitDiagram qLim ∧
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction
          (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))))
          pointedSpacesProjection qLim) ∧
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction
          (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))))
          (pullback.snd pointedSpacesProjection qLim) (𝟙 _)) := by
  have hLim : IsLimitDiagram qLim :=
    (isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition limCone movingDiag_kan
      (movingDiag_kan 0)).2 limCone_isHomotopyLimit
  have hSmall : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))) :=
    fun d ↦ small_of_injective ULift.down_injective
  refine ⟨hLim, (isLimitDiagram_iff_pointedSectionRestriction_viaStraightening qLim).1 hLim, ?_⟩
  exact (isLimitDiagram_iff_classifiedSectionRestriction_small_viaStraightening qLim
    (pullback.snd pointedSpacesProjection qLim) (Relation.EqvGen.refl _)).1 hLim

/-- Negative moving witness: on the same nonconstant diagram `movingDiag`, the empty-apex cone
`qBad` fails to be a limit diagram and its section restriction has no simplicial homotopy inverse
by `isLimitDiagram_iff_pointedSectionRestriction_viaStraightening`. -/
theorem movingNonLimitWitness :
    ¬ IsLimitDiagram qBad ∧
      ¬ HasSimplicialHomotopyInverse
        (sectionSpaceRestriction
          (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))))
          pointedSpacesProjection qBad) := by
  have hNotLim : ¬ IsLimitDiagram qBad := fun h ↦
    badCone_not_isHomotopyLimit
      ((isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition badCone movingDiag_kan
        (inferInstanceAs emptySSet.KanComplex)).1 h)
  exact ⟨hNotLim, fun hs ↦ hNotLim
    ((isLimitDiagram_iff_pointedSectionRestriction_viaStraightening qBad).2 hs)⟩

end

end DirectSpacesLimitSectionCriterionExamples
