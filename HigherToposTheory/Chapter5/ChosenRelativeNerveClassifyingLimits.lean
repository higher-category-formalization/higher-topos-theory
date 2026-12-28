module

public import HigherToposTheory.Chapter4.RelativeNerveOverBaseReindexing
public import HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import HigherToposTheory.Chapter6.LeftFibrationUniqueness

/-! A covariant homotopy-limit cone is carried to a limiting classifying cone by
its chosen whole relative-nerve classifier. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} {J : Type u} [SmallCategory J]

/-- The strict cone given by a diagram that includes the initial cone vertex. -/
def relativeNerveConeOfWithInitial (P : WithInitial J ⥤ Over C) :
    Cone ((WithInitial.incl : J ⥤ WithInitial J) ⋙ P) where
  pt := P.obj .star
  π :=
    { app j := P.map (WithInitial.starInitial.to _)
      naturality j k f := by
        change 𝟙 _ ≫ P.map (WithInitial.starInitial.to _) =
          P.map (WithInitial.starInitial.to _) ≫ P.map (WithInitial.incl.map f)
        rw [Category.id_comp, ← P.map_comp]
        exact congrArg P.map (WithInitial.starInitial.hom_ext _ _) }

set_option backward.isDefEq.respectTransparency false in
private theorem rightKanInitialIso_projection (G : J ⥤ Over C) (j : J) :
    let ι : J ⥤ WithInitial J := WithInitial.incl
    let Φ := ι.ran.obj G
    let α := ι.ranCounit.app G
    (rightKanInitialIso G).hom ≫ limit.π G j =
      Φ.map (WithInitial.starInitial.to (ι.obj j)) ≫ α.app j := by
  unfold rightKanInitialIso
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The strict cone of the right Kan extension of an injectively fibrant diagram is
itself a covariant homotopy limit over the original site. -/
theorem isCovariantHomotopyLimit_relativeNerveConeOfWithInitial_ran
    (G : J ⥤ Over C) (hG : IsCovariantInjectivelyFibrant G) :
    IsCovariantHomotopyLimit
      (relativeNerveConeOfWithInitial ((WithInitial.incl : J ⥤ WithInitial J).ran.obj G)) := by
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let Φ := ι.ran.obj G
  let α := ι.ranCounit.app G
  refine ⟨G, α, hG, fun j ↦ covariantHEquivalences_of_rlp_monomorphisms _
    (MorphismProperty.rlp_of_isIso _ _), ?_⟩
  have h : limit.lift G ((Cone.postcompose α).obj (relativeNerveConeOfWithInitial Φ)) =
      (rightKanInitialIso G).hom := by
    apply limit.hom_ext
    intro j
    rw [limit.lift_π, rightKanInitialIso_projection]
    rfl
  rw [h]
  exact covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem isCovariantEquivalence_withInitialRightKanComparison
    (P : WithInitial J ⥤ Over C) (hc : IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P)) :
    let ι : J ⥤ WithInitial J := WithInitial.incl
    ∃ (G : J ⥤ Over C) (η : ι ⋙ P ⟶ G), IsCovariantInjectivelyFibrant G ∧
      let Φ := ι.ran.obj G
      let α := ι.ranCounit.app G
      let k := Φ.liftOfIsRightKanExtension α P η
      ∀ d : WithInitial J, covariantHEquivalences C (k.app d) := by
  intro ι
  obtain ⟨G, η, hG, hη, hlim⟩ := hc
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let Φ := ι.ran.obj G
  let α := ι.ranCounit.app G
  let k := Φ.liftOfIsRightKanExtension α P η
  have hk (j : J) : k.app (ι.obj j) ≫ α.app j = η.app j :=
    Φ.liftOfIsRightKanExtension_fac_app α P η j
  let e := rightKanInitialIso G
  have he (j : J) : e.hom ≫ limit.π G j =
      Φ.map (WithInitial.starInitial.to (ι.obj j)) ≫ α.app j :=
    rightKanInitialIso_projection G j
  have heq : k.app WithInitial.star ≫ e.hom =
      limit.lift G ((Cone.postcompose η).obj (relativeNerveConeOfWithInitial P)) := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, he, ← Category.assoc, ← k.naturality, Category.assoc, hk, limit.lift_π]
    rfl
  refine ⟨G, η, hG, ?_⟩
  change ∀ d : WithInitial J, covariantHEquivalences C (k.app d)
  intro d
  cases d with
  | star =>
      exact covariantHEquivalences_of_postcomp
        (covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)) (heq.symm ▸ hlim)
  | of j =>
      exact covariantHEquivalences_of_postcomp
        (covariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)) ((hk j).symm ▸ hη j)

/-- The cone in presheaves over the original site obtained from the same chosen
classifier of the entire relative nerve of a diagram with initial vertex. -/
def chosenRelativeNerveClassifyingCone
    (Q : (SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ nerve (WithInitial J)) ⟶ spaces.{u}) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve J)) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C)).obj spaces.{u} :=
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let t : Cone ι := ⟨WithInitial.star, {
    app _ := WithInitial.starInitial.to _
    naturality _ _ _ := WithInitial.starInitial.hom_ext _ _ }⟩
  liftedCone Q (nerveLeftCone t)

set_option backward.isDefEq.respectTransparency false in
/-- A chosen classifier of the actual whole relative nerve gives a limit diagram
when the original strict cone is a covariant homotopy limit. -/
theorem isLimitDiagram_chosenRelativeNerveClassifyingCone
    {P : WithInitial J ⥤ Over C}
    (hc : IsCovariantHomotopyLimit (relativeNerveConeOfWithInitial P))
    (hP : leftFibrations (relativeNerveOverProjection P))
    (Q : (SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ nerve (WithInitial J)) ⟶ spaces.{u})
    (hQ : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveOverProjection P)))
      (Over.mk (pullback.snd pointedSpacesProjection Q))) :
    IsLimitDiagram (chosenRelativeNerveClassifyingCone Q) := by
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let : Mono (nerveMap ι) := mono_nerveMap ι (by intro a b h; injection h)
  obtain ⟨G, η, hG, hk⟩ := isCovariantEquivalence_withInitialRightKanComparison P hc
  let Φ := ι.ran.obj G
  let α := ι.ranCounit.app G
  let k := Φ.liftOfIsRightKanExtension α P η
  let R := smallLeftFibrationDiagram (relativeNerveOverProjection Φ)
  have hΦ : leftFibrations (relativeNerveOverProjection Φ) :=
    leftFibrations_relativeNerveOverProjection α hG
  have hClass := smallLeftFibration_classification _ hΦ
  have hComp := uliftZigzag_of_covariantComparison _ hP hΦ
    (covariantHEquivalences_relativeNerveOverMap k hP hΦ hk)
  have hCompare : AreHomotopic Q R := areHomotopic_of_leftFibrationCovariantZigzag
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hQ)
      (Relation.EqvGen.trans _ _ _ hComp hClass))
  let U := SSet.uliftFunctor.{u + 1, u}
  let a := (Functor.Monoidal.μIso U C (nerve (WithInitial J))).hom
  have hFamily : AreHomotopic (liftedFamily Q) (liftedFamily R) :=
    (areHomotopic_curry_iff (a ≫ Q) (a ≫ R)).2 (hCompare.comp_left a)
  let t : Cone ι := ⟨WithInitial.star, {
    app _ := WithInitial.starInitial.to _
    naturality _ _ _ := WithInitial.starInitial.hom_ext _ _ }⟩
  have hCone : AreHomotopic (chosenRelativeNerveClassifyingCone Q)
      (relativeNerveClassifiedCone (ι := ι) WithInitial.starInitial Φ) := by
    change AreHomotopic ((liftLeftConeIso.{u, u + 1} (nerve J)).inv ≫ U.map (nerveLeftCone t) ≫ liftedFamily Q)
      ((liftLeftConeIso.{u, u + 1} (nerve J)).inv ≫ U.map (nerveLeftCone t) ≫ liftedFamily R)
    simpa only [Category.assoc] using
      hFamily.comp_left ((liftLeftConeIso.{u, u + 1} (nerve J)).inv ≫ U.map (nerveLeftCone t))
  let : ((ihom (U.obj C)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (isLimitDiagram_iff_of_areHomotopic hCone).2
    (isLimitDiagram_relativeNerveClassifiedCone WithInitial.starInitial α hG)

end
end HigherToposTheory
