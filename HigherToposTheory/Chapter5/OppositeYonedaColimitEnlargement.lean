module

public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# A colimit-complete enlargement by opposite Yoneda

[HTT Lemma 5.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=423).
The opposite of the actual Yoneda map embeds the original quasicategory
fully faithfully in the opposite of its copresheaf category. That category
admits all small colimits, and the embedding preserves and reflects the
given colimit cocones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false

private abbrev O := SSet.opFunctor

private theorem oppositeJoinHom_naturality {X Y : SSet.{u}} (f : X ⟶ Y)
    (x y : X _⦋0⦌) :
    O.map (leftMappingSpaceMap f x y) ≫ oppositeJoinHom _ _ =
      oppositeJoinHom x y ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (O.map f) (opObjEquiv.symm y) (opObjEquiv.symm x) := by
  apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (O.obj (leftMappingSpace x y))
    (opObjEquiv.symm (f.app (op ⦋0⦌) y)) (opObjEquiv.symm (f.app (op ⦋0⦌) x))).injective
  apply Subtype.ext
  rw [oppositeJoinHom_comp, oppositeJoinTests_computation,
    ← Category.id_comp (leftMappingSpaceMap f x y), leftMappingSpaceMap_homEquiv]
  have hr := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv (O.map f)
    (opObjEquiv.symm y) (opObjEquiv.symm x) (oppositeJoinHom x y)
  conv_rhs at hr => rw [oppositeJoinHom, oppositeJoinTests_computation]
  rw [Functor.map_comp, ← Category.assoc]
  exact hr.symm

/-- Opposite preserves full faithfulness, reversing the two mapping-space endpoints. -/
theorem SimplicialMap.isFullyFaithful_op {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful (SSet.opFunctor.map f) := by
  exact SimplicialMap.isFullyFaithful_opFunctor_map hf

private abbrev Lift := SSet.uliftFunctor.{u+1,u}

/-- The opposite of the actual space-valued functor category on the original base. -/
abbrev oppositePresheafEnlargement (D : SSet.{u}) : SSet.{u+1} :=
  (printedPresheaves D.op).op

/-- The opposite of printed Yoneda, with the original source identified by the
degreewise lift of the double-opposite isomorphism. -/
def oppositeYonedaEnlargement (D : SSet.{u}) :
    (SSet.uliftFunctor.{u+1,u}).obj D ⟶ oppositePresheafEnlargement D :=
  (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u+1,u}).obj D)).inv ≫
    SSet.opFunctor.map (printedYonedaEmbedding D.op)

instance oppositePresheafEnlargement_quasicategory (D : SSet.{u}) :
    (oppositePresheafEnlargement D).Quasicategory := by
  let : (printedPresheaves D.op).Quasicategory :=
    functorSimplicialSet_quasicategory _ spaces
  exact quasicategory_op

/-- The original embedding in the opposite presheaf category is fully faithful. -/
theorem oppositeYonedaEnlargement_isFullyFaithful (D : SSet.{u}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (oppositeYonedaEnlargement D) := by
  let : (Lift.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (Lift.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 quasicategory_op
  let : (O.obj (Lift.obj D)).Quasicategory := quasicategory_op
  let : (O.obj (O.obj (Lift.obj D))).Quasicategory := quasicategory_op
  let : (printedPresheaves D.op).Quasicategory :=
    functorSimplicialSet_quasicategory _ spaces
  exact fullyFaithful_comp _ _ (fullyFaithful_of_categorical _
    (SSet.categoricalEquivalences.of_isIso (opFunctorCompOpFunctorIso.app (Lift.obj D)).inv))
    (SimplicialMap.isFullyFaithful_op (printedYonedaEmbedding_isFullyFaithful D.op))

/-- The opposite presheaf enlargement of any base admits all small colimits. -/
theorem oppositePresheafEnlargement_admitsSmallColimits (D : SSet.{u}) :
    PresheafUniversalProperty.AdmitsSmallColimits (oppositePresheafEnlargement D) := by
  intro K _ p
  let T := (Lift.obj D.op.op)
  let e : oppositePresheafEnlargement D ≅ functorSimplicialSet T.op spaces.{u}.op :=
    functionSpaceOpIso T spaces
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet T.op spaces.{u}.op).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨q, hq, hqcolim⟩ := exists_colimitDiagram_functorSimplicialSet (p ≫ e.hom) (by
    intro s
    let b := (p ≫ e.hom) ≫ evalAtVertex s spaces.{u}.op
    let : FunctorToTypes.Small.{u} K.op := fun n ↦ by
      change Small.{u} (K.obj ((SimplexCategory.rev).op.obj n))
      infer_instance
    obtain ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces
      (O.map b ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom)
    let z := (simplicialOvercategoryVertexEquiv _).symm ⟨c, hc⟩
    have hz := (isInfinityLimit_iff_isLimitDiagram _ z).2 (by
      dsimp only [z]
      rwa [Equiv.apply_symm_apply])
    obtain ⟨y, hy⟩ := (exists_isInfinityColimit_iff_exists_isInfinityLimit_op b
      (opFunctorCompOpFunctorIso.app spaces.{u})).2 ⟨z, hz⟩
    exact ⟨(simplicialUndercategoryVertexEquiv b y).val,
      (simplicialUndercategoryVertexEquiv b y).property, (isInfinityColimit_iff_isColimitDiagram b y).1 hy⟩)
  refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hqcolim⟩
  rw [← Category.assoc, hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Small shapes may be bounded in a universe strictly below that of the original
base. The colimit still extends the supplied ambient diagram. -/
theorem exists_colimitDiagram_oppositePresheafEnlargement
    {D : SSet.{max u v}} {K : SSet.{(max u v) + 1}} [FunctorToTypes.Small.{v} K]
    (p : K ⟶ oppositePresheafEnlargement D) :
    ∃ q : simplicialRightCone K ⟶ oppositePresheafEnlargement D,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  let : FunctorToTypes.Small.{max u v} K := fun n ↦ small_lift.{_, u, v} (K.obj n)
  exact oppositePresheafEnlargement_admitsSmallColimits D p


private theorem oppositeYonedaEnlargement_op (D : SSet.{u}) :
    O.map (oppositeYonedaEnlargement D) ≫
      (opFunctorCompOpFunctorIso.app (printedPresheaves D.op)).hom = printedYonedaEmbedding D.op := by
  have hn := opFunctorCompOpFunctorIso.hom.naturality (printedYonedaEmbedding D.op)
  change O.map (O.map (printedYonedaEmbedding D.op)) ≫
    (opFunctorCompOpFunctorIso.app (printedPresheaves D.op)).hom =
    (opFunctorCompOpFunctorIso.app (Lift.obj D.op)).hom ≫ printedYonedaEmbedding D.op at hn
  rw [oppositeYonedaEnlargement, O.map_comp, Category.assoc]
  erw [hn, ← Category.assoc]
  have h := SSet.opEquivalence.functor_unitIso_comp (Lift.obj D)
  change O.map (opFunctorCompOpFunctorIso.app (Lift.obj D)).inv ≫
    (opFunctorCompOpFunctorIso.app (Lift.obj D).op).hom = 𝟙 _ at h
  exact (congrArg (fun g ↦ g ≫ printedYonedaEmbedding D.op) h).trans (Category.id_comp _)

set_option maxHeartbeats 600000 in
/-- The actual opposite Yoneda map preserves and reflects the specified cocone
in the ambient universe. -/
theorem isColimitDiagram_oppositeYonedaEnlargement_iff
    {D : SSet.{u}} [D.Quasicategory] {K : SSet.{u+1}}
    (q : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj D) :
    IsColimitDiagram (q ≫ oppositeYonedaEnlargement D) ↔ IsColimitDiagram q := by
  let : D.op.Quasicategory := quasicategory_op
  let : (Lift.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 inferInstance
  let : (printedPresheaves D.op).Quasicategory :=
    functorSimplicialSet_quasicategory _ spaces
  let : (O.obj (printedPresheaves D.op)).Quasicategory := quasicategory_op
  let : (O.obj (O.obj (printedPresheaves D.op))).Quasicategory := quasicategory_op
  let e : (printedPresheaves D.op).op.op ≅ printedPresheaves D.op :=
    opFunctorCompOpFunctorIso.app (printedPresheaves D.op)
  let c : simplicialLeftCone K.op ⟶ Lift.obj D.op := oppositeCoconeDiagram q
  let j := O.map (oppositeYonedaEnlargement D)
  have hc : (c ≫ j) ≫ e.hom = c ≫ printedYonedaEmbedding D.op :=
    (Category.assoc c j e.hom).trans (congrArg (c ≫ ·) (oppositeYonedaEnlargement_op D))
  calc
    IsColimitDiagram (q ≫ oppositeYonedaEnlargement D) ↔ IsLimitDiagram (c ≫ j) := by
      rw [isColimitDiagram_iff_isLimitDiagram_opposite, oppositeCoconeDiagram_postcomp]
    _ ↔ IsLimitDiagram ((c ≫ j) ≫ e.hom) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso e.hom) (c ≫ j)).symm
    _ ↔ IsLimitDiagram (c ≫ printedYonedaEmbedding D.op) := by rw [hc]
    _ ↔ IsLimitDiagram c :=
      ⟨isLimitDiagram_of_fullyFaithful (printedYonedaEmbedding_isFullyFaithful D.op) c,
        isLimitDiagram_printedYoneda_of_lifted (A := D.op) c⟩
    _ ↔ IsColimitDiagram q := (isColimitDiagram_iff_isLimitDiagram_opposite q).symm

/-- Preservation and reflection for the original joined cocone, lifted with
its given shape and its given apex. -/
theorem isColimitDiagram_oppositeYonedaEnlargement_lift_iff
    {D : SSet.{u}} [D.Quasicategory] {K : SSet.{u}}
    (q : simplicialRightCone K ⟶ D) :
    IsColimitDiagram (IndAmbient.liftCone.{u, u+1} q ≫ oppositeYonedaEnlargement D) ↔
      IsColimitDiagram q :=
  (isColimitDiagram_oppositeYonedaEnlargement_iff _).trans (IndAmbient.isColimitDiagram_liftCone_iff q)

/-- HTT Lemma 5.3.5.7. Every original quasicategory admits a fully faithful
enlargement with small colimits, preserving and reflecting its specified
small colimit cocones. -/
theorem exists_colimitCompleteEnlargement (D : SSet.{u}) [D.Quasicategory] :
    ∃ (E : SSet.{u+1}) (f : (SSet.uliftFunctor.{u+1,u}).obj D ⟶ E),
      E.Quasicategory ∧ SimplicialMap.IsFullyFaithful f ∧
      PresheafUniversalProperty.AdmitsSmallColimits E ∧
      ∀ {K : SSet.{u}} (q : simplicialRightCone K ⟶ D),
        IsColimitDiagram (IndAmbient.liftCone.{u, u+1} q ≫ f) ↔ IsColimitDiagram q :=
  ⟨oppositePresheafEnlargement D, oppositeYonedaEnlargement D, inferInstance,
    oppositeYonedaEnlargement_isFullyFaithful D, oppositePresheafEnlargement_admitsSmallColimits D,
    fun q ↦ isColimitDiagram_oppositeYonedaEnlargement_lift_iff q⟩

end

end HigherToposTheory
