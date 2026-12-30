module

public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Right fibrations are classified by functors to the opposite of spaces

[HTT Proposition 3.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=230)
(April 9, 2017, printed p. 212, PDF p. 230). For a Cartesian fibration
`p : X → S` of simplicial sets the following are equivalent:

1. `p` is a right fibration;
2. every functor `S → Cat∞ᵒᵖ` classifying `p` factors through `Sᵒᵖ ⊆ Cat∞ᵒᵖ`;
3. some functor `S → Sᵒᵖ` classifies `p`.

Classification is HTT Definition 3.3.2.2 (`ClassifiesCartesianFibration`),
with classifying functors defined on the universe lift of the original base.
The inclusion `Sᵒᵖ ⊆ Cat∞ᵒᵖ` is `spacesOppositeToAmbient`, the nerve of the
full simplicial inclusion of opposite Kan complexes.

The implications (1) ⇒ (2), (1) ⇒ (3) and (3) ⇒ (1) are proved for every
Cartesian fibration in the working universe. The printed proof of (2) ⇒ (1)
uses that `p` has some classifying functor (HTT Remark 3.3.2.3, which rests on
HTT Theorem 3.2.0.1). `rightFibrationClassification_tfae` takes that existence
statement for `p` as a hypothesis; `rightFibrationClassification_tfae_of_classifiers`
takes it for all Cartesian fibrations (`CartesianFibrationsAdmitClassifiers`).
The existence statement is discharged by `exists_classifiesCartesianFibration`
(HTT Remark 3.3.2.3 via HTT Theorem 3.2.0.1), giving the unconditional printed
statement `rightFibrationClassification_tfae_of_isCartesianFibration`.
-/

public section

open CategoryTheory EnrichedCategory Limits SSet Opposite MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Factorization through the opposite of spaces -/

/-- The opposite Kan complex underlying a Kan value of a simplicial functor
to the ambient opposite quasicategories. -/
abbrev kanLiftObj {A : SmallSimplicialCategory.{u + 1}}
    (Φ : A ⟶ ambientOppositeQuasicategories.{u})
    (h : ∀ a : A, ((show SmallQuasicategory.{u}ᵒᵖ from Φ.obj a).unop.1).KanComplex) (a : A) :
    coherentOppositeSpaces.{u} :=
  show KanCat.{u}ᵒᵖ from op (⟨(show SmallQuasicategory.{u}ᵒᵖ from Φ.obj a).unop.1, h a⟩ : KanCat.{u})

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial functor to the ambient opposite quasicategories all of whose
values are Kan complexes lifts through the full Kan inclusion. -/
def liftThroughMarkedKanInclusion {A : SmallSimplicialCategory.{u + 1}}
    (Φ : A ⟶ ambientOppositeQuasicategories.{u})
    (h : ∀ a : A, ((show SmallQuasicategory.{u}ᵒᵖ from Φ.obj a).unop.1).KanComplex) :
    A ⟶ coherentOppositeSpaces.{u} where
  obj := kanLiftObj Φ h
  map a b := Φ.map a b ≫ inv (markedKanInclusion.{u}.map (kanLiftObj Φ h a) (kanLiftObj Φ h b))
  map_id a := by
    have h1 := Φ.map_id a
    have h2 := markedKanInclusion.{u}.map_id (kanLiftObj Φ h a)
    rw [← Category.assoc, h1, IsIso.comp_inv_eq]
    exact h2.symm
  map_comp a b c := by
    have h1 := Φ.map_comp a b c
    have h2 := markedKanInclusion.{u}.map_comp (kanLiftObj Φ h a) (kanLiftObj Φ h b)
      (kanLiftObj Φ h c)
    rw [← Category.assoc, h1, IsIso.comp_inv_eq, Category.assoc, h2, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem liftThroughMarkedKanInclusion_comp {A : SmallSimplicialCategory.{u + 1}}
    (Φ : A ⟶ ambientOppositeQuasicategories.{u})
    (h : ∀ a : A, ((show SmallQuasicategory.{u}ᵒᵖ from Φ.obj a).unop.1).KanComplex) :
    liftThroughMarkedKanInclusion Φ h ≫ markedKanInclusion.{u} = Φ := by
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) (fun a b ↦ ?_)
  change (Φ.map a b ≫ inv (markedKanInclusion.{u}.map (kanLiftObj Φ h a) (kanLiftObj Φ h b))) ≫
    markedKanInclusion.{u}.map _ _ ≫ 𝟙 _ = Φ.map a b
  simp

private theorem coherentNerveVertexEquiv_unit' {A : SSet.{u + 1}} (x : A _⦋0⦌) :
    coherentNerveVertexEquiv (coherentRealization.obj A)
      ((coherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x) =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x := by
  rw [coherentNerveVertexEquiv_apply]
  refine (congrArg (coherentRealizationAdjunction.counit.app _).obj
    (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
      (coherentRealizationAdjunction.unit.app A) x).symm).trans ?_
  exact congrArg (fun G : coherentRealization.obj A ⟶ coherentRealization.obj A ↦ G.obj
    (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x))
    (coherentRealizationAdjunction.left_triangle_components A)

/-- Every vertex of the opposite of spaces represents a Kan complex in the
ambient opposite quasicategories. -/
theorem kanComplex_ambientOppositeVertex_spaces (y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op) :
    (ambientOppositeVertex (y ≫ spacesOppositeToAmbient.{u})).1.KanComplex := by
  let z := SSet.yonedaEquiv (y ≫ (simplicialNerveOppositeIso KanCat.{u}).hom ≫
    (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).inv)
  have hz : SSet.yonedaEquiv (y ≫ spacesOppositeToAmbient.{u}) =
      (simplicialNerveFunctor.map markedKanInclusion.{u}).app (op ⦋0⦌) z := by
    rw [spacesOppositeToAmbient_eq, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
    simp only [z, Category.assoc]
  change ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (y ≫ spacesOppositeToAmbient.{u}))).unop).1.KanComplex
  rw [hz, coherentNerveVertexEquiv_naturality]
  exact ((show KanCat.{u}ᵒᵖ from coherentNerveVertexEquiv _ z).unop).property

/-- A map to the ambient opposite of `Cat∞` factors through the opposite of
spaces exactly when every vertex represents a Kan complex. -/
theorem exists_factor_spacesOppositeToAmbient_iff {T : SSet.{u + 1}}
    (χ : T ⟶ ambientOppositeCatInfinity.{u}) :
    (∃ g : T ⟶ spaces.{u}.op, g ≫ spacesOppositeToAmbient.{u} = χ) ↔
      ∀ x : (Δ[0] : SSet.{u + 1}) ⟶ T, (ambientOppositeVertex (x ≫ χ)).1.KanComplex := by
  constructor
  · rintro ⟨g, rfl⟩ x
    rw [← Category.assoc]
    exact kanComplex_ambientOppositeVertex_spaces (x ≫ g)
  · intro hV
    let Φ := (coherentRealizationAdjunction.homEquiv _ _).symm χ
    have hΦ (t : T _⦋0⦌) : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (χ.app (op ⦋0⦌) t) =
        Φ.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso t) := by
      have hχ : χ = coherentRealizationAdjunction.unit.app T ≫ simplicialNerveFunctor.map Φ := by
        have h := coherentRealizationAdjunction.homEquiv_unit T _ Φ
        rw [Equiv.apply_symm_apply] at h
        exact h
      rw [← coherentNerveVertexEquiv_unit', ← coherentNerveVertexEquiv_naturality]
      exact congrArg _ (congrArg (fun f : T ⟶ _ ↦ f.app (op ⦋0⦌) t) hχ)
    have hK (a : coherentRealization.obj T) :
        ((show SmallQuasicategory.{u}ᵒᵖ from Φ.obj a).unop.1).KanComplex := by
      let t := coherentRealizationObjectsIso.hom.app T a
      have ha : RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso t = a :=
        congrArg (fun f ↦ f a) (congrArg (fun α ↦ α.app T) coherentRealizationObjectsIso.hom_inv_id)
      have h := hV (SSet.yonedaEquiv.symm t)
      change ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ χ))).unop).1.KanComplex at h
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hΦ, ha] at h
      exact h
    let g₀ := coherentRealizationAdjunction.homEquiv _ _ (liftThroughMarkedKanInclusion Φ hK)
    refine ⟨g₀ ≫ (simplicialNerveEnrichmentULiftIso.{u, u + 1} (KanCat.{u}ᵒᵖ)).hom ≫
      (simplicialNerveOppositeIso KanCat.{u}).inv, ?_⟩
    rw [spacesOppositeToAmbient_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← Adjunction.homEquiv_naturality_right, liftThroughMarkedKanInclusion_comp,
      Equiv.apply_symm_apply]

/-! ### Fibers of a classified Cartesian fibration -/

/-- For a Cartesian fibration `p` classified by `χ`, the strict fiber of the
universe lift of `p` over a vertex `x` is a Kan complex exactly when the
quasicategory represented by `χ(x)` is a Kan complex. -/
theorem ClassifiesCartesianFibration.kanComplex_fiber_iff
    {E S : SSet.{u}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}}
    (hχ : ClassifiesCartesianFibration p χ)
    (x : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj S) :
    (pullback ((SSet.uliftFunctor.{u + 1, u}).map p) x).KanComplex ↔
      (ambientOppositeVertex (x ≫ χ)).1.KanComplex := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let qAmb := ambientUniversalProjection.{u}.hom
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χ) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb χ) hqAmb
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : InnerFibration (pullback.snd qAmb χ) := hqPb.innerFibration
  let : (pullback (L.map p) x).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) x)
  let : (pullback (pullback.snd qAmb χ) x).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ x)
  let : (pullback qAmb (x ≫ χ)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ (x ≫ χ))
  let C := ambientOppositeVertex (x ≫ χ)
  let : C.1.Quasicategory := C.2
  let : (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (SSet.yonedaEquiv (x ≫ χ)))).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have hFibCat : SSet.categoricalEquivalences (baseChangeMap hw x) := by
    have hAll : ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
      ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 2).1 hfCat
    exact (hAll x).categoricalEquivalences
  let pasteIso : pullback (pullback.snd qAmb χ) x ≅ pullback qAmb (x ≫ χ) :=
    ((IsPullback.of_hasPullback (pullback.snd qAmb χ) x).flip.paste_vert
      (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback
  have h1 := SSet.kanComplex_iff_of_categoricalEquivalences hFibCat
  have h2 := SSet.kanComplex_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso pasteIso.hom)
  have h3 := SSet.kanComplex_iff_of_categoricalEquivalences
    (categoricalEquivalences_ambientUniversalFiberComparison (x ≫ χ))
  exact h1.trans (h2.trans (h3.symm.trans (kanComplex_ulift_iff C.1)))

/-! ### Right fibrations and their classifying functors -/

/-- The universe lift reflects right fibrations. -/
theorem rightFibrations_of_uliftFunctor_map {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations ((SSet.uliftFunctor.{u + 1, u}).map p)) : rightFibrations p := by
  rintro _ _ _ @⟨n, i, hi⟩
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let j := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk (L.map j) ≅ Arrow.mk Λ[n + 1, i].ι :=
    Arrow.isoMk (uliftHornIso.{u, u + 1} (n + 1) i) (uliftStdIso.{u, u + 1} ⦋n + 1⦌)
      (uliftHornIso_ι (n + 1) i).symm
  have hL : HasLiftingProperty (L.map j) (L.map p) :=
    (HasLiftingProperty.iff_of_arrow_iso_left e _).mpr (hp _ (rightHornInclusions.intro i hi))
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq (L.map f) (L.map j) (L.map p) (L.map g) := sq.map L
  obtain ⟨l⟩ := (hL.sq_hasLift sq').exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, l.fac_left]
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, l.fac_right]

private theorem kanComplex_fiber_of_rightFibrations {X Y : SSet.{u + 1}} {q : X ⟶ Y}
    (hq : rightFibrations q) (x : (Δ[0] : SSet.{u + 1}) ⟶ Y) : (pullback q x).KanComplex := by
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  exact kanComplex_pullback_of_rightFibrations q hq x

/-- **HTT Proposition 3.3.2.5, (1) ⇒ (2).** Every functor classifying a right
fibration factors through the opposite of spaces. -/
theorem ClassifiesCartesianFibration.exists_factor_spaces_of_rightFibrations
    {E S : SSet.{u}} {p : E ⟶ S} (hp : rightFibrations p)
    {χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u}}
    (hχ : ClassifiesCartesianFibration p χ) :
    ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
      g ≫ spacesOppositeToAmbient.{u} = χ :=
  (exists_factor_spacesOppositeToAmbient_iff χ).2 fun x ↦
    (hχ.kanComplex_fiber_iff x).1 (kanComplex_fiber_of_rightFibrations (rightFibrations_ulift hp) x)

/-- **HTT Proposition 3.3.2.5, (3) ⇒ (1).** A Cartesian fibration classified
by a functor to the opposite of spaces is a right fibration. -/
theorem ClassifiesCartesianFibration.rightFibrations_of_spaces
    {E S : SSet.{u}} {p : E ⟶ S}
    {g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op}
    (hg : ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient.{u})) :
    rightFibrations p := by
  apply rightFibrations_of_uliftFunctor_map
  rw [← isRightFibration_iff_rightFibrations, isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber]
  refine ⟨isCartesianFibration_uliftFunctor_map hg.1, fun t ↦ ?_⟩
  apply (hg.kanComplex_fiber_iff _).2
  rw [← Category.assoc]
  exact kanComplex_ambientOppositeVertex_spaces _

section RightClassifier

variable {E S : SSet.{u}}

/-- The pointwise Kan replacement of the coherent straightening of the original
map over its own base. -/
abbrev rightFibrationKanDiagram (p : E ⟶ S) :
    SimplicialPresheafDiagram (coherentRealization.obj S) :=
  ((coherentStraighteningFunctor (𝟙 (coherentRealization.obj S))).obj (Over.mk p)).kanReplacement

/-- The functor from the universe lift of the base to the opposite of spaces
attached to the original map. -/
def rightFibrationSpacesDiagram (p : E ⟶ S) :
    (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op :=
  coherentKanOppositeSpacesDiagram (𝟙 _) (rightFibrationKanDiagram p)
    (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _)

/-- The comparison from the universe lift of the original map to the pullback
of the ambient universal Cartesian fibration along its spaces diagram. -/
def rightFibrationAmbientComparison (p : E ⟶ S) :
    Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ⟶
      Over.mk (pullback.snd ambientUniversalProjection.{u}.hom
        (rightFibrationSpacesDiagram p ≫ spacesOppositeToAmbient.{u})) :=
  (Over.post (SSet.uliftFunctor.{u + 1, u})).map (coherentKanStraighteningUnit (𝟙 _) p) ≫
    (coherentKanOppositeSpacesDiagramIso (𝟙 _) (rightFibrationKanDiagram p)
      (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _)).hom ≫
    (ambientUniversalPointedPullbackIso (rightFibrationSpacesDiagram p)).inv

/-- The ambient pullback along any functor to the opposite of spaces is a
right fibration. -/
theorem rightFibrations_ambientPullback_spaces {T : SSet.{u + 1}} (b : T ⟶ spaces.{u}.op) :
    rightFibrations (pullback.snd ambientUniversalProjection.{u}.hom
      (b ≫ spacesOppositeToAmbient.{u})) := by
  have hOp : rightFibrations (SSet.opFunctor.map pointedSpacesProjection.{u}) :=
    (leftFibrations_iff_op_rightFibrations _).1 leftFibrations_pointedSpacesProjection
  have hr : rightFibrations (pullback.snd (SSet.opFunctor.map pointedSpacesProjection.{u}) b) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hOp
  let e := ambientUniversalPointedPullbackIso b
  let a : Arrow.mk (pullback.snd ambientUniversalProjection.{u}.hom (b ≫ spacesOppositeToAmbient.{u})) ≅
      Arrow.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection.{u}) b) :=
    Arrow.isoMk ((Over.forget _).mapIso e) (Iso.refl _) (by
      change e.hom.left ≫ _ = _ ≫ 𝟙 _
      rw [Category.comp_id]
      exact Over.w e.hom)
  exact (rightFibrations.arrow_mk_iso_iff a).2 hr

/-- The Kan straightening unit of a right fibration is a categorical equivalence. -/
theorem categoricalEquivalences_coherentKanStraighteningUnit_left (p : E ⟶ S)
    (hp : rightFibrations p) :
    SSet.categoricalEquivalences (coherentKanStraighteningUnit (𝟙 (coherentRealization.obj S)) p).left := by
  let F := rightFibrationKanDiagram p
  let f := coherentKanStraighteningUnit (𝟙 (coherentRealization.obj S)) p
  let q := ((coherentUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F).hom
  let : ∀ b, (F.presheaf.value b).KanComplex :=
    SimplicialPresheafDiagram.kanReplacement_value_kanComplex _
  have hq' : IsRightFibration q := coherentUnstraighteningFunctor_isRightFibration _ F
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations q).1 hq'
  have hpR : IsRightFibration p := (isRightFibration_iff_rightFibrations p).2 hp
  have hInv : HasSimplicialHomotopyInverseOver f :=
    (coherentKanStraighteningUnit_homotopyInverse_iff _ p hp).2 fun s ↦
      simplicialGeometricWeakEquivalences_coherentFirstFiberComparison p hp s
  have hPt : RightFibrationPointwiseEquivalence f :=
    ((rightFibrationPointwiseEquivalence_tfae f hp hq).out 1 2).2 hInv
  have hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f.left) :=
    fun e _ ↦ ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq').2 _
  have hFib : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap f.w s) := by
    intro s
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (pullback (Over.mk p).hom s).KanComplex := kanComplex_pullback_of_rightFibrations p hp s
    let : (pullback q s).KanComplex := kanComplex_pullback_of_rightFibrations q hq s
    exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 (hPt s))
  have h := (cartesianFibrationEquivalence_tfae
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hpR).1
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hq').1
    f.left f.w hCart).out 1 2
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences (h.2 hFib)

/-- **HTT Proposition 3.3.2.5, (1) ⇒ (3).** A right fibration is classified by
the functor `rightFibrationSpacesDiagram p` to the opposite of spaces. -/
theorem classifiesCartesianFibration_rightFibrationSpacesDiagram (p : E ⟶ S)
    (hp : rightFibrations p) :
    ClassifiesCartesianFibration p (rightFibrationSpacesDiagram p ≫ spacesOppositeToAmbient.{u}) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let c := rightFibrationAmbientComparison p
  have hpR : IsRightFibration p := (isRightFibration_iff_rightFibrations p).2 hp
  have hq' : IsRightFibration (pullback.snd ambientUniversalProjection.{u}.hom
      (rightFibrationSpacesDiagram p ≫ spacesOppositeToAmbient.{u})) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations_ambientPullback_spaces _)
  refine ⟨((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hpR).1, c.left, Over.w c, fun e _ ↦
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hq').2 _, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change SSet.categoricalEquivalences
    (L.map (coherentKanStraighteningUnit (𝟙 (coherentRealization.obj S)) p).left ≫
      ((coherentKanOppositeSpacesDiagramIso (𝟙 _) (rightFibrationKanDiagram p)
        (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _)).hom.left ≫
      (ambientUniversalPointedPullbackIso (rightFibrationSpacesDiagram p)).inv.left))
  refine SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map
      (categoricalEquivalences_coherentKanStraighteningUnit_left p hp))
    (SSet.categoricalEquivalences.comp_mem _ _ ?_ ?_)
  · exact SSet.categoricalEquivalences.of_isIso ((Over.forget _).mapIso
      (coherentKanOppositeSpacesDiagramIso (𝟙 _) (rightFibrationKanDiagram p)
        (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _))).hom
  · exact SSet.categoricalEquivalences.of_isIso ((Over.forget _).mapIso
      (ambientUniversalPointedPullbackIso (rightFibrationSpacesDiagram p))).inv

end RightClassifier

/-! ### HTT Proposition 3.3.2.5 -/

/-- **HTT Proposition 3.3.2.5, (1) ⇔ (3).** A map of simplicial sets is a
right fibration exactly when it is classified by some functor to the
opposite of spaces. -/
theorem rightFibrations_iff_exists_spaces_classifier {E S : SSet.{u}} (p : E ⟶ S) :
    rightFibrations p ↔
      ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
        ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient.{u}) :=
  ⟨fun hp ↦ ⟨_, classifiesCartesianFibration_rightFibrationSpacesDiagram p hp⟩,
    fun ⟨_, hg⟩ ↦ hg.rightFibrations_of_spaces⟩

/-- **HTT Proposition 3.3.2.5.** Let `p : E ⟶ S` be a Cartesian fibration of
simplicial sets. The following are equivalent:

1. `p` is a right fibration;
2. every functor `S ⟶ Cat∞ᵒᵖ` classifying `p` factors through `Sᵒᵖ ⊆ Cat∞ᵒᵖ`;
3. there exists a functor `S ⟶ Sᵒᵖ` which classifies `p`.

The hypothesis `hχ` is the existence of a classifying functor for `p`
(HTT Remark 3.3.2.3, resting on HTT Theorem 3.2.0.1), which the printed
argument uses for (2) ⇒ (3); it implies that `p` is a Cartesian fibration.
The implications (1) ⇒ (2), (1) ⇒ (3) and (3) ⇒ (1) do not use it. -/
theorem rightFibrationClassification_tfae {E S : SSet.{u}} (p : E ⟶ S)
    (hχ : ∃ χ, ClassifiesCartesianFibration p χ) :
    List.TFAE
      [rightFibrations p,
        ∀ χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u},
          ClassifiesCartesianFibration p χ →
            ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
              g ≫ spacesOppositeToAmbient.{u} = χ,
        ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
          ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient.{u})] := by
  tfae_have 1 → 2 := fun hp _ h ↦ h.exists_factor_spaces_of_rightFibrations hp
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨χ, hχ⟩ := hχ
    obtain ⟨g, rfl⟩ := h χ hχ
    exact ⟨g, hχ⟩
  tfae_have 3 → 1 := (rightFibrations_iff_exists_spaces_classifier p).2
  tfae_finish

/-- The existence statement of HTT Remark 3.3.2.3 in the working universe: every
Cartesian fibration `p : E ⟶ S` of simplicial sets admits a functor
`S ⟶ Cat∞ᵒᵖ` classifying it (HTT Definition 3.3.2.2). -/
@[expose] def CartesianFibrationsAdmitClassifiers : Prop :=
  ∀ ⦃E S : SSet.{u}⦄ (p : E ⟶ S), IsCartesianFibration p →
    ∃ χ, ClassifiesCartesianFibration p χ

/-- **HTT Proposition 3.3.2.5**, in the printed form: for a Cartesian fibration
`p : E ⟶ S`, conditions (1)–(3) are equivalent. The hypothesis `hClass` is the
existence statement of HTT Remark 3.3.2.3 for all Cartesian fibrations
(`CartesianFibrationsAdmitClassifiers`); it is used only for (2) ⇒ (3). -/
theorem rightFibrationClassification_tfae_of_classifiers
    (hClass : CartesianFibrationsAdmitClassifiers.{u}) {E S : SSet.{u}} (p : E ⟶ S)
    (hp : IsCartesianFibration p) :
    List.TFAE
      [rightFibrations p,
        ∀ χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u},
          ClassifiesCartesianFibration p χ →
            ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
              g ≫ spacesOppositeToAmbient.{u} = χ,
        ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
          ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient.{u})] :=
  rightFibrationClassification_tfae p (hClass p hp)

/-- **HTT Remark 3.3.2.3** (existence): every Cartesian fibration of simplicial sets
admits a classifying functor. This is `exists_classifiesCartesianFibration`, which
rests on HTT Theorem 3.2.0.1. -/
theorem cartesianFibrationsAdmitClassifiers : CartesianFibrationsAdmitClassifiers.{u} :=
  fun _ _ _ hp ↦ exists_classifiesCartesianFibration hp

/-- **HTT Proposition 3.3.2.5.** Let `p : E ⟶ S` be a Cartesian fibration of
simplicial sets. The following are equivalent:

1. `p` is a right fibration;
2. every functor `S ⟶ Cat∞ᵒᵖ` classifying `p` factors through `Sᵒᵖ ⊆ Cat∞ᵒᵖ`;
3. there exists a functor `S ⟶ Sᵒᵖ` which classifies `p`. -/
theorem rightFibrationClassification_tfae_of_isCartesianFibration {E S : SSet.{u}}
    (p : E ⟶ S) (hp : IsCartesianFibration p) :
    List.TFAE
      [rightFibrations p,
        ∀ χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ ambientOppositeCatInfinity.{u},
          ClassifiesCartesianFibration p χ →
            ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
              g ≫ spacesOppositeToAmbient.{u} = χ,
        ∃ g : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}.op,
          ClassifiesCartesianFibration p (g ≫ spacesOppositeToAmbient.{u})] :=
  rightFibrationClassification_tfae_of_classifiers cartesianFibrationsAdmitClassifiers p hp

end

end HigherToposTheory
