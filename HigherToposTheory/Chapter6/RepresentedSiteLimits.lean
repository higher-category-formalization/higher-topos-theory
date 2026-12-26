module

public import HigherToposTheory.Chapter6.RepresentedConeLocality
public import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
public import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter5.CovariantLimitRestriction
public import HigherToposTheory.Chapter7.WielandCoveringSieveLimits

import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.CovariantLimitRestriction
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation

/-!
# Represented limits of printed Yoneda site cones

The actual contravariant represented diagram on a printed Yoneda cocone
has the same limit condition as evaluating the original presheaf on the
actual opposite site cone. The comparison uses the actual represented
left fibrations, their restrictions, and the universe-lifted section
comparison. It applies the corrected HTT Lemma 5.5.2.1 to the locality
condition in [Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017). The site comparison uses the actual
left-fibration section restrictions in their original and lifted universes,
with the canonical base changes. It therefore applies to the entire
represented cone of the original Wieland loop-space presheaf.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.LocalEquivalences

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- For arbitrary restriction of diagram shapes, evaluation of the literal
printed Yoneda map is classified by the actual represented left fibration. -/
theorem geometric_printedEvaluation_sectionRestriction
    {A : SSet.{u}} [A.Quasicategory] {B T : SSet.{u+1}}
    (x : A _⦋0⦌) (g : B ⟶ (SSet.uliftFunctor.{u+1,u}.obj A)) (d : T ⟶ B) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction d
        (simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ (SSet.uliftFunctor.{u+1,u}.obj A))) g) ↔
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction d pointedSpacesProjection
        (g ≫ printedYonedaEmbedding A ≫
          evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})) := by
  let B₀ := realizationSingularCategory A
  let a : NativeCoherentOpposite.O B₀ := op (printedYonedaObject x)
  let h : ∀ b : NativeCoherentOpposite.O B₀, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦ rsKan A _ b.unop
  let j := evaluationPresentation A
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift (NativeCoherentOpposite.O B₀))).op
  have hD : ∀ b c : coherentYonedaLift (NativeCoherentOpposite.O B₀), (b ⟶[SSet.{u + 1}] c).KanComplex :=
    fun b c ↦ (kanComplex_ulift_iff _).2 (rsKan A c.down.unop b.down.unop)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift (NativeCoherentOpposite.O B₀))).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift (NativeCoherentOpposite.O B₀))) _ _ hD
  let : D.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u+1,u}.obj A)).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let b := coherentCovariantYonedaDiagram (g ≫ j) a h
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : Δ[0] ⟶ D)
  let P := Over.mk (pullback.snd p (g ≫ j))
  let Q := Over.mk (pullback.snd pointedSpacesProjection b)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (g ≫ j)) hp
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
      leftFibrations_pointedSpacesProjection
  have e : P ≅ Q := coherentCovariantYonedaDiagramIso (g ≫ j) a h
  let p₀ := simplicialUndercategoryProjection
    (SSet.const (ULift.up x) : Δ[0] ⟶ (SSet.uliftFunctor.{u+1,u}.obj A))
  let P₀ := Over.mk (pullback.snd p₀ g)
  have hp₀ : leftFibrations p₀ := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP₀ : leftFibrations P₀.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p₀ g) hp₀
  have hz := pointUnderComparison_pullback_zigzag j (ULift.up x) g
    (fun t ↦ geometric_rightMap_of_categorical j
      (evaluationPresentation_isCategoricalEquivalence A).categoricalEquivalences _ _)
  rw [evaluationPresentation_vertex] at hz
  have hz' : LeftFibrationCovariantZigzag P₀ P := hz
  have h₀ := (geometric_restrict_of_pullback p₀ g d).symm.trans
    ((geometric_restrict_of_leftZigzag hP₀ hP hz' (𝟙 _) d).trans
      (geometric_restrict_of_pullback p (g ≫ j) d))
  have hb : g ≫ printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} = b :=
    (congrArg (g ≫ ·) (embedding_evaluation x)).trans (covariantYoneda_precomp g j a h)
  rw [hb]
  apply h₀.trans
  exact (geometric_restrict_of_pullback p (g ≫ j) d).symm.trans
    ((geometric_restrict_of_leftZigzag hP hQ (LeftFibrationCovariantZigzag.of_iso e hQ) (𝟙 _) d).trans
      (geometric_restrict_of_pullback pointedSpacesProjection b d))

/-- The lift of a section restriction along a left-cone inclusion has the same
homotopy-equivalence condition as the original section restriction. -/
theorem liftedConeSectionRestriction_iff {C K E : SSet.{u}} (p : E ⟶ C)
    (hp : leftFibrations p) (g : simplicialLeftCone K ⟶ C) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u+1,u}).obj K))
        ((SSet.uliftFunctor.{u+1,u}).map p)
        ((printedYonedaLiftedConeIso K).inv ≫ (SSet.uliftFunctor.{u+1,u}).map g)) ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p g) := by
  let L := SSet.uliftFunctor.{u+1,u}
  let b := printedYonedaLiftedConeIso K
  let a := Iso.refl (L.obj K)
  let y := Iso.refl (L.obj C)
  let i := simplicialLeftConeDiagram.app K
  let i' := simplicialLeftConeDiagram.app (L.obj K)
  let g' := b.inv ≫ L.map g
  have hi : L.map i ≫ b.hom = a.hom ≫ i' := by
    rw [Iso.refl_hom, Category.id_comp]
    exact uliftStdJoinIso_inr.{u, u+1} ⦋0⦌ K
  have hg : L.map g ≫ y.hom = b.hom ≫ g' := by
    rw [Iso.refl_hom, Category.comp_id]
    exact (Iso.hom_inv_id_assoc b _).symm
  have hsq := uliftSectionSpaceIso_restriction.{u,u+1} i p g a b y i' g' hi hg
  let r := sectionSpaceRestriction i p g
  let p' := L.map p ≫ y.hom
  have hp' : leftFibrations p' := by
    apply leftFibrations.comp_mem
    · apply (leftFibrations_iff_op_rightFibrations _).2
      change rightFibrations (L.map (SSet.opFunctor.map p))
      exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)
    · exact leftFibrations.of_isIso _
  have hh : HasSimplicialHomotopyInverse (sectionSpaceRestriction i' p' g') ↔
      HasSimplicialHomotopyInverse r := by
    rw [geometric_restrict_iff_of_left hp', geometric_restrict_iff_of_left hp,
      ← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} r,
      ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (L.map r)
        (uliftSectionSpaceIso p (i ≫ g) a y (i' ≫ g') (by
          rw [L.map_comp, Category.assoc, hg, ← Category.assoc, hi, Category.assoc])).hom]
    rw [hsq, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  have hpp : p' = L.map p := Category.comp_id _
  rw [hpp] at hh
  exact hh

/-- The native limit condition of a represented cocone is exactly restriction
of sections of the original represented left fibration along its opposite
base, in the original universe of the cocone. -/
theorem representedCocone_limit_iff_underSections
    {C K : SSet.{u+1}} [C.Quasicategory] (z : C _⦋0⦌) (q : simplicialRightCone K ⟶ C) :
    IsLimitDiagram (representedCocone z q) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app K.op)
          (simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm z) :
            (Δ[0] : SSet.{u+1}) ⟶ C.op)) (oppositeCoconeDiagram q)) := by
  let : C.op.Quasicategory := quasicategory_op
  let x : C.op _⦋0⦌ := SSet.opObjEquiv.symm z
  let V := SSet.uliftFunctor.{u+2,u+1}
  let : (V.obj C.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let g := oppositeCoconeDiagram q
  let g' := (printedYonedaLiftedConeIso K.op).inv ≫ V.map g
  let i' := simplicialLeftConeDiagram.app (V.obj K.op)
  let p := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C.op)
  let p' := simplicialUndercategoryProjection (SSet.const (ULift.up x) : Δ[0] ⟶ V.obj C.op)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hp' : leftFibrations p' := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hEval := geometric_printedEvaluation_sectionRestriction x g' i'
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' p' g') ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' pointedSpacesProjection
      (representedCocone z q)) at hEval
  rw [← geometric_restrict_iff_of_left hp', ← geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
    at hEval
  have e : Over.mk (V.map p) ≅ Over.mk p' :=
    Over.isoMk (liftedPointUnderIso x) (liftedPointUnderIso_projection x)
  have hz := (LeftFibrationCovariantZigzag.of_iso e hp').sectionRestriction_iff g' i'
  exact (isLimitDiagram_iff_pointedSectionRestriction _).trans
    (hEval.symm.trans (hz.symm.trans (liftedConeSectionRestriction_iff p hp g)))

/-- Restriction of sections commutes with base change of a left fibration
along any given diagram, preserving the actual homotopy-equivalence test. -/
theorem sectionRestriction_iff_generalBaseChange {A B E S T : SSet.{u}}
    (i : A ⟶ B) (p : E ⟶ T) (hp : leftFibrations p) (g : S ⟶ T) (b : B ⟶ S) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (b ≫ g)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (pullback.snd p g) b) := by
  have hq := leftFibrations.of_isPullback (IsPullback.of_hasPullback p g) hp
  let : (sectionSpace p (b ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (i ≫ b ≫ g)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace (pullback.snd p g) b).KanComplex := kanComplex_sectionSpace_left hq _
  let : (sectionSpace (pullback.snd p g) (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hq _
  let a := sectionSpaceBaseChange p g b (b ≫ g) rfl
  let c := sectionSpaceBaseChange p g (i ≫ b) (i ≫ b ≫ g) (Category.assoc _ _ _)
  have h : sectionSpaceRestriction i p (b ≫ g) ≫ c =
      a ≫ sectionSpaceRestriction i (pullback.snd p g) b :=
    CovariantLimitRestriction.sectionRestriction_baseChange_general i p g b
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ a c h, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ (inv a) (inv c)
  apply (IsIso.eq_inv_comp a).2
  calc
    a ≫ sectionSpaceRestriction i (pullback.snd p g) b ≫ inv c =
        (a ≫ sectionSpaceRestriction i (pullback.snd p g) b) ≫ inv c := (Category.assoc _ _ _).symm
    _ = (sectionSpaceRestriction i p (b ≫ g) ≫ c) ≫ inv c := congrArg (· ≫ inv c) h.symm
    _ = sectionSpaceRestriction i p (b ≫ g) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Turn the native original site cocone into its actual opposite cone, using
the canonical comparison of the two orders of lifting and passing to the opposite. -/
def siteOppositeCocone {A : SSet.{u}} {K : SSet.{u+1}}
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    simplicialLeftCone K.op ⟶ (SSet.uliftFunctor.{u+1,u}).obj A.op := by
  exact oppositeCoconeDiagram b ≫ (liftedOpposite A).inv

theorem siteOppositeCocone_yoneda {A : SSet.{u}} {K : SSet.{u+1}}
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    siteOppositeCocone b ≫ printedOppositeYonedaEmbedding A =
      oppositeCoconeDiagram (b ≫ printedYonedaEmbedding A) := by
  unfold siteOppositeCocone printedOppositeYonedaEmbedding
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The actual original presheaf values on the opposite site cone. -/
def sitePresheafCone {A : SSet.{u}} {K : SSet.{u+1}}
    (z : (printedPresheaves A) _⦋0⦌)
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    simplicialLeftCone K.op ⟶ spaces.{u} :=
  siteOppositeCocone b ≫ (functionSpaceVertexEquiv _ _).symm z

/-- The native represented limit test on the literal printed Yoneda image of
an original site cocone agrees with the limit test on its actual presheaf values. -/
theorem isLimitDiagram_representedYonedaSiteCone_iff {A : SSet.{u}} [A.Quasicategory]
    {K : SSet.{u+1}} (z : (printedPresheaves A) _⦋0⦌)
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    IsLimitDiagram (representedCocone z (b ≫ printedYonedaEmbedding A)) ↔
      IsLimitDiagram (sitePresheafCone z b) := by
  let C := printedPresheaves A
  let : C.op.Quasicategory := quasicategory_op
  let p := simplicialUndercategoryProjection
    (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{u+1}) ⟶ C.op)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  let i := simplicialLeftConeDiagram.app K.op
  let g := printedOppositeYonedaEmbedding A
  let k := siteOppositeCocone b
  let f := (functionSpaceVertexEquiv _ _).symm z
  have hz := printedOppositeYonedaRepresentedFamily_zigzag_of_original A f
  unfold printedOppositeYonedaRepresentedFamily at hz
  rw [Equiv.apply_symm_apply] at hz
  change LeftFibrationCovariantZigzag (Over.mk (pullback.snd p g))
    (Over.mk (pullback.snd pointedSpacesProjection f)) at hz
  have h₀ := sectionRestriction_iff_generalBaseChange i p hp g k
  have h₁ := hz.sectionRestriction_iff k i
  have h₂ := sectionRestriction_iff_generalBaseChange i pointedSpacesProjection
    leftFibrations_pointedSpacesProjection f k
  rw [representedCocone_limit_iff_underSections, ← siteOppositeCocone_yoneda,
    isLimitDiagram_iff_pointedSectionRestriction]
  exact h₀.trans (h₁.trans h₂.symm)

/-- Turn a literal opposite site cone into its original site cocone via the
actual opposite equivalence. -/
def siteCoconeOfOpposite {A : SSet.{u}} {K : SSet.{u+1}}
    (κ : simplicialLeftCone K.op ⟶ (SSet.uliftFunctor.{u+1,u}).obj A.op) :
    simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A := by
  let : SSet.opFunctor.{u+1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact SSet.opFunctor.preimage
    ((oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ κ ≫ (liftedOpposite A).hom)

@[simp]
theorem siteOppositeCocone_siteCoconeOfOpposite {A : SSet.{u}} {K : SSet.{u+1}}
    (κ : simplicialLeftCone K.op ⟶ (SSet.uliftFunctor.{u+1,u}).obj A.op) :
    siteOppositeCocone (siteCoconeOfOpposite κ) = κ := by
  let : SSet.opFunctor.{u+1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  unfold siteOppositeCocone siteCoconeOfOpposite oppositeCoconeDiagram
  rw [Functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The opposite site cone restricts to the actual opposite of the original
site diagram. -/
private theorem siteOppositeCocone_base {A : SSet.{u}} {K : SSet.{u+1}}
    (b : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj A) :
    simplicialLeftConeDiagram.app K.op ≫ siteOppositeCocone b =
      opFunctor.map (simplicialRightConeDiagram.app K ≫ b) ≫ (liftedOpposite A).inv := by
  rw [siteOppositeCocone, ← Category.assoc]
  exact congrArg (· ≫ (liftedOpposite A).inv) (oppositeCoconeDiagram_restrict b)


section Wieland

open WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (S : Sieve (⟨n⟩ : WielandObj p))

/-- The actual larger opposite of the sieve indexing nerve is identified
with the lifted nerve of the actual opposite ordinary sieve category. -/
def wielandSieveOppositeIndexIso :
    ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandSieveSlice S))).op ≅
      (SSet.uliftFunctor.{1,0}).obj (nerve (WielandSieveSlice S)ᵒᵖ) :=
  (liftedOpposite (nerve (WielandSieveSlice S))).symm ≪≫
    (SSet.uliftFunctor.{1,0}).mapIso (nerveOpIso (WielandSieveSlice S)).symm

/-- The opposite site cone on the actual covering slice and its actual
arrows, before applying the loop-space presheaf. -/
def wielandSieveOppositeSiteCone :
    simplicialLeftCone (((SSet.uliftFunctor.{1,0}).obj (nerve (WielandSieveSlice S))).op) ⟶
      (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op :=
  simplicialLeftConeFunctor.map (wielandSieveOppositeIndexIso S).hom ≫
    (printedYonedaLiftedConeIso (nerve (WielandSieveSlice S)ᵒᵖ)).inv ≫
      (SSet.uliftFunctor.{1,0}).map (nerveLeftCone (wielandSieveSliceCocone S).op) ≫
        (SSet.uliftFunctor.{1,0}).map (nerveOpIso (WielandObj p)).hom

/-- The original site cocone corresponding to the actual opposite covering-sieve cone. -/
def wielandSieveSiteCocone :
    simplicialRightCone ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandSieveSlice S))) ⟶
      (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)) :=
  siteCoconeOfOpposite (wielandSieveOppositeSiteCone S)

/-- The base of the actual original-site covering cone is literally the
lifted nerve of the forgetful source functor of the sieve. -/
theorem wielandSieveSiteCocone_base :
    simplicialRightConeDiagram.app _ ≫ wielandSieveSiteCocone S =
      (SSet.uliftFunctor.{1,0}).map (nerveMap (wielandSieveSliceSource S)) := by
  let L := SSet.uliftFunctor.{1,0}
  let G := wielandSieveSliceSource S
  let A := nerve (WielandObj p)
  let J := nerve (WielandSieveSlice S)
  have h := siteOppositeCocone_base (wielandSieveSiteCocone S)
  rw [wielandSieveSiteCocone, siteOppositeCocone_siteCoconeOfOpposite] at h
  have hbase : simplicialLeftConeDiagram.app (L.obj J).op ≫ wielandSieveOppositeSiteCone S =
      opFunctor.map (L.map (nerveMap G)) ≫ (liftedOpposite A).inv := by
    unfold wielandSieveOppositeSiteCone
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc]
    change (wielandSieveOppositeIndexIso S).hom ≫
      (simplicialLeftConeDiagram.app (L.obj (nerve (WielandSieveSlice S)ᵒᵖ)) ≫
        (printedYonedaLiftedConeIso (nerve (WielandSieveSlice S)ᵒᵖ)).inv ≫
          L.map (nerveLeftCone (wielandSieveSliceCocone S).op) ≫
            L.map (nerveOpIso (WielandObj p)).hom) = _
    rw [← Category.assoc (simplicialLeftConeDiagram.app _), printedYonedaLiftedConeIso_diagram,
      ← Functor.map_comp_assoc, simplicialLeftConeDiagram_nerveLeftCone]
    unfold wielandSieveOppositeIndexIso
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc,
      nerveMap_op_comp_nerveOpIso_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    ext d x
    rfl
  rw [hbase] at h
  exact SSet.opFunctor.map_injective ((cancel_mono (liftedOpposite A).inv).1 h.symm)

/-- The apex of the original site cocone is the actual covered quotient object. -/
theorem wielandSieveSiteCocone_apex :
    (wielandSieveSiteCocone S).app (op ⦋0⦌)
      (simplicialRightConeVertex ((SSet.uliftFunctor.{1,0}).obj
        (nerve (WielandSieveSlice S)))) = ULift.up (nerveVertex (⟨n⟩ : WielandObj p)) := by
  let L := SSet.uliftFunctor.{1,0}
  let A := nerve (WielandObj p)
  let J := nerve (WielandSieveSlice S)
  let v := simplicialRightConeVertex (L.obj J)
  let w := simplicialLeftConeVertex (L.obj J).op
  have h := oppositeCocone_apex (wielandSieveSiteCocone S)
  have h' := congrArg ((liftedOpposite A).inv.app (op ⦋0⦌)) h
  change (siteOppositeCocone (wielandSieveSiteCocone S)).app (op ⦋0⦌) w =
    (liftedOpposite A).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm ((wielandSieveSiteCocone S).app (op ⦋0⦌) v)) at h'
  rw [wielandSieveSiteCocone, siteOppositeCocone_siteCoconeOfOpposite] at h'
  have hv : (wielandSieveOppositeSiteCone S).app (op ⦋0⦌) w =
      ULift.up (SSet.opObjEquiv.symm (nerveVertex (⟨n⟩ : WielandObj p))) := by
    unfold wielandSieveOppositeSiteCone
    let e := wielandSieveOppositeIndexIso S
    have ha : (simplicialLeftConeFunctor.map e.hom).app (op ⦋0⦌) w =
        simplicialLeftConeVertex (L.obj (nerve (WielandSieveSlice S)ᵒᵖ)) := by
      change (simplicialLeftConeFunctor.map e.hom).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialLeftConePoint.app _)) = SSet.yonedaEquiv (simplicialLeftConePoint.app _)
      rw [← SSet.yonedaEquiv_comp, ← simplicialLeftConePoint.naturality]
      rfl
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [ha, liftedCone_apex]
    have hpt : (nerveLeftCone (wielandSieveSliceCocone S).op).app (op ⦋0⦌)
        (simplicialLeftConeVertex (nerve (WielandSieveSlice S)ᵒᵖ)) =
          nerveVertex (op (⟨n⟩ : WielandObj p)) := by
      change (nerveLeftCone (wielandSieveSliceCocone S).op).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialLeftConePoint.app _)) =
          SSet.yonedaEquiv (nervePoint (wielandSieveSliceCocone S).op.pt)
      rw [← SSet.yonedaEquiv_comp, simplicialLeftConePoint_nerveLeftCone]
    change ULift.up ((nerveOpIso (WielandObj p)).hom.app (op ⦋0⦌)
      ((nerveLeftCone (wielandSieveSliceCocone S).op).app (op ⦋0⦌)
        (simplicialLeftConeVertex (nerve (WielandSieveSlice S)ᵒᵖ)))) = _
    rw [hpt]
    apply ULift.ext
    rfl
  rw [hv] at h'
  apply SSet.opObjEquiv.symm.injective
  apply (ConcreteCategory.bijective_of_isIso ((liftedOpposite A).inv.app (op ⦋0⦌))).1
  exact h'.symm

/-- A strict diagram on the original site evaluates on its actual sieve cone,
up to the canonical change of opposite index. -/
theorem wielandSieveSiteCocone_strictValues
    (F : (WielandObj p)ᵒᵖ ⥤ SSet.{0}) (hF : ∀ x, (F.obj x).KanComplex)
    (z : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌)
    (hz : printedPresheafMap _ z =
      (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom ≫
        strictKanDiagramNerve F hF) :
    sitePresheafCone z (wielandSieveSiteCocone S) =
      simplicialLeftConeFunctor.map (wielandSieveOppositeIndexIso S).hom ≫
        strictKanCone (nerveLeftCone (wielandSieveSliceCocone S).op) F hF := by
  rw [sitePresheafCone, wielandSieveSiteCocone, siteOppositeCocone_siteCoconeOfOpposite]
  change _ ≫ printedPresheafMap _ z = _
  rw [hz]
  unfold wielandSieveOppositeSiteCone strictKanCone
  simp only [Category.assoc, Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp_assoc,
    Iso.hom_inv_id]
  rfl

theorem wielandSieveSiteCocone_values (K : CompactlyGeneratedWeakHausdorff.{0}) :
    sitePresheafCone (circleLoopSpacePresheaf p (cgForgetToTop.obj K)) (wielandSieveSiteCocone S) =
      simplicialLeftConeFunctor.map (wielandSieveOppositeIndexIso S).hom ≫ wielandLoopSieveCone S K :=
  wielandSieveSiteCocone_strictValues S _ _ _ (printedPresheafMap_circleLoopSpacePresheaf p _)

/-- For a strict presheaf the original represented sieve test is equivalent
to the limit test on its ordinary category of covering arrows. -/
theorem wielandSieveSiteCocone_represented_iff
    (F : (WielandObj p)ᵒᵖ ⥤ SSet.{0}) (hF : ∀ x, (F.obj x).KanComplex)
    (z : (printedPresheaves (nerve (WielandObj p))) _⦋0⦌)
    (hz : printedPresheafMap _ z =
      (SSet.uliftFunctor.{1,0}.mapIso (nerveOpIso (WielandObj p)).symm).hom ≫
        strictKanDiagramNerve F hF) :
    IsLimitDiagram (representedCocone z
      (wielandSieveSiteCocone S ≫ printedYonedaEmbedding (nerve (WielandObj p)))) ↔
    IsLimitDiagram (strictKanCone (nerveLeftCone (wielandSieveSliceCocone S).op) F hF) := by
  rw [isLimitDiagram_representedYonedaSiteCone_iff, wielandSieveSiteCocone_strictValues S F hF z hz]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map (wielandSieveOppositeIndexIso S).hom)) _).symm

/-- For the actual F′ loop presheaf, the represented printed Yoneda cone of
every original Wieland covering sieve is a limit. -/
theorem wielandSieveSiteCocone_represented_isLimit (K : CompactlyGeneratedWeakHausdorff.{0})
    (hS : S ∈ wielandTopology p ⟨n⟩) :
    IsLimitDiagram (representedCocone (circleLoopSpacePresheaf p (cgForgetToTop.obj K))
      (wielandSieveSiteCocone S ≫ printedYonedaEmbedding (nerve (WielandObj p)))) :=
  (wielandSieveSiteCocone_represented_iff S _ _ _ (printedPresheafMap_circleLoopSpacePresheaf p _)).2
    (wielandLoopSieveCone_isLimit S hS K)

end Wieland

end

end HigherToposTheory.LocalEquivalences
