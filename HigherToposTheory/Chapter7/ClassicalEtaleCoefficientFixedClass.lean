module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientFixedStages

/-! The whole coefficient comparison gives the existing charted class at
every fixed Kan coefficient. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison SliceClassification

universe u v

noncomputable section
attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

private theorem whiskerLeft_endpoint_casts {T K V : SSet.{v}} (s : T ⟶ K)
    {p q : K ⟶ V} {a b a' b' : T ⟶ V} (ha : s ≫ p = a) (hb : s ≫ q = b)
    (h₀ : a = a') (h₁ : b = b') (φ : functorHomotopyObj p ⟶ functorHomotopyObj q) :
    natTransWhiskerLeft s (ha.trans h₀) (hb.trans h₁) φ =
      eqToHom (congrArg functorHomotopyObj h₀.symm) ≫ natTransWhiskerLeft s ha hb φ ≫
        eqToHom (congrArg functorHomotopyObj h₁) := by
  subst a' b'
  simp

private theorem whiskerLeft_inverse {T K V : SSet.{v}} (s : T ⟶ K)
    {p q : K ⟶ V} {a b : T ⟶ V} (ha : s ≫ p = a) (hb : s ≫ q = b)
    (φ : functorHomotopyObj p ≅ functorHomotopyObj q)
    (ψ : functorHomotopyObj a ≅ functorHomotopyObj b)
    (h : natTransWhiskerLeft s ha hb φ.hom = ψ.hom) :
    natTransWhiskerLeft s hb ha φ.inv = ψ.inv := by
  apply (cancel_mono ψ.hom).1
  rw [← h, ← natTransWhiskerLeft_comp, Iso.inv_hom_id, natTransWhiskerLeft_id, h, Iso.inv_hom_id]

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (dI : letI := I; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

set_option maxHeartbeats 800000 in
private theorem coefficientBaseComparison_fixed_class (W : KanCat.{u}) :
    natTransWhiskerLeft (strictSlice J (X := X) W)
      (liftedEvaluatedBase_slice J X W)
      ((literalBoundedMappingFamily_fixed J hX W).trans (boundedSourceBase_slice J X W))
      (natTransHom (coefficientBaseComparison J hX I hIcof hIw dI)) =
      (chartedBoundedSourceBaseIso J hX I hIcof hIw dI W).hom := by
  let s := strictSlice J (X := X) W
  let E := liftMappingHomotopy (boundedSourceTransportViaPrintedPairing J X)
  let N := liftMappingHomotopy (chartSourceChange J hX)
  let P := pairedCompletedComparison J hX
  let L := pairedKanEndpointComparison J hX
  let he₀ := strictSlice_lift_mapping J W (uncurry (boundedMappingDiagram J X))
  let he₁ := strictSlice_lift_mapping J W (smallIntrinsicSource J X)
  let hc := chartSource_slice_lift J hX W
  let hs := pairedStrictSource_slice J hX W
  let hl := literalBoundedMappingFamily_fixed J hX W
  let hv := evaluated_slice_lift J (X := X) W
  let hm := boundedSourceBase_slice J X W
  let e := natTransHom (liftMappingHomotopy (evaluatedToIntrinsicSlice J (X := X) W))
  let n := natTransHom (liftMappingHomotopy (intrinsicToChartSlice J hX W))
  let l := (fixedCompletedHomEndpointIso C J X (constantCoefficient W.obj)).hom
  let := pairedCompletedComparison_isIso J hX I hIcof hIw dI
  let := pairedCompletedSlice_isIso J hX I hIcof hIw dI W
  let p := asIso (natTransHom P)
  let pW := asIso (natTransHom (pairedCompletedSlice J hX W))
  have hE : natTransWhiskerLeft s he₀ he₁ (natTransHom E) = e :=
    coefficientBaseComparison_restrict_lift J W (boundedSourceTransportViaPrintedPairing J X)
  have hN : natTransWhiskerLeft s he₁ hc.symm (natTransHom N) = n :=
    coefficientBaseComparison_restrict_lift J W (chartSourceChange J hX)
  have hP₀ : natTransWhiskerLeft s rfl rfl p.hom = pW.hom :=
    natTransWhiskerLeft_natTransHom s rfl rfl P (pairedCompletedSlice J hX W) rfl
  have hP : natTransWhiskerLeft s rfl rfl p.inv = pW.inv :=
    whiskerLeft_inverse s rfl rfl p pW hP₀
  have hL : natTransWhiskerLeft s hs hl (natTransHom L) = l :=
    coefficientBaseComparison_restrict_KanEndpoint J hX W
  have hN' : natTransWhiskerLeft s he₁ rfl (natTransHom N) =
      n ≫ eqToHom (congrArg functorHomotopyObj hc) := by
    simpa only [eqToHom_refl, Category.id_comp] using
      whiskerLeft_endpoint_casts s he₁ hc.symm rfl hc (natTransHom N) |>.trans
        (congrArg (fun x ↦ eqToHom rfl ≫ x ≫ eqToHom (congrArg functorHomotopyObj hc)) hN)
  have hL' : natTransWhiskerLeft s rfl hl (natTransHom L) =
      eqToHom (congrArg functorHomotopyObj hs) ≫ l := by
    simpa only [eqToHom_refl, Category.comp_id] using
      whiskerLeft_endpoint_casts s hs hl hs.symm rfl (natTransHom L) |>.trans
        (congrArg (fun x ↦ eqToHom (congrArg functorHomotopyObj hs) ≫ x ≫ eqToHom rfl) hL)
  rw [coefficientBaseComparison_class]
  change natTransWhiskerLeft s (he₀.trans hv) (hl.trans hm)
    (natTransHom E ≫ natTransHom N ≫ p.inv ≫ natTransHom L) = _
  rw [whiskerLeft_endpoint_casts s he₀ hl hv hm,
    natTransWhiskerLeft_comp s he₀ he₁ hl,
    natTransWhiskerLeft_comp s he₁ rfl hl,
    natTransWhiskerLeft_comp s rfl rfl hl, hE, hN', hP, hL']
  simp only [chartedBoundedSourceBaseIso, Iso.trans_hom, eqToIso.hom, asIso_hom, Iso.symm_hom,
    Category.assoc, e, n, pW, l]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
