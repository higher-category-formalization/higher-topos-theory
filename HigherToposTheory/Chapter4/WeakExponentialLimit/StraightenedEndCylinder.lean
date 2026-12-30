module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening
public import HigherToposTheory.Chapter2.CoherentDiagramMapping
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening
import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# The original transformation comparison after straightening

Read a parameterized presheaf transformation on the two original right
fibrations. The comparison homotopy is exactly a cylinder of slice maps,
with parameter the *entire* right mapping space of diagrams. Existence of
this cylinder does not imply surjectivity on components.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial CategoryTheory.Prod SimplicialUnstraightening

universe u

namespace HigherToposTheory.WeakExponentialLimit.EndStraightening

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SimplicialPresheaf.ParameterizedTransformation

variable {K C T : SSet.{u}} {Z E : K ⟶ C} (d : EndStraightening Z E)

/-- Actual unstraightening of a presheaf family, transported at its two ends
by the chosen slice maps. No inverse for the end comparison is used here. -/
def readFamily (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf T) :
    SliceParameterizedMap (endSourceFibration K) (endTargetFibration Z E) T :=
  ⟨(d.fromOriginal.left ▷ T) ≫ coherentUnstraighteningParameterizedMap
    d.source.val.presheaf (𝟙 _) a ≫ d.toOriginal.left, by
      rw [Category.assoc, Category.assoc, Over.w]
      erw [coherentUnstraighteningParameterizedMap_over, whiskerRight_fst_assoc, Over.w]⟩

/-- Readback agrees with the enriched Hom comparison for every parameter,
not just individual simplices or transformations. -/
theorem toEnd_family
    (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf T) :
    endFamilyEquiv Z E T (mappingHomEquiv a ≫ d.toEnd) = d.readFamily a := by
  apply (endFamilyEquiv Z E T).symm.injective
  rw [Equiv.symm_apply_apply, ← cancel_mono (endSliceMappingIso Z E).hom]
  simp only [toEnd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro t
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [mappingHomEquiv_app, endSliceMappingIso_hom_app,
    ← SSet.yonedaEquiv_symm_comp, endFamilyEquiv_comp_parameter, Equiv.apply_symm_apply]
  apply Subtype.ext
  let k := SSet.yonedaEquiv.symm t
  change (d.fromOriginal.left ▷ stdSimplex.obj n) ≫
      coherentUnstraighteningParameterizedMap d.source.val.presheaf (𝟙 _)
        (a.reparameterize k) ≫ d.toOriginal.left =
    _ ◁ k ≫ (d.fromOriginal.left ▷ T) ≫
      coherentUnstraighteningParameterizedMap d.source.val.presheaf (𝟙 _) a ≫ d.toOriginal.left
  rw [coherentUnstraighteningParameterizedMap_reparameterize, Category.assoc,
    whisker_exchange_assoc]
  rfl

/-- The cylinder criterion keeps both base labels fixed throughout. Its
first face uses the prescribed presheaf transformation on the actual slice;
the other is the pullback lift of the specified end family. -/
theorem toEnd_homotopy_iff
    (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf T)
    (s : T ⟶ comparisonEnd Z E) :
    Nonempty (SSet.Homotopy (mappingHomEquiv a ≫ d.toEnd) s) ↔
      ∃ H : SliceParameterizedMap (endSourceFibration K) (endTargetFibration Z E) (T ⊗ Δ[1]),
        H.reparameterize SSet.ι₀ = d.readFamily a ∧
        H.reparameterize SSet.ι₁ = endFamilyEquiv Z E T s := by
  rw [← d.toEnd_family]
  constructor
  · rintro ⟨h⟩
    refine ⟨endFamilyEquiv Z E _ h.h, ?_, ?_⟩
    · rw [← endFamilyEquiv_comp_parameter, h.h₀]
    · rw [← endFamilyEquiv_comp_parameter, h.h₁]
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨simplicialHomotopyOfCylinder ((endFamilyEquiv Z E _).symm H) ?_ ?_⟩
    all_goals
      apply (endFamilyEquiv Z E T).injective
      rwa [endFamilyEquiv_comp_parameter, Equiv.apply_symm_apply]

variable [C.Quasicategory]

/-- A straightened presheaf transformation over the full right mapping
space with the specified comparison cylinder always exists. -/
theorem exists_comparison_cylinder :
    ∃ (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
        (RightTransformations Z E))
      (H : SliceParameterizedMap (endSourceFibration K) (endTargetFibration Z E)
        (RightTransformations Z E ⊗ Δ[1])),
      H.reparameterize SSet.ι₀ = d.readFamily a ∧
      H.reparameterize SSet.ι₁ = endFamilyEquiv Z E _ (rightTransformationsToEnd Z E) := by
  obtain ⟨r, _, ⟨h⟩⟩ := d.toEnd_inverse
  refine ⟨mappingHomEquiv.symm (rightTransformationsToEnd Z E ≫ r),
    (d.toEnd_homotopy_iff _ _).1 ?_⟩
  rw [Equiv.apply_symm_apply, Category.assoc]
  simpa only [Category.comp_id] using
    KanHomotopyCategory.homotopy_precomp (rightTransformationsToEnd Z E) h

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

omit [C.Quasicategory] in
private theorem mapping_kan :
    (SimplicialPresheaf.enrichedMapping d.source.val.presheaf
      d.target.val.presheaf).KanComplex := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let := SimplicialPresheafDiagram.projectiveModelCategory (coherentRealization.obj (K ⨯ K.op))
  let : IsFibrant d.target.val := projective_isFibrant _ d.target.property.2
  exact IsQuillenAdjunction.isFibrant_obj
    (SimplicialPresheafDiagram.isQuillenAdjunction_tensorHom d.source.val d.source.property.1)
    d.target.val

/-- For any parameter, the original comparison hits a given straightened
family up to homotopy exactly when a presheaf cylinder has the indicated
faces. In particular at `T = Δ[0]` this tests a single component. -/
theorem hits_iff_presheaf_cylinder
    (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
      (RightTransformations Z E))
    (ha : Nonempty (SSet.Homotopy (mappingHomEquiv a ≫ d.toEnd)
      (rightTransformationsToEnd Z E)))
    (p : T ⟶ RightTransformations Z E)
    (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf T) :
    Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd Z E)
      (mappingHomEquiv b ≫ d.toEnd)) ↔
    ∃ h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf (T ⊗ Δ[1]),
      h.reparameterize SSet.ι₀ = a.reparameterize p ∧ h.reparameterize SSet.ι₁ = b := by
  let : (comparisonEnd Z E).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_twistedArrowProjection C) _
  let := d.mapping_kan
  let : IsIso (toKanHomotopyCategory.map d.toEnd) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      d.toEnd_weakEquivalence
  rw [← toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
    ← (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ha, Functor.map_comp,
    Functor.map_comp, ← Category.assoc, cancel_mono, ← Functor.map_comp,
    toKanHomotopyCategory_map_eq_iff_homotopy, ← mappingHomEquiv_reparameterize]
  constructor
  · rintro ⟨H⟩
    refine ⟨mappingHomEquiv.symm H.h, ?_, ?_⟩
    all_goals
      apply mappingHomEquiv.injective
      rw [mappingHomEquiv_reparameterize, Equiv.apply_symm_apply]
    · exact H.h₀
    · exact H.h₁
  · rintro ⟨h, h₀, h₁⟩
    refine ⟨simplicialHomotopyOfCylinder (mappingHomEquiv h) ?_ ?_⟩
    · rw [← mappingHomEquiv_reparameterize, h₀]
    · rw [← mappingHomEquiv_reparameterize, h₁]

/-- The remaining surjectivity condition involves only the presheaves.
In the reverse implication it suffices to test the preimage of the requested
end point under `toEnd`, not an inverse for `rightTransformationsToEnd`. -/
theorem surjective_iff_presheaf_cylinders
    (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
      (RightTransformations Z E))
    (ha : Nonempty (SSet.Homotopy (mappingHomEquiv a ≫ d.toEnd)
      (rightTransformationsToEnd Z E))) :
    (∀ s : Δ[0] ⟶ comparisonEnd Z E, ∃ p : Δ[0] ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd Z E) s)) ↔
    ∀ b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0],
      ∃ (p : Δ[0] ⟶ RightTransformations Z E)
        (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf (Δ[0] ⊗ Δ[1])),
        h.reparameterize SSet.ι₀ = a.reparameterize p ∧ h.reparameterize SSet.ι₁ = b := by
  constructor
  · intro hs b
    obtain ⟨p, hp⟩ := hs (mappingHomEquiv b ≫ d.toEnd)
    exact ⟨p, (d.hits_iff_presheaf_cylinder a ha p b).1 hp⟩
  · intro hb s
    obtain ⟨r, _, ⟨H⟩⟩ := d.toEnd_inverse
    obtain ⟨p, hp⟩ := hb (mappingHomEquiv.symm (s ≫ r))
    have h := (d.hits_iff_presheaf_cylinder a ha p _).2 hp
    rw [Equiv.apply_symm_apply, Category.assoc] at h
    let : (comparisonEnd Z E).KanComplex :=
      sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_twistedArrowProjection C) _
    refine ⟨p, (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
      (((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 h).trans ?_)⟩
    rw [Functor.map_comp, (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩,
      toKanHomotopyCategory.map_id, Category.comp_id]

/-- For any chosen straightening, construct the family and comparison
cylinder, leaving only the lifting condition on presheaf transformations.
In particular, a caller need not supply a homotopy relating the original
comparison to a map on the straightened side. -/
theorem exists_presheaf_criterion :
    ∃ (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
        (RightTransformations Z E))
      (H : SliceParameterizedMap (endSourceFibration K) (endTargetFibration Z E)
        (RightTransformations Z E ⊗ Δ[1])),
      H.reparameterize SSet.ι₀ = d.readFamily a ∧
      H.reparameterize SSet.ι₁ = endFamilyEquiv Z E _ (rightTransformationsToEnd Z E) ∧
      ((∀ s : Δ[0] ⟶ comparisonEnd Z E, ∃ p : Δ[0] ⟶ RightTransformations Z E,
        Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd Z E) s)) ↔
      ∀ b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0],
        ∃ (p : Δ[0] ⟶ RightTransformations Z E)
          (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
            (Δ[0] ⊗ Δ[1])),
          h.reparameterize SSet.ι₀ = a.reparameterize p ∧ h.reparameterize SSet.ι₁ = b) := by
  obtain ⟨a, H, h₀, h₁⟩ := d.exists_comparison_cylinder
  exact ⟨a, H, h₀, h₁, d.surjective_iff_presheaf_cylinders a
    ((d.toEnd_homotopy_iff a _).2 ⟨H, h₀, h₁⟩)⟩

end

end HigherToposTheory.WeakExponentialLimit.EndStraightening
