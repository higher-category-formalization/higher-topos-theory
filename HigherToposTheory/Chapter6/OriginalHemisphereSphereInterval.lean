module

import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison

/-!
# Sphere intervals at the original product evaluation

HTT Remark 6.5.1.5 (printed p. 660) compares the transported hemisphere
source with the evaluation of the original product. This file proves that
every fat source point at the original source vertex admits a sphere interval,
fixed at the last vertex, from some product evaluation. The projected class of
that evaluation is unique. Hence the sphere interval for the selected product
class is equivalent to one equality of classes in the homotopy category of the
original slice.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section SourceSphere

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

omit [C.Quasicategory] in
set_option maxHeartbeats 800000 in
/-- A comparison prism of two fat source points over the original source
vertex gives the sphere interval of their coordinates, fixed at the last
vertex. This is the converse of `exists_fatSourcePrism_of_fixedSphere`. -/
theorem exists_fixedSphere_of_fatSourcePrism {a : (boundarySlice e) _⦋0⦌}
    {v s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i}
    (K : HemisphereChartPrism v s) :
    ∃ H : SSet.coherentIso.{u} ⟶ fatOvercategory (SSet.const y : Sphere i ⟶ C),
      pointClass SSet.coherentIso.x₀ ≫ H = sphereCoordinate e i a v ∧
      pointClass SSet.coherentIso.x₁ ≫ H = sphereCoordinate e i a s ∧
      H ≫ fatSphereEvaluation i =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ pointClass a ≫ fatBoundaryBaseMap e ≫ fatEdgeTarget e := by
  let j : SSet.coherentIso.{u} ⟶ (Δ[0] : SSet.{u}) ⊗ SSet.coherentIso.{u} :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hj (w : SSet.coherentIso.{u} _⦋0⦌) :
      pointClass w ≫ j = lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const w) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [j, Category.assoc, lift_snd, Category.comp_id]
  have hsq : fatSourceSphere e i ≫ fatSphereEvaluation i =
      fatHemisphereSourceEvaluation e i ≫ fatEdgeTarget e := by
    have h₁ : fatSourcePair e i ≫ pullback.fst (fatSphereEvaluation (y := y) i) (fatEdgeTarget e) =
        fatSourceSphere e i := by
      rw [fatSourcePair, pullback.lift_fst]
    have h₂ : fatSourcePair e i ≫ pullback.snd (fatSphereEvaluation (y := y) i) (fatEdgeTarget e) =
        fatHemisphereSourceEvaluation e i := by
      rw [fatSourcePair, pullback.lift_snd]
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨j ≫ K.map ≫ fatSourceUnbased e i ≫ fatSourceSphere e i, ?_, ?_, ?_⟩
  · rw [reassoc_of% (hj _)]
    exact congrArg (· ≫ fatSourceUnbased e i ≫ fatSourceSphere e i) K.zero
  · rw [reassoc_of% (hj _)]
    exact congrArg (· ≫ fatSourceUnbased e i ≫ fatSourceSphere e i) K.one
  · have hK : K.map ≫ pullback.snd (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e) =
        fst _ _ ≫ pointClass a := K.base
    have hb : K.map ≫ fatSourceUnbased e i ≫ fatHemisphereSourceEvaluation e i =
        (fst _ _ ≫ pointClass a) ≫ fatBoundaryBaseMap e := by
      rw [pullback.condition, reassoc_of% hK, Category.assoc]
    simp only [Category.assoc, hsq]
    rw [reassoc_of% hb]
    simp only [j, lift_fst_assoc]

set_option maxHeartbeats 900000 in
/-- Every fat source point at the original source vertex is joined by a
comparison prism to the native source leg of some evaluation of the actual
product map. -/
theorem exists_productEvaluation_fatSourcePrism
    {τ : SphereTruncation y (i + 1)} (P : BoundarySourceProduct e τ)
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    ∃ m : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation),
      Nonempty (HemisphereChartPrism (chartIdentity a ≫ product ≫ m ≫ nativeSourceLeg e i τ P) s) := by
  have hl : categoricalEquivalences (nativeSourceLeg e i τ P).left :=
    categoricalEquivalences.comp_mem _ _ (sourceRepresentableComparisonData e i τ P).property
      (thinToFatSourceInSlice_categorical e i)
  have hF : rightFibrations (fatHemisphereSourceInSlice e i).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations e i)
  obtain ⟨w, ⟨Lw⟩⟩ := exists_pointPreimagePrism (representable_rightFibrations _) hF
    (nativeSourceLeg e i τ P) hl s
  obtain ⟨m', hm'⟩ := exists_representableExtension w
  let : (pointRepresentable c).left.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨g, Hg, -, g₀, g₁, gb⟩ := exists_coherentInverseOverRightFibration product hp
    (isRightFibration_simplicialOvercategoryProjection _)
  let Lg : HemisphereChartPrism (product ≫ g) (𝟙 _) := ⟨Hg, g₀, g₁, gb⟩
  have L : HemisphereChartPrism (chartIdentity a ≫ product ≫ (g ≫ m') ≫ nativeSourceLeg e i τ P)
      (w ≫ nativeSourceLeg e i τ P) := by
    have h := Lg.whisker (chartIdentity a) (m' ≫ nativeSourceLeg e i τ P)
    rw [Category.id_comp, ← Category.assoc (chartIdentity a) m', hm'] at h
    simpa only [Category.assoc] using h
  exact ⟨g ≫ m', L.transAtPoint hF Lw⟩

end SourceSphere

section TransportReduction

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)

/-- Every source point has the fixed sphere transport from some evaluation
of the actual product, as soon as the product is an equivalence. -/
theorem exists_hasFixedSphereTransport
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i) :
    ∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
      HasFixedSphereTransport σ p q i J' product m s := by
  obtain ⟨m, ⟨K⟩⟩ := exists_productEvaluation_fatSourcePrism eσ i P product hp s
  exact ⟨m, exists_fixedSphere_of_fatSourcePrism eσ i K⟩

/-- The projected class of the product evaluation carried to a source point
by the fixed sphere transport. -/
def fixedSphereTransportClass
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i) :
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ cσ) ⟶
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation)) :=
  projectedRepresentedClass Qσ (exists_hasFixedSphereTransport σ p q i J' (P := P) product hp s).choose

/-- Every product evaluation with the fixed sphere transport has the
transport class. -/
theorem projectedClass_eq_fixedSphereTransportClass
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (hm : HasFixedSphereTransport σ p q i J' product m s) :
    projectedRepresentedClass Qσ m = fixedSphereTransportClass σ p q i J' product hp s :=
  fixedSphereTransport_class_unique σ p q i J' product hp m _ s hm
    (exists_hasFixedSphereTransport σ p q i J' product hp s).choose_spec

/-- The fixed sphere transport is available for a representative of a
given class exactly when that class is the transport class. -/
theorem exists_hasFixedSphereTransport_with_class_iff
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (γ : HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ cσ) ⟶
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))) :
    (∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass Qσ m = γ ∧ HasFixedSphereTransport σ p q i J' product m s) ↔
      fixedSphereTransportClass σ p q i J' product hp s = γ := by
  constructor
  · rintro ⟨m, rfl, hm⟩
    exact (projectedClass_eq_fixedSphereTransportClass σ p q i J' product hp s m hm).symm
  · intro hγ
    exact ⟨_, hγ, (exists_hasFixedSphereTransport σ p q i J' product hp s).choose_spec⟩

end TransportReduction

section BoundaryReduction

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
  (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
  (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
  (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
  (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
    HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)

omit [Fibration p] in
/-- The selected product class changes by the inverse of a source
automorphism when the comparison of the boundary record is twisted by it. -/
theorem strictProductProjectionIso_hom_of_comparison
    (B B' : OriginalTriangleBoundary σ τ P υ F)
    (d : sourceObject (σ := σ) (P := P) ≅ sourceObject (σ := σ) (P := P))
    (hd : HomotopyCategory.homMk B'.comparison = d.hom ≫ HomotopyCategory.homMk B.comparison) :
    (strictProductProjectionIso σ p q B' CX CY J' hJ' mate sphere).hom =
      (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere).hom ≫ d.inv := by
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  let : IsIso (HomotopyCategory.homMk B'.comparison) := B'.comparison_isIso
  have key : (asIso (HomotopyCategory.homMk B'.comparison)).inv =
      (asIso (HomotopyCategory.homMk B.comparison)).inv ≫ d.inv := by
    apply (cancel_epi (HomotopyCategory.homMk B'.comparison)).1
    rw [asIso_inv, IsIso.hom_inv_id]
    conv_rhs => rw [hd]
    simp only [asIso_inv, Category.assoc, IsIso.hom_inv_id_assoc, Iso.hom_inv_id]
  simp only [strictProductProjectionIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [key]

/-- Two boundary records whose selected product classes both admit the fixed
sphere transport of the same source point have the same comparison class. -/
theorem comparisonClass_eq_of_fixedSphereTransport
    (B₀ B₁ : OriginalTriangleBoundary σ τ P υ F)
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (m₀ m₁ : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (h₀ : projectedRepresentedClass Qσ m₀ =
      (strictProductProjectionIso σ p q B₀ CX CY J' hJ' mate sphere).hom)
    (h₁ : projectedRepresentedClass Qσ m₁ =
      (strictProductProjectionIso σ p q B₁ CX CY J' hJ' mate sphere).hom)
    (hs₀ : HasFixedSphereTransport σ p q i J' product m₀ s)
    (hs₁ : HasFixedSphereTransport σ p q i J' product m₁ s) :
    HomotopyCategory.homMk B₀.comparison = HomotopyCategory.homMk B₁.comparison :=
  originalComparisonClass_eq_of_productEvaluationClass σ p q i CX CY B₀ B₁ J' hJ' mate sphere
    (h₀.symm.trans ((fixedSphereTransport_class_unique σ p q i J' product hp m₀ m₁ s hs₀ hs₁).trans h₁))

/-- Some admissible boundary record has the fixed sphere transport for its
selected product class exactly when the transport class is invertible. -/
theorem exists_boundary_with_fixedSphereTransport_iff
    (B : OriginalTriangleBoundary σ τ P υ F)
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i) :
    (∃ (B' : OriginalTriangleBoundary σ τ P υ F)
        (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation)),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIso σ p q B' CX CY J' hJ' mate sphere).hom ∧
        HasFixedSphereTransport σ p q i J' product m s) ↔
      IsIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s) := by
  constructor
  · rintro ⟨B', m, hm, hs⟩
    rw [← projectedClass_eq_fixedSphereTransportClass σ p q i J' product hp s m hs, hm]
    infer_instance
  · intro hγ
    let γ := strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere
    let D : sourceObject (σ := σ) (P := P) ≅ sourceObject (σ := σ) (P := P) :=
      γ.symm ≪≫ asIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s)
    obtain ⟨B', hB'⟩ := B.exists_with_sourceAutomorphism D.symm
    refine ⟨B', ?_⟩
    rw [exists_hasFixedSphereTransport_with_class_iff σ p q i J' product hp s,
      strictProductProjectionIso_hom_of_comparison σ p q i CX CY J' hJ' mate sphere B B' D.symm hB']
    simp only [D, γ, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.hom_inv_id_assoc]

/-- For a fixed boundary record, the fixed sphere transport of the selected
product class is equivalent to the equality of its comparison class with the
comparison class of any record that has the transport. -/
theorem exists_fixedSphereTransport_iff_comparisonClass
    (B B₁ : OriginalTriangleBoundary σ τ P υ F)
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (m₁ : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (h₁ : projectedRepresentedClass Qσ m₁ =
      (strictProductProjectionIso σ p q B₁ CX CY J' hJ' mate sphere).hom)
    (hs₁ : HasFixedSphereTransport σ p q i J' product m₁ s) :
    (∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere).hom ∧
        HasFixedSphereTransport σ p q i J' product m s) ↔
      HomotopyCategory.homMk B.comparison = HomotopyCategory.homMk B₁.comparison := by
  constructor
  · rintro ⟨m, hm, hs⟩
    exact comparisonClass_eq_of_fixedSphereTransport σ p q i CX CY J' hJ' mate sphere B B₁
      product hp s m m₁ hm h₁ hs hs₁
  · intro hc
    refine ⟨m₁, ?_, hs₁⟩
    rw [h₁, strictProductProjectionIso_hom_of_comparison σ p q i CX CY J' hJ' mate sphere B₁ B
      (Iso.refl _) (by rw [hc, Iso.refl_hom, Category.id_comp]), Iso.refl_inv, Category.comp_id]

end BoundaryReduction

end

end HigherToposTheory.RelativeHomotopyBoundary
