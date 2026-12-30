module

import all Examples.OriginalHemisphereNaturality
import all HigherToposTheory.Chapter6.OriginalHemisphere.NativeHemisphereComparison
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereIdentityProbe
import all HigherToposTheory.Chapter6.OriginalHemisphere.RepresentedBoundaryPrism

/-! The two moving legs of the original triangle remain literal in the
fat comparison and in the thin base of the point prism. -/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.NativeHemisphereComparison

noncomputable section

open HigherToposTheory.Examples.OriginalHemisphereNaturality

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev σ := coherentIso.homInvId.{1}
private abbrev e := triangleEdgeInSlice σ
private abbrev B := boundarySlice e

private theorem middle_fillsMonos :
    fillsMonos (pointSlice coherentIso.{1} coherentIso.x₀) :=
  fillsMonos_overcategory walking_fillsMonos (pointClass coherentIso.x₀.{1})

private abbrev M :=
  pointSlice (pointSlice coherentIso.{1} coherentIso.x₀) (overcategoryVertex coherentIso.inv.{1})

private theorem product_fillsMonos : fillsMonos M :=
  fillsMonos_overcategory middle_fillsMonos (pointClass (overcategoryVertex coherentIso.inv.{1}))

/-- The same fat restriction appears on both sides of the transported
comparison, with the exact native map at the terminal end, for the
supplied degree-one and degree-zero truncations of the moving triangle. -/
example :
    coherentIso.x₀.{1} ≠ coherentIso.x₁ ∧
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct e τ) (υ : SphereTruncation (overcategoryVertex e) 0)
      (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e 0)
      (t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (k : targetOver e 0 ⟶ nativeTargetCones e 0)
      (a : nativeTargetCones e 0 ⟶ nativeTargetCones e 0)
      (G : (fatHemisphereTargetInSlice e 0).left ⊗ SSet.coherentIso.{1} ⟶ _)
      (H : (pointRepresentable (overcategoryVertex P.evaluation)).left ⊗ SSet.coherentIso.{1} ⟶ _),
      s = (sourceRepresentableComparisonData e 0 τ P).val ≫ thinToFatSourceInSlice e 0 ∧
      nativeBoundaryRepresentableMap e 0 τ P υ = s ≫ fatHemisphereRestrictionInSlice e 0 ≫ t ∧
      ((nativeTargetIncl e 0 ≫ thinToFatTargetInSlice e 0).left ▷ SSet.coherentIso.{1}) ≫ G =
        fst _ _ ≫ (a ≫ evaluatedSphereToRepresentable e 0 υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ G = t.left ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ H =
        ((sourceRepresentableComparisonData e 0 τ P).val ≫ nativeHemisphereRestriction e 0 ≫
          k ≫ a ≫ evaluatedSphereToRepresentable e 0 υ).left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = (nativeBoundaryRepresentableMap e 0 τ P υ).left := by
  refine ⟨by decide, ?_⟩
  let τ := constantSphere middle_fillsMonos (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists (C := M) product_fillsMonos
    (overcategoryVertex τ.evaluation) (overcategoryVertex e)
  let υ := constantSphere (C := M) product_fillsMonos (overcategoryVertex e) 0
  obtain ⟨s, t, k, a, G, H, hs, _, _, _, hw, _, ht', _, h₀, h₁, hrel, _⟩ :=
    exists_nativeBoundaryFatComparisonPrism e 0 τ P υ
  exact ⟨τ, P, υ, s, t, k, a, G, H, hs, hw, hrel, ht', h₀, h₁⟩

/-- The point prism over the nonconstant arrow retains the literal
iterated-slice projection, even though the classifier uses fat joins. -/
example :
    ∃ (a : (pointSlice coherentIso.{1} coherentIso.x₀) _⦋0⦌)
      (A : ArrowExtensionPrism (H := (Δ[0] : SSet.{1})) a (SSet.yonedaEquiv.symm e.edge))
      (b : (Δ[0] : SSet.{1}) ⟶ B),
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _ (b ≫ fatBoundaryBaseMap e)).val =
        fatJoin.map (𝟙 (Δ[0] : SSet.{1})) edgeParameter ≫ A.extension (fst Δ[0] Δ[0]) := by
  let Pt := (Δ[0] : SSet.{1})
  let W := (Δ[2] : SSet.{1})
  let D := pointSlice coherentIso.{1} coherentIso.x₀
  let w := SSet.yonedaEquiv.symm e.edge
  obtain ⟨T, hT⟩ := extendProbe middle_fillsMonos (SSet.stdSimplex.δ (0 : Fin 3)) w
  let v : Pt ⟶ W := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let a : D _⦋0⦌ := SSet.yonedaEquiv (v ≫ T)
  let A : ArrowExtensionPrism (H := Pt) a w := {
    prism := snd Pt W ≫ T
    first := by
      rw [CartesianMonoidalCategory.lift_snd_assoc]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    last := by rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc, hT] }
  obtain ⟨b, _, hb⟩ := exists_pointPrismBaseInSlice e A (fst Pt Pt)
  exact ⟨a, A, b, hb⟩

/-- Move all four vertices of a square together in the coherent interval.
The full projection of the square is the identity of the walking square. -/
example :
    let K := SSet.coherentIso.{1} ⊗ SSet.coherentIso.{1}
    let A := K ⊗ SSet.coherentIso.{1}
    let Q := fst K SSet.coherentIso.{1}
    ∃ J : A ⟶ A, categoricalEquivalences J ∧ J ≫ Q = Q ∧
      endInclusion K SSet.coherentIso.x₀ ≫ J = endInclusion K SSet.coherentIso.x₁ := by
  intro K A Q
  have hQ : (MorphismProperty.monomorphisms SSet.{1}).rlp Q :=
    SSet.coherentIso.rlp_cylinder_fst K
  have hQpair : (categoricalFibrations ⊓ categoricalEquivalences) Q := by
    rwa [categoricalFibrations_inf_categoricalEquivalences]
  have hQ' : categoricalFibrations Q := hQpair.1
  let k := endInclusion K SSet.coherentIso.x₀
  have hk : k ≫ Q = 𝟙 K := CartesianMonoidalCategory.lift_fst _ _
  let : Mono k := mono_of_mono_fac hk
  have hK : (MorphismProperty.monomorphisms SSet.{1}).rlp (fst SSet.coherentIso.{1} SSet.coherentIso.{1}) :=
    SSet.coherentIso.rlp_cylinder_fst _
  let : InnerFibration (fst SSet.coherentIso.{1} SSet.coherentIso.{1}) :=
    ⟨fun _ _ j hj ↦ hK j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : K.Quasicategory := quasicategory_of_innerFibration (fst SSet.coherentIso.{1} SSet.coherentIso.{1})
  let : InnerFibration Q := ⟨fun _ _ j hj ↦ hQ j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : A.Quasicategory := quasicategory_of_innerFibration Q
  obtain ⟨J, _, hw, hbase, hJ, _⟩ := exists_chart_realizing_fixedBasePrism k Q hQ' (𝟙 A)
    (categoricalEquivalences.id_mem _) (𝟙 A) rfl (by
      change Q = fst K SSet.coherentIso.{1} ≫ k ≫ Q
      rw [hk, Category.comp_id])
  exact ⟨J, hJ, hbase.trans (Category.id_comp _), hw.trans (Category.comp_id _)⟩

end

end HigherToposTheory.Examples.NativeHemisphereComparison
