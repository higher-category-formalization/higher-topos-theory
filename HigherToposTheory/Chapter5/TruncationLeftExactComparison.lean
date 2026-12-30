module

public import HigherToposTheory.Chapter5.LeftAdjointSpaces
public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

public import HigherToposTheory.Chapter5.AdjunctionUnitComparison

import HigherToposTheory.Chapter5.AdjunctionUnitExchange

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposAdjointFunctors

/-!
# Truncation commutes with left exact left adjoints

[HTT Proposition 5.5.6.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=518), April 2017,
printed p. 500. Let `F : C ⟶ D` be a left exact functor between ∞-categories with finite limits.
By [HTT Proposition 5.5.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514), `F`
restricts to a functor `τ≤k F : τ≤k C ⟶ τ≤k D`. If `F` has a right adjoint `G`, then for given
truncation reflections `τ≤k^C` and `τ≤k^D` the two composites `τ≤k^D ∘ F` and `τ≤k F ∘ τ≤k^C`
are equivalent.

The proof follows the source. The right adjoint `G` is left exact, so it restricts to
`τ≤k G : τ≤k D ⟶ τ≤k C`, and `τ≤k F` is left adjoint to `τ≤k G`. By
[HTT Proposition 5.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360) the two
composites are left adjoint to `G ∘ ι_D` and `ι_C ∘ τ≤k G`. These two functors are equal, so the
left adjoints are equivalent.

The equivalence is the canonical one. For units `uC` and `uD` of the truncation reflections, there
is a unique morphism `φ : τ≤k^D ∘ F ⟶ τ≤k F ∘ τ≤k^C` in the homotopy category of functors such that
the unit `F ⟶ ι ∘ τ≤k^D ∘ F` followed by `ι ∘ φ` is `F ∘ uC`. At an object `x`, `φ` is the map
`τ≤k (F x) ⟶ F (τ≤k x)` induced by `F x ⟶ F (τ≤k x)`. To see that `φ` is invertible, compare it
with the canonical comparison of the two composite units (HTT Proposition 5.2.2.6), which is
invertible. The transposes of the two maps along the unit of `F ⊣ G` agree by the exchange law for
the unit of `F ⊣ G` and `uC`.

## Main results

- `IsLeftExact.preservesTruncatedObjects`: the hypothesis of `truncatedObjectsMap` for a left
  exact functor out of an ∞-category with finite limits.
- `IsLeftExact.areHomotopic_truncation_comp`: the comparison `τ≤k^D ∘ F ≃ τ≤k F ∘ τ≤k^C`, for a
  left exact functor with a right adjoint and given truncation reflections.
- `IsLeftExact.areHomotopic_truncation_comp_ι`: the same comparison after the inclusion
  `τ≤k D ⊆ D`, that is `ι ∘ τ≤k^D ∘ F ≃ F ∘ ι ∘ τ≤k^C`.
- `IsInfinityTopos.areHomotopic_truncation_comp`: for ∞-topoi the right adjoint exists for every
  functor which preserves small colimits, so the hypothesis of the source suffices there.
- `IsLeftExact.existsUnique_truncationComparison`: the unique morphism
  `φ : τ≤k^D ∘ F ⟶ τ≤k F ∘ τ≤k^C` of `ho Fun(C, τ≤k D)` compatible with the truncation units.
- `IsLeftExact.isIso_truncationComparison` and
  `IsLeftExact.existsUnique_truncationComparison_isIso`: this canonical comparison is an
  isomorphism when `F` has a right adjoint.
- `IsInfinityTopos.existsUnique_truncationComparison_isIso`: the canonical comparison for ∞-topoi,
  under the printed hypotheses on `F`.

## Scope

The source treats presentable ∞-categories `C` and `D` and a left exact functor `F` which
preserves small colimits. Two inputs of the printed proof are not yet in the Book for general
presentable ∞-categories: the existence of the truncation reflections (HTT Proposition 5.5.6.18)
and the right adjoint of `F` (HTT Corollary 5.5.2.9). The general statement takes the reflections
and the right adjoint as hypotheses. For ∞-topoi both are available, and
`IsInfinityTopos.areHomotopic_truncation_comp` and
`IsInfinityTopos.existsUnique_truncationComparison_isIso` need only the printed hypotheses on `F`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open scoped Simplicial

universe u v

namespace HigherToposTheory

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A left exact functor out of an ∞-category with finite limits carries `k`-truncated objects to
`k`-truncated objects (HTT Proposition 5.5.6.16). This is the hypothesis of
`truncatedObjectsMap`. -/
theorem IsLeftExact.preservesTruncatedObjects {F : C ⟶ D} (hF : IsLeftExact F)
    (hC : AdmitsFiniteColimits C.op) (k : ℤ) (x : C _⦋0⦌) (hx : IsTruncatedObject k x) :
    IsTruncatedObject k (F.app (op ⦋0⦌) x) :=
  IsLeftExact.isTruncatedObject_map hF
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p) k hx

/-- **HTT Proposition 5.5.6.28**, for given truncation reflections and a given right adjoint. Let
`F : C ⟶ D` be a left exact functor between ∞-categories with finite limits, with a right adjoint
`G`. Let `RC : C ⟶ τ≤k C` and `RD : D ⟶ τ≤k D` be left adjoint to the inclusions. Then
`RD ∘ F` is equivalent to `τ≤k F ∘ RC`, where `τ≤k F : τ≤k C ⟶ τ≤k D` is the restriction of `F`. -/
theorem IsLeftExact.areHomotopic_truncation_comp {F : C ⟶ D} {G : D ⟶ C} (hF : IsLeftExact F)
    (adj : IsQuasicategoryLeftAdjoint F G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    (hRC : IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι)
    (hRD : IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι) :
    AreHomotopic (F ≫ RD) (RC ≫ truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)) := by
  let : (truncatedObjects k C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  -- The right adjoint is left exact, so it restricts to the truncated objects.
  have hG := (adj.isLeftExact_right hD).preservesTruncatedObjects hD k
  -- The restricted functors are adjoint.
  have adjk : IsQuasicategoryLeftAdjoint
      (truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)) (truncatedObjectsMap G k hG) :=
    adj.restrict_fullSubcategories (truncatedObjectsMap_ι _ _ _) (truncatedObjectsMap_ι _ _ _)
  -- Both composites are left adjoint to the same functor `τ≤k D ⟶ C`.
  have h₁ := isQuasicategoryLeftAdjoint_comp _ _ _ _ adj hRD
  have h₂ := isQuasicategoryLeftAdjoint_comp _ _ _ _ hRC adjk
  rw [truncatedObjectsMap_ι] at h₂
  exact h₁.areHomotopic_of_commonRightAdjoint h₂

/-- **HTT Proposition 5.5.6.28** in the ambient target. Under the hypotheses of
`IsLeftExact.areHomotopic_truncation_comp`, `ι ∘ RD ∘ F` is equivalent to `F ∘ ι ∘ RC`. -/
theorem IsLeftExact.areHomotopic_truncation_comp_ι {F : C ⟶ D} {G : D ⟶ C} (hF : IsLeftExact F)
    (adj : IsQuasicategoryLeftAdjoint F G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    (hRC : IsQuasicategoryLeftAdjoint RC (truncatedObjects k C).ι)
    (hRD : IsQuasicategoryLeftAdjoint RD (truncatedObjects k D).ι) :
    AreHomotopic (F ≫ RD ≫ (truncatedObjects k D).ι) (RC ≫ (truncatedObjects k C).ι ≫ F) := by
  have h := (hF.areHomotopic_truncation_comp adj hC hD hRC hRD).comp_right (truncatedObjects k D).ι
  simpa only [Category.assoc, truncatedObjectsMap_ι] using h

/-- **HTT Proposition 5.5.6.28 for ∞-topoi.** Let `F : X ⟶ Y` be a left exact functor between
∞-topoi which preserves small colimits, and let `RX` and `RY` be `k`-truncation reflections.
Then `RY ∘ F` is equivalent to `τ≤k F ∘ RX`. The right adjoint of `F` is supplied by the
adjoint functor theorem for ∞-topoi. -/
theorem IsInfinityTopos.areHomotopic_truncation_comp {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (hX : IsInfinityTopos.{u, v} X)
    (hY : IsInfinityTopos.{u, v} Y) {F : X ⟶ Y} (hF : IsLeftExact F)
    (hc : PreservesSmallColimits.{u} F) {k : ℤ}
    {RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v})}
    {RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})}
    (hRX : IsQuasicategoryLeftAdjoint RX (truncatedObjects k X).ι)
    (hRY : IsQuasicategoryLeftAdjoint RY (truncatedObjects k Y).ι) :
    AreHomotopic (F ≫ RY)
      (RX ≫ truncatedObjectsMap F k
        (hF.preservesTruncatedObjects (IsInfinityTopos.admitsFiniteColimits_op hX) k)) := by
  obtain ⟨G, adj⟩ := IsInfinityTopos.exists_rightAdjoint hX hY hc
  exact hF.areHomotopic_truncation_comp adj (IsInfinityTopos.admitsFiniteColimits_op hX)
    (IsInfinityTopos.admitsFiniteColimits_op hY) hRX hRY

/-! ### The canonical comparison -/

section Canonical

open MonoidalCategory

omit [C.Quasicategory] [D.Quasicategory] in
/-- A natural transformation transported along equalities of its endpoints. -/
private theorem exists_homotopy_cast {K Y : SSet.{u}} {f g f' g' : K ⟶ Y} (H : SSet.Homotopy f g)
    (hf : f = f') (hg : g = g') : ∃ H' : SSet.Homotopy f' g', H'.h = H.h := by
  subst hf hg
  exact ⟨H, rfl⟩

omit [C.Quasicategory] [D.Quasicategory] in
/-- Transformations with the same cylinder have the same class, up to the identifications of their
endpoints. -/
private theorem natTransHom_eq_eqToHom {K Y : SSet.{u}} {f g f' g' : K ⟶ Y}
    (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g') (hf : f = f') (hg : g = g')
    (h : H'.h = H.h) :
    natTransHom H' = eqToHom (congrArg functorHomotopyObj hf).symm ≫ natTransHom H ≫
      eqToHom (congrArg functorHomotopyObj hg) := by
  subst hf hg
  simpa using natTransHom_congr h

omit [C.Quasicategory] [D.Quasicategory] in
/-- The restriction of a transformation `η` from the identity to `f ≫ g` along `a : K ⟶ C`, a
transformation from `a` to `(a ≫ f) ≫ g`. Its cylinder is the cylinder of `η` restricted along
`a`. -/
@[expose] def AdjunctionUnitTransformation.along {K : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (a : K ⟶ C) : SSet.Homotopy a ((a ≫ f) ≫ g) where
  h := a ▷ (Δ[1] : SSet.{u}) ≫ η.h
  h₀ := by
    change SSet.ι₀ ≫ _ = a
    rw [SSet.ι₀_comp_assoc, η.h₀, Category.comp_id]
  h₁ := by
    change SSet.ι₁ ≫ _ = (a ≫ f) ≫ g
    rw [SSet.ι₁_comp_assoc, η.h₁, Category.assoc]
  rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

omit [C.Quasicategory] [D.Quasicategory] in
/-- The cylinder of the restriction of a transformation along a functor. -/
theorem AdjunctionUnitTransformation.along_h {K : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (a : K ⟶ C) :
    (η.along a).h = a ▷ (Δ[1] : SSet.{u}) ≫ η.h :=
  rfl

omit [C.Quasicategory] [D.Quasicategory] in
/-- The two composites `ι ∘ RC ∘ F` and `ι ∘ τ≤k F ∘ RC` agree. -/
theorem truncation_comp_ι_eq {k : ℤ} (F : C ⟶ D)
    (hF : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (F.app (op ⦋0⦌) x))
    (RC : C ⟶ (truncatedObjects k C : SSet.{u})) :
    (RC ≫ (truncatedObjects k C).ι) ≫ F =
      (RC ≫ truncatedObjectsMap F k hF) ≫ (truncatedObjects k D).ι := by
  rw [Category.assoc, Category.assoc, truncatedObjectsMap_ι]

/-- **HTT Proposition 5.5.6.28, the canonical comparison.** Let `F : C ⟶ D` be a left exact
functor out of an ∞-category with finite limits, and let `uC` and `uD` be transformations from the
identities to `RC ≫ ι` and `RD ≫ ι`, with `uD` the unit of a `k`-truncation reflection of `D`.
There is a unique morphism `φ : RD ∘ F ⟶ τ≤k F ∘ RC` of `ho Fun(C, τ≤k D)` compatible with the
truncation units: the unit `F ⟶ ι ∘ RD ∘ F` of `D` at `F`, followed by `ι ∘ φ`, is `F` applied to
`uC`. That is, for every object `x` the map `τ≤k (F x) ⟶ F (τ≤k x)` is the one induced by
`F x ⟶ F (τ≤k x)`. -/
theorem IsLeftExact.existsUnique_truncationComparison {F : C ⟶ D} (hF : IsLeftExact F)
    (hC : AdmitsFiniteColimits C.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    (uC : AdjunctionUnitTransformation RC (truncatedObjects k C).ι)
    {uD : AdjunctionUnitTransformation RD (truncatedObjects k D).ι} (huD : uD.IsUnit) :
    ∃! φ : functorHomotopyObj (F ≫ RD) ⟶
        functorHomotopyObj (RC ≫ truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)),
      natTransHom (uD.along F) ≫ natTransWhiskerRight (truncatedObjects k D).ι rfl rfl φ =
        natTransWhiskerRight F (Category.id_comp F) (truncation_comp_ι_eq F _ RC)
          (natTransHom uC) := by
  let : (truncatedObjects k D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h := huD.bijective_natTransWhiskerRight F rfl
    (RC ≫ truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)) (uD.along F) rfl
  obtain ⟨φ, hφ⟩ := h.2 (natTransWhiskerRight F (Category.id_comp F) (truncation_comp_ι_eq F _ RC)
    (natTransHom uC))
  exact ⟨φ, hφ, fun ψ hψ ↦ h.1 (hψ.trans hφ.symm)⟩

/-- **HTT Proposition 5.5.6.28, the canonical comparison is an equivalence.** Under the
hypotheses of `IsLeftExact.existsUnique_truncationComparison`, let `F` have a right adjoint and let
`uC` be the unit of a `k`-truncation reflection of `C`. Then every morphism
`φ : RD ∘ F ⟶ τ≤k F ∘ RC` of `ho Fun(C, τ≤k D)` compatible with the truncation units is an
isomorphism. -/
theorem IsLeftExact.isIso_truncationComparison {F : C ⟶ D} {G : D ⟶ C}
    (hF : IsLeftExact F) (adj : IsQuasicategoryLeftAdjoint F G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    {uC : AdjunctionUnitTransformation RC (truncatedObjects k C).ι} (huC : uC.IsUnit)
    {uD : AdjunctionUnitTransformation RD (truncatedObjects k D).ι} (huD : uD.IsUnit)
    {φ : functorHomotopyObj (F ≫ RD) ⟶
        functorHomotopyObj (RC ≫ truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k))}
    (hφ : natTransHom (uD.along F) ≫ natTransWhiskerRight (truncatedObjects k D).ι rfl rfl φ =
        natTransWhiskerRight F (Category.id_comp F) (truncation_comp_ι_eq F _ RC)
          (natTransHom uC)) :
    IsIso φ := by
  let : (truncatedObjects k C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hFk := hF.preservesTruncatedObjects hC k
  have hG := (adj.isLeftExact_right hD).preservesTruncatedObjects hD k
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).1 adj
  obtain ⟨ρ, hρ⟩ := η.exists_restrict_fullSubcategories (truncatedObjectsMap_ι F k hFk)
    (truncatedObjectsMap_ι G k hG)
  have hρu := hη.restrict_fullSubcategories (truncatedObjectsMap_ι F k hFk)
    (truncatedObjectsMap_ι G k hG) ρ hρ
  -- The two composite units.
  obtain ⟨θ₁, hθ₁u, hθ₁⟩ := hη.exists_natTransHom_comp huD
  obtain ⟨θ₂, hθ₂u, hθ₂⟩ := huC.exists_natTransHom_comp hρu
  have hGι := truncatedObjectsMap_ι G k hG
  -- Their canonical comparison `ψ` is an isomorphism.
  obtain ⟨ψ, hψ, -⟩ := hθ₁u.existsUnique_comparison (θ₂.ofEqRight hGι)
  have hψi : IsIso ψ := hθ₁u.isIso_comparison (hθ₂u.ofEqRight hGι) hψ
  -- It suffices to show that `ψ` is compatible with the truncation units.
  obtain ⟨_, _, hu⟩ := hF.existsUnique_truncationComparison hC uC huD
  suffices hψφ : natTransHom (uD.along F) ≫
      natTransWhiskerRight (truncatedObjects k D).ι rfl rfl ψ =
        natTransWhiskerRight F (Category.id_comp F) (truncation_comp_ι_eq F _ RC)
          (natTransHom uC) by
    rwa [hu φ hφ, ← hu ψ hψφ]
  obtain ⟨α, rfl⟩ := exists_natTransHom_eq ψ
  -- Compare the transposes along the unit `η`.
  apply (hη.bijective_natTransWhiskerRight (𝟙 C) (Category.id_comp F) _ η (by simp)).1
  beta_reduce
  -- Write every whiskered class as the class of a transformation.
  obtain ⟨H₁, hH₁⟩ := exists_homotopy_cast (SliceClassification.homotopyPostcomp F uC)
    (Category.id_comp F) (truncation_comp_ι_eq F (hF.preservesTruncatedObjects hC k) RC)
  rw [natTransWhiskerRight_comp G rfl rfl rfl,
    natTransWhiskerRight_natTransHom G rfl rfl _
      (SliceClassification.homotopyPostcomp G (uD.along F)) rfl,
    natTransWhiskerRight_natTransHom (truncatedObjects k D).ι rfl rfl α
      (SliceClassification.homotopyPostcomp _ α) rfl,
    natTransWhiskerRight_natTransHom G rfl rfl _
      (SliceClassification.homotopyPostcomp G (SliceClassification.homotopyPostcomp _ α)) rfl,
    natTransWhiskerRight_natTransHom F _ _ uC H₁ hH₁,
    natTransWhiskerRight_natTransHom G rfl rfl H₁ (SliceClassification.homotopyPostcomp G H₁) rfl]
  -- The first composite is the transpose of the composite unit `θ₁`, followed by `ψ`.
  rw [natTransHom_eq_eqToHom (uD.whiskered F G)
      (SliceClassification.homotopyPostcomp G (uD.along F)) rfl (Category.assoc _ _ _).symm rfl,
    natTransHom_eq_eqToHom (SliceClassification.homotopyPostcomp ((truncatedObjects k D).ι ≫ G) α)
      (SliceClassification.homotopyPostcomp G (SliceClassification.homotopyPostcomp _ α))
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Category.assoc _ _ _)]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [reassoc_of% hθ₁, ← natTransWhiskerRight_natTransHom ((truncatedObjects k D).ι ≫ G) rfl rfl α
    (SliceClassification.homotopyPostcomp _ α) rfl, reassoc_of% hψ,
    natTransHom_eq_eqToHom θ₂ (θ₂.ofEqRight hGι) rfl (congrArg (_ ≫ ·) hGι) rfl, ← hθ₂]
  -- The restricted unit `ρ`, whiskered by `RC` and `ι`, is the unit `η` restricted along
  -- `RC ≫ ι`.
  obtain ⟨P₂, hP₂⟩ := exists_homotopy_cast
    (SliceClassification.homotopyPrecomp (RC ≫ (truncatedObjects k C).ι) η) (Category.comp_id _) rfl
  have hP₂' : P₂.h = (RC ≫ (truncatedObjects k C).ι) ▷ (Δ[1] : SSet.{u}) ≫ η.h := hP₂
  have hρw : (ρ.whiskered RC (truncatedObjects k C).ι).h = P₂.h := by
    rw [AdjunctionUnitTransformation.whiskered_h, hP₂', Category.assoc, hρ,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [natTransHom_eq_eqToHom P₂ (ρ.whiskered RC (truncatedObjects k C).ι) rfl
      (by simp only [Category.assoc, hGι]; rw [reassoc_of% (truncatedObjectsMap_ι F k _)]) hρw,
    ← natTransWhiskerLeft_natTransHom (RC ≫ (truncatedObjects k C).ι) (Category.comp_id _) rfl η
      P₂ hP₂']
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  -- The exchange law for `uC` and `η`.
  have exchange := natTransWhisker_exchange (Category.id_comp (𝟙 C)) (Category.comp_id _)
    (Category.id_comp (F ≫ G)) rfl (natTransHom uC) (natTransHom η)
  rw [natTransWhiskerRight_id_functor, natTransWhiskerLeft_id_functor] at exchange
  rw [reassoc_of% exchange]
  obtain ⟨P₃, hP₃⟩ := exists_homotopy_cast (SliceClassification.homotopyPostcomp (F ≫ G) uC)
    (Category.id_comp _) rfl
  rw [natTransWhiskerRight_natTransHom (F ≫ G) _ rfl uC P₃ hP₃,
    natTransHom_eq_eqToHom P₃ (SliceClassification.homotopyPostcomp G H₁) rfl
      (by simp only [Category.assoc]; rw [reassoc_of% (truncatedObjectsMap_ι F k _)])
      (by change H₁.h ≫ G = _; rw [hH₁, hP₃]; exact Category.assoc _ _ _)]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_trans]

/-- **HTT Proposition 5.5.6.28.** Let `F : C ⟶ D` be a left exact functor between ∞-categories
with finite limits which has a right adjoint, and let `uC` and `uD` be units of `k`-truncation
reflections `RC ⊣ ι` and `RD ⊣ ι`. There is a unique morphism `φ : RD ∘ F ⟶ τ≤k F ∘ RC` of
`ho Fun(C, τ≤k D)` compatible with the truncation units, and it is an isomorphism. -/
theorem IsLeftExact.existsUnique_truncationComparison_isIso {F : C ⟶ D} {G : D ⟶ C}
    (hF : IsLeftExact F) (adj : IsQuasicategoryLeftAdjoint F G) (hC : AdmitsFiniteColimits C.op)
    (hD : AdmitsFiniteColimits D.op) {k : ℤ} {RC : C ⟶ (truncatedObjects k C : SSet.{u})}
    {RD : D ⟶ (truncatedObjects k D : SSet.{u})}
    {uC : AdjunctionUnitTransformation RC (truncatedObjects k C).ι} (huC : uC.IsUnit)
    {uD : AdjunctionUnitTransformation RD (truncatedObjects k D).ι} (huD : uD.IsUnit) :
    ∃! φ : functorHomotopyObj (F ≫ RD) ⟶
        functorHomotopyObj (RC ≫ truncatedObjectsMap F k (hF.preservesTruncatedObjects hC k)),
      (natTransHom (uD.along F) ≫ natTransWhiskerRight (truncatedObjects k D).ι rfl rfl φ =
        natTransWhiskerRight F (Category.id_comp F) (truncation_comp_ι_eq F _ RC)
          (natTransHom uC)) ∧ IsIso φ := by
  obtain ⟨φ, hφ, hu⟩ := hF.existsUnique_truncationComparison hC uC huD
  exact ⟨φ, ⟨hφ, hF.isIso_truncationComparison adj hC hD huC huD hφ⟩, fun ψ hψ ↦ hu ψ hψ.1⟩

/-- **HTT Proposition 5.5.6.28 for ∞-topoi, the canonical comparison.** Let `F : X ⟶ Y` be a left
exact functor between ∞-topoi which preserves small colimits, and let `uX` and `uY` be units of
`k`-truncation reflections. There is a unique morphism `RY ∘ F ⟶ τ≤k F ∘ RX` of
`ho Fun(X, τ≤k Y)` compatible with the truncation units, and it is an isomorphism. -/
theorem IsInfinityTopos.existsUnique_truncationComparison_isIso {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (hX : IsInfinityTopos.{u, v} X)
    (hY : IsInfinityTopos.{u, v} Y) {F : X ⟶ Y} (hF : IsLeftExact F)
    (hc : PreservesSmallColimits.{u} F) {k : ℤ}
    {RX : X ⟶ (truncatedObjects k X : SSet.{max (u + 1) v})}
    {RY : Y ⟶ (truncatedObjects k Y : SSet.{max (u + 1) v})}
    {uX : AdjunctionUnitTransformation RX (truncatedObjects k X).ι} (huX : uX.IsUnit)
    {uY : AdjunctionUnitTransformation RY (truncatedObjects k Y).ι} (huY : uY.IsUnit) :
    ∃! φ : functorHomotopyObj (F ≫ RY) ⟶ functorHomotopyObj (RX ≫ truncatedObjectsMap F k
        (hF.preservesTruncatedObjects (IsInfinityTopos.admitsFiniteColimits_op hX) k)),
      (natTransHom (uY.along F) ≫ natTransWhiskerRight (truncatedObjects k Y).ι rfl rfl φ =
        natTransWhiskerRight F (Category.id_comp F) (truncation_comp_ι_eq F _ RX)
          (natTransHom uX)) ∧ IsIso φ := by
  obtain ⟨G, adj⟩ := IsInfinityTopos.exists_rightAdjoint hX hY hc
  exact hF.existsUnique_truncationComparison_isIso adj (IsInfinityTopos.admitsFiniteColimits_op hX)
    (IsInfinityTopos.admitsFiniteColimits_op hY) huX huY

end Canonical

end HigherToposTheory
