module

public import HigherToposTheory.Chapter6.EtaleComposites

import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import Mathlib.CategoryTheory.LiftingProperties.Limits
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Mapping spaces between slices of an ∞-topos (HTT Remark 6.3.5.7)

Let `X` be an ∞-topos and let `U` be an object of `X`. HTT Remark 6.3.5.7 describes the maps out of
`X_{/U}` in the ∞-category `LTop` of ∞-topoi and inverse image functors, and derives
`Map_X(V, U) ≃ Map(X_{/U}, X_{/V})`, where the right side is a mapping space of `LTop` under `X`.

The ∞-category `LTop` is not used here. Its mapping spaces are modelled by the Kan complexes
`inverseImageCore X Z`: the largest Kan complex in `Fun*(X, Z)`, so that only the invertible
transformations count. A mapping space of `LTop` under `X` is modelled by a homotopy fibre of the
composition with `π* : X ⟶ X_{/U}`. The module `LTopCoherentNerve` identifies `inverseImageCore X Z`
with the Hom of a simplicial category whose coherent nerve is `LTop`.

- `IsQuasicategoryLeftAdjoint.exists_mappingSpace_equivalence`: `Map(f(x), y) ≃ Map(x, g(y))` for
  adjoint functors.
- `IsLeftFibration.isPullback_equivalenceCoreMap`: the core of the total space of a left fibration
  is the restriction to the core of the base. So passing from `Fun*` to its core does not change the
  fibres, which are Kan complexes already.
- `exists_fibration_inverseImageCoreRestriction_slice`: the homotopy fibre sequence
  `Map_Z(1, φ(U)) ⟶ Map(X_{/U}, Z) ⟶ Map(X, Z)`.
- `exists_mappingSpace_equivalence_slice_slice`: the homotopy fibre over `X ⟶ X_{/V}` of the
  composition with `X ⟶ X_{/U}` is equivalent to `Map_X(V, U)`.
- `isEtaleInverseImage_slice_slice`: the functors in this fibre are étale.

In the print, `φ*` is said to be right adjoint to a projection `X_{/V} ⟶ Z`; the target of this
projection is `X`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (cylinderMappingFiber IsFinal
  cylinderMappingFiber_kanComplex rightMappingSpaceToCylinderFiber
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Mapping spaces and adjunctions -/

section Adjunction

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

local notation "Q" => toSimplicialGeometricHomotopyCategory

private theorem exists_equivalence_of_iso {K L : SSet.{u}} [K.KanComplex] [L.KanComplex]
    (i : (Q).obj K ≅ (Q).obj L) : ∃ d : K ⟶ L, categoricalEquivalences d := by
  obtain ⟨d, hd⟩ := surjective_map_into_kan_of_geometric_localization Q i.hom
  obtain ⟨d', hd'⟩ := surjective_map_into_kan_of_geometric_localization Q i.inv
  refine ⟨d, (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan d).2 ⟨d', ?_, ?_⟩⟩
  · refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 ?_
    rw [Functor.map_comp, hd, hd', Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 ?_
    rw [Functor.map_comp, hd, hd', Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- **Mapping spaces of adjoint functors.** If `f` is left adjoint to `g`, then `Map(f(x), y)` and
`Map(x, g(y))` are equivalent. -/
theorem IsQuasicategoryLeftAdjoint.exists_mappingSpace_equivalence
    (h : IsQuasicategoryLeftAdjoint f g) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    ∃ d : cylinderMappingFiber (f.app (op ⦋0⦌) x) y ⟶ cylinderMappingFiber x (g.app (op ⦋0⦌) y),
      categoricalEquivalences d := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  have := η.isIso_geometricHomMap hη x y
  have := cylinderMappingFiber_kanComplex (f.app (op ⦋0⦌) x) y
  have := cylinderMappingFiber_kanComplex x (g.app (op ⦋0⦌) y)
  have hi {X : SSet.{u}} [X.Quasicategory] (a b : X _⦋0⦌) :
      IsIso ((Q).map (rightMappingSpaceToCylinderFiber a b)) := by
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
    have := cylinderMappingFiber_kanComplex a b
    obtain ⟨k, h₁, h₂⟩ := hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b
    refine ⟨(Q).map k, ?_, ?_⟩
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h₁
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h₂
  have := hi (f.app (op ⦋0⦌) x) y
  have := hi x (g.app (op ⦋0⦌) y)
  exact exists_equivalence_of_iso ((asIso ((Q).map
    (rightMappingSpaceToCylinderFiber (f.app (op ⦋0⦌) x) y))).symm ≪≫
    rightMappingSpaceHomotopyIso _ _ ≪≫ asIso (η.geometricHomMap x y) ≪≫
    (rightMappingSpaceHomotopyIso _ _).symm ≪≫ asIso ((Q).map
      (rightMappingSpaceToCylinderFiber x (g.app (op ⦋0⦌) y))))

end Adjunction

/-! ### Cores of left fibrations -/

section Core

variable {E B : SSet.{u}} [E.Quasicategory] [B.Quasicategory] {q : E ⟶ B}

/-- The core of the total space of a left fibration is the restriction to the core of the base,
because a left fibration is conservative. -/
theorem IsLeftFibration.isPullback_equivalenceCoreMap (hq : IsLeftFibration q) :
    IsPullback (equivalenceCore E).ι (equivalenceCoreMap q) q (equivalenceCore B).ι := by
  have hmem {T : SSet.{u}} (a : T ⟶ E) (b : T ⟶ (equivalenceCore B : SSet.{u}))
      (h : a ≫ q = b ≫ (equivalenceCore B).ι) : Subcomplex.range a ≤ equivalenceCore E := by
    rintro n _ ⟨σ, rfl⟩ θ
    refine (isIso_homMk_iff_nonempty_invStruct _).1 ?_
    refine isIso_homMk_of_isLeftFibration q hq _ ?_
    refine (isIso_homMk_iff_nonempty_invStruct _).2 ?_
    obtain ⟨e⟩ := (b.app n σ).property θ
    refine ⟨e.ofEq ?_⟩
    have h₂ : q.app n (a.app n σ) = (b.app n σ).val := ConcreteCategory.congr_hom (congr_app h n) σ
    exact (congrArg (B.map θ.op) h₂).symm.trans (NatTrans.naturality_apply q θ.op (a.app n σ)).symm
  refine ⟨⟨(equivalenceCoreMap_ι q).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst (hmem s.fst s.snd s.condition))
    (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ ?_) fun s m h₁ _ ↦ ?_⟩⟩
  · rw [← cancel_mono (equivalenceCore B).ι, Category.assoc, equivalenceCoreMap_ι,
      Subcomplex.lift_ι_assoc]
    exact s.condition
  · rw [← cancel_mono (equivalenceCore E).ι, h₁, Subcomplex.lift_ι]

omit [E.Quasicategory] in
/-- The core of a left fibration is a Kan fibration. -/
theorem IsLeftFibration.fibration_equivalenceCoreMap (hq : IsLeftFibration q) :
    Fibration (equivalenceCoreMap q) :=
  LeanFormalizations.Quasicategories.fibration_equivalenceCoreMap_of_quasicategoryIsofibrations q
    (quasicategoryIsofibrations_of_isLeftFibration hq)

end Core

/-! ### Mapping spaces between ∞-topoi -/

section MappingSpaces

variable {X Y Z : SSet.{u + 1}}

/-- The largest Kan complex in `Fun*(X, Z)`. For ∞-topoi `X` and `Z` it is a model for the mapping
space from `X` to `Z` in the ∞-category `LTop` of ∞-topoi and inverse image functors: its vertices
are the inverse image functors, and its edges are their equivalences. -/
@[expose] def inverseImageCore (X Z : SSet.{u + 1}) : SSet.{u + 1} :=
  (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1}) : SSet.{u + 1})

/-- Composition with an inverse image functor, on mapping spaces. -/
@[expose] def inverseImageCoreRestriction {f : X ⟶ Y} (hf : IsInverseImageFunctor f)
    (Z : SSet.{u + 1}) : inverseImageCore Y Z ⟶ inverseImageCore X Z :=
  equivalenceCoreMap (inverseImageRestriction hf Z)

/-- An inverse image functor as a point of the mapping space. -/
def inverseImageCoreVertex {F : X ⟶ Z} (hF : IsInverseImageFunctor F) :
    (inverseImageCore X Z) _⦋0⦌ :=
  ⟨inverseImageVertex hF, vertex_mem_equivalenceCore _⟩

theorem inverseImageCoreVertex_val {F : X ⟶ Z} (hF : IsInverseImageFunctor F) :
    (inverseImageCoreVertex hF).val = inverseImageVertex hF := by
  rfl

theorem kanComplex_inverseImageCore (X Z : SSet.{u + 1}) [Z.Quasicategory] :
    (inverseImageCore X Z).KanComplex := by
  have := quasicategory_inverseImageFunctors X Z
  exact equivalenceCore_kanComplex _

private theorem isPullback_of_eq {K L M N : SSet.{u}} {a : K ⟶ L} {b : K ⟶ M} {p : L ⟶ N}
    {r r' : M ⟶ N} (h : IsPullback a b p r) (e : r = r') : IsPullback a b p r' :=
  e ▸ h

/-- In the space of pairs of an inverse image functor `φ : X ⟶ Z` and an arrow `1 ⟶ φ(U)`, the fibre
over `φ` is equivalent to `Map_Z(1, φ(U))`. -/
theorem exists_mappingSpace_equivalence_sectionPairs_fiber (hZ : IsInfinityTopos.{u, u + 1} Z)
    {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) (U : X _⦋0⦌) {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    ∃ d : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
        pullback (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z)
            (inverseImageEvaluation U Z)))
          (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ inverseImageCore X Z),
      categoricalEquivalences d := by
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  let q₀ : sectionPairs U Z ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) := pullback.snd _ _
  have hq₀ : IsLeftFibration q₀ := isLeftFibration_sectionPairs_snd hZ U
  obtain ⟨d, hd, -⟩ := exists_mappingSpace_equivalence_pointedObjectsTarget_fiber ht
    (φ.app (op ⦋0⦌) U)
  have h := ((IsPullback.of_hasPullback (equivalenceCoreMap q₀)
    (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _)).paste_horiz
      hq₀.isPullback_equivalenceCoreMap).paste_horiz
        (IsPullback.of_hasPullback (pointedObjectsTarget Z) (inverseImageEvaluation U Z))
  have hv : ((SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
      (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1})).ι) ≫
        inverseImageEvaluation U Z = SSet.const (φ.app (op ⦋0⦌) U) :=
    (congrArg (· ≫ inverseImageEvaluation U Z) (SSet.const_comp (inverseImageCoreVertex hφ)
      (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1})).ι)).trans <|
        (SSet.const_comp _ _).trans
          (congrArg SSet.const (inverseImageEvaluation_app_inverseImageVertex hφ U))
  replace h := isPullback_of_eq h hv
  let i := h.isoPullback.symm
  have hi : categoricalEquivalences i.hom := categoricalEquivalences.of_isIso i.hom
  exact ⟨d ≫ i.hom, categoricalEquivalences.comp_mem _ _ hd hi⟩

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), the fibre
sequence.** Let `π* : X ⟶ X_{/U}` be right adjoint to the projection. Then
`Map(1, φ(U)) ⟶ Map_LTop(X_{/U}, Z) ⟶ Map_LTop(X, Z)` is a homotopy fibre sequence over every
inverse image functor `φ`: the composition with `π*` is a homotopy equivalence `c` followed by a Kan
fibration `q`, and the fibre of `q` over `φ` is equivalent to `Map_Z(1, φ(U))`. -/
theorem exists_fibration_inverseImageCoreRestriction_slice {U : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ (E : SSet.{u + 1}) (c : inverseImageCore
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z ⟶ E)
      (q : E ⟶ inverseImageCore X Z), categoricalEquivalences c ∧ Fibration q ∧
      c ≫ q = inverseImageCoreRestriction (.of_geometricMorphism π) Z ∧
      ∀ {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) (t : Z _⦋0⦌), IsFinal Z t →
        ∃ d : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
            pullback q (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _),
          categoricalEquivalences d := by
  have hX := π.targetTopos
  have := hX.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  have ho := isFinal_overcategoryVertex_id U
  let Φ := sectionComparison (.of_geometricMorphism π) (sliceUnitSection η) ho Z
  have hΦ : categoricalEquivalences Φ :=
    categoricalEquivalences_sectionComparison_slice hX π η hη _ rfl ho hZ
  let q₀ : sectionPairs U Z ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) := pullback.snd _ _
  have hq₀ : IsLeftFibration q₀ := isLeftFibration_sectionPairs_snd hZ U
  have hΦq : Φ ≫ q₀ = inverseImageRestriction (.of_geometricMorphism π) Z :=
    sectionComparison_snd _ _ _ _
  have := equivalenceCore_kanComplex (sectionPairs U Z)
  have := kanComplex_inverseImageCore
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z
  refine ⟨equivalenceCore (sectionPairs U Z), equivalenceCoreMap Φ, equivalenceCoreMap q₀,
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 <|
      hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hΦ,
    hq₀.fibration_equivalenceCoreMap, ?_, fun {φ} hφ t ht ↦ ?_⟩
  · exact (equivalenceCoreFunctor.map_comp Φ q₀).symm.trans (congrArg equivalenceCoreMap hΦq)
  · exact exists_mappingSpace_equivalence_sectionPairs_fiber hZ hφ U ht

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), maps between
slices.** Let `U` and `V` be objects of an ∞-topos `X`, with étale inverse images
`π* : X ⟶ X_{/U}` and `ρ* : X ⟶ X_{/V}`. The homotopy fibre of the composition with `π*` from
`Map_LTop(X_{/U}, X_{/V})` to `Map_LTop(X, X_{/V})` over `ρ*` is equivalent to `Map_X(V, U)`. This
fibre is the space of maps from `X_{/U}` to `X_{/V}` in `LTop` under `X`. -/
theorem exists_mappingSpace_equivalence_slice_slice {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    ∃ (E : SSet.{u + 1}) (c : inverseImageCore
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⟶ E)
      (q : E ⟶ inverseImageCore X
        (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))),
      categoricalEquivalences c ∧ Fibration q ∧
      c ≫ q = inverseImageCoreRestriction (.of_geometricMorphism π) _ ∧
      ∃ d : cylinderMappingFiber V U ⟶ pullback q (SSet.const (inverseImageCoreVertex
          (.of_geometricMorphism ρ)) : (Δ[0] : SSet.{u + 1}) ⟶ _), categoricalEquivalences d := by
  have := ρ.targetTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨E, c, q, hc, hq, hcq, h⟩ :=
    exists_fibration_inverseImageCoreRestriction_slice π hπ ρ.sourceTopos
  obtain ⟨d, hd⟩ := h (.of_geometricMorphism ρ) _ (isFinal_overcategoryVertex_id V)
  have h₁ := hρ.exists_mappingSpace_equivalence (overcategoryVertex (Edge.id V)) U
  rw [simplicialOvercategoryProjection_overcategoryVertex] at h₁
  obtain ⟨d₁, hd₁⟩ := h₁
  exact ⟨E, c, q, hc, hq, hcq, d₁ ≫ d, categoricalEquivalences.comp_mem _ _ hd₁ hd⟩

/-- There is an inverse image functor `X_{/U} ⟶ X_{/V}` compatible with the inverse images from `X`
if and only if there is an arrow `V ⟶ U` in `X`. By `isEtaleInverseImage_slice_slice` all these
functors are étale. -/
theorem exists_inverseImageFunctor_slice_slice_iff {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    (∃ F : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
        simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X),
      IsInverseImageFunctor F ∧ AreHomotopic (π.inverseImage ≫ F) ρ.inverseImage) ↔
      Nonempty (Edge V U) := by
  have := ρ.targetTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  rw [exists_inverseImageFunctor_slice_iff ρ.targetTopos π hπ ρ.sourceTopos
    (.of_geometricMorphism ρ)]
  constructor
  · rintro ⟨t, ht, ⟨s⟩⟩
    obtain ⟨ε, -⟩ := exists_counit θ hθ
    obtain ⟨k, hk₁, hk₀⟩ := ht.exists_hom (overcategoryVertex (Edge.id V))
    obtain ⟨a, -⟩ := exists_homMk_eq (homMk ((Edge.mk k hk₁ hk₀).map
      (simplicialOvercategoryProjection _)) ≫ homMk (s.map (simplicialOvercategoryProjection _)) ≫
        homMk (homEdge ε U))
    exact ⟨a.ofEq (simplicialOvercategoryProjection_overcategoryVertex _) rfl⟩
  · rintro ⟨a⟩
    obtain ⟨s, -⟩ := exists_homMk_eq (homMk (sliceUnitSection θ) ≫ homMk (a.map ρ.inverseImage))
    exact ⟨_, isFinal_overcategoryVertex_id V, ⟨s⟩⟩

/-- An inverse image functor between slices of `X` which is compatible with the inverse images from
`X` is étale. This is a case of HTT Corollary 6.3.5.9. -/
theorem isEtaleInverseImage_slice_slice {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage)
    {F : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hF : IsInverseImageFunctor F) (h : AreHomotopic (π.inverseImage ≫ F) ρ.inverseImage) :
    IsEtaleInverseImage F := by
  have hπ' : IsEtaleInverseImage π.inverseImage :=
    ⟨_, 𝟙 _, categoricalEquivalences.id_mem _, by rwa [Category.comp_id]⟩
  have hρ' : IsEtaleInverseImage ρ.inverseImage :=
    ⟨_, 𝟙 _, categoricalEquivalences.id_mem _, by rwa [Category.comp_id]⟩
  have := ρ.targetTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  exact .of_comp ρ.sourceTopos π.sourceTopos π.targetTopos hπ' hF (hρ'.of_areHomotopic h.symm)

end MappingSpaces

end

end HigherToposTheory
