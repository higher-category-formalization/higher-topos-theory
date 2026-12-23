module

public import HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
public import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
public import HigherToposTheory.Chapter6.LTopSlicePushouts
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-!
# Mapping spaces between slices in the undercategory of `LTop`
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-- The point of a mapping space of `LTop` given by an inverse image functor. -/
abbrev lTopHomPoint {X Z : LTopStrict.{u}} {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) :
    (Δ[0] : SSet.{u + 2}) ⟶ (X ⟶[SSet.{u + 2}] Z) :=
  SSet.const ((eHomEquiv SSet.{u + 2} (LTopStrict.hom hφ)).app (op ⦋0⦌) PUnit.unit)

/-- **Mapping spaces in the undercategory of `LTop`.** Let `p : X ⟶ A` be an inverse image functor
and let `α : 1 ⟶ p(U)` be an arrow of `A` with final source, such that evaluation at `α` identifies
the maps from `A` to `Z` with the pairs of an inverse image functor on `X` and a section. For
`φ : X ⟶ Z` the space of sections of `φ(U)` is equivalent to the mapping space from `p` to `φ` in
the undercategory of `LTop` at `X`. If the point `P` goes to a map with underlying functor `ψ`, then
`P` is equivalent to the pair `(p ≫ ψ, ψ(α))`. -/
theorem exists_equivalence_leftMappingSpace_lTop {X A : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    (hp : IsInverseImageFunctor p) {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌}
    (α : Edge o (p.app (op ⦋0⦌) U)) (ho : IsFinal A.val.1 o) (Z : LTopStrict.{u})
    (hα : categoricalEquivalences (lTopSectionEvaluation hp α ho Z)) {φ : X.val.1 ⟶ Z.val.1}
    (hφ : IsInverseImageFunctor φ) :
    ∃ Θ : pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ) ⟶
        leftMappingSpace (undercategoryVertex (lTopEdge hp)) (undercategoryVertex (lTopEdge hφ)),
      categoricalEquivalences Θ ∧ ∀ (P : (Δ[0] : SSet.{u + 2}) ⟶ _) {ψ : A.val.1 ⟶ Z.val.1}
        (hψ : IsInverseImageFunctor ψ),
        leftMappingSpaceEdge (P ≫ Θ) ≫ simplicialUndercategoryProjection _ =
          SSet.yonedaEquiv.symm (lTopEdge hψ).edge →
        toKanHomotopyCategory.map (P ≫ pullback.fst _ _) =
          toKanHomotopyCategory.map (lTopHomPoint hψ ≫ lTopSectionEvaluation hp α ho Z) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have h₁ := kanComplex_lTopSimplicial_hom A Z
  have h₂ := kanComplex_lTopSimplicial_hom X Z
  have h₃ := fibration_lTopSectionPairsProjection U Z
  obtain ⟨Θ, hΘ, H⟩ := exists_equivalence_leftMappingSpace_undercategoryVertex
    (B := lTopSimplicial.{u}) lTopNerveIso.{u} (LTopStrict.hom hp) (LTopStrict.hom hφ)
    (hyz := h₁) (hxz := h₂) hα (lTopSectionEvaluation_projection _ _ _ _)
  exact ⟨Θ, hΘ, fun P ψ hψ h ↦ H P (LTopStrict.hom hψ) h⟩

/-! ### The fibre of the pairs, on vertices -/

private theorem isPullback_of_eq {K L M N : SSet.{u}} {a : K ⟶ L} {b : K ⟶ M} {p : L ⟶ N}
    {r r' : M ⟶ N} (h : IsPullback a b p r) (e : r = r') : IsPullback a b p r' :=
  e ▸ h

/-- The fibre over `φ` of the pairs `(φ, 1 ⟶ φ(U))`: an arrow `β` goes to the pair `(φ, β)`. -/
private theorem exists_sectionPairs_fiber {X Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {φ : X ⟶ Z} (hφ : IsInverseImageFunctor φ) (U : X _⦋0⦌) {t : Z _⦋0⦌} (ht : IsFinal Z t) :
    ∃ d : cylinderMappingFiber t (φ.app (op ⦋0⦌) U) ⟶
        pullback (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z)
            (inverseImageEvaluation U Z)))
          (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ inverseImageCore X Z),
      categoricalEquivalences d ∧ ∀ β : Edge t (φ.app (op ⦋0⦌) U),
        ((d ≫ pullback.fst _ _).app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm β)).val =
          sectionPair hZ hφ β ht := by
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  let q₀ : sectionPairs U Z ⟶ (inverseImageFunctors X Z : SSet.{u + 1}) := pullback.snd _ _
  have hq₀ : IsLeftFibration q₀ := isLeftFibration_sectionPairs_snd hZ U
  obtain ⟨d, hd, hd'⟩ := exists_mappingSpace_equivalence_pointedObjectsTarget_fiber ht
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
          (congrArg SSet.const ((congrArg ((inverseImageEvaluation U Z).app (op ⦋0⦌))
            (inverseImageCoreVertex_val hφ)).trans
              (inverseImageEvaluation_app_inverseImageVertex hφ U)))
  replace h := isPullback_of_eq h hv
  let i := h.isoPullback.symm
  have hi : categoricalEquivalences i.hom := categoricalEquivalences.of_isIso i.hom
  have hif : i.hom ≫ (pullback.fst (equivalenceCoreMap q₀) (SSet.const (inverseImageCoreVertex hφ)) ≫
      (equivalenceCore (sectionPairs U Z)).ι) ≫ pullback.fst (pointedObjectsTarget Z)
        (inverseImageEvaluation U Z) = pullback.fst _ _ :=
    h.isoPullback_inv_fst
  refine ⟨d ≫ i.hom, categoricalEquivalences.comp_mem _ _ hd hi, fun β ↦ ?_⟩
  refine sectionPairs_vertex_ext ?_ ?_
  · rw [sectionPair_fst]
    have h₁ : ((d ≫ i.hom) ≫ pullback.fst (equivalenceCoreMap q₀)
        (SSet.const (inverseImageCoreVertex hφ)) ≫ (equivalenceCore (sectionPairs U Z)).ι ≫
          pullback.fst (pointedObjectsTarget Z) (inverseImageEvaluation U Z)) ≫
            (pointedObjects Z).ι = cylinderMappingFiberInclusion _ _ := by
      refine Eq.trans ?_ hd'
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      refine congrArg (d ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pointedObjects Z).ι) ?_)
      exact (congrArg (i.hom ≫ ·) (Category.assoc _ _ _).symm).trans hif
    exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌))
      ((cylinderMappingFiberVertexEquiv _ _).symm β)).trans (arrowVertexOfEdge_eq β)
  · rw [sectionPair_snd]
    have h₂ : (d ≫ i.hom) ≫ pullback.fst (equivalenceCoreMap q₀)
        (SSet.const (inverseImageCoreVertex hφ)) ≫ (equivalenceCore (sectionPairs U Z)).ι ≫ q₀ =
          SSet.const (inverseImageVertex hφ) := by
      have hc := pullback.condition (f := equivalenceCoreMap q₀)
        (g := (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _))
      have hc' := congrArg (· ≫ (equivalenceCore (inverseImageFunctors X Z : SSet.{u + 1})).ι) hc
      refine (congrArg ((d ≫ i.hom) ≫ ·) ((congrArg (_ ≫ ·) (equivalenceCoreMap_ι q₀).symm).trans
        ((Category.assoc _ _ _).symm.trans (hc'.trans (Category.assoc _ _ _))))).trans ?_
      refine (congrArg (fun a ↦ (d ≫ i.hom) ≫ pullback.snd _ _ ≫ a)
        (SSet.const_comp _ _)).trans ?_
      refine (congrArg _ (SSet.comp_const _ _)).trans ((SSet.comp_const _ _).trans ?_)
      exact congrArg SSet.const (inverseImageCoreVertex_val hφ)
    refine (ConcreteCategory.congr_hom (congr_app h₂ (op ⦋0⦌))
      ((cylinderMappingFiberVertexEquiv _ _).symm β)).trans ?_
    simp

private theorem isPullback_uliftFunctor {P K L M : SSet.{u}} {f : P ⟶ K} {g : P ⟶ L} {a : K ⟶ M}
    {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)
      ((SSet.uliftFunctor.{u + 1, u}).map a) ((SSet.uliftFunctor.{u + 1, u}).map b) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 1, u}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact h.map _

/-- A model for a fibre in a smaller universe, with its map to the total space. -/
private theorem exists_fibre_uliftFunctor {E B F : SSet.{u}} {q : E ⟶ B} {b : B _⦋0⦌}
    {H : SSet.{u + 1}} (e : H ≅ (SSet.uliftFunctor.{u + 1, u}).obj B) (h : H _⦋0⦌)
    (hh : e.hom.app (op ⦋0⦌) h = ULift.up b)
    (d : F ⟶ pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) (hd : categoricalEquivalences d) :
    ∃ d' : (SSet.uliftFunctor.{u + 1, u}).obj F ⟶ pullback
        ((SSet.uliftFunctor.{u + 1, u}).map q ≫ e.inv) (SSet.const h : (Δ[0] : SSet.{u + 1}) ⟶ H),
      categoricalEquivalences d' ∧
        d' ≫ pullback.fst _ _ = (SSet.uliftFunctor.{u + 1, u}).map (d ≫ pullback.fst _ _) := by
  have hP := isPullback_uliftFunctor (IsPullback.of_hasPullback q
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
  have hP' : IsPullback ((SSet.uliftFunctor.{u + 1, u}).map (pullback.fst q (SSet.const b)))
      ((SSet.uliftFunctor.{u + 1, u}).map (pullback.snd q (SSet.const b)) ≫
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom)
      ((SSet.uliftFunctor.{u + 1, u}).map q ≫ e.inv) (SSet.const h) := by
    refine .of_iso hP (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) e.symm ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, SSet.const_comp, hh]
      rfl
  refine ⟨(SSet.uliftFunctor.{u + 1, u}).map d ≫ hP'.isoPullback.hom,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hd)
      (categoricalEquivalences.of_isIso _), ?_⟩
  rw [Category.assoc, hP'.isoPullback_hom_fst, Functor.map_comp]

/-- The fibre of the pairs `(φ, 1 ⟶ φ(U))` over `φ`, in the universe of the mapping spaces of `LTop`.
An arrow `β` goes to the pair `(φ, β)`. -/
private theorem exists_lTopSectionPairs_fiber {X Z : LTopStrict.{u}}
    {φ : X.val.1 ⟶ Z.val.1} (hφ : IsInverseImageFunctor φ) (U : X.val.1 _⦋0⦌) {t : Z.val.1 _⦋0⦌}
    (ht : IsFinal Z.val.1 t) :
    ∃ d : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber t (φ.app (op ⦋0⦌) U)) ⟶
        pullback (lTopSectionPairsProjection U Z) (lTopHomPoint hφ),
      categoricalEquivalences d ∧ ∀ β : Edge t (φ.app (op ⦋0⦌) U),
        (d ≫ pullback.fst _ _).app (op ⦋0⦌) (ULift.up ((cylinderMappingFiberVertexEquiv _ _).symm β)) =
          ULift.up (equivalenceCoreVertex (sectionPair Z.property hφ β ht)) := by
  obtain ⟨d, hd, hβ⟩ := exists_sectionPairs_fiber Z.property hφ U ht
  obtain ⟨d', hd', h⟩ := exists_fibre_uliftFunctor (lTopHomIso X Z) _ ((congrArg (fun a ↦
    (lTopHomIso X Z).hom.app (op ⦋0⦌) (a.app (op ⦋0⦌) PUnit.unit))
      (LTopStrict.eHomEquiv_hom hφ)).trans (lTopHomIso_lTopArrow hφ)) d hd
  refine ⟨d', hd', fun β ↦ ?_⟩
  refine (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) _).trans ?_
  exact congrArg ULift.up (Subtype.ext (hβ β))

/-- **[HTT Remark 6.3.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=636), maps between
slices in `LTop` under `X`.** Let `U` and `V` be objects of an ∞-topos `X`, with étale inverse images
`π* : X ⟶ X_{/U}` and `ρ* : X ⟶ X_{/V}`. The mapping space `Map_X(V, U)` is equivalent to the
mapping space from `π*` to `ρ*` in the undercategory of `LTop` at `X`. -/
theorem exists_equivalence_leftMappingSpace_lTop_slice_slice {X : SSet.{u + 1}} {U V : X _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (ρ : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    ∃ Θ : (SSet.uliftFunctor.{u + 2, u + 1}).obj (cylinderMappingFiber V U) ⟶
        leftMappingSpace
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)))
          (undercategoryVertex (lTopEdge (X := LTopStrict.of π.targetTopos)
            (Y := LTopStrict.of ρ.sourceTopos) (.of_geometricMorphism ρ))),
      categoricalEquivalences Θ := by
  have := π.targetTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨Θ, hΘ, -⟩ := exists_equivalence_leftMappingSpace_lTop
    (X := LTopStrict.of π.targetTopos) (A := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)
    (sliceUnitSection η) (isFinal_overcategoryVertex_id U) (LTopStrict.of ρ.sourceTopos)
    (categoricalEquivalences_lTopSectionEvaluation_slice π η hη _ _)
    (φ := ρ.inverseImage) (.of_geometricMorphism ρ)
  obtain ⟨d, hd⟩ := exists_mappingSpace_equivalence_lTopSectionPairs_fiber
    (X := LTopStrict.of π.targetTopos) (Z := LTopStrict.of ρ.sourceTopos) (φ := ρ.inverseImage)
    (.of_geometricMorphism ρ) U (isFinal_overcategoryVertex_id V)
  have h₁ := hρ.exists_mappingSpace_equivalence (overcategoryVertex (Edge.id V)) U
  rw [simplicialOvercategoryProjection_overcategoryVertex] at h₁
  obtain ⟨d₁, hd₁⟩ := h₁
  exact ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map d₁ ≫ d ≫ Θ, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hd₁) (categoricalEquivalences.comp_mem _ _ hd hΘ)⟩

end

end HigherToposTheory
