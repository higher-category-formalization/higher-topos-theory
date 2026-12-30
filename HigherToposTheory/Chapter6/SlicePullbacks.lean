module

public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.CartesianEdges
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
# Pullbacks in slices

If a quasicategory `C` has pullbacks, then so does every slice `C_{/x}`: the arrow quasicategory of
`C_{/x}` has Cartesian lifts against its target map. We also record that a morphism from a final
object to a `0`-truncated object is `(-1)`-truncated.

## Main results

- `isCartesianFibration_arrowTarget_simplicialOvercategory`: slices of a quasicategory with
  pullbacks have pullbacks.
- `isTruncatedMorphism_neg_one_of_isFinal`: a morphism from a final object to a `0`-truncated
  object is a monomorphism.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint HasSimplicialHomotopyInverse
  kanComplex_standardPoint toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Restriction of overcategories along an isomorphism of shapes is an isomorphism. -/
theorem isIso_simplicialOvercategoryRestrict {A B C : SSet.{u}} (k : A ⟶ B) [IsIso k]
    (p : B ⟶ C) : IsIso (simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl) := by
  have := LeanFormalizations.Quasicategories.isIso_leftJoinExtensionsRestrict k p
  have h := simplicialOvercategoryRestrict_isoShared k p
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

/-- An object of a quasicategory which lifts a final object along a trivial Kan fibration is
final. -/
private theorem isFinal_of_trivialKanFibration {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} (hf : trivialKanFibrations f) {x : X _⦋0⦌}
    (hx : IsFinal Y (f.app (op ⦋0⦌) x)) : IsFinal X x := by
  have hce : SimplicialMap.IsCategoricalEquivalence f :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf))
  exact (SimplicialMap.isHFinal_iff_isFinal x).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hce x).1
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hx))

/-- A trivial Kan fibration is surjective on vertices. -/
private theorem exists_vertex_of_trivialKanFibration {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) : ∃ x, f.app (op ⦋0⦌) x = y := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  let j : (⊥_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := initial.to _
  let sq : CommSq (initial.to X) j f (SSet.yonedaEquiv.symm y) := ⟨initial.hom_ext _ _⟩
  obtain ⟨r⟩ := ((hf j (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv r.l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, r.fac_right, Equiv.apply_symm_apply]

/-- **Slices have pullbacks.** If a quasicategory `C` has pullbacks, then so does its slice over
any object. The projection of the slice is a right fibration, so cones over a cospan in the slice
are the cones over its image in `C`, and limits are created by the projection. -/
theorem isCartesianFibration_arrowTarget_simplicialOvercategory {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (x : C _⦋0⦌) :
    IsCartesianFibration
      (arrowEndpoint (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) 1) := by
  let D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  let e : simplicialJoin (∂Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
    LeanFormalizations.Quasicategories.suffixPointJoinBoundaryIso 0
  let z := e.hom ≫ p
  obtain ⟨c₀, hc₀⟩ := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hC (p ≫ π)
  let : (simplicialOvercategory (p ≫ π)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory z).Quasicategory := quasicategory_simplicialOvercategory _
  -- Restriction along the shape isomorphism.
  let RC := simplicialOvercategoryRestrict (p := p ≫ π) (r := e.hom ≫ p ≫ π) e.hom rfl
  have := isIso_simplicialOvercategoryRestrict e.hom (p ≫ π)
  let RD := simplicialOvercategoryRestrict (p := p) (r := z) e.hom rfl
  have := isIso_simplicialOvercategoryRestrict e.hom p
  have hc₁ : IsFinal _ (RC.app (op ⦋0⦌) c₀) := hc₀.map_iso (asIso RC)
  -- The comparison of slices along the right fibration is a trivial Kan fibration.
  have hT := hπ.trivialKanFibrations_simplicialOvercategoryPostcomp_rightCone z
  let T := simplicialOvercategoryPostcomp z π
  have hzπ : z ≫ π = e.hom ≫ p ≫ π := Category.assoc _ _ _
  let i : simplicialOvercategory (e.hom ≫ p ≫ π) ≅ simplicialOvercategory (z ≫ π) :=
    eqToIso (congrArg simplicialOvercategory hzπ.symm)
  have hc₂ : IsFinal _ (i.hom.app (op ⦋0⦌) (RC.app (op ⦋0⦌) c₀)) := hc₁.map_iso i
  let : (simplicialOvercategory (z ≫ π)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨c₃, hc₃⟩ := exists_vertex_of_trivialKanFibration hT
    (i.hom.app (op ⦋0⦌) (RC.app (op ⦋0⦌) c₀))
  have hc₃' : IsFinal _ c₃ := isFinal_of_trivialKanFibration hT (hc₃ ▸ hc₂)
  refine ⟨(inv RD).app (op ⦋0⦌) c₃, ?_⟩
  have h := hc₃'.map_iso (asIso RD).symm
  exact h

/-! ### Maps from final objects to `0`-truncated objects -/

/-- The inclusion of a point into a constant simplicial set is `(-1)`-truncated. -/
private theorem isTruncatedKanMap_neg_one_const_point (A : Type u)
    (c : ((Functor.const SimplexCategoryᵒᵖ).obj A : SSet.{u}) _⦋0⦌) :
    IsTruncatedKanMap (-1) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ (Functor.const _).obj A) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let T : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let S : Set (π₀ T) := {π₀.mk c}
  let TS := componentSubcomplex T S
  -- Components of a constant simplicial set are its elements.
  have hπ (a b : A) (h : π₀.mk (show T _⦋0⦌ from a) = π₀.mk (show T _⦋0⦌ from b)) : a = b := by
    have key : ∀ x y : T _⦋0⦌, Edge x y → x = y := fun x y e ↦ e.src_eq.symm.trans e.tgt_eq
    exact congrArg (π₀.lift (fun x : T _⦋0⦌ ↦ (x : A)) fun _ _ e ↦ key _ _ e) h
  have hmem : ∀ n (σ : TS.obj n), (show A from σ.1) = (show A from c) := by
    intro n σ
    exact hπ _ _ (σ.property (SimplexCategory.const ⦋0⦌ n.unop 0))
  have hlift : ∀ n (x : (Δ[0] : SSet.{u}).obj n),
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ T).app n x ∈ TS.obj n := by
    intro n x i
    rfl
  let j : (Δ[0] : SSet.{u}) ⟶ TS := Subcomplex.lift _ (by
    rintro n _ ⟨x, rfl⟩
    exact hlift n x)
  have hj : j ≫ TS.ι = SSet.const c := Subcomplex.lift_ι _ _
  have hinv : HasSimplicialHomotopyInverse j := by
    refine ⟨stdSimplex.isTerminalObj₀.from _, ?_, ?_⟩
    · rw [stdSimplex.isTerminalObj₀.hom_ext (j ≫ _) (𝟙 _)]
      exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 rfl
    · have : stdSimplex.isTerminalObj₀.from (TS : SSet.{u}) ≫ j = 𝟙 _ := by
        ext n σ
        apply Subtype.ext
        exact (hmem n σ).symm
      rw [this]
      exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 rfl
  refine (isTruncatedKanMap_iff_of_homotopySquare (f := SSet.const c) (f' := TS.ι) hinv
    ⟨𝟙 T, (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 (by rw [Category.comp_id]),
      (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 (by rw [Category.id_comp])⟩
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 (by rw [Category.comp_id, hj]))
    (-1)).2 ?_
  exact isTruncatedKanMap_neg_one_componentSubcomplex_ι T S

/-- A map from a contractible Kan complex to a `0`-truncated Kan complex is `(-1)`-truncated. -/
theorem isTruncatedKanMap_neg_one_of_isHomotopyTruncated {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (hX : IsHomotopyTruncated (-2) X) (hY : IsHomotopyTruncated 0 Y)
    (g : X ⟶ Y) : IsTruncatedKanMap (-1) g := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have ha := isHomotopyTruncated_neg_two_iff.1 hX
  obtain ⟨s, ⟨H⟩, -⟩ := id ha
  have hb := isHomotopyTruncated_zero_iff_componentLabel.1 hY
  let f' := s ≫ g ≫ componentLabel Y
  have hf' : f' = SSet.const (SSet.yonedaEquiv f') := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hH : toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X ≫ s) =
      toKanHomotopyCategory.map (𝟙 X) := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩
  refine (isTruncatedKanMap_iff_of_homotopySquare (f := g) (f' := f') ha hb ?_ (-1)).2 ?_
  · apply (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
    simp only [f', Functor.map_comp] at hH ⊢
    rw [← Category.assoc, hH, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [hf']
    exact isTruncatedKanMap_neg_one_const_point (π₀ Y) _

/-- A morphism from a final object to a `0`-truncated object is `(-1)`-truncated. -/
theorem isTruncatedMorphism_neg_one_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t z : C _⦋0⦌}
    (ht : IsFinal C t) (hz : IsTruncatedObject 0 z) (σ : Edge t z) :
    IsTruncatedMorphism (-1) σ := by
  intro v
  have : (LeanFormalizations.Quasicategories.rightMappingSpace v t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex v t
  have : (LeanFormalizations.Quasicategories.rightMappingSpace v z).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex v z
  refine isTruncatedKanMap_neg_one_of_isHomotopyTruncated ?_ ?_ _
  · exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso v t).hom) (-2)).1
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht v)
  · exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso v z).hom) 0).1 (hz v)

end

end HigherToposTheory
