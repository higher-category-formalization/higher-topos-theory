module

public import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
public import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.StrongFinality
import LeanFormalizations.Quasicategories.PointOvercategoryYoneda

/-!
# Colimit cones in spaces

A geometric weak equivalence from the total space of a classified diagram
to the pointed fibre at a vertex supplies a colimit cone with that vertex
as apex. A small total space has a small Kan replacement, so this constructs
all small colimits in the category of spaces. The base and apex comparisons
are the actual maps of the pointed-spaces pullback.

This is the colimit assertion of
[HTT Corollary 4.2.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=278)
for spaces. The proof uses the pointed Yoneda comparison and the geometric
criterion of Proposition 3.3.4.5.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_cone_at_final_vertex {K C : SSet.{u}} {y : C _⦋0⦌}
    (hy : IsFinal C y) (b : K ⟶ C) :
    ∃ q : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ q = b ∧
      simplicialRightConePoint.app K ≫ q = (SSet.const y : Δ[0] ⟶ C) := by
  let t : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
  let p := simplicialOvercategoryProjection t
  have hp : (monomorphisms SSet.{u}).rlp p := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hy
  let j : (⊥_ SSet.{u}) ⟶ K := initial.to K
  let sq : CommSq (initial.to _) j p b := ⟨initial.hom_ext _ _⟩
  obtain ⟨r⟩ := ((hp j inferInstance).sq_hasLift sq).exists_lift
  let q := simplicialOvercategoryHomEquiv t K r.l
  refine ⟨q.val, ?_, q.property⟩
  exact (simplicialOvercategoryProjection_homEquiv t r.l).symm.trans r.fac_right

private theorem isFinal_actualPointOvercategoryIdentity {S : SSet.{u}} [S.Quasicategory]
    (y : S _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const y : Δ[0] ⟶ S))
      (SSet.yonedaEquiv (actualPointOvercategoryIdentity y)) := by
  let e := simplicialOvercategoryIsoShared (SSet.const y : Δ[0] ⟶ S)
  have h : (e.hom.app (op ⦋0⦌)) (SSet.yonedaEquiv (actualPointOvercategoryIdentity y)) =
      pointOvercategoryIdentity y := by
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (actualPointOvercategoryIdentity y ≫ e.hom) = _
    rw [actualPointOvercategoryIdentity_shared, SSet.yonedaEquiv_const]
  have hy := (isFinal_pointOvercategoryIdentity y).map_iso e.symm
  rw [← h] at hy
  simpa using hy

private abbrev mappingAdjoint {E S Y : SSet.{u}} (p : E ⟶ S) {A : Over S}
    (f : A ⟶ mappingRightFibration p Y) : ((Over.pullback p).obj A).left ⟶ Y :=
  ((mappingRightAdjunction p).homEquiv A Y).symm f

private theorem mappingAdjoint_comp {E S Y : SSet.{u}} (p : E ⟶ S) {A B : Over S}
    (i : A ⟶ B) (f : B ⟶ mappingRightFibration p Y) :
    mappingAdjoint p (i ≫ f) = ((Over.pullback p).map i).left ≫ mappingAdjoint p f :=
  (mappingRightAdjunction p).homEquiv_naturality_left_symm i f

private theorem mappingAdjoint_homotopy {E S Y : SSet.{u}} (p : E ⟶ S) {A : Over S}
    {f g : A ⟶ mappingRightFibration p Y} (h : SimplicialHomotopicOver f g) :
    Nonempty (SSet.Homotopy (mappingAdjoint p f) (mappingAdjoint p g)) := by
  obtain ⟨H, _⟩ := h.baseChange p
  change Nonempty (SSet.Homotopy (((mappingRightAdjunction p).homEquiv A Y).symm f)
    (((mappingRightAdjunction p).homEquiv A Y).symm g))
  rw [(mappingRightAdjunction p).homEquiv_counit, (mappingRightAdjunction p).homEquiv_counit]
  exact KanHomotopyCategory.homotopy_postcomp H ((mappingRightAdjunction p).counit.app Y)

private theorem geometric_overPullbackMap_iff {E S : SSet.{u}} (p : E ⟶ S) {A B : Over S}
    (i : A ⟶ B) :
    simplicialGeometricWeakEquivalences ((Over.pullback p).map i).left ↔
      simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p B.hom) i.left) := by
  let m := ((Over.pullback p).map i).left
  let e := pullbackSymmetry B.hom p
  have sq : IsPullback (m ≫ e.hom) (pullback.fst A.hom p) (pullback.snd p B.hom) i.left := by
    apply (isPullback_overPullbackMap p i).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    · exact (Category.id_comp _).symm
    · simp
    · exact (Category.comp_id _).trans (pullbackSymmetry_hom_comp_snd B.hom p).symm
    · simp
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso sq.isoPullback.hom,
    sq.isoPullback_hom_fst, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
/-- A geometric weak equivalence from the actual total space of a diagram
to a pointed fibre constructs a colimit cone with that specified apex. -/
theorem exists_colimitDiagram_spaces_of_geometric_fibreMap {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (y : spaces.{u} _⦋0⦌)
    (g : pullback b pointedSpacesProjection ⟶ pointedSpaceFiber y)
    (hg : simplicialGeometricWeakEquivalences g) :
    ∃ q : simplicialRightCone K ⟶ spaces.{u},
      simplicialRightConeDiagram.app K ≫ q = b ∧
      simplicialRightConePoint.app K ≫ q = (SSet.const y : Δ[0] ⟶ spaces.{u}) ∧ IsColimitDiagram q := by
  let P := pointedSpacesProjection.{u}
  let t := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let Y := pointedSpaceFiber y
  let R := Over.mk (simplicialOvercategoryProjection t)
  let F := mappingRightFibration P Y
  let j : R ⟶ F := pointedMappingYoneda y
  let a : Over.mk b ⟶ F := ((mappingRightAdjunction P).homEquiv (Over.mk b) Y) g
  obtain ⟨r, _, hr⟩ := pointedMappingYoneda_homotopyInverseOver y
  let s : Over.mk b ⟶ R := a ≫ r
  have hsr : SimplicialHomotopicOver (s ≫ j) a := by
    have hh := hr.precomp a
    simpa only [Category.assoc, Category.comp_id, s] using hh
  obtain ⟨Q, hbase, hapex⟩ := exists_cone_at_final_vertex (K := K)
    (isFinal_actualPointOvercategoryIdentity y) s.left
  rw [← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv (actualPointOvercategoryIdentity y)),
    Equiv.symm_apply_apply] at hapex
  let q := Q ≫ R.hom
  let i := simplicialRightConeDiagram.app K
  let v := simplicialRightConePoint.app K
  have hb : i ≫ q = b := by
    change i ≫ Q ≫ R.hom = b
    rw [← Category.assoc, hbase]
    exact s.w
  have hv : v ≫ q = t := by
    change v ≫ Q ≫ R.hom = t
    rw [← Category.assoc, hapex]
    exact actualPointOvercategoryIdentity_projection y
  refine ⟨q, hb, hv, isColimitDiagram_of_geometric_pointedBaseInclusion q ?_⟩
  let k : Over.mk q ⟶ R := Over.homMk Q rfl
  let bi : Over.mk b ⟶ Over.mk q := Over.homMk i hb
  let vi : Over.mk t ⟶ Over.mk q := Over.homMk v hv
  let d := mappingAdjoint P (k ≫ j)
  have hbi : bi ≫ k = s := Over.OverMorphism.ext hbase
  have hvi : vi ≫ k ≫ j = pointedMappingIdentity y := by
    rw [← Category.assoc]
    apply Over.OverMorphism.ext
    change (v ≫ Q) ≫ (pointedMappingYoneda y).left = _
    rw [hapex, pointedMappingYoneda_identity]
  have hbd : ((Over.pullback P).map bi).left ≫ d = mappingAdjoint P (s ≫ j) := by
    change ((Over.pullback P).map bi).left ≫ mappingAdjoint P (k ≫ j) = _
    rw [← mappingAdjoint_comp, ← Category.assoc, hbi]
  have hvd : ((Over.pullback P).map vi).left ≫ d = 𝟙 Y := by
    change ((Over.pullback P).map vi).left ≫ mappingAdjoint P (k ≫ j) = _
    rw [← mappingAdjoint_comp, hvi]
    exact pointedMappingIdentity_adjoint y
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hp : leftFibrations (pullback.snd P q) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback P q) leftFibrations_pointedSpacesProjection
  have hwv : W ((Over.pullback P).map vi).left :=
    (geometric_overPullbackMap_iff P vi).2
      (simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_leftFibration_rightCone_apexInclusion (pullback.snd P q) hp))
  have hd : W d := W.of_precomp _ _ hwv (hvd.symm ▸ W.id_mem _)
  have hwb : W (((Over.pullback P).map bi).left ≫ d) := by
    rw [hbd]
    let : Y.KanComplex := pointedSpaceFiber_kan y
    have he := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 (mappingAdjoint_homotopy P hsr)
    have ha : mappingAdjoint P a = g :=
      ((mappingRightAdjunction P).homEquiv (Over.mk b) Y).symm_apply_apply g
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    rw [he, ha]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hg
  exact (geometric_overPullbackMap_iff P bi).1 (W.of_postcomp _ _ hd hwb)

/-- Every diagram of small spaces with a degreewise small indexing
simplicial set extends to a colimit cone. -/
theorem exists_colimitDiagram_spaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) :
    ∃ q : simplicialRightCone K ⟶ spaces.{u},
      simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q := by
  let U := pullback b pointedSpacesProjection
  let : FunctorToTypes.Small.{u} U := fun d ↦ small_pointedSpacesPullback_degree b d
  let A := FunctorToTypes.shrink.{u} U
  let X : KanCat.{u} := ⟨kanReplacement.obj A, kanComplex_kanReplacement A⟩
  let F := SSet.uliftFunctor.{u + 1, u}
  let e := simplicialShrinkLiftIso U
  let g := e.inv ≫ F.map (kanReplacementUnit.app A) ≫ liftedSpaceToPointedFiber X
  have hA : simplicialGeometricWeakEquivalences (F.map (kanReplacementUnit.app A)) :=
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit A))
  have hg : simplicialGeometricWeakEquivalences g :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _ hA
        (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse X)))
  obtain ⟨q, hb, _, hq⟩ := exists_colimitDiagram_spaces_of_geometric_fibreMap b (spaces.ofKan X) g hg
  exact ⟨q, hb, hq⟩

/-- A small diagram of spaces has a colimit, as an object under the diagram. -/
theorem exists_isInfinityColimit_spaces {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ spaces.{u}) : ∃ c, IsInfinityColimit p c := by
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_spaces p
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

end

end HigherToposTheory
