module

public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter6.SmallColimitDescent

/-!
# Simplicial resolutions of unbanded gerbes

For the locality step in [HTT Theorem 7.2.2.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753)
(printed p. 735), first forget the banding. By HTT Theorem 6.1.3.9(4), a Cartesian family of
arrows over a colimit cone has a colimit cone of sources. The resulting pointwise colimit
is a colimit among Cartesian arrows by universality. Restricting to gerbes imposes only a
condition on vertices, so the same boundary extensions witness the colimit there.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.GerbeCohomologyClassification
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

open CartesianEdgeColimits

variable {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}

private abbrev gerbeArrowIncl (X : SSet.{u + 1}) [X.Quasicategory] (n : ℕ) :=
  (unbandedGerbes X n).ι ≫ (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι

private theorem gerbeCartesian (hX : IsInfinityTopos.{u, u + 1} X)
    {A : SSet.{u + 1}} (d : A ⟶ (unbandedGerbes X n).toSSet) :
    IsCartesianTransformation (d ≫ gerbeArrowIncl X n) := by
  intro e
  exact (isCartesianEdge_relativeNGerbeFullTarget_iff hX n _).1
    (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ d))

private theorem gerbeColimit (hX : IsInfinityTopos.{u, u + 1} X)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ (unbandedGerbes X n).toSSet)
    (hc : IsColimitDiagram (c ≫ unbandedGerbesTarget X n)) : IsColimitDiagram c := by
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let F := arrowClassFullSubcategory (relativeNGerbeArrows X n)
  let E := cartesianEdgeSubcomplex (arrowEndpoint X 1)
  let i := gerbeArrowIncl X n
  have hi : Subcomplex.range i ≤ E :=
    (range_le_cartesianEdgeSubcomplex_iff i).2
      ((isCartesianTransformation_iff_cartesianEdges _).1 (gerbeCartesian hX (𝟙 _)))
  let j := Subcomplex.lift i hi
  have hj : j ≫ E.ι = i := Subcomplex.lift_ι _ _
  have ht : IsColimitDiagram ((c ≫ i) ≫ arrowEndpoint X 1) := hc
  have ha := gerbeCartesian hX c
  have hs := (hX.isColimitDiagram_iff_isCartesianTransformation ht
    (ha.precomp _)).2 ha
  have hE : IsColimitDiagram (c ≫ j) := by
    apply isColimitDiagram_of_comp_ι (SmallColimitDescent.detectsCartesianOnLegs_of_universal
      (hX.hasSmallUniversalColimits_anyUniverse K) (fun d ↦ hX.admitsSmallColimits d))
    change IsColimitDiagram (c ≫ j ≫ E.ι)
    rw [hj]
    exact (SmallColimitDescent.isColimitDiagram_arrow_iff
      (fun d ↦ hX.admitsSmallColimits d) _).2 ⟨hs, ht⟩
  -- Every vertex of the filler already occurs on the boundary or in the base.
  apply (isColimitDiagram_iff_boundaryExtension c).2
  intro m f hf
  obtain ⟨g, hg⟩ := (isColimitDiagram_iff_boundaryExtension _).1 hE m (f ≫ j) (by
    rw [← Category.assoc, hf])
  let b := simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.boundary.{u + 1} (m + 1)).ι)
  have hb : Function.Surjective (b.app (op ⦋0⦌)) := by
    intro v
    rcases simplicialJoin_vertex_mem_range K Δ[m + 1] v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨(simplicialJoinInl K _).app _ x, ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialJoinInl_naturality (𝟙 K) ∂Δ[m + 1].ι) _) x⟩
    · let z : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌ :=
        ⟨y, by rw [SSet.boundary_obj_eq_univ 0 (m + 1) (Nat.succ_pos m)]; trivial⟩
      exact ⟨(simplicialJoinInr K _).app _ z, ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialJoinInr_naturality (𝟙 K) ∂Δ[m + 1].ι) _) z⟩
  have hF : Subcomplex.range (g ≫ E.ι) ≤ F := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨w, rfl⟩ := hb v
    apply (mem_fullSubcategory_obj_zero
      (fun x ↦ arrowVertexEquiv X (HomotopyCategory.objEquiv x) ∈ relativeNGerbeArrows X n)
      ((g ≫ E.ι).app _ (b.app _ w))).1
    change ((b ≫ g) ≫ E.ι).app _ w ∈ F.obj _
    change b ≫ g = f ≫ j at hg
    rw [hg, Category.assoc, hj]
    exact ((f.app _ w).val).property
  let l := Subcomplex.lift _ hF
  have hl : l ≫ F.ι = g ≫ E.ι := Subcomplex.lift_ι _ _
  have hl' : Subcomplex.range l ≤ unbandedGerbes X n := by
    apply (range_le_cartesianEdgeSubcomplex_iff _).2
    intro e
    apply (isCartesianEdge_relativeNGerbeFullTarget_iff hX n _).2
    rw [Category.assoc, hl]
    exact (isCartesianTransformation_iff_cartesianEdges _).2 (edgesCartesian_comp_ι g) e
  refine ⟨Subcomplex.lift _ hl', ?_⟩
  apply (cancel_mono (unbandedGerbes X n).ι).1
  rw [Category.assoc, Subcomplex.lift_ι]
  apply (cancel_mono F.ι).1
  rw [Category.assoc, hl, ← Category.assoc, hg,
    Category.assoc, hj]
  rfl

/-- Any lift of a simplicial resolution to unbanded gerbes is a simplicial resolution.
In particular this applies to the Čech resolution of an effective epimorphism. -/
theorem isSimplicialResolution_unbandedGerbes
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    (W : AugmentedSimplicialObjectIn (unbandedGerbes X n).toSSet)
    (hW : IsSimplicialResolution (W ≫ unbandedGerbesTarget X n)) :
    IsSimplicialResolution W := by
  let := small_simplexCategoryNerve_op.{u, u + 1}
  refine gerbeColimit (K := (simplexCategoryNerve.{u + 1}).op) hX
    (augmentedSimplicialObjectConeEquiv _ W) ?_
  unfold IsSimplicialResolution at hW
  rw [augmentedSimplicialObjectConeEquiv_apply, Category.assoc]
  rwa [augmentedSimplicialObjectConeEquiv_apply] at hW

end HigherToposTheory.RelativeBandFunctor
