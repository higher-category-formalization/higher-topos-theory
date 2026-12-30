module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalRepresentativeMate
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalRepresentativeIdentification
import all HigherToposTheory.Chapter6.SpacesDescent.SliceTriangleComposition
import all HigherToposTheory.Chapter6.SpacesDescent.EquivalenceEdgeReindexing
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanRepresentative
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Universal colimits in spaces

[HTT Lemma 6.1.3.14(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=568).
The proof from [Hub #3282](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3282#issuecomment-7902992897)
identifies slice reindexing along an arbitrary edge with pullback along a
Kan-fibration representative, using comparisons with both original slices.
-/

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

open BifibrantSliceNerve KanAmbientComparison OriginalReindexingContract

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "S" => spaces.{u}

local instance (priority := 2000) spacesUniversalColimitsSelfEnrichment : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance spacesUniversalColimitsKanModel : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

local notation:max "Sl[" e "," i "]" => simplicialOvercategory (edgeEndpointPoint e i)

private def transportComparison {e e' : (Δ[1] : W) ⟶ S}
    {g : Sl[e, 1] ⟶ Sl[e, 0]} {g' : Sl[e', 1] ⟶ Sl[e', 0]} (q : Comparison e' g')
    (a : Sl[e', 0] ⟶ Sl[e, 0]) (b : Sl[e, 1] ⟶ Sl[e', 1]) [IsIso b]
    (ha : categoricalEquivalences a) (h : AreHomotopic g (b ≫ g' ≫ a)) : Comparison e g := by
  have h' := (h.comp_left (q.target ≫ inv b)).symm
  simp only [Category.assoc, IsIso.inv_hom_id_assoc] at h'
  refine ⟨q.X, q.Y, q.f, q.fibration, q.source ≫ a, q.target ≫ inv b,
    categoricalEquivalences.comp_mem _ _ q.sourceEquivalence ha,
    categoricalEquivalences.comp_mem _ _ q.targetEquivalence (categoricalEquivalences.of_isIso _), ?_⟩
  exact (by simpa only [Category.assoc] using q.compatibility.comp_right a :
    AreHomotopic (_ ≫ q.source ≫ a) (q.target ≫ g' ≫ a)).trans h'

set_option maxHeartbeats 1200000 in
/-- Reindexing along the supplied original edge, compared through the
coherent factorization triangle with the actual Kan-slice pullback. -/
theorem originalKanReindexing (e : (Δ[1] : W) ⟶ S)
    (g : Sl[e, 1] ⟶ Sl[e, 0]) (hg : (slicePullbackCorrespondence e).IsAssociatedRight g) :
    Nonempty (Comparison e g) := by
  obtain ⟨R⟩ := exists_originalKanRepresentative e
  obtain ⟨X, Y, hX, hY, f, hf, hRep⟩ := R.identify_fibration
  let : Fibration f := hf
  let σ : (Δ[2] : W) ⟶ S := SSet.yonedaEquiv.symm R.triangle.simplex
  let e₀ := stdSimplex.δ (0 : Fin 3) ≫ σ
  let e₁ := stdSimplex.δ (1 : Fin 3) ≫ σ
  let e₂ := stdSimplex.δ (2 : Fin 3) ≫ σ
  have hFace₀ : e₀ = kanOriginalEdge hX hY f := by
    rw [show e₀ = stdSimplex.δ (0 : Fin 3) ≫ σ from rfl,
      stdSimplex.δ_comp_yonedaEquiv_symm, R.triangle.d₀, hRep]
  have hFace₁ : e₁ = e := by
    rw [show e₁ = stdSimplex.δ (1 : Fin 3) ≫ σ from rfl,
      stdSimplex.δ_comp_yonedaEquiv_symm, R.triangle.d₁, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (congrArg (· ≫ ambientNerveIso.hom) (Equiv.symm_apply_apply SSet.yonedaEquiv
      (coherentNerveEdgeOfPoint (eHomEquiv W (R.inclusion ≫ R.fibration))).val)).trans R.original
  have hFace₂ : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv e₂))) := by
    let j := (ordinaryPointEdge R.inclusion).map ambientNerveIso.hom
    have hj : j.edge = (SSet.Edge.mk' (SSet.yonedaEquiv e₂)).edge := by
      rw [SSet.Edge.mk'_edge, show e₂ = stdSimplex.δ (2 : Fin 3) ≫ σ from rfl,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, R.triangle.d₂]
    exact isIso_homMk_of_edge_eq j _ hj R.sourceEquivalence
  obtain ⟨g₂, hg₂, hg₂Eq⟩ := exists_sliceReindexing_of_equivalenceEdge e₂ hFace₂
  obtain ⟨g₀, hg₀⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration e₀
  have hKan {e' : (Δ[1] : W) ⟶ S} (h' : e' = kanOriginalEdge hX hY f) (g' : Sl[e', 1] ⟶ Sl[e', 0])
      (hg' : (slicePullbackCorrespondence e').IsAssociatedRight g') : Nonempty (Comparison e' g') := by
    subst e'
    exact kanOriginalRepresentativeMate hX hY f g' hg'
  let θ (i : Fin 3) (j : Fin 2) := triangleFacePoint σ i j
  have ht : edgeEndpointPoint e 1 = edgeEndpointPoint e₀ 1 :=
    ((congrArg (edgeEndpointPoint · 1) hFace₁.symm).trans (θ 1 1)).trans (θ 0 1).symm
  have hm : edgeEndpointPoint e₀ 0 = edgeEndpointPoint e₂ 1 := (θ 0 0).trans (θ 2 1).symm
  have hs : edgeEndpointPoint e₂ 0 = edgeEndpointPoint e 0 :=
    ((θ 2 0).trans (θ 1 0).symm).trans (congrArg (edgeEndpointPoint · 0) hFace₁)
  have hh {e' : (Δ[1] : W) ⟶ S} (h' : e₁ = e') (g' : Sl[e', 1] ⟶ Sl[e', 0])
      (hg' : (slicePullbackCorrespondence e').IsAssociatedRight g')
      (ht' : edgeEndpointPoint e' 1 = edgeEndpointPoint e₀ 1)
      (hs' : edgeEndpointPoint e₂ 0 = edgeEndpointPoint e' 0) :
      AreHomotopic g' (eqToHom (congrArg simplicialOvercategory ht') ≫
        g₀ ≫ eqToHom (congrArg simplicialOvercategory hm) ≫ g₂ ≫ eqToHom (congrArg simplicialOvercategory hs')) := by
    subst e'
    exact sliceReindexing_comp_triangle σ spaces_arrowTarget_isCartesianFibration g₂ g₀ g' hg₂ hg₀ hg' ht' hm hs'
  obtain ⟨q⟩ := hKan hFace₀ g₀ hg₀
  refine ⟨transportComparison q (eqToHom (congrArg simplicialOvercategory hm) ≫ g₂ ≫
    eqToHom (congrArg simplicialOvercategory hs)) (eqToHom (congrArg simplicialOvercategory ht)) ?_
      (hh hFace₁ g hg ht hs)⟩
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hg₂Eq (categoricalEquivalences.of_isIso _))

/-- HTT 6.1.3.14(1) for the original spaces and Book smallness bound. -/
public theorem spaces_hasSmallUniversalColimits_original :
    HasSmallUniversalColimits.{u + 1, u} spaces.{u} :=
  OriginalReindexingContract.smallUniversality originalKanReindexing

end
end HigherToposTheory
