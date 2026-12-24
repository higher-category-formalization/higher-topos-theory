module

public import HigherToposTheory.Chapter5.AccessibleFunctorFiberTransport
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Presentations from the original functor comma

The categorical model of the index can change without replacing the original
generator map, evaluations, or colimit cone of HTT Proposition 5.4.4.3.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v w shape

namespace HigherToposTheory.FunctorAccessibility

open HigherToposTheory.PointwiseKanExtension

private theorem uncurry_eval_vertex {K T C : SSet.{u}} (a : T ⟶ (ihom K).obj C)
    (x : K _⦋0⦌) (t : T _⦋0⦌) :
    (uncurry a).app (op ⦋0⦌) (x, t) = (evalAtVertex x C).app (op ⦋0⦌) (a.app (op ⦋0⦌) t) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalAtVertex x a) (op ⦋0⦌)) t
  change (evalAtVertex x C).app (op ⦋0⦌) (a.app (op ⦋0⦌) t) =
    (uncurry a).app (op ⦋0⦌) ((SSet.const (X := T) x).app (op ⦋0⦌) t, t) at h
  simpa [SSet.const_app, SimplexCategory.const_eq_id] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The range of postcomposition with a full subcategory inclusion is full
in the actual function space. -/
theorem range_ihom_map_fullSubcategory (K C : SSet.{u})
    (P : ObjectProperty C.HomotopyCategory) :
    Subcomplex.range ((ihom K).map (fullSubcategory C P).ι) =
      fullVertexImage ((ihom K).map (fullSubcategory C P).ι) := by
  let i := (fullSubcategory C P).ι
  let j := (ihom K).map i
  apply le_antisymm
  · exact range_le_fullSubcategory_of_vertices _ j (fun x ↦ ⟨x, rfl⟩)
  · intro d z hz
    let a := SSet.yonedaEquiv.symm z
    have hRange : Subcomplex.range (uncurry a) ≤ fullSubcategory C P := by
      apply range_le_fullSubcategory_of_vertices
      rintro ⟨x, t⟩
      obtain ⟨b, hb⟩ := (mem_fullSubcategory_obj _ _).1 hz (stdSimplex.objEquiv t)
      have ht : a.app (Opposite.op ⦋0⦌) t = j.app (Opposite.op ⦋0⦌) b := by
        rw [SSet.yonedaEquiv_symm_app]
        exact hb.symm
      rw [uncurry_eval_vertex, ht]
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app (evalAtVertex_postcomp x i)
        (Opposite.op ⦋0⦌)) b
      change (evalAtVertex x C).app (op ⦋0⦌) (j.app (op ⦋0⦌) b) =
        i.app (op ⦋0⦌) ((evalAtVertex x (fullSubcategory C P : SSet.{u})).app (op ⦋0⦌) b) at he
      rw [he]
      exact (mem_fullSubcategory_obj_zero P _).1
        ((evalAtVertex x (fullSubcategory C P : SSet.{u})).app (Opposite.op ⦋0⦌) b).property
    let l := Subcomplex.lift (uncurry a) hRange
    refine ⟨SSet.yonedaEquiv (curry l), ?_⟩
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]
    exact Equiv.apply_symm_apply _ _

/-- The original inclusion of a functor category of diagrams valued in
a full subcategory is fully faithful. -/
theorem isFullyFaithful_ihom_map_fullSubcategory (K C : SSet.{u}) [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) :
    SimplicialMap.IsFullyFaithful ((ihom K).map (fullSubcategory C P).ι) := by
  let j := (ihom K).map (fullSubcategory C P).ι
  let : Mono j := inferInstanceAs (Mono ((ihom K).map (fullSubcategory C P).ι))
  let e := Subcomplex.eqToIso (range_ihom_map_fullSubcategory K C P)
  have h : toFullVertexImage j = Subcomplex.toRange j ≫ e.hom := by
    apply (cancel_mono (fullVertexImage j).ι).1
    rw [toFullVertexImage_ι, Category.assoc]
    change j = Subcomplex.toRange j ≫
      Subcomplex.homOfLE (range_ihom_map_fullSubcategory K C P).le ≫ (fullVertexImage j).ι
    rw [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  let : IsIso (toFullVertexImage j) := h.symm ▸ inferInstanceAs (IsIso (Subcomplex.toRange j ≫ e.hom))
  exact (isCategoricalEquivalence_toFullVertexImage_iff j).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso _))

/-- A commuting square whose vertical maps are categorical equivalences induces
a categorical equivalence on the literal join commas. -/
theorem categoricalEquivalences_joinCommaMap
    {D C D' C' : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    [D'.Quasicategory] [C'.Quasicategory]
    (i : D ⟶ C) (i' : D' ⟶ C') (p : (Δ[0] : SSet.{u}) ⟶ C)
    (f : D ⟶ D') (g : C ⟶ C') (h : i ≫ g = f ≫ i')
    (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) :
    categoricalEquivalences (joinCommaMap i i' p f g h) := by
  let m := linkPostcomp (σ := p) (τ := p ≫ g) h rfl
  have he : joinCommaMap i i' p f g h = m := by
    rfl
  rw [he]
  exact categoricalEquivalences_linkPostcomp h rfl hf hg

/-- The cone obtained from a cofinal small model of the comma is an actual
filtered presentation through the original generator map and at the specified
original point. -/
theorem isFilteredPresentation_reindex_joinCommaCone {D C T : SSet.{u}} [C.Quasicategory] [T.Quasicategory]
    {τ : Cardinal.{v}} (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) (r : T ⟶ joinComma i p)
    (hr : categoricalEquivalences r) (hFilter : IsKappaFiltered (joinComma i p) τ)
    (hColim : IsColimitDiagram (joinCommaCone i p)) :
    let c := simplicialRightConeFunctor.map r ≫ joinCommaCone i p
    IsKappaFiltered T τ ∧ IsCofinal r ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app T ≫ c =
        (r ≫ pullback.snd (simplicialOvercategoryProjection p) i) ≫ i ∧
      simplicialRightConePoint.app T ≫ c = p := by
  let : (joinComma i p).Quasicategory := hFilter.1
  have hT := (isKappaFiltered_iff_of_categoricalEquivalence hr).2 hFilter
  have hCof := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r hr)
  refine ⟨hT, hCof, (hCof.isColimitDiagram_reindex_iff _).2 hColim, ?_, ?_⟩
  · rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, joinCommaCone_base,
      Category.assoc]
  · have ht : simplicialRightConePoint.app T ≫ simplicialRightConeFunctor.map r =
        simplicialRightConePoint.app (joinComma i p) := by
      have h := (simplicialRightConePoint.naturality r).symm
      change _ = 𝟙 (Δ[0] : SSet.{u}) ≫ simplicialRightConePoint.app (joinComma i p) at h
      simpa only [Category.id_comp] using h
    rw [← Category.assoc, ht]
    exact joinCommaCone_tip i p

/-- Changing the cardinal universe leaves the small colimit condition
unchanged. -/
theorem hasSmallKappaFilteredColimits_lift_iff (C : SSet.{u}) (τ : Cardinal.{v}) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, max v w, shape}
      C (Cardinal.lift.{w} τ) ↔
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C τ := by
  constructor
  · intro h T _ hT
    exact h ((isKappaFiltered_lift_iff T τ).2 hT)
  · intro h T _ hT
    exact h ((isKappaFiltered_lift_iff T τ).1 hT)

/-- Changing the cardinal universe leaves compactness for the same small shapes
unchanged. -/
theorem isSmallKappaCompact_lift_iff {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    (τ : Cardinal.{v}) :
    IsSmallKappaCompact.{u, max v w, shape} x (Cardinal.lift.{w} τ) ↔
      IsSmallKappaCompact.{u, v, shape} x τ := by
  constructor
  · intro h T _ hT
    exact h ((isKappaFiltered_lift_iff T τ).2 hT)
  · intro h T _ hT
    exact h ((isKappaFiltered_lift_iff T τ).1 hT)

/-- Relative small filtered colimits in the original functor category are
formed pointwise. -/
theorem hasSmallKappaFilteredColimits_functor {C : SSet.{u}} [C.Quasicategory]
    (K : SSet.{u}) {τ : Cardinal.{v}} (hC :
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} C τ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, v, shape} ((ihom K).obj C) τ := by
  intro L _ hL d
  exact exists_colimitDiagram_functorSimplicialSet d (fun x ↦
    hC hL (d ≫ evalAtVertex x C))

end HigherToposTheory.FunctorAccessibility
