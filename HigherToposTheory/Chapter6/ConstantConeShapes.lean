module

public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter5.SpaceTensors
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.WeakContractibility
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# Change of shape for limits of constant diagrams

The limit of the constant diagram at `x` of shape `S` is the cotensor `x ^ S`, and a morphism from
the constant cone at `x` (`IsConstantConeMorphism`) gives the constant map `x → x ^ S`. We show that
the constant map depends on `S` only up to weak homotopy equivalence, and that the join of `∂Δ[n+1]`
with two points is weakly equivalent to `∂Δ[n+2]`.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C S S' : SSet.{u}}

/-- Restriction of a limit cone on a constant diagram along a weak homotopy equivalence of shapes
is a limit cone. -/
theorem IsLimitDiagram.precomp_of_weakEquivalence [C.Quasicategory] {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (g : S' ⟶ S)
    (hg : simplicialGeometricWeakEquivalences g) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ q) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hd : colimitConeDiagram (oppositeLimitConeDiagram q) =
      SSet.const (SSet.opObjEquiv.symm x) := by
    change simplicialRightConeDiagram.app S.op ≫ (simplicialLeftConeOpIso S).inv ≫
      opFunctor.map q = _
    rw [simplicialLeftConeOpIso_inv_diagram_assoc]
    exact (opFunctor.map_comp _ _).symm.trans (congrArg (fun f ↦ opFunctor.map f) hq)
  let t : SpaceTensor C.op (SSet.opObjEquiv.symm x) S.op :=
    ⟨oppositeLimitConeDiagram q, hd, (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim⟩
  have h := (t.restrictOfWeakEquivalence (opFunctor.map g)
    ((simplicialGeometricWeakEquivalences_opFunctor_map_iff g).2 hg)).isColimit
  refine (isLimitDiagram_iff_isColimitDiagram_opposite _).2 ?_
  exact (SemiSimplexCoskeletal.oppositeLimitConeDiagram_restrict g q).symm ▸ h

/-! ### Morphisms from a constant cone -/

/-- The diagram of a cone which receives a morphism from the constant cone at `x` is constant. -/
theorem IsConstantConeMorphism.inr_comp {x : C _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ) :
    simplicialJoinInr (Δ[1] : SSet.{u}) S ≫ κ = SSet.const x := by
  rw [← Category.id_comp (simplicialJoinInr (Δ[1] : SSet.{u}) S),
    ← simplicialJoinInr_naturality (stdSimplex.δ (1 : Fin 2)) (𝟙 S), Category.assoc, h.source,
    SSet.comp_const]

/-- The diagram of a cone which receives a morphism from the constant cone at `x` is constant. -/
theorem IsConstantConeMorphism.inr_comp_target {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) :
    simplicialJoinInr (Δ[0] : SSet.{u}) S ≫ q = SSet.const x := by
  rw [← h.target, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, h.inr_comp]

/-- Restriction of a morphism from the constant cone along a map of shapes. -/
theorem IsConstantConeMorphism.precomp {x : C _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ) (g : S' ⟶ S) :
    IsConstantConeMorphism x (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ q)
      (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ g) ≫ κ) := by
  have hc (i : Fin 2) : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 S') ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ g) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 S) := by
    simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  constructor
  · rw [← Category.assoc, hc, Category.assoc, h.source, SSet.comp_const]
  · rw [← Category.assoc, hc, Category.assoc, h.target]

/-- Restriction along a map of shapes does not change the edge between the cone points. -/
theorem IsConstantConeMorphism.precomp_apexEdge_edge {x : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (g : S' ⟶ S) :
    (h.precomp g).apexEdge.edge = h.apexEdge.edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [IsConstantConeMorphism.yonedaEquiv_symm_apexEdge_edge,
    IsConstantConeMorphism.yonedaEquiv_symm_apexEdge_edge, ← Category.assoc,
    simplicialJoinInl_naturality, Category.id_comp]

/-- A morphism from a constant cone as an edge of the slice. -/
private theorem exists_sliceEdge {x : C _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ) :
    ∃ e : Edge ((simplicialOvercategoryVertexEquiv (SSet.const x : S ⟶ C)).symm
        ⟨SSet.const x, SSet.comp_const _ _⟩)
      ((simplicialOvercategoryVertexEquiv (SSet.const x : S ⟶ C)).symm ⟨q, h.inr_comp_target⟩),
      SSet.yonedaEquiv.symm e.edge ≫ simplicialOvercategoryProjection _ =
        SSet.yonedaEquiv.symm h.apexEdge.edge := by
  let p : S ⟶ C := SSet.const x
  let e := (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨κ, h.inr_comp⟩
  have he : (simplicialOvercategoryHomEquiv p Δ[1] e).val = κ := by rw [Equiv.apply_symm_apply]
  have hface (i : Fin 2) (r : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
      (hr : simplicialJoinInr _ _ ≫ r = p)
      (hi : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 S) ≫ κ = r) :
      (simplicialOvercategory p).δ i (SSet.yonedaEquiv e) =
        (simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩ := by
    apply (simplicialOvercategoryVertexEquiv p).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val,
      ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      simplicialOvercategoryHomEquiv_naturality, he, hi]
  refine ⟨Edge.mk (SSet.yonedaEquiv e) (hface 1 _ _ h.source) (hface 0 _ _ h.target), ?_⟩
  rw [h.yonedaEquiv_symm_apexEdge_edge]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv e) ≫ _ = _
  rw [Equiv.symm_apply_apply, simplicialOvercategoryProjection_homEquiv, he]

private theorem isFinal_coneVertex_of_eq [C.Quasicategory] {p : S ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = p) :
    LeanFormalizations.Quasicategories.IsFinal (simplicialOvercategory p)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) := by
  subst hq
  exact hlim

/-- **Uniqueness of constant maps.** Let `q` and `q'` be limit cones on the constant diagram at `x`
of shape `S`. The edges between the cone points given by morphisms from the constant cone at `x` to
`q` and to `q'` are equivalent. -/
theorem IsConstantConeMorphism.areHomotopic_apexEdge [C.Quasicategory] {x : C _⦋0⦌}
    {q q' : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ κ' : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ)
    (h' : IsConstantConeMorphism x q' κ') (hlim : IsLimitDiagram q) (hlim' : IsLimitDiagram q') :
    AreHomotopic (SSet.yonedaEquiv.symm h.apexEdge.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm h'.apexEdge.edge) := by
  let p : S ⟶ C := SSet.const x
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  obtain ⟨e, he⟩ := exists_sliceEdge h
  obtain ⟨e', he'⟩ := exists_sliceEdge h'
  have hw := isFinal_coneVertex_of_eq hlim h.inr_comp_target
  have hw' := isFinal_coneVertex_of_eq hlim' h'.inr_comp_target
  obtain ⟨ht⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hw)).isTerminal_homotopyCategory
  obtain ⟨ht'⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hw')).isTerminal_homotopyCategory
  rw [← he, ← he']
  exact (areHomotopic_of_commSq (Iso.refl _) (ht.uniqueUpToIso ht')
    (ht'.hom_ext _ _)).comp_right _

/-! ### Two points and spheres -/

/-- The simplicial set with two vertices and no nondegenerate edges. -/
abbrev twoPoints : SSet.{u} := (Δ[0] : SSet.{u}) ⨿ Δ[0]

/-- The two points are the boundary of the interval. -/
def twoPointsBoundaryIso : (twoPoints : SSet.{u}) ≅ (∂Δ[1] : SSet.{u}) :=
  (coprodIsCoprod _ _).coconePointUniqueUpToIso
    (isCoproductOfIsInitialIsPushout _ _ _ _ SSet.Subcomplex.isInitialBot
      isPushout_boundaryOne.isColimit)

section Spheres

open LeanFormalizations.Quasicategories (toKanHomotopyCategory suffixPointJoinBoundaryToBoundary
  suffixPointJoinBaseToBoundary suffixPointJoinBoundary_isPushout)

/-- The cone on a sphere collapses to the simplex which it bounds. -/
private def collapseCone (n : ℕ) :
    simplicialJoin (∂Δ[n + 1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] :=
  simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
    (simplicialJoinStdIso (n + 1) 0).hom ≫ stdSimplex.σ (Fin.last (n + 1))

private theorem inl_collapseCone (n : ℕ) :
    simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ collapseCone n = (SSet.boundary (n + 1)).ι := by
  have h : simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso (n + 1) 0).hom =
      stdSimplex.δ (Fin.last (n + 2)) :=
    LeanFormalizations.Quasicategories.suffixPointJoinStdIso_base (n + 1)
  rw [collapseCone, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), h, ← Fin.succ_last]
  exact (congrArg ((SSet.boundary (n + 1)).ι ≫ ·) stdSimplex.δ_comp_σ_succ).trans
    (Category.comp_id _)

private theorem isWeaklyContractible_cone (K : SSet.{u}) :
    IsWeaklyContractible (simplicialJoin K (Δ[0] : SSet.{u})) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _
        (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K)))).1
          (isWeaklyContractible_stdSimplex ⦋0⦌)

private theorem weakEquivalence_collapseCone (n : ℕ) :
    IsIso (toKanHomotopyCategory.map (collapseCone.{u} n)) := by
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences (collapseCone n)
    (simplicialGeometricWeakEquivalences_of_isWeaklyContractible (collapseCone n)
      (isWeaklyContractible_cone (∂Δ[n + 1] : SSet.{u}))
      (isWeaklyContractible_stdSimplex.{u} ⦋n + 1⦌))

private theorem sphere_square (n : ℕ) :
    simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ suffixPointJoinBoundaryToBoundary n =
      simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ collapseCone n ≫
        suffixPointJoinBaseToBoundary n := by
  rw [← Category.assoc (simplicialJoinInl _ _) (collapseCone n), inl_collapseCone]
  exact (suffixPointJoinBoundary_isPushout n).w

/-- The join of a sphere with two points maps to the next sphere. -/
def joinTwoPointsToSphere (n : ℕ) :
    simplicialJoin (∂Δ[n + 1] : SSet.{u}) twoPoints ⟶ (∂Δ[n + 2] : SSet.{u}) :=
  (isPushout_simplicialJoin_coprod (∂Δ[n + 1] : SSet.{u}) Δ[0] Δ[0]).desc
    (suffixPointJoinBoundaryToBoundary n) (collapseCone n ≫ suffixPointJoinBaseToBoundary n)
    (sphere_square n)

/-- The join of a sphere with two points is weakly equivalent to the next sphere. -/
theorem weakEquivalence_joinTwoPointsToSphere (n : ℕ) :
    simplicialGeometricWeakEquivalences (joinTwoPointsToSphere.{u} n) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have h := isPushout_simplicialJoin_coprod (∂Δ[n + 1] : SSet.{u}) Δ[0] Δ[0]
  have hc := weakEquivalence_collapseCone.{u} n
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinInl (∂Δ[n + 1] : SSet.{u})
      (Δ[0] : SSet.{u})) := LeanFormalizations.Quasicategories.mono_inl _ _
  have : Mono (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) (Δ[0] : SSet.{u})) := this
  have hid (X : SSet.{u}) : IsIso (toKanHomotopyCategory.map (𝟙 X)) := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  refine LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_isPushout h
    (suffixPointJoinBoundary_isPushout n) (𝟙 _) (𝟙 _) (collapseCone n) _ ?_ ?_ ?_ ?_
    (hid _) (hid _) hc
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (inl_collapseCone n).trans (Category.id_comp _).symm
  · exact (h.inl_desc _ _ _).trans (Category.id_comp _).symm
  · exact h.inr_desc _ _ _

end Spheres

end

end HigherToposTheory
