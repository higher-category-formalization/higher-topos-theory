module

import HigherToposTheory.Chapter6.CartesianSectionRelativeColimits
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import all Examples.CartesianClassifierLimitSections

/-! The identity of a right cone `K ⋆ Δ⁰` over a quasicategory `K` is a section of the identity
fibration, and every diagram is a relative colimit over a trivial Kan fibration. The unwinding
step of HTT Lemma 6.3.3.6 (`isPRelativeColimitDiagram_coneSection_iff`) therefore shows that
`Map_{K▷}(∞, ∞) ⟶ Map_{Fun(K, K▷)}(ι, δ ∞)` is a homotopy equivalence, where `ι : K ⟶ K▷` is the
cone inclusion. The identity cone is not a colimit diagram in general (for `K = Δ⁰` the colimit
of the vertex `0` of `Δ¹` is `0`, not the cone point `1`), so this uses the computation of the
base fibers of `(K▷)_{id/}`: trivial over the cone point and empty over the vertices of `K`. -/

open CategoryTheory Limits MorphismProperty Opposite
open HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

example {K : SSet.{u}} [K.Quasicategory] :
    letI : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    letI := quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (colimitMappingSpaceComposition (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})))
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})))) := by
  let : SSet.InnerFibration (𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))) :=
    ⟨SSet.innerFibrations.id_mem _⟩
  have h : IsPRelativeColimitDiagram (𝟙 (simplicialJoin K (Δ[0] : SSet.{u})))
      (𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))) := by
    apply isRelativeColimitDiagram_of_trivialKanFibrations
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact MorphismProperty.of_isIso _ _
  exact (@isPRelativeColimitDiagram_coneSection_iff K _ _
    (@quasicategory_simplicialJoin K _ _ (quasicategory_stdSimplex 0)) (𝟙 _) _ (𝟙 _)
    (Category.id_comp _)).1 h _ rfl

/-! ### HTT Lemma 6.3.3.6 for the classifier pullback

The classifier pullback of a diagram `p̄ : K ⋆ Δ⁰ ⟶ Cat∞ᵒᵖ` carries the natural marking of its
projection, so it is classified by `p̄` in the sense used by
`isPRelativeColimitDiagram_of_isCartesianSection`.
-/

namespace HigherToposTheory.Examples.CartesianSectionRelativeColimits

/-- A marked fibration over `S` with the right lifting property against marked anodyne maps is
isomorphic to the natural marking of its underlying map, which is a Cartesian fibration. -/
theorem exists_iso_naturalHom {S : SSet.{u}} (Y : MarkedSSetOver S)
    (hY : MarkedSSet.markedAnodyne.rlp Y.hom) :
    ∃ hp : IsCartesianFibration Y.hom.hom,
      ∃ f : (Over.mk (MarkedSSet.naturalHom Y.hom.hom hp) : MarkedSSetOver S) ⟶ Y, IsIso f := by
  obtain ⟨hp, hm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Y.left Y.hom.hom).1 hY
  let f : (Over.mk (MarkedSSet.naturalHom Y.hom.hom hp) : MarkedSSetOver S) ⟶ Y :=
    Over.homMk ⟨𝟙 Y.left.obj, fun {e} he ↦ (hm (e ≫ 𝟙 Y.left.obj)).2
      ((Category.comp_id (e : (Δ[1] : SSet.{u}) ⟶ Y.left.obj)).symm ▸ he)⟩
      (MarkedSSet.hom_ext (Category.id_comp _))
  let g : Y ⟶ (Over.mk (MarkedSSet.naturalHom Y.hom.hom hp) : MarkedSSetOver S) :=
    Over.homMk ⟨𝟙 Y.left.obj, fun {e} he ↦ show IsCartesianEdge Y.hom.hom (e ≫ 𝟙 Y.left.obj) from
      (Category.comp_id e).symm ▸ (hm e).1 he⟩
      (MarkedSSet.hom_ext (Category.id_comp _))
  refine ⟨hp, f, ⟨g, ?_, ?_⟩⟩ <;>
    exact Over.OverMorphism.ext (MarkedSSet.hom_ext (Category.id_comp _))

/-- **HTT Lemma 6.3.3.6 for the classifier pullback of a colimit cone.** Every Cartesian section
of the projection of `cartesianClassifierPullback p̄` is a relative colimit diagram. -/
theorem isRelativeColimitDiagram_cartesianClassifierPullback {K : SSet.{u + 1}} [K.Quasicategory]
    (pbar : simplicialRightCone K ⟶ catInfinity.{u}.op) (hpbar : IsColimitDiagram pbar)
    (s : simplicialRightCone K ⟶ (cartesianClassifierPullback pbar).left.obj)
    (hs : s ≫ (cartesianClassifierPullback pbar).hom.hom = 𝟙 _)
    (hcart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K,
      IsCartesianEdge (cartesianClassifierPullback pbar).hom.hom (e ≫ s)) :
    IsRelativeColimitDiagram (cartesianClassifierPullback pbar).hom.hom s := by
  obtain ⟨hp, f, hf⟩ := exists_iso_naturalHom _ (cartesianClassifierPullback_rlp pbar)
  exact isPRelativeColimitDiagram_of_isCartesianSection pbar hpbar _ hp
    (cartesianFibrationClassifiedBy_of_isCartesianEquivalence f
      (MarkedSSet.isCartesianEquivalence_of_isIso f)) s hs hcart

/-- Every vertex over the cone point is reached by a Cartesian section. -/
theorem exists_cartesianSection {K X : SSet.{u}} (p : X ⟶ simplicialRightCone K)
    (hp : IsCartesianFibration p) (x : X _⦋0⦌)
    (hx : p.app (op ⦋0⦌) x = simplicialRightConeVertex K) :
    ∃ s : simplicialRightCone K ⟶ X, s ≫ p = 𝟙 _ ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K, IsCartesianEdge p (e ≫ s) := by
  obtain ⟨g, -⟩ := exists_cartesianConeSection_value p hp x hx
  let G := (MarkedSSet.flatMapOverVertexEquiv _ _).symm (SSet.yonedaEquiv.symm g)
  exact ⟨G.left.hom, CartesianSectionComparison.sec_p p hp G,
    fun e ↦ G.left.map_mem (e := e) trivial⟩

open CartesianClassifierLimitSections in
-- HTT Lemma 6.3.3.6 for the non-constant colimit cone `collapseCone` over `Δ[1]▷` (the point,
-- then the interval): every vertex of the classified fibration over the cone point gives a
-- Cartesian section, and that section is a relative colimit diagram.
example (x : (cartesianClassifierPullback collapseCone).left.obj _⦋0⦌)
    (hx : (cartesianClassifierPullback collapseCone).hom.hom.app (op ⦋0⦌) x =
      simplicialRightConeVertex _) :
    ∃ s, s ≫ (cartesianClassifierPullback collapseCone).hom.hom = 𝟙 _ ∧
      IsRelativeColimitDiagram (cartesianClassifierPullback collapseCone).hom.hom s := by
  obtain ⟨hp, -, -⟩ := exists_iso_naturalHom _ (cartesianClassifierPullback_rlp collapseCone)
  obtain ⟨s, hs, hcart⟩ := exists_cartesianSection _ hp x hx
  exact ⟨s, hs, isRelativeColimitDiagram_cartesianClassifierPullback (K := (Δ[1] : SSet.{1}))
    collapseCone isColimitDiagram_collapseCone s hs hcart⟩

end HigherToposTheory.Examples.CartesianSectionRelativeColimits
