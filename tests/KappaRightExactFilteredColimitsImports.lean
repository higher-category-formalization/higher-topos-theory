module

import HigherToposTheory.Chapter5.KappaRightExactFilteredColimits

/-! Narrow-import regression test for
`HigherToposTheory.Chapter5.KappaRightExactFilteredColimits`
(HTT Proposition 5.5.7.11, Hub `#3990` / `#3945`). -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.KappaRightExactFilteredColimits
open scoped Simplicial HigherToposTheory.KappaRightExactFilteredColimits

universe u v w

/-- Multi-step narrow-import check 1: installing `hasColimitsOfShape_kappaRightExactCat` and
`preservesColimitsOfShape_kappaRightExactForget` for a small `κ`-filtered diagram
`P : J ⥤ KappaRightExactCat.{u} κ`, transporting `colimit.isColimit P` along
`kappaRightExactForget κ` via `isColimitOfPreserves`, and applying
`mem_functorsPreservingColimits_from_colimit_iff` characterizes membership of `f : (colimit P).obj ⟶ D`
in `functorsPreservingColimits` by its restrictions along the colimit legs `(colimit.ι P i).hom`. -/
example {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (P : J ⥤ KappaRightExactCat.{u} κ) {D : SSet.{u}} [D.Quasicategory] :
    letI : HasColimitsOfShape J (KappaRightExactCat.{u} κ) :=
      hasColimitsOfShape_kappaRightExactCat J κ
    ∀ f : (colimit P).obj ⟶ D,
      functionSpaceVertexEquiv (colimit P).obj D f ∈
          (functorsPreservingColimits (kappaSmallShapes κ) (colimit P).obj D).obj (op ⦋0⦌) ↔
        ∀ i : J,
          functionSpaceVertexEquiv (P.obj i).obj D ((colimit.ι P i).hom ≫ f) ∈
            (functorsPreservingColimits (kappaSmallShapes κ) (P.obj i).obj D).obj (op ⦋0⦌) := by
  let : HasColimitsOfShape J (KappaRightExactCat.{u} κ) :=
    hasColimitsOfShape_kappaRightExactCat J κ
  let : PreservesColimitsOfShape J (kappaRightExactForget.{u} κ) :=
    preservesColimitsOfShape_kappaRightExactForget J κ
  intro f
  have hc : IsColimit ((kappaRightExactForget κ).mapCocone (colimit.cocone P)) :=
    isColimitOfPreserves (kappaRightExactForget κ) (colimit.isColimit P)
  exact mem_functorsPreservingColimits_from_colimit_iff
    (fun j ↦ (P.obj j).quasicategory) (fun j ↦ (P.obj j).admits)
    (fun _ _ u ↦ (P.map u).preserves) hc f

/-- Multi-step narrow-import check 2: given a `κ`-filtered diagram `F : J ⥤ SSet.{u}` of
quasicategories with `κ`-small colimits and a categorical equivalence `e : c.pt ⟶ C'`,
chaining `preservesKappaSmallColimits_from_categoricalEquivalence_iff` with
`PreservesColimitsIndexedBy.comp` shows that `f ≫ g` preserves `κ`-small colimits whenever
every leg composite `(c.ι.app i ≫ e) ≫ f` and `g` preserve `κ`-small colimits, and each
transported leg `c.ι.app i ≫ e` itself preserves `κ`-small colimits. -/
example {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}}
    (hQ : ∀ j : J, (F.obj j).Quasicategory)
    (hAdmit : ∀ j : J, AdmitsColimitsIndexedBy (kappaSmallShapes κ) (F.obj j))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), PreservesColimitsIndexedBy (kappaSmallShapes κ) (F.map u))
    {c : Cocone F} (hc : IsColimit c) {C' D E : SSet.{u}}
    [C'.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {e : c.pt ⟶ C'} (he : categoricalEquivalences e) (f : C' ⟶ D) (g : D ⟶ E)
    (hLegs : ∀ i : J, PreservesColimitsIndexedBy (kappaSmallShapes κ) ((c.ι.app i ≫ e) ≫ f))
    (hg : PreservesColimitsIndexedBy (kappaSmallShapes κ) g) :
    PreservesColimitsIndexedBy (kappaSmallShapes κ) (f ≫ g) ∧
      ∀ i : J, PreservesColimitsIndexedBy (kappaSmallShapes κ) (c.ι.app i ≫ e) := by
  have hf : PreservesColimitsIndexedBy (kappaSmallShapes κ) f :=
    (preservesKappaSmallColimits_from_categoricalEquivalence_iff hQ hAdmit hF hc he f).2 hLegs
  exact ⟨hf.comp hg, fun i ↦
    preservesKappaSmallColimits_cocone_app_comp_categoricalEquivalence hQ hF hc he i⟩

example : List Lean.Name := [
  ``HigherToposTheory.KappaRightExactFilteredColimits.kappaSmallShapes,
  ``HigherToposTheory.KappaRightExactFilteredColimits.isCardinalPresentable_of_isKappaSmall_join,
  ``HigherToposTheory.KappaRightExactFilteredColimits.quasicategory_of_isColimit_filtered,
  ``HigherToposTheory.KappaRightExactFilteredColimits.quasicategory_of_isColimit_cardinalFiltered,
  ``HigherToposTheory.KappaRightExactFilteredColimits.preservesKappaSmallColimits_cocone_app,
  ``HigherToposTheory.KappaRightExactFilteredColimits.admitsKappaSmallColimits_of_isColimit,
  ``HigherToposTheory.KappaRightExactFilteredColimits.preservesKappaSmallColimits_from_colimit_iff,
  ``HigherToposTheory.KappaRightExactFilteredColimits.mem_functorsPreservingColimits_from_colimit_iff,
  ``HigherToposTheory.KappaRightExactFilteredColimits.admitsKappaSmallColimits_of_categoricalEquivalence,
  ``HigherToposTheory.KappaRightExactFilteredColimits.preservesKappaSmallColimits_cocone_app_comp_categoricalEquivalence,
  ``HigherToposTheory.KappaRightExactFilteredColimits.preservesKappaSmallColimits_from_categoricalEquivalence_iff,
  ``HigherToposTheory.KappaRightExactFilteredColimits.KappaRightExactCat,
  ``HigherToposTheory.KappaRightExactFilteredColimits.KappaRightExactHom,
  ``HigherToposTheory.KappaRightExactFilteredColimits.kappaRightExactForget,
  ``HigherToposTheory.KappaRightExactFilteredColimits.kappaRightExactColimitCocone,
  ``HigherToposTheory.KappaRightExactFilteredColimits.isColimit_kappaRightExactColimitCocone,
  ``HigherToposTheory.KappaRightExactFilteredColimits.hasColimitsOfShape_kappaRightExactCat,
  ``HigherToposTheory.KappaRightExactFilteredColimits.preservesColimitsOfShape_kappaRightExactForget]
