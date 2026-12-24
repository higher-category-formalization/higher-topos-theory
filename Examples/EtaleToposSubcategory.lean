module

import all Examples.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter6.EtaleToposSubcategory
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# `RTop^ét` lies strictly between the equivalences and `RTop`

The ∞-category `RTop^ét` of HTT Remark 6.3.5.2 has the same objects as `RTop`. Two geometric
morphisms show that its morphisms differ both from the equivalences and from all morphisms of
`RTop`:

* the projection `𝒮_{/S} ⟶ 𝒮`, for the space `S` with two points, is a morphism of `RTop^ét` which
  is not an equivalence. Its inverse image `K ↦ (K × S ⟶ S)` is not essentially surjective, since
  the inclusion of a point in `S` is not of this form;
* the geometric morphism `Fun(Δ¹, 𝒮) ⟶ Fun(Δ⁰, 𝒮)` whose inverse image sends a space `K` to the
  identity `K ⟶ K` is a morphism of `RTop` which is not in `RTop^ét`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms Opposite SSet
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleToposSubcategory

noncomputable section

/-- The 1-simplex of `RTop` determined by a geometric morphism. -/
abbrev simplex {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv (geometricMorphismEdge p)

private theorem categoricalEquivalences_of_eqToHom {X X' Y Y' : SSet.{u + 1}} (hX : X' = X)
    (hY : Y = Y') {f : X ⟶ Y} (h : categoricalEquivalences (eqToHom hX ≫ f ≫ eqToHom hY)) :
    categoricalEquivalences f := by
  subst hX hY
  rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h

private theorem categoricalEquivalences_of_isIso {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (h : IsIso (homMk (Edge.mk' (simplex p)))) :
    categoricalEquivalences p.pushforward := by
  replace h := (isIso_homMk_rTop_iff _).1 h
  obtain ⟨h₁, h₀, hp⟩ := edgeFunctor_geometricMorphismEdge p
  have key (s : (largeCatInfinity.{u}) _⦋1⦌)
      (hs : s = SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.ι))
      (h : categoricalEquivalences (edgeFunctor s)) : categoricalEquivalences p.pushforward := by
    subst hs
    rw [hp] at h
    exact categoricalEquivalences_of_eqToHom _ _ h
  refine key _ ?_ h
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- An étale geometric morphism which is not an equivalence, as an edge of `RTop^ét`. -/
theorem exists_not_isIso_rTopEt :
    ∃ e : (rTopEt.{u} : SSet.{u + 2}) _⦋1⦌, ¬ IsIso (homMk (Edge.mk' e)) := by
  let S := AlgebraicGeometricMorphisms.twoPoints.{u}
  obtain ⟨π, hπ, hE⟩ := isInfinityTopos_spaces.exists_isEtale_slice S
  refine ⟨⟨simplex π, (geometricMorphismEdge_mem_rTopEt_iff π).2 hE⟩, fun h ↦ ?_⟩
  have hc := categoricalEquivalences_of_isIso π ((isIso_homMk_rTopEt_iff _).1 h)
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory_ambient
  have := quasicategory_simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  -- The inverse image is then essentially surjective.
  obtain ⟨adj'⟩ := π.adjunction.nonempty_adjunction
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    hc).isEquivalence_mapHomotopyCategory
  have := adj'.isEquivalence_left_of_isEquivalence_right
  have : (mapHomotopyCategory π.inverseImage).EssSurj := inferInstance
  -- So the inclusion of a point in `S` is a projection `K × S ⟶ S`. The other inclusion has the
  -- same source, so it factors through the first.
  obtain ⟨adj⟩ := hπ.nonempty_adjunction
  obtain ⟨K, ⟨i⟩⟩ := this.mem_essImage (HomotopyCategory.mk (inclusionVertex.{u} true))
  have hs (b : Bool) : (mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S))).obj (HomotopyCategory.mk (inclusionVertex b)) = HomotopyCategory.mk point :=
    congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex _)
  exact (isEmpty_hom_inclusionVertex (a := false) (b := true) (by decide)).false
    (adj.homEquiv _ _ (eqToHom ((hs false).trans (hs true).symm) ≫
      (adj.homEquiv _ _).symm i.inv) ≫ i.hom)

/-- A morphism of `RTop` which is not in `RTop^ét`. -/
theorem exists_notMem_rTopEt :
    ∃ e : (rTop.{u} : SSet.{u + 2}) _⦋1⦌, e ∉ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨π, -, hπ⟩ := exists_not_isAlgebraic.{u}
  exact ⟨simplex π, fun h ↦ hπ ((geometricMorphismEdge_mem_rTopEt_iff π).1 h).isAlgebraic⟩

/-- `RTop^ét` is a proper subcategory of `RTop`. -/
theorem rTopEt_lt_top : rTopEt.{u} < ⊤ := by
  refine lt_top_iff_ne_top.2 fun h ↦ ?_
  obtain ⟨e, he⟩ := exists_notMem_rTopEt.{u}
  exact he (h ▸ trivial)

end

end HigherToposTheory.Examples.EtaleToposSubcategory
