module

public import HigherToposTheory.Chapter3.DiscreteEnrichmentColimits
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter3.CoherentRealizationCobaseChange

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped SSet.modelCategoryQuillen in
private theorem discreteSimplicialHom_kan (C : Cat.{u, u})
    (x y : discreteSimplicialCategory C) : (x ⟶[SSet.{u}] y).KanComplex := by
  let A := (show C from x) ⟶ (show C from y)
  let X : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let e : (x ⟶[SSet.{u}] y) ≅ X := NatIso.ofComponents (fun _ ↦ Iso.refl A) (by
    intro d e k
    apply ConcreteCategory.hom_ext
    intro f
    exact discreteSimplicialHom_restrict k f)
  let : X.KanComplex := kanComplex_const A
  let : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact isFibrant_of_fibration e.hom

/-- Coherent realization of the ordinary nerve recovers the original
discrete enrichment up to the original Bergner equivalences. -/
theorem coherentRealizationOrdinaryAugmentation_weakEquivalence (C : Cat.{u, u}) :
    JoyalBergner.bergnerWeakEquivalences (coherentRealizationOrdinaryAugmentation C) := by
  let := joyalModelCategory.{u}
  let : ∀ x y : discreteSimplicialCategory C, (x ⟶[SSet.{u}] y).KanComplex :=
    discreteSimplicialHom_kan C
  exact (JoyalBergner.adjunct_weakEquivalence_iff (nerveToDiscreteSimplicialNerve C)).1
    ((weakEquivalences SSet.{u}).of_isIso (discreteSimplicialNerveIso C).hom)

/-- Pushout comparison to the ordinary nerve, through the original
coherent realization and ordinary augmentation. This applies when the
attaching categories already have strict coherent realizations. -/
theorem ordinaryNerveAttachment_weakEquivalence {A B C D : Cat.{u, u}}
    {f : A ⟶ B} {g : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D} (h : IsPushout f g r s)
    [Mono (nerveFunctor.{u, u}.map f)] [IsIso (coherentRealizationOrdinaryAugmentation A)]
    [IsIso (coherentRealizationOrdinaryAugmentation B)] :
    let := joyalModelCategory.{u}
    weakEquivalences SSet.{u}
      (pushout.desc (f := nerveFunctor.{u, u}.map f) (g := nerveFunctor.{u, u}.map g)
        (nerveFunctor.{u, u}.map r) (nerveFunctor.{u, u}.map s)
            (by rw [← nerveFunctor.{u, u}.map_comp, ← nerveFunctor.{u, u}.map_comp, h.w])) := by
  let := joyalModelCategory.{u}
  let := coherentRealizationAdjunction.{u}.isLeftAdjoint
  let E := discreteSimplicialEnrichment.{u}
  let R := nerveFunctor.{u, u} ⋙ coherentRealization.{u}
  let a (X : Cat.{u, u}) : R.obj X ⟶ E.obj X := coherentRealizationOrdinaryAugmentation X
  have nat {X Y : Cat.{u, u}} (k : X ⟶ Y) : R.map k ≫ a Y = a X ≫ E.map k :=
    coherentRealizationOrdinaryAugmentation_naturality k.toFunctor
  let T := pushout (nerveFunctor.{u, u}.map f) (nerveFunctor.{u, u}.map g)
  let t : T ⟶ nerveFunctor.{u, u}.obj D := pushout.desc (f := nerveFunctor.{u, u}.map f) (g := nerveFunctor.{u, u}.map g)
        (nerveFunctor.{u, u}.map r) (nerveFunctor.{u, u}.map s)
        (by rw [← nerveFunctor.{u, u}.map_comp, ← nerveFunctor.{u, u}.map_comp, h.w])
  change weakEquivalences SSet.{u} t
  let j := coherentRealization.map (pushout.inl (nerveFunctor.{u, u}.map f) (nerveFunctor.{u, u}.map g))
  let k := coherentRealization.map (pushout.inr (nerveFunctor.{u, u}.map f) (nerveFunctor.{u, u}.map g))
  let q := coherentRealization.map t ≫ a D
  have hAttach : IsPushout (R.map f) (R.map g) j k :=
    IsPushout.map coherentRealization (IsPushout.of_hasPushout _ _)
  have hE : IsPushout (E.map f) (E.map g) (E.map r) (E.map s) :=
    IsPushout.map E h
  have hA : IsIso (a A) := inferInstanceAs (IsIso (coherentRealizationOrdinaryAugmentation A))
  have hB : IsIso (a B) := inferInstanceAs (IsIso (coherentRealizationOrdinaryAugmentation B))
  have hChange : IsPushout k (a C) q (E.map s) := by
    have hOuter : IsPushout (R.map f) (R.map g ≫ a C) (a B ≫ E.map r) (E.map s) := by
      refine hE.of_iso (asIso (a A)).symm (asIso (a B)).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
      · change E.map f ≫ inv (a B) = inv (a A) ≫ R.map f
        rw [← cancel_epi (a A), ← Category.assoc, ← nat, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id, IsIso.hom_inv_id_assoc]
      · change E.map g ≫ 𝟙 _ = inv (a A) ≫ R.map g ≫ a C
        rw [Category.comp_id, nat, IsIso.inv_hom_id_assoc]
      · change E.map r ≫ 𝟙 _ = inv (a B) ≫ a B ≫ E.map r
        rw [Category.comp_id, IsIso.inv_hom_id_assoc]
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
    have hh : j ≫ q = a B ≫ E.map r := by
      change coherentRealization.map (pushout.inl _ _) ≫ coherentRealization.map t ≫ a D = _
      rw [← Category.assoc, ← coherentRealization.map_comp, pushout.inl_desc]
      exact nat r
    have hk : k ≫ q = a C ≫ E.map s := by
      change coherentRealization.map (pushout.inr _ _) ≫ coherentRealization.map t ≫ a D = _
      rw [← Category.assoc, ← coherentRealization.map_comp, pushout.inr_desc]
      exact nat s
    exact (hh.symm ▸ hOuter).of_top hk hAttach
  have hComparison : SimplicialFunctor.IsGeometricEquivalence q :=
    CoherentRealizationCobaseChange.isGeometricEquivalence_of_realizedMonoCobaseChange
      (nerveFunctor.{u, u}.map f) hAttach hChange
      ((JoyalBergner.bergnerWeakEquivalences_iff _).1 (coherentRealizationOrdinaryAugmentation_weakEquivalence C))
  apply (JoyalBergner.realization_weakEquivalence_iff t).1
  exact JoyalBergner.bergnerWeakEquivalences.of_postcomp _ _
    (coherentRealizationOrdinaryAugmentation_weakEquivalence D)
    ((JoyalBergner.bergnerWeakEquivalences_iff _).2 hComparison)

end

end HigherToposTheory
