module

import all HigherToposTheory.Chapter4.OriginalThinConeHomTest
import all HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverKanTestNaturality
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart

/-! Readback of the strict constant coefficient map. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory DerivedHypercoverColimit HypercoverExInfinity
  LocalModelStructure RestrictionEquivalence StrictSimplicialDiagrams

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable (C : Type u) [SmallCategory C]

private theorem constantStrict_morphism {A B : SSet.{u}} (f : A ⟶ B) :
    (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫
        ((nativeEnrichedDiagonal (presheafIndex C)).comp SSet.{u} (strictToPresheaf C)).map A B) =
      eqToHom (constantStrictObj A) ≫ (Functor.const Cᵒᵖ).map f ≫
        eqToHom (constantStrictObj B).symm := by
  let E := (nativeEnrichedDiagonal (presheafIndex C)).comp SSet.{u} (strictToPresheaf C)
  let g := (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ E.map A B)
  have hg : eHomEquiv SSet.{u} g = eHomEquiv SSet.{u} f ≫ E.map A B :=
    Equiv.apply_symm_apply _ _
  apply NatTrans.ext
  funext j
  let F := (nativeEnrichedDiagonal (presheafIndex C)).obj A
  let G := (nativeEnrichedDiagonal (presheafIndex C)).obj B
  have hA : (E.obj A).obj j = A := rfl
  have hB : (E.obj B).obj j = B := rfl
  change g.app j = eqToHom hA ≫ f ≫ eqToHom hB.symm
  have h := component_presheafToStrict_map g j
  have hE := strictToPresheaf_comp_presheafToStrict C
  have hd := EnrichedFunctor.map_eq_eqToHom_of_eq_id hE F G
  change (strictToPresheaf C).map F G ≫
    (presheafToStrict C).map ((strictToPresheaf C).obj F) ((strictToPresheaf C).obj G) = _ at hd
  have hs :
      eHomEquiv SSet.{u} g ≫ (presheafToStrict C).map (E.obj A) (E.obj B) =
        eHomEquiv SSet.{u} f ≫ diagonalHom (presheafIndex C) A B ≫
          eqToHom (congrArg₂ (fun (l r : EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) ↦
            l ⟶[SSet.{u}] r)
            (congrArg (fun D : EnrichedFunctor SSet.{u} _ _ ↦ D.obj F) hE)
            (congrArg (fun D : EnrichedFunctor SSet.{u} _ _ ↦ D.obj G) hE)).symm := by
    rw [hg]
    change (eHomEquiv SSet.{u} f ≫ (diagonalHom (presheafIndex C) A B ≫
      (strictToPresheaf C).map F G)) ≫
        (presheafToStrict C).map ((strictToPresheaf C).obj F) ((strictToPresheaf C).obj G) = _
    simpa only [Category.assoc] using
      congrArg (fun z ↦ eHomEquiv SSet.{u} f ≫ diagonalHom (presheafIndex C) A B ≫ z) hd
  let m : (presheafToStrict C).obj (E.obj A) ⟶ (presheafToStrict C).obj (E.obj B) :=
    (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} g ≫
      (presheafToStrict C).map (E.obj A) (E.obj B))
  have hh := diagram_eHomEquiv_π m (show presheafIndex C from j)
  have hm : eHomEquiv SSet.{u} m = eHomEquiv SSet.{u} g ≫
      (presheafToStrict C).map (E.obj A) (E.obj B) := Equiv.apply_symm_apply _ _
  rw [hm, hs] at hh
  have hF := congrArg (fun D : EnrichedFunctor SSet.{u} _ _ ↦ D.obj F) hE
  have hG := congrArg (fun D : EnrichedFunctor SSet.{u} _ _ ↦ D.obj G) hE
  apply (eHomEquiv SSet.{u}).injective
  rw [← h]
  refine hh.symm.trans ?_
  simp only [Category.assoc]
  erw [diagramEnrichedHomProjection_eqToHom C hF.symm hG.symm, ← Category.assoc (diagonalHom _ _ _),
    diagonalHom_π]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality
