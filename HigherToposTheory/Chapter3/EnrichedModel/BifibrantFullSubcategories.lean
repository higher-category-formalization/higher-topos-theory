module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# The enriched inclusion of bifibrant full subcategories

[HTT Remark A.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903),
printed p. 885. Only the replacements from the empty finite families
in Definition A.3.4.1 are needed for this comparison.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory

universe u v a b

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

noncomputable section

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]
  {A : Type a} [Category.{b} A] [ModelCategory A] [EnrichedOrdinaryCategory V A]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)
local notation "L" => homotopyBase V
local notation "H" => (LocalizedMonoidal (MorphismProperty.Q (weakEquivalences V)) (weakEquivalences V) (Iso.refl _))

/-- The objects of the specified full subcategory that are bifibrant in
the original ambient model category. -/
@[expose] def bifibrantPart (P : ObjectProperty A) : ObjectProperty A :=
  fun X ↦ P X ∧ IsCofibrant X ∧ IsFibrant X

/-- The actual full enriched subcategory on those objects. -/
abbrev bifibrantFullSubcategory (P : ObjectProperty A) : EnrichedCat.{v,u,a} V :=
  EnrichedCat.of (V := V) ((bifibrantPart P).FullSubcategory)

/-- The original inclusion, with identity maps on all enriched Hom objects. -/
@[expose] def bifibrantFullSubcategoryInclusion {P R : ObjectProperty A} (i : P ≤ R) :
    (bifibrantFullSubcategory V P) ⟶ (bifibrantFullSubcategory V R) :=
  show EnrichedFunctor V ((bifibrantPart P).FullSubcategory) ((bifibrantPart R).FullSubcategory) from
    { obj := fun X ↦ ⟨X.obj, i X.obj X.property.1, X.property.2⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun X ↦ show eId V X.obj ≫ 𝟙 _ = eId V X.obj from Category.comp_id _
      map_comp := fun X Y Z ↦ by
        change eComp V X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V X.obj Y.obj Z.obj
        rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }

/-- An object of the localized enrichment of the chosen bifibrant full subcategory. -/
abbrev localizedBifibrantObject (P : ObjectProperty A) (X : (bifibrantPart P).FullSubcategory) :
    ForgetEnrichment H (TransportEnrichment L ((bifibrantPart P).FullSubcategory)) :=
  ForgetEnrichment.of H X

private def classPoint {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj) : localizedBifibrantObject V P X ⟶ localizedBifibrantObject V P Y :=
  ForgetEnrichment.homOf H (Functor.LaxMonoidal.ε L ≫ (L).map (eHomEquiv V (C := A) f))

private theorem classPoint_id {P : ObjectProperty A} (X : (bifibrantPart P).FullSubcategory) :
    classPoint V (𝟙 X.obj) = 𝟙 (localizedBifibrantObject V P X) := by
  rw [classPoint, eHomEquiv_id]
  exact ForgetEnrichment.homOf_eId H (C := TransportEnrichment L ((bifibrantPart P).FullSubcategory)) X

private theorem classPoint_comp {P : ObjectProperty A} {X Y Z : (bifibrantPart P).FullSubcategory}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    classPoint V (f ≫ g) = classPoint (P := P) V f ≫ classPoint (P := P) V g := by
  let F := L
  let ε := Functor.LaxMonoidal.ε F
  change ε ≫ F.map (eHomEquiv V (f ≫ g)) =
    ((λ_ (𝟙_ H)).inv ≫ ((ε ≫ F.map (eHomEquiv V f)) ⊗ₘ (ε ≫ F.map (eHomEquiv V g)))) ≫
      (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp V X.obj Y.obj Z.obj))
  rw [eHomEquiv_comp, F.map_comp, F.map_comp, ← Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

private theorem classPoint_eq_of_localized_map_eq (M : EnrichedModelTensors V A)
    [IsCofibrant (𝟙_ V)] {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory}
    (f g : X.obj ⟶ Y.obj) (h : (Q[A]).map f = (Q[A]).map g) :
    classPoint (P := P) V f = classPoint (P := P) V g := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  have e := congrArg (M.unitLocalizedHomEquiv X.obj Y.obj) h
  rw [M.unitLocalizedHomEquiv_map f, M.unitLocalizedHomEquiv_map g] at e
  exact congrArg (fun k ↦ ForgetEnrichment.homOf H (Functor.LaxMonoidal.ε L ≫ k)) e

/-- An isomorphism in the original model homotopy category between two
bifibrant objects produces an isomorphism in the actual localized
enrichment of any full subcategory containing those objects. -/
def bifibrantFullSubcategoryIsoOfLocalizedIso (M : EnrichedModelTensors V A)
    [IsCofibrant (𝟙_ V)] {P : ObjectProperty A} (X Y : (bifibrantPart P).FullSubcategory)
    (e : (Q[A]).obj X.obj ≅ (Q[A]).obj Y.obj) :
    localizedBifibrantObject V P X ≅ localizedBifibrantObject V P Y := by
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant X.obj := X.property.2.2
  let : IsCofibrant Y.obj := Y.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  let f := Classical.choose (map_surjective_of_isLocalization (Q[A]) X.obj Y.obj e.hom)
  have hf : (Q[A]).map f = e.hom :=
    Classical.choose_spec (map_surjective_of_isLocalization (Q[A]) X.obj Y.obj e.hom)
  let g := Classical.choose (map_surjective_of_isLocalization (Q[A]) Y.obj X.obj e.inv)
  have hg : (Q[A]).map g = e.inv :=
    Classical.choose_spec (map_surjective_of_isLocalization (Q[A]) Y.obj X.obj e.inv)
  refine ⟨classPoint V f, classPoint V g, ?_, ?_⟩
  · rw [← classPoint_comp, ← classPoint_id]
    exact classPoint_eq_of_localized_map_eq V M _ _ (by
      rw [Functor.map_comp, hf, hg, e.hom_inv_id, (Q[A]).map_id])
  · rw [← classPoint_comp, ← classPoint_id]
    exact classPoint_eq_of_localized_map_eq V M _ _ (by
      rw [Functor.map_comp, hf, hg, e.inv_hom_id, (Q[A]).map_id])

/-- A weak equivalence of `A` between objects of the bifibrant part gives an isomorphism in the
actual localized enrichment, with the class of the original morphism as its forward map. -/
theorem isIso_localizedBifibrantHom (M : EnrichedModelTensors V A) [IsCofibrant (𝟙_ V)]
    {P : ObjectProperty A} {X Y : (bifibrantPart P).FullSubcategory} (f : X.obj ⟶ Y.obj)
    (hf : weakEquivalences A f) :
    IsIso (ForgetEnrichment.homOf H (Functor.LaxMonoidal.ε L ≫ (L).map (eHomEquiv V (C := A) f)) :
      localizedBifibrantObject V P X ⟶ localizedBifibrantObject V P Y) := by
  let : IsCofibrant Y.obj := Y.property.2.1
  let : IsFibrant X.obj := X.property.2.2
  have : IsIso ((Q[A]).map f) := Localization.inverts _ _ f hf
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (Q[A]) Y.obj X.obj (inv ((Q[A]).map f))
  refine ⟨classPoint V g, ?_, ?_⟩
  · change classPoint V f ≫ classPoint V g = _
    rw [← classPoint_comp, ← classPoint_id]
    exact classPoint_eq_of_localized_map_eq V M _ _ (by
      rw [Functor.map_comp, hg, IsIso.hom_inv_id, (Q[A]).map_id])
  · change classPoint V g ≫ classPoint V f = _
    rw [← classPoint_comp, ← classPoint_id]
    exact classPoint_eq_of_localized_map_eq V M _ _ (by
      rw [Functor.map_comp, hg, IsIso.inv_hom_id, (Q[A]).map_id])

/-- Equivalent nested full subcategories give a weak equivalence on
their actual fibrant-cofibrant enriched subcategories. The two internal
replacement legs are those given by the empty collections in the
definition of a chunk. -/
theorem bifibrantFullSubcategoryInclusion_weakEquivalence
    (M : EnrichedModelTensors V A) [IsCofibrant (𝟙_ V)]
    {P R : ObjectProperty A} (i : P ≤ R)
    (sameImage : ∀ X, R X → ∃ Y, P Y ∧ Nonempty ((Q[A]).obj Y ≅ (Q[A]).obj X))
    (cofibrantReplacement : ∀ X, P X →
      ∃ (Y : A) (p : Y ⟶ X), P Y ∧ IsCofibrant Y ∧ trivialFibrations A p)
    (fibrantReplacement : ∀ X, P X →
      ∃ (Y : A) (j : X ⟶ Y), P Y ∧ IsFibrant Y ∧ trivialCofibrations A j) :
    enrichedWeakEquivalences V (bifibrantFullSubcategoryInclusion V i) := by
  refine ⟨fun _ _ ↦ ?_, ⟨fun X ↦ ?_⟩⟩
  · exact ⟨(weakEquivalences V).id_mem _⟩
  · obtain ⟨Y, hY, ⟨e⟩⟩ := sameImage X.obj X.property.1
    obtain ⟨Z, p, hZ, hZc, hp⟩ := cofibrantReplacement Y hY
    obtain ⟨B, j, hB, hBf, hj⟩ := fibrantReplacement Z hZ
    let : IsCofibrant Z := hZc
    let : Cofibration j := (cofibration_iff j).2 hj.1
    have hBc : IsCofibrant B := isCofibrant_of_cofibration j
    let Y' : (bifibrantPart P).FullSubcategory := ⟨B, hB, hBc, hBf⟩
    let Y'' : (bifibrantPart R).FullSubcategory := ⟨B, i B hB, hBc, hBf⟩
    refine ⟨localizedBifibrantObject V P Y', ⟨?_⟩⟩
    change localizedBifibrantObject V R Y'' ≅ localizedBifibrantObject V R X
    exact bifibrantFullSubcategoryIsoOfLocalizedIso V M Y'' X
      ((Localization.isoOfHom (Q[A]) (weakEquivalences A) j hj.2).symm ≪≫
        Localization.isoOfHom (Q[A]) (weakEquivalences A) p hp.2 ≪≫ e)

end

end HigherToposTheory.EnrichedModel
