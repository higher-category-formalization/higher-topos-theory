module

public import HigherToposTheory.Chapter7.SieveSubobjects
public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
public import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
public import Mathlib.CategoryTheory.RestrictedYoneda
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Ordinary sieve inclusions from actual representable subobjects

For a small quasicategory `C`, use the actual lifted Yoneda map on homotopy categories to form
an ordinary presheaf of hom sets from representables. On a representable this is the ordinary
Yoneda presheaf (with the harmless required universe lift). On a monomorphism corresponding to
an ordinary sieve it identifies the restricted Hom presheaf and its map to the representable
with the sieve's presheaf and its inclusion.

This is the ordinary restriction-map comparison for [HTT Proposition 6.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597),
a prerequisite for comparing ordinary set-valued sheaves and zero-truncated sheaves of spaces in
HTT Warning 7.2.2.31. Hub #3951, directly using the existing `SieveSubobjects` factorization API.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory.OrdinarySieveComparison

noncomputable section

/-- The ordinary functor of homotopy categories induced by the actual printed Yoneda embedding,
including its universe lift. -/
@[expose] def homotopyYoneda (C : SSet.{u}) : C.HomotopyCategory ⥤ (presheaves C).HomotopyCategory :=
  homotopyCategoryULiftUp.{u + 1} C ⋙ mapHomotopyCategory (printedYonedaEmbedding C)

@[simp]
theorem homotopyYoneda_obj (C : SSet.{u}) (c : C _⦋0⦌) :
    (homotopyYoneda C).obj (HomotopyCategory.mk c) =
      HomotopyCategory.mk (printedYonedaVertex c) := rfl

/-- The map of an actual edge is its actual printed Yoneda edge on homotopy classes. -/
theorem homotopyYoneda_map_homMk {C : SSet.{u}} {d c : C _⦋0⦌} (e : Edge d c) :
    (homotopyYoneda C).map (homMk e) = homMk (SieveSubobjects.yonedaEdge e) := by
  change (mapHomotopyCategory (printedYonedaEmbedding C)).map
      ((homotopyCategoryULiftUp.{u + 1} C).map (homMk e)) = _
  rw [homotopyCategoryULiftUp_map]
  exact mapHomotopyCategory_map_homMk (printedYonedaEmbedding C) (edgeULiftUp e)

/-- The lifted Yoneda functor is fully faithful on homotopy categories. -/
def homotopyYonedaFullyFaithful (C : SSet.{u}) [C.Quasicategory] :
    (homotopyYoneda C).FullyFaithful :=
  (homotopyCategoryULiftEquivalence.{u + 1} C).symm.fullyFaithfulFunctor.comp
    (Classical.choice (printedYonedaEmbedding_isFullyFaithful (A := C)).ordinary)

/-- Restrict the ordinary Yoneda presheaf on the homotopy category of presheaves to the actual
representable image of the homotopy category of `C`. -/
@[expose] def restrictedHom (C : SSet.{u}) : (presheaves C).HomotopyCategory ⥤
    (C.HomotopyCategoryᵒᵖ ⥤ Type (u + 1)) :=
  CategoryTheory.Presheaf.restrictedYoneda (homotopyYoneda C)

/-- On a representable, restricted Hom is canonically the ordinary Yoneda presheaf, with its
values lifted to the ambient universe. -/
def representableIso (C : SSet.{u}) [C.Quasicategory] (c : C.HomotopyCategory) :
    (restrictedHom C).obj ((homotopyYoneda C).obj c) ≅ yoneda.obj c ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun _ ↦
    ((homotopyYonedaFullyFaithful C).homEquiv.symm.trans Equiv.ulift.symm).toIso) fun {x y} f ↦ by
      ext k
      let ff := homotopyYonedaFullyFaithful C
      change (homotopyYoneda C).obj x.unop ⟶ (homotopyYoneda C).obj c at k
      change ULift.up (ff.preimage ((homotopyYoneda C).map f.unop ≫ k)) =
        ULift.up (f.unop ≫ ff.preimage k)
      congr 1
      apply ff.map_injective
      rw [Functor.map_comp]
      exact (ff.map_preimage _).trans
        (congrArg ((homotopyYoneda C).map f.unop ≫ ·) (ff.map_preimage k).symm)

/-- The representable comparison is natural also in the represented object of the homotopy
category. Thus restriction along the actual homotopy Yoneda functor carries representable
presheaves to the ordinary Yoneda embedding. -/
def representableNatIso (C : SSet.{u}) [C.Quasicategory] :
    homotopyYoneda C ⋙ restrictedHom C ≅
      yoneda ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (representableIso C) fun {c d} f ↦ by
    ext x k
    let ff := homotopyYonedaFullyFaithful C
    change (homotopyYoneda C).obj x.unop ⟶ (homotopyYoneda C).obj c at k
    change ULift.up (ff.preimage (X := x.unop) (Y := d) (k ≫ (homotopyYoneda C).map f)) =
      ULift.up (ff.preimage (X := x.unop) (Y := c) k ≫ f)
    congr 1
    apply ff.map_injective
    rw [Functor.map_comp]
    exact (ff.map_preimage _).trans (congrArg (· ≫ (homotopyYoneda C).map f) (ff.map_preimage k).symm)

section Sieve

variable {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
variable {U : (presheaves C) _⦋0⦌} (m : Edge U (printedYonedaVertex c))
variable (S : Sieve (HomotopyCategory.mk c))
variable (hS : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S)
  (SSet.yonedaEquiv.symm m.edge))
include hS

omit hS in
private abbrev monoHom : HomotopyCategory.mk U ⟶
    (homotopyYoneda C).obj (HomotopyCategory.mk c) := homMk m

/-- The ordinary sieve condition is factorization through the actual representing monomorphism
in the homotopy category of presheaves, for every homotopy-category arrow. -/
theorem sieve_arrow_iff_factors {d : C.HomotopyCategory} (f : d ⟶ HomotopyCategory.mk c) :
    S.arrows f ↔ ∃ k : (homotopyYoneda C).obj d ⟶ HomotopyCategory.mk U,
      k ≫ homMk m = (homotopyYoneda C).map f := by
  induction d using HomotopyCategory.rec with
  | mk d =>
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
    change Edge d c at e
    rw [← he]
    have h := (SieveSubobjects.correspondsToSieve_iff S m).mp hS d e
    have hmap := homotopyYoneda_map_homMk e
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.trans hmap.symm⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.trans hmap⟩

private def sieveComponent (d : C.HomotopyCategoryᵒᵖ) :
    ((restrictedHom C).obj (HomotopyCategory.mk U)).obj d →
      (S.functor ⋙ uliftFunctor.{u + 1, u}).obj d := fun k ↦ by
  let ff := homotopyYonedaFullyFaithful C
  change (homotopyYoneda C).obj d.unop ⟶ HomotopyCategory.mk U at k
  let f : d.unop ⟶ HomotopyCategory.mk c := ff.preimage (k ≫ monoHom m)
  change ULift.{u + 1} {g : d.unop ⟶ HomotopyCategory.mk c // S.arrows g}
  have hf : k ≫ homMk m = (homotopyYoneda C).map f := (ff.map_preimage (k ≫ monoHom m)).symm
  exact ULift.up ⟨f, (sieve_arrow_iff_factors m S hS f).2 ⟨k, hf⟩⟩

private theorem sieveComponent_bijective (hm : IsMonomorphism m) (d : C.HomotopyCategoryᵒᵖ) :
    Function.Bijective (sieveComponent m S hS d) := by
  let ff := homotopyYonedaFullyFaithful C
  constructor
  · intro k l h
    change (homotopyYoneda C).obj d.unop ⟶ HomotopyCategory.mk U at k l
    have h' : ff.preimage (X := d.unop) (Y := HomotopyCategory.mk c) (k ≫ monoHom m) =
        ff.preimage (l ≫ monoHom m) :=
      congrArg (fun x : ULift.{u + 1} {g : d.unop ⟶ HomotopyCategory.mk c // S.arrows g} ↦ x.down.val) h
    have hcomp : k ≫ monoHom m = l ≫ monoHom m :=
      (ff.map_preimage _).symm.trans ((congrArg (homotopyYoneda C).map h').trans (ff.map_preimage _))
    exact hm.homMk_cancel hcomp
  · rintro ⟨⟨f, hf⟩⟩
    obtain ⟨k, hk⟩ := (sieve_arrow_iff_factors m S hS f).1 hf
    refine ⟨k, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    change ff.preimage (X := d.unop) (Y := HomotopyCategory.mk c) (k ≫ monoHom m) = f
    apply ff.map_injective
    exact (ff.map_preimage _).trans hk

/-- Restriction of the Hom presheaf of an actual sieve subobject to the actual representables is
naturally the ordinary sieve presheaf, lifted in universe. -/
def sieveIso (hm : IsMonomorphism m) :
    (restrictedHom C).obj (HomotopyCategory.mk U) ≅ S.functor ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun d ↦
    (Equiv.ofBijective (sieveComponent m S hS d) (sieveComponent_bijective m S hS hm d)).toIso)
    fun {x y} f ↦ by
      ext k
      let ff := homotopyYonedaFullyFaithful C
      change (homotopyYoneda C).obj x.unop ⟶ HomotopyCategory.mk U at k
      apply ULift.ext
      apply Subtype.ext
      change ff.preimage (X := y.unop) (Y := HomotopyCategory.mk c)
        (((homotopyYoneda C).map f.unop ≫ k) ≫ monoHom m) =
        f.unop ≫ ff.preimage (k ≫ monoHom m)
      apply ff.map_injective
      rw [Functor.map_comp]
      exact (ff.map_preimage _).trans ((Category.assoc _ _ _).trans
        (congrArg ((homotopyYoneda C).map f.unop ≫ ·) (ff.map_preimage _).symm))

/-- Under the two natural isomorphisms, postcomposition with the actual representing
monomorphism is the ordinary sieve inclusion, lifted to the ambient universe. -/
theorem sieveIso_commutes (hm : IsMonomorphism m) :
    (restrictedHom C).map (homMk m : HomotopyCategory.mk U ⟶
      (homotopyYoneda C).obj (HomotopyCategory.mk c)) ≫ (representableIso C (HomotopyCategory.mk c)).hom =
      (sieveIso m S hS hm).hom ≫ Functor.whiskerRight S.functorInclusion uliftFunctor.{u + 1, u} := by
  ext d k
  rfl

end Sieve

end

end HigherToposTheory.OrdinarySieveComparison
