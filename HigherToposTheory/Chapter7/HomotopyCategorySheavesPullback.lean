module

public import HigherToposTheory.Chapter7.HomotopyCategorySheaves
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos

/-!
# Geometric morphisms into sheaves on an ∞-category and on its homotopy category

[HTT Remark 7.2.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741) (April 2017, printed
p. 723). Let `J` be a Grothendieck topology on a small ∞-category `C`, with the corresponding
topology `nerveTopology J` on `N(hC)`. For ∞-topoi `Y` and `X` let `Fun_*(Y, X)` be the ∞-category
of geometric morphisms, the full subcategory `geometricMorphisms Y X` of `Fun(Y, X)`.

- `isPullback_sheafValuedGeometricMorphisms`: the full subcategory of `Fun_*(Y, P(C))` of the
  geometric morphisms with values in `Shv(C)` is the strict pullback of the corresponding full
  subcategory of `Fun_*(Y, P(N(hC)))`. There are no further hypotheses.
- `isPullback_geometricMorphisms_sheavesOnSite`: the functor `Fun_*(Y, -)` carries the square of
  `Shv(C)`, `P(C)`, `Shv(N(hC))` and `P(N(hC))` to a strict pullback square. This formulation needs
  that `Shv(C)` and `Shv(N(hC))` are ∞-topoi with geometric inclusions, which is HTT Proposition
  6.2.2.7. The theorem `sheafTopos` in `Chapter7/HomotopyCategorySheavesRTop.lean` supplies
  this hypothesis (`IsSheafTopos`) for both sites.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.CoveringSievePlus
open HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.HomotopyCategorySheaves

noncomputable section

/-! ### Composition with a geometric morphism -/

/-- Composition with the direct image `f : X ⟶ X'` of a geometric morphism, as a functor
`Fun_*(Y, X) ⟶ Fun_*(Y, X')`. -/
@[expose] def directImagePostcomp (Y : SSet.{u}) {X X' : SSet.{u}} {f : X ⟶ X'}
    (hf : IsGeometricMorphism f) :
    (geometricMorphisms Y X : SSet.{u}) ⟶ (geometricMorphisms Y X' : SSet.{u}) :=
  Subcomplex.lift ((geometricMorphisms Y X).ι ≫ (ihom Y).map f)
    (range_le_fullSubcategory_of_vertices _ _ fun g ↦ by
      change IsGeometricMorphism (functorOfVertex (((ihom Y).map f).app (op ⦋0⦌) g.1))
      rw [functorOfVertex_ihom_map]
      exact isGeometricMorphism_comp ((mem_fullSubcategory_obj_zero _ _).1 g.2) hf)

theorem directImagePostcomp_ι (Y : SSet.{u}) {X X' : SSet.{u}} {f : X ⟶ X'}
    (hf : IsGeometricMorphism f) : directImagePostcomp Y hf ≫ (geometricMorphisms Y X').ι =
      (geometricMorphisms Y X).ι ≫ (ihom Y).map f :=
  Subcomplex.lift_ι _ _

/-- On objects `directImagePostcomp` is composition with `f`. -/
theorem functorOfVertex_directImagePostcomp {Y X X' : SSet.{u}} {f : X ⟶ X'}
    (hf : IsGeometricMorphism f) (g : (geometricMorphisms Y X : SSet.{u}) _⦋0⦌) :
    functorOfVertex ((directImagePostcomp Y hf).app (op ⦋0⦌) g).1 = functorOfVertex g.1 ≫ f :=
  functorOfVertex_ihom_map f g.1

/-- A commutative square of direct images induces a commutative square of ∞-categories of geometric
morphisms. -/
private theorem directImagePostcomp_comm (Y : SSet.{u}) {W X W' X' : SSet.{u}} {i : W ⟶ X}
    {g : W ⟶ W'} {f : X ⟶ X'} {i' : W' ⟶ X'} (hi : IsGeometricMorphism i)
    (hg : IsGeometricMorphism g) (hf : IsGeometricMorphism f) (hi' : IsGeometricMorphism i')
    (h : i ≫ f = g ≫ i') : directImagePostcomp Y hi ≫ directImagePostcomp Y hf =
      directImagePostcomp Y hg ≫ directImagePostcomp Y hi' := by
  rw [← cancel_mono (geometricMorphisms Y X').ι, Category.assoc, Category.assoc,
    directImagePostcomp_ι, directImagePostcomp_ι, ← Category.assoc, ← Category.assoc,
    directImagePostcomp_ι, directImagePostcomp_ι, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, h]

/-! ### Geometric morphisms with values in sheaves -/

section Values

variable {C : SSet.{u}} [C.Quasicategory]

/-- The full subcategory of `Fun_*(Y, P(C))` spanned by the direct images `p : Y ⟶ P(C)` with values
in the ∞-category `Shv(C)` of sheaves for `J`. -/
@[expose] def sheafValuedGeometricMorphisms (Y : SSet.{u + 1})
    (J : InfinityGrothendieckTopology C) :
    (geometricMorphisms Y (presheaves C) : SSet.{u + 1}).Subcomplex :=
  fullSubcategory _ fun f ↦
    Subcomplex.range (functorOfVertex (HomotopyCategory.objEquiv f).1) ≤ sheavesOnSite J

variable (J : InfinityGrothendieckTopology C) {Y : SSet.{u + 1}}
  (hY : IsInfinityTopos.{u, u + 1} Y) {R : presheaves C ⟶ presheaves (nerve C.HomotopyCategory)}
  (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R)

theorem mem_sheafValuedGeometricMorphisms_iff
    (g : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) _⦋0⦌) :
    g ∈ (sheafValuedGeometricMorphisms Y J).obj (op ⦋0⦌) ↔
      Subcomplex.range (functorOfVertex g.1) ≤ sheavesOnSite J :=
  mem_fullSubcategory_obj_zero _ g

include hY in
/-- On objects of `Fun_*(Y, P(C))`: a direct image `p : Y ⟶ P(C)` takes values in `Shv(C)` exactly
when `p ≫ R` takes values in `Shv(N(hC))`. -/
theorem range_directImagePostcomp_le_iff
    (g : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) _⦋0⦌) :
    Subcomplex.range (functorOfVertex ((directImagePostcomp Y
      (isGeometricMorphism_of_restrict hR)).app (op ⦋0⦌) g).1) ≤ sheavesOnSite (nerveTopology J) ↔
        Subcomplex.range (functorOfVertex g.1) ≤ sheavesOnSite J := by
  rw [functorOfVertex_directImagePostcomp]
  exact (range_le_sheavesOnSite_iff_comp J hY
    ((mem_fullSubcategory_obj_zero _ _).1 g.2) hR).symm

include hY in
/-- **HTT Remark 7.2.1.16.** Let `R : P(C) ⟶ P(N(hC))` be the direct image of the geometric morphism
whose inverse image is restriction along `C ⟶ N(hC)`. For every ∞-topos `Y`, the geometric morphisms
`Y ⟶ P(C)` with values in `Shv(C)` are the inverse image, under composition with `R`, of the
geometric morphisms `Y ⟶ P(N(hC))` with values in `Shv(N(hC))`. -/
theorem preimage_sheafValuedGeometricMorphisms :
    (sheafValuedGeometricMorphisms Y (nerveTopology J)).preimage
      (directImagePostcomp Y (isGeometricMorphism_of_restrict hR)) =
        sheafValuedGeometricMorphisms Y J := by
  ext n x
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply]
  exact range_directImagePostcomp_le_iff J hY hR _

/-- Composition with `R` on the geometric morphisms with values in sheaves. -/
@[expose] def sheafValuedPostcomp :
    (sheafValuedGeometricMorphisms Y J : SSet.{u + 1}) ⟶
      (sheafValuedGeometricMorphisms Y (nerveTopology J) : SSet.{u + 1}) :=
  Subcomplex.lift ((sheafValuedGeometricMorphisms Y J).ι ≫
    directImagePostcomp Y (isGeometricMorphism_of_restrict hR))
    (range_le_fullSubcategory_of_vertices _ _ fun g ↦
      (range_directImagePostcomp_le_iff J hY hR _).2
        ((mem_sheafValuedGeometricMorphisms_iff J _).1 g.2))

/-- A square whose horizontal maps are monomorphisms is cartesian if every map to the lower left and
upper right corners which agrees in the lower right corner lifts to the upper left corner. -/
private theorem isPullback_of_exists_lift {P A B D : SSet.{u}} {i : P ⟶ A} {g : P ⟶ B} {f : A ⟶ D}
    {j : B ⟶ D} (hi : Mono i) (hj : Mono j) (w : i ≫ f = g ≫ j)
    (h : ∀ {T : SSet.{u}} (a : T ⟶ A) (b : T ⟶ B), a ≫ f = b ≫ j → ∃ l, l ≫ i = a) :
    IsPullback i g f j := by
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s ↦ (h s.fst s.snd s.condition).choose)
    (fun s ↦ (h s.fst s.snd s.condition).choose_spec) (fun s ↦ ?_) fun s m hm _ ↦ ?_⟩⟩
  · rw [← cancel_mono j, Category.assoc, ← w, ← Category.assoc,
      (h s.fst s.snd s.condition).choose_spec, s.condition]
  · rw [← cancel_mono i, hm, (h s.fst s.snd s.condition).choose_spec]

/-- **HTT Remark 7.2.1.16**, as a strictly cartesian square of ∞-categories of geometric morphisms:
```
{Y ⟶ P(C) with values in Shv(C)}         ⟶  Fun_*(Y, P(C))
              |                                   |
              v                                   v
{Y ⟶ P(N(hC)) with values in Shv(N(hC))} ⟶  Fun_*(Y, P(N(hC)))
``` -/
theorem isPullback_sheafValuedGeometricMorphisms :
    IsPullback (sheafValuedGeometricMorphisms Y J).ι (sheafValuedPostcomp J hY hR)
      (directImagePostcomp Y (isGeometricMorphism_of_restrict hR))
      (sheafValuedGeometricMorphisms Y (nerveTopology J)).ι := by
  refine isPullback_of_exists_lift inferInstance inferInstance
    (Subcomplex.lift_ι _ _).symm fun a b hab ↦ ?_
  refine ⟨Subcomplex.lift a (range_le_fullSubcategory_of_vertices _ _ fun t ↦
    (range_directImagePostcomp_le_iff J hY hR _).1 ?_), Subcomplex.lift_ι _ _⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hab (op ⦋0⦌)) t
  exact (mem_sheafValuedGeometricMorphisms_iff (nerveTopology J) _).1
    (h ▸ (b.app (op ⦋0⦌) t).2)

end Values

/-! ### The square of ∞-topoi of sheaves

By HTT Proposition 6.2.2.7 the ∞-category `Shv(C)` is an ∞-topos, and its inclusion in `P(C)` is the
direct image of a geometric morphism. That proposition is a hypothesis in this section. -/

section Topoi

variable {C : SSet.{u}} [C.Quasicategory]

/-- The conclusion of HTT Proposition 6.2.2.7 for the topology `J`: the sheaves form an ∞-topos and
the inclusion of sheaves in presheaves has a left exact left adjoint. -/
structure IsSheafTopos (J : InfinityGrothendieckTopology C) : Prop where
  isInfinityTopos : IsInfinityTopos.{u, u + 1} (sheavesOnSite J : SSet.{u + 1})
  isGeometricMorphism_ι : IsGeometricMorphism (sheavesOnSite J).ι

variable {J : InfinityGrothendieckTopology C}

/-- A functor `p : Y ⟶ Shv(C)` is a direct image exactly when its composite with the inclusion
`Shv(C) ⟶ P(C)` is. -/
theorem IsSheafTopos.isGeometricMorphism_iff (hJ : IsSheafTopos J) {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (p : Y ⟶ (sheavesOnSite J : SSet.{u + 1})) :
    IsGeometricMorphism p ↔ IsGeometricMorphism (p ≫ (sheavesOnSite J).ι) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  refine ⟨fun h ↦ isGeometricMorphism_comp h hJ.isGeometricMorphism_ι, ?_⟩
  rintro ⟨L, adj, hL⟩
  obtain ⟨a, ha, -⟩ := hJ.isGeometricMorphism_ι
  exact ⟨_, IsQuasicategoryLeftAdjoint.restrict adj, isLeftExact_comp
    (ha.isLeftExact_right hJ.isInfinityTopos.admitsFiniteColimits_op) hL⟩

variable {R : presheaves C ⟶ presheaves (nerve C.HomotopyCategory)}

/-- The direct image `Shv(C) ⟶ Shv(N(hC))`, the restriction of `R` to sheaves. -/
@[expose] def siteDirectImage (hJ : IsSheafTopos J)
    (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R) :
    (sheavesOnSite J : SSet.{u + 1}) ⟶ (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :=
  Subcomplex.lift ((sheavesOnSite J).ι ≫ R) ((range_le_sheavesOnSite_iff_comp J hJ.isInfinityTopos
    hJ.isGeometricMorphism_ι hR).1 (Subfunctor.range_ι _).le)

theorem isGeometricMorphism_siteDirectImage (hJ : IsSheafTopos J)
    (hJ' : IsSheafTopos (nerveTopology J))
    (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R) :
    IsGeometricMorphism (siteDirectImage hJ hR) :=
  (hJ'.isGeometricMorphism_iff hJ.isInfinityTopos _).2 (by
    rw [siteDirectImage, Subcomplex.lift_ι]
    exact isGeometricMorphism_comp hJ.isGeometricMorphism_ι (isGeometricMorphism_of_restrict hR))

/-- **HTT Remark 7.2.1.16**, the universal property of the square of ∞-topoi
```
  Shv(C)    ⟶   P(C)
    |             |
    v             v
Shv(N(hC)) ⟶ P(N(hC)).
```
For every ∞-topos `Y` the functor `Fun_*(Y, -)` carries it to a strictly cartesian square of
∞-categories. The hypotheses `hJ` and `hJ'` are HTT Proposition 6.2.2.7. -/
theorem isPullback_geometricMorphisms_sheavesOnSite (hJ : IsSheafTopos J)
    (hJ' : IsSheafTopos (nerveTopology J))
    (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R) {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsPullback (directImagePostcomp Y hJ.isGeometricMorphism_ι)
      (directImagePostcomp Y (isGeometricMorphism_siteDirectImage hJ hJ' hR))
      (directImagePostcomp Y (isGeometricMorphism_of_restrict hR))
      (directImagePostcomp Y hJ'.isGeometricMorphism_ι) := by
  have hmono {X : SSet.{u + 1}} {A : X.Subcomplex} (h : IsGeometricMorphism A.ι) :
      Mono (directImagePostcomp Y h) := by
    have : Mono (directImagePostcomp Y h ≫ (geometricMorphisms Y X).ι) := by
      rw [directImagePostcomp_ι]
      infer_instance
    exact mono_of_mono _ (geometricMorphisms Y X).ι
  refine isPullback_of_exists_lift (hmono _) (hmono _)
    (directImagePostcomp_comm Y _ _ _ _ (Subcomplex.lift_ι _ _).symm) fun {T} a b hab ↦ ?_
  have ha (t : T _⦋0⦌) : Subcomplex.range (functorOfVertex (a.app (op ⦋0⦌) t).1) ≤
      sheavesOnSite J := by
    refine (range_directImagePostcomp_le_iff J hY hR _).1 ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hab (op ⦋0⦌)) t
    change (directImagePostcomp Y (isGeometricMorphism_of_restrict hR)).app (op ⦋0⦌)
      (a.app (op ⦋0⦌) t) = (directImagePostcomp Y hJ'.isGeometricMorphism_ι).app (op ⦋0⦌)
        (b.app (op ⦋0⦌) t) at h
    rw [h, functorOfVertex_directImagePostcomp]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  obtain ⟨l, hl⟩ := ihom_map_fullSubcategory_range_le _ (a ≫ (geometricMorphisms Y _).ι) ha
  change T ⟶ (ihom Y).obj (sheavesOnSite J : SSet.{u + 1}) at l
  change l ≫ (ihom Y).map (sheavesOnSite J).ι = _ at hl
  have hl' (t : T _⦋0⦌) : IsGeometricMorphism (functorOfVertex (l.app (op ⦋0⦌) t)) := by
    rw [hJ.isGeometricMorphism_iff hY, ← functorOfVertex_ihom_map]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) t
    change ((ihom Y).map _).app (op ⦋0⦌) (l.app (op ⦋0⦌) t) = (a.app (op ⦋0⦌) t).1 at h
    rw [h]
    exact (mem_fullSubcategory_obj_zero _ _).1 (a.app (op ⦋0⦌) t).2
  refine ⟨Subcomplex.lift l (range_le_fullSubcategory_of_vertices _ _ hl'), ?_⟩
  rw [← cancel_mono (geometricMorphisms Y _).ι, Category.assoc, directImagePostcomp_ι,
    ← Category.assoc]
  exact (congrArg (· ≫ (ihom Y).map (sheavesOnSite J).ι) (Subcomplex.lift_ι _ _)).trans hl

end Topoi

end

end HigherToposTheory.HomotopyCategorySheaves
