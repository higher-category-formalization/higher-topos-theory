module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.OneTopoi

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.DiscretePresheaves
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects

/-!
# Geometric morphisms between `1`-topoi

Let `X` and `Y` be `1`-topoi. Then `X` and `Y` are equivalent to the nerves of the ordinary topoi
`hX` and `hY`, and the ∞-category `Fun_*(X, Y)` of geometric morphisms is equivalent to the nerve of
the category of geometric morphisms from `hX` to `hY`. This is
[HTT Remark 6.4.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=672).

**Conventions.** `Fun_*(X, Y)` is a full subcategory of `Fun(X, Y)`, and its objects are the direct
image functors `f_* : X ⟶ Y`. So a morphism from `f_*` to `g_*` in the ordinary category
`OrdinaryGeometricMorphisms` has to be a natural transformation `f_* ⟶ g_*` of direct images. By
adjunction this is a natural transformation `g^* ⟶ f^*` of inverse images. Many texts take the
transformations `f^* ⟶ g^*` as morphisms, and their category is the opposite of this one.

The equivalence is induced by the functor `Fun(X, Y) ⟶ N(hX ⥤ hY)` which sends `g` to `hg`.

## Main results

- `OrdinaryGeometricMorphisms`: the category of geometric morphisms between two categories.
- `ordinaryGeometricMorphismsCongr`: its invariance under equivalences.
- `isGeometricPushforward_nerveMap_iff` and `isGeometricPushforward_iff_mapHomotopyCategory`: the
  comparison of the objects.
- `exists_nerve_ordinaryGeometricMorphisms_iso`: for nerves of categories the comparison is an
  isomorphism.
- `IsNTopos.exists_geometricMorphisms_equivalence_homotopyCategory`: Remark 6.4.5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u v w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace HigherToposTheory

noncomputable section

/-! ### Ordinary geometric morphisms -/

/-- `G : A ⥤ B` is the direct image functor of a geometric morphism from `A` to `B`: it has a left
adjoint which preserves finite limits. -/
@[expose] def IsOrdinaryGeometricPushforward {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
    [Category.{v₂} B] (G : A ⥤ B) : Prop :=
  ∃ F : B ⥤ A, Nonempty (F ⊣ G) ∧ PreservesFiniteLimits F

/-- **The category of geometric morphisms from `A` to `B`.** The objects are the direct image
functors `f_* : A ⥤ B`, and the morphisms from `f_*` to `g_*` are the natural transformations
`f_* ⟶ g_*`. They correspond to the natural transformations `g^* ⟶ f^*` of inverse image
functors. -/
abbrev OrdinaryGeometricMorphisms (A : Type u₁) [Category.{v₁} A] (B : Type u₂)
    [Category.{v₂} B] :=
  ObjectProperty.FullSubcategory fun G : A ⥤ B ↦ IsOrdinaryGeometricPushforward G

section Ordinary

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {G G' : A ⥤ B}

/-- Being a direct image functor is invariant under isomorphism of functors. -/
theorem IsOrdinaryGeometricPushforward.of_iso (h : IsOrdinaryGeometricPushforward G)
    (e : G ≅ G') : IsOrdinaryGeometricPushforward G' :=
  have ⟨F, ⟨adj⟩, hF⟩ := h
  ⟨F, ⟨adj.ofNatIsoRight e⟩, hF⟩

/-- An equivalence of categories is a direct image functor. -/
theorem IsOrdinaryGeometricPushforward.of_isEquivalence (G : A ⥤ B) [G.IsEquivalence] :
    IsOrdinaryGeometricPushforward G :=
  ⟨G.inv, ⟨G.asEquivalence.symm.toAdjunction⟩, inferInstance⟩

/-- Direct image functors compose. -/
theorem IsOrdinaryGeometricPushforward.comp {C : Type u₃} [Category.{v₃} C] {H : B ⥤ C}
    (hG : IsOrdinaryGeometricPushforward G) (hH : IsOrdinaryGeometricPushforward H) :
    IsOrdinaryGeometricPushforward (G ⋙ H) :=
  have ⟨F, ⟨adj⟩, _⟩ := hG
  have ⟨F', ⟨adj'⟩, _⟩ := hH
  ⟨F' ⋙ F, ⟨adj'.comp adj⟩, inferInstance⟩

/-- The category of geometric morphisms is invariant under equivalences of both categories. -/
def ordinaryGeometricMorphismsCongr {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄}
    [Category.{v₄} B'] (a : A ≌ A') (b : B ≌ B') :
    OrdinaryGeometricMorphisms A B ≌ OrdinaryGeometricMorphisms A' B' :=
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun G : A' ⥤ B' ↦ IsOrdinaryGeometricPushforward G := ⟨fun e h ↦ h.of_iso e⟩
  (a.congrLeft.trans b.congrRight).congrFullSubcategory <| by
    ext G
    change IsOrdinaryGeometricPushforward ((a.inverse ⋙ G) ⋙ b.functor) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦
      ((IsOrdinaryGeometricPushforward.of_isEquivalence _).comp h).comp (.of_isEquivalence _)⟩
    refine (((IsOrdinaryGeometricPushforward.of_isEquivalence a.functor).comp h).comp
      (.of_isEquivalence b.inverse)).of_iso ?_
    exact Functor.isoWhiskerRight (Functor.isoWhiskerRight a.unitIso.symm G) (b.functor ⋙ b.inverse)
      ≪≫ Functor.isoWhiskerLeft G b.unitIso.symm

end Ordinary

/-- **Geometric morphisms between nerves.** `N(G)` has a left exact left adjoint if and only if `G`
has a left adjoint which preserves finite limits. -/
theorem isGeometricPushforward_nerveMap_iff {A B : Type w} [SmallCategory A] [SmallCategory B]
    [HasFiniteLimits B] {G : A ⥤ B} :
    IsGeometricPushforward (nerveMap G) ↔ IsOrdinaryGeometricPushforward G := by
  constructor
  · rintro ⟨f, hf, hex⟩
    rw [← nerveMap_nerveFunctorPreimage f] at hf hex
    exact ⟨_, isQuasicategoryLeftAdjoint_nerveMap_iff.1 hf,
      isLeftExact_nerveMap_iff_preservesFiniteLimits.1 hex⟩
  · rintro ⟨F, hF, hex⟩
    exact ⟨nerveMap F, isQuasicategoryLeftAdjoint_nerveMap_iff.2 hF,
      isLeftExact_nerveMap_iff_preservesFiniteLimits.2 hex⟩

/-! ### Nerves of full subcategories -/

section FullSubcategory

variable {E : Type w} [SmallCategory E] (P : ObjectProperty E)

/-- The full subcategory of `N(E)` spanned by the objects with property `P`. -/
private abbrev nerveFull : (nerve E).Subcomplex :=
  fullSubcategory (nerve E) fun x ↦ P (nerveEquiv (HomotopyCategory.objEquiv x))

/-- The comparison of the nerve of a full subcategory with the full subcategory of the nerve. -/
private def nerveFullComparison : nerve P.FullSubcategory ⟶ (nerveFull P).toSSet :=
  Subcomplex.lift (nerveMap P.ι) (range_le_fullSubcategory_of_vertices _ _ fun x ↦
    (nerveEquiv x).property)

private instance : IsIso (nerveFullComparison P) := by
  have h : ∀ n, IsIso ((nerveFullComparison P).app n) := by
    rintro ⟨⟨n⟩⟩
    refine (isIso_iff_bijective _).2 ⟨fun F F' h ↦ ?_, fun x ↦ ?_⟩
    · have h' : F ⋙ P.ι = F' ⋙ P.ι := congrArg Subtype.val h
      have key {K K' : Fin (n + 1) ⥤ E} (hK : ∀ i, P (K.obj i)) (hK' : ∀ i, P (K'.obj i))
          (e : K = K') : P.lift K hK = P.lift K' hK' := by
        subst e
        rfl
      exact key (fun i ↦ (F.obj i).property) (fun i ↦ (F'.obj i).property) h'
    · have hx := (mem_fullSubcategory_obj _ _).1 x.property
      refine ⟨P.lift x.val fun i ↦ ?_, Subtype.ext rfl⟩
      exact hx (SimplexCategory.const _ _ i)
  exact NatIso.isIso_of_isIso_app _

end FullSubcategory

/-! ### The comparison -/

section Comparison

variable {X Y : SSet.{w}}

/-- The canonical functor `X ⟶ N(hX)`. -/
private abbrev toNerve (X : SSet.{w}) : X ⟶ nerve X.HomotopyCategory :=
  nerveAdjunction.unit.app X

/-- `N(hX ⥤ hY) ≅ Fun(X, N(hY))`. -/
private def ihomNerveIso (X Y : SSet.{w}) :
    nerve (X.HomotopyCategory ⥤ Y.HomotopyCategory) ≅ (ihom X).obj (nerve Y.HomotopyCategory) :=
  have : IsIso ((pre (toNerve X)).app (nerve Y.HomotopyCategory)) :=
    isIso_pre_nerveAdjunction_unit X Y.HomotopyCategory
  nerveFunctorCategoryIso X.HomotopyCategory Y.HomotopyCategory ≪≫
    asIso ((pre (toNerve X)).app (nerve Y.HomotopyCategory))

private theorem ihomNerveIso_vertex (G : X.HomotopyCategory ⥤ Y.HomotopyCategory) :
    (ihomNerveIso X Y).hom.app (op ⦋0⦌) (nerveEquiv.symm G) =
      functionSpaceVertexEquiv X _ (toNerve X ≫ nerveMap G) :=
  (congrArg (((pre (toNerve X)).app (nerve Y.HomotopyCategory)).app (op ⦋0⦌))
    ((Equiv.symm_apply_eq _).1 (nerveFunctorCategoryComparison_vertex G))).trans
      (functionSpaceVertexEquiv_pre _ _)

/-- The functor `Fun(X, Y) ⟶ N(hX ⥤ hY)`. -/
private def homotopyFunctor (X Y : SSet.{w}) :
    (ihom X).obj Y ⟶ nerve (X.HomotopyCategory ⥤ Y.HomotopyCategory) :=
  (ihom X).map (toNerve Y) ≫ (ihomNerveIso X Y).inv

private theorem homotopyFunctor_vertex (g : X ⟶ Y) :
    (homotopyFunctor X Y).app (op ⦋0⦌) (functionSpaceVertexEquiv X Y g) =
      nerveEquiv.symm (mapHomotopyCategory g) := by
  have h₁ : ((ihom X).map (toNerve Y)).app (op ⦋0⦌) (functionSpaceVertexEquiv X Y g) =
      (ihomNerveIso X Y).hom.app (op ⦋0⦌) (nerveEquiv.symm (mapHomotopyCategory g)) := by
    rw [ihomNerveIso_vertex, functionSpaceVertexEquiv_post]
    exact congrArg _ (nerveAdjunction.unit.naturality g)
  exact (congrArg ((ihomNerveIso X Y).inv.app (op ⦋0⦌)) h₁).trans
    (ConcreteCategory.congr_hom ((ihomNerveIso X Y).hom_inv_id_app (op ⦋0⦌)) _)

private theorem categoricalEquivalences_homotopyFunctor [Y.Quasicategory]
    (hY : categoricalEquivalences (nerveAdjunction.unit.app Y)) :
    categoricalEquivalences (homotopyFunctor X Y) :=
  categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.ihom_map (f := toNerve Y) hY X)
    (categoricalEquivalences.of_isIso _)

variable [X.Quasicategory] [Y.Quasicategory]

private theorem IsGeometricPushforward.of_areHomotopic {g g' : X ⟶ Y}
    (hg : IsGeometricPushforward g) (h : AreHomotopic g g') : IsGeometricPushforward g' :=
  have ⟨f, hf, hex⟩ := hg
  ⟨f, hf.of_areHomotopic_right h, hex⟩

/-- **Geometric morphisms and homotopy categories.** Let `X` and `Y` be equivalent to the nerves of
their homotopy categories. Then `g : X ⟶ Y` has a left exact left adjoint if and only if `hg` has a
left adjoint which preserves finite limits. -/
theorem isGeometricPushforward_iff_mapHomotopyCategory
    (hX : categoricalEquivalences (nerveAdjunction.unit.app X))
    (hY : categoricalEquivalences (nerveAdjunction.unit.app Y))
    [HasFiniteLimits Y.HomotopyCategory] (g : X ⟶ Y) :
    IsGeometricPushforward g ↔ IsOrdinaryGeometricPushforward (mapHomotopyCategory g) := by
  let uX := toNerve X
  let uY := toNerve Y
  replace hX : categoricalEquivalences uX := hX
  replace hY : categoricalEquivalences uY := hY
  have hnat : g ≫ uY = uX ≫ nerveMap (mapHomotopyCategory g) := nerveAdjunction.unit.naturality g
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse uX).1 hX
  obtain ⟨t, h₃, h₄⟩ := (categoricalEquivalences_iff_exists_inverse uY).1 hY
  have hs := (categoricalEquivalences_iff_exists_inverse s).2 ⟨uX, h₂, h₁⟩
  have ht := (categoricalEquivalences_iff_exists_inverse t).2 ⟨uY, h₄, h₃⟩
  have h₂' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  have h₃' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₃
  rw [← isGeometricPushforward_nerveMap_iff]
  constructor
  · intro hg
    refine IsGeometricPushforward.of_areHomotopic
      ((isGeometricPushforward_of_categoricalEquivalences hs).comp
        (hg.comp (isGeometricPushforward_of_categoricalEquivalences hY))) ?_
    have h := h₂'.comp_right (nerveMap (mapHomotopyCategory g))
    rw [Category.assoc, Category.id_comp, ← hnat] at h
    exact h
  · intro hg
    refine IsGeometricPushforward.of_areHomotopic
      ((isGeometricPushforward_of_categoricalEquivalences hX).comp
        (hg.comp (isGeometricPushforward_of_categoricalEquivalences ht))) ?_
    have h := h₃'.comp_left g
    rw [← Category.assoc, Category.comp_id, hnat, Category.assoc] at h
    exact h

/-- **Geometric morphisms between nerves of ordinary categories.** Let `X` and `Y` be ∞-categories
equivalent to the nerves of their homotopy categories, and let `hY` have finite limits. Then
`g ↦ hg` is an equivalence from `Fun_*(X, Y)` to the nerve of the category of geometric morphisms
from `hX` to `hY`. -/
theorem exists_geometricMorphisms_equivalence_homotopyCategory
    (hX : categoricalEquivalences (nerveAdjunction.unit.app X))
    (hY : categoricalEquivalences (nerveAdjunction.unit.app Y))
    [HasFiniteLimits Y.HomotopyCategory] :
    ∃ θ : (geometricMorphisms X Y : SSet.{w}) ⟶
        nerve (OrdinaryGeometricMorphisms X.HomotopyCategory Y.HomotopyCategory),
      categoricalEquivalences θ ∧ ∀ x : (geometricMorphisms X Y : SSet.{w}) _⦋0⦌,
        (nerveEquiv (θ.app (op ⦋0⦌) x)).obj =
          mapHomotopyCategory ((functionSpaceVertexEquiv X Y).symm x.val) := by
  let P : ObjectProperty (X.HomotopyCategory ⥤ Y.HomotopyCategory) :=
    fun G ↦ IsOrdinaryGeometricPushforward G
  let Φ := homotopyFunctor X Y
  have : ((ihom X).obj Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  have hΦ (x : ((ihom X).obj Y) _⦋0⦌) : nerveEquiv (Φ.app (op ⦋0⦌) x) =
      mapHomotopyCategory ((functionSpaceVertexEquiv X Y).symm x) := by
    obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv X Y).surjective x
    rw [homotopyFunctor_vertex, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hP (g : X ⟶ Y) := isGeometricPushforward_iff_mapHomotopyCategory hX hY g
  let ψ : (geometricMorphisms X Y : SSet.{w}) ⟶ (nerveFull P).toSSet :=
    Subcomplex.lift ((geometricMorphisms X Y).ι ≫ Φ)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        change P (nerveEquiv (Φ.app (op ⦋0⦌) x.val))
        rw [hΦ]
        exact (hP _).1 (isGeometricPushforward_vertex x))
  have hψ : ψ ≫ (nerveFull P).ι = (geometricMorphisms X Y).ι ≫ Φ := Subcomplex.lift_ι _ _
  have hΦe := (SimplicialMap.isGeometricEquivalence_iff Φ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_homotopyFunctor hY))
  have hψe : categoricalEquivalences ψ := by
    refine categoricalEquivalences_of_isFullyFaithful
      (isFullyFaithful_restrict_fullSubcategories hΦe.1 hψ) ⟨fun y ↦ ?_⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      have hy : P (nerveEquiv y.val) := (mem_fullSubcategory_obj_zero _ _).1 y.property
      obtain ⟨x, ⟨i⟩⟩ := hΦe.2.mem_essImage (HomotopyCategory.mk y.val)
      induction x using HomotopyCategory.rec with
      | mk x =>
      have i' : nerveEquiv (Φ.app (op ⦋0⦌) x) ≅ nerveEquiv y.val :=
        eqToIso (homotopyCategoryNerveEquivalence_functor_obj _).symm ≪≫
          (homotopyCategoryNerveEquivalence _).functor.mapIso i ≪≫
            eqToIso (homotopyCategoryNerveEquivalence_functor_obj _)
      have hx : IsGeometricPushforward ((functionSpaceVertexEquiv X Y).symm x) :=
        (hP _).2 (IsOrdinaryGeometricPushforward.of_iso hy (i'.symm ≪≫ eqToIso (hΦ x)))
      let x' : (geometricMorphisms X Y : SSet.{w}) _⦋0⦌ :=
        ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
        fun z : (nerve (X.HomotopyCategory ⥤ Y.HomotopyCategory)).HomotopyCategory ↦
          P (nerveEquiv (HomotopyCategory.objEquiv z))).ordinary
      exact ⟨HomotopyCategory.mk x', ⟨ff.preimageIso i⟩⟩
  refine ⟨ψ ≫ inv (nerveFullComparison P), categoricalEquivalences.comp_mem _ _ hψe
    (categoricalEquivalences.of_isIso _), fun x ↦ ?_⟩
  have h : (ψ ≫ inv (nerveFullComparison P)) ≫ nerveFullComparison P = ψ := by simp
  exact (congrArg (fun k ↦ nerveEquiv (k.app (op ⦋0⦌) x).val) h).trans (hΦ x.val)

end Comparison

/-! ### Geometric morphisms between nerves -/

section Nerves

variable (A B : Type w) [SmallCategory A] [SmallCategory B] [HasFiniteLimits B]

/-- **Geometric morphisms between nerves.** The isomorphism `N(A ⥤ B) ≅ Fun(N(A), N(B))` restricts
to an isomorphism from the nerve of the category of geometric morphisms from `A` to `B` to
`Fun_*(N(A), N(B))`. -/
theorem exists_nerve_ordinaryGeometricMorphisms_iso :
    ∃ Θ : nerve (OrdinaryGeometricMorphisms A B) ≅
        (geometricMorphisms (nerve A) (nerve B) : SSet.{w}),
      ∀ G : OrdinaryGeometricMorphisms A B,
        (functionSpaceVertexEquiv (nerve A) (nerve B)).symm
          (Θ.hom.app (op ⦋0⦌) (nerveEquiv.symm G)).val = nerveMap G.obj := by
  let P : ObjectProperty (A ⥤ B) := fun G ↦ IsOrdinaryGeometricPushforward G
  let Φ := nerveFunctorCategoryIso A B
  have hΦ (G : A ⥤ B) : Φ.hom.app (op ⦋0⦌) (nerveEquiv.symm G) =
      functionSpaceVertexEquiv _ _ (nerveMap G) :=
    (Equiv.symm_apply_eq _).1 (nerveFunctorCategoryComparison_vertex G)
  have hΦ' (g : nerve A ⟶ nerve B) : Φ.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g) =
      nerveEquiv.symm (nerveFunctorPreimage g) := by
    conv_lhs => rw [← nerveMap_nerveFunctorPreimage g, ← hΦ]
    exact ConcreteCategory.congr_hom (Φ.hom_inv_id_app (op ⦋0⦌)) _
  let a : (nerveFull P).toSSet ⟶ (geometricMorphisms (nerve A) (nerve B) : SSet.{w}) :=
    Subcomplex.lift ((nerveFull P).ι ≫ Φ.hom) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨x, hx⟩ := x
      obtain ⟨G, rfl⟩ := nerveEquiv.symm.surjective x
      change IsGeometricPushforward ((functionSpaceVertexEquiv _ _).symm
        (Φ.hom.app (op ⦋0⦌) (nerveEquiv.symm G)))
      rw [hΦ, Equiv.symm_apply_apply]
      exact isGeometricPushforward_nerveMap_iff.2 ((mem_fullSubcategory_obj_zero _ _).1 hx))
  let b : (geometricMorphisms (nerve A) (nerve B) : SSet.{w}) ⟶ (nerveFull P).toSSet :=
    Subcomplex.lift ((geometricMorphisms (nerve A) (nerve B)).ι ≫ Φ.inv)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        obtain ⟨x, hx⟩ := x
        obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
        change P (nerveEquiv (Φ.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g)))
        rw [hΦ', Equiv.apply_symm_apply]
        refine isGeometricPushforward_nerveMap_iff.1 ?_
        rw [nerveMap_nerveFunctorPreimage]
        exact (functionSpaceVertexEquiv_mem_geometricMorphisms g).1 hx)
  have ha : a ≫ (geometricMorphisms (nerve A) (nerve B)).ι = (nerveFull P).ι ≫ Φ.hom :=
    Subcomplex.lift_ι _ _
  have hb : b ≫ (nerveFull P).ι = (geometricMorphisms (nerve A) (nerve B)).ι ≫ Φ.inv :=
    Subcomplex.lift_ι _ _
  let e : (nerveFull P).toSSet ≅ (geometricMorphisms (nerve A) (nerve B) : SSet.{w}) :=
    { hom := a
      inv := b
      hom_inv_id := by
        apply (cancel_mono (nerveFull P).ι).1
        rw [Category.assoc, hb, reassoc_of% ha, Φ.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (geometricMorphisms (nerve A) (nerve B)).ι).1
        rw [Category.assoc, ha, reassoc_of% hb, Φ.inv_hom_id, Category.comp_id, Category.id_comp] }
  exact ⟨asIso (nerveFullComparison P) ≪≫ e, fun G ↦ (Equiv.symm_apply_eq _).2 (hΦ G.obj)⟩

end Nerves

/-! ### `1`-topoi -/

/-- An ordinary topos has finite limits. -/
theorem IsOrdinaryTopos.hasFiniteLimits {T : Type u₁} [Category.{v₁} T]
    (h : IsOrdinaryTopos.{u} T) : HasFiniteLimits T := by
  obtain ⟨C₀, _, J, ⟨e⟩⟩ := isOrdinaryTopos_iff_isEquivSheafCategory.1 h
  exact ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩

/-- **HTT Remark 6.4.5.2.** Let `X` and `Y` be `1`-topoi. Then `g_* ↦ h(g_*)` is an equivalence from
the ∞-category `Fun_*(X, Y)` of geometric morphisms to the nerve of the category of geometric
morphisms between the ordinary topoi `hX` and `hY`. -/
theorem IsNTopos.exists_geometricMorphisms_equivalence_homotopyCategory
    {X Y : SSet.{max (u + 1) v}} (hX : IsNTopos.{u, v} 1 X) (hY : IsNTopos.{u, v} 1 Y) :
    ∃ θ : (geometricMorphisms X Y : SSet.{max (u + 1) v}) ⟶
        nerve (OrdinaryGeometricMorphisms X.HomotopyCategory Y.HomotopyCategory),
      categoricalEquivalences θ ∧
        ∀ x : (geometricMorphisms X Y : SSet.{max (u + 1) v}) _⦋0⦌,
          (nerveEquiv (θ.app (op ⦋0⦌) x)).obj =
            mapHomotopyCategory ((functionSpaceVertexEquiv X Y).symm x.val) := by
  have := hX.quasicategory
  have := hY.quasicategory
  have := (IsNTopos.isOrdinaryTopos_homotopyCategory.{u, v} hY).hasFiniteLimits
  exact HigherToposTheory.exists_geometricMorphisms_equivalence_homotopyCategory
    (IsNTopos.categoricalEquivalences_nerveUnit.{u, v} hX)
    (IsNTopos.categoricalEquivalences_nerveUnit.{u, v} hY)

end

end HigherToposTheory
