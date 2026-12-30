module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesConnectivity

/-!
# Presentable `n`-categories which are not essentially small

By [HTT Remark 6.4.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660) (April 9, 2017,
printed p. 642), a presentable `0`-category is essentially small, and this is typically false for
presentable `n`-categories with `n > 0`. The first sentence is
`isEssentiallySmallQuasicategory_of_isPresentableQuasicategory_zero` in
`HigherToposTheory.Chapter6.ZeroToposTheorem`. Here we prove the second one, for every finite
`n > 0`.

The simplest example is the category of sets: its nerve is a `1`-category, hence an `n`-category for
every `n ≥ 1`. For `n > 1` there is also the ∞-category of `(n - 1)`-truncated spaces, which is
equivalent to an `n`-category.

## Main statements

* `exists_isNCategory_isPresentable_not_isEssentiallySmall`: for every integer `n > 0` there is a
  presentable `n`-category which is not essentially small.
* `forall_isNCategory_isEssentiallySmall_iff`: all presentable `n`-categories are essentially small
  if and only if `n ≤ 0`. This is the whole remark.
* `isIndAccessible_and_admitsSmallColimits_nerve_type`,
  `not_isEssentiallySmallQuasicategory_nerve_type`: the example of the category of sets.
* `exists_isNCategory_equivalence_truncatedObjects_spaces`: the example of truncated spaces.
* `IsNTopos.isPresentableQuasicategory`: every `n`-topos is presentable.
* `not_isEssentiallySmallQuasicategory_of_functor_to_type`: the criterion for not being essentially
  small.

Presentable means accessible with small colimits. In the statements about HTT Remark 6.4.2.2
accessibility is `IsIndAccessible`, which is HTT Definition 5.4.2.1. By
`isPresentableQuasicategory_iff_isIndAccessible` this agrees with `IsPresentableQuasicategory`.

## The argument

Truncated presheaves form an accessible localization of presheaves, because they are closed under
filtered colimits, and an `n`-topos is an accessible localization of truncated presheaves. So
`n`-topoi are presentable by HTT Remark 5.5.1.6. In particular the ∞-category `τ≤k 𝒮` of
`k`-truncated spaces is presentable for `k ≥ -1`. For `k ≥ 0` it contains the discrete spaces, so
the functor `π₀` on its homotopy category takes values of every cardinality. For an essentially
small ∞-category the values of a functor to sets form a small collection up to bijection. Finally
`τ≤0 𝒮` is equivalent to the nerve of its homotopy category, which is the category of sets by `π₀`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### `n`-topoi are presentable -/

private theorem isSmallKappaContinuous_of_ofSize {C D : SSet.{u + 1}} {F : C ⟶ D}
    {κ : Cardinal.{u}} (h : IsKappaContinuousOfSize.{u} F κ) :
    IsSmallKappaContinuous.{u + 1, u, u} F κ :=
  ⟨⟨h.sourceQuasicategory, h.isRegular, h.exists_colimit⟩, h.targetQuasicategory,
    h.preserves_colimit⟩

/-- Let `X` be an ∞-topos whose `k`-truncated objects are closed under small filtered colimits, for
some `k ≥ -2`. Then `τ≤k X` is presentable. -/
private theorem isPresentableQuasicategory_truncatedObjects {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {k : ℤ} (hk : -2 ≤ k)
    (h : TruncatedClosedUnderFilteredColimits.{u} X k Cardinal.aleph0) :
    IsPresentableQuasicategory.{u, u + 1} (truncatedObjects k X : SSet.{u + 1}) := by
  have hP := hX.isPresentableQuasicategory
  have : X.Quasicategory := hX.quasicategory_ambient
  have : (truncatedObjects k X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := hX.isReflectiveSubcategory_truncated hk
  refine .of_isLocalizationFunctor_isSmallKappaContinuous hL (isFullyFaithful_fullSubcategory_ι _)
    hP (κ := Cardinal.aleph0) ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ d ↦ hP.2 d⟩,
      inferInstance, fun hK c hc ↦ ?_⟩
  have h' := h.isColimitDiagram_comp_ι hK (c ≫ L) (hL.isColimitDiagram_comp c hc) (hP.2 _)
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp h'

/-- **An `n`-topos is presentable.** For ∞-topoi this is
`IsInfinityTopos.isPresentableQuasicategory`. -/
theorem IsNTopos.isPresentableQuasicategory {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) : IsPresentableQuasicategory.{u, u + 1} X := by
  have := hX.quasicategory
  obtain ⟨C, _, L, R, adj, hR, -, κ, hκ⟩ := hX
  have := hκ.sourceQuasicategory
  have hT : IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) :=
    isInfinityTopos_of_iso_presheaves (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm
  exact .of_isLocalizationFunctor_isSmallKappaContinuous adj hR
    (isPresentableQuasicategory_truncatedObjects hT (by omega)
      (PresheafAmbient.truncatedClosedUnderFilteredColimits C _ _))
    (isSmallKappaContinuous_of_ofSize hκ)

/-! ### A criterion for not being essentially small -/

/-- An essentially small ∞-category does not have a functor to sets on its homotopy category which
takes values of every cardinality. -/
theorem not_isEssentiallySmallQuasicategory_of_functor_to_type {C : SSet.{v}} [C.Quasicategory]
    (F : C.HomotopyCategory ⥤ Type u)
    (hF : ∀ A : Type u, ∃ x : C _⦋0⦌, Nonempty (F.obj (.mk x) ≃ A)) :
    ¬ IsEssentiallySmallQuasicategory.{u} C := by
  rintro ⟨D, hD, _, f, hf⟩
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    f hf).isEquivalence_mapHomotopyCategory
  have : Small.{u} (D _⦋0⦌) := hD _
  refine not_small_cardinal.{u, u} (small_of_surjective
    (f := fun d : D _⦋0⦌ ↦ Cardinal.mk (F.obj ((mapHomotopyCategory f).obj (.mk d)))) fun c ↦ ?_)
  induction c using Cardinal.inductionOn with | _ A
  obtain ⟨x, ⟨e⟩⟩ := hF A
  let y := (mapHomotopyCategory f).objPreimage (.mk x)
  exact ⟨HomotopyCategory.objEquiv y, Cardinal.mk_congr
    ((F.mapIso ((mapHomotopyCategory f).objObjPreimageIso (.mk x))).toEquiv.trans e)⟩

/-- Essential smallness is invariant under equivalences. -/
private theorem isEssentiallySmallQuasicategory_of_equivalence {C D : SSet.{v}} {e : C ⟶ D}
    (he : SSet.categoricalEquivalences e) (hC : IsEssentiallySmallQuasicategory.{u} C) :
    IsEssentiallySmallQuasicategory.{u} D := by
  obtain ⟨K, hK, hq, f, hf⟩ := hC
  exact ⟨K, hK, hq, f ≫ e, SSet.categoricalEquivalences.comp_mem _ _ hf he⟩

/-! ### Truncated spaces -/

/-- For `k ≥ 0`, the ∞-category of `k`-truncated spaces is not essentially small. -/
theorem not_isEssentiallySmallQuasicategory_truncatedObjects_spaces {k : ℤ} (hk : 0 ≤ k) :
    ¬ IsEssentiallySmallQuasicategory.{u} (truncatedObjects k spaces.{u} : SSet.{u + 1}) := by
  have : (truncatedObjects k spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact not_isEssentiallySmallQuasicategory_of_functor_to_type
    (mapHomotopyCategory (truncatedObjects k spaces.{u}).ι ⋙ spacesπ₀) fun A ↦
      ⟨⟨spaces.ofKan (discreteKan A), (mem_fullSubcategory_obj_zero _ _).2
        ((isTruncatedObject_ofKan_discreteKan A).mono hk)⟩, ⟨π₀DiscreteKanEquiv A⟩⟩

/-- For `n > 0`, the ∞-category of `(n - 1)`-truncated spaces is equivalent to an `n`-category `X`
which is presentable and not essentially small. -/
theorem exists_isNCategory_equivalence_truncatedObjects_spaces {n : ℕ} (hn : 0 < n) :
    ∃ (X : SSet.{u + 1}) (f : X ⟶ (truncatedObjects ((n : ℤ) - 1) spaces.{u} : SSet.{u + 1})),
      IsNCategory n X ∧ SSet.categoricalEquivalences f ∧ IsIndAccessible.{u} X ∧
        AdmitsSmallColimits.{u, u + 1} X ∧ ¬ IsEssentiallySmallQuasicategory.{u} X := by
  have h := isInfinityTopos_spaces.{u}.isNTopos_truncatedObjects n
  have := h.quasicategory
  obtain ⟨X, f, hX, hf⟩ := h.exists_isNCategory
  have := hX.quasicategory
  have hP := isPresentableQuasicategory_iff_isIndAccessible.1
    ((isPresentableQuasicategory_iff_of_categoricalEquivalences hf.categoricalEquivalences).2
      h.isPresentableQuasicategory)
  exact ⟨X, f, hX, hf.categoricalEquivalences, hP.1, hP.2,
    fun hs ↦ not_isEssentiallySmallQuasicategory_truncatedObjects_spaces (by omega)
      (isEssentiallySmallQuasicategory_of_equivalence hf.categoricalEquivalences hs)⟩

/-! ### The category of sets -/

/-- A `0`-truncated space is equivalent to the discrete space of its path components. -/
private theorem exists_iso_discreteKan_of_isTruncatedObject {y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    ∃ A : Type u, Nonempty (HomotopyCategory.mk y ≅ .mk (spaces.ofKan (discreteKan A))) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, spaces.ofKan Y = y := ⟨_, spaces.ofKan_vertexEquiv y⟩
  have : Y.obj.KanComplex := Y.property
  have h := isHomotopyTruncated_zero_iff_componentLabel.1
    ((isTruncatedObject_spaces_iff 0 Y.obj).1 hy)
  let f : Y ⟶ discreteKan (π₀ Y.obj) := ObjectProperty.homMk (componentLabel Y.obj)
  have := isIso_homMk_spacesEdgeOfHom f h
  exact ⟨_, ⟨asIso (homMk (spacesEdgeOfHom f))⟩⟩

/-- Morphisms to a `0`-truncated space are the maps on path components. -/
private theorem bijective_spacesπ₀_map_of_isTruncatedObject_zero {x y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    Function.Bijective fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦ spacesπ₀.map f := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_discreteKan_of_isTruncatedObject hy
  have h₁ : Function.Bijective fun f : HomotopyCategory.mk x ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) ↦ spacesπ₀.map f := by
    constructor
    · intro f g h
      exact (bijective_spacesπ₀_map rfl).1 (funext fun c ↦ ConcreteCategory.congr_hom h c)
    · intro φ
      obtain ⟨f, hf⟩ := (bijective_spacesπ₀_map (x := x) (A := A) rfl).2 fun c ↦ φ c
      exact ⟨f, by ext c; exact congrFun hf c⟩
  have h₂ := h₁.comp ((Iso.refl _).homCongr e).bijective
  refine (Function.Bijective.of_comp_iff'
    ((Iso.refl _).homCongr (spacesπ₀.mapIso e)).bijective _).1 ?_
  convert h₂ using 1
  funext f
  simp [Iso.homCongr_apply]

/-- The ∞-category of `0`-truncated spaces. -/
private abbrev ZeroTruncatedSpaces : SSet.{u + 1} := (truncatedObjects 0 spaces.{u}).toSSet

private instance : ZeroTruncatedSpaces.{u}.Quasicategory := fullSubcategory_quasicategory _

/-- The path components of a `0`-truncated space. -/
private def zeroTruncatedSpacesπ₀ : ZeroTruncatedSpaces.{u}.HomotopyCategory ⥤ Type u :=
  mapHomotopyCategory (truncatedObjects 0 spaces.{u}).ι ⋙ spacesπ₀

/-- The homotopy category of `0`-truncated spaces is the category of sets. -/
private instance : zeroTruncatedSpacesπ₀.{u}.IsEquivalence := by
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 spaces.{u})).ordinary
  have hff : zeroTruncatedSpacesπ₀.{u}.FullyFaithful :=
    ((Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun X Y ↦
      (bijective_spacesπ₀_map_of_isTruncatedObject_zero
        (isTruncatedObject_val (HomotopyCategory.objEquiv Y))).comp (hι.map_bijective X Y)).some
  refine ⟨hff.faithful, hff.full, ⟨fun A ↦ ?_⟩⟩
  exact ⟨.mk ⟨spaces.ofKan (discreteKan A), (mem_fullSubcategory_obj_zero _ _).2
    (isTruncatedObject_ofKan_discreteKan A)⟩, ⟨(π₀DiscreteKanEquiv A).toIso⟩⟩

/-- An equivalence of ordinary categories in different universes gives an equivalence of nerves. -/
private theorem exists_categoricalEquivalences_nerve_of_equivalence {A B : Type (u + 1)}
    [Category.{u + 1} A] [Category.{u} B] (e : A ≌ B) :
    ∃ f : (nerve A : SSet.{u + 1}) ⟶ nerve B, SSet.categoricalEquivalences f := by
  let F : A ⥤ AsSmall.{u + 1} B := e.functor ⋙ AsSmall.up
  have : (AsSmall.up : B ⥤ AsSmall.{u + 1} B).IsEquivalence := AsSmall.equiv.isEquivalence_functor
  have : F.IsEquivalence := inferInstance
  let i : (nerve (AsSmall.{u + 1} B) : SSet.{u + 1}) ≅ nerve B :=
    { hom := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.down : ComposableArrows _ _) }
      inv := { app := fun _ ↦ ↾fun x ↦ (x ⋙ AsSmall.up : ComposableArrows _ _) }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have hF : SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
    refine (SimplicialMap.isGeometricEquivalence_iff _).2
      ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ⟨fun Y ↦ ?_⟩⟩
    obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (HomotopyCategory.objEquiv Y)
    obtain rfl : HomotopyCategory.mk (nerveVertex b) = Y := congrArg HomotopyCategory.mk hb
    let j := F.objObjPreimageIso b
    refine ⟨.mk (nerveVertex (F.objPreimage b)),
      ⟨eqToIso (congrArg HomotopyCategory.mk (nerveMap_app_mk₀ F _)) ≪≫
        ⟨homMk (nerve.edgeMk j.hom), homMk (nerve.edgeMk j.inv), ?_, ?_⟩⟩⟩
    · exact (HomotopyCategory.homMk_comp_homMk ((nerve.nonempty_compStruct_iff _ _ (𝟙 _)).2
        j.hom_inv_id).some).trans ((congrArg homMk (nerve.edgeMk_id _)).trans
          (HomotopyCategory.homMk_id _))
    · exact (HomotopyCategory.homMk_comp_homMk ((nerve.nonempty_compStruct_iff _ _ (𝟙 _)).2
        j.inv_hom_id).some).trans ((congrArg homMk (nerve.edgeMk_id _)).trans
          (HomotopyCategory.homMk_id _))
  have : IsIso i.hom := i.isIso_hom
  exact ⟨nerveMap F ≫ i.hom, SSet.categoricalEquivalences.comp_mem _ _ hF.categoricalEquivalences
    (categoricalEquivalences.of_isIso _)⟩

/-- **The category of sets.** The nerve of the category of sets is equivalent to the ∞-category of
`0`-truncated spaces. -/
theorem exists_categoricalEquivalences_truncatedObjects_zero_spaces_nerve_type :
    ∃ f : (truncatedObjects 0 spaces.{u} : SSet.{u + 1}) ⟶ nerve (Type u),
      SSet.categoricalEquivalences f := by
  obtain ⟨f, hf⟩ := exists_categoricalEquivalences_nerve_of_equivalence
    zeroTruncatedSpacesπ₀.{u}.asEquivalence
  exact ⟨_, SSet.categoricalEquivalences.comp_mem _ _
    (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit spaces.{u}).categoricalEquivalences
      hf⟩

/-- **The nerve of the category of sets is presentable.** -/
theorem isPresentableQuasicategory_nerve_type :
    IsPresentableQuasicategory.{u, u + 1} (nerve (Type u)) := by
  obtain ⟨f, hf⟩ := exists_categoricalEquivalences_truncatedObjects_zero_spaces_nerve_type.{u}
  exact .of_categoricalEquivalences hf
    (isInfinityTopos_spaces.{u}.isNTopos_truncatedObjects 1).isPresentableQuasicategory

/-- The nerve of the category of sets is accessible in the sense of HTT Definition 5.4.2.1 and has
small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_nerve_type :
    IsIndAccessible.{u} (nerve (Type u)) ∧ AdmitsSmallColimits.{u, u + 1} (nerve (Type u)) :=
  isPresentableQuasicategory_iff_isIndAccessible.1 isPresentableQuasicategory_nerve_type

/-- The nerve of the category of sets is not essentially small. -/
theorem not_isEssentiallySmallQuasicategory_nerve_type :
    ¬ IsEssentiallySmallQuasicategory.{u} (nerve (Type u)) := fun h ↦ by
  obtain ⟨f, hf⟩ := exists_categoricalEquivalences_truncatedObjects_zero_spaces_nerve_type.{u}
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact not_isEssentiallySmallQuasicategory_truncatedObjects_spaces le_rfl
    (isEssentiallySmallQuasicategory_of_equivalence
      ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩) h)

/-! ### HTT Remark 6.4.2.2 -/

/-- **HTT Remark 6.4.2.2, second sentence.** For every `n > 0` there is a presentable `n`-category
which is not essentially small, namely the nerve of the category of sets. -/
theorem exists_isNCategory_isPresentable_not_isEssentiallySmall {n : ℤ} (hn : 0 < n) :
    ∃ X : SSet.{u + 1}, IsNCategory n X ∧ IsIndAccessible.{u} X ∧
      AdmitsSmallColimits.{u, u + 1} X ∧ ¬ IsEssentiallySmallQuasicategory.{u} X :=
  ⟨nerve (Type u), (isNCategory_one_nerve _).of_le hn,
    isIndAccessible_and_admitsSmallColimits_nerve_type.1,
    isIndAccessible_and_admitsSmallColimits_nerve_type.2,
    not_isEssentiallySmallQuasicategory_nerve_type⟩

/-- **HTT Remark 6.4.2.2.** Every presentable `n`-category is essentially small if and only if
`n ≤ 0`. -/
theorem forall_isNCategory_isEssentiallySmall_iff {n : ℤ} :
    (∀ X : SSet.{u + 1}, IsNCategory n X → IsIndAccessible.{u} X →
      AdmitsSmallColimits.{u, u + 1} X → IsEssentiallySmallQuasicategory.{u} X) ↔ n ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun hn X hX h₁ h₂ ↦ ?_⟩
  · by_contra! hn
    obtain ⟨X, hX, h₁, h₂, hs⟩ := exists_isNCategory_isPresentable_not_isEssentiallySmall.{u} hn
    exact hs (h X hX h₁ h₂)
  · have := hX.quasicategory
    exact isEssentiallySmallQuasicategory_of_isPresentableQuasicategory_zero (hX.of_le hn)
      (isPresentableQuasicategory_iff_isIndAccessible.2 ⟨h₁, h₂⟩)

end

end HigherToposTheory
