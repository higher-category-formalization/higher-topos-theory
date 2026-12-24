module

public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.OrdinaryToposCharacterization

import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.DiscretePresheaves
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import Mathlib.CategoryTheory.Presentable.Uniformization
import all HigherToposTheory.Chapter6.NTopoi

/-!
# `1`-topoi and ordinary topoi

An ∞-category is a `1`-topos if and only if it is equivalent to the nerve of an ordinary
Grothendieck topos. This is
[HTT Remark 6.4.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657), which the source
deduces from condition (B) of
[HTT Proposition 6.1.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=546).

The argument compares two kinds of localizations. The ∞-category `𝒫_{≤0}(C)` of presheaves of sets
is the nerve of the category of functors `h(Cᵒᵖ) ⥤ Type u`, by
`exists_categoricalEquivalence_truncatedPresheaves_nerve`. Functors between nerves are nerves of
ordinary functors, and adjunctions, full faithfulness and left exactness mean the same for both. So
a left exact localization of `𝒫_{≤0}(C)` whose target is the nerve of `T` is a left exact
localization of an ordinary category of presheaves with target `T`.

A `1`-topos is in addition an accessible localization, and condition (B) does not ask for this. The
converse therefore needs an argument. Let `L ⊣ R` be a left exact localization of presheaves of sets
on a small category, with target `T`. The value of `R` at `c` is represented by `L (y c)`. As `T` is
presentable, there is one regular cardinal `κ` for which all `L (y c)` are `κ`-presentable, and then
`L ⋙ R` preserves `κ`-filtered colimits.

## Main results

- `isNTopos_one_iff`: Remark 6.4.1.3.
- `isNTopos_one_iff_homotopyCategory`: `X` is a `1`-topos if and only if `X ⟶ N(hX)` is an
  equivalence and `hX` is an ordinary topos.
- `isNTopos_one_nerve_iff`, `isNTopos_one_nerve_asSmall_iff`: the nerve of a category `T` is a
  `1`-topos if and only if `T` is an ordinary topos. The second statement allows arbitrary
  universes.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v w z

namespace HigherToposTheory

noncomputable section

/-! ### Accessibility of ordinary localizations -/

section Accessible

variable {T : Type (max u v)} [SmallCategory T] {C₀ : Type u} [SmallCategory C₀]
  {L : (C₀ᵒᵖ ⥤ Type u) ⥤ T} {R : T ⥤ (C₀ᵒᵖ ⥤ Type u)}

/-- The value of `R` at `c` is represented by `L (y c)`. -/
private def evaluationIso (adj : L ⊣ R) (c : C₀) :
    (R ⋙ (evaluation _ _).obj (op c)) ⋙ uliftFunctor.{max u v, u} ≅
      coyoneda.obj (op (L.obj (yoneda.obj c))) :=
  NatIso.ofComponents (fun X ↦ (Equiv.ulift.trans
    (yonedaEquiv.symm.trans (adj.homEquiv (yoneda.obj c) X).symm)).toIso) fun {X Y} f ↦ by
      ext x
      apply (adj.homEquiv _ _).injective
      change adj.homEquiv _ _ ((adj.homEquiv _ _).symm (CategoryTheory.yonedaEquiv.symm
        ((R.map f).app (op c) x.down))) = adj.homEquiv _ _ ((adj.homEquiv _ _).symm
          (CategoryTheory.yonedaEquiv.symm x.down) ≫ f)
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (yonedaEquiv_symm_naturality_right _ _ _).symm

/-- **Accessibility.** A right adjoint into a category of presheaves of sets preserves
`κ`-filtered colimits for a large enough regular cardinal `κ`, if its source is presentable. -/
private theorem exists_isCardinalAccessible_comp [IsLocallyPresentable.{u} T] (adj : L ⊣ R) :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), (L ⋙ R).IsCardinalAccessible κ := by
  obtain ⟨κ, hκ, h⟩ := ObjectProperty.le_isCardinalPresentable.{u}
    (ObjectProperty.ofObj fun c : C₀ ↦ L.obj (yoneda.obj c))
  refine ⟨κ, hκ, ⟨fun J _ _ ↦ ?_⟩⟩
  have := adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape J R := by
    refine preservesColimitsOfShape_of_evaluation _ _ fun c ↦ ?_
    have hc : IsCardinalPresentable (L.obj (yoneda.obj c.unop)) κ := h _ ⟨_⟩
    have : PreservesColimitsOfShape J (coyoneda.obj (op (L.obj (yoneda.obj c.unop)))) :=
      preservesColimitsOfShape_of_isCardinalPresentable _ κ J
    have : PreservesColimitsOfShape J
        ((R ⋙ (evaluation _ _).obj c) ⋙ uliftFunctor.{max u v, u}) :=
      preservesColimitsOfShape_of_natIso (evaluationIso adj c.unop).symm
    exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{max u v, u}
  infer_instance

end Accessible

/-! ### Discrete presheaves -/

/-- The ∞-category of presheaves of sets of `IsNTopos 1`. -/
private abbrev DiscPsh (C : SSet.{u}) : SSet.{max (u + 1) v} :=
  (truncatedObjects (((1 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet

private def truncatedObjectsULiftIso {C : SSet.{w}} [C.Quasicategory] (k : ℤ) :
    (truncatedObjects k ((SSet.uliftFunctor.{v, w}).obj C)).toSSet ≅
      (SSet.uliftFunctor.{v, w}).obj (truncatedObjects k C).toSSet :=
  have key (n : SimplexCategoryᵒᵖ) (x : C.obj n) :
      (ULift.up x : ((SSet.uliftFunctor.{v, w}).obj C).obj n) ∈
        (truncatedObjects k ((SSet.uliftFunctor.{v, w}).obj C)).obj n ↔
          x ∈ (truncatedObjects k C).obj n :=
    (mem_fullSubcategory_obj _ _).trans ((forall_congr' fun _ ↦
      isTruncatedObject_uliftFunctor_iff _).trans
        (mem_fullSubcategory_obj (truncatedObjectProperty k C) x).symm)
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun x := ULift.up ⟨x.1.down, (key _ _).1 x.2⟩
      invFun x := ⟨ULift.up x.down.1, (key _ _).2 x.down.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- The category of presheaves of sets on the homotopy category of `C`. -/
private abbrev OrdPsh (C : SSet.{u}) : Type (max (u + 1) v) :=
  AsSmall.{max (u + 1) v} (C.op.HomotopyCategory ⥤ Type u)

private instance (C : SSet.{u}) : HasFiniteLimits (OrdPsh.{u, v} C) :=
  ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence AsSmall.equiv.inverse⟩

private theorem exists_equivalence_discPsh (C : SSet.{u}) :
    ∃ e : DiscPsh.{u, v} C ⟶ nerve (OrdPsh.{u, v} C), categoricalEquivalences e := by
  obtain ⟨e, he⟩ := exists_categoricalEquivalence_truncatedPresheaves_nerve C
  let W : AsSmall.{v} (AsSmall.{u + 1} (C.op.HomotopyCategory ⥤ Type u)) ≌ OrdPsh.{u, v} C :=
    (AsSmall.equiv.symm.trans AsSmall.equiv.symm).trans AsSmall.equiv
  let i : DiscPsh.{u, v} C ≅
      (truncatedObjects 0 (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
    Subcomplex.eqToIso (congrArg (truncatedObjects · _) (by norm_num))
  exact ⟨i.hom ≫ (truncatedObjectsULiftIso.{v} 0).hom ≫
    (SSet.uliftFunctor.{v}).map e ≫ (nerveAsSmallIso _).hom ≫ nerveMap W.functor,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map he)
          (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
            (categoricalEquivalences_nerveMap W.functor))))⟩

/-- Filtered colimits in the ∞-category of presheaves of sets, at every regular cardinal. -/
private theorem isKappaContinuousOfSize_id_discPsh (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) : IsKappaContinuousOfSize (𝟙 (DiscPsh.{u, v} C)) κ := by
  have h : IsKappaContinuousOfSize (𝟙 (PresheafAmbient.presheaves.{u, v} C)) κ :=
    ⟨inferInstance, inferInstance, hκ,
      fun _ p ↦ PresheafAmbient.exists_colimitDiagram_presheaves_of_small C p, fun {K} _ _ c hc ↦
        (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩
  have h' := h.restrict_truncatedObjects (k := ((1 : ℕ) : ℤ) - 1)
    (PresheafAmbient.truncatedClosedUnderFilteredColimits C _ κ) fun _ hx ↦ hx
  convert h'
  apply (cancel_mono (truncatedObjects _ _).ι).1
  rw [truncatedObjectsMap_ι, Category.comp_id, Category.id_comp]

/-! ### Nerves of ordinary topoi -/

section Nerve

variable {T : Type (max (u + 1) v)} [SmallCategory T]

private theorem isOrdinaryTopos_of_isNTopos_nerve (h : IsNTopos.{u, v} 1 (nerve T)) :
    IsOrdinaryTopos.{u} T := by
  obtain ⟨C, hC, L, R, κ, h⟩ := isNTopos_iff.1 h
  have : (DiscPsh.{u, v} C).Quasicategory := h.lex.1
  obtain ⟨e, he⟩ := exists_equivalence_discPsh.{u, v} C
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse' he
  let F := nerveFunctorPreimage (s ≫ L)
  let G := nerveFunctorPreimage (R ≫ e)
  have hF : nerveMap F = s ≫ L := nerveMap_nerveFunctorPreimage _
  have hG : nerveMap G = R ≫ e := nerveMap_nerveFunctorPreimage _
  obtain ⟨adj⟩ := isQuasicategoryLeftAdjoint_nerveMap_iff.1 (hF ▸ hG ▸
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁) h.adj :
        IsQuasicategoryLeftAdjoint (nerveMap F) (nerveMap G))
  have hff := isFullyFaithful_nerveMap_iff.1 (hG ▸ SimplicialMap.IsFullyFaithful.comp h.ff
    (isFullyFaithful_of_categoricalEquivalences he) :
      SimplicialMap.IsFullyFaithful (nerveMap G))
  have hlex := isLeftExact_nerveMap_iff_preservesFiniteLimits.1 (hF ▸
    IsKappaLeftExact.comp (isLeftExact_of_categoricalEquivalences hs) h.lex :
      IsLeftExact (nerveMap F))
  let W : ((C.op.HomotopyCategoryᵒᵖ)ᵒᵖ ⥤ Type u) ≌ OrdPsh.{u, v} C :=
    (opOpEquivalence _).congrLeft.trans AsSmall.equiv
  have := hff.1
  have := hff.2
  exact isOrdinaryTopos_iff_isLeftExactPresheafLocalization.2
    ⟨C.op.HomotopyCategoryᵒᵖ, inferInstance, W.functor ⋙ F, G ⋙ W.inverse,
      ⟨W.toAdjunction.comp adj⟩, inferInstance, inferInstance, inferInstance⟩

private theorem isNTopos_nerve_of_isOrdinaryTopos (h : IsOrdinaryTopos.{u} T) :
    IsNTopos.{u, v} 1 (nerve T) := by
  have : IsLocallyPresentable.{u} T :=
    (isOrdinaryTopos_iff_satisfiesGiraudAxioms.1 h).presentable
  obtain ⟨C₀, _, L, R, ⟨adj⟩, _, _, _⟩ :=
    isOrdinaryTopos_iff_isLeftExactPresheafLocalization.1 h
  obtain ⟨κ, hκ, hacc⟩ := exists_isCardinalAccessible_comp.{u, max (u + 1) v} adj
  let C : SSet.{u} := nerve C₀
  have hid := isKappaContinuousOfSize_id_discPsh.{u, v} C hκ.out
  have : (DiscPsh.{u, v} C).Quasicategory := hid.1
  obtain ⟨e, he⟩ := exists_equivalence_discPsh.{u, v} C
  obtain ⟨s, hs, h₁, h₂⟩ := exists_homotopyInverse' he
  let H : C.op.HomotopyCategory ≌ C₀ᵒᵖ :=
    (Cat.equivOfIso (hoFunctor.mapIso (nerveOpIso C₀).symm)).trans
      (homotopyCategoryNerveEquivalence C₀ᵒᵖ)
  let W : OrdPsh.{u, v} C ≌ (C₀ᵒᵖ ⥤ Type u) := AsSmall.equiv.symm.trans H.congrLeft
  let F : OrdPsh.{u, v} C ⥤ T := W.functor ⋙ L
  let G : T ⥤ OrdPsh.{u, v} C := R ⋙ W.inverse
  have hFG : F ⊣ G := W.toAdjunction.comp adj
  have : (F ⋙ G).IsCardinalAccessible κ := by
    have : (W.functor ⋙ (L ⋙ R) ⋙ W.inverse).IsCardinalAccessible κ := inferInstance
    exact this
  refine isNTopos_iff.2 ⟨C, inferInstance, e ≫ nerveMap F, nerveMap G ≫ s, κ,
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂)
      (isQuasicategoryLeftAdjoint_nerveMap_iff.2 ⟨hFG⟩),
    SimplicialMap.IsFullyFaithful.comp
      (isFullyFaithful_nerveMap_iff.2 ⟨inferInstance, inferInstance⟩)
      (isFullyFaithful_of_categoricalEquivalences hs),
    IsKappaLeftExact.comp (isLeftExact_of_categoricalEquivalences he)
      (isLeftExact_nerveMap_iff_preservesFiniteLimits.2 inferInstance),
    hid.1, hid.1, hκ.out, hid.exists_colimit, fun {K} _ hK c hc ↦ ?_⟩
  have hc₁ := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ he) c).2 hc
  have hc₂ := isColimitDiagram_comp_nerveMap_of_isCardinalAccessible.{u, max (u + 1) v}
    (F ⋙ G) hK hc₁
  have hc₃ := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ hs) _).2 hc₂
  refine (congrArg (IsColimitDiagram (K := K)) ?_).mp hc₃
  simp only [Category.assoc]
  rfl

/-- **Nerves of ordinary topoi.** The nerve of a category `T` is a `1`-topos if and only if `T` is
an ordinary Grothendieck topos. -/
theorem isNTopos_one_nerve_iff : IsNTopos.{u, v} 1 (nerve T) ↔ IsOrdinaryTopos.{u} T :=
  ⟨isOrdinaryTopos_of_isNTopos_nerve, isNTopos_nerve_of_isOrdinaryTopos⟩

omit [SmallCategory T] in
/-- **Nerves of ordinary topoi**, for a category `T` in arbitrary universes. The copy
`AsSmall.{max (u + 1) z} T` of `T` has its objects and morphisms in one universe, which contains
the category of `u`-small sets. -/
theorem isNTopos_one_nerve_asSmall_iff {T : Type v} [Category.{w} T] :
    IsNTopos.{u, max v w z} 1 (nerve (AsSmall.{max (u + 1) z} T)) ↔ IsOrdinaryTopos.{u} T :=
  (isNTopos_one_nerve_iff.{u, max v w z} (T := AsSmall.{max (u + 1) z} T)).trans
    ⟨isOrdinaryTopos_of_equivalence AsSmall.equiv,
      isOrdinaryTopos_of_equivalence AsSmall.equiv.symm⟩

end Nerve

/-! ### `1`-topoi -/

section OneTopos

variable {X : SSet.{max (u + 1) v}}

/-- An ∞-category which is equivalent to a `1`-category is equivalent to the nerve of its homotopy
category. -/
private theorem categoricalEquivalences_nerveUnit_of_isNCategory {D X : SSet.{w}}
    [X.Quasicategory] (hD : IsNCategory 1 D) {f : D ⟶ X}
    (hf : SimplicialMap.IsCategoricalEquivalence f) :
    categoricalEquivalences (nerveAdjunction.unit.app X) := by
  have : D.Quasicategory := hD.quasicategory
  have : IsIso (nerveAdjunction.unit.app D) := hD.isIso_nerveAdjunction_unit
  have : (mapHomotopyCategory f).IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  refine (hf.of_precomp ?_).categoricalEquivalences
  have hnat : f ≫ nerveAdjunction.unit.app X =
      nerveAdjunction.unit.app D ≫ nerveMap (mapHomotopyCategory f) :=
    nerveAdjunction.unit.naturality f
  rw [hnat]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (.of_categoricalEquivalences _ (categoricalEquivalences_nerveMap _))

/-- A `1`-topos is equivalent to the nerve of its homotopy category. -/
theorem IsNTopos.categoricalEquivalences_nerveUnit (h : IsNTopos.{u, v} 1 X) :
    categoricalEquivalences (nerveAdjunction.unit.app X) := by
  have := h.quasicategory
  obtain ⟨D, f, hD, hf⟩ := h.exists_isNCategory
  exact categoricalEquivalences_nerveUnit_of_isNCategory hD hf

/-- The homotopy category of a `1`-topos is an ordinary topos. -/
theorem IsNTopos.isOrdinaryTopos_homotopyCategory (h : IsNTopos.{u, v} 1 X) :
    IsOrdinaryTopos.{u} X.HomotopyCategory := by
  have := h.quasicategory
  exact isNTopos_one_nerve_iff.{u, v}.1 (IsNTopos.of_categoricalEquivalences.{u, v} (X := X)
    (Y := nerve X.HomotopyCategory) h (IsNTopos.categoricalEquivalences_nerveUnit.{u, v} h))

/-- **HTT Remark 6.4.1.3**, in terms of the homotopy category. An ∞-category `X` is a `1`-topos if
and only if the canonical functor `X ⟶ N(hX)` is an equivalence and `hX` is an ordinary topos. -/
theorem isNTopos_one_iff_homotopyCategory [X.Quasicategory] :
    IsNTopos.{u, v} 1 X ↔ categoricalEquivalences (nerveAdjunction.unit.app X) ∧
      IsOrdinaryTopos.{u} X.HomotopyCategory :=
  ⟨fun h ↦ ⟨IsNTopos.categoricalEquivalences_nerveUnit.{u, v} h,
      IsNTopos.isOrdinaryTopos_homotopyCategory.{u, v} h⟩,
    fun ⟨h, hT⟩ ↦ (isNTopos_iff_of_categoricalEquivalences.{u, v}
      (X := X) (Y := nerve X.HomotopyCategory) h).2 (isNTopos_one_nerve_iff.{u, v}.2 hT)⟩

/-- **HTT Remark 6.4.1.3.** An ∞-category `X` is a `1`-topos if and only if it is equivalent to the
nerve of an ordinary Grothendieck topos. -/
theorem isNTopos_one_iff [X.Quasicategory] :
    IsNTopos.{u, v} 1 X ↔ ∃ (T : Type (max (u + 1) v)) (_ : SmallCategory T),
      IsOrdinaryTopos.{u} T ∧ ∃ e : X ⟶ nerve T, categoricalEquivalences e :=
  ⟨fun h ↦ ⟨X.HomotopyCategory, inferInstance,
      IsNTopos.isOrdinaryTopos_homotopyCategory.{u, v} h, _,
      IsNTopos.categoricalEquivalences_nerveUnit.{u, v} h⟩,
    fun ⟨_, _, hT, _, he⟩ ↦ (isNTopos_iff_of_categoricalEquivalences.{u, v} he).2
      (isNTopos_one_nerve_iff.{u, v}.2 hT)⟩

end OneTopos

end

end HigherToposTheory
