module

public import HigherToposTheory.Chapter6.NTopoi

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.TruncatedPresheafColimits

/-!
# Automatic `κ`-continuity of rank-zero presheaf localizations

At rank `n = 0`, [HTT Definition 6.4.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657)
presents a `0`-topos as a target of an accessible left-exact localization
`L : 𝒫_{≤-1}(C) ⇄ X : R` of the ∞-category of `(-1)`-truncated presheaves on a small ∞-category
`C`, and [HTT Remark 6.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657) notes that
the accessibility requirement on `L` is redundant.

Using the literal support-poset equivalence
`presheaves.subterminalSupportMap C : (SubterminalPresheaves C).toSSet ⟶
  nerve (ULift.{u + 1} (InfinitySieve C))`
and `isColimitDiagram_comp_of_smallPoset` from
`HigherToposTheory.Chapter6.ZeroToposClassification`, we prove the rank-zero accessibility claim
directly on the originally supplied functor and localization pair without replacing `(C, L, R)` by
an equivalent locale presentation:

1. **General small-poset continuity (`hasKappaFilteredColimits_of_smallPoset`,
   `isKappaContinuous_of_smallPoset`, `isSmallKappaContinuous_of_smallPoset`,
   `isKappaContinuousOfSize_of_smallPoset`)**: if a quasicategory `E` is categorically equivalent
   to `nerve A` for a partially ordered set `A` with `HasCardinalLT A κ` at a regular cardinal
   `κ`, then `E` has all `κ`-filtered colimits and **every** functor `F : E ⟶ D` into any
   quasicategory `D` preserves all `κ`-filtered colimit cones.
2. **Literal subterminal presheaves `(SubterminalPresheaves C).toSSet`
   (`subterminalFunctor_isKappaContinuous`, `subterminalEndofunctor_isKappaContinuous`,
   `exists_regular_cardinal_subterminalFunctor_isKappaContinuous`,
   `exists_isSmallKappaContinuous_subterminalLocalization`,
   `isLiteralZeroTopos_of_leftExactLocalization`,
   `isLiteralZeroTopos_iff_exists_leftExactLocalization`)**: every functor out of
   `(SubterminalPresheaves C).toSSet` is `κ`-continuous for every regular `κ > |InfinitySieve C|`;
   hence any left-exact localization `(L, i)` on `(SubterminalPresheaves C).toSSet` witnesses
   `IsLiteralZeroTopos X` via the same `(C, L, i)`.
3. **Ambient-lifted rank-zero presheaves `(truncatedObjects (((0 : ℕ) : ℤ) - 1)
   (PresheafAmbient.presheaves.{u, v} C)).toSSet` (`subterminalPresheavesAmbientIso`,
   `rankZeroPresheavesAmbientIso`, `rankZeroPresheavesULiftIso`, `rankZeroPresheavesSupportMap`,
   `rankZeroFunctor_isKappaContinuous`, `rankZeroFunctor_isKappaContinuousOfSize`,
   `exists_isKappaContinuousOfSize_rankZeroLocalization`, `isNTopos_zero_of_leftExactLocalization`,
   `isNTopos_zero_iff_exists_leftExactLocalization`)**: across arbitrary ambient universes `v`
   (including `v = u + 1`), every functor out of `𝒫_{≤-1}(C)` is `IsKappaContinuousOfSize` at a
   regular `κ : Cardinal.{u}` strictly bounding `InfinitySieve C`, so any left-exact localization
   `(L, R)` on `𝒫_{≤-1}(C)` witnesses `IsNTopos.{u, v} 0 X` via the exact same `(C, L, R)`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w z s

namespace HigherToposTheory

noncomputable section

/-! ### 1. Filtered colimits and automatic `κ`-continuity out of small-poset equivalents -/

/-- A quasicategory admitting a categorical equivalence to `nerve A` for a poset `A` of cardinality
strictly below a regular cardinal `κ` admits all `κ`-filtered colimits. -/
theorem hasKappaFilteredColimits_of_smallPoset {E : SSet.{w}} [E.Quasicategory]
    {A : Type w} [PartialOrder A] {κ : Cardinal.{z}} (hκ : κ.IsRegular) (hA : HasCardinalLT A κ)
    {e : E ⟶ nerve A} (he : categoricalEquivalences e) :
    HasKappaFilteredColimits E κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {K} hK d := by
    obtain ⟨q, hq, hColQ⟩ := (hasKappaFilteredColimits_nerve hκ hA).exists_colimit hK (d ≫ e)
    have htriv := trivialKanFibrations_of_categoricalEquivalences_nerve_poset e he
    have hrlp : (CategoryTheory.MorphismProperty.monomorphisms _).rlp e := by
      rw [SSet.rlp_monomorphisms]
      exact htriv
    let sq : CommSq d (simplicialJoinInl K Δ[0]) e q := ⟨hq.symm⟩
    let : sq.HasLift :=
      (hrlp _ (LeanFormalizations.Quasicategories.mono_rightConeInclusion K)).sq_hasLift sq
    refine ⟨sq.lift, sq.fac_left,
      (isColimitDiagram_comp_iff_of_categoricalEquivalences he sq.lift).1 ?_⟩
    rw [sq.fac_right]
    exact hColQ

/-- Every functor out of a quasicategory categorically equivalent to `nerve A` with
`HasCardinalLT A κ` (`κ` regular) is `κ`-continuous, preserving every `κ`-filtered colimit cone
unchanged. -/
theorem isKappaContinuous_of_smallPoset {E D : SSet.{w}} [E.Quasicategory] [D.Quasicategory]
    {A : Type w} [PartialOrder A] {κ : Cardinal.{z}} (hκ : κ.IsRegular) (hA : HasCardinalLT A κ)
    {e : E ⟶ nerve A} (he : categoricalEquivalences e) (F : E ⟶ D) :
    IsKappaContinuous F κ where
  domain := hasKappaFilteredColimits_of_smallPoset hκ hA he
  codomain := inferInstance
  preserves_colimit hK c hc := isColimitDiagram_comp_of_smallPoset hK hA he c hc F

/-- Size-bounded `IsSmallKappaContinuous` corollary of `isKappaContinuous_of_smallPoset`. -/
theorem isSmallKappaContinuous_of_smallPoset {E D : SSet.{w}} [E.Quasicategory] [D.Quasicategory]
    {A : Type w} [PartialOrder A] {κ : Cardinal.{z}} (hκ : κ.IsRegular) (hA : HasCardinalLT A κ)
    {e : E ⟶ nerve A} (he : categoricalEquivalences e) (F : E ⟶ D) :
    IsSmallKappaContinuous.{w, z, s} F κ :=
  (isKappaContinuous_of_smallPoset hκ hA he F).of_indexSize

/-- Book `IsKappaContinuousOfSize` corollary of `isKappaContinuous_of_smallPoset`. -/
theorem isKappaContinuousOfSize_of_smallPoset {E D : SSet.{w}} [E.Quasicategory] [D.Quasicategory]
    {A : Type w} [PartialOrder A] {κ : Cardinal.{s}} (hκ : κ.IsRegular) (hA : HasCardinalLT A κ)
    {e : E ⟶ nerve A} (he : categoricalEquivalences e) (F : E ⟶ D) :
    IsKappaContinuousOfSize F κ := by
  have h := isKappaContinuous_of_smallPoset hκ hA he F
  exact ⟨inferInstance, inferInstance, hκ,
    fun hK d ↦ h.domain.exists_colimit hK d,
    fun hK c hc ↦ h.preserves_colimit hK c hc⟩

/-! ### 2. Functors and localizations on literal `(SubterminalPresheaves C).toSSet` -/

/-- Every functor out of `(SubterminalPresheaves C).toSSet` into any quasicategory `D` is
`κ`-continuous whenever `κ` is regular and `HasCardinalLT (InfinitySieve C) κ`. -/
theorem subterminalFunctor_isKappaContinuous (C : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (F : (SubterminalPresheaves C).toSSet ⟶ D) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuous F κ :=
  isKappaContinuous_of_smallPoset hκ (hS.of_injective ULift.down ULift.down_injective)
    (presheaves.subterminalSupportMap_categoricalEquivalence C) F

/-- Every endofunctor of `(SubterminalPresheaves C).toSSet` is `κ`-continuous whenever `κ` is
regular and `HasCardinalLT (InfinitySieve C) κ`, independently of left exactness or adjunctions. -/
theorem subterminalEndofunctor_isKappaContinuous (C : SSet.{u})
    (F : (SubterminalPresheaves C).toSSet ⟶ (SubterminalPresheaves C).toSSet)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuous F κ :=
  subterminalFunctor_isKappaContinuous C F hκ hS

/-- Size-bounded `IsSmallKappaContinuous` form for any functor out of
`(SubterminalPresheaves C).toSSet`. -/
theorem subterminalFunctor_isSmallKappaContinuous (C : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (F : (SubterminalPresheaves C).toSSet ⟶ D)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsSmallKappaContinuous.{u + 1, v, w} F κ :=
  (subterminalFunctor_isKappaContinuous C F hκ hS).of_indexSize

/-- Book `IsKappaContinuousOfSize` form for any functor out of
`(SubterminalPresheaves C).toSSet`. -/
theorem subterminalFunctor_isKappaContinuousOfSize (C : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (F : (SubterminalPresheaves C).toSSet ⟶ D)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuousOfSize F κ :=
  isKappaContinuousOfSize_of_smallPoset hκ (hS.of_injective ULift.down ULift.down_injective)
    (presheaves.subterminalSupportMap_categoricalEquivalence C) F

/-- For any small simplicial set `C : SSet.{u}` and any functor
`F : (SubterminalPresheaves C).toSSet ⟶ D` into a quasicategory `D`, there exists a small regular
cardinal `κ : Cardinal.{u}` strictly bounding `InfinitySieve C` at which `F` satisfies
`IsKappaContinuous`, `IsSmallKappaContinuous`, and `IsKappaContinuousOfSize`. -/
theorem exists_regular_cardinal_subterminalFunctor_isKappaContinuous (C : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (F : (SubterminalPresheaves C).toSSet ⟶ D) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ HasCardinalLT (InfinitySieve C) κ ∧
      IsKappaContinuous F κ ∧ IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      IsKappaContinuousOfSize F κ := by
  obtain ⟨κ, hκ, hS⟩ := HasCardinalLT.exists_regular_cardinal.{u} (InfinitySieve C)
  exact ⟨κ, hκ, hS, subterminalFunctor_isKappaContinuous C F hκ hS,
    subterminalFunctor_isSmallKappaContinuous C F hκ hS,
    subterminalFunctor_isKappaContinuousOfSize C F hκ hS⟩

/-- For any pair of maps `L : (SubterminalPresheaves C).toSSet ⟶ X` and
`i : X ⟶ (SubterminalPresheaves C).toSSet`, a single small regular cardinal `κ : Cardinal.{u}`
simultaneously witnesses `κ`-accessibility of `(SubterminalPresheaves C).toSSet` and
`κ`-continuity (`IsKappaContinuous`, `IsSmallKappaContinuous`, `IsKappaContinuousOfSize`) of the
exact composite `L ≫ i`. -/
theorem exists_isSmallKappaContinuous_subterminalLocalization (C : SSet.{u}) {X : SSet.{u + 1}}
    (L : (SubterminalPresheaves C).toSSet ⟶ X) (i : X ⟶ (SubterminalPresheaves C).toSSet) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ HasCardinalLT (InfinitySieve C) κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (SubterminalPresheaves C).toSSet κ ∧
      IsKappaContinuous (L ≫ i) κ ∧
      IsSmallKappaContinuous.{u + 1, u, u} (L ≫ i) κ ∧
      IsKappaContinuousOfSize (L ≫ i) κ := by
  obtain ⟨κ, hκ, hS⟩ := HasCardinalLT.exists_regular_cardinal.{u} (InfinitySieve C)
  exact ⟨κ, hκ, hS, presheaves.subterminalPresheaves_isKappaAccessible C hκ hS,
    subterminalEndofunctor_isKappaContinuous C (L ≫ i) hκ hS,
    subterminalFunctor_isSmallKappaContinuous C (L ≫ i) hκ hS,
    subterminalFunctor_isKappaContinuousOfSize C (L ≫ i) hκ hS⟩

/-- **HTT Remark 6.4.1.2 on `(SubterminalPresheaves C).toSSet`**: any left-exact localization
`L : (SubterminalPresheaves C).toSSet ⇄ X : i` with fully faithful `i` on a small ∞-category `C`
automatically satisfies the accessibility conditions of `IsLiteralZeroTopos X`, witnessed by the
originally supplied `(C, L, i)` themselves. -/
theorem isLiteralZeroTopos_of_leftExactLocalization (C : SSet.{u}) [C.Quasicategory]
    {X : SSet.{u + 1}} (L : (SubterminalPresheaves C).toSSet ⟶ X)
    (i : X ⟶ (SubterminalPresheaves C).toSSet) (hAdj : IsQuasicategoryLeftAdjoint L i)
    (hFF : SimplicialMap.IsFullyFaithful i) (hLex : IsLeftExact L) :
    IsLiteralZeroTopos X := by
  obtain ⟨κ, _, _, hAcc, _, hSmall, _⟩ :=
    exists_isSmallKappaContinuous_subterminalLocalization C L i
  exact ⟨C, inferInstance, L, i, hAdj, hFF, hLex, ⟨κ, hAcc⟩, ⟨κ, hSmall⟩⟩

/-- Dropping both accessibility clauses from `IsLiteralZeroTopos` yields an equivalent predicate. -/
theorem isLiteralZeroTopos_iff_exists_leftExactLocalization {X : SSet.{u + 1}} :
    IsLiteralZeroTopos X ↔
      ∃ (C : SSet.{u}) (_ : C.Quasicategory)
        (L : (SubterminalPresheaves C).toSSet ⟶ X)
        (i : X ⟶ (SubterminalPresheaves C).toSSet),
        IsQuasicategoryLeftAdjoint L i ∧ SimplicialMap.IsFullyFaithful i ∧ IsLeftExact L :=
  ⟨fun ⟨C, hC, L, i, hAdj, hFF, hLex, _, _⟩ ↦ ⟨C, hC, L, i, hAdj, hFF, hLex⟩,
    fun ⟨C, hC, L, i, hAdj, hFF, hLex⟩ ↦ by
      let : C.Quasicategory := hC
      exact isLiteralZeroTopos_of_leftExactLocalization C L i hAdj hFF hLex⟩

/-! ### 3. Ambient-lifted rank-zero presheaves `𝒫_{≤-1}(C)` and `IsNTopos 0` -/

/-- At ambient level `v = u + 1`, `(-1)`-truncated objects of
`PresheafAmbient.presheaves.{u, u + 1} C` are isomorphic to `(SubterminalPresheaves C).toSSet` via
`uliftFunctorSelfIso`. -/
def subterminalPresheavesAmbientIso (C : SSet.{u}) :
    (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, u + 1} C)).toSSet ≅
      (SubterminalPresheaves C).toSSet where
  hom := truncatedObjectsMap (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).hom (-1)
    fun _ hx ↦ (isTruncatedObject_uliftFunctor_iff _).1 hx
  inv := truncatedObjectsMap (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).inv (-1)
    fun _ hx ↦ (isTruncatedObject_uliftFunctor_iff _).2 hx
  hom_inv_id :=
    (cancel_mono (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, u + 1} C)).ι).1 <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (truncatedObjectsMap_ι _ _ _)).trans <|
          (truncatedObjectsMap_ι_assoc _ _ _ _).trans <|
            (congrArg (_ ≫ ·)
              (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).hom_inv_id).trans <|
              (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id :=
    (cancel_mono (truncatedObjects (-1) (printedPresheaves C)).ι).1 <|
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (truncatedObjectsMap_ι _ _ _)).trans <|
          (truncatedObjectsMap_ι_assoc _ _ _ _).trans <|
            (congrArg (_ ≫ ·)
              (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).inv_hom_id).trans <|
              (Category.comp_id _).trans (Category.id_comp _).symm

/-- `subterminalPresheavesAmbientIso C` commutes with the ambient full-subcategory inclusions. -/
@[reassoc (attr := simp)]
theorem subterminalPresheavesAmbientIso_hom_ι (C : SSet.{u}) :
    (subterminalPresheavesAmbientIso C).hom ≫ (SubterminalPresheaves C).ι =
      (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, u + 1} C)).ι ≫
        (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).hom :=
  truncatedObjectsMap_ι _ _ _

/-- At ambient level `v = u + 1`, the rank-zero presheaf source
`(truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, u + 1} C)).toSSet` of
`IsNTopos.{u, u + 1} 0` is isomorphic to `(SubterminalPresheaves C).toSSet`. -/
def rankZeroPresheavesAmbientIso (C : SSet.{u}) :
    (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, u + 1} C)).toSSet ≅
      (SubterminalPresheaves C).toSSet :=
  Subcomplex.eqToIso (congrArg (truncatedObjects · _) (by norm_num)) ≪≫
    subterminalPresheavesAmbientIso C

/-- `rankZeroPresheavesAmbientIso C` commutes with the ambient full-subcategory inclusions. -/
@[reassoc (attr := simp)]
theorem rankZeroPresheavesAmbientIso_hom_ι (C : SSet.{u}) :
    (rankZeroPresheavesAmbientIso C).hom ≫ (SubterminalPresheaves C).ι =
      (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, u + 1} C)).ι ≫
        (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).hom := by
  have hSub : ∀ (k : ℤ) (hk : k = -1),
      (Subcomplex.eqToIso (congrArg
        (truncatedObjects · (PresheafAmbient.presheaves.{u, u + 1} C)) hk)).hom ≫
          (truncatedObjects (-1) (PresheafAmbient.presheaves.{u, u + 1} C)).ι =
        (truncatedObjects k (PresheafAmbient.presheaves.{u, u + 1} C)).ι := by
    rintro _ rfl
    simp
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (subterminalPresheavesAmbientIso_hom_ι C)).trans <|
      (Category.assoc _ _ _).symm.trans <|
        congrArg (· ≫ _) (hSub (((0 : ℕ) : ℤ) - 1) (by norm_num))

/-- Across any ambient universe `v`, the rank-zero presheaf category
`(truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet` is isomorphic
to the degreewise universe lift of `(SubterminalPresheaves C).toSSet`. -/
def rankZeroPresheavesULiftIso (C : SSet.{u}) :
    (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ≅
      (SSet.uliftFunctor.{v, u + 1}).obj (SubterminalPresheaves C).toSSet := by
  let P := printedPresheaves C
  have key (n : SimplexCategoryᵒᵖ) (x : P.obj n) :
      (ULift.up.{v} x : ((SSet.uliftFunctor.{v, u + 1}).obj P).obj n) ∈
        (truncatedObjects (-1) ((SSet.uliftFunctor.{v, u + 1}).obj P)).obj n ↔
          x ∈ (truncatedObjects (-1) P).obj n :=
    (mem_fullSubcategory_obj _ _).trans ((forall_congr' fun _ ↦
      isTruncatedObject_uliftFunctor_iff _).trans
        (mem_fullSubcategory_obj (truncatedObjectProperty (-1) P) x).symm)
  refine Subcomplex.eqToIso (congrArg (truncatedObjects · _) (by norm_num)) ≪≫
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun x := ULift.up ⟨x.1.down, (key _ _).1 x.2⟩
        invFun x := ⟨ULift.up x.down.1, (key _ _).2 x.down.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }) fun _ ↦ rfl

/-- `rankZeroPresheavesULiftIso C` unwraps the ambient universe lift on underlying simplices. -/
@[simp]
theorem rankZeroPresheavesULiftIso_hom_app_val (C : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (x : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet.obj n) :
    (((rankZeroPresheavesULiftIso.{u, v} C).hom.app n x).down :
      (SubterminalPresheaves C).toSSet.obj n).val = x.val.down := by
  let hEq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
  have hSub : ∀ (k : ℤ) (hk : k = -1)
      (y : (truncatedObjects k (PresheafAmbient.presheaves.{u, v} C)).toSSet.obj n),
      (((Subcomplex.eqToIso (congrArg (truncatedObjects · (PresheafAmbient.presheaves.{u, v} C))
        hk)).hom.app n y).val) = y.val := by
    rintro _ rfl _
    rfl
  dsimp [rankZeroPresheavesULiftIso]
  exact congrArg ULift.down (hSub _ hEq x)

private def posetNerveULiftIsoGeneral (P : Type w) [PartialOrder P] :
    (SSet.uliftFunctor.{v, w}).obj (nerve P) ≅ nerve (ULift.{v, w} P) where
  hom :=
    { app := fun _ ↦ ↾fun x ↦
        x.down ⋙ (show Monotone (ULift.up : P → ULift.{v, w} P) from fun _ _ h ↦ h).functor
      naturality := by intros; rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦
        ULift.up (x ⋙ (show Monotone (ULift.down : ULift.{v, w} P → P) from fun _ _ h ↦ h).functor)
      naturality := by intros; rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    apply ULift.ext
    apply nerve.ext_of_isThin
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    apply nerve.ext_of_isThin
    rfl

/-- Canonical support functor from the ambient rank-zero presheaf category
`(truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet` to the nerve
of the universe-aligned sieve poset `ULift.{v, u + 1} (ULift.{u + 1} (InfinitySieve C))`. -/
def rankZeroPresheavesSupportMap (C : SSet.{u}) :
    (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶
      nerve (ULift.{v, u + 1} (ULift.{u + 1} (InfinitySieve C))) :=
  (rankZeroPresheavesULiftIso.{u, v} C).hom ≫
    (SSet.uliftFunctor.{v, u + 1}).map (presheaves.subterminalSupportMap C) ≫
    (posetNerveULiftIsoGeneral.{v, u + 1} (ULift.{u + 1} (InfinitySieve C))).hom

/-- The ambient rank-zero support functor `rankZeroPresheavesSupportMap C` evaluates each vertex `x`
to the doubly lifted support sieve of its underlying printed presheaf `x.val.down`. -/
@[simp]
theorem rankZeroPresheavesSupportMap_vertex (C : SSet.{u})
    (x : (truncatedObjects (((0 : ℕ) : ℤ) - 1)
      (PresheafAmbient.presheaves.{u, v} C)).toSSet _⦋0⦌) :
    posetNerveEval (rankZeroPresheavesSupportMap.{u, v} C) x =
      ULift.up (ULift.up (presheaves.supportSieve x.val.down)) := by
  let y : (SubterminalPresheaves C).toSSet _⦋0⦌ :=
    ((rankZeroPresheavesULiftIso.{u, v} C).hom.app (op ⦋0⦌) x).down
  have hy : y.val = x.val.down := rankZeroPresheavesULiftIso_hom_app_val C (op ⦋0⦌) x
  have hEval := presheaves.subterminalSupportMap_vertex C y
  dsimp [posetNerveEval] at hEval
  change nerveEquiv (((posetNerveULiftIsoGeneral.{v, u + 1}
    (ULift.{u + 1} (InfinitySieve C))).hom.app (op ⦋0⦌))
      (ULift.up ((presheaves.subterminalSupportMap C).app (op ⦋0⦌) y))) = _
  change ULift.up (nerveEquiv ((presheaves.subterminalSupportMap C).app (op ⦋0⦌) y)) = _
  rw [hEval, hy]

/-- The ambient rank-zero support functor `rankZeroPresheavesSupportMap C` is a categorical
equivalence across all ambient universes `v`. -/
theorem rankZeroPresheavesSupportMap_categoricalEquivalence (C : SSet.{u}) :
    categoricalEquivalences (rankZeroPresheavesSupportMap.{u, v} C) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_uliftFunctor_map
        (presheaves.subterminalSupportMap_categoricalEquivalence C))
      (categoricalEquivalences.of_isIso _))

/-- Every functor out of the ambient rank-zero presheaf category
`(truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet` into any
quasicategory `D` is `κ`-continuous whenever `κ` is regular and
`HasCardinalLT (InfinitySieve C) κ`, acting directly on the given functor `F` without conjugation. -/
theorem rankZeroFunctor_isKappaContinuous (C : SSet.{u}) {D : SSet.{max (u + 1) v}}
    [D.Quasicategory]
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ D)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuous F κ :=
  isKappaContinuous_of_smallPoset hκ
    (hS.of_injective (fun x : ULift.{v, u + 1} (ULift.{u + 1} (InfinitySieve C)) ↦ x.down.down)
      (ULift.down_injective.comp ULift.down_injective))
    (rankZeroPresheavesSupportMap_categoricalEquivalence.{u, v} C) F

/-- Every endofunctor of the ambient rank-zero presheaf category
`(truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet` is
`κ`-continuous whenever `κ` is regular and `HasCardinalLT (InfinitySieve C) κ`. -/
theorem rankZeroEndofunctor_isKappaContinuous (C : SSet.{u})
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶
      (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuous F κ :=
  rankZeroFunctor_isKappaContinuous C F hκ hS

/-- Size-bounded `IsSmallKappaContinuous` form for any functor out of the ambient rank-zero
presheaf category. -/
theorem rankZeroFunctor_isSmallKappaContinuous (C : SSet.{u}) {D : SSet.{max (u + 1) v}}
    [D.Quasicategory]
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ D)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsSmallKappaContinuous.{max (u + 1) v, w, s} F κ :=
  (rankZeroFunctor_isKappaContinuous C F hκ hS).of_indexSize

/-- Book `IsKappaContinuousOfSize` form for any functor out of the ambient rank-zero presheaf
category at any small regular `κ : Cardinal.{u}` strictly bounding `InfinitySieve C`. -/
theorem rankZeroFunctor_isKappaContinuousOfSize (C : SSet.{u}) {D : SSet.{max (u + 1) v}}
    [D.Quasicategory]
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ D)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuousOfSize F κ :=
  isKappaContinuousOfSize_of_smallPoset hκ
    (hS.of_injective (fun x : ULift.{v, u + 1} (ULift.{u + 1} (InfinitySieve C)) ↦ x.down.down)
      (ULift.down_injective.comp ULift.down_injective))
    (rankZeroPresheavesSupportMap_categoricalEquivalence.{u, v} C) F

/-- Book `IsKappaContinuousOfSize` form for any endofunctor of the ambient rank-zero presheaf
category at any small regular `κ : Cardinal.{u}` strictly bounding `InfinitySieve C`. -/
theorem rankZeroEndofunctor_isKappaContinuousOfSize (C : SSet.{u})
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶
      (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hS : HasCardinalLT (InfinitySieve C) κ) :
    IsKappaContinuousOfSize F κ :=
  rankZeroFunctor_isKappaContinuousOfSize C F hκ hS

/-- Existence of a small regular `κ : Cardinal.{u}` strictly bounding `InfinitySieve C` at which a
given functor `F` out of the ambient rank-zero presheaf category satisfies `IsKappaContinuous`,
`IsSmallKappaContinuous`, and `IsKappaContinuousOfSize`. -/
theorem exists_regular_cardinal_rankZeroFunctor_isKappaContinuousOfSize (C : SSet.{u})
    {D : SSet.{max (u + 1) v}} [D.Quasicategory]
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ D) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ HasCardinalLT (InfinitySieve C) κ ∧
      IsKappaContinuous F κ ∧
      IsSmallKappaContinuous.{max (u + 1) v, u, u} F κ ∧
      IsKappaContinuousOfSize F κ := by
  obtain ⟨κ, hκ, hS⟩ := HasCardinalLT.exists_regular_cardinal.{u} (InfinitySieve C)
  exact ⟨κ, hκ, hS, rankZeroFunctor_isKappaContinuous C F hκ hS,
    rankZeroFunctor_isSmallKappaContinuous C F hκ hS,
    rankZeroFunctor_isKappaContinuousOfSize C F hκ hS⟩

/-- **HTT Remark 6.4.1.2 (rank-zero localization endofunctor)**: for any pair of maps
`L : 𝒫_{≤-1}(C) ⟶ X` and `R : X ⟶ 𝒫_{≤-1}(C)` on the ambient rank-zero presheaf category, there
exists a small regular cardinal `κ : Cardinal.{u}` (`HasCardinalLT (InfinitySieve C) κ`) for which
the **exact composite `L ≫ R`** satisfies `IsKappaContinuous (L ≫ R) κ` and
`IsKappaContinuousOfSize (L ≫ R) κ`. -/
theorem exists_isKappaContinuousOfSize_rankZeroLocalization (C : SSet.{u})
    {X : SSet.{max (u + 1) v}}
    (L : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
    (R : X ⟶ (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ HasCardinalLT (InfinitySieve C) κ ∧
      IsKappaContinuous (L ≫ R) κ ∧ IsKappaContinuousOfSize (L ≫ R) κ := by
  obtain ⟨κ, hκ, hS, hCont, _, hSize⟩ :=
    exists_regular_cardinal_rankZeroFunctor_isKappaContinuousOfSize C (L ≫ R)
  exact ⟨κ, hκ, hS, hCont, hSize⟩

/-- **HTT Remark 6.4.1.2 (`n = 0`)**: given any small ∞-category `C : SSet.{u}` and any left-exact
localization `L : 𝒫_{≤-1}(C) ⇄ X : R` with fully faithful `R` (with **no** accessibility
assumption), the exact same `(C, L, R)` witness `IsNTopos.{u, v} 0 X`. -/
theorem isNTopos_zero_of_leftExactLocalization (C : SSet.{u}) [hC : C.Quasicategory]
    {X : SSet.{max (u + 1) v}}
    (L : (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
    (R : X ⟶ (truncatedObjects (((0 : ℕ) : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet)
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hFF : SimplicialMap.IsFullyFaithful R)
    (hLex : IsLeftExact L) :
    IsNTopos.{u, v} 0 X := by
  obtain ⟨κ, _, _, _, hSize⟩ := exists_isKappaContinuousOfSize_rankZeroLocalization C L R
  exact ⟨C, hC, L, R, hAdj, hFF, hLex, κ, hSize⟩

/-- **HTT Remark 6.4.1.2 (`n = 0`, characterization)**: `IsNTopos.{u, v} 0 X` holds if and only if
`X` arises as a left-exact localization of `𝒫_{≤-1}(C)` for some small ∞-category `C`, with the
accessibility condition of HTT Definition 6.4.1.1 omitted. -/
theorem isNTopos_zero_iff_exists_leftExactLocalization {X : SSet.{max (u + 1) v}} :
    IsNTopos.{u, v} 0 X ↔
      ∃ C : SSet.{u}, C.Quasicategory ∧
        ∃ (L : (truncatedObjects (((0 : ℕ) : ℤ) - 1)
            (PresheafAmbient.presheaves.{u, v} C)).toSSet ⟶ X)
          (R : X ⟶ (truncatedObjects (((0 : ℕ) : ℤ) - 1)
            (PresheafAmbient.presheaves.{u, v} C)).toSSet),
          IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L :=
  ⟨fun ⟨C, hC, L, R, hAdj, hFF, hLex, _⟩ ↦ ⟨C, hC, L, R, hAdj, hFF, hLex⟩,
    fun ⟨C, hC, L, R, hAdj, hFF, hLex⟩ ↦ by
      let : C.Quasicategory := hC
      exact isNTopos_zero_of_leftExactLocalization C L R hAdj hFF hLex⟩

end

end HigherToposTheory