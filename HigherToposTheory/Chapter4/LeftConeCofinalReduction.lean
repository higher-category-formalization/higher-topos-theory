module

public import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
public import HigherToposTheory.Chapter4.CofinalNerve
public import HigherToposTheory.Chapter4.CofinalPushouts
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne

/-!
# Reducing the left-cone restriction test to nerves

[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed pp. 218–219). The proof of (1) ⇔ (2) begins by
replacing `K` with the nerve of a small category. By Proposition 4.2.3.14
there is a small category `C` and a map `g : N(C) ⟶ K` with `gᵒᵖ` cofinal,
that is, `g` left cofinal. In the diagram

```
(X ×_K N(C))♮ ⟶ (X̄ ×_{K◁} N(C)◁)♮
      ↓                  ↓
     X♮       ⟶        X̄♮
```

both vertical maps are Cartesian equivalences in `Set⁺_Δ` by Lemma 3.3.4.1:
the left one because `g` is left cofinal, the right one because every map of
left cones is left cofinal (the cone points are left anodyne). So the upper
inclusion is a Cartesian equivalence exactly when the lower one is.

Together with `isCartesianEquivalence_leftConeRestrictionInclusion_iff`
(conditions (2) ⇔ (3)) this is the reduction of condition (2) to the nerve of
a small category.
-/

public section

open CategoryTheory Limits MorphismProperty SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Every map of left cones is left cofinal: both cone points are left
anodyne and the map preserves them. -/
theorem isLeftCofinal_simplicialLeftConeFunctor_map {L K : SSet.{u}} (g : L ⟶ K) :
    IsLeftCofinal (simplicialLeftConeFunctor.map g) := by
  have hL := leftAnodyneExtensions_simplicialJoinInl_point L
  have hK : IsLeftCofinal (simplicialLeftConePoint.app K) :=
    isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point K)
  have hnat : simplicialLeftConePoint.app L ≫ simplicialLeftConeFunctor.map g =
      simplicialLeftConePoint.app K := by
    have h := simplicialLeftConePoint.naturality g
    simpa using h.symm
  exact (isLeftCofinal_comp_iff_of_leftAnodyne (i := simplicialLeftConePoint.app L) hL _).1
    (by rw [hnat]; exact hK)

/-- **HTT Proposition 4.2.3.14**, left cofinal form used in the proof of HTT
Proposition 3.3.4.2: every simplicial set receives a left cofinal map from
the nerve of a small category. -/
theorem exists_isLeftCofinal_nerve (K : SSet.{u}) :
    ∃ (I : Type u) (_ : SmallCategory I) (g : nerve I ⟶ K), IsLeftCofinal g := by
  obtain ⟨I, _, f, hf⟩ := exists_isCofinal_nerve K.op
  have hnat : SSet.opFunctor.map (SSet.opFunctor.map f) =
      (SSet.opFunctorCompOpFunctorIso.app (nerve I)).hom ≫ f ≫
        (SSet.opFunctorCompOpFunctorIso.app K.op).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact SSet.opFunctorCompOpFunctorIso.hom.naturality f
  have hff : IsCofinal (SSet.opFunctor.map (SSet.opFunctor.map f)) := by
    rw [hnat]
    exact (isCofinal_of_isIso _).comp (hf.comp (isCofinal_of_isIso _))
  refine ⟨Iᵒᵖ, inferInstance,
    (nerveOpIso I).hom ≫ SSet.opFunctor.map f ≫ (SSet.opFunctorCompOpFunctorIso.app K).hom, ?_⟩
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  rw [Functor.map_comp, Functor.map_comp]
  exact (isCofinal_of_isIso _).comp (hff.comp (isCofinal_of_isIso _))

namespace MarkedSSet

private theorem iff_of_square'' {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    {A B C' D : C} {f : A ⟶ B} {g : C' ⟶ D} {l : A ⟶ C'} {r : B ⟶ D}
    (hl : W l) (hr : W r) (h : f ≫ r = l ≫ g) :
    W f ↔ W g := by
  constructor
  · intro hf
    exact W.of_precomp _ _ hl (h ▸ W.comp_mem _ _ hf hr)
  · intro hg
    exact W.of_postcomp _ _ hr (h.symm ▸ W.comp_mem _ _ hl hg)

/-- The first reduction in the proof of (1) ⇔ (2) of **HTT Proposition
3.3.4.2**. Let `p : X̄ ⟶ K◁` be a Cartesian fibration with restriction
`X = X̄ ×_{K◁} K`, let `g : L ⟶ K` be left cofinal, and let `X̄' = X̄ ×_{K◁} L◁`
with restriction `X' = X̄' ×_{L◁} L`. Then `X♮ ⊆ X̄♮` is a Cartesian
equivalence in `Set⁺_Δ` if and only if `X'♮ ⊆ X̄'♮` is. All pullbacks are
given as arbitrary pullback squares. -/
theorem absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal
    {K L Xb X Xb' X' : SSet.{u}} (g : L ⟶ K) (hg : IsLeftCofinal g)
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    {a : X ⟶ Xb} {pX : X ⟶ K} (hX : IsPullback a pX p (simplicialLeftConeDiagram.app K))
    {b : Xb' ⟶ Xb} {p' : Xb' ⟶ simplicialLeftCone L}
    (hXb' : IsPullback b p' p (simplicialLeftConeFunctor.map g))
    {a' : X' ⟶ Xb'} {pX' : X' ⟶ L} (hX' : IsPullback a' pX' p' (simplicialLeftConeDiagram.app L)) :
    absoluteCartesianEquivalences (naturalBaseChangeMap hX hp) ↔
      absoluteCartesianEquivalences
        (naturalBaseChangeMap hX' (isCartesianFibration_of_isPullback hXb' hp)) := by
  have hp' : IsCartesianFibration p' := isCartesianFibration_of_isPullback hXb' hp
  have hpX : IsCartesianFibration pX := isCartesianFibration_of_isPullback hX hp
  have hnat : g ≫ simplicialLeftConeDiagram.app K =
      simplicialLeftConeDiagram.app L ≫ simplicialLeftConeFunctor.map g :=
    simplicialLeftConeDiagram.naturality g
  -- The outer rectangle `X' ⟶ X̄` over `L ⟶ K◁` is a pullback.
  have hOuter : IsPullback (a' ≫ b) pX' p (g ≫ simplicialLeftConeDiagram.app K) := by
    rw [hnat]
    exact hX'.paste_horiz hXb'
  let c : X' ⟶ X := hX.lift (a' ≫ b) (pX' ≫ g) (by
    rw [Category.assoc, hXb'.w, ← Category.assoc, hX'.w, Category.assoc, ← hnat,
      Category.assoc])
  have hca : c ≫ a = a' ≫ b := hX.lift_fst _ _ _
  have hcp : c ≫ pX = pX' ≫ g := hX.lift_snd _ _ _
  have hLeft : IsPullback c pX' pX g := by
    refine IsPullback.of_right ?_ hcp hX
    rw [hca]
    exact hOuter
  have hl : absoluteCartesianEquivalences (naturalBaseChangeMap hLeft hpX) :=
    absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal hLeft hpX hg
  have hr : absoluteCartesianEquivalences (naturalBaseChangeMap hXb' hp) :=
    absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal hXb' hp
      (isLeftCofinal_simplicialLeftConeFunctor_map g)
  refine (iff_of_square'' absoluteCartesianEquivalences hl hr ?_).symm
  ext : 1
  exact hca.symm

/-- **HTT Proposition 3.3.4.2**, reduction of condition (2) to nerves. For a
Cartesian fibration `p : X̄ ⟶ K◁` there is a small category `C` and a left
cofinal `g : N(C) ⟶ K` such that `X♮ ⊆ X̄♮` is a Cartesian equivalence over
`K◁` if and only if the inclusion for the base change of `p` to `N(C)◁` is a
Cartesian equivalence over `N(C)◁`. -/
theorem exists_nerve_leftConeRestrictionInclusion_iff {K Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p) :
    ∃ (I : Type u) (_ : SmallCategory I) (g : nerve I ⟶ K), IsLeftCofinal g ∧
      (IsCartesianEquivalence (leftConeRestrictionInclusion p hp) ↔
        IsCartesianEquivalence (leftConeRestrictionInclusion
          (pullback.snd p (simplicialLeftConeFunctor.map g))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp))) := by
  obtain ⟨I, _, g, hg⟩ := exists_isLeftCofinal_nerve K
  refine ⟨I, inferInstance, g, hg, ?_⟩
  have hXb' := IsPullback.of_hasPullback p (simplicialLeftConeFunctor.map g)
  have hp' : IsCartesianFibration (pullback.snd p (simplicialLeftConeFunctor.map g)) :=
    isCartesianFibration_of_isPullback hXb' hp
  rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff,
    isCartesianEquivalence_leftConeRestrictionInclusion_iff]
  exact absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal g hg p hp
    (IsPullback.of_hasPullback _ _) hXb' (IsPullback.of_hasPullback _ _)

end MarkedSSet

end

end HigherToposTheory
