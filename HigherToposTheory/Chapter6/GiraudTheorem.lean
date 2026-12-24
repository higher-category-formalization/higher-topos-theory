module

public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter6.GiraudTopos
public import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
import Mathlib.Tactic.TFAE

/-!
# Giraud's theorem for ∞-topoi

[HTT Proposition 6.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=583) (April 9, 2017,
printed p. 565) and the equivalence (1) ⇔ (3) of
[HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547) (printed p. 529),
with presentability in the sense of HTT Definition 5.5.0.1 (`IsPresentableQuasicategory`).

The ∞-categorical Giraud axioms for `X` are:
1. `X` is presentable;
2. colimits in `X` are universal (`HasSmallUniversalColimits`);
3. coproducts in `X` are disjoint (`DisjointCoproductPullback.HasDisjointCoproducts`);
4. every groupoid object of `X` is effective (`IsEffectiveGroupoid`).

The proof of Proposition 6.1.5.3 begins with "Let `X` be an ∞-topos". As corrected in the
[erratum](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3344),
the hypothesis used is that `X` satisfies the four axioms above, and so it is here.

## Main statements

* `exists_finiteLimitPresheafLocalization_of_giraudAxioms`: **HTT Proposition 6.1.5.3.** Under the
  four axioms there are a small quasicategory `C` with finite limits and an accessible left exact
  localization `P(C) → X`. The quasicategory `X` lies in any ambient universe `max (u + 1) w`;
  smallness and presentability are measured by `u`.
* `isInfinityTopos_of_giraudAxioms`: **HTT Theorem 6.1.0.6, (3) ⇒ (1)**, in any ambient universe.
* `giraudAxioms_of_hasColimitDescent`: **(2) ⇒ (3)**, in any ambient universe. This is HTT
  Proposition 6.1.3.19 (`htt61319`), whose pullback hypothesis is discharged by HTT Corollary
  5.5.2.4 (`presentableHasPullbacks`).
* `isInfinityTopos_of_hasColimitDescent`: **(2) ⇒ (1)**, in any ambient universe.
* `isInfinityTopos_tfae`: **HTT Theorem 6.1.0.6**, the equivalence of (1), (2) and (3), in any
  ambient universe. Condition (2) is presentability together with `HasColimitDescent`, which is the
  descent condition as printed. The implications (1) ⇒ (2) and (1) ⇒ (3) use that an ∞-topos is
  presentable (`IsInfinityTopos.isPresentableQuasicategory_anyUniverse`, from HTT Theorem 5.5.1.1).
* `isInfinityTopos_iff_giraudAxioms`: (1) ⇔ (3), in any ambient universe.

The direction (3) ⇒ (1) applies the construction in `Chapter6/GiraudTopos`, which uses
accessibility in the form of HTT Definition 5.4.2.1. The two forms of presentability agree by
`isPresentableQuasicategory_iff_isIndPresentableQuasicategory` (HTT Theorem 5.5.1.1).
-/

public section

open CategoryTheory

universe u w

namespace HigherToposTheory

/-- **HTT Proposition 6.1.5.3.** Let `X` be a quasicategory satisfying the ∞-categorical Giraud
axioms: `X` is presentable, colimits in `X` are universal, coproducts in `X` are disjoint, and every
groupoid object of `X` is effective. Then there exist a small quasicategory `C` which admits finite
limits and an accessible left exact localization `L : P(C) → X`: `L` has a fully faithful right
adjoint `G`, `L` is left exact, and `L ≫ G` preserves small `τ`-filtered colimits for some small
regular `τ`. The ambient universe `max (u + 1) w` of `X` is arbitrary. -/
theorem exists_finiteLimitPresheafLocalization_of_giraudAxioms
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ∃ (L : PresheafAmbient.presheaves.{u, w} C ⟶ X)
        (G : X ⟶ PresheafAmbient.presheaves.{u, w} C),
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
          ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ G) τ :=
  GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hX) hUniversal hDisjoint
    hEffective

/-- **HTT Theorem 6.1.0.6, (3) ⇒ (1).** A quasicategory satisfying the ∞-categorical Giraud axioms
is an ∞-topos. The ambient universe `max (u + 1) w` of `X` is arbitrary. -/
theorem isInfinityTopos_of_giraudAxioms {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    IsInfinityTopos.{u, w} X :=
  isInfinityTopos_of_giraud ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hX)
    hUniversal hDisjoint hEffective

/-- **HTT Theorem 6.1.0.6, (1) ⇔ (3).** A quasicategory `X` is an ∞-topos if and only if it
satisfies the ∞-categorical Giraud axioms: `X` is presentable, colimits in `X` are universal,
coproducts in `X` are disjoint, and every groupoid object of `X` is effective. The ambient universe
`max (u + 1) w` of `X` is arbitrary. -/
theorem isInfinityTopos_iff_giraudAxioms {X : SSet.{max (u + 1) w}} [X.Quasicategory] :
    IsInfinityTopos.{u, w} X ↔
      IsPresentableQuasicategory.{u, max (u + 1) w} X ∧
        HasSmallUniversalColimits.{max (u + 1) w, u} X ∧
          DisjointCoproductPullback.HasDisjointCoproducts X ∧
            ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U :=
  ⟨fun hX ↦ ⟨hX.isPresentableQuasicategory_anyUniverse, hX.hasSmallUniversalColimits_anyUniverse,
      hX.hasDisjointCoproducts, hX.isEffectiveGroupoid⟩,
    fun ⟨hP, hU, hD, hE⟩ ↦ isInfinityTopos_of_giraudAxioms hP hU hD hE⟩

/-- **HTT Theorem 6.1.0.6, (2) ⇒ (3).** A presentable quasicategory satisfying descent for small
colimits satisfies the ∞-categorical Giraud axioms. The ambient universe `max (u + 1) w` of `X` is
arbitrary. -/
theorem giraudAxioms_of_hasColimitDescent {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hDesc : HasColimitDescent.{u, max (u + 1) w} X) :
    IsPresentableQuasicategory.{u, max (u + 1) w} X ∧
      HasSmallUniversalColimits.{max (u + 1) w, u} X ∧
        DisjointCoproductPullback.HasDisjointCoproducts X ∧
          ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U :=
  htt61319 presentableHasPullbacks.{u, w} hX hDesc

/-- **HTT Theorem 6.1.0.6, (2) ⇒ (1).** A presentable quasicategory satisfying descent for small
colimits is an ∞-topos. The ambient universe `max (u + 1) w` of `X` is arbitrary. -/
theorem isInfinityTopos_of_hasColimitDescent {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hDesc : HasColimitDescent.{u, max (u + 1) w} X) : IsInfinityTopos.{u, w} X :=
  let ⟨hP, hU, hD, hE⟩ := giraudAxioms_of_hasColimitDescent hX hDesc
  isInfinityTopos_of_giraudAxioms hP hU hD hE

/-- **HTT Theorem 6.1.0.6.** For a quasicategory `X` in any ambient universe `max (u + 1) w`, the
following are equivalent:
1. `X` is an ∞-topos;
2. `X` is presentable, and for every transformation `α : p → q` of diagrams `K^▷ → X` over a small
   simplicial set `K` such that `q` is a colimit diagram and `α|K` is a Cartesian transformation,
   `p` is a colimit diagram if and only if `α` is a Cartesian transformation
   (`HasColimitDescent`);
3. `X` satisfies the ∞-categorical Giraud axioms: it is presentable, colimits in `X` are universal,
   coproducts in `X` are disjoint, and every groupoid object of `X` is effective. -/
theorem isInfinityTopos_tfae {X : SSet.{max (u + 1) w}} [X.Quasicategory] :
    List.TFAE
      [IsInfinityTopos.{u, w} X,
        IsPresentableQuasicategory.{u, max (u + 1) w} X ∧ HasColimitDescent.{u, max (u + 1) w} X,
        IsPresentableQuasicategory.{u, max (u + 1) w} X ∧
          HasSmallUniversalColimits.{max (u + 1) w, u} X ∧
          DisjointCoproductPullback.HasDisjointCoproducts X ∧
            ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U] := by
  tfae_have 1 → 2 := fun hX ↦ ⟨hX.isPresentableQuasicategory_anyUniverse, hX.hasColimitDescent⟩
  tfae_have 2 → 3 := fun ⟨hP, hD⟩ ↦ giraudAxioms_of_hasColimitDescent hP hD
  tfae_have 3 → 1 := isInfinityTopos_iff_giraudAxioms.2
  tfae_finish

end HigherToposTheory
