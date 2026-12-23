module

public import HigherToposTheory.Chapter6.GiraudTheorem
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.SmallColimitDescent

/-!
# Further forms of Giraud's theorem

Two consequences of [HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
(April 9, 2017, printed p. 529), which is `isInfinityTopos_tfae`.

* `isInfinityTopos_tfae_isIndPresentableQuasicategory`: the theorem in every ambient universe
  `max (u + 1) w`, with presentability read as in HTT Definitions 5.4.2.1 and 5.5.0.1: `X` has small
  colimits and is equivalent to `Ind_κ(C₀)` for a small ∞-category `C₀` and a small regular cardinal
  `κ`. Since `Ind_κ(C₀)` lies in `SSet.{u + 1}`, its lift to the universe of `X` is used
  (`IsIndPresentableQuasicategory`).
* `isInfinityTopos_tfae_isIndAccessible`: the same for `X : SSet.{u + 1}`, where no lift is needed
  (`IsIndAccessible`).
* `IsPresentableQuasicategory.isInfinityTopos_iff_universal_and_cartesianArrowPushouts`: the
  converse of HTT Proposition 6.1.3.10, stated in
  [HTT Remark 6.1.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=567) (printed p. 549).
  A presentable quasicategory is an ∞-topos if and only if its small colimits are universal and
  Cartesian transformations are stable under pushouts in `Fun(Δ¹, X)`. The ambient universe is
  arbitrary.
-/

public section

open CategoryTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)

universe u w

namespace HigherToposTheory

/-- **HTT Theorem 6.1.0.6**, with presentability in conditions (2) and (3) expressed through HTT
Definition 5.4.2.1, for `X` in any ambient universe `max (u + 1) w`: `X` is equivalent to the lift
of `Ind_κ(C₀)` to this universe, for a small ∞-category `C₀` and a small regular cardinal `κ`, and
`X` has small colimits. -/
theorem isInfinityTopos_tfae_isIndPresentableQuasicategory {X : SSet.{max (u + 1) w}}
    [X.Quasicategory] :
    List.TFAE
      [IsInfinityTopos.{u, w} X,
        IsIndPresentableQuasicategory.{u, w} X ∧ HasColimitDescent.{u, max (u + 1) w} X,
        IsIndPresentableQuasicategory.{u, w} X ∧
          HasSmallUniversalColimits.{max (u + 1) w, u} X ∧
          DisjointCoproductPullback.HasDisjointCoproducts X ∧
            ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U] := by
  rw [← isPresentableQuasicategory_iff_isIndPresentableQuasicategory]
  exact isInfinityTopos_tfae.{u, w}

/-- **HTT Theorem 6.1.0.6** for `X : SSet.{u + 1}`, with presentability in conditions (2) and (3)
expressed through HTT Definition 5.4.2.1: `X` is equivalent to `Ind_κ(C₀)` for a small ∞-category
`C₀` and a small regular cardinal `κ`, and `X` has small colimits. In this universe the condition is
equivalent to the one in `isInfinityTopos_tfae_isIndPresentableQuasicategory`, since both are
equivalent to `IsPresentableQuasicategory`; here `Ind_κ(C₀)` occurs without a universe lift. -/
theorem isInfinityTopos_tfae_isIndAccessible {X : SSet.{u + 1}} [X.Quasicategory] :
    List.TFAE
      [IsInfinityTopos.{u, u + 1} X,
        (IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X) ∧
          HasColimitDescent.{u, u + 1} X,
        (IsIndAccessible.{u} X ∧ AdmitsSmallColimits.{u, u + 1} X) ∧
          HasSmallUniversalColimits.{u + 1, u} X ∧
          DisjointCoproductPullback.HasDisjointCoproducts X ∧
            ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U] := by
  rw [← isPresentableQuasicategory_iff_isIndAccessible]
  exact isInfinityTopos_tfae.{u, u + 1}

/-- **HTT Remark 6.1.3.11**, the converse of HTT Proposition 6.1.3.10. A presentable quasicategory
`X` is an ∞-topos if and only if small colimits in `X` are universal and, in every pushout square of
`Fun(Δ¹, X)` whose two maps out of the initial corner are Cartesian transformations, the other two
maps are Cartesian transformations. -/
theorem IsPresentableQuasicategory.isInfinityTopos_iff_universal_and_cartesianArrowPushouts
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X) :
    IsInfinityTopos.{u, w} X ↔
      HasSmallUniversalColimits.{max (u + 1) w, u} X ∧ HasCartesianArrowPushouts X :=
  (isInfinityTopos_tfae.{u, w}.out 1 2).trans <| (and_iff_right hX).trans
    (IsPresentableQuasicategory.universal_and_cartesianArrowPushouts_iff_hasColimitDescent.{u, w}
      hX).symm

end HigherToposTheory
