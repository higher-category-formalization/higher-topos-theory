module

public import HigherToposTheory.Chapter2.RelativeUndercategoryLifting
public import HigherToposTheory.Chapter2.StandardHornBoundaryJoin
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Joining a right horn with a monomorphism

The boundary tests in the proof of HTT Lemma 2.1.2.3 (April 9, 2017,
printed p. 62, PDF p. 80) are transported to relative undercategories.
Mathlib's characterization of lifting against monomorphisms extends
those tests to arbitrary inclusions of simplicial sets.

The first branch of the full criterion is also proved for the
[companion join](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/JoinInnerAnodyneExtensions.lean).
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- The pushout obtained by joining a right horn with any monomorphism
in the second factor maps to the ambient join by an inner-anodyne map. -/
theorem innerAnodyneExtensions_of_isPushout_rightHorn_join {A B Q : SSet.{u}}
    (j : A ⟶ B) [Mono j] {m : ℕ} (i : Fin (m + 2)) (hi : 0 < i)
    {s : simplicialJoin (Δ[m + 1] : SSet) A ⟶ Q}
    {t : simplicialJoin (Λ[m + 1, i] : SSet) B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 (Λ[m + 1, i] : SSet) ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin (Δ[m + 1] : SSet.{u}) B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 B)) :
    SSet.innerAnodyneExtensions v := by
  intro X Y q hq
  let k := (SSet.horn.{u} (m + 1) i).ι
  apply (hasLiftingProperty_join_iff_relativeUndercategory j k q po hs ht).2
  intro p
  have lifts : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (simplicialUndercategoryRelativeComparison k p q) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    let b := (SSet.boundary.{u} n).ι
    let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
      (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u}) k b
    have hv : SSet.innerAnodyneExtensions P.ι :=
      standardHornBoundaryJoin_innerAnodyne i hi P.isPushout.flip P.inr_ι P.inl_ι
    exact (hasLiftingProperty_join_iff_relativeUndercategory b k q
      P.isPushout P.inl_ι P.inr_ι).1 (hv q hq) p
  exact lifts j (show Mono j from inferInstance)

end HigherToposTheory
