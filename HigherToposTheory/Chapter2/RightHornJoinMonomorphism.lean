module

public import HigherToposTheory.Chapter2.RelativeUndercategoryLifting
public import HigherToposTheory.Chapter2.StandardHornBoundaryJoin
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions

/-!
# Joining a right horn with a monomorphism

The right-horn case of HTT Lemma 2.1.2.3 (April 9, 2017, printed p. 62,
PDF p. 80) specializes the general right-anodyne join comparison.
The boundary computations remain available in the Book.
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
  let k := (SSet.horn.{u} (m + 1) i).ι
  have hk : IsRightAnodyne k := by
    intro X Y q hq
    exact hq m i hi
  exact innerAnodyneExtensions_of_isPushout_rightAnodyne_join k hk j po hs ht

end HigherToposTheory
