module

public import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
public import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed

/-!
# Inverse images of strongly reflective subcategories (HTT Lemma 5.5.4.17)

[HTT, Lemma 5.5.4.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=501) (April 9, 2017,
printed p. 483), for a colimit-preserving functor `f` between presentable ∞-categories. The right
adjoint `f*` exists by HTT Corollary 5.5.2.9
(`ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable`). The statement for a
given right adjoint is `IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint`.
-/

open CategoryTheory SSet

universe u

public noncomputable section

namespace HigherToposTheory.PresentableSectionLocalization

/-- **HTT Lemma 5.5.4.17.** Let `f : C ⟶ D` be a functor between presentable quasicategories
which preserves `u`-small colimits, and let `C₀ ⊆ C` be strongly reflective. Then `f` has a right
adjoint `g`, and the full subcategory `D₀ ⊆ D` of the objects `d` with `g d ∈ C₀` is strongly
reflective. -/
theorem IsStronglyReflectiveSubcategory.exists_rightAdjoint_inverseImage
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (hf : PresheafAmbient.PreservesSmallColimits.{u} f) {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStronglyReflectiveSubcategory.{u, u + 1} P) :
    ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g ∧
      IsStronglyReflectiveSubcategory.{u, u + 1} (P.inverseImage (mapHomotopyCategory g)) := by
  obtain ⟨g, hg⟩ :=
    ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable.{u} hC hD.1.1 hf
  exact ⟨g, hg, hP.inverseImage_rightAdjoint hC hD hg⟩

end HigherToposTheory.PresentableSectionLocalization
