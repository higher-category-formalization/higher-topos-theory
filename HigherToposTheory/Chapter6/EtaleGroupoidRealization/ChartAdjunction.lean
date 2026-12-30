module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftCharts
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RightChart
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.BothRestrictions
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import LeanFormalizations.Quasicategories.CofinalComposition

/-! HTT 6.3.5.13, p. 626. Restrict the ambient transport adjunction
to the two fully faithful charts. The shifted section uses the convention
of Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem chartAdjunction
    {C D A B M N : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [A.Quasicategory] [B.Quasicategory] [M.Quasicategory] [N.Quasicategory]
    (g : C ⟶ D) (U : C _⦋0⦌) (i : D ⟶ M) (j : C ⟶ N)
    (hi : SimplicialMap.IsFullyFaithful i) (hj : SimplicialMap.IsFullyFaithful j)
    (F : M ⟶ N) (G : N ⟶ M) (adj : IsQuasicategoryLeftAdjoint F G)
    (E₀ : A ⟶ D) (E₁ : A ⟶ B) (b : B ⟶ C)
    (c : simplicialOvercategory (SSet.const (X := Δ[0]) U) ⟶ B)
    (e₀ : categoricalEquivalences E₀) (e₁ : categoricalEquivalences E₁)
    (ec : categoricalEquivalences c)
    (hc : c ≫ b = simplicialOvercategoryProjection (SSet.const U))
    (hl : AreHomotopic ((E₀ ≫ i) ≫ F) (E₁ ≫ b ≫ j))
    (hr : AreHomotopic (j ≫ G) (g ≫ i)) :
    IsEtaleInverseImage g := by
  let V : Δ[0] ⟶ C := SSet.const U
  let : (simplicialOvercategory V).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨d, hd, hd'⟩ := (categoricalEquivalences_iff_exists_inverse E₁).1 e₁
  have ed := (categoricalEquivalences_iff_exists_inverse d).2 ⟨E₁, hd', hd⟩
  let L := c ≫ d ≫ E₀
  have eL := categoricalEquivalences.comp_mem _ _ ec (categoricalEquivalences.comp_mem _ _ ed e₀)
  obtain ⟨e, he, he'⟩ := (categoricalEquivalences_iff_exists_inverse L).1 eL
  have hh : SimplicialMap.IsFullyFaithful L :=
    ((SimplicialMap.isGeometricEquivalence_iff L).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences L).2 eL)).1
  refine ⟨V, e, (categoricalEquivalences_iff_exists_inverse e).2 ⟨L, he', he⟩,
    isQuasicategoryLeftAdjoint_of_fullyFaithful (hh.comp hi) hj adj ?_ ?_⟩
  · have t := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hd').comp_right (b ≫ j)
    rw [Category.id_comp] at t
    have r := hl.comp_left (c ≫ d)
    rw [← hc]
    simpa only [L, Category.assoc] using
      (show AreHomotopic (c ≫ d ≫ E₀ ≫ i ≫ F) (c ≫ b ≫ j) from by
        simp only [Category.assoc] at r t
        exact r.trans (t.comp_left c))
  · have t := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he').comp_right i
    rw [Category.id_comp] at t
    simpa only [Category.assoc] using hr.trans (t.symm.comp_left g)

end
end HigherToposTheory.ShiftSection
