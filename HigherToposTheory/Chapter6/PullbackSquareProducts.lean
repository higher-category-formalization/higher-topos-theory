module

public import HigherToposTheory.Chapter6.SelfProductSquares
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.SliceProducts
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Pullback squares over a final object and products in the homotopy category
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

private theorem nonempty_isLimit_binaryFan {v w : C _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const v) (SSet.const w))
    {ev₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) v}
    {ev₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) w}
    (h₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm ev₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ q) :
    Nonempty (IsLimit (BinaryFan.mk (homMk ev₁) (homMk ev₂))) := by
  have hex {a : C _⦋0⦌} (f : HomotopyCategory.mk a ⟶ .mk v) (g : HomotopyCategory.mk a ⟶ .mk w) :
      ∃ k, k ≫ homMk ev₁ = f ∧ k ≫ homMk ev₂ = g := by
    obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨k, hk⟩ := hlim.exists_sliceSourceHom_comp_eq hq h₁ h₂ f g
    exact ⟨sliceSourceHom k, sliceSourceHom_comp_homMk k, hk⟩
  have hext {a : C _⦋0⦌} {k k' : HomotopyCategory.mk a ⟶ .mk _}
      (h : k ≫ homMk ev₁ = k' ≫ homMk ev₁) (h' : k ≫ homMk ev₂ = k' ≫ homMk ev₂) : k = k' := by
    obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (k ≫ homMk ev₁)
    obtain ⟨l, rfl⟩ := exists_sliceSourceHom_eq k hf.symm
    obtain ⟨l', rfl⟩ := exists_sliceSourceHom_eq k' (h.symm.trans hf.symm)
    rw [hlim.eq_of_sliceSourceHom_comp_eq hq h₁ h₂ h']
  choose lift hl₁ hl₂ using fun s : BinaryFan (HomotopyCategory.mk v) (HomotopyCategory.mk w) ↦
    hex (a := HomotopyCategory.objEquiv s.pt) s.fst s.snd
  exact ⟨BinaryFan.isLimitMk lift hl₁ hl₂ fun s m h h' ↦
    hext (a := HomotopyCategory.objEquiv s.pt) (h.trans (hl₁ s).symm) (h'.trans (hl₂ s).symm)⟩

/-- **Pullback squares over a final object.** The pullback of two morphisms to a final object is
their product in the homotopy category. -/
theorem IsPullbackSquare.nonempty_isLimit_binaryFan {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) {z a b y : C _⦋0⦌} {f' : Edge z a} {g' : Edge z b} {f : Edge a y}
    {g : Edge b y} (h : IsSquareWithSides σ f' g' f g) (hy : IsFinal C y) :
    Nonempty (IsLimit (BinaryFan.mk (homMk f') (homMk g'))) := by
  obtain ⟨q, ev₁, ev₂, hlim, hq, h₁, h₂, h₃, h₄⟩ := hσ.exists_isLimitDiagram_pair h
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hπ : categoricalEquivalences π := by
    have hπ' := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hy
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ'
    exact categoricalEquivalence_of_rlp_monomorphisms hπ'
  have hlim' : IsLimitDiagram (q ≫ π) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hπ q).2 hlim
  have hq' : simplicialJoinInr _ _ ≫ q ≫ π = coprod.desc (SSet.const a) (SSet.const b) := by
    rw [← Category.assoc, hq]
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex]
    · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex]
  have hz : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q ≫ π) = z := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (ev₁.map π).src_eq.symm.trans ((congrArg (C.δ 1) h₃).trans f'.src_eq)
  subst hz
  refine HigherToposTheory.nonempty_isLimit_binaryFan hlim' hq' ?_ ?_
  · rw [← h₃, ← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 0).inv,
      ← h₁, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← h₄, ← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 0).inv,
      ← h₂, SSet.yonedaEquiv_symm_comp]
    rfl

end

end HigherToposTheory
