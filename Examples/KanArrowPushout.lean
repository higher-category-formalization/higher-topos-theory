module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.KanArrowPushout
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
Two copies of the moving edge of the walking arrow meet at their source
vertex. Attach their two-sheet Kan fibrations over the actual first outer
horn, and test the map induced by inclusion into the triangle.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

local instance : ModelCategory SSet.{0} := HigherToposTheory.kanQuillenModelCategory

private abbrev Sheets : SSet.{0} := (HigherToposTheory.discreteKan Bool).obj

private def sheetArrow : SSet.{0} ⥤ Arrow SSet.{0} where
  obj B := Arrow.mk (fst B Sheets)
  map f := Arrow.homMk (f ▷ Sheets) f (CartesianMonoidalCategory.whiskerRight_fst f Sheets)
  map_id B := by ext <;> simp
  map_comp f g := by ext <;> simp

private theorem sheetsFibration (B : SSet.{0}) : Fibration (fst B Sheets) :=
  (fibration_iff _).2 (MorphismProperty.of_isPullback
    (IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct
      B Sheets) terminalIsTerminal).flip (mem_fibrations (terminal.from Sheets)))

private theorem sheetSquare {A B : SSet.{0}} (f : A ⟶ B) :
    IsPullback (sheetArrow.map f).left (sheetArrow.obj A).hom
      (sheetArrow.obj B).hom (sheetArrow.map f).right := by
  change IsPullback (f ▷ Sheets) (fst A Sheets) (fst B Sheets) f
  have w := CartesianMonoidalCategory.whiskerRight_fst f Sheets
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ lift s.snd (s.fst ≫ snd B Sheets)) ?_ ?_ ?_⟩⟩
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, s.condition]
    · simp
  · intro s
    simp
  · intro s t ht₁ ht₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [CartesianMonoidalCategory.lift_fst] using ht₂
    · rw [CartesianMonoidalCategory.lift_snd, ← ht₁, Category.assoc,
        CartesianMonoidalCategory.whiskerRight_snd]

private theorem sheetMap_cartesian {A B : SSet.{0}} (f : A ⟶ B) :
    HigherToposTheory.IsKanHomotopyCartesian (sheetArrow.map f) := by
  let : Fibration (sheetArrow.obj B).hom := sheetsFibration B
  exact HigherToposTheory.isKanHomotopyCartesian_of_isPullback _ (sheetSquare f)

private theorem sheetArrow_isPushout {A B C D : SSet.{0}}
    {p : A ⟶ B} {q : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout p q i j) :
    IsPushout (sheetArrow.map p) (sheetArrow.map q) (sheetArrow.map i) (sheetArrow.map j) := by
  let w : CommSq (sheetArrow.map p) (sheetArrow.map q) (sheetArrow.map i) (sheetArrow.map j) :=
    ⟨by rw [← Functor.map_comp, ← Functor.map_comp, h.w]⟩
  apply IsPushout.of_isColimit' w
  apply PushoutCocone.isColimitAux'
  intro s
  have top : IsPushout (sheetArrow.map p).left (sheetArrow.map q).left
      (sheetArrow.map i).left (sheetArrow.map j).left :=
    h.map ((tensoringRight SSet.{0}).obj Sheets)
  let l₀ := top.desc s.inl.left s.inr.left (congrArg Arrow.Hom.left s.condition)
  let l₁ : (sheetArrow.obj D).right ⟶ s.pt.right :=
    h.desc s.inl.right s.inr.right (congrArg Arrow.Hom.right s.condition)
  have htl : (sheetArrow.map i).left ≫ l₀ = s.inl.left := top.inl_desc _ _ _
  have htr : (sheetArrow.map j).left ≫ l₀ = s.inr.left := top.inr_desc _ _ _
  have hbl : (sheetArrow.map i).right ≫ l₁ = s.inl.right := h.inl_desc _ _ _
  have hbr : (sheetArrow.map j).right ≫ l₁ = s.inr.right := h.inr_desc _ _ _
  have hl : l₀ ≫ s.pt.hom = (sheetArrow.obj D).hom ≫ l₁ := by
    apply top.hom_ext
    · calc
        _ = s.inl.left ≫ s.pt.hom := by rw [← Category.assoc, htl]
        _ = (sheetArrow.obj B).hom ≫ s.inl.right := Arrow.w s.inl
        _ = _ := by rw [← Category.assoc, Arrow.w (sheetArrow.map i), Category.assoc, hbl]
    · calc
        _ = s.inr.left ≫ s.pt.hom := by rw [← Category.assoc, htr]
        _ = (sheetArrow.obj C).hom ≫ s.inr.right := Arrow.w s.inr
        _ = _ := by rw [← Category.assoc, Arrow.w (sheetArrow.map j), Category.assoc, hbr]
  let l := Arrow.homMk l₀ l₁ hl
  have h₀ : sheetArrow.map i ≫ l = s.inl :=
    Arrow.hom_ext _ _ htl hbl
  have h₁ : sheetArrow.map j ≫ l = s.inr :=
    Arrow.hom_ext _ _ htr hbr
  refine ⟨l, h₀, h₁, fun {m} hm₀ hm₁ ↦ Arrow.hom_ext _ _ ?_ ?_⟩
  · exact top.hom_ext (congrArg Arrow.Hom.left (hm₀.trans h₀.symm))
      (congrArg Arrow.Hom.left (hm₁.trans h₁.symm))
  · exact h.hom_ext (congrArg Arrow.Hom.right (hm₀.trans h₀.symm))
      (congrArg Arrow.Hom.right (hm₁.trans h₁.symm))

/-- The actual output maps into the horn are different, and detection tests
the actual inclusion of the glued two sheets into the triangle. -/
example :
    HigherToposTheory.IsKanHomotopyCartesian (sheetArrow.map horn₂₀.ι₀₁) ∧
    HigherToposTheory.IsKanHomotopyCartesian (sheetArrow.map horn₂₀.ι₀₂) ∧
    (sheetArrow.map horn₂₀.ι₀₁).right ≠ (sheetArrow.map horn₂₀.ι₀₂).right ∧
    HigherToposTheory.IsKanHomotopyCartesian (sheetArrow.map (horn 2 (0 : Fin 3)).ι) := by
  let sq := sheetArrow_isPushout horn₂₀.isPushout
  let : Mono (sheetArrow.map (stdSimplex.δ (1 : Fin 2))).right := inferInstanceAs
    (Mono (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]))
  let : Mono (sheetArrow.map (stdSimplex.δ (1 : Fin 2))).left := by
    have h := sheetSquare (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
    exact h.mono_fst_of_mono
  obtain ⟨h₀, h₁, detect⟩ := HigherToposTheory.kanHomotopyCartesian_pushout sq
    (sheetMap_cartesian _) (sheetMap_cartesian _)
  refine ⟨h₀, h₁, ?_, (detect (sheetArrow.map (horn 2 (0 : Fin 3)).ι)).2 ⟨?_, ?_⟩⟩
  · intro h
    have hh : horn₂₀.ι₀₁.{0} ≫ (horn 2 0).ι = horn₂₀.ι₀₂ ≫ (horn 2 0).ι :=
      congrArg (fun f ↦ f ≫ (horn 2 0).ι) h
    have hn : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) ≠ stdSimplex.δ 1 := by
      intro he
      have hx := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[2] ↦
        stdSimplex.asOrderHom (SSet.yonedaEquiv f) (1 : Fin 2)) he
      exact (by decide : (1 : Fin 3) ≠ 2) hx
    exact hn (by simpa using hh)
  · rw [← Functor.map_comp]
    exact sheetMap_cartesian _
  · rw [← Functor.map_comp]
    exact sheetMap_cartesian _
