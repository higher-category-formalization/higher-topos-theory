module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.MateSquares
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedInterval

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{u} := Δ[1]

private theorem boundaryPoint_whisker {C : SSet.{u}} :
    C ◁ stdSimplex.δ (0 : Fin 2) =
      fst C (Δ[0] : SSet.{u}) ≫ IntervalCorrespondence.intervalFace C 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- Assemble the two squares on the actual twisted parameter, preserving their
four faces, provided their top edges are the restrictions of the composite. -/
theorem glueMateSquares {C D : SSet.{u}}
    (l : I ⟶ (FunLeft C D : SSet))
    (r : I ⟶ (FunRight D C : SSet).op)
    (U V : (C ⊗ I) ⊗ I ⟶ C)
    (hUV : (IntervalCorrespondence.intervalFace C 1 ▷ I) ≫ U =
      (IntervalCorrespondence.intervalFace C 1 ▷ I) ≫ V)
    (hU₀ : IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫ U = fst C I)
    (hV₀ : IntervalCorrespondence.intervalFace (C ⊗ I) 0 ≫ V = fst C I)
    (hU₁ : IntervalCorrespondence.intervalFace (C ⊗ I) 1 ≫ U =
      (C ◁ fromFirstIdentity) ≫ composite l r)
    (hV₁ : IntervalCorrespondence.intervalFace (C ⊗ I) 1 ≫ V =
      (C ◁ fromSecondIdentity) ≫ composite l r) :
    ∃ p : Families C D I, p.left = l ∧ p.right = r ∧
      unitSquare p fromFirstIdentity = U ∧ unitSquare p fromSecondIdentity = V := by
  let P := twistedInterval_isPushout.{u}.map (tensorLeft C)
  let Q := P.map (tensorRight I)
  have h : ((C ◁ stdSimplex.δ (0 : Fin 2)) ▷ I) ≫ U =
      ((C ◁ stdSimplex.δ (0 : Fin 2)) ▷ I) ≫ V := by
    rw [boundaryPoint_whisker, comp_whiskerRight, Category.assoc, Category.assoc, hUV]
  let H := Q.desc U V h
  have hUH : ((C ◁ fromFirstIdentity) ▷ I) ≫ H = U := Q.inl_desc _ _ _
  have hVH : ((C ◁ fromSecondIdentity) ▷ I) ≫ H = V := Q.inr_desc _ _ _
  refine ⟨⟨l, r, ⟨H, ?_, ?_, ?_⟩⟩, rfl, rfl, hUH, hVH⟩
  · change IntervalCorrespondence.intervalFace (C ⊗ T I) 0 ≫ H = fst C (T I)
    apply P.hom_ext
    · change (C ◁ fromFirstIdentity) ≫ IntervalCorrespondence.intervalFace (C ⊗ T I) 0 ≫ H =
        (C ◁ fromFirstIdentity) ≫ fst C (T I)
      rw [← Category.assoc, ← intervalFace_whiskerRight, Category.assoc, hUH, hU₀,
        CartesianMonoidalCategory.whiskerLeft_fst]
    · change (C ◁ fromSecondIdentity) ≫ IntervalCorrespondence.intervalFace (C ⊗ T I) 0 ≫ H =
        (C ◁ fromSecondIdentity) ≫ fst C (T I)
      rw [← Category.assoc, ← intervalFace_whiskerRight, Category.assoc, hVH, hV₀,
        CartesianMonoidalCategory.whiskerLeft_fst]
  · change IntervalCorrespondence.intervalFace (C ⊗ T I) 1 ≫ H = composite l r
    apply P.hom_ext
    · change (C ◁ fromFirstIdentity) ≫ IntervalCorrespondence.intervalFace (C ⊗ T I) 1 ≫ H =
        (C ◁ fromFirstIdentity) ≫ composite l r
      rw [← Category.assoc, ← intervalFace_whiskerRight, Category.assoc, hUH, hU₁]
    · change (C ◁ fromSecondIdentity) ≫ IntervalCorrespondence.intervalFace (C ⊗ T I) 1 ≫ H =
        (C ◁ fromSecondIdentity) ≫ composite l r
      rw [← Category.assoc, ← intervalFace_whiskerRight, Category.assoc, hVH, hV₁]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, h⟩, _⟩
    exact False.elim h

end

end HigherToposTheory.AdjointFunctorCategories
