module

public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Category.Cat.AsSmall
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The strict colimit of the relative-nerve left adjoint

In the spaces reduction of [HTT 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
we can apply the left adjoint of Remark 3.2.5.5 to a whole arrow over
`N(Δᵒᵖ)`. Forgetting the arrow out of the last vertex gives a colimit
cocone with apex the *input* simplicial set. Thus the map of colimits is
the original map of totals, even before passage to the homotopy category.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

variable {C : Type u} [SmallCategory C] (X : Over (nerve C))

/-- Forget the arrow out of the last vertex. -/
@[expose] def freeCocone : Cocone (leftAdjointFunctor.obj X) where
  pt := X.left
  ι := { app := fun _ ↦ { app := fun _ ↦ ↾fun s ↦ s.simplex }
         naturality := fun _ _ _ ↦ rfl }

variable {X} (s : Cocone (leftAdjointFunctor.obj X))

private def descAt {d : SimplexCategoryᵒᵖ} (x : X.left.obj d) : s.pt.obj d :=
  (s.ι.app ((X.hom.app d x).obj (Fin.last _))).app d ⟨x, _, rfl, 𝟙 _⟩

private theorem descAt_eq {d : SimplexCategoryᵒᵖ} {c : C} (t : LeftAdjointSimplex X c d) :
    descAt s t.simplex = (s.ι.app c).app d t := by
  obtain ⟨x, σ, h, f⟩ := t
  subst σ
  let a : LeftAdjointSimplex X ((X.hom.app d x).obj (Fin.last _)) d := ⟨x, _, rfl, 𝟙 _⟩
  have e := NatTrans.congr_app (s.w f) d
  have hh : (s.ι.app _).app d (a.postcomp f) = descAt s x := ConcreteCategory.congr_hom e a
  simpa only [a, LeftAdjointSimplex.postcomp, Category.id_comp] using hh.symm

/-- Each simplex has a canonical representative at its last vertex; simplicial
restriction can change that vertex, but does not change the cocone value. -/
def freeCoconeIsColimit (X : Over (nerve C)) : IsColimit (freeCocone X) where
  desc s :=
    { app := fun _ ↦ ↾(descAt s)
      naturality := by
        intro d e f
        apply ConcreteCategory.hom_ext
        intro x
        let a : LeftAdjointSimplex X ((X.hom.app d x).obj (Fin.last _)) d := ⟨x, _, rfl, 𝟙 _⟩
        exact (descAt_eq s (a.restrict f)).trans ((s.ι.app _).naturality_apply f a) }
  fac s c := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    exact fun t ↦ descAt_eq s t
  uniq s m h := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    let c := (X.hom.app d x).obj (Fin.last _)
    let a : LeftAdjointSimplex X c d := ⟨x, _, rfl, 𝟙 _⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h c) d) a

/-- This is a comparison of arrows, on every leg. -/
theorem freeCocone_naturality {Y : Over (nerve C)} (f : X ⟶ Y) (c : C) :
    (freeCocone X).ι.app c ≫ f.left =
      (leftAdjointFunctor.map f).app c ≫ (freeCocone Y).ι.app c := rfl

end HigherToposTheory.RelativeNerve
