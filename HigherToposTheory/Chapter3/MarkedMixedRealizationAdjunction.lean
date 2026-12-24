module

public import HigherToposTheory.Chapter3.MarkedCoreAdjunction
public import Mathlib.CategoryTheory.Limits.Shapes.End
import all HigherToposTheory.Chapter3.MarkedCoreAdjunction

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (W : SimplexCategory ⥤ MarkedSSet.{u})

private def weightedTensor : SSet.{u} ⥤ SimplexCategory ⥤ MarkedSSet.{u} :=
  sharp ⋙ (curriedTensor MarkedSSet).flip ⋙ (Functor.whiskeringLeft _ _ _).obj W

private def weightedDiagrams :
    SimplicialObject SSet.{u} ⥤ SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ MarkedSSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (weightedTensor W)

/-- Thin realization of sharp rows with the specified marked simplex weights. -/
def mixedMarkedRealization : SimplicialObject SSet.{u} ⥤ MarkedSSet.{u} :=
  weightedDiagrams W ⋙ coendFunctor _ _

/-- The right-hand simplicial object consists of the sharp mapping spaces
out of the literal weights in each degree. -/
def mixedMarkedMatching : MarkedSSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (W.op ⋙ MonoidalClosed.internalHom).flip ⋙ (Functor.whiskeringRight _ _ _).obj markedCoreFunctor

private theorem weightedSharpAdjunction_pre {A B Z : MarkedSSet.{u}} {K : SSet.{u}}
    (w : A ⟶ B) (f : B ⊗ sharp.obj K ⟶ Z) :
    (weightedSharpAdjunction A).homEquiv K Z (w ▷ sharp.obj K ≫ f) =
      (weightedSharpAdjunction B).homEquiv K Z f ≫
        markedCoreFunctor.map ((MonoidalClosed.pre w).app Z) := by
  rw [weightedSharpAdjunction, weightedSharpAdjunction, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv]
  change (sharpCoreAdjunction.homEquiv K _)
      (MonoidalClosed.curry (w ▷ sharp.obj K ≫ f)) =
    (sharpCoreAdjunction.homEquiv K _) (MonoidalClosed.curry f) ≫ _
  rw [← MonoidalClosed.curry_pre_app, Adjunction.homEquiv_naturality_right]

variable {W} (X : SimplicialObject SSet.{u}) (Z : MarkedSSet.{u})

private def mixedHomTo (f : (mixedMarkedRealization W).obj X ⟶ Z) :
    X ⟶ (mixedMarkedMatching W).obj Z where
  app d := (weightedSharpAdjunction (W.obj d.unop)).homEquiv _ _
    (coend.ι ((weightedDiagrams W).obj X) d.unop ≫ f)
  naturality d e k := by
    let l := k.unop
    let A := weightedSharpAdjunction (W.obj e.unop)
    let B := weightedSharpAdjunction (W.obj d.unop)
    let j := coend.ι ((weightedDiagrams W).obj X) d.unop
    let j' := coend.ι ((weightedDiagrams W).obj X) e.unop
    change X.map k ≫ A.homEquiv _ _ (j' ≫ f) =
      B.homEquiv _ _ (j ≫ f) ≫ markedCoreFunctor.map ((MonoidalClosed.pre (W.map l)).app Z)
    rw [← Adjunction.homEquiv_naturality_left A, ← weightedSharpAdjunction_pre, ← Category.assoc, ← Category.assoc]
    exact congrArg (A.homEquiv _ _) (congrArg (· ≫ f) (coend.condition ((weightedDiagrams W).obj X) l))

private def mixedHomFrom (f : X ⟶ (mixedMarkedMatching W).obj Z) :
    (mixedMarkedRealization W).obj X ⟶ Z :=
  coend.desc (F := (weightedDiagrams W).obj X)
    (fun d ↦ ((weightedSharpAdjunction (W.obj d)).homEquiv _ _).symm (f.app (op d)))
    (fun {d e} k ↦ by
      let A := weightedSharpAdjunction (W.obj d)
      let B := weightedSharpAdjunction (W.obj e)
      let g := (A.homEquiv _ Z).symm (f.app (op d))
      let h := (B.homEquiv _ Z).symm (f.app (op e))
      change _ ◁ sharp.map (X.map k.op) ≫ g = W.map k ▷ _ ≫ h
      apply (A.homEquiv _ Z).injective
      change A.homEquiv _ _ ((sharp ⋙ tensorLeft (W.obj d)).map (X.map k.op) ≫ g) =
        A.homEquiv _ _ (W.map k ▷ _ ≫ h)
      rw [Adjunction.homEquiv_naturality_left A, weightedSharpAdjunction_pre]
      change X.map k.op ≫ A.homEquiv _ _ ((A.homEquiv _ _).symm (f.app (op d))) =
        B.homEquiv _ _ ((B.homEquiv _ _).symm (f.app (op e))) ≫ _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact f.naturality k.op)

/-- The coend and marked mapping spaces form the actual weighted
realization adjunction, with no restriction on the simplex operators. -/
def mixedMarkedRealizationAdjunction (W : SimplexCategory ⥤ MarkedSSet.{u}) :
    mixedMarkedRealization W ⊣ mixedMarkedMatching W := by
  refine Adjunction.mkOfHomEquiv {
    homEquiv := fun X Z ↦ ⟨mixedHomTo X Z, mixedHomFrom X Z, ?_, ?_⟩
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · intro f
    apply coend.hom_ext (F := (weightedDiagrams W).obj X)
    intro d
    change _ ≫ mixedHomFrom X Z (mixedHomTo X Z f) = _
    rw [mixedHomFrom, coend.ι_desc]
    exact Equiv.symm_apply_apply _ _
  · intro f
    apply NatTrans.ext
    funext d
    change (weightedSharpAdjunction (W.obj d.unop)).homEquiv _ _
      (coend.ι ((weightedDiagrams W).obj X) d.unop ≫ mixedHomFrom X Z f) = _
    rw [mixedHomFrom, coend.ι_desc, Equiv.apply_symm_apply]
  · intro X' X Z f g
    apply coend.hom_ext (F := (weightedDiagrams W).obj X')
    intro d
    change _ ≫ mixedHomFrom X' Z (f ≫ g) = _ ≫ coend.map ((weightedDiagrams W).map f) ≫ mixedHomFrom X Z g
    rw [mixedHomFrom, coend.ι_desc, coend.ι_map_assoc, mixedHomFrom, coend.ι_desc]
    exact Adjunction.homEquiv_naturality_left_symm
      (weightedSharpAdjunction (W.obj d)) (f.app (op d)) (g.app (op d))
  · intro X Y Z f g
    apply NatTrans.ext
    funext d
    change (weightedSharpAdjunction (W.obj d.unop)).homEquiv _ _
      (coend.ι ((weightedDiagrams W).obj X) d.unop ≫ (f ≫ g)) =
    (weightedSharpAdjunction (W.obj d.unop)).homEquiv _ _
      (coend.ι ((weightedDiagrams W).obj X) d.unop ≫ f) ≫
      (ihom (W.obj d.unop) ⋙ markedCoreFunctor).map g
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right]

end

end HigherToposTheory.MarkedSSet
