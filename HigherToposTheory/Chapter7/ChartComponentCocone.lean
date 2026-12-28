module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Geometric colimit labels for coproducts of representables

A geometric presentation can identify its components with the summands of a
presheaf of charts. This is enough for the component cocone in a single degree
on an arbitrary small site.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace HigherToposTheory.HypercoverInitiality

universe u
noncomputable section

variable {C : Type u} [SmallCategory C] {P : Cᵒᵖ ⥤ Type u}
  {I Y : Type u} [TopologicalSpace Y] {chart : I → C}

namespace ChartComponentCocone

/-- The leg on each representable is the constant map to that chart's geometric component. -/
abbrev cocone (presentation : P ≅ ∐ fun i ↦ yoneda.obj (chart i))
    (label : ConnectedComponents Y ≃ I) : Cocone P :=
  Cocone.mk (ConnectedComponents Y)
    (presentation.hom ≫ Sigma.desc fun i ↦ (yonedaEquiv (F := (Functor.const Cᵒᵖ).obj (ConnectedComponents Y))).symm (label.symm i))

set_option backward.isDefEq.respectTransparency false in
theorem onChart (presentation : P ≅ ∐ fun i ↦ yoneda.obj (chart i))
    (label : ConnectedComponents Y ≃ I) (i : I) :
    (Sigma.ι (fun j ↦ yoneda.obj (chart j)) i ≫ presentation.inv) ≫
        (cocone presentation label).ι = (yonedaEquiv (F := (Functor.const Cᵒᵖ).obj (ConnectedComponents Y))).symm (label.symm i) := by
  change (Sigma.ι _ i ≫ presentation.inv) ≫ (presentation.hom ≫ Sigma.desc _) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]

set_option backward.isDefEq.respectTransparency false in
/-- A coproduct chart presentation, with one genuine geometric component per summand,
supplies the universal component cocone. No distinguished point or terminal chart is needed. -/
def isColimit (presentation : P ≅ ∐ fun i ↦ yoneda.obj (chart i))
    (label : ConnectedComponents Y ≃ I) : IsColimit (cocone presentation label) where
  desc s := TypeCat.ofHom fun x ↦ yonedaEquiv
    ((Sigma.ι (fun j ↦ yoneda.obj (chart j)) (label x) ≫ presentation.inv) ≫ s.ι)
  fac s V := by
    let c := cocone presentation label
    let d : c.pt ⟶ s.pt := TypeCat.ofHom fun x ↦ yonedaEquiv
      ((Sigma.ι (fun j ↦ yoneda.obj (chart j)) (label x) ≫ presentation.inv) ≫ s.ι)
    have h : c.ι ≫ (Functor.const Cᵒᵖ).map d = s.ι := by
      apply (cancel_epi presentation.inv).1
      apply Sigma.hom_ext
      intro i
      let j := Sigma.ι (fun j ↦ yoneda.obj (chart j)) i ≫ presentation.inv
      rw [show Sigma.ι _ i ≫ presentation.inv ≫ c.ι ≫ (Functor.const Cᵒᵖ).map d =
          (j ≫ c.ι) ≫ (Functor.const Cᵒᵖ).map d by simp only [j, Category.assoc],
        show Sigma.ι _ i ≫ presentation.inv ≫ s.ι = j ≫ s.ι by simp only [j, Category.assoc],
        onChart]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      change yonedaEquiv
        ((Sigma.ι (fun j ↦ yoneda.obj (chart j)) (label (label.symm i)) ≫ presentation.inv) ≫ s.ι) = _
      let value (k : I) : s.pt :=
        yonedaEquiv (X := chart k) (F := (Functor.const Cᵒᵖ).obj s.pt)
          ((Sigma.ι (fun j ↦ yoneda.obj (chart j)) k ≫ presentation.inv) ≫ s.ι)
      exact congrArg value (label.apply_symm_apply i)
    exact NatTrans.congr_app h V
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro x
    let c := cocone presentation label
    let j := Sigma.ι (fun j ↦ yoneda.obj (chart j)) (label x) ≫ presentation.inv
    have h : c.ι ≫ (Functor.const Cᵒᵖ).map m = s.ι := by
      apply NatTrans.ext
      funext V
      exact hm V
    have he := congrArg (fun k ↦ yonedaEquiv (j ≫ k)) h
    rw [← Category.assoc, onChart, yonedaEquiv_comp, Equiv.apply_symm_apply] at he
    change m (label.symm (label x)) = _ at he
    rw [Equiv.symm_apply_apply] at he
    exact he

end ChartComponentCocone

end
end HigherToposTheory.HypercoverInitiality
