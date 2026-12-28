module

import all HigherToposTheory.Chapter7.CoherentNerveMonomorphisms
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter1.RelativeKanHomotopy
import all HigherToposTheory.Chapter7.SpacesPointClasses
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-! Lift the entire specified triangle interval along restriction at
the literal source point, ending at the prescribed underlying map. -/

open CategoryTheory Limits Opposite SSet MonoidalClosed HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

private abbrev pointRestriction {A B : KanCat.{u}} (a : A.obj _⦋0⦌) :=
  (MonoidalClosed.pre (pointHom (Y := A) a).hom).app B.obj

/-- Before forgetting the pointing homotopy, lift the whole specified
interval through exponent restriction. The lift has the actual original
map at its terminal endpoint and a strict pointed map at its start. -/
theorem exists_strictPointedMap_interval {A B : KanCat.{u}}
    (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌) (f : A ⟶ B)
    (q : (Δ[1] : SSet.{u}) ⟶ (ihom onePointSpace.{u}.obj).obj B.obj)
    (hq₁ : stdSimplex.δ (1 : Fin 2) ≫ q = functionSpaceDiagramPoint (pointHom (Y := B) b).hom)
    (hq₀ : stdSimplex.δ (0 : Fin 2) ≫ q = functionSpaceDiagramPoint ((pointHom (Y := A) a).hom ≫ f.hom)) :
    ∃ (g : A ⟶ B) (r : (Δ[1] : SSet.{u}) ⟶ (ihom A.obj).obj B.obj),
      g.hom.app (op ⦋0⦌) a = b ∧
      stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g.hom ∧
      stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f.hom ∧
      r ≫ pointRestriction (B := B) a = q := by
  let : B.obj.KanComplex := B.property
  let A₀ := (pointHom (Y := A) a).hom
  let : Mono A₀ := by
    let : ∀ d, Mono (A₀.app d) := fun d =>
      (mono_iff_injective _).2 (fun x y _ => Subsingleton.elim (α := PUnit.{u+1}) x y)
    exact NatTrans.mono_of_mono_app _
  let m := pointRestriction (B := B) a
  let : Fibration m := inferInstanceAs (Fibration ((MonoidalClosed.pre A₀).app B.obj))
  let x := SSet.yonedaEquiv (functionSpaceDiagramPoint f.hom)
  have hx : SSet.const (X := (Δ[0] : SSet.{u})) x = functionSpaceDiagramPoint f.hom := by
    apply SSet.yonedaEquiv.injective
    exact SSet.yonedaEquiv_const _
  have he : stdSimplex.δ (0 : Fin 2) ≫ q = SSet.const (m.app (op ⦋0⦌) x) := by
    rw [← SSet.const_comp x m, hx, hq₀]
    exact (functionSpaceDiagramPoint_pre A₀ f.hom).symm
  obtain ⟨r, hr, hr₀⟩ := exists_lift_of_anodyne m anodyneExtensions_deltaZero q x he
  let u₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ r)
  let g : A ⟶ B := ObjectProperty.homMk ((functionSpaceVertexEquiv A.obj B.obj).symm u₀)
  have hg : stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g.hom := by
    apply SSet.yonedaEquiv.injective
    change u₀ = SSet.yonedaEquiv (functionSpaceDiagramPoint g.hom)
    rw [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
    exact ((functionSpaceVertexEquiv A.obj B.obj).apply_symm_apply u₀).symm
  have hg' : A₀ ≫ g.hom = (pointHom (Y := B) b).hom := by
    apply diagramPoint_injective
    rw [← functionSpaceDiagramPoint_pre A₀ g.hom, ← hg]
    exact (Category.assoc _ _ _).trans ((congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hr).trans hq₁)
  have hg₀ : g.hom.app (op ⦋0⦌) a = b := by
    have h := congrArg (fun k : onePointSpace.{u}.obj ⟶ B.obj => k.app (op ⦋0⦌) PUnit.unit) hg'
    change g.hom.app (op ⦋0⦌) (A.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a) =
      B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b at h
    simpa only [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using h
  exact ⟨g, r, hg₀, hg, hr₀.trans hx, hr⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
