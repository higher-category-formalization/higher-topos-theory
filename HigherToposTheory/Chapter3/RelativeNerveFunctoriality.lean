module

public import HigherToposTheory.Chapter3.RelativeNerve

/-!
# Functoriality of the relative nerve in the diagram

This module covers
[HTT Remark 3.2.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214).
Functoriality in the diagram is `relativeNerveFunctor`. If every value of the
diagram is terminal, then a relative simplex is determined by its chain in
the indexing category, so the projection to the ordinary nerve is an
isomorphism. For the constant diagram at `Δ[0]` this gives
`relativeNerveConstPointIso`, whose forward map is the projection. For any
diagram, the induced map to the relative nerve of the constant point diagram,
followed by this isomorphism, is the projection of the diagram. The fiber of
the projection over an object is identified with the value of the diagram by
`relativeNerveFiberIso`. Here we also show that the inclusion of this value is
natural in the diagram.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C]

namespace RelativeNerve

/-- If every value of the diagram is terminal, a chain in the indexing
category has the relative simplex given by the unique maps into the values. -/
def terminalValuesSimplex {F : C ⥤ SSet.{u}} (hF : ∀ c, IsTerminal (F.obj c)) {n : ℕ}
    (σ : ComposableArrows C n) : Simplex F n where
  base := σ
  value j := (hF (σ.obj j)).from _
  compatible _ := (hF _).hom_ext _ _

end RelativeNerve

open RelativeNerve

/-- The section of the projection for a diagram with terminal values. -/
def relativeNerveTerminalSection (F : C ⥤ SSet.{u}) (hF : ∀ c, IsTerminal (F.obj c)) :
    nerve C ⟶ relativeNerve F where
  app _ := ↾fun σ ↦ terminalValuesSimplex hF σ
  naturality _ _ a := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact Simplex.ext_value rfl fun _ ↦ heq_of_eq ((hF _).hom_ext _ _)

/-- If every value of the diagram is terminal, the projection from the relative
nerve to the ordinary nerve is an isomorphism. -/
@[simps]
def relativeNerveIsoOfIsTerminal (F : C ⥤ SSet.{u}) (hF : ∀ c, IsTerminal (F.obj c)) :
    relativeNerve F ≅ nerve C where
  hom := relativeNerveProjection F
  inv := relativeNerveTerminalSection F hF
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact Simplex.ext_value rfl fun _ ↦ heq_of_eq ((hF _).hom_ext _ _)
  inv_hom_id := rfl

instance isIso_relativeNerveProjection_const_stdSimplex_zero :
    IsIso (relativeNerveProjection ((Functor.const C).obj (Δ[0] : SSet.{u}))) :=
  (relativeNerveIsoOfIsTerminal _ fun _ ↦ SSet.stdSimplex.isTerminalObj₀).isIso_hom

/-- The relative nerve of the constant diagram at `Δ[0]` is the ordinary
nerve; the forward map is the projection. -/
def relativeNerveConstPointIso :
    relativeNerve ((Functor.const C).obj (Δ[0] : SSet.{u})) ≅ nerve C :=
  relativeNerveIsoOfIsTerminal _ fun _ ↦ SSet.stdSimplex.isTerminalObj₀

@[simp]
theorem relativeNerveConstPointIso_hom :
    (relativeNerveConstPointIso (C := C)).hom =
      relativeNerveProjection ((Functor.const C).obj (Δ[0] : SSet.{u})) :=
  rfl

namespace RelativeNerve

/-- The unique transformation from a diagram to the constant diagram at `Δ[0]`.
This is the map to the terminal object of Mathlib's `Functor.isTerminalConst`. -/
def toConstPoint (F : C ⥤ SSet.{u}) : F ⟶ (Functor.const C).obj (Δ[0] : SSet.{u}) :=
  (Functor.isTerminalConst C SSet.stdSimplex.isTerminalObj₀).from F

theorem toConstPoint_unique {F : C ⥤ SSet.{u}} (η : F ⟶ (Functor.const C).obj (Δ[0] : SSet.{u})) :
    η = toConstPoint F :=
  (Functor.isTerminalConst C SSet.stdSimplex.isTerminalObj₀).hom_ext _ _

end RelativeNerve

/-- The canonical map from a relative nerve to the ordinary nerve, obtained by
applying the relative nerve to a transformation into the constant point diagram
and then using `relativeNerveConstPointIso`, is the projection. -/
@[reassoc]
theorem relativeNerveMap_comp_constPointIso_hom {F : C ⥤ SSet.{u}}
    (η : F ⟶ (Functor.const C).obj (Δ[0] : SSet.{u})) :
    relativeNerveMap η ≫ relativeNerveConstPointIso.hom = relativeNerveProjection F :=
  relativeNerveMap_projection η

/-- The inclusion of a value of the diagram as the fiber of the projection is
natural in the diagram. -/
@[reassoc]
theorem relativeNerveFiberInclusion_naturality {F G : C ⥤ SSet.{u}} (η : F ⟶ G) (a : C) :
    η.app a ≫ relativeNerveFiberInclusion G a =
      relativeNerveFiberInclusion F a ≫ relativeNerveMap η := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm ((η.app a).app d v) =
    (SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm v) ≫ η.app a
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- The canonical fiber identifications intertwine the actual map on the fibers
over an object with the map of diagram values. The first projection determines
the map on a fiber at the point, since its second projection is terminal. -/
theorem relativeNerveFiberIso_inv_naturality {F G : C ⥤ SSet.{u}} (η : F ⟶ G) (a : C)
    (m : pullback (relativeNerveProjection F)
        (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve C) ⟶
      pullback (relativeNerveProjection G)
        (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve C))
    (hm : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ relativeNerveMap η) :
    (relativeNerveFiberIso F a).inv ≫ m = η.app a ≫ (relativeNerveFiberIso G a).inv := by
  apply pullback.hom_ext
  · have hF : (relativeNerveFiberIso F a).inv ≫ pullback.fst _ _ = relativeNerveFiberInclusion F a :=
      (isPullback_relativeNerveFiber F a).isoPullback_hom_fst
    have hG : (relativeNerveFiberIso G a).inv ≫ pullback.fst _ _ = relativeNerveFiberInclusion G a :=
      (isPullback_relativeNerveFiber G a).isoPullback_hom_fst
    calc
      _ = ((relativeNerveFiberIso F a).inv ≫ pullback.fst _ _) ≫ relativeNerveMap η := by
        rw [Category.assoc, hm, Category.assoc]
      _ = η.app a ≫ ((relativeNerveFiberIso G a).inv ≫ pullback.fst _ _) := by
        rw [hF, hG, relativeNerveFiberInclusion_naturality]
      _ = _ := (Category.assoc _ _ _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The fiber of the canonical map `relativeNerveMap η ≫ relativeNerveConstPointIso.hom`
over an object `a` is the value of the diagram at `a`. -/
def relativeNerveConstPointFiberIso (F : C ⥤ SSet.{u})
    (η : F ⟶ (Functor.const C).obj (Δ[0] : SSet.{u})) (a : C) :
    pullback (relativeNerveMap η ≫ relativeNerveConstPointIso.hom)
        (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ _) ≅ F.obj a :=
  pullback.congrHom (relativeNerveMap_comp_constPointIso_hom η) rfl ≪≫ relativeNerveFiberIso F a

/-- The identification of the fiber is the canonical one: its inverse followed
by the pullback projection is the inclusion of the diagram value. -/
@[reassoc]
theorem relativeNerveConstPointFiberIso_inv_fst (F : C ⥤ SSet.{u})
    (η : F ⟶ (Functor.const C).obj (Δ[0] : SSet.{u})) (a : C) :
    (relativeNerveConstPointFiberIso F η a).inv ≫ pullback.fst _ _ =
      relativeNerveFiberInclusion F a := by
  rw [relativeNerveConstPointFiberIso, Iso.trans_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_fst, Category.comp_id]
  exact (isPullback_relativeNerveFiber F a).isoPullback_hom_fst

end

end HigherToposTheory
