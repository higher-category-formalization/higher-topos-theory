module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false

/-- Faithful relabeling with injective object map is injective in every
degree of the original ordinary nerve. -/
theorem nerveFunctor_map_mono_of_faithful_obj_injective {K L : Cat.{u, u}} (f : K ⟶ L)
    [f.toFunctor.Faithful] (hf : Function.Injective f.toFunctor.obj) :
    Mono (nerveFunctor.{u, u}.map f) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (CategoryTheory.mono_iff_injective _).2
  intro a b h
  let P : ComposableArrows K d.unop.len := a
  let Q : ComposableArrows K d.unop.len := b
  have hh : P ⋙ f.toFunctor = Q ⋙ f.toFunctor := h
  let eo (i : Fin (d.unop.len + 1)) : P.obj i = Q.obj i :=
    hf (Functor.congr_obj hh i)
  refine CategoryTheory.Functor.ext (F := P) (G := Q) eo (fun i j k ↦ ?_)
  apply f.toFunctor.map_injective
  rw [f.toFunctor.map_comp, f.toFunctor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hh k

namespace MarkedSimplicialPresheafDiagram.MarkedBarFamily

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {K L : Type u} [SmallCategory K] [SmallCategory L]

/-- For the original relative factorization, faithfulness of relabeling
is tested on the underlying label arrow. -/
instance degreeFactorizationPrecompose_faithful (J : L ⥤ degreeCat D d) (I : K ⥤ L) [I.Faithful] :
    (DegreeFactorization.precompose (F := F) (x := x) (v := v) J I).Faithful where
  map_injective h := Subtype.ext (I.map_injective (congrArg Subtype.val h))

/-- Injective relabeling stays injective on the original relative
factorizations because each connector and coefficient stays fixed. -/
theorem degreeFactorizationPrecompose_obj_injective (J : L ⥤ degreeCat D d) (I : K ⥤ L)
    (hI : Function.Injective I.obj) :
    Function.Injective (DegreeFactorization.precompose (F := F) (x := x) (v := v) J I).obj := by
  rintro ⟨a, α⟩ ⟨b, β⟩ h
  have w : a = b := hI (congrArg DegreeFactorization.label h)
  cases w
  have e : α = β := eq_of_heq (DegreeFactorization.mk.inj h).2
  rw [e]

/-- Faithful, object-injective relabeling induces a monomorphism of
original degreewise relative factorization nerves. -/
theorem mono_nerve_degreeFactorizationPrecompose (J : L ⥤ degreeCat D d) (I : K ⥤ L) [I.Faithful]
    (hI : Function.Injective I.obj) :
    Mono (nerveFunctor.{u, u}.map (DegreeFactorization.precompose (F := F) (x := x) (v := v) J I).toCatHom) := by
  let T := DegreeFactorization.precompose (F := F) (x := x) (v := v) J I
  let : T.toCatHom.toFunctor.Faithful := degreeFactorizationPrecompose_faithful J I
  exact nerveFunctor_map_mono_of_faithful_obj_injective T.toCatHom
    (degreeFactorizationPrecompose_obj_injective J I hI)

end MarkedSimplicialPresheafDiagram.MarkedBarFamily

end HigherToposTheory
