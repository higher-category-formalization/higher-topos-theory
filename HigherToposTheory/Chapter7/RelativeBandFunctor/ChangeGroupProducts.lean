module

import HigherToposTheory.Foundations.NaturalMonoidStructures
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! # Group objects and changes of chosen finite products -/

open CategoryTheory Limits
open scoped CategoryTheory.MonObj

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {C : Type*} [Category* C]

@[instance_reducible]
private def idMonoidal (a b : CartesianMonoidalCategory C) :
    @Functor.Monoidal C _ a.toMonoidalCategory C _ b.toMonoidalCategory (𝟭 C) :=
  @Functor.Monoidal.ofChosenFiniteProducts C _ a C _ b (𝟭 C) inferInstance

@[instance_reducible]
private def grpObjChangeProducts (a b : CartesianMonoidalCategory C) {M : C}
    (G : @GrpObj C _ a M) : @GrpObj C _ b M :=
  @Functor.grpObjObj C _ a C _ b (𝟭 C) (idMonoidal a b) M G

private theorem grpObjChangeProducts_mul (a b : CartesianMonoidalCategory C) {M T : C}
    (G : @GrpObj C _ a M) (f g : T ⟶ M) :
    (letI := a; letI := G; f * g) = (letI := b; letI := grpObjChangeProducts a b G; f * g) :=
  @Functor.map_mul C C _ a _ b M T G.toMonObj (𝟭 C) (idMonoidal a b) f g

private theorem isMonHom_changeProducts (a b : CartesianMonoidalCategory C) {M N : C}
    (G : @GrpObj C _ a M) (H : @GrpObj C _ a N)
    (f : M ⟶ N) (h : @IsMonHom C _ a.toMonoidalCategory M N G.toMonObj H.toMonObj f) :
    @IsMonHom C _ b.toMonoidalCategory M N (grpObjChangeProducts a b G).toMonObj
      (grpObjChangeProducts a b H).toMonObj f :=
  @Functor.map.instIsMonHom C _ a.toMonoidalCategory C _ b.toMonoidalCategory (𝟭 C)
    (idMonoidal a b).toLaxMonoidal M N G.toMonObj H.toMonObj f h

end

end HigherToposTheory.RelativeBandFunctor
