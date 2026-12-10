module

public import HigherToposTheory.Chapter2.NerveInnerFibrations
public import HigherToposTheory.Chapter2.NerveSourceLifts
public import HigherToposTheory.Chapter2.NerveTriangleLifts

import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Left fibrations of ordinary nerves

HTT Proposition 2.1.1.3 characterizes the ordinary functors whose nerves
are left fibrations. Inner horn lifting is automatic for ordinary nerves.
The left outer horns of dimensions one, two, and three test source lifts,
surjectivity of the hom-set comparison, and injectivity of that comparison.
Higher-dimensional horns contain the entire 2-truncation of their simplices.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A map is a left fibration if it lifts against every horn with omitted
face index strictly below the simplex dimension (HTT Definition 2.0.0.3). -/
@[expose] def IsLeftFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) →
    HasLiftingProperty (horn (n + 1) i).ι p

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- An ordinary functor is cofibered in groupoids if every arrow of the base
lifts from a prescribed source, and every arrow of the source gives a
bijective comparison to the fiber product of hom sets (HTT Definition 2.1.1.1). -/
@[expose] def CofiberedInGroupoids (F : C ⥤ D) : Prop :=
  (∀ (x : C) (y : D) (f : F.obj x ⟶ y),
    ∃ (x' : C) (g : x ⟶ x') (h : F.obj x' = y), F.map g ≫ eqToHom h = f) ∧
  (∀ {x y : C} (f : x ⟶ y) (z : C), Function.Bijective (nerveArrowFactorizationMap F f z))

private theorem isIso_truncation_two_horn {n : ℕ} (hn : 3 < n) (i : Fin (n + 1)) :
    IsIso ((truncation.{u} 2).map (horn.{u} n i).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  obtain ⟨⟨⟨m⟩, hm⟩⟩ := d
  have hdim : m ≤ 2 := hm
  change IsIso ((horn.{u} n i).ι.app (op ⦋m⦌))
  apply (isIso_iff_bijective _).mpr
  refine ⟨Subtype.val_injective, fun s => ⟨⟨s, ?_⟩, rfl⟩⟩
  rw [horn_obj_eq_univ i m (by omega)]
  exact Set.mem_univ s

/-- The relative horn tests of dimension greater than three are automatic
for maps of ordinary nerves. The 2-truncation of such a horn inclusion is
an isomorphism, and the nerve map is a map between 2-coskeleta. -/
theorem nerveMap_hasLiftingProperty_horn_of_three_lt (F : C ⥤ D) {n : ℕ}
    (hn : 3 < n) (i : Fin (n + 1)) :
    HasLiftingProperty (horn n i).ι (nerveMap F) := by
  have := isIso_truncation_two_horn.{max u v} hn i
  have restricted : HasLiftingProperty ((truncation 2).map (horn n i).ι)
      ((truncation 2).map (nerveMap F)) := inferInstance
  let compare := Nerve.cosk₂Iso.{v, u}
  have e : Arrow.mk (nerveMap F) ≅
      Arrow.mk ((SSet.Truncated.cosk 2).map ((truncation 2).map (nerveMap F))) :=
    Arrow.isoMk (compare.app (Cat.of C)) (compare.app (Cat.of D))
      (compare.hom.naturality F.toCatHom).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_right (horn n i).ι e).mpr
    (((coskAdj 2).hasLiftingProperty_iff (horn n i).ι ((truncation 2).map (nerveMap F))).mp
      restricted)

/-- An ordinary functor is cofibered in groupoids exactly when its nerve map
is a left fibration (HTT Proposition 2.1.1.3). -/
theorem cofiberedInGroupoids_iff_isLeftFibration_nerveMap (F : C ⥤ D) :
    CofiberedInGroupoids F ↔ IsLeftFibration (nerveMap F) := by
  constructor
  · rintro ⟨source, bijective⟩ n i hi
    by_cases hzero : i = 0
    · subst i
      obtain _ | _ | _ | n := n
      · exact (nerveMap_lifting_sourceHorn_iff_arrowLift F).mpr source
      · exact (nerveMap_lifting_leftTwoHorn_iff_surjective F).mpr
          (fun f z => (bijective f z).surjective)
      · exact (nerveMap_lifting_leftThreeHorn_iff_injective F).mpr
          (fun f z => (bijective f z).injective)
      · exact nerveMap_hasLiftingProperty_horn_of_three_lt F (by omega) 0
    · exact (innerFibration_nerveMap F).mem _
        (horn_ι_mem_innerHornInclusions (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hzero)) hi)
  · intro lift
    refine ⟨(nerveMap_lifting_sourceHorn_iff_arrowLift F).mp (lift 0 0 (by decide)), ?_⟩
    intro x y f z
    exact ⟨(nerveMap_lifting_leftThreeHorn_iff_injective F).mp (lift 2 0 (by decide)) f z,
      (nerveMap_lifting_leftTwoHorn_iff_surjective F).mp (lift 1 0 (by decide)) f z⟩

end HigherToposTheory
