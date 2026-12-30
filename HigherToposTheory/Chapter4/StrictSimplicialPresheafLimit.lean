module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# The strict enriched limit of a small simplicial diagram

A family with parameter `K` is a cone when it commutes with the full
simplicial action of the index. Evaluating such cones on standard simplices
constructs the simplicial set representing these families. This is the
ordinary enriched limit applied after injective replacement in the
homotopy-limit criterion of HTT Remark A.3.3.13.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (snd)
open scoped Simplicial

namespace HigherToposTheory.SimplicialPresheaf

noncomputable section

universe u

variable {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)

/-- A family of actual legs which is compatible with all index hom simplices. -/
@[ext] structure StrictCone (K : SSet.{u}) where
  leg (x : B) : K ⟶ P.value x
  compatibility (x y : B) : (x ⟶[SSet.{u}] y) ◁ leg y ≫ P.action x y = snd _ _ ≫ leg x

namespace StrictCone

variable {P} {K L M : SSet.{u}}

/-- Restriction changes only the parameter. -/
@[expose, simps] def restrict (c : StrictCone P K) (a : L ⟶ K) : StrictCone P L where
  leg x := a ≫ c.leg x
  compatibility x y := by
    rw [whiskerLeft_comp, Category.assoc, c.compatibility, ← Category.assoc]
    rw [← id_tensorHom, CartesianMonoidalCategory.tensorHom_snd, Category.assoc]

@[simp] theorem restrict_id (c : StrictCone P K) : c.restrict (𝟙 K) = c := by
  apply StrictCone.ext
  funext x
  exact Category.id_comp _

@[simp] theorem restrict_comp (c : StrictCone P K) (a : L ⟶ K) (b : M ⟶ L) :
    (c.restrict a).restrict b = c.restrict (b ≫ a) := by
  apply StrictCone.ext
  funext x
  exact (Category.assoc _ _ _).symm

/-- An enriched transformation maps the original compatible family, leg by leg. -/
@[expose, simps] def map {Q : SimplicialPresheaf B} (c : StrictCone P K) (f : P.Transformation Q) :
    StrictCone Q K where
  leg x := c.leg x ≫ f.mapValue x
  compatibility x y := by
    rw [whiskerLeft_comp, Category.assoc, ← f.action_naturality x y,
      ← Category.assoc, c.compatibility, Category.assoc]

end StrictCone

/-- The strict enriched limit represents compatible families on the actual
simplicial index. Its simplices are families with the indicated simplex as parameter. -/
@[expose] def strictLimit : SSet.{u} where
  obj d := StrictCone P (stdSimplex.obj d.unop)
  map f := ↾fun c ↦ c.restrict (stdSimplex.map f.unop)
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro c
    change c.restrict (stdSimplex.map (𝟙 _)) = c
    rw [CategoryTheory.Functor.map_id, StrictCone.restrict_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro c
    change c.restrict (stdSimplex.map (g.unop ≫ f.unop)) =
      (c.restrict (stdSimplex.map f.unop)).restrict (stdSimplex.map g.unop)
    rw [CategoryTheory.Functor.map_comp, StrictCone.restrict_comp]

variable {P} {K : SSet.{u}}

/-- Evaluation at an index object is the corresponding leg evaluated on the
identity simplex. -/
@[expose] def strictLimitProjection (x : B) : strictLimit P ⟶ P.value x where
  app d := ↾fun c ↦ (c.leg x).app d (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop)))
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro c
    have hn := ConcreteCategory.congr_hom ((c.leg x).naturality f)
      (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop)))
    have hy : (stdSimplex.map f.unop).app e (SSet.yonedaEquiv (𝟙 (stdSimplex.obj e.unop))) =
        (stdSimplex.obj d.unop).map f (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop))) := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      simpa only [Category.comp_id, op_unop, Quiver.Hom.op_unop] using (SSet.yonedaEquiv_naturality f.unop (𝟙 _)).symm
    change (c.leg x).app e ((stdSimplex.map f.unop).app e _) = (P.value x).map f _
    rw [hy]
    exact hn

/-- A compatible family induces the literal map into the strict enriched limit. -/
@[expose] def StrictCone.lift (c : StrictCone P K) : K ⟶ strictLimit P where
  app d := ↾fun s ↦ c.restrict (SSet.yonedaEquiv.symm s)
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro s
    change c.restrict (SSet.yonedaEquiv.symm (K.map f s)) =
      (c.restrict (SSet.yonedaEquiv.symm s)).restrict (stdSimplex.map f.unop)
    rw [StrictCone.restrict_comp, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- Projecting the lifted family gives exactly the original leg. -/
@[reassoc (attr := simp)] theorem StrictCone.lift_projection (c : StrictCone P K) (x : B) :
    c.lift ≫ strictLimitProjection x = c.leg x := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro s
  change (c.leg x).app d ((SSet.yonedaEquiv.symm s).app d
    (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop)))) = _
  rw [SSet.yonedaEquiv_symm_app_id]

/-- The projections form a compatible family in every simplicial degree. -/
@[expose] def strictLimitCone (P : SimplicialPresheaf B) : StrictCone P (strictLimit P) where
  leg := strictLimitProjection
  compatibility x y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, c⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.compatibility x y) d)
      ⟨g, SSet.yonedaEquiv (𝟙 (stdSimplex.obj d.unop))⟩

/-- Maps to the strict enriched limit are determined by their projections. -/
@[ext] theorem strictLimit_hom_ext {f g : K ⟶ strictLimit P}
    (h : ∀ x, f ≫ strictLimitProjection x = g ≫ strictLimitProjection x) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro k
  apply StrictCone.ext
  funext x
  apply SSet.yonedaEquiv.injective
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h x) d) k

/-- The strict simplicial limit represents compatible families on the full
simplicial index. -/
def strictLimitHomEquiv : (K ⟶ strictLimit P) ≃ StrictCone P K where
  toFun f := (strictLimitCone P).restrict f
  invFun := StrictCone.lift
  left_inv f := strictLimit_hom_ext (fun x ↦ by
    rw [StrictCone.lift_projection, StrictCone.restrict_leg, strictLimitCone])
  right_inv c := by
    apply StrictCone.ext
    funext x
    rw [StrictCone.restrict_leg, strictLimitCone, StrictCone.lift_projection]

/-- The strict limit map induced by the actual natural transformation. -/
def strictLimitMap {Q : SimplicialPresheaf B} (f : P.Transformation Q) : strictLimit P ⟶ strictLimit Q :=
  ((strictLimitCone P).map f).lift

/-- The strict limit map acts by the original transformation on every projection. -/
@[reassoc (attr := simp)] theorem strictLimitMap_projection {Q : SimplicialPresheaf B}
    (f : P.Transformation Q) (x : B) :
    strictLimitMap f ≫ strictLimitProjection x = strictLimitProjection x ≫ f.mapValue x := by
  rw [strictLimitMap, StrictCone.lift_projection, StrictCone.map_leg]
  rfl

end

end HigherToposTheory.SimplicialPresheaf
