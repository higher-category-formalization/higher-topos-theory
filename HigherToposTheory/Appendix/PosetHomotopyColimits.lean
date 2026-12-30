module

public import HigherToposTheory.Chapter4.FunctorialCofinalPoset
public import HigherToposTheory.Chapter4.CofinalUndercategoryEquivalence
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Poset-indexed homotopy colimits

HTT Remark A.3.6.6, April 9, 2017, printed p. 899 (PDF p. 917).
The functorial cofinal poset of Variant 4.2.3.15 replaces the original
index; the original joined cone and all its extensions restrict over
the same apex. This is the infinity-categorical assertion referred to
in the remark, not a comparison of arbitrary model-category engines.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PosetHomotopyColimits

noncomputable section

section OrdinaryIndex
variable {P Q J J' : Type u} [SmallCategory P] [SmallCategory Q]
    [SmallCategory J] [SmallCategory J']

/-- Full faithfulness of the ordinary nerve lifts the actual supplied map. -/
def nerveLift (v : nerve P ⟶ nerve J) : P ⥤ J :=
  (nerveFunctor.preimage (X := Cat.of P) (Y := Cat.of J) v).toFunctor

@[simp] theorem nerveLift_map (v : nerve P ⟶ nerve J) :
    nerveMap (nerveLift v) = v := by
  exact nerveFunctor.map_preimage (X := Cat.of P) (Y := Cat.of J) v

theorem nerveLift_unique (v : nerve P ⟶ nerve J) (g : P ⥤ J)
    (h : nerveMap g = v) : g = nerveLift v := by
  have e : g.toCatHom = (nerveLift v).toCatHom := by
    apply nerveFunctor.map_injective
    exact h.trans (nerveLift_map v).symm
  exact congrArg Cat.Hom.toFunctor e

theorem lift_natural (i : P ⥤ Q) (F : J ⥤ J')
    (v : nerve P ⟶ nerve J) (w : nerve Q ⟶ nerve J')
    (h : nerveMap i ≫ w = v ≫ nerveMap F) :
    i ⋙ nerveLift w = nerveLift v ⋙ F := by
  let t := v ≫ nerveMap F
  apply (nerveLift_unique t _ ?_).trans (nerveLift_unique t _ ?_).symm
  · change nerveMap i ≫ nerveMap (nerveLift w) = t
    rw [nerveLift_map]; exact h
  · change nerveMap (nerveLift v) ≫ nerveMap F = t
    rw [nerveLift_map]

/-- The original cofinal map is the nerve of this actual ordinary functor. -/
def index (J : Type u) [SmallCategory J] : cofinalPoset (nerve J) ⥤ J :=
  nerveLift (cofinalPosetToSSet (nerve J))

@[simp] theorem index_nerve (J : Type u) [SmallCategory J] :
    nerveMap (index J) = cofinalPosetToSSet (nerve J) :=
  nerveLift_map _

theorem index_cofinal (J : Type u) [SmallCategory J] :
    IsCofinal (nerveMap (index J)) := by
  rw [index_nerve]
  exact isCofinal_cofinalPosetToSSet _

/-- The comparison on ordinary poset indices comes from the same functorial
poset construction, not a fresh choice of cofinal maps. -/
def indexMap (F : J ⥤ J') : cofinalPoset (nerve J) ⥤ cofinalPoset (nerve J') :=
  nerveLift (cofinalPosetNerveFunctor.map (nerveMap F))

@[simp] theorem indexMap_nerve (F : J ⥤ J') :
    nerveMap (indexMap F) = cofinalPosetNerveFunctor.map (nerveMap F) :=
  nerveLift_map _

theorem index_natural (F : J ⥤ J') :
    indexMap F ⋙ index J' = index J ⋙ F := by
  exact lift_natural (indexMap F) F (cofinalPosetToSSet (nerve J))
    (cofinalPosetToSSet (nerve J')) (by
      rw [indexMap_nerve]
      exact cofinalPosetToSSet_naturality (nerveMap F))
end OrdinaryIndex

section ConeRestriction
variable {K C : SSet.{u}}

/-- The actual map between the whole categories of join extensions. -/
abbrev res (p : K ⟶ C) :=
  simplicialUndercategoryChange (r := cofinalPosetToSSet K ≫ p) p
    (cofinalPosetToSSet K) (𝟙 C) (by simp)

theorem res_apex (p : K ⟶ C) :
    res p ≫ simplicialUndercategoryProjection (cofinalPosetToSSet K ≫ p) =
      simplicialUndercategoryProjection p := by
  rw [res, simplicialUndercategoryChange_projection, Category.comp_id]

/-- On every simplicial probe the comparison is restriction in the actual
index factor, with the parameter factor unchanged. -/
theorem res_probe (p : K ⟶ C) {Y : SSet.{u}}
    (x : Y ⟶ simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv (cofinalPosetToSSet K ≫ p) Y
      (x ≫ res p)).val =
      simplicialJoinBifunctor.map (cofinalPosetToSSet K ×ₘ 𝟙 Y) ≫
        (simplicialUndercategoryHomEquiv p Y x).val := by
  rw [res, simplicialUndercategoryHomEquiv_change, Category.comp_id]

theorem cones [C.Quasicategory] (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence (res p) :=
  (isCofinal_cofinalPosetToSSet K).isCategoricalEquivalence_simplicialUndercategoryRestrict p

theorem colimit_vertex_iff [C.Quasicategory] (p : K ⟶ C)
    (x : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ SimplicialMap.IsHInitial ((res p).app _ x) :=
  (isCofinal_cofinalPosetToSSet K).isHInitial_simplicialUndercategoryRestrict_iff p x

/-- Restrict the supplied joined right cone along the canonical poset map. -/
abbrev posetCone (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialJoinBifunctor.map (cofinalPosetToSSet K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c

theorem posetCone_base (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinInl (nerve (cofinalPoset K)) Δ[0] ≫ posetCone c =
      cofinalPosetToSSet K ≫ (simplicialJoinInl K Δ[0] ≫ c) := by
  simp only [posetCone, ← Category.assoc, simplicialJoinInl_naturality]

theorem posetCone_apex (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinInr (nerve (cofinalPoset K)) Δ[0] ≫ posetCone c =
      simplicialJoinInr K Δ[0] ≫ c := by
  simp only [posetCone, ← Category.assoc, simplicialJoinInr_naturality,
    Category.id_comp]

/-- HTT Remark A.3.6.6 in the precise sense of §4.2: the very same cone
after poset reindexing is colimiting iff the original cone is. -/
theorem posetCone_colimit_iff [C.Quasicategory]
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram c ↔ IsColimitDiagram (posetCone c) :=
  isColimitDiagram_restrict_iff (isCofinal_cofinalPosetToSSet K) c
end ConeRestriction

end
end HigherToposTheory.PosetHomotopyColimits
