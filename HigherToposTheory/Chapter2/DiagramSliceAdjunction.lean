module

public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Exchanging the two ends of a simplicial join

Fix an ambient simplicial set `S`. A map of diagrams `x → S_/p` over `S` and a
map `p → S_x/` over `S` specify exactly the same extension out of
`x.left ⋆ p.left`, with both end restrictions fixed. Using the overcategory
of HTT Proposition 1.2.9.2 and the undercategory of Remark 1.2.9.5, this gives
an ordinary adjunction from `Over S` to its opposite. Consequently a colimit
of shapes in the slice gives a limit of their overcategories *in the slice*.
Keeping the common apex matters even for a disconnected or empty diagram.
-/

public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- A map to the overcategory fixes the right end. Requiring that it lie over the
given left diagram fixes the other end as well. Transpose without changing the
underlying join extension. -/
def diagramSlicePairing {S : SSet.{u}} (x p : Over S) :
    (x ⟶ Over.mk (simplicialOvercategoryProjection p.hom)) ≃
      (p ⟶ Over.mk (simplicialUndercategoryProjection x.hom)) where
  toFun f := by
    let z := simplicialOvercategoryHomEquiv p.hom x.left f.left
    let a : simplicialJoin x.left p.left ⟶ S := z.val
    have ha : simplicialJoinInl _ _ ≫ a = x.hom :=
      (simplicialOvercategoryProjection_homEquiv p.hom f.left).symm.trans (Over.w f)
    let g := (simplicialUndercategoryHomEquiv x.hom p.left).symm ⟨a, ha⟩
    refine Over.homMk g ?_
    change g ≫ simplicialUndercategoryProjection x.hom = p.hom
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    exact z.property
  invFun f := by
    let z := simplicialUndercategoryHomEquiv x.hom p.left f.left
    let a : simplicialJoin x.left p.left ⟶ S := z.val
    have ha : simplicialJoinInr _ _ ≫ a = p.hom :=
      (simplicialUndercategoryProjection_homEquiv x.hom f.left).symm.trans (Over.w f)
    let g := (simplicialOvercategoryHomEquiv p.hom x.left).symm ⟨a, ha⟩
    refine Over.homMk g ?_
    change g ≫ simplicialOvercategoryProjection p.hom = x.hom
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    exact z.property
  left_inv f := by
    apply Over.OverMorphism.ext
    apply (simplicialOvercategoryHomEquiv p.hom x.left).injective
    apply Subtype.ext
    dsimp only [Over.Hom.left, Over.homMk, CostructuredArrow.homMk]
    simp only [Equiv.apply_symm_apply]
  right_inv f := by
    apply Over.OverMorphism.ext
    apply (simplicialUndercategoryHomEquiv x.hom p.left).injective
    apply Subtype.ext
    dsimp only [Over.Hom.left, Over.homMk, CostructuredArrow.homMk]
    simp only [Equiv.apply_symm_apply]

/-- Both descriptions give literally the same map from the same join. -/
theorem diagramSlicePairing_join {S : SSet.{u}} (x p : Over S)
    (f : x ⟶ Over.mk (simplicialOvercategoryProjection p.hom)) :
    (simplicialUndercategoryHomEquiv x.hom p.left ((diagramSlicePairing x p) f).left).val =
      (simplicialOvercategoryHomEquiv p.hom x.left f.left).val := by
  let z := simplicialOvercategoryHomEquiv p.hom x.left f.left
  have ha : simplicialJoinInl _ _ ≫ z.val = x.hom :=
    (simplicialOvercategoryProjection_homEquiv p.hom f.left).symm.trans (Over.w f)
  exact congrArg Subtype.val ((simplicialUndercategoryHomEquiv x.hom p.left).apply_symm_apply ⟨z.val, ha⟩)

/-- Restriction in the diagram sends arrows to the opposite direction. -/
@[expose]
def overcategoryByShape (S : SSet.{u}) : Over S ⥤ (Over S)ᵒᵖ where
  obj p := op (Over.mk (simplicialOvercategoryProjection p.hom))
  map f := (Over.homMk (simplicialOvercategoryRestrict f.left (Over.w f))
    (simplicialOvercategoryRestrict_projection f.left (Over.w f))).op
  map_id p := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    change simplicialOvercategoryRestrict (𝟙 p.left) (Category.id_comp p.hom) = 𝟙 _
    apply (simplicialOvercategoryHomEquiv p.hom _).injective
    apply Subtype.ext
    simpa only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] using simplicialOvercategoryHomEquiv_restrict (𝟙 p.left)
      (Category.id_comp p.hom) (𝟙 (simplicialOvercategory p.hom))
  map_comp {p q r} f g := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    change simplicialOvercategoryRestrict (f.left ≫ g.left) (Over.w (f ≫ g)) =
      simplicialOvercategoryRestrict g.left (Over.w g) ≫ simplicialOvercategoryRestrict f.left (Over.w f)
    apply (simplicialOvercategoryHomEquiv p.hom _).injective
    apply Subtype.ext
    have leg {a b : Over S} (k : a ⟶ b) :
        (simplicialOvercategoryHomEquiv a.hom _ (simplicialOvercategoryRestrict k.left (Over.w k))).val =
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ k.left) ≫
            (simplicialOvercategoryHomEquiv b.hom _ (𝟙 _)).val := by
      simpa only [Category.id_comp] using simplicialOvercategoryHomEquiv_restrict k.left (Over.w k)
        (𝟙 (simplicialOvercategory b.hom))
    rw [simplicialOvercategoryHomEquiv_restrict, leg g]
    simpa only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Over.comp_left] using leg (f ≫ g)

/-- Opposite-category form of the join pairing. -/
def diagramSlicePairingOp {S : SSet.{u}} (p : Over S) (x : (Over S)ᵒᵖ) :
    ((overcategoryByShape S).obj p ⟶ x) ≃
       (p ⟶ Over.mk (simplicialUndercategoryProjection x.unop.hom)) :=
  (opEquiv _ _).trans (diagramSlicePairing x.unop p)

/-- Precomposing in the overcategory-of-diagrams variable restricts the right join factor. -/
theorem diagramSlicePairingOp_naturality {S : SSet.{u}} (p q : Over S) (x : (Over S)ᵒᵖ)
    (f : p ⟶ q) (g : (overcategoryByShape S).obj q ⟶ x) :
    diagramSlicePairingOp p x ((overcategoryByShape S).map f ≫ g) = f ≫ diagramSlicePairingOp q x g := by
  apply Over.OverMorphism.ext
  apply (simplicialUndercategoryHomEquiv x.unop.hom _).injective
  apply Subtype.ext
  change (simplicialUndercategoryHomEquiv _ _ ((diagramSlicePairing x.unop p)
    (g.unop ≫ Over.homMk (simplicialOvercategoryRestrict f.left (Over.w f))
      (simplicialOvercategoryRestrict_projection f.left (Over.w f)))).left).val =
    (simplicialUndercategoryHomEquiv _ _ (f.left ≫ ((diagramSlicePairing x.unop q) g.unop).left)).val
  rw [diagramSlicePairing_join, simplicialUndercategoryHomEquiv_naturality, diagramSlicePairing_join x.unop q g.unop]
  exact simplicialOvercategoryHomEquiv_restrict f.left (Over.w f) g.unop.left

/-- The right adjoint uses the undercategory at the supplied diagram. -/
@[expose]
def undercategoryByShape (S : SSet.{u}) : (Over S)ᵒᵖ ⥤ Over S :=
  Adjunction.rightAdjointOfEquiv (F := overcategoryByShape S) diagramSlicePairingOp diagramSlicePairingOp_naturality

/-- Vary the two prescribed ends in opposite directions. This is an ordinary adjunction
between diagrams over S and their opposite category, not an adjunction inside S. -/
def diagramSliceAdjunction (S : SSet.{u}) : overcategoryByShape S ⊣ undercategoryByShape S :=
  Adjunction.adjunctionOfEquivRight (F := overcategoryByShape S) diagramSlicePairingOp diagramSlicePairingOp_naturality

/-- A colimiting cocone of diagrams becomes a limiting cone of overcategories over S
after taking opposites. No size bound on the indexing type relative to S is needed. -/
instance (S : SSet.{u}) : PreservesColimitsOfSize.{v,w} (overcategoryByShape S) :=
  (diagramSliceAdjunction S).leftAdjoint_preservesColimits

/-- Dually the undercategory right adjoint preserves limits in the opposite slice. -/
instance (S : SSet.{u}) : PreservesLimitsOfSize.{v,w} (undercategoryByShape S) :=
  (diagramSliceAdjunction S).rightAdjoint_preservesLimits

/-- The right adjoint chosen from the Hom pairing is the actual Book restriction
on maps as well as on objects. -/
theorem undercategoryByShape_map {S : SSet.{u}} {x y : (Over S)ᵒᵖ} (g : x ⟶ y) :
    ((undercategoryByShape S).map g).left =
      simplicialUndercategoryChange x.unop.hom g.unop.left (𝟙 S)
        (by simpa only [Category.comp_id] using Over.w g.unop) := by
  let p : Over S := Over.mk (simplicialUndercategoryProjection x.unop.hom)
  let v := ((diagramSlicePairing x.unop p).symm (𝟙 p))
  have hv : (simplicialOvercategoryHomEquiv p.hom x.unop.left v.left).val =
      (simplicialUndercategoryHomEquiv x.unop.hom p.left (𝟙 _)).val := by
    have h := diagramSlicePairing_join x.unop p v
    dsimp only [v] at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  apply (simplicialUndercategoryHomEquiv y.unop.hom p.left).injective
  apply Subtype.ext
  change (simplicialUndercategoryHomEquiv _ _ ((diagramSlicePairing y.unop p)
    (g.unop ≫ v)).left).val = _
  rw [diagramSlicePairing_join]
  change (simplicialOvercategoryHomEquiv _ _ (g.unop.left ≫ v.left)).val = _
  rw [simplicialOvercategoryHomEquiv_naturality, hv]
  symm
  simpa only [Category.id_comp, Category.comp_id] using
    (simplicialUndercategoryHomEquiv_change x.unop.hom g.unop.left (𝟙 S)
      (by simpa only [Category.comp_id] using Over.w g.unop) (𝟙 p.left))

/-- The ordinary limiting cone in the slice, with the actual overcategory restriction
along each leg. The source index can be empty or disconnected. -/
def isLimit_overcategoryByShape {S : SSet.{u}} {J : Type w} [Category.{v} J]
    {D : J ⥤ Over S} {c : Cocone D} (hc : IsColimit c) :
    IsLimit (coneLeftOpOfCocone ((overcategoryByShape S).mapCocone c)) :=
  isLimitConeLeftOpOfCocone (D ⋙ overcategoryByShape S) (isColimitOfPreserves _ hc)

/-- The resulting cone legs are restrictions, not arbitrary chosen projections. -/
theorem overcategoryByShape_leg {S : SSet.{u}} {J : Type w} [Category.{v} J]
    {D : J ⥤ Over S} (c : Cocone D) (j : J) :
    ((coneLeftOpOfCocone ((overcategoryByShape S).mapCocone c)).π.app (op j)).left =
      simplicialOvercategoryRestrict (c.ι.app j).left (Over.w (c.ι.app j)) := rfl

end

end HigherToposTheory
