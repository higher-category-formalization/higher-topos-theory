module

public import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import HigherToposTheory.Chapter2.DiagramSliceAdjunction

/-!
# Strict undercategory fibers over colimits of diagram shapes

At the limit step of HTT Lemma 2.4.5.1 (April 9, 2017, printed p. 135,
PDF p. 153), the strict fiber for a union of diagram shapes is computed as
the limit of their strict fibers. The calculation holds for any small
colimit in the category of diagrams over the ambient simplicial set.
The restriction maps and the ambient comparison maps are the actual
Book maps. The homotopy invariance of inverse limits is a separate step.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- A probe of the strict fiber is a join extension with its two legs fixed. -/
def simplicialUndercategoryFiberHomEquiv {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialUndercategoryFiber p x) ≃
      { a : simplicialJoin K T ⟶ C //
        simplicialJoinInl K T ≫ a = p ∧
        simplicialJoinInr K T ≫ a = stdSimplex.isTerminalObj₀.from T ≫ x } := by
  let q := simplicialUndercategoryProjection p
  let e := simplicialUndercategoryHomEquiv p T
  refine
    { toFun := fun f ↦ ⟨(e (f ≫ pullback.fst q x)).val, (e _).property, ?_⟩
      invFun := fun a ↦ pullback.lift (e.symm ⟨a.val, a.property.1⟩)
        (stdSimplex.isTerminalObj₀.from T) ?_
      left_inv := ?_
      right_inv := ?_ }
  · rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (f ≫ pullback.snd q x)
        (stdSimplex.isTerminalObj₀.from T)]
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact a.property.2
  · intro f
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Equiv.symm_apply_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro a
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

private theorem simplicialUndercategoryFiberHomEquiv_restrict {K L C T : SSet.{u}} (p : K ⟶ C)
    {q : L ⟶ C} (k : L ⟶ K) (h : k ≫ p = q) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (z : T ⟶ simplicialUndercategoryFiber p x) :
    (simplicialUndercategoryFiberHomEquiv q x T
        (z ≫ simplicialUndercategoryFiberRestrictTo p k h x)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 T) ≫
        (simplicialUndercategoryFiberHomEquiv p x T z).val := by
  change (simplicialUndercategoryHomEquiv q T
    ((z ≫ simplicialUndercategoryFiberRestrictTo p k h x) ≫
      pullback.fst (simplicialUndercategoryProjection q) x)).val = _
  rw [Category.assoc]
  unfold simplicialUndercategoryFiberRestrictTo
  rw [simplicialUndercategoryFiberChange_fst, ← Category.assoc,
    simplicialUndercategoryHomEquiv_change, Category.comp_id]
  rfl

private theorem simplicialUndercategoryChange_id {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialUndercategoryChange p (𝟙 K) (𝟙 C) (r := p) (by simp) =
      𝟙 (simplicialUndercategory p) := by
  let W := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv p W).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_change p (𝟙 K) (𝟙 C) (r := p) (by simp) (𝟙 W)
  rw [Category.id_comp] at h
  refine h.trans ?_
  rw [show (𝟙 K ×ₘ 𝟙 W) = 𝟙 (K, W) from rfl,
    CategoryTheory.Functor.map_id simplicialJoinBifunctor (K, W),
    Category.id_comp, Category.comp_id]

/-- Restriction gives a contravariant functor from diagrams to their strict fibers at a vertex. -/
@[expose] def simplicialUndercategoryStrictFiberFunctor {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (Over C)ᵒᵖ ⥤ SSet.{u} where
  obj d := simplicialUndercategoryFiber d.unop.hom x
  map f := simplicialUndercategoryFiberRestrictTo _ f.unop.left (Over.w f.unop) x
  map_id d := by
    change simplicialUndercategoryFiberRestrictTo d.unop.hom (𝟙 d.unop.left) (Category.id_comp _) x = _
    unfold simplicialUndercategoryFiberRestrictTo
    apply pullback.hom_ext <;>
      simp only [simplicialUndercategoryFiberChange_fst, simplicialUndercategoryFiberChange_snd,
        simplicialUndercategoryChange_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    change simplicialUndercategoryFiberRestrictTo _ (g.unop.left ≫ f.unop.left) (Over.w (f ≫ g).unop) x = _
    unfold simplicialUndercategoryFiberRestrictTo
    rw [simplicialUndercategoryFiberChange_comp]
    simp only [Category.id_comp]


/-- The actual strict fibers of a colimit diagram form a limit of the restrictions. -/
def isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit
    {J : Type u} [Category.{u} J] {C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) {F : J ⥤ Over C} {c : Cocone F} (hc : IsColimit c) :
    IsLimit ((simplicialUndercategoryStrictFiberFunctor x).mapCone c.op) := by
  let e : Over (Δ[0] : SSet.{u}) ≌ SSet.{u} :=
    Over.equivalenceOfIsTerminal SSet.stdSimplex.isTerminalObj₀
  let G := undercategoryByShape C ⋙ Over.pullback x ⋙ Over.forget (Δ[0] : SSet.{u})
  let : PreservesLimits (Over.forget (Δ[0] : SSet.{u})) :=
    inferInstanceAs (PreservesLimits e.functor)
  -- Restrict the actual undercategory, then pull back along the specified vertex.
  have hG : G = simplicialUndercategoryStrictFiberFunctor x := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b f
    let H := simplicialUndercategoryStrictFiberFunctor x
    change G.map f = 𝟙 (H.obj a) ≫ H.map f ≫ 𝟙 (H.obj b)
    rw [Category.id_comp, Category.comp_id]
    change ((Over.pullback x).map ((undercategoryByShape C).map f)).left =
      simplicialUndercategoryFiberRestrictTo a.unop.hom f.unop.left (Over.w f.unop) x
    have h : f.unop.left ≫ a.unop.hom ≫ 𝟙 C = b.unop.hom := by
      rw [Category.comp_id, Over.w]
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, pullback.lift_fst, undercategoryByShape_map]
      exact (simplicialUndercategoryFiberChange_fst a.unop.hom f.unop.left (𝟙 C) h x
        (Category.comp_id x)).symm
    · simp only [Over.pullback_map_left, pullback.lift_snd]
      exact (simplicialUndercategoryFiberChange_snd a.unop.hom f.unop.left (𝟙 C) h x
        (Category.comp_id x)).symm
  -- Both underlying functors are right adjoints; the final forgetful functor is an equivalence.
  have hlim : IsLimit (G.mapCone c.op) := isLimitOfPreserves G hc.op
  exact hG ▸ hlim

/-- Changing the ambient simplicial set acts naturally on the strict-fiber functor. -/
@[expose] def simplicialUndercategoryStrictFiberFunctorPostcomp {C D : SSet.{u}}
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryStrictFiberFunctor x ⟶
      (Over.map q).op ⋙ simplicialUndercategoryStrictFiberFunctor (x ≫ q) where
  app d := simplicialUndercategoryFiberPostcomp d.unop.hom q x
  naturality {_ _} f :=
    simplicialUndercategoryFiberRestrictTo_postcomp _ f.unop.left (Over.w f.unop) q x


/-- Ambient change commutes with each strict comparison induced by a colimit leg. -/
theorem simplicialUndercategoryStrictFiberFunctorPostcomp_cocone_leg
    {J : Type u} [Category.{u} J] {C D : SSet.{u}}
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) {F : J ⥤ Over C} (c : Cocone F) (j : J) :
    simplicialUndercategoryFiberPostcomp c.pt.hom q x ≫
        ((simplicialUndercategoryStrictFiberFunctor (x ≫ q)).mapCone
          ((Over.map q).mapCocone c).op).π.app (op j) =
      ((simplicialUndercategoryStrictFiberFunctor x).mapCone c.op).π.app (op j) ≫
        simplicialUndercategoryFiberPostcomp (F.obj j).hom q x := by
  exact ((simplicialUndercategoryStrictFiberFunctorPostcomp q x).naturality (c.ι.app j).op).symm

end

end HigherToposTheory
