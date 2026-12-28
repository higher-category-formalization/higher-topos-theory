module

import all HigherToposTheory.Chapter5.PointedRefinementReadback

/-! A single relative lifting square keeps a family of compatible
triangles at prescribed, distinct vertices of the original source cone. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

private def simplexZero (d : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)

private theorem simplexZero_eq (d : SimplexCategoryᵒᵖ) (a b : (Δ[0] : SSet.{u}).obj d) : a = b := by
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

private def discreteVertexFamily {A : Type u} {T : SSet.{u}} (r : A → T _⦋0⦌) :
    (SimplicialObject.const (Type u)).obj A ⟶ T where
  app d := ↾fun a => (SSet.const (X := (Δ[0] : SSet.{u})) (r a)).app d
    (simplexZero d)
  naturality d d' f := by
    apply ConcreteCategory.hom_ext
    intro a
    let c := SSet.const (X := (Δ[0] : SSet.{u})) (r a)
    have h := ConcreteCategory.congr_hom (c.naturality f)
      (simplexZero d)
    change c.app d' (simplexZero d') = T.map f (c.app d (simplexZero d))
    let b := (Δ[0] : SSet.{u}).map f (simplexZero d)
    change c.app d' b = _ at h
    exact (congrArg (c.app d') (simplexZero_eq d' _ b)).trans h

private theorem discreteVertexFamily_zero {A : Type u} {T : SSet.{u}} (r : A → T _⦋0⦌) (a : A) :
    (discreteVertexFamily r).app (op ⦋0⦌) a = r a := by
  let c := SSet.const (X := (Δ[0] : SSet.{u})) (r a)
  change c.app (op ⦋0⦌) (simplexZero (op ⦋0⦌)) = _
  exact (congrArg (c.app (op ⦋0⦌)) (simplexZero_eq _ _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))).trans
    (SSet.yonedaEquiv_const (r a))

private theorem discreteVertexFamily_comp {A : Type u} {T U : SSet.{u}} (r : A → T _⦋0⦌) (f : T ⟶ U) :
    discreteVertexFamily r ≫ f = discreteVertexFamily (fun a => f.app (op ⦋0⦌) (r a)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.const_comp (X := (Δ[0] : SSet.{u})) (r a) f) d) (simplexZero d)

private theorem discreteVertexFamily_mono {A : Type u} {T : SSet.{u}} {r : A → T _⦋0⦌}
    (h : Function.Injective r) : Mono (discreteVertexFamily r) := by
  let : ∀ d, Mono ((discreteVertexFamily r).app d) := fun d => (mono_iff_injective _).2 fun a b eq => by
    let f := (SimplexCategory.const ⦋0⦌ d.unop 0).op
    have ha := ConcreteCategory.congr_hom ((discreteVertexFamily r).naturality f) a
    have hb := ConcreteCategory.congr_hom ((discreteVertexFamily r).naturality f) b
    change (discreteVertexFamily r).app (op ⦋0⦌) a = T.map f ((discreteVertexFamily r).app d a) at ha
    change (discreteVertexFamily r).app (op ⦋0⦌) b = T.map f ((discreteVertexFamily r).app d b) at hb
    exact h ((discreteVertexFamily_zero r a).symm.trans
      (ha.trans ((congrArg (T.map f) eq).trans (hb.symm.trans (discreteVertexFamily_zero r b)))))
  exact NatTrans.mono_of_mono_app _

/-- Fix the entire lifted triangle at each vertex of a specified family,
using one lift over the actual source cone. -/
theorem exists_lift_at_distinct_vertices {I : SSet.{u+1}} {F : I ⟶ spaces.{u}} {v : (Δ[0] : SSet.{u+1}) ⟶ I}
    (p : Basepoint F v) {A : Type (u+1)}
    (r : A → (simplicialUndercategory v) _⦋0⦌) (t : A → (simplicialUndercategory p.edge) _⦋0⦌)
    (hr : Function.Injective r)
    (ht : ∀ a, (forgetSource p).app (op ⦋0⦌) (t a) =
      (simplicialUndercategoryPostcomp v F).app (op ⦋0⦌) (r a)) :
    ∃ l : Lift p, ∀ a, l.map.app (op ⦋0⦌) (r a) = t a := by
  let j := discreteVertexFamily r
  let β := discreteVertexFamily t
  let : Mono j := discreteVertexFamily_mono hr
  have hf : (MorphismProperty.monomorphisms SSet.{u+1}).rlp (forgetSource p) := by
    rw [SSet.rlp_monomorphisms]
    exact forgetSource_trivialKanFibration p
  have := hf j (MorphismProperty.monomorphisms.infer_property j)
  let sq : CommSq β j (forgetSource p) (simplicialUndercategoryPostcomp v F) := ⟨by
    change discreteVertexFamily t ≫ forgetSource p = discreteVertexFamily r ≫ simplicialUndercategoryPostcomp v F
    rw [discreteVertexFamily_comp, discreteVertexFamily_comp]
    exact congrArg discreteVertexFamily (funext ht)⟩
  refine ⟨⟨sq.lift, sq.fac_right⟩, fun a => ?_⟩
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋0⦌)) a
  change sq.lift.app (op ⦋0⦌) ((discreteVertexFamily r).app (op ⦋0⦌) a) =
    (discreteVertexFamily t).app (op ⦋0⦌) a at ha
  rw [discreteVertexFamily_zero, discreteVertexFamily_zero] at ha
  exact ha

private abbrev strictJoinedTriangle {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D) :=
  triangleChart.{u+1} ≫ SSet.yonedaEquiv.symm (spacesTriangleOfHom f g).simplex

private theorem strictJoinedTriangle_face {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D)
    (i : Fin 3) :
    stdSimplex.δ i ≫ SSet.yonedaEquiv.symm (spacesTriangleOfHom f g).simplex =
      SSet.yonedaEquiv.symm ((spaces.{u}).δ i (spacesTriangleOfHom f g).simplex) :=
  stdSimplex.δ_comp_yonedaEquiv_symm _ _

private theorem strictJoinedTriangle_base {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D) :
    HigherToposTheory.simplicialJoinInl _ _ ≫ strictJoinedTriangle f g = kanEdgeJoin f := by
  rw [← Category.assoc, triangleChart_base, Category.assoc, strictJoinedTriangle_face,
    (spacesTriangleOfHom f g).d₂]
  rfl

private theorem strictJoinedTriangle_right {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D) :
    HigherToposTheory.simplicialJoinBifunctor.map
        (HigherToposTheory.simplicialJoinInr _ _ ×ₘ 𝟙 _) ≫ strictJoinedTriangle f g = kanEdgeJoin g := by
  rw [← Category.assoc, triangleChart_right, Category.assoc, strictJoinedTriangle_face,
    (spacesTriangleOfHom f g).d₀]
  rfl

private theorem strictJoinedTriangle_left {B D : KanCat.{u}} (f : onePointSpace.{u} ⟶ B) (g : B ⟶ D) :
    HigherToposTheory.simplicialJoinBifunctor.map
        (HigherToposTheory.simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ strictJoinedTriangle f g = kanEdgeJoin (f ≫ g) := by
  rw [← Category.assoc, triangleChart_left, Category.assoc, strictJoinedTriangle_face,
    (spacesTriangleOfHom f g).d₁]
  rfl

/-- Prescribe the entire original strict triangle at each of the selected
vertices in the same lift. -/
theorem exists_lift_at_strict_triangle_family {I : SSet.{u+1}} {F : I ⟶ spaces.{u}} {v : (Δ[0] : SSet.{u+1}) ⟶ I}
    (p : Basepoint F v) {A : Type (u+1)} {B : KanCat.{u}} {D : A → KanCat.{u}}
    (f : onePointSpace.{u} ⟶ B) (g : ∀ i, B ⟶ D i)
    (r : A → (simplicialUndercategory v) _⦋0⦌)
    (hr : Function.Injective r) (hf : p.edge = kanEdgeJoin f)
    (hg : ∀ i, (simplicialUndercategoryHomEquiv v Δ[0] (SSet.const (r i))).val ≫ F =
      kanEdgeJoin (g i)) :
    ∃ l : Lift p, ∀ i, (simplicialUndercategoryHomEquiv p.edge Δ[0]
        (SSet.const (r i) ≫ l.map)).val = strictJoinedTriangle f (g i) := by
  let E := simplicialUndercategoryHomEquiv p.edge (Δ[0] : SSet.{u+1})
  let s (i : A) : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory p.edge :=
    E.symm ⟨strictJoinedTriangle f (g i), (strictJoinedTriangle_base f (g i)).trans hf.symm⟩
  have hs (i : A) : (E (s i)).val = strictJoinedTriangle f (g i) :=
    congrArg Subtype.val (E.apply_symm_apply _)
  let t (i : A) := SSet.yonedaEquiv (s i)
  have hst (i : A) : SSet.const (X := Δ[0]) (t i) = s i := by
    apply SSet.yonedaEquiv.injective
    exact SSet.yonedaEquiv_const _
  have ht (i : A) : s i ≫ forgetSource p = SSet.const (r i) ≫ simplicialUndercategoryPostcomp v F := by
    apply (simplicialUndercategoryHomEquiv (v ≫ F) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, forgetSource,
      simplicialUndercategoryHomEquiv_change, Category.comp_id, hs i,
      strictJoinedTriangle_right, hg i]
  have ht' (i : A) :
      (forgetSource p).app (op ⦋0⦌) (t i) =
        (simplicialUndercategoryPostcomp v F).app (op ⦋0⦌) (r i) := by
    have hi := congrArg SSet.yonedaEquiv (ht i)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hi
    exact hi
  obtain ⟨l, hl⟩ := exists_lift_at_distinct_vertices p r t hr ht'
  refine ⟨l, fun i => ?_⟩
  rw [SSet.const_comp, hl i, hst i, hs i]

/-- The same lift then reads the literal composite pointing edges. -/
theorem exists_pointedDiagram_strict_family_readback {I : SSet.{u+1}} {F : I ⟶ spaces.{u}} {v : (Δ[0] : SSet.{u+1}) ⟶ I}
    (p : Basepoint F v) {A : Type (u+1)} {B : KanCat.{u}} {D : A → KanCat.{u}}
    (f : onePointSpace.{u} ⟶ B) (g : ∀ i, B ⟶ D i)
    (r : A → (simplicialUndercategory v) _⦋0⦌)
    (hr : Function.Injective r) (hf : p.edge = kanEdgeJoin f)
    (hg : ∀ i, (simplicialUndercategoryHomEquiv v Δ[0] (SSet.const (r i))).val ≫ F =
      kanEdgeJoin (g i)) :
    ∃ l : Lift p, ∀ i, (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]
        (SSet.const (r i) ≫ pointedDiagram p l)).val = kanEdgeJoin (f ≫ g i) := by
  obtain ⟨l, hl⟩ := exists_lift_at_strict_triangle_family p f g r hr hf hg
  refine ⟨l, fun i => ?_⟩
  rw [pointedDiagram_readback, hl i, strictJoinedTriangle_left]

end
end HigherToposTheory.CoherentPointedReindexing
