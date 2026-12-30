module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.SingleObj
/-!
# Fixed endpoint fibers of ordinary arrows

For a category C, the pullback of N(Arrow C) over the pair of constant endpoint diagrams
is a constant simplicial set: its n-simplices are actual arrows x ⟶ y in every degree.
We work with the arrow nerve and both original projections, rather than just a chosen
vertex or an equivalence of homotopy categories. The Book's ordinary walking-arrow
comparison already identifies its diagram model with the exponential by Δ[1].
No assertion about general quasicategory mapping objects is needed here.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory Opposite
open scoped Simplicial
universe u v
namespace HigherToposTheory.StrictArrowFiber
variable {C : Type u} [Category.{u} C] {J : Type v} [Category.{v} J]

/-- Turn a transformation F ⟶ G into its diagram of commutative squares. -/
def uncurryArrow (p : Arrow (J ⥤ C)) : J ⥤ Arrow C where
  obj j := Arrow.mk (p.hom.app j)
  map f := Arrow.homMk (p.left.map f) (p.right.map f) (p.hom.naturality f)

/-- Keeping the two endpoint diagrams as data makes this a strict equivalence of types. -/
def arrowDiagramEquiv : (J ⥤ Arrow C) ≃ Arrow (J ⥤ C) where
  toFun H := Arrow.mk (Functor.whiskerLeft H Arrow.leftToRight)
  invFun := uncurryArrow
  left_inv _ := rfl
  right_inv _ := rfl


/-- Arrow diagrams having the given source and target as literal functors (not just up to isomorphism). -/
abbrev FixedDiagram (F G : J ⥤ C) := { H : J ⥤ Arrow C // H ⋙ Arrow.leftFunc = F ∧ H ⋙ Arrow.rightFunc = G }

/-- Fixed-endpoint diagrams on any J are natural transformations of the original functors. -/
def fiberEquiv (F G : J ⥤ C) : FixedDiagram F G ≃ (F ⟶ G) where
  toFun H := eqToHom H.2.1.symm ≫ (arrowDiagramEquiv H.1).hom ≫ eqToHom H.2.2
  invFun t := ⟨uncurryArrow (Arrow.mk t), rfl, rfl⟩
  left_inv H := by
    apply Subtype.ext
    apply arrowDiagramEquiv.injective
    refine Arrow.ext H.2.1.symm H.2.2.symm ?_
    rfl
  right_inv t := by change 𝟙 F ≫ t ≫ 𝟙 G = t; simp

/-- On a nonempty ordinal a transformation between constant diagrams is determined by its value at 0. -/
def constantTransformations {n : ℕ} (x y : C) : ((Functor.const (Fin (n + 1))).obj x ⟶
    (Functor.const (Fin (n + 1))).obj y) ≃ (x ⟶ y) where
  toFun t := t.app 0
  invFun f := (Functor.const _).map f
  left_inv t := by
    ext i
    have h := t.naturality (homOfLE (show (0 : Fin (n + 1)) ≤ i from Fin.zero_le _))
    simpa using h.symm
  right_inv _ := rfl


/-- Degreewise classification of a fixed-endpoint simplex by an ordinary morphism. -/
def degreeEquiv {n : ℕ} (x y : C) :
    FixedDiagram ((Functor.const (Fin (n + 1))).obj x) ((Functor.const (Fin (n + 1))).obj y) ≃ (x ⟶ y) :=
  (fiberEquiv _ _).trans (constantTransformations x y)
def constant (A : Type u) : SSet.{u} := (Functor.const _).obj A

/-- Insert a single morphism as a constant chain of arrows and identity squares. -/
def includeHom (x y : C) : constant (x ⟶ y) ⟶ nerve (Arrow C) where
  app _ := ↾fun f ↦ (Functor.const _).obj (Arrow.mk f)
def toPoint (A : Type u) : constant A ⟶ constant PUnit.{u + 1} where
  app _ := ↾fun _ ↦ PUnit.unit

/-- Simultaneously project the arrow nerve to the source and target nerves. -/
def endpoints : nerve (Arrow C) ⟶ nerve C ⊗ nerve C :=
  lift (nerveMap Arrow.leftFunc) (nerveMap Arrow.rightFunc)

/-- The chosen pair of vertices, with all its degeneracies. -/
def fixedPoint (x y : C) : constant PUnit.{u + 1} ⟶ nerve C ⊗ nerve C where
  app _ := ↾fun _ ↦ ((Functor.const _).obj x,(Functor.const _).obj y)
theorem includeHom_injective {x y : C} (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((includeHom x y).app k) :=
  fun _ _ h ↦ (degreeEquiv (n := k.unop.len) x y).symm.injective (Subtype.ext h)
def classify {x y : C} {k : SimplexCategoryᵒᵖ} (H : (nerve (Arrow C)).obj k)
    (h : endpoints.app k H = (fixedPoint x y).app k PUnit.unit) : x ⟶ y :=
  degreeEquiv x y ⟨H, congrArg Prod.fst h, congrArg Prod.snd h⟩
theorem includeHom_classify {x y : C} {k : SimplexCategoryᵒᵖ} (H : (nerve (Arrow C)).obj k)
    (h : endpoints.app k H = (fixedPoint x y).app k PUnit.unit) :
    (includeHom x y).app k (classify H h) = H :=
  congrArg Subtype.val ((degreeEquiv x y).symm_apply_apply ⟨H, congrArg Prod.fst h, congrArg Prod.snd h⟩)
private theorem compatible {x y : C} (s : Limits.PullbackCone endpoints (fixedPoint x y))
    (k : SimplexCategoryᵒᵖ) (z : s.pt.obj k) :
    endpoints.app k (s.fst.app k z) = (fixedPoint x y).app k PUnit.unit :=
  ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app s.condition k) z

private def coneLift (x y : C) (s : Limits.PullbackCone endpoints (fixedPoint x y)) :
    s.pt ⟶ constant (x ⟶ y) where
  app k := ↾fun z ↦ classify (s.fst.app k z) (compatible s k z)
  naturality := by
    intro k l a
    ext z
    apply includeHom_injective l
    change (includeHom x y).app l (classify (s.fst.app l (s.pt.map a z)) (compatible s l (s.pt.map a z))) =
      (includeHom x y).app l (classify (s.fst.app k z) (compatible s k z))
    rw [includeHom_classify]
    let f := classify (s.fst.app k z) (compatible s k z)
    have hi := (includeHom x y).naturality_apply a f
    change (includeHom x y).app l f = (nerve (Arrow C)).map a ((includeHom x y).app k f) at hi
    rw [show (includeHom x y).app k f = s.fst.app k z from includeHom_classify _ _] at hi
    exact (s.fst.naturality_apply a z).trans hi.symm

/-- The parameterizing object is the literal pullback in simplicial sets, tested on arbitrary cones. -/
theorem isPullback (x y : C) :
    IsPullback (includeHom x y) (toPoint _) endpoints (fixedPoint x y) := by
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (show includeHom x y ≫ endpoints = toPoint _ ≫ fixedPoint x y from rfl)
    (coneLift x y) ?_ ?_ ?_)
  · intro s; apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
    exact includeHom_classify (s.fst.app k z) (compatible s k z)
  · intro s; ext; rfl
  · intro s m hm _
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro z
    apply includeHom_injective k
    exact (ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app hm k) z).trans
      (includeHom_classify (s.fst.app k z) (compatible s k z)).symm

noncomputable def strictFiberIso (x y : C) :
    constant (x ⟶ y) ≅ Limits.pullback endpoints (fixedPoint x y) :=
  (isPullback x y).isoPullback
theorem iso_inclusion (x y : C) :
    (strictFiberIso x y).hom ≫ Limits.pullback.fst _ _ = includeHom x y :=
  (isPullback x y).isoPullback_hom_fst

/-- Paste two diagrams along the same middle functor by composing their actual natural transformations. -/
def paste {F G H : J ⥤ C} (s : FixedDiagram F G) (t : FixedDiagram G H) : FixedDiagram F H :=
  (fiberEquiv F H).symm (fiberEquiv F G s ≫ fiberEquiv G H t)
theorem paste_app {F G H : J ⥤ C} (s : FixedDiagram F G) (t : FixedDiagram G H) (j : J) :
    ((paste s t).val.obj j).hom = (fiberEquiv F G s).app j ≫ (fiberEquiv G H t).app j := rfl
theorem degreeEquiv_paste {n : ℕ} (x y z : C)
    (s : FixedDiagram ((Functor.const (Fin (n + 1))).obj x) ((Functor.const _).obj y))
    (t : FixedDiagram ((Functor.const (Fin (n + 1))).obj y) ((Functor.const _).obj z)) :
    degreeEquiv x z (paste s t) = degreeEquiv x y s ≫ degreeEquiv y z t := by
  change ((fiberEquiv _ _) ((fiberEquiv _ _).symm _)).app 0 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Evaluating at any vertex reads the same arrow; the result is not specific to vertex zero. -/
theorem all_vertices {n : ℕ} (x y : C)
    (s : FixedDiagram ((Functor.const (Fin (n + 1))).obj x) ((Functor.const _).obj y))
    (i : Fin (n + 1)) : (fiberEquiv _ _ s).app i = degreeEquiv x y s := by
  have h := (fiberEquiv _ _ s).naturality (homOfLE (Fin.zero_le i))
  simpa [degreeEquiv, constantTransformations] using h

theorem no_arrows_iff_empty (x y : C) (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((Limits.pullback endpoints (fixedPoint x y)).obj k) ↔ IsEmpty (x ⟶ y) := by
  constructor
  · intro h; exact ⟨fun f ↦ h.false ((strictFiberIso x y).hom.app k f)⟩
  · intro h; exact ⟨fun a ↦ h.false ((strictFiberIso x y).inv.app k a)⟩
def compHom (x y z : C) : constant (x ⟶ y) ⊗ constant (y ⟶ z) ⟶ constant (x ⟶ z) where
  app _ := ↾fun fs ↦ fs.1 ≫ fs.2
noncomputable def composeFibers (x y z : C) :
    Limits.pullback endpoints (fixedPoint x y) ⊗ Limits.pullback endpoints (fixedPoint y z) ⟶
      Limits.pullback endpoints (fixedPoint x z) :=
  ((strictFiberIso x y).inv ⊗ₘ (strictFiberIso y z).inv) ≫ compHom x y z ≫ (strictFiberIso x z).hom


/-- Pasting on the strict pullbacks agrees with ordinary composition in every degree. -/
theorem composeFibers_on_points (x y z : C) (k : SimplexCategoryᵒᵖ) (f : x ⟶ y) (g : y ⟶ z) :
    (composeFibers x y z).app k ((strictFiberIso x y).hom.app k f, (strictFiberIso y z).hom.app k g) =
      (strictFiberIso x z).hom.app k (f ≫ g) := by
  change (strictFiberIso x z).hom.app k (((strictFiberIso x y).inv.app k ((strictFiberIso x y).hom.app k f)) ≫
    ((strictFiberIso y z).inv.app k ((strictFiberIso y z).hom.app k g))) = _
  congr 1
  rw [show (strictFiberIso x y).inv.app k ((strictFiberIso x y).hom.app k f) = f from
    ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app (strictFiberIso x y).hom_inv_id k) f,
    show (strictFiberIso y z).inv.app k ((strictFiberIso y z).hom.app k g) = g from
    ConcreteCategory.congr_hom (C := Type u) (NatTrans.congr_app (strictFiberIso y z).hom_inv_id k) g]
end HigherToposTheory.StrictArrowFiber
