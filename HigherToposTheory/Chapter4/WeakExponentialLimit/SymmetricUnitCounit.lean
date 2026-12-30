module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.PointwiseCounit
public import HigherToposTheory.Chapter4.WeakExponentialLimit.CofinalSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all HigherToposTheory.Chapter5.AdjunctionNaturalEquivalence
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# The counit in the descended symmetric unit

The first original transpose triangle identifies a pointwise counit. Restrict
its interchange cylinder to the forward edge and use the second triangle to
obtain the pointwise unit for the prescribed opposite exponential.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.IntervalCorrespondence
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C}

local instance : C.op.Quasicategory := quasicategory_op

private abbrev slot (a : C _⦋0⦌) := atPoint C (SSet.yonedaEquiv.symm a)

private theorem original_counit (F : ProductAdjointFamily mul) (x a w : C _⦋0⦌)
    (hw : w = (F.rightAtVertex a).app (op ⦋0⦌) x) (v : C _⦋1⦌)
    (h : F.Transposes x a w v (Edge.id w).edge) :
    ∃ e : Edge ((slot a ≫ mul).app (op ⦋0⦌) w) x, e.edge = v ∧
      IsPointwiseUnit (opFunctor.map (slot a ≫ mul)) (y := opObjEquiv.symm w) (opEdge e) := by
  subst w
  obtain ⟨η, _, hu, e, f, he, hf, ⟨t⟩⟩ := h
  have h' : f = Edge.id _ := Edge.ext hf
  subst f
  exact ⟨e, he, pointwiseCounit_of_triangle η hu e t⟩

omit [C.Quasicategory] in
private theorem slot_eq (a : C _⦋0⦌) : slot a = lift (𝟙 C) (SSet.const a) := by
  unfold slot atPoint
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

open NaturalEquivalenceTransport in
private theorem interchanged_counit (c : CartesianProductInterchange mul) (x a w : C _⦋0⦌)
    (H : Δ[0] ⊗ coherentIso ⟶ twistedArrow C)
    (hS : H ≫ twistedArrowSource C = (lift (SSet.const w) (SSet.const a) ▷ coherentIso) ≫ c.hom)
    (hT : H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x))
    (e : Edge ((slot a ≫ mul).app (op ⦋0⦌) w) x)
    (he : e.edge = SSet.yonedaEquiv (X := twistedArrow C)
      (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H))
    (hu : IsPointwiseUnit (opFunctor.map (slot a ≫ mul)) (y := opObjEquiv.symm w) (opEdge e))
    (f : Edge ((leftMultiplication mul a).app (op ⦋0⦌) w) x)
    (hf : f.edge = SSet.yonedaEquiv (X := twistedArrow C)
      (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H)) :
    IsPointwiseUnit (opFunctor.map (leftMultiplication mul a))
      (y := opObjEquiv.symm w) (opEdge f) := by
  let K := slot a ▷ coherentIso ≫ c.hom
  have k₀ : lift (𝟙 C) (SSet.const coherentIso.x₀) ≫ K = slot a ≫ mul := by
    dsimp only [K]
    rw [← Category.assoc, endpoint_whisker, Category.assoc, c.source]
  have k₁ : lift (𝟙 C) (SSet.const coherentIso.x₁) ≫ K = leftMultiplication mul a := by
    dsimp only [K]
    rw [← Category.assoc, endpoint_whisker, Category.assoc, c.target, slot_eq,
      ← Category.assoc, lift_comp_braiding]
  let h := homotopyOfCoherentCylinder K k₀ k₁
  let i := Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy
  have hi (b : C _⦋0⦌) : SSet.yonedaEquiv.symm (i b).edge = intervalEdge b ≫ h.h :=
    simplicialHomotopy_component_yoneda h b
  have hinv (b : C _⦋0⦌) : Nonempty (i b).InvStruct := by
    refine ⟨coherentIso.invStructOfEqMapHom (g := lift (SSet.const b) (𝟙 _) ≫ K) ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    rw [hi, ← SSet.yonedaEquiv_symm_comp]
    change intervalEdge b ≫ C ◁ coherentIsoForward ≫ K = _
    rw [← Category.assoc, intervalEdge_whiskerLeft_edge, Category.assoc]
  let J := homotopyOfCoherentCylinder H rfl rfl
  have hs : J.h ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (i w).edge := by
    rw [hi]
    change ((Δ[0] : SSet.{u}) ◁ coherentIsoForward ≫ H) ≫ _ =
      _ ≫ intervalEdge w ≫ C ◁ coherentIsoForward ≫ K
    rw [Category.assoc, hS, ← Category.assoc (intervalEdge w),
      intervalEdge_whiskerLeft_edge, Category.assoc]
    dsimp only [K]
    simp only [slot_eq, ← Category.assoc]
    congr 1
  obtain ⟨t⟩ := twistedPointCylinder_compStruct J.h (i w) f e hs
    (by change (_ ◁ coherentIsoForward ≫ H) ≫ _ = _; rw [Category.assoc, hT, SSet.comp_const])
    (by rw [J.h₁, hf]; exact point_as_const _)
    (by rw [J.h₀, he]; exact point_as_const _)
  exact pointwiseCounit_of_equivalence h i hi hinv e f t hu

namespace ProductAdjointFamily

variable (F : ProductAdjointFamily mul) (x : C _⦋0⦌) (c : CartesianProductInterchange mul)

/-- The counit transposes to the identity and its transport along the same
interchange cylinder transposes to `v`, both using the supplied paired units. -/
@[expose]
def SymmetricUnitTriangles (a : C _⦋0⦌) (v : C _⦋1⦌) : Prop :=
  let w := (F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm a)
  ∃ H : Δ[0] ⊗ coherentIso ⟶ twistedArrow C,
    H ≫ twistedArrowSource C =
      (lift (SSet.const w) (SSet.const a) ▷ coherentIso) ≫ c.hom ∧
    H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm x) ∧
    F.Transposes x a w
      (SSet.yonedaEquiv (X := twistedArrow C) (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H))
      (Edge.id w).edge ∧
    F.Transposes x w a
      (SSet.yonedaEquiv (X := twistedArrow C) (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H)) v

set_option maxHeartbeats 500000 in
/-- Universality depends only on the two transpose triangles on the given
interchange cylinder, independently of how the label was obtained. -/
theorem pointwise_of_symmetricUnitTriangles (a : C _⦋0⦌) (v : C _⦋1⦌)
    (h : F.SymmetricUnitTriangles x c a v) :
    ∃ e : Edge a ((oppositeExponential (F.exponential x) ≫ F.exponential x).app (op ⦋0⦌) a),
      e.edge = v ∧ IsPointwiseUnit (F.exponential x)
        (y := (oppositeExponential (F.exponential x)).app (op ⦋0⦌) a) e := by
  let w := (F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm a)
  obtain ⟨H, hS, hT, h₀, h₁⟩ := h
  obtain ⟨e, he, hu⟩ := original_counit F x a w (F.exponential_app_vertex x a) _ h₀
  have ht := h₁
  obtain ⟨_, _, _, d, g, hd, hg, _⟩ := h₁
  let f := d.ofEq ((fixedProduct_app_vertex mul w a).trans
    (leftMultiplication_app mul a w).symm) rfl
  have hf := interchanged_counit c x a w H hS hT e he hu f hd
  let k := g.ofEq rfl (F.exponential_app_vertex x w).symm
  have hk := F.exponentMate x a (opObjEquiv.symm w) (opEdge f) k (by
    rw [opEdge_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change F.Transposes x w a d.edge g.edge
    rw [hd, hg]
    exact ht) hf
  have hy : (oppositeExponential (F.exponential x)).app (op ⦋0⦌) a = opObjEquiv.symm w :=
    opObjEquiv.eq_symm_apply.mpr (oppositeExponential_vertex _ _)
  change ∃ l : Edge a ((F.exponential x).app (op ⦋0⦌)
      ((oppositeExponential (F.exponential x)).app (op ⦋0⦌) a)),
    l.edge = v ∧ IsPointwiseUnit (F.exponential x) l
  rw [hy]
  exact ⟨k, hg, hk⟩

include c in
/-- The descended end has pointwise universal components, with their actual
edge labels, for the *specified* opposite exponential. -/
theorem exists_symmetricUnitEnd_pointwise :
    ∃ s : Δ[0] ⟶ comparisonEnd (𝟙 C)
        (oppositeExponential (F.exponential x) ≫ F.exponential x),
      ∀ a : C _⦋0⦌, ∃ e : Edge a ((oppositeExponential (F.exponential x) ≫
          F.exponential x).app (op ⦋0⦌) a),
        e.edge = MappingEnd.edgeAt s (Edge.id a).edge ∧
        IsPointwiseUnit (F.exponential x) (y := (oppositeExponential (F.exponential x)).app
          (op ⦋0⦌) a) e := by
  obtain ⟨s, hs⟩ := F.exists_symmetricUnitEnd_triangles x c
  exact ⟨s, fun a ↦ F.pointwise_of_symmetricUnitTriangles x c a _ (hs a)⟩

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
