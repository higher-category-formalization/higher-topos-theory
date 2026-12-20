module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
public import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# The Cartesian mapping-simplex comparison

HTT Proposition 3.2.2.10 concerns the mapping simplex with its last-vertex
fiber convention. We compare its actual map on each strict vertex fiber
with the opposite of the covariant comparison.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

public section

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories

variable {n : ℕ}
variable {X : SSet.{u}}

abbrev cartesianMappingSimplexVertexMap (i : Fin (n + 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)

/-- The comparison of the original diagram value with the literal fiber of the target. -/
noncomputable def cartesianMappingSimplexFiberComparison
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (overBase : q ≫ p = cartesianMappingSimplexProjection D)
    (i : Fin (n + 1)) : D.obj (op i) ⟶ pullback p (cartesianMappingSimplexVertexMap i) :=
  (cartesianMappingSimplexVertexFiberIso D i).inv ≫
    vertexFiberMap (cartesianMappingSimplexProjection D) p q overBase (cartesianMappingSimplexVertexMap i)

/-- The three printed conditions on the comparison with a Cartesian fibration. -/
structure IsCartesianMappingSimplexQuasiEquivalence
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) : Prop where
  cartesian : cartesianFibrations p
  overBase : q ≫ p = cartesianMappingSimplexProjection D
  carriesMarked : ∀ e ∈ cartesianMappingSimplexMarkedEdges D, IsCartesianEdge p (e ≫ q)
  fiberwise : ∀ i, categoricalEquivalences
    (cartesianMappingSimplexFiberComparison D p q overBase i)

/-- The actual fiber comparison followed by the target's total-space leg is
the original fiber inclusion followed by the supplied map. -/
@[reassoc (attr := simp)]
theorem cartesianMappingSimplexFiberComparison_fst
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (overBase : q ≫ p = cartesianMappingSimplexProjection D)
    (i : Fin (n + 1)) :
    cartesianMappingSimplexFiberComparison D p q overBase i ≫
        pullback.fst p (cartesianMappingSimplexVertexMap i) =
      (cartesianMappingSimplexVertexFiberIso D i).inv ≫
        pullback.fst (cartesianMappingSimplexProjection D) (cartesianMappingSimplexVertexMap i) ≫ q := by
  simp [cartesianMappingSimplexFiberComparison, vertexFiberMap, Category.assoc]

/-- The target's point leg agrees with the point leg of the original vertex fiber. -/
@[reassoc (attr := simp)]
theorem cartesianMappingSimplexFiberComparison_snd
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (p : X ⟶ Δ[n])
    (q : cartesianMappingSimplex D ⟶ X) (overBase : q ≫ p = cartesianMappingSimplexProjection D)
    (i : Fin (n + 1)) :
    cartesianMappingSimplexFiberComparison D p q overBase i ≫
        pullback.snd p (cartesianMappingSimplexVertexMap i) =
      (cartesianMappingSimplexVertexFiberIso D i).inv ≫
        pullback.snd (cartesianMappingSimplexProjection D) (cartesianMappingSimplexVertexMap i) := by
  simp [cartesianMappingSimplexFiberComparison, vertexFiberMap, Category.assoc]

/-- Oppose the total-space projection and identify the reversed standard simplex. -/
abbrev cartesianMappingSimplexOppositeBaseMap (p : X ⟶ Δ[n]) : X.op ⟶ Δ[n] :=
  SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom

/-- The actual comparison map viewed in the covariant opposite model. -/
@[expose] def cartesianMappingSimplexOppositeComparison (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (q : cartesianMappingSimplex D ⟶ X) :
    covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) ⟶ X.op :=
  SSet.opFunctorCompOpFunctorIso.inv.app _ ≫
    SSet.opFunctor.map ((cartesianMappingSimplexOppositeIso D).inv ≫ q)

/-- Reversing the standard simplex twice gives the canonical double-opposite comparison. -/
theorem oppositeStandardSimplex_involutive (m : ℕ) :
    SSet.opFunctor.map (stdSimplex.opIso.{u} ⦋m⦌).hom ≫
      (stdSimplex.opIso ⦋m⦌).hom = SSet.opFunctorCompOpFunctorIso.hom.app (Δ[m] : SSet.{u}) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change stdSimplex.objEquiv.{u}.symm
    (SimplexCategory.rev.map (stdSimplex.objEquiv.{u}
      (stdSimplex.objEquiv.{u}.symm (SimplexCategory.rev.map (stdSimplex.objEquiv.{u} x))))) = x
  rw [Equiv.apply_symm_apply, SimplexCategory.rev_map_rev_map]
  exact Equiv.symm_apply_apply _ _

/-- The opposed comparison is over the reversed base with its original projection. -/
theorem cartesianMappingSimplexOppositeComparison_overBase (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (p : X ⟶ Δ[n]) (q : cartesianMappingSimplex D ⟶ X)
    (hq : q ≫ p = cartesianMappingSimplexProjection D) :
    cartesianMappingSimplexOppositeComparison D q ≫ cartesianMappingSimplexOppositeBaseMap p =
      covariantMappingSimplexProjection (cartesianMappingSimplexCovariantDiagram D) := by
  let e := cartesianMappingSimplexOppositeIso D
  let P := covariantMappingSimplexProjection (cartesianMappingSimplexCovariantDiagram D)
  let V := covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)
  have hP : e.inv ≫ cartesianMappingSimplexProjection D =
      SSet.opFunctor.map P ≫ (stdSimplex.opIso ⦋n⦌).hom := by
    rw [← cartesianMappingSimplexOppositeIso_projection D, ← Category.assoc]
    simp only [e, P, Iso.inv_hom_id, Category.id_comp]
  change (SSet.opFunctorCompOpFunctorIso.inv.app V ≫ SSet.opFunctor.map (e.inv ≫ q)) ≫
    (SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom) = P
  calc
    _ = SSet.opFunctorCompOpFunctorIso.inv.app V ≫ SSet.opFunctor.map (e.inv ≫ (q ≫ p)) ≫
        (stdSimplex.opIso ⦋n⦌).hom := by simp only [Functor.map_comp, Category.assoc]
    _ = SSet.opFunctorCompOpFunctorIso.inv.app V ≫ SSet.opFunctor.map (e.inv ≫
        cartesianMappingSimplexProjection D) ≫ (stdSimplex.opIso ⦋n⦌).hom := by rw [hq]
    _ = P := by
      rw [hP, Functor.map_comp, Category.assoc, oppositeStandardSimplex_involutive]
      rw [← Category.assoc]
      change (SSet.opFunctorCompOpFunctorIso.inv.app V ≫
        (SSet.opFunctor ⋙ SSet.opFunctor).map P) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ = P
      rw [← SSet.opFunctorCompOpFunctorIso.inv.naturality P]
      simp

private theorem oppositeBaseMap_cocartesian (p : X ⟶ Δ[n]) (hp : cartesianFibrations p) :
    cocartesianFibrations (cartesianMappingSimplexOppositeBaseMap p) :=
  cocartesianFibrations_comp _ _ ((cartesianFibrations_iff_op_cocartesianFibrations p).1 hp)
    (cocartesianFibrations_of_isIso _)

private theorem unopEdge_opEdgeMap (e : (Δ[1] : SSet.{u}) ⟶ X) :
    MarkedSSet.unopEdge (opEdgeMap e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [MarkedSSet.yonedaEquiv_unopEdge, opEdgeMap]
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_app]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

private theorem unopEdge_opOpInv (e : (Δ[1] : SSet.{u}) ⟶ X) :
    MarkedSSet.unopEdge (e ≫ SSet.opFunctorCompOpFunctorIso.inv.app X) = opEdgeMap e := by
  apply MarkedSSet.unopEdge_injective
  rw [MarkedSSet.unopEdge_unopEdge, Category.assoc, Iso.inv_hom_id_app, unopEdge_opEdgeMap]
  exact Category.comp_id e

private theorem oppositeComparison_carriesMarked (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (p : X ⟶ Δ[n]) (q : cartesianMappingSimplex D ⟶ X)
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q)
    (e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D))
    (he : e ∈ covariantMappingSimplexMarkedEdges (cartesianMappingSimplexCovariantDiagram D)) :
    LeanFormalizations.Quasicategories.IsCocartesianEdge (cartesianMappingSimplexOppositeBaseMap p)
      (e ≫ cartesianMappingSimplexOppositeComparison D q) := by
  let i := cartesianMappingSimplexOppositeIso D
  let e' := opEdgeMap e ≫ i.inv
  have he' : e' ∈ cartesianMappingSimplexMarkedEdges D := by
    apply (cartesianMappingSimplexOppositeIso_mem_marked_iff D e').1
    change MarkedSSet.unopEdge ((opEdgeMap e ≫ i.inv) ≫ i.hom) ∈ _
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id, unopEdge_opEdgeMap]
  have heq : opEdgeMap (e' ≫ q) = e ≫ cartesianMappingSimplexOppositeComparison D q := by
    let V := covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D)
    have hq : e ≫ cartesianMappingSimplexOppositeComparison D q =
        (e ≫ SSet.opFunctorCompOpFunctorIso.inv.app V) ≫ SSet.opFunctor.map (i.inv ≫ q) :=
      (Category.assoc _ _ _).symm
    apply MarkedSSet.unopEdge_injective
    rw [unopEdge_opEdgeMap, hq, MarkedSSet.unopEdge_comp, unopEdge_opOpInv]
    exact Category.assoc _ _ _
  have hc := (HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op p (e' ≫ q)).1
    (h.carriesMarked e' he')
  rw [heq] at hc
  apply isCocartesianEdge_comp _ _ _ ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).1 hc)
  exact isCocartesianEdge_of_leftFibrations _ (MorphismProperty.rlp_of_isIso _ _) _

private theorem rev_const (d : SimplexCategory) (i : Fin (n + 1)) :
    SimplexCategory.rev.map (SimplexCategory.const d ⦋n⦌ i) =
      SimplexCategory.const d ⦋n⦌ i.rev := by
  ext j : 3
  rfl

private theorem isPullback_oppositeVertexFiber (p : X ⟶ Δ[n]) (i : Fin (n + 1)) :
    IsPullback (SSet.opFunctor.map (pullback.fst p (cartesianMappingSimplexVertexMap i.rev)))
      (SSet.opFunctor.map (pullback.snd p (cartesianMappingSimplexVertexMap i.rev)) ≫
        (stdSimplex.opIso ⦋0⦌).hom) (cartesianMappingSimplexOppositeBaseMap p) (cartesianMappingSimplexVertexMap i) := by
  simpa only [rev_const, Fin.rev_rev] using
    isPullback_oppositeSimplexPullback p (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev)

/-- The opposite of the original vertex fiber is the actual fiber at the reversed vertex. -/
def cartesianMappingSimplexOppositeVertexFiberIso (p : X ⟶ Δ[n]) (i : Fin (n + 1)) :
    (pullback p (cartesianMappingSimplexVertexMap i.rev)).op ≅
      pullback (cartesianMappingSimplexOppositeBaseMap p) (cartesianMappingSimplexVertexMap i) :=
  (isPullback_oppositeVertexFiber p i).isoPullback

private theorem oppositeVertexFiberIso_hom_fst (p : X ⟶ Δ[n]) (i : Fin (n + 1)) :
    (cartesianMappingSimplexOppositeVertexFiberIso p i).hom ≫ pullback.fst (cartesianMappingSimplexOppositeBaseMap p) (cartesianMappingSimplexVertexMap i) =
      SSet.opFunctor.map (pullback.fst p (cartesianMappingSimplexVertexMap i.rev)) :=
  (isPullback_oppositeVertexFiber p i).isoPullback_hom_fst

private abbrev cartesianFiberInclusion (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :=
  (cartesianMappingSimplexVertexFiberIso D i).inv ≫ pullback.fst
    (cartesianMappingSimplexProjection D) (cartesianMappingSimplexVertexMap i)

private abbrev covariantFiberInclusion (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :=
  (covariantMappingSimplexVertexFiberIso (cartesianMappingSimplexCovariantDiagram D) i).inv ≫ pullback.fst
    (covariantMappingSimplexProjection (cartesianMappingSimplexCovariantDiagram D))
    (cartesianMappingSimplexVertexMap i)

set_option backward.isDefEq.respectTransparency false in
private theorem covariantFiberInclusion_app (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ) (x : ((D.obj (op i.rev)).op).obj d) :
    (covariantFiberInclusion D i).app d x = ⟨SimplexCategory.const d.unop ⦋n⦌ i, x⟩ := by
  rw [covariantFiberInclusion, covariantMappingSimplexVertexFiberIso_inv_fst,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [covariantMappingSimplexZeroIso_inv_app]
  have h : SimplexCategory.const d.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i =
      SimplexCategory.const d.unop ⦋n⦌ i := by ext j : 3; rfl
  exact Sigma.ext h (heq_of_eq rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeComparison_fiberInclusion (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (q : cartesianMappingSimplex D ⟶ X) (i : Fin (n + 1)) :
    covariantFiberInclusion D i ≫ cartesianMappingSimplexOppositeComparison D q =
      SSet.opFunctor.map (cartesianFiberInclusion D i.rev ≫ q) := by
  let e := cartesianMappingSimplexOppositeIso D
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  have h : SSet.opObjEquiv (e.hom.app d ((cartesianFiberInclusion D i.rev).app d
      (SSet.opObjEquiv x))) = (covariantFiberInclusion D i).app d x := by
    rw [cartesianFiberInclusion, cartesianMappingSimplexVertexFiberIso_inv_fst_app,
      cartesianMappingSimplexOppositeIso_hom_app, covariantFiberInclusion_app]
    exact Sigma.ext ((rev_const d.unop i.rev).trans
      (congrArg (SimplexCategory.const d.unop ⦋n⦌) (Fin.rev_rev i))) (cast_heq _ _)
  change (SSet.opFunctor.map q).app d (SSet.opObjEquiv.symm
      (e.inv.app d (SSet.opObjEquiv.symm ((covariantFiberInclusion D i).app d x)))) =
    (SSet.opFunctor.map q).app d (SSet.opObjEquiv.symm ((cartesianFiberInclusion D i.rev).app d
      (SSet.opObjEquiv x)))
  rw [← h, Equiv.symm_apply_apply]
  exact congrArg ((SSet.opFunctor.map q).app d ∘ SSet.opObjEquiv.symm)
    (congrArg (fun f : cartesianMappingSimplex D ⟶ cartesianMappingSimplex D ↦
      f.app d ((cartesianFiberInclusion D i.rev).app d (SSet.opObjEquiv x))) e.hom_inv_id)

set_option backward.isDefEq.respectTransparency false in
/-- On the actual vertex fiber, the covariant comparison is the opposite of
the Cartesian comparison followed by the strict opposite-fiber isomorphism. -/
theorem cartesianMappingSimplexOppositeFiberComparison_eq
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (p : X ⟶ Δ[n]) (q : cartesianMappingSimplex D ⟶ X)
    (h : q ≫ p = cartesianMappingSimplexProjection D) (i : Fin (n + 1)) :
    covariantMappingSimplexFiberComparison (cartesianMappingSimplexCovariantDiagram D)
        (cartesianMappingSimplexOppositeBaseMap p) (cartesianMappingSimplexOppositeComparison D q)
        (cartesianMappingSimplexOppositeComparison_overBase D p q h) i =
      SSet.opFunctor.map (cartesianMappingSimplexFiberComparison D p q h i.rev) ≫
        (cartesianMappingSimplexOppositeVertexFiberIso p i).hom := by
  let f := cartesianMappingSimplexFiberComparison D p q h i.rev
  have hf : f ≫ pullback.fst _ _ = cartesianFiberInclusion D i.rev ≫ q := by
    simpa only [f, ← Category.assoc] using
      cartesianMappingSimplexFiberComparison_fst D p q h i.rev
  apply pullback.hom_ext
  · rw [covariantMappingSimplexFiberComparison_fst, ← Category.assoc]
    change covariantFiberInclusion D i ≫ cartesianMappingSimplexOppositeComparison D q =
      (SSet.opFunctor.map f ≫ (cartesianMappingSimplexOppositeVertexFiberIso p i).hom) ≫ _
    rw [Category.assoc (SSet.opFunctor.map f), oppositeVertexFiberIso_hom_fst,
      ← Functor.map_comp, hf, oppositeComparison_fiberInclusion]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem oppositeComparison_fiberwise (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    (p : X ⟶ Δ[n]) (q : cartesianMappingSimplex D ⟶ X)
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) (i : Fin (n + 1)) :
    categoricalEquivalences (covariantMappingSimplexFiberComparison
      (cartesianMappingSimplexCovariantDiagram D) (cartesianMappingSimplexOppositeBaseMap p)
      (cartesianMappingSimplexOppositeComparison D q)
      (cartesianMappingSimplexOppositeComparison_overBase D p q h.overBase) i) := by
  rw [cartesianMappingSimplexOppositeFiberComparison_eq D p q h.overBase i]
  exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff _).2 (h.fiberwise i.rev))
    (categoricalEquivalences.of_isIso _)

/-- HTT Proposition 3.2.2.10 in its printed Cartesian orientation. The actual
map from the last-vertex mapping simplex is a categorical equivalence. -/
theorem categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence
    {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Δ[n]} {q : cartesianMappingSimplex D ⟶ X}
    (h : IsCartesianMappingSimplexQuasiEquivalence D p q) : categoricalEquivalences q := by
  have hOpp := categoricalEquivalence_covariantMappingSimplexQuasiEquivalence
    (show IsCovariantMappingSimplexQuasiEquivalence (cartesianMappingSimplexCovariantDiagram D)
      (cartesianMappingSimplexOppositeBaseMap p) (cartesianMappingSimplexOppositeComparison D q) from
      ⟨oppositeBaseMap_cocartesian p h.cartesian, cartesianMappingSimplexOppositeComparison_overBase D p q h.overBase,
        oppositeComparison_carriesMarked D p q h, oppositeComparison_fiberwise D p q h⟩)
  let e := cartesianMappingSimplexOppositeIso D
  change categoricalEquivalences (SSet.opFunctorCompOpFunctorIso.inv.app _ ≫
    SSet.opFunctor.map (e.inv ≫ q)) at hOpp
  have hMap := (categoricalEquivalences.cancel_left_of_respectsIso _ _).1 hOpp
  exact (categoricalEquivalences.cancel_left_of_respectsIso e.inv q).1
    ((categoricalEquivalences_op_iff (e.inv ≫ q)).1 hMap)

end

end HigherToposTheory
