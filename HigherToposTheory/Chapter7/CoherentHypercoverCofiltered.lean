module

public import HigherToposTheory.Chapter7.CoherentHypercoverRefinement
public import HigherToposTheory.Chapter5.TopologicalNerveFilteredness
public import Mathlib.CategoryTheory.Enriched.Opposite
import all HigherToposTheory.Chapter1.SingularSphereComparison
import HigherToposTheory.Chapter1.SingularHomotopyComparison
import HigherToposTheory.Chapter4.MixedNerveInvariance
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Cofilteredness of the coherent hypercover index

The opposite realized enrichment is filtered by common bounded split refinements
and nullhomotopy of spheres after refinement. The realization–singular unit compares
its nerve with the opposite of the actual coherent hypercover index. This is the
index argument in [Hoyois, *Higher Galois theory*, §5](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13),
using [HTT Proposition 5.3.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402).
-/

@[expose] public section

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverInitiality
open TopologicalCategory HypercoverIndex CoherentHypercoverIndex

universe u v
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem realized_sphere_refinement
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (n : ℕ) (a : C(unitSphere n, (cgGeometricRealization.obj A).obj))
    {k : A ⟶ B}
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ A)
    (hf : Nonempty (SSet.Homotopy
      (f ≫ cgGeometricRealizationAdjunction.unit.app A)
      ((SingularSphereComparison.singularSphereMapEquiv n _).symm a)))
    (b : B _⦋0⦌) (hb : Nonempty (SSet.Homotopy (f ≫ k) (SSet.const b))) :
    ((cgContinuousMap (cgGeometricRealization.map k)).comp a).Nullhomotopic := by
  let R := cgGeometricRealization.{u}
  let S := cgSingular.{u}
  let η := cgGeometricRealizationAdjunction.unit
  let τ := (SingularSphereComparison.singularSphereMapEquiv n (R.obj A)).symm a
  let e := (SingularSphereComparison.realizedBoundarySphereHomeo.{u} n).symm
  let h := singularHomotopyEquiv _ _ hf.some
  have hAdj (q : (∂Δ[n + 1] : SSet.{u}) ⟶ S.obj (R.obj A)) :
      SingularSphereComparison.singularSphereMapEquiv n (R.obj A) q =
        (singularAdjoint q).comp (ContinuousMap.ofClass e) := rfl
  have h₁ : a.Homotopic ((singularAdjoint (f ≫ η.app A)).comp (ContinuousMap.ofClass e)) := by
    have ha : a = (singularAdjoint τ).comp (ContinuousMap.ofClass e) := by
      rw [← hAdj]
      exact (Equiv.apply_symm_apply _ a).symm
    rw [ha]
    exact ContinuousMap.Homotopic.comp ⟨h.symm⟩ (ContinuousMap.Homotopic.refl _)
  have h₂ : (singularAdjoint ((f ≫ k) ≫ η.app B)).Nullhomotopic := by
    apply (singularAdjoint_nullhomotopic_iff _).2
    refine ⟨(η.app B).app (op ⦋0⦌) b, ?_⟩
    change Nonempty (SSet.Homotopy ((f ≫ k) ≫ η.app B)
      (SSet.const (X := (∂Δ[n + 1] : SSet.{u})) ((η.app B).app (op ⦋0⦌) b)))
    exact (SSet.const_comp (X := (∂Δ[n + 1] : SSet.{u})) b (η.app B)) ▸
      KanHomotopyCategory.homotopy_postcomp hb.some (η.app B)
  obtain ⟨y, hy⟩ := h₂
  refine ⟨y, ((ContinuousMap.Homotopic.refl _).comp h₁).trans ?_⟩
  rw [← ContinuousMap.comp_assoc, ← singularAdjoint_postcomp, Category.assoc]
  change ((singularAdjoint (f ≫ η.app A ≫ (R ⋙ S).map k)).comp _).Homotopic _
  rw [← η.naturality, ← Category.assoc]
  change ((singularAdjoint ((f ≫ k) ≫ η.app B)).comp _).Homotopic _
  simpa using hy.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass e))

private abbrev realizedRefinementPoint {A : Type v} [Category A]
    [EnrichedOrdinaryCategory SSet.{u} A] {y z : A} (r : y ⟶ z) :
    homSpace (C := cgRealizationEnrichment A) y z :=
  (Functor.LaxMonoidal.ε cgGeometricRealization ≫
    cgGeometricRealization.map (eHomEquiv SSet.{u} r)).hom PUnit.unit

set_option backward.isDefEq.respectTransparency false in
private theorem realize_postcompose {A : Type v} [Category A]
    [EnrichedOrdinaryCategory SSet.{u} A] (x : A) {y z : A} (r : y ⟶ z) :
    cgContinuousMap (cgGeometricRealization.map (eHomWhiskerLeft SSet.{u} (C := A) x r)) =
      postcomposeHomSpace (C := cgRealizationEnrichment.{u, v} A) x (realizedRefinementPoint (A := A) r) := by
  let W := CompactlyGeneratedWeakHausdorff.{u}
  let R := cgGeometricRealization.{u}
  let x' : ForgetEnrichment W (TransportEnrichment R A) := x
  let g := EnrichedFunctorCategory.transportComponent R r
  have eqMap : eHomWhiskerLeft W x' g = R.map (eHomWhiskerLeft SSet.{u} (C := A) x r) :=
    EnrichedFunctorCategory.whiskerLeft_transport R x r
  have eqCont := congrArg (fun k ↦ cgContinuousMap k) eqMap
  refine eqCont.symm.trans ?_
  let Q := R.obj (x ⟶[SSet.{u}] y)
  let t := Functor.LaxMonoidal.ε R ≫ R.map (eHomEquiv SSet.{u} r)
  have hu : (ρ_ Q).inv = CartesianMonoidalCategory.lift (𝟙 Q)
      (CartesianMonoidalCategory.isTerminalTensorUnit.from Q) := by
    apply (cancel_mono (ρ_ Q).hom).1
    rw [Iso.inv_hom_id, CartesianMonoidalCategory.lift_rightUnitor_hom]
  have ht : CartesianMonoidalCategory.isTerminalTensorUnit.from Q ≫ t =
      cgHom (ContinuousMap.const _ (realizedRefinementPoint (A := A) r)) := by
    ext a
    rfl
  change cgContinuousMap ((ρ_ Q).inv ≫ Q ◁ t ≫
    eComp W (C := cgRealizationEnrichment.{u,v} A) x y z) = _
  rw [hu, CartesianMonoidalCategory.lift_whiskerLeft_assoc, ht]
  rfl

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (H : ObjectClass J X)

abbrev RealizedOpposite := cgRealizationEnrichment.{u, u + 1} (KanIndex H)ᵒᵖ

/-- The realized opposite of the completed refinement category meets the topological
filteredness test. The refinement is an original arrow over the augmentation. -/
theorem realizedOpposite_filtered : (RealizedOpposite H).IsFiltered := by
  let D := KanIndex H
  let : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex := HypercoverExInfinity.kan_hom
  refine ⟨?_, ?_⟩
  · intro n objs
    let a (i : Fin n) : HypercoverIndex.Index H := (show Dᵒᵖ from objs i).unop
    obtain ⟨j, hj⟩ := BoundedSplitHypercover.exists_common_representative_refinement J X
      (fun i ↦ (a i).obj.left) (fun i ↦ (a i).obj.hom) (fun i ↦ (H.isHypercover _ (a i).property).1)
    let w : D := complete (decode H j)
    refine ⟨show Dᵒᵖ from op w, fun i ↦ ?_⟩
    obtain ⟨r, hr⟩ := hj i
    let rr : w ⟶ (show D from a i) := ObjectProperty.homMk (Over.homMk r hr)
    exact ⟨realizedRefinementPoint rr.op⟩
  · intro x y n a
    let x₀ : D := (show Dᵒᵖ from x).unop
    let y₀ : D := (show Dᵒᵖ from y).unop
    let A := y₀ ⟶[SSet.{u}] x₀
    let R := cgGeometricRealization.{u}
    let η := cgGeometricRealizationAdjunction.unit
    let : A.KanComplex := HypercoverExInfinity.kan_hom y₀ x₀
    let : (cgSingular.obj (R.obj A)).KanComplex :=
      singularEnrichmentHom_kanComplex (RealizedOpposite H) x y
    let a' := (SingularSphereComparison.singularSphereMapEquiv n (R.obj A)).symm a
    obtain ⟨t, _, ht⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan (X := A) (Y := cgSingular.obj (R.obj A)) (η.app A)).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (cgGeometricRealization_unit_weakEquivalence A))
    let f := a' ≫ t
    have hf : Nonempty (SSet.Homotopy (f ≫ η.app A) a') := by
      simpa only [f, Category.assoc, Category.comp_id] using KanHomotopyCategory.homotopy_precomp a' ht.some
    obtain ⟨w, r, b, hb⟩ := exists_refined_nullhomotopy y₀ x₀ n f
    let k := eHomWhiskerLeft SSet.{u} (op x₀) r.op
    have hk : k = eHomWhiskerRight SSet.{u} r x₀ := by
      exact EnrichedFunctorCategory.whiskerLeft_opposite r x₀
    obtain ⟨p, hp⟩ := realized_sphere_refinement n a f hf b
      (show Nonempty (SSet.Homotopy (f ≫ k) (SSet.const b)) by rwa [hk])
    rw [realize_postcompose] at hp
    exact ⟨op w, realizedRefinementPoint r.op, p, hp⟩

/-- The actual opposite coherent nerve is filtered. The comparison is induced by the same-object
realization–singular unit on the completed Homs. -/
theorem ambient_op_filtered : HigherToposTheory.IsFiltered (IndexNerve H).op := by
  let D := (KanIndex H)ᵒᵖ
  let T := RealizedOpposite H
  let E := ForgetEnrichment SSet.{u} (singularEnrichment T)
  let : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex :=
    fun x y ↦ HypercoverExInfinity.kan_hom y.unop x.unop
  let : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex := singularEnrichmentHom_kanComplex T
  let F : EnrichedFunctor SSet.{u} D E := cgEnrichmentUnit D
  have hF : SimplicialFunctor.IsGeometricEquivalence F := cgEnrichmentUnit_isGeometricEquivalence D
  have hN := (SimplicialFunctor.isGeometricEquivalence_iff_simplicialNerve F).1 hF
  let : (SimplicialNerve D).Quasicategory := SimplicialNerve.quasicategory _
  let : (SimplicialNerve E).Quasicategory := topologicalNerve_quasicategory T
  have hCat := hN.categoricalEquivalences
  have hFilt : HigherToposTheory.IsFiltered (SimplicialNerve E) :=
    (TopologicalCategory.isFiltered_iff_topologicalNerve (C := T)).1 (realizedOpposite_filtered H)
  exact (isKappaFiltered_iff_of_iso (simplicialNerveOppositeIso _) _).2
    ((isKappaFiltered_iff_of_categoricalEquivalence hCat).2 hFilt)

end

end HigherToposTheory.HypercoverInitiality
