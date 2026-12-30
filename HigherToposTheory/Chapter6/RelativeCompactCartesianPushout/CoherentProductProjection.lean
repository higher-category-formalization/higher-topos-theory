module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.EnrichedProjectionPresheaf
import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter1.WeakContractibility

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem geometric_projection
    (X Y : SSet.{u}) (hY : IsWeaklyContractible Y) :
    simplicialGeometricWeakEquivalences (fst X Y) := by
  let f := stdSimplex.isTerminalObj₀.from Y
  have hIso : IsIso (fst X (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
      ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct X Δ[0]⟩
  have h : fst X Y = (𝟙 X ⊗ₘ f) ≫ fst X (Δ[0] : SSet.{u}) := by simp
  rw [h]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_tensor _ _ (simplicialGeometricWeakEquivalences.id_mem X) hY)
    (simplicialGeometricWeakEquivalences.of_isIso _)

private theorem coherentProjection_geometric
    {A K : SSet.{u}} (x y : coherentRealization.obj (A ⊗ K))
    (hK : IsWeaklyContractible
      ((coherentRealization.map (snd A K)).obj x ⟶[SSet.{u}] (coherentRealization.map (snd A K)).obj y)) :
    simplicialGeometricWeakEquivalences ((coherentRealization.map (fst A K)).map x y) := by
  let c := coherentRealizationProductComparison A K
  have he := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory c).1
    (isFullyFaithful_coherentRealizationProductComparison A K) x y
  have hC : simplicialGeometricWeakEquivalences (c.map x y) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 he
  rw [← coherentRealizationProductComparison_π₁]
  change simplicialGeometricWeakEquivalences (c.map x y ≫ fst _ _)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hC (geometric_projection _ _ hK)

private theorem coherentHom_weaklyContractible_of_le
    {P : Type u} [PartialOrder P] {x y : P} (h : x ≤ y) :
    IsWeaklyContractible (EndpointChain.endpoint x ⟶[SSet.{u}] EndpointChain.endpoint y) := by
  apply (isWeaklyContractible_iff_of_iso (EndpointChain.homIso x y)).2
  apply isWeaklyContractible_nerve_of_isInitial (c := EndpointChain.edge h)
  refine Limits.IsInitial.ofUniqueHom (fun z ↦ homOfLE ((EndpointChain.le_iff _ _).2 (by
    intro j hj
    rcases (EndpointChain.mem_edge h j).1 hj with rfl | rfl
    · exact z.left
    · exact z.right))) (fun z f ↦ Subsingleton.elim _ _)


/-- The realized-singular projection from a product induces equivalences on
every relevant Hom whenever its discarded coherent Hom is contractible. -/
private theorem realizationSingularProjection_geometric
    {A K : SSet.{u}} (x y : realizationSingularCategory (A ⊗ K))
    (hK : IsWeaklyContractible
      ((coherentRealization.map (snd A K)).obj (show coherentRealization.obj (A ⊗ K) from x)
        ⟶[SSet.{u}]
      (coherentRealization.map (snd A K)).obj (show coherentRealization.obj (A ⊗ K) from y))) :
    simplicialGeometricWeakEquivalences ((RS.map (fst A K)).map x y) := by
  change simplicialGeometricWeakEquivalences (cgSingular.map (cgGeometricRealization.map
    ((coherentRealization.map (fst A K)).map x y)))
  apply (cgSingular_weakEquivalence_iff _).2
  apply (cgGeometricRealization_weakEquivalence_iff _).2
  exact coherentProjection_geometric _ _ hK

private abbrev productSlice {A K : SSet.{u}} (s : K _⦋0⦌) : A ⟶ A ⊗ K :=
  lift (𝟙 A) (SSet.const s)

private theorem productSlice_projection_obj {A K : SSet.{u}} (x : realizationSingularCategory A)
    (s : K _⦋0⦌) :
    (RS.map (snd A K)).obj ((RS.map (productSlice s)).obj x) = printedYonedaObject s := by
  obtain ⟨a, rfl⟩ : ∃ a : A _⦋0⦌, printedYonedaObject a = x :=
    ⟨coherentRealizationObjectsIso.hom.app A x, by
      exact (coherentRealizationObjectsIso.app A).toEquiv.symm_apply_apply x⟩
  rw [rsMap_yonedaObject, rsMap_yonedaObject]
  have he := congrArg (fun f : A ⟶ K ↦ f.app (op ⦋0⦌) a)
    (lift_snd (𝟙 A) (SSet.const s))
  have hs : (snd A K).app (op ⦋0⦌) ((productSlice s).app (op ⦋0⦌) a) = s := by
    refine he.trans ?_
    exact (by
      have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) s)
      simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h)
  rw [hs]

/-- When the discarded Poset Hom is contractible, the actual restriction of
the product representable is equivalent to the original first representable. -/
private theorem productRepresentable_restrict_of_weaklyContractible
    {A K : SSet.{u}} (s : K _⦋0⦌) (b : (A ⊗ K) _⦋0⦌)
    (hK : IsWeaklyContractible
      (@EnrichedCategory.Hom SSet.{u} _ _ (coherentRealization.obj K) _
        (printedYonedaObject s) (printedYonedaObject ((snd A K).app (op ⦋0⦌) b)))) :
    AreHomotopic (U.map (SSet.opFunctor.map (productSlice s)) ≫ printedYonedaPresheaf b)
      (printedYonedaPresheaf ((fst A K).app (op ⦋0⦌) b)) := by
  apply restrict_printedYonedaPresheaf_of_projection (productSlice s) (fst A K)
    (lift_fst (𝟙 A) (SSet.const s)) b
  intro x
  apply realizationSingularProjection_geometric
  let x' : coherentRealization.obj (A ⊗ K) := (RS.map (productSlice s)).obj x
  let y' : coherentRealization.obj (A ⊗ K) := printedYonedaObject b
  have hx : (coherentRealization.map (snd A K)).obj x' = (printedYonedaObject s : coherentRealization.obj K) :=
    productSlice_projection_obj x s
  have hy : (coherentRealization.map (snd A K)).obj y' =
      (printedYonedaObject ((snd A K).app (op ⦋0⦌) b) : coherentRealization.obj K) :=
    rsMap_yonedaObject (snd A K) b
  change IsWeaklyContractible
    ((coherentRealization.map (snd A K)).obj x' ⟶[SSet.{u}] (coherentRealization.map (snd A K)).obj y')
  rw [hx, hy]
  exact hK


end
end HigherToposTheory.RelativeCompactCartesianPushout
