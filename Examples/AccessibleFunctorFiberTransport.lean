module

import HigherToposTheory.Chapter5.AccessibleFunctorFiberTransport
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.ArrowEndpointFamilies
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.FilteredDiagrams
import all HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import all HigherToposTheory.Chapter5.FilteredSections

/-!
A colimit of the constant diagram on the identity of the initial vertex
is transported over the nonidentity base edge of the walking arrow. Its
ambient source stays the initial vertex, while the arrow target moves to
the final vertex.
-/

open CategoryTheory Limits Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (lift lift_fst lift_fst_assoc lift_snd lift_snd_assoc)
open HigherToposTheory HigherToposTheory.FunctorAccessibility
open HigherToposTheory.RelativeColimitEdgeTransport
open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoints isKappaFiltered_stdSimplexOne IsKappaSmall)
open scoped Simplicial

universe u

namespace AccessibleFunctorFiberTransportExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev point := (Δ[0] : SSet.{u})
private abbrev first := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev last := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev F : I.{u} ⟶ I := 𝟙 I

private abbrev P : ObjectProperty I.{u}.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = first

private abbrev i := (fullSubcategory I.{u} P).ι
private abbrev q := projection i.{u} F.{u}

private theorem ambientSource_const {A : SSet.{u}} (d : A ⟶ (fullSubcategory I P : SSet.{u})) :
    d ≫ i = SSet.const first := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro j
  let v := SimplexCategory.const ⦋0⦌ n.unop j
  have hn := ConcreteCategory.congr_hom ((d ≫ i).naturality v.op) x
  have hmem := (mem_fullSubcategory_obj_zero P _).1
    (d.app (op ⦋0⦌) (A.map v.op x)).property
  change ((d.app (op ⦋0⦌) (A.map v.op x)).val : I _⦋0⦌) = _ at hn
  change (d.app (op ⦋0⦌) (A.map v.op x)).val = first at hmem
  exact congrArg (fun z : I _⦋0⦌ ↦ z 0) (hn.symm.trans hmem)

private def sourcePoint : point.{u} ⟶ endpointFiber q F 1 := by
  let d : point.{u} ⟶ (fullSubcategory I P : SSet.{u}) :=
    SSet.const ⟨first, (mem_fullSubcategory_obj_zero P _).2 rfl⟩
  let a := diagramPoint (SSet.const first : I.{u} ⟶ I)
  let k := stdSimplex.δ (1 : Fin 2) ≫ F
  have h₀ : a ≫ arrowEndpoint I 0 = d ≫ i := by
    change diagramPoint (SSet.const first : I.{u} ⟶ I) ≫ _ = _
    rw [diagramPoint_arrowEndpoint, SSet.comp_const, ambientSource_const]
  have h₁ : a ≫ arrowEndpoint I 1 = k ≫ F := by
    change diagramPoint (SSet.const first : I.{u} ⟶ I) ≫ _ = (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I) ≫ 𝟙 I
    rw [diagramPoint_arrowEndpoint, SSet.comp_const, stdSimplex.δ_one_eq_const, Category.comp_id,
      Category.comp_id]
  let b : point.{u} ⟶ arrowFamily i F := pullback.lift a (lift d k) (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, arrowEndpoints, lift_fst, lift_fst_assoc] using h₀
    · simpa only [Category.assoc, arrowEndpoints, lift_snd, lift_snd_assoc] using h₁)
  have hb : b ≫ q = k := by
    calc
      b ≫ q = (b ≫ q) ≫ F := by simp [F]
      _ = b ≫ arrow i F ≫ arrowEndpoint I 1 := by rw [Category.assoc, arrow_target]
      _ = a ≫ arrowEndpoint I 1 := by
        simp only [← Category.assoc, b, arrow, pullback.lift_fst]
      _ = k := by simpa [F] using h₁
  exact pullback.lift b (𝟙 point) (by rw [hb, Category.id_comp])

private abbrev sourceCone : simplicialRightCone I.{u} ⟶ endpointFiber q F 1 :=
  (stdSimplex.isTerminalObj₀.from _) ≫ sourcePoint

private theorem markedColimits {L : SSet.{u}} (hL : IsWeaklyContractible L)
    (d : L ⟶ (fullSubcategory I P : SSet.{u})) :
    HasMarkedColimit P d := by
  refine ⟨SSet.const first, ?_, isColimitDiagram_const_of_isWeaklyContractible hL first, ?_⟩
  · rw [SSet.comp_const, ambientSource_const]
  · change (SSet.const (X := simplicialRightCone L) first).app (op ⦋0⦌)
      (simplicialRightConeVertex L) = first
    simp [SSet.const_app, SimplexCategory.const_eq_id]

set_option backward.isDefEq.respectTransparency false in
private theorem arrowTarget_at_endpoint (j : Fin 2)
    (b : simplicialRightCone I.{u} ⟶ endpointFiber q F j) :
    b ≫ pullback.fst q.{u} (stdSimplex.δ j ≫ F) ≫ arrow i F ≫ arrowEndpoint I 1 =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ j := by
  rw [arrow_target, ← Category.assoc b, Category.assoc b, ← Category.assoc (pullback.fst _ _),
    pullback.condition]
  simp only [F, Category.comp_id]
  rw [← Category.assoc b]
  exact congrArg (· ≫ stdSimplex.δ j) (stdSimplex.isTerminalObj₀.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The two endpoints of an actual section-cylinder lift carry distinct
arrow targets. The transported cone is colimiting in the strict final fiber
and still projects to the initial vertex of the ambient walking arrow. -/
theorem original_transport :
    ∃ t : Transport q.{u} F (𝟙 _),
      IsColimitDiagram sourceCone.{u} ∧ IsColimitDiagram (sourceCone.{u} ≫ t.diagram) ∧
      (sourceCone ≫ t.diagram) ≫ endpointAmbientSource i F F 0 = SSet.const first ∧
      (sourceCone.{u} ≫ pullback.fst q.{u} (stdSimplex.δ (1 : Fin 2) ≫ F) ≫ arrow i F ≫ arrowEndpoint I 1) ≠
        (sourceCone.{u} ≫ t.diagram) ≫ pullback.fst q.{u} (stdSimplex.δ (0 : Fin 2) ≫ F) ≫
          arrow i F ≫ arrowEndpoint I 1 := by
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let κ : Cardinal.{0} := Cardinal.aleph0
  have hκ : κ.IsRegular := Cardinal.isRegular_aleph0
  have htransport : PreservesSmallFilteredFiberColimits q κ κ :=
    preservesSmallFilteredFiberColimits_projection_of_markedColimits P F
      (fun _ hL d ↦ markedColimits hL.isWeaklyContractible d)
  obtain ⟨t, ht⟩ := htransport F
  have hI : IsKappaFiltered I.{u} κ := (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne hκ)
  have hsmall : IsKappaSmall I.{u} κ :=
    hasCardinalLT_of_finite I.{u}.N κ hκ.aleph0_le
  have hsource : IsColimitDiagram sourceCone := by
    apply (isColimitDiagram_strictFiber_iff P F (stdSimplex.δ (1 : Fin 2) ≫ F) sourceCone
      (markedColimits hI.isWeaklyContractible)).2
    rw [← Category.assoc, ← Category.assoc, ambientSource_const]
    exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋1⦌) _
  have htarget : (sourceCone ≫ t.diagram) ≫ endpointAmbientSource i F F 0 = SSet.const first := by
    change (sourceCone ≫ t.diagram) ≫ pullback.fst _ _ ≫ source i F ≫ i = _
    rw [← Category.assoc, ← Category.assoc, ambientSource_const]
  refine ⟨t, hsource, ht hsmall hI sourceCone hsource, htarget, ?_⟩
  rw [arrowTarget_at_endpoint 1, arrowTarget_at_endpoint 0, stdSimplex.δ_one_eq_const,
    stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
  intro h
  have hx := congrArg (fun c : simplicialRightCone I.{u} ⟶ I ↦
    c.app (op ⦋0⦌) (simplicialRightConeVertex I)) h
  have hx' : (0 : Fin 2) = 1 := stdSimplex.obj₀Equiv.symm.injective (by
    simpa [SSet.const_app, SimplexCategory.const_eq_id] using hx)
  exact (by decide : (0 : Fin 2) ≠ 1) hx'

end

end AccessibleFunctorFiberTransportExamples
