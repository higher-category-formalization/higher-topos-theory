module

import HigherToposTheory.Chapter1.CoherentNerveCounitNonKan
import HigherToposTheory.Chapter2.InitialFinalObjects
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Non-Kan witnesses for the enriched coherent nerve counit

This example exercises the two non-Kan extensions for HTT Warning 1.2.3.3 from
`HigherToposTheory.Chapter1.CoherentNerveCounitNonKan` on concrete non-inner-fibrant simplicial
sets and categories:

1. `Λ[2, 1]` and `∂Δ[2]` are nonsingular (`SSet.Nonsingular`) but fail inner horn filling
   (`¬ Quasicategory`, hence not Kan). Their walking-arrow simplicial categories
   `walkingSimplicialArrow.obj Λ[2, 1]` and `walkingSimplicialArrow.obj ∂Δ[2]` nevertheless have
   geometric equivalences as actual enriched coherent nerve counits, by
   `coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence` and
   `coherentNerveCounit_walkingSimplicialArrow_forward_geometricWeakEquivalence`.
2. Empty forward hom (`⊥ : (Δ[0] : SSet.{0}).Subcomplex`) is handled without nonemptiness hypotheses.
3. The non-identity enriched functor `walkingSimplicialArrow.map hornToBoundary :
   walkingSimplicialArrow.obj Λ[2, 1] ⟶ walkingSimplicialArrow.obj ∂Δ[2]` exercises
   `coherentNerveCounitHomLift_comp`, `coherentNerveCounitHomSection_naturality`, and
   `coherentNerveCounitHom_splitEpi_inKanHo` between two non-inner-fibrant simplicial categories.
4. Negative control on prism rigidity: `nerve (SingleObj (Multiplicative (ZMod 2)))` admits a
   simplicial homotopy `Δ[1] ⊗ Δ[1] ⟶ nerve (SingleObj (Multiplicative (ZMod 2)))` whose endpoint
   maps agree on all vertices (since there is a single vertex) yet differ on 1-simplices, proving
   that `[K.Nonsingular]` cannot be dropped from `nonsingular_homotopy_eq_of_vertex_eq` and that
   `nerve (SingleObj (Multiplicative (ZMod 2)))` is not nonsingular.
-/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

namespace CoherentNerveCounitNonKanExample

noncomputable section

/-- The inner horn `Λ[2, 1]` lies inside the boundary `∂Δ[2]`. -/
private theorem horn_two_one_le_boundary : (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) ≤ ∂Δ[2] := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.1

/-- The inclusion `Λ[2, 1] ⟶ ∂Δ[2]`. -/
private def hornToBoundary : (Λ[2, 1] : SSet.{0}) ⟶ (∂Δ[2] : SSet.{0}) :=
  SSet.Subcomplex.homOfLE horn_two_one_le_boundary

/-- The boundary `∂Δ[2]` fails inner horn filling, hence is not a quasicategory (nor Kan). -/
private theorem not_quasicategory_boundary_two : ¬ (∂Δ[2] : SSet.{0}).Quasicategory := by
  intro hq
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    hornToBoundary
  have hcomp : Λ[2, 1].ι ≫ g ≫ ∂Δ[2].ι = Λ[2, 1].ι := by
    rw [← Category.assoc, ← hg]
    exact SSet.Subcomplex.homOfLE_ι horn_two_one_le_boundary
  have hid : g ≫ ∂Δ[2].ι = 𝟙 (Δ[2] : SSet.{0}) := by
    have h012 : ∀ j : Fin 3,
        (stdSimplex.objEquiv (SSet.yonedaEquiv (g ≫ ∂Δ[2].ι))).toOrderHom j = j := by
      intro j
      have hmem : stdSimplex.obj₀Equiv.symm j ∈ (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
        rw [mem_horn_iff_notMem_range]
        by_cases hj : j = 0
        · refine ⟨2, by decide, ?_⟩
          rintro ⟨a, ha⟩
          have ha0 : a = 0 := Fin.ext (by have := a.isLt; have : ⦋0⦌.len = 0 := rfl; omega)
          subst ha0 hj
          exact absurd ha (by decide)
        · refine ⟨0, by decide, ?_⟩
          rintro ⟨a, ha⟩
          have ha0 : a = 0 := Fin.ext (by have := a.isLt; have : ⦋0⦌.len = 0 := rfl; omega)
          subst ha0
          exact hj ha
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
        ⟨stdSimplex.obj₀Equiv.symm j, hmem⟩
      change ((g ≫ ∂Δ[2].ι).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm j) =
        stdSimplex.obj₀Equiv.symm j at hv
      have hnat := ConcreteCategory.congr_hom
        ((g ≫ ∂Δ[2].ι).naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have hsrc : (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = stdSimplex.obj₀Equiv.symm j := by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext ⟨a, ha⟩
        have : (unop (op ⦋0⦌)).len = 0 := rfl
        have : a = 0 := by omega
        subst this; rfl
      have h1 : (g ≫ ∂Δ[2].ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
          (Δ[2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op
            (SSet.yonedaEquiv (g ≫ ∂Δ[2].ι)) := by
        rw [← hsrc]; exact hnat
      have h2 := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) (h1.symm.trans hv)
      exact h2
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext j
    exact congrArg Fin.val (h012 j)
  have hmem : stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
    have hval := ConcreteCategory.congr_hom (NatTrans.congr_app hid (op ⦋2⦌))
      (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
    change (g.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).val =
      stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) at hval
    rw [← hval]
    exact (g.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))).property
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).mp hmem
  exact hj ⟨j, rfl⟩

/-- Witness 1 (`Λ[2, 1]`): non-inner-fibrant, nonsingular, and the actual enriched counit of
`W(Λ[2, 1])` is a geometric equivalence (and a geometric weak equivalence on its forward hom). -/
example :
    ¬ (Λ[2, 1] : SSet.{0}).Quasicategory ∧
    SimplicialFunctor.IsGeometricEquivalence
      (coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj (Λ[2, 1] : SSet.{0}))) ∧
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app
        (walkingSimplicialArrow.obj (Λ[2, 1] : SSet.{0}))).map
        (vertex coherentRealization coherentRealizationObjectsIso
          ((coherentNerveVertexEquiv _).symm .source))
        (vertex coherentRealization coherentRealizationObjectsIso
          ((coherentNerveVertexEquiv _).symm .target))) :=
  ⟨not_quasicategory_horn_two_one,
   coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence (Λ[2, 1] : SSet.{0}),
   coherentNerveCounit_walkingSimplicialArrow_forward_geometricWeakEquivalence (Λ[2, 1] : SSet.{0})⟩

/-- Witness 2 (`∂Δ[2]`): non-inner-fibrant circle model with nonsingular walking arrow whose
actual enriched counit is a geometric equivalence. -/
example :
    ¬ (∂Δ[2] : SSet.{0}).Quasicategory ∧
    SimplicialFunctor.IsGeometricEquivalence
      (coherentRealizationAdjunction.counit.app (walkingSimplicialArrow.obj (∂Δ[2] : SSet.{0}))) ∧
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app
        (walkingSimplicialArrow.obj (∂Δ[2] : SSet.{0}))).map
        (vertex coherentRealization coherentRealizationObjectsIso
          ((coherentNerveVertexEquiv _).symm .source))
        (vertex coherentRealization coherentRealizationObjectsIso
          ((coherentNerveVertexEquiv _).symm .target))) :=
  ⟨not_quasicategory_boundary_two,
   coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence (∂Δ[2] : SSet.{0}),
   coherentNerveCounit_walkingSimplicialArrow_forward_geometricWeakEquivalence (∂Δ[2] : SSet.{0})⟩

/-- Witness 3 (empty forward hom `⊥`): handled uniformly without any nonemptiness assumption. -/
example :
    SimplicialFunctor.IsGeometricEquivalence
      (coherentRealizationAdjunction.counit.app
        (walkingSimplicialArrow.obj (⊥ : (Δ[0] : SSet.{0}).Subcomplex))) :=
  coherentNerveCounit_walkingSimplicialArrow_isGeometricEquivalence (⊥ : (Δ[0] : SSet.{0}).Subcomplex)

/-- Witness 4 (Part 1 naturality & strict lift factorization): a non-identity enriched functor
`W(Λ[2, 1]) ⟶ W(∂Δ[2])` between non-inner-fibrant simplicial categories exercises
`coherentNerveCounitHomLift_comp`, `coherentNerveCounitHomSection_naturality`, and
`coherentNerveCounitHom_splitEpi_inKanHo`. -/
example :
    let C := walkingSimplicialArrow.obj (Λ[2, 1] : SSet.{0})
    let D := walkingSimplicialArrow.obj (∂Δ[2] : SSet.{0})
    let F : C ⟶ D := walkingSimplicialArrow.map hornToBoundary
    let x := (coherentNerveVertexEquiv C).symm .source
    let y := (coherentNerveVertexEquiv C).symm .target
    coherentNerveCounitHomLift x y ≫
        homMap (coherentRealizationAdjunction.counit.app C)
          (coherentNerveVertexEquiv_apply x).symm (coherentNerveVertexEquiv_apply y).symm =
        coherentRightMappingProjection.app _ ∧
      toKanHomotopyCategory.map
        (homMap F (coherentNerveVertexEquiv_naturality F x).symm
          (coherentNerveVertexEquiv_naturality F y).symm) ≫
        coherentNerveCounitHomSection
          ((simplicialNerveFunctor.map F).app (op ⦋0⦌) x)
          ((simplicialNerveFunctor.map F).app (op ⦋0⦌) y) =
      coherentNerveCounitHomSection x y ≫
        toKanHomotopyCategory.map
          (realizedHomMap coherentRealization coherentRealizationObjectsIso
            (simplicialNerveFunctor.map F) (x := x) (y := y) rfl rfl) ∧
      Nonempty (SplitEpi (toKanHomotopyCategory.map
        ((coherentRealizationAdjunction.counit.app C).map
          (vertex coherentRealization coherentRealizationObjectsIso x)
          (vertex coherentRealization coherentRealizationObjectsIso y)))) :=
  ⟨coherentNerveCounitHomLift_comp _ _,
   coherentNerveCounitHomSection_naturality (walkingSimplicialArrow.map hornToBoundary) _ _,
   ⟨coherentNerveCounitHom_splitEpi_inKanHo _ _⟩⟩

/-! ### Negative control: `Nonsingular` cannot be dropped from `nonsingular_homotopy_eq_of_vertex_eq` -/

private abbrev BZ2 : SSet.{0} := nerve (SingleObj (Multiplicative (ZMod 2)))

private def sqPot (p : Fin 2 × Fin 2) : ZMod 2 :=
  if p = (1, 1) then 1 else 0

private def sqFunctor : ULift.{0} (Fin 2 × Fin 2) ⥤ SingleObj (Multiplicative (ZMod 2)) where
  obj _ := SingleObj.star _
  map {a b} _ := Multiplicative.ofAdd (sqPot b.down - sqPot a.down)
  map_id a := by
    change Multiplicative.ofAdd (sqPot a.down - sqPot a.down) = 1
    simp
  map_comp {a b c} _ _ := by
    change Multiplicative.ofAdd (sqPot c.down - sqPot a.down) =
      Multiplicative.ofAdd (sqPot c.down - sqPot b.down) *
        Multiplicative.ofAdd (sqPot b.down - sqPot a.down)
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul]
    ring

private def singularHomotopy : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ BZ2 :=
  (SSet.prodStdSimplex.isoNerve 1 1).hom ≫ nerveMap sqFunctor

/-- Negative control: `BZ2` admits a simplicial homotopy `Δ[1] ⊗ Δ[1] ⟶ BZ2` whose endpoints
agree on all vertices yet differ on 1-simplices, proving `¬ BZ2.Nonsingular` and that the
`Nonsingular` hypothesis of `nonsingular_homotopy_eq_of_vertex_eq` cannot be omitted. -/
example :
    (∀ x : (Δ[1] : SSet.{0}) _⦋0⦌,
      (SSet.ι₀ ≫ singularHomotopy).app (op ⦋0⦌) x =
      (SSet.ι₁ ≫ singularHomotopy).app (op ⦋0⦌) x) ∧
    SSet.ι₀ ≫ singularHomotopy ≠ SSet.ι₁ ≫ singularHomotopy ∧
    ¬ BZ2.Nonsingular := by
  have hv : ∀ x : (Δ[1] : SSet.{0}) _⦋0⦌,
      (SSet.ι₀ ≫ singularHomotopy).app (op ⦋0⦌) x =
      (SSet.ι₁ ≫ singularHomotopy).app (op ⦋0⦌) x := fun _ ↦
    ComposableArrows.ext₀ rfl
  have hne : SSet.ι₀ ≫ singularHomotopy ≠ SSet.ι₁ ≫ singularHomotopy := by
    intro h
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hmap := congrArg (fun c : ComposableArrows (SingleObj (Multiplicative (ZMod 2))) 1 ↦
      c.map' 0 1) h1
    have h0 : (((SSet.ι₀ ≫ singularHomotopy).app (op ⦋1⦌))
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).map' 0 1 = (1 : Multiplicative (ZMod 2)) := rfl
    have h1' : (((SSet.ι₁ ≫ singularHomotopy).app (op ⦋1⦌))
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).map' 0 1 = Multiplicative.ofAdd (1 : ZMod 2) := rfl
    rw [h0, h1'] at hmap
    have hadd := congrArg Multiplicative.toAdd hmap
    change (0 : ZMod 2) = 1 at hadd
    exact absurd hadd (by decide)
  exact ⟨hv, hne, fun hns ↦ hne (@nonsingular_homotopy_eq_of_vertex_eq _ _ hns singularHomotopy hv)⟩

end

end CoherentNerveCounitNonKanExample
