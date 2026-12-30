module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.UniversalColimitsCollapseObstruction

/-!
# Examples: Complete-lattice collapse obstruction for legacy `hasUniversalColimits_tfae`

This file exercises the public API of
`HigherToposTheory.Chapter6.UniversalColimitsCollapseObstruction` from a normal downstream `module`
with narrow imports (never importing `HigherToposTheory`) at symbolic universe `u`:

1. **Positive non-trivial complete-lattice witness (`nerve (ULift.{u} Bool)`)**:
   A non-trivial (`⊥ ≠ ⊤`) complete lattice nerve satisfies both legacy hypotheses `(hp, hColim)`
   and directly instantiates `hasUniversalColimits_tfae`,
   `hasUniversalColimits_iff_cartesianTransformation`, and both directions of
   `hasUniversalColimits_tfae_hypotheses_iff_exists_completeLattice_equivalence`.
2. **Negative witness separating thin homotopy categories from `(-1)`-truncated mapping spaces
   (`kZMod2Two`)**:
   `K(ℤ/2, 2)` has a thin homotopy category (`subsingleton_homotopyCategory_hom_kZMod2Two`), yet its
   endomorphism right mapping space has nontrivial `π₁`
   (`not_subsingleton_piOne_rightMappingSpace_kZMod2Two`), is not `(-1)`-truncated
   (`not_isHomotopyTruncated_neg_one_rightMappingSpace_kZMod2Two`), and fails both
   `SimplexIndex`-indexed coproducts (`not_exists_coproducts_kZMod2Two`) and same-universe
   colimits (`not_exists_isInfinityColimit_forall_kZMod2Two`).
3. **Negative witness for `spaces.{u}` vs positive witness for bounded
   `hasSmallUniversalColimits_tfae.{u + 1, u}`**:
   `spaces.{u}` has two distinct morphisms `* → Bool` in its homotopy category, so by
   `subsingleton_homotopyCategory_hom_of_coproducts` it fails the legacy same-universe colimit
   hypothesis (`not_exists_isInfinityColimit_forall_spaces`); by contrast, it satisfies every
   hypothesis of the corrected small-universe theorem `hasSmallUniversalColimits_tfae.{u + 1, u}`
   (`spaces_arrowTarget_isCartesianFibration`, `exists_isInfinityColimit_spaces`) and its universal
   colimits (`spaces_hasSmallUniversalColimits_original`) yield the Cartesian-transformation
   criterion `(5)`.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory
open HigherToposTheory.UniversalColimitsCollapseObstruction
open scoped Simplicial

universe u

namespace Examples.UniversalColimitsCollapseObstruction

noncomputable section

/-! ## 1. Positive non-trivial complete-lattice witness: `nerve (ULift.{u} Bool)` -/

/-- `ULift.{u} Bool` is a non-trivial complete lattice (`⊥ ≠ ⊤`) in every universe `u`. -/
example : (⊥ : ULift.{u} Bool) ≠ (⊤ : ULift.{u} Bool) := by
  intro h
  have := congrArg ULift.down h
  exact Bool.false_ne_true this

/-- `nerve (ULift.{u} Bool)` satisfies both hypotheses of the legacy `hasUniversalColimits_tfae`
and `hasUniversalColimits_iff_cartesianTransformation`, instantiating them directly at symbolic
universe `u`. -/
example :
    HasUniversalColimits (nerve (ULift.{u} Bool)) ↔
      ∀ (K : SSet.{u})
        (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj (nerve (ULift.{u} Bool))),
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint (nerve (ULift.{u} Bool)) 1) →
        IsColimitDiagram (α ≫ arrowEndpoint (nerve (ULift.{u} Bool)) 0) :=
  hasUniversalColimits_iff_cartesianTransformation
    (isCartesianFibration_arrowTarget_nerve_completeLattice (ULift.{u} Bool))
    (exists_isInfinityColimit_nerve_completeLattice (P := ULift.{u} Bool))

/-- Both directions of `hasUniversalColimits_tfae_hypotheses_iff_exists_completeLattice_equivalence`
and `exists_isInfinityColimit_forall_iff_exists_completeLattice_equivalence` at symbolic universe
`u`. -/
example :
    IsCartesianFibration (arrowEndpoint (nerve (ULift.{u} Bool)) 1) ∧
      ∀ (K : SSet.{u}) (d : K ⟶ nerve (ULift.{u} Bool)), ∃ c, IsInfinityColimit d c :=
  (hasUniversalColimits_tfae_hypotheses_iff_exists_completeLattice_equivalence
      (nerve (ULift.{u} Bool))).2
    ⟨ULift.{u} Bool, inferInstance, 𝟙 (nerve (ULift.{u} Bool)),
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (SSet.categoricalEquivalences.id_mem _)⟩

/-- Downstream visibility check on `CollapsePoset`, `toCollapsePosetNerve`, and
`completeLatticeCollapsePoset` at symbolic universe `u`. -/
example (X : SSet.{u}) [X.Quasicategory]
    (hColim : ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c) :
    SimplicialMap.IsCategoricalEquivalence (toCollapsePosetNerve X) ∧
      ∃ (P : Type u) (_ : CompleteLattice P) (F : X ⟶ nerve P),
        SimplicialMap.IsCategoricalEquivalence F := by
  have hCop : ∀ (A : Type u) (f : A → X _⦋0⦌), ∃ c, IsCoproduct f c :=
    fun A f ↦ hColim (nerve (Discrete A)) (discreteDiagram f)
  have hTr : ∀ x y : X _⦋0⦌, IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y) :=
    fun x y ↦ isHomotopyTruncated_neg_one_rightMappingSpace_of_coproducts
      (hCop (SimplexIndex X) (fun _ ↦ x))
  exact ⟨isCategoricalEquivalence_toCollapsePosetNerve_of_isHomotopyTruncated_neg_one hTr,
    (exists_isInfinityColimit_forall_iff_exists_completeLattice_equivalence X).1 hColim⟩

/-! ## 2. Negative witness: `K(ℤ/2, 2)` (thin homotopy category, non-`(-1)`-truncated Hom) -/

example :
    (∀ a b : kZMod2Two.HomotopyCategory, Subsingleton (a ⟶ b)) ∧
    ¬ Subsingleton (SimplicialHomotopyGroup
      (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase) 1 kZMod2TwoMapBase) ∧
    ¬ IsHomotopyTruncated (-1)
      (HigherToposTheory.rightMappingSpace kZMod2TwoBase kZMod2TwoBase) ∧
    ¬ (∃ c, IsCoproduct (fun _ : SimplexIndex kZMod2Two ↦ kZMod2TwoBase) c) ∧
    ¬ (∀ (K : SSet.{0}) (d : K ⟶ kZMod2Two), ∃ c, IsInfinityColimit d c) :=
  ⟨subsingleton_homotopyCategory_hom_kZMod2Two,
    not_subsingleton_piOne_rightMappingSpace_kZMod2Two,
    not_isHomotopyTruncated_neg_one_rightMappingSpace_kZMod2Two,
    not_exists_coproducts_kZMod2Two,
    not_exists_isInfinityColimit_forall_kZMod2Two⟩

/-! ## 3. Contrast: `spaces.{u}` fails legacy same-universe `hColim` but satisfies bounded
`hasSmallUniversalColimits_tfae.{u + 1, u}` -/

/-- Evaluation of a `0`-simplex of `Hom_{KanCat}(*, Bool)` at the unique point. -/
private def evalSpacesBool (v : ((ihom (discreteKan PUnit.{u + 1}).obj).obj
    (discreteKan (ULift.{u} Bool)).obj) _⦋0⦌) : Bool :=
  (((MonoidalClosed.uncurry (A := (discreteKan PUnit.{u + 1}).obj) (SSet.yonedaEquiv.symm v)).app
    (op ⦋0⦌) (PUnit.unit, stdSimplex.obj₀Equiv.symm 0)) : ULift.{u} Bool).down

private theorem evalSpacesBool_eq_of_edge
    {v w : ((ihom (discreteKan PUnit.{u + 1}).obj).obj (discreteKan (ULift.{u} Bool)).obj) _⦋0⦌}
    (e : Edge v w) : evalSpacesBool v = evalSpacesBool w := by
  let eMap : (Δ[1] : SSet.{u}) ⟶
      ((ihom (discreteKan PUnit.{u + 1}).obj).obj (discreteKan (ULift.{u} Bool)).obj) :=
    SSet.yonedaEquiv.symm e.edge
  let H : (discreteKan PUnit.{u + 1}).obj ⊗ (Δ[1] : SSet.{u}) ⟶
      (discreteKan (ULift.{u} Bool)).obj :=
    MonoidalClosed.uncurry (A := (discreteKan PUnit.{u + 1}).obj) eMap
  have hface (i : Fin 2) :
      MonoidalClosed.uncurry (A := (discreteKan PUnit.{u + 1}).obj)
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ i ≫ eMap))) =
      ((discreteKan PUnit.{u + 1}).obj ◁ stdSimplex.δ i) ≫ H := by
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_natural_left]
  have hnat (i : Fin 2) :
      (((discreteKan PUnit.{u + 1}).obj ◁ stdSimplex.δ i) ≫ H).app (op ⦋0⦌)
        (PUnit.unit, stdSimplex.obj₀Equiv.symm 0) =
      H.app (op ⦋1⦌) (PUnit.unit, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    have hcomp :
        H.app (op ⦋0⦌)
          (((discreteKan PUnit.{u + 1}).obj ⊗ (Δ[1] : SSet.{u})).map (SimplexCategory.δ i).op
            (PUnit.unit, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
        ((discreteKan (ULift.{u} Bool)).obj.map (SimplexCategory.δ i).op)
          (H.app (op ⦋1⦌) (PUnit.unit, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :=
      congrArg (fun m ↦ m (PUnit.unit, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
        (H.naturality (SimplexCategory.δ i).op)
    change H.app (op ⦋0⦌) (PUnit.unit, (stdSimplex.δ i).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = _
    refine Eq.trans ?_ hcomp
    change H.app (op ⦋0⦌) (PUnit.unit, (stdSimplex.δ i).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) =
      H.app (op ⦋0⦌) (PUnit.unit,
        (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    congr 2
    apply stdSimplex.objEquiv.injective
    ext k
    fin_cases k
    rfl
  have h1 : evalSpacesBool v =
      (H.app (op ⦋1⦌) (PUnit.unit, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down := by
    have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eMap) = v := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e.src_eq
    unfold evalSpacesBool
    rw [← hv, hface 1]
    exact congrArg ULift.down (hnat 1)
  have h0 : evalSpacesBool w =
      (H.app (op ⦋1⦌) (PUnit.unit, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down := by
    have hw : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eMap) = w := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact e.tgt_eq
    unfold evalSpacesBool
    rw [← hw, hface 0]
    exact congrArg ULift.down (hnat 0)
  exact h1.trans h0.symm

/-- `spaces.{u}` does not have a thin homotopy category: the two inclusions `true, false : * → Bool`
are distinct morphisms in `spaces.{u}.HomotopyCategory`. -/
theorem not_subsingleton_homotopyCategory_hom_spaces :
    ¬ Subsingleton (HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit.{u + 1})) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan (ULift.{u} Bool)))) := by
  intro hSub
  let fOf (b : Bool) : discreteKan PUnit.{u + 1} ⟶ discreteKan (ULift.{u} Bool) :=
    discreteKanFunctor.map (TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ ULift.up b))
  have heq : HomotopyCategory.homMk (simplicialNerveEdge (fOf true)) =
      HomotopyCategory.homMk (simplicialNerveEdge (fOf false)) := hSub.elim _ _
  have hcomp := (homMk_simplicialNerveEdge_eq_iff (fOf true) (fOf false)).1 heq
  have hlift := congrArg (π₀.lift evalSpacesBool fun _ _ e ↦ evalSpacesBool_eq_of_edge e) hcomp
  have heval (b : Bool) :
      evalSpacesBool ((eHomEquiv SSet.{u} (fOf b)).app (op ⦋0⦌) PUnit.unit) = b := by
    let f : (𝟙_ SSet.{u}) ⟶
        ((ihom (discreteKan PUnit.{u + 1}).obj).obj (discreteKan (ULift.{u} Bool)).obj) :=
      eHomEquiv SSet.{u} (fOf b)
    let v : ((ihom (discreteKan PUnit.{u + 1}).obj).obj
        (discreteKan (ULift.{u} Bool)).obj) _⦋0⦌ :=
      f.app (op ⦋0⦌) PUnit.unit
    have hmap : SSet.yonedaEquiv.symm v =
        CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u}) ≫ f := by
      apply SSet.yonedaEquiv.injective
      rfl
    have hcurry : MonoidalClosed.uncurry (A := (discreteKan PUnit.{u + 1}).obj) f =
        (ρ_ (discreteKan PUnit.{u + 1}).obj).hom ≫ (fOf b).hom :=
      rfl
    change (((MonoidalClosed.uncurry (A := (discreteKan PUnit.{u + 1}).obj)
      (SSet.yonedaEquiv.symm v)).app (op ⦋0⦌)
        (PUnit.unit, stdSimplex.obj₀Equiv.symm 0)) : ULift.{u} Bool).down = b
    rw [hmap, MonoidalClosed.uncurry_natural_left, hcurry]
    rfl
  exact Bool.noConfusion ((heval true).symm.trans (hlift.trans (heval false)))

/-- Consequently, `spaces.{u}` cannot admit `SimplexIndex`-indexed coproducts or same-universe
colimits, so the legacy `hasUniversalColimits_tfae` does not apply to `spaces.{u}`. -/
theorem not_exists_isInfinityColimit_forall_spaces :
    ¬ ∀ (K : SSet.{u + 1}) (d : K ⟶ spaces.{u}), ∃ c, IsInfinityColimit d c := fun hColim ↦
  not_subsingleton_homotopyCategory_hom_spaces.{u}
    (subsingleton_homotopyCategory_hom_of_coproducts
      (hColim (nerve (Discrete (SimplexIndex spaces.{u})))
        (discreteDiagram (fun _ : SimplexIndex spaces.{u} ↦
          spaces.ofKan (discreteKan PUnit.{u + 1})))))

/-- By contrast, `spaces.{u}` satisfies every hypothesis of the corrected bounded theorem
`hasSmallUniversalColimits_tfae.{u + 1, u}` (`HigherToposTheory/Chapter6/SmallUniversalColimits.lean`),
which yields the Cartesian-transformation criterion `(5)` for all `u`-small diagrams from
`spaces_hasSmallUniversalColimits_original`. -/
example :
    ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj spaces.{u}),
      IsCartesianTransformation α →
      IsColimitDiagram (α ≫ arrowEndpoint spaces.{u} 1) →
      IsColimitDiagram (α ≫ arrowEndpoint spaces.{u} 0) :=
  ((hasSmallUniversalColimits_tfae.{u + 1, u}
      spaces_arrowTarget_isCartesianFibration
      (fun _ _ d ↦ exists_isInfinityColimit_spaces d)).out 1 5).1
    spaces_hasSmallUniversalColimits_original

end

end Examples.UniversalColimitsCollapseObstruction
