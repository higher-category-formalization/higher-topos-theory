module

import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
A family of sections over the original left cone on the interval follows
the walking isomorphism in its parameter. Restricting it to the base
retains that edge, and the comparison square carries the resulting
simplex to the restriction over the lifted interval.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev K : SSet.{0} := Δ[1]
private abbrev C := simplicialLeftCone K
private abbrev i : K ⟶ C := simplicialLeftConeDiagram.app K
private abbrev W : SSet.{0} := coherentIso
private abbrev p : C ⊗ W ⟶ C := fst _ _
private abbrev r := sectionSpaceRestriction i p (𝟙 C)
private abbrev edge : K ⟶ W := SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem p_left : leftFibrations p := by
  have h : (monomorphisms SSet.{0}).rlp p :=
    (monomorphisms SSet.{0}).rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct C W) terminalIsTerminal).flip
      coherentIso.rlp_terminal_from
  rintro _ _ _ @⟨n, j, hj⟩
  exact h _ (by infer_instance)

private def movingSection : K ⟶ sectionSpace p (𝟙 C) :=
  (sectionSpaceHomEquiv p (𝟙 C) K).symm
    ⟨lift (fst C K) (snd C K ≫ edge), by simp⟩

private theorem restrictedFamily :
    (sectionSpaceHomEquiv p (i ≫ 𝟙 C) K (movingSection ≫ r)).val =
      lift (fst K K ≫ i) (snd K K ≫ edge) := by
  rw [sectionSpaceHomEquiv_comp_restriction]
  unfold movingSection
  rw [Equiv.apply_symm_apply, CartesianMonoidalCategory.comp_lift]
  simp

private abbrev atBaseVertex : K ⟶ K ⊗ K :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ (stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ K)) (𝟙 K)

-- Evaluating the restricted family at a fixed base vertex recovers the
-- entire parameter edge, including its two distinct vertices.
example :
    atBaseVertex ≫ (sectionSpaceHomEquiv p (i ≫ 𝟙 C) K (movingSection ≫ r)).val ≫ snd C W = edge ∧
      W.δ 1 coherentIso.hom.edge ≠ W.δ 0 coherentIso.hom.edge := by
  constructor
  · rw [restrictedFamily]
    simp [atBaseVertex]
  · rw [coherentIso.hom.src_eq, coherentIso.hom.tgt_eq]
    exact coherentIso_x₀_ne_x₁

private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev r' := sectionSpaceRestriction (simplicialLeftConeDiagram.app (U.obj K))
  (uliftLeftConeProjection.{0, 1} p) (𝟙 _)

-- On the moving family, lift after restricting agrees with restricting
-- after the cone comparison.
example : leftFibrations (uliftLeftConeProjection.{0, 1} p) ∧
    U.map (movingSection ≫ r) ≫ (uliftLeftConeBaseSectionsIso.{0, 1} p).hom =
      U.map movingSection ≫ (uliftLeftConeSectionsIso.{0, 1} p).hom ≫ r' := by
  refine ⟨leftFibrations_uliftLeftConeProjection p p_left, ?_⟩
  rw [Functor.map_comp, Category.assoc, uliftLeftConeSectionsIso_restriction]
