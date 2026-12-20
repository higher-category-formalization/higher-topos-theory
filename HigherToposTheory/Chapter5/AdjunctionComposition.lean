module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.MappingSimplexAssociatedFunctors
import HigherToposTheory.Chapter3.PrescribedMappingSimplexComparison
import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.CocartesianCylinderComposition

/-!
# Composition of quasicategory adjunctions

HTT Proposition 5.2.2.6 (April 2017, printed p. 342,
[PDF p. 360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360)).
Choose a Cartesian mapping-simplex quasi-equivalence of the original pair
of right functors. On the two consecutive edges, the left adjoints give
associated left cylinders. Corollary 5.2.2.4 allows these components to be
viewed as coCartesian in the total space, so they compose over the base
triangle. The long-edge correspondence carries the two composites; transfer
its left cylinder into the strict Cartesian correspondence of the composite
right functor, which furnishes the bicartesian adjunction.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory.IntervalCorrespondence
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

-- A common Cartesian correspondence transfers the left-associated condition
-- between two models of the same right-associated functor.
private theorem isAssociatedLeft_iff_of_commonRight {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (M N : IntervalCorrespondence C D)
    (f : C ⟶ D) (g : D ⟶ C) (hM : IsCartesianFibration M.projection)
    (hN : IsCartesianFibration N.projection) (hgM : M.IsAssociatedRight g)
    (hgN : N.IsAssociatedRight g) : M.IsAssociatedLeft f ↔ N.IsAssociatedLeft f := by
  obtain ⟨W, rM, rN, hW, _, hEqM, hEqN, hOverM, hOverN, hM0, hN0, hM1, hN1⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence M N g hM hN hgM hgN
  exact (isAssociatedLeft_iff_of_equivalence W M rM f hOverM hM0 hM1 hEqM hW hM).symm.trans
    (isAssociatedLeft_iff_of_equivalence W N rN f hOverN hN0 hN1 hEqN hW hN)

/-- A left adjoint to a diagram transition is associated to the actual edge
correspondence of a prescribed Cartesian mapping-simplex comparison. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedLeft_of_adjunction
    {n : ℕ} {D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : cartesianMappingSimplex D ⟶ X} (h : IsCartesianMappingSimplexQuasiEquivalence D p q)
    (e : ⦋1⦌ ⟶ ⦋n⦌)
    (f : D.obj (op (e.toOrderHom 0)) ⟶ D.obj (op (e.toOrderHom 1)))
    (hf : IsQuasicategoryLeftAdjoint f
      (D.map (homOfLE (e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).op)) :
    (h.edgeCorrespondence e).IsAssociatedLeft f := by
  let M := h.edgeCorrespondence e
  let g := D.map (homOfLE (e.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))).op
  have hM : IsCartesianFibration M.projection := (isCartesianFibration_iff_shared _).2
    (h.restriction e).cartesian
  have hg : M.IsAssociatedRight g := h.edgeCorrespondence_isAssociatedRight e
  obtain ⟨A, hAf, hAg⟩ := hf
  let : (D.obj (op (e.toOrderHom 0))).Quasicategory := A.sourceQuasicategory
  let : (D.obj (op (e.toOrderHom 1))).Quasicategory := A.targetQuasicategory
  exact (isAssociatedLeft_iff_of_commonRight A.toIntervalCorrespondence M f g A.cartesian hM hAg hg).1 hAf

set_option backward.isDefEq.respectTransparency false in
/-- Associated left cylinders of an actual edge pullback are exactly the
coCartesian cylinders in the original total space with the specified vertex maps. -/
theorem IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedLeft_iff {n : ℕ}
    {A : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : cartesianMappingSimplex A ⟶ X} (h : IsCartesianMappingSimplexQuasiEquivalence A p q)
    (e : ⦋1⦌ ⟶ ⦋n⦌) (f : A.obj (op (e.toOrderHom 0)) ⟶ A.obj (op (e.toOrderHom 1))) :
    (h.edgeCorrespondence e).IsAssociatedLeft f ↔
      ∃ F : A.obj (op (e.toOrderHom 0)) ⊗ Δ[1] ⟶ X,
        F ≫ p = snd _ _ ≫ stdSimplex.map e ∧
        intervalFace _ 0 ≫ F = cartesianMappingSimplexFiberComparison A p q h.overBase (e.toOrderHom 0) ≫ pullback.fst _ _ ∧
        intervalFace _ 1 ≫ F = f ≫ cartesianMappingSimplexFiberComparison A p q h.overBase (e.toOrderHom 1) ≫ pullback.fst _ _ ∧
        ∀ x, HigherToposTheory.IsCocartesianEdge p (intervalEdge x ≫ F) := by
  let M := h.edgeCorrespondence e
  let b := stdSimplex.map e
  let pb := IsPullback.of_hasPullback p b
  have hp := (isCartesianFibration_iff_shared _).2 h.cartesian
  have hSource : M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    change (M.source ≫ pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ M.projection = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  have hTarget : M.targetInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    change (M.target ≫ pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ M.projection = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.hom ≫ pullback.fst p b, ?_, ?_, ?_, fun x ↦ ?_⟩
    · have hOver : G.hom ≫ pullback.snd p b = snd _ _ := G.over
      rw [Category.assoc, pullback.condition, ← Category.assoc, hOver]
    · rw [← Category.assoc, G.atSource, h.edgeCorrespondence_sourceInclusion_fst]
    · rw [← Category.assoc, G.atTarget, Category.assoc, h.edgeCorrespondence_targetInclusion_fst]
    · rw [← Category.assoc]
      exact (hp.isCocartesianEdge_iff_isLocallyCocartesianEdge _).2
        ((isLocallyCocartesianEdge_iff_of_isPullback pb _).1 (hG x).isLocallyCocartesianEdge)
  · rintro ⟨F, hFp, hF0, hF1, hF⟩
    let G := pullback.lift F (snd _ _) hFp
    refine ⟨⟨G, pullback.lift_snd _ _ _, ?_, ?_⟩, fun x ↦ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hF0, h.edgeCorrespondence_sourceInclusion_fst]
      · change (intervalFace _ 0 ≫ G) ≫ pullback.snd p b = M.sourceInclusion ≫ M.projection
        rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd, hSource]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hF1, Category.assoc, h.edgeCorrespondence_targetInclusion_fst]
      · change (intervalFace _ 1 ≫ G) ≫ pullback.snd p b = (f ≫ M.targetInclusion) ≫ M.projection
        rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd, Category.assoc, hTarget, SSet.comp_const]
    · apply HigherToposTheory.isCocartesianEdge_of_isPullback pb
      rw [Category.assoc, pullback.lift_fst]
      exact hF x

private abbrev edge01 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 2
private abbrev edge12 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 0
private abbrev edge02 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 1
private abbrev g01 (A : (Fin 3)ᵒᵖ ⥤ SSet.{u}) : A.obj (op 1) ⟶ A.obj (op 0) :=
  A.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)).op
private abbrev g12 (A : (Fin 3)ᵒᵖ ⥤ SSet.{u}) : A.obj (op 2) ⟶ A.obj (op 1) :=
  A.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)).op
private abbrev g02 (A : (Fin 3)ᵒᵖ ⥤ SSet.{u}) : A.obj (op 2) ⟶ A.obj (op 0) :=
  A.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)).op

set_option backward.isDefEq.respectTransparency false in
private theorem compose_adjoints_of_prescribed_triangle (A : (Fin 3)ᵒᵖ ⥤ SSet.{u})
    (hA : ∀ i, (A.obj i).Quasicategory)
    (f : A.obj (op 0) ⟶ A.obj (op 1)) (f' : A.obj (op 1) ⟶ A.obj (op 2))
    (hf : IsQuasicategoryLeftAdjoint f (g01 A)) (hf' : IsQuasicategoryLeftAdjoint f' (g12 A)) :
    IsQuasicategoryLeftAdjoint (f ≫ f') (g12 A ≫ g01 A) := by
  obtain ⟨X, p, q, h⟩ := exists_cartesianMappingSimplexQuasiEquivalence_of_prescribedDiagram A hA
  have hpCart := (isCartesianFibration_iff_shared _).2 h.cartesian
  let : SSet.InnerFibration p := hpCart.innerFibration
  let a := fun i ↦ cartesianMappingSimplexFiberComparison A p q h.overBase i ≫ pullback.fst _ _
  have hL01 := h.edgeCorrespondence_isAssociatedLeft_of_adjunction edge01 f hf
  have hL12 := h.edgeCorrespondence_isAssociatedLeft_of_adjunction edge12 f' hf'
  obtain ⟨F, hFp, hF0, hF1, hF⟩ := (h.edgeCorrespondence_isAssociatedLeft_iff edge01 f).1 hL01
  obtain ⟨G, hGp, hG0, hG1, hG⟩ := (h.edgeCorrespondence_isAssociatedLeft_iff edge12 f').1 hL12
  have hL02 : (h.edgeCorrespondence edge02).IsAssociatedLeft (f ≫ f') := by
    apply (h.edgeCorrespondence_isAssociatedLeft_iff edge02 (f ≫ f')).2
    obtain ⟨H, hHp, hH0, hH1, hH⟩ :=
      exists_cocartesianCylinder_of_composable p (𝟙 (Δ[2] : SSet.{u})) (a 0) (a 1) (a 2) f f' F G
        (by rw [Category.comp_id]; exact hFp) (by rw [Category.comp_id]; exact hGp)
        hF0 hF1 hG0 hG1 hF hG
    refine ⟨H, ?_, hH0, hH1, hH⟩
    rw [hHp, Category.comp_id]
    rfl
  have hR02 : (h.edgeCorrespondence edge02).IsAssociatedRight (g02 A) :=
    h.edgeCorrespondence_isAssociatedRight edge02
  have hComp : g12 A ≫ g01 A = g02 A := by
    change A.map _ ≫ A.map _ = A.map _
    rw [← A.map_comp]
    exact congrArg A.map (Subsingleton.elim _ _)
  rw [hComp]
  let M := h.edgeCorrespondence edge02
  let : (A.obj (op 0)).Quasicategory := hA _
  let : (A.obj (op 2)).Quasicategory := hA _
  have hM : IsCartesianFibration M.projection := (isCartesianFibration_iff_shared _).2
    (h.restriction edge02).cartesian
  let N := CartesianIntervalCorrespondence.correspondence (g02 A)
  have hN := CartesianIntervalCorrespondence.isCartesianFibration_correspondence (g02 A)
  apply (isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence (f ≫ f') (g02 A)).2
  exact (isAssociatedLeft_iff_of_commonRight M N (f ≫ f') (g02 A) hM hN hR02
    (CartesianIntervalCorrespondence.isAssociatedRight (g02 A))).1 hL02

/-- HTT Proposition 5.2.2.6, composition of adjunctions between quasicategories. -/
theorem isQuasicategoryLeftAdjoint_comp {C D E : SSet.{u}}
    (f : C ⟶ D) (f' : D ⟶ E) (g : D ⟶ C) (g' : E ⟶ D)
    (hf : IsQuasicategoryLeftAdjoint f g) (hf' : IsQuasicategoryLeftAdjoint f' g') :
    IsQuasicategoryLeftAdjoint (f ≫ f') (g' ≫ g) := by
  let A : (Fin 3)ᵒᵖ ⥤ SSet.{u} := reverseFromOpposite 2 ⋙ ComposableArrows.mk₂ g' g
  have hC : C.Quasicategory := by obtain ⟨M, _, _⟩ := hf; exact M.sourceQuasicategory
  have hD : D.Quasicategory := by obtain ⟨M, _, _⟩ := hf; exact M.targetQuasicategory
  have hE : E.Quasicategory := by obtain ⟨M, _, _⟩ := hf'; exact M.targetQuasicategory
  have hA (i : (Fin 3)ᵒᵖ) : (A.obj i).Quasicategory := by
    obtain ⟨i⟩ := i
    fin_cases i
    · exact hC
    · exact hD
    · exact hE
  exact compose_adjoints_of_prescribed_triangle A hA f f' hf hf'

end

end HigherToposTheory
