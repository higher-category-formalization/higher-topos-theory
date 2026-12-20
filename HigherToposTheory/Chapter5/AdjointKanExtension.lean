module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import HigherToposTheory.Chapter5.MixedSliceCartesian
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Left Kan extension along a left adjoint

[HTT Lemma 5.2.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=381)
(April 2017, printed pp. 363–364). In the Cartesian correspondence of the right adjoint,
the chosen Cartesian edge gives a final vertex of the actual comma simplicial set. The
source retraction sends that edge to an identity. Its composite with the original diagram
therefore gives a pointwise left Kan extension, with comparison given by the original unit.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C D X : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

namespace AdjunctionUnitTransformation

/-- The extension with target `T ∘ g` and prism given by postcomposing the actual unit with `T`. -/
def leftExtension (η : AdjunctionUnitTransformation f g) (T : C ⟶ X) : LeftExtension f T :=
  LeftExtension.ofCylinder
    (pushout.desc (η.h ≫ T) (g ≫ T) (by rw [← Category.assoc, η.h₁, Category.assoc]))
    (by
      rw [LeftExtensionCylinder.sourceIn, Category.assoc, pushout.inl_desc, ← Category.assoc,
        η.h₀, Category.id_comp])

@[simp]
theorem leftExtension_target (η : AdjunctionUnitTransformation f g) (T : C ⟶ X) :
    (η.leftExtension T).target = g ≫ T := by
  rw [leftExtension, LeftExtension.ofCylinder_target, pushout.inr_desc]

theorem leftExtension_edge (η : AdjunctionUnitTransformation f g) (T : C ⟶ X) :
    (η.leftExtension T).edge.edge = SSet.yonedaEquiv (curry (η.h ≫ T)) := by
  rw [leftExtension, LeftExtension.ofCylinder_edge, pushout.inl_desc]

@[reassoc (attr := simp)]
theorem prismIn_leftExtension_toCylinder (η : AdjunctionUnitTransformation f g) (T : C ⟶ X) :
    LeftExtensionCylinder.prismIn f ≫ (η.leftExtension T).toCylinder = η.h ≫ T := by
  rw [LeftExtension.prismIn_toCylinder, leftExtension_edge, Equiv.symm_apply_apply, uncurry_curry]

end AdjunctionUnitTransformation

open CartesianIntervalCorrespondence

private abbrev triangleProjection (C : SSet.{u}) :
    C ⊗ (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  snd C Δ[2] ≫ stdSimplex.σ (0 : Fin 2)

private theorem colored_triangleProjection_snd (C : SSet.{u}) :
    (colored (Over.mk (triangleProjection C))).ι ≫ snd C Δ[2] ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  rintro ⟨x, hx⟩
  change ((stdSimplex.σ (0 : Fin 2)).app _ ((snd C Δ[2]).app _ x)) ∈ final.obj (op ⦋0⦌) at hx
  rw [stdSimplex.mem_face_iff] at hx
  have h := Finset.mem_singleton.mp (hx 0)
  let k : Fin 3 := ((snd C Δ[2]).app (op ⦋0⦌) x) 0
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom k = 1 at h
  apply stdSimplex.ext
  intro j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom k = 1
  exact (show ∀ l : Fin 3, (SimplexCategory.σ (0 : Fin 2)).toOrderHom l = 1 →
    (SimplexCategory.σ (1 : Fin 2)).toOrderHom l = 1 by decide) k h

private theorem triangle_face (i : Fin 3) (j : Fin 2) :
    IntervalCorrespondence.intervalFace C j ≫ C ◁ stdSimplex.δ i =
      lift (𝟙 C) (SSet.const ((stdSimplex.δ i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_unitCylinder (η : AdjunctionUnitTransformation f g) :
    let M := correspondence g
    ∃ (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
      (A : C ⊗ (Δ[2] : SSet.{u}) ⟶ M.total),
      C ◁ stdSimplex.δ (2 : Fin 3) ≫ A = η.h ≫ M.sourceInclusion ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ A = f ▷ (Δ[1] : SSet.{u}) ≫ (associatedRightCylinder g).hom ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ A = F.hom ∧ F.hom ≫ sourceCoordinate g = η.h := by
  let M := correspondence g
  let B := Over.mk (triangleProjection C)
  -- The base colors are 0, 0, 1. The source coordinate repeats the unit's target,
  -- and the final-color subcomplex is labelled by the given left functor.
  let q := C ◁ stdSimplex.σ (1 : Fin 2)
  let p : Probe g B :=
    ⟨q ≫ η.h, (colored B).ι ≫ fst C Δ[2] ≫ f, by
      have h : (colored B).ι ≫ q = ((colored B).ι ≫ fst C Δ[2]) ≫
          IntervalCorrespondence.intervalFace C 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [q, IntervalCorrespondence.intervalFace]
        · simpa only [q, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            IntervalCorrespondence.intervalFace, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
            using colored_triangleProjection_snd C
      rw [← Category.assoc, h, Category.assoc, show IntervalCorrespondence.intervalFace C 1 ≫ η.h =
        f ≫ g from η.h₁]
      simp only [Category.assoc]⟩
  let a := (probeEquiv g B).symm p
  have ha : probeEquiv g B a = p := Equiv.apply_symm_apply _ _
  let A : C ⊗ (Δ[2] : SSet.{u}) ⟶ M.total := a.left
  have hA : A ≫ M.projection = triangleProjection C := Over.w a
  have hr : A ≫ sourceCoordinate g = q ≫ η.h :=
    (probeEquiv_base_eq_comp_sourceCoordinate g a).symm.trans (congrArg Probe.base ha)
  have faceOver (i : Fin 2) : (C ◁ stdSimplex.δ i.castSucc) ≫ triangleProjection C = snd C Δ[1] := by
    fin_cases i <;> simp [triangleProjection, stdSimplex_δ_zero_comp_σ_zero, stdSimplex_δ_one_comp_σ_zero]
  have h₂ : C ◁ stdSimplex.δ (2 : Fin 3) ≫ A = η.h ≫ M.sourceInclusion := by
    let c : C ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let j : Over.mk c ⟶ B := Over.homMk (C ◁ stdSimplex.δ (2 : Fin 3)) (by
      simp [B, c, triangleProjection, stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const, SSet.comp_const])
    let b : Over.mk c ⟶ totalOver g := Over.homMk (η.h ≫ M.sourceInclusion) (by
      change η.h ≫ M.sourceInclusion ≫ M.projection = c
      rw [show M.sourceInclusion ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
        by rw [IntervalCorrespondence.sourceInclusion, Category.assoc, pullback.condition,
          SSet.comp_const, SSet.comp_const]]
      exact SSet.comp_const _ _)
    apply congrArg Over.Hom.left
      (show j ≫ a = b from ?_)
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, ha, probeEquiv_base_eq_comp_sourceCoordinate]
      change C ◁ stdSimplex.δ (2 : Fin 3) ≫ q ≫ η.h = (η.h ≫ M.sourceInclusion) ≫ sourceCoordinate g
      rw [Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
      dsimp only [q]
      rw [← whiskerLeft_comp_assoc, CosimplicialObject.δ_comp_σ_succ' stdSimplex
        (by rfl : (2 : Fin 3) = (1 : Fin 2).succ), whiskerLeft_id, Category.id_comp]
    · exact ((colored_zero _).symm ▸ SSet.Subcomplex.isInitialBot).hom_ext _ _
  have h₀ : C ◁ stdSimplex.δ (0 : Fin 3) ≫ A =
      f ▷ (Δ[1] : SSet.{u}) ≫ (associatedRightCylinder g).hom := by
    let j : prism C ⟶ B := Over.homMk (C ◁ stdSimplex.δ (0 : Fin 3)) (faceOver 0)
    let b : prism C ⟶ prism D := Over.homMk (f ▷ (Δ[1] : SSet.{u}))
      (CartesianMonoidalCategory.whiskerRight_snd _ _)
    rw [associatedRightCylinder_hom]
    have hcomp : j ≫ a = b ≫ cylinderOver g := by
      apply probeEquiv_ext g
      · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, ha, cylinderOver_base]
        have h : (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ q =
            fst C Δ[1] ≫ IntervalCorrespondence.intervalFace C 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [q, IntervalCorrespondence.intervalFace]
          · have hc : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
                (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
              apply SSet.yonedaEquiv.injective
              apply stdSimplex.ext
              intro k
              fin_cases k <;> rfl
            dsimp only [q]
            rw [← whiskerLeft_comp, CartesianMonoidalCategory.whiskerLeft_snd, hc,
              IntervalCorrespondence.intervalFace, Category.assoc, CartesianMonoidalCategory.lift_snd,
              SSet.comp_const, SSet.comp_const]
        change C ◁ stdSimplex.δ (0 : Fin 3) ≫ q ≫ η.h =
            f ▷ (Δ[1] : SSet.{u}) ≫ fst D Δ[1] ≫ g
        rw [← Category.assoc, h, Category.assoc, show IntervalCorrespondence.intervalFace C 1 ≫ η.h =
          f ≫ g from η.h₁, CartesianMonoidalCategory.whiskerRight_fst_assoc]
      · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, ha, cylinderOver_label,
          coloredMap_ι_assoc, coloredMap_ι_assoc]
        change (colored (prism C)).ι ≫ C ◁ stdSimplex.δ (0 : Fin 3) ≫ fst C Δ[2] ≫ f =
          (colored (prism C)).ι ≫ f ▷ (Δ[1] : SSet.{u}) ≫ fst D Δ[1]
        simp
    exact congrArg Over.Hom.left hcomp
  let F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion) :=
    ⟨C ◁ stdSimplex.δ (1 : Fin 3) ≫ A, by rw [Category.assoc, hA]; exact faceOver 1,
      by
        have h : IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (1 : Fin 3) =
            IntervalCorrespondence.intervalFace C 0 ≫ C ◁ stdSimplex.δ (2 : Fin 3) := by
          rw [triangle_face, triangle_face]
          rfl
        rw [← Category.assoc, h, Category.assoc, h₂,
          ← Category.assoc]
        exact congrArg (· ≫ M.sourceInclusion) η.h₀ |>.trans (Category.id_comp _),
      by
        have hface : IntervalCorrespondence.intervalFace C 1 ≫ C ◁ stdSimplex.δ (1 : Fin 3) =
            IntervalCorrespondence.intervalFace C 1 ≫ C ◁ stdSimplex.δ (0 : Fin 3) := by
          rw [triangle_face, triangle_face]
          rfl
        rw [← Category.assoc, hface, Category.assoc, h₀]
        have h : IntervalCorrespondence.intervalFace C 1 ≫ f ▷ (Δ[1] : SSet.{u}) =
            f ≫ IntervalCorrespondence.intervalFace D 1 := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
        rw [← Category.assoc, h, Category.assoc, (associatedRightCylinder g).atTarget]⟩
  refine ⟨F, A, h₂, h₀, rfl, ?_⟩
  change (C ◁ stdSimplex.δ (1 : Fin 3) ≫ A) ≫ sourceCoordinate g = η.h
  rw [Category.assoc, hr]
  dsimp only [q]
  rw [← whiskerLeft_comp_assoc, CosimplicialObject.δ_comp_σ_self' stdSimplex
    (by rfl : (1 : Fin 3) = (1 : Fin 2).castSucc), whiskerLeft_id, Category.id_comp]

open LeftKanExtension PointwiseKanExtension MixedSliceCartesian

private def sourceSliceIsoComma {M : SSet.{u}} (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M)
    (z : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (hz : stdSimplex.δ (1 : Fin 2) = z) :
    sourceSlice p y ≅ relativeLink (pullback.fst p z) y := by
  subst z
  exact sourceSliceIsoMixedSlice p y

private theorem sourceSliceIsoComma_hom_fst {M : SSet.{u}}
    (p : M ⟶ Δ[1]) (y : Δ[0] ⟶ M) (z : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (hz : stdSimplex.δ (1 : Fin 2) = z) :
    (sourceSliceIsoComma p y z hz).hom ≫ pullback.fst _ _ =
      (sourceSliceIsoMixedSlice p y).hom ≫ pullback.fst _ _ := by
  subst z
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isColimit_linkEvaluation_of_cartesian_const {M : SSet.{u}}
    (p : M ⟶ Δ[1]) (e : Δ[1] ⟶ M) (he : e ≫ p = 𝟙 (Δ[1] : SSet.{u}))
    (hCart : IsCartesianEdge p e) [X.Quasicategory] (U : M ⟶ X) (x : X _⦋0⦌)
    (hU : e ≫ U = SSet.const x) :
    IsColimitDiagram (linkEvaluation (zeroFiberInclusion p) (edgeTarget e) ≫ U) := by
  let E := sourceSliceIsoComma p (edgeTarget e) zeroEndpoint zeroEndpoint_eq_face.symm
  let v := edgeVertex p e he
  let k : (Δ[0] : SSet.{u}) ⟶ relativeLink (zeroFiberInclusion p) (edgeTarget e) :=
    SSet.const v ≫ E.hom
  have hv := (isCartesianEdge_iff_isFinal_edgeVertex p e he).1 hCart
  have hk : IsCofinal k := by
    exact (isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).2 hv.rightAnodyneExtensions_point)).comp
        (isCofinal_of_isIso E.hom)
  apply (isColimitDiagram_restrict_iff hk _).2
  rw [← Category.assoc, linkEvaluation_on_probe, Category.assoc, sourceSliceIsoComma_hom_fst,
    edgeVertex_evaluation, Category.assoc, hU, SSet.comp_const, ← isRelativeColimitDiagram_terminal_iff,
    isRelativeColimitDiagram_iff_shared, ← PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact isRelativeColimitDiagram_constantPoint (terminal.from X) x

private theorem isLeftKanFromZeroFiber_sourceCoordinate [C.Quasicategory] [D.Quasicategory]
    [X.Quasicategory] (g : D ⟶ C) (T : C ⟶ X) :
    IsLeftKanFromZeroFiber (correspondence g).projection (sourceCoordinate g ≫ T) := by
  let M := correspondence g
  let p := M.projection
  let U := sourceCoordinate g ≫ T
  let : InnerFibration p := (isCartesianFibration_correspondence g).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  apply (isLeftKanFromZeroFiber_iff_pointwise p U).2
  refine ⟨rfl, terminalIsTerminal.hom_ext _ _, ?_⟩
  intro x
  by_cases hx : zeroVertices p (vertexAt x 0)
  · let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    exact isRelativeColimitDiagram_inducedCommaCone_of_included (P := zeroVertices p)
      (p := terminal.from X) U x hx
  · have hx₀ : vertexAt x 0 = SSet.HomotopyCategory.mk x := by
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
        SimplexCategory.Hom.ext_zero_left _ _ rfl
      simp only [vertexAt, hid, op_id, M.total.map_id, ConcreteCategory.id_apply]
    rw [hx₀] at hx
    have hx₁ : p.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
      let i := stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)
      have hi : stdSimplex.obj₀Equiv.symm i = p.app (op ⦋0⦌) x := Equiv.symm_apply_apply _ _
      have hi₀ : i ≠ 0 := fun h ↦ hx (hi.symm.trans (congrArg stdSimplex.obj₀Equiv.symm h))
      have hi₁ : i = 1 := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) i hi₀
      exact hi.symm.trans (congrArg stdSimplex.obj₀Equiv.symm hi₁)
    let b : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber p 1 :=
      pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 _) (by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, hx₁, Category.id_comp])
    let y := SSet.yonedaEquiv (b ≫ inv M.target)
    have hy : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≫ M.targetInclusion = SSet.yonedaEquiv.symm x := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, IntervalCorrespondence.targetInclusion,
        Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    let G := associatedRightCylinder g
    let e := IntervalCorrespondence.intervalEdge y ≫ G.hom
    have he₁ : edgeTarget e = SSet.yonedaEquiv.symm x := by
      rw [← hy]
      change stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge y ≫ G.hom = _
      have h : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge y =
          SSet.const y ≫ IntervalCorrespondence.intervalFace D 1 := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
            SSet.comp_const, stdSimplex.δ_zero_eq_const]
      rw [← Category.assoc, h, Category.assoc, G.atTarget]
    have hconst : e ≫ U = SSet.const (T.app (op ⦋0⦌) (g.app (op ⦋0⦌) y)) := by
      change (IntervalCorrespondence.intervalEdge y ≫ G.hom) ≫ sourceCoordinate g ≫ T = _
      rw [Category.assoc, associatedRightCylinder_sourceCoordinate_assoc]
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso (zeroFiberCommaIso p x).hom)
      (inducedCommaCone (zeroVertices p) U x)).2
    rw [zeroFiberCommaIso_evaluation]
    change IsColimitDiagram (linkEvaluation (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x) ≫ U)
    rw [← he₁]
    exact isColimit_linkEvaluation_of_cartesian_const p e (G.edge_over y)
      (associatedRightCylinder_edge_isCartesian g y) U _ hconst

/-- **HTT Lemma 5.2.6.6.** The actual unit exhibits `T ∘ g` as a left Kan extension
of `T` along `f`. The cylinder comparison keeps both endpoints and the unit prism. -/
theorem AdjunctionUnitTransformation.IsUnit.isLeftKanExtension [C.Quasicategory]
    [D.Quasicategory] [X.Quasicategory] {η : AdjunctionUnitTransformation f g}
    (hη : η.IsUnit) (T : C ⟶ X) : (η.leftExtension T).IsLeftKan := by
  obtain ⟨F, A, h₂, h₀, h₁, hF⟩ := exists_unitCylinder η
  let M := correspondence g
  have hco := (isUnit_iff_cylinderComponent_isCocartesian η F A h₂ h₀ h₁).1 hη
  let : InnerFibration M.projection := (isCartesianFibration_correspondence g).innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  obtain ⟨j, hj, hover, hprism, htarget⟩ := M.exists_categoricalCylinderComparison
    (M.isCocartesianFibration_of_associatedLeft ⟨F, hco⟩) F hco
  refine ⟨⟨M.total, inferInstance, M.projection, j, hj, hover, sourceCoordinate g ≫ T, ?_,
    isLeftKanFromZeroFiber_sourceCoordinate g T⟩⟩
  apply (LeftExtensionCylinder.isPushout f).hom_ext
  · rw [← Category.assoc, hprism, ← Category.assoc, hF,
      AdjunctionUnitTransformation.prismIn_leftExtension_toCylinder]
  · rw [← Category.assoc, htarget]
    change (correspondence g).targetInclusion ≫ sourceCoordinate g ≫ T = _
    rw [← Category.assoc, targetInclusion_sourceCoordinate g, LeftExtension.targetIn_toCylinder,
      AdjunctionUnitTransformation.leftExtension_target]

/-- **HTT Lemma 5.2.6.6.** The original adjunction supplies a unit, whose
postcomposition gives the left Kan extension for every diagram. -/
theorem IsQuasicategoryLeftAdjoint.exists_leftKanExtension [C.Quasicategory]
    [D.Quasicategory] (h : IsQuasicategoryLeftAdjoint f g) :
    ∃ η : AdjunctionUnitTransformation f g, η.IsUnit ∧
      ∀ {X : SSet.{u}} [X.Quasicategory] (T : C ⟶ X), (η.leftExtension T).IsLeftKan := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  exact ⟨η, hη, fun T ↦ hη.isLeftKanExtension T⟩

end

end HigherToposTheory
