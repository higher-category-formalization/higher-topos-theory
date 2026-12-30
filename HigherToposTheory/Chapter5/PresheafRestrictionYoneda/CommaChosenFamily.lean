module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedYonedaFamilyComparison
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} {f : A ⟶ B}

private abbrev Index := (SSet.uliftFunctor.{u + 1, u}).obj A
private abbrev Cylinder (f : A ⟶ B) := LeftExtensionCylinder (oppositeLift f)
private abbrev literalDiagram (f : A ⟶ B) (x : (Index (A := A)) _⦋0⦌) :=
  (functionSpaceVertexEquiv (Cylinder f) spaces.{u}).symm
    ((printedYonedaExtensionFamily f).app (op ⦋0⦌) x)

private theorem colimit_precomp_iff {Q L : SSet.{u + 1}} {X Y : Q ⟶ spaces.{u}}
    (e : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ X) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ Y))
    (j : simplicialJoin L (Δ[0] : SSet.{u + 1}) ⟶ Q) :
    IsColimitDiagram (j ≫ X) ↔ IsColimitDiagram (j ≫ Y) := by
  let _ : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let _ : InnerFibration (terminal.from spaces.{u}) := (quasicategory_iff_innerFibration _).1 inferInstance
  let m := (pre j).app spaces.{u}
  have e' := (SSet.mapHomotopyCategory m).mapIso e
  change SSet.HomotopyCategory.mk (m.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ X)) ≅
    SSet.HomotopyCategory.mk (m.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ Y)) at e'
  rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre] at e'
  exact (isRelativeColimitDiagram_terminal_iff _).symm.trans
    ((isRelativeColimitDiagram_iff_of_homotopyIso (terminal.from spaces.{u}) e').trans
      (isRelativeColimitDiagram_terminal_iff _))

/-- At time zero the actual comma colimit test follows from the
included identity in the original zero fiber. -/
theorem zeroFiberCone_isColimit_atZero {Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    (p : Q ⟶ Δ[1]) (G : Q ⟶ D) (z : Q _⦋0⦌)
    (hz : p.app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 0) :
    IsColimitDiagram (zeroFiberCone p G z) := by
  let _ : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let _ : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration _).1 inferInstance
  have h : zeroVertices p (vertexAt z 0) := by
    change p.app (op ⦋0⦌) (Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) = _
    rw [SimplexCategory.const_eq_id, op_id, Q.map_id]
    exact hz
  have hc : IsColimitDiagram (inducedCommaCone (zeroVertices p) G z) := by
    have hq := isRelativeColimitDiagram_inducedCommaCone_of_included (p := terminal.from D) G z h
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at hq
    exact hq
  rw [← zeroFiberCommaIso_evaluation]
  exact (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (zeroFiberCommaIso p z).hom) (inducedCommaCone (zeroVertices p) G z)).1 hc

/-- Only time-one tests are needed for the original chosen factorization. -/
theorem isLeftKanFromZeroFiber_of_atOne {Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    (p : Q ⟶ Δ[1]) (G : Q ⟶ D)
    (h : ∀ z : Q _⦋0⦌, p.app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 1 →
      IsColimitDiagram (zeroFiberCone p G z)) :
    IsLeftKanFromZeroFiber p G := by
  intro z
  let e := stdSimplex.obj₀Equiv (n := 1) (p.app (op ⦋0⦌) z)
  have he : e = 0 ∨ e = 1 := (show ∀ n : Fin 2, n = 0 ∨ n = 1 by decide) e
  rcases he with he | he
  · exact zeroFiberCone_isColimit_atZero p G z (stdSimplex.obj₀Equiv.eq_symm_apply.mpr he)
  · exact h z (stdSimplex.obj₀Equiv.eq_symm_apply.mpr he)

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise tests on the actual original cylinder suffice for every
coherent lift to the chosen factorization. -/
theorem PointwiseFamily.printedYonedaLift_pointwise_of_literal (P : PointwiseFamily f)
    (F : Index (A := A) ⟶ (ihom P.shape).obj spaces.{u})
    (hF : F ≫ (pre P.fromCylinder).app spaces.{u} = printedYonedaExtensionFamily f)
    (h : ∀ x : (Index (A := A)) _⦋0⦌, IsLeftKanExtensionAlong (literalDiagram f x)) :
    ∀ x : (Index (A := A)) _⦋0⦌, IsLeftKanFromZeroFiber P.time
      ((functionSpaceVertexEquiv P.shape spaces.{u}).symm (F.app (op ⦋0⦌) x)) := by
  intro x
  let : P.shape.Quasicategory := P.quasicategory
  let : Mono P.fromCylinder := anodyneExtensions_le_monomorphisms _
    (innerAnodyneExtensions_le _ P.innerAnodyne)
  let G := (functionSpaceVertexEquiv P.shape spaces.{u}).symm (F.app (op ⦋0⦌) x)
  obtain ⟨D, hD, hKan⟩ := (h x).exists_factorization_diagram P.time P.fromCylinder
    P.innerAnodyne.categoricalEquivalence P.over
  have hg : P.fromCylinder ≫ G = literalDiagram f x := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_pre, literalDiagram, Equiv.apply_symm_apply]
    change ((F ≫ (pre P.fromCylinder).app spaces.{u}).app (op ⦋0⦌) x) = _
    rw [hF]
    exact (Equiv.apply_symm_apply _ _).symm
  have hr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      ((pre P.fromCylinder).app spaces.{u}) := by
    have ht := trivial_of_innerAnodyne_pre (D := spaces.{u}) P.innerAnodyne
    change SSet.modelCategoryQuillen.I.rlp _ at ht
    rwa [SSet.rlp_monomorphisms]
  let v := functionSpaceDiagramPoint D
  let w := functionSpaceDiagramPoint G
  have hv : v ≫ (pre P.fromCylinder).app spaces.{u} =
      w ≫ (pre P.fromCylinder).app spaces.{u} := by
    apply SSet.yonedaEquiv.injective
    simp only [v, w, SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply]
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hD, hg]
  obtain ⟨K, h₀, h₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hr hv rfl
  let C := coherentIso.{u + 1}
  let c : C ⟶ (Δ[0] : SSet.{u + 1}) ⊗ C :=
    lift (stdSimplex.isTerminalObj₀.from C) (𝟙 C)
  let K' := c ≫ K
  have vertex (i : C _⦋0⦌) (J : P.shape ⟶ spaces.{u})
      (hi : lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const i) ≫ K = functionSpaceDiagramPoint J) :
      K'.app (op ⦋0⦌) i = functionSpaceVertexEquiv _ _ J := by
    have hx : (SSet.const (X := Δ[0]) i) ≫ c = lift (𝟙 _) (SSet.const i) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [c]
    have hy : (SSet.const (X := Δ[0]) i) ≫ K' = functionSpaceDiagramPoint J := by
      dsimp only [K']
      rw [← Category.assoc, hx, hi]
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, functionSpaceDiagramPoint,
      Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hy
  have h₀' := vertex coherentIso.x₀ D h₀
  have h₁' := vertex coherentIso.x₁ G h₁
  have e : SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ D) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G) := by
    rw [← h₀', ← h₁']
    let α := coherentIso.hom.map K'
    let β := coherentIso.invStructHom.map K'
    refine ⟨SSet.HomotopyCategory.homMk α, SSet.HomotopyCategory.homMk β.inv, ?_, ?_⟩
    · simpa using SSet.HomotopyCategory.homMk_comp_homMk β.homInvId
    · simpa using SSet.HomotopyCategory.homMk_comp_homMk β.invHomId
  exact fun z ↦ (colimit_precomp_iff e (linkEvaluation (zeroFiberInclusion P.time) (SSet.yonedaEquiv.symm z))).1
    (hKan z)

set_option backward.isDefEq.respectTransparency false in
/-- The literal left Kan tests imply the Yoneda square for the original
chosen left adjoint and original precomposition functor. -/
theorem pushforward_printedYoneda_square_of_literal
    (h : ∀ x : (Index (A := A)) _⦋0⦌, IsLeftKanExtensionAlong (literalDiagram f x)) :
    AreHomotopic (printedYonedaEmbedding A ≫ pushforward f)
      (SSet.uliftFunctor.{u + 1, u}.map f ≫ printedYonedaEmbedding B) := by
  let P := Classical.choice (exists_pointwiseFamily_spaces f)
  obtain ⟨F, hF⟩ := P.exists_liftPrintedYonedaFamily
  exact pushforward_printedYoneda_square_of_pointwise F hF
    (P.printedYonedaLift_pointwise_of_literal F hF h)

end
end HigherToposTheory.presheaves
