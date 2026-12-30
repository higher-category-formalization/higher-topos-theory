module

public import HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.SheafPlusIdentityCounit
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import HigherToposTheory.Chapter1.HomotopyGroupoids
import all HigherToposTheory.Chapter5.AdjunctionUnit
import Mathlib.CategoryTheory.Yoneda
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
public import HigherToposTheory.Chapter5.AdjunctionTriangleComponents

/-!
# The pointwise projection counit at the identity arrow

In HTT Remark 6.2.2.13, the actual pointwise right-extension cylinder
evaluates to a limit over the comma containing the literal identity arrow.
The prism class and the selected adjunction counit represent the same
universal arrow in the homotopy category. The comparison of representing
objects retains the evaluated commuting equation.
-/

section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoveringSievePlus

open PointwiseKanExtension LeftKanExtension
open FullInclusionKanExtension (terminalSectionSpaceIso)
open SmallLeftKanAdjoint

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem exists_cylinderSection_through {A B D : SSet.{u+1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] [D.Quasicategory]
    (δ : A ⟶ B)
    (hD : ∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (b : K ⟶ D),
      ∃ q : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q)
    (H : LeftExtensionCylinder δ ⟶ D) (hH : IsLeftKanExtensionAlong H) :
    ∃ s : (ihom A).obj D ⟶ (ihom (LeftExtensionCylinder δ)).obj D,
      s ≫ (MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D = 𝟙 _ ∧
      s.app (op ⦋0⦌) (functionSpaceVertexEquiv A D (LeftExtensionCylinder.sourceIn δ ≫ H)) =
        functionSpaceVertexEquiv _ D H ∧
      IsQuasicategoryLeftAdjoint s ((MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D) := by
  obtain ⟨Q, hQ, hsmall, p, k, hi, hk⟩ := SmallLeftKanAdjoint.exists_small_kanShape.{u+1, u} δ
  let : Q.Quasicategory := hQ
  let : FunctorToTypes.Small.{u} Q := hsmall
  let : Mono k := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  obtain ⟨G, hG, hKan⟩ := hH.exists_factorization_diagram p k hi.categoricalEquivalence hk
  let P := zeroVertices p
  let f := terminal.from D
  let K := terminal.from Q
  let X := pointwiseExtensions P f K
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f K
  let e := terminalSectionSpaceIso (D := D) K
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ K)
  let q := e₀.hom ≫ (MonoidalClosed.pre (sourceComparison k hk)).app D
  let h := SmallLeftKanAdjoint.hasPointwiseExtensions_of_admitsSmallColimits.{u+1, u} P @hD
  let : (⊤_ SSet.{u+1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hk hi))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((pointwiseExtensions P f K).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f K)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f K hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f K h).hom)
  let m := (X.ι ≫ r) ≫ q
  have hm : trivialKanFibrations m := trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u+1}).rlp m := by
    change SSet.modelCategoryQuillen.I.rlp m at hm
    rwa [SSet.rlp_monomorphisms]
  let v := e.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv Q D G)
  have hv : e.hom.app (op ⦋0⦌) v = functionSpaceVertexEquiv Q D G := by
    change (e.inv ≫ e.hom).app _ _ = _
    rw [e.inv_hom_id]
    rfl
  have hv' : (strictSectionVertexEquiv f K v).val = G := by
    apply (functionSpaceVertexEquiv Q D).injective
    exact (strictSectionVertex_projection f K v).trans hv
  let w : (X : SSet.{u+1}) _⦋0⦌ :=
    ⟨v, (mem_pointwiseExtensions_vertex P f K v).2 (by
      rw [hv']
      exact (isLeftKanFromZeroFiber_iff_pointwise p G).1 hKan)⟩
  have hcomp : e.hom ≫ (MonoidalClosed.pre k).app D ≫ (MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D =
      r ≫ q := by
    change e.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← sourceComparison_ι k hk, MonoidalClosed.pre_map, NatTrans.comp_app,
      ← Category.assoc, ← FullInclusionKanExtension.terminalSectionSpaceIso_restriction j K,
      Category.assoc]
  let F := functionSpaceVertexEquiv A D (LeftExtensionCylinder.sourceIn δ ≫ H)
  have hvH : (e.hom ≫ (MonoidalClosed.pre k).app D).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv _ D H := by
    change ((MonoidalClosed.pre k).app D).app _ (e.hom.app _ v) = _
    rw [hv, functionSpaceVertexEquiv_pre, hG]
  have hw : m.app (op ⦋0⦌) w = F := by
    change (r ≫ q).app (op ⦋0⦌) v = _
    rw [← hcomp, ← Category.assoc]
    change ((MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D).app (op ⦋0⦌)
      ((e.hom ≫ (MonoidalClosed.pre k).app D).app (op ⦋0⦌) v) = _
    rw [hvH, functionSpaceVertexEquiv_pre]
  let a : (Δ[0] : SSet.{u+1}) ⟶ (ihom A).obj D := SSet.const F
  let : Mono a := stdSimplex.isTerminalObj₀.mono_from _
  let sq : CommSq (SSet.const w) a m (𝟙 _) :=
    ⟨by rw [Category.comp_id, SSet.const_comp, hw]⟩
  obtain ⟨b⟩ := ((hrlp a inferInstance).sq_hasLift sq).exists_lift
  let l := b.l ≫ liftPointwiseFamily p
  have hl : l ≫ diagramRestriction p D k = 𝟙 _ := by
    unfold l diagramRestriction cylinderFamily liftPointwiseFamily
    simp only [Category.assoc, Subcomplex.lift_ι_assoc]
    rw [hcomp]
    exact (Category.assoc _ _ _).symm.trans b.fac_right
  let s := l ≫ cylinderFamily p D k
  refine ⟨s, hl, ?_, cylinderFamily_isLeftAdjoint hi hk l hl⟩
  have hs : s = b.l ≫ X.ι ≫ e.hom ≫ (MonoidalClosed.pre k).app D := by
    simp only [s, l, liftPointwiseFamily, cylinderFamily, Category.assoc, Subcomplex.lift_ι_assoc]
    rfl
  rw [hs]
  have hb := congrArg SSet.yonedaEquiv b.fac_left
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hb
  change (e.hom ≫ (MonoidalClosed.pre k).app D).app (op ⦋0⦌) ((b.l.app (op ⦋0⦌) F).val) = _
  rw [hb]
  exact hvH

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem sourceIn_contraction {A B : SSet.{u}} (δ : A ⟶ B) :
    LeftExtensionCylinder.sourceIn δ ▷ (Δ[1] : SSet.{u}) ≫
      LeftExtensionCylinder.contraction δ = LeftExtensionCylinder.prismIn δ := by
  rw [LeftExtensionCylinder.sourceIn, comp_whiskerRight_assoc,
    LeftExtensionCylinder.prismIn_contraction]
  suffices (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ▷ (Δ[1] : SSet.{u}) ≫
      LeftExtensionCylinder.prismContraction A = 𝟙 _ by
    rw [← Category.assoc, this, Category.id_comp]
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · ext ⟨⟨n⟩⟩ ⟨a, t⟩ i
    change (max 0 (t i)).val = (t i).val
    exact congrArg Fin.val (max_eq_right (Fin.zero_le _))

set_option backward.isDefEq.respectTransparency false in
private theorem diagramContraction_uncurry {A B D : SSet.{u}} (δ : A ⟶ B)
    (H : LeftExtensionCylinder δ ⟶ D) :
    uncurry (IntervalCorrespondence.intervalEdge (functionSpaceVertexEquiv _ D H) ≫
      LeftExtensionCylinder.diagramContraction δ D) =
        LeftExtensionCylinder.contraction δ ≫ H := by
  let M := LeftExtensionCylinder δ
  let E := (ihom M).obj D
  let x := functionSpaceVertexEquiv M D H
  change uncurry (IntervalCorrespondence.intervalEdge x ≫
    LeftExtensionCylinder.diagramContraction δ D) = _
  let c := LeftExtensionCylinder.contraction δ
  have hswap : (M ◁ IntervalCorrespondence.intervalEdge x) ≫ LeftExtensionCylinder.shuffle M E ≫
        (c ▷ E) = c ≫ lift (𝟙 M) (const x) := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  have hev : lift (𝟙 M) (const x : M ⟶ E) ≫ (ihom.ev M).app D = H := by
    have he := const_functionSpaceVertexEquiv_uncurry H M
    change (M ◁ (const x : M ⟶ E)) ≫ (ihom.ev M).app D = fst M M ≫ H at he
    have hdiag : lift (𝟙 M) (𝟙 M) ≫ (M ◁ (const x : M ⟶ E)) =
        lift (𝟙 M) (const x) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← hdiag, Category.assoc, he, lift_fst_assoc, Category.id_comp]
  rw [LeftExtensionCylinder.diagramContraction,
    uncurry_natural_left, uncurry_curry]
  simp only [Category.assoc]
  have h := congrArg (· ≫ (ihom.ev M).app D) hswap
  simp only [Category.assoc, hev] at h
  exact h


private theorem diagramContraction_source_prism {A B D : SSet.{u}} (δ : A ⟶ B)
    (H : LeftExtensionCylinder δ ⟶ D) :
    uncurry (IntervalCorrespondence.intervalEdge (functionSpaceVertexEquiv _ D H) ≫
      LeftExtensionCylinder.diagramContraction δ D ≫
      (MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D) =
        LeftExtensionCylinder.prismIn δ ≫ H := by
  rw [← Category.assoc, uncurry_pre_app, diagramContraction_uncurry, sourceIn_contraction_assoc]

end

end HigherToposTheory.CoveringSievePlus

end

/-! ## Classes in mapping spaces -/

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

private abbrev P := (Δ[0] : SSet.{u})
private abbrev I := (Δ[1] : SSet.{u})

@[reassoc]
private theorem joinedPointFace (i : Fin 2) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 P.{u}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  rw [← stdSimplex.map_id (n := ⦋0⦌)]
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (stdSimplex.map (SimplexCategory.δ i) ×ₘ stdSimplex.map (𝟙 ⦋0⦌)) ≫ _ = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality]
  congr 2
  fin_cases i <;> decide

private theorem joinedPointInl :
    LeanFormalizations.Quasicategories.simplicialJoinInl I.{u} P.{u} ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom = stdSimplex.δ (2 : Fin 3) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  congr 1
  decide

private theorem joinedPointInr :
    LeanFormalizations.Quasicategories.simplicialJoinInr I.{u} P.{u} ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  decide

private theorem rightMappingSpace_joinedFace {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : I.{u} ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) (i : Fin 2) :
    X.δ i.castSucc
        (SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y e).val)) =
      (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y (SSet.yonedaEquiv (stdSimplex.δ i ≫ e))).edge := by
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality x y (stdSimplex.δ i) e
  rw [show stdSimplex.δ i ≫ e = SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (stdSimplex.δ i ≫ e)) by simp,
    LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val] at h
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
  apply (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
  rw [← joinedPointFace_assoc, Iso.hom_inv_id_assoc]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingSpace_homMk_eq_of_edge {X : SSet.{u}} {x y : X _⦋0⦌}
    {a b : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌} (e : Edge a b) :
    HomotopyCategory.homMk (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y a) =
      HomotopyCategory.homMk (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y b) := by
  let d := SSet.yonedaEquiv.symm e.edge
  let q := (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y d)
  let τ := SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫ q.val)
  have h₂ : X.δ 2 τ = (Edge.id x).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← joinedPointInl, Category.assoc,
      Iso.hom_inv_id_assoc, q.property.1]
    exact yonedaEquiv_const_edge x
  have h₀ : X.δ 0 τ = (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y b).edge := by
    have h := rightMappingSpace_joinedFace d 0
    have hb : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d) = b := by
      dsimp only [d]
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]
    rw [hb] at h
    exact h
  have h₁ : X.δ 1 τ = (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y a).edge := by
    have h := rightMappingSpace_joinedFace d 1
    have ha : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ d) = a := by
      dsimp only [d]
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
    rw [ha] at h
    exact h
  have h := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := Edge.id x) τ h₂ h₀ h₁)
  rw [HomotopyCategory.homMk_id, Category.id_comp] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingSpace_exists_edge_of_homMk_eq {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {a b : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌}
    (h : HomotopyCategory.homMk (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y a) =
      HomotopyCategory.homMk (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y b)) :
    Nonempty (Edge a b) := by
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y a
  let g := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y b
  let E := (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).functor
  have hh := congrArg (fun k ↦ E.map k) h
  have h' : Truncated.HomotopyCategory₂.homMk f.toTruncated =
      Truncated.HomotopyCategory₂.homMk g.toTruncated := by
    change (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
      (HomotopyCategory.homMk f) =
        (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map (HomotopyCategory.homMk g) at hh
    simpa only [homotopyCategoryIsoEdgeHomotopyCategory_hom_map] using hh
  obtain ⟨t⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR.1 h'
  · let s : Edge.CompStruct (Edge.id x) g f := Edge.CompStruct.ofTruncated t.symm
    let q := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ SSet.yonedaEquiv.symm s.simplex
    have h₂ : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm s.simplex =
        SSet.yonedaEquiv.symm (Edge.id x).edge := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, s.d₂]
    have h₀ : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm s.simplex =
        SSet.yonedaEquiv.symm g.edge := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, s.d₀]
    let k := (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y).symm ⟨q, by
      dsimp only [q]
      rw [← Category.assoc, joinedPointInl, h₂]
      exact congrArg SSet.yonedaEquiv.symm (yonedaEquiv_const_edge x) |>.symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
      , by
        dsimp only [q]
        rw [← Category.assoc, joinedPointInr, Category.assoc, h₀,
          g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩
    have hq : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y k).val = q :=
      congrArg Subtype.val ((LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y).apply_symm_apply _)
    have hs : SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv I x y k).val) = s.simplex := by
      rw [hq]
      dsimp only [q]
      rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
    refine ⟨Edge.mk (SSet.yonedaEquiv k) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).injective
      apply Edge.ext
      rw [← rightMappingSpace_joinedFace k 1, hs]
      exact s.d₁
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      apply (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y).injective
      apply Edge.ext
      rw [← rightMappingSpace_joinedFace k 0, hs]
      exact s.d₀

private abbrev RM := @LeanFormalizations.Quasicategories.rightMappingSpace

private def mappingComponentsToHom {X : SSet.{u}} (x y : X _⦋0⦌) :
    SSet.π₀ (RM x y) → (HomotopyCategory.mk (X := X) x ⟶ HomotopyCategory.mk y) :=
  SSet.π₀.lift (fun a ↦ HomotopyCategory.homMk (rightMappingSpaceVertexEquiv x y a))
    (fun _ _ h ↦ rightMappingSpace_homMk_eq_of_edge h)

private theorem mappingComponentsToHom_bijective {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) : Function.Bijective (mappingComponentsToHom x y) := by
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨e⟩ := rightMappingSpace_exists_edge_of_homMk_eq h
    exact SSet.π₀.sound e
  · intro f
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom f
    change Edge x y at e
    refine ⟨SSet.π₀.mk ((rightMappingSpaceVertexEquiv x y).symm e), ?_⟩
    change HomotopyCategory.homMk (rightMappingSpaceVertexEquiv x y
      ((rightMappingSpaceVertexEquiv x y).symm e)) = f
    rwa [Equiv.apply_symm_apply]

private theorem mappingComponentsToHom_map {X Y : SSet.{u}} (F : X ⟶ Y) (x y : X _⦋0⦌)
    (a : SSet.π₀ (RM x y)) :
    mappingComponentsToHom (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
        (SSet.mapπ₀ (LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y) a) =
      (mapHomotopyCategory F).map (mappingComponentsToHom x y a) := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk]
  change HomotopyCategory.homMk (rightMappingSpaceVertexEquiv _ _
      ((LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y).app (op ⦋0⦌) a)) =
    HomotopyCategory.homMk ((rightMappingSpaceVertexEquiv x y a).map F)
  congr 1
  apply Edge.ext
  have h := LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv F x y
    ((SSet.yonedaEquiv (X := RM x y) (n := ⦋0⦌)).symm a)
  rw [SSet.yonedaEquiv_symm_comp, rightMappingSpaceHomEquiv_vertex_val,
    rightMappingSpaceHomEquiv_vertex_val, Category.assoc] at h
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1 h

private theorem mappingComponentsToHom_postcompose {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : Edge y z) (a : SSet.π₀ (RM x y)) :
    mappingComponentsToHom x z
        (SSet.mapπ₀ (rightMappingSpacePostcompose x e) a) =
      mappingComponentsToHom x y a ≫ HomotopyCategory.homMk e := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk]
  exact (HomotopyCategory.homMk_comp_homMk (rightMappingSpacePostcompose_triangle x e a)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem isUnit_bijective_op {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    Function.Bijective (fun f : HomotopyCategory.mk (X := Y.op) (opObjEquiv.symm y) ⟶
      HomotopyCategory.mk (opObjEquiv.symm (L.app (op ⦋0⦌) x)) ↦
      (mapHomotopyCategory (SSet.opFunctor.map R)).map f ≫
        HomotopyCategory.homMk (opEdge (η.component x))) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let y' := SSet.opObjEquiv (X := Y).symm y
  let z' := SSet.opObjEquiv (X := Y).symm (L.app (op ⦋0⦌) x)
  let w' := SSet.opObjEquiv (X := X).symm (R.app (op ⦋0⦌) y)
  let x' := SSet.opObjEquiv (X := X).symm x
  let a := mappingComponentsToHom y' z'
  let b := mappingComponentsToHom w' x'
  let c := SSet.mapπ₀ (η.mappingSpaceComparison x y)
  have hc : Function.Bijective c := by
    let : (RM y' z').KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (RM w' x').KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact bijective_mapπ₀_of_homotopyInverse
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1 (hη x y))
  let m := fun f : HomotopyCategory.mk y' ⟶ HomotopyCategory.mk z' ↦
    (mapHomotopyCategory (SSet.opFunctor.map R)).map f ≫
      HomotopyCategory.homMk (opEdge (η.component x))
  have hm : m ∘ a = b ∘ c := by
    funext p
    change m (a p) = b (c p)
    dsimp only [m, a, b, c, AdjunctionUnitTransformation.mappingSpaceComparison]
    rw [SSet.mapπ₀_comp_apply, mappingComponentsToHom_postcompose]
    exact congrArg (· ≫ HomotopyCategory.homMk (opEdge (η.component x)))
      (mappingComponentsToHom_map (SSet.opFunctor.map R) y' z' p).symm
  have ha : Function.Bijective a := mappingComponentsToHom_bijective y' z'
  have hb : Function.Bijective b := mappingComponentsToHom_bijective w' x'
  exact Function.Bijective.of_comp_iff _ ha |>.mp (hm.symm ▸ hb.comp hc)


private theorem homMk_eq_iff_sourceHomotopic {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f g : Edge x y) :
    HomotopyCategory.homMk f = HomotopyCategory.homMk g ↔ SourceHomotopic f g := by
  let E := (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor
  let : E.Faithful := inferInstanceAs (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).functor.Faithful
  rw [← E.map_injective.eq_iff]
  change (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
      (HomotopyCategory.homMk f) =
    (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map
      (HomotopyCategory.homMk g) ↔ _
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  exact Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicR

private theorem homMk_opEdge_eq_iff {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (f g : Edge x y) :
    HomotopyCategory.homMk (opEdge f) = HomotopyCategory.homMk (opEdge g) ↔
      HomotopyCategory.homMk f = HomotopyCategory.homMk g := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  exact (homMk_eq_iff_sourceHomotopic _ _).trans
    ((targetHomotopic_iff_sourceHomotopic _ _).symm.trans
      ((sourceHomotopic_iff_targetHomotopic_op _ _).symm.trans (homMk_eq_iff_sourceHomotopic _ _).symm))

private theorem opEdge_surjective {X : SSet.{u}} (x y : X _⦋0⦌) :
    Function.Surjective (opEdge : Edge x y →
      Edge (X := X.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
  intro e
  refine ⟨Edge.mk (SSet.opObjEquiv e.edge) ?_ ?_, ?_⟩
  · rw [SSet.δ_opObjEquiv]
    exact congrArg SSet.opObjEquiv e.tgt_eq
  · rw [SSet.δ_opObjEquiv]
    exact congrArg SSet.opObjEquiv e.src_eq
  · apply Edge.ext
    exact SSet.opObjEquiv.symm_apply_apply e.edge

private theorem opEdge_map_eq {X Y : SSet.{u}} (F : X ⟶ Y) {x y : X _⦋0⦌}
    (f : Edge x y) : opEdge (f.map F) = (opEdge f).map (SSet.opFunctor.map F) := by
  apply Edge.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem isUnit_bijective {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    Function.Bijective (fun f : HomotopyCategory.mk (X := Y) (L.app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk y ↦
      HomotopyCategory.homMk (η.component x) ≫ (mapHomotopyCategory R).map f) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h := isUnit_bijective_op η hη x y
  have compatible {f : Edge (L.app (op ⦋0⦌) x) y}
      {e : Edge x (R.app (op ⦋0⦌) y)} (t : Edge.CompStruct (η.component x) (f.map R) e) :
      (mapHomotopyCategory (SSet.opFunctor.map R)).map (HomotopyCategory.homMk (opEdge f)) ≫
        HomotopyCategory.homMk (opEdge (η.component x)) = HomotopyCategory.homMk (opEdge e) := by
    rw [mapHomotopyCategory_map_homMk, ← opEdge_map_eq]
    exact HomotopyCategory.homMk_comp_homMk (opCompStruct t)
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom a
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom b
    change Edge (L.app (op ⦋0⦌) x) y at a b
    obtain ⟨⟨ea, ta⟩⟩ := Truncated.Quasicategory₂.fill21
      (η.component x).toTruncated (a.map R).toTruncated
    obtain ⟨⟨eb, tb⟩⟩ := Truncated.Quasicategory₂.fill21
      (η.component x).toTruncated (b.map R).toTruncated
    have ta' : Edge.CompStruct (η.component x) (a.map R) (Edge.ofTruncated ea) :=
      Edge.CompStruct.ofTruncated ta
    have tb' : Edge.CompStruct (η.component x) (b.map R) (Edge.ofTruncated eb) :=
      Edge.CompStruct.ofTruncated tb
    dsimp only at hab
    change HomotopyCategory.homMk (η.component x) ≫ HomotopyCategory.homMk (a.map R) =
      HomotopyCategory.homMk (η.component x) ≫ HomotopyCategory.homMk (b.map R) at hab
    have he := (HomotopyCategory.homMk_comp_homMk ta').symm.trans
      (hab.trans (HomotopyCategory.homMk_comp_homMk tb'))
    apply (homMk_opEdge_eq_iff _ _).1
    apply h.injective
    exact (compatible ta').trans (((homMk_opEdge_eq_iff _ _).2 he).trans (compatible tb').symm)
  · intro b
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom b
    change Edge x (R.app (op ⦋0⦌) y) at b
    obtain ⟨a, ha⟩ := h.surjective (HomotopyCategory.homMk (opEdge b))
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom a
    change Edge (X := Y.op) (SSet.opObjEquiv.symm y)
      (SSet.opObjEquiv.symm (L.app (op ⦋0⦌) x)) at a
    obtain ⟨a, rfl⟩ := opEdge_surjective _ _ a
    obtain ⟨⟨ea, ta⟩⟩ := Truncated.Quasicategory₂.fill21
      (η.component x).toTruncated (a.map R).toTruncated
    have ta' : Edge.CompStruct (η.component x) (a.map R) (Edge.ofTruncated ea) :=
      Edge.CompStruct.ofTruncated ta
    refine ⟨HomotopyCategory.homMk a, ?_⟩
    exact (HomotopyCategory.homMk_comp_homMk ta').trans
      ((homMk_opEdge_eq_iff _ _).1 ((compatible ta').symm.trans ha))


end

end HigherToposTheory.CoveringSievePlus

end

/-! ## The time-one contraction on homotopy classes -/

section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

private abbrev ho := @SSet.mapHomotopyCategory

private theorem ho_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ho (f ≫ g) = ho f ⋙ ho g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

private theorem ho_id (X : SSet.{u}) : ho (𝟙 X) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_id X)

set_option backward.isDefEq.respectTransparency false in
private def homotopyNat {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    ho f ⟶ ho g where
  app x := HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy
    H.toSimplicialObjectHomotopy (HomotopyCategory.objEquiv x))
  naturality x y p := by
    induction p using HomotopyCategory.hom_rec with
    | @homMk x y e =>
      exact (HomotopyCategory.homMk_comp_homMk
        (Edge.CompStruct.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy e)).trans
        (HomotopyCategory.homMk_comp_homMk
          (Edge.CompStruct.ofSimplicialObjectHomotopy' H.toSimplicialObjectHomotopy e)).symm
    | comp i j hi hj =>
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hj, ← Category.assoc, hi, Category.assoc]

private def hoUnit {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (η : AdjunctionUnitTransformation f g) : 𝟭 _ ⟶ ho f ⋙ ho g :=
  eqToHom (ho_id X).symm ≫ homotopyNat η ≫ eqToHom (ho_comp f g)

set_option backward.isDefEq.respectTransparency false in
private theorem hoUnit_app {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (η : AdjunctionUnitTransformation f g) (x : X _⦋0⦌) :
    (hoUnit η).app (HomotopyCategory.mk x) = HomotopyCategory.homMk (η.component x) := by
  rw [hoUnit, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  have h₀ : eqToHom (Functor.congr_obj (ho_id X).symm (HomotopyCategory.mk x)) =
      𝟙 (HomotopyCategory.mk x) := eqToHom_refl _ _
  have h₁ : eqToHom (Functor.congr_obj (ho_comp f g) (HomotopyCategory.mk x)) =
      𝟙 (HomotopyCategory.mk ((f ≫ g).app (op ⦋0⦌) x)) := eqToHom_refl _ _
  rw [h₀, h₁]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (rfl :
    (homotopyNat η).app (HomotopyCategory.mk x) = HomotopyCategory.homMk (η.component x)))

private theorem strictSection_map_bijective {C D : Type u} [Category.{v} C] [Category.{v} D]
    (s : C ⥤ D) (r : D ⥤ C) (hs : s ⋙ r = 𝟭 C) (η : 𝟭 C ⟶ s ⋙ r)
    (x : C)
    (hη : ∀ y : D, Function.Bijective (fun f : s.obj x ⟶ y ↦ η.app x ≫ r.map f))
    (y : D) :
    Function.Bijective (fun f : s.obj x ⟶ y ↦ eqToHom (Functor.congr_obj hs x).symm ≫ r.map f) := by
  let e := eqToHom (Functor.congr_obj hs x)
  let a : x ⟶ x := η.app x ≫ e
  let n : 𝟭 C ⟶ 𝟭 C := η ≫ eqToHom hs
  have hn : n.app x = a := by
    change η.app x ≫ (eqToHom hs).app x = _
    rw [eqToHom_app]
  have hcentral (k : x ⟶ x) : k ≫ a = a ≫ k := by
    simpa only [Functor.id_map, hn] using n.naturality k
  obtain ⟨k, hk⟩ := (hη (s.obj x)).surjective (eqToHom (Functor.congr_obj hs x).symm)
  let b : x ⟶ x := eqToHom (Functor.congr_obj hs x).symm ≫ r.map k ≫ e
  have hab : a ≫ b = 𝟙 _ := by
    simp only [a, b, Category.assoc]
    change η.app x ≫ e ≫ eqToHom (Functor.congr_obj hs x).symm ≫ r.map k ≫ e = _
    have he : e ≫ eqToHom (Functor.congr_obj hs x).symm = 𝟙 _ := by simp [e]
    rw [← Category.assoc e, he, Category.id_comp, ← Category.assoc]
    change η.app x ≫ r.map k = _ at hk
    rw [hk]
    simp [e]
  let : IsIso a := ⟨⟨b, hab, (hcentral b).trans hab⟩⟩
  have hcomp (f : s.obj x ⟶ y) :
      a ≫ (eqToHom (Functor.congr_obj hs x).symm ≫ r.map f) = η.app x ≫ r.map f := by
    simp [a, e, Category.assoc]
  refine ⟨?_, ?_⟩
  · intro f g h
    apply (hη y).injective
    exact (hcomp f).symm.trans (congrArg (a ≫ ·) h |>.trans (hcomp g))
  · intro g
    obtain ⟨f, hf⟩ := (hη y).surjective (a ≫ g)
    exact ⟨f, (cancel_epi a).1 ((hcomp f).trans hf)⟩

private def contractionUnit {A B D : SSet.{u}} (δ : A ⟶ B) :
    AdjunctionUnitTransformation (LeftExtensionCylinder.targetRestriction δ D)
      (LeftExtensionCylinder.diagramRetraction δ D) where
  h := LeftExtensionCylinder.diagramContraction δ D
  h₀ := LeftExtensionCylinder.diagramContraction_ι₀ δ D
  h₁ := LeftExtensionCylinder.diagramContraction_ι₁ δ D
  rel := ((Subcomplex.isInitialBot (X := _)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private theorem contraction_prism_edge {A B D : SSet.{u}} {δ : A ⟶ B}
    (H : LeftExtensionCylinder δ ⟶ D) :
    (((contractionUnit (D := D) δ).component (functionSpaceVertexEquiv _ D H)).map
      ((MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D)).edge =
    ((LeftExtension.ofCylinder H rfl).edge).edge := by
  rw [LeftExtension.ofCylinder_edge]
  apply (SSet.yonedaEquiv (n := ⦋1⦌)).symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply,
    AdjunctionUnitTransformation.component_yoneda]
  apply uncurry_injective
  rw [uncurry_curry]
  exact diagramContraction_source_prism δ H

private theorem strictRightSection_unit_bijective
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    (l : C ⥤ D) (r : D ⥤ C) (hr : r ⋙ l = 𝟭 D)
    (η : 𝟭 C ⟶ l ⋙ r)
    (hl : ∀ x : C, l.map (η.app x) = eqToHom (Functor.congr_obj hr (l.obj x)).symm)
    (hs : ∀ y : D, η.app (r.obj y) = r.map (eqToHom (Functor.congr_obj hr y).symm))
    (x : C) (y : D) :
    Function.Bijective (fun f : l.obj x ⟶ y ↦ η.app x ≫ r.map f) := by
  let h := fun f : x ⟶ r.obj y ↦ l.map f ≫ eqToHom (Functor.congr_obj hr y)
  have hn (f : l.obj x ⟶ y) :
      eqToHom (Functor.congr_obj hr (l.obj x)).symm ≫ (r ⋙ l).map f ≫
        eqToHom (Functor.congr_obj hr y) = f := by
    have he := (eqToHom hr : r ⋙ l ⟶ 𝟭 D).naturality f
    rw [eqToHom_app, eqToHom_app, Functor.id_map] at he
    rw [he, eqToHom_trans_assoc]
    simp
  have h₁ (f : l.obj x ⟶ y) : h (η.app x ≫ r.map f) = f := by
    dsimp only [h]
    rw [Functor.map_comp, Category.assoc, hl]
    exact hn f
  have h₂ (f : x ⟶ r.obj y) : η.app x ≫ r.map (h f) = f := by
    dsimp only [h]
    rw [Functor.map_comp]
    change η.app x ≫ (l ⋙ r).map f ≫ _ = _
    have he := η.naturality f
    rw [Functor.id_map] at he
    rw [← Category.assoc, ← he, Category.assoc, hs, ← Functor.map_comp, eqToHom_trans, eqToHom_refl]
    exact (congrArg (f ≫ ·) (r.map_id y)).trans (Category.comp_id _)
  exact ⟨fun a b h ↦ (h₁ a).symm.trans ((congrArg (fun f ↦ l.map f ≫
    eqToHom (Functor.congr_obj hr y)) h).trans (h₁ b)), fun f ↦ ⟨h f, h₂ f⟩⟩

private theorem homMk_eqToHom_of_degenerate {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : Edge x y) (hxy : x = y) (h : e.edge = (Edge.id x).edge) :
    HomotopyCategory.homMk e = eqToHom (congrArg HomotopyCategory.mk hxy) := by
  subst y
  rw [show e = Edge.id x from Edge.ext h, HomotopyCategory.homMk_id, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
private theorem diagramContraction_target_edge {A B D : SSet.{u}} (δ : A ⟶ B)
    (x : ((ihom (LeftExtensionCylinder δ)).obj D) _⦋0⦌) :
    (((contractionUnit (D := D) δ).component x).map
      (LeftExtensionCylinder.targetRestriction δ D)).edge =
    (Edge.id ((LeftExtensionCylinder.targetRestriction δ D).app (op ⦋0⦌) x)).edge := by
  apply (SSet.yonedaEquiv (n := ⦋1⦌)).symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    AdjunctionUnitTransformation.component_yoneda]
  change (IntervalCorrespondence.intervalEdge x ≫ LeftExtensionCylinder.diagramContraction δ D) ≫ _ = _
  rw [Category.assoc, LeftExtensionCylinder.diagramContraction_over, ← Category.assoc,
    show IntervalCorrespondence.intervalEdge x ≫ fst _ (Δ[1] : SSet.{u}) = const x from lift_fst _ _,
    SSet.const_comp]
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
    (congrArg SSet.yonedaEquiv.symm (yonedaEquiv_const_edge _))

set_option backward.isDefEq.respectTransparency false in
private theorem diagramContraction_retracted_edge {A B D : SSet.{u}} (δ : A ⟶ B)
    (y : ((ihom B).obj D) _⦋0⦌) :
    ((contractionUnit (D := D) δ).component
      ((LeftExtensionCylinder.diagramRetraction δ D).app (op ⦋0⦌) y)).edge =
      (Edge.id ((LeftExtensionCylinder.diagramRetraction δ D).app (op ⦋0⦌) y)).edge := by
  let G := (functionSpaceVertexEquiv B D).symm y
  let H := LeftExtensionCylinder.retraction δ ≫ G
  have hy : (LeftExtensionCylinder.diagramRetraction δ D).app (op ⦋0⦌) y =
      functionSpaceVertexEquiv _ D H := by
    have h := functionSpaceVertexEquiv_pre (LeftExtensionCylinder.retraction δ) G
    rwa [Equiv.apply_symm_apply] at h
  apply (SSet.yonedaEquiv (n := ⦋1⦌)).symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda, hy]
  apply uncurry_injective
  change uncurry (IntervalCorrespondence.intervalEdge (functionSpaceVertexEquiv _ D H) ≫
    LeftExtensionCylinder.diagramContraction δ D) = _
  have h : SSet.yonedaEquiv.symm (Edge.id (functionSpaceVertexEquiv _ D H)).edge =
      (const (functionSpaceVertexEquiv _ D H) : Δ[1] ⟶ _) :=
    (congrArg SSet.yonedaEquiv.symm (yonedaEquiv_const_edge _)).symm.trans
      (SSet.yonedaEquiv.symm_apply_apply _)
  rw [diagramContraction_uncurry, h, const_functionSpaceVertexEquiv_uncurry]
  change LeftExtensionCylinder.contraction δ ≫ LeftExtensionCylinder.retraction δ ≫ G =
    fst _ (Δ[1] : SSet.{u}) ≫ LeftExtensionCylinder.retraction δ ≫ G
  rw [LeftExtensionCylinder.contraction_retraction_assoc]


end
end HigherToposTheory.CoveringSievePlus

end

/-! ## Universality of time-one contraction -/

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
universe u
namespace HigherToposTheory.CoveringSievePlus
noncomputable section
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem contractionUnit_hom_bijective {A B D : SSet.{u}} (δ : A ⟶ B)
    (x : ((ihom (LeftExtensionCylinder δ)).obj D) _⦋0⦌)
    (y : ((ihom B).obj D) _⦋0⦌) :
    let l := LeftExtensionCylinder.targetRestriction δ D
    let r := LeftExtensionCylinder.diagramRetraction δ D
    let η := contractionUnit (D := D) δ
    Function.Bijective (fun f : (ho l).obj (HomotopyCategory.mk x) ⟶
      HomotopyCategory.mk y ↦
      (hoUnit η).app (HomotopyCategory.mk x) ≫ (ho r).map f) := by
  dsimp only
  let l := LeftExtensionCylinder.targetRestriction δ D
  let r := LeftExtensionCylinder.diagramRetraction δ D
  let η := contractionUnit (D := D) δ
  have hsection : r ≫ l = 𝟙 ((ihom B).obj D) :=
    LeftExtensionCylinder.diagramRetraction_section δ D
  have hCat : hoFunctor.map r ≫ hoFunctor.map l = 𝟙 _ := by
    rw [← hoFunctor.map_comp, hsection, hoFunctor.map_id]
  have hsec : ho r ⋙ ho l = 𝟭 ((ihom B).obj D).HomotopyCategory :=
    congrArg Cat.Hom.toFunctor hCat
  have hvertex (z : ((ihom B).obj D) _⦋0⦌) : l.app (op ⦋0⦌) (r.app (op ⦋0⦌) z) = z := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hsection (op ⦋0⦌)) z
    exact h
  have h₁ (z : ((ihom (LeftExtensionCylinder δ)).obj D).HomotopyCategory) :
      (ho l).map ((hoUnit η).app z) =
        eqToHom (Functor.congr_obj hsec ((ho l).obj z)).symm := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    change (ho l).map ((hoUnit η).app (HomotopyCategory.mk z)) = _
    rw [hoUnit_app, mapHomotopyCategory_map_homMk]
    let e := ((η.component z).map l)
    have he : e.edge = (Edge.id (l.app (op ⦋0⦌) z)).edge := diagramContraction_target_edge (D := D) δ z
    have hw := homMk_eqToHom_of_degenerate e (hvertex (l.app (op ⦋0⦌) z)).symm he
    exact hw
  have h₂ (z : ((ihom B).obj D).HomotopyCategory) :
      (hoUnit η).app ((ho r).obj z) =
        (ho r).map (eqToHom (Functor.congr_obj hsec z).symm) := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    change (hoUnit η).app (HomotopyCategory.mk (r.app (op ⦋0⦌) z)) = _
    rw [hoUnit_app, eqToHom_map]
    let e := η.component (r.app (op ⦋0⦌) z)
    have he : e.edge = (Edge.id (r.app (op ⦋0⦌) z)).edge := diagramContraction_retracted_edge (D := D) δ z
    have hw := homMk_eqToHom_of_degenerate e
      (congrArg (fun a ↦ r.app (op ⦋0⦌) a) (hvertex z).symm) he
    exact hw
  exact strictRightSection_unit_bijective
    (ho l) (ho r) hsec (hoUnit η) h₁ h₂ (HomotopyCategory.mk x) (HomotopyCategory.mk y)


end

end HigherToposTheory.CoveringSievePlus

end

/-! ## Universality of the actual cylinder prism -/

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

private theorem homMk_transport {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    (f : Edge a b) (g : Edge a' b') (ha : a' = a) (hb : b = b') (h : f.edge = g.edge) :
    eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk f ≫
      eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk g := by
  subst a' b'
  rw [show f = g from Edge.ext h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]


private theorem strictSection_map_bijective_at {C D : Type u} [Category.{v} C] [Category.{v} D]
    (s : C ⥤ D) (r : D ⥤ C) (hs : s ⋙ r = 𝟭 C) (η : 𝟭 C ⟶ s ⋙ r)
    (x : C) (a : D) (hsa : s.obj x = a) (hax : r.obj a = x)
    (hη : ∀ y : D, Function.Bijective (fun f : s.obj x ⟶ y ↦ η.app x ≫ r.map f))
    (y : D) :
    Function.Bijective (fun f : a ⟶ y ↦ eqToHom hax.symm ≫ r.map f) := by
  subst a
  exact strictSection_map_bijective s r hs η x hη y


private theorem compositeUniversal {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    (p : E ⥤ D) (t : D ⥤ E) (ρ : E ⥤ C) (r : D ⥤ C) (hr : t ⋙ ρ = r)
    (x : C) (z : E) (b : D) (hb : p.obj z = b) (α : x ⟶ ρ.obj z)
    (β : z ⟶ t.obj (p.obj z)) (c : x ⟶ r.obj b)
    (hc : α ≫ ρ.map β ≫ eqToHom (Functor.congr_obj hr (p.obj z)) ≫ r.map (eqToHom hb) = c)
    (y : D)
    (h₁ : Function.Bijective (fun f : p.obj z ⟶ y ↦ β ≫ t.map f))
    (h₂ : Function.Bijective (fun f : z ⟶ t.obj y ↦ α ≫ ρ.map f)) :
    Function.Bijective (fun f : b ⟶ y ↦ c ≫ r.map f) := by
  subst b
  have h : α ≫ ρ.map β ≫ eqToHom (Functor.congr_obj hr (p.obj z)) = c := by
    simpa only [eqToHom_refl, r.map_id (p.obj z), Category.comp_id] using hc
  let j := eqToIso (Functor.congr_obj hr y)
  let τ : t ⋙ ρ ⟶ r := eqToHom hr
  have hn (f : p.obj z ⟶ y) :
      ρ.map (t.map f) ≫ j.hom = eqToHom (Functor.congr_obj hr (p.obj z)) ≫ r.map f := by
    have hh := τ.naturality f
    simp only [τ, eqToHom_app] at hh
    exact hh
  let h₃ := j.homToEquiv (Z := x)
  have hcomp : (fun f : p.obj z ⟶ y ↦ c ≫ r.map f) =
    h₃ ∘ (fun f : z ⟶ t.obj y ↦ α ≫ ρ.map f) ∘ (fun f : p.obj z ⟶ y ↦ β ≫ t.map f) := by
    funext f
    change c ≫ r.map f = (α ≫ ρ.map (β ≫ t.map f)) ≫ j.hom
    rw [Functor.map_comp, Category.assoc, Category.assoc, hn, ← reassoc_of% h]
  rw [hcomp]
  exact h₃.bijective.comp (h₂.comp h₁)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem cylinderPrism_universal {A B D : SSet.{u+1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] [D.Quasicategory]
    (δ : A ⟶ B)
    (hD : ∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (b : K ⟶ D),
      ∃ q : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ q = b ∧ IsColimitDiagram q)
    (H : LeftExtensionCylinder δ ⟶ D) (hH : IsLeftKanExtensionAlong H)
    (y : ((ihom B).obj D) _⦋0⦌) :
    Function.Bijective (fun f : HomotopyCategory.mk
      (functionSpaceVertexEquiv B D (LeftExtensionCylinder.targetIn δ ≫ H)) ⟶
        HomotopyCategory.mk y ↦
      HomotopyCategory.homMk (LeftExtension.ofCylinder H rfl).edge ≫
        (ho ((MonoidalClosed.pre δ).app D)).map f) := by
  let M := LeftExtensionCylinder δ
  let X := (ihom A).obj D
  let Y := (ihom B).obj D
  let E := (ihom M).obj D
  let : X.Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let : Y.Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let : E.Quasicategory := HigherToposTheory.quasicategory_ihom _ _
  let ρ := (MonoidalClosed.pre (LeftExtensionCylinder.sourceIn δ)).app D
  let p := LeftExtensionCylinder.targetRestriction δ D
  let t := LeftExtensionCylinder.diagramRetraction δ D
  let r := (MonoidalClosed.pre δ).app D
  let z := functionSpaceVertexEquiv M D H
  let x := functionSpaceVertexEquiv A D (LeftExtensionCylinder.sourceIn δ ≫ H)
  let x' := functionSpaceVertexEquiv B D (LeftExtensionCylinder.targetIn δ ≫ H)
  have hz : p.app (op ⦋0⦌) z = x' := functionSpaceVertexEquiv_pre _ _
  have hx : ρ.app (op ⦋0⦌) z = x := functionSpaceVertexEquiv_pre _ _
  obtain ⟨s, hsec, hs, hAdj⟩ := exists_cylinderSection_through δ @hD H hH
  change s ≫ ρ = 𝟙 X at hsec
  change s.app (op ⦋0⦌) x = z at hs
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation s ρ).1 hAdj
  have hsecCat : hoFunctor.map s ≫ hoFunctor.map ρ = 𝟙 (hoFunctor.obj X) := by
    rw [← hoFunctor.map_comp, hsec, hoFunctor.map_id]
  have hsec' : ho s ⋙ ho ρ = 𝟭 X.HomotopyCategory := congrArg Cat.Hom.toFunctor hsecCat
  have hsb (b : E.HomotopyCategory) :
      Function.Bijective (fun f : (ho s).obj (HomotopyCategory.mk x) ⟶ b ↦
        (hoUnit η).app (HomotopyCategory.mk x) ≫ (ho ρ).map f) := by
    obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
    have he := hoUnit_app η x
    change Function.Bijective (fun f : HomotopyCategory.mk (s.app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk b ↦ (hoUnit η).app (HomotopyCategory.mk x) ≫ (ho ρ).map f)
    rw [he]
    exact isUnit_bijective η hη x b
  have h₀ := strictSection_map_bijective_at (ho s) (ho ρ) hsec' (hoUnit η)
    (HomotopyCategory.mk x) (HomotopyCategory.mk z)
    (congrArg HomotopyCategory.mk hs) (congrArg HomotopyCategory.mk hx)
    hsb (HomotopyCategory.mk (t.app (op ⦋0⦌) y))
  let unit := contractionUnit (D := D) δ
  let β := (hoUnit unit).app (HomotopyCategory.mk z)
  have h₁ := contractionUnit_hom_bijective (D := D) δ z y
  have hr : t ≫ ρ = r := by
    dsimp only [t, ρ, r, LeftExtensionCylinder.diagramRetraction]
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, LeftExtensionCylinder.sourceIn_retraction]
  let c := (contractionUnit (D := D) δ).component z
  let e := (LeftExtension.ofCylinder H rfl).edge
  have he : (c.map ρ).edge = e.edge := contraction_prism_edge H
  have hfun : ho t ⋙ ho ρ = ho r := congrArg Cat.Hom.toFunctor
    ((hoFunctor.map_comp t ρ).symm.trans (congrArg hoFunctor.map hr))
  let x₀ : X.HomotopyCategory := HomotopyCategory.mk x
  let x₁ : Y.HomotopyCategory := HomotopyCategory.mk x'
  let z₀ : E.HomotopyCategory := HomotopyCategory.mk z
  let ez : (ho p).obj z₀ = x₁ := congrArg HomotopyCategory.mk hz
  let ex : x₀ = (ho ρ).obj z₀ := congrArg HomotopyCategory.mk hx.symm
  let et : (ho ρ).obj ((ho t).obj ((ho p).obj z₀)) = (ho r).obj x₁ :=
    (Functor.congr_obj hfun ((ho p).obj z₀)).trans (congrArg (ho r).obj ez)
  have hEdge :
      eqToHom ex ≫ (ho ρ).map β ≫
        eqToHom (Functor.congr_obj hfun ((ho p).obj z₀)) ≫
        (ho r).map (eqToHom ez) =
      HomotopyCategory.homMk e := by
    have hC : eqToHom ex ≫ HomotopyCategory.homMk (c.map ρ) ≫ eqToHom et =
        HomotopyCategory.homMk e :=
      homMk_transport (c.map ρ) e hx.symm
        ((congrArg (fun k : Y ⟶ X ↦ k.app (op ⦋0⦌) (p.app (op ⦋0⦌) z)) hr).trans
          ((congrArg (r.app (op ⦋0⦌)) hz).trans (functionSpaceVertexEquiv_pre δ _))) he
    have hβ : β = HomotopyCategory.homMk c := hoUnit_app unit z
    rw [hβ, mapHomotopyCategory_map_homMk, eqToHom_map, eqToHom_trans]
    exact hC
  exact compositeUniversal (ho p) (ho t) (ho ρ) (ho r) hfun x₀ z₀ x₁ ez
    (eqToHom ex) β (HomotopyCategory.homMk e) hEdge
    (HomotopyCategory.mk y) h₁ h₀

/-- Universality is expressed for the prism of the actual pointwise cylinder
and the literal restriction on its opposite diagram spaces. -/
private def OppositeProjectionPrismUniversal {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C)
    (H : LeftExtensionCylinder (SSet.opFunctor.map (projectionIndex J)) ⟶ spaces.{u}.op) : Prop :=
  let δ := SSet.opFunctor.map (projectionIndex J)
  ∀ y : ((ihom (coverIndex J).op).obj spaces.{u}.op) _⦋0⦌,
    Function.Bijective (fun f : HomotopyCategory.mk
      (functionSpaceVertexEquiv _ _ (LeftExtensionCylinder.targetIn δ ≫ H)) ⟶
        HomotopyCategory.mk y ↦
      HomotopyCategory.homMk (LeftExtension.ofCylinder H rfl).edge ≫
        (ho ((MonoidalClosed.pre δ).app spaces.{u}.op)).map f)

private theorem projectionRightExtension_oppositeCylinder_universal {C : SSet.{u}}
    [C.Quasicategory] (J : InfinityGrothendieckTopology C) (F : (presheaves (plusSite J)) _⦋0⦌) :
    ∃ H : LeftExtensionCylinder (SSet.opFunctor.map (projectionIndex J)) ⟶ spaces.{u}.op,
      LeftExtensionCylinder.sourceIn _ ≫ H =
        SSet.opFunctor.map (presheaves.vertexEquiv (plusSite J) F) ∧
      LeftExtensionCylinder.targetIn _ ≫ H =
        SSet.opFunctor.map (presheaves.vertexEquiv (covInfinityCat J)
          ((projectionRightExtension J).app (op ⦋0⦌) F)) ∧
      (let : spaces.{u}.Quasicategory := spaces.quasicategory
       let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
       IsLeftKanExtensionAlong H) ∧
      OppositeProjectionPrismUniversal J H := by
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : FunctorToTypes.Small.{u} (plusIndex J) := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (coverIndex J) := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (plusIndex J).op := small_op _
  let : FunctorToTypes.Small.{u} (coverIndex J).op := small_op _
  obtain ⟨H, h₀, h₁, hH⟩ := projectionRightExtension_oppositeCylinder J F
  exact ⟨H, h₀, h₁, hH, cylinderPrism_universal _ @exists_colimitDiagram_spaces_op H hH⟩


end

end HigherToposTheory.CoveringSievePlus

end

/-! ## Comparison of universal arrows -/

section

open CategoryTheory

universe u v

namespace HigherToposTheory.CoveringSievePlus

/-- Uniqueness of two universal arrows with the original arrows as their chosen
representing elements. -/
private theorem compareUniversalArrows {C D : Type u} [Category.{v} C] [Category.{v} D]
    (R : D ⥤ C) {x : C} {y z : D} (c : x ⟶ R.obj y) (ε : x ⟶ R.obj z)
    (hc : ∀ a, Function.Bijective (fun f : y ⟶ a ↦ c ≫ R.map f))
    (hε : ∀ a, Function.Bijective (fun f : z ⟶ a ↦ ε ≫ R.map f)) :
    ∃ e : z ≅ y, ε ≫ R.map e.hom = c := by
  obtain ⟨f, hf⟩ := (hε y).surjective c
  obtain ⟨g, hg⟩ := (hc z).surjective ε
  change ε ≫ R.map f = c at hf
  change c ≫ R.map g = ε at hg
  have h₁ : f ≫ g = 𝟙 z := by
    apply (hε z).injective
    change ε ≫ R.map (f ≫ g) = ε ≫ R.map (𝟙 z)
    rw [Functor.map_comp, ← Category.assoc, hf, hg, R.map_id z, Category.comp_id]
  have h₂ : g ≫ f = 𝟙 y := by
    apply (hc y).injective
    change c ≫ R.map (g ≫ f) = c ≫ R.map (𝟙 y)
    rw [Functor.map_comp, ← Category.assoc, hg, hf, R.map_id y, Category.comp_id]
  exact ⟨⟨f, g, h₁, h₂⟩, hf⟩

end HigherToposTheory.CoveringSievePlus

end

/-! ## Transport through the opposite function spaces -/

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

/-- A strict comparison of restriction functors takes a universal class to a
universal class after the indicated endpoint identification. -/
private theorem universalArrow_map_of_equivalences {C D C' D' : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} C'] [Category.{v} D']
    (R : D ⥤ C) (R' : D' ⥤ C') (A : C ⥤ C') (B : D ⥤ D')
    (hA : A.FullyFaithful) (hB : B.FullyFaithful) (hBs : Function.Surjective B.obj)
    (h : R ⋙ A = B ⋙ R') {x : C} {z : D} (c : x ⟶ R.obj z)
    (hc : ∀ y, Function.Bijective (fun f : z ⟶ y ↦ c ≫ R.map f)) (y' : D') :
    Function.Bijective (fun f : B.obj z ⟶ y' ↦
      (A.map c ≫ eqToHom (Functor.congr_obj h z)) ≫ R'.map f) := by
  obtain ⟨y, rfl⟩ := hBs y'
  let u : (z ⟶ y) → (x ⟶ R.obj y) := fun f ↦ c ≫ R.map f
  let v : (B.obj z ⟶ B.obj y) → (A.obj x ⟶ R'.obj (B.obj y)) := fun f ↦
    (A.map c ≫ eqToHom (Functor.congr_obj h z)) ≫ R'.map f
  let τ : R ⋙ A ⟶ B ⋙ R' := eqToHom h
  let e : A.obj (R.obj y) ≅ R'.obj (B.obj y) := eqToIso (Functor.congr_obj h y)
  let w : (x ⟶ R.obj y) → (A.obj x ⟶ R'.obj (B.obj y)) := fun f ↦ A.map f ≫ e.hom
  have hw : Function.Bijective w := (e.homToEquiv (Z := A.obj x)).bijective.comp (hA.map_bijective _ _)
  have heq : v ∘ B.map = w ∘ u := by
    funext f
    have hn := τ.naturality f
    change A.map (R.map f) ≫ τ.app y = τ.app z ≫ R'.map (B.map f) at hn
    simp only [τ, eqToHom_app] at hn
    change (A.map c ≫ eqToHom (Functor.congr_obj h z)) ≫ R'.map (B.map f) =
      A.map (c ≫ R.map f) ≫ eqToHom (Functor.congr_obj h y)
    rw [Functor.map_comp, Category.assoc, Category.assoc, hn]
  exact (Function.Bijective.of_comp_iff v (hB.map_bijective _ _)).1 (heq.symm ▸ hw.comp (hc y))

end
end HigherToposTheory.CoveringSievePlus

end

/-! ## The literal identity point in the cylinder factorization -/

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CoveringSievePlus

open PointwiseKanExtension

noncomputable section

private abbrev δπ {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :=
  SSet.opFunctor.map (projectionIndex J)

private abbrev comparisonTargetMap {A B : SSet.{u}} (δ : A ⟶ B) :
    (comparisonFactor δ).Z ⟶ B :=
  (comparisonFactor δ).p ≫ targetCoordinate δ

private abbrev comparisonIntervalMap {A B : SSet.{u}} (δ : A ⟶ B) :
    (comparisonFactor δ).Z ⟶ Δ[1] :=
  (comparisonFactor δ).p ≫ (cocartesianIntervalCorrespondence δ).projection

private theorem comparison_targetCoordinate {A B : SSet.{u}} (δ : A ⟶ B) :
    HigherToposTheory.t δ ≫ comparisonTargetMap δ = 𝟙 B := by
  rw [← Category.assoc, target_comp_k, targetInclusion_targetCoordinate]

private abbrev canonicalComma {A B : SSet.{u}} (δ : A ⟶ B) (y : B _⦋0⦌) :=
  relativeLink (HigherToposTheory.s δ)
    (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) y) : Δ[0] ⟶ _)

private def canonicalCommaToOriginal {A B : SSet.{u}} (δ : A ⟶ B) (y : B _⦋0⦌) :
    canonicalComma δ y ⟶ relativeLink δ (SSet.const y : Δ[0] ⟶ B) :=
  linkPostcomp ((source_comp_r δ).trans (Category.id_comp δ).symm)
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      (vertex_congr (comparison_targetCoordinate δ) y)))

private theorem canonicalCommaToOriginal_projection {A B : SSet.{u}} (δ : A ⟶ B)
    (y : B _⦋0⦌) :
    canonicalCommaToOriginal δ y ≫ linkProjection δ (SSet.const y) =
      linkProjection (HigherToposTheory.s δ)
        (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) y)) := by
  rw [canonicalCommaToOriginal, linkPostcomp_projection, Category.comp_id]

private abbrev maximalOpaqueVertex {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :=
  SSet.opObjEquiv.symm (presheafIndex (maximalCoverVertex J x))

private abbrev originalIdentityVertex {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :=
  SSet.opObjEquiv.symm (presheafIndex (identityVertex J x))

private theorem projectionIndex_identityVertex {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    (δπ J).app (op ⦋0⦌) (originalIdentityVertex J x) = maximalOpaqueVertex J x := by
  change SSet.opObjEquiv.symm (presheafIndex ((projection J).app (op ⦋0⦌) (identityVertex J x))) = _
  rw [identityVertex_projection]

private def canonicalIdentityPoint {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    (Δ[0] : SSet.{u+1}) ⟶ canonicalComma (δπ J) (maximalOpaqueVertex J x) := by
  let a := originalIdentityVertex J x
  let δ := δπ J
  refine linkProbe (SSet.const a)
    ((simplicialJoinStdIso 0 0).hom ≫ mixedMap δ a) ?_ ?_
  · rw [← Category.assoc, simplicialJoinStdIso_inl]
    rw [show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
    change stdSimplex.δ 1 ≫ mixedMap δ a = _
    rw [mixedMap_face, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), SSet.const_comp]
  · rw [← Category.assoc, simplicialJoinStdIso_inr]
    rw [show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
    change stdSimplex.δ 0 ≫ mixedMap δ a = _
    rw [mixedMap_face, ite_eq_left rfl]
    change SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) ((δπ J).app (op ⦋0⦌) a)) = _
    dsimp only [a]
    rw [projectionIndex_identityVertex]

private theorem canonicalIdentityPoint_projection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    canonicalIdentityPoint J x ≫ linkProjection (HigherToposTheory.s (δπ J))
        (SSet.const ((HigherToposTheory.t (δπ J)).app (op ⦋0⦌) (maximalOpaqueVertex J x))) =
      SSet.const (originalIdentityVertex J x) :=
by
  unfold canonicalIdentityPoint
  rw [linkProbe_projection]

private theorem canonicalIdentityPoint_evaluation {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌)
    (G : (comparisonFactor (δπ J)).Z ⟶ spaces.{u}.op) :
    simplicialJoinBifunctor.map (canonicalIdentityPoint J x ×ₘ 𝟙 _) ≫
      linkEvaluation (HigherToposTheory.s (δπ J))
        (SSet.const ((HigherToposTheory.t (δπ J)).app (op ⦋0⦌) (maximalOpaqueVertex J x))) ≫ G =
    (simplicialJoinStdIso 0 0).hom ≫
      IntervalCorrespondence.intervalEdge (originalIdentityVertex J x) ≫
        LeftExtensionCylinder.prismIn (δπ J) ≫ HigherToposTheory.j (δπ J) ≫ G := by
  rw [← Category.assoc]
  unfold canonicalIdentityPoint
  rw [linkProbe_evaluation]
  simp only [mixedMap, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The colimit cone in the Book's fixed cylinder factorization restricts
along the mixed identity point to the literal prism edge. -/
private theorem isIso_actualPrism_of_canonicalIdentityPoint {C : SSet.{u}}
    [C.Quasicategory] (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌)
    (H : LeftExtensionCylinder (δπ J) ⟶ spaces.{u}.op)
    (hH : let : spaces.{u}.Quasicategory := spaces.quasicategory
          let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
          IsLeftKanExtensionAlong H)
    (hpoint : IsCofinal (canonicalIdentityPoint J x)) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (IntervalCorrespondence.intervalEdge (originalIdentityVertex J x) ≫
        LeftExtensionCylinder.prismIn (δπ J) ≫ H)))) := by
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let δ := δπ J
  let b := maximalOpaqueVertex J x
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (liftIndex.obj (plusSite J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (liftIndex.obj (covInfinityCat J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : ((plusIndex J).op).Quasicategory := quasicategory_of_iso (doubleOppositeIndexIso (plusSite J))
  let : ((coverIndex J).op).Quasicategory := quasicategory_of_iso (doubleOppositeIndexIso (covInfinityCat J))
  let : Mono (HigherToposTheory.j δ) := (comparisonFactor δ).hi
  have hj : categoricalEquivalences (HigherToposTheory.j δ) :=
    categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalence_of_rlp_monomorphisms (comparisonFactor δ).hp)
      ((comparisonFactor δ).fac.symm ▸ categoricalEquivalences_cylinderComparison δ)
  obtain ⟨G, hG, hKan⟩ := hH.exists_factorization_diagram
    (comparisonIntervalMap δ) (HigherToposTheory.j δ) hj (j_over δ)
  let y := (HigherToposTheory.t δ).app (op ⦋0⦌) b
  have h₁ : HigherToposTheory.s δ ≫ 𝟙 ((comparisonFactor δ).Z) =
      sourceZero δ ≫ LeftKanExtension.zeroFiberInclusion (comparisonIntervalMap δ) := by
    rw [Category.comp_id, sourceZero_inclusion]
  have h₂ : (SSet.const y : Δ[0] ⟶ _) ≫ 𝟙 _ = SSet.yonedaEquiv.symm y := by
    rw [Category.comp_id, SSet.yonedaEquiv_symm_zero]
  let m := linkPostcomp h₁ h₂
  let : (Δ[0] : SSet.{u+1}).Quasicategory := quasicategory_stdSimplex 0
  let : (Δ[1] : SSet.{u+1}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (comparisonIntervalMap δ) :=
    (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u+1} 1)
      (comparisonIntervalMap δ)).2 inferInstance
  let : (LeftKanExtension.zeroFiber (comparisonIntervalMap δ)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (comparisonIntervalMap δ) LeftKanExtension.zeroEndpoint)
  let : (relativeLink (LeftKanExtension.zeroFiberInclusion (comparisonIntervalMap δ))
      (SSet.yonedaEquiv.symm y)).Quasicategory := quasicategory_relativeLink _ _
  have hm := isCofinal_of_categoricalEquivalence m
    (categoricalEquivalences_linkPostcomp h₁ h₂ (categoricalEquivalences_sourceZero δ)
      (categoricalEquivalences.id_mem _))
  have hc := isColimitDiagram_restrict_left (hpoint.comp hm) (hKan y)
  apply isIso_edge_of_point_colimit
  convert hc using 1
  have hp : (canonicalIdentityPoint J x ≫ m) ×ₘ 𝟙 (Δ[0] : SSet.{u+1}) =
      (canonicalIdentityPoint J x ×ₘ 𝟙 _) ≫ (m ×ₘ 𝟙 _) := by
    rw [prod_comp, Category.comp_id]
  rw [hp, Functor.map_comp]
  simp only [LeftKanExtension.zeroFiberCone, Category.assoc, m, linkPostcomp_evaluation_assoc,
    Category.id_comp]
  rw [canonicalIdentityPoint_evaluation, hG]


private theorem map_join_point_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 _) ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 _) := by
  rw [← Functor.map_comp, prod_comp, Category.comp_id]

private theorem identityCommaPoint_evaluation {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map (identityCommaPoint J x ×ₘ 𝟙 _) ≫
      linkEvaluation (projection J) (maximalPoint J x) = SSet.const (maximalCoverVertex J x) := by
  rw [linkEvaluation_on_probe, identityCommaPoint, Category.assoc,
    show maximalFiberToComma J x ≫ pullback.fst _ _ =
      pullback.snd _ _ ≫ actualPointOvercategoryIdentity (maximalCoverVertex J x) from
        pullback.lift_fst _ _ _, ← Category.assoc]
  have ht : SSet.const (identityFiberVertex J x) ≫
      pullback.snd (projection J) (maximalPoint J x) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [ht, Category.id_comp, actualPointOvercategoryIdentity_evaluation]

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeIdentityCommaPoint_evaluation {C : SSet.{u}}
    [C.Quasicategory] (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    simplicialJoinBifunctor.map (oppositeIdentityCommaPoint J x ×ₘ 𝟙 _) ≫
      linkEvaluation (δπ J) (oppositeCoverPoint J x) = SSet.const (maximalOpaqueVertex J x) := by
  let t := identityCommaPoint J x
  let a := IndAmbient.liftComma.{u, u+1} (projection J) (maximalCoverVertex J x)
  have hpoint : (SSet.const (liftedIdentityCommaVertex J x) : Δ[0] ⟶ _) =
      (uliftStdIso.{u, u+1} ⦋0⦌).inv ≫ liftIndex.map t ≫ a := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  dsimp only [oppositeIdentityCommaPoint]
  rw [hpoint, map_join_point_comp, Category.assoc, liftedToOppositeComma, linkPostcomp_evaluation]
  simp only [map_join_point_comp, Category.assoc]
  dsimp only [a, t]
  rw [IndAmbient.liftComma_evaluation_assoc, IndAmbient.liftCone_naturality_assoc,
    identityCommaPoint_evaluation]
  change simplicialJoinBifunctor.map ((uliftStdIso.{u, u+1} ⦋0⦌).inv ×ₘ 𝟙 _) ≫
    IndAmbient.liftCone.{u, u+1} (SSet.const (maximalCoverVertex J x)) ≫
      (doubleOppositeIndexIso (covInfinityCat J)).inv = _
  rw [IndAmbient.liftCone, ← Category.assoc (simplicialJoinBifunctor.map _) _]
  have h : IndAmbient.lift.map (SSet.const (maximalCoverVertex J x) :
        simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ _) ≫
      (doubleOppositeIndexIso (covInfinityCat J)).inv =
      SSet.const (maximalOpaqueVertex J x) := by
    ext n z
    rfl
  simp only [Category.assoc, h, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalIdentityPoint_toOriginal {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    canonicalIdentityPoint J x ≫ canonicalCommaToOriginal (δπ J) (maximalOpaqueVertex J x) =
      oppositeIdentityCommaPoint J x := by
  apply link_hom_ext
  · rw [Category.assoc, canonicalCommaToOriginal_projection,
      canonicalIdentityPoint_projection, oppositeIdentityCommaPoint_projection]
  · rw [map_join_point_comp, Category.assoc, canonicalCommaToOriginal,
      linkPostcomp_evaluation, oppositeIdentityCommaPoint_evaluation]
    rw [← Category.assoc]
    unfold canonicalIdentityPoint
    rw [linkProbe_evaluation, Category.assoc, mixedMap_comp_r, projectionIndex_identityVertex,
      SSet.comp_const]


private abbrev RightMap := @LeanFormalizations.Quasicategories.rightMappingSpace

set_option backward.isDefEq.respectTransparency false in
private theorem sharedLinkFiberIso_join {A B : SSet.{u}} (i : A ⟶ B) (b : B _⦋0⦌)
    (a : A _⦋0⦌) :
    let v : (Δ[0] : SSet.{u}) ⟶ A := SSet.const a
    let w : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
    let p := linkProjection i w
    let E := sharedLinkFiberIso i w v (SSet.const_comp a i)
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
      (pullback p v) (i.app (op ⦋0⦌) a) b E.hom).val =
    simplicialJoinBifunctor.map (pullback.fst p v ×ₘ 𝟙 _) ≫ linkEvaluation i w := by
  dsimp only
  rw [linkEvaluation_on_probe]
  change (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
      (Δ[0] : SSet.{u})).homEquiv _ (Under.mk (SSet.const b))).symm
    ((sharedLinkFiberIso i (SSet.const b) (SSet.const a) (SSet.const_comp a i)).hom ≫
      pullback.fst _ _)).right = _
  rw [sharedLinkFiberIso_fst, ← Category.assoc, simplicialOvercategoryIsoShared_homEquiv]

private abbrev canonicalCommaOver {A B : SSet.{u}} (δ : A ⟶ B) (b : B _⦋0⦌) :
    Over.mk (linkProjection (HigherToposTheory.s δ)
      (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : Δ[0] ⟶ _)) ⟶
      Over.mk (linkProjection δ (SSet.const b : Δ[0] ⟶ B)) :=
  Over.homMk (canonicalCommaToOriginal δ b) (canonicalCommaToOriginal_projection δ b)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem canonicalCommaOver_pointwise
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (δ : A ⟶ B) (b : B _⦋0⦌) :
    RightFibrationPointwiseEquivalence (canonicalCommaOver δ b) := by
  let c := (HigherToposTheory.t δ).app (op ⦋0⦌) b
  let p := linkProjection (HigherToposTheory.s δ) (SSet.const c : Δ[0] ⟶ _)
  let q := linkProjection δ (SSet.const b : Δ[0] ⟶ _)
  let f := canonicalCommaToOriginal δ b
  let hf := canonicalCommaToOriginal_projection δ b
  have hp : rightFibrations p := rightFibrations_linkProjection _ _
  have hq : rightFibrations q := rightFibrations_linkProjection _ _
  intro v
  obtain ⟨a, rfl⟩ : ∃ a : A _⦋0⦌, SSet.const a = v := ⟨_, const_eq v⟩
  let v : (Δ[0] : SSet.{u}) ⟶ A := SSet.const a
  let a' := (HigherToposTheory.s δ).app (op ⦋0⦌) a
  let s := comparisonTargetMap δ
  have hs : s.app (op ⦋0⦌) a' = δ.app (op ⦋0⦌) a :=
    vertex_congr (source_comp_r δ) a
  have ht : s.app (op ⦋0⦌) c = b := vertex_congr (comparison_targetCoordinate δ) b
  let e := sharedLinkFiberIso (HigherToposTheory.s δ) (SSet.const c : Δ[0] ⟶ _) v
    (SSet.const_comp a (HigherToposTheory.s δ))
  let e' := sharedLinkFiberIso δ (SSet.const b : Δ[0] ⟶ _) v (SSet.const_comp a δ)
  let n := vertexFiberMap p q f hf v
  let k := rightMappingSpaceMapTo s a' c hs ht
  have hcomp : n ≫ e'.hom = e.hom ≫ k := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
      (pullback p v) (δ.app (op ⦋0⦌) a) b).injective
    apply Subtype.ext
    have h₁ := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality
      (δ.app (op ⦋0⦌) a) b n e'.hom
    have h₂ := rightMappingSpaceMapTo_homEquiv s a' c hs ht e.hom
    change _ = (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
      (pullback p v) (δ.app (op ⦋0⦌) a) b (e.hom ≫ rightMappingSpaceMapTo s a' c hs ht)).val
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    dsimp only [e, e']
    rw [sharedLinkFiberIso_join, sharedLinkFiberIso_join]
    change simplicialJoinBifunctor.map (n ×ₘ 𝟙 _) ≫
      simplicialJoinBifunctor.map (pullback.fst q v ×ₘ 𝟙 _) ≫
        linkEvaluation δ (SSet.const b) = _
    rw [← Category.assoc, ← map_join_point_comp, show n ≫ pullback.fst q v = pullback.fst p v ≫ f from pullback.lift_fst _ _ _,
      map_join_point_comp, Category.assoc]
    dsimp only [f, canonicalCommaToOriginal]
    rw [linkPostcomp_evaluation, Category.assoc]
  have hk : IsIso (toKanHomotopyCategory.map k) := by
    change IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap s a' c ≫
        eqToHom (congrArg₂ RightMap hs ht)))
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' (isIso_H_map_rightMappingSpace_r_mixed δ a b) inferInstance
  have hn : IsIso (toKanHomotopyCategory.map n) := by
    have he := congrArg toKanHomotopyCategory.map hcomp
    simp only [Functor.map_comp] at he
    have : IsIso (toKanHomotopyCategory.map n ≫ toKanHomotopyCategory.map e'.hom) :=
      he.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map e'.hom)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback p v).KanComplex := kanComplex_pullback_of_rightFibrations _ hp _
  let : (pullback q v).KanComplex := kanComplex_pullback_of_rightFibrations _ hq _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan n).1 hn

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCommaToOriginal_categoricalEquivalence
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (δ : A ⟶ B) (b : B _⦋0⦌) :
    categoricalEquivalences (canonicalCommaToOriginal δ b) := by
  let p := linkProjection (HigherToposTheory.s δ)
    (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : Δ[0] ⟶ _)
  let q := linkProjection δ (SSet.const b : Δ[0] ⟶ B)
  let m : Over.mk p ⟶ Over.mk q := canonicalCommaOver δ b
  have hp : rightFibrations p := rightFibrations_linkProjection _ _
  have hq : rightFibrations q := rightFibrations_linkProjection _ _
  let c₀ := constantOver m
  let s₀ := mapToSource m
  let t₀ := mapToTarget m
  have hs₀ := categoricalEquivalence_of_rlp_monomorphisms (pathToSource_rlp_monos m hq)
  have ht₀ := categoricalEquivalence_of_rlp_monomorphisms (pathToTarget_rlp_monos m hp hq (canonicalCommaOver_pointwise δ b))
  have hcs : c₀.left ≫ s₀.left = 𝟙 _ :=
    congrArg (fun g : Over.mk p ⟶ Over.mk p ↦ g.left) (constantOver_comp_toSource m)
  have hct : c₀.left ≫ t₀.left = canonicalCommaToOriginal δ b :=
    congrArg (fun g : Over.mk p ⟶ Over.mk q ↦ g.left) (constantOver_comp_toTarget m)
  have hc₀ : categoricalEquivalences c₀.left :=
    categoricalEquivalences.of_postcomp _ _ hs₀ (hcs.symm ▸ categoricalEquivalences.id_mem _)
  rw [← hct]
  exact categoricalEquivalences.comp_mem _ _ hc₀ ht₀


set_option backward.isDefEq.respectTransparency false in
private theorem canonicalIdentityPoint_isCofinal {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    IsCofinal (canonicalIdentityPoint J x) := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (liftIndex.obj (plusSite J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (liftIndex.obj (covInfinityCat J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (plusIndex J).op.Quasicategory := quasicategory_of_iso (doubleOppositeIndexIso (plusSite J))
  let : (coverIndex J).op.Quasicategory := quasicategory_of_iso (doubleOppositeIndexIso (covInfinityCat J))
  let δ := δπ J
  let b := maximalOpaqueVertex J x
  let m := canonicalCommaToOriginal δ b
  have hm : categoricalEquivalences m := by
    change categoricalEquivalences (canonicalCommaToOriginal (δπ J) (maximalOpaqueVertex J x))
    rw [← projectionIndex_identityVertex]
    exact canonicalCommaToOriginal_categoricalEquivalence δ (δ.app (op ⦋0⦌) (originalIdentityVertex J x))
  apply (isCofinal_comp_iff_of_isCategoricalEquivalence (canonicalIdentityPoint J x)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences m).2 hm)).1
  rw [canonicalIdentityPoint_toOriginal]
  exact oppositeIdentityCommaPoint_isCofinal J x

/-- The actual prism on the pointwise cylinder evaluates to an isomorphism
at the original identity arrow. -/
private theorem isIso_actualPrism_at_identity {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌)
    (H : LeftExtensionCylinder (δπ J) ⟶ spaces.{u}.op)
    (hH : let : spaces.{u}.Quasicategory := spaces.quasicategory
          let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
          IsLeftKanExtensionAlong H) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (IntervalCorrespondence.intervalEdge (originalIdentityVertex J x) ≫
        LeftExtensionCylinder.prismIn (δπ J) ≫ H)))) :=
  isIso_actualPrism_of_canonicalIdentityPoint J x H hH (canonicalIdentityPoint_isCofinal J x)


end

end HigherToposTheory.CoveringSievePlus

end

/-! ## The chosen counit and the opposite prism -/

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem counit_oppositeComponent {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves (plusSite J)) _⦋0⦌)
    (η : AdjunctionUnitTransformation (SSet.opFunctor.map (projectionRightExtension J))
        (SSet.opFunctor.map (projectionRestriction J)))
    (hη : (projectionAdjunctionCounit J).h =
        ((SSet.opFunctorCompOpFunctorIso.app (presheaves (plusSite J))).inv ▷
          (Δ[1] : SSet.{u+1})) ≫
          (LeanFormalizations.Quasicategories.homotopyUnderOpposite η).h ≫
          (SSet.opFunctorCompOpFunctorIso.app (presheaves (plusSite J))).hom) :
    (opEdge (counitEdge J F)).edge = (η.component (SSet.opObjEquiv.symm F)).edge := by
  let P := presheaves (plusSite J)
  let e := SSet.opFunctorCompOpFunctorIso.app P
  have hp :
      (β_ P.op.op (Δ[1] : SSet.{u+1})).hom ≫ (cylinderReverse P.op).hom ≫
        SSet.opFunctor.map (β_ P.op (Δ[1] : SSet.{u+1})).inv =
      (LeftExtensionCylinder.oppositePrismIso P.op).inv := by
    apply (cancel_mono (LeftExtensionCylinder.oppositePrismIso P.op).hom).1
    rw [Iso.inv_hom_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, opPrismIso_fst, Category.id_comp]
      rfl
    · simp only [Category.assoc, opPrismIso_snd, Category.id_comp]
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro p
      change ((stdSimplex.opIso ⦋1⦌).inv ≫ (stdSimplex.opIso ⦋1⦌).hom).app n p.2 = p.2
      rw [Iso.inv_hom_id]
      rfl
  have hopp : (LeanFormalizations.Quasicategories.homotopyUnderOpposite η).h =
      (LeftExtensionCylinder.oppositePrismIso P.op).inv ≫ SSet.opFunctor.map η.h := by
    dsimp only [LeanFormalizations.Quasicategories.homotopyUnderOpposite]
    rw [Functor.map_comp, ← hp]
    simp only [Category.assoc]
    rfl
  have hx : e.inv.app (op ⦋0⦌) F = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm F) := rfl
  have he : IntervalCorrespondence.intervalEdge F ≫ (e.inv ▷ (Δ[1] : SSet.{u+1})) =
      IntervalCorrespondence.intervalEdge (e.inv.app (op ⦋0⦌) F) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_whiskerRight,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      rfl
    · simp [IntervalCorrespondence.intervalEdge]
  have hcomp : SSet.yonedaEquiv.symm (counitEdge J F).edge =
      opEdgeMap (SSet.yonedaEquiv.symm (η.component (SSet.opObjEquiv.symm F)).edge) ≫ e.hom := by
    rw [simplicialHomotopy_component_yoneda, hη, ← Category.assoc, he, hx, hopp,
      AdjunctionUnitTransformation.component_yoneda, opEdgeMap_comp, ← opPrismIso_edge,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc]
  apply SSet.opObjEquiv.injective
  rw [opEdge_edge, Equiv.apply_symm_apply, ← Equiv.apply_symm_apply SSet.yonedaEquiv (counitEdge J F).edge,
    hcomp, SSet.yonedaEquiv_comp]
  have hy := LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap
    (SSet.yonedaEquiv.symm (η.component (SSet.opObjEquiv.symm F)).edge)
  have hh : SSet.yonedaEquiv (opEdgeMap
      (SSet.yonedaEquiv.symm (η.component (SSet.opObjEquiv.symm F)).edge)) =
      SSet.opObjEquiv.symm (η.component (SSet.opObjEquiv.symm F)).edge :=
    hy.trans (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _))
  rw [hh]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem presheafOpIso_edge {A D : SSet.{u+1}} {f g : ((ihom A).obj D) _⦋0⦌}
    (e : Edge f g) :
    uncurry (SSet.yonedaEquiv.symm
      ((opEdge e).map (functionSpaceOpIso A D).hom).edge) =
    (LeftExtensionCylinder.oppositePrismIso A).inv ≫
      SSet.opFunctor.map (uncurry (SSet.yonedaEquiv.symm e.edge)) := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, opEdge_edge]
  have hy := LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap
    (SSet.yonedaEquiv.symm e.edge)
  have hy' : SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm e.edge) =
    opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (hy.trans (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _))).symm
  rw [hy', opEdgeMap]
  change uncurry (((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
    (SSet.yonedaEquiv.symm e.edge : Δ[1] ⟶ (ihom A).obj D)) ≫
      (functionSpaceOpIso A D).hom) = _
  rw [Category.assoc, uncurry_natural_left, functionSpaceOpIso_uncurry]
  rw [← Category.assoc]
  congr 1
  rw [LeftExtensionCylinder.oppositePrismIso, Iso.trans_inv, tensorIso_inv,
    Iso.refl_inv, MonoidalCategory.id_tensorHom]
  congr 1
  apply (cancel_mono (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A
    (Δ[1] : SSet.{u+1})).hom).1
  exact (IsIso.inv_hom_id _).trans (Iso.inv_hom_id _).symm

end

end HigherToposTheory.CoveringSievePlus

end

/-! ## The evaluated mate at the original identity arrow -/

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

private theorem evaluatedFunctionEdge {A D : SSet.{u}} {f g : ((ihom A).obj D) _⦋0⦌}
    (e : Edge f g) (a : A _⦋0⦌) :
    SSet.yonedaEquiv.symm (e.map (evalAtVertex a D)).edge =
      IntervalCorrespondence.intervalEdge a ≫ uncurry (SSet.yonedaEquiv.symm e.edge) := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact comp_evalAtVertex a _

set_option backward.isDefEq.respectTransparency false in
private theorem projectionPrism_evaluatedEdge {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C)
    (H : LeftExtensionCylinder (δπ J) ⟶ spaces.{u}.op) (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (((LeftExtension.ofCylinder H rfl).edge).map
      (evalAtVertex (originalIdentityVertex J x) spaces.{u}.op)).edge =
    IntervalCorrespondence.intervalEdge (originalIdentityVertex J x) ≫
      LeftExtensionCylinder.prismIn (δπ J) ≫ H := by
  rw [evaluatedFunctionEdge, LeftExtension.ofCylinder_edge, Equiv.symm_apply_apply,
    uncurry_curry]

set_option backward.isDefEq.respectTransparency false in
private theorem chosenPrism_evaluatedEdge {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C)
    (F : (presheaves (plusSite J)) _⦋0⦌)
    (η : AdjunctionUnitTransformation (SSet.opFunctor.map (projectionRightExtension J))
        (SSet.opFunctor.map (projectionRestriction J)))
    (hη : (projectionAdjunctionCounit J).h =
        ((SSet.opFunctorCompOpFunctorIso.app (presheaves (plusSite J))).inv ▷
          (Δ[1] : SSet.{u+1})) ≫
          (LeanFormalizations.Quasicategories.homotopyUnderOpposite η).h ≫
          (SSet.opFunctorCompOpFunctorIso.app (presheaves (plusSite J))).hom)
    (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm ((((η.component (SSet.opObjEquiv.symm F)).map
        (functionSpaceOpIso (plusIndex J) spaces.{u}).hom).map
          (evalAtVertex (originalIdentityVertex J x) spaces.{u}.op)).edge) =
      LeanFormalizations.Quasicategories.opEdgeMap
        (SSet.yonedaEquiv.symm (evaluatedCounit J F x).edge) := by
  rw [evaluatedFunctionEdge]
  have he := counit_oppositeComponent J F η hη
  have hPrism : uncurry (SSet.yonedaEquiv.symm ((η.component (SSet.opObjEquiv.symm F)).map
        (functionSpaceOpIso (plusIndex J) spaces.{u}).hom).edge) = oppositeCounitPrism J F := by
    rw [Edge.map_edge, ← he, ← Edge.map_edge, presheafOpIso_edge, oppositeCounitPrism,
      simplicialHomotopy_component_yoneda]
  rw [hPrism]
  exact oppositeCounitPrism_evaluation J F x

private theorem universalArrow_change_source {C D : Type u} [Category C] [Category D]
    (R : D ⥤ C) {x x' : C} (h : x' = x) {z : D} (c : x ⟶ R.obj z)
    (hc : ∀ y, Function.Bijective (fun f : z ⟶ y ↦ c ≫ R.map f)) (y : D) :
    Function.Bijective (fun f : z ⟶ y ↦ (eqToHom h ≫ c) ≫ R.map f) := by
  subst x'
  simpa using hc y


private def mapHomotopyCategory_fullyFaithful_of_iso {A B : SSet.{u}} (e : A ≅ B) :
    (ho e.hom).FullyFaithful :=
  (Cat.equivOfIso (hoFunctor.mapIso e)).fullyFaithfulFunctor

private theorem mapHomotopyCategory_obj_surjective_of_iso {A B : SSet.{u}} (e : A ≅ B) :
    Function.Surjective (ho e.hom).obj := by
  intro y
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  refine ⟨HomotopyCategory.mk (e.inv.app (op ⦋0⦌) y), ?_⟩
  exact congrArg HomotopyCategory.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) y)

set_option backward.isDefEq.respectTransparency false in
private theorem universalUnit_map {A B A' B' : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (eA : A ≅ A') (eB : B ≅ B') (R' : B' ⟶ A')
    (h : ho R ⋙ ho eA.hom = ho eB.hom ⋙ ho R')
    (x : A _⦋0⦌) (y : B'.HomotopyCategory) :
    Function.Bijective (fun k : (ho eB.hom).obj (HomotopyCategory.mk (L.app (op ⦋0⦌) x)) ⟶ y ↦
      (HomotopyCategory.homMk ((η.component x).map eA.hom) ≫
        eqToHom (Functor.congr_obj h (HomotopyCategory.mk (L.app (op ⦋0⦌) x)))) ≫
        (ho R').map k) := by
  have hₓ (z : B.HomotopyCategory) :
      Function.Bijective (fun k : HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ z ↦
        HomotopyCategory.homMk (η.component x) ≫ (ho R).map k) := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact isUnit_bijective η hη x z
  let v := HomotopyCategory.mk (X := B) (L.app (op ⦋0⦌) x)
  let u := HomotopyCategory.mk (X := A) x
  let c : u ⟶ (ho R).obj v := HomotopyCategory.homMk (η.component x)
  exact universalArrow_map_of_equivalences (ho R) (ho R') (ho eA.hom) (ho eB.hom)
    (mapHomotopyCategory_fullyFaithful_of_iso eA) (mapHomotopyCategory_fullyFaithful_of_iso eB)
    (mapHomotopyCategory_obj_surjective_of_iso eB) h c hₓ y

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem evaluatedCounit_isIso {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves (plusSite J)) _⦋0⦌)
    (x : C _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (evaluatedCounit J F x)) := by
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let X := presheaves (plusSite J)
  let Y := presheaves (covInfinityCat J)
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : Y.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let A := plusIndex J
  let B := coverIndex J
  let D := spaces.{u}
  let δ := δπ J
  let R := SSet.opFunctor.map (projectionRestriction J)
  let R' := (MonoidalClosed.pre δ).app D.op
  let X' := (ihom A.op).obj D.op
  let Y' := (ihom B.op).obj D.op
  let E := functionSpaceOpIso A D
  let V := functionSpaceOpIso B D
  let f := SSet.opObjEquiv (X := X).symm F
  let g := (SSet.opFunctor.map (projectionRightExtension J)).app (op ⦋0⦌) f
  obtain ⟨η, hη, heq⟩ := projectionAdjunctionCounit_oppositeUnit J
  obtain ⟨H, h₀, h₁, hH, hu⟩ := projectionRightExtension_oppositeCylinder_universal J F
  let e := (LeftExtension.ofCylinder H rfl).edge
  let w := functionSpaceVertexEquiv A.op D.op (LeftExtensionCylinder.sourceIn δ ≫ H)
  let z := functionSpaceVertexEquiv B.op D.op (LeftExtensionCylinder.targetIn δ ≫ H)
  have hw : w = E.hom.app (op ⦋0⦌) f := by
    dsimp only [w, A, D]
    rw [h₀, ← functionSpaceOpIso_vertex]
    congr 2
    exact functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _ |>.symm.trans
      ((presheaves.vertexEquiv (plusSite J)).symm_apply_apply F)
  let c : HomotopyCategory.mk w ⟶ (ho R').obj (HomotopyCategory.mk z) :=
    HomotopyCategory.homMk e
  let ε := (η.component f).map E.hom
  let EE := ho E.hom
  let VV := ho V.hom
  have hR : R ≫ E.hom = V.hom ≫ R' := functionSpaceOpIso_pre (projectionIndex J)
  have hCat : hoFunctor.map R ≫ hoFunctor.map E.hom = hoFunctor.map V.hom ≫ hoFunctor.map R' := by
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, hR]
  have hr : ho R ⋙ EE = VV ⋙ ho R' := congrArg Cat.Hom.toFunctor hCat
  let j := eqToHom (Functor.congr_obj hr (HomotopyCategory.mk g))
  let i := eqToHom (congrArg HomotopyCategory.mk hw)
  let ε' : HomotopyCategory.mk w ⟶ (ho R').obj (VV.obj (HomotopyCategory.mk g)) :=
    i ≫ (HomotopyCategory.homMk ε ≫ j)
  have hε (y : Y'.HomotopyCategory) :
      Function.Bijective (fun k : VV.obj (HomotopyCategory.mk g) ⟶ y ↦ ε' ≫ (ho R').map k) := by
    have hU := universalUnit_map η hη E V R' hr f
    exact universalArrow_change_source _ (congrArg HomotopyCategory.mk hw) _ hU y
  have hc : ∀ y, Function.Bijective (fun k : HomotopyCategory.mk z ⟶ y ↦
      c ≫ (ho R').map k) := by
    intro y
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact hu y
  obtain ⟨a, ha⟩ := compareUniversalArrows (ho R') c ε' hc hε
  let q := ho (evalAtVertex (originalIdentityVertex J x) D.op)
  have hcEval : IsIso (q.map c) := by
    change IsIso (HomotopyCategory.homMk (e.map (evalAtVertex (originalIdentityVertex J x) D.op)))
    have hp := congrArg (SSet.yonedaEquiv (X := spaces.{u}.op) (n := ⦋1⦌))
      (projectionPrism_evaluatedEdge J H x)
    rw [Equiv.apply_symm_apply] at hp
    exact (isIso_homMk_iff_of_edge_eq _ _ hp).2 (isIso_actualPrism_at_identity J x H hH)
  have heval : q.map ε' ≫ (ho R' ⋙ q).map a.hom = q.map c := by
    have h := congrArg q.map ha
    rw [Functor.map_comp] at h
    exact h
  have hεEval : IsIso (q.map ε') := by
    let : IsIso (q.map c) := hcEval
    let : IsIso (q.map ε' ≫ (ho R' ⋙ q).map a.hom) := heval.symm ▸ hcEval
    exact IsIso.of_isIso_comp_right _ ((ho R' ⋙ q).map a.hom)
  have hEps : IsIso (q.map (HomotopyCategory.homMk ε)) := by
    change IsIso (q.map (i ≫ HomotopyCategory.homMk ε ≫ j)) at hεEval
    rw [Functor.map_comp, Functor.map_comp] at hεEval
    let : IsIso (q.map i) := q.map_isIso _
    let : IsIso (q.map j) := q.map_isIso _
    let : IsIso (q.map i ≫ q.map (HomotopyCategory.homMk ε) ≫ q.map j) := hεEval
    have : IsIso (q.map (HomotopyCategory.homMk ε) ≫ q.map j) :=
      IsIso.of_isIso_comp_left (q.map i) _
    exact IsIso.of_isIso_comp_right _ (q.map j)
  apply isIso_of_isIso_opEdge
  apply (isIso_homMk_iff_of_edge_eq _ _ ?_).1 hEps
  have h1 := congrArg SSet.yonedaEquiv (chosenPrism_evaluatedEdge J F η heq x)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap
    (SSet.yonedaEquiv.symm (evaluatedCounit J F x).edge)
  rw [Equiv.apply_symm_apply] at h2
  exact h1.trans h2

/-- At every presheaf, the covering-sieve comparison restricted to the
literal maximal covers is invertible, by the actual pointwise cylinder and
the chosen projection counit. -/
public theorem maximalCoverComparison_isIso {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves C) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (Edge.ofSimplicialObjectHomotopy
      (maximalCoverComparison J).toSimplicialObjectHomotopy F)) :=
  maximalCoverComparison_isIso_of_counit_evaluation J F
    (fun x ↦ evaluatedCounit_isIso J ((sourceRestriction J).app (op ⦋0⦌) F) x)


end

end HigherToposTheory.CoveringSievePlus

end
