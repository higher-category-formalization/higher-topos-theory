module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionComparison
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Accessible localization functors and presentability of accessible localizations

Formalization of:

- **HTT Proposition 5.5.1.2** (April 9, 2017, printed pp. 458–459, PDF pp. 476–477): for an
  accessible quasicategory `C : SSet.{u + 1}` and a localization endofunctor `L : C ⟶ C`
  satisfying the equivalent conditions of HTT Proposition 5.2.7.4 (`IsLocalizationEndofunctor L`),
  the following three conditions are equivalent (`accessibleLocalization_tfae`):
  1. The essential image `essentialImageSubcategory L` is accessible (`IsAccessibleQuasicategory`).
  2. There exist an accessible quasicategory `D : SSet.{u + 1}` and a localization adjunction
     `f : C ⟶ D ⊣ g : D ⟶ C` (`IsQuasicategoryLeftAdjoint f g`, `SimplicialMap.IsFullyFaithful g`)
     with `NaturallyEquivalent (f ≫ g) L`.
  3. The functor `L : C ⟶ C` is accessible (`∃ κ : Cardinal.{u}, IsSmallKappaContinuous L κ`).
- **HTT Remark 5.5.1.6** (printed p. 460, PDF p. 478): every accessible localization of a
  presentable quasicategory is presentable (`IsPresentableQuasicategory.of_isLocalizationFunctor`,
  `IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous`, and
  `IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous`).

Accessibility is `IsAccessibleQuasicategory`, the compact-generation form of HTT Proposition
5.4.2.2(3) with local smallness. `Chapter6/LiteralAccessibility` states both results with HTT
Definition 5.4.2.1.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Natural equivalence, homotopy, and `κ`-continuity utilities -/

private theorem fst_comp_ι₀ {C : SSet.{u}} :
    fst C (Δ[0] : SSet.{u}) ≫ SSet.ι₀ = C ◁ stdSimplex.δ (1 : Fin 2) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀]
  · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem fst_comp_ι₁ {C : SSet.{u}} :
    fst C (Δ[0] : SSet.{u}) ≫ SSet.ι₁ = C ◁ stdSimplex.δ (0 : Fin 2) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁]
  · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem functionSpaceVertexEquiv_eq_yoneda {C D : SSet.{u}} (f : C ⟶ D) :
    SSet.functionSpaceVertexEquiv C D f = SSet.yonedaEquiv (curry (fst C (Δ[0] : SSet.{u}) ≫ f)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_curry]
  change uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv C D f)) = fst C Δ[0] ≫ f
  have h := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
  rw [show (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
  exact h

private theorem curry_cylinder_src {C D : SSet.{u}} (H : C ⊗ Δ[1] ⟶ D) :
    ((ihom C).obj D).δ (1 : Fin 2) (SSet.yonedaEquiv (curry H)) =
      SSet.functionSpaceVertexEquiv C D (SSet.ι₀ ≫ H) := by
  rw [functionSpaceVertexEquiv_eq_yoneda, ← Category.assoc, fst_comp_ι₀,
    ← stdSimplex.yonedaEquiv_δ_comp, curry_natural_left]

private theorem curry_cylinder_tgt {C D : SSet.{u}} (H : C ⊗ Δ[1] ⟶ D) :
    ((ihom C).obj D).δ (0 : Fin 2) (SSet.yonedaEquiv (curry H)) =
      SSet.functionSpaceVertexEquiv C D (SSet.ι₁ ≫ H) := by
  rw [functionSpaceVertexEquiv_eq_yoneda, ← Category.assoc, fst_comp_ι₁,
    ← stdSimplex.yonedaEquiv_δ_comp, curry_natural_left]

private theorem areHomotopic_of_isEquivalenceCylinder {C D : SSet.{u}} [D.Quasicategory]
    (H : C ⊗ Δ[1] ⟶ D) (hH : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H) :
    AreHomotopic (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let e : Edge (SSet.functionSpaceVertexEquiv C D (SSet.ι₀ ≫ H))
      (SSet.functionSpaceVertexEquiv C D (SSet.ι₁ ≫ H)) :=
    Edge.mk (SSet.yonedaEquiv (curry H)) (curry_cylinder_src H) (curry_cylinder_tgt H)
  have heIso : IsIso (SSet.HomotopyCategory.homMk e) := by
    have hInv := (isIso_homMk_iff_nonempty_invStruct _).1 hH
    exact (isIso_homMk_iff_nonempty_invStruct e).2 (hInv.map fun I ↦ I.ofEq rfl)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (Quotient.sound ⟨@asIso _ _ _ _ _ heIso⟩)

/-- Two functors into a quasicategory are naturally equivalent if and only if they are homotopic
in the functor quasicategory. -/
theorem naturallyEquivalent_iff_areHomotopic {C D : SSet.{u}} [D.Quasicategory]
    (f g : C ⟶ D) : NaturallyEquivalent f g ↔ AreHomotopic f g := by
  constructor
  · rintro ⟨H, h₀, h₁, hInv⟩
    have hEqCyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H :=
      (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).2 fun c ↦
        (isIso_homMk_iff_nonempty_invStruct _).2 (hInv c)
    rw [← h₀, ← h₁]
    exact areHomotopic_of_isEquivalenceCylinder H hEqCyl
  · intro h
    let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
    obtain ⟨iso⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
    have heIso : IsIso (SSet.HomotopyCategory.homMk e) :=
      he.symm ▸ inferInstanceAs (IsIso iso.hom)
    let H : C ⊗ Δ[1] ⟶ D := uncurry (SSet.yonedaEquiv.symm e.edge)
    have hCurry : curry H = SSet.yonedaEquiv.symm e.edge := curry_uncurry _
    have hH₀ : SSet.ι₀ ≫ H = f := by
      apply (SSet.functionSpaceVertexEquiv C D).injective
      rw [← curry_cylinder_src H, hCurry, Equiv.apply_symm_apply]
      exact e.src_eq
    have hH₁ : SSet.ι₁ ≫ H = g := by
      apply (SSet.functionSpaceVertexEquiv C D).injective
      rw [← curry_cylinder_tgt H, hCurry, Equiv.apply_symm_apply]
      exact e.tgt_eq
    have hEqCyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
      unfold EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      rw [hCurry, Equiv.apply_symm_apply]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (((isIso_homMk_iff_nonempty_invStruct e).1 heIso).map fun I ↦ I.ofEq rfl)
    refine ⟨H, hH₀, hH₁, fun c ↦ ?_⟩
    exact (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hEqCyl c)

/-- A `κ`-continuous functor is `τ`-continuous for every larger regular cardinal `τ ≥ κ`. -/
private theorem IsSmallKappaContinuous.of_le {C D : SSet.{u}} {F : C ⟶ D} {κ τ : Cardinal.{v}}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hτ : τ.IsRegular) (hκτ : κ ≤ τ) :
    IsSmallKappaContinuous.{u, v, w} F τ :=
  ⟨hF.domain.of_le hτ hκτ, hF.codomain, fun hK c hc ↦
    hF.preserves_colimit (hK.of_le hF.domain.isRegular hκτ) c hc⟩

/-- `κ`-continuity is invariant under homotopy of functors. -/
private theorem IsSmallKappaContinuous.of_areHomotopic {C D : SSet.{u}} {F G : C ⟶ D} {κ : Cardinal.{v}}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hFG : AreHomotopic F G) :
    IsSmallKappaContinuous.{u, v, w} G κ := by
  let : D.Quasicategory := hF.codomain
  refine ⟨hF.domain, hF.codomain, fun hK c hc ↦ ?_⟩
  exact (isColimitDiagram_iff_of_areHomotopic (hFG.comp_left c)).1 (hF.preserves_colimit hK c hc)

/-- Composition of `κ`-continuous functors is `κ`-continuous. -/
private theorem IsSmallKappaContinuous.comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    {κ : Cardinal.{v}} (hF : IsSmallKappaContinuous.{u, v, w} F κ)
    (hG : IsSmallKappaContinuous.{u, v, w} G κ) :
    IsSmallKappaContinuous.{u, v, w} (F ≫ G) κ :=
  ⟨hF.domain, hG.codomain, fun hK c hc ↦
    (Category.assoc c F G).symm ▸ hG.preserves_colimit hK (c ≫ F) (hF.preserves_colimit hK c hc)⟩

/-- Every left adjoint between quasicategories with small `κ`-filtered colimits is
`κ`-continuous. -/
theorem IsQuasicategoryLeftAdjoint.isSmallKappaContinuous {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint F G) {κ : Cardinal.{v}}
    (hDom : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} F κ :=
  ⟨hDom, inferInstance, fun _ c hc ↦ hAdj.isColimitDiagram_comp c hc⟩

/-! ### Section 2: Detecting equivalences on colimit and limit cone cylinders -/

private theorem isIso_homMk_of_isHInitial_endpoints {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (hx : SimplicialMap.IsHInitial x) (hy : SimplicialMap.IsHInitial y)
    (e : X.Edge x y) : IsIso (SSet.HomotopyCategory.homMk e) := by
  obtain ⟨ix⟩ := hx.isInitial_homotopyCategory
  obtain ⟨iy⟩ := hy.isInitial_homotopyCategory
  have heq : SSet.HomotopyCategory.homMk e = (ix.uniqueUpToIso iy).hom := ix.hom_ext _ _
  rw [heq]
  infer_instance

private theorem opEdge_id_local {X : SSet.{u}} (a : X _⦋0⦌) :
    opEdge (SSet.Edge.id a) = SSet.Edge.id (X := X.op) (opObjEquiv.symm a) := by
  apply SSet.Edge.ext
  change opObjEquiv.symm (X.σ 0 a) =
    opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.σ 0)).op a)
  congr 2
  have h : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ (0 : Fin 1) := by
    ext i; fin_cases i <;> rfl
  rw [h]; rfl

private def opTriangle_local {X : SSet.{u}} {a b c : X _⦋0⦌}
    {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}
    (τ : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h) where
  simplex := opObjEquiv.symm τ.simplex
  d₂ := by
    change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 2)).op τ.simplex) =
      opObjEquiv.symm g.edge
    have h2 : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) = SimplexCategory.δ (0 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    rw [h2]; exact congrArg opObjEquiv.symm τ.d₀
  d₀ := by
    change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op τ.simplex) =
      opObjEquiv.symm f.edge
    have h0 : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) = SimplexCategory.δ (2 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    rw [h0]; exact congrArg opObjEquiv.symm τ.d₂
  d₁ := by
    change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op τ.simplex) =
      opObjEquiv.symm h.edge
    have h1 : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) = SimplexCategory.δ (1 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    rw [h1]; exact congrArg opObjEquiv.symm τ.d₁

private def unopTriangle_local {X : SSet.{u}} {a b c : X _⦋0⦌}
    {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}
    (τ : SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) :
    SSet.Edge.CompStruct f g h where
  simplex := opObjEquiv τ.simplex
  d₂ := by
    apply opObjEquiv.symm.injective
    have h0 : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) = SimplexCategory.δ (2 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    have := τ.d₀
    change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op (opObjEquiv τ.simplex)) =
      opObjEquiv.symm f.edge at this
    rwa [h0] at this
  d₀ := by
    apply opObjEquiv.symm.injective
    have h2 : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) = SimplexCategory.δ (0 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    have := τ.d₂
    change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 2)).op (opObjEquiv τ.simplex)) =
      opObjEquiv.symm g.edge at this
    rwa [h2] at this
  d₁ := by
    apply opObjEquiv.symm.injective
    have h1 : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) = SimplexCategory.δ (1 : Fin 3) := by
      ext i; fin_cases i <;> rfl
    have := τ.d₁
    change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op (opObjEquiv τ.simplex)) =
      opObjEquiv.symm h.edge at this
    rwa [h1] at this

private theorem isIso_opEdge_of_isIso {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : X.Edge x y) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    let _ : X.op.Quasicategory := quasicategory_op
    IsIso (SSet.HomotopyCategory.homMk (opEdge e)) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  refine (isIso_homMk_iff_nonempty_invStruct (opEdge e)).2 ⟨⟨opEdge I.inv, ?_, ?_⟩⟩
  · simpa only [opEdge_id_local] using opTriangle_local I.invHomId
  · simpa only [opEdge_id_local] using opTriangle_local I.homInvId

private theorem isIso_of_isIso_opEdge {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : X.Edge x y)
    (h : let _ : X.op.Quasicategory := quasicategory_op; IsIso (SSet.HomotopyCategory.homMk (opEdge e))) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (opEdge e)).1 h
  let invE : Edge y x := Edge.mk (opObjEquiv I.inv.edge)
    (by simp [δ_opObjEquiv, I.inv.tgt_eq]) (by simp [δ_opObjEquiv, I.inv.src_eq])
  have hInv : opEdge invE = I.inv := Edge.ext (Equiv.symm_apply_apply _ _)
  refine (isIso_homMk_iff_nonempty_invStruct e).2 ⟨⟨invE, ?_, ?_⟩⟩
  · exact unopTriangle_local (by simpa only [hInv, opEdge_id_local] using I.invHomId)
  · exact unopTriangle_local (by simpa only [hInv, opEdge_id_local] using I.homInvId)

private theorem isIso_homMk_opEdgeMap_of_isIso {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e)))) :
    let _ : X.op.Quasicategory := quasicategory_op
    IsIso (SSet.HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap e)))) := by
  let : X.op.Quasicategory := quasicategory_op
  have hEdge : (opEdge (Edge.mk' (SSet.yonedaEquiv e))).edge =
      SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap e) := by
    rw [opEdge_edge]
    change opObjEquiv.symm (e.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      opObjEquiv.symm (e.app (op ⦋1⦌)
        (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))))
    congr 2
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have hOp := isIso_opEdge_of_isIso (Edge.mk' (SSet.yonedaEquiv e)) he
  exact (isIso_homMk_iff_nonempty_invStruct _).2
    (((isIso_homMk_iff_nonempty_invStruct _).1 hOp).map fun I ↦ I.ofEq hEdge)

private theorem yonedaEquiv_zero_eq {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) :
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv f := by
  have hId : (𝟙 (Δ[0] : SSet.{u})) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[0] ↦ SSet.yonedaEquiv (g ≫ f)) hId
  simpa only [Category.id_comp, SSet.const_comp, SSet.yonedaEquiv_const] using h1.symm

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceCylinder_of_isColimitDiagram_of_const_base
    {K X : SSet.{u}} [X.Quasicategory] {p : K ⟶ X} (U : (simplicialRightCone K) ⊗ Δ[1] ⟶ X)
    (hBase : (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ U = fst K Δ[1] ≫ p)
    (h₀ : IsColimitDiagram (SSet.ι₀ ≫ U)) (h₁ : IsColimitDiagram (SSet.ι₁ ≫ U)) :
    EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder U := by
  let apex : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (SSet.const (simplicialRightConeVertex K)) (𝟙 (Δ[1] : SSet.{u})) ≫ U
  have hApexEq : SSet.yonedaEquiv apex = cylinderEdge U (simplicialRightConeVertex K) := rfl
  let cmp := fatJoinComparison K (Δ[0] : SSet.{u})
  let Ufat : fatJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X := (cmp ▷ Δ[1]) ≫ U
  let cylStep : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ (fatJoin K (Δ[0] : SSet.{u})) ⊗ Δ[1] :=
    lift (lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫
      fatJoinCylinder K (Δ[0] : SSet.{u})) (fst _ _ ≫ snd _ _)
  let cylMap : (K ⊗ (Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ X := cylStep ≫ Ufat
  have hCyl₀ : SSet.ι₀ ≫ cylMap = fst K (Δ[1] : SSet.{u}) ≫ p := by
    dsimp only [cylMap, cylStep]
    have h0 : SSet.ι₀ ≫ lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) =
        lift (fst K (Δ[1] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [SSet.ι₀]
    have hLeft : SSet.ι₀ ≫
        lift (lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫
          fatJoinCylinder K (Δ[0] : SSet.{u})) (fst _ _ ≫ snd _ _) =
        lift (fst K (Δ[1] : SSet.{u})) (snd K (Δ[1] : SSet.{u})) ≫
          (fatJoinInl K (Δ[0] : SSet.{u}) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, h0, Category.assoc, ι₀_fatJoinCylinder,
          Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst_assoc]
      · simp [SSet.ι₀]
    rw [← Category.assoc, hLeft, Category.assoc]
    dsimp only [Ufat, cmp]
    rw [← Category.assoc (fatJoinInl K Δ[0] ▷ Δ[1]), ← comp_whiskerRight, fatJoinInl_comparison]
    change lift (fst K Δ[1]) (snd K Δ[1]) ≫ (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ U = _
    rw [hBase, lift_fst_assoc]
  have hCyl₁ : SSet.ι₁ ≫ cylMap = snd K (Δ[1] : SSet.{u}) ≫ apex := by
    dsimp only [cylMap, cylStep]
    have h1 : SSet.ι₁ ≫ lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) =
        lift (fst K (Δ[1] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [SSet.ι₁]
    have hRight : SSet.ι₁ ≫
        lift (lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫
          fatJoinCylinder K (Δ[0] : SSet.{u})) (fst _ _ ≫ snd _ _) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd K (Δ[1] : SSet.{u})) ≫
          (fatJoinInr K (Δ[0] : SSet.{u}) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, h1, Category.assoc, ι₁_fatJoinCylinder,
          Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_snd_assoc]
      · simp [SSet.ι₁]
    rw [← Category.assoc, hRight, Category.assoc]
    dsimp only [Ufat, cmp, apex]
    rw [← Category.assoc (fatJoinInr K Δ[0] ▷ Δ[1]), ← comp_whiskerRight, fatJoinInr_comparison]
    change lift (SSet.stdSimplex.isTerminalObj₀.from (K ⊗ Δ[1])) (snd K Δ[1]) ≫
        ((simplicialRightConePoint.app K ▷ Δ[1]) ≫ U) =
      snd K Δ[1] ≫ lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ U
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst]
      have hPt : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      simp [hPt, SSet.comp_const]
    · simp
  let d : fatJoin K (Δ[1] : SSet.{u}) ⟶ X := fatJoin.desc p cylMap apex hCyl₀ hCyl₁
  let eFat : (Δ[1] : SSet.{u}) ⟶ fatUndercategory p :=
    (fatUndercategoryHomEquiv p Δ[1]).symm ⟨d, by simp [d]⟩
  have heFatEquiv : (fatUndercategoryHomEquiv p Δ[1] eFat).val = d :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have heFatProj : eFat ≫ fatUndercategoryProjection p = apex := by
    rw [fatUndercategoryProjection_homEquiv, heFatEquiv]
    simp [d]
  have hBase₀ : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ (SSet.ι₀ ≫ U) = p := by
    change simplicialRightConeDiagram.app K ≫ SSet.ι₀ ≫ U = p
    rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hBase, ← Category.assoc]
    have h0 : SSet.ι₀ ≫ fst K (Δ[1] : SSet.{u}) = 𝟙 K := by simp [SSet.ι₀]
    rw [h0]
    exact Category.id_comp p
  have hBase₁ : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ (SSet.ι₁ ≫ U) = p := by
    change simplicialRightConeDiagram.app K ≫ SSet.ι₁ ≫ U = p
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hBase, ← Category.assoc]
    have h1 : SSet.ι₁ ≫ fst K (Δ[1] : SSet.{u}) = 𝟙 K := by simp [SSet.ι₁]
    rw [h1]
    exact Category.id_comp p
  let c₀ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨SSet.ι₀ ≫ U, hBase₀⟩
  let c₁ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨SSet.ι₁ ≫ U, hBase₁⟩
  have hInit₀ : SimplicialMap.IsHInitial ((fatUndercategoryComparison p).app (op ⦋0⦌) c₀) :=
    (isHInitial_fatUndercategoryComparison_iff p c₀).2
      ((isInfinityColimit_iff_isHInitial p c₀).1
        ((isInfinityColimit_iff_isColimitDiagram p c₀).2 (by simpa [c₀] using h₀)))
  have hInit₁ : SimplicialMap.IsHInitial ((fatUndercategoryComparison p).app (op ⦋0⦌) c₁) :=
    (isHInitial_fatUndercategoryComparison_iff p c₁).2
      ((isInfinityColimit_iff_isHInitial p c₁).1
        ((isInfinityColimit_iff_isColimitDiagram p c₁).2 (by simpa [c₁] using h₁)))
  have hPt : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
  have hSrcFat : stdSimplex.δ (1 : Fin 2) ≫ eFat =
      SSet.const ((fatUndercategoryComparison p).app (op ⦋0⦌) c₀) := by
    apply (fatUndercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_naturality, heFatEquiv]
    have hR : (fatUndercategoryHomEquiv p Δ[0]
        (SSet.const ((fatUndercategoryComparison p).app (op ⦋0⦌) c₀))).val =
        cmp ≫ (SSet.ι₀ ≫ U) := by
      have hConst : (SSet.const ((fatUndercategoryComparison p).app (op ⦋0⦌) c₀) :
          (Δ[0] : SSet.{u}) ⟶ fatUndercategory p) =
          (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨SSet.ι₀ ≫ U, hBase₀⟩ ≫
            fatUndercategoryComparison p := by
        rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp]
        congr 1
        apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        exact (simplicialUndercategoryVertexEquiv_apply_val p c₀).symm.trans
          (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
      rw [hConst, fatUndercategoryHomEquiv_comparison, Equiv.apply_symm_apply]
    rw [hR]
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, ← Category.assoc, fatJoinInl_comparison]
      exact hBase₀.symm
    · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc]
      dsimp only [cylMap, cylStep, Ufat]
      have hStep : ((𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)) ▷ Δ[1]) ≫
          lift (lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫
            fatJoinCylinder K (Δ[0] : SSet.{u})) (fst _ _ ≫ snd _ _) =
          fatJoinCylinder K (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          have hId : ((𝟙 K ⊗ₘ stdSimplex.δ (1 : Fin 2)) ▷ Δ[1]) ≫
              lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) =
              𝟙 ((K ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1]) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · simp
              · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp
          rw [← Category.assoc, hId]
          exact Category.id_comp _
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← Category.assoc, hStep, Category.assoc, ← Category.assoc SSet.ι₀, SSet.ι₀_comp,
        Category.assoc]
    · rw [fatJoin.inr_map_assoc, fatJoin.inr_desc]
      dsimp only [apex]
      rw [← Category.assoc, ← Category.assoc, fatJoinInr_comparison, ← Category.assoc]
      change (stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1])) ≫ U =
        (simplicialRightConePoint.app K ≫ SSet.ι₀) ≫ U
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.ι₀_fst, SSet.comp_const, Category.comp_id]
        exact hPt.symm
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hTgtFat : stdSimplex.δ (0 : Fin 2) ≫ eFat =
      SSet.const ((fatUndercategoryComparison p).app (op ⦋0⦌) c₁) := by
    apply (fatUndercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    rw [fatUndercategoryHomEquiv_naturality, heFatEquiv]
    have hR : (fatUndercategoryHomEquiv p Δ[0]
        (SSet.const ((fatUndercategoryComparison p).app (op ⦋0⦌) c₁))).val =
        cmp ≫ (SSet.ι₁ ≫ U) := by
      have hConst : (SSet.const ((fatUndercategoryComparison p).app (op ⦋0⦌) c₁) :
          (Δ[0] : SSet.{u}) ⟶ fatUndercategory p) =
          (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨SSet.ι₁ ≫ U, hBase₁⟩ ≫
            fatUndercategoryComparison p := by
        rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp]
        congr 1
        apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
        apply Subtype.ext
        rw [Equiv.apply_symm_apply]
        exact (simplicialUndercategoryVertexEquiv_apply_val p c₁).symm.trans
          (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
      rw [hConst, fatUndercategoryHomEquiv_comparison, Equiv.apply_symm_apply]
    rw [hR]
    apply fatJoin.hom_ext
    · rw [fatJoin.inl_map_assoc, fatJoin.inl_desc, ← Category.assoc, fatJoinInl_comparison]
      exact hBase₁.symm
    · rw [fatJoin.cylinder_map_assoc, fatJoin.cylinder_desc]
      dsimp only [cylMap, cylStep, Ufat]
      have hStep : ((𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)) ▷ Δ[1]) ≫
          lift (lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫
            fatJoinCylinder K (Δ[0] : SSet.{u})) (fst _ _ ≫ snd _ _) =
          fatJoinCylinder K (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          have hId : ((𝟙 K ⊗ₘ stdSimplex.δ (0 : Fin 2)) ▷ Δ[1]) ≫
              lift (lift (fst _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) =
              𝟙 ((K ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1]) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · simp
              · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp
          rw [← Category.assoc, hId]
          exact Category.id_comp _
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← Category.assoc, hStep, Category.assoc, ← Category.assoc SSet.ι₁, SSet.ι₁_comp,
        Category.assoc]
    · rw [fatJoin.inr_map_assoc, fatJoin.inr_desc]
      dsimp only [apex]
      rw [← Category.assoc, ← Category.assoc, fatJoinInr_comparison, ← Category.assoc]
      change (stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1])) ≫ U =
        (simplicialRightConePoint.app K ≫ SSet.ι₁) ≫ U
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.ι₁_fst, SSet.comp_const, Category.comp_id]
        exact hPt.symm
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  let fatEdge : (fatUndercategory p).Edge ((fatUndercategoryComparison p).app (op ⦋0⦌) c₀)
      ((fatUndercategoryComparison p).app (op ⦋0⦌) c₁) :=
    Edge.mk (SSet.yonedaEquiv eFat)
      (by
        change (fatUndercategory p).δ 1 (SSet.yonedaEquiv eFat) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hSrcFat, SSet.yonedaEquiv_const])
      (by
        change (fatUndercategory p).δ 0 (SSet.yonedaEquiv eFat) = _
        rw [← stdSimplex.yonedaEquiv_δ_comp, hTgtFat, SSet.yonedaEquiv_const])
  have hFatIso : IsIso (SSet.HomotopyCategory.homMk fatEdge) :=
    isIso_homMk_of_isHInitial_endpoints hInit₀ hInit₁ fatEdge
  have hApexIso : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (cylinderEdge U (simplicialRightConeVertex K)))) := by
    have hMapIso : IsIso (SSet.HomotopyCategory.homMk (fatEdge.map (fatUndercategoryProjection p))) := by
      have : (SSet.mapHomotopyCategory (fatUndercategoryProjection p)).map
          (SSet.HomotopyCategory.homMk fatEdge) =
          SSet.HomotopyCategory.homMk (fatEdge.map (fatUndercategoryProjection p)) := rfl
      rw [← this]
      infer_instance
    have hEdgeEq : (fatEdge.map (fatUndercategoryProjection p)).edge =
        cylinderEdge U (simplicialRightConeVertex K) := by
      change (fatUndercategoryProjection p).app (op ⦋1⦌) (SSet.yonedaEquiv eFat) = _
      rw [← SSet.yonedaEquiv_comp, heFatProj, hApexEq]
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hMapIso).map fun I ↦ I.ofEq hEdgeEq)
  rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
  intro v
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
  · have hConst : lift (SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))
        (𝟙 (Δ[1] : SSet.{u})) ≫ U =
        SSet.const (p.app (op ⦋0⦌) k) := by
      have hLift : lift (SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k))
          (𝟙 (Δ[1] : SSet.{u})) =
          lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
            (simplicialRightConeDiagram.app K ▷ Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]
        · simp
      rw [hLift, Category.assoc, hBase, lift_fst_assoc, SSet.const_comp]
    have hDeg : cylinderEdge U ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
        X.map (SimplexCategory.σ (0 : Fin 1)).op (p.app (op ⦋0⦌) k) := by
      change SSet.yonedaEquiv (lift (SSet.const _) (𝟙 (Δ[1] : SSet.{u})) ≫ U) = _
      rw [hConst, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨(Edge.InvStruct.invStructId (p.app (op ⦋0⦌) k)).ofEq hDeg.symm⟩
  · have hw : w = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective
      exact Fin.eq_zero _
    subst hw
    have hvEq : (simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        simplicialRightConeVertex K :=
      yonedaEquiv_zero_eq (simplicialRightConePoint.app K)
    rw [hvEq]
    exact hApexIso

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceCylinder_of_isColimitDiagram_of_base
    {K X : SSet.{u}} [X.Quasicategory] (H : (simplicialRightCone K) ⊗ Δ[1] ⟶ X)
    (h₀ : IsColimitDiagram (SSet.ι₀ ≫ H)) (h₁ : IsColimitDiagram (SSet.ι₁ ≫ H))
    (hBase : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H)) :
    EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
  let j := simplicialRightConeDiagram.app K
  let : Mono j := mono_rightConeInclusion K
  let Hbase := (j ▷ Δ[1]) ≫ H
  have hBaseSrc : SSet.ι₀ ≫ Hbase = j ≫ (SSet.ι₀ ≫ H) := by
    dsimp only [Hbase]
    rw [SSet.ι₀_comp_assoc]
  have hBaseInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (curry Hbase))).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hBase
  obtain ⟨E, hE₀, hEbase, hEinv⟩ :=
    exists_equivalenceCylinder_extension_of_mono j (SSet.ι₀ ≫ H) Hbase hBaseSrc hBaseInv
  have hEeq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E :=
    (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hE₁Col : IsColimitDiagram (SSet.ι₁ ≫ E) := by
    have hHom : AreHomotopic (SSet.ι₀ ≫ E) (SSet.ι₁ ≫ E) :=
      areHomotopic_of_isEquivalenceCylinder E hEeq
    rw [hE₀] at hHom
    exact (isColimitDiagram_iff_of_areHomotopic hHom).1 h₀
  let r : (ihom (simplicialRightCone K)).obj X ⟶ (ihom K).obj X := (pre j).app X
  let : InnerFibration r := inferInstance
  let eE : (Δ[1] : SSet.{u}) ⟶ (ihom (simplicialRightCone K)).obj X := curry E
  let eH : (Δ[1] : SSet.{u}) ⟶ (ihom (simplicialRightCone K)).obj X := curry H
  have heECocart : IsCocartesianEdge r eE := by
    rw [IsCocartesianEdge]
    let : (opFunctor.obj ((ihom K).obj X)).Quasicategory := quasicategory_op
    let : InnerFibration (opFunctor.map r) :=
      (innerFibration_iff _).2 ((innerFibrations_iff_op_innerFibrations r).1
        ((innerFibration_iff r).1 inferInstance))
    have hOpIso : IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap eE)))) :=
      isIso_homMk_opEdgeMap_of_isIso eE hEeq
    have hCart := (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (opFunctor.map r)
      (Edge.mk' (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.opEdgeMap eE)))).1 hOpIso
    simpa [Equiv.symm_apply_apply] using hCart.1
  have hSameR : eE ≫ r = eH ≫ r := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_pre_app, uncurry_curry, uncurry_curry]
    exact hEbase
  have hSameSrc : stdSimplex.δ (1 : Fin 2) ≫ eE = stdSimplex.δ (1 : Fin 2) ≫ eH := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
      ← fst_comp_ι₀, Category.assoc, Category.assoc, hE₀]
  let gBase : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj X := stdSimplex.σ (1 : Fin 2) ≫ (eE ≫ r)
  let hHorn : (Λ[2, 0] : SSet.{u}) ⟶ (ihom (simplicialRightCone K)).obj X :=
    horn₂₀.isPushout.desc eE eH hSameSrc
  have hHorn₀₁ : horn₂₀.ι₀₁ ≫ hHorn = eE := horn₂₀.isPushout.inl_desc _ _ _
  have hHorn₀₂ : horn₂₀.ι₀₂ ≫ hHorn = eH := horn₂₀.isPushout.inr_desc _ _ _
  have hSq : CommSq hHorn (horn 2 0).ι r gBase := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, hHorn₀₁, ← Category.assoc]
      have hδ : horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι = stdSimplex.δ (2 : Fin 3) := by simp
      rw [hδ]
      dsimp only [gBase]
      rw [← Category.assoc]
      have hds : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
        rw [← stdSimplex.map_comp, show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          𝟙 ⦋1⦌ from by ext i; fin_cases i <;> rfl]
        exact stdSimplex.map_id ⦋1⦌
      rw [hds, Category.id_comp]
    · rw [← Category.assoc, hHorn₀₂, hSameR.symm, ← Category.assoc]
      have hδ : horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι = stdSimplex.δ (1 : Fin 3) := by simp
      rw [hδ]
      dsimp only [gBase]
      rw [← Category.assoc]
      have hds : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _
        rw [← stdSimplex.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          𝟙 ⦋1⦌ from by ext i; fin_cases i <;> rfl]
        exact stdSimplex.map_id ⦋1⦌
      rw [hds, Category.id_comp]⟩
  have h01 : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ hHorn = eE := by
    have hInit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
      apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
      rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, horn.ι_ι]
      apply congrArg stdSimplex.map
      ext i; fin_cases i <;> decide
    rw [hInit, hHorn₀₁]
  obtain ⟨⟨l⟩⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn r eE).1 heECocart) 0 hSq h01
  let σ := l.l
  have hσHorn : (horn 2 0).ι ≫ σ = hHorn := l.fac_left
  have hσBase : σ ≫ r = gBase := l.fac_right
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = eE := by
    have hδ : stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι := by simp
    rw [hδ, Category.assoc, hσHorn, hHorn₀₁]
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = eH := by
    have hδ : stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι := by simp
    rw [hδ, Category.assoc, hσHorn, hHorn₀₂]
  let u : (Δ[1] : SSet.{u}) ⟶ (ihom (simplicialRightCone K)).obj X := stdSimplex.δ (0 : Fin 3) ≫ σ
  let U : (simplicialRightCone K) ⊗ Δ[1] ⟶ X := uncurry u
  have hU₀ : SSet.ι₀ ≫ U = SSet.ι₁ ≫ E := by
    apply (SSet.functionSpaceVertexEquiv _ _).injective
    rw [← curry_cylinder_src U, ← curry_cylinder_tgt E]
    have hCu : curry U = u := curry_uncurry u
    rw [hCu, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [u]
    rw [← Category.assoc]
    have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl
    rw [hSimp, Category.assoc, hd2]
  have hU₁ : SSet.ι₁ ≫ U = SSet.ι₁ ≫ H := by
    apply (SSet.functionSpaceVertexEquiv _ _).injective
    rw [← curry_cylinder_tgt U, ← curry_cylinder_tgt H]
    have hCu : curry U = u := curry_uncurry u
    rw [hCu, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [u]
    rw [← Category.assoc]
    have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      rfl
    rw [hSimp, Category.assoc, hd1]
  have hUbase : (j ▷ Δ[1]) ≫ U = fst K Δ[1] ≫ (j ≫ SSet.ι₁ ≫ H) := by
    have hur : u ≫ r = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ (eE ≫ r) := by
      dsimp only [u]
      rw [Category.assoc, hσBase]
      dsimp only [gBase]
      rw [← Category.assoc]
      have hSimp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
            stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
            stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
        congr 1; ext i; fin_cases i <;> rfl
      rw [hSimp, Category.assoc]
    have hUnc := congrArg uncurry hur
    rw [uncurry_pre_app] at hUnc
    have hR : uncurry (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ (eE ≫ r)) =
        fst K Δ[1] ≫ (j ≫ SSet.ι₁ ≫ H) := by
      rw [hSameR, uncurry_natural_left, uncurry_natural_left, uncurry_pre_app, uncurry_curry]
      have hcomp : (K ◁ stdSimplex.σ (0 : Fin 1)) ≫ (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (j ▷ Δ[1]) =
          fst K Δ[1] ≫ j ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      change ((K ◁ stdSimplex.σ (0 : Fin 1)) ≫ (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (j ▷ Δ[1])) ≫ H = _
      rw [hcomp, Category.assoc, Category.assoc]
    exact hUnc.trans hR
  have hUeq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder U :=
    isEquivalenceCylinder_of_isColimitDiagram_of_const_base U hUbase (hU₀ ▸ hE₁Col) (hU₁ ▸ h₁)
  have huIso : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv u))) := by
    have hCu : curry U = u := curry_uncurry u
    unfold EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder at hUeq
    rwa [hCu] at hUeq
  have heEIso : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv eE))) := hEeq
  have hSrcEq : ((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv eE) =
      ((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv eH) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hSameSrc]
  have hMidEq : ((ihom (simplicialRightCone K)).obj X).δ 0 (SSet.yonedaEquiv eE) =
      ((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv u) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [u]
    rw [← Category.assoc]
    have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl
    rw [hSimp, Category.assoc, hd2]
  have hTgtEq : ((ihom (simplicialRightCone K)).obj X).δ 0 (SSet.yonedaEquiv u) =
      ((ihom (simplicialRightCone K)).obj X).δ 0 (SSet.yonedaEquiv eH) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [u]
    rw [← Category.assoc]
    have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      rfl
    rw [hSimp, Category.assoc, hd1]
  let eE' : ((ihom (simplicialRightCone K)).obj X).Edge
      (((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv eH))
      (((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv u)) :=
    Edge.mk (SSet.yonedaEquiv eE) hSrcEq hMidEq
  let u' : ((ihom (simplicialRightCone K)).obj X).Edge
      (((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv u))
      (((ihom (simplicialRightCone K)).obj X).δ 0 (SSet.yonedaEquiv eH)) :=
    Edge.mk (SSet.yonedaEquiv u) rfl hTgtEq
  have hComp : Edge.CompStruct eE' u' (Edge.mk' (SSet.yonedaEquiv eH)) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by
        change ((ihom (simplicialRightCone K)).obj X).δ 2 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv eE
        rw [← stdSimplex.yonedaEquiv_δ_comp, hd2])
      (by
        change ((ihom (simplicialRightCone K)).obj X).δ 0 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv u
        rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by
        change ((ihom (simplicialRightCone K)).obj X).δ 1 (SSet.yonedaEquiv σ) = SSet.yonedaEquiv eH
        rw [← stdSimplex.yonedaEquiv_δ_comp, hd1])
  have heE'Iso : IsIso (SSet.HomotopyCategory.homMk eE') :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 heEIso).map fun I ↦ I.ofEq rfl)
  have hu'Iso : IsIso (SSet.HomotopyCategory.homMk u') :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 huIso).map fun I ↦ I.ofEq rfl)
  have hComp' : Edge.CompStruct eE' u' (Edge.mk' (SSet.yonedaEquiv eH)) :=
    ⟨hComp.simplex, hComp.d₂, hComp.d₀, hComp.d₁⟩
  unfold EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
  change IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv eH)))
  rw [← SSet.HomotopyCategory.homMk_comp_homMk hComp']
  infer_instance

private def oppositeCylinder {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) :
    A.op ⊗ Δ[1] ⟶ B.op :=
  (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ (Functor.Monoidal.μIso opFunctor A Δ[1]).hom ≫
    opFunctor.map H

private theorem ι₀_oppositeCylinder {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) :
    SSet.ι₀ ≫ oppositeCylinder H = opFunctor.map (SSet.ι₁ ≫ H) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem ι₁_oppositeCylinder {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) :
    SSet.ι₁ ≫ oppositeCylinder H = opFunctor.map (SSet.ι₀ ≫ H) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem cylinderEdge_oppositeCylinder {A B : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) (a : A _⦋0⦌) :
    cylinderEdge (oppositeCylinder H) (opObjEquiv.symm a) =
      (opEdge (Edge.mk' (cylinderEdge H a))).edge := by
  rw [opEdge_edge]
  change opObjEquiv.symm (H.app (op ⦋1⦌)
    (opObjEquiv ((SSet.const (opObjEquiv.symm a) : (Δ[1] : SSet.{u}) ⟶ A.op).app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))),
     opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) =
    opObjEquiv.symm (H.app (op ⦋1⦌)
      ((SSet.const a : (Δ[1] : SSet.{u}) ⟶ A).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
       stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  congr 2
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isEquivalenceCylinder_of_isLimitDiagram_of_base
    {K X : SSet.{u}} [X.Quasicategory] (H : (simplicialLeftCone K) ⊗ Δ[1] ⟶ X)
    (h₀ : IsLimitDiagram (SSet.ι₀ ≫ H)) (h₁ : IsLimitDiagram (SSet.ι₁ ≫ H))
    (hBase : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      ((simplicialLeftConeDiagram.app K ▷ Δ[1]) ≫ H)) :
    EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
  let : X.op.Quasicategory := quasicategory_op
  let eCone := simplicialLeftConeOpIso K
  let Hop : simplicialRightCone K.op ⊗ Δ[1] ⟶ X.op :=
    (eCone.inv ▷ Δ[1]) ≫ oppositeCylinder H
  have hHop₀ : SSet.ι₀ ≫ Hop = oppositeLimitConeDiagram (SSet.ι₁ ≫ H) := by
    dsimp only [Hop, eCone, oppositeLimitConeDiagram]
    rw [SSet.ι₀_comp_assoc, ι₀_oppositeCylinder]
  have hHop₁ : SSet.ι₁ ≫ Hop = oppositeLimitConeDiagram (SSet.ι₀ ≫ H) := by
    dsimp only [Hop, eCone, oppositeLimitConeDiagram]
    rw [SSet.ι₁_comp_assoc, ι₁_oppositeCylinder]
  have hHopBase : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      ((simplicialRightConeDiagram.app K.op ▷ Δ[1]) ≫ Hop) := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro kOp
    let k : K _⦋0⦌ := opObjEquiv kOp
    have hkOp : opObjEquiv.symm k = kOp := Equiv.symm_apply_apply _ _
    have hComp : (simplicialRightConeDiagram.app K.op ▷ Δ[1]) ≫ Hop =
        oppositeCylinder ((simplicialLeftConeDiagram.app K ▷ Δ[1]) ≫ H) := by
      dsimp only [Hop, eCone]
      rw [← Category.assoc, ← comp_whiskerRight, simplicialLeftConeOpIso_inv_diagram]
      ext ⟨⟨n⟩⟩ : 1
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    have hEdgeEq : cylinderEdge ((simplicialRightConeDiagram.app K.op ▷ Δ[1]) ≫ Hop) kOp =
        (opEdge (Edge.mk' (cylinderEdge ((simplicialLeftConeDiagram.app K ▷ Δ[1]) ≫ H) k))).edge := by
      rw [hComp, ← hkOp]
      exact cylinderEdge_oppositeCylinder ((simplicialLeftConeDiagram.app K ▷ Δ[1]) ≫ H) k
    have hBaseK := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 hBase k
    have hOp := isIso_opEdge_of_isIso _ hBaseK
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hOp).map fun I ↦ I.ofEq hEdgeEq.symm)
  have hHopEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder Hop :=
    isEquivalenceCylinder_of_isColimitDiagram_of_base Hop
      (hHop₀ ▸ (isLimitDiagram_iff_isColimitDiagram_opposite _).1 h₁)
      (hHop₁ ▸ (isLimitDiagram_iff_isColimitDiagram_opposite _).1 h₀)
      hHopBase
  rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
  intro v
  let w : (simplicialRightCone K.op) _⦋0⦌ := eCone.hom.app (op ⦋0⦌) (opObjEquiv.symm v)
  have hw : eCone.inv.app (op ⦋0⦌) w = opObjEquiv.symm v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eCone.hom_inv_id (op ⦋0⦌)) (opObjEquiv.symm v)
  have hEdgeW : cylinderEdge Hop w = (opEdge (Edge.mk' (cylinderEdge H v))).edge := by
    rw [← cylinderEdge_oppositeCylinder H v]
    change SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ (eCone.inv ▷ Δ[1]) ≫ oppositeCylinder H) =
      SSet.yonedaEquiv (lift (SSet.const (opObjEquiv.symm v)) (𝟙 Δ[1]) ≫ oppositeCylinder H)
    congr 1
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp, hw]
    · simp
  have hWiso := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff Hop).1 hHopEq w
  apply isIso_of_isIso_opEdge (Edge.mk' (cylinderEdge H v))
  exact (isIso_homMk_iff_nonempty_invStruct _).2
    (((isIso_homMk_iff_nonempty_invStruct _).1 hWiso).map fun I ↦ I.ofEq hEdgeW)

/-! ### Section 3: Covariant Yoneda conservativity on generators and right adjoint continuity -/

private abbrev covariantPresheaf {C : SSet.{u}} (x : C _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map (opFunctorCompOpFunctorIso.app C).inv ≫
    printedYonedaPresheaf (opObjEquiv.symm x)

private theorem pullback_zigzag {C S : SSet.{u}} {P Q : Over C}
    (h : LeftFibrationCovariantZigzag P Q) (b : S ⟶ C) :
    LeftFibrationCovariantZigzag ((Over.pullback b).obj P) ((Over.pullback b).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel A B h =>
    obtain ⟨ha, hb, f, hf⟩ := h
    apply LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback b).map f)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) ha)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hb)
    intro v
    let e := Over.pullbackComp v b
    have hn :
        ((Over.pullback (v ≫ b)).map f).left ≫ (e.hom.app B).left =
          (e.hom.app A).left ≫ ((Over.pullback v).map ((Over.pullback b).map f)).left :=
      congrArg Over.Hom.left (e.hom.naturality f)
    let F := Over.forget (Δ[0] : SSet.{u})
    let : IsIso (e.hom.app A).left := (F.mapIso (e.app A)).isIso_hom
    let : IsIso (e.hom.app B).left := (F.mapIso (e.app B)).isIso_hom
    let W := simplicialGeometricWeakEquivalences.{u}
    change W _
    apply (W.cancel_left_of_respectsIso (e.hom.app A).left _).mp
    rw [← hn, W.cancel_right_of_respectsIso]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f ha hb).1 hf (v ≫ b)

set_option backward.isDefEq.respectTransparency false in
private def undercategoryIsoOfSourceIso {K K' C : SSet.{u}} (e : K' ≅ K) (p : K ⟶ C) :
    simplicialUndercategory p ≅ simplicialUndercategory (e.hom ≫ p) where
  hom := simplicialUndercategoryChange p e.hom (𝟙 C) (by simp)
  inv := simplicialUndercategoryChange (e.hom ≫ p) e.inv (𝟙 C) (by simp)
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv (e.hom ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]

set_option backward.isDefEq.respectTransparency false in
private def undercategoryIsoOfTargetIso {K X Y : SSet.{u}} (p : K ⟶ X) (r : K ⟶ Y)
    (e : X ≅ Y) (h : p ≫ e.hom = r) :
    simplicialUndercategory p ≅ simplicialUndercategory r where
  hom := simplicialUndercategoryChange p (𝟙 K) e.hom (by simp [h])
  inv := simplicialUndercategoryChange r (𝟙 K) e.inv (by simp [← h])
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv r _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp (simplicialUndercategoryChange _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp]
    simp [← CategoryTheory.prod_id]

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinProjectionLocal {K C : SSet.{u}} (p : K ⟶ C) :
    (uliftJoinExtensionsIso.{u, u + 1} p).hom ≫
        joinExtensionsProjection ((SSet.uliftFunctor.{u + 1, u}).map p) =
      (SSet.uliftFunctor.{u + 1, u}).map (joinExtensionsProjection p) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u, u + 1} K d.unop
  let T := SSet.stdSimplex.{u}.obj d.unop
  let δ := uliftStdIso.{u, u + 1} d.unop
  have h : L.map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr (L.obj K) (SSet.stdSimplex.obj d.unop) := by
    change L.map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{u, u + 1} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u, u + 1} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ L.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ L.map s.down.right) = _
  rw [← Category.assoc, h', Category.assoc, ← L.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftPointSliceIsoLocal {C : SSet.{u}} (x : C _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialUndercategory (SSet.const (X := Δ[0]) x)) ≅
      simplicialUndercategory (SSet.const (X := (Δ[0] : SSet.{u + 1}))
        (Y := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up x)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let k := (uliftStdIso.{u, u + 1} ⦋0⦌).symm
  have hx : k.hom ≫ L.map p = SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := L.obj C) (ULift.up x) := by
    apply SSet.yonedaEquiv.injective
    rfl
  exact L.mapIso (simplicialUndercategoryIsoShared p) ≪≫
    uliftJoinExtensionsIso p ≪≫ (simplicialUndercategoryIsoShared (L.map p)).symm ≪≫
    undercategoryIsoOfSourceIso k (L.map p) ≪≫ eqToIso (congrArg simplicialUndercategory hx)

set_option backward.isDefEq.respectTransparency false in
private theorem liftPointSliceIsoLocal_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    (liftPointSliceIsoLocal x).hom ≫
      simplicialUndercategoryProjection (SSet.const (X := (Δ[0] : SSet.{u + 1}))
        (Y := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up x)) =
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let k := (uliftStdIso.{u, u + 1} ⦋0⦌).symm
  have hx : k.hom ≫ L.map p = SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := L.obj C) (ULift.up x) := by
    apply SSet.yonedaEquiv.injective
    rfl
  have eqProj {P : SSet.{u + 1}} {f g : P ⟶ L.obj C} (h : f = g) :
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection g =
        simplicialUndercategoryProjection f := by subst h; simp
  simp only [liftPointSliceIsoLocal, Iso.trans_hom, Category.assoc, Functor.mapIso_hom, eqToIso.hom]
  rw [eqProj hx, undercategoryIsoOfSourceIso, simplicialUndercategoryChange_projection, Category.comp_id]
  rw [← simplicialUndercategoryIsoShared_projection (L.map p), Iso.symm_hom, Iso.inv_hom_id_assoc,
    uliftJoinProjectionLocal, ← L.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem covariantPresheaf_zigzag {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map
        (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))))
      (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x))) := by
  let F := SSet.uliftFunctor.{u + 1, u}
  let y : C.op _⦋0⦌ := opObjEquiv.symm x
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : (F.obj C.op.op).Quasicategory := (quasicategory_ulift_iff C.op.op).2 inferInstance
  let αIso : F.obj C ≅ F.obj C.op.op := F.mapIso (opFunctorCompOpFunctorIso.app C).symm
  let α : F.obj C ⟶ F.obj C.op.op := αIso.hom
  let P : Over (F.obj C.op.op) := Over.mk (printedYonedaStrictProjection y)
  let Q : Over (F.obj C.op.op) := Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf y))
  have hp : leftFibrations P.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hStrict : LeftFibrationCovariantZigzag P Q := by
    let cov : P ⟶ Q := Over.homMk (printedYonedaStrictToPullback y) (printedYonedaStrictToPullback_projection y)
    refine LeftFibrationCovariantZigzag.of_vertexFibres cov hp hq fun v ↦ ?_
    let z : C.op _⦋0⦌ := opObjEquiv (SSet.yonedaEquiv v).down
    have hv : v = SSet.const (printedYonedaEvaluationVertex z) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact ULift.ext (Equiv.symm_apply_apply _ _).symm
    let t : (Δ[0] : SSet.{u + 1}) ⟶ F.obj C.op.op := SSet.const (printedYonedaEvaluationVertex z)
    rw [hv]
    let k := ((Over.pullback t).map cov).left
    let w : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} :=
      SSet.const ((printedYonedaPresheaf y).app (op ⦋0⦌) (printedYonedaEvaluationVertex z))
    let H : IsPullback (pullback.fst Q.hom t ≫ pullback.fst pointedSpacesProjection (printedYonedaPresheaf y))
        (pullback.snd Q.hom t) pointedSpacesProjection w := by
      have h := (IsPullback.of_hasPullback Q.hom t).paste_horiz
        (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf y))
      simpa only [Q, Over.mk_hom, t, w, SSet.const_comp] using h
    let evP := pointSectionEvaluation (printedYonedaStrictProjection y)
        (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) ≫
      eqToHom (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ F.obj C.op.op ↦
        pullback (printedYonedaStrictProjection y) a) (printedYonedaStrictIdentity_projection z))
    let evQ := pointSectionEvaluation pointedSpacesProjection
        (printedYonedaStrictProjection z ≫ printedYonedaPresheaf y)
        (printedYonedaStrictIdentity z) ≫
      eqToHom (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦
        pullback pointedSpacesProjection a) (printedYonedaStrictIdentity_target z y))
    have hComm : evP ≫ k ≫ H.isoPullback.hom =
        printedYonedaStrictSectionsToClassifier z y ≫ evQ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc k, H.isoPullback_hom_fst]
        have hkFst : k ≫ pullback.fst Q.hom t =
            pullback.fst (printedYonedaStrictProjection y) t ≫ printedYonedaStrictToPullback y :=
          pullback.lift_fst _ _ _
        rw [← Category.assoc k, hkFst]
        have hLHS1 : evP ≫ pullback.fst (printedYonedaStrictProjection y) t =
            pointSectionEvaluation (printedYonedaStrictProjection y)
              (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) ≫
              pullback.fst (printedYonedaStrictProjection y)
                (printedYonedaStrictIdentity z ≫ printedYonedaStrictProjection z) := by
          dsimp only [evP]
          rw [Category.assoc, pullback_fst_after_point_cast _
            (printedYonedaStrictIdentity_projection z)]
        have hLHS3 : evP ≫ (pullback.fst (printedYonedaStrictProjection y) t ≫
              printedYonedaStrictToPullback y) ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) =
            (evP ≫ pullback.fst (printedYonedaStrictProjection y) t) ≫
              printedYonedaStrictToPullback y ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) := by
          simp only [Category.assoc]
        have hLHS0 : pointSectionEvaluation (printedYonedaStrictProjection y)
              (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) ≫
              eqToHom (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ F.obj C.op.op ↦
                pullback (printedYonedaStrictProjection y) a) (printedYonedaStrictIdentity_projection z)) ≫
              (pullback.fst (printedYonedaStrictProjection y) t ≫ printedYonedaStrictToPullback y) ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) =
            evP ≫ (pullback.fst (printedYonedaStrictProjection y) t ≫ printedYonedaStrictToPullback y) ≫
              pullback.fst pointedSpacesProjection (printedYonedaPresheaf y) := by
          simp only [evP, Category.assoc]
        rw [hLHS0, hLHS3, hLHS1]
        have hLHS := pointSectionEvaluation_fst_eq_family (printedYonedaStrictProjection y)
          (printedYonedaStrictProjection z) (printedYonedaStrictIdentity z) (𝟙 _)
        rw [Category.id_comp] at hLHS
        rw [hLHS]
        have hRHS : (printedYonedaStrictSectionsToClassifier z y ≫ evQ) ≫
            pullback.fst pointedSpacesProjection w =
            (printedYonedaStrictSectionsToClassifier z y ≫
              pointSectionEvaluation pointedSpacesProjection
                (printedYonedaStrictProjection z ≫ printedYonedaPresheaf y)
                (printedYonedaStrictIdentity z)) ≫
              pullback.fst pointedSpacesProjection
                (printedYonedaStrictIdentity z ≫
                  printedYonedaStrictProjection z ≫ printedYonedaPresheaf y) := by
          dsimp only [evQ]
          rw [Category.assoc, Category.assoc, Category.assoc,
            pullback_fst_after_point_cast _ (printedYonedaStrictIdentity_target z y)]
        rw [hRHS, Category.assoc (printedYonedaStrictSectionsToClassifier z y),
          pointSectionEvaluation_fst_eq_family]
        have hFam := printedYonedaStrictSectionsToClassifier_family z y (𝟙 _)
        rw [Category.id_comp] at hFam
        rw [hFam]
        simp only [Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hevP : simplicialGeometricWeakEquivalences evP :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
            (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _ hp _ _
              (printedYonedaStrictIdentity_leftAnodyne z))
            (MorphismProperty.rlp_of_isIso _ _)))
    have hevQ : simplicialGeometricWeakEquivalences evQ :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
            (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne _
              leftFibrations_pointedSpacesProjection _ _
              (printedYonedaStrictIdentity_leftAnodyne z))
            (MorphismProperty.rlp_of_isIso _ _)))
    have hComp : simplicialGeometricWeakEquivalences (evP ≫ k ≫ H.isoPullback.hom) := by
      rw [hComm]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (printedYonedaStrictSectionsToClassifier_geometric z y) hevQ
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso k H.isoPullback.hom]
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    have hIsoP : IsIso (toKanHomotopyCategory.map evP) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hevP
    have hIsoC : IsIso (toKanHomotopyCategory.map evP ≫
        toKanHomotopyCategory.map (k ≫ H.isoPullback.hom)) := by
      rw [← Functor.map_comp]
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hComp
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map evP) _
  have hPB : LeftFibrationCovariantZigzag ((Over.pullback α).obj P) ((Over.pullback α).obj Q) :=
    pullback_zigzag hStrict α
  -- Identify right side with `pullback.snd pointedSpacesProjection (covariantPresheaf x)`
  have hRpb : IsPullback
      (pullback.fst Q.hom α ≫ pullback.fst pointedSpacesProjection (printedYonedaPresheaf y))
      (pullback.snd Q.hom α) pointedSpacesProjection (covariantPresheaf x) :=
    (IsPullback.of_hasPullback Q.hom α).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf y))
  let eR : ((Over.pullback α).obj Q) ≅ Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x)) :=
    Over.isoMk hRpb.isoPullback hRpb.isoPullback_hom_snd
  have hR : LeftFibrationCovariantZigzag ((Over.pullback α).obj Q)
      (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf x))) :=
    LeftFibrationCovariantZigzag.of_iso eR
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  -- Identify left side with `F.map (simplicialUndercategoryProjection (SSet.const x))`
  have hαx : SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := F.obj C) (ULift.up x) ≫ αIso.hom =
      SSet.const (X := (Δ[0] : SSet.{u + 1})) (printedYonedaEvaluationVertex y) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    apply ULift.ext
    change (opFunctorCompOpFunctorIso.app C).inv.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x)
    rfl
  let uIso : F.obj (simplicialUndercategory (SSet.const (X := Δ[0]) x)) ≅ printedYonedaStrictSlice y :=
    liftPointSliceIsoLocal x ≪≫ undercategoryIsoOfTargetIso _ _ αIso hαx
  have huProj : uIso.hom ≫ P.hom = F.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) ≫ α := by
    simp only [uIso, P, Over.mk_hom, Iso.trans_hom, Category.assoc]
    rw [undercategoryIsoOfTargetIso, simplicialUndercategoryChange_projection,
      ← Category.assoc, liftPointSliceIsoLocal_projection]
  have hLpb : IsPullback uIso.hom (F.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) P.hom α := by
    refine IsPullback.of_horiz_isIso ⟨huProj⟩
  let eL : Over.mk (F.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))) ≅
      ((Over.pullback α).obj P) :=
    Over.isoMk hLpb.isoPullback hLpb.isoPullback_hom_snd
  have hL : LeftFibrationCovariantZigzag
      (Over.mk (F.map (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))))
      ((Over.pullback α).obj P) :=
    LeftFibrationCovariantZigzag.of_iso eL
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
  exact Relation.EqvGen.trans _ _ _ hL (Relation.EqvGen.trans _ _ _ hPB hR)

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_iff_isSmallKappaContinuous_covariantPresheaf
    [UnivLE.{w, u}] {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (x : C _⦋0⦌) :
    IsKappaCompactObject.{u, v, w} κ x ↔
      IsSmallKappaContinuous.{u + 1, v, w} (covariantPresheaf x) κ := by
  have hP : leftFibrations (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  exact (isKappaCompactObject_iff_isKappaCompactLeftFibration.{u, v, w} x).trans
    (isKappaCompactLeftFibration_iff_of_classification.{u, v, w} hP
      (covariantPresheaf x) (covariantPresheaf_zigzag x))

private def intervalMinMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun ⟨a, b⟩ ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun k ↦ min ((stdSimplex.objEquiv a).toOrderHom k)
        ((stdSimplex.objEquiv b).toOrderHom k),
        fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv a).toOrderHom.monotone h)
          ((stdSimplex.objEquiv b).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext ⟨a, b⟩
    apply stdSimplex.ext
    intro k
    rfl

private theorem ι₀_comp_intervalMinMap :
    SSet.ι₀ ≫ intervalMinMap.{u} = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro a
  apply stdSimplex.ext; intro k
  change min _ (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

private theorem ι₁_comp_intervalMinMap :
    SSet.ι₁ ≫ intervalMinMap.{u} = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro a
  apply stdSimplex.ext; intro k
  change min _ (1 : Fin 2) = _
  exact min_eq_left (Fin.le_last _)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_const_of_isIso_edge {X : SSet.{u}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f)))) :
    AreHomotopic (SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) f := by
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := intervalMinMap ≫ f
  have hH₀ : SSet.ι₀ ≫ H = SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    dsimp only [H]
    rw [← Category.assoc, ι₀_comp_intervalMinMap, SSet.const_comp]
  have hH₁ : SSet.ι₁ ≫ H = f := by
    dsimp only [H]
    rw [← Category.assoc, ι₁_comp_intervalMinMap, Category.id_comp]
  have hHeq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro v
    have hv : v = stdSimplex.obj₀Equiv.symm 0 ∨ v = stdSimplex.obj₀Equiv.symm 1 := by
      have h01 : stdSimplex.obj₀Equiv v = 0 ∨ stdSimplex.obj₀Equiv v = 1 := by
        generalize stdSimplex.obj₀Equiv v = i
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 with h | h
      · exact Or.inl (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact h))
      · exact Or.inr (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact h))
    rcases hv with rfl | rfl
    · have hComp : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫
          intervalMinMap.{u} = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro a
        apply stdSimplex.ext; intro k
        change min (0 : Fin 2) _ = 0
        exact min_eq_left (Fin.zero_le _)
      have hEdge : cylinderEdge H (stdSimplex.obj₀Equiv.symm 0) =
          (Edge.id (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge := by
        change SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ intervalMinMap ≫ f) = _
        rw [← Category.assoc, hComp, SSet.const_comp]
        change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = X.σ 0 _
        have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext i; fin_cases i <;> rfl
        rw [hσ]; rfl
      have hIdIso : IsIso (SSet.HomotopyCategory.homMk
          (Edge.id (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (((isIso_homMk_iff_nonempty_invStruct _).1 hIdIso).map fun I ↦ I.ofEq hEdge.symm)
    · have hComp : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
          intervalMinMap.{u} = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro a
        apply stdSimplex.ext; intro k
        change min (1 : Fin 2) _ = _
        exact min_eq_right (Fin.le_last _)
      have hEdge : cylinderEdge H (stdSimplex.obj₀Equiv.symm 1) = SSet.yonedaEquiv f := by
        change SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ intervalMinMap ≫ f) = _
        rw [← Category.assoc, hComp, Category.id_comp]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (((isIso_homMk_iff_nonempty_invStruct _).1 hf).map fun I ↦ I.ofEq hEdge.symm)
  have hHom := areHomotopic_of_isEquivalenceCylinder H hHeq
  rwa [hH₀, hH₁] at hHom

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialGeometricWeakEquivalences_ι₀ (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := by
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine ⟨fst X Δ[1], ?_, ?_⟩
  · have h1 : (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) ≫ fst X Δ[1] = 𝟙 X := by simp [SSet.ι₀]
    have h2 : (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) ≫ fst X Δ[1] = 𝟙 X := by simp [SSet.ι₁]
    exact ⟨simplicialHomotopyOfCylinder (fst X Δ[1]) (by rw [h1]) h2⟩
  · let H : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
      (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ (X ◁ intervalMinMap)
    have h0 : SSet.ι₀ ≫ H = fst X Δ[1] ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [H, SSet.ι₀]
      · simp only [H, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        have hSnd : SSet.ι₀ ≫ (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd X (Δ[1] ⊗ Δ[1]) =
            snd X Δ[1] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
        rw [show SSet.ι₀ ≫ (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd X (Δ[1] ⊗ Δ[1]) ≫ intervalMinMap =
          (SSet.ι₀ ≫ (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd X (Δ[1] ⊗ Δ[1])) ≫ intervalMinMap by
            simp only [Category.assoc],
          hSnd, Category.assoc, ι₀_comp_intervalMinMap, SSet.comp_const]
        simp [SSet.ι₀, SSet.comp_const]
    have h1 : SSet.ι₁ ≫ H = 𝟙 (X ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [H, SSet.ι₁]
      · simp only [H, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
        have hSnd : SSet.ι₁ ≫ (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd X (Δ[1] ⊗ Δ[1]) =
            snd X Δ[1] ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
        rw [show SSet.ι₁ ≫ (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd X (Δ[1] ⊗ Δ[1]) ≫ intervalMinMap =
          (SSet.ι₁ ≫ (α_ X (Δ[1] : SSet.{u}) Δ[1]).hom ≫ snd X (Δ[1] ⊗ Δ[1])) ≫ intervalMinMap by
            simp only [Category.assoc],
          hSnd, Category.assoc, ι₁_comp_intervalMinMap, Category.comp_id]
        simp
    exact ⟨simplicialHomotopyOfCylinder H h0 h1⟩

private def edgeOfUnderVertex {C : SSet.{u}} (z : C _⦋0⦌)
    (u : (simplicialUndercategory (SSet.const (X := Δ[0]) z)) _⦋0⦌) :
    C.Edge z ((simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)).app (op ⦋0⦌) u) := by
  let pZ := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)
  let α : (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0] (SSet.yonedaEquiv.symm u)).val
  refine Edge.mk (SSet.yonedaEquiv α) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hinl : stdSimplex.δ (1 : Fin 2) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
      congr 1; ext i; fin_cases i; rfl
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.const z := by
      dsimp only [α]
      rw [hinl, ← simplicialJoinStdIso_inl 0 0, Category.assoc, Iso.hom_inv_id_assoc]
      exact (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0]
        (SSet.yonedaEquiv.symm u)).property
    rw [h1, SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hinr : stdSimplex.δ (0 : Fin 2) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
      congr 1; ext i; fin_cases i; rfl
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.yonedaEquiv.symm u ≫ pZ := by
      dsimp only [α, pZ]
      rw [hinr, ← simplicialJoinStdIso_inr 0 0, Category.assoc, Iso.hom_inv_id_assoc,
        ← simplicialUndercategoryProjection_homEquiv]
    rw [h0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private def underVertexOfEdge {C : SSet.{u}} {z w : C _⦋0⦌} (e : C.Edge z w) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) z)) _⦋0⦌ :=
  SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0]).symm
    ⟨(simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge, by
      rw [← Category.assoc, simplicialJoinStdIso_inl 0 0]
      have hinl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
          stdSimplex.δ (1 : Fin 2) := by
        change _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
        congr 1; ext i; fin_cases i; rfl
      rw [hinl]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq, SSet.yonedaEquiv_const]⟩)

private theorem underVertexOfEdge_proj {C : SSet.{u}} {z w : C _⦋0⦌} (e : C.Edge z w) :
    (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)).app (op ⦋0⦌) (underVertexOfEdge e) = w := by
  have h := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv
    (SSet.const (X := Δ[0]) z) (SSet.yonedaEquiv.symm (underVertexOfEdge e)))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [h]
  dsimp only [underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inr 0 0]
  have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) := by
    change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    congr 1; ext i; fin_cases i; rfl
  rw [hinr, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]

private theorem edgeOfUnderVertex_underVertexOfEdge {C : SSet.{u}} {z w : C _⦋0⦌} (e : C.Edge z w) :
    (edgeOfUnderVertex z (underVertexOfEdge e)).edge = e.edge := by
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0]
      (SSet.yonedaEquiv.symm (underVertexOfEdge e))).val) = e.edge
  dsimp only [underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private theorem compStructOfUnderEdge {C : SSet.{u}} (z : C _⦋0⦌)
    (a : (simplicialUndercategory (SSet.const (X := Δ[0]) z)) _⦋1⦌) :
    let pZ := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)
    let u₀ := (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a
    let u₁ := (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a
    let eProj : C.Edge (pZ.app (op ⦋0⦌) u₀) (pZ.app (op ⦋0⦌) u₁) :=
      Edge.mk (pZ.app (op ⦋1⦌) a)
        (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (1 : Fin 2)).op) a).symm
        (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (0 : Fin 2)).op) a).symm
    Nonempty (Edge.CompStruct (edgeOfUnderVertex z u₀) eProj (edgeOfUnderVertex z u₁)) := by
  intro pZ u₀ u₁ eProj
  let σ : (Δ[2] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso.{u} 0 1).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[1] (SSet.yonedaEquiv.symm a)).val
  have hstep (i : Fin 2) :
      SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫ σ =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0]
            (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm a)).val := by
    dsimp only [σ]
    rw [simplicialUndercategoryHomEquiv_naturality]
    have hn : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
        (simplicialJoinStdIso.{u} 0 1).hom =
        (simplicialJoinStdIso.{u} 0 0).hom ≫
          SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
            (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) := by
      have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)
      rw [CategoryTheory.Functor.map_id] at h
      exact h
    have hinv : SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
        (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
        (simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
      rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hinv, Category.assoc]
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_⟩
  · change C.δ 2 (SSet.yonedaEquiv σ) = (edgeOfUnderVertex z u₀).edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hd2 : stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) := by
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    rw [hd2, hstep 1]
    have hu : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm a = SSet.yonedaEquiv.symm u₀ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hu]; rfl
  · change C.δ 0 (SSet.yonedaEquiv σ) = eProj.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hd0 : stdSimplex.δ (0 : Fin 3) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    dsimp only [σ, eProj]
    rw [hd0, ← simplicialJoinStdIso_inr 0 1, Category.assoc, Iso.hom_inv_id_assoc,
      ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · change C.δ 1 (SSet.yonedaEquiv σ) = (edgeOfUnderVertex z u₁).edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hd1 : stdSimplex.δ (1 : Fin 3) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) := by
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    rw [hd1, hstep 0]
    have hu : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm a = SSet.yonedaEquiv.symm u₁ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hu]; rfl

private def underEdgeOfCompStruct {C : SSet.{u}} {z w₀ w₁ : C _⦋0⦌}
    {e₀₁ : C.Edge z w₀} {e₁₂ : C.Edge w₀ w₁} {e₀₂ : C.Edge z w₁}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) z)) _⦋1⦌ :=
  SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[1]).symm
    ⟨(simplicialJoinStdIso.{u} 0 1).hom ≫ SSet.yonedaEquiv.symm c.simplex, by
      rw [← Category.assoc, simplicialJoinStdIso_inl 0 1]
      have hinl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        change _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
        rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [hinl, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        c.d₂, e₀₁.src_eq, SSet.yonedaEquiv_const]⟩)

private theorem underEdgeOfCompStruct_proj {C : SSet.{u}} {z w₀ w₁ : C _⦋0⦌}
    {e₀₁ : C.Edge z w₀} {e₁₂ : C.Edge w₀ w₁} {e₀₂ : C.Edge z w₁}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)).app (op ⦋1⦌) (underEdgeOfCompStruct c) =
      e₁₂.edge := by
  have h := congrArg SSet.yonedaEquiv (simplicialUndercategoryProjection_homEquiv
    (SSet.const (X := Δ[0]) z) (SSet.yonedaEquiv.symm (underEdgeOfCompStruct c)))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [h]
  dsimp only [underEdgeOfCompStruct]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inr 0 1]
  have hd0 : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      stdSimplex.δ (0 : Fin 3) := by
    change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    congr 1; ext j; fin_cases j <;> rfl
  rw [hd0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, c.d₀]

private theorem underEdgeOfCompStruct_src {C : SSet.{u}} {z w₀ w₁ : C _⦋0⦌}
    {e₀₁ : C.Edge z w₀} {e₁₂ : C.Edge w₀ w₁} {e₀₂ : C.Edge z w₁}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 (underEdgeOfCompStruct c) =
      underVertexOfEdge e₀₁ := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0]).injective
  apply Subtype.ext
  have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1
      (underEdgeOfCompStruct c)) =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (underEdgeOfCompStruct c) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h1, simplicialUndercategoryHomEquiv_naturality]
  dsimp only [underEdgeOfCompStruct, underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hn : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (simplicialJoinStdIso.{u} 0 1).hom =
      (simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) := by
    have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  rw [← Category.assoc, hn, Category.assoc]
  congr 1
  have hd2 : SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
      (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) = stdSimplex.δ (2 : Fin 3) := by
    change _ = stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
    congr 1; ext j; fin_cases j <;> rfl
  rw [hd2]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, c.d₂]

private theorem underEdgeOfCompStruct_tgt {C : SSet.{u}} {z w₀ w₁ : C _⦋0⦌}
    {e₀₁ : C.Edge z w₀} {e₁₂ : C.Edge w₀ w₁} {e₀₂ : C.Edge z w₁}
    (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 (underEdgeOfCompStruct c) =
      underVertexOfEdge e₀₂ := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) z) Δ[0]).injective
  apply Subtype.ext
  have h0 : SSet.yonedaEquiv.symm ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0
      (underEdgeOfCompStruct c)) =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (underEdgeOfCompStruct c) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h0, simplicialUndercategoryHomEquiv_naturality]
  dsimp only [underEdgeOfCompStruct, underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hn : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso.{u} 0 1).hom =
      (simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
          (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) := by
    have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  rw [← Category.assoc, hn, Category.assoc]
  congr 1
  have hd1 : SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
      (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) = stdSimplex.δ (1 : Fin 3) := by
    change _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    congr 1; ext j; fin_cases j <;> rfl
  rw [hd1]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, c.d₁]

set_option backward.isDefEq.respectTransparency false in
private theorem bijective_mapπ₀_under_pullback_of_isIso_covariantPresheaf
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : C.Edge x y) (z : C _⦋0⦌)
    (hz : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SSet.yonedaEquiv.symm e.edge) ≫
        covariantPresheaf z))))) :
    let pZ := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)
    let eMap : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
    Function.Bijective (mapπ₀ (pullback.fst (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2)))) := by
  intro pZ eMap
  let F := SSet.uliftFunctor.{u + 1, u}
  let eLift : (Δ[1] : SSet.{u + 1}) ⟶ F.obj C :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ F.map eMap
  let f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := eLift ≫ covariantPresheaf z
  let v₀ : spaces.{u} _⦋0⦌ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hHom : AreHomotopic (SSet.const v₀ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) f :=
    areHomotopic_const_of_isIso_edge f hz
  -- Covariant zigzag over `Δ[1]` between `pullback (F.map pZ) eLift` and the constant product `F₀ ⊗ Δ[1]`.
  have hZ1 : LeftFibrationCovariantZigzag
      ((Over.pullback eLift).obj (Over.mk (F.map pZ)))
      ((Over.pullback eLift).obj (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf z)))) :=
    pullback_zigzag (covariantPresheaf_zigzag z) eLift
  have hPBf : IsPullback
      (pullback.fst (pullback.snd pointedSpacesProjection (covariantPresheaf z)) eLift ≫
        pullback.fst pointedSpacesProjection (covariantPresheaf z))
      (pullback.snd (pullback.snd pointedSpacesProjection (covariantPresheaf z)) eLift)
      pointedSpacesProjection f :=
    (IsPullback.of_hasPullback _ eLift).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection (covariantPresheaf z))
  let eZ2 : ((Over.pullback eLift).obj (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf z)))) ≅
      Over.mk (pullback.snd pointedSpacesProjection f) :=
    Over.isoMk hPBf.isoPullback hPBf.isoPullback_hom_snd
  have hZ2 : LeftFibrationCovariantZigzag
      ((Over.pullback eLift).obj (Over.mk (pullback.snd pointedSpacesProjection (covariantPresheaf z))))
      (Over.mk (pullback.snd pointedSpacesProjection f)) :=
    LeftFibrationCovariantZigzag.of_iso eZ2
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hZ3 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd pointedSpacesProjection (SSet.const v₀ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))) :=
    Relation.EqvGen.symm _ _ (pointedSpacesPullback_zigzag_of_areHomotopic hHom)
  let F₀ : SSet.{u + 1} := pullback pointedSpacesProjection (SSet.const (X := Δ[0]) v₀)
  have hPBconst : IsPullback (fst F₀ Δ[1] ≫ pullback.fst pointedSpacesProjection (SSet.const (X := Δ[0]) v₀))
      (snd F₀ Δ[1]) pointedSpacesProjection (SSet.const v₀ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      exact (SSet.comp_const _ _).symm
    · intro A a b h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · apply pullback.hom_ext
        · simpa [Category.assoc] using h₁
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact h₂
    · intro A a b h
      refine ⟨lift (pullback.lift a (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (by rw [h, SSet.comp_const, SSet.comp_const])) b, ?_, by simp⟩
      simp
  let eZ4 : Over.mk (pullback.snd pointedSpacesProjection (SSet.const v₀ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) ≅
      Over.mk (snd F₀ (Δ[1] : SSet.{u + 1})) :=
    Over.isoMk hPBconst.isoPullback.symm hPBconst.isoPullback_inv_snd
  have hLfSnd : leftFibrations (snd F₀ (Δ[1] : SSet.{u + 1})) :=
    (leftFibrations.arrow_mk_iso_iff
      (Arrow.isoMk ((Over.forget _).mapIso eZ4.symm) (Iso.refl _)
        (by simpa [Category.comp_id] using Over.w eZ4.inv))).2
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hZ4 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (SSet.const v₀ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})))
      (Over.mk (snd F₀ (Δ[1] : SSet.{u + 1}))) :=
    LeftFibrationCovariantZigzag.of_iso eZ4 hLfSnd
  have hZ : LeftFibrationCovariantZigzag
      ((Over.pullback eLift).obj (Over.mk (F.map pZ))) (Over.mk (snd F₀ (Δ[1] : SSet.{u + 1}))) :=
    Relation.EqvGen.trans _ _ _ hZ1 (Relation.EqvGen.trans _ _ _ hZ2 (Relation.EqvGen.trans _ _ _ hZ3 hZ4))
  -- For `Over.mk (snd F₀ Δ[1])`, restriction along `stdSimplex.δ 1` is isomorphic to `SSet.ι₀ : F₀ ⟶ F₀ ⊗ Δ[1]`.
  let δ1Lift : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hTrivGeo : simplicialGeometricWeakEquivalences
      ((Over.mapPullbackAdj δ1Lift).counit.app (Over.mk (snd F₀ (Δ[1] : SSet.{u + 1})))).left := by
    have hPb0 : IsPullback (SSet.ι₀ : F₀ ⟶ F₀ ⊗ Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (snd F₀ (Δ[1] : SSet.{u + 1})) δ1Lift := by
      refine IsPullback.mk' ?_ ?_ ?_
      · simp [δ1Lift, SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      · intro A a b h₁ _
        simpa [SSet.ι₀] using congrArg (· ≫ fst F₀ Δ[1]) h₁
      · intro A a b h
        refine ⟨a ≫ fst F₀ Δ[1], ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp [δ1Lift, SSet.ι₀, SSet.comp_const, h, stdSimplex.δ_one_eq_const]
    have hEq : hPb0.isoPullback.hom ≫
        ((Over.mapPullbackAdj δ1Lift).counit.app (Over.mk (snd F₀ (Δ[1] : SSet.{u + 1})))).left =
        SSet.ι₀ := by
      exact hPb0.isoPullback_hom_fst
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso hPb0.isoPullback.hom, hEq]
    exact simplicialGeometricWeakEquivalences_ι₀ F₀
  have hLiftGeo : simplicialGeometricWeakEquivalences
      ((Over.mapPullbackAdj δ1Lift).counit.app
        ((Over.pullback eLift).obj (Over.mk (F.map pZ)))).left :=
    (hZ.geometric_restriction_iff δ1Lift).2 hTrivGeo
  -- Identify `F.map (pullback.fst (pullback.snd pZ eMap) (stdSimplex.δ 1))` with that restriction!
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F SSet.uliftFunctor; infer_instance
  let i1 := uliftStdIso.{u, u + 1} ⦋1⦌
  let i0 := uliftStdIso.{u, u + 1} ⦋0⦌
  have hPb1 : IsPullback (F.map (pullback.fst pZ eMap)) (F.map (pullback.snd pZ eMap) ≫ i1.hom)
      (F.map pZ) eLift := by
    refine ((IsPullback.of_hasPullback pZ eMap).map F).of_iso (Iso.refl _) (Iso.refl _) i1 (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp [eLift, i1]
  have hδ1 : δ1Lift ≫ i1.inv = i0.inv ≫ F.map (stdSimplex.δ (1 : Fin 2)) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    apply (Iso.eq_inv_comp i0).2
    apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro s
    apply stdSimplex.ext; intro k; rfl
  let j₀ := pullback.fst (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))
  have hPb2 : IsPullback (F.map j₀ ≫ hPb1.isoPullback.hom)
      (F.map (pullback.snd (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))) ≫ i0.hom)
      (pullback.snd (F.map pZ) eLift) δ1Lift := by
    refine ((IsPullback.of_hasPullback (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))).map F).of_iso
      (Iso.refl _) hPb1.isoPullback i0 i1 (by simp [j₀]) (by simp) ?_ ?_
    · exact hPb1.isoPullback_hom_snd.symm
    · rw [← Iso.eq_comp_inv, Category.assoc, hδ1, Iso.hom_inv_id_assoc]
  have hEqJ : hPb2.isoPullback.hom ≫
      ((Over.mapPullbackAdj δ1Lift).counit.app
        ((Over.pullback eLift).obj (Over.mk (F.map pZ)))).left =
      F.map j₀ ≫ hPb1.isoPullback.hom := hPb2.isoPullback_hom_fst
  have hFMapGeo : simplicialGeometricWeakEquivalences (F.map j₀) := by
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ hPb1.isoPullback.hom,
      ← hEqJ, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hLiftGeo
  have hj₀Geo : simplicialGeometricWeakEquivalences j₀ :=
    (simplicialGeometricWeakEquivalences_ulift_iff.{u, u + 1} j₀).1 hFMapGeo
  exact (isIso_iff_bijective (π₀Functor.map j₀)).1
    (simplicialGeometricWeakEquivalences_invertedBy_components j₀ hj₀Geo)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_homMk_of_covariantPresheaf_all {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : C.Edge x y)
    (hAll : ∀ z : C _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SSet.yonedaEquiv.symm e.edge) ≫
        covariantPresheaf z))))) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let eMap : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
  have heMap0 : eMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h := stdSimplex.yonedaEquiv_δ_comp eMap (1 : Fin 2)
    rw [Equiv.apply_symm_apply, e.src_eq, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const] at h
    exact h
  have heMap1 : eMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h := stdSimplex.yonedaEquiv_δ_comp eMap (0 : Fin 2)
    rw [Equiv.apply_symm_apply, e.tgt_eq, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const] at h
    exact h
  have homMk_cast_eq {a b b' : C _⦋0⦌} (ed : C.Edge a b) (h : b = b') :
      SSet.HomotopyCategory.homMk (Edge.mk ed.edge ed.src_eq (ed.tgt_eq.trans h)) =
        SSet.HomotopyCategory.homMk ed ≫ eqToHom (congrArg SSet.HomotopyCategory.mk h) := by
    subst h; simp only [eqToHom_refl, Category.comp_id]; rfl
  -- Helper constructing the π₀-invariants `Φ̄ : π₀ E → (mk z ⟶ mk y)` and `Ψ̄ : π₀ E₀ → (mk z ⟶ mk x)`.
  have buildData (z : C _⦋0⦌) :
      let pZ := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) z)
      let E := pullback pZ eMap
      let E₀ := pullback (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))
      let j₀ := pullback.fst (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))
      ∃ (Φ : π₀ E → (SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk y))
        (Ψ : π₀ E₀ → (SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk x)),
        (∀ (u : E₀ _⦋0⦌) (hux : pZ.app (op ⦋0⦌) ((pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u)) = x),
          Ψ (π₀.mk u) =
            SSet.HomotopyCategory.homMk (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌)
              (j₀.app (op ⦋0⦌) u))) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hux)) ∧
        (∀ (v : E _⦋0⦌) (h1 : (pullback.snd pZ eMap).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 1)
            (hvy : pZ.app (op ⦋0⦌) ((pullback.fst pZ eMap).app (op ⦋0⦌) v) = y),
          Φ (π₀.mk v) =
            SSet.HomotopyCategory.homMk (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v)) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hvy)) ∧
        (∀ c : π₀ E₀, Φ (mapπ₀ j₀ c) = Ψ c ≫ SSet.HomotopyCategory.homMk e) := by
    intro pZ E E₀ j₀
    have hpZ_eq (v : E _⦋0⦌) :
        pZ.app (op ⦋0⦌) ((pullback.fst pZ eMap).app (op ⦋0⦌) v) =
          eMap.app (op ⦋0⦌) ((pullback.snd pZ eMap).app (op ⦋0⦌) v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := pZ) (g := eMap)) (op ⦋0⦌)) v
    have hpZ_0 (v : E _⦋0⦌) (h0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v) = 0) :
        pZ.app (op ⦋0⦌) ((pullback.fst pZ eMap).app (op ⦋0⦌) v) = x := by
      rw [hpZ_eq v, show (pullback.snd pZ eMap).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 0 from
        stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact h0), heMap0]
    have hpZ_1 (v : E _⦋0⦌) (h1 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v) ≠ 0) :
        pZ.app (op ⦋0⦌) ((pullback.fst pZ eMap).app (op ⦋0⦌) v) = y := by
      have hval : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v) = 1 := by
        generalize h : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v) = i at h1 ⊢
        fin_cases i
        · exact (h1 rfl).elim
        · rfl
      rw [hpZ_eq v, show (pullback.snd pZ eMap).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 1 from
        stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact hval), heMap1]
    have hj₀_snd (u : E₀ _⦋0⦌) :
        stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u)) = 0 := by
      have h2 : (pullback.snd pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u) =
          (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)
            ((pullback.snd (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) u) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := pullback.snd pZ eMap) (g := stdSimplex.δ (1 : Fin 2))) (op ⦋0⦌)) u
      rw [h2]
      generalize (pullback.snd (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))).app (op ⦋0⦌) u = w
      rw [stdSimplex.δ_one_eq_const]; rfl
    have hpZ_j₀ (u : E₀ _⦋0⦌) :
        pZ.app (op ⦋0⦌) ((pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u)) = x :=
      hpZ_0 (j₀.app (op ⦋0⦌) u) (hj₀_snd u)
    have homMk_edge_congr {a₀ b₀ a₁ b₁ : C _⦋0⦌} (ed₁ : C.Edge a₀ b₀) (ed₂ : C.Edge a₁ b₁)
        (h : ed₁.edge = ed₂.edge) :
        SSet.HomotopyCategory.homMk ed₁ =
          eqToHom (congrArg SSet.HomotopyCategory.mk (by rw [← ed₁.src_eq, h, ed₂.src_eq])) ≫
          SSet.HomotopyCategory.homMk ed₂ ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk (by rw [← ed₂.tgt_eq, ← h, ed₁.tgt_eq])) := by
      have ha : a₀ = a₁ := by rw [← ed₁.src_eq, h, ed₂.src_eq]
      have hb : b₀ = b₁ := by rw [← ed₁.tgt_eq, h, ed₂.tgt_eq]
      subst ha hb
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      congr 1; exact Edge.ext h
    let Φ₀ : E _⦋0⦌ → (SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk y) := fun v ↦
      if h0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v) = 0 then
        SSet.HomotopyCategory.homMk (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v)) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk (hpZ_0 v h0)) ≫
          SSet.HomotopyCategory.homMk e
      else
        SSet.HomotopyCategory.homMk (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v)) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk (hpZ_1 v h0))
    have hΦedge {v₀ v₁ : E _⦋0⦌} (ed : E.Edge v₀ v₁) : Φ₀ v₀ = Φ₀ v₁ := by
      let a := (pullback.fst pZ eMap).app (op ⦋1⦌) ed.edge
      let s := (pullback.snd pZ eMap).app (op ⦋1⦌) ed.edge
      obtain ⟨hComp⟩ := compStructOfUnderEdge z a
      have hFac := SSet.HomotopyCategory.homMk_comp_homMk hComp
      have hδ1a : (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a =
          (pullback.fst pZ eMap).app (op ⦋0⦌) v₀ := by
        rw [← ed.src_eq]
        exact (ConcreteCategory.congr_hom
          ((pullback.fst pZ eMap).naturality (SimplexCategory.δ (1 : Fin 2)).op) ed.edge).symm
      have hδ0a : (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a =
          (pullback.fst pZ eMap).app (op ⦋0⦌) v₁ := by
        rw [← ed.tgt_eq]
        exact (ConcreteCategory.congr_hom
          ((pullback.fst pZ eMap).naturality (SimplexCategory.δ (0 : Fin 2)).op) ed.edge).symm
      have hδ1s : (Δ[1] : SSet.{u}).δ 1 s = (pullback.snd pZ eMap).app (op ⦋0⦌) v₀ := by
        rw [← ed.src_eq]
        exact (ConcreteCategory.congr_hom
          ((pullback.snd pZ eMap).naturality (SimplexCategory.δ (1 : Fin 2)).op) ed.edge).symm
      have hδ0s : (Δ[1] : SSet.{u}).δ 0 s = (pullback.snd pZ eMap).app (op ⦋0⦌) v₁ := by
        rw [← ed.tgt_eq]
        exact (ConcreteCategory.congr_hom
          ((pullback.snd pZ eMap).naturality (SimplexCategory.δ (0 : Fin 2)).op) ed.edge).symm
      have hpZa : pZ.app (op ⦋1⦌) a = eMap.app (op ⦋1⦌) s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := pZ) (g := eMap)) (op ⦋1⦌)) ed.edge
      let i0 : Fin 2 := (stdSimplex.objEquiv s).toOrderHom 0
      let i1 : Fin 2 := (stdSimplex.objEquiv s).toOrderHom 1
      have hi0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₀) = i0 := by
        rw [← hδ1s]; rfl
      have hi1 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₁) = i1 := by
        rw [← hδ0s]; rfl
      have hMono : i0 ≤ i1 := (stdSimplex.objEquiv s).toOrderHom.monotone (by decide)
      have hU₀ : (edgeOfUnderVertex z ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a)).edge =
          (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v₀)).edge := by rw [hδ1a]
      have hU₁ : (edgeOfUnderVertex z ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a)).edge =
          (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v₁)).edge := by rw [hδ0a]
      have hL := homMk_edge_congr (edgeOfUnderVertex z _)
        (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v₀)) hU₀
      have hR := homMk_edge_congr (edgeOfUnderVertex z _)
        (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) v₁)) hU₁
      generalize hi0' : i0 = c0 at hi0 hMono
      generalize hi1' : i1 = c1 at hi1 hMono
      fin_cases c0 <;> fin_cases c1
      · -- (0, 0)
        have hs00 : s = (Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).edge := by
          apply stdSimplex.ext; intro k; fin_cases k
          · exact hi0'
          · exact hi1'
        have heS : eMap.app (op ⦋1⦌) s = (Edge.id x).edge := by
          rw [hs00]
          change eMap.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) = C.σ 0 x
          rw [← heMap0]
          exact ConcreteCategory.congr_hom (eMap.naturality (SimplexCategory.σ (0 : Fin 1)).op) _
        have hi0_0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₀) = 0 := hi0
        have hi1_0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₁) = 0 := hi1
        simp only [Φ₀, hi0_0, hi1_0, ↓reduceDIte]
        let eMid : C.Edge (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a))
            (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a)) :=
          Edge.mk (pZ.app (op ⦋1⦌) a)
            (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (1 : Fin 2)).op) a).symm
            (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (0 : Fin 2)).op) a).symm
        have hMid := homMk_edge_congr eMid (Edge.id x) (hpZa.trans heS)
        rw [hL, hMid, hR] at hFac
        simp only [eqToHom_refl, Category.id_comp, SSet.HomotopyCategory.homMk_id, Category.assoc,
          eqToHom_trans] at hFac
        have hX := congrArg (· ≫ eqToHom (congrArg SSet.HomotopyCategory.mk
            (by rw [hδ0a]; exact hpZ_0 v₁ hi1)) ≫ SSet.HomotopyCategory.homMk e) hFac
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id] using hX
      · -- (0, 1)
        have hs01 : s = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
          apply stdSimplex.ext; intro k; fin_cases k
          · exact hi0'
          · exact hi1'
        have heS : eMap.app (op ⦋1⦌) s = e.edge := by
          rw [hs01]
          change SSet.yonedaEquiv (𝟙 Δ[1] ≫ eMap) = e.edge
          rw [Category.id_comp, Equiv.apply_symm_apply]
        have hi0_0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₀) = 0 := hi0
        have hne1 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₁) ≠ 0 := by
          rw [hi1]; decide
        simp only [Φ₀, hi0_0, hne1, ↓reduceDIte]
        let eMid : C.Edge (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a))
            (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a)) :=
          Edge.mk (pZ.app (op ⦋1⦌) a)
            (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (1 : Fin 2)).op) a).symm
            (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (0 : Fin 2)).op) a).symm
        have hMid := homMk_edge_congr eMid e (hpZa.trans heS)
        rw [hL, hMid, hR] at hFac
        simp only [eqToHom_refl, Category.id_comp, Category.assoc] at hFac
        have hY := congrArg (· ≫ eqToHom (congrArg SSet.HomotopyCategory.mk
            (show pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a) = y by
              rw [hδ0a]; exact hpZ_1 v₁ hne1))) hFac
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id] using hY
      · -- (1, 0) impossible
        exact absurd hMono (by decide)
      · -- (1, 1)
        have hs11 : s = (Edge.id (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).edge := by
          apply stdSimplex.ext; intro k; fin_cases k
          · exact hi0'
          · exact hi1'
        have heS : eMap.app (op ⦋1⦌) s = (Edge.id y).edge := by
          rw [hs11]
          change eMap.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 1)) = C.σ 0 y
          rw [← heMap1]
          exact ConcreteCategory.congr_hom (eMap.naturality (SimplexCategory.σ (0 : Fin 1)).op) _
        have hne0 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₀) ≠ 0 := by
          rw [hi0]; decide
        have hne1 : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v₁) ≠ 0 := by
          rw [hi1]; decide
        simp only [Φ₀, hne0, hne1, ↓reduceDIte]
        let eMid : C.Edge (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a))
            (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a)) :=
          Edge.mk (pZ.app (op ⦋1⦌) a)
            (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (1 : Fin 2)).op) a).symm
            (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (0 : Fin 2)).op) a).symm
        have hMid := homMk_edge_congr eMid (Edge.id y) (hpZa.trans heS)
        rw [hL, hMid, hR] at hFac
        simp only [eqToHom_refl, Category.id_comp, SSet.HomotopyCategory.homMk_id, Category.assoc,
          eqToHom_trans] at hFac
        have hY := congrArg (· ≫ eqToHom (congrArg SSet.HomotopyCategory.mk
            (show pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a) = y by
              rw [hδ0a]; exact hpZ_1 v₁ hne1))) hFac
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
          Category.comp_id] using hY
    let Ψ₀ : E₀ _⦋0⦌ → (SSet.HomotopyCategory.mk z ⟶ SSet.HomotopyCategory.mk x) := fun u ↦
      SSet.HomotopyCategory.homMk (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌)
        (j₀.app (op ⦋0⦌) u))) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk (hpZ_j₀ u))
    have hΨedge {u₀ u₁ : E₀ _⦋0⦌} (ed : E₀.Edge u₀ u₁) : Ψ₀ u₀ = Ψ₀ u₁ := by
      let edE : E.Edge (j₀.app (op ⦋0⦌) u₀) (j₀.app (op ⦋0⦌) u₁) := ed.map j₀
      let a := (pullback.fst pZ eMap).app (op ⦋1⦌) edE.edge
      let s := (pullback.snd pZ eMap).app (op ⦋1⦌) edE.edge
      obtain ⟨hComp⟩ := compStructOfUnderEdge z a
      have hFac := SSet.HomotopyCategory.homMk_comp_homMk hComp
      have hδ1a : (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a =
          (pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u₀) := by
        rw [← edE.src_eq]
        exact (ConcreteCategory.congr_hom
          ((pullback.fst pZ eMap).naturality (SimplexCategory.δ (1 : Fin 2)).op) edE.edge).symm
      have hδ0a : (simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a =
          (pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u₁) := by
        rw [← edE.tgt_eq]
        exact (ConcreteCategory.congr_hom
          ((pullback.fst pZ eMap).naturality (SimplexCategory.δ (0 : Fin 2)).op) edE.edge).symm
      have hpZa : pZ.app (op ⦋1⦌) a = eMap.app (op ⦋1⦌) s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := pZ) (g := eMap)) (op ⦋1⦌)) edE.edge
      have hs00 : s = (Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).edge := by
        have h2 : s = (stdSimplex.δ (1 : Fin 2)).app (op ⦋1⦌)
            ((pullback.snd (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))).app (op ⦋1⦌) ed.edge) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (pullback.condition (f := pullback.snd pZ eMap) (g := stdSimplex.δ (1 : Fin 2))) (op ⦋1⦌)) ed.edge
        rw [h2]
        generalize (pullback.snd (pullback.snd pZ eMap) (stdSimplex.δ (1 : Fin 2))).app (op ⦋1⦌) ed.edge = w
        rw [stdSimplex.δ_one_eq_const]
        apply stdSimplex.ext; intro k; fin_cases k <;> rfl
      have heS : eMap.app (op ⦋1⦌) s = (Edge.id x).edge := by
        rw [hs00]
        change eMap.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) = C.σ 0 x
        rw [← heMap0]
        exact ConcreteCategory.congr_hom (eMap.naturality (SimplexCategory.σ (0 : Fin 1)).op) _
      have hU₀ : (edgeOfUnderVertex z ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a)).edge =
          (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u₀))).edge := by rw [hδ1a]
      have hU₁ : (edgeOfUnderVertex z ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a)).edge =
          (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u₁))).edge := by rw [hδ0a]
      let eMid : C.Edge (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 1 a))
          (pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a)) :=
        Edge.mk (pZ.app (op ⦋1⦌) a)
          (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (1 : Fin 2)).op) a).symm
          (ConcreteCategory.congr_hom (pZ.naturality (SimplexCategory.δ (0 : Fin 2)).op) a).symm
      have hMid := homMk_edge_congr eMid (Edge.id x) (hpZa.trans heS)
      have hL := homMk_edge_congr (edgeOfUnderVertex z _)
        (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u₀))) hU₀
      have hR := homMk_edge_congr (edgeOfUnderVertex z _)
        (edgeOfUnderVertex z ((pullback.fst pZ eMap).app (op ⦋0⦌) (j₀.app (op ⦋0⦌) u₁))) hU₁
      rw [hL, hMid, hR] at hFac
      simp only [eqToHom_refl, Category.id_comp, SSet.HomotopyCategory.homMk_id, Category.assoc,
        eqToHom_trans] at hFac
      have hX := congrArg (· ≫ eqToHom (congrArg SSet.HomotopyCategory.mk
          (show pZ.app (op ⦋0⦌) ((simplicialUndercategory (SSet.const (X := Δ[0]) z)).δ 0 a) = x by
            rw [hδ0a]; exact hpZ_j₀ u₁))) hFac
      simpa only [Ψ₀, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id] using hX
    refine ⟨π₀.lift Φ₀ fun _ _ ed ↦ hΦedge ed, π₀.lift Ψ₀ fun _ _ ed ↦ hΨedge ed,
      fun u _ ↦ rfl, fun v hv1 _ ↦ ?_, fun c ↦ ?_⟩
    · have hne : stdSimplex.obj₀Equiv ((pullback.snd pZ eMap).app (op ⦋0⦌) v) ≠ 0 := by
        rw [hv1]; decide
      change Φ₀ v = _
      simp only [Φ₀, hne, ↓reduceDIte]
    · obtain ⟨u, rfl⟩ := π₀.mk_surjective c
      change Φ₀ (j₀.app (op ⦋0⦌) u) = Ψ₀ u ≫ SSet.HomotopyCategory.homMk e
      simp only [Φ₀, Ψ₀, hj₀_snd u, ↓reduceDIte, Category.assoc]
  -- Step 1: Surjectivity at `z = y` produces `g : mk y ⟶ mk x` with `g ≫ homMk e = 𝟙 (mk y)`.
  obtain ⟨Φy, Ψy, hΨy, hΦy1, hCompY⟩ := buildData y
  have hBijY := bijective_mapπ₀_under_pullback_of_isIso_covariantPresheaf e y (hAll y)
  let pY := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) y)
  have hvIdY_cond : SSet.yonedaEquiv.symm (underVertexOfEdge (Edge.id y)) ≫ pY =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ eMap := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, underVertexOfEdge_proj,
      SSet.const_comp, SSet.yonedaEquiv_const, heMap1]
  let vIdY : (pullback pY eMap) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (underVertexOfEdge (Edge.id y)))
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) hvIdY_cond)
  have hvIdY_fst : (pullback.fst pY eMap).app (op ⦋0⦌) vIdY = underVertexOfEdge (Edge.id y) := by
    have h := congrArg SSet.yonedaEquiv (pullback.lift_fst (f := pY) (g := eMap)
      (SSet.yonedaEquiv.symm (underVertexOfEdge (Edge.id y)))
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) hvIdY_cond)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  have hvIdY_snd : (pullback.snd pY eMap).app (op ⦋0⦌) vIdY = stdSimplex.obj₀Equiv.symm 1 := by
    have h := congrArg SSet.yonedaEquiv (pullback.lift_snd (f := pY) (g := eMap)
      (SSet.yonedaEquiv.symm (underVertexOfEdge (Edge.id y)))
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) hvIdY_cond)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact h
  obtain ⟨c₀, hc₀⟩ := hBijY.2 (π₀.mk vIdY)
  let g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk x := Ψy c₀
  have hge : g ≫ SSet.HomotopyCategory.homMk e = 𝟙 (SSet.HomotopyCategory.mk y) := by
    have hvy : pY.app (op ⦋0⦌) ((pullback.fst pY eMap).app (op ⦋0⦌) vIdY) = y := by
      rw [hvIdY_fst, underVertexOfEdge_proj]
    calc
      g ≫ SSet.HomotopyCategory.homMk e =
          Φy (mapπ₀ (pullback.fst (pullback.snd pY eMap) (stdSimplex.δ (1 : Fin 2))) c₀) :=
        (hCompY c₀).symm
      _ = Φy (π₀.mk vIdY) := congrArg Φy hc₀
      _ = SSet.HomotopyCategory.homMk (edgeOfUnderVertex y ((pullback.fst pY eMap).app (op ⦋0⦌) vIdY)) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hvy) := hΦy1 vIdY hvIdY_snd hvy
      _ = 𝟙 (SSet.HomotopyCategory.mk y) := by
        have hEd : (edgeOfUnderVertex y ((pullback.fst pY eMap).app (op ⦋0⦌) vIdY)).edge = (Edge.id y).edge := by
          rw [hvIdY_fst, edgeOfUnderVertex_underVertexOfEdge]
        have hEdge : edgeOfUnderVertex y ((pullback.fst pY eMap).app (op ⦋0⦌) vIdY) =
            Edge.mk (Edge.id y).edge (Edge.id y).src_eq ((Edge.id y).tgt_eq.trans hvy.symm) :=
          Edge.ext hEd
        rw [hEdge, homMk_cast_eq (Edge.id y) hvy.symm, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id, SSet.HomotopyCategory.homMk_id]
  -- Step 2: Injectivity at `z = x` shows `homMk e ≫ g = 𝟙 (mk x)`.
  obtain ⟨Φx, Ψx, hΨx, _, _⟩ := buildData x
  have hBijX := bijective_mapπ₀_under_pullback_of_isIso_covariantPresheaf e x (hAll x)
  let pX := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  let Ex := pullback pX eMap
  let Ex₀ := pullback (pullback.snd pX eMap) (stdSimplex.δ (1 : Fin 2))
  let jx₀ := pullback.fst (pullback.snd pX eMap) (stdSimplex.δ (1 : Fin 2))
  obtain ⟨a₀, ha₀⟩ := exists_edge_of_homotopyCategory_hom (SSet.HomotopyCategory.homMk e ≫ g)
  let a : C.Edge x x := a₀
  have ha : SSet.HomotopyCategory.homMk a = SSet.HomotopyCategory.homMk e ≫ g := ha₀
  have hae : SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e := by
    rw [ha, Category.assoc, hge, Category.comp_id]
  have hide : SSet.HomotopyCategory.homMk (Edge.id x) ≫ SSet.HomotopyCategory.homMk e =
      SSet.HomotopyCategory.homMk e := by
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]
  have compStruct_of_homMk {u v w : C _⦋0⦌} (e₁ : C.Edge u v) (e₂ : C.Edge v w) (e₃ : C.Edge u w)
      (h : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk e₂ =
        SSet.HomotopyCategory.homMk e₃) : Edge.CompStruct e₁ e₂ e₃ := by
    have h2 : SSet.Truncated.HomotopyCategory₂.homMk e₁.toTruncated ≫
        SSet.Truncated.HomotopyCategory₂.homMk e₂.toTruncated =
        SSet.Truncated.HomotopyCategory₂.homMk e₃.toTruncated := by
      have hm := congrArg (homotopyCategoryIsoEdgeHomotopyCategory C).hom.toFunctor.map h
      simpa only [Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map] using hm
    exact SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac h2)
  let c₁ : Edge.CompStruct a e e := compStruct_of_homMk a e e hae
  let c₂ : Edge.CompStruct (Edge.id x) e e := compStruct_of_homMk (Edge.id x) e e hide
  -- Helper building a vertex of `Ex₀` from any `b : C.Edge x x`, and an edge in `Ex` from `CompStruct b e e`.
  let mkEx₀ (b : C.Edge x x) : Ex₀ _⦋0⦌ :=
    let v : (Δ[0] : SSet.{u}) ⟶ Ex := pullback.lift
      (SSet.yonedaEquiv.symm (underVertexOfEdge b))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, underVertexOfEdge_proj,
          SSet.const_comp, SSet.yonedaEquiv_const, heMap0])
    SSet.yonedaEquiv (pullback.lift v (𝟙 Δ[0]) (by
      rw [Category.id_comp, pullback.lift_snd, stdSimplex.δ_one_eq_const]))
  let vE : Ex _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (underVertexOfEdge e))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, underVertexOfEdge_proj,
          SSet.const_comp, SSet.yonedaEquiv_const, heMap1]))
  have hPathToVE (b : C.Edge x x) (cb : Edge.CompStruct b e e) :
      mapπ₀ jx₀ (π₀.mk (mkEx₀ b)) = π₀.mk vE := by
    let α : (Δ[1] : SSet.{u}) ⟶ Ex := pullback.lift
      (SSet.yonedaEquiv.symm (underEdgeOfCompStruct cb)) (𝟙 Δ[1])
      (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, underEdgeOfCompStruct_proj,
          Category.id_comp, Equiv.apply_symm_apply])
    let ed : Ex.Edge (jx₀.app (op ⦋0⦌) (mkEx₀ b)) vE := Edge.mk (SSet.yonedaEquiv α)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          have hR : SSet.yonedaEquiv.symm (jx₀.app (op ⦋0⦌) (mkEx₀ b)) ≫ pullback.fst pX eMap =
              SSet.yonedaEquiv.symm (underVertexOfEdge b) := by
            have h1 : SSet.yonedaEquiv.symm (jx₀.app (op ⦋0⦌) (mkEx₀ b)) =
                SSet.yonedaEquiv.symm (mkEx₀ b) ≫ jx₀ := by
              apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rw [h1]
            dsimp only [mkEx₀, jx₀]
            rw [Equiv.symm_apply_apply, pullback.lift_fst, pullback.lift_fst]
          rw [hR]
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            underEdgeOfCompStruct_src]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
          have h1 : SSet.yonedaEquiv.symm (jx₀.app (op ⦋0⦌) (mkEx₀ b)) =
              SSet.yonedaEquiv.symm (mkEx₀ b) ≫ jx₀ := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rw [h1]
          dsimp only [mkEx₀, jx₀]
          rw [Equiv.symm_apply_apply, pullback.lift_fst, pullback.lift_snd,
            stdSimplex.δ_one_eq_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          dsimp only [vE]
          rw [Equiv.symm_apply_apply, pullback.lift_fst]
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            underEdgeOfCompStruct_tgt]
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const]
          dsimp only [vE]
          rw [Equiv.symm_apply_apply, pullback.lift_snd])
    exact π₀.sound ed
  have hMkEq : π₀.mk (mkEx₀ a) = π₀.mk (mkEx₀ (Edge.id x)) :=
    hBijX.1 ((hPathToVE a c₁).trans (hPathToVE (Edge.id x) c₂).symm)
  have hΨeval (b : C.Edge x x) : Ψx (π₀.mk (mkEx₀ b)) = SSet.HomotopyCategory.homMk b := by
    have hFst : (pullback.fst pX eMap).app (op ⦋0⦌) (jx₀.app (op ⦋0⦌) (mkEx₀ b)) = underVertexOfEdge b := by
      have h1 : SSet.yonedaEquiv.symm (mkEx₀ b) ≫ jx₀ ≫ pullback.fst pX eMap =
          SSet.yonedaEquiv.symm (underVertexOfEdge b) := by
        dsimp only [mkEx₀, jx₀]
        rw [Equiv.symm_apply_apply, pullback.lift_fst_assoc, pullback.lift_fst]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
      exact h2
    have hb : pX.app (op ⦋0⦌) ((pullback.fst pX eMap).app (op ⦋0⦌) (jx₀.app (op ⦋0⦌) (mkEx₀ b))) = x := by
      rw [hFst, underVertexOfEdge_proj]
    rw [hΨx (mkEx₀ b) hb]
    have hEd : (edgeOfUnderVertex x ((pullback.fst pX eMap).app (op ⦋0⦌)
        (jx₀.app (op ⦋0⦌) (mkEx₀ b)))).edge = b.edge := by
      rw [hFst, edgeOfUnderVertex_underVertexOfEdge]
    have hEdge : edgeOfUnderVertex x ((pullback.fst pX eMap).app (op ⦋0⦌) (jx₀.app (op ⦋0⦌) (mkEx₀ b))) =
        Edge.mk b.edge b.src_eq (b.tgt_eq.trans hb.symm) := Edge.ext hEd
    rw [hEdge, homMk_cast_eq b hb.symm, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have heg : SSet.HomotopyCategory.homMk e ≫ g = 𝟙 (SSet.HomotopyCategory.mk x) := by
    calc
      SSet.HomotopyCategory.homMk e ≫ g = SSet.HomotopyCategory.homMk a := ha.symm
      _ = Ψx (π₀.mk (mkEx₀ a)) := (hΨeval a).symm
      _ = Ψx (π₀.mk (mkEx₀ (Edge.id x))) := congrArg Ψx hMkEq
      _ = SSet.HomotopyCategory.homMk (Edge.id x) := hΨeval (Edge.id x)
      _ = 𝟙 (SSet.HomotopyCategory.mk x) := SSet.HomotopyCategory.homMk_id _
  exact ⟨⟨g, heg, hge⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_covariantPresheaf_of_iso {C : SSet.{u}} [C.Quasicategory]
    {x y z₁ z₂ : C _⦋0⦌} (e : C.Edge x y)
    (hIso : SSet.HomotopyCategory.mk z₁ ≅ SSet.HomotopyCategory.mk z₂)
    (h₁ : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SSet.yonedaEquiv.symm e.edge) ≫
        covariantPresheaf z₁))))) :
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SSet.yonedaEquiv.symm e.edge) ≫
        covariantPresheaf z₂)))) := by
  let : C.op.Quasicategory := quasicategory_op
  let F := SSet.uliftFunctor.{u + 1, u}
  let eLift : (Δ[1] : SSet.{u + 1}) ⟶ F.obj C :=
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ F.map (SSet.yonedaEquiv.symm e.edge)
  let fam : F.obj C.op ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    printedYonedaEmbedding C.op ≫
      (pre (F.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{u} ≫
      (pre eLift).app spaces.{u}
  have hFamVertex (z : C _⦋0⦌) :
      fam.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm z)) =
        SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}
          (eLift ≫ covariantPresheaf z) := by
    have h1 : (printedYonedaEmbedding C.op ≫
        (pre (F.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{u}).app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm z)) =
        SSet.functionSpaceVertexEquiv (F.obj C) spaces.{u} (covariantPresheaf z) := by
      change ((pre (F.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{u}).app (op ⦋0⦌)
        (printedYonedaVertex (opObjEquiv.symm z)) = _
      rw [printedYonedaPresheaf_asVertex (opObjEquiv.symm z)]
      exact functionSpaceVertexEquiv_pre (F.map (opFunctorCompOpFunctorIso.app C).inv)
        (printedYonedaPresheaf (opObjEquiv.symm z))
    change ((pre eLift).app spaces.{u}).app (op ⦋0⦌)
      ((printedYonedaEmbedding C.op ≫
        (pre (F.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{u}).app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm z))) = _
    rw [h1, functionSpaceVertexEquiv_pre]
  have hIsoFam : Nonempty (SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
      (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u} (eLift ≫ covariantPresheaf z₂)) ≅
      SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
      (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u} (eLift ≫ covariantPresheaf z₁))) := by
    let : (F.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
    let liftEdge : (F.obj C.op).Edge (ULift.up (opObjEquiv.symm z₂)) (ULift.up (opObjEquiv.symm z₁)) :=
      Edge.mk (ULift.up (opEdge (exists_edge_of_homotopyCategory_hom hIso.hom).choose).edge)
        (ULift.ext (opEdge _).src_eq) (ULift.ext (opEdge _).tgt_eq)
    have hLiftIso : IsIso (SSet.HomotopyCategory.homMk liftEdge) := by
      have hBase := isIso_opEdge_of_isIso (exists_edge_of_homotopyCategory_hom hIso.hom).choose (by
        rw [(exists_edge_of_homotopyCategory_hom hIso.hom).choose_spec]; infer_instance)
      obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hBase
      refine (isIso_homMk_iff_nonempty_invStruct liftEdge).2 ⟨⟨
        Edge.mk (ULift.up I.inv.edge) (ULift.ext I.inv.src_eq) (ULift.ext I.inv.tgt_eq),
        ⟨ULift.up I.homInvId.simplex, ULift.ext I.homInvId.d₂, ULift.ext I.homInvId.d₀, ULift.ext I.homInvId.d₁⟩,
        ⟨ULift.up I.invHomId.simplex, ULift.ext I.invHomId.d₂, ULift.ext I.invHomId.d₀, ULift.ext I.invHomId.d₁⟩⟩⟩
    let iso1 := (SSet.mapHomotopyCategory fam).mapIso (@asIso _ _ _ _ _ hLiftIso)
    exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (hFamVertex z₂).symm) ≪≫ iso1 ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk (hFamVertex z₁))⟩
  have hHom : AreHomotopic (eLift ≫ covariantPresheaf z₂) (eLift ≫ covariantPresheaf z₁) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound hIsoFam)
  obtain ⟨H, hH₀, hH₁, hHinv⟩ := (naturallyEquivalent_iff_areHomotopic _ _).2 hHom
  have hEqH : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H :=
    (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).2 fun v ↦
      (isIso_homMk_iff_nonempty_invStruct _).2 (hHinv v)
  let e₂ := Edge.mk' (SSet.yonedaEquiv (eLift ≫ covariantPresheaf z₂))
  let e₁ := Edge.mk' (SSet.yonedaEquiv (eLift ≫ covariantPresheaf z₁))
  let v₀ := Edge.mk' (cylinderEdge H (stdSimplex.obj₀Equiv.symm 0))
  let v₁ := Edge.mk' (cylinderEdge H (stdSimplex.obj₀Equiv.symm 1))
  have hv₀ : IsIso (SSet.HomotopyCategory.homMk v₀) :=
    (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hEqH _
  have hv₁ : IsIso (SSet.HomotopyCategory.homMk v₁) :=
    (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hEqH _
  let σUpper : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 0, 1], by decide⟩))
  let σLower : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 0, 1], by decide⟩))
      (stdSimplex.map (SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩))
  let diag : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := lift (𝟙 _) (𝟙 _) ≫ H
  let ed := Edge.mk' (SSet.yonedaEquiv diag)
  have hFaceEq {a b : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]}
      (h1 : SSet.yonedaEquiv (a ≫ fst _ _) = SSet.yonedaEquiv (b ≫ fst _ _))
      (h2 : SSet.yonedaEquiv (a ≫ snd _ _) = SSet.yonedaEquiv (b ≫ snd _ _)) : a = b := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.yonedaEquiv.injective h1
    · exact SSet.yonedaEquiv.injective h2
  have hUpper₂ : stdSimplex.δ (2 : Fin 3) ≫ σUpper = SSet.ι₀ :=
    hFaceEq (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
      (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hUpper₀ : stdSimplex.δ (0 : Fin 3) ≫ σUpper = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) :=
    hFaceEq (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
      (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hUpper₁ : stdSimplex.δ (1 : Fin 3) ≫ σUpper = lift (𝟙 Δ[1]) (𝟙 Δ[1]) :=
    hFaceEq (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
      (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hLower₂ : stdSimplex.δ (2 : Fin 3) ≫ σLower = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) :=
    hFaceEq (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
      (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hLower₀ : stdSimplex.δ (0 : Fin 3) ≫ σLower = SSet.ι₁ :=
    hFaceEq (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
      (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hLower₁ : stdSimplex.δ (1 : Fin 3) ≫ σLower = lift (𝟙 Δ[1]) (𝟙 Δ[1]) :=
    hFaceEq (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
      (by apply stdSimplex.ext; intro i; fin_cases i <;> rfl)
  have hUpper_d₂ : spaces.{u}.δ 2 (SSet.yonedaEquiv (σUpper ≫ H)) = e₂.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hUpper₂, hH₀]; rfl
  have hUpper_d₀ : spaces.{u}.δ 0 (SSet.yonedaEquiv (σUpper ≫ H)) = v₁.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hUpper₀]; rfl
  have hUpper_d₁ : spaces.{u}.δ 1 (SSet.yonedaEquiv (σUpper ≫ H)) = ed.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hUpper₁]; rfl
  have hLower_d₂ : spaces.{u}.δ 2 (SSet.yonedaEquiv (σLower ≫ H)) = v₀.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hLower₂]; rfl
  have hLower_d₀ : spaces.{u}.δ 0 (SSet.yonedaEquiv (σLower ≫ H)) = e₁.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hLower₀, hH₁]; rfl
  have hLower_d₁ : spaces.{u}.δ 1 (SSet.yonedaEquiv (σLower ≫ H)) = ed.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hLower₁]; rfl
  have hδδ (σ : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u}) (i : Fin 2) (j : Fin 3) (i' : Fin 2) (j' : Fin 3)
      (h : stdSimplex.δ i ≫ stdSimplex.δ j = stdSimplex.δ i' ≫ stdSimplex.δ j') :
      spaces.{u}.δ i (spaces.{u}.δ j (SSet.yonedaEquiv σ)) =
        spaces.{u}.δ i' (spaces.{u}.δ j' (SSet.yonedaEquiv σ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc, h]
  have h12_11 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k; rfl
  have h02_10 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k; rfl
  have h00_01 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; rfl
  have hUpperSrc : spaces.{u}.δ 1 e₂.edge = spaces.{u}.δ 1 ed.edge := by
    rw [← hUpper_d₂, ← hUpper_d₁]; exact hδδ _ 1 2 1 1 h12_11
  have hUpperMid : spaces.{u}.δ 0 e₂.edge = spaces.{u}.δ 1 v₁.edge := by
    rw [← hUpper_d₂, ← hUpper_d₀]; exact hδδ _ 0 2 1 0 h02_10
  have hUpperTgt : spaces.{u}.δ 0 v₁.edge = spaces.{u}.δ 0 ed.edge := by
    rw [← hUpper_d₀, ← hUpper_d₁]; exact hδδ _ 0 0 0 1 h00_01
  have hLowerSrc : spaces.{u}.δ 1 v₀.edge = spaces.{u}.δ 1 ed.edge := by
    rw [← hLower_d₂, ← hLower_d₁]; exact hδδ _ 1 2 1 1 h12_11
  have hLowerMid : spaces.{u}.δ 0 v₀.edge = spaces.{u}.δ 1 e₁.edge := by
    rw [← hLower_d₂, ← hLower_d₀]; exact hδδ _ 0 2 1 0 h02_10
  have hLowerTgt : spaces.{u}.δ 0 e₁.edge = spaces.{u}.δ 0 ed.edge := by
    rw [← hLower_d₀, ← hLower_d₁]; exact hδδ _ 0 0 0 1 h00_01
  let e₂' : spaces.{u}.Edge (spaces.{u}.δ 1 ed.edge) (spaces.{u}.δ 1 v₁.edge) :=
    Edge.mk e₂.edge hUpperSrc hUpperMid
  let v₁' : spaces.{u}.Edge (spaces.{u}.δ 1 v₁.edge) (spaces.{u}.δ 0 ed.edge) :=
    Edge.mk v₁.edge rfl hUpperTgt
  let v₀' : spaces.{u}.Edge (spaces.{u}.δ 1 ed.edge) (spaces.{u}.δ 1 e₁.edge) :=
    Edge.mk v₀.edge hLowerSrc hLowerMid
  let e₁' : spaces.{u}.Edge (spaces.{u}.δ 1 e₁.edge) (spaces.{u}.δ 0 ed.edge) :=
    Edge.mk e₁.edge rfl hLowerTgt
  have hv₀' : IsIso (SSet.HomotopyCategory.homMk v₀') :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hv₀).map fun I ↦ I.ofEq rfl)
  have hv₁' : IsIso (SSet.HomotopyCategory.homMk v₁') :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hv₁).map fun I ↦ I.ofEq rfl)
  have he₁' : IsIso (SSet.HomotopyCategory.homMk e₁') :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 h₁).map fun I ↦ I.ofEq rfl)
  have hCompUpper : Edge.CompStruct e₂' v₁' ed :=
    ⟨SSet.yonedaEquiv (σUpper ≫ H), hUpper_d₂, hUpper_d₀, hUpper_d₁⟩
  have hCompLower : Edge.CompStruct v₀' e₁' ed :=
    ⟨SSet.yonedaEquiv (σLower ≫ H), hLower_d₂, hLower_d₀, hLower_d₁⟩
  have hEdIso : IsIso (SSet.HomotopyCategory.homMk ed) := by
    rw [← SSet.HomotopyCategory.homMk_comp_homMk hCompLower]
    infer_instance
  have hProdIso : IsIso (SSet.HomotopyCategory.homMk e₂' ≫ SSet.HomotopyCategory.homMk v₁') := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk hCompUpper]
    exact hEdIso
  have he₂'Iso : IsIso (SSet.HomotopyCategory.homMk e₂') :=
    IsIso.of_isIso_comp_right (SSet.HomotopyCategory.homMk e₂') (SSet.HomotopyCategory.homMk v₁')
  exact (isIso_homMk_iff_nonempty_invStruct e₂).2
    (((isIso_homMk_iff_nonempty_invStruct e₂').1 he₂'Iso).map fun I ↦ I.ofEq rfl)

private theorem evalAtVertex_pre_local {I J X : SSet.{v}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app X ≫ evalAtVertex t X = evalAtVertex (i.app (op ⦋0⦌) t) X := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre i).app X), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_of_covariantPresheaf_on_generators {C B : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (f : B ⟶ C)
    (hGen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    {x y : C _⦋0⦌} (e : C.Edge x y)
    (hGenIso : ∀ b : B _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.yonedaEquiv.symm e.edge) ≫
        covariantPresheaf (f.app (op ⦋0⦌) b)))))) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let : C.op.Quasicategory := quasicategory_op
  let F := SSet.uliftFunctor.{u + 2, u + 1}
  let eLift : (Δ[1] : SSet.{u + 2}) ⟶ F.obj C :=
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ F.map (SSet.yonedaEquiv.symm e.edge)
  let fam0 : F.obj C.op ⟶ (ihom (F.obj C.op.op)).obj spaces.{u + 1} :=
    mappingSpaceFamily (A := C.op) (fst C.op.op C.op) (snd C.op.op C.op)
  have hFam0Eq : fam0 = curry (Functor.LaxMonoidal.μ F C.op.op C.op ≫ printedYonedaMap C.op) := by
    dsimp only [fam0]
    rw [mappingSpaceFamily_eq, lift_fst_snd, F.map_id, Category.id_comp]
  let fam : F.obj C.op ⟶ (ihom (F.obj C)).obj spaces.{u + 1} :=
    fam0 ≫ (pre (F.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{u + 1}
  have hFamEval (t : (F.obj C) _⦋0⦌) :
      fam ≫ evalAtVertex t spaces.{u + 1} =
        curry (Functor.LaxMonoidal.μ F C.op.op C.op ≫ printedYonedaMap C.op) ≫
          evalAtVertex ((F.map (opFunctorCompOpFunctorIso.app C).inv).app (op ⦋0⦌) t) spaces.{u + 1} := by
    dsimp only [fam]
    rw [Category.assoc, evalAtVertex_pre_local, hFam0Eq]
  have hFamVertex (z : C _⦋0⦌) :
      fam.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm z)) =
        SSet.functionSpaceVertexEquiv (F.obj C) spaces.{u + 1} (covariantPresheaf z) := by
    have hv0 : SSet.functionSpaceVertexEquiv (F.obj C.op.op) spaces.{u + 1}
        (printedYonedaPresheaf (opObjEquiv.symm z)) =
        fam0.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm z)) := by
      have h1 := mappingSpaceFamily_vertex (A := C.op) (fst C.op.op C.op) (snd C.op.op C.op)
        (opObjEquiv.symm z)
      rw [lift_fst, lift_snd, ← printedYonedaPresheaf_eq_mappingSpaceDiagram] at h1
      change (functorSimplicialSetVertexEquiv (F.obj C.op.op) spaces.{u + 1}).symm
        (printedYonedaPresheaf (opObjEquiv.symm z)) = _
      exact (Equiv.symm_apply_eq _).2 h1.symm
    change ((pre (F.map (opFunctorCompOpFunctorIso.app C).inv)).app spaces.{u + 1}).app (op ⦋0⦌)
      (fam0.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm z))) = _
    rw [← hv0]
    exact functionSpaceVertexEquiv_pre (F.map (opFunctorCompOpFunctorIso.app C).inv)
      (printedYonedaPresheaf (opObjEquiv.symm z))
  apply isIso_homMk_of_covariantPresheaf_all e
  intro z
  obtain ⟨K, _, _, d, c, hcd, hc, ⟨ez⟩⟩ := hGen z
  let M : SSet.{u + 2} := F.obj K.op
  let pOp : simplicialLeftCone K.op ⟶ C.op := oppositeCoconeDiagram (K := K) c
  let pLift : simplicialLeftCone M ⟶ F.obj C.op :=
    (printedYonedaLiftedConeIso K.op).inv ≫ F.map pOp
  have hpLiftLim : IsLimitDiagram pLift :=
    isLimitDiagram_printedYonedaLiftedCone pOp ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc)
  let Q : simplicialLeftCone M ⊗ Δ[1] ⟶ spaces.{u + 1} :=
    (β_ (simplicialLeftCone M) Δ[1]).hom ≫
      uncurry (pLift ≫ fam ≫ (pre eLift).app spaces.{u + 1})
  have hQend (v : (Δ[1] : SSet.{u + 2}) _⦋0⦌) :
      lift (𝟙 (simplicialLeftCone M)) (SSet.const v) ≫ Q =
        pLift ≫ fam ≫ evalAtVertex (eLift.app (op ⦋0⦌) v) spaces.{u + 1} := by
    dsimp only [Q]
    rw [← Category.assoc]
    have hSwap : lift (𝟙 (simplicialLeftCone M)) (SSet.const v) ≫ (β_ (simplicialLeftCone M) Δ[1]).hom =
        lift (SSet.const v) (𝟙 (simplicialLeftCone M)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hSwap, uncurry_natural_left, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
    have hLift : (lift (SSet.const v) (𝟙 (simplicialLeftCone M)) ≫ (Δ[1] ◁ pLift)) ≫
        (eLift ▷ F.obj C.op) =
        pLift ≫ lift (SSet.const (eLift.app (op ⦋0⦌) v)) (𝟙 (F.obj C.op)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp, SSet.comp_const]
      · simp
    rw [hLift, Category.assoc]
    congr 1
  have hQ₀ : IsLimitDiagram (SSet.ι₀ ≫ Q) := by
    have hEq : SSet.ι₀ ≫ Q =
        pLift ≫ curry (Functor.LaxMonoidal.μ F C.op.op C.op ≫ printedYonedaMap C.op) ≫
          evalAtVertex ((F.map (opFunctorCompOpFunctorIso.app C).inv).app (op ⦋0⦌)
            (eLift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) spaces.{u + 1} := by
      have hι := hQend (stdSimplex.obj₀Equiv.symm 0)
      change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Q = _
      rw [hι, hFamEval]
    rw [hEq]
    exact isLimitDiagram_printedYoneda_evaluation pLift hpLiftLim _
  have hQ₁ : IsLimitDiagram (SSet.ι₁ ≫ Q) := by
    have hEq : SSet.ι₁ ≫ Q =
        pLift ≫ curry (Functor.LaxMonoidal.μ F C.op.op C.op ≫ printedYonedaMap C.op) ≫
          evalAtVertex ((F.map (opFunctorCompOpFunctorIso.app C).inv).app (op ⦋0⦌)
            (eLift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) spaces.{u + 1} := by
      have hι := hQend (stdSimplex.obj₀Equiv.symm 1)
      change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Q = _
      rw [hι, hFamEval]
    rw [hEq]
    exact isLimitDiagram_printedYoneda_evaluation pLift hpLiftLim _
  have hQedge (m : (simplicialLeftCone M) _⦋0⦌) (u₀ : C _⦋0⦌)
      (hm : pLift.app (op ⦋0⦌) m = ULift.up (opObjEquiv.symm u₀)) :
      cylinderEdge Q m = SSet.yonedaEquiv (eLift ≫ covariantPresheaf u₀) := by
    change SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ Q) = _
    congr 1
    dsimp only [Q]
    rw [← Category.assoc]
    have hSwap : lift (SSet.const m) (𝟙 Δ[1]) ≫ (β_ (simplicialLeftCone M) Δ[1]).hom =
        lift (𝟙 Δ[1]) (SSet.const m) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hSwap, uncurry_natural_left, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
    have hPair : (lift (𝟙 Δ[1]) (SSet.const m) ≫ (Δ[1] ◁ pLift)) ≫ (eLift ▷ F.obj C.op) =
        eLift ≫ lift (𝟙 (F.obj C)) (SSet.const (ULift.up (opObjEquiv.symm u₀))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.const_comp, SSet.comp_const, hm]
    rw [hPair, Category.assoc]
    congr 1
    have hV := hFamVertex u₀
    have h2 := uncurry_functionSpaceDiagramPoint (covariantPresheaf u₀) (Δ[0] : SSet.{u + 2})
    rw [show (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h2
    change uncurry (SSet.yonedaEquiv.symm
      (SSet.functionSpaceVertexEquiv (F.obj C) spaces.{u + 1} (covariantPresheaf u₀))) = _ at h2
    rw [← hV, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left] at h2
    have hLift2 : lift (𝟙 (F.obj C)) (SSet.const (Y := F.obj C.op) (ULift.up (opObjEquiv.symm u₀))) =
        lift (𝟙 (F.obj C))
          (SSet.const (Y := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
          (F.obj C ◁ SSet.const (X := (Δ[0] : SSet.{u + 2})) (Y := F.obj C.op)
            (ULift.up (opObjEquiv.symm u₀))) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [hLift2, Category.assoc, h2, lift_fst_assoc, Category.id_comp]
  have hQbase : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      ((simplicialLeftConeDiagram.app M ▷ Δ[1]) ≫ Q) := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro m
    let k : K _⦋0⦌ := opObjEquiv m.down
    have hm : m = ULift.up (opObjEquiv.symm k) := ULift.ext (Equiv.symm_apply_apply _ _).symm
    have hRest : simplicialLeftConeDiagram.app K.op ≫ pOp =
        opFunctor.map (simplicialRightConeDiagram.app K ≫ c) :=
      oppositeCoconeDiagram_restrict (K := K) c
    have hv : pLift.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app M).app (op ⦋0⦌) m) =
        ULift.up (opObjEquiv.symm (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k))) := by
      change (simplicialLeftConeDiagram.app M ≫ pLift).app (op ⦋0⦌) m = _
      dsimp only [pLift]
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp, hRest, hcd, hm]
      rfl
    have hCylEq : cylinderEdge ((simplicialLeftConeDiagram.app M ▷ Δ[1]) ≫ Q) m =
        cylinderEdge Q ((simplicialLeftConeDiagram.app M).app (op ⦋0⦌) m) := by
      change SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫
        (simplicialLeftConeDiagram.app M ▷ Δ[1]) ≫ Q) = _
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      rfl
    rw [hCylEq, hQedge _ _ hv]
    exact hGenIso (d.app (op ⦋0⦌) k)
  have hQeq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder Q :=
    isEquivalenceCylinder_of_isLimitDiagram_of_base Q hQ₀ hQ₁ hQbase
  have hApexVal : pLift.app (op ⦋0⦌) (simplicialLeftConeVertex M) =
      ULift.up (opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    have hVertInv : (printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌) (simplicialLeftConeVertex M) =
        ULift.up (simplicialLeftConeVertex K.op) := by
      let w : (simplicialLeftCone K.op) _⦋0⦌ :=
        ((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌) (simplicialLeftConeVertex M)).down
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) K.op w with ⟨v, hv⟩ | ⟨k, hk⟩
      · have hv0 : v = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        subst hv0
        apply ULift.ext
        change w = simplicialLeftConeVertex K.op
        rw [← hv]
        exact yonedaEquiv_zero_eq (simplicialLeftConePoint.app K.op)
      · exfalso
        let k' : M _⦋0⦌ := ULift.up k
        have hIm : (printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
            ((simplicialLeftConeDiagram.app M).app (op ⦋0⦌) k') =
            (printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌) (simplicialLeftConeVertex M) := by
          have hD := ConcreteCategory.congr_hom
            (NatTrans.congr_app (printedYonedaLiftedConeIso_diagram K.op) (op ⦋0⦌)) k'
          change (printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
            ((simplicialLeftConeDiagram.app M).app (op ⦋0⦌) k') =
            ULift.up ((simplicialLeftConeDiagram.app K.op).app (op ⦋0⦌) k) at hD
          rw [hD]
          apply ULift.ext
          exact hk
        have hEqM : (simplicialLeftConeDiagram.app M).app (op ⦋0⦌) k' =
            simplicialLeftConeVertex M := by
          have h := congrArg ((printedYonedaLiftedConeIso K.op).hom.app (op ⦋0⦌)) hIm
          have hIso : ∀ x, (printedYonedaLiftedConeIso K.op).hom.app (op ⦋0⦌)
              ((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌) x) = x := fun x ↦
            ConcreteCategory.congr_hom
              (NatTrans.congr_app (printedYonedaLiftedConeIso K.op).inv_hom_id (op ⦋0⦌)) x
          simpa only [hIso] using h
        let sep : simplicialLeftCone M ⟶ (Δ[1] : SSet.{u + 2}) :=
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.isTerminalObj₀.from M) ≫
            (simplicialJoinStdIso.{u + 2} 0 0).hom
        have hSepL : sep.app (op ⦋0⦌) (simplicialLeftConeVertex M) =
            stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
          have h1 : simplicialLeftConePoint.app M ≫ sep = stdSimplex.δ (1 : Fin 2) := by
            dsimp only [sep]
            change simplicialJoinInl Δ[0] M ≫ _ = _
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
              simplicialJoinStdIso_inl 0 0]
            change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
            congr 1; ext i; fin_cases i; rfl
          have h2 := congrArg SSet.yonedaEquiv h1
          rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h2
          exact h2
        have hSepR : sep.app (op ⦋0⦌) ((simplicialLeftConeDiagram.app M).app (op ⦋0⦌) k') =
            stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
          have h1 : simplicialLeftConeDiagram.app M ≫ sep =
              stdSimplex.isTerminalObj₀.from M ≫ stdSimplex.δ (0 : Fin 2) := by
            dsimp only [sep]
            change simplicialJoinInr Δ[0] M ≫ _ = _
            rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
              simplicialJoinStdIso_inr 0 0]
            congr 1
            change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
            congr 1; ext i; fin_cases i; rfl
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) k'
          rw [stdSimplex.δ_zero_eq_const] at h2
          exact h2
        have h01 : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u + 2}) _⦋0⦌) =
            stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
          rw [← hSepL, ← hEqM, hSepR]
        have h01' := congrArg stdSimplex.obj₀Equiv h01
        simp only [Equiv.apply_symm_apply] at h01'
        exact absurd h01' (by decide)
    have h2 : simplicialLeftConePoint.app K.op ≫ pOp =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
      dsimp only [pOp, oppositeCoconeDiagram]
      have h3 := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h3
      have h4 := congrArg ((stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ ·) h3
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h4
      change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫ _ = _
      rw [← Category.assoc, ← h4, Category.assoc, ← opFunctor.map_comp]
      rfl
    have hconst : simplicialRightConePoint.app K ≫ c =
        SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl
    have hop : (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) : (Δ[0] : SSet.{u + 1}) ⟶ C) =
        SSet.const (opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      change opObjEquiv.symm (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) = _
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, C.map_id]
      rfl
    have h3 : pOp.app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
        opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      have hApp := congrArg SSet.yonedaEquiv (by rw [h2, hconst, hop] :
        simplicialLeftConePoint.app K.op ≫ pOp =
          SSet.const (opObjEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K))))
      rw [SSet.yonedaEquiv_const] at hApp
      exact hApp
    change (F.map pOp).app (op ⦋0⦌)
      ((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌) (simplicialLeftConeVertex M)) = _
    rw [hVertInv]
    exact congrArg ULift.up h3
  have hApexIso : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (eLift ≫ covariantPresheaf (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))))) := by
    have hE := hQedge (simplicialLeftConeVertex M) _ hApexVal
    have hQ := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff Q).1
      hQeq (simplicialLeftConeVertex M)
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hQ).map fun I ↦ I.ofEq hE)
  exact isIso_covariantPresheaf_of_iso e ez hApexIso

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_covariantPresheaf_comp_rightAdjoint
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (x : C _⦋0⦌) :
    AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map g ≫ covariantPresheaf x)
      (covariantPresheaf (f.app (op ⦋0⦌) x)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let F := SSet.uliftFunctor.{u + 1, u}
  have hPres : AreHomotopic
      (F.map (opFunctor.map (opFunctor.map g)) ≫ printedYonedaPresheaf (opObjEquiv.symm x))
      (printedYonedaPresheaf ((opFunctor.map f).app (op ⦋0⦌) (opObjEquiv.symm x))) :=
    hAdj.op.areHomotopic_printedYonedaPresheaf (opObjEquiv.symm x)
  have h1 := hPres.comp_left (F.map (opFunctorCompOpFunctorIso.app D).inv)
  have hNat : (opFunctorCompOpFunctorIso.app D).inv ≫ opFunctor.map (opFunctor.map g) =
      g ≫ (opFunctorCompOpFunctorIso.app C).inv :=
    (opFunctorCompOpFunctorIso.inv.naturality g).symm
  have hL : F.map (opFunctorCompOpFunctorIso.app D).inv ≫
      F.map (opFunctor.map (opFunctor.map g)) ≫ printedYonedaPresheaf (opObjEquiv.symm x) =
      F.map g ≫ covariantPresheaf x := by
    rw [← Category.assoc, ← Functor.map_comp, hNat, Functor.map_comp, Category.assoc]
  rwa [hL] at h1

private theorem isIso_homMk_of_isIso_opEdge {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : C.Edge x y)
    (hOp : @IsIso C.op.HomotopyCategory _ _ _ (SSet.HomotopyCategory.homMk (opEdge e))) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨invOp⟩ := (isIso_homMk_iff_nonempty_invStruct (opEdge e)).1 hOp
  let g : C.Edge y x := Edge.mk (SSet.opObjEquiv invOp.inv.edge)
    (by
      rw [SSet.δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl, invOp.inv.tgt_eq,
        Equiv.apply_symm_apply])
    (by
      rw [SSet.δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl, invOp.inv.src_eq,
        Equiv.apply_symm_apply])
  have hopId (w : C _⦋0⦌) :
      SSet.opObjEquiv (X := C) (Edge.id (SSet.opObjEquiv.symm w)).edge = (Edge.id w).edge := by
    simp only [Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply, show (0 : Fin 1).rev = 0 from rfl]
  have hComp1 : Edge.CompStruct g e (Edge.id y) :=
    Edge.CompStruct.mk (SSet.opObjEquiv invOp.homInvId.simplex)
      (by
        rw [SSet.δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl, invOp.homInvId.d₀]; rfl)
      (by
        rw [SSet.δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl, invOp.homInvId.d₂,
          opEdge_edge, Equiv.apply_symm_apply])
      (by
        rw [SSet.δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl, invOp.homInvId.d₁, hopId])
  have hComp2 : Edge.CompStruct e g (Edge.id x) :=
    Edge.CompStruct.mk (SSet.opObjEquiv invOp.invHomId.simplex)
      (by
        rw [SSet.δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl, invOp.invHomId.d₀,
          opEdge_edge, Equiv.apply_symm_apply])
      (by
        rw [SSet.δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl, invOp.invHomId.d₂]; rfl)
      (by
        rw [SSet.δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl, invOp.invHomId.d₁, hopId])
  exact (isIso_homMk_iff_nonempty_invStruct e).2 ⟨⟨g, hComp2, hComp1⟩⟩

set_option backward.isDefEq.respectTransparency false in
private def rightMappingComponentsEquiv {A : SSet.{u}} [A.Quasicategory] (v w : A _⦋0⦌) :
    π₀ (LeanFormalizations.Quasicategories.rightMappingSpace v w) ≃
      (SSet.HomotopyCategory.mk v ⟶ SSet.HomotopyCategory.mk w) := by
  let k := rightMappingSpaceToCylinderFiber v w
  have hg : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber v w)
  have hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hg)
  exact (Equiv.ofBijective (mapπ₀ k) hπ).trans (cylinderMappingFiberComponentsEquiv v w)

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingComponentsEquiv_mk {A : SSet.{u}} [A.Quasicategory] (v w : A _⦋0⦌)
    (s : (LeanFormalizations.Quasicategories.rightMappingSpace v w) _⦋0⦌) :
    rightMappingComponentsEquiv v w (π₀.mk s) =
      SSet.HomotopyCategory.homMk (rightMappingSpaceVertexEquiv v w s) := by
  let k := rightMappingSpaceToCylinderFiber v w
  change cylinderMappingFiberComponentsEquiv v w (mapπ₀ k (π₀.mk s)) = _
  rw [mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
  congr 1
  let e := rightMappingSpaceVertexEquiv v w s
  let m : (Δ[1] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm e.edge
  let a : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let b : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hm0 : m.app (op ⦋0⦌) a = v := by
    rw [← SSet.yonedaEquiv_const (X := A) (m.app (op ⦋0⦌) a), ← SSet.const_comp,
      ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
  have hm1 : m.app (op ⦋0⦌) b = w := by
    rw [← SSet.yonedaEquiv_const (X := A) (m.app (op ⦋0⦌) b), ← SSet.const_comp,
      ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]
  have hMain : ∀ (v' w' : A _⦋0⦌) (hv' : m.app (op ⦋0⦌) a = v') (hw' : m.app (op ⦋0⦌) b = w')
      (s' : (LeanFormalizations.Quasicategories.rightMappingSpace v' w') _⦋0⦌)
      (hs' : (rightMappingSpaceVertexEquiv v' w' s').edge = e.edge),
      cylinderMappingFiberVertexEquiv v' w' ((rightMappingSpaceToCylinderFiber v' w').app (op ⦋0⦌) s') =
        rightMappingSpaceVertexEquiv v' w' s' := by
    intro v' w' hv' hw' s' hs'
    subst hv' hw'
    let u : (Δ[1] : SSet.{u}).Edge a b :=
      Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
          SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
          SSet.yonedaEquiv_const])
    let s₀ : (LeanFormalizations.Quasicategories.rightMappingSpace a b) _⦋0⦌ :=
      (rightMappingSpaceVertexEquiv a b).symm u
    have hMapS₀ : (LeanFormalizations.Quasicategories.rightMappingSpaceMap m a b).app (op ⦋0⦌) s₀ = s' := by
      apply SSet.yonedaEquiv.symm.injective
      apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u})
        (m.app (op ⦋0⦌) a) (m.app (op ⦋0⦌) b)).injective
      apply Subtype.ext
      rw [show SSet.yonedaEquiv.symm
          ((LeanFormalizations.Quasicategories.rightMappingSpaceMap m a b).app (op ⦋0⦌) s₀) =
          SSet.yonedaEquiv.symm s₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap m a b by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]]
      rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
        rightMappingSpaceHomEquiv_vertex_val a b s₀,
        rightMappingSpaceHomEquiv_vertex_val (m.app (op ⦋0⦌) a) (m.app (op ⦋0⦌) b) s',
        Equiv.apply_symm_apply, hs', Category.assoc]
      congr 1
      change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) ≫ m =
        SSet.yonedaEquiv.symm e.edge
      rw [Equiv.symm_apply_apply, Category.id_comp]
    have hNat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (rightMappingSpaceToCylinderFiber_naturality m a b) (op ⦋0⦌)) s₀
    change (cylinderMappingFiberMap m a b).app (op ⦋0⦌)
        ((rightMappingSpaceToCylinderFiber a b).app (op ⦋0⦌) s₀) =
      (rightMappingSpaceToCylinderFiber (m.app (op ⦋0⦌) a) (m.app (op ⦋0⦌) b)).app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.rightMappingSpaceMap m a b).app (op ⦋0⦌) s₀) at hNat
    rw [hMapS₀] at hNat
    rw [← hNat, cylinderMappingFiberVertexEquiv_naturality]
    have hEdgeΔ1 : cylinderMappingFiberVertexEquiv a b
        ((rightMappingSpaceToCylinderFiber a b).app (op ⦋0⦌) s₀) = u := by
      apply Edge.ext
      apply stdSimplex.ext
      intro i
      fin_cases i
      · have h0 := (cylinderMappingFiberVertexEquiv a b
          ((rightMappingSpaceToCylinderFiber a b).app (op ⦋0⦌) s₀)).src_eq
        exact congrArg (fun t ↦ (stdSimplex.obj₀Equiv t : Fin 2)) h0
      · have h1 := (cylinderMappingFiberVertexEquiv a b
          ((rightMappingSpaceToCylinderFiber a b).app (op ⦋0⦌) s₀)).tgt_eq
        exact congrArg (fun t ↦ (stdSimplex.obj₀Equiv t : Fin 2)) h1
    rw [hEdgeΔ1]
    apply Edge.ext
    rw [Edge.map_edge, hs']
    change m.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = e.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact hMain v w hm0 hm1 s rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_unit_with_isIso_on_image {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint f g)
    (hg : SimplicialMap.IsFullyFaithful g) :
    ∃ η : AdjunctionUnitTransformation f g,
      ∀ y : D _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (η.component (g.app (op ⦋0⦌) y))) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hAdj
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hgop : SimplicialMap.IsFullyFaithful (opFunctor.map g) := SimplicialMap.isFullyFaithful_op hg
  refine ⟨η, fun y ↦ ?_⟩
  let gy := g.app (op ⦋0⦌) y
  let e := η.component gy
  let eOp := opEdge e
  have hBijPost (z : D _⦋0⦌) :
      Function.Bijective (fun α : SSet.HomotopyCategory.mk (opObjEquiv.symm (g.app (op ⦋0⦌) z)) ⟶
        SSet.HomotopyCategory.mk (opObjEquiv.symm ((f ≫ g).app (op ⦋0⦌) gy)) ↦
        α ≫ SSet.HomotopyCategory.homMk eOp) := by
    have hComp : IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison gy z)) := hη gy z
    have hMapHI := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      (opFunctor.map g)).1 hgop (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy))
    have hMapIsoH : IsIso (toKanHomotopyCategory.map
        (HigherToposTheory.rightMappingSpaceMap (opFunctor.map g)
          (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy)))) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hMapHI)
    have hMapIso : IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g)
          (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy)))) := by
      have hNat := congrArg toKanHomotopyCategory.map
        (rightMappingSpaceIso_naturality (opFunctor.map g)
          (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy)))
      rw [Functor.map_comp, Functor.map_comp] at hNat
      have hL : IsIso (toKanHomotopyCategory.map
          (HigherToposTheory.rightMappingSpaceMap (opFunctor.map g)
            (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy))) ≫
          toKanHomotopyCategory.map
            (rightMappingSpaceIso ((opFunctor.map g).app (op ⦋0⦌) (opObjEquiv.symm z))
              ((opFunctor.map g).app (op ⦋0⦌) (opObjEquiv.symm (f.app (op ⦋0⦌) gy)))).hom) := by
        infer_instance
      rw [hNat] at hL
      exact IsIso.of_isIso_comp_left
        (toKanHomotopyCategory.map
          (rightMappingSpaceIso (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy))).hom) _
    have hPostIso : IsIso (toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) eOp)) := by
      have hEq : toKanHomotopyCategory.map (η.mappingSpaceComparison gy z) =
          toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
            (opFunctor.map g) (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy))) ≫
          toKanHomotopyCategory.map
            (rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) eOp) := by
        rw [← Functor.map_comp]; rfl
      rw [hEq] at hComp
      exact IsIso.of_isIso_comp_left
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map g) (opObjEquiv.symm z) (opObjEquiv.symm (f.app (op ⦋0⦌) gy)))) _
    have hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory
      (rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) eOp) hPostIso
    let e₁ := rightMappingComponentsEquiv (opObjEquiv.symm (g.app (op ⦋0⦌) z))
      (opObjEquiv.symm ((f ≫ g).app (op ⦋0⦌) gy))
    let e₂ := rightMappingComponentsEquiv (opObjEquiv.symm (g.app (op ⦋0⦌) z))
      (opObjEquiv.symm gy)
    have hComm : (fun α ↦ α ≫ SSet.HomotopyCategory.homMk eOp) = e₂ ∘ mapπ₀
        (rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) z)) eOp) ∘ e₁.symm := by
      funext α
      obtain ⟨c, rfl⟩ := e₁.surjective α
      obtain ⟨s, rfl⟩ := π₀.mk_surjective c
      simp only [Function.comp_apply, Equiv.symm_apply_apply, mapπ₀_mk]
      simp only [e₁, e₂, rightMappingComponentsEquiv_mk]
      exact SSet.HomotopyCategory.homMk_comp_homMk
        (rightMappingSpacePostcompose_triangle (opObjEquiv.symm (g.app (op ⦋0⦌) z)) eOp s)
    rw [hComm]
    exact e₂.bijective.comp (hπ.comp e₁.symm.bijective)
  obtain ⟨r, hr⟩ := (hBijPost y).2 (𝟙 (SSet.HomotopyCategory.mk (opObjEquiv.symm gy)))
  dsimp only at hr
  have hl : SSet.HomotopyCategory.homMk eOp ≫ r =
      𝟙 (SSet.HomotopyCategory.mk (opObjEquiv.symm ((f ≫ g).app (op ⦋0⦌) gy))) := by
    apply (hBijPost (f.app (op ⦋0⦌) gy)).1
    change (SSet.HomotopyCategory.homMk eOp ≫ r) ≫ SSet.HomotopyCategory.homMk eOp =
      𝟙 _ ≫ SSet.HomotopyCategory.homMk eOp
    rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  exact isIso_homMk_of_isIso_opEdge e ⟨⟨r, hl, hr⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- If `f : C ⟶ D ⊣ g : D ⟶ C` is a localization adjunction (`g` fully faithful) between
accessible quasicategories, then the right adjoint `g` is `τ`-continuous for some `u`-small regular
cardinal `τ`. -/
theorem exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint f g)
    (hg : SimplicialMap.IsFullyFaithful g)
    (hAccC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hAccD : IsAccessibleQuasicategory.{u, u + 1} D) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} g τ ∧
      HasSmallKappaFilteredColimits.{u + 1, u, u} C τ := by
  obtain ⟨_, κC, hAccCκ⟩ := hAccC
  obtain ⟨_, κD, hAccDκ⟩ := hAccD
  obtain ⟨hColC, B, hBq, hSmallB, fB, hfB, hCompB, hGenC⟩ := hAccCκ
  have hRank (b : B _⦋0⦌) := hAccDκ.exists_compact_rank (f.app (op ⦋0⦌) (fB.app (op ⦋0⦌) b))
  let : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
  let ρ : Shrink.{u} (B _⦋0⦌) → Cardinal.{u} := fun b ↦ (hRank ((equivShrink.{u} (B _⦋0⦌)).symm b)).choose
  let μ : Cardinal.{u} := max (max κC κD) (⨆ b, ρ b)
  let τ : Cardinal.{u} := Order.succ μ
  have hμInf : Cardinal.aleph0 ≤ μ :=
    hColC.isRegular.aleph0_le.trans ((le_max_left κC κD).trans (le_max_left _ _))
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ hμInf
  have hκCτ : κC ≤ τ := ((le_max_left κC κD).trans (le_max_left _ _)).trans (Order.le_succ μ)
  have hκDτ : κD ≤ τ := ((le_max_right κC κD).trans (le_max_left _ _)).trans (Order.le_succ μ)
  have hColCτ : HasSmallKappaFilteredColimits.{u + 1, u, u} C τ := hColC.of_le hτReg hκCτ
  have hColDτ : HasSmallKappaFilteredColimits.{u + 1, u, u} D τ := hAccDκ.1.of_le hτReg hκDτ
  have hCompCτ (b : B _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ (fB.app (op ⦋0⦌) b) :=
    (hCompB b).of_le hτReg hκCτ
  have hCompDτ (b : B _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (fB.app (op ⦋0⦌) b)) := by
    let b' : Shrink.{u} (B _⦋0⦌) := equivShrink.{u} (B _⦋0⦌) b
    have hSpec := (hRank ((equivShrink.{u} (B _⦋0⦌)).symm b')).choose_spec
    have hEq : (equivShrink.{u} (B _⦋0⦌)).symm b' = b := Equiv.symm_apply_apply _ b
    have hLe : ρ b' ≤ τ :=
      ((le_ciSup Cardinal.bddAbove_of_small b').trans (le_max_right _ _)).trans
        (Order.le_succ μ)
    have hComp' : IsKappaCompactObject.{u + 1, u, u} τ
        (f.app (op ⦋0⦌) (fB.app (op ⦋0⦌) ((equivShrink.{u} (B _⦋0⦌)).symm b'))) :=
      hSpec.2.2.of_le hτReg hLe
    rwa [hEq] at hComp'
  obtain ⟨η, hηImage⟩ := exists_unit_with_isIso_on_image hAdj hg
  refine ⟨τ, ⟨hColDτ, inferInstance, fun {K} _ hK c hc ↦ ?_⟩, hColCτ⟩
  let q : K ⟶ D := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨c', hc'Base, hc'Col⟩ := hColCτ.exists_colimit hK (q ≫ g)
  obtain ⟨hc'fCol, _, _, E, hEeq, hE₀, _, hE₁Base, hE₁Col⟩ :=
    hAdj.localizationColimit hg q c' hc'Base hc'Col
  have hHomC'f : AreHomotopic (c' ≫ f) c :=
    (hE₀ ▸ areHomotopic_of_isEquivalenceCylinder E hEeq).trans
      (areHomotopic_of_isColimitDiagram_same_base hE₁Col hc hE₁Base)
  have hHomCg : AreHomotopic (c' ≫ f ≫ g) (c ≫ g) := by
    have h := hHomC'f.comp_right g
    rwa [Category.assoc] at h
  refine (isColimitDiagram_iff_of_areHomotopic hHomCg).1 ?_
  -- Show `H := (c' ▷ Δ[1]) ≫ η.h` is an equivalence cylinder from `c'` to `c' ≫ f ≫ g`.
  let H : simplicialRightCone K ⊗ Δ[1] ⟶ C := (c' ▷ Δ[1]) ≫ η.h
  have hH₀ : SSet.ι₀ ≫ H = c' := by
    dsimp only [H]
    rw [SSet.ι₀_comp_assoc, η.h₀, Category.comp_id]
  have hH₁ : SSet.ι₁ ≫ H = c' ≫ f ≫ g := by
    dsimp only [H]
    rw [SSet.ι₁_comp_assoc, η.h₁]
  have hHbase : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H) := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro k
    have hEdge : cylinderEdge ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H) k =
        (η.component (g.app (op ⦋0⦌) (q.app (op ⦋0⦌) k))).edge := by
      have h1 : (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H = ((q ≫ g) ▷ Δ[1]) ≫ η.h := by
        dsimp only [H]
        rw [← Category.assoc, ← comp_whiskerRight, hc'Base]
      rw [h1]
      apply SSet.yonedaEquiv.symm.injective
      rw [η.component_yoneda]
      unfold cylinderEdge
      rw [Equiv.symm_apply_apply]
      change lift (SSet.const k) (𝟙 Δ[1]) ≫ ((q ≫ g) ▷ Δ[1]) ≫ η.h =
        IntervalCorrespondence.intervalEdge (g.app (op ⦋0⦌) (q.app (op ⦋0⦌) k)) ≫ η.h
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 (hηImage (q.app (op ⦋0⦌) k))).map fun I ↦
        I.ofEq hEdge.symm)
  -- For every generator `b : B _⦋0⦌`, the apex edge `η_{colimitConeApex c'}` is sent to an iso
  -- in `spaces.{u + 1}` by `covariantPresheaf (fB b)`.
  let xApex : C _⦋0⦌ := c'.app (op ⦋0⦌) (simplicialRightConeVertex K)
  have hApexGen (b : B _⦋0⦌) :
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.yonedaEquiv.symm (η.component xApex).edge) ≫
          covariantPresheaf (fB.app (op ⦋0⦌) b))))) := by
    let F := SSet.uliftFunctor.{u + 2, u + 1}
    let K' := F.obj K
    let : FunctorToTypes.Small.{u} K' := IndAmbient.small_lift.{u + 1, u + 2} K
    have hK' : IsKappaFiltered K' τ :=
      (isKappaFiltered_iff_shared K' τ).2
        ((isKappaFiltered_ulift_iff K τ).2 ((isKappaFiltered_iff_shared K τ).1 hK))
    let eJoin : F.obj (simplicialRightCone K) ≅ simplicialRightCone K' :=
      uliftJoinStdIso.{u + 1, u + 2} K ⦋0⦌
    let Hlift : simplicialRightCone K' ⊗ Δ[1] ⟶ spaces.{u + 1} :=
      (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
        (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom ≫
        F.map H ≫ covariantPresheaf (fB.app (op ⦋0⦌) b)
    have hι₀Lift : SSet.ι₀ ≫ (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
        (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom =
        eJoin.inv ≫ F.map SSet.ι₀ := by
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      apply CartesianMonoidalCategory.hom_ext
      · have hFst : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
            fst (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (fst _ _) := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
        rw [Category.assoc, Category.assoc, hFst, Category.assoc eJoin.inv, ← Functor.map_comp]
        simp [SSet.ι₀]
      · have hSnd : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
            snd (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (snd _ _) := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
        rw [Category.assoc, Category.assoc, hSnd, Category.assoc eJoin.inv, ← Functor.map_comp]
        simp only [SSet.ι₀, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd]
        apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply ULift.ext; apply stdSimplex.ext; intro i; rfl
    have hι₁Lift : SSet.ι₁ ≫ (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
        (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom =
        eJoin.inv ≫ F.map SSet.ι₁ := by
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      apply CartesianMonoidalCategory.hom_ext
      · have hFst : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
            fst (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (fst _ _) := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
        rw [Category.assoc, Category.assoc, hFst, Category.assoc eJoin.inv, ← Functor.map_comp]
        simp [SSet.ι₁]
      · have hSnd : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
            snd (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (snd _ _) := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
        rw [Category.assoc, Category.assoc, hSnd, Category.assoc eJoin.inv, ← Functor.map_comp]
        simp only [SSet.ι₁, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd]
        apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s
        apply ULift.ext; apply stdSimplex.ext; intro i; rfl
    have hHlift₀ : IsColimitDiagram (SSet.ι₀ ≫ Hlift) := by
      have hEq : SSet.ι₀ ≫ Hlift =
          (eJoin.inv ≫ F.map c') ≫ covariantPresheaf (fB.app (op ⦋0⦌) b) := by
        have hA : SSet.ι₀ ≫ Hlift =
            (SSet.ι₀ ≫ (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
              (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom) ≫
              F.map H ≫ covariantPresheaf (fB.app (op ⦋0⦌) b) := by
          simp only [Hlift, Category.assoc]
        rw [hA, hι₀Lift, Category.assoc, ← Functor.map_comp_assoc, hH₀, Category.assoc]
      rw [hEq]
      have hCont := (isKappaCompactObject_iff_isSmallKappaContinuous_covariantPresheaf
        (fB.app (op ⦋0⦌) b)).1 (hCompCτ b)
      exact hCont.preserves_colimit hK' (eJoin.inv ≫ F.map c')
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} c').2 hc'Col)
    have hHlift₁ : IsColimitDiagram (SSet.ι₁ ≫ Hlift) := by
      have hEq : SSet.ι₁ ≫ Hlift =
          (eJoin.inv ≫ F.map (c' ≫ f)) ≫
            (F.map g ≫ covariantPresheaf (fB.app (op ⦋0⦌) b)) := by
        have hA : SSet.ι₁ ≫ Hlift =
            (SSet.ι₁ ≫ (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
              (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom) ≫
              F.map H ≫ covariantPresheaf (fB.app (op ⦋0⦌) b) := by
          simp only [Hlift, Category.assoc]
        rw [hA, hι₁Lift, Category.assoc, ← Functor.map_comp_assoc, hH₁, ← Category.assoc c' f g,
          Functor.map_comp, Category.assoc, Category.assoc]
      rw [hEq]
      have hContD := (isKappaCompactObject_iff_isSmallKappaContinuous_covariantPresheaf
        (f.app (op ⦋0⦌) (fB.app (op ⦋0⦌) b))).1 (hCompDτ b)
      have hContG := hContD.of_areHomotopic
        (areHomotopic_covariantPresheaf_comp_rightAdjoint hAdj (fB.app (op ⦋0⦌) b)).symm
      exact hContG.preserves_colimit hK' (eJoin.inv ≫ F.map (c' ≫ f))
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} (c' ≫ f)).2 hc'fCol)
    have hHliftBase : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
        ((simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫ Hlift) := by
      rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
      intro k'
      have hDiagInv : simplicialRightConeDiagram.app K' ≫ eJoin.inv =
          F.map (simplicialRightConeDiagram.app K) := by
        apply (Iso.comp_inv_eq _).2
        exact (uliftJoinStdIso_inl.{u + 1, u + 2} K ⦋0⦌).symm
      have hEdge : cylinderEdge ((simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫ Hlift) k' =
          (covariantPresheaf (fB.app (op ⦋0⦌) b)).app (op ⦋1⦌)
            (ULift.up (cylinderEdge ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H) k'.down)) := by
        have hComp : lift (SSet.const k') (𝟙 Δ[1]) ≫
            (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫ Hlift =
            (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
              F.map (lift (SSet.const k'.down) (𝟙 Δ[1]) ≫
                (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H) ≫
              covariantPresheaf (fB.app (op ⦋0⦌) b) := by
          dsimp only [Hlift]
          have h1 : lift (SSet.const k') (𝟙 Δ[1]) ≫
              (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫
              (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
              (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom =
              (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
                F.map (lift (SSet.const k'.down) (𝟙 Δ[1]) ≫
                  (simplicialRightConeDiagram.app K ▷ Δ[1])) := by
            have hA0 : lift (SSet.const k') (𝟙 Δ[1]) ≫
                (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫
                (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
                (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom =
                (lift (SSet.const k') (𝟙 Δ[1]) ≫
                  (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫
                  (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv)) ≫
                (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom := by
              simp only [Category.assoc]
            rw [hA0, ← Iso.eq_comp_inv]
            apply CartesianMonoidalCategory.hom_ext
            · have hFst : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
                  fst (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (fst _ _) := by
                apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
              rw [Category.assoc ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ _), hFst,
                Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv, ← Functor.map_comp]
              simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
                CartesianMonoidalCategory.whiskerRight_fst_assoc,
                CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
              have hRHS : lift (SSet.const k'.down) (𝟙 Δ[1]) ≫
                  (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ fst (simplicialRightCone K) Δ[1] =
                  SSet.const ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k'.down) := by
                rw [CartesianMonoidalCategory.whiskerRight_fst]
                change lift (SSet.const k'.down) (𝟙 Δ[1]) ≫ fst K Δ[1] ≫
                  simplicialRightConeDiagram.app K = _
                rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]; rfl
              rw [hDiagInv, hRHS]
              apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s; rfl
            · have hSnd : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
                  snd (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (snd _ _) := by
                apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
              rw [Category.assoc ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ _), hSnd,
                Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv, ← Functor.map_comp]
              simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
                CartesianMonoidalCategory.whiskerRight_snd_assoc,
                CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
              exact (Category.comp_id _).symm
          have hA : lift (SSet.const k') (𝟙 Δ[1]) ≫
              (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫ Hlift =
              (lift (SSet.const k') (𝟙 Δ[1]) ≫
                (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫
                (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
                (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom) ≫
                F.map H ≫ covariantPresheaf (fB.app (op ⦋0⦌) b) := by
            simp only [Hlift, Category.assoc]
          rw [hA, h1, Category.assoc, ← Functor.map_comp_assoc, Category.assoc (lift _ _)]
        change SSet.yonedaEquiv (lift (SSet.const k') (𝟙 Δ[1]) ≫
          (simplicialRightConeDiagram.app K' ▷ Δ[1]) ≫ Hlift) = _
        rw [hComp]
        rfl
      have hBaseK := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 hHbase k'.down
      let liftEdge : (F.obj C).Edge (ULift.up _) (ULift.up _) :=
        Edge.mk (ULift.up (cylinderEdge ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H) k'.down))
          (ULift.ext (Edge.mk' _).src_eq) (ULift.ext (Edge.mk' _).tgt_eq)
      let : (F.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
      have hLiftIso : IsIso (SSet.HomotopyCategory.homMk liftEdge) := by
        obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hBaseK
        refine (isIso_homMk_iff_nonempty_invStruct liftEdge).2 ⟨⟨
          Edge.mk (ULift.up I.inv.edge) (ULift.ext I.inv.src_eq) (ULift.ext I.inv.tgt_eq),
          ⟨ULift.up I.homInvId.simplex, ULift.ext I.homInvId.d₂, ULift.ext I.homInvId.d₀, ULift.ext I.homInvId.d₁⟩,
          ⟨ULift.up I.invHomId.simplex, ULift.ext I.invHomId.d₂, ULift.ext I.invHomId.d₀, ULift.ext I.invHomId.d₁⟩⟩⟩
      have hMapIso : IsIso (SSet.HomotopyCategory.homMk
          (liftEdge.map (covariantPresheaf (fB.app (op ⦋0⦌) b)))) := by
        have : (SSet.mapHomotopyCategory (covariantPresheaf (fB.app (op ⦋0⦌) b))).map
            (SSet.HomotopyCategory.homMk liftEdge) =
            SSet.HomotopyCategory.homMk
              (liftEdge.map (covariantPresheaf (fB.app (op ⦋0⦌) b))) := rfl
        rw [← this]
        infer_instance
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (((isIso_homMk_iff_nonempty_invStruct _).1 hMapIso).map fun I ↦ I.ofEq hEdge.symm)
    have hHliftEq := isEquivalenceCylinder_of_isColimitDiagram_of_base Hlift hHlift₀ hHlift₁ hHliftBase
    have hApexEdgeEq : cylinderEdge Hlift (simplicialRightConeVertex K') =
        SSet.yonedaEquiv ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
          F.map (SSet.yonedaEquiv.symm (η.component xApex).edge) ≫
          covariantPresheaf (fB.app (op ⦋0⦌) b)) := by
      have hPtInv : simplicialRightConePoint.app K' ≫ eJoin.inv =
          (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ F.map (simplicialRightConePoint.app K) := by
        let i := uliftStdIso.{u + 1, u + 2} ⦋0⦌
        let j := uliftJoinIso.{u + 1, u + 2} K (Δ[0] : SSet.{u + 1})
        dsimp only [eJoin]
        unfold uliftJoinStdIso
        rw [Iso.trans_inv]
        calc
          _ = (i.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinInr K'
              (F.obj (Δ[0] : SSet.{u + 1}))) ≫ j.inv :=
            congrArg (· ≫ j.inv)
              (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K') i.inv)
          _ = _ := by
            rw [Category.assoc, ← LeanFormalizations.Quasicategories.uliftJoinIso_inr,
              Category.assoc, show j.hom ≫ j.inv = 𝟙 _ from j.hom_inv_id, Category.comp_id]
            rfl
      have hVert : eJoin.inv.app (op ⦋0⦌) (simplicialRightConeVertex K') =
          ULift.up (simplicialRightConeVertex K) := by
        have hApp := congrArg SSet.yonedaEquiv hPtInv
        change SSet.yonedaEquiv (simplicialRightConePoint.app K' ≫ eJoin.inv) = _
        rw [hApp]
        rfl
      have hCompH : lift (SSet.const (simplicialRightConeVertex K')) (𝟙 Δ[1]) ≫ Hlift =
          (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
            F.map (SSet.yonedaEquiv.symm (η.component xApex).edge) ≫
            covariantPresheaf (fB.app (op ⦋0⦌) b) := by
        rw [η.component_yoneda]
        dsimp only [Hlift]
        have hMapH : IntervalCorrespondence.intervalEdge xApex ≫ η.h =
            lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ H := by
          dsimp only [H]
          rw [← Category.assoc]
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp, xApex]
          · simp [IntervalCorrespondence.intervalEdge]
        have hLeft : lift (SSet.const (simplicialRightConeVertex K')) (𝟙 Δ[1]) ≫
            (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
            (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom =
            (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
              F.map (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1])) := by
          rw [← Category.assoc, ← Iso.eq_comp_inv]
          apply CartesianMonoidalCategory.hom_ext
          · have hFst : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
                fst (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (fst _ _) := by
              apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
            rw [Category.assoc, Category.assoc, hFst, Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv,
              ← Functor.map_comp, lift_fst]
            simp only [CartesianMonoidalCategory.tensorHom_fst,
              CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, hVert]
            apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro s; rfl
          · have hSnd : (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).inv ≫
                snd (F.obj (simplicialRightCone K)) (F.obj Δ[1]) = F.map (snd _ _) := by
              apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; rintro ⟨⟨a, b'⟩⟩; rfl
            rw [Category.assoc, Category.assoc, hSnd, Category.assoc (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv,
              ← Functor.map_comp, lift_snd]
            simp only [CartesianMonoidalCategory.tensorHom_snd,
              CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
            exact (Category.comp_id _).symm
        have hA : lift (SSet.const (simplicialRightConeVertex K')) (𝟙 Δ[1]) ≫ Hlift =
            (lift (SSet.const (simplicialRightConeVertex K')) (𝟙 Δ[1]) ≫
              (eJoin.inv ⊗ₘ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv) ≫
              (Functor.Monoidal.μIso F (simplicialRightCone K) Δ[1]).hom) ≫
              F.map H ≫ covariantPresheaf (fB.app (op ⦋0⦌) b) := by
          simp only [Hlift, Category.assoc]
        rw [hA, hLeft, Category.assoc, ← Functor.map_comp_assoc, ← hMapH]
      exact congrArg SSet.yonedaEquiv hCompH
    have hApexIso := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff Hlift).1
      hHliftEq (simplicialRightConeVertex K')
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 hApexIso).map fun I ↦ I.ofEq hApexEdgeEq)
  have hApexIso : IsIso (SSet.HomotopyCategory.homMk (η.component xApex)) :=
    isIso_of_covariantPresheaf_on_generators fB hGenC (η.component xApex) hApexGen
  have hHeq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro v
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) v with ⟨k, rfl⟩ | ⟨w, rfl⟩
    · have hCyl : cylinderEdge H ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k) =
          cylinderEdge ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ H) k := by
        change SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ H) =
          SSet.yonedaEquiv ((lift (SSet.const k) (𝟙 Δ[1]) ≫
            (simplicialRightConeDiagram.app K ▷ Δ[1])) ≫ H)
        congr 1
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]; rfl
        · simp
      have hKiso := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).1 hHbase k
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (((isIso_homMk_iff_nonempty_invStruct _).1 hKiso).map fun I ↦ I.ofEq hCyl.symm)
    · have hw : w = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
      subst hw
      have hVertEq : (simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          simplicialRightConeVertex K :=
        yonedaEquiv_zero_eq (simplicialRightConePoint.app K)
      have hCyl : cylinderEdge H ((simplicialJoinInr K Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          (η.component xApex).edge := by
        rw [hVertEq]
        apply SSet.yonedaEquiv.symm.injective
        rw [η.component_yoneda]
        unfold cylinderEdge
        rw [Equiv.symm_apply_apply]
        change lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ (c' ▷ Δ[1]) ≫ η.h =
          IntervalCorrespondence.intervalEdge xApex ≫ η.h
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp, xApex]
        · simp [IntervalCorrespondence.intervalEdge]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (((isIso_homMk_iff_nonempty_invStruct _).1 hApexIso).map fun I ↦ I.ofEq hCyl.symm)
  have hHomC' : AreHomotopic c' (c' ≫ f ≫ g) := by
    have hEq := areHomotopic_of_isEquivalenceCylinder H hHeq
    rwa [hH₀, hH₁] at hEq
  exact (isColimitDiagram_iff_of_areHomotopic hHomC').1 hc'Col

/-! ### Section 4: HTT Proposition 5.5.1.2 (accessible localizations) -/

private theorem isLocallySmall_of_isFullyFaithful {D C : SSet.{u + 1}}
    [D.Quasicategory] [C.Quasicategory] {g : D ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hLocC : IsLocallySmallQuasicategory.{u, u + 1} C) :
    IsLocallySmallQuasicategory.{u, u + 1} D := by
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have hHInv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap g).1 hg x y
  obtain ⟨t, ⟨ht₁⟩, ⟨ht₂⟩⟩ := hHInv
  have htIso : IsIso (toKanHomotopyCategory.{u + 1}.map t) := by
    have h₁ : toKanHomotopyCategory.{u + 1}.map (rightMappingSpaceMap g x y ≫ t) =
        toKanHomotopyCategory.{u + 1}.map (𝟙 _) :=
      (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨ht₁⟩
    have h₂ : toKanHomotopyCategory.{u + 1}.map (t ≫ rightMappingSpaceMap g x y) =
        toKanHomotopyCategory.{u + 1}.map (𝟙 _) :=
      (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨ht₂⟩
    refine ⟨⟨toKanHomotopyCategory.{u + 1}.map (rightMappingSpaceMap g x y), ?_, ?_⟩⟩
    · rw [← CategoryTheory.Functor.map_comp, h₂, CategoryTheory.Functor.map_id]
    · rw [← CategoryTheory.Functor.map_comp, h₁, CategoryTheory.Functor.map_id]
  obtain ⟨K, hSmallK, hKq, f, hf⟩ := hLocC (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)
  have hfIso : IsIso (toKanHomotopyCategory.{u + 1}.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf
  refine ⟨K, hSmallK, hKq, f ≫ t, ?_⟩
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.1.2**, direction `(3) ⇒ (1)`: if `C : SSet.{u + 1}` is accessible and
`f : C ⟶ D ⊣ g : D ⟶ C` is a localization adjunction (`g` fully faithful) whose composite `f ≫ g`
is `κ`-continuous for some `u`-small regular cardinal `κ`, then `D` is accessible. -/
theorem IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint f g)
    (hg : SimplicialMap.IsFullyFaithful g)
    (hAccC : IsAccessibleQuasicategory.{u, u + 1} C)
    {κ : Cardinal.{u}} (hCont : IsSmallKappaContinuous.{u + 1, u, u} (f ≫ g) κ) :
    IsAccessibleQuasicategory.{u, u + 1} D := by
  have hLocD : IsLocallySmallQuasicategory.{u, u + 1} D :=
    isLocallySmall_of_isFullyFaithful hg hAccC.1
  obtain ⟨_, κC, hAccCκ⟩ := hAccC
  let μ : Cardinal.{u} := max (max κC κ) Cardinal.aleph0
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμInf : Cardinal.aleph0 ≤ μ := le_max_right _ _
  have hκCμ : κC ≤ μ := (le_max_left κC κ).trans (le_max_left _ _)
  have hκμ : κ ≤ μ := (le_max_right κC κ).trans (le_max_left _ _)
  have hPowGe : μ ≤ 2 ^ μ := (Cardinal.cantor μ).le
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (hμInf.trans hPowGe)
  have hSharp : HasSharpCardinalBound κC τ := hasSharpCardinalBound_succ_two_pow hκCμ hμInf
  have hκτ : κ ≤ τ := (hκμ.trans hPowGe).trans (Order.le_succ _)
  -- Upgrade `C` to `τ`-accessibility via HTT Proposition 5.4.2.9!
  have hAccCτ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ :=
    hAccCκ.of_hasSharpCardinalBound hτReg hSharp
  obtain ⟨hColCτ, Bτ, hBτq, hSmallBτ, gτ, hgτ, hCompCτ, hGenCτ⟩ := hAccCτ
  have hLτ : IsSmallKappaContinuous.{u + 1, u, u} (f ≫ g) τ := hCont.of_le hτReg hκτ
  -- `D` has `u`-small `τ`-filtered colimits via HTT Remark 5.2.7.5 (`localizationColimit`).
  have hColDτ : HasSmallKappaFilteredColimits.{u + 1, u, u} D τ :=
    ⟨inferInstance, hτReg, fun {K} _ hK q ↦ by
      obtain ⟨cC, hcCbase, hcCcol⟩ := hColCτ.exists_colimit hK (q ≫ g)
      obtain ⟨_, _, _, E, _, _, _, hE₁Base, hE₁Col⟩ :=
        hAdj.localizationColimit hg q cC hcCbase hcCcol
      exact ⟨SSet.ι₁ ≫ E, hE₁Base, hE₁Col⟩⟩
  -- `g : D ⟶ C` is `τ`-continuous because `f ≫ g` is `τ`-continuous!
  have hgCont : IsSmallKappaContinuous.{u + 1, u, u} g τ :=
    ⟨hColDτ, inferInstance, fun {K} _ hK cD hcD ↦ by
      let q := simplicialRightConeDiagram.app K ≫ cD
      obtain ⟨cC, hcCbase, hcCcol⟩ := hColCτ.exists_colimit hK (q ≫ g)
      obtain ⟨_, _, _, E, hEeq, hE₀, _, hE₁Base, hE₁Col⟩ :=
        hAdj.localizationColimit hg q cC hcCbase hcCcol
      have hHomD : AreHomotopic (cC ≫ f) cD :=
        (hE₀ ▸ areHomotopic_of_isEquivalenceCylinder E hEeq).trans
          (areHomotopic_of_isColimitDiagram_same_base hE₁Col hcD hE₁Base)
      have hHomC : AreHomotopic (cC ≫ f ≫ g) (cD ≫ g) := by
        have h := hHomD.comp_right g
        rwa [Category.assoc] at h
      exact (isColimitDiagram_iff_of_areHomotopic hHomC).1
        (hLτ.preserves_colimit hK cC hcCcol)⟩
  -- By HTT Lemma 5.5.1.4 (`isKappaCompactObject_image`), `f` sends `gτ(b)` to a `τ`-compact object of `D`.
  have hCompD (b : Bτ _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ ((gτ ≫ f).app (op ⦋0⦌) b) :=
    hAdj.isKappaCompactObject_image hgCont (hCompCτ b)
  -- Form the full subcategory `F_small` of `D` spanned by `Set.range ((gτ ≫ f).app (op ⦋0⦌))`.
  let S : Set (D _⦋0⦌) := Set.range ((gτ ≫ f).app (op ⦋0⦌))
  let : Small.{u} (Bτ _⦋0⦌) := hSmallBτ (op ⦋0⦌)
  let : Small.{u} S := small_range _
  let P_S : ObjectProperty D.HomotopyCategory := fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ S
  let F_S := fullSubcategory D P_S
  let : InnerFibration F_S.ι := innerFibration_fullSubcategory_ι P_S
  let : F_S.toSSet.Quasicategory := quasicategory_of_innerFibration F_S.ι
  have hSmallFS : IsEssentiallySmallQuasicategory.{u} F_S.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall D).1 hLocD S inferInstance
  obtain ⟨B_D, hSmallBD, hBDq, eD, heD⟩ := hSmallFS
  let : B_D.Quasicategory := hBDq
  let : FunctorToTypes.Small.{u} B_D := hSmallBD
  let fD : B_D ⟶ D := eD ≫ F_S.ι
  have hfD : SimplicialMap.IsFullyFaithful fD := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (eD.app (op ⦋0⦌) x) (eD.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fD.app (op ⦋0⦌) x) (fD.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      eD).1 heD).2 x y
    have h2 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_S.ι
        (eD.app (op ⦋0⦌) x) (eD.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P_S _ _
    have h1Iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap eD x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hCompBD (b : B_D _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ (fD.app (op ⦋0⦌) b) := by
    have hb : fD.app (op ⦋0⦌) b ∈ S := (mem_fullSubcategory_obj_zero P_S _).1 (eD.app (op ⦋0⦌) b).property
    rcases hb with ⟨b₀, hb₀⟩
    exact hb₀ ▸ hCompD b₀
  obtain ⟨invD, _, hInvD⟩ := (categoricalEquivalences_iff_exists_inverse eD).1 heD
  have hInvHom : AreHomotopic (invD ≫ eD) (𝟙 F_S.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInvD
  -- Every object `y ∈ D` is a `u`-small `τ`-filtered colimit of objects in `fD : B_D ⟶ D`.
  refine ⟨hLocD, τ, hColDτ, B_D, hBDq, hSmallBD, fD, hfD, hCompBD, fun y ↦ ?_⟩
  obtain ⟨K, hSmallK, hK, d, c, hcd, hc, ⟨eC⟩⟩ := hGenCτ (g.app (op ⦋0⦌) y)
  have hRange : SSet.Subcomplex.range (d ≫ gτ ≫ f) ≤ F_S :=
    range_le_fullSubcategory_of_vertices P_S (d ≫ gτ ≫ f) fun k ↦
      ⟨d.app (op ⦋0⦌) k, rfl⟩
  let dFS : K ⟶ F_S.toSSet := Subcomplex.lift (d ≫ gτ ≫ f) hRange
  have hdFS : dFS ≫ F_S.ι = d ≫ gτ ≫ f := Subcomplex.lift_ι _ _
  let d' : K ⟶ B_D := dFS ≫ invD
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app K ≫ (c ≫ f)) (d' ≫ fD) := by
    have h1 : simplicialRightConeDiagram.app K ≫ (c ≫ f) = dFS ≫ F_S.ι := by
      rw [← Category.assoc, hcd, Category.assoc, hdFS]
    rw [h1]
    have h2 : AreHomotopic (dFS ≫ invD ≫ eD ≫ F_S.ι) (dFS ≫ F_S.ι) := by
      have h := (hInvHom.comp_left dFS).comp_right F_S.ι
      simpa [Category.assoc] using h
    exact h2.symm
  obtain ⟨Hbase, hH₀, hH₁, hHinv⟩ := (naturallyEquivalent_iff_areHomotopic _ _).2 hBaseHom
  have hHbaseEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder Hbase :=
    (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff Hbase).2 fun k ↦
      (isIso_homMk_iff_nonempty_invStruct _).2 (hHinv k)
  let : Mono (simplicialRightConeDiagram.app K) := mono_rightConeInclusion K
  obtain ⟨E, hE₀, hEbase, hEinv⟩ := exists_equivalenceCylinder_extension_of_mono
    (simplicialRightConeDiagram.app K) (c ≫ f) Hbase hH₀
    ((isIso_homMk_iff_nonempty_invStruct _).1 hHbaseEq)
  have hEeq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E :=
    (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hEhom : AreHomotopic (c ≫ f) (SSet.ι₁ ≫ E) :=
    hE₀ ▸ areHomotopic_of_isEquivalenceCylinder E hEeq
  have hE₁Col : IsColimitDiagram (SSet.ι₁ ≫ E) :=
    (isColimitDiagram_iff_of_areHomotopic hEhom).1 (hAdj.isColimitDiagram_comp c hc)
  have hE₁Base : simplicialRightConeDiagram.app K ≫ (SSet.ι₁ ≫ E) = d' ≫ fD := by
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hEbase, hH₁]
  have hApexIso1 : Nonempty (SSet.HomotopyCategory.mk ((SSet.ι₁ ≫ E).app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk ((c ≫ f).app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    have hV := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1
      hEeq (simplicialRightConeVertex K)
    have hSrc : D.δ 1 (cylinderEdge E (simplicialRightConeVertex K)) =
        (c ≫ f).app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      change D.δ 1 (SSet.yonedaEquiv (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hL : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) =
          SSet.const (simplicialRightConeVertex K) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀, SSet.comp_const]
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [hL, Category.assoc, hE₀, SSet.const_comp, SSet.yonedaEquiv_const]
    have hTgt : D.δ 0 (cylinderEdge E (simplicialRightConeVertex K)) =
        (SSet.ι₁ ≫ E).app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      change D.δ 0 (SSet.yonedaEquiv (lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) ≫ E)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hL : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (simplicialRightConeVertex K)) (𝟙 Δ[1]) =
          SSet.const (simplicialRightConeVertex K) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁, SSet.comp_const]
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [hL, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    exact ⟨(eqToIso (congrArg SSet.HomotopyCategory.mk hTgt.symm) ≪≫
      (@asIso _ _ _ _ _ hV).symm ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk hSrc))⟩
  obtain ⟨e1⟩ := hApexIso1
  let e2 : SSet.HomotopyCategory.mk ((c ≫ f).app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
      SSet.HomotopyCategory.mk ((g ≫ f).app (op ⦋0⦌) y) :=
    (SSet.mapHomotopyCategory f).mapIso eC
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  obtain ⟨ffG⟩ := hg.ordinary
  let : (SSet.mapHomotopyCategory g).Full := ffG.full
  let : (SSet.mapHomotopyCategory g).Faithful := ffG.faithful
  let e3 : SSet.HomotopyCategory.mk ((g ≫ f).app (op ⦋0⦌) y) ≅ SSet.HomotopyCategory.mk y :=
    asIso (adj.counit.app (SSet.HomotopyCategory.mk y))
  exact ⟨K, hSmallK, hK, d', SSet.ι₁ ≫ E, hE₁Base, hE₁Col, ⟨e1 ≪≫ e2 ≪≫ e3⟩⟩

/-- **HTT Proposition 5.5.1.2** (April 9, 2017, printed pp. 458–459, PDF pp. 476–477).
For an accessible quasicategory `C : SSet.{u + 1}` and a localization endofunctor `L : C ⟶ C`,
the following three conditions are equivalent:
1. The essential image `essentialImageSubcategory L` is accessible.
2. There exist an accessible quasicategory `D : SSet.{u + 1}` and a localization adjunction
   `f : C ⟶ D ⊣ g : D ⟶ C` (`IsQuasicategoryLeftAdjoint f g`, `SimplicialMap.IsFullyFaithful g`)
   with `NaturallyEquivalent (f ≫ g) L`.
3. There exists a `u`-small regular cardinal `κ` such that `L` is `κ`-continuous. -/
theorem accessibleLocalization_tfae {C : SSet.{u + 1}} [C.Quasicategory]
    (hAcc : IsAccessibleQuasicategory.{u, u + 1} C) (L : C ⟶ C)
    (hLoc : IsLocalizationEndofunctor L) :
    List.TFAE
      [ IsAccessibleQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1}),
        ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : C ⟶ D) (g : D ⟶ C),
          IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
            IsAccessibleQuasicategory.{u, u + 1} D ∧ NaturallyEquivalent (f ≫ g) L,
        ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} L κ ] := by
  let : (essentialImageSubcategory L : SSet.{u + 1}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  have hAdjEss : IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι :=
    ((localizationUnitCriterion L).out 1 2).mp hLoc
  have hFFEss : SimplicialMap.IsFullyFaithful (essentialImageSubcategory L).ι :=
    isFullyFaithful_fullSubcategory_ι _
  tfae_have 1 → 2 := fun h1 ↦
    ⟨(essentialImageSubcategory L : SSet.{u + 1}), inferInstance, toEssentialImage L,
      (essentialImageSubcategory L).ι, hAdjEss, hFFEss, h1,
      (naturallyEquivalent_iff_areHomotopic _ _).2 (toEssentialImage_ι L ▸ AreHomotopic.refl L)⟩
  tfae_have 2 → 3 := by
    rintro ⟨D, hDq, f, g, hAdj, hg, hAccD, hNat⟩
    let : D.Quasicategory := hDq
    obtain ⟨τ, hgCont, hColCτ⟩ :=
      exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction hAdj hg hAcc hAccD
    have hfCont : IsSmallKappaContinuous.{u + 1, u, u} f τ :=
      hAdj.isSmallKappaContinuous hColCτ
    exact ⟨τ, (hfCont.comp hgCont).of_areHomotopic ((naturallyEquivalent_iff_areHomotopic _ _).1 hNat)⟩
  tfae_have 3 → 1 := by
    rintro ⟨κ, hLCont⟩
    have hCompCont : IsSmallKappaContinuous.{u + 1, u, u}
        (toEssentialImage L ≫ (essentialImageSubcategory L).ι) κ := by
      rwa [toEssentialImage_ι]
    exact IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous
      hAdjEss hFFEss hAcc hCompCont
  tfae_finish

/-! ### Section 5: HTT Remark 5.5.1.6 (presentability of accessible localizations) -/

/-- If `C` has all `u`-small colimits and `f : C ⟶ D ⊣ g : D ⟶ C` is a localization adjunction
(`g` fully faithful), then `D` has all `u`-small colimits (HTT Remark 5.2.7.5). -/
theorem admitsSmallColimits_of_isLocalizationFunctor {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u, v} C) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} D := by
  intro K _ q
  obtain ⟨cC, hcCbase, hcCcol⟩ := hCol (q ≫ g)
  obtain ⟨_, _, _, E, _, _, _, hE₁Base, hE₁Col⟩ :=
    hAdj.localizationColimit hg q cC hcCbase hcCcol
  exact ⟨SSet.ι₁ ≫ E, hE₁Base, hE₁Col⟩

/-- **HTT Remark 5.5.1.6.** Every accessible localization of a presentable quasicategory is
presentable. -/
theorem IsPresentableQuasicategory.of_isLocalizationFunctor {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hPres : IsPresentableQuasicategory.{u, v} C)
    (hAccD : IsAccessibleQuasicategory.{u, v} D) :
    IsPresentableQuasicategory.{u, v} D :=
  ⟨hAccD, admitsSmallColimits_of_isLocalizationFunctor hAdj hg hPres.2⟩

/-- **HTT Remark 5.5.1.6** (from accessibility of the localization functor `f ≫ g`): if `C` is
presentable and `f : C ⟶ D ⊣ g : D ⟶ C` is a localization adjunction whose composite `f ≫ g` is
`κ`-continuous for some `u`-small regular cardinal `κ`, then `D` is presentable. -/
theorem IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hPres : IsPresentableQuasicategory.{u, u + 1} C)
    {κ : Cardinal.{u}} (hCont : IsSmallKappaContinuous.{u + 1, u, u} (f ≫ g) κ) :
    IsPresentableQuasicategory.{u, u + 1} D :=
  IsPresentableQuasicategory.of_isLocalizationFunctor hAdj hg hPres
    (IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hAdj hg hPres.1 hCont)

/-- **HTT Remark 5.5.1.6** (essential-image form): if `C` is presentable and `L : C ⟶ C` is a
`κ`-continuous localization endofunctor, then `essentialImageSubcategory L` is presentable. -/
theorem IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} C) (L : C ⟶ C)
    (hLoc : IsLocalizationEndofunctor L)
    {κ : Cardinal.{u}} (hCont : IsSmallKappaContinuous.{u + 1, u, u} L κ) :
    IsPresentableQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1}) := by
  let : (essentialImageSubcategory L : SSet.{u + 1}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  have hAdj : IsQuasicategoryLeftAdjoint (toEssentialImage L) (essentialImageSubcategory L).ι :=
    ((localizationUnitCriterion L).out 1 2).mp hLoc
  have hFF : SimplicialMap.IsFullyFaithful (essentialImageSubcategory L).ι :=
    isFullyFaithful_fullSubcategory_ι _
  exact IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hAdj hFF hPres
    (by rwa [toEssentialImage_ι])

end

end HigherToposTheory
