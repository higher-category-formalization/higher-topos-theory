module

import all HigherToposTheory.Chapter7.ProOpenCollapseUnit
public import HigherToposTheory.Chapter7.ProOpenSmallerCoreComparison
public import HigherToposTheory.Chapter7.ProOpenCollapseUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter7.MonotoneCollage
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.SpacesColimitExistence
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Colimit cocones of the nested pro-open collage

Restrict the original compact-open collage to ambient and intermediate neighborhoods of a
compact open in the smaller core. Its extension is still pointwise left Kan on the ambient
part. A colimit of this restricted collage restricts to a colimit on each of the two parts,
and the literal trace induces a comparison with constant apex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
open MonotoneCollage
open PointwiseKanExtension
universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core) (K : CompactOpen 𝓖.core)

private abbrev NestedCollage := MonotoneCollage (𝓕.traceNbhds 𝓖 K)

private def nestedCollageInclusion : 𝓕.NestedCollage 𝓖 K →o MonotoneCollage 𝓕.trace where
  toFun := fun x ↦ match x with
    | .source U => source U.1
    | .target V => target V.1
  monotone' x y h := by
    cases x <;> cases y <;> exact h

private theorem nestedCollageInclusion_le {x y : 𝓕.NestedCollage 𝓖 K}
    (h : 𝓕.nestedCollageInclusion 𝓖 K x ≤ 𝓕.nestedCollageInclusion 𝓖 K y) : x ≤ y := by
  cases x <;> cases y <;> exact h

private theorem nestedCollageInclusion_source (x : 𝓕.NestedCollage 𝓖 K) :
    IsSource (𝓕.traceNbhds 𝓖 K) x ↔ IsSource 𝓕.trace (𝓕.nestedCollageInclusion 𝓖 K x) := by
  cases x with
  | source U => exact ⟨fun _ ↦ ⟨U.1, rfl⟩, fun _ ↦ ⟨U, rfl⟩⟩
  | target V =>
    constructor <;> rintro ⟨_, h⟩ <;> cases h

private theorem nestedCollageInclusion_surj_source (x : 𝓕.NestedCollage 𝓖 K)
    (y : MonotoneCollage 𝓕.trace) (h : 𝓕.nestedCollageInclusion 𝓖 K x ≤ y)
    (hy : IsSource 𝓕.trace y) : ∃ z, 𝓕.nestedCollageInclusion 𝓖 K z = y := by
  obtain ⟨U, rfl⟩ := hy
  have hU : K ≤ 𝓖.trace (𝓕.trace U) := by
    cases x with
    | source V => exact V.2.trans (𝓖.trace.monotone (𝓕.trace.monotone h))
    | target V => exact V.2.trans (𝓖.trace.monotone h)
  exact ⟨source ⟨U, hU⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isCofinal_nestedCollageTarget :
    IsCofinal (CategoryTheory.nerveMap (targetHom (𝓕.traceNbhds 𝓖 K)).monotone.functor.op) := by
  let t := 𝓕.traceNbhds 𝓖 K
  refine isCofinal_nerveMap_op_of_directedOn (targetHom t).monotone fun b ↦ ?_
  have hmax : targetHom t (collapseOrderHom t b) ≤ b := by
    cases b with
    | source U => exact target_le_source.2 (le_refl (t U))
    | target V => exact target_le_target.2 (le_refl V)
  have hdom : ∀ a : 𝓕.coreNbhds 𝓖 K, targetHom t a ≤ b → a ≤ collapseOrderHom t b := by
    intro a h
    cases b <;> exact h
  exact ⟨⟨collapseOrderHom t b, hmax⟩, .inl fun a ha a' ha' ↦
    ⟨collapseOrderHom t b, hmax, hdom a ha, hdom a' ha'⟩⟩

variable [Small.{u} X]

private noncomputable abbrev nestedCollageDiagram (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :=
  CategoryTheory.nerveMap (𝓕.nestedCollageInclusion 𝓖 K).monotone.functor.op ≫ 𝓕.extensionDiagram F₀

set_option backward.isDefEq.respectTransparency false in
private theorem nestedCollageDiagram_isPointwiseLeftKan
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :
    FullInclusionKanExtension.IsPointwiseLeftKan
      (posetObjProp (IsSource (𝓕.traceNbhds 𝓖 K))) (𝓕.nestedCollageDiagram 𝓖 K F₀) := by
  let D := 𝓕.extensionDiagram F₀
  refine (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun x _ ↦ ?_
  exact (isColimitDiagram_posetCocone_comp_iff_of_embedding
    (𝓕.nestedCollageInclusion 𝓖 K) (𝓕.nestedCollageInclusion_le 𝓖 K) D
    (fun a _ ↦ 𝓕.nestedCollageInclusion_source 𝓖 K a)
    (𝓕.nestedCollageInclusion_surj_source 𝓖 K x)).2
      (𝓕.isColimitDiagram_extensionDiagram F₀ (𝓕.nestedCollageInclusion 𝓖 K x))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_isColimitDiagram_nestedCollage
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :
    let t := 𝓕.traceNbhds 𝓖 K
    let J := nerve (𝓕.NestedCollage 𝓖 K)ᵒᵖ
    ∃ q : simplicialRightCone J ⟶ spaces.{u}, simplicialRightConeDiagram.app J ≫ q =
        𝓕.nestedCollageDiagram 𝓖 K F₀ ∧ IsColimitDiagram q ∧
      IsColimitDiagram (simplicialJoinBifunctor.map
        (CategoryTheory.nerveMap (sourceOrderHom t).monotone.functor.op ×ₘ 𝟙 Δ[0]) ≫ q) ∧
      IsColimitDiagram (simplicialJoinBifunctor.map
        (CategoryTheory.nerveMap (targetHom t).monotone.functor.op ×ₘ 𝟙 Δ[0]) ≫ q) := by
  intro t C
  let D := 𝓕.nestedCollageDiagram 𝓖 K F₀
  let : FunctorToTypes.Small.{u} C := small_nerve_op
  obtain ⟨q, hq, hcolim⟩ := exists_colimitDiagram_spaces D
  refine ⟨q, hq, hcolim, ?_,
    (isColimitDiagram_restrict_iff (𝓕.isCofinal_nestedCollageTarget 𝓖 K) q).1 hcolim⟩
  let P := posetObjProp (IsSource t)
  let i := (fullSubcategory C P).ι
  let e := sourceIso t
  have he : e.hom ≫ i = CategoryTheory.nerveMap (sourceOrderHom t).monotone.functor.op :=
    sourceIso_hom_ι t
  let p := terminal.from spaces.{u}
  let g := terminal.from C
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration _).1 inferInstance
  have hRel : IsPointwiseRelativeLeftKanExtension P (i ≫ D) p g D := by
    refine ⟨rfl, terminal.hom_ext _ _, fun x ↦ ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    exact 𝓕.nestedCollageDiagram_isPointwiseLeftKan 𝓖 K F₀ x
  have h := isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hRel q hq
  have hTerminal {J : SSet.{u + 1}} (c : simplicialJoin J Δ[0] ⟶ spaces.{u}) :
      IsRelativeColimit p c ↔ IsColimitDiagram c := by
    rw [← relativeColimit_iff_actual, PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  have h₀ := (hTerminal _).1 (h.1 ((hTerminal q).2 hcolim))
  rw [← he, show (e.hom ≫ i) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}) =
    (e.hom ×ₘ 𝟙 _) ≫ (i ×ₘ 𝟙 _) from rfl, Functor.map_comp, Category.assoc]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1 h₀


private noncomputable def rightConeNerveIso (A : Type (u + 1)) [SmallCategory A] :
    simplicialJoin (nerve A) (Δ[0] : SSet.{u + 1}) ≅ nerve (Join A (Discrete PUnit.{u + 2})) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (nerve A)).prod stdZeroIsoNervePUnit) ≪≫
    (nerveJoinIso _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeNerveIso_natural {A B : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    (f : A ⥤ B) :
    (rightConeNerveIso A).hom ≫ CategoryTheory.nerveMap (Join.mapPair f (𝟭 (Discrete PUnit.{u + 2}))) ≫
      (rightConeNerveIso B).inv =
    simplicialJoinBifunctor.map (CategoryTheory.nerveMap f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
  simp only [rightConeNerveIso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [reassoc_of% (nerveJoinIso_naturality f (𝟭 (Discrete PUnit.{u + 2}))),
    Iso.inv_hom_id_assoc]
  change simplicialJoinBifunctor.map (𝟙 (nerve A) ×ₘ stdZeroIsoNervePUnit.hom) ≫
      simplicialJoinBifunctor.map
        (CategoryTheory.nerveMap f ×ₘ CategoryTheory.nerveMap (𝟭 (Discrete PUnit.{u + 2}))) ≫
        simplicialJoinBifunctor.map (𝟙 (nerve B) ×ₘ stdZeroIsoNervePUnit.inv) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rw [show CategoryTheory.nerveMap (𝟭 (Discrete PUnit.{u + 2})) = 𝟙 _ from rfl]
  congr 1
  apply Prod.ext <;> simp

private def nestedCollageComparison :
    (sourceOrderHom (𝓕.traceNbhds 𝓖 K)).monotone.functor.op ⟶
      (𝓕.traceNbhds 𝓖 K).monotone.functor.op ⋙
        (targetHom (𝓕.traceNbhds 𝓖 K)).monotone.functor.op where
  app U := (homOfLE (show target ((𝓕.traceNbhds 𝓖 K) U.unop) ≤ source U.unop
    from target_le_source.2 le_rfl)).op
  naturality _ _ _ := Subsingleton.elim _ _

private def joinComparison {A B : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    {s t : A ⥤ B} (η : s ⟶ t) :
    Join.mapPair s (𝟭 (Discrete PUnit.{u + 2})) ⟶ Join.mapPair t (𝟭 (Discrete PUnit.{u + 2})) :=
  Join.mkNatTrans (Functor.whiskerRight η (Join.inclLeft B (Discrete PUnit.{u + 2}))) (𝟙 _) (by
    ext ⟨a, b⟩
    rfl)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def rightConeMapHomotopy {A B : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    {s t : A ⥤ B} (η : s ⟶ t) :
    SSet.Homotopy
      (simplicialJoinBifunctor.map (CategoryTheory.nerveMap s ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})))
      (simplicialJoinBifunctor.map (CategoryTheory.nerveMap t ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) :=
  simplicialHomotopyOfCylinder
    ((rightConeNerveIso A).hom ▷ Δ[1] ≫ nerveNatTransCylinder (joinComparison η) ≫
      (rightConeNerveIso B).inv)
    (by rw [SSet.ι₀_comp_assoc, reassoc_of% ι₀_nerveNatTransCylinder (joinComparison η), rightConeNerveIso_natural])
    (by rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_nerveNatTransCylinder (joinComparison η), rightConeNerveIso_natural])

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeNerveIso_inl {A : Type (u + 1)} [SmallCategory A] :
    simplicialJoinInl (nerve A) Δ[0] ≫ (rightConeNerveIso A).hom =
      CategoryTheory.nerveMap (Join.inclLeft A (Discrete PUnit.{u + 2})) := by
  simp only [rightConeNerveIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.prod_hom,
    Iso.refl_hom, ← Category.assoc, joinInl_map, Category.id_comp]
  exact nerveJoinIso_inl _ _

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeNerveIso_vertex (A : Type (u + 1)) [SmallCategory A] :
    (rightConeNerveIso A).hom.app (op ⦋0⦌) (simplicialRightConeVertex (nerve A)) =
      CategoryTheory.nerveEquiv.symm (Join.right (Discrete.mk PUnit.unit) :
        Join A (Discrete PUnit.{u + 2})) := by
  have h : simplicialJoinInr (nerve A) Δ[0] ≫ (rightConeNerveIso A).hom =
      stdZeroIsoNervePUnit.hom ≫
        CategoryTheory.nerveMap (Join.inclRight A (Discrete PUnit.{u + 2})) := by
    simp only [rightConeNerveIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.prod_hom,
      Iso.refl_hom, ← Category.assoc, joinInr_map]
    rw [Category.assoc, show simplicialJoinInr (nerve A) (nerve (Discrete PUnit.{u + 2})) ≫
      (nerveJoinIso A (Discrete PUnit.{u + 2})).inv =
        CategoryTheory.nerveMap (Join.inclRight A (Discrete PUnit.{u + 2})) from nerveJoinIso_inr _ _]
  change _ = CategoryTheory.nerveEquiv.symm (Join.right (Discrete.mk PUnit.unit))
  rw [show (rightConeNerveIso A).hom.app (op ⦋0⦌) (simplicialRightConeVertex (nerve A)) =
    SSet.yonedaEquiv (simplicialJoinInr (nerve A) Δ[0] ≫ (rightConeNerveIso A).hom) from
      (SSet.yonedaEquiv_comp _ _).symm, h]
  exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeMapHomotopy_apex {A B : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    {s t : A ⥤ B} (η : s ⟶ t) :
    let a := simplicialRightConeVertex (nerve A)
    (SliceClassification.homEdge (rightConeMapHomotopy η) a).edge =
      (SSet.Edge.id (simplicialRightConeVertex (nerve B))).edge := by
  intro a
  have h := congrArg SSet.yonedaEquiv (SliceClassification.homEdge_yoneda
    (rightConeMapHomotopy η) a)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  change cylinderEdge ((rightConeNerveIso A).hom ▷ Δ[1] ≫ nerveNatTransCylinder (joinComparison η) ≫
    (rightConeNerveIso B).inv) a = _
  rw [← Category.assoc, cylinderEdge_comp, cylinderEdge_whiskerRight,
    WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder, rightConeNerveIso_vertex]
  change (rightConeNerveIso B).inv.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (𝟙 (Join.right (Discrete.mk PUnit.unit) :
      Join B (Discrete PUnit.{u + 2})))) = _
  let b : Join B (Discrete PUnit.{u + 2}) := Join.right (Discrete.mk PUnit.unit)
  have hi : ComposableArrows.mk₁ (𝟙 b) =
      (SSet.Edge.id (X := nerve (Join B (Discrete PUnit.{u + 2})))
        (CategoryTheory.nerveEquiv.symm b)).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  change (rightConeNerveIso B).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 b)) = _
  rw [hi]
  change ((SSet.Edge.id _).map (rightConeNerveIso B).inv).edge = _
  rw [Edge.map_id]
  have hb : CategoryTheory.nerveEquiv.symm b =
      (rightConeNerveIso B).hom.app (op ⦋0⦌) (simplicialRightConeVertex (nerve B)) :=
    (rightConeNerveIso_vertex B).symm
  rw [hb]
  apply congrArg (fun v ↦ (SSet.Edge.id v).edge)
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (rightConeNerveIso B).hom_inv_id (op ⦋0⦌)) _

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeMapHomotopy_base {A B : Type (u + 1)} [SmallCategory A] [SmallCategory B]
    [Quiver.IsThin B]
    {s t : A ⥤ B} (η : s ⟶ t) :
    (simplicialJoinInl (nerve A) Δ[0] ▷ (Δ[1] : SSet.{u + 1})) ≫
      (rightConeMapHomotopy η).h =
      nerveNatTransCylinder η ≫ simplicialJoinInl (nerve B) Δ[0] := by
  have h : CategoryTheory.nerveMap (Join.inclLeft A (Discrete PUnit.{u + 2})) ▷
        (Δ[1] : SSet.{u + 1}) ≫ nerveNatTransCylinder (joinComparison η) =
      nerveNatTransCylinder η ≫
        CategoryTheory.nerveMap (Join.inclLeft B (Discrete PUnit.{u + 2})) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    change ((x.1 ⋙ Join.inclLeft A (Discrete PUnit.{u + 2})).prod'
        ((stdSimplex.isoNerve 1).hom.app (op ⦋n⦌) x.2)) ⋙
          natTransCylinderFunctor (joinComparison η) = _
    change _ = (x.1.prod' ((stdSimplex.isoNerve 1).hom.app (op ⦋n⦌) x.2)) ⋙
      natTransCylinderFunctor η ⋙ Join.inclLeft B (Discrete PUnit.{u + 2})
    let : Quiver.IsThin (Join B (Discrete PUnit.{u + 2})) := fun b b' ↦ by
      cases b <;> cases b' <;> dsimp only [Quiver.Hom, Join.Hom]
      all_goals first | infer_instance | exact ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    let t := ((stdSimplex.isoNerve 1).hom.app (op ⦋n⦌) x.2).obj k
    change (natTransCylinderFunctor (joinComparison η)).obj (Join.left (x.1.obj k), t) =
      Join.left ((natTransCylinderFunctor η).obj (x.1.obj k, t))
    have h : t = ULift.up 0 ∨ t = ULift.up 1 := by
      obtain ⟨z⟩ := t
      fin_cases z <;> decide
    rcases h with h | h <;> rw [h] <;> rfl
  change _ ≫ ((rightConeNerveIso A).hom ▷ Δ[1] ≫ nerveNatTransCylinder (joinComparison η) ≫
    (rightConeNerveIso B).inv) = _
  rw [← Category.assoc, ← comp_whiskerRight, rightConeNerveIso_inl, ← Category.assoc, h,
    Category.assoc, ← rightConeNerveIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_vertexEvaluation_preCylinder {A B D : SSet.{u}}
    (W : A ⊗ (Δ[1] : SSet.{u}) ⟶ B) (G : B ⟶ D) :
    uncurry (vertexEvaluation (functionSpaceVertexEquiv B D G)
      (IrreducibleSpaceShape.preCylinder W D)) = W ≫ G := by
  let x := functionSpaceVertexEquiv B D G
  let g : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj D := SSet.yonedaEquiv.symm x
  have hg (S : SSet.{u}) : (SSet.const x : S ⟶ _) =
      stdSimplex.isTerminalObj₀.from S ≫ g := by
    rw [show g = SSet.const _ from SSet.yonedaEquiv_symm_zero _, SSet.comp_const]
  have hG : B ◁ g ≫ (ihom.ev B).app D = fst _ _ ≫ G :=
    (uncurry_eq g).symm.trans (uncurry_functionSpaceVertex G)
  calc
    _ = (lift W (stdSimplex.isTerminalObj₀.from _) ≫ B ◁ g) ≫ (ihom.ev B).app D := by
      rw [lift_whiskerLeft, ← hg (A ⊗ Δ[1]), vertexEvaluation, uncurry_natural_left,
        IrreducibleSpaceShape.preCylinder, uncurry_curry]
      rfl
    _ = W ≫ G := by rw [Category.assoc, hG, lift_fst_assoc]

omit 𝓖 K in

set_option backward.isDefEq.respectTransparency false in
private theorem tracePrecompositionUnit_cylinder
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :
    uncurry (SSet.yonedaEquiv.symm
      (𝓕.tracePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} F₀)).edge) =
      (CategoryTheory.nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op ▷
        (Δ[1] : SSet.{u + 1})) ≫ 𝓕.collapseCylinder ≫ 𝓕.extensionDiagram F₀ := by
  let x := functionSpaceVertexEquiv _ spaces.{u} F₀
  let G := 𝓕.extensionDiagram F₀
  have hx : 𝓕.extension.app (op ⦋0⦌) x = functionSpaceVertexEquiv _ spaces.{u} G :=
    (Equiv.apply_symm_apply _ _).symm
  rw [AdjunctionUnitTransformation.component_yoneda]
  change uncurry (vertexEvaluation x ((𝓕.extension ▷ Δ[1] ≫
    IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder spaces.{u}) ≫ 𝓕.preSource)) = _
  rw [Category.assoc, IrreducibleSpaceShape.preCylinder_pre, vertexEvaluation_whiskerRight, hx,
    uncurry_vertexEvaluation_preCylinder, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
omit [Small.{u} X] in
private theorem nestedCollageComparison_cylinder :
    nerveNatTransCylinder (𝓕.nestedCollageComparison 𝓖 K) ≫
        CategoryTheory.nerveMap (𝓕.nestedCollageInclusion 𝓖 K).monotone.functor.op =
      (CategoryTheory.nerveMap (posetSubIncl (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))) ▷
        (Δ[1] : SSet.{u + 1})) ≫
          (CategoryTheory.nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op ▷ Δ[1]) ≫
            𝓕.collapseCylinder := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  let t := ((stdSimplex.isoNerve 1).hom.app d z.2).obj k
  change (𝓕.nestedCollageInclusion 𝓖 K).monotone.functor.op.obj
      ((natTransCylinderFunctor (𝓕.nestedCollageComparison 𝓖 K)).obj (z.1.obj k, t)) =
    (natTransCylinderFunctor (counitTransformation _ _ (𝓕.targetCollapse_le))).obj
      (op (source (z.1.obj k).unop.1), t)
  have h : t = ULift.up 0 ∨ t = ULift.up 1 := by
    obtain ⟨z⟩ := t
    fin_cases z <;> decide
  rcases h with h | h <;> rw [h] <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Colimits on the two original neighborhood indices admit a prism over the evaluated
collapse cylinder, with constant apex. -/
theorem exists_nestedCollageCoconeComparison
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) :
    let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
    let J' := nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ
    let t := CategoryTheory.nerveMap (𝓕.traceNbhds 𝓖 K).monotone.functor.op
    let j := CategoryTheory.nerveMap (posetSubIncl (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U)))
    let j' := CategoryTheory.nerveMap (posetSubIncl (fun V : CompactOpen 𝓕.core ↦ K ≤ 𝓖.trace V))
    ∃ (q : simplicialRightCone J ⟶ spaces.{u}) (q' : simplicialRightCone J' ⟶ spaces.{u}),
      IsColimitDiagram q ∧ IsColimitDiagram q' ∧
      simplicialRightConeDiagram.app J ≫ q = j ≫ F₀ ∧
      simplicialRightConeDiagram.app J' ≫ q' = j' ≫
        CategoryTheory.nerveMap (targetHom 𝓕.trace).monotone.functor.op ≫ 𝓕.extensionDiagram F₀ ∧
      ∃ H : SSet.Homotopy q (simplicialJoinBifunctor.map (t ×ₘ 𝟙 Δ[0]) ≫ q'),
        ((simplicialRightConeDiagram.app J ▷ (Δ[1] : SSet.{u + 1})) ≫ H.h =
          (j ▷ Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm
            (𝓕.tracePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} F₀)).edge)) ∧
        (SliceClassification.homEdge H (simplicialRightConeVertex J)).edge =
          (SSet.Edge.id (q.app (op ⦋0⦌) (simplicialRightConeVertex J))).edge := by
  intro J J' t j j'
  obtain ⟨q, hb, hq, hs, ht⟩ := 𝓕.exists_isColimitDiagram_nestedCollage 𝓖 K F₀
  let t₀ := 𝓕.traceNbhds 𝓖 K
  have htComp : t ≫ CategoryTheory.nerveMap (targetHom t₀).monotone.functor.op =
      CategoryTheory.nerveMap (t₀.monotone.functor.op ⋙ (targetHom t₀).monotone.functor.op) :=
    nerveMap_comp _ _
  let q₀ := simplicialJoinBifunctor.map (CategoryTheory.nerveMap
    (sourceOrderHom t₀).monotone.functor.op ×ₘ 𝟙 Δ[0]) ≫ q
  let q₁ := simplicialJoinBifunctor.map (CategoryTheory.nerveMap
    (targetHom t₀).monotone.functor.op ×ₘ 𝟙 Δ[0]) ≫ q
  refine ⟨q₀, q₁, hs, ht, ?_, ?_, ?_⟩
  · change simplicialJoinInl _ _ ≫ _ = _
    dsimp only [q₀]
    rw [← Category.assoc, joinInl_map, Category.assoc]
    change _ ≫ (simplicialRightConeDiagram.app _ ≫ q) = _
    rw [hb]
    change _ ≫ CategoryTheory.nerveMap (𝓕.nestedCollageInclusion 𝓖 K).monotone.functor.op ≫
      𝓕.extensionDiagram F₀ = _
    change j ≫ (CategoryTheory.nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op ≫ _) = _
    rw [𝓕.sourceOrderHom_comp_extensionDiagram]
  · change simplicialJoinInl _ _ ≫ _ = _
    dsimp only [q₁]
    rw [← Category.assoc, joinInl_map, Category.assoc]
    change _ ≫ (simplicialRightConeDiagram.app _ ≫ q) = _
    rw [hb]
    change _ ≫ CategoryTheory.nerveMap (𝓕.nestedCollageInclusion 𝓖 K).monotone.functor.op ≫
      𝓕.extensionDiagram F₀ = _
    rfl
  · let H := SliceClassification.homotopyPostcomp q (rightConeMapHomotopy
      (𝓕.nestedCollageComparison 𝓖 K))
    have e : simplicialJoinBifunctor.map (t ×ₘ 𝟙 Δ[0]) ≫ q₁ =
        simplicialJoinBifunctor.map (CategoryTheory.nerveMap
          (t₀.monotone.functor.op ⋙ (targetHom t₀).monotone.functor.op) ×ₘ 𝟙 Δ[0]) ≫ q := by
      dsimp only [q₁]
      rw [← Category.assoc, ← Functor.map_comp,
        show (t ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ (_ ×ₘ 𝟙 _) = (t ≫ _) ×ₘ 𝟙 _ from rfl, htComp]
    have cast_h {A B : SSet.{u + 1}} {f g g' : A ⟶ B} (h : g = g') (H : SSet.Homotopy f g) :
        (h ▸ H : SSet.Homotopy f g').h = H.h := by cases h; rfl
    have cast_edge {A B : SSet.{u + 1}} {f g g' : A ⟶ B} (h : g = g')
        (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
        (SliceClassification.homEdge (h ▸ H : SSet.Homotopy f g') x).edge =
          (SliceClassification.homEdge H x).edge := by cases h; rfl
    refine ⟨e.symm ▸ H, ?_, ?_⟩
    · rw [cast_h]
      change (simplicialJoinInl (nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ) Δ[0] ▷ Δ[1]) ≫
        ((rightConeMapHomotopy (𝓕.nestedCollageComparison 𝓖 K)).h ≫ q) = _
      rw [reassoc_of% (rightConeMapHomotopy_base (𝓕.nestedCollageComparison 𝓖 K))]
      change _ ≫ (simplicialRightConeDiagram.app _ ≫ q) = _
      rw [hb]
      change _ ≫ CategoryTheory.nerveMap (𝓕.nestedCollageInclusion 𝓖 K).monotone.functor.op ≫
        𝓕.extensionDiagram F₀ = _
      rw [reassoc_of% 𝓕.nestedCollageComparison_cylinder, 𝓕.tracePrecompositionUnit_cylinder]
    · rw [cast_edge, SliceClassification.homEdge_homotopyPostcomp]
      change q.app (op ⦋1⦌)
        (SliceClassification.homEdge (rightConeMapHomotopy
          (𝓕.nestedCollageComparison 𝓖 K)) (simplicialRightConeVertex J)).edge = _
      rw [rightConeMapHomotopy_apex]
      change ((SSet.Edge.id _).map q).edge = _
      rw [SSet.Edge.map_id]
      apply congrArg (fun v ↦ (SSet.Edge.id v).edge)
      exact (congrArg (q.app (op ⦋0⦌)) (simplicialRightConeVertex_map
        (CategoryTheory.nerveMap (sourceOrderHom t₀).monotone.functor.op))).symm

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
