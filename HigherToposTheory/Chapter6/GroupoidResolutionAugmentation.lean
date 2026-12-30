module

public import HigherToposTheory.Chapter6.GroupoidResolutionMappings
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import all HigherToposTheory.Chapter1.SimplicialJoin
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The augmentation of a generated groupoid resolution

[HTT Lemma 6.1.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=576)
(April 2017, printed p. 558). The comparison is tested against Čech right
Kan extensions of the original truncated augmented simplicial diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.GroupoidResolution

noncomputable section

open PointwiseKanExtension

-- The opposite comparison used for the printed Yoneda mapping spaces is
-- applied here in the single common universe of the augmented diagram.

private abbrev O := SSet.opFunctor.{u}

private instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
private instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance : MonoidalClosedFunctor O.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction

/-- Opposite commutes with the actual absolute function space. -/
private def functionSpaceOpIso (B D : SSet.{u}) :
    ((ihom B).obj D).op ≅ (ihom B.op).obj D.op :=
  asIso ((expComparison O B).app D)

set_option backward.isDefEq.respectTransparency false in
private theorem functionSpaceOpIso_uncurry {B D T : SSet.{u}} (f : T ⟶ (ihom B).obj D) :
    uncurry (O.map f ≫ (functionSpaceOpIso B D).hom) =
      inv (CartesianMonoidalCategory.prodComparison O B T) ≫ O.map (uncurry f) := by
  rw [uncurry_natural_left]
  change B.op ◁ O.map f ≫ uncurry ((expComparison O B).app D) = _
  rw [uncurry_expComparison, ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem functionSpaceOpIso_vertex {B D : SSet.{u}} (f : B ⟶ D) :
    (functionSpaceOpIso B D).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv B D f)) =
        functionSpaceVertexEquiv B.op D.op (O.map f) := by
  let v := functionSpaceVertexEquiv B D f
  let q : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj D := yonedaEquiv.symm v
  let E := functionSpaceOpIso B D
  let j := stdSimplex.opIso.{u} ⦋0⦌
  apply yonedaEquiv.symm.injective
  have hv : yonedaEquiv.symm (opObjEquiv.symm v) = j.inv ≫ O.map q := by
    rw [yonedaEquiv_symm_zero]
    change _ = j.inv ≫ O.map (yonedaEquiv.symm v)
    rw [yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ha : yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      yonedaEquiv.symm (opObjEquiv.symm v) ≫ E.hom := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  change yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) = _
  rw [ha, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, functionSpaceOpIso_uncurry, uncurry_functionSpaceVertex]
  change B.op ◁ j.inv ≫ inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (uncurry q) = _
  have hq : uncurry q = fst B Δ[0] ≫ f := uncurry_functionSpaceVertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (fst B Δ[0]) =
      fst B.op (Δ[0] : SSet.{u}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst O B Δ[0]).symm
  rw [hq, Functor.map_comp, ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison O B Δ[0])),
    hf, CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_functionSpaceVertex]

set_option backward.isDefEq.respectTransparency false in
private theorem functionSpaceOpIso_pre {A B D : SSet.{u}} (i : A ⟶ B) :
    O.map ((pre i).app D) ≫ (functionSpaceOpIso A D).hom =
      (functionSpaceOpIso B D).hom ≫ (pre (O.map i)).app D.op := by
  exact (congrArg (fun t ↦ t.app D) (expComparison_whiskerLeft O i)).symm

private abbrev RM := @LeanFormalizations.Quasicategories.rightMappingSpace
private abbrev RMMap := @LeanFormalizations.Quasicategories.rightMappingSpaceMap

private theorem geometric_iff_shared_rightMappingSpaceMap {X Y : SSet.{u}}
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences (RMMap f x y) := by
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (rightMappingSpaceMap f x y) (rightMappingSpaceIso (f.app (op ⦋0⦌) x)
      (f.app (op ⦋0⦌) y)).hom, rightMappingSpaceIso_naturality,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

private abbrev H := toSimplicialGeometricHomotopyCategory.{u}

private theorem geometric_of_isIso_H_map {A B : SSet.{u}} (f : A ⟶ B)
    [IsIso (H.map f)] : simplicialGeometricWeakEquivalences f := by
  let K := toKanHomotopyCategory.{u}
  have hi : simplicialGeometricWeakEquivalences.IsInvertedBy K :=
    fun _ _ g hg ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g hg
  let L := Localization.lift K hi H
  let e := Localization.fac K hi H
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
  exact (NatIso.isIso_map_iff e f).1 (inferInstanceAs (IsIso (L.map (H.map f))))

set_option backward.isDefEq.respectTransparency false in
/-- Geometric equivalence of the actual right mapping map in the opposite
detects geometric equivalence for the original map with reversed endpoints. -/
private theorem geometric_rightMappingSpaceMap_of_op {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (O.map f)
      (opObjEquiv.symm y) (opObjEquiv.symm x))) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  rw [geometric_iff_shared_rightMappingSpaceMap] at h ⊢
  let m := RMMap f x y
  let m' := RMMap (O.map f) (opObjEquiv.symm y) (opObjEquiv.symm x)
  let : IsIso (H.map m') := Localization.inverts H simplicialGeometricWeakEquivalences m' h
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let Xh := rightMappingSpaceHomotopyIso x y
  let Yh := rightMappingSpaceHomotopyIso a b
  let Xh' := rightMappingSpaceHomotopyIso (opObjEquiv.symm y) (opObjEquiv.symm x)
  let Yh' := rightMappingSpaceHomotopyIso (opObjEquiv.symm b) (opObjEquiv.symm a)
  let g := homotopyHomMap f (x := x) (y := y) rfl rfl
  let g' := homotopyHomMap (O.map f) (x := opObjEquiv.symm y) (y := opObjEquiv.symm x)
    (x' := opObjEquiv.symm b) (y' := opObjEquiv.symm a) rfl rfl
  have h₁ : Xh'.hom ≫ g' = H.map m' ≫ Yh'.hom :=
    (rightMappingSpaceHomotopyIso_naturality (O.map f) (opObjEquiv.symm y) (opObjEquiv.symm x)).symm
  let : IsIso g' := (isIso_comp_left_iff Xh'.hom g').1 <|
    h₁.symm ▸ inferInstanceAs (IsIso (H.map m' ≫ Yh'.hom))
  have h₂ : (geometricHomOppositeIso x y).hom ≫ g = g' ≫ (geometricHomOppositeIso a b).hom :=
    (geometricHomOppositeIso_naturality f x y).symm
  let : IsIso g := (isIso_comp_left_iff (geometricHomOppositeIso x y).hom g).1 <|
    h₂.symm ▸ inferInstanceAs (IsIso (g' ≫ (geometricHomOppositeIso a b).hom))
  have h₃ : H.map m ≫ Yh.hom = Xh.hom ≫ g := rightMappingSpaceHomotopyIso_naturality f x y
  let : IsIso (H.map m) := (isIso_comp_right_iff (H.map m) Yh.hom).1 <|
    h₃.symm ▸ inferInstanceAs (IsIso (Xh.hom ≫ g))
  exact geometric_of_isIso_H_map m


set_option backward.isDefEq.respectTransparency false in
private theorem geometric_rightMappingSpaceMap_iff_iso_square {X Y X' Y' : SSet.{u}}
    (f : X ⟶ Y) (g : X' ⟶ Y') (e : X ≅ X') (e' : Y ≅ Y') (h : f ≫ e'.hom = e.hom ≫ g)
    (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences (rightMappingSpaceMap g
        (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)) := by
  let : IsIso (rightMappingSpaceMap e'.hom (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) :=
    isIso_rightMappingSpaceMap_of_iso e' _ _
  let : IsIso (rightMappingSpaceMap e.hom x y) := isIso_rightMappingSpaceMap_of_iso e _ _
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (rightMappingSpaceMap f x y) (rightMappingSpaceMap e'.hom
      (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)),
    ← GroupoidResolution.rightMappingSpaceMap_comp]
  have hh := congrArg (fun k : X ⟶ Y' ↦
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap k x y)) h
  refine hh.to_iff.trans ?_
  rw [GroupoidResolution.rightMappingSpaceMap_comp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting into an actual pointwise right Kan extension along a full
inclusion is a weak equivalence on the original right mapping spaces. -/
theorem geometric_rightMappingSpace_pre_of_pointwiseRightKan {B C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    (F G : B ⟶ C) (hG : IsPointwiseRightKan P G) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap
      ((pre (fullSubcategory B P).ι).app C)
      (functionSpaceVertexEquiv B C F) (functionSpaceVertexEquiv B C G)) := by
  let i := (fullSubcategory B P).ι
  let j := (fullSubcategory B.op (oppositeObjectProperty P)).ι
  let E := fullSubcategoryOppositeIso P
  let p := terminal.from C
  let T := (⊤_ SSet.{u})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : SSet.InnerFibration p := (quasicategory_iff_innerFibration C).1 inferInstance
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  have hOp := (isPointwiseRelativeRightKanExtension_iff_opposite P (i ≫ G)
    p (terminal.from B) G).1
    ((isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension P G).1 hG)
  have hTerminal : IsTerminal T.op :=
    IsTerminal.ofUniqueHom
      (fun X ↦ SSet.opEquivalence.counitIso.inv.app X ≫
        O.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        have h : (SSet.opEquivalence.inverse.obj T.op) ≅ T :=
          SSet.opEquivalence.unitIso.symm.app T
        exact (terminalIsTerminal.ofIso h.symm).hom_ext _ _)
  have hLeft : IsPointwiseRelativeLeftKanExtension (oppositeObjectProperty P)
      (j ≫ O.map G) (terminal.from C.op) (terminal.from B.op) (O.map G) := by
    refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
    have hx := hOp.pointwise x
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerminal] at hx
    exact hx
  let a := functionSpaceVertexEquiv B.op C.op (O.map G)
  let b := functionSpaceVertexEquiv B.op C.op (O.map F)
  have ht := absolute_restriction (oppositeObjectProperty P) (O.map G) (O.map F) hLeft
  have hGeom : simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap ((pre j).app C.op) a b) := by
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact ht
  let K := diagramPreIso E C.op
  have hfac : (pre (O.map i)).app C.op = (pre j).app C.op ≫ K.hom := by
    change _ = (pre j).app C.op ≫ (pre E.hom).app C.op
    rw [← NatTrans.comp_app, ← pre_map, fullSubcategoryOppositeIso_hom_ι]
  have hOpp : simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap ((pre (O.map i)).app C.op) a b) := by
    rw [hfac, GroupoidResolution.rightMappingSpaceMap_comp]
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ hGeom ?_
    let : IsIso (rightMappingSpaceMap K.hom (((pre j).app C.op).app (op ⦋0⦌) a)
      (((pre j).app C.op).app (op ⦋0⦌) b)) := isIso_rightMappingSpaceMap_of_iso K _ _
    exact MorphismProperty.of_isIso _ _
  apply geometric_rightMappingSpaceMap_of_op
  refine (geometric_rightMappingSpaceMap_iff_iso_square _ _ (functionSpaceOpIso B C)
    (functionSpaceOpIso _ C) (functionSpaceOpIso_pre i) _ _).2 ?_
  rw [functionSpaceOpIso_vertex, functionSpaceOpIso_vertex]
  exact hOpp

set_option backward.isDefEq.respectTransparency false in
private theorem mapMappingPullback_isIso_of_geometric {A B : SSet.{u}}
    (F : A ⟶ B) (w : A _⦋0⦌) (t : (Δ[0] : SSet.{u}) ⟶ A) (t' : (Δ[0] : SSet.{u}) ⟶ B)
    (h : t ≫ F = t')
    (ht : simplicialGeometricWeakEquivalences (rightMappingSpaceMap F (SSet.yonedaEquiv t) w)) :
    IsIso (toKanHomotopyCategory.map (mapMappingPullback F w t t' h)) := by
  obtain ⟨x, rfl⟩ : ∃ x : A _⦋0⦌, SSet.const x = t := by
    refine ⟨SSet.yonedaEquiv t, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_const]
  have hx' : t' = SSet.const (F.app (op ⦋0⦌) x) := h.symm.trans (SSet.const_comp _ _)
  cases hx'
  rw [mapMappingPullback_point]
  rw [SSet.yonedaEquiv_const] at ht
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ ht

set_option backward.isDefEq.respectTransparency false in
private theorem precomposition_isIso_iff_of_geometric_restriction {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B) (w : A _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ A)
    (h : ∀ i : Fin 2, simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap F (SSet.yonedaEquiv (stdSimplex.δ i ≫ f)) w)) :
    IsIso (precomposition f w) ↔
      IsIso (precomposition (f ≫ F) (F.app (op ⦋0⦌) w)) := by
  let m (i : Fin 2) := toKanHomotopyCategory.map
    (mapMappingPullback F w (stdSimplex.δ i ≫ f) (stdSimplex.δ i ≫ (f ≫ F))
      (Category.assoc _ _ _))
  let : IsIso (m 0) := mapMappingPullback_isIso_of_geometric F w _ _ _ (h 0)
  let : IsIso (m 1) := mapMappingPullback_isIso_of_geometric F w _ _ _ (h 1)
  have q := precomposition_naturality F w f
  change precomposition f w ≫ m 1 = m 0 ≫ _ at q
  rw [← isIso_comp_right_iff (precomposition f w) (m 1), q, isIso_comp_left_iff]

/-- Existence of the limits indexed by the outgoing comma shapes of the
degree-zero truncation. These are the small limits used in HTT 6.1.4.6. -/
@[expose] def HasZeroTruncationLimits (C : SSet.{u}) : Prop :=
  ∀ (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌)
    (d : rightCommaLink (truncatedAugmentedSimplexProperty 0) x ⟶ C),
    ∃ c : simplicialLeftCone (rightCommaLink (truncatedAugmentedSimplexProperty 0) x) ⟶ C,
      simplicialJoinInr _ _ ≫ c = d ∧ IsLimitDiagram c

/-- Every outgoing comma shape of the degree-zero truncation is small in
the universe of the original category of finite ordinals. -/
theorem small_zeroTruncationRightCommaLink
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    Small.{0} ((rightCommaLink (truncatedAugmentedSimplexProperty 0) x).obj d) := by
  obtain ⟨⟨n⟩⟩ := d
  let B := augmentedSimplicialObjectIndex.{u}
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let i := (fullSubcategory B P).ι
  let p := simplicialUndercategoryProjection σ
  let A := (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ
  let A₀ := AugmentedSimplexCategoryᵒᵖ
  let r : A ⥤ A₀ := (AsSmall.down : AsSmall.{u} AugmentedSimplexCategory ⥤ _).op
  let s : A₀ ⥤ A := (AsSmall.up : AugmentedSimplexCategory ⥤ AsSmall.{u} AugmentedSimplexCategory).op
  let e : (simplicialUndercategory σ) _⦋n⦌ ≃
      { f : simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ⟶ B // simplicialJoinInl _ _ ≫ f = σ } :=
    SSet.yonedaEquiv.symm.trans (simplicialUndercategoryHomEquiv σ Δ[n])
  let j := simplicialJoinStdIso.{u} 0 n
  let : Mono (pullback.fst p i) := inferInstance
  have hp := (mono_iff_injective ((pullback.fst p i).app (op ⦋n⦌))).1
    ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  apply small_of_injective (β := ComposableArrows A₀ (0 + n + 1))
    (f := fun z ↦ (SSet.yonedaEquiv (j.inv ≫ (e ((pullback.fst p i).app (op ⦋n⦌) z)).val) :
      ComposableArrows A (0 + n + 1)) ⋙ r)
  intro z z' h
  apply hp
  apply e.injective
  apply Subtype.ext
  apply (cancel_epi j.inv).1
  apply SSet.yonedaEquiv.injective
  have hsr := congrArg (fun t : ComposableArrows A₀ (0 + n + 1) ↦ t ⋙ s) h
  exact hsr

/-- Limits of small shapes provide all outgoing comma limits needed by
the degree-zero truncation, in any ambient simplicial-set universe. -/
theorem hasZeroTruncationLimits_of_smallLimits {C : SSet.{u}}
    (h : ∀ (K : SSet.{u}), (∀ d, Small.{0} (K.obj d)) →
      ∀ (D : K ⟶ C),
        ∃ c : simplicialLeftCone K ⟶ C, simplicialJoinInr _ _ ≫ c = D ∧ IsLimitDiagram c) :
    HasZeroTruncationLimits C :=
  fun x ↦ h _ (small_zeroTruncationRightCommaLink x)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeLimitDiagram_of_limit {K C : SSet.{u}} (c : simplicialLeftCone K ⟶ C)
    (hc : IsLimitDiagram c) : IsRelativeLimitDiagram (terminal.from C) c := by
  unfold PointwiseKanExtension.IsRelativeLimitDiagram
  rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
  have hTerm : IsTerminal (O.obj (⊤_ SSet.{u})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ SSet.opEquivalence.counitIso.inv.app X ≫
        O.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        have h : SSet.opEquivalence.inverse.obj (O.obj (⊤_ SSet.{u})) ≅ ⊤_ SSet.{u} :=
          SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
        exact (terminalIsTerminal.ofIso h.symm).hom_ext _ _)
  rw [isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm]
  exact (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hc

/-- Extend an actual truncated augmented diagram to a Čech nerve. -/
theorem exists_cechNerve_of_zeroTruncationLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : HasZeroTruncationLimits C) (W₀ : (truncatedAugmentedSimplexIndex 0 : SSet.{u}) ⟶ C) :
    ∃ W : AugmentedSimplicialObjectIn C, truncatedAugmentedSimplexInclusion 0 ≫ W = W₀ ∧ IsCechNerve W := by
  let B := augmentedSimplicialObjectIndex.{u}
  let : (augmentedSimplicialObjectIndex.{u}).Quasicategory := by
    dsimp only [augmentedSimplicialObjectIndex]; infer_instance
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let p := terminal.from C
  let G := terminal.from B
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  have hL : HasRelativeCommaLimits P W₀ p G := by
    intro x
    obtain ⟨c, hPrefix, hLimit⟩ := hC x
      (coLinkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ W₀)
    exact ⟨c, hPrefix, terminalIsTerminal.hom_ext _ _, relativeLimitDiagram_of_limit c hLimit⟩
  obtain ⟨W, hW⟩ := (exists_pointwiseRelativeRightKanExtension_iff P W₀ p G hp
    (terminalIsTerminal.hom_ext _ _)).2 hL
  refine ⟨W, hW.prefix_eq, ?_⟩
  apply (isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension P W).2
  rw [hW.prefix_eq]
  exact hW

set_option backward.isDefEq.respectTransparency false in
/-- The actual degree-zero truncation of the resolution induces equivalences
on right mapping spaces into every truncated augmented diagram. -/
theorem ExhibitsGroupoidResolution.isIso_precomposition_zeroTruncation
    {C : SSet.{u}} [C.Quasicategory]
    (hRealizations : HasSimplicialRealizations C) (hLimits : HasZeroTruncationLimits C)
    {f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C}
    (hf : ExhibitsGroupoidResolution f) (W₀ : (truncatedAugmentedSimplexIndex 0 : SSet.{u}) ⟶ C) :
    IsIso (precomposition (f ≫ (pre (truncatedAugmentedSimplexInclusion 0)).app C)
      (functionSpaceVertexEquiv _ C W₀)) := by
  let B := augmentedSimplicialObjectIndex.{u}
  let : (augmentedSimplicialObjectIndex.{u}).Quasicategory := by
    dsimp only [augmentedSimplicialObjectIndex]; infer_instance
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let F := (pre (truncatedAugmentedSimplexInclusion 0)).app C
  obtain ⟨W, hPrefix, hCech⟩ := exists_cechNerve_of_zeroTruncationLimits hLimits W₀
  let w := functionSpaceVertexEquiv B C W
  have hGeom (i : Fin 2) : simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap F (SSet.yonedaEquiv (stdSimplex.δ i ≫ f)) w) := by
    rw [← endpointDefinition f i]
    exact geometric_rightMappingSpace_pre_of_pointwiseRightKan P (endpointDiagram f i) W hCech
  have h := (precomposition_isIso_iff_of_geometric_restriction F w f hGeom).1
    (hf.isIso_precomposition hRealizations W ((isCechNerve_iff W).1 hCech).1)
  change IsIso (precomposition (f ≫ F) (F.app (op ⦋0⦌) (functionSpaceVertexEquiv B C W))) at h
  rw [functionSpaceVertexEquiv_pre, hPrefix] at h
  exact h

open SSet.HomotopyCategory (homMk)

private abbrev overProbe {A T : SSet.{u}} (w : A _⦋0⦌)
    (g : T ⟶ simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u}) ⟶ A)) :
    simplicialJoin T (Δ[0] : SSet.{u}) ⟶ A :=
  (simplicialOvercategoryHomEquiv (SSet.const w) T g).val

/-- Components of the actual right mapping space are classes of its represented edges. -/
private def rightMappingComponentsEquiv {A : SSet.{u}} [A.Quasicategory] (v w : A _⦋0⦌) :
    π₀ (rightMappingSpace v w) ≃ (SSet.HomotopyCategory.mk v ⟶ SSet.HomotopyCategory.mk w) := by
  let k := (rightMappingSpaceIso v w).hom ≫ rightMappingSpaceToCylinderFiber v w
  have hg : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber v w))
  let hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hg)
  exact (Equiv.ofBijective (mapπ₀ k) hπ).trans (cylinderMappingFiberComponentsEquiv v w)

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingComponentsEquiv_edge {A : SSet.{u}} [A.Quasicategory] (v w : A _⦋0⦌)
    (a : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace v w) (e : A.Edge v w)
    (he : e.edge = SSet.yonedaEquiv
      ((simplicialJoinStdIso 0 0).inv ≫ overProbe w (a ≫ pullback.fst _ _))) :
    rightMappingComponentsEquiv v w (π₀.mk (SSet.yonedaEquiv a)) = homMk e := by
  let k := (rightMappingSpaceIso v w).hom ≫ rightMappingSpaceToCylinderFiber v w
  change cylinderMappingFiberComponentsEquiv v w (mapπ₀ k (π₀.mk (SSet.yonedaEquiv a))) = _
  rw [mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
  congr 1
  apply Edge.ext
  rw [vertexEdge_edge_eq]
  let d := SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})
  have hu : (SSet.unitHomEquiv (cylinderMappingFiber v w)).symm
        (k.app (op ⦋0⦌) (SSet.yonedaEquiv a)) = d ≫ (a ≫ k) := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = k.app (op ⦋0⦌) (a.app (op ⦋0⦌) (d.app (op ⦋0⦌) PUnit.unit))
    congr 1
    rw [show SSet.yonedaEquiv a = a.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) from rfl]
    apply congrArg (a.app (op ⦋0⦌))
    apply SSet.stdSimplex.obj₀Equiv.injective
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [hu, cylinderMappingFiberHomEquiv_naturality, show a ≫ k = (a ≫ (rightMappingSpaceIso v w).hom) ≫
    rightMappingSpaceToCylinderFiber v w from (Category.assoc _ _ _).symm,
    rightMappingSpaceToCylinderFiber_computation, rightMappingSpaceIso_probe, he]
  have hk : (ρ_ (Δ[1] : SSet.{u})).inv ≫ ((Δ[1] : SSet.{u}) ◁ d) ≫
      cylinderToSuffixPointJoin 0 = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, cylinderToSuffixPointJoin_zero_comp_std,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.rightUnitor_inv_fst]
  rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val]
  let q := overProbe w (a ≫ pullback.fst _ _)
  apply congrArg SSet.yonedaEquiv
  change (ρ_ (Δ[1] : SSet.{u})).inv ≫ ((Δ[1] : SSet.{u}) ◁ d) ≫
    cylinderToSuffixPointJoin 0 ≫ q =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ q
  simpa only [Category.assoc] using congrArg (· ≫ q) hk

private theorem pointJoinInl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl, CosimplicialObject.δ]
  apply congrArg SSet.stdSimplex.map
  decide

private theorem pointJoinInr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr, CosimplicialObject.δ]
  apply congrArg SSet.stdSimplex.map
  decide

private theorem triangleJoinInl :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom =
      SSet.stdSimplex.δ (2 : Fin 3) := by
  rw [simplicialJoinStdIso_inl, CosimplicialObject.δ]
  apply congrArg SSet.stdSimplex.map
  decide

private theorem triangleJoinInr :
    simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
  rw [simplicialJoinStdIso_inr, CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
  apply congrArg SSet.stdSimplex.map
  decide

private theorem triangleJoinFace (i : Fin 2) :
    simplicialJoinBifunctor.map (SSet.stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.stdSimplex.δ i.castSucc := by
  have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] := SSet.stdSimplex.map_id _
  rw [← hId, CosimplicialObject.δ, simplicialJoinStdIso_naturality]
  congr 1
  apply congrArg SSet.stdSimplex.map
  ext k : 3
  fin_cases i <;> fin_cases k <;> decide

private def joinEdge {A : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ A :=
  (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge

private def edgeToMappingVertex {A : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y :=
  (rightMappingSpaceHomEquiv Δ[0] x y).symm
    ⟨joinEdge e,
     by rw [joinEdge, ← Category.assoc, pointJoinInl, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero],
     by rw [joinEdge, ← Category.assoc, pointJoinInr, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem overProbe_edgeToMappingVertex {A : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    overProbe y (edgeToMappingVertex e ≫ pullback.fst _ _) = joinEdge e := by
  change (rightMappingSpaceHomEquiv Δ[0] x y (edgeToMappingVertex e)).val = _
  rw [edgeToMappingVertex, Equiv.apply_symm_apply]

private theorem rightMappingComponentsEquiv_edgeToMappingVertex {A : SSet.{u}} [A.Quasicategory]
    {x y : A _⦋0⦌} (e : A.Edge x y) :
    rightMappingComponentsEquiv x y (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex e))) = homMk e := by
  apply rightMappingComponentsEquiv_edge
  rw [overProbe_edgeToMappingVertex, joinEdge, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private def edgeMappingInclusion {A : SSet.{u}} (w : A _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) {x : A _⦋0⦌}
    (h : stdSimplex.δ i ≫ f = SSet.const x) :
    rightMappingSpace x w ⟶ pullback (mappingProjection w) f :=
  (pullback.congrHom rfl h).inv ≫ edgeVertexFiberInclusion (mappingProjection w) f i

@[reassoc]
private theorem edgeMappingInclusion_fst {A : SSet.{u}} (w : A _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) {x : A _⦋0⦌}
    (h : stdSimplex.δ i ≫ f = SSet.const x) :
    edgeMappingInclusion w f i h ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [edgeMappingInclusion, Category.assoc, edgeVertexFiberInclusion_fst]
  simp [pullback.congrHom]

@[reassoc]
private theorem edgeMappingInclusion_snd {A : SSet.{u}} (w : A _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) {x : A _⦋0⦌}
    (h : stdSimplex.δ i ≫ f = SSet.const x) :
    edgeMappingInclusion w f i h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ stdSimplex.δ i := by
  rw [edgeMappingInclusion, Category.assoc, edgeVertexFiberInclusion_snd, ← Category.assoc]
  simp [pullback.congrHom]

private theorem edgeToMappingVertex_snd {A : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    edgeToMappingVertex e ≫ pullback.snd _ _ = 𝟙 (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem mapπ₀_edgeMappingInclusion_comp {A : SSet.{u}} {x y w : A _⦋0⦌}
    {e : A.Edge x y} {g : A.Edge y w} {c : A.Edge x w} (τ : SSet.Edge.CompStruct e g c) :
    let f := SSet.yonedaEquiv.symm e.edge
    let j₀ := edgeMappingInclusion w f 0
      (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))
    let j₁ := edgeMappingInclusion w f 1
      (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x))
    mapπ₀ j₀ (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex g))) =
      mapπ₀ j₁ (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex c))) := by
  dsimp only
  let f := SSet.yonedaEquiv.symm e.edge
  let r := (simplicialJoinStdIso.{u} 1 0).hom ≫ SSet.yonedaEquiv.symm τ.simplex
  have hR : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ r = SSet.const w := by
    rw [show r = _ from rfl, ← Category.assoc, triangleJoinInr, Category.assoc,
      τ.δ_zero_yonedaEquiv_symm, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let p : (Δ[0] : SSet.{u}) ⟶ A := SSet.const w
  let s := (simplicialOvercategoryHomEquiv p (Δ[1] : SSet.{u})).symm ⟨r, hR⟩
  have hProbe : overProbe w s = r := by
    change (simplicialOvercategoryHomEquiv p Δ[1]
      ((simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨r, hR⟩)).val = r
    rw [Equiv.apply_symm_apply]
  have hS : s ≫ mappingProjection w = f := by
    rw [simplicialOvercategoryProjection_homEquiv]
    change simplicialJoinInl Δ[1] Δ[0] ≫ overProbe w s = f
    rw [hProbe, show r = _ from rfl, ← Category.assoc, triangleJoinInl, τ.δ_two_yonedaEquiv_symm]
  let l : (Δ[1] : SSet.{u}) ⟶ pullback (mappingProjection w) f :=
    pullback.lift s (𝟙 _) (hS.trans (Category.id_comp f).symm)
  let j₀ := edgeMappingInclusion w f 0
    (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))
  let j₁ := edgeMappingInclusion w f 1
    (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x))
  have hFace (i : Fin 2) : overProbe w (stdSimplex.δ i ≫ s) =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc ≫ SSet.yonedaEquiv.symm τ.simplex := by
    change (simplicialOvercategoryHomEquiv p Δ[0] (stdSimplex.δ i ≫ s)).val = _
    rw [simplicialOvercategoryHomEquiv_naturality]
    change _ ≫ overProbe w s = _
    rw [hProbe, show r = _ from rfl, ← Category.assoc, triangleJoinFace, Category.assoc]
  have h₀ : stdSimplex.δ 0 ≫ l = edgeToMappingVertex g ≫ j₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, edgeMappingInclusion_fst]
      apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
      apply Subtype.ext
      change overProbe w (stdSimplex.δ 0 ≫ s) = overProbe w (edgeToMappingVertex g ≫ pullback.fst _ _)
      rw [hFace, overProbe_edgeToMappingVertex, joinEdge]
      exact congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) τ.δ_zero_yonedaEquiv_symm
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id, edgeMappingInclusion_snd,
        ← Category.assoc, edgeToMappingVertex_snd, Category.id_comp]
  have h₁ : stdSimplex.δ 1 ≫ l = edgeToMappingVertex c ≫ j₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, edgeMappingInclusion_fst]
      apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
      apply Subtype.ext
      change overProbe w (stdSimplex.δ 1 ≫ s) = overProbe w (edgeToMappingVertex c ≫ pullback.fst _ _)
      rw [hFace, overProbe_edgeToMappingVertex, joinEdge]
      exact congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) τ.δ_one_yonedaEquiv_symm
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.comp_id, edgeMappingInclusion_snd,
        ← Category.assoc, edgeToMappingVertex_snd, Category.id_comp]
  change mapπ₀ j₀ (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex g))) =
    mapπ₀ j₁ (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex c)))
  rw [mapπ₀_mk, mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← h₀, ← h₁]
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact (π₀.sound (SSet.Edge.mk' (SSet.yonedaEquiv l))).symm

private theorem isIso_map_edgeMappingInclusion {A : SSet.{u}}
    (w : A _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) {v : A _⦋0⦌}
    (h : stdSimplex.δ i ≫ f = SSet.const v)
    (hi : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f i))) :
    IsIso (toKanHomotopyCategory.map (edgeMappingInclusion w f i h)) := by
  rw [edgeMappingInclusion, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- If precomposition with an edge `e : x → y` is invertible on the mapping spaces
into `w`, then composition with `e` is a bijection `[y, w] → [x, w]` in the
homotopy category. -/
theorem bijective_homMk_comp_of_isIso_precomposition {A : SSet.{u}} [A.Quasicategory]
    {x y : A _⦋0⦌} (e : A.Edge x y) (w : A _⦋0⦌)
    (h : IsIso (precomposition (SSet.yonedaEquiv.symm e.edge) w)) :
    Function.Bijective (fun g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk w ↦
      homMk e ≫ g) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let j₀ := edgeMappingInclusion w f 0
    (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))
  let j₁ := edgeMappingInclusion w f 1
    (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x))
  have h₁ := isIso_initialMappingFiberInclusion f w
  have h₀ : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion (mappingProjection w) f 0)) := by
    rw [← precomposition_initial_inclusion f w]
    infer_instance
  let c₀ := Equiv.ofBijective (mapπ₀ j₀) (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory j₀
    (isIso_map_edgeMappingInclusion _ _ _ _ h₀))
  let c₁ := Equiv.ofBijective (mapπ₀ j₁) (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory j₁
    (isIso_map_edgeMappingInclusion _ _ _ _ h₁))
  let E₀ := rightMappingComponentsEquiv y w
  let E₁ := rightMappingComponentsEquiv x w
  let J := ((E₀.symm.trans c₀).trans c₁.symm).trans E₁
  have hJ (g : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk w) :
      J g = homMk e ≫ g := by
    have hbEx : ∃ b : A.Edge y w, homMk b = g := exists_edge_of_homotopyCategory_hom g
    obtain ⟨b, rfl⟩ := hbEx
    have hcEx : ∃ c : A.Edge x w, homMk c = homMk e ≫ homMk b :=
      exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk b)
    obtain ⟨c, hc⟩ := hcEx
    obtain ⟨τ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hc.symm
    rw [← hc, ← rightMappingComponentsEquiv_edgeToMappingVertex c]
    change E₁ (c₁.symm (c₀ (E₀.symm (homMk b)))) =
      E₁ (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex c)))
    apply congrArg E₁
    apply c₁.injective
    rw [Equiv.apply_symm_apply, ← rightMappingComponentsEquiv_edgeToMappingVertex b]
    change c₀ (E₀.symm (E₀ (π₀.mk (SSet.yonedaEquiv (edgeToMappingVertex b))))) = _
    rw [Equiv.symm_apply_apply]
    exact mapπ₀_edgeMappingInclusion_comp τ
  simpa only [← hJ] using J.bijective

/-- The precomposition test on the original right mapping spaces detects
isomorphisms of represented edges in the homotopy category. -/
theorem isIso_homMk_of_isIso_precomposition {A : SSet.{u}} [A.Quasicategory]
    {x y : A _⦋0⦌} (e : A.Edge x y)
    (h : ∀ w : A _⦋0⦌, IsIso (precomposition (SSet.yonedaEquiv.symm e.edge) w)) :
    IsIso (homMk e) := by
  apply isIso_of_coyoneda_map_bijective
  intro W
  induction W using SSet.HomotopyCategory.rec with | mk w =>
    exact bijective_homMk_comp_of_isIso_precomposition e w (h w)

open LeanFormalizations.Quasicategories.PointwiseIsomorphisms (evaluation evaluation_precomposition)

private theorem augmentedEmptyVertex_mem_zeroTruncation :
    augmentedEmptyVertex.{u} ∈ (truncatedAugmentedSimplexIndex 0).obj (op ⦋0⦌) := by
  exact (mem_fullSubcategory_obj_zero (truncatedAugmentedSimplexProperty 0) augmentedEmptyVertex).2
    (show augmentedSimplexDegree WithInitial.star ≤ 0 by decide)

private theorem augmentedSimplexVertex_zero_mem_zeroTruncation :
    augmentedSimplexVertex.{u} 0 ∈ (truncatedAugmentedSimplexIndex 0).obj (op ⦋0⦌) := by
  exact (mem_fullSubcategory_obj_zero (truncatedAugmentedSimplexProperty 0) (augmentedSimplexVertex 0)).2
    (show augmentedSimplexDegree (WithInitial.of ⦋0⦌) ≤ 0 by decide)

/-- The actual component of an augmented natural transformation at a vertex
of the original augmented simplex index. -/
@[expose] def componentAt {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C)
    (v : augmentedSimplicialObjectIndex.{u} _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  f ≫ LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation augmentedSimplicialObjectIndex C v

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_homMk_componentAt_of_truncation {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C}
    (h : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (f ≫ (pre (truncatedAugmentedSimplexInclusion 0)).app C)))))
    (v : (truncatedAugmentedSimplexIndex 0 : SSet.{u}) _⦋0⦌) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (componentAt f v.val)))) := by
  let i := truncatedAugmentedSimplexInclusion.{u} 0
  let p := (pre i).app C
  let G := evaluation (truncatedAugmentedSimplexIndex 0 : SSet.{u}) C v
  let e := Edge.mk' (SSet.yonedaEquiv (f ≫ p))
  have hG : p ≫ G = evaluation augmentedSimplicialObjectIndex C v.val :=
    evaluation_precomposition C i v
  have hr : componentAt f v.val = (f ≫ p) ≫ G := by
    rw [Category.assoc, hG, componentAt]
  rw [hr, SSet.yonedaEquiv_comp]
  have hMapped := (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).1 h v
  let g := e.map G
  change IsIso (homMk (Edge.mk' g.edge))
  obtain ⟨k⟩ := (isIso_homMk_iff_nonempty_invStruct g).1 hMapped
  exact (isIso_homMk_iff_nonempty_invStruct (Edge.mk' g.edge)).2 ⟨k.ofEq rfl⟩

/-- **HTT Lemma 6.1.4.6.** The original augmentation and degree-zero
components of a supplied generated groupoid resolution are equivalences.
The completeness inputs are precisely the realization and outgoing comma
limits used in the proof, both supplied by presentability. -/
theorem ExhibitsGroupoidResolution.isIso_augmentation_and_degreeZero
    {C : SSet.{u}} [C.Quasicategory]
    (hRealizations : HasSimplicialRealizations C) (hLimits : HasZeroTruncationLimits C)
    {f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C}
    (hf : ExhibitsGroupoidResolution f) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (componentAt f augmentedEmptyVertex)))) ∧
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (componentAt f (augmentedSimplexVertex 0))))) := by
  let F := f ≫ (pre (truncatedAugmentedSimplexInclusion 0)).app C
  have hF : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv F))) := by
    apply isIso_homMk_of_isIso_precomposition
    intro w
    obtain ⟨W, rfl⟩ := (functionSpaceVertexEquiv _ C).surjective w
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact hf.isIso_precomposition_zeroTruncation hRealizations hLimits W
  exact ⟨isIso_homMk_componentAt_of_truncation hF ⟨_, augmentedEmptyVertex_mem_zeroTruncation⟩,
    isIso_homMk_componentAt_of_truncation hF ⟨_, augmentedSimplexVertex_zero_mem_zeroTruncation⟩⟩

end

end HigherToposTheory.GroupoidResolution
