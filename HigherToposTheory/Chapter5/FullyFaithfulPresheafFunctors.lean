module

public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import LeanFormalizations.Quasicategories.RightMappingSpaces
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
import all LeanFormalizations.Quasicategories.RelativeMappingSpacePullbacks
import LeanFormalizations.Quasicategories.PointFatJoinAdjunction
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import all LeanFormalizations.Quasicategories.CofinalComposition

/-!
# Fully faithful functors out of presheaves

[HTT Proposition 5.1.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=350).
For a representable source, complete compactness computes the mapping space
to a presheaf by a colimit over its Yoneda slice. For a fixed target, the
sections of the representable right fibration compute the contravariant
limit over the Yoneda slice of the source.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "W" => simplicialGeometricWeakEquivalences

private theorem geometric_iff_homotopyInverse {X Y : SSet.{v}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) : W f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan f)

private theorem geometric_iff_of_square {X Y X' Y' : SSet.{v}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : f ≫ b = a ≫ f') (ha : W a) (hb : W b) : W f ↔ W f' := by
  let L := toKanHomotopyCategory.{v}
  simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at ha hb ⊢
  let := ha
  let := hb
  have he : L.map f ≫ L.map b = L.map a ≫ L.map f' := by
    rw [← L.map_comp, ← L.map_comp, h]
  rw [← isIso_comp_right_iff (L.map f) (L.map b), he, isIso_comp_left_iff]

section Pullbacks

variable {B C E E' D T : SSet.{v}} {F : B ⟶ C} {p : E ⟶ B} {p' : E' ⟶ C}
  {m : E ⟶ E'} (hm : m ≫ p' = p ≫ F)

private def pullbackComparison (b : D ⟶ B) (b' : D ⟶ C) (hb : b' = b ≫ F) :
    (Over.pullback b).obj (Over.mk p) ⟶ (Over.pullback b').obj (Over.mk p') :=
  Over.homMk (pullback.map p b p' b' m (𝟙 _) F hm.symm ((Category.id_comp _).trans hb).symm)
    (by exact (pullback.lift_snd _ _ _).trans (Category.comp_id _))

private theorem pullbackComparison_fst (b : D ⟶ B) (b' : D ⟶ C) (hb : b' = b ≫ F) :
    (pullbackComparison hm b b' hb).left ≫ pullback.fst p' b' = pullback.fst p b ≫ m :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_pullbackComparison_restrict_iff
    (b : D ⟶ B) (b' : D ⟶ C) (hb : b' = b ≫ F) (i : T ⟶ D) :
    W ((Over.pullback i).map (pullbackComparison hm b b' hb)).left ↔
      W (pullbackComparison hm (i ≫ b) (i ≫ b') (by rw [hb, Category.assoc])).left := by
  let e := ((IsPullback.of_hasPullback (pullback.snd p b) i).paste_horiz
    (IsPullback.of_hasPullback p b)).isoPullback
  let e' := ((IsPullback.of_hasPullback (pullback.snd p' b') i).paste_horiz
    (IsPullback.of_hasPullback p' b')).isoPullback
  apply geometric_iff_of_square (a := e.hom) (b := e'.hom) ?_
    (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.of_isIso _)
  let f := pullbackComparison hm b b' hb
  apply pullback.hom_ext
  · have hf : ((Over.pullback i).map f).left ≫ pullback.fst (pullback.snd p' b') i =
        pullback.fst (pullback.snd p b) i ≫ f.left := pullback.lift_fst _ _ _
    simp only [Category.assoc, e, e', IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_fst_assoc, ← Category.assoc (((Over.pullback i).map f).left), hf,
      Category.assoc, f, pullbackComparison_fst]
  · have hs : ((Over.pullback i).map f).left ≫ pullback.snd (pullback.snd p' b') i =
        pullback.snd (pullback.snd p b) i := Over.w _
    let g := pullbackComparison hm (i ≫ b) (i ≫ b') (by rw [hb, Category.assoc])
    have ht : g.left ≫ pullback.snd p' (i ≫ b') = pullback.snd p (i ≫ b) := g.w
    rw [Category.assoc, IsPullback.isoPullback_hom_snd, hs, Category.assoc, ht,
      IsPullback.isoPullback_hom_snd]

private theorem geometric_pullbackComparison_congr
    {b c : D ⟶ B} {b' c' : D ⟶ C} {hb : b' = b ≫ F} {hc : c' = c ≫ F}
    (h : b = c) (h' : b' = c') :
    W (pullbackComparison hm b b' hb).left ↔ W (pullbackComparison hm c c' hc).left := by
  subst c
  subst c'
  rfl

private theorem geometric_pullbackComparison_vertex_iff
    (b : D ⟶ B) (b' : D ⟶ C) (hb : b' = b ≫ F) (i : (Δ[0] : SSet.{v}) ⟶ D) :
    W ((Over.pullback i).map (pullbackComparison hm b b' hb)).left ↔
      W (pullbackComparison hm (SSet.const (X := Δ[0]) (SSet.yonedaEquiv (i ≫ b)))
        (SSet.const (F.app (op ⦋0⦌) (SSet.yonedaEquiv (i ≫ b))))
        (SSet.const_comp _ _).symm).left := by
  rw [geometric_pullbackComparison_restrict_iff]
  apply geometric_pullbackComparison_congr hm
  · exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, hb, ← Category.assoc, SSet.yonedaEquiv_comp]

end Pullbacks

section Covariant

variable {B C : SSet.{v}} (F : B ⟶ C)

private def fixedSourceMap (x : B _⦋0⦌) :
    fixedSourceArrows x ⟶ fixedSourceArrows (F.app (op ⦋0⦌) x) :=
  (fixedSourceArrowsHomEquiv _).symm
    ⟨(fixedSourceArrowsHomEquiv x (𝟙 _)).val ≫ F, by
      rw [← Category.assoc, (fixedSourceArrowsHomEquiv x (𝟙 _)).property, SSet.const_comp]⟩

private theorem fixedSourceMap_cylinder (x : B _⦋0⦌) {T : SSet.{v}}
    (a : T ⟶ fixedSourceArrows x) :
    (fixedSourceArrowsHomEquiv _ (a ≫ fixedSourceMap F x)).val =
      (fixedSourceArrowsHomEquiv x a).val ≫ F := by
  rw [fixedSourceArrowsHomEquiv_naturality, fixedSourceMap, Equiv.apply_symm_apply,
    ← Category.assoc, ← fixedSourceArrowsHomEquiv_naturality, Category.comp_id]

private theorem fixedSourceMap_target (x : B _⦋0⦌) :
    fixedSourceMap F x ≫ fixedSourceArrowsTarget (F.app (op ⦋0⦌) x) =
      fixedSourceArrowsTarget x ≫ F := by
  rw [← fixedSourceArrowsHomEquiv_target, ← Category.id_comp (fixedSourceMap F x),
    fixedSourceMap_cylinder, ← Category.assoc, fixedSourceArrowsHomEquiv_target, Category.id_comp]

variable [B.Quasicategory] [C.Quasicategory]

private theorem geometric_fixedSourceMap_fibre_iff (x y : B _⦋0⦌) :
    W (pullbackComparison (fixedSourceMap_target F x) (SSet.const (X := Δ[0]) y)
      (SSet.const (F.app (op ⦋0⦌) y)) (SSet.const_comp _ _).symm).left ↔
        W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y) := by
  let a := (pullbackComparison (fixedSourceMap_target F x) (SSet.const (X := Δ[0]) y)
    (SSet.const (F.app (op ⦋0⦌) y)) (SSet.const_comp _ _).symm).left
  have h : W a ↔ W (cylinderMappingFiberMap F x y) := by
    apply geometric_iff_of_square (a := (fixedSourceTargetFiberIso x y).hom)
      (b := (fixedSourceTargetFiberIso _ _).hom) ?_ (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.of_isIso _)
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    rw [fixedSourceTargetFiberIso_computation, cylinderMappingFiberMap_homEquiv,
      ← Category.id_comp (fixedSourceTargetFiberIso x y).hom, fixedSourceTargetFiberIso_computation,
      Category.id_comp]
    dsimp only [a]
    rw [pullbackComparison_fst, fixedSourceMap_cylinder]
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  let := cylinderMappingFiber_kanComplex x y
  let := cylinderMappingFiber_kanComplex (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  exact h.trans ((geometric_iff_homotopyInverse _).trans
    ((hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap F x y).symm.trans
      (geometric_iff_homotopyInverse _).symm))

private theorem geometric_rightMappingSpaceMap_of_compact_colimit {K : SSet.{v}}
    (q : simplicialRightCone K ⟶ B) (x : B _⦋0⦌)
    (h : W (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) q)
      (simplicialRightConeDiagram.app K)))
    (h' : W (pullback.fst (pullback.snd (fixedSourceArrowsTarget (F.app (op ⦋0⦌) x)) (q ≫ F))
      (simplicialRightConeDiagram.app K)))
    (hv : ∀ k : K _⦋0⦌, W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F x
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F x (colimitConeApex q)) := by
  let j := simplicialRightConeDiagram.app K
  let t := simplicialRightConePoint.app K
  let p := fixedSourceArrowsTarget x
  let p' := fixedSourceArrowsTarget (F.app (op ⦋0⦌) x)
  let f := pullbackComparison (fixedSourceMap_target F x) q (q ≫ F) rfl
  let P := (Over.pullback q).obj (Over.mk p)
  let Q := (Over.pullback (q ≫ F)).obj (Over.mk p')
  have hp : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p q) (leftFibrations_fixedSourceArrowsTarget x)
  have hp' : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p' (q ≫ F))
      (leftFibrations_fixedSourceArrowsTarget _)
  have hb : W ((Over.pullback j).map f).left := by
    apply simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration
    · exact leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp'
    apply (covariantHEquivalences_iff_geometric_vertexFibres _
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp')).2
    intro k
    have he := (NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (Over.pullbackComp k j) (Over.forget _ ⋙ toKanHomotopyCategory)) f).symm
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    apply he.mpr
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    change W ((Over.pullback (k ≫ j)).map f).left
    dsimp only [f]
    rw [geometric_pullbackComparison_vertex_iff, geometric_fixedSourceMap_fibre_iff]
    rw [Category.assoc, SSet.yonedaEquiv_comp]
    exact hv (SSet.yonedaEquiv k)
  have ht : W f.left := by
    exact (geometric_iff_of_square (f := ((Over.pullback j).map f).left) (f' := f.left)
      (a := pullback.fst P.hom j) (b := pullback.fst Q.hom j)
      (pullback.lift_fst _ _ _) h h').1 hb
  have ha : W ((Over.pullback t).map f).left := by
    apply (geometric_iff_of_square (a := pullback.fst P.hom t)
      (b := pullback.fst Q.hom t) (pullback.lift_fst _ _ _) ?_ ?_).2 ht
    · exact simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_leftFibration_rightCone_apexInclusion _ hp)
    · exact simplicialGeometricWeakEquivalences_of_isCofinal
        (isCofinal_leftFibration_rightCone_apexInclusion _ hp')
  rwa [geometric_pullbackComparison_vertex_iff, geometric_fixedSourceMap_fibre_iff] at ha

end Covariant

section Contravariant

variable {B C : SSet.{v}} (F : B ⟶ C)

private abbrev overPoint {B : SSet.{v}} (y : B _⦋0⦌) :=
  leftJoinExtensionsProjection (SSet.const (X := Δ[0]) y)

private def overPointMap (y : B _⦋0⦌) :
    leftJoinExtensions (SSet.const (X := Δ[0]) y) ⟶
      leftJoinExtensions (SSet.const (X := Δ[0]) (F.app (op ⦋0⦌) y)) :=
  leftJoinExtensionsPostcomp (SSet.const y) F ≫
    eqToHom (congrArg leftJoinExtensions (SSet.const_comp (X := Δ[0]) y F))

private theorem overPointMap_projection (y : B _⦋0⦌) :
    overPointMap F y ≫ overPoint (F.app (op ⦋0⦌) y) = overPoint y ≫ F := by
  rw [overPointMap, Category.assoc, LeanFormalizations.Quasicategories.sliceProjection_change,
    leftJoinExtensionsPostcomp_projection]
  exact SSet.const_comp y F

set_option backward.isDefEq.respectTransparency false in
private theorem overPointMap_fibre (x y : B _⦋0⦌) :
    (pullbackComparison (overPointMap_projection F y) (SSet.const (X := Δ[0]) x)
      (SSet.const (F.app (op ⦋0⦌) x)) (SSet.const_comp _ _).symm).left =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y := by
  let x' := F.app (op ⦋0⦌) x
  let y' := F.app (op ⦋0⦌) y
  let a : LeanFormalizations.Quasicategories.rightMappingSpace x y ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace x' y' :=
    (pullbackComparison (overPointMap_projection F y) (SSet.const (X := Δ[0]) x)
      (SSet.const x') (SSet.const_comp _ _).symm).left
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap F x y
  change a = m
  apply pullback.hom_ext
  · calc
      a ≫ pullback.fst (overPoint y') (SSet.const x') =
          pullback.fst (overPoint y) (SSet.const x) ≫ overPointMap F y :=
        pullbackComparison_fst (overPointMap_projection F y) _ _ _
      _ = m ≫ pullback.fst (overPoint y') (SSet.const x') :=
        LeanFormalizations.Quasicategories.mappingProjection_postcomp F x y
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem geometric_representable_restriction {B : SSet.{v}} [B.Quasicategory]
    {K : SSet.{v}} (q : simplicialRightCone K ⟶ B) (hq : IsColimitDiagram q)
    (y : B _⦋0⦌) :
    W (sectionSpaceRestriction (simplicialRightConeDiagram.app K)
      (pullback.snd (overPoint y) q) (𝟙 (simplicialRightCone K))) := by
  let j := simplicialRightConeDiagram.app K
  let p := SSet.const (X := Δ[0]) y
  let e := simplicialOvercategoryIsoShared p
  have he := geometric_sectionSpaceRestriction_iff_of_targetIso e
    (simplicialOvercategoryIsoShared_projection p) q j
  have hr := he.1 (simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((isColimitDiagram_iff_representableSectionRestriction q).1 hq y))
  exact (geometric_iff_of_square (sectionSpaceRestriction_baseChange j (overPoint y) q)
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.of_isIso _)).1 hr

set_option backward.isDefEq.respectTransparency false in
private theorem sectionSpaceBaseChange_postcompose {K D : SSet.{v}}
    {P Q : Over D} (f : P ⟶ Q) (j : K ⟶ D) :
    sectionSpacePostcompose P.hom Q.hom f.left f.w (j ≫ 𝟙 D) ≫
        sectionSpaceBaseChange Q.hom j (𝟙 K) (j ≫ 𝟙 D) (by simp) =
      sectionSpaceBaseChange P.hom j (𝟙 K) (j ≫ 𝟙 D) (by simp) ≫
        sectionSpacePostcompose ((Over.pullback j).obj P).hom ((Over.pullback j).obj Q).hom
          ((Over.pullback j).map f).left ((Over.pullback j).map f).w (𝟙 K) := by
  let k := j ≫ 𝟙 D
  let g := (Over.pullback j).map f
  let a := sectionSpaceBaseChange P.hom j (𝟙 K) k (by simp [k])
  let b := sectionSpaceBaseChange Q.hom j (𝟙 K) k (by simp [k])
  have h₁ : g.left ≫ pullback.snd Q.hom j = pullback.snd P.hom j := g.w
  change sectionSpacePostcompose P.hom Q.hom f.left f.w k ≫ b =
    a ≫ sectionSpacePostcompose (pullback.snd P.hom j) (pullback.snd Q.hom j) g.left h₁ (𝟙 K)
  apply sectionSpace_hom_ext
  dsimp only [b]
  rw [sectionSpaceBaseChange_val, sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp a]
  dsimp only [a]
  rw [sectionSpaceBaseChange_val]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc,
      show g.left ≫ pullback.fst Q.hom j = pullback.fst P.hom j ≫ f.left from pullback.lift_fst _ _ _,
      pullback.lift_fst_assoc, ← Category.id_comp (sectionSpacePostcompose P.hom Q.hom f.left f.w k),
      sectionSpaceHomEquiv_comp_postcompose]
  · rw [pullback.lift_snd, Category.assoc, h₁, pullback.lift_snd]

variable [B.Quasicategory] [C.Quasicategory]

set_option maxHeartbeats 160000 in
private theorem geometric_rightMappingSpaceMap_of_colimit {K : SSet.{v}}
    (q : simplicialRightCone K ⟶ B) (y : B _⦋0⦌)
    (hq : IsColimitDiagram q) (hq' : IsColimitDiagram (q ≫ F))
    (hv : ∀ k : K _⦋0⦌, W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) y)) :
    W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F (colimitConeApex q) y) := by
  let j := simplicialRightConeDiagram.app K
  let t := simplicialRightConePoint.app K
  let Fq := q ≫ F
  let P := (Over.pullback q).obj (Over.mk (overPoint y))
  let Q := (Over.pullback Fq).obj (Over.mk (overPoint (F.app (op ⦋0⦌) y)))
  let f : P ⟶ Q := pullbackComparison (overPointMap_projection F y) q Fq rfl
  have hp : rightFibrations P.hom := rightFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) (rightFibrations_leftJoinExtensionsProjection _)
  have hqf : rightFibrations Q.hom := rightFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) (rightFibrations_leftJoinExtensionsProjection _)
  let f' := (Over.pullback j).map f
  let P' := (Over.pullback j).obj P
  let Q' := (Over.pullback j).obj Q
  have hp' : rightFibrations P'.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hqf' : rightFibrations Q'.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hqf
  have hbase : W (sectionSpacePostcompose P'.hom Q'.hom f'.left f'.w (𝟙 K)) := by
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    have hf : RightFibrationPointwiseEquivalence f' := by
      intro k
      let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
      let := kanComplex_pullback_of_rightFibrations P'.hom hp' k
      let := kanComplex_pullback_of_rightFibrations Q'.hom hqf' k
      apply (geometric_iff_homotopyInverse _).1
      change W ((Over.pullback k).map f').left
      have he := NatIso.isIso_map_iff
        (Functor.isoWhiskerRight (Over.pullbackComp k j) (Over.forget _ ⋙ toKanHomotopyCategory)) f
      apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      apply he.mp
      apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      change W ((Over.pullback (k ≫ j)).map f).left
      dsimp only [f]
      rw [geometric_pullbackComparison_vertex_iff, overPointMap_fibre, Category.assoc, SSet.yonedaEquiv_comp]
      exact hv (SSet.yonedaEquiv k)
    have hsec : RightFibrationSectionEquivalence f' :=
      ((rightFibrationPointwiseEquivalence_tfae f' hp' hqf').out 1 3).1 hf
    exact (hsec (Over.mk (𝟙 K))).2.2
  have hbase' : W (sectionSpacePostcompose P.hom Q.hom f.left f.w (j ≫ 𝟙 _)) :=
    (geometric_iff_of_square (sectionSpaceBaseChange_postcompose f j)
      (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.of_isIso _)).2 hbase
  have hcone : W (sectionSpacePostcompose P.hom Q.hom f.left f.w (𝟙 _)) :=
    (geometric_iff_of_square (sectionSpaceRestriction_postcompose f (𝟙 _) j).symm
      (geometric_representable_restriction q hq y)
      (geometric_representable_restriction Fq hq' (F.app (op ⦋0⦌) y))).2 hbase'
  have hpoint : W (vertexFiberMap P.hom Q.hom f.left f.w (t ≫ 𝟙 _)) :=
    (geometric_iff_of_square (sectionSpacePostcompose_pointSectionEvaluation P.hom Q.hom f.left f.w (𝟙 _) t)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne P.hom hp (𝟙 _) t
            (rightAnodyneExtensions_simplicialJoinInr_point K))))
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne Q.hom hqf (𝟙 _) t
            (rightAnodyneExtensions_simplicialJoinInr_point K))))).1 hcone
  change W ((Over.pullback (t ≫ 𝟙 _)).map f).left at hpoint
  dsimp only [f] at hpoint
  rwa [geometric_pullbackComparison_vertex_iff, overPointMap_fibre, Category.comp_id] at hpoint

end Contravariant

open PresheafAmbient (ambientLift PreservesSmallColimits densityIndexIso
  densityIndexIso_evaluation isColimitDiagram_densityCone categoricalEquivalences_yonedaCorestriction)
open PointwiseKanExtension (linkProjection linkEvaluation_inl)

private theorem isIso_homotopyHomMap_comp_iff {A B C : SSet.{v}} (j : A ⟶ B) (F : B ⟶ C)
    (hj : SimplicialMap.IsFullyFaithful j) (x y : A _⦋0⦌) :
    IsIso (homotopyHomMap (j ≫ F) (x := x) (y := y) rfl rfl) ↔
      IsIso (homotopyHomMap F (x := j.app (op ⦋0⦌) x) (y := j.app (op ⦋0⦌) y) rfl rfl) := by
  let : IsIso (homotopyHomMap j (x := x) (y := y) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory j).1 hj x y
  rw [← homotopyHomMap_comp j F _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl, isIso_comp_left_iff]

private theorem geometric_on_yoneda_vertices (A : SSet.{u}) {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (F : PresheafAmbient.presheaves.{u,w} A ⟶ C) (h : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u,w} A ≫ F))
    (a b : A _⦋0⦌) :
    W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F
      (ULift.up (printedYonedaVertex a)) (ULift.up (printedYonedaVertex b))) := by
  let j := PresheafAmbient.yoneda.{u,w} A
  let R := fullVertexImage j
  let i := R.ι
  let s := (toFullVertexImage j).app (op ⦋0⦌) (ULift.up (ULift.up a))
  let t := (toFullVertexImage j).app (op ⦋0⦌) (ULift.up (ULift.up b))
  have hs : i.app (op ⦋0⦌) s = ULift.up (printedYonedaVertex a) :=
    ConcreteCategory.congr_hom (congr_app (toFullVertexImage_ι j) (op ⦋0⦌)) _
  have ht : i.app (op ⦋0⦌) t = ULift.up (printedYonedaVertex b) :=
    ConcreteCategory.congr_hom (congr_app (toFullVertexImage_ι j) (op ⦋0⦌)) _
  have hIF : SimplicialMap.IsFullyFaithful (i ≫ F) := by
    -- The corestriction of Yoneda is surjective on the vertices of its image.
    have hcomp : toFullVertexImage j ≫ (i ≫ F) = j ≫ F := by
      rw [← Category.assoc, toFullVertexImage_ι]
    have h₀ : SimplicialMap.IsFullyFaithful (toFullVertexImage j) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences_yonedaCorestriction A))).1
    apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).2
    intro v v'
    obtain ⟨x, rfl⟩ := surjective_toFullVertexImage_vertices j v
    obtain ⟨y, rfl⟩ := surjective_toFullVertexImage_vertices j v'
    exact (isIso_homotopyHomMap_comp_iff _ _ h₀ x y).1
      ((SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1 (hcomp.symm ▸ h) x y)
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι _
  have h₁ := simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap i).1 hi s t)
  have h₂ := simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap (i ≫ F)).1 hIF s t)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at h₂
  rw [← hs, ← ht]
  apply (geometric_iff_of_square (b := 𝟙 _) ?_ h₁ (simplicialGeometricWeakEquivalences.id_mem _)).1 h₂
  rw [Category.comp_id]

private abbrev liftedDensityCone (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :=
  IndAmbient.liftCone.{u+1,w} (printedYonedaDensityCone A X)

private theorem liftedDensityCone_colimit (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    IsColimitDiagram (liftedDensityCone.{u,w} A X) := by
  rw [liftedDensityCone, ← densityIndexIso_evaluation]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (densityIndexIso.{u,w} A X).hom) _).1
    (isColimitDiagram_densityCone A (ULift.up X))

set_option backward.isDefEq.respectTransparency false in
private theorem liftedDensityCone_apex (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    colimitConeApex (liftedDensityCone.{u,w} A X) = ULift.up X := by
  let e := densityIndexIso.{u,w} A X
  have hp : simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map e.hom =
      simplicialRightConePoint.app (PresheafAmbient.densityIndex A (ULift.up X)) := by
    exact (simplicialRightConePoint.naturality e.hom).symm.trans (Category.id_comp _)
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ liftedDensityCone.{u,w} A X) = _
  rw [liftedDensityCone, ← densityIndexIso_evaluation, ← Category.assoc, hp]
  exact (congrArg SSet.yonedaEquiv (PointwiseKanExtension.linkEvaluation_inr _ _)).trans
    (SSet.yonedaEquiv_const _)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedDensityCone_vertex (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌)
    (k : (ambientLift.{u,w}.obj (printedYonedaDensityIndex A X)) _⦋0⦌) :
    ∃ a : A _⦋0⦌, (colimitConeDiagram (liftedDensityCone.{u,w} A X)).app (op ⦋0⦌) k =
      ULift.up (printedYonedaVertex a) := by
  let e := densityIndexIso.{u,w} A X
  let z := (linkProjection (PresheafAmbient.yoneda.{u,w} A) (SSet.const (X := Δ[0]) (ULift.up X))).app
    (op ⦋0⦌) (e.hom.app (op ⦋0⦌) k)
  obtain ⟨z₀, hz⟩ := ULift.up_surjective z
  obtain ⟨a, rfl⟩ := ULift.up_surjective z₀
  refine ⟨a, ?_⟩
  have he : colimitConeDiagram (liftedDensityCone.{u,w} A X) =
      e.hom ≫ linkProjection (PresheafAmbient.yoneda.{u,w} A) (SSet.const (X := Δ[0]) (ULift.up X)) ≫ PresheafAmbient.yoneda.{u,w} A := by
    rw [liftedDensityCone, ← densityIndexIso_evaluation]
    change simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map e.hom ≫
      PresheafAmbient.densityCone A (ULift.up X) = _
    have hj : simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map e.hom =
        e.hom ≫ simplicialRightConeDiagram.app _ := (simplicialRightConeDiagram.naturality e.hom).symm
    rw [← Category.assoc, hj, Category.assoc]
    congr 1
    exact linkEvaluation_inl _ _
  rw [he]
  change (PresheafAmbient.yoneda.{u,w} A).app (op ⦋0⦌) z = _
  rw [← hz]
  rfl

public section

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.1.6.10 on the original mapping spaces. The smallness
bound is that of the presheaf values, independently of the target universe. -/
theorem geometric_rightMappingSpaceMap_presheafFunctor (A : SSet.{u})
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (F : PresheafAmbient.presheaves.{u,w} A ⟶ C)
    (hF : PreservesSmallColimits.{u} F)
    (hf : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u,w} A ≫ F))
    (hcompact : ∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
      ((PresheafAmbient.yoneda.{u,w} A ≫ F).app (op ⦋0⦌) (ULift.up (ULift.up a))))
    (X Y : (PresheafAmbient.presheaves.{u,w} A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (LeanFormalizations.Quasicategories.rightMappingSpaceMap F X Y) := by
  have onRepresentable (a : A _⦋0⦌) (Y : (PresheafAmbient.presheaves.{u,w} A) _⦋0⦌) :
      W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F (ULift.up (printedYonedaVertex a)) Y) := by
    obtain ⟨Y, rfl⟩ := ULift.up_surjective Y
    let q := liftedDensityCone.{u,w} A Y
    let := printedYonedaDensityIndex_degreewiseSmall A Y
    let := IndAmbient.small_lift.{u+1,w,u} (printedYonedaDensityIndex A Y)
    have hq := liftedDensityCone_colimit.{u,w} A Y
    have hc := IndAmbient.geometric_pullback_liftCone (fixedSourceArrowsTarget (printedYonedaVertex a))
      (printedYonedaDensityCone A Y) _ (IndAmbient.liftFixedSourceIso.{u+1,w} (printedYonedaVertex a))
      (IndAmbient.liftFixedSourceIso_target.{u+1,w} (printedYonedaVertex a))
      (isCompletelyCompact_printedYonedaVertex a _ (isColimitDiagram_printedYonedaDensityCone A Y))
    rw [← liftedDensityCone_apex.{u,w} A Y]
    apply geometric_rightMappingSpaceMap_of_compact_colimit F q _ hc (hcompact a _ (hF q hq))
    intro k
    obtain ⟨b, hb⟩ := liftedDensityCone_vertex.{u,w} A Y k
    change W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F
      (ULift.up (printedYonedaVertex a)) ((colimitConeDiagram q).app (op ⦋0⦌) k))
    rw [hb]
    exact geometric_on_yoneda_vertices A F hf a b
  obtain ⟨X, rfl⟩ := ULift.up_surjective X
  let q := liftedDensityCone.{u,w} A X
  let := printedYonedaDensityIndex_degreewiseSmall A X
  let := IndAmbient.small_lift.{u+1,w,u} (printedYonedaDensityIndex A X)
  have hq := liftedDensityCone_colimit.{u,w} A X
  rw [← liftedDensityCone_apex.{u,w} A X]
  apply geometric_rightMappingSpaceMap_of_colimit F q Y hq (hF q hq)
  intro k
  obtain ⟨a, ha⟩ := liftedDensityCone_vertex.{u,w} A X k
  change W (LeanFormalizations.Quasicategories.rightMappingSpaceMap F ((colimitConeDiagram q).app (op ⦋0⦌) k) Y)
  rw [ha]
  exact onRepresentable a Y

/-- HTT Proposition 5.1.6.10. A small-colimit-preserving functor from
presheaves is fully faithful when its Yoneda restriction is fully faithful
and each image of a representable is completely compact. -/
theorem isFullyFaithful_presheafFunctor (A : SSet.{u})
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (F : PresheafAmbient.presheaves.{u,w} A ⟶ C)
    (hF : PreservesSmallColimits.{u} F)
    (hf : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u,w} A ≫ F))
    (hcompact : ∀ a : A _⦋0⦌, IsCompletelyCompact.{u}
      ((PresheafAmbient.yoneda.{u,w} A ≫ F).app (op ⦋0⦌) (ULift.up (ULift.up a)))) :
    SimplicialMap.IsFullyFaithful F :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).2
    (fun X Y ↦ by
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex X Y
      let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
        (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y)
      exact (geometric_iff_homotopyInverse _).1 (geometric_rightMappingSpaceMap_presheafFunctor A F hF hf hcompact X Y))

end
end
end HigherToposTheory
