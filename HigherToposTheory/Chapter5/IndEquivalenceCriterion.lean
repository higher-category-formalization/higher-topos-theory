module

public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter4.SmoothMaps
import all HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all LeanFormalizations.Quasicategories.CofinalComposition
import all LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-!
# Fully faithful functors and equivalences out of Ind

HTT Proposition 5.3.5.11, printed pp. 407–408. The two closure arguments
use the left and right fibrations of maps out of and into a fixed vertex.
Postcomposition by the given functor gives their comparisons over each
original diagram and cone.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse leftFibrations rightFibrations
  sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction sectionSpacePostcompose vertexFiberMap
  uliftJoinStdIso leftFibrations_iff_op_rightFibrations rightFibrations_ulift
  oppositePointUndercategoryIso oppositePointUndercategoryIso_projection leftJoinExtensionsProjection
  uliftPointOvercategoryIso uliftPointOvercategoryIso_projection)
open scoped CategoryTheory.Prod Simplicial

universe u v w z

namespace HigherToposTheory

noncomputable section

private abbrev W := simplicialGeometricWeakEquivalences.{w}

private local instance : (W.{w}).HasTwoOutOfThreeProperty := by
  change simplicialGeometricWeakEquivalences.{w}.HasTwoOutOfThreeProperty
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private def comparison {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {T : SSet.{w}} (c : T ⟶ B) :
    pullback p c ⟶ pullback q (c ≫ F) :=
  pullback.lift (pullback.fst p c ≫ m) (pullback.snd p c) (by
    rw [Category.assoc, hm, ← Category.assoc, pullback.condition, Category.assoc])

@[reassoc, simp]
private theorem comparison_fst {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {T : SSet.{w}} (c : T ⟶ B) :
    comparison m hm c ≫ pullback.fst q (c ≫ F) = pullback.fst p c ≫ m :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem comparison_snd {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {T : SSet.{w}} (c : T ⟶ B) :
    comparison m hm c ≫ pullback.snd q (c ≫ F) = pullback.snd p c :=
  pullback.lift_snd _ _ _

private def restriction {X B S T : SSet.{w}} (p : X ⟶ B) (c : T ⟶ B) (i : S ⟶ T) :
    pullback p (i ≫ c) ⟶ pullback p c :=
  pullback.lift (pullback.fst p (i ≫ c)) (pullback.snd p (i ≫ c) ≫ i) (by
    rw [Category.assoc, pullback.condition])

@[reassoc, simp]
private theorem restriction_fst {X B S T : SSet.{w}} (p : X ⟶ B) (c : T ⟶ B) (i : S ⟶ T) :
    restriction p c i ≫ pullback.fst p c = pullback.fst p (i ≫ c) :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem restriction_snd {X B S T : SSet.{w}} (p : X ⟶ B) (c : T ⟶ B) (i : S ⟶ T) :
    restriction p c i ≫ pullback.snd p c = pullback.snd p (i ≫ c) ≫ i :=
  pullback.lift_snd _ _ _

private theorem restriction_square {X B S T : SSet.{w}} (p : X ⟶ B) (c : T ⟶ B) (i : S ⟶ T) :
    IsPullback (restriction p c i) (pullback.snd p (i ≫ c)) (pullback.snd p c) i := by
  apply IsPullback.of_right (h₁₂ := pullback.fst p c) (h₂₂ := c) (v₁₃ := p)
  · simpa only [restriction_fst] using IsPullback.of_hasPullback p (i ≫ c)
  · simp
  · exact IsPullback.of_hasPullback p c

private abbrev pullbackChange {X B T : SSet.{w}} (p : X ⟶ B) {a b : T ⟶ B} (h : a = b) :
    pullback p a ⟶ pullback p b :=
  eqToHom (congrArg (fun c : T ⟶ B ↦ pullback p c) h)

@[reassoc, simp]
private theorem pullbackChange_fst {X B T : SSet.{w}} (p : X ⟶ B) {a b : T ⟶ B} (h : a = b) :
    pullbackChange p h ≫ pullback.fst p b = pullback.fst p a := by
  subst b
  simp

@[reassoc, simp]
private theorem pullbackChange_snd {X B T : SSet.{w}} (p : X ⟶ B) {a b : T ⟶ B} (h : a = b) :
    pullbackChange p h ≫ pullback.snd p b = pullback.snd p a := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_naturality {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {S T : SSet.{w}}
    (c : T ⟶ B) (i : S ⟶ T) :
    restriction p c i ≫ comparison m hm c =
      comparison m hm (i ≫ c) ≫
        pullbackChange q (Category.assoc i c F) ≫ restriction q (c ≫ F) i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, comparison_fst, restriction_fst_assoc, restriction_fst,
      pullbackChange_fst]
  · simp only [Category.assoc, comparison_snd, restriction_snd, pullbackChange_snd_assoc,
      comparison_snd_assoc]

private def coneComparison {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {T : SSet.{w}} (c : T ⟶ B) :
    Over.mk (pullback.snd p c) ⟶ Over.mk (pullback.snd q (c ≫ F)) :=
  Over.homMk (comparison m hm c) (comparison_snd m hm c)

set_option backward.isDefEq.respectTransparency false in
private theorem vertexFiberMap_coneComparison {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {T : SSet.{w}} (c : T ⟶ B)
    (i : (Δ[0] : SSet.{w}) ⟶ T) :
    (restriction_square p c i).isoPullback.hom ≫
      vertexFiberMap _ _ (coneComparison m hm c).left (coneComparison m hm c).w i =
      comparison m hm (i ≫ c) ≫ pullbackChange q (Category.assoc i c F) ≫
        (restriction_square q (c ≫ F) i).isoPullback.hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, vertexFiberMap, pullback.lift_fst, coneComparison, Over.homMk_left, Over.mk_hom,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_fst]
    exact comparison_naturality m hm c i
  · simp only [Category.assoc, vertexFiberMap, pullback.lift_snd, Over.mk_hom,
      IsPullback.isoPullback_hom_snd,
      pullbackChange_snd, comparison_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_vertexFiberMap_coneComparison_iff
    {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) {T : SSet.{w}} (c : T ⟶ B)
    (i : (Δ[0] : SSet.{w}) ⟶ T) :
    W (vertexFiberMap _ _ (coneComparison m hm c).left (coneComparison m hm c).w i) ↔
      W (comparison m hm (i ≫ c)) := by
  rw [← W.cancel_left_of_respectsIso (restriction_square p c i).isoPullback.hom,
    vertexFiberMap_coneComparison,
    W.cancel_right_of_respectsIso _ (pullbackChange q (Category.assoc i c F) ≫ (restriction_square q (c ≫ F) i).isoPullback.hom)]

private abbrev underProjection {B : SSet.{w}} (x : B _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ B)

private abbrev overProjection {B : SSet.{w}} (y : B _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ B)

private abbrev underChange {B D : SSet.{w}} (F : B ⟶ D) (x : B _⦋0⦌) :=
  simplicialUndercategoryChange (SSet.const x : Δ[0] ⟶ B) (𝟙 _) F
    ((by rw [Category.id_comp, SSet.const_comp]))

private abbrev overChange {B D : SSet.{w}} (F : B ⟶ D) (y : B _⦋0⦌) :=
  simplicialOvercategoryChange (SSet.const y : Δ[0] ⟶ B) (𝟙 _) F
    ((by rw [Category.id_comp, SSet.const_comp]))

private theorem underChange_projection {B D : SSet.{w}} (F : B ⟶ D) (x : B _⦋0⦌) :
    underChange F x ≫ underProjection (F.app (op ⦋0⦌) x) = underProjection x ≫ F :=
  simplicialUndercategoryChange_projection ..

private theorem overChange_projection {B D : SSet.{w}} (F : B ⟶ D) (y : B _⦋0⦌) :
    overChange F y ≫ overProjection (F.app (op ⦋0⦌) y) = overProjection y ≫ F :=
  simplicialOvercategoryChange_projection ..

private theorem geometric_iff_homotopyInverse {X Y : SSet.{w}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    W f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f)

private theorem geometric_underComparison_iff {B D : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    (F : B ⟶ D) (x y : B _⦋0⦌) :
    W (comparison (underChange F x) (underChange_projection F x) (SSet.const y : Δ[0] ⟶ B)) ↔
      W (rightMappingSpaceMap F x y) := by
  let : (simplicialUndercategoryFiber (SSet.const x : Δ[0] ⟶ B) (SSet.const y)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (simplicialUndercategoryFiber (SSet.const (F.app (op ⦋0⦌) x) : Δ[0] ⟶ D)
      ((SSet.const y : Δ[0] ⟶ B) ≫ F)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have he : comparison (underChange F x) (underChange_projection F x) (SSet.const y : Δ[0] ⟶ B) ≫
      pullbackChange (underProjection (F.app (op ⦋0⦌) x)) (SSet.const_comp y F) =
      simplicialUndercategoryFiberChange (SSet.const x : Δ[0] ⟶ B) (𝟙 _) F
        (by rw [Category.id_comp, SSet.const_comp]) (SSet.const y) (SSet.const_comp y F) := by
    apply pullback.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← W.cancel_right_of_respectsIso _
    (pullbackChange (underProjection (F.app (op ⦋0⦌) x)) (SSet.const_comp y F)), he]
  let : (simplicialUndercategoryFiber (SSet.const (F.app (op ⦋0⦌) x) : Δ[0] ⟶ D)
      (SSet.const (F.app (op ⦋0⦌) y) : Δ[0] ⟶ D)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber _ _
  rw [geometric_iff_homotopyInverse,
    simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace,
    leftMappingSpacePostcomp_eq_leftMappingSpaceMap,
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) x)
    (F.app (op ⦋0⦌) y)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  rw [← geometric_iff_homotopyInverse,
    ← W.cancel_left_of_respectsIso (rightMappingSpaceIso x y).hom,
    ← rightMappingSpaceIso_naturality, W.cancel_right_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_overComparison_iff {B D : SSet.{w}} (F : B ⟶ D) (x y : B _⦋0⦌) :
    W (comparison (overChange F y) (overChange_projection F y) (SSet.const x : Δ[0] ⟶ B)) ↔
      W (rightMappingSpaceMap F x y) := by
  let d := (SSet.const x : Δ[0] ⟶ B)
  let q := overProjection (F.app (op ⦋0⦌) y)
  let f := comparison (overChange F y) (overChange_projection F y) d
  have he : f ≫ pullbackChange q (SSet.const_comp x F) = rightMappingSpaceMap F x y := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceMap F x y), rightMappingSpaceMap_homEquiv,
      rightMappingSpaceHomEquiv_val, rightMappingSpaceHomEquiv_val]
    rw [simplicialOvercategoryFiberHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val]
    rw [Category.assoc, pullbackChange_fst, comparison_fst, Category.id_comp,
      simplicialOvercategoryHomEquiv_change]
    rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← he, W.cancel_right_of_respectsIso]

private abbrev underFibration {B : SSet.{w}} [B.Quasicategory] (x : B _⦋0⦌) :
    leftFibrations (underProjection x) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private abbrev overFibration {B : SSet.{w}} [B.Quasicategory] (y : B _⦋0⦌) :
    rightFibrations (overProjection y) :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

private theorem geometric_comparison_of_leftFibrations
    {X Y B D T : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D} {F : B ⟶ D}
    (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (hp : leftFibrations p) (hq : leftFibrations q)
    (c : T ⟶ B) (h : ∀ v : Δ[0] ⟶ T, W (comparison m hm (v ≫ c))) :
    W (comparison m hm c) := by
  let f := coneComparison m hm c
  have hp' : leftFibrations (Over.mk (pullback.snd p c)).hom :=
    leftFibrations.pullback_snd _ _ hp
  have hq' : leftFibrations (Over.mk (pullback.snd q (c ≫ F))).hom :=
    leftFibrations.pullback_snd _ _ hq
  apply simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hq'
  apply (covariantHEquivalences_iff_geometric_vertexFibres f hp' hq').2
  intro v
  change W (vertexFiberMap _ _ f.left f.w v)
  exact (geometric_vertexFiberMap_coneComparison_iff m hm c v).2 (h v)

private theorem geometric_of_square {A B C D : SSet.{w}} {f : A ⟶ B} {g : C ⟶ D}
    {a : A ⟶ C} {b : B ⟶ D} (sq : a ≫ g = f ≫ b) (ha : W a) (hb : W b) :
    W f ↔ W g := by
  constructor
  · intro hf
    exact W.of_precomp _ _ ha (sq.symm ▸ W.comp_mem _ _ hf hb)
  · intro hg
    exact W.of_postcomp _ _ hb (sq ▸ W.comp_mem _ _ ha hg)

private theorem comparison_on_colimit_apex {B D I : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    (F : B ⟶ D) (x : B _⦋0⦌) (c : simplicialRightCone I ⟶ B)
    (hc : W (restriction (underProjection x) c (simplicialRightConeDiagram.app I)))
    (hc' : W (restriction (underProjection (F.app (op ⦋0⦌) x)) (c ≫ F)
      (simplicialRightConeDiagram.app I)))
    (h : ∀ i : I _⦋0⦌, W (rightMappingSpaceMap F x
      ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i))) :
    W (rightMappingSpaceMap F x (colimitConeApex c)) := by
  let j := simplicialRightConeDiagram.app I
  let m := underChange F x
  let hm := underChange_projection F x
  have hb : W (comparison m hm (j ≫ c)) := by
    apply geometric_comparison_of_leftFibrations m hm (underFibration x) (underFibration _) (j ≫ c)
    intro v
    obtain ⟨i, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    exact (geometric_underComparison_iff F x _).2 (h i)
  have ht : W (comparison m hm c) := by
    apply W.of_precomp _ _ hc
    rw [comparison_naturality]
    exact W.comp_mem _ _ hb ((W.cancel_left_of_respectsIso _ _).2 hc')
  let a := simplicialRightConePoint.app I
  have hA {E Z : SSet.{w}} (p : E ⟶ Z) (hp : leftFibrations p) (b : simplicialRightCone I ⟶ Z) :
      W (restriction p b a) :=
    simplicialGeometricWeakEquivalences_of_isCofinal
      (IsCofinal.of_isPullback_isSmooth (restriction_square p b a).flip
        (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint I))
        (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2
          (leftFibrations.pullback_snd _ _ hp))))
  have ha : W (comparison m hm (a ≫ c)) := by
    apply (W.cancel_right_of_respectsIso _ (pullbackChange _ (Category.assoc a c F))).1
      (W.of_postcomp _ (restriction _ _ a) (hA _ (underFibration _) (c ≫ F)) (by
        rw [Category.assoc, ← comparison_naturality]
        exact W.comp_mem _ _ (hA _ (underFibration x) c) ht))
  have hx : a ≫ c = SSet.const (colimitConeApex c) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  rw [hx] at ha
  exact (geometric_underComparison_iff F x _).1 ha

open LeanFormalizations.Quasicategories
  (sectionSpaceBaseChange sectionSpaceBaseChangeInv sectionSpaceHomEquiv_comp_parameter
    sectionSpaceHomEquiv_comp_restriction sectionSpaceHomEquiv_comp_postcompose
    sectionSpaceBaseChange_val sectionSpaceBaseChangeInv_val pointSectionSpaceIso
    pointSectionSpaceIso_hom_fst pointCotensorNatIso pointCotensorNatIso_hom_app pointTensorNatIso
    functionSpaceDiagramPoint rightAnodyneExtensions_simplicialJoinInr_point
    isRightCofinal_of_rightAnodyne)

private def sectionsComparison {X Y B D T : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (c : T ⟶ B) :
    sectionSpace p c ⟶ sectionSpace q (c ≫ F) :=
  (sectionSpaceHomEquiv q (c ≫ F) _).symm
    ⟨(sectionSpaceHomEquiv p c _ (𝟙 _)).val ≫ m, by
      rw [Category.assoc, hm, ← Category.assoc, (sectionSpaceHomEquiv p c _ (𝟙 _)).property,
        Category.assoc]⟩

private theorem sectionsComparison_family {X Y B D T K : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (c : T ⟶ B) (f : K ⟶ sectionSpace p c) :
    (sectionSpaceHomEquiv q (c ≫ F) K (f ≫ sectionsComparison m hm c)).val =
      (sectionSpaceHomEquiv p c K f).val ≫ m := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionsComparison, Equiv.apply_symm_apply,
    ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]

private abbrev sectionRebase {X B T : SSet.{w}} (p : X ⟶ B) {a b : T ⟶ B} (h : a = b) :
    sectionSpace p a ⟶ sectionSpace p b :=
  eqToHom (congrArg (fun c : T ⟶ B ↦ sectionSpace p c) h)

private theorem sectionRebase_family {X B T K : SSet.{w}} (p : X ⟶ B) {a b : T ⟶ B}
    (h : a = b) (f : K ⟶ sectionSpace p a) :
    (sectionSpaceHomEquiv p b K (f ≫ sectionRebase p h)).val =
      (sectionSpaceHomEquiv p a K f).val := by
  subst b
  simp

private theorem sectionsComparison_naturality {X Y B D T S : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (c : T ⟶ B) (i : S ⟶ T) :
    sectionSpaceRestriction i p c ≫ sectionsComparison m hm (i ≫ c) ≫
      sectionRebase q (Category.assoc i c F) =
        sectionsComparison m hm c ≫ sectionSpaceRestriction i q (c ≫ F) := by
  apply (sectionSpaceHomEquiv q (i ≫ c ≫ F) _).injective
  apply Subtype.ext
  have h :=
    sectionRebase_family q (Category.assoc i c F) (sectionSpaceRestriction i p c ≫ sectionsComparison m hm (i ≫ c))
  rw [Category.assoc, sectionsComparison_family] at h
  refine h.trans ?_
  rw [sectionSpaceHomEquiv_comp_restriction]
  have hleft := sectionSpaceHomEquiv_comp_restriction p c i (𝟙 (sectionSpace p c))
  have hright := sectionsComparison_family m hm c (𝟙 (sectionSpace p c))
  simp only [Category.id_comp] at hleft hright
  rw [hleft, hright, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsComparison_over {X Y B D T : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (c : T ⟶ B) :
    sectionsComparison m hm c ≫ sectionSpaceBaseChange q (c ≫ F) (𝟙 T) _ (Category.id_comp _) =
      sectionSpaceBaseChange p c (𝟙 T) _ (Category.id_comp _) ≫
        sectionSpacePostcompose (pullback.snd p c) (pullback.snd q (c ≫ F)) (comparison m hm c)
          (comparison_snd m hm c) (𝟙 T) := by
  apply (sectionSpaceHomEquiv (pullback.snd q (c ≫ F)) (𝟙 T) _).injective
  apply Subtype.ext
  rw [sectionSpaceBaseChange_val, sectionSpaceHomEquiv_comp_postcompose]
  apply pullback.hom_ext
  · simp only [Category.assoc, comparison_fst, pullback.lift_fst]
    have hleft := sectionsComparison_family m hm c (𝟙 (sectionSpace p c))
    have hright := sectionSpaceBaseChange_val p c (𝟙 T) c (Category.id_comp c) (𝟙 (sectionSpace p c))
    simp only [Category.id_comp] at hleft hright
    rw [hleft]
    rw [hright, pullback.lift_fst_assoc]
  · simp only [Category.assoc, comparison_snd, pullback.lift_snd]
    exact (sectionSpaceHomEquiv (pullback.snd p c) (𝟙 T) _
      (sectionSpaceBaseChange p c (𝟙 T) c (Category.id_comp c))).property.symm

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsComparison_point {X Y B D : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D}
    {F : B ⟶ D} (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (c : Δ[0] ⟶ B) :
    sectionsComparison m hm c ≫ (pointSectionSpaceIso q (c ≫ F)).hom =
      (pointSectionSpaceIso p c).hom ≫ comparison m hm c := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointSectionSpaceIso_hom_fst, Category.assoc, comparison_fst,
      ← Category.assoc (pointSectionSpaceIso p c).hom, pointSectionSpaceIso_hom_fst, Category.assoc]
    have family (Z : SSet.{w}) (K : SSet.{w}) (g : K ⟶ (ihom (Δ[0] : SSet.{w})).obj Z) :
        g ≫ pointCotensorNatIso.hom.app Z = pointTensorNatIso.inv.app K ≫ uncurry g := by
      have h := pointTensorNatIso.inv.naturality g
      change g ≫ pointTensorNatIso.inv.app _ = pointTensorNatIso.inv.app _ ≫ Δ[0] ◁ g at h
      calc
        _ = (g ≫ pointTensorNatIso.inv.app _) ≫ (ihom.ev Δ[0]).app Z :=
          (congrArg (g ≫ ·) (pointCotensorNatIso_hom_app Z)).trans (Category.assoc _ _ _).symm
        _ = _ := (congrArg (· ≫ (ihom.ev Δ[0]).app Z) h).trans (Category.assoc _ _ _)
    rw [← Category.assoc, family, ← Category.assoc (pullback.fst _ _), family, Category.assoc]
    change _ ≫ (sectionSpaceHomEquiv q (c ≫ F) _ (sectionsComparison m hm c)).val =
      _ ≫ (sectionSpaceHomEquiv p c _ (𝟙 _)).val ≫ m
    rw [← Category.id_comp (sectionsComparison m hm c), sectionsComparison_family]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem geometric_sectionsComparison_of_rightFibrations
    {X Y B D T : SSet.{w}} {p : X ⟶ B} {q : Y ⟶ D} {F : B ⟶ D}
    (m : X ⟶ Y) (hm : m ≫ q = p ≫ F) (hp : rightFibrations p) (hq : rightFibrations q)
    (c : T ⟶ B) (h : ∀ v : Δ[0] ⟶ T, W (comparison m hm (v ≫ c))) :
    W (sectionsComparison m hm c) := by
  let f := coneComparison m hm c
  have hp' : rightFibrations (Over.mk (pullback.snd p c)).hom :=
    rightFibrations.pullback_snd _ _ hp
  have hq' : rightFibrations (Over.mk (pullback.snd q (c ≫ F))).hom :=
    rightFibrations.pullback_snd _ _ hq
  have hf : RightFibrationPointwiseEquivalence f := by
    intro v
    let : (Δ[0] : SSet.{w}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
    let : (pullback (Over.mk (pullback.snd p c)).hom v).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hp' v
    let : (pullback (Over.mk (pullback.snd q (c ≫ F))).hom v).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hq' v
    exact (geometric_iff_homotopyInverse _).1
      ((geometric_vertexFiberMap_coneComparison_iff m hm c v).2 (h v))
  rw [← W.cancel_right_of_respectsIso _ (sectionSpaceBaseChange q (c ≫ F) (𝟙 T) _ (Category.id_comp _)),
    sectionsComparison_over, W.cancel_left_of_respectsIso]
  have hs : RightFibrationSectionEquivalence f :=
    ((rightFibrationPointwiseEquivalence_tfae f hp' hq').out 1 3).1 hf
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse (hs (Over.mk (𝟙 T))).2.2

private theorem comparison_from_colimit_apex {B D I : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    (F : B ⟶ D) (y : B _⦋0⦌) (c : simplicialRightCone I ⟶ B)
    (hc : IsColimitDiagram c) (hc' : IsColimitDiagram (c ≫ F))
    (h : ∀ i : I _⦋0⦌, W (rightMappingSpaceMap F
      ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i) y)) :
    W (rightMappingSpaceMap F (colimitConeApex c) y) := by
  let j := simplicialRightConeDiagram.app I
  let m := overChange F y
  let hm := overChange_projection F y
  have hb : W (sectionsComparison m hm (j ≫ c)) := by
    apply geometric_sectionsComparison_of_rightFibrations m hm (overFibration y) (overFibration _) (j ≫ c)
    intro v
    obtain ⟨i, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    exact (geometric_overComparison_iff F _ y).2 (h i)
  have ht : W (sectionsComparison m hm c) := by
    apply W.of_postcomp _ (sectionSpaceRestriction j _ (c ≫ F))
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((isColimitDiagram_iff_representableSectionRestriction (c ≫ F)).1 hc' _))
    rw [← sectionsComparison_naturality]
    exact W.comp_mem _ _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((isColimitDiagram_iff_representableSectionRestriction c).1 hc y))
      (W.comp_mem _ _ hb (W.of_isIso _))
  let a := simplicialRightConePoint.app I
  have hA {E Z : SSet.{w}} (p : E ⟶ Z) (hp : rightFibrations p) (b : simplicialRightCone I ⟶ Z) :
      W (sectionSpaceRestriction a p b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (LeanFormalizations.Quasicategories.IsRightCofinal.hasSimplicialHomotopyInverse_restriction
        (isRightCofinal_of_rightAnodyne (rightAnodyneExtensions_simplicialJoinInr_point I)) hp b)
  have ha : W (sectionsComparison m hm (a ≫ c)) := by
    apply (W.cancel_right_of_respectsIso _ (sectionRebase _ (Category.assoc a c F))).1
    apply W.of_precomp _ _ (hA _ (overFibration y) c)
    rw [sectionsComparison_naturality]
    exact W.comp_mem _ _ ht (hA _ (overFibration _) (c ≫ F))
  have hf : W (comparison m hm (a ≫ c)) := by
    rw [← W.cancel_left_of_respectsIso (pointSectionSpaceIso _ _).hom,
      ← sectionsComparison_point, W.cancel_right_of_respectsIso]
    exact ha
  have hx : a ≫ c = SSet.const (colimitConeApex c) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  rw [hx] at hf
  exact (geometric_overComparison_iff F _ y).1 hf

/-- Compactness tested by the original point undercategory. The test is the
geometric criterion for the colimit of its classified diagram of spaces
from HTT Proposition 3.3.4.5. -/
@[expose] def IsKappaCompactVertex {D : SSet.{w}} (κ : Cardinal.{v}) (x : D _⦋0⦌) : Prop :=
  ∀ {I : SSet.{w}} [FunctorToTypes.Small.{u} I], IsKappaFiltered I κ →
    ∀ c : simplicialRightCone I ⟶ D, IsColimitDiagram c →
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ D)) c)
          (simplicialRightConeDiagram.app I))

private theorem geometric_restriction_iff {X B S T : SSet.{w}} (p : X ⟶ B) (c : T ⟶ B) (i : S ⟶ T) :
    W (restriction p c i) ↔ W (pullback.fst (pullback.snd p c) i) := by
  rw [← (restriction_square p c i).isoPullback_hom_fst, W.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private def opPointUnderProjectionIso {B : SSet.{w}} (x : B _⦋0⦌) :
    Over.mk (SSet.opFunctor.map (underProjection x)) ≅
      Over.mk (leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm x) : Δ[0] ⟶ B.op)) := by
  refine Over.isoMk
    (SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared (SSet.const x)) ≪≫
      oppositePointUndercategoryIso x) ?_
  change _ ≫ leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm x)) = _
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, oppositePointUndercategoryIso_projection,
    ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def liftPointUnderProjectionIso {B : SSet.{w}} (x : B _⦋0⦌) :
    Over.mk ((SSet.uliftFunctor.{z, w}).map (underProjection x)) ≅
      Over.mk (underProjection (B := (SSet.uliftFunctor.{z, w}).obj B) (ULift.up x)) := by
  let L := SSet.uliftFunctor.{z, w}
  let O := SSet.opFunctor.{max w z}
  let y := SSet.opObjEquiv.symm x
  let e := (Over.post L).mapIso (opPointUnderProjectionIso x)
  let f : Over.mk (L.map (leftJoinExtensionsProjection (SSet.const y : Δ[0] ⟶ B.op))) ≅
      Over.mk (leftJoinExtensionsProjection (SSet.const (ULift.up y) : Δ[0] ⟶ L.obj B.op)) :=
    Over.isoMk (uliftPointOvercategoryIso.{w, z} y) (uliftPointOvercategoryIso_projection.{w, z} y)
  let g := opPointUnderProjectionIso (B := L.obj B) (ULift.up x)
  let : O.Full := SSet.opEquivalence.fullyFaithfulFunctor.full
  let : O.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  exact (Functor.FullyFaithful.ofFullyFaithful (Over.post (X := L.obj B) O)).preimageIso
    (e ≪≫ f ≪≫ g.symm)

set_option backward.isDefEq.respectTransparency false in
private def liftConePullbackIso {I D E : SSet.{w}} (p : E ⟶ D)
    (c : simplicialRightCone I ⟶ D) :
    Over.mk (uliftRightConeProjection.{w, z} (pullback.snd p c)) ≅
      (Over.pullback ((uliftJoinStdIso.{w, z} I ⦋0⦌).inv ≫ (SSet.uliftFunctor.{z, w}).map c)).obj
        (Over.mk ((SSet.uliftFunctor.{z, w}).map p)) := by
  let L := SSet.uliftFunctor.{z, w}
  let e := uliftJoinStdIso.{w, z} I ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor
    infer_instance
  have sq := ((IsPullback.of_hasPullback p c).map L).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm (Category.id_comp _).symm
    (show L.map c ≫ 𝟙 _ = e.hom ≫ (e.inv ≫ L.map c) by simp)
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

private theorem geometric_baseInclusion_iff_of_overIso {I T : SSet.{w}}
    (i : I ⟶ T) {P Q : Over T} (e : P ≅ Q) :
    W (pullback.fst P.hom i) ↔ W (pullback.fst Q.hom i) := by
  let g := (Over.pullback i).mapIso e
  have sq : g.hom.left ≫ pullback.fst Q.hom i = pullback.fst P.hom i ≫ e.hom.left :=
    pullback.lift_fst _ _ _
  exact geometric_of_square sq (W.of_isIso _) (W.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restriction_liftCone_iff {B I : SSet.{w}}
    (x : B _⦋0⦌) (c : simplicialRightCone I ⟶ B) :
    let L := SSet.uliftFunctor.{z, w}
    let c' := (uliftJoinStdIso.{w, z} I ⦋0⦌).inv ≫ L.map c
    W (restriction (underProjection (B := L.obj B) (ULift.up x)) c'
      (simplicialRightConeDiagram.app (L.obj I))) ↔
      W (restriction (underProjection x) c (simplicialRightConeDiagram.app I)) := by
  let L := SSet.uliftFunctor.{z, w}
  let c' := (uliftJoinStdIso.{w, z} I ⦋0⦌).inv ≫ L.map c
  let p := underProjection x
  let p' := underProjection (B := L.obj B) (ULift.up x)
  let i := simplicialRightConeDiagram.app (L.obj I)
  let e : Over.mk (uliftRightConeProjection.{w, z} (pullback.snd p c)) ≅
      Over.mk (pullback.snd p' c') :=
    liftConePullbackIso p c ≪≫ (Over.pullback c').mapIso (liftPointUnderProjectionIso x)
  change W (restriction p' c' i) ↔ W (restriction p c (simplicialRightConeDiagram.app I))
  rw [geometric_restriction_iff, geometric_restriction_iff]
  exact (geometric_baseInclusion_iff_of_overIso i e).symm.trans
    (geometric_uliftRightConeBaseInclusion_iff (pullback.snd p c))

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restriction_of_shapeIso {B E I J : SSet.{w}}
    (p : E ⟶ B) (c : simplicialRightCone J ⟶ B) (e : I ≅ J) :
    W (restriction p (simplicialRightConeFunctor.map e.hom ≫ c) (simplicialRightConeDiagram.app I)) ↔
      W (restriction p c (simplicialRightConeDiagram.app J)) := by
  let i := simplicialRightConeDiagram.app I
  let j := simplicialRightConeDiagram.app J
  let a := simplicialRightConeFunctor.map e.hom
  have h : i ≫ a = e.hom ≫ j := (simplicialRightConeDiagram.naturality e.hom).symm
  have hh : i ≫ (a ≫ c) = e.hom ≫ (j ≫ c) := by rw [← Category.assoc, h, Category.assoc]
  let m := pullbackChange p hh ≫ restriction p (j ≫ c) e.hom
  let n := restriction p c a
  have hm : IsIso (restriction p (j ≫ c) e.hom) :=
    (restriction_square _ _ _).isIso_fst_of_isIso
  have hn : IsIso n := (restriction_square _ _ _).isIso_fst_of_isIso
  have sq : m ≫ restriction p c j = restriction p (a ≫ c) i ≫ n := by
    apply pullback.hom_ext
    · simp [m, n]
    · simp only [m, n, Category.assoc, restriction_snd_assoc, pullbackChange_snd_assoc,
        restriction_snd, h]
  exact geometric_of_square sq (W.of_isIso m) (W.of_isIso n)

set_option backward.isDefEq.respectTransparency false in
/-- The geometric compactness test is preservation of the original cones
by the actual space-valued corepresentable. The ambient simplicial universe
is independent of the small indexing universe. -/
theorem isKappaCompactVertex_iff_corepresentable {D : SSet.{w}} [D.Quasicategory]
    (κ : Cardinal.{v}) (x : D _⦋0⦌) :
    IsKappaCompactVertex.{u, v, w} κ x ↔
      ∀ {I : SSet.{w}} [FunctorToTypes.Small.{u} I], IsKappaFiltered I κ →
        ∀ c : simplicialRightCone I ⟶ D, IsColimitDiagram c →
          IsColimitDiagram ((uliftJoinStdIso.{w, w + 1} I ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{w + 1, w}).map c ≫
              smallLeftFibrationDiagram (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ D))) := by
  let p := underProjection x
  let r := smallLeftFibrationDiagram p
  have hp := underFibration x
  have htest {I : SSet.{w}} (c : simplicialRightCone I ⟶ D) :
      W (pullback.fst (pullback.snd p c) (simplicialRightConeDiagram.app I)) ↔
        IsColimitDiagram ((uliftJoinStdIso.{w, w + 1} I ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{w + 1, w}).map c ≫ r) := by
    let L := SSet.uliftFunctor.{w + 1, w}
    let t := (uliftJoinStdIso.{w, w + 1} I ⦋0⦌).inv ≫ L.map c
    let V := Over.mk pointedSpacesProjection.{w}
    have hpc : leftFibrations (pullback.snd p c) := leftFibrations.pullback_snd _ _ hp
    have hpL : leftFibrations (L.map p) := by
      apply (leftFibrations_iff_op_rightFibrations _).2
      change rightFibrations (L.map (SSet.opFunctor.map p))
      exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)
    have hl : LeftFibrationCovariantZigzag
        (Over.mk (uliftRightConeProjection.{w, w + 1} (pullback.snd p c)))
        (Over.mk (pullback.snd pointedSpacesProjection (t ≫ r))) :=
      Relation.EqvGen.trans _ _ _
        (LeftFibrationCovariantZigzag.of_iso (liftConePullbackIso p c) (leftFibrations.pullback_snd _ _ hpL))
        (Relation.EqvGen.trans _ _ _ (zigzag_pullback t (smallLeftFibration_classification p hp))
          (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp t r).app V).symm
            (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection)))
    rw [← Category.assoc]
    exact (classifiedLeftFibrationColimitConditions_native_tfae.{w, w} (t ≫ r) _ hpc hl).out 3 1
  constructor
  · intro h I hI hf c hc
    exact (htest c).1 (h hf c hc)
  · intro h I hI hf c hc
    exact (htest c).2 (h hf c hc)

/-- A compact vertex stays compact after lifting, if each colimit cone
on a small shape in the lifted category descends along a shape isomorphism.
The comparison uses the original point undercategory and the original apex. -/
theorem IsKappaCompactVertex.ulift_of_colimitCone_descent {B : SSet.{w}}
    {κ : Cardinal.{v}} {x : B _⦋0⦌} (hx : IsKappaCompactVertex.{u, v, w} κ x)
    (hdesc : ∀ {I : SSet.{max w z}} [FunctorToTypes.Small.{u} I],
      ∀ c : simplicialRightCone I ⟶ (SSet.uliftFunctor.{z, w}).obj B, IsColimitDiagram c →
        ∃ (J : SSet.{w}) (c₀ : simplicialRightCone J ⟶ B)
          (e : (SSet.uliftFunctor.{z, w}).obj J ≅ I),
          IsColimitDiagram c₀ ∧
            simplicialRightConeFunctor.map e.hom ≫ c =
              (uliftJoinStdIso.{w, z} J ⦋0⦌).inv ≫ (SSet.uliftFunctor.{z, w}).map c₀) :
    IsKappaCompactVertex.{u, v, max w z} κ
      (D := (SSet.uliftFunctor.{z, w}).obj B) (ULift.up x) := by
  intro I hsmall hI c hc
  obtain ⟨J, c₀, e, hc₀, he⟩ := hdesc c hc
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective (f := fun t : J.obj d ↦ e.hom.app d (ULift.up t))
      ((e.app d).toEquiv.injective.comp ULift.up_injective)
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
        ((isKappaFiltered_iff_shared _ _).1 ((isKappaFiltered_iff_of_iso e κ).2 hI)))
  apply (geometric_restriction_iff _ _ _).1
  apply (geometric_restriction_of_shapeIso _ c e).1
  rw [he]
  exact (geometric_restriction_liftCone_iff x c₀).2
    ((geometric_restriction_iff _ _ _).2 (hx hJ c₀ hc₀))

/-- Each literal Yoneda vertex of Ind is compact on the original small shapes. -/
theorem printedIndYoneda_compactVertex {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    IsKappaCompactVertex.{u, v, u + 1} κ (printedIndYonedaVertex hκ x) := by
  apply (isKappaCompactVertex_iff_corepresentable κ (printedIndYonedaVertex hκ x)).2
  intro I hsmall hI c hc
  exact printedIndYoneda_isKappaCompact hκ x hI c hc

/-- Testing compactness at the original vertices is equivalent to
corestricting the original map to the full subcategory of compact vertices. -/
theorem isKappaCompactVertex_on_image_iff {A D : SSet.{w}} (F : A ⟶ D) (κ : Cardinal.{v}) :
    (∀ x : A _⦋0⦌, IsKappaCompactVertex.{u, v, w} κ (F.app (op ⦋0⦌) x)) ↔
      ∃ G : A ⟶ (fullSubcategory D (fun x ↦
        IsKappaCompactVertex.{u, v, w} κ (HomotopyCategory.objEquiv x)) : SSet.{w}),
        G ≫ (fullSubcategory D (fun x ↦
          IsKappaCompactVertex.{u, v, w} κ (HomotopyCategory.objEquiv x))).ι = F := by
  let P : ObjectProperty D.HomotopyCategory :=
    fun x ↦ IsKappaCompactVertex.{u, v, w} κ (HomotopyCategory.objEquiv x)
  constructor
  · intro h
    have hr : Subcomplex.range F ≤ fullSubcategory D P :=
      range_le_fullSubcategory_of_vertices P F h
    exact ⟨Subcomplex.lift F hr, Subcomplex.lift_ι _ _⟩
  · rintro ⟨G, hG⟩ x
    rw [← hG]
    exact (mem_fullSubcategory_obj_zero P _).1 (G.app (op ⦋0⦌) x).property

/-- A presentation of a vertex by the given map. The original indexing bound,
base diagram, colimit cone and apex are retained. -/
@[expose] def HasSmallKappaFilteredPresentation {A B : SSet.{w}} (j : A ⟶ B)
    (κ : Cardinal.{v}) (x : B _⦋0⦌) : Prop :=
  ∃ (I : SSet.{w}) (_ : FunctorToTypes.Small.{u} I) (_ : IsKappaFiltered I κ)
    (d : I ⟶ A) (c : simplicialRightCone I ⟶ B),
    simplicialRightConeDiagram.app I ≫ c = d ≫ j ∧
      IsColimitDiagram c ∧ colimitConeApex c = x

/-- A small filtered Yoneda presentation on the literal Ind-category. -/
@[expose] def HasIndYonedaPresentation {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) : Prop :=
  HasSmallKappaFilteredPresentation.{u, v, u + 1} (printedIndYoneda C hκ) κ x

private theorem fullyFaithful_iff_geometric {B D : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    (F : B ⟶ D) :
    SimplicialMap.IsFullyFaithful F ↔ ∀ x y : B _⦋0⦌, W (rightMappingSpaceMap F x y) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
  refine forall₂_congr fun x y ↦ ?_
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact (geometric_iff_homotopyInverse _).symm

private theorem rightMappingSpaceMap_comp_book {A B D : SSet.{w}} (j : A ⟶ B) (F : B ⟶ D)
    (x y : A _⦋0⦌) :
    rightMappingSpaceMap (j ≫ F) x y =
      rightMappingSpaceMap j x y ≫
        rightMappingSpaceMap F (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have h₁ := rightMappingSpaceMap_homEquiv (j ≫ F) x y (𝟙 (rightMappingSpace x y))
  have h₂ := rightMappingSpaceMap_homEquiv F (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
    (rightMappingSpaceMap j x y)
  have h₃ := rightMappingSpaceMap_homEquiv j x y (𝟙 (rightMappingSpace x y))
  simp only [Category.id_comp] at h₁ h₃
  exact h₁.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) h₃).symm.trans h₂.symm))

/-- Given the compact generating image and its small filtered presentations,
full faithfulness of the given functor follows in both variables of its actual
mapping-space map. The ambient simplicial universe can be larger than the
small indexing universe. -/
theorem isFullyFaithful_of_smallKappaFilteredPresentations
    {A B D : SSet.{w}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (j : A ⟶ B) (F : B ⟶ D) (κ : Cardinal.{v})
    (hj : SimplicialMap.IsFullyFaithful j)
    (hsource : ∀ a : A _⦋0⦌, IsKappaCompactVertex.{u, v, w} κ (j.app (op ⦋0⦌) a))
    (hF : PreservesSmallKappaFilteredColimits.{w, v, u} F κ)
    (hPres : ∀ x : B _⦋0⦌, HasSmallKappaFilteredPresentation.{u, v, w} j κ x)
    (hff : SimplicialMap.IsFullyFaithful (j ≫ F))
    (hcompact : ∀ a : A _⦋0⦌, IsKappaCompactVertex.{u, v, w} κ ((j ≫ F).app (op ⦋0⦌) a)) :
    SimplicialMap.IsFullyFaithful F := by
  have hj' := (fullyFaithful_iff_geometric j).1 hj
  have hf := (fullyFaithful_iff_geometric (j ≫ F)).1 hff
  have first (a : A _⦋0⦌) (y : B _⦋0⦌) :
      W (rightMappingSpaceMap F (j.app (op ⦋0⦌) a) y) := by
    obtain ⟨I, hsmall, hI, d, c, hd, hc, rfl⟩ := hPres y
    have hcF := hF hI c hc
    apply comparison_on_colimit_apex F _ c
    · exact (geometric_restriction_iff _ _ _).2 (hsource a hI c hc)
    · exact (geometric_restriction_iff _ _ _).2 (hcompact a hI _ hcF)
    · intro i
      rw [hd]
      have h := hf a (d.app (op ⦋0⦌) i)
      exact W.of_precomp _ _ (hj' a (d.app (op ⦋0⦌) i))
        (rightMappingSpaceMap_comp_book j F a (d.app (op ⦋0⦌) i) ▸ h)
  apply (fullyFaithful_iff_geometric F).2
  intro x y
  obtain ⟨I, hsmall, hI, d, c, hd, hc, rfl⟩ := hPres x
  apply comparison_from_colimit_apex F y c hc (hF hI c hc)
  intro i
  rw [hd]
  exact first (d.app (op ⦋0⦌) i) y

/-- The full-faithfulness criterion for the literal Ind-category. -/
theorem printedInd_isFullyFaithful_of_yoneda {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {D : SSet.{u + 1}} [D.Quasicategory]
    (F : (indObjects C κ : SSet.{u + 1}) ⟶ D)
    (hF : PreservesSmallKappaFilteredColimits.{u + 1, v, u} F κ)
    (hPres : ∀ x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌, HasIndYonedaPresentation hκ x)
    (hff : SimplicialMap.IsFullyFaithful (printedIndYoneda C hκ ≫ F))
    (hcompact : ∀ x : C _⦋0⦌, IsKappaCompactVertex.{u, v, u + 1}
      κ (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x))) :
    SimplicialMap.IsFullyFaithful F := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  exact isFullyFaithful_of_smallKappaFilteredPresentations (printedIndYoneda C hκ) F κ
    (printedIndYoneda_isFullyFaithful C hκ) (fun a ↦ printedIndYoneda_compactVertex hκ a.down)
    hF hPres hff (fun a ↦ hcompact a.down)

private theorem IsKappaCompactVertex.of_pointHomotopy {B : SSet.{w}} [B.Quasicategory]
    {κ : Cardinal.{v}} {x y : B _⦋0⦌}
    (h : AreHomotopic (SSet.const x : Δ[0] ⟶ B) (SSet.const y))
    (hx : IsKappaCompactVertex.{u, v, w} κ x) :
    IsKappaCompactVertex.{u, v, w} κ y := by
  let := coherentIso_kanComplex.{w}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁
    (SSet.const x : Δ[0] ⟶ B) (SSet.const y)).1 h
  let A := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from (coherentIso : SSet.{w})) (𝟙 _)
  let b := A ≫ H
  have he (t : (coherentIso : SSet.{w}) _⦋0⦌) :
      (SSet.const t : Δ[0] ⟶ coherentIso) ≫ A =
        CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{w})) (SSet.const t) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [A]
  have hpoint (t : (coherentIso : SSet.{w}) _⦋0⦌) :
      IsRightAnodyne (SSet.const t : Δ[0] ⟶ coherentIso) := by
    exact isRightAnodyne_coherentIso_vertex t
  have hxy (t : (coherentIso : SSet.{w}) _⦋0⦌) (z : B _⦋0⦌)
      (hz : (SSet.const t : Δ[0] ⟶ coherentIso) ≫ b = SSet.const z) :
      ∀ {I : SSet.{w}} (c : simplicialRightCone I ⟶ B),
        W (pullback.fst (pullback.snd (simplicialUndercategoryProjection b) c) (simplicialRightConeDiagram.app I)) ↔
          W (pullback.fst (pullback.snd (underProjection z) c) (simplicialRightConeDiagram.app I)) := by
    intro I c
    let r := simplicialUndercategoryChange b (SSet.const t) (𝟙 B) (by rw [Category.comp_id, hz])
    have hr' (d : Δ[0] ⟶ B) (hd : SSet.const t ≫ b = d) :
        trivialKanFibrations (simplicialUndercategoryChange b (SSet.const t) (𝟙 B)
          (by rw [Category.comp_id, hd])) := by
      subst d
      exact trivialKanFibrations_simplicialUndercategoryRestrict (SSet.const t) (hpoint t) b
    have hr : trivialKanFibrations r := hr' _ hz
    have hw : r ≫ underProjection z = simplicialUndercategoryProjection b := by
      rw [simplicialUndercategoryChange_projection, Category.comp_id]
    let f : Over.mk (simplicialUndercategoryProjection b) ⟶ Over.mk (underProjection z) :=
      Over.homMk r hw
    have hzig : LeftFibrationCovariantZigzag (Over.mk (simplicialUndercategoryProjection b))
        (Over.mk (underProjection z)) :=
      Relation.EqvGen.rel _ _ ⟨(isLeftFibration_iff_leftFibrations _).1
        (isLeftFibration_simplicialUndercategoryProjection b), underFibration z, f,
        covariantHEquivalences_of_rlp_monomorphisms f (by rwa [SSet.rlp_monomorphisms])⟩
    exact (zigzag_pullback c hzig).geometric_restriction_iff (simplicialRightConeDiagram.app I)
  intro I hsmall hI c hc
  have hxb : (SSet.const coherentIso.x₀ : Δ[0] ⟶ coherentIso) ≫ b = SSet.const x := by
    rw [← Category.assoc, he, h₀]
  have hyb : (SSet.const coherentIso.x₁ : Δ[0] ⟶ coherentIso) ≫ b = SSet.const y := by
    rw [← Category.assoc, he, h₁]
  exact (hxy coherentIso.x₁ y hyb c).1 ((hxy coherentIso.x₀ x hxb c).2 (hx hI c hc))

private theorem compact_test_iff_of_fullyFaithful {B D I : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    (F : B ⟶ D) (hF : SimplicialMap.IsFullyFaithful F) (x : B _⦋0⦌) (c : simplicialRightCone I ⟶ B) :
    W (restriction (underProjection x) c (simplicialRightConeDiagram.app I)) ↔
      W (restriction (underProjection (F.app (op ⦋0⦌) x)) (c ≫ F) (simplicialRightConeDiagram.app I)) := by
  let i := simplicialRightConeDiagram.app I
  let m := underChange F x
  let hm := underChange_projection F x
  have hb {T : SSet.{w}} (d : T ⟶ B) : W (comparison m hm d) := by
    apply geometric_comparison_of_leftFibrations m hm (underFibration x) (underFibration _) d
    intro v
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    exact (geometric_underComparison_iff F x _).2 ((fullyFaithful_iff_geometric F).1 hF x _)
  exact geometric_of_square ((Category.assoc _ _ _).trans (comparison_naturality m hm c i).symm)
    (W.comp_mem _ _ (hb (i ≫ c)) (W.of_isIso _)) (hb c)

private theorem IsKappaCompactVertex.of_equivalence {B D : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} {x : B _⦋0⦌} {F : B ⟶ D} (he : SimplicialMap.IsCategoricalEquivalence F)
    (hx : IsKappaCompactVertex.{u, v, w} κ x) :
    IsKappaCompactVertex.{u, v, w} κ (F.app (op ⦋0⦌) x) := by
  obtain ⟨G, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 he.categoricalEquivalences
  have hg : SimplicialMap.IsCategoricalEquivalence G :=
    .of_categoricalEquivalences _ ((SSet.categoricalEquivalences_iff_exists_inverse G).2 ⟨F, h₂, h₁⟩)
  let y := F.app (op ⦋0⦌) x
  have hp := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁).symm.comp_left
    (SSet.const x : Δ[0] ⟶ B)
  rw [Category.comp_id, ← Category.assoc, SSet.const_comp, SSet.const_comp] at hp
  have hy : IsKappaCompactVertex.{u, v, w} κ (G.app (op ⦋0⦌) y) := hx.of_pointHomotopy hp
  intro I hsmall hI c hc
  have hi := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hg c).2 hc
  exact (geometric_restriction_iff _ _ _).1
    ((compact_test_iff_of_fullyFaithful G ((SimplicialMap.isGeometricEquivalence_iff G).1 hg).1 y c).2
      ((geometric_restriction_iff _ _ _).2 (hy hI (c ≫ G) hi)))

/-- Generation means that every replete class of vertices closed under the
specified small filtered colimits and containing the given image is all of
the target. The closure condition uses each supplied colimit cone. -/
@[expose] def GeneratesUnderSmallKappaFilteredColimits {A D : SSet.{w}} (f : A ⟶ D)
    (κ : Cardinal.{v}) : Prop :=
  ∀ P : D _⦋0⦌ → Prop,
    (∀ {x y : D _⦋0⦌}, Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → P x → P y) →
    (∀ {I : SSet.{w}} [FunctorToTypes.Small.{u} I], IsKappaFiltered I κ →
      ∀ c : simplicialRightCone I ⟶ D, IsColimitDiagram c →
        (∀ i : I _⦋0⦌, P ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i)) →
          P (colimitConeApex c)) →
    (∀ a : A _⦋0⦌, P (f.app (op ⦋0⦌) a)) →
    ∀ y : D _⦋0⦌, P y

private theorem essImage_vertex {B D : SSet.{w}} (F : B ⟶ D) (y : D _⦋0⦌) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk y) ↔
      ∃ x : B _⦋0⦌, Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y) := by
  constructor
  · rintro ⟨z, e⟩
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact ⟨x, e⟩
  · rintro ⟨x, e⟩
    exact ⟨HomotopyCategory.mk x, e⟩

private theorem generates_of_equivalence_of_presentations
    {A B D : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    (j : A ⟶ B) (F : B ⟶ D) (κ : Cardinal.{v})
    (hPres : ∀ x : B _⦋0⦌, HasSmallKappaFilteredPresentation.{u, v, w} j κ x)
    (hF : PreservesSmallKappaFilteredColimits.{w, v, u} F κ)
    (he : SimplicialMap.IsCategoricalEquivalence F) :
    GeneratesUnderSmallKappaFilteredColimits.{u, v, w} (j ≫ F) κ := by
  intro P hreplete hclosed hbase y
  let hEss : (mapHomotopyCategory F).EssSurj :=
    ((SimplicialMap.isGeometricEquivalence_iff F).1 he).2
  obtain ⟨x, e⟩ := (essImage_vertex F y).1 (hEss.mem_essImage (HomotopyCategory.mk y))
  apply hreplete e
  obtain ⟨I, hsmall, hI, d, c, hd, hc, rfl⟩ := hPres x
  apply hclosed hI (c ≫ F) (hF hI c hc)
  intro i
  rw [← Category.assoc, hd, Category.assoc]
  exact hbase (d.app (op ⦋0⦌) i)

private theorem isCategoricalEquivalence_iff_ff_essSurj {B D : SSet.{w}} (F : B ⟶ D) :
    SimplicialMap.IsCategoricalEquivalence F ↔
      SimplicialMap.IsFullyFaithful F ∧ SimplicialMap.IsEssentiallySurjective F :=
  SimplicialMap.isGeometricEquivalence_iff F

private theorem colimit_apex_eq_projection {D I : SSet.{w}} (d : I ⟶ D)
    (x : (simplicialUndercategory d) _⦋0⦌) :
    colimitConeApex (simplicialUndercategoryVertexEquiv d x).val =
      (simplicialUndercategoryProjection d).app (op ⦋0⦌) x := by
  rw [simplicialUndercategoryVertexEquiv_apply_val]
  change SSet.yonedaEquiv (simplicialJoinInr I Δ[0] ≫
    (simplicialUndercategoryHomEquiv d _ (SSet.yonedaEquiv.symm x)).val) = _
  rw [← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem colimitApex_iso_of_baseHomotopy {D I : SSet.{w}} [D.Quasicategory]
    (c c' : simplicialRightCone I ⟶ D) (hc : IsColimitDiagram c) (hc' : IsColimitDiagram c')
    (h : AreHomotopic (simplicialRightConeDiagram.app I ≫ c) (simplicialRightConeDiagram.app I ≫ c')) :
    Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk (colimitConeApex c')) := by
  let := coherentIso_kanComplex.{w}
  let i := simplicialRightConeDiagram.app I
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ (i ≫ c) (i ≫ c')).1 h
  let endpoint (t : (coherentIso : SSet.{w}) _⦋0⦌) :=
    CartesianMonoidalCategory.lift (𝟙 I) (SSet.const t)
  let j₀ := simplicialUndercategoryChange (r := i ≫ c) H (endpoint coherentIso.x₀) (𝟙 D) ((Category.comp_id _).trans h₀)
  let j₁ := simplicialUndercategoryChange (r := i ≫ c') H (endpoint coherentIso.x₁) (𝟙 D) ((Category.comp_id _).trans h₁)
  have hj (t : (coherentIso : SSet.{w}) _⦋0⦌) (d : I ⟶ D) (hd : endpoint t ≫ H = d) :
      trivialKanFibrations (simplicialUndercategoryChange H (endpoint t) (𝟙 D)
        (by rw [Category.comp_id, hd])) := by
    subst d
    exact trivialKanFibrations_simplicialUndercategoryRestrict _ (isRightAnodyne_coherentIso_endpoint I t) H
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (hj _ _ h₀)
  let v := (simplicialUndercategoryVertexEquiv (i ≫ c)).symm ⟨c, rfl⟩
  let z := r.app (op ⦋0⦌) v
  have hz : j₀.app (op ⦋0⦌) z = v :=
    ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) v
  let v' := (simplicialUndercategoryVertexEquiv (i ≫ c')).symm ⟨c', rfl⟩
  have hv : IsInfinityColimit (i ≫ c) v := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc
  have hv' : IsInfinityColimit (i ≫ c') v' := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc'
  have hzcol : IsInfinityColimit H z :=
    (isInitial_iff_of_trivialKanFibrations (hj _ _ h₀) z).2 (hz.symm ▸ hv)
  have hv₁ : IsInfinityColimit (i ≫ c') (j₁.app (op ⦋0⦌) z) :=
    (isInitial_iff_of_trivialKanFibrations (hj _ _ h₁) z).1 hzcol
  have hproj₀ : j₀ ≫ simplicialUndercategoryProjection (i ≫ c) = simplicialUndercategoryProjection H := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have hproj₁ : j₁ ≫ simplicialUndercategoryProjection (i ≫ c') = simplicialUndercategoryProjection H := by
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have hA : (simplicialUndercategoryProjection (i ≫ c)).app (op ⦋0⦌) v =
      (simplicialUndercategoryProjection (i ≫ c')).app (op ⦋0⦌) (j₁.app (op ⦋0⦌) z) := by
    rw [← hz]
    exact ConcreteCategory.congr_hom (congr_app (hproj₀.trans hproj₁.symm) (op ⦋0⦌)) z
  obtain ⟨hI₁⟩ := ((isInfinityColimit_iff_isHInitial _ _).1 hv₁).isInitial_homotopyCategory
  obtain ⟨hI₂⟩ := ((isInfinityColimit_iff_isHInitial _ _).1 hv').isInitial_homotopyCategory
  have hL := colimit_apex_eq_projection (i ≫ c) v
  have hR := colimit_apex_eq_projection (i ≫ c') v'
  rw [Equiv.apply_symm_apply] at hL hR
  rw [hL, hR, hA]
  exact ⟨(mapHomotopyCategory (simplicialUndercategoryProjection (i ≫ c'))).mapIso (hI₁.uniqueUpToIso hI₂)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem essImage_closed_of_fullyFaithful {B D : SSet.{w}} [B.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (F : B ⟶ D) (hff : SimplicialMap.IsFullyFaithful F)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{w, v, u} B κ) (hF : PreservesSmallKappaFilteredColimits.{w, v, u} F κ)
    {I : SSet.{w}} [FunctorToTypes.Small.{u} I] (hI : IsKappaFiltered I κ)
    (c : simplicialRightCone I ⟶ D) (hc : IsColimitDiagram c)
    (hd : ∀ i : I _⦋0⦌, (mapHomotopyCategory F).essImage
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) i))) :
    (mapHomotopyCategory F).essImage (HomotopyCategory.mk (colimitConeApex c)) := by
  let P := (mapHomotopyCategory F).essImage
  let E := fullSubcategory D P
  let d := simplicialRightConeDiagram.app I ≫ c
  let d' := Subcomplex.lift d (range_le_fullSubcategory_of_vertices P d hd)
  let G := Subcomplex.lift F (range_le_fullSubcategory_of_vertices P F
    (fun x ↦ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩))
  have hg : G ≫ E.ι = F := Subcomplex.lift_ι _ _
  have hffG : SimplicialMap.IsFullyFaithful G := by
    apply (fullyFaithful_iff_geometric G).2
    intro x y
    have hh := (fullyFaithful_iff_geometric _).1 hff x y
    rw [← hg, rightMappingSpaceMap_comp_book] at hh
    exact W.of_postcomp _ _ ((fullyFaithful_iff_geometric E.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _) hh
  have hEssG : (mapHomotopyCategory G).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨x, ⟨e⟩⟩ := (essImage_vertex F y.val).1 ((mem_fullSubcategory_obj_zero P _).1 y.property)
    let J := mapHomotopyCategory E.ι
    obtain ⟨hj⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    let := hj.full
    let := hj.faithful
    exact ⟨HomotopyCategory.mk x, ⟨J.preimageIso e⟩⟩⟩
  have heG := (isCategoricalEquivalence_iff_ff_essSurj G).2 ⟨hffG, hEssG⟩
  obtain ⟨J, _, hJ⟩ := (SSet.categoricalEquivalences_iff_exists_inverse G).1 heG.categoricalEquivalences
  have hdF := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hJ).comp_left d').comp_right E.ι
  have hd' : d' ≫ E.ι = d := Subcomplex.lift_ι _ _
  rw [Category.comp_id, hd', ← Category.assoc, Category.assoc (d' ≫ J), hg] at hdF
  obtain ⟨c', hbase, hc'⟩ := hB hI (d' ≫ J)
  have h : AreHomotopic (simplicialRightConeDiagram.app I ≫ (c' ≫ F)) d := by
    rw [← Category.assoc, hbase]
    exact hdF
  obtain ⟨e⟩ := colimitApex_iso_of_baseHomotopy (c' ≫ F) c (hF hI c' hc') hc h
  have hApex : colimitConeApex (c' ≫ F) = F.app (op ⦋0⦌) (colimitConeApex c') := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c' ≫ F) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact (essImage_vertex F _).2 ⟨colimitConeApex c', ⟨hApex ▸ e⟩⟩

/-- The literal Ind-category admits the original small filtered colimits. -/
theorem admitsSmallKappaFilteredColimits_ind {C : SSet.{u}} [C.Quasicategory] (κ : Cardinal.{v}) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ := by
  intro I hsmall hI d
  obtain ⟨a, ha, _⟩ := exists_ambientColimit_lift hI d
  let c := simplicialUndercategoryVertexEquiv d a
  exact ⟨c.val, c.property, (isInfinityColimit_iff_isColimitDiagram d a).1 ha⟩

/-- The two criteria of HTT 5.3.5.11 for the given functor and a
fully faithful map with compact image and small filtered presentations in
its codomain. The indexing and ambient universes are independent. -/
theorem equivalenceCriterion_of_smallKappaFilteredPresentations
    {A B D : SSet.{w}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (j : A ⟶ B) (F : B ⟶ D) (κ : Cardinal.{v})
    (hj : SimplicialMap.IsFullyFaithful j)
    (hsource : ∀ a : A _⦋0⦌, IsKappaCompactVertex.{u, v, w} κ (j.app (op ⦋0⦌) a))
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{w, v, u} B κ)
    (hF : PreservesSmallKappaFilteredColimits.{w, v, u} F κ)
    (hPres : ∀ x : B _⦋0⦌, HasSmallKappaFilteredPresentation.{u, v, w} j κ x) :
    let f := j ≫ F
    let compact := ∀ a : A _⦋0⦌, IsKappaCompactVertex.{u, v, w} κ (f.app (op ⦋0⦌) a)
    (SimplicialMap.IsFullyFaithful f → compact → SimplicialMap.IsFullyFaithful F) ∧
      (SimplicialMap.IsCategoricalEquivalence F ↔
        SimplicialMap.IsFullyFaithful f ∧ compact ∧
          GeneratesUnderSmallKappaFilteredColimits.{u, v, w} f κ) := by
  have hforward := isFullyFaithful_of_smallKappaFilteredPresentations j F κ hj hsource hF hPres
  refine ⟨hforward, ?_⟩
  constructor
  · intro he
    have hff := (isCategoricalEquivalence_iff_ff_essSurj F).1 he |>.1
    have hj' := (fullyFaithful_iff_geometric j).1 hj
    refine ⟨(fullyFaithful_iff_geometric (j ≫ F)).2 ?_, ?_, generates_of_equivalence_of_presentations j F κ hPres hF he⟩
    · intro x y
      exact (rightMappingSpaceMap_comp_book j F x y).symm ▸
        W.comp_mem _ _ (hj' x y) ((fullyFaithful_iff_geometric F).1 hff _ _)
    · intro x
      exact IsKappaCompactVertex.of_equivalence he (hsource x)
  · rintro ⟨hff, hcompact, hgen⟩
    have hfull := hforward hff hcompact
    apply (isCategoricalEquivalence_iff_ff_essSurj F).2
    refine ⟨hfull, ⟨fun y ↦ ?_⟩⟩
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    refine hgen (fun z ↦ (mapHomotopyCategory F).essImage (HomotopyCategory.mk z)) ?_ ?_ ?_ v
    · rintro x y ⟨e⟩ ⟨b, ⟨g⟩⟩
      exact ⟨b, ⟨g ≪≫ e⟩⟩
    · intro I hsmall hI c hc hbase
      exact essImage_closed_of_fullyFaithful F hfull hB hF hI c hc hbase
    · intro a
      exact (essImage_vertex F _).2 ⟨j.app (op ⦋0⦌) a, ⟨Iso.refl _⟩⟩

/-- The two assertions of HTT Proposition 5.3.5.11 in the original
Ind universe, with the literal Yoneda presentations supplied. -/
theorem printedInd_equivalenceCriterion_of_presentations {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {D : SSet.{u + 1}} [D.Quasicategory]
    (F : (indObjects C κ : SSet.{u + 1}) ⟶ D)
    (_hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (hF : PreservesSmallKappaFilteredColimits.{u + 1, v, u} F κ)
    (hPres : ∀ x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌, HasIndYonedaPresentation hκ x) :
    let f := printedIndYoneda C hκ ≫ F
    let compact := ∀ x : C _⦋0⦌, IsKappaCompactVertex.{u, v, u + 1}
      κ (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x))
    (SimplicialMap.IsFullyFaithful f → compact → SimplicialMap.IsFullyFaithful F) ∧
      (SimplicialMap.IsCategoricalEquivalence F ↔
        SimplicialMap.IsFullyFaithful f ∧ compact ∧
          GeneratesUnderSmallKappaFilteredColimits.{u, v, u + 1} f κ) := by
  let j := printedIndYoneda C hκ
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  have h := equivalenceCriterion_of_smallKappaFilteredPresentations j F κ
    (printedIndYoneda_isFullyFaithful C hκ) (fun a ↦ printedIndYoneda_compactVertex hκ a.down)
    (admitsSmallKappaFilteredColimits_ind κ) hF hPres
  have hc : (∀ x : C _⦋0⦌, IsKappaCompactVertex.{u, v, u + 1}
      κ (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x))) ↔
      ∀ a : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌,
        IsKappaCompactVertex.{u, v, u + 1} κ ((j ≫ F).app (op ⦋0⦌) a) :=
    ⟨fun h a ↦ h a.down, fun h x ↦ h (ULift.up x)⟩
  change (_ → (∀ x : C _⦋0⦌, _) → _) ∧ (_ ↔ _ ∧ (∀ x : C _⦋0⦌, _) ∧ _)
  rw [hc]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Lift a supplied presheaf presentation to the literal Ind-category,
retaining the entire cone and its apex. -/
theorem exists_indYonedaPresentation_lift {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    {I : SSet.{u + 1}} (d : I ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (c : simplicialRightCone I ⟶ printedPresheaves C)
    (hd : simplicialRightConeDiagram.app I ≫ c = d ≫ printedYonedaEmbedding C)
    (hc : IsColimitDiagram c) (hx : colimitConeApex c = x.val) :
    ∃ t : simplicialRightCone I ⟶ (indObjects C κ : SSet.{u + 1}),
      t ≫ (indObjects C κ).ι = c ∧
        simplicialRightConeDiagram.app I ≫ t = d ≫ printedIndYoneda C hκ ∧
        IsColimitDiagram t ∧ colimitConeApex t = x := by
  let inc := (indObjects C κ).ι
  let p := d ≫ printedIndYoneda C hκ
  have hbase : simplicialRightConeDiagram.app I ≫ c = p ≫ inc := by
    rw [hd, Category.assoc, printedIndYoneda_ι]
  let a := (simplicialUndercategoryVertexEquiv (p ≫ inc)).symm ⟨c, hbase⟩
  have ha : (simplicialUndercategoryVertexEquiv (p ≫ inc) a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hca : IsInfinityColimit (p ≫ inc) a := (isInfinityColimit_iff_isColimitDiagram _ _).2 (ha ▸ hc)
  have hapex : (simplicialUndercategoryProjection (p ≫ inc)).app (op ⦋0⦌) a = x.val := by
    rw [← colimit_apex_eq_projection, ha]
    exact hx
  have hm : indProperty C κ (HomotopyCategory.mk
      ((simplicialUndercategoryProjection (p ≫ inc)).app (op ⦋0⦌) a)) := by
    change IsIndObject C κ _
    rw [hapex]
    exact (mem_indObjects_obj_zero C κ _).1 x.property
  obtain ⟨b, hb, hcb⟩ := exists_isInfinityColimit_of_fullSubcategory (indProperty C κ) p a hca hm
  let t := (simplicialUndercategoryVertexEquiv p b).val
  have ht : t ≫ inc = c := by
    rw [← simplicialUndercategoryVertexEquiv_postcomp, hb, ha]
  refine ⟨t, ht, (simplicialUndercategoryVertexEquiv p b).property,
    (isInfinityColimit_iff_isColimitDiagram _ _).1 hcb, Subtype.ext ?_⟩
  change inc.app (op ⦋0⦌) (colimitConeApex t) = x.val
  rw [← hx, ← ht]
  exact (SSet.yonedaEquiv_comp _ _).symm

/-- A filtered original density index supplies its own presentation in Ind. -/
theorem hasIndYonedaPresentation_of_filteredDensity {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (h : IsKappaFiltered (printedYonedaDensityIndex C x.val) κ) :
    HasIndYonedaPresentation hκ x := by
  let d := PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const x.val : Δ[0] ⟶ printedPresheaves C)
  obtain ⟨t, _, hbase, ht, hx⟩ := exists_indYonedaPresentation_lift hκ x d
    (printedYonedaDensityCone C x.val) (printedYonedaDensityCone_diagram C x.val)
    (isColimitDiagram_printedYonedaDensityCone C x.val) (by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ printedYonedaDensityCone C x.val) = x.val
      rw [printedYonedaDensityCone_apex, SSet.yonedaEquiv_const])
  exact ⟨_, printedYonedaDensityIndex_degreewiseSmall C x.val, h, d, t, hbase, ht, hx⟩

/-- The literal density cone of an Ind vertex gives its small filtered
Yoneda presentation in the Ind-category (HTT Corollary 5.3.5.4). -/
theorem hasIndYonedaPresentation {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    HasIndYonedaPresentation hκ x :=
  hasIndYonedaPresentation_of_filteredDensity hκ x
    ((mem_indObjects_obj_zero C κ x.val).1 x.property).isKappaFiltered_printedYonedaDensityIndex

/-- HTT Proposition 5.3.5.11. The restriction of the given functor along the
original Ind-Yoneda map detects full faithfulness and equivalences. The
compactness condition expresses factorization through the compact vertices
by `isKappaCompactVertex_on_image_iff`. -/
theorem printedInd_equivalenceCriterion {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {D : SSet.{u + 1}} [D.Quasicategory]
    (F : (indObjects C κ : SSet.{u + 1}) ⟶ D)
    (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (hF : PreservesSmallKappaFilteredColimits.{u + 1, v, u} F κ) :
    let f := printedIndYoneda C hκ ≫ F
    let compact := ∀ x : C _⦋0⦌, IsKappaCompactVertex.{u, v, u + 1}
      κ (F.app (op ⦋0⦌) (printedIndYonedaVertex hκ x))
    (SimplicialMap.IsFullyFaithful f → compact → SimplicialMap.IsFullyFaithful F) ∧
      (SimplicialMap.IsCategoricalEquivalence F ↔
        SimplicialMap.IsFullyFaithful f ∧ compact ∧
          GeneratesUnderSmallKappaFilteredColimits.{u, v, u + 1} f κ) :=
  printedInd_equivalenceCriterion_of_presentations hκ F hD hF (hasIndYonedaPresentation hκ)

end

end HigherToposTheory
