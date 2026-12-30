module

public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter5.FactorizationLocalization
import all LeanFormalizations.Quasicategories.RightFibrationTransportClass
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-! Restriction into the original representable right fibration along the fold of a constant
colimit cone gives the constant-map diagonal. -/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding simplicialJoin simplicialJoinInl simplicialJoinInr
  simplicialJoinBifunctor
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory
namespace TruncationReflection

noncomputable section

private abbrev point (K : SSet.{u}) := stdSimplex.isTerminalObj₀.from K
private abbrev KHo := toKanHomotopyCategory.{u}

private def restrictTo {A B E C : SSet.{u}} (p : E ⟶ C) (a : A ⟶ C) (b : B ⟶ C)
    (i : A ⟶ B) (h : i ≫ b = a) : sectionSpace p b ⟶ sectionSpace p a :=
  sectionSpaceRestriction i p b ≫ eqToHom (congrArg (sectionSpace p) h)

private theorem restrictTo_value {A B E C T : SSet.{u}} (p : E ⟶ C) (a : A ⟶ C)
    (b : B ⟶ C) (i : A ⟶ B) (h : i ≫ b = a) (f : T ⟶ sectionSpace p b) :
    ((sectionSpaceHomEquiv p a T) (f ≫ restrictTo p a b i h)).val =
      (i ▷ T) ≫ ((sectionSpaceHomEquiv p b T) f).val := by
  subst a
  simpa only [restrictTo, eqToHom_refl, Category.comp_id] using
    sectionSpaceHomEquiv_comp_restriction p b i f

private theorem restrictTo_comp {A B D E C : SSet.{u}} (p : E ⟶ C) (a : A ⟶ C)
    (b : B ⟶ C) (d : D ⟶ C) (i : A ⟶ B) (j : B ⟶ D)
    (hi : i ≫ b = a) (hj : j ≫ d = b) :
    restrictTo p b d j hj ≫ restrictTo p a b i hi =
      restrictTo p a d (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  apply sectionSpace_hom_ext
  calc
    _ = ((sectionSpaceHomEquiv p a _) ((𝟙 _ ≫ restrictTo p b d j hj) ≫
        restrictTo p a b i hi)).val := by rw [Category.id_comp]
    _ = ((i ≫ j) ▷ _) ≫ ((sectionSpaceHomEquiv p d _) (𝟙 _)).val := by
      rw [restrictTo_value, restrictTo_value, ← Category.assoc, ← comp_whiskerRight]
    _ = _ := by
      symm
      rw [← Category.id_comp (restrictTo p a d (i ≫ j) _), restrictTo_value]

private theorem isIso_restrictTo_point {B E C : SSet.{u}} (p : E ⟶ C) (hp : rightFibrations p)
    (b : B ⟶ C) (i : (Δ[0] : SSet.{u}) ⟶ B) (hi : rightAnodyneExtensions i)
    (a : (Δ[0] : SSet.{u}) ⟶ C) (h : i ≫ b = a) :
    IsIso (KHo.map (restrictTo p a b i h)) := by
  subst a
  have h' := rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne p hp b i hi
  let : (sectionSpace p b).KanComplex := sectionSpace_kanComplex_of_rightFibration p hp b
  let : (pullback p (i ≫ b)).KanComplex := (KanHomotopyCategory.rightVertexFiber p hp (i ≫ b)).isKan
  have hIso : IsIso (KHo.map (pointSectionEvaluation p b i)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h')
  rw [pointSectionEvaluation, Functor.map_comp] at hIso
  simpa only [restrictTo, eqToHom_refl, Category.comp_id] using
    (isIso_comp_right_iff _ (KHo.map (pointSectionSpaceIso p (i ≫ b)).hom)).1 hIso

private def constantSectionFamily {E C K T : SSet.{u}} (p : E ⟶ C)
    (x : C _⦋0⦌) (f : T ⟶ sectionSpace p (SSet.const x : K ⟶ C)) :
    K ⊗ T ⟶ pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  pullback.lift (sectionSpaceHomEquiv p _ T f).val (point _) (by
    rw [(sectionSpaceHomEquiv p _ T f).property, SSet.comp_const, SSet.comp_const])

private theorem constantSectionFamily_param {E C K T U : SSet.{u}} (p : E ⟶ C)
    (x : C _⦋0⦌) (f : T ⟶ sectionSpace p (SSet.const x : K ⟶ C)) (g : U ⟶ T) :
    constantSectionFamily p x (g ≫ f) = (K ◁ g) ≫ constantSectionFamily p x f := by
  apply pullback.hom_ext
  · simp only [constantSectionFamily, pullback.lift_fst, Category.assoc]
    exact sectionSpaceHomEquiv_comp_parameter p (SSet.const x) f g
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def constantSectionsIso {E C : SSet.{u}} (K : SSet.{u}) (p : E ⟶ C) (x : C _⦋0⦌) :
    sectionSpace p (SSet.const x : K ⟶ C) ≅
      (ihom K).obj (pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let A := sectionSpace p (SSet.const x : K ⟶ C)
  let M := pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let F : A ⟶ (ihom K).obj M := curry (constantSectionFamily p x (𝟙 A))
  let U := uncurry (𝟙 ((ihom K).obj M))
  let G : (ihom K).obj M ⟶ A :=
    (sectionSpaceHomEquiv p (SSet.const x) _).symm
      ⟨U ≫ pullback.fst _ _, by
        rw [Category.assoc, pullback.condition]
        simp only [SSet.comp_const]⟩
  have hG : ((sectionSpaceHomEquiv p (SSet.const x) _) G).val = U ≫ pullback.fst _ _ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hF {T : SSet.{u}} (f : T ⟶ A) : uncurry (f ≫ F) = constantSectionFamily p x f := by
    rw [uncurry_natural_left, show uncurry F = constantSectionFamily p x (𝟙 A) from uncurry_curry _,
      ← constantSectionFamily_param, Category.comp_id]
  refine ⟨F, G, ?_, ?_⟩
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_comp_parameter p (SSet.const x) G F, hG, ← Category.assoc,
      ← uncurry_natural_left, Category.comp_id, show uncurry F = constantSectionFamily p x (𝟙 A)
        from uncurry_curry _]
    exact pullback.lift_fst _ _ _
  · apply uncurry_injective
    rw [hF]
    apply pullback.hom_ext
    · rw [constantSectionFamily, pullback.lift_fst, hG]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem constantSectionsIso_hom_uncurry {E C K T : SSet.{u}} (p : E ⟶ C)
    (x : C _⦋0⦌) (f : T ⟶ sectionSpace p (SSet.const x : K ⟶ C)) :
    uncurry (f ≫ (constantSectionsIso K p x).hom) = constantSectionFamily p x f := by
  change uncurry (f ≫ curry (constantSectionFamily p x (𝟙 _))) = _
  rw [uncurry_natural_left, uncurry_curry, ← constantSectionFamily_param, Category.comp_id]

private theorem restrictTo_constant_point {E C K : SSet.{u}} (p : E ⟶ C) (x : C _⦋0⦌) :
    restrictTo p (SSet.const x : K ⟶ C) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
      (point K) (SSet.comp_const _ _) ≫ (constantSectionsIso K p x).hom =
      (pointSectionSpaceIso p (SSet.const x)).hom ≫
        curry (snd K (pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))) := by
  apply uncurry_injective
  rw [constantSectionsIso_hom_uncurry, uncurry_natural_left, uncurry_curry,
    whiskerLeft_snd]
  apply pullback.hom_ext
  · rw [constantSectionFamily, pullback.lift_fst, ← Category.id_comp (restrictTo ..),
      restrictTo_value, Category.assoc, pointSectionSpaceIso_hom_fst, pointCotensorNatIso_hom_app]
    change (point K ▷ _) ≫ uncurry (𝟙 _ ≫ pullback.fst _ _) = _
    rw [Category.id_comp]
    let P := pullback.fst ((ihom (Δ[0] : SSet.{u})).map p)
      (functionSpaceDiagramPoint (SSet.const x))
    have he : (point K ▷ _) ≫ ((Δ[0] : SSet.{u}) ◁ P) =
        (snd K _ ≫ P) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [Category.assoc, whiskerLeft_snd]
    change (point K ▷ _) ≫ uncurry P = snd K _ ≫ P ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ _
    rw [show uncurry P = ((Δ[0] : SSet.{u}) ◁ P) ≫ (ihom.ev Δ[0]).app E from rfl,
      ← Category.assoc, he]
    simp only [Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An actual fold, encoded as a witness that a colimit cocone on the constant
diagram maps to the constant cocone. The two faces and their common base
are restrictions of one supplied simplicial map. -/
structure ConstantColimitFold (K C : SSet.{u}) (x : C _⦋0⦌) where
  diagram : simplicialRightCone (simplicialRightCone K) ⟶ C
  isColimit : IsColimitDiagram (simplicialRightConeDiagram.app (simplicialRightCone K) ≫ diagram)
  constantFace :
    simplicialJoinBifunctor.map (simplicialRightConeDiagram.app K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      diagram = SSet.const x

namespace ConstantColimitFold

variable {K C : SSet.{u}} {x : C _⦋0⦌}

/-- The literal edge between the two cocone points. -/
def edge (F : ConstantColimitFold K C x) : (Δ[1] : SSet.{u}) ⟶ C :=
  (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (simplicialRightConePoint.app K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ F.diagram

private theorem face_zero (K : SSet.{u}) :
    stdSimplex.δ (0 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialRightConePoint.app K ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
    simplicialRightConePoint.app (simplicialRightCone K) := by
  have h : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [HigherToposTheory.simplicialJoinStdIso_inr, CosimplicialObject.δ]
    congr 1
    ext a : 3
    fin_cases a
    rfl
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialJoinInr_naturality (simplicialRightConePoint.app K) (𝟙 _)).trans (Category.id_comp _)

private theorem face_one (K : SSet.{u}) :
    stdSimplex.δ (1 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialRightConePoint.app K ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
    simplicialRightConePoint.app K ≫ simplicialRightConeDiagram.app (simplicialRightCone K) := by
  have h : HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    rw [HigherToposTheory.simplicialJoinStdIso_inl, CosimplicialObject.δ]
    congr 1
    ext a : 3
    fin_cases a
    rfl
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
  exact simplicialJoinInl_naturality (simplicialRightConePoint.app K) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The source of the fold is the original colimit apex. -/
theorem edge_source (F : ConstantColimitFold K C x) :
    stdSimplex.δ (1 : Fin 2) ≫ F.edge =
      simplicialRightConePoint.app K ≫ simplicialRightConeDiagram.app (simplicialRightCone K) ≫
        F.diagram := by
  unfold edge
  rw [reassoc_of% (face_one K)]

set_option backward.isDefEq.respectTransparency false in
/-- The fold targets the literal vertex of the original constant diagram. -/
theorem edge_target (F : ConstantColimitFold K C x) :
    stdSimplex.δ (0 : Fin 2) ≫ F.edge = SSet.const x := by
  unfold edge
  rw [reassoc_of% (face_zero K)]
  have h := congrArg (simplicialRightConePoint.app K ≫ ·) F.constantFace
  rw [← Category.assoc] at h
  change (HigherToposTheory.simplicialJoinInr K (Δ[0] : SSet.{u}) ≫
    simplicialJoinBifunctor.map (simplicialRightConeDiagram.app K ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
    F.diagram = _ at h
  rw [simplicialJoinInr_naturality, Category.id_comp, SSet.comp_const] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_nativePrecomposition_iff_restriction {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (LocalEquivalences.nativePrecomposition z f) ↔
      IsIso (KHo.map (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) f)) := by
  let p := leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let r := sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) p f
  let e := pointSectionSpaceIso p (stdSimplex.δ 1 ≫ f)
  rw [LocalEquivalences.nativePrecomposition, KanHomotopyCategory.reverseEdgeTransport]
  have h₀ := KanHomotopyCategory.isIso_rightEdgeEvaluationClass_terminal p hp f
  change IsIso (inv (KanHomotopyCategory.rightEdgeEvaluationClass p hp f 0) ≫
    KanHomotopyCategory.rightEdgeEvaluationClass p hp f 1) ↔ _
  rw [isIso_comp_left_iff]
  change IsIso (KanHomotopyCategory.classOf
    (X := KanHomotopyCategory.rightEdgeSectionObj p hp f)
    (Y := KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ 1 ≫ f)) (r ≫ e.hom)) ↔
    IsIso (KHo.map r)
  let : (sectionSpace p f).KanComplex := (KanHomotopyCategory.rightEdgeSectionObj p hp f).isKan
  let : (pullback p (stdSimplex.δ 1 ≫ f)).KanComplex :=
    (KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ 1 ≫ f)).isKan
  let : (sectionSpace p (stdSimplex.δ 1 ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hp _
  rw [KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse,
    ← isIso_toKanHomotopyCategory_map_iff_of_kan, Functor.map_comp, isIso_comp_right_iff]

private theorem restrictTo_id {A E C : SSet.{u}} (p : E ⟶ C) (a : A ⟶ C) :
    restrictTo p a a (𝟙 A) (Category.id_comp _) = 𝟙 _ := by
  apply sectionSpace_hom_ext
  rw [← Category.id_comp (restrictTo ..), restrictTo_value, id_whiskerRight, Category.id_comp]

private theorem restrictTo_congr {A B E C : SSet.{u}} (p : E ⟶ C) (a : A ⟶ C) (b : B ⟶ C)
    {i j : A ⟶ B} (h : i = j) (hi : i ≫ b = a) (hj : j ≫ b = a) :
    restrictTo p a b i hi = restrictTo p a b j hj := by
  subst j
  rfl

private theorem isIso_restrictTo_const_cone {K E C : SSet.{u}} (p : E ⟶ C) (hp : rightFibrations p)
    (x : C _⦋0⦌) :
    IsIso (KHo.map (restrictTo p (SSet.const x : K ⟶ C)
      (SSet.const x : simplicialRightCone K ⟶ C) (simplicialRightConeDiagram.app K)
      (SSet.comp_const _ _))) ↔
      IsIso (KHo.map (curry (snd K (pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))))) := by
  let tip := simplicialRightConePoint.app K
  let b := simplicialRightConeDiagram.app K
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let c : simplicialRightCone K ⟶ C := SSet.const x
  let d : K ⟶ C := SSet.const x
  let R := restrictTo p a c tip (SSet.comp_const _ _)
  let S := restrictTo p c a (point (simplicialRightCone K)) (SSet.comp_const _ _)
  let T := restrictTo p d a (point K) (SSet.comp_const _ _)
  let B := restrictTo p d c b (SSet.comp_const _ _)
  have hR := isIso_restrictTo_point p hp c tip
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint K))
    a (SSet.comp_const _ _)
  have hs : S ≫ R = 𝟙 _ := by
    dsimp only [S, R]
    rw [restrictTo_comp, restrictTo_congr p a a (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))
      _ (Category.id_comp _), restrictTo_id]
  have hS : IsIso (KHo.map S) := by
    apply (@isIso_comp_right_iff _ _ _ _ _ (KHo.map S) (KHo.map R) hR).1
    rw [← Functor.map_comp, hs]
    exact KHo.map_isIso _
  have ht : S ≫ B = T := by
    dsimp only [S, B, T]
    rw [restrictTo_comp]
    exact restrictTo_congr p d a (stdSimplex.isTerminalObj₀.hom_ext _ _) _ _
  change IsIso (KHo.map B) ↔ _
  rw [← @isIso_comp_left_iff _ _ _ _ _ (KHo.map S) (KHo.map B) hS, ← Functor.map_comp, ht]
  let e := (constantSectionsIso K p x).hom
  have he : T ≫ e = (pointSectionSpaceIso p a).hom ≫
      curry (snd K (pullback p a)) := restrictTo_constant_point p x
  rw [← isIso_comp_right_iff (KHo.map T) (KHo.map e), ← Functor.map_comp,
    he, Functor.map_comp, isIso_comp_left_iff]

private theorem isIso_map_representableSectionRestriction_iff_shared {A B C : SSet.{u}}
    [C.Quasicategory] (z : C _⦋0⦌) (q : B ⟶ C) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i
      (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) q) ↔
    IsIso (KHo.map (sectionSpaceRestriction i
      (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) q)) := by
  let z₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z
  let P := Over.mk (simplicialOvercategoryProjection z₀)
  let Q := Over.mk (leftJoinExtensionsProjection z₀)
  let hP := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection z₀)
  let hQ := rightFibrations_leftJoinExtensionsProjection z₀
  let e := simplicialOvercategoryIsoShared z₀
  let hf : e.hom ≫ Q.hom = P.hom := simplicialOvercategoryIsoShared_projection z₀
  let f : P ⟶ Q := Over.homMk e.hom hf
  have hPoint : RightFibrationPointwiseEquivalence f := by
    intro v
    change HasSimplicialHomotopyInverse (vertexFiberMap P.hom Q.hom e.hom hf v)
    have hf' : e.inv ≫ P.hom = Q.hom := by rw [← hf, Iso.inv_hom_id_assoc]
    let a := vertexFiberMap P.hom Q.hom e.hom hf v
    let b := vertexFiberMap Q.hom P.hom e.inv hf' v
    have ha : IsIso a := ⟨⟨b, by
      dsimp only [a, b]
      rw [vertexFiberMap_comp]
      apply pullback.hom_ext <;> simp [vertexFiberMap], by
      dsimp only [a, b]
      rw [vertexFiberMap_comp]
      apply pullback.hom_ext <;> simp [vertexFiberMap]⟩⟩
    exact @hasSimplicialHomotopyInverse_of_isIso _ _ a ha
  have hSec := ((rightFibrationPointwiseEquivalence_tfae f hP hQ).out 1 3).1 hPoint
  let : (sectionSpace Q.hom q).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hQ _
  let : (sectionSpace Q.hom (i ≫ q)).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hQ _
  change _ ↔ IsIso (KHo.map (sectionSpaceRestriction i Q.hom q))
  exact (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence f hSec q i).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm

private theorem isIso_restrictTo_colimit_of_overIso [C.Quasicategory] (z : C _⦋0⦌)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q) :
    IsIso (KHo.map (sectionSpaceRestriction (simplicialRightConeDiagram.app K)
      (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) q)) :=
  (isIso_map_representableSectionRestriction_iff_shared z q _).1
    ((isColimitDiagram_iff_representableSectionRestriction q).1 hq z)

set_option backward.isDefEq.respectTransparency false in
/-- For the actual fold, original precomposition on a representable mapping space is
invertible exactly when the diagonal into the cotensor by the diagram shape is invertible. -/
theorem nativePrecomposition_iff_diagonal [C.Quasicategory]
    (F : ConstantColimitFold K C x) (z : C _⦋0⦌) :
    IsIso (LocalEquivalences.nativePrecomposition z F.edge) ↔
      IsIso (toKanHomotopyCategory.map (curry (snd K
        (pullback (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C))
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))))) := by
  let p := leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let j := simplicialRightConeDiagram.app K
  let s := simplicialRightConePoint.app K
  let a := simplicialRightConeDiagram.app (simplicialRightCone K)
  let b := simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let d := (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (s ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let Q := F.diagram
  let q := a ≫ Q
  let c : simplicialRightCone K ⟶ C := SSet.const x
  let e := F.edge
  let X : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let Y := s ≫ q
  let k : K ⟶ C := SSet.const x
  have ha₀ : stdSimplex.δ (0 : Fin 2) ≫ d =
      simplicialRightConePoint.app (simplicialRightCone K) := by
    exact (Category.assoc _ _ _).trans (face_zero K)
  have ha₁ : stdSimplex.δ (1 : Fin 2) ≫ d = s ≫ a := by
    exact (Category.assoc _ _ _).trans (face_one K)
  have hb₀ : s ≫ b = stdSimplex.δ (0 : Fin 2) ≫ d := by
    rw [ha₀]
    exact (simplicialJoinInr_naturality j (𝟙 _)).trans (Category.id_comp _)
  have hab : j ≫ a = j ≫ b := (simplicialJoinInl_naturality j (𝟙 _)).symm
  have hd : d ≫ Q = e := Category.assoc _ _ _
  have hb : b ≫ Q = c := F.constantFace
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ e = X := F.edge_target
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ e = Y := by
    rw [← hd, ← Category.assoc, ha₁, Category.assoc]
  have hqbase : j ≫ q = k := by
    rw [← Category.assoc, hab, Category.assoc, hb]
    exact SSet.comp_const _ _
  have htip : (stdSimplex.δ (0 : Fin 2) ≫ d) ≫ Q = X := by
    rw [Category.assoc, hd, h₀]
  have hQT := isIso_restrictTo_point p hp Q (stdSimplex.δ (0 : Fin 2) ≫ d)
    (ha₀.symm ▸ (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_simplicialRightConePoint (simplicialRightCone K))) X htip
  have heT := isIso_restrictTo_point p hp e (stdSimplex.δ (0 : Fin 2))
    rightAnodyneExtensions_terminalEndpoint X h₀
  have hcT := isIso_restrictTo_point p hp c s
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint K))
    X (SSet.comp_const _ _)
  have hqT := isIso_restrictTo_point p hp q s
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_simplicialRightConePoint K)) Y rfl
  let qe := restrictTo p e Q d hd
  let qc := restrictTo p c Q b hb
  let qq := restrictTo p q Q a rfl
  let ey := restrictTo p Y e (stdSimplex.δ (1 : Fin 2)) h₁
  let qy := restrictTo p Y q s rfl
  let qk := restrictTo p k q j hqbase
  let ck := restrictTo p k c j (SSet.comp_const _ _)
  have hqe : IsIso (KHo.map qe) := by
    apply (@isIso_comp_right_iff _ _ _ _ _ _ _ heT).1
    rw [← Functor.map_comp]
    simpa only [qe, restrictTo_comp] using hQT
  have hqc : IsIso (KHo.map qc) := by
    apply (@isIso_comp_right_iff _ _ _ _ _ _ _ hcT).1
    rw [← Functor.map_comp]
    simpa only [qc, restrictTo_comp, hb₀] using hQT
  have hqk : IsIso (KHo.map qk) := by
    have H := isIso_restrictTo_colimit_of_overIso z q F.isColimit
    unfold qk restrictTo
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' H inferInstance
  have hY : qe ≫ ey = qq ≫ qy := by
    dsimp only [qe, ey, qq, qy]
    rw [restrictTo_comp, restrictTo_comp]
    exact restrictTo_congr _ _ _ ha₁ _ _
  have hK : qq ≫ qk = qc ≫ ck := by
    dsimp only [qq, qk, qc, ck]
    rw [restrictTo_comp, restrictTo_comp]
    exact restrictTo_congr _ _ _ hab _ _
  have h₁' : IsIso (KHo.map ey) ↔ IsIso (KHo.map qq) := by
    rw [← @isIso_comp_left_iff _ _ _ _ _ _ _ hqe, ← Functor.map_comp, hY,
      Functor.map_comp]
    exact @isIso_comp_right_iff _ _ _ _ _ _ _ hqT
  have h₂' : IsIso (KHo.map qq) ↔ IsIso (KHo.map ck) := by
    rw [← @isIso_comp_right_iff _ _ _ _ _ _ _ hqk, ← Functor.map_comp, hK,
      Functor.map_comp]
    exact @isIso_comp_left_iff _ _ _ _ _ _ _ hqc
  rw [isIso_nativePrecomposition_iff_restriction]
  refine (Iff.trans ?_ (h₁'.trans (h₂'.trans (isIso_restrictTo_const_cone p hp x))))
  unfold ey restrictTo
  rw [Functor.map_comp, isIso_comp_right_iff]

end ConstantColimitFold

/-- The Book's localization-morphism test on an original arrow, using exactly the native
precomposition tested by locality of a class of arrows. -/
theorem isLocalizationMorphism_iff_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalizationMorphism P f ↔
      P (HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ∧
        ∀ z : C _⦋0⦌, P (HomotopyCategory.mk z) → IsIso (LocalEquivalences.nativePrecomposition z f) := by
  rw [isLocalizationMorphism_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  rw [← map_edgePrecomp_eq_eHomWhiskerRight]
  exact (isIso_map_edgePrecomp_iff_representableSectionRestriction f z).trans
    ((ConstantColimitFold.isIso_map_representableSectionRestriction_iff_shared z f _).trans
      (ConstantColimitFold.isIso_nativePrecomposition_iff_restriction z f).symm)


end

end TruncationReflection
end HigherToposTheory
