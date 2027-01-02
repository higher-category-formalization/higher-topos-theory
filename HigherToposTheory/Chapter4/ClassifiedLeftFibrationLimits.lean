module

public import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Sections of a classified left fibration and the limit space

The canonical pointed test passes to the actual section restriction of a
left fibration compared to the canonical pullback over the cone. Since
the apex inclusion is left anodyne, evaluation identifies the sections
on a limiting cone with its apex fibre in the homotopy category. These
are the section comparisons of HTT Corollaries 3.3.3.3 and 3.3.3.4 with
the classification comparison and the specified cone supplied.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A chain of covariant equivalences preserves the test on actual section
restriction along any map of diagram shapes. -/
theorem LeftFibrationCovariantZigzag.sectionRestriction_iff {S B A : SSet.{u}}
    {P Q : Over S} (h : LeftFibrationCovariantZigzag P Q) (b : B ⟶ S) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i P.hom b) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i Q.hom b) := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    exact sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence f
      (sectionEquivalence_of_covariantHEquivalences f hp hq hf) b i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A chain of covariant equivalences identifies the actual sections in
the homotopy category over every test diagram. -/
theorem LeftFibrationCovariantZigzag.nonempty_sectionIso {S B : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) (b : B ⟶ S) :
    Nonempty (toKanHomotopyCategory.obj (sectionSpace P.hom b) ≅
      toKanHomotopyCategory.obj (sectionSpace Q.hom b)) := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    obtain ⟨_, _, he⟩ := sectionEquivalence_of_covariantHEquivalences f hp hq hf (Over.mk b)
    let g := sectionSpacePostcompose _ _ f.left f.w b
    have : IsIso (toKanHomotopyCategory.map g) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g
        (simplicialGeometricWeakEquivalences_of_homotopyInverse he)
    exact ⟨asIso (toKanHomotopyCategory.map g)⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ih.map Iso.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁ ≪≫ e₂⟩

private theorem sectionRestriction_iff_baseChange {E S B A : SSet.{u}}
    {p : E ⟶ S} (hp : leftFibrations p) (b : B ⟶ S) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (pullback.snd p b) (𝟙 B)) := by
  have hq := leftFibrations.of_isPullback (IsPullback.of_hasPullback p b) hp
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace (pullback.snd p b) (𝟙 B)).KanComplex := kanComplex_sectionSpace_left hq _
  let : (sectionSpace (pullback.snd p b) (i ≫ 𝟙 B)).KanComplex := kanComplex_sectionSpace_left hq _
  let a := sectionSpaceBaseChange p b (𝟙 B) b (Category.id_comp b)
  let c := sectionSpaceBaseChange p b (i ≫ 𝟙 B) (i ≫ b) (by simp)
  have h : sectionSpaceRestriction i p b ≫ c =
      a ≫ sectionSpaceRestriction i (pullback.snd p b) (𝟙 B) :=
    sectionSpaceRestriction_baseChange i p b
  refine ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ a c h, ?_⟩
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ (inv a) (inv c)
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- HTT Corollary 3.3.3.3 for a left fibration over the cone with a
covariant comparison to the canonical pointed pullback. -/
theorem isLimitDiagram_iff_classifiedSectionRestriction {K E : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) (p : E ⟶ simplicialLeftCone K)
    (classified : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) :=
  (isLimitDiagram_iff_pointedSectionRestriction q).trans
    ((sectionRestriction_iff_baseChange leftFibrations_pointedSpacesProjection q _).trans
      (classified.sectionRestriction_iff (𝟙 _) _).symm)

variable {K : SSet.{u}}

/-- Evaluation of cone sections in the actual fibre at the cone vertex. -/
def limitConeApexSectionEvaluation {E : SSet.{u}} (p : E ⟶ simplicialLeftCone K) :
    sectionSpace p (𝟙 (simplicialLeftCone K)) ⟶ pullback p (simplicialLeftConePoint.app K) :=
  pointSectionEvaluation p (𝟙 _) (simplicialLeftConePoint.app K) ≫
    eqToHom (congrArg (fun t ↦ pullback p t) (Category.comp_id (simplicialLeftConePoint.app K)))

/-- Apex evaluation commutes with the map of actual fibres induced by a
map of fibrations over the cone. -/
@[reassoc]
theorem limitConeApexSectionEvaluation_naturality {P Q : Over (simplicialLeftCone K)}
    (f : P ⟶ Q) :
    sectionSpacePostcompose P.hom Q.hom f.left f.w (𝟙 _) ≫ limitConeApexSectionEvaluation Q.hom =
      limitConeApexSectionEvaluation P.hom ≫
        vertexFiberMap P.hom Q.hom f.left f.w (simplicialLeftConePoint.app K) := by
  rw [limitConeApexSectionEvaluation, limitConeApexSectionEvaluation, ← Category.assoc,
    sectionSpacePostcompose_pointSectionEvaluation, Category.assoc, Category.assoc,
    vertexFiberMap_rebase P.hom Q.hom f.left f.w (Category.comp_id (simplicialLeftConePoint.app K))]

/-- For any left fibration over a left cone, evaluation in the actual apex
fibre is a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_limitConeApexSectionEvaluation {E : SSet.{u}}
    {p : E ⟶ simplicialLeftCone K} (hp : leftFibrations p) :
    HasSimplicialHomotopyInverse (limitConeApexSectionEvaluation p) := by
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone K := simplicialLeftConePoint.app K
  have ha : leftAnodyneExtensions a := leftAnodyneExtensions_simplicialJoinInl_point K
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  unfold limitConeApexSectionEvaluation
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp (𝟙 _) a ha)
    (MorphismProperty.rlp_of_isIso _ _)

private def sectionRestrictionIso {E : SSet.{u}} {p : E ⟶ simplicialLeftCone K}
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _))) :
    toKanHomotopyCategory.obj (sectionSpace p (𝟙 (simplicialLeftCone K))) ≅
      toKanHomotopyCategory.obj (sectionSpace p (simplicialLeftConeDiagram.app K ≫ 𝟙 _)) := by
  let f := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f
    (simplicialGeometricWeakEquivalences_of_homotopyInverse h)
  exact asIso (toKanHomotopyCategory.map f)

/-- A homotopy-invertible base restriction identifies sections over the
base with the actual apex fibre in the homotopy category. -/
def limitBaseSectionsApexIso {E : SSet.{u}} {p : E ⟶ simplicialLeftCone K} (hp : leftFibrations p)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _))) :
    toKanHomotopyCategory.obj (sectionSpace p (simplicialLeftConeDiagram.app K ≫ 𝟙 _)) ≅
      toKanHomotopyCategory.obj (pullback p (simplicialLeftConePoint.app K)) := by
  let e := limitConeApexSectionEvaluation p
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences e
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_limitConeApexSectionEvaluation hp))
  exact (sectionRestrictionIso h).symm ≪≫ asIso (toKanHomotopyCategory.map e)

/-- The isomorphism with the actual apex fibre is natural in maps of
left fibrations over the cone for which base restriction is an equivalence. -/
@[reassoc]
theorem limitBaseSectionsApexIso_naturality {P Q : Over (simplicialLeftCone K)}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hP : HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) P.hom (𝟙 _)))
    (hQ : HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) Q.hom (𝟙 _))) :
    (limitBaseSectionsApexIso hp hP).hom ≫
        toKanHomotopyCategory.map (vertexFiberMap P.hom Q.hom f.left f.w (simplicialLeftConePoint.app K)) =
      toKanHomotopyCategory.map (sectionSpacePostcompose P.hom Q.hom f.left f.w
        (simplicialLeftConeDiagram.app K ≫ 𝟙 _)) ≫ (limitBaseSectionsApexIso hq hQ).hom := by
  let i := simplicialLeftConeDiagram.app K
  let F := toKanHomotopyCategory.{u}
  let r := sectionRestrictionIso hP
  let s := sectionRestrictionIso hQ
  let f₁ := sectionSpacePostcompose P.hom Q.hom f.left f.w (𝟙 _)
  let f₂ := sectionSpacePostcompose P.hom Q.hom f.left f.w (i ≫ 𝟙 _)
  have h : sectionSpaceRestriction i P.hom (𝟙 _) ≫ f₂ =
      f₁ ≫ sectionSpaceRestriction i Q.hom (𝟙 _) :=
    sectionSpaceRestriction_postcompose f (𝟙 _) i
  have h' : r.hom ≫ F.map f₂ = F.map f₁ ≫ s.hom := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    simpa only [Functor.map_comp] using congrArg F.map h
  change (r.inv ≫ F.map (limitConeApexSectionEvaluation P.hom)) ≫ F.map _ =
    F.map f₂ ≫ s.inv ≫ F.map (limitConeApexSectionEvaluation Q.hom)
  apply (cancel_epi r.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_comp, ← limitConeApexSectionEvaluation_naturality, F.map_comp,
    ← Category.assoc r.hom (F.map f₂), h', Category.assoc, Iso.hom_inv_id_assoc]

variable {J : SSet.{u + 1}}

/-- The actual vertex at the apex of a cone of spaces, read as its Kan
complex and lifted into the universe of the section spaces. -/
abbrev liftedLimitApex (q : simplicialLeftCone J ⟶ spaces.{u}) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj
    (spaces.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app J ≫ q))).obj

private def canonicalApexFibreIso (q : simplicialLeftCone J ⟶ spaces.{u}) :
    pullback (pullback.snd pointedSpacesProjection q) (simplicialLeftConePoint.app J) ≅
      pointedSpaceFiber (SSet.yonedaEquiv (simplicialLeftConePoint.app J ≫ q)) := by
  let a := simplicialLeftConePoint.app J
  let p := pointedSpacesProjection.{u}
  have h : a ≫ q = SSet.const (SSet.yonedaEquiv (a ≫ q)) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  exact pullbackLeftPullbackSndIso p q a ≪≫ pullbackSymmetry p (a ≫ q) ≪≫
    eqToIso (congrArg (fun t ↦ pullback t p) h)

/-- The sections of a limiting diagram into the canonical pointed
fibration identify with the lifted Kan space at the cone vertex. -/
def canonicalLimitSectionsIso (q : simplicialLeftCone J ⟶ spaces.{u}) (h : IsLimitDiagram q) :
    toKanHomotopyCategory.obj (sectionSpace pointedSpacesProjection (simplicialLeftConeDiagram.app J ≫ q)) ≅
      toKanHomotopyCategory.obj (liftedLimitApex q) := by
  let p := pointedSpacesProjection.{u}
  let i := simplicialLeftConeDiagram.app J
  let r := pullback.snd p q
  let F := toKanHomotopyCategory.{u + 1}
  let y := SSet.yonedaEquiv (simplicialLeftConePoint.app J ≫ q)
  let Y := spaces.vertexEquiv y
  have hp : leftFibrations r :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p q) leftFibrations_pointedSpacesProjection
  have hq : HasSimplicialHomotopyInverse (sectionSpaceRestriction i r (𝟙 _)) :=
    (sectionRestriction_iff_baseChange leftFibrations_pointedSpacesProjection q i).1
      ((isLimitDiagram_iff_pointedSectionRestriction q).1 h)
  let g := liftedSpaceToPointedFiber Y
  have : IsIso (F.map g) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse Y))
  exact F.mapIso (asIso (sectionSpaceBaseChange p q (i ≫ 𝟙 _) (i ≫ q) (by simp))) ≪≫
    limitBaseSectionsApexIso hp hq ≪≫ F.mapIso (canonicalApexFibreIso q) ≪≫
    F.mapIso (eqToIso (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv y))).symm ≪≫
    (asIso (F.map g)).symm

/-- HTT Corollary 3.3.3.4 for a specified limiting cone and a supplied
comparison of the base left fibration to the canonical pointed pullback.
The sections are taken over the actual supplied fibration. -/
theorem nonempty_limitSpaceIso_sections {E : SSet.{u + 1}}
    (q : simplicialLeftCone J ⟶ spaces.{u}) (h : IsLimitDiagram q) (p : E ⟶ J)
    (classified : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection (simplicialLeftConeDiagram.app J ≫ q)))) :
    Nonempty (toKanHomotopyCategory.obj (liftedLimitApex q) ≅
      toKanHomotopyCategory.obj (sectionSpace p (𝟙 J))) := by
  let b := simplicialLeftConeDiagram.app J ≫ q
  let F := toKanHomotopyCategory.{u + 1}
  let e := asIso (sectionSpaceBaseChange pointedSpacesProjection b (𝟙 J) b (Category.id_comp b))
  obtain ⟨e'⟩ := classified.nonempty_sectionIso (𝟙 J)
  exact ⟨(canonicalLimitSectionsIso q h).symm ≪≫ F.mapIso e ≪≫ e'.symm⟩

end

end HigherToposTheory
