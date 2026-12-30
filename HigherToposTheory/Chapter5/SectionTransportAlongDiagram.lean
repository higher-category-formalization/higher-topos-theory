module

public import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.FixedEdgeKanCriterion
public import HigherToposTheory.Chapter4.DiagramSectionTransport
import LeanFormalizations.Quasicategories.LeftFibrationTransportFunctor
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Transport of sections along a diagram homotopy

A lift of a diagram cylinder to a left fibration gives a map to the pulled-back
fibration at the target. The induced map of section spaces represents transport
along the cylinder in the Kan homotopy category. Equivalences on all strict
vertex fibers of the target map give an equivalence on the section spaces.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open HigherToposTheory.PresentableSectionLocalization
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

variable {K B X Y : SSet.{v}} {a b : K ⟶ B}
  (s : X ⟶ K) (q : Y ⟶ B) (h : SSet.Homotopy a b)

/-- A lift of the diagram cylinder, with a prescribed source. -/
structure SectionTransportLift (f : X ⟶ Y) where
  cyl : X ⊗ (Δ[1] : SSet.{v}) ⟶ Y
  source : SSet.ι₀ ≫ cyl = f
  over : cyl ≫ q = (s ▷ Δ[1]) ≫ h.h

variable {s q h}

theorem exists_sectionTransportLift (hq : leftFibrations q)
    (f : X ⟶ Y) (hf : f ≫ q = s ≫ a) :
    Nonempty (SectionTransportLift s q h f) := by
  let i : X ⟶ X ⊗ (Δ[1] : SSet.{v}) := SSet.ι₀
  have hi : leftAnodyneExtensions i := leftAnodyneExtensions_initialCylinderEndpoint X
  have hw : f ≫ q = i ≫ (s ▷ Δ[1]) ≫ h.h := by
    change f ≫ q = SSet.ι₀ ≫ (s ▷ Δ[1]) ≫ h.h
    rw [hf, SSet.ι₀_comp_assoc, h.h₀]
  obtain ⟨⟨g, h₀, hg⟩⟩ := (hi _ hq).sq_hasLift (CommSq.mk hw)
  exact ⟨⟨g, h₀, hg⟩⟩

/-- The endpoint of a lift, over the original indexing set. -/
def SectionTransportLift.target {f : X ⟶ Y} (P : SectionTransportLift s q h f) :
    Over.mk s ⟶ Over.mk (pullback.snd q b) :=
  Over.homMk (pullback.lift (SSet.ι₁ ≫ P.cyl) s (by
    rw [Category.assoc, P.over, SSet.ι₁_comp_assoc, h.h₁])) (pullback.lift_snd _ _ _)

theorem SectionTransportLift.target_left_fst {f : X ⟶ Y} (P : SectionTransportLift s q h f) :
    P.target.left ≫ pullback.fst q b = SSet.ι₁ ≫ P.cyl :=
  pullback.lift_fst _ _ _

private def sectionTransportParameter {T : SSet.{v}} (t : K ⊗ T ⟶ X) :
    (K ⊗ (Δ[1] : SSet.{v})) ⊗ T ⟶ X ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst K Δ[1]) (snd _ _) ≫ t) (fst _ _ ≫ snd K Δ[1])

private theorem sectionTransportParameter_over {T : SSet.{v}} {t : K ⊗ T ⟶ X}
    (ht : t ≫ s = fst K T ≫ 𝟙 K) :
    sectionTransportParameter t ≫ (s ▷ (Δ[1] : SSet.{v})) = fst _ T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [sectionTransportParameter, Category.assoc, whiskerRight_fst, lift_fst_assoc,
      ht, Category.comp_id, lift_fst]
  · simp [sectionTransportParameter]

private theorem sectionTransportParameter_face {T : SSet.{v}} (t : K ⊗ T ⟶ X) (i : Fin 2) :
    (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ▷ T ≫ sectionTransportParameter t =
      t ≫ lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [sectionTransportParameter, Category.assoc, lift_fst, Category.comp_id]
    congr 1
  · simp [sectionTransportParameter, SSet.comp_const]

/-- A chosen lift of the actual diagram cylinder gives the simultaneous transport of
all sections. -/
def SectionTransportLift.sectionCylinder {f : X ⟶ Y} (P : SectionTransportLift s q h f) :
    sectionSpace s (𝟙 K) ⟶ sectionSpace q h.h := by
  let T := sectionSpace s (𝟙 K)
  let t := sectionSpaceHomEquiv s (𝟙 K) T (𝟙 T)
  refine (sectionSpaceHomEquiv q h.h T).symm ⟨sectionTransportParameter t.val ≫ P.cyl, ?_⟩
  rw [Category.assoc, P.over, ← Category.assoc, sectionTransportParameter_over t.property]

/-- Postcomposition on sections, followed by the identification of sections of the pullback. -/
def sectionMapOfLift {a' : K ⟶ B} (m : Over.mk s ⟶ Over.mk (pullback.snd q a')) :
    sectionSpace s (𝟙 K) ⟶ sectionSpace q a' :=
  sectionSpacePostcompose s (pullback.snd q a') m.left m.w (𝟙 K) ≫
    (sectionSpacePullbackIso q a').hom

theorem sectionMapOfLift_apply {a' : K ⟶ B}
    (m : Over.mk s ⟶ Over.mk (pullback.snd q a')) {T : SSet.{v}}
    (f : T ⟶ sectionSpace s (𝟙 K)) :
    (sectionSpaceHomEquiv q a' T (f ≫ sectionMapOfLift m)).val =
      (sectionSpaceHomEquiv s (𝟙 K) T f).val ≫ m.left ≫ pullback.fst q a' := by
  rw [sectionMapOfLift, ← Category.assoc, sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpacePullbackIso]
  rw [Equiv.apply_symm_apply, ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
  simp only [Category.comp_id]
  rw [sectionSpaceHomEquiv_comp_postcompose, Category.assoc]

/-- The prescribed source of a lift, regarded as a map over the indexing set. -/
def SectionTransportLift.sourceMap (f : X ⟶ Y) (hf : f ≫ q = s ≫ a) :
    Over.mk s ⟶ Over.mk (pullback.snd q a) :=
  Over.homMk (pullback.lift f s hf) (pullback.lift_snd _ _ _)

theorem SectionTransportLift.sourceMap_left_fst (f : X ⟶ Y) (hf : f ≫ q = s ≫ a) :
    (SectionTransportLift.sourceMap f hf).left ≫ pullback.fst q a = f :=
  pullback.lift_fst f s hf

private theorem SectionTransportLift.sectionCylinder_family {f : X ⟶ Y}
    (P : SectionTransportLift s q h f) :
    (sectionSpaceHomEquiv q h.h _ P.sectionCylinder).val =
      sectionTransportParameter (sectionSpaceHomEquiv s (𝟙 K) _ (𝟙 _)).val ≫ P.cyl := by
  unfold SectionTransportLift.sectionCylinder
  rw [Equiv.apply_symm_apply]

theorem SectionTransportLift.sectionCylinder_source {f : X ⟶ Y}
    (P : SectionTransportLift s q h f) (hf : f ≫ q = s ≫ a) :
    P.sectionCylinder ≫ sectionSpaceRestrictTo q (SSet.ι₀ : K ⟶ _) h.h₀ =
      sectionMapOfLift (SectionTransportLift.sourceMap f hf) := by
  apply (sectionSpaceHomEquiv q a _).injective
  apply Subtype.ext
  let T := sectionSpace s (𝟙 K)
  let t := (sectionSpaceHomEquiv s (𝟙 K) T (𝟙 T)).val
  have hface : SSet.ι₀ ▷ T ≫ sectionTransportParameter t = t ≫ SSet.ι₀ :=
    sectionTransportParameter_face t 0
  rw [sectionSpaceHomEquiv_restrictTo, P.sectionCylinder_family,
    ← Category.assoc, hface, Category.assoc, P.source,
    ← Category.id_comp (sectionMapOfLift _), sectionMapOfLift_apply]
  exact congrArg _ (pullback.lift_fst f s hf).symm

theorem SectionTransportLift.sectionCylinder_target {f : X ⟶ Y}
    (P : SectionTransportLift s q h f) :
    P.sectionCylinder ≫ sectionSpaceRestrictTo q (SSet.ι₁ : K ⟶ _) h.h₁ =
      sectionMapOfLift P.target := by
  apply (sectionSpaceHomEquiv q b _).injective
  apply Subtype.ext
  let T := sectionSpace s (𝟙 K)
  let t := (sectionSpaceHomEquiv s (𝟙 K) T (𝟙 T)).val
  have hface : SSet.ι₁ ▷ T ≫ sectionTransportParameter t = t ≫ SSet.ι₁ :=
    sectionTransportParameter_face t 1
  rw [sectionSpaceHomEquiv_restrictTo, P.sectionCylinder_family,
    ← Category.assoc, hface, Category.assoc,
    ← Category.id_comp (sectionMapOfLift _), sectionMapOfLift_apply]
  exact congrArg _ (pullback.lift_fst _ _ _).symm

private theorem rlp_sectionSpaceRestrictTo_initial (hq : leftFibrations q) :
    (monomorphisms SSet.{v}).rlp (sectionSpaceRestrictTo q (SSet.ι₀ : K ⟶ _) h.h₀) := by
  rw [sectionSpaceRestrictTo_eq]
  let J := Functor.PullbackObjObj.ofHasPullback internalHom (SSet.ι₀ : K ⟶ _) q
  have hJ := rlp_monomorphisms_internalHomComparison_of_leftAnodyne
    (leftAnodyneExtensions_initialCylinderEndpoint K) hq J
  obtain ⟨f, _, _, hf⟩ := isPullback_sectionSpaceRestriction (SSet.ι₀ : K ⟶ _) q h.h J
  exact ((monomorphisms SSet.{v}).rlp).comp_mem _ _
    (((monomorphisms SSet.{v}).rlp).of_isPullback hf hJ) (rlp_of_isIso _ _)

/-- With the source restriction inverted, transport of all sections is represented by
postcomposition with the genuine map of left fibrations at the target. -/
theorem SectionTransportLift.sectionTransport_eq {f : X ⟶ Y} (P : SectionTransportLift s q h f)
    (hf : f ≫ q = s ≫ a) (hs : leftFibrations s) (hq : leftFibrations q) :
    let X' := diagramSectionKanObject s hs (𝟙 K)
    let Y₀ := diagramSectionKanObject q hq a
    let Y₁ := diagramSectionKanObject q hq b
    let Y' := diagramSectionKanObject q hq h.h
    let α := classOf (X := Y') (Y := Y₀) (sectionSpaceRestrictTo q (SSet.ι₀ : K ⟶ _) h.h₀)
    let β := classOf (X := Y') (Y := Y₁) (sectionSpaceRestrictTo q (SSet.ι₁ : K ⟶ _) h.h₁)
    ∃ _ : IsIso α,
      classOf (X := X') (Y := Y₀) (sectionMapOfLift (SectionTransportLift.sourceMap f hf)) ≫ inv α ≫ β =
        classOf (X := X') (Y := Y₁) (sectionMapOfLift P.target) := by
  intro X' Y₀ Y₁ Y' α β
  have hα : IsIso α := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_sectionSpaceRestrictTo_initial hq))
  refine ⟨hα, ?_⟩
  rw [← P.sectionCylinder_source hf, ← P.sectionCylinder_target]
  rw [classOf_comp (Y := Y'), classOf_comp (Y := Y')]
  let tc : X' ⟶ Y' := classOf P.sectionCylinder
  change ((tc ≫ α) ≫ inv α ≫ β) = tc ≫ β
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

/-- Pointwise equivalence of the endpoint map gives equivalence on all sections. -/
theorem SectionTransportLift.isIso_classOf_sectionMap {f : X ⟶ Y}
    (P : SectionTransportLift s q h f) (hs : leftFibrations s) (hq : leftFibrations q)
    (hv : ∀ v : (Δ[0] : SSet.{v}) ⟶ K, HasSimplicialHomotopyInverse
      (vertexFiberMap s (pullback.snd q b) P.target.left P.target.w v)) :
    IsIso (classOf (X := diagramSectionKanObject s hs (𝟙 K))
      (Y := diagramSectionKanObject q hq b) (sectionMapOfLift P.target)) := by
  let Q := pullback.snd q b
  have hQ : leftFibrations Q := leftFibrations.pullback_snd _ _ hq
  let X' := diagramSectionKanObject s hs (𝟙 K)
  let Y' := diagramSectionKanObject Q hQ (𝟙 K)
  let Z' := diagramSectionKanObject q hq b
  let m := sectionSpacePostcompose s Q P.target.left P.target.w (𝟙 K)
  have hm : HasSimplicialHomotopyInverse m :=
    (sectionEquivalence_of_leftFibrationVertexFibres P.target hs hQ hv (Over.mk (𝟙 K))).2.2
  let : IsIso (classOf (X := X') (Y := Y') m) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X') (Y := Y') m).2 hm
  change IsIso (classOf (X := X') (Y := Z') (m ≫ (sectionSpacePullbackIso q b).hom))
  rw [classOf_comp (Y := Y'), ← kanClassIso_hom (X := Y') (Y := Z') (sectionSpacePullbackIso q b)]
  infer_instance

end

end HigherToposTheory
