module

public import HigherToposTheory.Chapter5.SectionTransportAlongDiagram
public import HigherToposTheory.Chapter5.DiagramSliceConeFiberComparison

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open HigherToposTheory.PresentableSectionLocalization HigherToposTheory.DiagramSliceAdjunction
open HigherToposTheory.IntervalCorrespondence (intervalFace)
open scoped Simplicial

universe v

namespace HigherToposTheory

noncomputable section

private theorem span_conjugation {T : Type*} [Category T] {X Y K X' Y' K' : T}
    {a : K ⟶ X} {b : K ⟶ Y} {c : K' ⟶ X'} {d : K' ⟶ Y'} [IsIso a] [IsIso c]
    (e : K ≅ K') (e₀ : X ≅ X') (e₁ : Y ≅ Y')
    (ha : a ≫ e₀.hom = e.hom ≫ c) (hb : b ≫ e₁.hom = e.hom ≫ d) :
    inv a ≫ b ≫ e₁.hom = e₀.hom ≫ inv c ≫ d := by
  apply (cancel_epi a).1
  calc
    a ≫ inv a ≫ b ≫ e₁.hom = b ≫ e₁.hom := IsIso.hom_inv_id_assoc _ _
    _ = e.hom ≫ d := hb
    _ = a ≫ e₀.hom ≫ inv c ≫ d := by
      rw [← Category.assoc a, ha, Category.assoc, IsIso.hom_inv_id_assoc]

variable {C D K : SSet.{v}} (p : K ⟶ C) (F : C ⟶ D) (x : C _⦋0⦌)

private abbrev sourceProjection (x : C _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)

private abbrev targetProjection (F : C ⟶ D) (x : C _⦋0⦌) :=
  sourceProjection (F.app (op ⦋0⦌) x)

private def ambientUndercategoryMap :
    simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) ⟶
      simplicialUndercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D) :=
  simplicialUndercategoryChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) (𝟙 Δ[0]) F
    ((Category.id_comp _).trans (SSet.const_comp x F))

/-- The map out of the original pulled-back representable fibration obtained by applying `F`. -/
def ambientSectionMap :
    pullback (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p ⟶
    simplicialUndercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D) :=
  pullback.fst (sourceProjection x) p ≫ ambientUndercategoryMap F x

theorem ambientSectionMap_over : ambientSectionMap p F x ≫
    simplicialUndercategoryProjection (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D) =
      pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p ≫ (p ≫ F) := by
  unfold ambientSectionMap ambientUndercategoryMap
  rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
    pullback.condition, Category.assoc]

/-- Applying the ambient functor commutes with pulling the source fibration
back along a map of diagrams. -/
theorem ambientSectionMap_pullback {L : SSet.{v}} (i : L ⟶ K) :
    (pullbackLeftPullbackSndIso
      (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p i).inv ≫
      pullback.fst
        (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p) i ≫
      ambientSectionMap p F x =
    ambientSectionMap (i ≫ p) F x := by
  unfold ambientSectionMap
  rw [← Category.assoc (pullback.fst (pullback.snd (sourceProjection x) p) i),
    ← pullbackLeftPullbackSndIso_hom_fst]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private theorem sectionSpacePullbackIso_apply {K S E T : SSet.{v}} (r : E ⟶ S) (a : K ⟶ S)
    (f : T ⟶ sectionSpace (pullback.snd r a) (𝟙 K)) :
    (sectionSpaceHomEquiv r a T (f ≫ (sectionSpacePullbackIso r a).hom)).val =
      (sectionSpaceHomEquiv (pullback.snd r a) (𝟙 K) T f).val ≫ pullback.fst r a := by
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpacePullbackIso]
  rw [Equiv.apply_symm_apply, ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter]
  simp only [Category.comp_id]

/-- Applying the ambient functor to representable sections is the map on
sections of the actual pullback comparison. -/
private theorem joinRightMappingChange_eq_sectionMapOfLift :
    (sectionSpacePullbackIso (sourceProjection x) p).hom ≫
      joinRightMappingChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p (𝟙 Δ[0]) (𝟙 K) F
        ((Category.id_comp _).trans (SSet.const_comp x F)) (Category.id_comp (p ≫ F)) =
      sectionMapOfLift (q := targetProjection F x) (SectionTransportLift.sourceMap
        (ambientSectionMap p F x) (ambientSectionMap_over p F x)) := by
  apply (sectionSpaceHomEquiv (targetProjection F x) (p ≫ F) _).injective
  apply Subtype.ext
  rw [joinRightMappingChange_comp_sectionFamily (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p F
      (SSet.const_comp x F) (rfl : p ≫ F = p ≫ F),
    ← Category.id_comp (sectionSpacePullbackIso (sourceProjection x) p).hom,
    sectionSpacePullbackIso_apply, ← Category.id_comp (sectionMapOfLift _), sectionMapOfLift_apply]
  have hfst : (SectionTransportLift.sourceMap (ambientSectionMap p F x)
      (ambientSectionMap_over p F x)).left ≫ pullback.fst (targetProjection F x) (p ≫ F) =
        ambientSectionMap p F x := by
    exact SectionTransportLift.sourceMap_left_fst _ _
  rw [hfst, ambientSectionMap, Category.assoc]
  rfl

private theorem undercategoryProjection_leftFibration {C : SSet.{v}} [C.Quasicategory]
    (x : C _⦋0⦌) : leftFibrations (sourceProjection x) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

/-- The actual fixed-apex cone map is an equivalence exactly when the same
cylinder induces an equivalence of whole section spaces. -/
theorem coneMap_fixedApex_isIso_iff_sectionTransport [C.Quasicategory] [D.Quasicategory]
    {d : K ⟶ D} {h : SSet.Homotopy (p ≫ F) d} (t : Postcomposition h)
    (L : SectionTransportLift
      (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p)
      (simplicialUndercategoryProjection (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)) h
      (ambientSectionMap p F x)) :
    IsIso (classOf (X := kanOvercategoryApexFiber p x)
      (Y := kanOvercategoryApexFiber d (F.app (op ⦋0⦌) x))
      (overcategoryApexFiberChange p x (𝟙 K) F (Category.id_comp (p ≫ F)) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (SSet.const (F.app (op ⦋0⦌) x)))) ↔
      HasSimplicialHomotopyInverse (sectionMapOfLift L.target) := by
  let y := F.app (op ⦋0⦌) x
  let a := p ≫ F
  let s := pullback.snd (sourceProjection x) p
  let q := sourceProjection y
  have hs : leftFibrations s := leftFibrations.pullback_snd _ _ (undercategoryProjection_leftFibration x)
  have hq : leftFibrations q := undercategoryProjection_leftFibration y
  let CX := kanOvercategoryApexFiber p x
  let C₀ := kanOvercategoryApexFiber a y
  let C₁ := kanOvercategoryApexFiber d y
  let CE := kanOvercategoryApexFiber h.h y
  let φ : CX ⟶ C₀ := classOf (overcategoryApexFiberChange p x (𝟙 K) F (Category.id_comp a))
  let ψ : C₀ ⟶ C₁ := classOf (vertexFiberMap _ _ t.functor t.functor_projection (SSet.const y))
  let b₀ : CE ⟶ C₀ := classOf (simplicialOvercategoryFiberRestrict (intervalFace K 0) h.h₀ (SSet.const y))
  let b₁ : CE ⟶ C₁ := classOf (simplicialOvercategoryFiberRestrict (intervalFace K 1) h.h₁ (SSet.const y))
  let SX := kanJoinRightMapping (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p
  let S₀ := kanJoinRightMapping (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D) a
  let S₁ := kanJoinRightMapping (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D) d
  let SE := kanJoinRightMapping (SSet.const y : (Δ[0] : SSet.{v}) ⟶ D) h.h
  let U := diagramSectionKanObject s hs (𝟙 K)
  let c₀ : SE ⟶ S₀ := classOf (sectionSpaceRestrictTo q (SSet.ι₀ : K ⟶ _) h.h₀)
  let c₁ : SE ⟶ S₁ := classOf (sectionSpaceRestrictTo q (SSet.ι₁ : K ⟶ _) h.h₁)
  let eX := overcategoryFiberSectionsIso p x
  let e₀ := overcategoryFiberSectionsIso a y
  let e₁ := overcategoryFiberSectionsIso d y
  let eE := overcategoryFiberSectionsIso h.h y
  let j : U ≅ SX := kanClassIso (sectionSpacePullbackIso (sourceProjection x) p)
  let m : SX ⟶ S₀ := classOf
    (joinRightMappingChange (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) p (𝟙 Δ[0]) (𝟙 K) F
      ((Category.id_comp _).trans (SSet.const_comp x F)) (Category.id_comp a))
  let f := ambientSectionMap p F x
  have hf : f ≫ q = s ≫ a := ambientSectionMap_over p F x
  let f₀ : U ⟶ S₀ := classOf (sectionMapOfLift (SectionTransportLift.sourceMap f hf))
  let f₁ : U ⟶ S₁ := classOf (sectionMapOfLift L.target)
  have hφ : φ ≫ e₀.hom = eX.hom ≫ m :=
    overcategoryFiberSectionsIso_change p x (𝟙 K) F (Category.id_comp a)
  have hb₀ : b₀ ≫ e₀.hom = eE.hom ≫ c₀ :=
    overcategoryFiberSectionsIso_restrict h.h (intervalFace K 0) h.h₀ y
  have hb₁ : b₁ ≫ e₁.hom = eE.hom ≫ c₁ :=
    overcategoryFiberSectionsIso_restrict h.h (intervalFace K 1) h.h₁ y
  obtain ⟨hb₀iso, hψ⟩ : ∃ _ : IsIso b₀, ψ = inv b₀ ≫ b₁ := t.fixedApex_cylinderSpan y
  obtain ⟨hc₀iso, hL⟩ : ∃ _ : IsIso c₀, f₀ ≫ inv c₀ ≫ c₁ = f₁ := L.sectionTransport_eq hf hs hq
  have hm : j.hom ≫ m = f₀ := by
    rw [show j.hom = classOf (X := U) (Y := SX) (sectionSpacePullbackIso (sourceProjection x) p).hom from
      kanClassIso_hom _, ← classOf_comp (Y := SX)]
    exact congrArg (classOf (X := U) (Y := S₀)) (joinRightMappingChange_eq_sectionMapOfLift p F x)
  have hconj : ψ ≫ e₁.hom = e₀.hom ≫ inv c₀ ≫ c₁ := by
    rw [hψ, Category.assoc]
    exact span_conjugation eE e₀ e₁ hb₀ hb₁
  have hi : (φ ≫ ψ) ≫ e₁.hom = eX.hom ≫ j.inv ≫ f₁ := by
    rw [Category.assoc, hconj, ← Category.assoc φ, hφ, Category.assoc]
    have hm' : m = j.inv ≫ f₀ := by rw [← hm, j.inv_hom_id_assoc]
    rw [hm', Category.assoc, hL]
  rw [classOf_comp (Y := C₀)]
  change IsIso (φ ≫ ψ) ↔ _
  rw [← isIso_comp_right_iff (φ ≫ ψ) e₁.hom, hi, isIso_comp_left_iff eX.hom, isIso_comp_left_iff j.inv]
  exact isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := S₁) _

/-- Pointwise equivalences of the pulled-back representable fibers make the
actual fixed-apex cone map an equivalence. -/
theorem coneMap_fixedApex_isIso_of_sectionTransport [C.Quasicategory] [D.Quasicategory]
    {d : K ⟶ D} {h : SSet.Homotopy (p ≫ F) d} (t : Postcomposition h)
    (L : SectionTransportLift
      (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p)
      (simplicialUndercategoryProjection (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)) h
      (ambientSectionMap p F x))
    (hv : ∀ v : (Δ[0] : SSet.{v}) ⟶ K,
      HasSimplicialHomotopyInverse (vertexFiberMap _ _ L.target.left L.target.w v)) :
    IsIso (classOf (X := kanOvercategoryApexFiber p x)
      (Y := kanOvercategoryApexFiber d (F.app (op ⦋0⦌) x))
      (overcategoryApexFiberChange p x (𝟙 K) F (Category.id_comp (p ≫ F)) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (SSet.const (F.app (op ⦋0⦌) x)))) := by
  have hs := leftFibrations.pullback_snd (sourceProjection x) p (undercategoryProjection_leftFibration x)
  have hq := undercategoryProjection_leftFibration (F.app (op ⦋0⦌) x)
  exact (coneMap_fixedApex_isIso_iff_sectionTransport p F x t L).2
    ((isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 (L.isIso_classOf_sectionMap hs hq hv))

/-- If each fixed-source cylinder lift is an equivalence on the strict fibers
of the index, the actual comparison of cone categories passes the pointwise test. -/
theorem DiagramSliceAdjunction.Postcomposition.rightFibrationPointwiseEquivalence_of_sectionTransport
    [C.Quasicategory] [D.Quasicategory] {d : K ⟶ D} {h : SSet.Homotopy (p ≫ F) d}
    (t : Postcomposition h)
    (H : ∀ x : C _⦋0⦌,
      ∃ L : SectionTransportLift
        (pullback.snd (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) p)
        (simplicialUndercategoryProjection (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ D)) h
        (ambientSectionMap p F x),
        ∀ v : (Δ[0] : SSet.{v}) ⟶ K,
          HasSimplicialHomotopyInverse (vertexFiberMap _ _ L.target.left L.target.w v)) :
    RightFibrationPointwiseEquivalence (t.coneComparison F) := by
  intro a
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  rw [SSet.yonedaEquiv_symm_zero]
  obtain ⟨L, hL⟩ := H x
  let y := F.app (op ⦋0⦌) x
  let X := kanOvercategoryApexFiber p x
  let Y := kanOvercategoryApexFiber d y
  let m := vertexFiberMap _ _ (t.coneComparison F).left (t.coneComparison F).w (SSet.const x : Δ[0] ⟶ C)
  let e := coneComparisonTargetFiberIso (d := d) F x
  have hi := coneMap_fixedApex_isIso_of_sectionTransport p F x t L hL
  rw [← t.coneComparison_fiber F x] at hi
  let q := simplicialOvercategoryProjection d
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations q).1
    (isRightFibration_simplicialOvercategoryProjection d)
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let Z : KanHomotopyCategory.{v} := ⟨pullback (pullback.snd q F) (SSet.const x),
    kanComplex_pullback_of_rightFibrations (pullback.snd q F)
      (rightFibrations.pullback_snd _ _ hq) (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)⟩
  change IsIso (classOf (X := X) (Y := Y) (m ≫ e.hom)) at hi
  rw [classOf_comp (Y := Z), ← kanClassIso_hom (X := Z) (Y := Y) e] at hi
  let : IsIso (classOf (X := X) (Y := Z) m ≫ (kanClassIso (X := Z) (Y := Y) e).hom) := hi
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Z) m).1
    (IsIso.of_isIso_comp_right _ (kanClassIso (X := Z) (Y := Y) e).hom)

end

end HigherToposTheory
