module

public import HigherToposTheory.Chapter5.PresheafRecognition
public import HigherToposTheory.Chapter5.RightFibrationCompleteCompactness

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.IdempotentCompletionSlice
import HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Right fibrations over presheaves

Let `q : E ⟶ 𝒫(A)` be a right fibration such that `E` has small colimits and `q` preserves them.
Then `E` is equivalent to the presheaves on any small model `S` of the base change of `q` to the
representable presheaves (`exists_presheafEquivalence_of_isRightFibration`). The objects of `E` over
representable presheaves are completely compact by `IsCompletelyCompact.of_isRightFibration`, and
they generate `E` because colimit cones can be lifted along `q` with a prescribed apex.

For the projection of an overcategory this is
[HTT Corollary 5.1.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=351).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits ambientLift
  densityIndex densityCone isColimitDiagram_densityCone densityIndex_small)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- A right fibration is an inner fibration. -/
theorem IsRightFibration.innerFibration {E D : SSet.{v}} {q : E ⟶ D} (hq : IsRightFibration q) :
    InnerFibration q :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq).1.innerFibration

/-- The lift of a small quasicategory to the ambient universe is a quasicategory. -/
theorem quasicategory_lifted (A : SSet.{u}) [A.Quasicategory] :
    (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    ((LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance)

/-- A right fibration reflects a colimit cone if the diagram has some colimit which the right
fibration preserves. -/
theorem isColimitDiagram_of_comp_isRightFibration {K E D : SSet.{v}} [E.Quasicategory]
    [D.Quasicategory] {q : E ⟶ D} (hq : IsRightFibration q) {c c' : simplicialRightCone K ⟶ E}
    (hb : simplicialRightConeDiagram.app K ≫ c = simplicialRightConeDiagram.app K ≫ c')
    (hc : IsColimitDiagram c) (hcq : IsColimitDiagram (c ≫ q)) (hcq' : IsColimitDiagram (c' ≫ q)) :
    IsColimitDiagram c' := by
  obtain ⟨H, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram c c' hb rfl hc
  have h := apexEquivalence_of_colimitCones (H ≫ q)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h₀)).symm ▸ hcq)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h₁)).symm ▸ hcq')
  have h' : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ H)))) :=
    isIso_homMk_of_isRightFibration q hq _
      ((LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk _).1
        ((congrArg (· ∈ (SSet.equivalenceCore D).obj (op ⦋1⦌)) ((congrArg SSet.yonedaEquiv
          (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ q))).mp
          ((LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk _).2 h)))
  exact h₁ ▸ (colimitCones_iff_of_apexEquivalence H h').1 (h₀.symm ▸ hc)

private theorem geometric_cone_reindex {K K' E B : SSet.{v}} (p : E ⟶ B) (e : K' ≅ K)
    (c : simplicialRightCone K ⟶ B)
    (h : simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p
      (simplicialRightConeFunctor.map e.hom ≫ c)) (simplicialRightConeDiagram.app K'))) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p c) (simplicialRightConeDiagram.app K)) := by
  let a : pullback p (simplicialRightConeFunctor.map e.hom ≫ c) ⟶ pullback p c :=
    pullback.map _ _ _ _ (𝟙 _) (simplicialRightConeFunctor.map e.hom) (𝟙 _) (by simp) (by simp)
  let b := pullback.map (pullback.snd p (simplicialRightConeFunctor.map e.hom ≫ c))
    (simplicialRightConeDiagram.app K') (pullback.snd p c) (simplicialRightConeDiagram.app K)
    a e.hom (simplicialRightConeFunctor.map e.hom) (by simp [a])
    (simplicialRightConeDiagram.naturality e.hom).symm
  have : IsIso a := inferInstance
  have : IsIso b := inferInstance
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso b) (asIso a) (by simp [b]))).1 h

/-- Representable presheaves are completely compact in every ambient universe. -/
private theorem isCompletelyCompact_ambientYoneda (A : SSet.{u})
    (a : (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)) _⦋0⦌) :
    IsCompletelyCompact.{u} ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) a) := by
  intro K hK c' hc'
  let F := SSet.uliftFunctor.{w, u + 1}
  let : FunctorToTypes.Small.{u + 1} K := small_of_small.{u, w} hK
  let J := FunctorToTypes.shrink.{u + 1} K
  let e : F.obj J ≅ K := IndAmbient.shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    let : Small.{u} (K.obj n) := hK n
    small_of_injective ((e.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, w}
  let c : simplicialRightCone J ⟶ printedPresheaves A :=
    ff.preimage ((LeanFormalizations.Quasicategories.uliftJoinStdIso.{u + 1, w} J ⦋0⦌).hom ≫
      simplicialRightConeFunctor.map e.hom ≫ c')
  have hc : IndAmbient.liftCone.{u + 1, w} c = simplicialRightConeFunctor.map e.hom ≫ c' := by
    rw [IndAmbient.liftCone]
    refine (congrArg (_ ≫ ·) (ff.map_preimage _)).trans (Iso.inv_hom_id_assoc _ _)
  have hcol : IsColimitDiagram c := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, w}, hc]
    exact ((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff _).2 hc'
  have h := isCompletelyCompact_printedYonedaVertex a.down.down c hcol
  have h' := IndAmbient.geometric_pullback_liftCone.{u + 1, w} _ c _
    (IndAmbient.liftFixedSourceIso.{u + 1, w} _) (IndAmbient.liftFixedSourceIso_target _) h
  rw [hc] at h'
  exact geometric_cone_reindex _ e c' h'

/-- A cone in the base of a right fibration lifts to the source with prescribed apex. -/
theorem exists_lift_rightCone_of_isRightFibration {K E D : SSet.{v}} {q : E ⟶ D}
    (hq : IsRightFibration q) (c : simplicialRightCone K ⟶ D) (y : E _⦋0⦌)
    (hy : simplicialRightConePoint.app K ≫ c = SSet.const (q.app (op ⦋0⦌) y)) :
    ∃ l : simplicialRightCone K ⟶ E, simplicialRightConePoint.app K ≫ l = SSet.const y ∧
      l ≫ q = c := by
  have := isRightAnodyne_simplicialRightConePoint K q hq
  have sq : CommSq (SSet.const y : (Δ[0] : SSet.{v}) ⟶ E) (simplicialRightConePoint.app K) q c :=
    ⟨by rw [hy, SSet.const_comp]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Vertices with the same image determine a vertex of the pullback. -/
theorem exists_pullback_vertex {X Y Z : SSet.{v}} (f : X ⟶ Z) (g : Y ⟶ Z) (x : X _⦋0⦌)
    (y : Y _⦋0⦌) (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) :
    ∃ z : (pullback f g) _⦋0⦌, (pullback.fst f g).app (op ⦋0⦌) z = x ∧
      (pullback.snd f g).app (op ⦋0⦌) z = y := by
  let t : (Δ[0] : SSet.{v}) ⟶ pullback f g :=
    pullback.lift (SSet.const x) (SSet.const y) (by rw [SSet.const_comp, SSet.const_comp, h])
  refine ⟨SSet.yonedaEquiv t, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]

/-- **Presheaves on the pullback along the Yoneda embedding.** Let `q : E ⟶ 𝒫(A)` be a right
fibration, where `E` has small colimits and `q` preserves them. If the simplicial set `S` is a
small model of the pullback of the Yoneda embedding along `q`, then `E` is equivalent to the
presheaves on `S`, by a functor which extends the projection from that pullback to `E`. -/
theorem exists_presheafEquivalence_of_isRightFibration (A S : SSet.{u})
    [A.Quasicategory] [S.Quasicategory] {E : SSet.{max (u + 1) w}} [E.Quasicategory]
    {q : E ⟶ PresheafAmbient.presheaves.{u, w} A}
    (hq : IsRightFibration q) (hE : AdmitsSmallColimits.{u} E) (hqc : PreservesSmallColimits.{u} q)
    (e : ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶
      pullback q (PresheafAmbient.yoneda.{u, w} A)) (he : categoricalEquivalences e) :
    ∃ F : PresheafAmbient.presheaves.{u, w} S ⟶ E, PreservesSmallColimits.{u} F ∧
      categoricalEquivalences F ∧
      AreHomotopic (PresheafAmbient.yoneda.{u, w} S ≫ F) (e ≫ pullback.fst _ _) := by
  have := hq.innerFibration
  have := quasicategory_lifted.{u, w} A
  let g := e ≫ pullback.fst q (PresheafAmbient.yoneda.{u, w} A)
  have hge := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
  have hg : SimplicialMap.IsFullyFaithful g :=
    hge.1.comp (isFullyFaithful_pullback_fst_of_innerFibration q _
      (isFullyFaithful_ambientYoneda A))
  have hgc (s : (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj S)) _⦋0⦌) :
      IsCompletelyCompact.{u, max (u + 1) w} (g.app (op ⦋0⦌) s) := by
    refine IsCompletelyCompact.of_isRightFibration.{u, max (u + 1) w} hq (@hqc) (y := _) ?_
    have h : q.app (op ⦋0⦌) (g.app (op ⦋0⦌) s) =
        (PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌)
          ((pullback.snd q (PresheafAmbient.yoneda.{u, w} A)).app _ (e.app _ s)) :=
      ConcreteCategory.congr_hom (congr_app
        (pullback.condition (f := q) (g := PresheafAmbient.yoneda.{u, w} A)) (op ⦋0⦌)) (e.app _ s)
    rw [h]
    apply isCompletelyCompact_ambientYoneda
  have hgen : MapGeneratesUnderSmallColimits.{u} g := by
    intro Q hQ hstable
    refine eq_top_iff.2 fun _ z _ v ↦ ?_
    generalize E.map v.op z = y
    let c := densityCone A (q.app (op ⦋0⦌) y)
    have hc : IsColimitDiagram c := isColimitDiagram_densityCone A _
    have hs := densityIndex_small A (q.app (op ⦋0⦌) y)
    obtain ⟨l, hl, hlq⟩ := exists_lift_rightCone_of_isRightFibration
      (K := densityIndex A (q.app (op ⦋0⦌) y)) hq c y
      (PointwiseKanExtension.linkEvaluation_inr _ _)
    obtain ⟨c₀, h₀, hc₀⟩ := @hE _ hs (simplicialRightConeDiagram.app _ ≫ l)
    have hlc : IsColimitDiagram l := isColimitDiagram_of_comp_isRightFibration hq h₀ hc₀
      (@hqc _ hs c₀ hc₀) (hlq.symm ▸ hc)
    have hv (k : (densityIndex A (q.app (op ⦋0⦌) y)) _⦋0⦌) : Q (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app _ ≫ l).app (op ⦋0⦌) k)) := by
      let a := (PointwiseKanExtension.linkProjection _ _).app (op ⦋0⦌) k
      obtain ⟨z, hz, -⟩ := exists_pullback_vertex q (PresheafAmbient.yoneda.{u, w} A)
        ((simplicialRightConeDiagram.app _ ≫ l).app (op ⦋0⦌) k) a
        (ConcreteCategory.congr_hom (congr_app
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hlq)).trans
            (PointwiseKanExtension.linkEvaluation_inl _ _)) (op ⦋0⦌)) k)
      have : (mapHomotopyCategory e).EssSurj := hge.2
      obtain ⟨s, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory e)
        (HomotopyCategory.mk z)
      obtain ⟨s, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective s
      rw [← hz]
      exact hstable.mem_of_iso ((mapHomotopyCategory (pullback.fst _ _)).mapIso i) (hQ _ ⟨s, rfl⟩)
    have h := hstable.mem_apex (K := densityIndex A (q.app (op ⦋0⦌) y))
      (Subcomplex.lift _ (range_le_fullSubcategory_of_vertices Q _ hv)) l
      (Subcomplex.lift_ι _ _).symm hlc
    rwa [show l.app (op ⦋0⦌)
        (simplicialRightConeVertex (densityIndex A (q.app (op ⦋0⦌) y))) = y from
      (SSet.yonedaEquiv_comp (simplicialRightConePoint.app
        (densityIndex A (q.app (op ⦋0⦌) y))) l).symm.trans
        ((congrArg SSet.yonedaEquiv hl).trans (SSet.yonedaEquiv_const y))] at h
  exact exists_presheafEquivalence S hE hg hgc hgen

end

end HigherToposTheory
