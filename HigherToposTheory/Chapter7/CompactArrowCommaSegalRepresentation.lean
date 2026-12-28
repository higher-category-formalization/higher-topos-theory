module

public import HigherToposTheory.Chapter4.Necklaces
public import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter6.FunctorFamilies
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Segal gluing over the parameter topos

The compact comma's actual right fibrations of relative diagrams send shape gluing
to gluing over the original parameter base. In a simplex spine, the two maps
to the common degree-zero object are the endpoint restrictions.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

noncomputable section

variable {E B K L M N : SSet.{v}} {p : E ⟶ B}
variable {f : K ⟶ L} {g : K ⟶ M} {i : L ⟶ N} {j : M ⟶ N}

private abbrev diagramProjection (p : E ⟶ B) (K : SSet.{v}) :=
  leftFibrationCotensorProjection p K

private abbrev diagramRestriction (p : E ⟶ B) {K L : SSet.{v}} (f : K ⟶ L) :=
  leftFibrationCotensorMap p f

private theorem diagramRestriction_comp {K L M : SSet.{v}} (f : K ⟶ L) (g : L ⟶ M) :
    diagramRestriction p (f ≫ g) = diagramRestriction p g ≫ diagramRestriction p f := by
  apply pullback.hom_ext
  · change diagramRestriction p (f ≫ g) ≫ relativeDiagramForgetBase p K =
      (diagramRestriction p g ≫ diagramRestriction p f) ≫ relativeDiagramForgetBase p K
    have hf := leftFibrationCotensorMap_fst p f
    have hg := leftFibrationCotensorMap_fst p g
    have hfg := leftFibrationCotensorMap_fst p (f ≫ g)
    rw [hfg, Category.assoc, hf, ← Category.assoc, hg, Category.assoc, pre_map, NatTrans.comp_app]
  · change diagramRestriction p (f ≫ g) ≫ diagramProjection p K =
      (diagramRestriction p g ≫ diagramRestriction p f) ≫ diagramProjection p K
    rw [leftFibrationCotensorMap_projection, Category.assoc, leftFibrationCotensorMap_projection,
      leftFibrationCotensorMap_projection]

private theorem isPullback_relativeDiagrams_of_isPushout (p : E ⟶ B)
    (h : IsPushout f g i j) :
    IsPullback (diagramRestriction p i) (diagramRestriction p j)
      (diagramRestriction p f) (diagramRestriction p g) := by
  let P := isPullback_pre_of_isPushout h E
  let Q := isPullback_pre_of_isPushout h B
  have w : diagramRestriction p i ≫ diagramRestriction p f =
      diagramRestriction p j ≫ diagramRestriction p g := by
    rw [← diagramRestriction_comp, ← diagramRestriction_comp, h.w]
  let C := PullbackCone (diagramRestriction p f) (diagramRestriction p g)
  have wE (s : C) : (s.fst ≫ relativeDiagramForgetBase p L) ≫ (pre f).app E =
      (s.snd ≫ relativeDiagramForgetBase p M) ≫ (pre g).app E := by
    rw [Category.assoc, Category.assoc, ← leftFibrationCotensorMap_fst,
      ← leftFibrationCotensorMap_fst, ← Category.assoc, ← Category.assoc, s.condition]
  have wB (s : C) : s.fst ≫ diagramProjection p L = s.snd ≫ diagramProjection p M := by
    have hc := congrArg (· ≫ diagramProjection p K) s.condition
    simpa only [Category.assoc, leftFibrationCotensorMap_projection] using hc
  let d (s : C) := P.lift (s.fst ≫ relativeDiagramForgetBase p L)
    (s.snd ≫ relativeDiagramForgetBase p M) (wE s)
  have hd (s : C) : d s ≫ (ihom N).map p =
      (s.fst ≫ diagramProjection p L) ≫ curry (CartesianMonoidalCategory.snd N B) := by
    apply Q.hom_ext
    · rw [Category.assoc, NatTrans.naturality, ← Category.assoc, P.lift_fst]
      rw [Category.assoc, pullback.condition]
      simp only [Category.assoc, curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]
    · rw [Category.assoc, NatTrans.naturality, ← Category.assoc, P.lift_snd]
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← wB s]
      simp only [Category.assoc, curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]
  let lift (s : C) : s.pt ⟶ leftFibrationCotensor p N :=
    pullback.lift (d s) (s.fst ≫ diagramProjection p L) (hd s)
  have liftFst (s : C) : lift s ≫ diagramRestriction p i = s.fst := by
    apply pullback.hom_ext
    · change (lift s ≫ diagramRestriction p i) ≫ relativeDiagramForgetBase p L = _
      rw [Category.assoc, leftFibrationCotensorMap_fst, ← Category.assoc, pullback.lift_fst]
      exact P.lift_fst _ _ _
    · change (lift s ≫ diagramRestriction p i) ≫ diagramProjection p L = _
      rw [Category.assoc, leftFibrationCotensorMap_projection, pullback.lift_snd]
  have liftSnd (s : C) : lift s ≫ diagramRestriction p j = s.snd := by
    apply pullback.hom_ext
    · change (lift s ≫ diagramRestriction p j) ≫ relativeDiagramForgetBase p M = _
      rw [Category.assoc, leftFibrationCotensorMap_fst, ← Category.assoc, pullback.lift_fst]
      exact P.lift_snd _ _ _
    · change (lift s ≫ diagramRestriction p j) ≫ diagramProjection p M = _
      rw [Category.assoc, leftFibrationCotensorMap_projection, pullback.lift_snd, wB s]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift liftFst liftSnd ?_)
  intro s m hm₁ hm₂
  apply pullback.hom_ext
  · change m ≫ relativeDiagramForgetBase p N = lift s ≫ relativeDiagramForgetBase p N
    apply P.hom_ext
    · rw [Category.assoc, Category.assoc, ← leftFibrationCotensorMap_fst,
        ← Category.assoc, ← Category.assoc, hm₁, liftFst]
    · rw [Category.assoc, Category.assoc, ← leftFibrationCotensorMap_fst,
        ← Category.assoc, ← Category.assoc, hm₂, liftSnd]
  · change m ≫ diagramProjection p N = lift s ≫ diagramProjection p N
    have hi : diagramRestriction p i ≫ diagramProjection p L = diagramProjection p N :=
      leftFibrationCotensorMap_projection p i
    calc
      m ≫ diagramProjection p N = (m ≫ diagramRestriction p i) ≫ diagramProjection p L := by
        rw [Category.assoc, hi]
      _ = (lift s ≫ diagramRestriction p i) ≫ diagramProjection p L := by rw [hm₁, liftFst]
      _ = lift s ≫ diagramProjection p N := by rw [Category.assoc, hi]

private abbrev diagramCoreInclusion (p : E ⟶ B) (K : SSet.{v}) :=
  (cartesianEdgeSubcomplex (diagramProjection p K)).ι

/-- Shape pushouts give strict pullbacks of the actual relative cores, with restrictions
as all four maps. This square is formed before choosing a parameter or taking sections. -/
theorem isPullback_relativeDiagramCores_of_isPushout
    (hp : IsCartesianFibration p) (h : IsPushout f g i j) :
    IsPullback (relativeDiagramCoreRestrict hp i) (relativeDiagramCoreRestrict hp j)
      (relativeDiagramCoreRestrict hp f) (relativeDiagramCoreRestrict hp g) := by
  let P := isPullback_relativeDiagrams_of_isPushout p h
  have w : relativeDiagramCoreRestrict hp i ≫ relativeDiagramCoreRestrict hp f =
      relativeDiagramCoreRestrict hp j ≫ relativeDiagramCoreRestrict hp g := by
    rw [← relativeDiagramCoreRestrict_comp, ← relativeDiagramCoreRestrict_comp, h.w]
  let C := PullbackCone (relativeDiagramCoreRestrict hp f) (relativeDiagramCoreRestrict hp g)
  have wC (s : C) : (s.fst ≫ diagramCoreInclusion p L) ≫ diagramRestriction p f =
      (s.snd ≫ diagramCoreInclusion p M) ≫ diagramRestriction p g := by
    rw [Category.assoc, Category.assoc, ← relativeDiagramCoreRestrict_ι hp f,
      ← relativeDiagramCoreRestrict_ι hp g, ← Category.assoc, ← Category.assoc, s.condition]
  let d (s : C) := P.lift (s.fst ≫ diagramCoreInclusion p L)
    (s.snd ≫ diagramCoreInclusion p M) (wC s)
  have hd (s : C) (e : Δ[1] ⟶ s.pt) :
      IsCartesianEdge (diagramProjection p N) (e ≫ d s) := by
    apply (isCartesianEdge_relativeDiagrams_iff hp N _).2
    intro x
    have square := ((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋0⦌)).map_isPushout h
    rcases Types.eq_or_eq_of_isPushout square x with ⟨y, hy⟩ | ⟨y, hy⟩
    · change i.app (op ⦋0⦌) y = x at hy
      have hfst : d s ≫ leftFibrationCotensorMap p i = s.fst ≫ diagramCoreInclusion p L :=
        P.lift_fst _ _ _
      rw [← hy, ← SliceClassification.pre_evaluation i y,
        ← leftFibrationCotensorMap_fst_assoc, Category.assoc, reassoc_of% hfst]
      have he := isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ s.fst)
      simpa only [Category.assoc] using (isCartesianEdge_relativeDiagrams_iff hp L _).1 he y
    · change j.app (op ⦋0⦌) y = x at hy
      have hsnd : d s ≫ leftFibrationCotensorMap p j = s.snd ≫ diagramCoreInclusion p M :=
        P.lift_snd _ _ _
      rw [← hy, ← SliceClassification.pre_evaluation j y,
        ← leftFibrationCotensorMap_fst_assoc, Category.assoc, reassoc_of% hsnd]
      have he := isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ s.snd)
      simpa only [Category.assoc] using (isCartesianEdge_relativeDiagrams_iff hp M _).1 he y
  let lift (s : C) : s.pt ⟶ relativeDiagramCore p N := Subcomplex.lift (d s) (by
    rintro n _ ⟨x, rfl⟩ a
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    exact hd s _)
  have liftι (s : C) : lift s ≫ diagramCoreInclusion p N = d s := Subcomplex.lift_ι _ _
  have liftFst (s : C) : lift s ≫ relativeDiagramCoreRestrict hp i = s.fst := by
    apply (cancel_mono (diagramCoreInclusion p L)).1
    rw [Category.assoc, relativeDiagramCoreRestrict_ι, ← Category.assoc, liftι]
    exact P.lift_fst _ _ _
  have liftSnd (s : C) : lift s ≫ relativeDiagramCoreRestrict hp j = s.snd := by
    apply (cancel_mono (diagramCoreInclusion p M)).1
    rw [Category.assoc, relativeDiagramCoreRestrict_ι, ← Category.assoc, liftι]
    exact P.lift_snd _ _ _
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift liftFst liftSnd ?_)
  intro s m hm₁ hm₂
  apply (cancel_mono (diagramCoreInclusion p N)).1
  apply P.hom_ext
  · rw [Category.assoc, Category.assoc, ← relativeDiagramCoreRestrict_ι hp i,
      ← Category.assoc, ← Category.assoc, hm₁, liftFst]
  · rw [Category.assoc, Category.assoc, ← relativeDiagramCoreRestrict_ι hp j,
      ← Category.assoc, ← Category.assoc, hm₂, liftSnd]

/-- The same restrictions form a pullback in the slice over the original parameter base. -/
theorem isPullback_relativeDiagramCores_over_of_isPushout
    (hp : IsCartesianFibration p) (h : IsPushout f g i j) :
    IsPullback ((relativeDiagramCores hp).map i.op) ((relativeDiagramCores hp).map j.op)
      ((relativeDiagramCores hp).map f.op) ((relativeDiagramCores hp).map g.op) := by
  apply IsPullback.of_map_of_faithful (Over.forget B)
  change IsPullback (relativeDiagramCoreRestrict hp i) (relativeDiagramCoreRestrict hp j)
    (relativeDiagramCoreRestrict hp f) (relativeDiagramCoreRestrict hp g)
  exact isPullback_relativeDiagramCores_of_isPushout hp h

/-- Sections of the glued core form an actual pullback on every simplicial probe.
The four maps use the original restrictions, so the same square works before or
after restricting the probe. -/
theorem isPullback_relativeDiagramCoreSections_of_isPushout
    (hp : IsCartesianFibration p) (h : IsPushout f g i j) {T : SSet.{v}} (b : T ⟶ B) :
    IsPullback (((relativeDiagramCores hp) ⋙ sectionSpaceInSlice b).map i.op)
      (((relativeDiagramCores hp) ⋙ sectionSpaceInSlice b).map j.op)
      (((relativeDiagramCores hp) ⋙ sectionSpaceInSlice b).map f.op)
      (((relativeDiagramCores hp) ⋙ sectionSpaceInSlice b).map g.op) := by
  let : PreservesLimitsOfShape WalkingCospan (sectionSpaceInSlice b) := by
    unfold sectionSpaceInSlice
    infer_instance
  exact (sectionSpaceInSlice b).map_isPullback (isPullback_relativeDiagramCores_over_of_isPushout hp h)

/-- Mono restrictions of relative cores are Kan fibrations on the original strict
fibres. In particular, an endpoint restriction in a spine gluing has this property. -/
theorem fibration_relativeDiagramCoreRestrict_fiber [B.Quasicategory]
    (hp : IsCartesianFibration p) (a : K ⟶ L) [Mono a] (b : Δ[0] ⟶ B) :
    HomotopicalAlgebra.Fibration (baseChangeMap (relativeDiagramCoreRestrict_base hp a) b) := by
  let Q := pullback p b
  let : InnerFibration p := hp.innerFibration
  let : Q.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  let : ((ihom L).obj Q).Quasicategory := quasicategory_ihom L Q
  let : ((ihom K).obj Q).Quasicategory := quasicategory_ihom K Q
  let e : Arrow.mk (baseChangeMap (relativeDiagramCoreRestrict_base hp a) b) ≅
      Arrow.mk (equivalenceCoreMap ((pre a).app Q)) :=
    Arrow.isoMk (relativeDiagramCoreFiberIso hp L b) (relativeDiagramCoreFiberIso hp K b)
      (relativeDiagramCoreFiberIso_restrict hp a b).symm
  exact (HomotopicalAlgebra.fibration_iff _).2
    (((HomotopicalAlgebra.fibrations SSet.{v}).arrow_mk_iso_iff e).2
      ((HomotopicalAlgebra.fibration_iff _).1
        (fibration_equivalenceCoreMap_of_quasicategoryIsofibrations ((pre a).app Q)
          (quasicategoryIsofibrations_pre_of_mono a Q))))

/-- Appending the first edge of a simplex spine computes the actual section space
as a pullback along its endpoint and the starting vertex of the tail. The probe
can be any simplicial family in the original parameter topos. -/
theorem isPullback_compactArrowCommaSpineSections {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌)
    (n : ℕ) {T : SSet.{u + 1}} (b : T ⟶ Y) :
    let L := List.replicate n 1
    let D := relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase hY F) ⋙
      sectionSpaceInSlice b
    IsPullback (D.map (necklaceHead 1 L).op) (D.map (necklaceTail 1 L).op)
      (D.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : Δ[0] ⟶ Δ[1]).op)
      (D.map (SSet.const (necklaceSubcomplexSrc L) :
        Δ[0] ⟶ (necklaceSubcomplex L : SSet.{u + 1})).op) :=
  isPullback_relativeDiagramCoreSections_of_isPushout
    (isCartesianFibration_compactArrowPointCommaBase hY F)
    (isPushout_necklaceSubcomplex_cons 1 (List.replicate n 1)) b

end

end HigherToposTheory
