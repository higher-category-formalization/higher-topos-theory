module

public import HigherToposTheory.Chapter5.RightFibrationPresheaves

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import all HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Colimits in base changes of right fibrations

Let `q : E ⟶ D` be a right fibration and `f : X ⟶ D` a functor such that `E` and `X` have small
colimits which `q` and `f` preserve. Then the fibre product `X ×_D E` has small colimits, and the
projection to `X` preserves them (`exists_isColimitDiagram_pullback`): a colimit cone in `X` is
lifted by first lifting its image in `D` to a colimit cone in `E`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- The last vertex of an interval joined to `K` is right anodyne. -/
private theorem isRightAnodyne_simplicialJoin_map_last (K : SSet.{v}) :
    IsRightAnodyne (simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2))) := by
  have := simplicialJoin_map_mono (𝟙 K) (stdSimplex.δ.{v} (0 : Fin 2))
  refine isRightAnodyne_of_comp (isRightAnodyne_simplicialRightConePoint K) ?_
  change IsRightAnodyne (simplicialJoinInr K Δ[0] ≫ _)
  rw [simplicialJoinInr_naturality, isRightAnodyne_iff_rightAnodyneExtensions]
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    rightAnodyneExtensions_terminalCoface ((isRightAnodyne_iff_rightAnodyneExtensions _).1
    (isRightAnodyne_simplicialJoinInr_of_isWeaklyContractible
      (isWeaklyContractible_stdSimplex ⦋1⦌)))

/-- Let `q` be a right fibration and let `c` be a colimit cone in its source which `q` preserves.
Any other colimit cone on the image diagram lifts to a colimit cone on the given diagram. -/
theorem exists_isColimitDiagram_lift_of_isRightFibration {K E D : SSet.{v}} [E.Quasicategory]
    [D.Quasicategory] {q : E ⟶ D} (hq : IsRightFibration q) {c : simplicialRightCone K ⟶ E}
    (hc : IsColimitDiagram c) (hcq : IsColimitDiagram (c ≫ q)) {c₀ : simplicialRightCone K ⟶ D}
    (hc₀ : IsColimitDiagram c₀)
    (hb : simplicialRightConeDiagram.app K ≫ c₀ = (simplicialRightConeDiagram.app K ≫ c) ≫ q) :
    ∃ l : simplicialRightCone K ⟶ E, simplicialRightConeDiagram.app K ≫ l =
      simplicialRightConeDiagram.app K ≫ c ∧ l ≫ q = c₀ ∧ IsColimitDiagram l := by
  obtain ⟨H, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram c₀ (c ≫ q) hb
    (Category.assoc _ _ _).symm hc₀
  have : HasLiftingProperty (joinIntervalConeInclusion K 1) q :=
    isRightAnodyne_simplicialJoin_map_last K q hq
  have sq : CommSq c (joinIntervalConeInclusion K 1) q H := ⟨h₁.symm⟩
  let L := sq.lift
  have hL₁ : joinIntervalConeInclusion K 1 ≫ L = c := sq.fac_left
  have hLq : L ≫ q = H := sq.fac_right
  have hbase (i : Fin 2) : simplicialRightConeDiagram.app K ≫ joinIntervalConeInclusion K i ≫ L =
      simplicialJoinInl K Δ[1] ≫ L :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ L) (joinIntervalConeInclusion_base K i))
  have hd : simplicialRightConeDiagram.app K ≫ joinIntervalConeInclusion K 0 ≫ L =
      simplicialRightConeDiagram.app K ≫ c :=
    (hbase 0).trans ((hbase 1).symm.trans (congrArg (_ ≫ ·) hL₁))
  have hl : (joinIntervalConeInclusion K 0 ≫ L) ≫ q = c₀ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLq).trans h₀)
  exact ⟨joinIntervalConeInclusion K 0 ≫ L, hd, hl,
    isColimitDiagram_of_comp_isRightFibration hq hd.symm hc hcq (hl.symm ▸ hc₀)⟩

/-- For an inner fibration of quasicategories, a cone whose image is a colimit cone is itself a
colimit cone exactly when it is a relative colimit cone. -/
theorem isRelativeColimitDiagram_iff_of_isColimitDiagram_comp {K E D : SSet.{v}}
    [D.Quasicategory] {q : E ⟶ D} [InnerFibration q] {c : simplicialRightCone K ⟶ E}
    (h : IsColimitDiagram (c ≫ q)) : IsRelativeColimitDiagram q c ↔ IsColimitDiagram c := by
  refine Iff.trans ?_ (isRelativeColimitDiagram_terminal_iff c)
  have h' := (isRelativeColimitDiagram_terminal_iff _).2 h
  have : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  exact (isRelativeColimitDiagram_iff_comp q (terminal.from D) h').trans
    (iff_of_eq (congrArg (IsRelativeColimitDiagram · c) (terminal.comp_from q)))

/-- **Colimits in the base change of a right fibration.** Let `q : E ⟶ D` be a right fibration
which preserves small colimits and let `f : X ⟶ D` preserve small colimits, where `E` and `X` have
small colimits. A small diagram in the pullback has a colimit cone which the projection to `X`
preserves. -/
theorem exists_isColimitDiagram_pullback {K X E D : SSet.{v}} [X.Quasicategory] [E.Quasicategory]
    [D.Quasicategory] {q : E ⟶ D} {f : X ⟶ D} (hq : IsRightFibration q)
    (hE : AdmitsSmallColimits.{u} E) (hqc : PreservesSmallColimits.{u} q)
    (hX : AdmitsSmallColimits.{u} X) (hf : PreservesSmallColimits.{u} f)
    [FunctorToTypes.Small.{u} K] (d : K ⟶ pullback q f) :
    ∃ c : simplicialRightCone K ⟶ pullback q f, simplicialRightConeDiagram.app K ≫ c = d ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ pullback.snd q f) := by
  have := hq.innerFibration
  obtain ⟨a, ha, hac⟩ := hX (K := K) (d ≫ pullback.snd q f)
  obtain ⟨b, hb, hbc⟩ := hE (K := K) (d ≫ pullback.fst q f)
  obtain ⟨l, hl, hlq, hlc⟩ :=
    exists_isColimitDiagram_lift_of_isRightFibration hq hbc (hqc (K := K) b hbc)
    (hf (K := K) a hac)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) ha)).trans
        (((Category.assoc _ _ _).trans (congrArg (d ≫ ·) pullback.condition.symm)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hb.symm))))
  let c : simplicialRightCone K ⟶ pullback q f := pullback.lift l a hlq
  have hcf : c ≫ pullback.fst q f = l := pullback.lift_fst _ _ _
  have hcs : c ≫ pullback.snd q f = a := pullback.lift_snd _ _ _
  have : InnerFibration (pullback.snd q f) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have hrel : IsRelativeColimitDiagram (pullback.snd q f) c :=
    isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback q f) c (hcf.symm ▸
      (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hlq.symm ▸ hf (K := K) a hac)).2 hlc)
  refine ⟨c, ?_, (isRelativeColimitDiagram_iff_of_isColimitDiagram_comp (hcs.symm ▸ hac)).1 hrel,
    hcs.symm ▸ hac⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcf).trans (hl.trans hb))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcs).trans ha)

/-- The base change of a right fibration has small colimits, if both factors have small colimits
which are preserved by the functors to the base. -/
theorem admitsSmallColimits_pullback {X E D : SSet.{v}} [X.Quasicategory] [E.Quasicategory]
    [D.Quasicategory] {q : E ⟶ D} {f : X ⟶ D} (hq : IsRightFibration q)
    (hE : AdmitsSmallColimits.{u} E) (hqc : PreservesSmallColimits.{u} q)
    (hX : AdmitsSmallColimits.{u} X) (hf : PreservesSmallColimits.{u} f) :
    AdmitsSmallColimits.{u} (pullback q f) := fun {_} _ d ↦
  let ⟨c, hc, hcol, _⟩ := exists_isColimitDiagram_pullback hq hE (@hqc) hX (@hf) d
  ⟨c, hc, hcol⟩

end

end HigherToposTheory
