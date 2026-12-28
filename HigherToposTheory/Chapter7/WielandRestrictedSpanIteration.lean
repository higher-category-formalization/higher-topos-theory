module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanStep
public import HigherToposTheory.Chapter7.WielandReachJointLimit
import HigherToposTheory.Chapter7.WielandJointTowerCone
import HigherToposTheory.Chapter7.WielandPointedMaps
import all HigherToposTheory.Chapter7.WielandReachJointSequence

/-!
# Iterating generation modulo the fiber restriction kernel

For HTT Warning 7.2.2.31, the span test is needed only along comparisons
reachable from the given initial comparison. The resulting links preserve
the base maps, so these maps again determine a pointed map to the limit.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.RestrictedSpan

open JointTower ReachJoint WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ClassifyingSteenrod

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Every comparison reachable from `U` admits a lift satisfying the span test. -/
def Continues (U : Compared M t z 0) : Prop :=
  ∀ s (V : Compared M t z s), Reach U s V → Step V

/-- Joint generation at each reachable stage suffices for the span test. -/
theorem of_canContinue {U : Compared M t z 0} (h : CanContinue U) : Continues U :=
  fun s V hV => of_local (h s V hV)

private theorem exists_sequence_span (U : Compared M t z 0) (h : Continues U) :
    ∃ (S : ∀ s, Compared M t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A),
      S 0 = U ∧ ∀ s, Follows (S s) (S (s + 1)) (L s) := by
  let R (s : ℕ) := {V : Compared M t z s // Reach U s V}
  have step (s : ℕ) (V : R s) :
      ∃ W : R (s + 1), ∃ l : StageLink V.val.A W.val.A, Follows V.val W.val l := by
    obtain ⟨W, l, hf⟩ := Step.extend (h s V.val V.property)
    exact ⟨⟨W, V.property.step hf⟩, l, hf⟩
  choose next link follows using step
  let S : ∀ s, R s := Nat.rec (motive := R) ⟨U, Reach.start⟩ next
  exact ⟨fun s => (S s).val, fun s => link s (S s), rfl, fun s => follows s (S s)⟩

/-- The reachable span test gives a pointed comparison to the limit. For finite
bounded grades, all pointed maps from the cyclic nerve to it are nullhomotopic. -/
theorem exists_limit_span
    (U : Compared M t z 0) (h : Continues U)
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (hu : U.A = initialStage M t q hq) :
    ∃ (S : ∀ s, Compared M t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = U ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) = (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
        (S s).A.x) ∧
      ((∀ k, Finite (M.grade k)) → ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hg : g.app _ b2 = f.app _ z),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) hg).Homotopy
            RelativeMorphism.const)) := by
  obtain ⟨S, L, h₀, hL⟩ := exists_sequence_span U h
  let A := fun s => (S s).A
  obtain ⟨f, hf⟩ := exists_cone_map z A L (fun s => (S s).base) (fun s => (hL s).over)
  have hy (s : ℕ) : stagePoint (limit.cone (stageDiagram A L)) (f.app _ z) s = (A s).x :=
    (congr($(hf s).app _ z)).trans (pointedMapEquiv _ _ (S s).base).property
  refine ⟨S, L, f, h₀, hL, hf, hy, ?_⟩
  intro hfin D hM g hg
  exact nullhomotopy_of_stage_links A L _ _ hy (limit.isLimit _) hfin hM q hq
    ((congrArg Compared.A h₀).trans hu) g hg

end HigherToposTheory.WielandTower.RestrictedSpan
