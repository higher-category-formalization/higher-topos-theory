module
public import HigherToposTheory.Chapter7.WielandMapDescent
public import HigherToposTheory.Chapter7.WielandProjectiveResolution
public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandShiftAdem
public import HigherToposTheory.Chapter7.WielandPointRepresentative
public import HigherToposTheory.Chapter7.WielandProductNull
public import HigherToposTheory.Chapter7.WielandRemainingAll
import all HigherToposTheory.Chapter7.WielandResolutionTower
public import HigherToposTheory.Chapter7.WielandUnitDescentFree
public import HigherToposTheory.Chapter7.WielandIdentityEvaluation
public import HigherToposTheory.Chapter7.WielandEvaluatedSuccessor

/-!
# Descent of the coordinates of a geometric stage

The next syzygy is the kernel of the free cover. An evaluation factors
through this cover exactly when it kills that kernel. Thus nullity of
the evaluated differential on the entire pointed source amounts to
additivity and compatibility with squares, including across the shift.
-/

public section

open CategoryTheory SSet Simplicial
namespace HigherToposTheory.WielandTower
open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} (M : UnstableModule) (s t : ℕ) (x : X _⦋0⦌)
local notation "U" => syzygy M (s + 1)
local notation "d" => (fun i : Σ k, (syzygy M (s + 1)).grade k => Sigma.fst i)
local notation "u" => (s + t)
local notation "D" => generatorDegree M (s + 1) (s + t)

private theorem stage_descent (h : (pointedSquares x).Adem)
    (p : X ⟶ gem D) (hp : p.app _ x = gemPoint _)
    (A : (freeCover U).Hom (shiftedModule (pointedSquares x) u h))
    (read : ∀ i, ∀ hi : u ≤ d i,
      pointRep x (p ≫ gemProjection D i) (congrArg ((gemProjection D i).app _) hp) =
        (A.map (d i) (freeGen d i)) hi) :
    (∀ j : Σ k, (syzygy M (s + 2)).grade k,
      A.map j.1 ((kerIn (coverMap U)).map j.1 j.2) = 0) ↔
    ∃ g : (U).Hom (shiftedModule (pointedSquares x) u h),
      ∀ i, ∀ hi : u ≤ d i,
        pointRep x (p ≫ gemProjection D i) (congrArg ((gemProjection D i).app _) hp) =
          (g.map i.1 i.2) hi := by
  constructor
  · intro hz
    obtain ⟨g, hg⟩ := descend_exact (kerIn (coverMap U)) (coverMap U)
      (kerIn_exact _) (coverMap_onto _) A (fun k v => hz ⟨k, v⟩)
    refine ⟨g, fun i hi => (read i hi).trans ?_⟩
    have eq := hg (d i) (freeGen d i)
    have hc : (coverMap U).map (d i) (freeGen d i) = i.2 :=
      freeLift_gen d U (fun j => j.2) i
    rw [hc] at eq
    exact congrFun eq.symm hi
  · rintro ⟨g, hg⟩ j
    have eq := free_ext d (shiftedModule (pointedSquares x) u h)
      A (BrownGitler.precomp (coverMap U) g) (by
        intro i
        change _ = g.map (d i) ((coverMap U).map (d i) (freeGen d i))
        have hc : (coverMap U).map (d i) (freeGen d i) = i.2 :=
          freeLift_gen d U (fun j => j.2) i
        rw [hc]
        funext hi
        exact (read i hi).symm.trans (hg i hi))
    refine (eq j.1 _).trans ?_
    exact (congrArg (g.map j.1) ((kerIn_exact (coverMap U) j.1).apply_apply_eq_zero j.2)).trans
      (map_zero _)


local notation "N" => shiftedModule (pointedSquares x) (s + t) (pointedSquares_adem x)
local notation "E" => (fun j : Σ k, (syzygy M (s + 2)).grade k => Sigma.fst j - (s + t))

-- These are the stage coordinates themselves, extended by the unique function below the shift.
/-- The shifted class of a coordinate indexed by a syzygy element. -/
noncomputable def stageCoord (p : X ⟶ gem D) (hp : p.app _ x = gemPoint _)
    (k : ℕ) (v : (U).grade k) : (N).grade k :=
  fun _ => pointRep x (p ≫ gemProjection D ⟨k, v⟩)
    (congrArg ((gemProjection D ⟨k, v⟩).app _) hp)

/-- The coordinates respect addition and squares on the entire source. -/
@[expose] def StageCompatible (P : X ⟶ gem D) (hP : P.app _ x = gemPoint _) : Prop :=
      (∀ k a b, stageCoord M s t x P hP k (a + b) =
        stageCoord M s t x P hP k a + stageCoord M s t x P hP k b) ∧
      (∀ i k a, stageCoord M s t x P hP (k + i) ((U).sq i k a) =
        (N).sq i k (stageCoord M s t x P hP k a))

-- The value and low tests refer to a representative evaluated on p, not just on a loop product.
private theorem stage_null_iff (p : X ⟶ gem D) (hp : p.app _ x = gemPoint _)
    (A : (freeCover U).Hom N)
    (read : ∀ i, ∀ hi : u ≤ d i,
      pointRep x (p ≫ gemProjection D i) (congrArg ((gemProjection D i).app _) hp) =
        (A.map (d i) (freeGen d i)) hi)
    (q : ∀ j, gem D ⟶ EM (E j))
    (hq : ∀ j, (q j).app _ (gemPoint _) = SimplicialEilenbergMacLane.zeroVertex (ZMod 2) (E j))
    (low : ∀ j, j.1 < u → q j = emZero (E j))
    (value : ∀ j, ∀ hj : u ≤ j.1,
      pointRep x (p ≫ q j) ((congrArg ((q j).app _) hp).trans (hq j)) =
        (A.map j.1 ((kerIn (coverMap U)).map j.1 j.2)) hj) :
    RelCylinder (.ofSimplex x) (p ≫ gemLift E q) (SSet.const (gemPoint _)) ↔
      StageCompatible M s t x p hp := by
  have hpoint : (gemLift E q).app _ (gemPoint _) = gemPoint E := funext hq
  rw [relCylinder_gem_zero_iff_pointRep x E _ ((congrArg ((gemLift E q).app _) hp).trans hpoint)]
  refine Iff.trans ?_ ((stage_descent M s t x (pointedSquares_adem x) p hp A read).trans ?_)
  · constructor
    · intro hz j
      funext hj
      exact (value j hj).symm.trans (hz j)
    · intro hz j
      rcases lt_or_ge j.1 u with hj | hj
      · apply (pointRep_eq_zero_iff _ _ _).2
        rw [Category.assoc, gemLift_projection, low j hj]
        exact RelCylinder.refl _ _
      · exact (value j hj).trans (congrFun (hz j) hj)
  · constructor
    · rintro ⟨g, hg⟩
      have he (k) (v : (U).grade k) : stageCoord M s t x p hp k v = g.map k v :=
        funext (hg ⟨k, v⟩)
      exact ⟨fun k a b => by rw [he, he, he, map_add],
        fun i k a => by rw [he, he, g.comm_sq]⟩
    · rintro ⟨ha, hs⟩
      exact ⟨⟨fun k => (AddMonoidHom.mk' (stageCoord M s t x p hp k) (ha k)).toZModLinearMap 2,
        hs⟩, fun _ _ => rfl⟩


/-- Choose a differential and its shifted representative together. For this
choice the whole composite is pointed null exactly when the given coordinates
respect the unstable module structure. -/
theorem exists_stage_test (p : X ⟶ gem (generatorDegree M (s+1) (s+t)))
    (hp : p.app _ x = gemPoint _) :
    ∃ (q : gem (generatorDegree M (s+1) (s+t)) ⟶ gem (generatorDegree M (s+2) (s+t)))
      (r : gem (generatorDegree M (s+1) (s+t+1)) ⟶ gem (generatorDegree M (s+2) (s+t+1))),
      MatrixAction (coverDegrees M (s+1)) (coverDegrees M (s+2)) (s+t)
        (kernelVectors M (s+1)) q ∧
      MatrixAction (coverDegrees M (s+1)) (coverDegrees M (s+2)) (s+t+1)
        (kernelVectors M (s+1)) r ∧
      UnitDescentPair (coverDegrees M (s+1)) (coverDegrees M (s+2)) (s+t) q r ∧
      (RelCylinder (.ofSimplex x) (p ≫ q) (SSet.const (gemPoint _)) ↔
        StageCompatible M s t x p hp) := by
  obtain ⟨A, hA⟩ := exists_point_evaluation x (coverDegrees M (s+1)) (s+t) p hp
    (pointedSquares_adem x)
  obtain ⟨q, r, hq, hg, hr, hd⟩ :=
    ReadsPoint.unitCoordinates hA (coverDegrees M (s+2)) (kernelVectors M (s+1))
  refine ⟨_, _, hg, hr, .mk ?_, ?_⟩
  · intro j
    rw [gemLift_projection, gemLift_projection]
    exact hd j
  · exact stage_null_iff M s t x p hp A hA q (fun j => (hq j).point)
      (fun j => (hq j).low) (fun j => (hq j).value)

end HigherToposTheory.WielandTower
