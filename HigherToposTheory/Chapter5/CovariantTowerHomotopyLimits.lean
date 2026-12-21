module

public import HigherToposTheory.Chapter2.CovariantModelCategory
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Homotopy inverse limits in the covariant model structure

[HTT Lemma 5.3.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=416)
(April 2017, printed p. 398). The ordinary inverse limit of a tower of
left fibrations over an arbitrary base computes the covariant homotopy
inverse limit. Both the replacement and the comparison use literal
maps of towers in the slice.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => (Δ[0] : SSet)
private abbrev towerTransition (n : ℕ) : (op (n + 1) : ℕᵒᵖ) ⟶ op n :=
  (homOfLE (Nat.le_add_right n 1)).op

/-- Covariant fibrancy of the structure map at stage zero and of all
successive transition maps in the given tower. -/
structure IsCovariantFibrantTower {S : SSet.{u}} (F : ℕᵒᵖ ⥤ Over S) : Prop where
  zero : covariantHFibrations S (Over.mkIdTerminal.from (F.obj (op 0)))
  succ (n : ℕ) : covariantHFibrations S (F.map (homOfLE (Nat.le_add_right n 1)).op)

/-- Successively factor the map to the preceding replacement stage.
The resulting transformation is levelwise a covariant equivalence. -/
theorem exists_covariantFibrantTowerReplacement {S : SSet.{u}} (F : ℕᵒᵖ ⥤ Over S) :
    ∃ (G : ℕᵒᵖ ⥤ Over S) (g : F ⟶ G), IsCovariantFibrantTower G ∧
      ∀ n : ℕ, covariantHEquivalences S (g.app (op n)) := by
  obtain ⟨M, _, _, _, hW, hFib, _, _⟩ := exists_covariantModelCategory S
  let : ModelCategory (Over S) := M
  let start := factorizationData (trivialCofibrations (Over S)) (fibrations (Over S))
    (Over.mkIdTerminal.from (F.obj (op 0)))
  let stage (n : ℕ) := Σ G : Over S, {g : F.obj (op n) ⟶ G // weakEquivalences (Over S) g}
  let stageMap {n : ℕ} (G : stage n) : F.obj (op n) ⟶ G.1 := G.2.val
  let advance (n : ℕ) (Z : stage n) :=
    factorizationData (trivialCofibrations (Over S)) (fibrations (Over S))
      (F.map (towerTransition n) ≫ stageMap Z)
  let Z : ∀ n, stage n := Nat.rec
    ⟨start.Z, ⟨start.i, start.hi.2⟩⟩
    (fun n Z ↦ ⟨(advance n Z).Z, ⟨(advance n Z).i, (advance n Z).hi.2⟩⟩)
  let arrow (n : ℕ) : (Z (n + 1)).1 ⟶ (Z n).1 := (advance n (Z n)).p
  let G := Functor.ofOpSequence (X := fun n ↦ (Z n).1) arrow
  have hmap (n : ℕ) : stageMap (Z (n + 1)) = (advance n (Z n)).i := by
    rfl
  let g : F ⟶ G := NatTrans.ofOpSequence (fun n ↦ stageMap (Z n)) (by
    intro n
    rw [Functor.ofOpSequence_map_homOfLE_succ, hmap]
    exact (advance n (Z n)).fac.symm)
  refine ⟨G, g, ⟨?_, fun n ↦ ?_⟩, fun n ↦ ?_⟩
  · have hz : Over.mkIdTerminal.from (G.obj (op 0)) = start.p :=
      (Over.mkIdTerminal (X := S)).hom_ext _ _
    rw [← hFib, hz]
    exact start.hp
  · rw [← hFib, Functor.ofOpSequence_map_homOfLE_succ]
    exact (advance n (Z n)).hp
  · rw [← hW]
    exact (Z n).2.property

private theorem leftFibrations_obj_of_tower {S : SSet.{u}} (F : ℕᵒᵖ ⥤ Over S)
    (h₀ : leftFibrations (F.obj (op 0)).hom)
    (h : ∀ n : ℕ, leftFibrations (F.map (towerTransition n)).left) (n : ℕ) :
    leftFibrations (F.obj (op n)).hom := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [← Over.w (F.map (towerTransition n))]
    exact leftFibrations.comp_mem _ _ (h n) ih

/-- The original limit in the slice is left fibered over the original base.
A lift is a compatible family of lifts in the original tower. -/
theorem leftFibrations_limit_of_tower {S : SSet.{u}} (F : ℕᵒᵖ ⥤ Over S)
    (h₀ : leftFibrations (F.obj (op 0)).hom)
    (h : ∀ n : ℕ, leftFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op).left) :
    leftFibrations (limit F).hom := by
  let : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  let U := Over.forget S
  let hc := isLimitOfPreserves U (limit.isLimit F)
  intro A B i hi
  constructor
  intro a b sq
  let aₙ (n : ℕ) := a ≫ (limit.π F (op n)).left
  let W (n : ℕ) :=
    { l : B ⟶ (F.obj (op n)).left // i ≫ l = aₙ n ∧ l ≫ (F.obj (op n)).hom = b }
  let sq₀ : CommSq (aₙ 0) i (F.obj (op 0)).hom b :=
    ⟨by dsimp only [aₙ]; rw [Category.assoc, Over.w, sq.w]⟩
  let : HasLiftingProperty i (F.obj (op 0)).hom := h₀ _ hi
  let first : W 0 := ⟨sq₀.lift, sq₀.fac_left, sq₀.fac_right⟩
  let next (n : ℕ) (w : W n) :
      { r : W (n + 1) // r.val ≫ (F.map (towerTransition n)).left = w.val } := by
    let p := F.map (towerTransition n)
    have hs : CommSq (aₙ (n + 1)) i p.left w.val := ⟨by
      rw [w.property.1]
      dsimp only [aₙ, p]
      rw [Category.assoc, ← Over.comp_left, limit.w]⟩
    let : HasLiftingProperty i p.left := h n _ hi
    refine ⟨⟨hs.lift, hs.fac_left, ?_⟩, hs.fac_right⟩
    rw [← Over.w p, ← Category.assoc, hs.fac_right, w.property.2]
  let l : ∀ n, W n := Nat.rec first (fun n w ↦ (next n w).val)
  let d : Cone (F ⋙ U) := ⟨B, NatTrans.ofOpSequence (fun n ↦ (l n).val) (by
    intro n
    change 𝟙 B ≫ (l n).val = (l (n + 1)).val ≫ (F.map (towerTransition n)).left
    rw [Category.id_comp]
    exact (next n (l n)).property.symm)⟩
  refine ⟨⟨{ l := hc.lift d, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply hc.hom_ext
    intro n
    change (i ≫ hc.lift d) ≫ (limit.π F n).left = a ≫ (limit.π F n).left
    rw [Category.assoc, show hc.lift d ≫ (limit.π F n).left = d.π.app n from hc.fac d n]
    exact (l n.unop).property.1
  · rw [← Over.w (limit.π F (op 0)), ← Category.assoc,
      show hc.lift d ≫ (limit.π F (op 0)).left = d.π.app (op 0) from hc.fac d (op 0)]
    exact (l 0).property.2

private abbrev vertexFiber {S : SSet.{u}} (s : P ⟶ S) :=
  Over.pullback s ⋙ Over.forget P

private theorem vertexFiber_map_leftFibrations {S : SSet.{u}} (s : P ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) (hf : leftFibrations f.left) :
    leftFibrations ((vertexFiber s).map f) := by
  have hs : IsPullback ((Over.pullback s).map f).left (pullback.fst X.hom s)
      (pullback.fst Y.hom s) f.left := by
    have h : IsPullback (((Over.pullback s).map f).left ≫ pullback.snd Y.hom s)
        (pullback.fst X.hom s) s (f.left ≫ Y.hom) := by
      simpa [Over.pullback_map_left] using (IsPullback.of_hasPullback X.hom s).flip
    exact h.of_right (by simp [Over.pullback_map_left]) (IsPullback.of_hasPullback Y.hom s).flip
  exact leftFibrations.of_isPullback hs.flip hf

private theorem geometric_vertexFiber_limMap {S : SSet.{u}} {F G : ℕᵒᵖ ⥤ Over S}
    (f : F ⟶ G) (s : P ⟶ S)
    (hF₀ : leftFibrations (F.obj (op 0)).hom) (hF : ∀ n : ℕ, leftFibrations (F.map (towerTransition n)).left)
    (hG₀ : leftFibrations (G.obj (op 0)).hom) (hG : ∀ n : ℕ, leftFibrations (G.map (towerTransition n)).left)
    (hf : ∀ n : ℕ, covariantHEquivalences S (f.app (op n))) :
    simplicialGeometricWeakEquivalences ((vertexFiber s).map (limMap f)) := by
  let : IsConnected ℕᵒᵖ := IsCofiltered.isConnected _
  let U := vertexFiber s
  let eF := preservesLimitIso U F
  let eG := preservesLimitIso U G
  let g := Functor.whiskerRight f U
  let : (P : SSet.{u}).KanComplex := kanComplex_standardPoint
  have kF (n : ℕ) : ((F ⋙ U).obj (op n)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (leftFibrations_obj_of_tower F hF₀ hF n) s
  have kG (n : ℕ) : ((G ⋙ U).obj (op n)).KanComplex :=
    kanComplex_pullback_of_leftFibrations _ (leftFibrations_obj_of_tower G hG₀ hG n) s
  have tF (n : ℕ) : Fibration ((F ⋙ U).map (towerTransition n)) := by
    let := kF n
    exact fibration_of_leftFibrations_of_kanComplex _ (vertexFiber_map_leftFibrations s _ (hF n))
  have tG (n : ℕ) : Fibration ((G ⋙ U).map (towerTransition n)) := by
    let := kG n
    exact fibration_of_leftFibrations_of_kanComplex _ (vertexFiber_map_leftFibrations s _ (hG n))
  have hg (n : ℕ) : HasSimplicialHomotopyInverse (g.app (op n)) := by
    let := kF n
    let := kG n
    have hs := (covariantHEquivalences_iff_geometric_vertexFibres (f.app (op n))
      (leftFibrations_obj_of_tower F hF₀ hF n) (leftFibrations_obj_of_tower G hG₀ hG n)).1 (hf n) s
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hs)
  have hlim := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_limMap_of_kanTowers g kF kG tF tG hg)
  have hcomp : U.map (limMap f) ≫ eG.hom = eF.hom ≫ limMap g :=
    (preservesLimitNatIso U).hom.naturality f
  change simplicialGeometricWeakEquivalences (U.map (limMap f))
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (U.map (limMap f)) eG.hom,
    hcomp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso eF.hom) hlim

/-- **HTT Lemma 5.3.4.11.** For any levelwise covariant equivalence from a
tower of left fibrations to a covariantly fibrant tower over the same base,
the actual induced map of strict inverse limits is a covariant equivalence.
Thus the original strict inverse limit computes the homotopy inverse limit.
A fibrant replacement with these hypotheses is supplied by
`exists_covariantFibrantTowerReplacement`. -/
theorem covariantHEquivalences_limMap_of_leftFibrationTower {S : SSet.{u}}
    {F G : ℕᵒᵖ ⥤ Over S} (f : F ⟶ G)
    (hF₀ : leftFibrations (F.obj (op 0)).hom)
    (hF : ∀ n : ℕ, leftFibrations (F.map (homOfLE (Nat.le_add_right n 1)).op).left)
    (hG : IsCovariantFibrantTower G)
    (hf : ∀ n : ℕ, covariantHEquivalences S (f.app (op n))) :
    covariantHEquivalences S (limMap f) := by
  have hG₀ := (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_hom_of_covariantHFibrations _ hG.zero)
  have hGt (n : ℕ) := (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_of_covariantHFibrations (hG.succ n))
  exact (covariantHEquivalences_iff_geometric_vertexFibres (limMap f)
    (leftFibrations_limit_of_tower F hF₀ hF) (leftFibrations_limit_of_tower G hG₀ hGt)).2
    (fun s ↦ geometric_vertexFiber_limMap f s hF₀ hF hG₀ hGt hf)

end

end HigherToposTheory
