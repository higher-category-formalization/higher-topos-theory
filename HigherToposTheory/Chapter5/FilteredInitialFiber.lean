module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.FilteredContractible
public import LeanFormalizations.Quasicategories.Cofinality
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.FilteredCartesianFibrationInitialFiber
import LeanFormalizations.Quasicategories.FilteredRightFibrationInitialFiber
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# The initial fiber of a filtered Cartesian fibration

[HTT Lemma 5.3.2.6, printed p. 392](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=410)
(April 9, 2017) proves weak contractibility of the fiber over an initial vertex by showing that:
1. for an initial object `b` of an ∞-category `B`, the inclusion `{b}ᵒᵖ ⊆ Bᵒᵖ` is cofinal
   (equivalently, `{b} ⊆ B` is left cofinal, and in fact left anodyne);
2. by Proposition 4.1.2.15, pulling back along any Cartesian fibration `p : E ⟶ B` yields a
   cofinal map `(E_b)ᵒᵖ ⟶ Eᵒᵖ` (equivalently, a left cofinal map `E_b ⟶ E`), which is therefore a
   weak homotopy equivalence `E_b ⟶ E` (Proposition 4.1.1.3(3));
3. hence `E_b` is weakly contractible if and only if `E` is weakly contractible, and in
   particular whenever `E` is filtered (or `κ`-filtered) by Lemma 5.3.1.20.

In fact, when `E` is `κ`-filtered, the strict fiber `E_b` is itself `κ`-filtered. The Kan
condition in the printed statement of Lemma 5.3.2.6 fails for general Cartesian fibrations, as
witnessed by the walking arrow over a point (and by non-constant moving Cartesian fibrations
over `Δ[1]`). Whenever the initial fiber is a Kan complex — in particular for right fibrations,
as used in Lemma 5.3.2.7 — weak contractibility upgrades to trivial Kan fibrancy of `E_b ⟶ ⊤`.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories (IsLeftCofinal)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The inclusion of an H-initial vertex into an ∞-category is left anodyne. -/
theorem isLeftAnodyne_const_of_isHInitial {B : SSet.{u}} [B.Quasicategory] {b : B _⦋0⦌}
    (hb : SimplicialMap.IsHInitial b) :
    IsLeftAnodyne (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) :=
  (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    ((SimplicialMap.isHInitial_iff_isInitial b).1 hb).leftAnodyneExtensions_point

/-- A vertex `b` of an ∞-category `B` is H-initial if and only if the vertex inclusion
`Δ[0] ⟶ B` at `b` is left cofinal. -/
theorem isLeftCofinal_const_iff_isHInitial {B : SSet.{u}} [B.Quasicategory] (b : B _⦋0⦌) :
    IsLeftCofinal (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ↔ SimplicialMap.IsHInitial b := by
  constructor
  · intro hlc
    rw [SimplicialMap.isHInitial_iff_isInitial,
      LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace]
    intro d
    have hwc : IsWeaklyContractible
        (pullback (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
          (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ B))) :=
      (isLeftCofinal_iff_isWeaklyContractible_pullback _).1 hlc d
    let e : pullback (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
          (simplicialOvercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ B)) ≅
        LeanFormalizations.Quasicategories.rightMappingSpace b d :=
      pullbackSymmetry _ _ ≪≫
        simplicialOvercategoryPullbackIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ B)
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
    have hwcR : IsWeaklyContractible
        (LeanFormalizations.Quasicategories.rightMappingSpace b d) :=
      (isWeaklyContractible_iff_of_iso e).1 hwc
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex b d
    rw [IsWeaklyContractible,
      simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations] at hwcR
    rwa [SSet.rlp_monomorphisms]
  · intro hb
    exact LeanFormalizations.Quasicategories.isLeftCofinal_of_leftAnodyne
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 (isLeftAnodyne_const_of_isHInitial hb))

/-- Step 1 of the proof of HTT Lemma 5.3.2.6: a vertex `b` of an ∞-category `B` is H-initial
if and only if `{b}ᵒᵖ ⟶ Bᵒᵖ` is cofinal. -/
theorem isCofinal_op_const_iff_isHInitial {B : SSet.{u}} [B.Quasicategory] (b : B _⦋0⦌) :
    IsCofinal (SSet.opFunctor.map (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) ↔
      SimplicialMap.IsHInitial b :=
  (isLeftCofinal_iff_isCofinal_opFunctor _).symm.trans (isLeftCofinal_const_iff_isHInitial b)

/-- Step 2 of the proof of HTT Lemma 5.3.2.6 (via Proposition 4.1.2.15): for any pullback square
representing the fiber of a Cartesian fibration `p : E ⟶ B` over an initial object `b` of an
∞-category `B`, the fiber inclusion `F ⟶ E` is left cofinal. -/
theorem isLeftCofinal_initialFiber_of_isPullback {F E B : SSet.{u}} [B.Quasicategory]
    {p : E ⟶ B} {b : B _⦋0⦌} {f : F ⟶ E} {p' : F ⟶ (Δ[0] : SSet.{u})}
    (sq : IsPullback f p' p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
    (hp : IsCartesianFibration p) (hb : SimplicialMap.IsHInitial b) :
    IsLeftCofinal f :=
  IsLeftCofinal.of_isPullback_isCartesianFibration sq.flip
    ((isLeftCofinal_const_iff_isHInitial b).2 hb) hp

/-- Opposite-cofinality form of Step 2 of the proof of HTT Lemma 5.3.2.6: for any pullback
square representing the fiber `F` of a Cartesian fibration `p : E ⟶ B` over an initial object
`b`, the opposite inclusion `Fᵒᵖ ⟶ Eᵒᵖ` is cofinal. -/
theorem isCofinal_op_initialFiber_of_isPullback {F E B : SSet.{u}} [B.Quasicategory]
    {p : E ⟶ B} {b : B _⦋0⦌} {f : F ⟶ E} {p' : F ⟶ (Δ[0] : SSet.{u})}
    (sq : IsPullback f p' p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
    (hp : IsCartesianFibration p) (hb : SimplicialMap.IsHInitial b) :
    IsCofinal (SSet.opFunctor.map f) :=
  (isLeftCofinal_iff_isCofinal_opFunctor f).1
    (isLeftCofinal_initialFiber_of_isPullback sq hp hb)

/-- The inclusion of any pullback model of the initial fiber of a Cartesian fibration over an
∞-category is a geometric weak homotopy equivalence (HTT Lemma 5.3.2.6 proof). -/
theorem simplicialGeometricWeakEquivalences_initialFiber_of_isPullback {F E B : SSet.{u}}
    [B.Quasicategory] {p : E ⟶ B} {b : B _⦋0⦌} {f : F ⟶ E} {p' : F ⟶ (Δ[0] : SSet.{u})}
    (sq : IsPullback f p' p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
    (hp : IsCartesianFibration p) (hb : SimplicialMap.IsHInitial b) :
    simplicialGeometricWeakEquivalences f :=
  (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).1
    (simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_op_initialFiber_of_isPullback sq hp hb))

/-- Chosen-pullback form of `isLeftCofinal_initialFiber_of_isPullback`: the strict initial-fiber
inclusion `E_b ⟶ E` of a Cartesian fibration over an ∞-category is left cofinal. -/
theorem isLeftCofinal_initialFiberInclusion_of_isCartesianFibration {E B : SSet.{u}}
    [B.Quasicategory] (p : E ⟶ B) (hp : IsCartesianFibration p) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsLeftCofinal (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
  isLeftCofinal_initialFiber_of_isPullback (IsPullback.of_hasPullback p (SSet.const b)) hp hb

/-- Chosen-pullback form of `isCofinal_op_initialFiber_of_isPullback`: `(E_b)ᵒᵖ ⟶ Eᵒᵖ` is
cofinal. -/
theorem isCofinal_op_initialFiberInclusion_of_isCartesianFibration {E B : SSet.{u}}
    [B.Quasicategory] (p : E ⟶ B) (hp : IsCartesianFibration p) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsCofinal (SSet.opFunctor.map (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) :=
  isCofinal_op_initialFiber_of_isPullback (IsPullback.of_hasPullback p (SSet.const b)) hp hb

/-- Chosen-pullback form of `simplicialGeometricWeakEquivalences_initialFiber_of_isPullback`:
the strict initial-fiber inclusion `E_b ⟶ E` of a Cartesian fibration over an ∞-category is a
weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_initialFiberInclusion_of_isCartesianFibration
    {E B : SSet.{u}} [B.Quasicategory] (p : E ⟶ B) (hp : IsCartesianFibration p) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    simplicialGeometricWeakEquivalences (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
  simplicialGeometricWeakEquivalences_initialFiber_of_isPullback
    (IsPullback.of_hasPullback p (SSet.const b)) hp hb

/-- For any Cartesian fibration `p : E ⟶ B` over an ∞-category `B` with initial object `b`, any
pullback fiber `F` over `b` is weakly contractible if and only if the total space `E` is weakly
contractible (without assuming `E` is filtered). -/
theorem isWeaklyContractible_initialFiber_iff_of_isPullback {F E B : SSet.{u}} [B.Quasicategory]
    {p : E ⟶ B} {b : B _⦋0⦌} {f : F ⟶ E} {p' : F ⟶ (Δ[0] : SSet.{u})}
    (sq : IsPullback f p' p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))
    (hp : IsCartesianFibration p) (hb : SimplicialMap.IsHInitial b) :
    IsWeaklyContractible F ↔ IsWeaklyContractible E :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_initialFiber_of_isPullback sq hp hb)

/-- Chosen-pullback form of `isWeaklyContractible_initialFiber_iff_of_isPullback`: the strict
fiber over an initial object of a Cartesian fibration over an ∞-category is weakly contractible
if and only if the total space is weakly contractible. -/
theorem isWeaklyContractible_initialFiber_iff_of_isCartesianFibration {E B : SSet.{u}}
    [B.Quasicategory] (p : E ⟶ B) (hp : IsCartesianFibration p) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) ↔
      IsWeaklyContractible E :=
  isWeaklyContractible_initialFiber_iff_of_isPullback
    (IsPullback.of_hasPullback p (SSet.const b)) hp hb

/-- The actual fiber over a Book initial vertex of a Cartesian fibration with
`κ`-filtered total space is `κ`-filtered. -/
theorem isKappaFiltered_initialFiber_of_isCartesianFibration
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : IsCartesianFibration p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsKappaFiltered (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) κ :=
  (isKappaFiltered_iff_shared _ κ).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_initialFiber_of_cartesianFibrations
      p ((isCartesianFibration_iff_shared p).1 hp) ((isKappaFiltered_iff_shared E κ).1 hE)
      b ((SimplicialMap.isHInitial_iff_isInitial b).1 hb))

/-- The weak contractibility conclusion of the proof of HTT Lemma 5.3.2.6,
with a `κ`-filtered total space for any regular `κ`. -/
theorem isWeaklyContractible_initialFiber_of_isCartesianFibration
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : IsCartesianFibration p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
  (isWeaklyContractible_initialFiber_iff_of_isCartesianFibration p hp b hb).2 hE.isWeaklyContractible

/-- Direct `IsFiltered` specialization (`κ = ℵ₀`) of the weak contractibility conclusion of
HTT Lemma 5.3.2.6, following the printed proof via Proposition 4.1.2.15 and Lemma 5.3.1.20. -/
theorem isWeaklyContractible_initialFiber_of_isCartesianFibration_of_isFiltered
    {E B : SSet.{u}} [B.Quasicategory] (p : E ⟶ B) (hp : IsCartesianFibration p)
    (hE : IsFiltered E) (b : B _⦋0⦌) (hb : SimplicialMap.IsHInitial b) :
    IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) :=
  isWeaklyContractible_initialFiber_of_isCartesianFibration p hp hE b hb

/-- Whenever the initial fiber of a Cartesian fibration with weakly contractible total space
(in particular, filtered or `κ`-filtered) happens to be a Kan complex, its terminal map is a
trivial Kan fibration, i.e., it is a contractible Kan complex. This holds even when `p` is not
a right fibration. -/
theorem trivialKanFibrations_initialFiber_of_isCartesianFibration_of_kanComplex
    {E B : SSet.{u}} [B.Quasicategory] (p : E ⟶ B) (hp : IsCartesianFibration p)
    (hE : IsWeaklyContractible E) (b : B _⦋0⦌) (hb : SimplicialMap.IsHInitial b)
    [(pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex] :
    trivialKanFibrations (terminal.from (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) :=
  (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _).1
    ((isWeaklyContractible_initialFiber_iff_of_isCartesianFibration p hp b hb).2 hE)

/-- The initial fiber of a right fibration with `κ`-filtered total space is a
weakly contractible Kan complex, the specialization used in HTT Lemma 5.3.2.7. -/
theorem kanComplex_and_isWeaklyContractible_initialFiber_of_isRightFibration
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : IsRightFibration p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌)
    (hb : SimplicialMap.IsHInitial b) :
    (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex ∧
      IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) := by
  let F := pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  have hKan : F.KanComplex :=
    ((isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber p).1 hp).2 b
  refine ⟨hKan, (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations F).2 ?_⟩
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  exact LeanFormalizations.Quasicategories.rlp_monomorphisms_initialFiber_of_isKappaFiltered
    p ((isRightFibration_iff_rightFibrations p).1 hp) ((isKappaFiltered_iff_shared E κ).1 hE)
    b ((SimplicialMap.isHInitial_iff_isInitial b).1 hb)

/-- A filtered Cartesian fibration can have a non-Kan fiber over a Book
initial object. The shared witness is the walking arrow over the point. -/
theorem exists_isKappaFiltered_isCartesianFibration_initialFiber_not_kanComplex
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ∃ (E B : SSet.{u}) (p : E ⟶ B) (b : B _⦋0⦌),
      B.Quasicategory ∧ IsCartesianFibration p ∧ IsKappaFiltered E κ ∧ SimplicialMap.IsHInitial b ∧
        ¬ (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex := by
  obtain ⟨(E : SSet.{u}), B, p, b, hB, hp, hE, hb, hNotKan⟩ :=
    LeanFormalizations.Quasicategories.exists_filtered_cartesianFibration_initialFiber_not_kanComplex hκ
  let : B.Quasicategory := hB
  exact ⟨E, B, p, b, hB, (isCartesianFibration_iff_shared p).2 hp,
    (isKappaFiltered_iff_shared E κ).2 hE, (SimplicialMap.isHInitial_iff_isInitial b).2 hb, hNotKan⟩

end HigherToposTheory
