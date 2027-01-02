/-
The comparison through the point in `isIso_of_contractible` and the proof of
`kanComplex_terminal` are adapted from `homotopyInverse_of_terminal_comparison` and the
private `kanComplex_terminal` in LeanFormalizations/Quasicategories/BasedKanMappingLoops.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.LeftFibrationTransport
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion

/-!
# Lemma 2.1.3.4 from the Kan criterion

[HTT Remark 2.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
(April 9, 2017, printed p. 68, PDF p. 86), first sentence, derives Lemma 2.1.3.4
from Proposition 2.1.3.1. Over contractible fibers each transport compares two Kan
complexes equivalent to a point, so it is invertible up to homotopy. We formalize
this deduction as a second proof of Lemma 2.1.3.4. It does not use the direct proof
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers`.

Let `p : S ⟶ T` be a left fibration whose strict fibers `S_t` over all vertices
are contractible.

1. Every transport `f_! : S_t ⟶ S_{t'}` is a map between contractible Kan
   complexes. Both are isomorphic to the point in `H`, so `f_!` is an isomorphism
   in `H`.
2. By Proposition 2.1.3.1, `p` is a Kan fibration.
3. A Kan fibration with contractible fibers is a trivial Kan fibration. The
   source leaves this step implicit. It is Lemma 2.1.3.4 for Kan fibrations, which
   are left fibrations by `kanFibrations_eq_left_inf_right`. So the deduction
   reduces the one-sided case of Lemma 2.1.3.4 to the Kan case. Step 3 is the
   shared `rlp_monomorphisms_of_fibration_of_trivial_vertexFibers`, which
   contracts the base simplex to its initial vertex as in the source proof of
   Lemma 2.1.3.4, with Kan lifts in place of its horn filling. Given a boundary
   square over a simplex `g : Δ[n] ⟶ T`, the contraction of `Δ[n]` lifts to a
   deformation of the pullback of `p` along `g`, which moves the boundary map
   into the fiber over the initial vertex. The fiber is contractible, so the
   moved map extends over `Δ[n]` there. A lift against the initial prism carries
   the extension back along the contraction.

Step 3 only lifts against anodyne extensions and uses the fiber over a single
vertex. It does not use the one-sided vertex-fiber criterion
`rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers` behind the direct
proof.

The deduction uses Proposition 2.1.3.1 only through its statement.
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion`
takes the implication (2) ⇒ (1) of Proposition 2.1.3.1 for `p` as a hypothesis.
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport`
supplies it from `fibration_iff_isIso_leftFibrationTransport_map_homMk`. In the
source, the proof of Proposition 2.1.3.1 appeals to Lemma 2.1.3.4. Likewise, the
Book's Proposition 2.1.3.1 comes from the shared
`fibration_iff_edgeTransport_homotopyInverse`, whose proof applies the
vertex-fiber criterion to the cotensor comparison of a left fibration. So the
second proof is independent of the direct proof only relative to Proposition
2.1.3.1, as in the remark.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet (Edge yonedaEquiv)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Maps between contractible Kan complexes -/

/-- The terminal simplicial set is a Kan complex. -/
private theorem kanComplex_terminal : (⊤_ SSet.{u}).KanComplex := by
  change Fibration (terminal.from (⊤_ SSet.{u}))
  rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
  infer_instance

/-- Any morphism of `H` between contractible Kan complexes is an isomorphism:
both objects are isomorphic to the point. -/
private theorem isIso_of_contractible {A B : KanHomotopyCategory.{u}} (f : A ⟶ B)
    (hA : HasSimplicialHomotopyInverse (terminal.from A.obj))
    (hB : HasSimplicialHomotopyInverse (terminal.from B.obj)) : IsIso f := by
  let P : KanHomotopyCategory.{u} := ⟨⊤_ SSet.{u}, kanComplex_terminal⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep f
  let tB := classOf (X := B) (Y := P) (terminal.from B.obj)
  have : IsIso tB := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hB
  have : IsIso (classOf (X := A) (Y := B) f ≫ tB) := by
    rw [← classOf_comp, show f ≫ terminal.from B.obj = terminal.from A.obj from
      terminal.hom_ext _ _]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hA
  exact IsIso.of_isIso_comp_right (classOf (X := A) (Y := B) f) tB

/-! ### Kan fibrations with contractible fibers -/

/-- A Kan fibration whose strict fibers over all vertices are trivial Kan
fibrations over the point is a trivial Kan fibration. This is the shared
`rlp_monomorphisms_of_fibration_of_trivial_vertexFibers` in the Book's form. -/
private theorem trivialKanFibrations_of_fibration_of_trivial_vertexFibers
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v))) :
    trivialKanFibrations p := by
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  exact rlp_monomorphisms_of_fibration_of_trivial_vertexFibers p hv

/-! ### HTT Remark 2.1.3.5, first sentence -/

/-- If the strict fibers of a left fibration over all vertices are contractible,
then transport along every edge is an isomorphism in `H`. Both fibers are
isomorphic to the point in `H`. -/
theorem isIso_leftFibrationTransport_map_homMk_of_contractibleFibers {X S : SSet.{u}}
    (p : X ⟶ S) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ S, HasSimplicialHomotopyInverse (terminal.from (pullback p t)))
    {x y : S _⦋0⦌} (e : Edge x y) :
    IsIso ((leftFibrationTransport p hp).map (homMk e)) :=
  isIso_of_contractible _ (h (yonedaEquiv.symm x)) (h (yonedaEquiv.symm y))

/-- The deduction in the first sentence of HTT Remark 2.1.3.5, with Proposition
2.1.3.1 as a hypothesis. Let `p` be a left fibration whose strict fibers over all
vertices are contractible Kan complexes, and suppose that `p` is a Kan fibration as
soon as every transport is an isomorphism in `H`, the implication (2) ⇒ (1) of
Proposition 2.1.3.1. Then `p` is a trivial Kan fibration. Every transport is an
isomorphism in `H`, so `p` is a Kan fibration, and a Kan fibration with
contractible fibers is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion
    {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (criterion : (∀ {x y : T _⦋0⦌} (e : Edge x y),
      IsIso ((leftFibrationTransport p hp).map (homMk e))) → Fibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p := by
  have : Fibration p :=
    criterion (isIso_leftFibrationTransport_map_homMk_of_contractibleFibers p hp h)
  refine trivialKanFibrations_of_fibration_of_trivial_vertexFibers p fun t ↦ ?_
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (pullback p t).KanComplex :=
    kanComplex_pullback_of_leftFibrations p ((isLeftFibration_iff_leftFibrations p).1 hp) t
  obtain ⟨r, ⟨H⟩, ⟨K⟩⟩ := h t
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ r H K

/-- HTT Lemma 2.1.3.4 deduced from Proposition 2.1.3.1, as in the first sentence
of HTT Remark 2.1.3.5. A left fibration whose strict fibers over all vertices are
contractible Kan complexes is a trivial Kan fibration. Every transport is an
isomorphism in `H`, so the left fibration is a Kan fibration by Proposition
2.1.3.1. A Kan fibration with contractible fibers is a trivial Kan fibration.

This proof does not use the direct proof
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers`, but it is independent
of it only relative to Proposition 2.1.3.1. Through the Book's Proposition 2.1.3.1 it
still reaches `rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers`, the
shared form of Lemma 2.1.3.4. Likewise, in the source the proof of Proposition 2.1.3.1
cites Lemma 2.1.3.4. -/
theorem trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport
    {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion p hp
    (fibration_iff_isIso_leftFibrationTransport_map_homMk p hp).2 h

end

end HigherToposTheory
