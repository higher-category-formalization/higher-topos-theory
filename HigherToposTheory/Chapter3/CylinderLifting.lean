module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import all HigherToposTheory.Chapter3.MarkedInducedPrism
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Lifting cylinders through Cartesian and coCartesian fibrations

A Cartesian fibration `p : Y ⟶ X` lifts every cylinder `Δ¹ × A ⟶ X` from a lift of its end at
`1` (`exists_leftCylinderLift_one_of_isCartesianFibration`). Dually, a coCartesian fibration
lifts every cylinder from a lift of its end at `0`
(`exists_leftCylinderLift_zero_of_isCocartesianFibration`).

The Cartesian case is
[HTT Proposition 3.1.1.6, printed p. 149](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=167)
for the map `A♭ × {1}♯ ⊆ A♭ × (Δ¹)♯`, which is marked anodyne by HTT Proposition 3.1.2.3
(`MarkedSSet.markedAnodyne_whiskerRight`) applied to `{1}♯ ⊆ (Δ¹)♯`. The coCartesian case
passes to opposites along the shared reversal `cylinderReverse` of the cylinder.

The argument follows the private Cartesian cylinder lift in `HigherToposTheory.Chapter4.SmoothMaps`,
which treats the case where the map on the end of the cylinder is an identity. The cylinder
here is `Δ¹ × A`, with endpoints `leftCylinderEndpoint`, as in the Book collapse
`coneCylinderCollapse`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

/-- The inclusion `{1} × A ⊆ Δ¹ × A` factors through the projection to `A`. -/
private theorem terminalEndpoint_whiskerRight (A : SSet.{u}) :
    terminalEndpoint.{u}.ι ▷ A = snd _ A ≫ leftCylinderEndpoint 1 A := by
  let e : (Δ[0] : SSet.{u}) ≅ (terminalEndpoint : SSet.{u}) :=
    stdSimplex.faceSingletonIso (1 : Fin 2)
  have hι : terminalEndpoint.{u}.ι = toPoint _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    have he : e.hom ≫ terminalEndpoint.ι = stdSimplex.δ (0 : Fin 2) :=
      stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ
    rw [← stdSimplex.δ_zero_eq_const, ← he, stdSimplex.isTerminalObj₀.hom_ext (toPoint _) e.inv,
      e.inv_hom_id_assoc]
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, hι, SSet.comp_const, Category.assoc, leftCylinderEndpoint, lift_fst,
      SSet.comp_const, SSet.comp_const]
  · rw [whiskerRight_snd, Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id]

/-- A Cartesian fibration lifts the cylinder `Δ¹ × A` from a lift of its end at `1`
(HTT Proposition 3.1.1.6 for `A♭ × {1}♯ ⊆ A♭ × (Δ¹)♯`, marked anodyne by HTT
Proposition 3.1.2.3). -/
theorem exists_leftCylinderLift_one_of_isCartesianFibration {A Y X : SSet.{u}}
    {p : Y ⟶ X} (hp : IsCartesianFibration p) (a : A ⟶ Y) (b : (Δ[1] : SSet.{u}) ⊗ A ⟶ X)
    (h : leftCylinderEndpoint 1 A ≫ b = a ≫ p) :
    ∃ l : (Δ[1] : SSet.{u}) ⊗ A ⟶ Y, leftCylinderEndpoint 1 A ≫ l = a ∧ l ≫ p = b := by
  let top : MarkedSSet.sharp.obj (terminalEndpoint : SSet.{u}) ⊗ MarkedSSet.flat.obj A ⟶
      MarkedSSet.natural p hp :=
    snd _ _ ≫ (MarkedSSet.flatHomEquiv A (MarkedSSet.natural p hp)).symm a
  let bot : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj A ⟶
      MarkedSSet.sharp.obj X :=
    (MarkedSSet.sharpHomEquiv _ X).symm b
  have hw : (snd _ A ≫ a) ≫ p = (terminalEndpoint.ι ▷ A) ≫ b := by
    rw [terminalEndpoint_whiskerRight, Category.assoc, Category.assoc, h]
  have sq : CommSq top (MarkedSSet.terminalEndpointInclusion ▷ MarkedSSet.flat.obj A)
      (MarkedSSet.naturalHom p hp) bot := ⟨MarkedSSet.hom_ext hw⟩
  have hl := MarkedSSet.rlp_markedAnodyne_naturalHom hp _
    (MarkedSSet.markedAnodyne_whiskerRight MarkedSSet.markedAnodyne_terminalEndpoint
      (MarkedSSet.flat.obj A))
  let l : (Δ[1] : SSet.{u}) ⊗ A ⟶ Y := sq.lift.hom
  have hfac : (terminalEndpoint.ι ▷ A) ≫ l = snd _ A ≫ a :=
    congrArg MarkedSSet.Hom.hom sq.fac_left
  refine ⟨l, ?_, congrArg MarkedSSet.Hom.hom sq.fac_right⟩
  rw [terminalEndpoint_whiskerRight, Category.assoc] at hfac
  let t : A ⟶ (terminalEndpoint : SSet.{u}) ⊗ A :=
    lift (toPoint A ≫ (stdSimplex.faceSingletonIso.{u} (1 : Fin 2)).hom) (𝟙 A)
  have ht : t ≫ snd _ A = 𝟙 A := lift_snd _ _
  have := t ≫= hfac
  rwa [← Category.assoc, ht, Category.id_comp, ← Category.assoc, ht, Category.id_comp] at this

/-- A coCartesian fibration lifts the cylinder `Δ¹ × A` from a lift of its end at `0`. This is
the dual of `exists_leftCylinderLift_one_of_isCartesianFibration` (HTT Propositions 3.1.1.6
and 3.1.2.3 for the opposite Cartesian fibration). -/
theorem exists_leftCylinderLift_zero_of_isCocartesianFibration {A Y X : SSet.{u}}
    {q : Y ⟶ X} (hq : IsCocartesianFibration q) (a : A ⟶ Y) (b : (Δ[1] : SSet.{u}) ⊗ A ⟶ X)
    (h : leftCylinderEndpoint 0 A ≫ b = a ≫ q) :
    ∃ l : (Δ[1] : SSet.{u}) ⊗ A ⟶ Y, leftCylinderEndpoint 0 A ≫ l = a ∧ l ≫ q = b := by
  let r := LeanFormalizations.Quasicategories.cylinderReverse A
  have hr : leftCylinderEndpoint 1 (SSet.opFunctor.obj A) ≫ r.hom =
      SSet.opFunctor.map (leftCylinderEndpoint 0 A) :=
    LeanFormalizations.Quasicategories.cylinderReverse_hom_endpoint 1 A
  obtain ⟨l, hl, hlq⟩ := exists_leftCylinderLift_one_of_isCartesianFibration hq
    (SSet.opFunctor.map a) (r.hom ≫ SSet.opFunctor.map b) (by
      rw [← Category.assoc, hr, ← Functor.map_comp, h, Functor.map_comp])
  let G := SSet.opEquivalence.functor.preimage (r.inv ≫ l)
  have hG : SSet.opFunctor.map G = r.inv ≫ l := SSet.opEquivalence.functor.map_preimage _
  refine ⟨G, SSet.opEquivalence.functor.map_injective ?_,
    SSet.opEquivalence.functor.map_injective ?_⟩
  · change SSet.opFunctor.map (leftCylinderEndpoint 0 A ≫ G) = SSet.opFunctor.map a
    rw [Functor.map_comp, hG, ← hr, Category.assoc, r.hom_inv_id_assoc, hl]
  · change SSet.opFunctor.map (G ≫ q) = SSet.opFunctor.map b
    rw [Functor.map_comp, hG, Category.assoc, hlq, r.inv_hom_id_assoc]

end

end HigherToposTheory
