module

import HigherToposTheory.Chapter5.SectionTransportAlongDiagram

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.SectionTransportAlongDiagram

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev endpoint (i : Fin 2) : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)

private def cylinder : SSet.Homotopy (endpoint 0) (endpoint 1) :=
  simplicialHomotopyOfCylinder (CartesianMonoidalCategory.snd P I) (SSet.ι₀_snd P) (SSet.ι₁_snd P)

/-- The lifted section along the walking arrow starts and ends over distinct vertices. -/
theorem section_transport_walking_arrow :
    ∃ L : HigherToposTheory.SectionTransportLift (𝟙 P) (𝟙 I) cylinder (endpoint 0),
      endpoint 0 ≠ L.target.left ≫ pullback.fst (𝟙 I) (endpoint 1) := by
  have h : endpoint 0 ≫ 𝟙 I = 𝟙 P ≫ endpoint 0 := by simp
  obtain ⟨L⟩ := HigherToposTheory.exists_sectionTransportLift (leftFibrations.id_mem I) (endpoint 0) h
  refine ⟨L, ?_⟩
  have he : L.target.left ≫ pullback.fst (𝟙 I) (endpoint 1) = endpoint 1 := by
    have hw := pullback.condition (f := 𝟙 I) (g := endpoint 1)
    have hL : L.target.left ≫ pullback.snd (𝟙 I) (endpoint 1) = 𝟙 P := L.target.w
    rw [Category.comp_id] at hw
    rw [hw, ← Category.assoc, hL]
    exact Category.id_comp (endpoint 1)
  rw [he]
  intro hEq
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hEq))

end

end Examples.SectionTransportAlongDiagram
