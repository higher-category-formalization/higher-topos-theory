module

import HigherToposTheory.Chapter6.LTopProducts
import HigherToposTheory.Chapter6.LTopPullbackTopoi
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import all HigherToposTheory.Chapter6.LTopLimits

/-!
# A pullback of distinct presheaf ∞-topoi (HTT Proposition 6.3.2.2)

For the presheaf ∞-topoi `P₀ = P(Δ⁰)`, `P₁ = P(Δ¹)` and `P₂ = P(Δ²)`, the projections
`p : P₀ × P₁ ⟶ P₀` and `q : P₀ × P₂ ⟶ P₀` are left exact and colimit-preserving, and `p` is a
categorical fibration. By HTT Proposition 6.3.2.2 the strict pullback `pullback p q` is an ∞-topos
and its projections are left exact and colimit-preserving. The cospan `p, q` is a diagram
`Λ²₂ ⟶ LTop`, lifting the cospan of `largeCatInfinityPullbackCone p q`. By HTT Proposition 6.3.2.3
(`admitsSmallLimitsOfSize_LTop`) it has a limit cone in `LTop`, and the inclusion `LTop ⊆ Cat̂∞`
carries that cone to a limit diagram in `largeCatInfinity` (`preservesSmallLimitsOfSize_LTop_ι`).
The lift of the cospan uses `largeCatInfinityPullbackCone_factors_LTop`, which is private in
`LTopLimits` and is reached by `import all`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.Examples.LTopPullbackTopoi

private abbrev P0 : SSet.{1} := printedPresheaves (Δ[0] : SSet.{0})
private abbrev P1 : SSet.{1} := printedPresheaves (Δ[1] : SSet.{0})
private abbrev P2 : SSet.{1} := printedPresheaves (Δ[2] : SSet.{0})

private abbrev family01 (i : Fin 2) : SSet.{1} :=
  match i with
  | 0 => P0
  | 1 => P1

private abbrev family02 (i : Fin 2) : SSet.{1} :=
  match i with
  | 0 => P0
  | 1 => P2

private theorem family01_quasicategory (i : Fin 2) : (family01 i).Quasicategory := by
  fin_cases i <;> infer_instance

private theorem family02_quasicategory (i : Fin 2) : (family02 i).Quasicategory := by
  fin_cases i <;> infer_instance

private theorem family01_topos (i : Fin 2) : IsInfinityTopos.{0, 1} (family01 i) := by
  fin_cases i
  · exact RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  · exact RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[1] : SSet.{0})

private theorem family02_topos (i : Fin 2) : IsInfinityTopos.{0, 1} (family02 i) := by
  fin_cases i
  · exact RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  · exact RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[2] : SSet.{0})

private abbrev Prod01 : SSet.{1} := ∏ᶜ (fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
private abbrev Prod02 : SSet.{1} := ∏ᶜ (fun j : ULift.{1} (Fin 2) ↦ family02 j.down)

private theorem pi_proj_zero_categoricalFibration {F : ULift.{1} (Fin 2) → SSet.{1}}
    (hF : ∀ j, (F j).Quasicategory) :
    SSet.categoricalFibrations (Pi.π F (ULift.up 0)) := by
  let : (∏ᶜ F).Quasicategory := quasicategory_pi_of_factors hF
  let : (F (ULift.up 0)).Quasicategory := hF (ULift.up 0)
  let : (F (ULift.up 1)).Quasicategory := hF (ULift.up 1)
  have hpb : IsPullback (Pi.π F (ULift.up 0)) (Pi.π F (ULift.up 1))
      (terminal.from (F (ULift.up 0))) (terminal.from (F (ULift.up 1))) := by
    apply IsPullback.mk' (terminal.hom_ext _ _)
    · intro U a b h₀ h₁
      apply Limits.Pi.hom_ext
      rintro ⟨j⟩
      fin_cases j
      · exact h₀
      · exact h₁
    · intro U a b _
      let g : ∀ j : ULift.{1} (Fin 2), U ⟶ F j := fun ⟨j⟩ ↦
        match j with
        | 0 => a
        | 1 => b
      refine ⟨Pi.lift g, by simp [g], by simp [g]⟩
  exact (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (quasicategoryIsofibrations.of_isPullback hpb.flip
      (SSet.quasicategoryIsofibrations_terminal_from (F (ULift.up 1))))

/-- The strict pullback of `P(Δ⁰) × P(Δ¹) ⟶ P(Δ⁰)` and `P(Δ⁰) × P(Δ²) ⟶ P(Δ⁰)` is an ∞-topos, and
its two projections are left exact and colimit-preserving. -/
example :
    let p : Prod01 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
    let q : Prod02 ⟶ P0 := Pi.π (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
    IsInfinityTopos.{0, 1} (pullback p q) ∧
      IsLTopMorphism.{0} (pullback.fst p q) ∧ IsLTopMorphism.{0} (pullback.snd p q) := by
  intro p q
  let : Prod01.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)
  let : Prod02.Quasicategory :=
    quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)
  have hp : SSet.categoricalFibrations p :=
    pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)
  have hX : IsInfinityTopos.{0, 1} Prod01 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
      (fun j ↦ family01_topos j.down)
  have hB : IsInfinityTopos.{0, 1} Prod02 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family02 j.down)
      (fun j ↦ family02_topos j.down)
  have hY : IsInfinityTopos.{0, 1} P0 :=
    RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  have hpL : IsLTopMorphism.{0} p :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
  have hqL : IsLTopMorphism.{0} q :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
  exact ⟨isInfinityTopos_pullback_topos p q hp hX hB hY hpL hqL,
    isLTopMorphism_pullback_legs p q hp hX hB hpL hqL⟩

private theorem small_horn22 : FunctorToTypes.Small.{0} (Λ[2, 2] : SSet.{2}) := by
  rintro ⟨d⟩
  have h : Function.Injective (((Λ[2, 2] : (Δ[2] : SSet.{2}).Subcomplex).ι).app (Opposite.op d)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let : Finite ((Δ[2] : SSet.{2}).obj (Opposite.op d)) := inferInstance
  let : Finite ((Λ[2, 2] : SSet.{2}).obj (Opposite.op d)) := Finite.of_injective _ h
  infer_instance

private abbrev SX : SmallQuasicategory.{1} :=
  ⟨Prod01, quasicategory_pi_of_factors (fun j ↦ family01_quasicategory j.down)⟩
private abbrev SB : SmallQuasicategory.{1} :=
  ⟨Prod02, quasicategory_pi_of_factors (fun j ↦ family02_quasicategory j.down)⟩
private abbrev SY : SmallQuasicategory.{1} := ⟨P0, inferInstance⟩

/-- The projection `P(Δ⁰) × P(Δ¹) ⟶ P(Δ⁰)`. -/
private abbrev proj01 : SX.1 ⟶ SY.1 :=
  Pi.π (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
/-- The projection `P(Δ⁰) × P(Δ²) ⟶ P(Δ⁰)`. -/
private abbrev proj02 : SB.1 ⟶ SY.1 :=
  Pi.π (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)

private theorem proj01_categoricalFibration : SSet.categoricalFibrations proj01 :=
  pi_proj_zero_categoricalFibration (fun j ↦ family01_quasicategory j.down)

/-- **HTT Proposition 6.3.2.3 on a concrete cospan.** The cospan
`P(Δ⁰) × P(Δ¹) ⟶ P(Δ⁰) ⟵ P(Δ⁰) × P(Δ²)` of projections is a diagram `d : Λ²₂ ⟶ LTop` whose image
in `Cat̂∞` is the cospan of `largeCatInfinityPullbackCone`. The limit cone `c` of `d` chosen by
`admitsSmallLimitsOfSize_LTop` is a limit diagram in `LTop`, and its image `c ≫ LTop.ι` under the
inclusion is a limit diagram in `largeCatInfinity` (`preservesSmallLimitsOfSize_LTop_ι`). -/
example :
    ∃ d : (Λ[2, 2] : SSet.{2}) ⟶ LTop.{0},
      d ≫ LTop.{0}.ι = simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{2}) ≫
        largeCatInfinityPullbackCone proj01 proj02 proj01_categoricalFibration ∧
      ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{2}) ⟶ LTop.{0},
        simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{2}) ≫ c = d ∧ IsLimitDiagram c ∧
          IsLimitDiagram (c ≫ LTop.{0}.ι) := by
  have hX : IsInfinityTopos.{0, 1} SX.1 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family01 j.down)
      (fun j ↦ family01_topos j.down)
  have hB : IsInfinityTopos.{0, 1} SB.1 :=
    isInfinityTopos_pi (X := fun j : ULift.{1} (Fin 2) ↦ family02 j.down)
      (fun j ↦ family02_topos j.down)
  have hY : IsInfinityTopos.{0, 1} SY.1 :=
    RTopPullbacks.isInfinityTopos_printedPresheaves (Δ[0] : SSet.{0})
  have hpL : IsLTopMorphism.{0} proj01 :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family01 j.down) (ULift.up 0)
  have hqL : IsLTopMorphism.{0} proj02 :=
    isLTopMorphism_pi_proj (fun j : ULift.{1} (Fin 2) ↦ family02 j.down) (ULift.up 0)
  obtain ⟨qL, hqLι, -⟩ := largeCatInfinityPullbackCone_factors_LTop pullbackToposHypothesis
    hX hB hY proj01 proj02 proj01_categoricalFibration hpL hqL
  have : FunctorToTypes.Small.{0} (Λ[2, 2] : SSet.{2}) := small_horn22
  have : FunctorToTypes.Small.{0} ((𝟭 SSet.{2}).obj (Λ[2, 2] : SSet.{2})) := small_horn22
  let d := simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{2}) ≫ qL
  obtain ⟨c, hc, hLim⟩ := admitsSmallLimitsOfSize_LTop.{0} d
  exact ⟨d, by simp only [d, Category.assoc, hqLι], c, hc, hLim,
    preservesSmallLimitsOfSize_LTop_ι.{0} c hLim⟩

/-- HTT Proposition 6.3.2.3 at the smallest universe: `LTop.{0}` admits all small limits, and the
inclusion into `Cat̂∞` preserves them. -/
example : AdmitsSmallLimitsOfSize.{0, 2} (LTop.{0} : SSet.{2}) ∧
    PreservesSmallLimitsOfSize.{0, 2} LTop.{0}.ι :=
  ⟨admitsSmallLimitsOfSize_LTop, preservesSmallLimitsOfSize_LTop_ι⟩

end HigherToposTheory.Examples.LTopPullbackTopoi
