module

public import Examples.FiniteColimitsNotIdempotentComplete
public import HigherToposTheory.Chapter5.CompactlyGeneratedLocalization

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Examples and negative control for HTT Proposition 5.5.7.10

1. **Positive witness on the terminal `∞`-category `Δ[0]`**:
   - `Δ[0]` is a small `κ`-closed quasicategory for every regular cardinal `κ`, giving a concrete
     object `pointCatRex κ hκ : CatRexObject.{u} κ`.
   - Instantiates `isLocalizationFunctor_indKappaRexFunctor`,
     `indKappaRexFunctor_obj_iso_indObjects`, and (at `κ = Order.succ ℵ₀`)
     `categoricalEquivalences_indKappaRexFunctor_of_aleph0_lt`.
2. **Positive witness at `κ = ω` on a non-idempotent-complete category (`EvenSpaces`)**:
   - Applies `IsIdempotentCompletion.isKappaClosed_and_preserves_of_small` to `EvenSpaces` (from
     `Examples/FiniteColimitsNotIdempotentComplete.lean`), showing that its idempotent completion
     `Ind_ω(EvenSpaces)^ω` still has finite colimits and the completion functor preserves them.
3. **Negative control at `κ = ω`**:
   - Proves that `EvenSpaces↑` is an object of `CatRexObject.{u + 1} ℵ₀` outside the essential
     image of `θ = prLKappaCompactFunctor.{u + 1} ℵ₀ Cardinal.isRegular_aleph0`.
   - Concludes `¬ categoricalEquivalences (prLKappaCompactFunctor.{u + 1} ℵ₀ Cardinal.isRegular_aleph0)`
     and `¬ categoricalEquivalences (indKappaRexFunctor.{u + 1} ℵ₀ Cardinal.isRegular_aleph0)`,
     showing that the hypothesis `κ > ω` in HTT Proposition 5.5.7.10 is strictly necessary.
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CompactlyGeneratedLocalization
open FiniteColimitsNotIdempotentCompleteExample
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

namespace CompactlyGeneratedLocalizationExample

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-! ### Positive witness 1: the terminal `∞`-category `Δ[0]` -/

/-- `Δ[0]` is `κ`-closed for every regular cardinal `κ`: every diagram into `Δ[0]` has a unique
cone, and every cone is a colimit because `Δ[0]` is terminal. -/
theorem isKappaClosed_point {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaClosed (Δ[0] : SSet.{u}) κ := by
  refine ⟨inferInstance, hκ, fun {K} _ p ↦ ?_⟩
  let c : simplicialRightCone K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have hcBase : simplicialRightConeDiagram.app K ≫ c = p :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hcBase⟩, ?_⟩
  rw [IsInfinityColimit, isInitial_iff_boundary]
  intro n f _
  refine ⟨{ app := fun _ ↦ ↾fun _ ↦
              Under.homMk (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
            naturality := fun _ _ _ ↦ by
              ext _
              exact Under.UnderMorphism.ext (stdSimplex.isTerminalObj₀.hom_ext _ _) }, ?_⟩
  ext _ _
  exact Under.UnderMorphism.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `Δ[0]↑` as a concrete object of `Cat_∞^{Rex(κ)}`. -/
def pointCatRex (κ : Cardinal.{u}) (hκ : κ.IsRegular) : CatRexObject.{u} κ :=
  ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}),
      (quasicategory_ulift_iff (Δ[0] : SSet.{u})).2 inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨Δ[0], inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩,
    isKappaClosed_ulift_iff.2 (isKappaClosed_point hκ)⟩

/-- On `Δ[0]↑`, `Ind_κ` evaluates (up to isomorphism in `h(Pr^L_κ)`) to `Ind_κ(Δ[0])`. -/
theorem indKappa_point_iso (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    Nonempty
      (HomotopyCategory.mk ((indKappaRexFunctor.{u} κ hκ).app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (catRexSimplicial κ)).symm (pointCatRex κ hκ))) ≅
        HomotopyCategory.mk
          ((coherentNerveVertexEquiv (CompactlyGeneratedLocalization.prLKappaSimplicial κ)).symm
            (indObjectsPrLKappa (isKappaClosed_point hκ)))) :=
  indKappaRexFunctor_obj_iso_indObjects hκ (pointCatRex κ hκ) (isKappaClosed_point hκ)
    (𝟙 _) (categoricalEquivalences.id_mem _)

/-- On `Δ[0]` as a vertex of `HigherToposTheory.catRexKappa.{u, u} κ`, the Notation 5.5.7.7
localization functor `indKappaCatRexKappaFunctor κ hκ` evaluates up to isomorphism in
`h(HigherToposTheory.largePrLKappa.{u} κ)` to `Ind_κ(Δ[0])`. -/
theorem indKappaCatRexKappa_point_iso (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    let v₀ : (HigherToposTheory.catRexKappa.{u, u} κ : SSet.{u + 1}) _⦋0⦌ :=
      ⟨catInfinity.vertexEquiv.symm ⟨Δ[0], inferInstance⟩,
        (mem_smallCatRexKappa_zero_iff hκ ⟨Δ[0], inferInstance⟩).2 (isKappaClosed_point hκ)⟩
    Nonempty
      (HomotopyCategory.mk ((indKappaCatRexKappaFunctor.{u} κ hκ).app (op ⦋0⦌) (ULift.up v₀)) ≅
        HomotopyCategory.mk ((prLKappaIsoLargePrLKappa.{u} κ hκ).hom.app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (CompactlyGeneratedLocalization.prLKappaSimplicial κ)).symm
            (indObjectsPrLKappa (isKappaClosed_point hκ))))) :=
  indKappaCatRexKappaFunctor_obj_iso_indObjects hκ ⟨Δ[0], inferInstance⟩ (isKappaClosed_point hκ)

/-- For `κ = Order.succ ℵ₀` (regular and strictly above `ω`), `Ind_κ : Cat_∞^{Rex(κ)} ⟶ Pr^L_κ`
is a categorical equivalence. -/
theorem indKappa_aleph1_equivalence :
    categoricalEquivalences
      (indKappaRexFunctor.{u} (Order.succ (Cardinal.aleph0.{u}))
        (Cardinal.isRegular_succ le_rfl)) :=
  categoricalEquivalences_indKappaRexFunctor_of_aleph0_lt
    (Cardinal.isRegular_succ le_rfl) (Order.lt_succ _)

/-- For `κ = Order.succ ℵ₀`, the Notation 5.5.7.7 functor
`indKappaCatRexKappaFunctor κ hκ : ulift(catRexKappa.{u, u} κ) ⟶ largePrLKappa.{u} κ`
is also a categorical equivalence. -/
theorem indKappaCatRexKappa_aleph1_equivalence :
    categoricalEquivalences
      (indKappaCatRexKappaFunctor.{u} (Order.succ (Cardinal.aleph0.{u}))
        (Cardinal.isRegular_succ le_rfl)) :=
  categoricalEquivalences_indKappaCatRexKappaFunctor_of_aleph0_lt
    (Cardinal.isRegular_succ le_rfl) (Order.lt_succ _)

/-! ### Positive witness 2: `κ = ω` idempotent completion preserves finite colimits on `EvenSpaces` -/

/-- Even though `EvenSpaces` is not idempotent complete, its idempotent completion
`Ind_ω(EvenSpaces)^ω` still has finite colimits and `indYonedaToCompact` preserves them. -/
theorem evenSpaces_idempotentCompletion_isKappaClosed :
    IsKappaClosed (kappaCompactObjectSubcategory.{u + 2, u + 1, u + 1}
        (indObjects EvenSpaces.{u} (Cardinal.aleph0.{u + 1}) : SSet.{u + 2})
        (Cardinal.aleph0.{u + 1}) : SSet.{u + 2}) (Cardinal.aleph0.{u + 1}) ∧
      PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K (Cardinal.aleph0.{u + 1}))
        (indYonedaToCompact EvenSpaces.{u} (Cardinal.isRegular_aleph0.{u + 1})) :=
  IsIdempotentCompletion.isKappaClosed_and_preserves_of_small
    (isKappaClosed_aleph0_evenSpaces.{u, u + 1})
    (isIdempotentCompletion_indYonedaToCompact EvenSpaces.{u} (Cardinal.isRegular_aleph0.{u + 1}))

/-! ### Negative control at `κ = ω`: `Ind_ω` and `θ_ω` are NOT categorical equivalences -/

/-- `EvenSpaces↑` as an object of `Cat_∞^{Rex(ω)}` (in universe `u + 1`). -/
def evenSpacesCatRex : CatRexObject.{u + 1} (Cardinal.aleph0.{u + 1}) :=
  ⟨⟨(SSet.uliftFunctor.{u + 2, u + 1}).obj EvenSpaces.{u},
      (quasicategory_ulift_iff EvenSpaces.{u}).2 inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u + 1, u + 2}.2
      ⟨EvenSpaces.{u}, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩,
    isKappaClosed_ulift_iff.2 (isKappaClosed_aleph0_evenSpaces.{u, u + 1})⟩

/-- `EvenSpaces↑` is not idempotent complete. -/
theorem not_isIdempotentComplete_evenSpacesCatRex :
    ¬ IsIdempotentComplete (evenSpacesCatRex.{u}).1.1 := fun hIdem ↦
  ModTwoParity.not_isIdempotentComplete_evenSpaces
    ((isIdempotentComplete_ulift_iff EvenSpaces.{u}).1 hIdem)

/-- **Negative control (essential image at `κ = ω`)**: `EvenSpaces↑` does not lie in the essential
image of `θ_ω = prLKappaCompactFunctor ℵ₀`, so `θ_ω` is NOT essentially surjective. -/
theorem not_essSurj_prLKappaCompactFunctor_aleph0 :
    ¬ (SSet.mapHomotopyCategory
        (prLKappaCompactFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
          (Cardinal.isRegular_aleph0.{u + 1}))).EssSurj := by
  intro hEss
  let y : (catRex.{u + 1} (Cardinal.aleph0.{u + 1})) _⦋0⦌ :=
    (coherentNerveVertexEquiv
      (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1}))).symm evenSpacesCatRex.{u}
  obtain ⟨X₀, ⟨iso⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X₀
  let z : (catRex.{u + 1} (Cardinal.aleph0.{u + 1})) _⦋0⦌ :=
    (prLKappaCompactFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
      (Cardinal.isRegular_aleph0.{u + 1})).app (op ⦋0⦌) x
  have hMem : catRexIdemProp.{u + 1} (Cardinal.aleph0.{u + 1}) (HomotopyCategory.mk z) := by
    have hEq : z = ((catRexIdem.{u + 1} (Cardinal.aleph0.{u + 1})).ι.app (op ⦋0⦌)
        ((prLKappaCompactToIdem.{u + 1} (Cardinal.aleph0.{u + 1})
          (Cardinal.isRegular_aleph0.{u + 1})).app (op ⦋0⦌) x)) := by
      dsimp only [z]
      rw [← prLKappaCompactToIdem_ι (Cardinal.aleph0.{u + 1}) (Cardinal.isRegular_aleph0.{u + 1})]
      rfl
    rw [hEq]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((prLKappaCompactToIdem.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1})).app (op ⦋0⦌) x).property
  have hIdemZ : IsIdempotentComplete
      (coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) z).1.1 :=
    hMem
  let iso' : HomotopyCategory.mk z ≅ HomotopyCategory.mk y := iso
  obtain ⟨f, hfEq⟩ := exists_categoricalEquivalences_of_catRex_iso iso'
  let : (coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) z).1.1.Quasicategory :=
    (coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) z).1.2
  let : (coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) y).1.1.Quasicategory :=
    (coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) y).1.2
  have hIdemY : IsIdempotentComplete
      (coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) y).1.1 :=
    isIdempotentComplete_of_categoricalEquivalences hfEq hIdemZ
  have hy : coherentNerveVertexEquiv (catRexSimplicial.{u + 1} (Cardinal.aleph0.{u + 1})) y =
      evenSpacesCatRex.{u} :=
    Equiv.apply_symm_apply _ _
  rw [hy] at hIdemY
  exact not_isIdempotentComplete_evenSpacesCatRex hIdemY

/-- **Negative control (HTT Proposition 5.5.7.10 requires `κ > ω`, right adjoint)**:
`θ_ω : Pr^L_ω ⟶ Cat_∞^{Rex(ω)}` is NOT a categorical equivalence. -/
theorem not_categoricalEquivalences_prLKappaCompactFunctor_aleph0 :
    ¬ categoricalEquivalences
      (prLKappaCompactFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1})) := by
  intro hEq
  let : (CompactlyGeneratedLocalization.prLKappa.{u + 1}
      (Cardinal.aleph0.{u + 1})).Quasicategory := prLKappa_quasicategory _
  let : (catRex.{u + 1} (Cardinal.aleph0.{u + 1})).Quasicategory := catRex_quasicategory _
  have hEquiv := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hEq
  exact not_essSurj_prLKappaCompactFunctor_aleph0 hEquiv.essSurj

/-- **Negative control (HTT Proposition 5.5.7.10 requires `κ > ω`, left adjoint)**:
`Ind_ω : Cat_∞^{Rex(ω)} ⟶ Pr^L_ω` is a localization functor but NOT a categorical equivalence! -/
theorem not_categoricalEquivalences_indKappaRexFunctor_aleph0 :
    ¬ categoricalEquivalences
      (indKappaRexFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1})) := by
  intro hEq
  let : (CompactlyGeneratedLocalization.prLKappa.{u + 1}
      (Cardinal.aleph0.{u + 1})).Quasicategory := prLKappa_quasicategory _
  let : (catRex.{u + 1} (Cardinal.aleph0.{u + 1})).Quasicategory := catRex_quasicategory _
  obtain ⟨adj⟩ := (isQuasicategoryLeftAdjoint_indKappaRexFunctor.{u + 1}
    (Cardinal.aleph0.{u + 1}) (Cardinal.isRegular_aleph0.{u + 1})).nonempty_adjunction
  have hF : (SSet.mapHomotopyCategory
      (indKappaRexFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1}))).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hEq
  have hG : (SSet.mapHomotopyCategory
      (prLKappaCompactFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1}))).EssSurj := by
    let := hF
    let eR := Adjunction.rightAdjointUniq adj
      (SSet.mapHomotopyCategory (indKappaRexFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1}))).asEquivalence.toAdjunction
    exact Functor.essSurj_of_iso eR.symm
  exact not_essSurj_prLKappaCompactFunctor_aleph0 hG

/-- On the Notation 5.5.7.7 subcomplex model, `indKappaCatRexKappaFunctor κ hκ` is a localization
functor for every regular cardinal `κ` (including `κ = ω`). -/
theorem isLocalizationFunctor_indKappaCatRexKappaFunctor_aleph0 :
    IsLocalizationFunctor
      (indKappaCatRexKappaFunctor.{u + 1} (Cardinal.aleph0.{u + 1})
        (Cardinal.isRegular_aleph0.{u + 1})) :=
  isLocalizationFunctor_indKappaCatRexKappaFunctor
    (Cardinal.aleph0.{u + 1}) (Cardinal.isRegular_aleph0.{u + 1})

end

end CompactlyGeneratedLocalizationExample
