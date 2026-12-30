module

import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailureUnconditional

/-!
# Examples for `ProSpaceShapeCounitFailureUnconditional` (HTT Warning 7.1.6.16)

Discriminating positive and negative witnesses exercising every exported theorem of
`HigherToposTheory.Chapter7.ProSpaceShapeCounitFailureUnconditional` at symbolic universe `u`:

1. **Same-counit positive vs. negative contrast on the mounted 7.1.6.15 adjunction**:
   for any universal counit homotopy `ε : coherentLocalSystemsFunctor ≫ coherentShapeFunctor ⟹ 𝟙`
   of `coherentShapeFunctor ⊣ coherentLocalSystemsFunctor`,
   `Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy` IS an isomorphism in
   `h(ToposShape.proSpacesLifted)` at the concrete representable Pro-spaces `*` (`onePointSpace`),
   `Bool` (`discreteKan (ULift Bool)`), `∅` (`emptySpaceVertex`), and every `K : spaces`, while on
   the **exact same** `ε` the component at `X̂_tail = ULift.up tailGermProVertex` is NOT an
   isomorphism.
2. **Concrete ∞-topos shape obstructions**: `tailGermSpaces` is not homotopic to the shape
   `q_* q^*` — and `tailGermProVertex` is not isomorphic in `h(ToposShape.proSpaces)` to
   `toposShape q` — for concrete ∞-topoi including the terminal ∞-topos `Δ[0]`
   (`trivialToposTerminalMorphism`), the 2-point slice/product ∞-topos `∏_{Bool} 𝒮`
   (`representableSliceTerminalMorphism (ULift Bool)`), the countable product ∞-topos `∏_ℕ 𝒮`
   (`representableSliceTerminalMorphism (ULift ℕ)`), and any `q : X ⟶ 𝒮`.
3. **Full essential-image obstruction in `rTop`**: `ULift.up tailGermProVertex` is not isomorphic
   in `h(ToposShape.proSpacesLifted)` to `coherentShapeFunctor(𝒳)` for any `𝒳 : rTop`, and no edge
   `coherentShapeFunctor(𝒳) ⟶ ULift.up tailGermProVertex` is an isomorphism.
4. **Strict initiality witness (`isInitial_of_hom_to_isInitial`)**: instantiated on `spaces.{u}`
   and on the non-trivial product ∞-topos `discreteSliceTopos (ULift Bool)`.
5. **Complete bundled HTT Warning 7.1.6.16 (`htt_7_1_6_16`)**: instantiates all four conjuncts at
   symbolic universe `u` (mounted 7.1.6.15 adjunction, universal counit positive/negative contrast,
   essential-image obstruction, and printed `CofilteredRTopLimitCone` presentation of
   `𝒮_{/X̂_tail}`).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.SliceClassification
open HigherToposTheory.ProSpaceShapeCounitFailure
open HigherToposTheory.ProSpaceShapeCounitFailureComplete
open HigherToposTheory.ProSpaceShapeCounitFailureUnconditional
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheoryExamples

universe u

/-- Same-counit contrast on the mounted 7.1.6.15 adjunction at symbolic universe `u`:
for every universal counit homotopy `ε` of `coherentShapeFunctor ⊣ coherentLocalSystemsFunctor`,
the counit component is invertible at `*`, `Bool`, `∅`, and every representable space `K`,
yet fails to be invertible at `X̂_tail = ULift.up tailGermProVertex`. -/
example
    (ε : SSet.Homotopy (coherentLocalSystemsFunctor.{u} ≫ coherentShapeFunctor.{u})
      (𝟙 proSpacesLifted.{u}))
    (hε : ∀ p : proSpacesLifted.{u} _⦋0⦌,
      IsUniversalArrowTo (w := coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) p)
        coherentShapeFunctor.{u} (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy p))
    (K : spaces.{u} _⦋0⦌) :
    IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up (spaces.ofKan onePointSpace.{u}))))) ∧
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (spacesToProSpacesLifted.{u}.app (op ⦋0⦌)
          (ULift.up (spaces.ofKan (discreteKan (ULift.{u} Bool))))))) ∧
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up emptySpaceVertex.{u})))) ∧
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)))) ∧
      ¬ IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (ULift.up tailGermProVertex.{u}))) :=
  ⟨isIso_coherentLocalSystems_counit_representable ε hε (spaces.ofKan onePointSpace.{u}),
    isIso_coherentLocalSystems_counit_representable ε hε
      (spaces.ofKan (discreteKan (ULift.{u} Bool))),
    isIso_coherentLocalSystems_counit_representable ε hε emptySpaceVertex.{u},
    isIso_coherentLocalSystems_counit_representable ε hε K,
    not_isIso_coherentLocalSystems_counit_tailGerm ε⟩

/-- Concrete ∞-topos shape obstructions: `tailGermSpaces` is not the shape of `Δ[0]`,
`∏_{Bool} 𝒮`, `∏_ℕ 𝒮`, or any geometric morphism `q : X ⟶ 𝒮`, and `tailGermProVertex` is not
isomorphic to `toposShape q` in `h(ToposShape.proSpaces)`. -/
example {X : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    ¬ AreHomotopic tailGermSpaces.{u}
        (trivialToposTerminalMorphism.{u}.inverseImage ≫
          trivialToposTerminalMorphism.{u}.pushforward) ∧
      ¬ AreHomotopic tailGermSpaces.{u}
        ((representableSliceTerminalMorphism (ULift.{u} Bool)).inverseImage ≫
          (representableSliceTerminalMorphism (ULift.{u} Bool)).pushforward) ∧
      ¬ AreHomotopic tailGermSpaces.{u}
        ((representableSliceTerminalMorphism (ULift.{u} ℕ)).inverseImage ≫
          (representableSliceTerminalMorphism (ULift.{u} ℕ)).pushforward) ∧
      ¬ AreHomotopic tailGermSpaces.{u} (q.inverseImage ≫ q.pushforward) ∧
      IsEmpty (HomotopyCategory.mk
          (toposShape (representableSliceTerminalMorphism (ULift.{u} Bool))) ≅
        HomotopyCategory.mk tailGermProVertex.{u}) ∧
      IsEmpty (HomotopyCategory.mk (toposShape q) ≅
        HomotopyCategory.mk tailGermProVertex.{u}) :=
  ⟨not_areHomotopic_tailGermSpaces_shapeFunctor trivialToposTerminalMorphism.{u},
    not_areHomotopic_tailGermSpaces_shapeFunctor
      (representableSliceTerminalMorphism (ULift.{u} Bool)),
    not_areHomotopic_tailGermSpaces_shapeFunctor
      (representableSliceTerminalMorphism (ULift.{u} ℕ)),
    not_areHomotopic_tailGermSpaces_shapeFunctor q,
    not_nonempty_iso_toposShape_tailGermProVertex
      (representableSliceTerminalMorphism (ULift.{u} Bool)),
    not_nonempty_iso_toposShape_tailGermProVertex q⟩

/-- Essential-image and arbitrary-edge obstruction in `rTop`: for every ∞-topos vertex `𝒳 : rTop`,
`ULift.up tailGermProVertex` is not isomorphic to `coherentShapeFunctor(𝒳)`, and no edge
`coherentShapeFunctor(𝒳) ⟶ ULift.up tailGermProVertex` is an isomorphism. -/
example (𝒳 : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (s : Edge (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳) (ULift.up tailGermProVertex.{u})) :
    IsEmpty (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳) ≅
        HomotopyCategory.mk (ULift.up tailGermProVertex.{u})) ∧
      ¬ IsIso (homMk s) :=
  ⟨not_nonempty_iso_coherentShapeFunctor_tailGermProVertex 𝒳,
    not_isIso_edge_to_tailGermProVertex 𝒳 s⟩

/-- Strict initiality witness on `spaces.{u}` and on the non-trivial product ∞-topos
`discreteSliceTopos (ULift Bool)`: any object admitting a homotopy-category morphism into an
initial object is itself initial. -/
example {x₀ y₀ : spaces.{u} _⦋0⦌} (hInit₀ : IsInitial spaces.{u} y₀)
    (f₀ : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk y₀)
    {x₁ y₁ : (discreteSliceTopos (ULift.{u} Bool)) _⦋0⦌}
    (hInit₁ : IsInitial (discreteSliceTopos (ULift.{u} Bool)) y₁)
    (f₁ : HomotopyCategory.mk x₁ ⟶ HomotopyCategory.mk y₁) :
    IsInitial spaces.{u} x₀ ∧ IsInitial (discreteSliceTopos (ULift.{u} Bool)) x₁ :=
  ⟨isInitial_of_hom_to_isInitial trivialToposTerminalMorphism.{u}.targetTopos hInit₀ f₀,
    isInitial_of_hom_to_isInitial
      (representableSliceTerminalMorphism (ULift.{u} Bool)).sourceTopos hInit₁ f₁⟩

/-- Complete bundled HTT Warning 7.1.6.16 at symbolic universe `u`: extracts the mounted 7.1.6.15
adjunction, a universal counit invertible on `Bool` and non-invertible at `X̂_tail`, the
non-representability of `X̂_tail` in the essential image of `coherentShapeFunctor`, and the printed
`CofilteredRTopLimitCone` identifying `coherentLocalSystemsFunctor(X̂_tail)`. -/
example :
    IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} coherentLocalSystemsFunctor.{u} ∧
    (∃ ε : SSet.Homotopy (coherentLocalSystemsFunctor.{u} ≫ coherentShapeFunctor.{u})
        (𝟙 proSpacesLifted.{u}),
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (spacesToProSpacesLifted.{u}.app (op ⦋0⦌)
          (ULift.up (spaces.ofKan (discreteKan (ULift.{u} Bool))))))) ∧
      ¬ IsIso (homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy
        (ULift.up tailGermProVertex.{u})))) ∧
    (∀ 𝒳 : (rTop.{u} : SSet.{u + 2}) _⦋0⦌,
      IsEmpty (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) 𝒳) ≅
        HomotopyCategory.mk (ULift.up tailGermProVertex.{u}))) ∧
    (∃ (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
      (_ : ClassifiesCartesianFibration (targetEval spaces.{u})
        (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
      (L : CofilteredRTopLimitCone (printedLocalSystemsDiagram tailGermSpaces.{u} ψ)),
      Nonempty (HomotopyCategory.mk
        (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up tailGermProVertex.{u})) ≅
        HomotopyCategory.mk L.apex)) := by
  obtain ⟨hAdj, ⟨ε, _, hRep, hFail⟩, hNoIso, hLim⟩ := htt_7_1_6_16.{u}
  exact ⟨hAdj,
    ⟨ε, hRep (spaces.ofKan (discreteKan (ULift.{u} Bool))), hFail⟩,
    hNoIso, hLim⟩

end HigherToposTheoryExamples
