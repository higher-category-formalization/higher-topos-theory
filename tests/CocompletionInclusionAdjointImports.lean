module

import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open scoped Simplicial

namespace HigherToposTheory.CocompletionInclusionAdjointImports

/-- Exhaustive public declaration inventory for `HigherToposTheory.Chapter5.CocompletionInclusionAdjoint`. -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.CocompletionInclusionAdjoint.quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit
  , ``HigherToposTheory.CocompletionInclusionAdjoint.exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
  , ``HigherToposTheory.CocompletionInclusionAdjoint.ColimitQuasicategory
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingHom
  , ``HigherToposTheory.CocompletionInclusionAdjoint.mem_colimitPreservingHom_zero
  , ``HigherToposTheory.CocompletionInclusionAdjoint.kanComplex_colimitPreservingHom
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitQuasicategoryEnrichedCategory
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitSimplicial
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimit
  , ``HigherToposTheory.CocompletionInclusionAdjoint.quasicategory_catInfinityColimit
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitSimplicialInclusion
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitInclusion
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitSimplicialToCatInfinity
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitToCatInfinity
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitInclusion_comp_toCatInfinity
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitInclusion_comp_toCatInfinity_assoc
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitBotIso
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitBotIso_hom
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingHomIso
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingHomIso_hom_comp
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingHomIso_hom_comp_assoc
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitDiagrams
  , ``HigherToposTheory.CocompletionInclusionAdjoint.carriesToColimits_colimitDiagrams_iff
  , ``HigherToposTheory.CocompletionInclusionAdjoint.functorsCarryingToColimits_colimitDiagrams
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingPoint
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingPoint_ι
  , ``HigherToposTheory.CocompletionInclusionAdjoint.colimitPreservingPoint_ι_assoc
  , ``HigherToposTheory.CocompletionInclusionAdjoint.simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion
  , ``HigherToposTheory.CocompletionInclusionAdjoint.catInfinityColimitInclusion_leftAdjoint_objIso
  , ``HigherToposTheory.CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion
  , ``HigherToposTheory.CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion_eq
  , ``HigherToposTheory.CocompletionInclusionAdjoint.presheaf_isUniversalUnit_catInfinityColimit
  , ``HigherToposTheory.CocompletionInclusionAdjoint.finiteDiscreteShapes_le_smallShapes
  , ``HigherToposTheory.CocompletionInclusionAdjoint.productPreservingPresheaf_isUniversalUnit_catInfinityColimit ]

/-- Check 1: Under the single narrow import, a free cocompletion `j : C ⟶ P` of
`colimitDiagramsIndexedBy 𝒦 C` simultaneously produces a `𝒦`-colimit-preserving point in
`colimitPreservingHom 𝒦 C P`, a simplicial geometric weak equivalence on every Kan mapping space
into `D ∈ Cat_∞^{𝒦'}`, and compatibility of the `colimitPreservingPoint` inclusion with both
`catInfinity.homPointEquiv` and `colimitPreservingHomIso`. -/
example {𝒦 𝒦' : ObjectProperty SSet.{0}} (hK : 𝒦 ≤ 𝒦')
    (C : catInfinityColimitSimplicial 𝒦) (P : catInfinityColimitSimplicial 𝒦')
    (j : C.1.1 ⟶ P.1.1) (hj : IsFreeCocompletion 𝒦' (colimitDiagrams 𝒦 C.1.1) j) :
    ∃ (hjPres : PreservesColimitsIndexedBy 𝒦 j),
      CarriesToColimits (colimitDiagrams 𝒦 C.1.1) j ∧
      colimitPreservingPoint (𝒦 := 𝒦) (C := C.1) (D := P.1) j hjPres ≫
          (colimitPreservingHomIso 𝒦 C.1 P.1).hom ≫
          (SSet.uliftFunctor.{1, 0}).map
            (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1.1 P.1.1).ι) =
        catInfinity.homPointEquiv C.1 P.1 j ≫
          (catInfinity.homIsoULiftEquivalenceCore C.1 P.1).hom ∧
      ∀ D : catInfinityColimitSimplicial 𝒦',
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion hK).map P D ≫
            eHomWhiskerRight SSet.{1}
              (ForgetEnrichment.homOf SSet.{1}
                (colimitPreservingPoint (𝒦 := 𝒦) (C := C.1) (D := P.1) j hjPres :
                  𝟙_ SSet.{1} ⟶ (C ⟶[SSet.{1}]
                    (catInfinityColimitSimplicialInclusion hK).obj P)))
              (ForgetEnrichment.of SSet.{1}
                ((catInfinityColimitSimplicialInclusion hK).obj D))) := by
  obtain ⟨hjPres, hWeq⟩ :=
    simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion hK C P j hj
  refine ⟨hjPres, (carriesToColimits_colimitDiagrams_iff 𝒦 j).2 hjPres, ?_, hWeq⟩
  rw [colimitPreservingHomIso_hom_comp, colimitPreservingPoint_ι_assoc]

/-- Check 2: Under the single narrow import, `catInfinityColimit 𝒦` is a quasicategory embedding
into `catInfinity` compatibly with `catInfinityColimitBotIso`, and any same-universe family of free
cocompletions yields a left adjoint `L` to `catInfinityColimitInclusion hK` satisfying the
objectwise formula `L(C) ≃ P(C)` for every free cocompletion `P` of `C`. -/
example {𝒦 𝒦' : ObjectProperty SSet.{0}} (hK : 𝒦 ≤ 𝒦')
    (hFree : ∀ C : ColimitQuasicategory 𝒦,
      ∃ (P : ColimitQuasicategory 𝒦') (j : C.1.1 ⟶ P.1.1),
        IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j)
    (C₀ : ColimitQuasicategory 𝒦) (P₀ : ColimitQuasicategory 𝒦')
    (j₀ : C₀.1.1 ⟶ P₀.1.1)
    (hj₀ : IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C₀.1.1) j₀) :
    (catInfinityColimit 𝒦).Quasicategory ∧
    functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 C₀.1.1) P₀.1.1 =
      functorsPreservingColimits 𝒦 C₀.1.1 P₀.1.1 ∧
    catInfinityColimitInclusion (bot_le : (⊥ : ObjectProperty SSet.{0}) ≤ 𝒦) ≫
        catInfinityColimitBotIso.{0}.hom =
      catInfinityColimitToCatInfinity 𝒦 ∧
    (∃ L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦',
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion hK) ∧
      Nonempty
        (SSet.HomotopyCategory.mk
            (L.app (op ⦋0⦌) ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦)).symm C₀)) ≅
          SSet.HomotopyCategory.mk
            ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦')).symm P₀))) ∧
    (∃ L_eq : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦,
      IsQuasicategoryLeftAdjoint L_eq (catInfinityColimitInclusion (le_refl 𝒦)) ∧
      L_eq.app (op ⦋0⦌) ((coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦)).symm C₀) =
        (coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦)).symm C₀) := by
  obtain ⟨L, hL, hFormula⟩ := exists_leftAdjoint_catInfinityColimitInclusion hK hFree
  obtain ⟨L_eq, hLeq, hFix⟩ := exists_leftAdjoint_catInfinityColimitInclusion_eq 𝒦
  refine ⟨quasicategory_catInfinityColimit 𝒦,
    functorsCarryingToColimits_colimitDiagrams 𝒦 C₀.1.1 P₀.1.1, ?_,
    ⟨L, hL, hFormula C₀ P₀ j₀ hj₀⟩, ⟨L_eq, hLeq, hFix C₀⟩⟩
  rw [catInfinityColimitBotIso_hom, catInfinityColimitInclusion_comp_toCatInfinity]

/-- Check 3: Under the single narrow import, both unconditional pointwise universal-unit theorems
(`presheaf_isUniversalUnit_catInfinityColimit` and
`productPreservingPresheaf_isUniversalUnit_catInfinityColimit`) compose cleanly with the inclusion
triangle into `catInfinity`. -/
example (C : SSet.{0}) [C.Quasicategory]
    (hCoprod : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{0})
    (hLift : AdmitsColimitsIndexedBy finiteDiscreteShapes.{1}
      ((SSet.uliftFunctor.{1, 0}).obj C)) :
    catInfinityColimitInclusion finiteDiscreteShapes_le_smallShapes.{0} ≫
        catInfinityColimitToCatInfinity finiteDiscreteShapes.{1} =
      catInfinityColimitToCatInfinity smallShapes.{0, 1} ∧
    PreservesColimitsIndexedBy (⊥ : ObjectProperty SSet.{1})
      (printedYonedaEmbedding C) ∧
    CarriesToColimits (colimitDiagrams (⊥ : ObjectProperty SSet.{1})
      ((SSet.uliftFunctor.{1, 0}).obj C)) (printedYonedaEmbedding C) ∧
    PreservesColimitsIndexedBy finiteDiscreteShapes.{1}
      (productPreservingYoneda C) ∧
    CarriesToColimits (colimitDiagrams finiteDiscreteShapes.{1}
      ((SSet.uliftFunctor.{1, 0}).obj C)) (productPreservingYoneda C) := by
  obtain ⟨hjPres, _⟩ := presheaf_isUniversalUnit_catInfinityColimit C
  obtain ⟨hjPresSigma, _⟩ := productPreservingPresheaf_isUniversalUnit_catInfinityColimit C hCoprod hLift
  exact ⟨catInfinityColimitInclusion_comp_toCatInfinity finiteDiscreteShapes_le_smallShapes.{0},
    hjPres, (carriesToColimits_colimitDiagrams_iff _ _).2 hjPres,
    hjPresSigma, (carriesToColimits_colimitDiagrams_iff _ _).2 hjPresSigma⟩

end HigherToposTheory.CocompletionInclusionAdjointImports
