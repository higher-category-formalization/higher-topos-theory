module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorHomotopyColimit
public import HigherToposTheory.Chapter4.KanTensorLocalization

/-!
# HTT Theorem A.3.5.15 over Kan complexes

[HTT Theorem A.3.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896, for the excellent model category of Kan complexes.

Let `S = sSet` with the Kan model structure, so that `Cat_S` is the category of small simplicial
categories with the model structure of HTT Proposition A.3.2.4. For a partially ordered set `A`,
a projectively cofibrant diagram `p : A ⥤ Cat_Δ` and a simplicial category `D`, the cocone
`p(a) ⊗ D ⟶ colim p ⊗ D` with legs `ι_a ⊗ D` exhibits `colim p ⊗ D` as a homotopy colimit of
`a ↦ p(a) ⊗ D` (`isHomotopyColimit_tensorRight_sSet`).

This is `IsExcellentModelCategory.isHomotopyColimit_tensorRight_of_tensorLocalizationLemma`,
which derives HTT Theorem A.3.5.15 from HTT Lemma A.3.5.14, applied to the excellent model
category of Kan complexes, where HTT Lemma A.3.5.14 is `tensorLocalizationLemma_sSet`.
No hypothesis beyond the printed ones is used.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

universe s

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan

local instance kanTensorHomotopyColimit_enrichedModel : ModelCategory SmallSimplicialCategory.{s} :=
  isExcellentModelCategory_kan.{s}.enrichedModel

local instance kanTensorHomotopyColimit_hasColimitsOfSize :
    HasColimitsOfSize.{s, s} SmallSimplicialCategory.{s} :=
  isExcellentModelCategory_kan.{s}.hasColimitsOfSize_enrichedCat

/-- **HTT Theorem A.3.5.15, for `S = sSet` with the Kan model structure.** Let `A` be a partially
ordered set, `p : A ⥤ Cat_Δ` a projectively cofibrant diagram of small simplicial categories and
`D` a small simplicial category. Then the cocone with legs `ι_a ⊗ D : p(a) ⊗ D ⟶ colim p ⊗ D`
exhibits `colim p ⊗ D` as a homotopy colimit of the diagram `a ↦ p(a) ⊗ D`. -/
theorem isHomotopyColimit_tensorRight_sSet {A : Type s} [PartialOrder A]
    (p : A ⥤ SmallSimplicialCategory.{s}) (hp : IsProjectivelyCofibrant p)
    (D : SmallSimplicialCategory.{s}) :
    IsHomotopyColimit ((enrichedTensorRight D).mapCocone (colimit.cocone p)) :=
  isExcellentModelCategory_kan.{s}.isHomotopyColimit_tensorRight_of_tensorLocalizationLemma
    (fun j ↦ tensorLocalizationLemma_sSet j) p hp D

end

end HigherToposTheory.EnrichedModel
