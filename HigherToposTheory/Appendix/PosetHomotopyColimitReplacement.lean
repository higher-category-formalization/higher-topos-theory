module

public import HigherToposTheory.Appendix.PosetHomotopyColimits
public import HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
import all HigherToposTheory.Chapter4.StrictFilteredRightCones
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import LeanFormalizations.Quasicategories.FilteredUniverseJoin
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-!
# Poset Replacement of Ordinary-Category Homotopy Colimits (HTT Remark A.3.6.6)

[HTT Remark A.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=917) (April 9, 2017,
printed p. 899) observes that although Definition A.3.6.5 refers only to homotopy colimits
indexed by partially ordered sets, every diagram indexed by an arbitrary category can be replaced
by a diagram indexed by a partially ordered set having the same homotopy colimit, citing the
precise ∞-categorical statement in §4.2 (Variant 4.2.3.15 and Theorem 4.1.3.1).

`HigherToposTheory.Appendix.PosetHomotopyColimits` already formalizes the §4.2 ∞-categorical
statement on the functorial cofinal poset `index J : cofinalPoset (nerve J) ⥤ J`
(`posetCone_colimit_iff`, `cones`, `colimit_vertex_iff`). This module combines that cofinal poset
replacement with HTT Theorem 4.2.4.1 (`OrdinaryEnrichedCoconeRecognition`) to prove the literal
homotopy-colimit equivalence for diagrams indexed by an arbitrary small category `J`:

1. `strictCoconeNerve_whisker`: whiskering an ordinary cocone `c : Cocone F` along any ordinary
   functor `u : P ⥤ J` corresponds on `strictCoconeNerve` to reindexing the simplicial right cone
   along `uliftFunctor.map (nerveMap u)`.
2. `isColimitDiagram_strictCoconeNerve_whisker_index_iff`: for any small category `J` and any
   diagram `F : J ⥤ D` into a fibrant simplicial category `D`, `strictCoconeNerve c` is a colimit
   diagram in `SimplicialNerve D` iff `strictCoconeNerve (c.whisker (index J))` is.
3. `exhibitsHomotopyColimit_whisker_index_iff`: for any small category `J`, fibrant simplicial
   category `D`, diagram `F : J ⥤ D`, and cocone `c : Cocone F`, `raisedCocone c` exhibits `c.pt`
   as a homotopy colimit of `F` (Remark A.3.3.13) iff `raisedCocone (c.whisker (index J))`
   exhibits the same apex `c.pt` as a homotopy colimit of the poset-indexed diagram
   `index J ⋙ F`.
4. `bifibrantCocone_exhibitsHomotopyColimit_whisker_index_iff`: the specialization to pointwise
   bifibrant diagrams and cocones in any simplicial model category `A`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PosetHomotopyColimits
open HigherToposTheory.DiscreteIndex
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PosetHomotopyColimits

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false in
private theorem nerveIso_naturality {P J : Type u} [SmallCategory P] [SmallCategory J]
    (u : P ⥤ J) :
    nerveMap (Join.mapPair u (Functor.id (ULift.{u} (Fin 1)))) ≫
        (OrdinaryRightCone.nerveIso J).hom =
      (OrdinaryRightCone.nerveIso P).hom ≫ simplicialRightConeFunctor.map (nerveMap u) := by
  unfold OrdinaryRightCone.nerveIso
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, nerveJoinIso_naturality, Category.assoc, Category.assoc]
  apply congrArg ((nerveJoinIso P (ULift.{u} (Fin 1))).hom ≫ ·)
  change simplicialJoinBifunctor.map (nerveMap u ×ₘ nerveMap (Functor.id _)) ≫
      simplicialJoinBifunctor.map (𝟙 (nerve J) ×ₘ (stdSimplex.isoNerve 0).inv) =
    simplicialJoinBifunctor.map (𝟙 (nerve P) ×ₘ (stdSimplex.isoNerve 0).inv) ≫
      simplicialJoinBifunctor.map (nerveMap u ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem liftedRightConeIso_naturality {P J : Type u} [SmallCategory P] [SmallCategory J]
    (u : P ⥤ J) :
    (SSet.uliftFunctor.{v, u}).map (nerveMap (Join.mapPair u (Functor.id (ULift.{u} (Fin 1))))) ≫
        (liftedRightConeIso.{u, v} J).hom =
      (liftedRightConeIso.{u, v} P).hom ≫
        simplicialRightConeFunctor.map ((SSet.uliftFunctor.{v, u}).map (nerveMap u)) := by
  unfold liftedRightConeIso uliftJoinStdIso
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, nerveIso_naturality u, Functor.map_comp,
    Category.assoc]
  have hjoin :
      (SSet.uliftFunctor.{v, u}).map (simplicialRightConeFunctor.map (nerveMap u)) ≫
          (uliftJoinIso.{u, v} (nerve J) Δ[0]).hom =
        (uliftJoinIso.{u, v} (nerve P) Δ[0]).hom ≫
          simplicialJoinBifunctor.map
            ((SSet.uliftFunctor.{v, u}).map (nerveMap u) ×ₘ
              (SSet.uliftFunctor.{v, u}).map (𝟙 (Δ[0] : SSet.{u}))) :=
    uliftJoinIso_naturality (nerveMap u) (𝟙 (Δ[0] : SSet.{u}))
  rw [← Category.assoc ((SSet.uliftFunctor.{v, u}).map (simplicialRightConeFunctor.map _)),
    hjoin, Category.assoc, Category.assoc, Category.assoc]
  apply congrArg ((SSet.uliftFunctor.{v, u}).map (OrdinaryRightCone.nerveIso P).hom ≫ ·)
  apply congrArg ((uliftJoinIso.{u, v} (nerve P) Δ[0]).hom ≫ ·)
  change simplicialJoinBifunctor.map
        ((SSet.uliftFunctor.{v, u}).map (nerveMap u) ×ₘ (SSet.uliftFunctor.{v, u}).map (𝟙 _)) ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u, v} ⦋0⦌).hom) =
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u, v} ⦋0⦌).hom) ≫
      simplicialJoinBifunctor.map ((SSet.uliftFunctor.{v, u}).map (nerveMap u) ×ₘ 𝟙 _)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private theorem ordinaryRightConeExtension_whisker {P J : Type u} [SmallCategory P]
    [SmallCategory J] {D : Type (max u v)} [SmallCategory D] [SimplicialCategory D]
    (u : P ⥤ J) {F : J ⥤ D} (c : Cocone F) :
    Join.mapPair u (Functor.id (ULift.{u} (Fin 1))) ⋙ ordinaryRightConeExtension c =
      ordinaryRightConeExtension (c.whisker u) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x <;> rfl
  · cases f using Join.homInduction with
    | left x y f =>
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    | right x y f =>
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    | edge x y =>
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl

/-- Whiskering an ordinary cocone `c` along an ordinary functor `u : P ⥤ J` corresponds on
`strictCoconeNerve` to restricting the simplicial right cone along `uliftFunctor.map (nerveMap u)`. -/
theorem strictCoconeNerve_whisker {P J : Type u} [SmallCategory P] [SmallCategory J]
    {D : Type (max u v)} [SmallCategory D] [SimplicialCategory D]
    (u : P ⥤ J) {F : J ⥤ D} (c : Cocone F) :
    simplicialRightConeFunctor.map ((SSet.uliftFunctor.{v, u}).map (nerveMap u)) ≫
        strictCoconeNerve c =
      strictCoconeNerve (c.whisker u) := by
  unfold strictCoconeNerve
  have hinv : simplicialRightConeFunctor.map ((SSet.uliftFunctor.{v, u}).map (nerveMap u)) ≫
      (liftedRightConeIso.{u, v} J).inv =
      (liftedRightConeIso.{u, v} P).inv ≫
        (SSet.uliftFunctor.{v, u}).map
          (nerveMap (Join.mapPair u (Functor.id (ULift.{u} (Fin 1))))) := by
    rw [Iso.comp_inv_eq, Category.assoc, liftedRightConeIso_naturality.{u, v} u,
      Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hinv, Category.assoc, liftedStrictDiagramNerve_restrict,
    ordinaryRightConeExtension_whisker]

/-- Reindexing `strictCoconeNerve c` along the canonical cofinal poset functor
`index J : cofinalPoset (nerve J) ⥤ J` preserves and reflects being a colimit diagram in the
coherent nerve of any fibrant simplicial category `D`. -/
theorem isColimitDiagram_strictCoconeNerve_whisker_index_iff {J : Type u} [SmallCategory J]
    {D : Type (max u v)} [SmallCategory D] [SimplicialCategory D]
    (hD : ∀ x y : D, (x ⟶[SSet.{max u v}] y).KanComplex)
    {F : J ⥤ D} (c : Cocone F) :
    IsColimitDiagram (strictCoconeNerve c) ↔
      IsColimitDiagram (strictCoconeNerve (c.whisker (index J))) := by
  have : (SimplicialNerve D).Quasicategory :=
    @SimplicialNerve.quasicategory D _ _ hD
  have hcof : IsCofinal ((SSet.uliftFunctor.{v, u}).map (nerveMap (index J))) :=
    (isCofinal_cofinalLift_iff (nerveMap (index J))).2 (index_cofinal J)
  rw [← strictCoconeNerve_whisker (index J) c]
  exact isColimitDiagram_restrict_iff hcof (strictCoconeNerve c)

/-- **HTT Remark A.3.6.6.** Every diagram `F : J ⥤ D` indexed by an arbitrary small category `J`
in a fibrant simplicial category `D` can be replaced by the diagram `index J ⋙ F` indexed by the
partially ordered set `cofinalPoset (nerve J)` having the same homotopy colimit: a cocone `c` on
`F` exhibits `c.pt` as a homotopy colimit of `F` (Remark A.3.3.13) if and only if the reindexed
cocone `c.whisker (index J)` exhibits the same apex `c.pt` as a homotopy colimit of
`index J ⋙ F`. -/
theorem exhibitsHomotopyColimit_whisker_index_iff {J : Type u} [SmallCategory J]
    {D : Type (max u v)} [SmallCategory D] [SimplicialCategory D]
    (hD : ∀ x y : D, (x ⟶[SSet.{max u v}] y).KanComplex)
    {F : J ⥤ D} (c : Cocone F) :
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{max u v}
      (ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} J)))))
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{max u v}
      (ForgetEnrichment SSet.{max u v}
        (discreteSimplicialCategory (Cat.of (AsSmall.{v} (cofinalPoset (nerve J)))))))
    (raisedCocone c).ExhibitsHomotopyColimit ↔
      (raisedCocone (c.whisker (index J))).ExhibitsHomotopyColimit := by
  rw [← isColimitDiagram_strictCoconeNerve_iff hD c,
    ← isColimitDiagram_strictCoconeNerve_iff hD (c.whisker (index J))]
  exact isColimitDiagram_strictCoconeNerve_whisker_index_iff hD c

/-- **HTT Remark A.3.6.6 (simplicial model categories).** In any simplicial model category `A`,
reindexing a pointwise bifibrant diagram `G : J ⥤ BifibrantObject A` and cocone `c` along the
functorial cofinal poset `index J : cofinalPoset (nerve J) ⥤ J` preserves and reflects exhibiting
`c.pt` as a homotopy colimit. -/
theorem bifibrantCocone_exhibitsHomotopyColimit_whisker_index_iff {J : Type u} [SmallCategory J]
    {A : Type v} [Category.{u} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    {G : J ⥤ BifibrantObject A} (c : Cocone G) :
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{max u v}
      (ForgetEnrichment SSet.{max u v} (discreteSimplicialCategory (Cat.of (AsSmall.{v} J)))))
    letI := hasTerminal_nativePresheaves (EnrichedCat.of SSet.{max u v}
      (ForgetEnrichment SSet.{max u v}
        (discreteSimplicialCategory (Cat.of (AsSmall.{v} (cofinalPoset (nerve J)))))))
    (bifibrantCocone c).ExhibitsHomotopyColimit ↔
      (bifibrantCocone (c.whisker (index J))).ExhibitsHomotopyColimit := by
  obtain ⟨T, hT⟩ := hA
  rw [← isColimitDiagram_bifibrantCoconeNerve_iff ⟨T, hT⟩ c,
    ← isColimitDiagram_bifibrantCoconeNerve_iff ⟨T, hT⟩ (c.whisker (index J))]
  exact isColimitDiagram_strictCoconeNerve_whisker_index_iff.{u, v}
    (D := ForgetEnrichment SSet.{max u v} (bifibrantSimplicialCategory.{u, v, u, 0} A))
    (bifibrant_hom_kan.{u, v, u, 0} A (T.enrichedModelTensors hT))
    ((liftedBifibrantOrdinary A).mapCocone c)

end

end HigherToposTheory.PosetHomotopyColimits
