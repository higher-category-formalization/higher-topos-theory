module

public import HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafStrictSharpRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (G : MarkedSimplicialPresheafDiagram D)
  {P : MarkedSimplicialPresheafDiagram A} {Q : MarkedSimplicialPresheafDiagram B}
  {R : MarkedSimplicialPresheafDiagram D}

private abbrev sharpEndDirectRefinement
    {A₀ D₀ : SmallSimplicialCategory.{u}} (i₀ : A₀ ⟶ D₀)
    {P₀ : MarkedSimplicialPresheafDiagram A₀}
    {R₀ : MarkedSimplicialPresheafDiagram D₀}
    (G₀ : MarkedSimplicialPresheafDiagram D₀) (b : P₀ ⟶ (restrict i₀).obj R₀) :=
  markedSharpDiagramEndRestriction i₀ R₀ G₀ ≫ markedSharpEndPrecomp b ((restrict i₀).obj G₀)

/-- The refined marked sharp restrictions compose on the actual
connectors, with the original marked composition isomorphism. -/
private theorem sharpEndDirectRefinement_comp
    (a : P ⟶ (restrict j).obj Q) (b : Q ⟶ (restrict i).obj R) :
    sharpEndDirectRefinement i G b ≫ refinedSharpRelabel i j G a =
      sharpEndDirectRefinement (j ≫ i) G
        (a ≫ (restrict j).map b ≫ (markedRestrictionCompositionIso i j).inv.app R) := by
  let K := markedSharpDiagramEnd R G
  let W := sharp.obj K
  let S := restrict i
  let T := restrict j
  let E := restrict (j ≫ i)
  let θ := (markedRestrictionCompositionIso i j).inv
  let c := a ≫ T.map b ≫ θ.app R
  let f := markedSharpEndFamilies R G K (𝟙 K)
  let u := markedScalarMap W a
  let v := markedScalarMap W b
  let w := markedScalarMap W (T.map b)
  let x := markedScalarMap W (θ.app R)
  let si := (markedScalarRestrictIso i W R).hom
  let sj := (markedScalarRestrictIso j W Q).hom
  let sj' := (markedScalarRestrictIso j W (S.obj R)).hom
  let se := (markedScalarRestrictIso (j ≫ i) W R).hom
  have ho : markedSharpEndFamilies Q (S.obj G) K (sharpEndDirectRefinement i G b) =
      v ≫ si ≫ S.map f := by
    let q := markedSharpDiagramEndRestriction i R G
    change markedSharpEndFamilies Q (S.obj G) K (𝟙 K ≫ q ≫ markedSharpEndPrecomp b (S.obj G)) = _
    rw [← Category.assoc]
    exact (markedSharpEndFamilies_precomp b (S.obj G) (𝟙 K ≫ q)).trans
      (congrArg (v ≫ ·) (markedStrictSharpRestriction_family i R G (𝟙 K)))
  have he : markedSharpEndFamilies P (E.obj G) K (sharpEndDirectRefinement (j ≫ i) G c) =
      markedScalarMap W c ≫ se ≫ E.map f := by
    let q := markedSharpDiagramEndRestriction (j ≫ i) R G
    change markedSharpEndFamilies P (E.obj G) K (𝟙 K ≫ q ≫ markedSharpEndPrecomp c (E.obj G)) = _
    rw [← Category.assoc]
    exact (markedSharpEndFamilies_precomp c (E.obj G) (𝟙 K ≫ q)).trans
      (congrArg (markedScalarMap W c ≫ ·) (markedStrictSharpRestriction_family (j ≫ i) R G (𝟙 K)))
  have hn : sj ≫ T.map v = w ≫ sj' :=
    (markedScalarRestrictIso_hom_natural j W Q b).symm
  have hθ : T.map (S.map f) ≫ θ.app G = θ.app (markedScalarDiagram W R) ≫ E.map f :=
    θ.naturality f
  have hs : sj' ≫ T.map si ≫ θ.app (markedScalarDiagram W R) = x ≫ se :=
    markedScalarRestrictIso_composition_inv i j W R
  have ht : markedScalarMap W c = u ≫ w ≫ x := by
    unfold c
    rw [markedScalarMap_comp, markedScalarMap_comp]
  apply (markedSharpEndFamilies P (E.obj G) K).injective
  rw [refinedSharpRelabel_family, ho, he, ht]
  change u ≫ sj ≫ T.map (v ≫ si ≫ S.map f) ≫ θ.app G =
    (u ≫ w ≫ x) ≫ se ≫ E.map f
  simp only [Functor.map_comp, Category.assoc]
  rw [hθ, ← Category.assoc sj, hn]
  simp only [Category.assoc]
  have hs' : sj' ≫ T.map si ≫ θ.app (markedScalarDiagram W R) ≫ E.map f =
      x ≫ se ≫ E.map f := by
    simpa only [Category.assoc] using congrArg (· ≫ E.map f) hs
  exact congrArg (fun z ↦ u ≫ w ≫ z) hs'

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
