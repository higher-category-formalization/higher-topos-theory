module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
public import HigherToposTheory.Chapter4.HomotopyColimitRecognitionTheorem
public import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
# Homotopy colimits and limits in the nerve of a topological category

[HTT Remark 1.2.13.6, printed p. 48](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=66)
(April 9, 2017, PDF p. 66).

When an `∞`-category `C` is the topological nerve `topologicalNerve D` of a topological
category `D` (Definition 1.1.5.5), `C` is by definition the simplicial nerve of the singular
enrichment `singularEnrichment D`, every mapping simplicial set of which is a Kan complex
(`singularEnrichmentHom_kanComplex`). Applying HTT Theorem 4.2.4.1
(`homotopyColimitRecognition` for colimits and
`StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit` for limits) identifies
colimit and limit diagrams in `topologicalNerve D` — both in the strong Book reading
(`IsColimitDiagram`, `IsLimitDiagram`) and in the printed Definition 1.2.13.4 reading
(`SimplicialMap.IsHInitial`, `SimplicialMap.IsHFinal`, via `isColimitDiagram_iff_isHInitial`
and `isLimitDiagram_iff_isHFinal`) — with homotopy colimits and homotopy limits in the sense
of Remark A.3.3.13.

This module states both:
* the specialization of Theorem 4.2.4.1 to any small fibrant simplicial index `I` mapping into
  `singularEnrichment D`, and
* the purely topological specialization for a strict topological cocone (`StrictTopologicalCocone`)
  or cone (`StrictTopologicalCone`) on an enriched functor `F : I ⟶ D` between small
  topological categories, transported along `cgSingular` (where no fibrancy hypothesis is
  needed on either `I` or `D`).

Larger topological categories are covered by instantiating the universe parameter `u`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CategoryTheory.Functor.LaxMonoidal
open CartesianMonoidalCategory (toUnit isTerminalTensorUnit)
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Simplicial

namespace HigherToposTheory

universe u

noncomputable section

/-! ### General fibrant simplicial index into a topological category -/

section SimplicialIndex

variable {I : Type u} [SmallCategory I] [SimplicialCategory I]
  {D : TopologicalCategory.{u, u}}
  {F : EnrichedFunctor SSet.{u} I (ForgetEnrichment SSet.{u} (singularEnrichment D))}

/-- **HTT Remark 1.2.13.6 (colimits, simplicial index).** For a small topological category `D`,
a small fibrant simplicial category `I`, a simplicial functor `F : I → Sing(D)` and a strict
enriched cocone `c` on `F`, the induced right-cone map into `topologicalNerve D` is a colimit
diagram if and only if `c` exhibits its apex as a homotopy colimit of `F` in the sense of
Remark A.3.3.13. -/
theorem StrictEnrichedCocone.isColimitDiagram_topologicalNerve_iff_exhibitsHomotopyColimit
    (c : StrictEnrichedCocone F)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} I)) :=
      hasTerminal_nativePresheaves _
    IsColimitDiagram (C := topologicalNerve D) c.nerve ↔ c.ExhibitsHomotopyColimit :=
  (homotopyColimitRecognition c hI (singularEnrichmentHom_kanComplex D)).symm

/-- **HTT Remark 1.2.13.6 (colimits, printed Definition 1.2.13.4 reading).** In the topological
nerve of `D`, a strict enriched cocone on `F : I → Sing(D)` defines an initial object of the
undercategory in the sense of Definition 1.2.13.4 if and only if it exhibits its apex as a
homotopy colimit of `F`. -/
theorem StrictEnrichedCocone.isHInitial_topologicalNerve_iff_exhibitsHomotopyColimit
    (c : StrictEnrichedCocone F)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} I)) :=
      hasTerminal_nativePresheaves _
    SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl (SimplicialNerve I) Δ[0] ≫
            (c.nerve : simplicialRightCone (SimplicialNerve I) ⟶ topologicalNerve D))).symm
          ⟨c.nerve, rfl⟩) ↔
      c.ExhibitsHomotopyColimit := by
  have : (topologicalNerve D).Quasicategory := topologicalNerve_quasicategory D
  exact (isColimitDiagram_iff_isHInitial (C := topologicalNerve D) c.nerve).symm.trans
    (c.isColimitDiagram_topologicalNerve_iff_exhibitsHomotopyColimit hI)

/-- **HTT Remark 1.2.13.6 (limits, simplicial index).** Dual to the colimit statement: for a
small topological category `D`, a small fibrant simplicial category `I`, a simplicial functor
`F : I → Sing(D)` and a strict enriched cone `c` on `F`, the induced left-cone map into
`topologicalNerve D` is a limit diagram if and only if `c` exhibits its apex as a homotopy
limit of `F`. -/
theorem StrictEnrichedCone.isLimitDiagram_topologicalNerve_iff_exhibitsHomotopyLimit
    (c : StrictEnrichedCone F)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} Iᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    IsLimitDiagram (C := topologicalNerve D) c.nerve ↔ c.ExhibitsHomotopyLimit :=
  c.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit hI (singularEnrichmentHom_kanComplex D)

/-- **HTT Remark 1.2.13.6 (limits, printed Definition 1.2.13.4 reading).** In the topological
nerve of `D`, a strict enriched cone on `F : I → Sing(D)` defines a final object of the
overcategory in the sense of Definition 1.2.13.4 if and only if it exhibits its apex as a
homotopy limit of `F`. -/
theorem StrictEnrichedCone.isHFinal_topologicalNerve_iff_exhibitsHomotopyLimit
    (c : StrictEnrichedCone F)
    (hI : ∀ x y : I, (x ⟶[SSet.{u}] y).KanComplex) :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves (EnrichedCat.of SSet.{u} Iᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    SimplicialMap.IsHFinal
        ((simplicialOvercategoryVertexEquiv
          (simplicialJoinInr Δ[0] (SimplicialNerve I) ≫
            (c.nerve : simplicialLeftCone (SimplicialNerve I) ⟶ topologicalNerve D))).symm
          ⟨c.nerve, rfl⟩) ↔
      c.ExhibitsHomotopyLimit := by
  have : (topologicalNerve D).Quasicategory := topologicalNerve_quasicategory D
  exact (isLimitDiagram_iff_isHFinal (C := topologicalNerve D) c.nerve).symm.trans
    (c.isLimitDiagram_topologicalNerve_iff_exhibitsHomotopyLimit hI)

end SimplicialIndex

/-! ### Strict topological cocones and cones -/

section TopologicalDiagrams

variable {I D : TopologicalCategory.{u, u}} (F : I ⟶ D)

/-- A strict cocone on an enriched functor `F : I ⟶ D` between topological categories,
consisting of an apex `pt : D` and a compatible family of points in the mapping spaces
`Map_D(F(x), pt)`. -/
structure StrictTopologicalCocone where
  pt : D
  leg (x : I) :
    𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶
      (F.obj x ⟶[CompactlyGeneratedWeakHausdorff.{u}] pt)
  compatibility (x y : I) :
    (F.map x y ⊗ₘ leg y) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} (F.obj x) (F.obj y) pt =
      toUnit _ ≫ leg x

/-- A strict cone on an enriched functor `F : I ⟶ D` between topological categories,
consisting of an apex `pt : D` and a compatible family of points in the mapping spaces
`Map_D(pt, F(x))`. -/
structure StrictTopologicalCone where
  pt : D
  leg (x : I) :
    𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶
      (pt ⟶[CompactlyGeneratedWeakHausdorff.{u}] F.obj x)
  compatibility (x y : I) :
    (leg x ⊗ₘ F.map x y) ≫ eComp CompactlyGeneratedWeakHausdorff.{u} pt (F.obj x) (F.obj y) =
      toUnit _ ≫ leg y

namespace StrictTopologicalCocone

variable {F} (c : StrictTopologicalCocone F)

/-- Transport a strict topological cocone along `cgSingular` to a strict enriched cocone on the
singular enrichments. -/
@[expose] def toStrictEnrichedCocone :
    StrictEnrichedCocone
      (I := ForgetEnrichment SSet.{u} (singularEnrichment I))
      (C := ForgetEnrichment SSet.{u} (singularEnrichment D))
      (enrichedFunctorTransport (C := I) (D := D) cgSingular F) where
  pt := c.pt
  leg x := ε cgSingular ≫ cgSingular.map (c.leg x)
  compatibility x y := by
    let x' : I := x
    let y' : I := y
    change (cgSingular.map (F.map x' y') ⊗ₘ (ε cgSingular ≫ cgSingular.map (c.leg y'))) ≫
        μ cgSingular _ _ ≫
          cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} (F.obj x') (F.obj y') c.pt) =
      toUnit _ ≫ ε cgSingular ≫ cgSingular.map (c.leg x')
    have hSplit :
        cgSingular.map (F.map x' y') ⊗ₘ (ε cgSingular ≫ cgSingular.map (c.leg y')) =
          (𝟙 (cgSingular.obj (x' ⟶[CompactlyGeneratedWeakHausdorff.{u}] y')) ⊗ₘ ε cgSingular) ≫
            (cgSingular.map (F.map x' y') ⊗ₘ cgSingular.map (c.leg y')) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [hSplit, Category.assoc, μ_natural_assoc cgSingular (F.map x' y') (c.leg y'),
      ← Functor.map_comp, c.compatibility x' y', Functor.map_comp, ← Category.assoc,
      ← Category.assoc, ← Category.assoc (toUnit _)]
    congr 1
    exact (isTerminalTensorUnit.isTerminalObj cgSingular).hom_ext _ _

/-- The right-cone map on topological nerves determined by a strict topological cocone. -/
@[expose] def nerve : simplicialRightCone (topologicalNerve I) ⟶ topologicalNerve D :=
  c.toStrictEnrichedCocone.nerve

/-- The base of the nerve of a strict topological cocone is `topologicalNerveMap F`. -/
@[reassoc]
theorem nerve_base :
    simplicialRightConeDiagram.app (topologicalNerve I) ≫ c.nerve = topologicalNerveMap F :=
  c.toStrictEnrichedCocone.nerve_base

/-- The apex of the nerve of a strict topological cocone is the vertex corresponding to `c.pt`. -/
@[reassoc]
theorem nerve_apex :
    simplicialRightConePoint.app (topologicalNerve I) ≫ c.nerve =
      SSet.yonedaEquiv.symm
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (singularEnrichment D))).symm c.pt) :=
  c.toStrictEnrichedCocone.nerve_apex

/-- A strict topological cocone exhibits its apex as a homotopy colimit of `F` when its singular
transport satisfies the homotopy colimit test of Remark A.3.3.13. -/
def ExhibitsHomotopyColimit
    [HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (ForgetEnrichment SSet.{u} (singularEnrichment I))))] : Prop :=
  c.toStrictEnrichedCocone.ExhibitsHomotopyColimit

/-- **HTT Remark 1.2.13.6 (colimits, topological diagram).** For small topological categories
`I` and `D`, an enriched functor `F : I ⟶ D` and a strict topological cocone `c` on `F`, the
induced map `N(I)^▷ → N(D)` is a colimit diagram in `topologicalNerve D` if and only if `c`
exhibits `c.pt` as a homotopy colimit of `F`. -/
theorem isColimitDiagram_nerve_iff_exhibitsHomotopyColimit :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (ForgetEnrichment SSet.{u} (singularEnrichment I)))) :=
      hasTerminal_nativePresheaves _
    IsColimitDiagram c.nerve ↔ c.ExhibitsHomotopyColimit :=
  c.toStrictEnrichedCocone.isColimitDiagram_topologicalNerve_iff_exhibitsHomotopyColimit
    (singularEnrichmentHom_kanComplex I)

/-- **HTT Remark 1.2.13.6 (colimits, topological diagram, Definition 1.2.13.4 reading).**
For a strict topological cocone `c` on `F : I ⟶ D`, the induced vertex of the undercategory
`N(D)_{N(F)/}` is initial in the sense of Definition 1.2.13.4 if and only if `c` exhibits
`c.pt` as a homotopy colimit of `F`. -/
theorem isHInitial_nerve_iff_exhibitsHomotopyColimit :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (ForgetEnrichment SSet.{u} (singularEnrichment I)))) :=
      hasTerminal_nativePresheaves _
    SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl (topologicalNerve I) Δ[0] ≫ c.nerve)).symm ⟨c.nerve, rfl⟩) ↔
      c.ExhibitsHomotopyColimit :=
  c.toStrictEnrichedCocone.isHInitial_topologicalNerve_iff_exhibitsHomotopyColimit
    (singularEnrichmentHom_kanComplex I)

end StrictTopologicalCocone

namespace StrictTopologicalCone

variable {F} (c : StrictTopologicalCone F)

/-- Transport a strict topological cone along `cgSingular` to a strict enriched cone on the
singular enrichments. -/
@[expose] def toStrictEnrichedCone :
    StrictEnrichedCone
      (I := ForgetEnrichment SSet.{u} (singularEnrichment I))
      (C := ForgetEnrichment SSet.{u} (singularEnrichment D))
      (enrichedFunctorTransport (C := I) (D := D) cgSingular F) where
  pt := c.pt
  leg x := ε cgSingular ≫ cgSingular.map (c.leg x)
  compatibility x y := by
    let x' : I := x
    let y' : I := y
    change ((ε cgSingular ≫ cgSingular.map (c.leg x')) ⊗ₘ cgSingular.map (F.map x' y')) ≫
        μ cgSingular _ _ ≫
          cgSingular.map (eComp CompactlyGeneratedWeakHausdorff.{u} c.pt (F.obj x') (F.obj y')) =
      toUnit _ ≫ ε cgSingular ≫ cgSingular.map (c.leg y')
    have hSplit :
        (ε cgSingular ≫ cgSingular.map (c.leg x')) ⊗ₘ cgSingular.map (F.map x' y') =
          (ε cgSingular ⊗ₘ 𝟙 (cgSingular.obj (x' ⟶[CompactlyGeneratedWeakHausdorff.{u}] y'))) ≫
            (cgSingular.map (c.leg x') ⊗ₘ cgSingular.map (F.map x' y')) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [hSplit, Category.assoc, μ_natural_assoc cgSingular (c.leg x') (F.map x' y'),
      ← Functor.map_comp, c.compatibility x' y', Functor.map_comp, ← Category.assoc,
      ← Category.assoc, ← Category.assoc (toUnit _)]
    congr 1
    exact (isTerminalTensorUnit.isTerminalObj cgSingular).hom_ext _ _

/-- The left-cone map on topological nerves determined by a strict topological cone. -/
@[expose] def nerve : simplicialLeftCone (topologicalNerve I) ⟶ topologicalNerve D :=
  c.toStrictEnrichedCone.nerve

/-- The base of the nerve of a strict topological cone is `topologicalNerveMap F`. -/
@[reassoc]
theorem nerve_base :
    simplicialLeftConeDiagram.app (topologicalNerve I) ≫ c.nerve = topologicalNerveMap F :=
  c.toStrictEnrichedCone.nerve_base

/-- The apex of the nerve of a strict topological cone is the vertex corresponding to `c.pt`. -/
@[reassoc]
theorem nerve_apex :
    simplicialLeftConePoint.app (topologicalNerve I) ≫ c.nerve =
      SSet.yonedaEquiv.symm
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (singularEnrichment D))).symm c.pt) :=
  c.toStrictEnrichedCone.nerve_apex

/-- A strict topological cone exhibits its apex as a homotopy limit of `F` when its singular
transport satisfies the homotopy limit test (dual of Remark A.3.3.13). -/
def ExhibitsHomotopyLimit
    [HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (ForgetEnrichment SSet.{u} (singularEnrichment I))ᵒᵖ))] : Prop :=
  c.toStrictEnrichedCone.ExhibitsHomotopyLimit

/-- **HTT Remark 1.2.13.6 (limits, topological diagram).** For small topological categories `I`
and `D`, an enriched functor `F : I ⟶ D` and a strict topological cone `c` on `F`, the induced
map `N(I)^◁ → N(D)` is a limit diagram in `topologicalNerve D` if and only if `c` exhibits
`c.pt` as a homotopy limit of `F`. -/
theorem isLimitDiagram_nerve_iff_exhibitsHomotopyLimit :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (ForgetEnrichment SSet.{u} (singularEnrichment I))ᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    IsLimitDiagram c.nerve ↔ c.ExhibitsHomotopyLimit :=
  c.toStrictEnrichedCone.isLimitDiagram_topologicalNerve_iff_exhibitsHomotopyLimit
    (singularEnrichmentHom_kanComplex I)

/-- **HTT Remark 1.2.13.6 (limits, topological diagram, Definition 1.2.13.4 reading).**
For a strict topological cone `c` on `F : I ⟶ D`, the induced vertex of the overcategory
`N(D)_{/N(F)}` is final in the sense of Definition 1.2.13.4 if and only if `c` exhibits `c.pt`
as a homotopy limit of `F`. -/
theorem isHFinal_nerve_iff_exhibitsHomotopyLimit :
    letI : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u} (ForgetEnrichment SSet.{u} (singularEnrichment I))ᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    SimplicialMap.IsHFinal
        ((simplicialOvercategoryVertexEquiv
          (simplicialJoinInr Δ[0] (topologicalNerve I) ≫ c.nerve)).symm ⟨c.nerve, rfl⟩) ↔
      c.ExhibitsHomotopyLimit :=
  c.toStrictEnrichedCone.isHFinal_topologicalNerve_iff_exhibitsHomotopyLimit
    (singularEnrichmentHom_kanComplex I)

end StrictTopologicalCone

end TopologicalDiagrams

end

end HigherToposTheory
