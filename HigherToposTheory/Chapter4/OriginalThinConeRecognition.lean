module

public import HigherToposTheory.Chapter4.ConeRepresentablePresheaves
public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalConeLegData
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda

/-!
# The original thin cocone and its representable transformation

The transformation for HTT 4.2.4.1 starts at the diagonal representable of
the supplied apex. Its targets are the original opposite diagram of
representables and the specified replacement of that diagram.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.NativeCoherentOpposite (O)
open HigherToposTheory.SimplicialPresheaf (nativeYoneda)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)

local notation "B" => EnrichedCat.of SSet C
local notation "Psh" => StrictEnrichedCocone.Presheaves (O B)
local notation "Diagrams" => EnrichedFunctorCategory SSet Iᵒᵖ Psh

/-- The original covariant representable as an object of the enriched
presheaf category. -/
@[expose] def originalRepresentable (x : C) : Psh :=
  @of SSet.{u} _ _ (O B)ᵒᵖ SSet.{u} _ (MonoidalClosed.enrichedCategorySelf _)
    (coneCovariantRepresentable (C := B) x)

/-- The wide diagram category uses the original small opposite index. -/
abbrev OppositePresheafDiagrams (I C : Type u)
    [SmallCategory I] [SimplicialCategory I] [SmallCategory C] [SimplicialCategory C] :=
  EnrichedFunctorCategory SSet.{u} Iᵒᵖ
    (StrictEnrichedCocone.Presheaves (O (EnrichedCat.of SSet.{u} C)))

/-- The literal diagram of covariant representables on the opposite index. -/
def originalOppositeRepresentableDiagram
    (F : EnrichedFunctor SSet.{u} I C) : OppositePresheafDiagrams I C :=
  covariantRepresentableDiagram (I := I) (C := C) (F := F)

/-- The diagonal diagram of the given covariant representable. -/
@[expose] def originalRepresentableDiagonal (x : C) : OppositePresheafDiagrams I C :=
  of (LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u} Iᵒᵖ
    (originalRepresentable x))

/-- The Yoneda image of the original leg. -/
def originalRepresentableLegPoint (i : Iᵒᵖ) :
    𝟙_ SSet.{u} ⟶ (originalRepresentable c.pt ⟶[SSet.{u}]
      (originalOppositeRepresentableDiagram F).toEnrichedFunctor.obj i) := by
  unfold originalOppositeRepresentableDiagram
  exact c.legPoint i

/-- The transformation from the diagonal at the literal apex to the original
opposite Yoneda diagram, with its specified enriched legs. -/
def originalRepresentableTransformation :
    originalRepresentableDiagonal (I := I) c.pt ⟶ originalOppositeRepresentableDiagram F := by
  let A : Psh := c.apexRepresentable
  let G : Diagrams := covariantRepresentableDiagram (F := F)
  let p : ∀ i : Iᵒᵖ, 𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] G.toEnrichedFunctor.obj i) :=
    fun i ↦ c.legPoint i
  unfold originalOppositeRepresentableDiagram originalRepresentableDiagonal
  refine @fromDiagonalPoints Iᵒᵖ inferInstance Psh inferInstance inferInstance A G p ?_
  intro i j
  exact c.legPoint_naturality i j

/-- Each component of the transformation is the Yoneda image of that leg. -/
theorem originalRepresentableTransformation_component (i : Iᵒᵖ) :
    eHomEquiv SSet.{u} (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) c.originalRepresentableTransformation i) = c.originalRepresentableLegPoint i := by
  let A : Psh := c.apexRepresentable
  let G : Diagrams := covariantRepresentableDiagram (F := F)
  let p : ∀ i : Iᵒᵖ, 𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] G.toEnrichedFunctor.obj i) :=
    fun i ↦ c.legPoint i
  have h := @fromDiagonalPoints_component Iᵒᵖ inferInstance Psh inferInstance inferInstance
    A G p (fun j k ↦ c.legPoint_naturality j k) i
  exact (congrArg (eHomEquiv SSet.{u}) h).trans (Equiv.apply_symm_apply _ _)

/-- The map into the fixed replacement is the composite with the supplied
replacement arrow. -/
@[expose] def originalReplacementTransformation {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) :
    originalRepresentableDiagonal (I := I) c.pt ⟶ R :=
  c.originalRepresentableTransformation ≫ r
local notation "atIndex" => component (V := SSet) (C := Iᵒᵖ) (A := Psh)

/-- The component of the composite is the original representable leg followed
by the corresponding component of the fixed replacement. -/
theorem originalReplacementTransformation_component {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) (i : Iᵒᵖ) :
    atIndex (c.originalReplacementTransformation r) i =
      atIndex c.originalRepresentableTransformation i ≫ atIndex r i :=
  component_comp (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) c.originalRepresentableTransformation r i

end

end HigherToposTheory.StrictEnrichedCocone
