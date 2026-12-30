module

public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter4.StrictDiagramConeNerves
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import Mathlib.CategoryTheory.Category.ULift

/-!
# Strict ordinary diagrams in the actual bifibrant nerve
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open scoped Simplicial

namespace HigherToposTheory

universe u v w

noncomputable section
attribute [local instance] CategoryTheory.uliftCategory

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The actual coherent nerve of the full enrichment on the bifibrant objects. -/
abbrev modelBifibrantNerve (A : Type v) [Category.{w} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] : SSet.{max u v} :=
  simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, v, w, 0} A)

/-- Regard a pointwise bifibrant diagram as a diagram in the full subcategory. -/
def pointwiseBifibrantDiagram (F : I ⥤ A)
    (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) : I ⥤ BifibrantObject A where
  obj j := ⟨F.obj j, h j⟩
  map f := ObjectProperty.homMk (F.map f)
  map_id j := ObjectProperty.hom_ext _ (F.map_id j)
  map_comp f g := ObjectProperty.hom_ext _ (F.map_comp f g)

private def liftedBifibrantOrdinary (A : Type v) [Category.{w} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] :
    BifibrantObject A ⥤
      ForgetEnrichment SSet.{max u v} (bifibrantSimplicialCategory.{u, v, w, 0} A) := by
  let B := ULift.{u} (BifibrantObject A)
  let : Category.{w} B := inferInstanceAs (Category.{w} (ULift.{u} (BifibrantObject A)))
  let : EnrichedOrdinaryCategory SSet.{u} B :=
    { __ := uliftEnrichment (BifibrantObject A)
      homEquiv := eHomEquiv SSet.{u} (C := BifibrantObject A)
      homEquiv_id X := eHomEquiv_id SSet.{u} X.down
      homEquiv_comp {X Y Z} f g := eHomEquiv_comp SSet.{u}
        (show X.down ⟶ Y.down from f) (show Y.down ⟶ Z.down from g) }
  exact ULift.upFunctor ⋙ ForgetEnrichment.equivInverse SSet.{u} B ⋙
    (SplitUniverseQuillen.ordinaryEquiv.{u, v} B).functor

/-- The nerve of a strict diagram on the full bifibrant subcategory, at
the fixed universe of the actual model-category nerve. -/
def bifibrantDiagramNerve (F : I ⥤ BifibrantObject A) :
    (SSet.uliftFunctor.{v, u}).obj (nerve I) ⟶ modelBifibrantNerve.{u, v, w} A :=
  liftedStrictDiagramNerve (F ⋙ liftedBifibrantOrdinary A)

/-- Regard the supplied strict cocone with bifibrant apex as a cocone inside the
full subcategory. The legs are its original morphisms. -/
def pointwiseBifibrantCocone {F : I ⥤ A}
    (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cocone F)
    (hc : IsCofibrant c.pt ∧ IsFibrant c.pt) : Cocone (pointwiseBifibrantDiagram F h) where
  pt := ⟨c.pt, hc⟩
  ι :=
    { app := fun j ↦ ObjectProperty.homMk (c.ι.app j)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (c.ι.naturality f) }

/-- Regard the supplied strict cone with bifibrant apex as a cone inside the
full subcategory. The legs are its original morphisms. -/
def pointwiseBifibrantCone {F : I ⥤ A}
    (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j)) (c : Cone F)
    (hc : IsCofibrant c.pt ∧ IsFibrant c.pt) : Cone (pointwiseBifibrantDiagram F h) where
  pt := ⟨c.pt, hc⟩
  π :=
    { app := fun j ↦ ObjectProperty.homMk (c.π.app j)
      naturality := fun _ _ f ↦ ObjectProperty.hom_ext _ (c.π.naturality f) }

/-- The strict cocone in the coherent nerve of the actual model-category objects. -/
def bifibrantCoconeNerve {F : I ⥤ BifibrantObject A} (c : Cocone F) :
    simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶ modelBifibrantNerve.{u, v, w} A :=
  strictCoconeNerve ((liftedBifibrantOrdinary A).mapCocone c)

/-- The strict cone in the coherent nerve of the actual model-category objects. -/
def bifibrantConeNerve {F : I ⥤ BifibrantObject A} (c : Cone F) :
    simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj (nerve I)) ⟶ modelBifibrantNerve.{u, v, w} A :=
  strictConeNerve ((liftedBifibrantOrdinary A).mapCone c)

@[reassoc]
theorem bifibrantCoconeNerve_base {F : I ⥤ BifibrantObject A} (c : Cocone F) :
    simplicialRightConeDiagram.app _ ≫ bifibrantCoconeNerve c = bifibrantDiagramNerve F :=
  strictCoconeNerve_base _

@[reassoc]
theorem bifibrantConeNerve_base {F : I ⥤ BifibrantObject A} (c : Cone F) :
    simplicialLeftConeDiagram.app _ ≫ bifibrantConeNerve c = bifibrantDiagramNerve F :=
  strictConeNerve_base _

end

end HigherToposTheory
