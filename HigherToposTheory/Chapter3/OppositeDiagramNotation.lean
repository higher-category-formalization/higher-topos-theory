module

public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
public import HigherToposTheory.Chapter3.MarkedOpposite
public import HigherToposTheory.Chapter3.MarkedOppositeFamily
import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Objectwise opposite diagrams of simplicial and marked simplicial sets

[HTT Notation 3.2.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
(April 9, 2017, printed p. 197).

For a small category `C` (and more generally any category `C`) and a diagram `f : C ⥤ SSet`,
the objectwise opposite diagram `fᵒᵖ : C ⥤ SSet` is `oppositeSimplicialDiagram f := f ⋙ SSet.opFunctor`,
sending each `c : C` to `(f.obj c).op` and each morphism `g : c ⟶ d` to `SSet.opFunctor.map (f.map g)`,
while leaving the indexing category `C` unchanged. Analogously, for a diagram of marked simplicial sets
`f : C ⥤ MarkedSSet`, `oppositeMarkedDiagram f := f ⋙ MarkedSSet.oppositeFunctor` sends each `c : C`
to `(f.obj c).op` and each morphism `g : c ⟶ d` to `MarkedSSet.oppositeFunctor.map (f.map g)`.

Both constructions are functorial in `f` (`oppositeSimplicialDiagramFunctor`,
`oppositeMarkedDiagramFunctor`) and form involutive autoequivalences of the respective diagram
categories (`oppositeSimplicialDiagramEquivalence`, `oppositeMarkedDiagramEquivalence`), with
canonical double-opposite isomorphisms `(fᵒᵖ)ᵒᵖ ≅ f`.

We also establish compatibility of objectwise opposite diagrams with:
* the forgetful functor `MarkedSSet.forget` (`oppositeMarkedDiagram_comp_forget`,
  `oppositeMarkedDiagramForgetIso`, `oppositeMarkedDiagramFunctorForgetIso`);
* the minimal (`flat`) and maximal (`sharp`) markings (`oppositeMarkedDiagramFlatIso`,
  `oppositeMarkedDiagramFunctorFlatIso`, `oppositeMarkedDiagramSharpIso`,
  `oppositeMarkedDiagramFunctorSharpIso`);
* natural markings: for diagrams of quasicategories marked at their equivalences
  (`oppositeMarkedDiagramNaturalQuasicategoryIso`), and for diagrams of Cartesian and coCartesian
  fibrations over a base diagram (`oppositeMarkedDiagramNaturalCartesianIso`,
  `oppositeMarkedDiagramNaturalCocartesianIso`), where objectwise opposition exchanges Cartesian
  and coCartesian natural markings.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

section SimplicialDiagrams

variable {C : Type u} [Category.{w} C]

/-- HTT Notation 3.2.5.9 (simplicial case). The objectwise opposite `fᵒᵖ : C ⥤ SSet` of a
diagram `f : C ⥤ SSet`, given by `fᵒᵖ(c) = f(c)ᵒᵖ` while keeping the indexing category `C`
unchanged. -/
abbrev oppositeSimplicialDiagram (f : C ⥤ SSet.{v}) : C ⥤ SSet.{v} :=
  f ⋙ SSet.opFunctor

@[simp]
theorem oppositeSimplicialDiagram_obj (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeSimplicialDiagram f).obj c = (f.obj c).op :=
  rfl

@[simp]
theorem oppositeSimplicialDiagram_map (f : C ⥤ SSet.{v}) {c d : C} (g : c ⟶ d) :
    (oppositeSimplicialDiagram f).map g = SSet.opFunctor.map (f.map g) :=
  rfl

/-- HTT Notation 3.2.5.9 (simplicial case): objectwise opposite as an endofunctor on
`C ⥤ SSet`. -/
abbrev oppositeSimplicialDiagramFunctor (C : Type u) [Category.{w} C] :
    (C ⥤ SSet.{v}) ⥤ (C ⥤ SSet.{v}) :=
  (Functor.whiskeringRight C SSet.{v} SSet.{v}).obj SSet.opFunctor

@[simp]
theorem oppositeSimplicialDiagramFunctor_obj (f : C ⥤ SSet.{v}) :
    (oppositeSimplicialDiagramFunctor C).obj f = oppositeSimplicialDiagram f :=
  rfl

@[simp]
theorem oppositeSimplicialDiagramFunctor_map_app {f g : C ⥤ SSet.{v}} (η : f ⟶ g) (c : C) :
    ((oppositeSimplicialDiagramFunctor C).map η).app c = SSet.opFunctor.map (η.app c) :=
  rfl

/-- Applying the objectwise opposite twice to a simplicial diagram recovers it up to canonical
natural isomorphism `(fᵒᵖ)ᵒᵖ ≅ f`. -/
def oppositeSimplicialDiagramOpOpIso (f : C ⥤ SSet.{v}) :
    oppositeSimplicialDiagram (oppositeSimplicialDiagram f) ≅ f :=
  Functor.associator f SSet.opFunctor SSet.opFunctor ≪≫
    Functor.isoWhiskerLeft f SSet.opFunctorCompOpFunctorIso ≪≫ Functor.rightUnitor f

@[simp]
theorem oppositeSimplicialDiagramOpOpIso_hom_app (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeSimplicialDiagramOpOpIso f).hom.app c =
      SSet.opFunctorCompOpFunctorIso.hom.app (f.obj c) := by
  simp [oppositeSimplicialDiagramOpOpIso]

@[simp]
theorem oppositeSimplicialDiagramOpOpIso_inv_app (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeSimplicialDiagramOpOpIso f).inv.app c =
      SSet.opFunctorCompOpFunctorIso.inv.app (f.obj c) := by
  simp [oppositeSimplicialDiagramOpOpIso]

/-- Objectwise opposite on `C ⥤ SSet` is an involution up to canonical natural isomorphism. -/
def oppositeSimplicialDiagramFunctorCompIso (C : Type u) [Category.{w} C] :
    oppositeSimplicialDiagramFunctor.{u, v, w} C ⋙ oppositeSimplicialDiagramFunctor C ≅
      𝟭 (C ⥤ SSet.{v}) :=
  NatIso.ofComponents oppositeSimplicialDiagramOpOpIso fun {f g} η ↦ by
    apply NatTrans.ext
    funext c
    change SSet.opFunctor.map (SSet.opFunctor.map (η.app c)) ≫
        (oppositeSimplicialDiagramOpOpIso g).hom.app c =
      (oppositeSimplicialDiagramOpOpIso f).hom.app c ≫ η.app c
    rw [oppositeSimplicialDiagramOpOpIso_hom_app, oppositeSimplicialDiagramOpOpIso_hom_app]
    exact SSet.opFunctorCompOpFunctorIso.hom.naturality (η.app c)

@[simp]
theorem oppositeSimplicialDiagramFunctorCompIso_hom_app (f : C ⥤ SSet.{v}) :
    (oppositeSimplicialDiagramFunctorCompIso C).hom.app f =
      (oppositeSimplicialDiagramOpOpIso f).hom :=
  rfl

@[simp]
theorem oppositeSimplicialDiagramFunctorCompIso_inv_app (f : C ⥤ SSet.{v}) :
    (oppositeSimplicialDiagramFunctorCompIso C).inv.app f =
      (oppositeSimplicialDiagramOpOpIso f).inv :=
  rfl

/-- Objectwise opposite is an involutive autoequivalence of `C ⥤ SSet`. -/
def oppositeSimplicialDiagramEquivalence (C : Type u) [Category.{w} C] :
    (C ⥤ SSet.{v}) ≌ (C ⥤ SSet.{v}) :=
  CategoryTheory.Equivalence.mk
    (oppositeSimplicialDiagramFunctor C)
    (oppositeSimplicialDiagramFunctor C)
    (oppositeSimplicialDiagramFunctorCompIso C).symm
    (oppositeSimplicialDiagramFunctorCompIso C)

@[simp]
theorem oppositeSimplicialDiagramEquivalence_functor (C : Type u) [Category.{w} C] :
    (oppositeSimplicialDiagramEquivalence.{u, v, w} C).functor =
      oppositeSimplicialDiagramFunctor C :=
  rfl

@[simp]
theorem oppositeSimplicialDiagramEquivalence_inverse (C : Type u) [Category.{w} C] :
    (oppositeSimplicialDiagramEquivalence.{u, v, w} C).inverse =
      oppositeSimplicialDiagramFunctor C :=
  rfl

instance oppositeSimplicialDiagramFunctor_isEquivalence (C : Type u) [Category.{w} C] :
    (oppositeSimplicialDiagramFunctor.{u, v, w} C).IsEquivalence :=
  (oppositeSimplicialDiagramEquivalence C).isEquivalence_functor

end SimplicialDiagrams

section MarkedDiagrams

variable {C : Type u} [Category.{w} C]

/-- HTT Notation 3.2.5.9 (marked simplicial case). The objectwise opposite `fᵒᵖ : C ⥤ MarkedSSet`
of a diagram `f : C ⥤ MarkedSSet`, given by `fᵒᵖ(c) = f(c)ᵒᵖ` while keeping the indexing category
`C` unchanged. -/
abbrev oppositeMarkedDiagram (f : C ⥤ MarkedSSet.{v}) : C ⥤ MarkedSSet.{v} :=
  f ⋙ MarkedSSet.oppositeFunctor

@[simp]
theorem oppositeMarkedDiagram_obj (f : C ⥤ MarkedSSet.{v}) (c : C) :
    (oppositeMarkedDiagram f).obj c = (f.obj c).op :=
  rfl

@[simp]
theorem oppositeMarkedDiagram_map (f : C ⥤ MarkedSSet.{v}) {c d : C} (g : c ⟶ d) :
    (oppositeMarkedDiagram f).map g = MarkedSSet.oppositeFunctor.map (f.map g) :=
  rfl

@[simp]
theorem oppositeMarkedDiagram_map_hom (f : C ⥤ MarkedSSet.{v}) {c d : C} (g : c ⟶ d) :
    ((oppositeMarkedDiagram f).map g).hom = SSet.opFunctor.map (f.map g).hom :=
  rfl

/-- An edge of `(fᵒᵖ)(c)` is marked if and only if the reversed edge of `f(c)` is marked. -/
theorem mem_oppositeMarkedDiagram_marked_iff (f : C ⥤ MarkedSSet.{v}) (c : C)
    (e : (Δ[1] : SSet.{v}) ⟶ (f.obj c).obj.op) :
    e ∈ ((oppositeMarkedDiagram f).obj c).marked ↔ MarkedSSet.unopEdge e ∈ (f.obj c).marked :=
  Iff.rfl

/-- HTT Notation 3.2.5.9 (marked simplicial case): objectwise opposite as an endofunctor on
`C ⥤ MarkedSSet`. -/
abbrev oppositeMarkedDiagramFunctor (C : Type u) [Category.{w} C] :
    (C ⥤ MarkedSSet.{v}) ⥤ (C ⥤ MarkedSSet.{v}) :=
  (Functor.whiskeringRight C MarkedSSet.{v} MarkedSSet.{v}).obj MarkedSSet.oppositeFunctor

@[simp]
theorem oppositeMarkedDiagramFunctor_obj (f : C ⥤ MarkedSSet.{v}) :
    (oppositeMarkedDiagramFunctor C).obj f = oppositeMarkedDiagram f :=
  rfl

@[simp]
theorem oppositeMarkedDiagramFunctor_map_app {f g : C ⥤ MarkedSSet.{v}} (η : f ⟶ g) (c : C) :
    ((oppositeMarkedDiagramFunctor C).map η).app c = MarkedSSet.oppositeFunctor.map (η.app c) :=
  rfl

/-- Applying the objectwise opposite twice to a marked simplicial diagram recovers it up to
canonical natural isomorphism `(fᵒᵖ)ᵒᵖ ≅ f`. -/
def oppositeMarkedDiagramOpOpIso (f : C ⥤ MarkedSSet.{v}) :
    oppositeMarkedDiagram (oppositeMarkedDiagram f) ≅ f :=
  Functor.associator f MarkedSSet.oppositeFunctor MarkedSSet.oppositeFunctor ≪≫
    Functor.isoWhiskerLeft f MarkedSSet.oppositeFunctorCompIso ≪≫ Functor.rightUnitor f

@[simp]
theorem oppositeMarkedDiagramOpOpIso_hom_app (f : C ⥤ MarkedSSet.{v}) (c : C) :
    (oppositeMarkedDiagramOpOpIso f).hom.app c = (MarkedSSet.opOpIso (f.obj c)).hom := by
  change (𝟙 _ ≫ (MarkedSSet.opOpIso (f.obj c)).hom) ≫ 𝟙 _ = (MarkedSSet.opOpIso (f.obj c)).hom
  rw [Category.id_comp, Category.comp_id]

@[simp]
theorem oppositeMarkedDiagramOpOpIso_inv_app (f : C ⥤ MarkedSSet.{v}) (c : C) :
    (oppositeMarkedDiagramOpOpIso f).inv.app c = (MarkedSSet.opOpIso (f.obj c)).inv := by
  change (𝟙 _ ≫ (MarkedSSet.opOpIso (f.obj c)).inv) ≫ 𝟙 _ = (MarkedSSet.opOpIso (f.obj c)).inv
  rw [Category.id_comp, Category.comp_id]

/-- Objectwise opposite on `C ⥤ MarkedSSet` is an involution up to canonical natural
isomorphism. -/
def oppositeMarkedDiagramFunctorCompIso (C : Type u) [Category.{w} C] :
    oppositeMarkedDiagramFunctor.{u, v, w} C ⋙ oppositeMarkedDiagramFunctor C ≅
      𝟭 (C ⥤ MarkedSSet.{v}) :=
  NatIso.ofComponents oppositeMarkedDiagramOpOpIso fun {f g} η ↦ by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    change ((MarkedSSet.oppositeFunctor.map (MarkedSSet.oppositeFunctor.map (η.app c)) ≫
        (oppositeMarkedDiagramOpOpIso g).hom.app c)).hom =
      ((oppositeMarkedDiagramOpOpIso f).hom.app c ≫ η.app c).hom
    rw [oppositeMarkedDiagramOpOpIso_hom_app, oppositeMarkedDiagramOpOpIso_hom_app]
    exact SSet.opFunctorCompOpFunctorIso.hom.naturality (η.app c).hom

@[simp]
theorem oppositeMarkedDiagramFunctorCompIso_hom_app (f : C ⥤ MarkedSSet.{v}) :
    (oppositeMarkedDiagramFunctorCompIso C).hom.app f = (oppositeMarkedDiagramOpOpIso f).hom :=
  rfl

@[simp]
theorem oppositeMarkedDiagramFunctorCompIso_inv_app (f : C ⥤ MarkedSSet.{v}) :
    (oppositeMarkedDiagramFunctorCompIso C).inv.app f = (oppositeMarkedDiagramOpOpIso f).inv :=
  rfl

/-- Objectwise opposite is an involutive autoequivalence of `C ⥤ MarkedSSet`. -/
def oppositeMarkedDiagramEquivalence (C : Type u) [Category.{w} C] :
    (C ⥤ MarkedSSet.{v}) ≌ (C ⥤ MarkedSSet.{v}) :=
  CategoryTheory.Equivalence.mk
    (oppositeMarkedDiagramFunctor C)
    (oppositeMarkedDiagramFunctor C)
    (oppositeMarkedDiagramFunctorCompIso C).symm
    (oppositeMarkedDiagramFunctorCompIso C)

@[simp]
theorem oppositeMarkedDiagramEquivalence_functor (C : Type u) [Category.{w} C] :
    (oppositeMarkedDiagramEquivalence.{u, v, w} C).functor = oppositeMarkedDiagramFunctor C :=
  rfl

@[simp]
theorem oppositeMarkedDiagramEquivalence_inverse (C : Type u) [Category.{w} C] :
    (oppositeMarkedDiagramEquivalence.{u, v, w} C).inverse = oppositeMarkedDiagramFunctor C :=
  rfl

instance oppositeMarkedDiagramFunctor_isEquivalence (C : Type u) [Category.{w} C] :
    (oppositeMarkedDiagramFunctor.{u, v, w} C).IsEquivalence :=
  (oppositeMarkedDiagramEquivalence C).isEquivalence_functor

end MarkedDiagrams

section ForgetFlatSharpCompatibility

variable {C : Type u} [Category.{w} C]

/-- Forgetting markings strictly commutes with taking objectwise opposite diagrams. -/
theorem oppositeMarkedDiagram_comp_forget (f : C ⥤ MarkedSSet.{v}) :
    oppositeMarkedDiagram f ⋙ MarkedSSet.forget =
      oppositeSimplicialDiagram (f ⋙ MarkedSSet.forget) :=
  rfl

/-- Natural isomorphism `(fᵒᵖ) ⋙ forget ≅ (f ⋙ forget)ᵒᵖ` (with identity components). -/
def oppositeMarkedDiagramForgetIso (f : C ⥤ MarkedSSet.{v}) :
    oppositeMarkedDiagram f ⋙ MarkedSSet.forget ≅
      oppositeSimplicialDiagram (f ⋙ MarkedSSet.forget) :=
  Iso.refl _

@[simp]
theorem oppositeMarkedDiagramForgetIso_hom_app (f : C ⥤ MarkedSSet.{v}) (c : C) :
    (oppositeMarkedDiagramForgetIso f).hom.app c = 𝟙 (f.obj c).obj.op :=
  rfl

/-- Functorial compatibility of objectwise opposite diagrams with `MarkedSSet.forget`. -/
def oppositeMarkedDiagramFunctorForgetIso (C : Type u) [Category.{w} C] :
    oppositeMarkedDiagramFunctor.{u, v, w} C ⋙
        (Functor.whiskeringRight C MarkedSSet.{v} SSet.{v}).obj MarkedSSet.forget ≅
      (Functor.whiskeringRight C MarkedSSet.{v} SSet.{v}).obj MarkedSSet.forget ⋙
        oppositeSimplicialDiagramFunctor C :=
  NatIso.ofComponents oppositeMarkedDiagramForgetIso fun {f g} η ↦ by
    apply NatTrans.ext
    funext c
    change SSet.opFunctor.map (η.app c).hom ≫ 𝟙 _ = 𝟙 _ ≫ SSet.opFunctor.map (η.app c).hom
    rw [Category.comp_id, Category.id_comp]

@[simp]
theorem oppositeMarkedDiagramFunctorForgetIso_hom_app (f : C ⥤ MarkedSSet.{v}) :
    (oppositeMarkedDiagramFunctorForgetIso C).hom.app f = (oppositeMarkedDiagramForgetIso f).hom :=
  rfl

namespace MarkedSSet

/-- The minimal marking functor `flat` commutes with opposite up to natural isomorphism. -/
def flatOppositeNatIso : flat.{v} ⋙ oppositeFunctor ≅ SSet.opFunctor ⋙ flat :=
  NatIso.ofComponents flatOppositeIso fun {X Y} f ↦ by
    apply MarkedSSet.hom_ext
    change SSet.opFunctor.map f ≫ 𝟙 Y.op = 𝟙 X.op ≫ SSet.opFunctor.map f
    rw [Category.comp_id, Category.id_comp]

@[simp]
theorem flatOppositeNatIso_hom_app (X : SSet.{v}) :
    flatOppositeNatIso.hom.app X = (flatOppositeIso X).hom :=
  rfl

@[simp]
theorem flatOppositeNatIso_inv_app (X : SSet.{v}) :
    flatOppositeNatIso.inv.app X = (flatOppositeIso X).inv :=
  rfl

/-- The maximal marking functor `sharp` commutes with opposite up to natural isomorphism. -/
def sharpOppositeNatIso : sharp.{v} ⋙ oppositeFunctor ≅ SSet.opFunctor ⋙ sharp :=
  NatIso.ofComponents sharpOppositeIso fun {X Y} f ↦ by
    apply MarkedSSet.hom_ext
    change SSet.opFunctor.map f ≫ 𝟙 Y.op = 𝟙 X.op ≫ SSet.opFunctor.map f
    rw [Category.comp_id, Category.id_comp]

@[simp]
theorem sharpOppositeNatIso_hom_app (X : SSet.{v}) :
    sharpOppositeNatIso.hom.app X = (sharpOppositeIso X).hom :=
  rfl

@[simp]
theorem sharpOppositeNatIso_inv_app (X : SSet.{v}) :
    sharpOppositeNatIso.inv.app X = (sharpOppositeIso X).inv :=
  rfl

end MarkedSSet

/-- Compatibility of objectwise opposite diagrams with minimal (`flat`) markings:
`(f ⋙ flat)ᵒᵖ ≅ fᵒᵖ ⋙ flat`. -/
def oppositeMarkedDiagramFlatIso (f : C ⥤ SSet.{v}) :
    oppositeMarkedDiagram (f ⋙ MarkedSSet.flat) ≅
      oppositeSimplicialDiagram f ⋙ MarkedSSet.flat :=
  Functor.associator f MarkedSSet.flat MarkedSSet.oppositeFunctor ≪≫
    Functor.isoWhiskerLeft f MarkedSSet.flatOppositeNatIso ≪≫
    (Functor.associator f SSet.opFunctor MarkedSSet.flat).symm

@[simp]
theorem oppositeMarkedDiagramFlatIso_hom_app (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeMarkedDiagramFlatIso f).hom.app c = (MarkedSSet.flatOppositeIso (f.obj c)).hom := by
  dsimp [oppositeMarkedDiagramFlatIso]
  rw [Category.id_comp, Category.comp_id]

@[simp]
theorem oppositeMarkedDiagramFlatIso_inv_app (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeMarkedDiagramFlatIso f).inv.app c = (MarkedSSet.flatOppositeIso (f.obj c)).inv := by
  dsimp [oppositeMarkedDiagramFlatIso]
  rw [Category.id_comp, Category.comp_id]

/-- Functorial compatibility of objectwise opposite diagrams with `MarkedSSet.flat`. -/
def oppositeMarkedDiagramFunctorFlatIso (C : Type u) [Category.{w} C] :
    (Functor.whiskeringRight C SSet.{v} MarkedSSet.{v}).obj MarkedSSet.flat ⋙
        oppositeMarkedDiagramFunctor.{u, v, w} C ≅
      oppositeSimplicialDiagramFunctor C ⋙
        (Functor.whiskeringRight C SSet.{v} MarkedSSet.{v}).obj MarkedSSet.flat :=
  NatIso.ofComponents oppositeMarkedDiagramFlatIso fun {f g} η ↦ by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    change (MarkedSSet.oppositeFunctor.map (MarkedSSet.flat.map (η.app c)) ≫
        (oppositeMarkedDiagramFlatIso g).hom.app c).hom =
      ((oppositeMarkedDiagramFlatIso f).hom.app c ≫
        MarkedSSet.flat.map (SSet.opFunctor.map (η.app c))).hom
    rw [oppositeMarkedDiagramFlatIso_hom_app, oppositeMarkedDiagramFlatIso_hom_app]
    change SSet.opFunctor.map (η.app c) ≫ 𝟙 _ = 𝟙 _ ≫ SSet.opFunctor.map (η.app c)
    rw [Category.comp_id, Category.id_comp]

@[simp]
theorem oppositeMarkedDiagramFunctorFlatIso_hom_app (f : C ⥤ SSet.{v}) :
    (oppositeMarkedDiagramFunctorFlatIso C).hom.app f = (oppositeMarkedDiagramFlatIso f).hom :=
  rfl

/-- Compatibility of objectwise opposite diagrams with maximal (`sharp`) markings:
`(f ⋙ sharp)ᵒᵖ ≅ fᵒᵖ ⋙ sharp`. -/
def oppositeMarkedDiagramSharpIso (f : C ⥤ SSet.{v}) :
    oppositeMarkedDiagram (f ⋙ MarkedSSet.sharp) ≅
      oppositeSimplicialDiagram f ⋙ MarkedSSet.sharp :=
  Functor.associator f MarkedSSet.sharp MarkedSSet.oppositeFunctor ≪≫
    Functor.isoWhiskerLeft f MarkedSSet.sharpOppositeNatIso ≪≫
    (Functor.associator f SSet.opFunctor MarkedSSet.sharp).symm

@[simp]
theorem oppositeMarkedDiagramSharpIso_hom_app (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeMarkedDiagramSharpIso f).hom.app c = (MarkedSSet.sharpOppositeIso (f.obj c)).hom := by
  dsimp [oppositeMarkedDiagramSharpIso]
  rw [Category.id_comp, Category.comp_id]

@[simp]
theorem oppositeMarkedDiagramSharpIso_inv_app (f : C ⥤ SSet.{v}) (c : C) :
    (oppositeMarkedDiagramSharpIso f).inv.app c = (MarkedSSet.sharpOppositeIso (f.obj c)).inv := by
  dsimp [oppositeMarkedDiagramSharpIso]
  rw [Category.id_comp, Category.comp_id]

/-- Functorial compatibility of objectwise opposite diagrams with `MarkedSSet.sharp`. -/
def oppositeMarkedDiagramFunctorSharpIso (C : Type u) [Category.{w} C] :
    (Functor.whiskeringRight C SSet.{v} MarkedSSet.{v}).obj MarkedSSet.sharp ⋙
        oppositeMarkedDiagramFunctor.{u, v, w} C ≅
      oppositeSimplicialDiagramFunctor C ⋙
        (Functor.whiskeringRight C SSet.{v} MarkedSSet.{v}).obj MarkedSSet.sharp :=
  NatIso.ofComponents oppositeMarkedDiagramSharpIso fun {f g} η ↦ by
    apply NatTrans.ext
    funext c
    apply MarkedSSet.hom_ext
    change (MarkedSSet.oppositeFunctor.map (MarkedSSet.sharp.map (η.app c)) ≫
        (oppositeMarkedDiagramSharpIso g).hom.app c).hom =
      ((oppositeMarkedDiagramSharpIso f).hom.app c ≫
        MarkedSSet.sharp.map (SSet.opFunctor.map (η.app c))).hom
    rw [oppositeMarkedDiagramSharpIso_hom_app, oppositeMarkedDiagramSharpIso_hom_app]
    change SSet.opFunctor.map (η.app c) ≫ 𝟙 _ = 𝟙 _ ≫ SSet.opFunctor.map (η.app c)
    rw [Category.comp_id, Category.id_comp]

@[simp]
theorem oppositeMarkedDiagramFunctorSharpIso_hom_app (f : C ⥤ SSet.{v}) :
    (oppositeMarkedDiagramFunctorSharpIso C).hom.app f = (oppositeMarkedDiagramSharpIso f).hom :=
  rfl

end ForgetFlatSharpCompatibility

section NaturalMarkingCompatibility

noncomputable section

/-- Reading an opposed edge in its original orientation recovers the original edge. -/
theorem unopEdge_opEdgeMap_self {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X) :
    MarkedSSet.unopEdge (LeanFormalizations.Quasicategories.opEdgeMap e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [MarkedSSet.yonedaEquiv_unopEdge, LeanFormalizations.Quasicategories.opEdgeMap,
    SSet.yonedaEquiv_comp, SSet.opFunctor_map]
  have h : SSet.opObjEquiv.{v} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h]
  rfl

/-- Applying `opEdgeMap` to `unopEdge e` recovers `e`. -/
theorem opEdgeMap_unopEdge_self {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X.op) :
    LeanFormalizations.Quasicategories.opEdgeMap (MarkedSSet.unopEdge e) = e :=
  MarkedSSet.unopEdge_injective (unopEdge_opEdgeMap_self (MarkedSSet.unopEdge e))

/-- An edge of `Xᵒᵖ` admits an inverse structure iff its underlying edge in `X` does. -/
theorem nonempty_invStruct_unop_iff {X : SSet.{v}} (e : X.op _⦋1⦌) :
    Nonempty (Edge.mk' (SSet.opObjEquiv e)).InvStruct ↔ Nonempty (Edge.mk' e).InvStruct := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨I⟩ := LeanFormalizations.Quasicategories.nonempty_invStruct_op (SSet.opObjEquiv e) h
    exact ⟨I.ofEq rfl⟩
  · obtain ⟨I⟩ := LeanFormalizations.Quasicategories.nonempty_invStruct_op e h
    exact ⟨(I.map (SSet.opFunctorCompOpFunctorIso.hom.app X)).ofEq rfl⟩

/-- The opposite of a Cartesian fibration is a coCartesian fibration. -/
theorem isCocartesianFibration_op {X S : SSet.{v}} (p : X ⟶ S) (hp : IsCartesianFibration p) :
    IsCocartesianFibration (SSet.opFunctor.map p) := by
  have pb : IsPullback
      (SSet.opFunctorCompOpFunctorIso.hom.app X)
      (SSet.opFunctor.map (SSet.opFunctor.map p))
      p
      (SSet.opFunctorCompOpFunctorIso.hom.app S) :=
    IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  exact isCartesianFibration_of_isPullback pb hp

namespace MarkedSSet

/-- The natural marking `X♮` of a quasicategory `X` (over the point `Δ⁰`), marking its
equivalences. -/
abbrev naturalQuasicategory (X : SSet.{v}) [X.Quasicategory] : MarkedSSet.{v} :=
  natural (stdSimplex.isTerminalObj₀.from X) (isCartesianFibration_toPoint X)

/-- An edge of a quasicategory `X` is marked in `X♮` iff it admits an inverse structure. -/
theorem mem_naturalQuasicategory_marked_iff {X : SSet.{v}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ X) :
    e ∈ (naturalQuasicategory X).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have ha : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  change IsCartesianEdge (stdSimplex.isTerminalObj₀.from X) e ↔ Nonempty a.InvStruct
  conv_lhs => rw [← ha]
  rw [isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ a]
  exact isIso_homMk_iff_nonempty_invStruct a

/-- For a quasicategory `X`, the opposite of its natural marking `X♮` (marking equivalences over
`Δ⁰`) is canonically isomorphic to `(Xᵒᵖ)♮`. -/
def naturalToPointOppositeIso (X : SSet.{v}) [X.Quasicategory] :
    @Iso MarkedSSet.{v} _
      (oppositeFunctor.obj (naturalQuasicategory X))
      (@naturalQuasicategory X.op HigherToposTheory.quasicategory_op) where
  hom :=
    { hom := 𝟙 X.op
      map_mem := fun {e} he ↦ by
        let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
        let e' : (Δ[1] : SSet.{v}) ⟶ X.op := e
        change unopEdge e' ∈ (naturalQuasicategory X).marked at he
        change e' ≫ 𝟙 X.op ∈ (naturalQuasicategory X.op).marked
        rw [Category.comp_id, mem_naturalQuasicategory_marked_iff]
        rw [mem_naturalQuasicategory_marked_iff, yonedaEquiv_unopEdge,
          nonempty_invStruct_unop_iff] at he
        exact he }
  inv :=
    { hom := 𝟙 X.op
      map_mem := fun {e} he ↦ by
        let : X.op.Quasicategory := HigherToposTheory.quasicategory_op
        let e' : (Δ[1] : SSet.{v}) ⟶ X.op := e
        change e' ∈ (naturalQuasicategory X.op).marked at he
        change unopEdge (e' ≫ 𝟙 X.op) ∈ (naturalQuasicategory X).marked
        rw [Category.comp_id, mem_naturalQuasicategory_marked_iff, yonedaEquiv_unopEdge,
          nonempty_invStruct_unop_iff]
        exact (mem_naturalQuasicategory_marked_iff e').1 he }
  hom_inv_id := hom_ext (Category.id_comp _)
  inv_hom_id := hom_ext (Category.id_comp _)

@[simp]
theorem naturalToPointOppositeIso_hom_hom (X : SSet.{v}) [X.Quasicategory] :
    (naturalToPointOppositeIso X).hom.hom = 𝟙 X.op :=
  rfl

@[simp]
theorem naturalToPointOppositeIso_inv_hom (X : SSet.{v}) [X.Quasicategory] :
    (naturalToPointOppositeIso X).inv.hom = 𝟙 X.op :=
  rfl

/-- For a coCartesian fibration `p : X ⟶ S`, the opposite of its natural coCartesian marking is
canonically isomorphic to the natural Cartesian marking of `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`. -/
def naturalCocartesianOppositeIso {X S : SSet.{v}} (p : X ⟶ S) (hp : IsCocartesianFibration p) :
    oppositeFunctor.obj (naturalCocartesian p hp) ≅ natural (SSet.opFunctor.map p) hp where
  hom := ⟨𝟙 X.op, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{v}) ⟶ X.op := e
    have h : IsCartesianEdge (SSet.opFunctor.map p)
        (LeanFormalizations.Quasicategories.opEdgeMap (unopEdge e')) := he
    change IsCartesianEdge (SSet.opFunctor.map p) (e' ≫ 𝟙 X.op)
    simpa only [Category.comp_id, opEdgeMap_unopEdge_self] using h⟩
  inv := ⟨𝟙 X.op, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{v}) ⟶ X.op := e
    have h : IsCartesianEdge (SSet.opFunctor.map p) e' := he
    change IsCartesianEdge (SSet.opFunctor.map p)
      (LeanFormalizations.Quasicategories.opEdgeMap (unopEdge (e' ≫ 𝟙 X.op)))
    simpa only [Category.comp_id, opEdgeMap_unopEdge_self] using h⟩
  hom_inv_id := hom_ext (Category.id_comp _)
  inv_hom_id := hom_ext (Category.id_comp _)

@[simp]
theorem naturalCocartesianOppositeIso_hom_hom {X S : SSet.{v}} (p : X ⟶ S)
    (hp : IsCocartesianFibration p) :
    (naturalCocartesianOppositeIso p hp).hom.hom = 𝟙 X.op :=
  rfl

@[simp]
theorem naturalCocartesianOppositeIso_inv_hom {X S : SSet.{v}} (p : X ⟶ S)
    (hp : IsCocartesianFibration p) :
    (naturalCocartesianOppositeIso p hp).inv.hom = 𝟙 X.op :=
  rfl

/-- For a Cartesian fibration `p : X ⟶ S`, the opposite of its natural Cartesian marking `X♮` is
canonically isomorphic to the natural coCartesian marking of `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`. -/
def naturalOppositeIso {X S : SSet.{v}} (p : X ⟶ S) (hp : IsCartesianFibration p) :
    oppositeFunctor.obj (natural p hp) ≅
      naturalCocartesian (SSet.opFunctor.map p) (isCocartesianFibration_op p hp) where
  hom := ⟨𝟙 X.op, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{v}) ⟶ X.op := e
    have h : IsCartesianEdge p (unopEdge e') := he
    change IsCocartesianEdge (SSet.opFunctor.map p) (e' ≫ 𝟙 X.op)
    rw [Category.comp_id, ← opEdgeMap_unopEdge_self e']
    exact (isCartesianEdge_iff_isCocartesianEdge_op p (unopEdge e')).1 h⟩
  inv := ⟨𝟙 X.op, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{v}) ⟶ X.op := e
    have h : IsCocartesianEdge (SSet.opFunctor.map p) e' := he
    change IsCartesianEdge p (unopEdge (e' ≫ 𝟙 X.op))
    rw [Category.comp_id]
    exact (isCartesianEdge_iff_isCocartesianEdge_op p (unopEdge e')).2
      (by rwa [opEdgeMap_unopEdge_self])⟩
  hom_inv_id := hom_ext (Category.id_comp _)
  inv_hom_id := hom_ext (Category.id_comp _)

@[simp]
theorem naturalOppositeIso_hom_hom {X S : SSet.{v}} (p : X ⟶ S) (hp : IsCartesianFibration p) :
    (naturalOppositeIso p hp).hom.hom = 𝟙 X.op :=
  rfl

@[simp]
theorem naturalOppositeIso_inv_hom {X S : SSet.{v}} (p : X ⟶ S) (hp : IsCartesianFibration p) :
    (naturalOppositeIso p hp).inv.hom = 𝟙 X.op :=
  rfl

end MarkedSSet

variable {C : Type u} [Category.{w} C]

/-- Equip a diagram `f : C ⥤ SSet` of quasicategories with its objectwise natural marking
`c ↦ f(c)♮` (marking the equivalences in each quasicategory `f(c)`). -/
def naturalQuasicategoryDiagram (f : C ⥤ SSet.{v}) (hf : ∀ c, (f.obj c).Quasicategory) :
    C ⥤ MarkedSSet.{v} where
  obj c := @MarkedSSet.naturalQuasicategory (f.obj c) (hf c)
  map {c d} g :=
    { hom := f.map g
      map_mem := fun {e} he ↦ by
        let : (f.obj c).Quasicategory := hf c
        let : (f.obj d).Quasicategory := hf d
        let e' : (Δ[1] : SSet.{v}) ⟶ f.obj c := e
        change e' ∈ (MarkedSSet.naturalQuasicategory (f.obj c)).marked at he
        change e' ≫ f.map g ∈ (MarkedSSet.naturalQuasicategory (f.obj d)).marked
        rw [MarkedSSet.mem_naturalQuasicategory_marked_iff] at he ⊢
        obtain ⟨I⟩ := he
        exact ⟨(I.map (f.map g)).ofEq (SSet.yonedaEquiv_comp e' (f.map g)).symm⟩ }
  map_id c := MarkedSSet.hom_ext (f.map_id c)
  map_comp g h := MarkedSSet.hom_ext (f.map_comp g h)

@[simp]
theorem naturalQuasicategoryDiagram_obj (f : C ⥤ SSet.{v}) (hf : ∀ c, (f.obj c).Quasicategory)
    (c : C) :
    (naturalQuasicategoryDiagram f hf).obj c = @MarkedSSet.naturalQuasicategory (f.obj c) (hf c) :=
  rfl

@[simp]
theorem naturalQuasicategoryDiagram_map_hom (f : C ⥤ SSet.{v}) (hf : ∀ c, (f.obj c).Quasicategory)
    {c d : C} (g : c ⟶ d) :
    ((naturalQuasicategoryDiagram f hf).map g).hom = f.map g :=
  rfl

/-- Compatibility of objectwise opposite diagrams with natural markings of quasicategories:
taking the objectwise opposite of `c ↦ f(c)♮` is canonically isomorphic to `c ↦ (f(c)ᵒᵖ)♮`. -/
def oppositeMarkedDiagramNaturalQuasicategoryIso (f : C ⥤ SSet.{v})
    (hf : ∀ c, (f.obj c).Quasicategory) :
    oppositeMarkedDiagram (naturalQuasicategoryDiagram f hf) ≅
      naturalQuasicategoryDiagram (oppositeSimplicialDiagram f)
        (fun c ↦ @HigherToposTheory.quasicategory_op (f.obj c) (hf c)) :=
  NatIso.ofComponents
    (fun c ↦ @MarkedSSet.naturalToPointOppositeIso (f.obj c) (hf c))
    (fun {c d} g ↦ by
      apply MarkedSSet.hom_ext
      change SSet.opFunctor.map (f.map g) ≫ 𝟙 (f.obj d).op =
        𝟙 (f.obj c).op ≫ SSet.opFunctor.map (f.map g)
      rw [Category.comp_id, Category.id_comp])

@[simp]
theorem oppositeMarkedDiagramNaturalQuasicategoryIso_hom_app_hom (f : C ⥤ SSet.{v})
    (hf : ∀ c, (f.obj c).Quasicategory) (c : C) :
    ((oppositeMarkedDiagramNaturalQuasicategoryIso f hf).hom.app c).hom = 𝟙 (f.obj c).op :=
  rfl

/-- Equip a diagram of Cartesian fibrations `p : f ⟶ b` whose transition maps preserve Cartesian
edges with its objectwise natural marking `c ↦ (f(c), p_c-Cartesian)`. -/
def naturalCartesianDiagram {f b : C ⥤ SSet.{v}} (p : f ⟶ b)
    (hp : ∀ c, IsCartesianFibration (p.app c))
    (hmap : ∀ ⦃c d : C⦄ (g : c ⟶ d) ⦃e : (Δ[1] : SSet.{v}) ⟶ f.obj c⦄,
      IsCartesianEdge (p.app c) e → IsCartesianEdge (p.app d) (e ≫ f.map g)) :
    C ⥤ MarkedSSet.{v} where
  obj c := MarkedSSet.natural (p.app c) (hp c)
  map g := ⟨f.map g, fun he ↦ hmap g he⟩
  map_id c := MarkedSSet.hom_ext (f.map_id c)
  map_comp g h := MarkedSSet.hom_ext (f.map_comp g h)

/-- Equip a diagram of coCartesian fibrations `p : f ⟶ b` whose transition maps preserve
coCartesian edges with its objectwise natural coCartesian marking `c ↦ (f(c), p_c-coCartesian)`. -/
def naturalCocartesianDiagram {f b : C ⥤ SSet.{v}} (p : f ⟶ b)
    (hp : ∀ c, IsCocartesianFibration (p.app c))
    (hmap : ∀ ⦃c d : C⦄ (g : c ⟶ d) ⦃e : (Δ[1] : SSet.{v}) ⟶ f.obj c⦄,
      IsCocartesianEdge (p.app c) e → IsCocartesianEdge (p.app d) (e ≫ f.map g)) :
    C ⥤ MarkedSSet.{v} where
  obj c := MarkedSSet.naturalCocartesian (p.app c) (hp c)
  map g := ⟨f.map g, fun he ↦ hmap g he⟩
  map_id c := MarkedSSet.hom_ext (f.map_id c)
  map_comp g h := MarkedSSet.hom_ext (f.map_comp g h)

/-- Compatibility of objectwise opposite diagrams with natural markings of Cartesian fibrations:
the objectwise opposite of `naturalCartesianDiagram p` is canonically isomorphic to
`naturalCocartesianDiagram pᵒᵖ`. -/
def oppositeMarkedDiagramNaturalCartesianIso {f b : C ⥤ SSet.{v}} (p : f ⟶ b)
    (hp : ∀ c, IsCartesianFibration (p.app c))
    (hmap : ∀ ⦃c d : C⦄ (g : c ⟶ d) ⦃e : (Δ[1] : SSet.{v}) ⟶ f.obj c⦄,
      IsCartesianEdge (p.app c) e → IsCartesianEdge (p.app d) (e ≫ f.map g)) :
    oppositeMarkedDiagram (naturalCartesianDiagram p hp hmap) ≅
      naturalCocartesianDiagram ((oppositeSimplicialDiagramFunctor C).map p)
        (fun c ↦ isCocartesianFibration_op (p.app c) (hp c))
        (fun c d g e he ↦ by
          let e' : (Δ[1] : SSet.{v}) ⟶ (f.obj c).op := e
          have he0 : IsCocartesianEdge (SSet.opFunctor.map (p.app c)) e' := he
          have he' : IsCartesianEdge (p.app c) (MarkedSSet.unopEdge e') :=
            (isCartesianEdge_iff_isCocartesianEdge_op (p.app c) (MarkedSSet.unopEdge e')).2
              (by rwa [opEdgeMap_unopEdge_self])
          have himg := hmap g he'
          rw [← MarkedSSet.unopEdge_comp] at himg
          change IsCocartesianEdge (SSet.opFunctor.map (p.app d))
            (e' ≫ SSet.opFunctor.map (f.map g))
          simpa only [opEdgeMap_unopEdge_self] using
            (isCartesianEdge_iff_isCocartesianEdge_op (p.app d)
              (MarkedSSet.unopEdge (e' ≫ SSet.opFunctor.map (f.map g)))).1 himg) :=
  NatIso.ofComponents
    (fun c ↦ MarkedSSet.naturalOppositeIso (p.app c) (hp c))
    (fun {c d} g ↦ by
      apply MarkedSSet.hom_ext
      change SSet.opFunctor.map (f.map g) ≫ 𝟙 (f.obj d).op =
        𝟙 (f.obj c).op ≫ SSet.opFunctor.map (f.map g)
      rw [Category.comp_id, Category.id_comp])

/-- Compatibility of objectwise opposite diagrams with natural coCartesian markings:
the objectwise opposite of `naturalCocartesianDiagram p` is canonically isomorphic to
`naturalCartesianDiagram pᵒᵖ`. -/
def oppositeMarkedDiagramNaturalCocartesianIso {f b : C ⥤ SSet.{v}} (p : f ⟶ b)
    (hp : ∀ c, IsCocartesianFibration (p.app c))
    (hmap : ∀ ⦃c d : C⦄ (g : c ⟶ d) ⦃e : (Δ[1] : SSet.{v}) ⟶ f.obj c⦄,
      IsCocartesianEdge (p.app c) e → IsCocartesianEdge (p.app d) (e ≫ f.map g)) :
    oppositeMarkedDiagram (naturalCocartesianDiagram p hp hmap) ≅
      naturalCartesianDiagram ((oppositeSimplicialDiagramFunctor C).map p)
        (fun c ↦ hp c)
        (fun c d g e he ↦ by
          let e' : (Δ[1] : SSet.{v}) ⟶ (f.obj c).op := e
          have he0 : IsCartesianEdge (SSet.opFunctor.map (p.app c)) e' := he
          have he' : IsCocartesianEdge (p.app c) (MarkedSSet.unopEdge e') := by
            change IsCartesianEdge (SSet.opFunctor.map (p.app c))
              (LeanFormalizations.Quasicategories.opEdgeMap (MarkedSSet.unopEdge e'))
            rwa [opEdgeMap_unopEdge_self]
          have himg := hmap g he'
          rw [← MarkedSSet.unopEdge_comp] at himg
          change IsCartesianEdge (SSet.opFunctor.map (p.app d))
            (e' ≫ SSet.opFunctor.map (f.map g))
          simpa only [IsCocartesianEdge, opEdgeMap_unopEdge_self] using himg) :=
  NatIso.ofComponents
    (fun c ↦ MarkedSSet.naturalCocartesianOppositeIso (p.app c) (hp c))
    (fun {c d} g ↦ by
      apply MarkedSSet.hom_ext
      change SSet.opFunctor.map (f.map g) ≫ 𝟙 (f.obj d).op =
        𝟙 (f.obj c).op ≫ SSet.opFunctor.map (f.map g)
      rw [Category.comp_id, Category.id_comp])

end

end NaturalMarkingCompatibility

end HigherToposTheory
