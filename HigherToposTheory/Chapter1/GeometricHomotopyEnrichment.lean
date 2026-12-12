module

public import HigherToposTheory.Chapter1.TopologicalCategories
public import HigherToposTheory.Chapter1.WeakHomotopyEquivalences
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.Topology.Homotopy.Product
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts

/-!
# Geometric homotopy enrichment of topological functors

For HTT Definition 1.2.10.1 (p. 43), use the presentation of H from
[§1.1.4, p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)
as the localization of CG at weak homotopy equivalences. The tensor of CG
has the compactly generated product topology. Pair paths, cubes and
relative homotopies using the universal property of that product on
compact Hausdorff probes. This gives the projection formulas needed for
the monoidal localization and hence for the action of hF on hom objects.

For the corresponding product formula via the compact generation counit,
see the [Tau Ceti contributors' Kelley product comparison](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Topology/Homotopy/HomotopyGroup/CompactlyGeneratedProduct.lean#L40-L77).
Here we use the Book's two induced maps directly.
-/

public section

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Topology unitInterval

universe u v w

namespace HigherToposTheory
noncomputable section

variable {X Y : CompactlyGeneratedWeakHausdorff.{u}}

/-- The continuous map underlying a morphism of CG spaces. -/
abbrev cgContinuousMap (f : X ⟶ Y) : C(X.obj, Y.obj) := ConcreteCategory.hom f.hom

private theorem compactProbe {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : K → X.obj} {g : K → Y.obj} (hf : Continuous f) (hg : Continuous g) :
    Continuous (Y := (X ⊗ Y).obj) (fun t ↦ (f t, g t)) := by
  let A : CompactlyGeneratedWeakHausdorff.{u} :=
    ⟨CompactlyGenerated.of (ULift.{u} K), isWeakHausdorff_of_t2 _⟩
  let p : A ⟶ X := cgHom ⟨fun t ↦ f t.down, hf.comp continuous_uliftDown⟩
  let q : A ⟶ Y := cgHom ⟨fun t ↦ g t.down, hg.comp continuous_uliftDown⟩
  exact (cgContinuousMap (CartesianMonoidalCategory.lift p q)).continuous.comp continuous_uliftUp

/-- The projections of the CG tensor jointly classify path components. -/
theorem cgTensor_components_bijective (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    Function.Bijective (fun p : ZerothHomotopy (X ⊗ Y).obj ↦
      (zerothHomotopyMap (cgContinuousMap (fst X Y)) p,
       zerothHomotopyMap (cgContinuousMap (snd X Y)) p)) := by
  constructor
  · intro a b
    induction a with
    | mk a =>
      induction b with
      | mk b =>
        intro h
        have h₁ : Joined a.1 b.1 := Quotient.exact (congrArg Prod.fst h)
        have h₂ : Joined a.2 b.2 := Quotient.exact (congrArg Prod.snd h)
        apply ZerothHomotopy.sound
        exact {
          toFun := fun t ↦ (h₁.somePath t, h₂.somePath t)
          continuous_toFun := compactProbe (X := X) (Y := Y)
            h₁.somePath.continuous h₂.somePath.continuous
          source' := Prod.ext h₁.somePath.source h₂.somePath.source
          target' := Prod.ext h₁.somePath.target h₂.somePath.target }
  · rintro ⟨a, b⟩
    induction a with
    | mk a =>
      induction b with
      | mk b => exact ⟨.mk (a, b), rfl⟩

/-- In every positive degree the two CG projections jointly classify based
homotopy classes, for every choice of base point. -/
theorem cgTensor_homotopyGroup_bijective (X Y : CompactlyGeneratedWeakHausdorff.{u})
    (x : (X ⊗ Y).obj) (n : ℕ) :
    Function.Bijective (fun p : π_ (n + 1) (X ⊗ Y).obj x ↦
      (homotopyGroupMap (cgContinuousMap (fst X Y)) x n p,
       homotopyGroupMap (cgContinuousMap (snd X Y)) x n p)) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q h
    obtain ⟨F⟩ := Quotient.exact (congrArg Prod.fst h)
    obtain ⟨G⟩ := Quotient.exact (congrArg Prod.snd h)
    let H := F.prod G
    apply Quotient.sound
    exact ⟨{
      toFun := H
      continuous_toFun := compactProbe (X := X) (Y := Y) F.continuous G.continuous
      map_zero_left := H.map_zero_left
      map_one_left := H.map_one_left
      prop' := H.prop' }⟩
  · rintro ⟨a, b⟩
    obtain ⟨p⟩ := a
    obtain ⟨q⟩ := b
    let r : GenLoop (Fin (n + 1)) (X ⊗ Y).obj x :=
      ⟨⟨fun t ↦ (p t, q t), compactProbe (X := X) (Y := Y) p.val.continuous q.val.continuous⟩,
       fun t ht ↦ Prod.ext (GenLoop.boundary p t ht) (GenLoop.boundary q t ht)⟩
    exact ⟨⟦r⟧, rfl⟩

/-- Geometric weak homotopy equivalences among maps in CG. -/
def cgWeakEquivalences : MorphismProperty CompactlyGeneratedWeakHausdorff.{u} :=
  fun _ _ f ↦ IsWeakHomotopyEquivalence (cgContinuousMap f)

private theorem bijective_of_pointwise {α β : Type*} {f g : α → β}
    (hf : Function.Bijective f) (h : ∀ a, f a = g a) : Function.Bijective g :=
  funext h ▸ hf

instance : cgWeakEquivalences.{u}.IsMultiplicative where
  id_mem X := isWeakHomotopyEquivalence_id X.obj
  comp_mem f g hf hg := by
    constructor
    · apply bijective_of_pointwise (hg.1.comp hf.1)
      intro a
      induction a with | mk a => rfl
    · intro x n
      apply bijective_of_pointwise ((hg.2 (cgContinuousMap f x) n).comp (hf.2 x n))
      intro a
      obtain ⟨p⟩ := a
      rfl

/-- The tensor of geometric weak equivalences is again a weak equivalence. -/
theorem cgWeakEquivalences_tensor {X' Y' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : cgWeakEquivalences f) (hg : cgWeakEquivalences g) :
    cgWeakEquivalences (f ⊗ₘ g) := by
  constructor
  · apply ((cgTensor_components_bijective X' Y').of_comp_iff' _).mp
    apply bijective_of_pointwise ((hf.1.prodMap hg.1).comp (cgTensor_components_bijective X Y))
    intro a
    induction a with | mk a => rfl
  · intro x n
    apply ((cgTensor_homotopyGroup_bijective X' Y' (cgContinuousMap (f ⊗ₘ g) x) n).of_comp_iff' _).mp
    apply bijective_of_pointwise (((hf.2 x.1 n).prodMap (hg.2 x.2 n)).comp
      (cgTensor_homotopyGroup_bijective X Y x n))
    intro a
    obtain ⟨p⟩ := a
    rfl

instance : cgWeakEquivalences.{u}.IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' _ cgWeakEquivalences_tensor

/-- The geometric model of H with tensor induced from the CG tensor. -/
abbrev GeometricHomotopyCategory :=
  LocalizedMonoidal cgWeakEquivalences.{u}.Q cgWeakEquivalences (Iso.refl _)

/-- The monoidal localization at geometric weak homotopy equivalences. -/
abbrev toGeometricHomotopyCategory :
    CompactlyGeneratedWeakHausdorff.{u} ⥤ GeometricHomotopyCategory.{u} :=
  Localization.Monoidal.toMonoidalCategory cgWeakEquivalences.Q cgWeakEquivalences (Iso.refl _)

/-- The localized hom objects and composition of a topological category. -/
abbrev geometricHomotopyEnrichment (C : TopologicalCategory.{u, v}) :=
  TransportEnrichment toGeometricHomotopyCategory.{u} C

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}

/-- The functor hF of HTT Definition 1.2.10.1 in the topological model. -/
abbrev geometricHomotopyFunctor (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D) :
    EnrichedFunctor GeometricHomotopyCategory.{u}
      (geometricHomotopyEnrichment C) (geometricHomotopyEnrichment D) :=
  enrichedFunctorTransport toGeometricHomotopyCategory F

/-- Each hom morphism of hF is precisely the image of the original hom morphism. -/
theorem geometricHomotopyFunctor_map (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    (x y : C) :
    (geometricHomotopyFunctor F).map x y = toGeometricHomotopyCategory.map (F.map x y) :=
  enrichedFunctorTransport_map _ F x y

/-- The induced map of a geometrically weakly equivalent pair of hom spaces
is invertible in H. -/
theorem isIso_geometricHomotopyFunctor_map
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    (x y : C) (h : cgWeakEquivalences (F.map x y)) :
    IsIso ((geometricHomotopyFunctor F).map x y) :=
  Localization.inverts toGeometricHomotopyCategory cgWeakEquivalences _ h

end
end HigherToposTheory
