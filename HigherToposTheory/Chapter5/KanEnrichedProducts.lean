module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.SectionSpaceGluing
public import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Mapping objects into products of Kan complexes

The actual projections of the strict product of Kan complexes exhibit each
simplicial mapping object into it as a product. The internal hom is a right
adjoint, and its projection maps are the enriched postcomposition maps.
Products of geometric weak equivalences between Kan complexes are again
geometric weak equivalences.

These comparisons give enriched and geometric inputs for the small products
of spaces used in [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

namespace KanCat

variable {I : Type u}

/-- The strict simplicial product, regarded as an object of the Book's
simplicial category of Kan complexes. -/
@[expose]
def product (A : I → KanCat.{u}) : KanCat.{u} :=
  ⟨∏ᶜ (fun i ↦ (A i).obj), kanComplex_pi _ fun i ↦ (A i).property⟩

/-- The actual projection of the strict simplicial product. -/
@[expose]
def productProjection (A : I → KanCat.{u}) (i : I) : product A ⟶ A i :=
  ObjectProperty.homMk (Pi.π (fun j ↦ (A j).obj) i)

/-- Mapping into a product of Kan complexes gives the product of the
simplicial mapping objects. -/
def productHomIso (X : KanCat.{u}) (A : I → KanCat.{u}) :
    (X ⟶[SSet.{u}] product A) ≅ ∏ᶜ (fun i ↦ X ⟶[SSet.{u}] A i) := by
  change (ihom X.obj).obj (∏ᶜ fun i ↦ (A i).obj) ≅
    ∏ᶜ (fun i ↦ (ihom X.obj).obj (A i).obj)
  let : PreservesLimits (ihom X.obj) := (ihom.adjunction X.obj).rightAdjoint_preservesLimits
  exact PreservesProduct.iso (ihom X.obj) (fun i ↦ (A i).obj)

/-- Mapping from an arbitrary simplicial set into a product of Kan complexes
is the product of the mapping objects. The source need not itself be Kan. -/
def productHomIsoOfSSet (X : SSet.{u}) (A : I → KanCat.{u}) :
    (ihom X).obj (product A).obj ≅ ∏ᶜ (fun i ↦ (ihom X).obj (A i).obj) := by
  let : PreservesLimits (ihom X) := (ihom.adjunction X).rightAdjoint_preservesLimits
  exact PreservesProduct.iso (ihom X) (fun i ↦ (A i).obj)

/-- The arbitrary-source comparison written with the enriched hom notation. -/
def productHomIsoOfSSetEnriched (X : SSet.{u}) (A : I → KanCat.{u}) :
    (EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (product A).obj) ≅
      ∏ᶜ (fun i ↦ EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (A i).obj) :=
  productHomIsoOfSSet X A

/-- The arbitrary-source product comparison projects by actual enriched
postcomposition. -/
@[reassoc (attr := simp)]
theorem productHomIsoOfSSet_hom_π (X : SSet.{u}) (A : I → KanCat.{u}) (i : I) :
    (productHomIsoOfSSet X A).hom ≫ Pi.π (fun j ↦ (ihom X).obj (A j).obj) i =
      eHomWhiskerLeft SSet.{u} X (productProjection A i).hom := by
  change (piComparison (ihom X) (fun j ↦ (A j).obj)) ≫ Pi.π _ i =
    eHomWhiskerLeft SSet.{u} X (Pi.π (fun j ↦ (A j).obj) i)
  rw [piComparison_comp_π]
  rfl

/-- The actual lift into the mapping object of the product has the prescribed
map in each coordinate. -/
@[reassoc]
theorem productHomIsoOfSSet_lift_projection (X : SSet.{u}) (A : I → KanCat.{u})
    {Z : SSet.{u}} (f : ∀ i, Z ⟶ (ihom X).obj (A i).obj) (i : I) :
    (Pi.lift f ≫ (productHomIsoOfSSet X A).inv) ≫
      eHomWhiskerLeft SSet.{u} X (productProjection A i).hom = f i := by
  calc
    _ = ((Pi.lift f ≫ (productHomIsoOfSSet X A).inv) ≫
        (productHomIsoOfSSet X A).hom) ≫
          Pi.π (fun j ↦ (ihom X).obj (A j).obj) i :=
      congrArg (fun k : (ihom X).obj (product A).obj ⟶ (ihom X).obj (A i).obj ↦
        (Pi.lift f ≫ (productHomIsoOfSSet X A).inv) ≫ k)
        (productHomIsoOfSSet_hom_π X A i).symm
    _ = Pi.lift f ≫ ((productHomIsoOfSSet X A).inv ≫
        (productHomIsoOfSSet X A).hom ≫ Pi.π (fun j ↦ (ihom X).obj (A j).obj) i) :=
      (Category.assoc (Pi.lift f ≫ (productHomIsoOfSSet X A).inv)
        (productHomIsoOfSSet X A).hom
        (Pi.π (fun j ↦ (ihom X).obj (A j).obj) i)).symm
    _ = Pi.lift f ≫ Pi.π (fun j ↦ (ihom X).obj (A j).obj) i := by
      exact (congrArg (fun k ↦ (Pi.lift f ≫ k) ≫
          Pi.π (fun j ↦ (ihom X).obj (A j).obj) i)
        (Iso.inv_hom_id (productHomIsoOfSSet X A))).trans
        (congrArg (fun k ↦ k ≫ Pi.π (fun j ↦ (ihom X).obj (A j).obj) i)
          (Category.id_comp (Pi.lift f)))
    _ = f i := Pi.lift_comp_π _ _

/-- The enriched arbitrary-source comparison projects by actual enriched
postcomposition. -/
@[reassoc (attr := simp)]
theorem productHomIsoOfSSetEnriched_hom_π (X : SSet.{u}) (A : I → KanCat.{u}) (i : I) :
    (productHomIsoOfSSetEnriched X A).hom ≫
      Pi.π (fun j ↦ EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (A j).obj) i =
        eHomWhiskerLeft SSet.{u} X (productProjection A i).hom :=
  productHomIsoOfSSet_hom_π X A i

set_option backward.isDefEq.respectTransparency false in
/-- The inverse arbitrary-source product comparison is determined by the
actual enriched projections. -/
@[reassoc]
theorem productHomIsoOfSSetEnriched_inv_comp_projection (X : SSet.{u})
    (A : I → KanCat.{u}) (i : I) :
    (productHomIsoOfSSetEnriched X A).inv ≫
        eHomWhiskerLeft SSet.{u} X (productProjection A i).hom =
      Pi.π (fun j ↦ EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (A j).obj) i := by
  have hp := productHomIsoOfSSetEnriched_hom_π X A i
  calc
    _ = (productHomIsoOfSSetEnriched X A).inv ≫
        ((productHomIsoOfSSetEnriched X A).hom ≫
          Pi.π (fun j ↦ EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (A j).obj) i) :=
      congrArg (fun k ↦ (productHomIsoOfSSetEnriched X A).inv ≫ k) hp.symm
    _ = ((productHomIsoOfSSetEnriched X A).inv ≫
        (productHomIsoOfSSetEnriched X A).hom) ≫
          Pi.π (fun j ↦ EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (A j).obj) i :=
      (Category.assoc _ _ _).symm
    _ = _ := by rw [Iso.inv_hom_id, Category.id_comp]

/-- The arbitrary-source inverse comparison is determined by actual projections. -/
@[reassoc]
theorem productHomIsoOfSSet_inv_comp_projection (X : SSet.{u})
    (A : I → KanCat.{u}) (i : I) :
    (productHomIsoOfSSet X A).inv ≫
        eHomWhiskerLeft SSet.{u} X (productProjection A i).hom =
      Pi.π (fun j ↦ (ihom X).obj (A j).obj) i :=
  productHomIsoOfSSetEnriched_inv_comp_projection X A i

/-- The enriched arbitrary-source lift has the prescribed actual projections. -/
@[reassoc]
theorem productHomIsoOfSSetEnriched_lift_projection (X : SSet.{u}) (A : I → KanCat.{u})
    {Z : SSet.{u}}
    (f : ∀ i, Z ⟶ EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X (A i).obj)
    (i : I) :
    (Pi.lift f ≫ (productHomIsoOfSSetEnriched X A).inv) ≫
      eHomWhiskerLeft SSet.{u} X (productProjection A i).hom = f i :=
  productHomIsoOfSSet_lift_projection X A f i

/-- The mapping-object comparison projects by actual enriched postcomposition. -/
@[reassoc (attr := simp)]
theorem productHomIso_hom_π (X : KanCat.{u}) (A : I → KanCat.{u}) (i : I) :
    (productHomIso X A).hom ≫ Pi.π (fun j ↦ X ⟶[SSet.{u}] A j) i =
      eHomWhiskerLeft SSet.{u} X (productProjection A i) := by
  change (piComparison (ihom X.obj) (fun j ↦ (A j).obj)) ≫ Pi.π _ i =
    eHomWhiskerLeft SSet.{u} X.obj (Pi.π (fun j ↦ (A j).obj) i)
  rw [piComparison_comp_π]
  rfl

/-- The inverse product comparison is determined by the actual projections. -/
@[reassoc]
theorem productHomIso_inv_comp_projection (X : KanCat.{u}) (A : I → KanCat.{u}) (i : I) :
    (productHomIso X A).inv ≫ eHomWhiskerLeft SSet.{u} X (productProjection A i) =
      Pi.π (fun j ↦ X ⟶[SSet.{u}] A j) i := by
  rw [← productHomIso_hom_π, Iso.inv_hom_id_assoc]

/-- The actual lift into the mapping object of the product has the prescribed
map in each coordinate. -/
@[reassoc]
theorem productHom_lift_projection (X : KanCat.{u}) (A : I → KanCat.{u})
    {Z : SSet.{u}} (f : ∀ i, Z ⟶ (X ⟶[SSet.{u}] A i)) (i : I) :
    (Pi.lift f ≫ (productHomIso X A).inv) ≫
      eHomWhiskerLeft SSet.{u} X (productProjection A i) = f i := by
  rw [← productHomIso_hom_π, Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]

end KanCat

/-- Products of geometric weak equivalences between Kan complexes are
geometric weak equivalences on the actual product maps. -/
theorem simplicialGeometricWeakEquivalences_piMap_of_kan {I : Type u} {A B : I → SSet.{u}}
    (hA : ∀ i, (A i).KanComplex) (hB : ∀ i, (B i).KanComplex)
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, simplicialGeometricWeakEquivalences (f i)) :
    simplicialGeometricWeakEquivalences (Limits.Pi.map f) := by
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_piMap
  intro i
  let := hA i
  let := hB i
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (f i)).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (f i)).1 (hf i))

end

end HigherToposTheory
