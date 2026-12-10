module

public import HigherToposTheory.Chapter1.NerveHornFillers
public import HigherToposTheory.Chapter1.UniqueHornComparison
public import HigherToposTheory.Chapter1.UniqueHornHomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Ordinary nerves and unique inner horn fillers

HTT Proposition 1.1.2.2 characterizes the simplicial sets that are nerves of
small categories. In the reconstruction, the category is the simplicial
set's homotopy category. Its comparison with the nerve is determined by the
comparison in the 2-truncation. The maps on vertices and edges are bijective
by the explicit homotopy-category objects and unique inner two-horn filling.
The induction on inner horns then gives an isomorphism of simplicial sets.
-/

public section

open CategoryTheory Opposite SSet SimplexCategory.Truncated
open scoped Simplicial

universe u

namespace HigherToposTheory

private noncomputable def truncatedNerveComparison (X : SSet.{u}) :
    (truncation 2).obj X ⟶ (truncation 2).obj (nerve X.HomotopyCategory) :=
  Truncated.HomotopyCategory.homToNerveMk (𝟭 X.HomotopyCategory)

/-- The simplicial comparison from a simplicial set to the ordinary nerve
of its homotopy category, extending the canonical comparison in degrees
zero, one, and two. -/
noncomputable def homotopyCategoryNerveComparison (X : SSet.{u}) :
    X ⟶ nerve X.HomotopyCategory :=
  (coskAdj 2).homEquiv X _ (truncatedNerveComparison X) ≫
    (CategoryTheory.Nerve.cosk₂Iso.app (Cat.of X.HomotopyCategory)).inv

/-- The comparison restricts to the map on 2-truncations induced by the
identity functor of the homotopy category. -/
theorem truncation_homotopyCategoryNerveComparison (X : SSet.{u}) :
    (truncation 2).map (homotopyCategoryNerveComparison X) =
      Truncated.HomotopyCategory.homToNerveMk (𝟭 X.HomotopyCategory) := by
  change (truncation 2).map (homotopyCategoryNerveComparison X) = truncatedNerveComparison X
  apply ((coskAdj 2).homEquiv X _).injective
  have correspondence := (coskAdj 2).homEquiv_naturality_left
    (homotopyCategoryNerveComparison X) (𝟙 ((truncation 2).obj (nerve X.HomotopyCategory)))
  rw [Category.comp_id, Adjunction.homEquiv_id] at correspondence
  rw [correspondence]
  let e : nerve X.HomotopyCategory ≅
      (Truncated.cosk 2).obj ((truncation 2).obj (nerve X.HomotopyCategory)) :=
    CategoryTheory.Nerve.cosk₂Iso.app (Cat.of X.HomotopyCategory)
  change (((coskAdj 2).homEquiv X _) (truncatedNerveComparison X) ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem homotopyCategoryNerveComparison_vertex {X : SSet.{u}} (x : X _⦋0⦌) :
    (homotopyCategoryNerveComparison X).app (op ⦋0⦌) x =
      nerveEquiv.symm (SSet.HomotopyCategory.mk x) := by
  have h := congrArg (fun f : (truncation 2).obj X ⟶
    (truncation 2).obj (nerve X.HomotopyCategory) ↦ f.app (op ⦋0⦌₂) x)
    (truncation_homotopyCategoryNerveComparison X)
  exact h.trans (Truncated.HomotopyCategory.homToNerveMk_app_zero (𝟭 X.HomotopyCategory) x)

private theorem homotopyCategoryNerveComparison_edge {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    (homotopyCategoryNerveComparison X).app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk e) := by
  have h := congrArg (fun f : (truncation 2).obj X ⟶
    (truncation 2).obj (nerve X.HomotopyCategory) ↦ f.app (op ⦋1⦌₂) e.edge)
    (truncation_homotopyCategoryNerveComparison X)
  exact h.trans (Truncated.HomotopyCategory.homToNerveMk_app_edge
    (𝟭 X.HomotopyCategory) e.toTruncated)

private theorem nerveComparison_bijective_edges (X : SSet.{u})
    (h : HasUniqueInnerHornFillers X) :
    Function.Bijective ((homotopyCategoryNerveComparison X).app (op ⦋1⦌)) := by
  let : X.Quasicategory :=
    ⟨fun n i f h₀ hₙ ↦ by
      obtain ⟨g, hg, _⟩ := h (n + 2) i h₀ hₙ f
      exact ⟨g, hg.symm⟩⟩
  have edgeBijection (x y : X _⦋0⦌) :=
    homotopyCategory_homMk_bijective_of_uniqueTwoHornFillers
      (h 2 1 (by decide) (by decide)) x y
  constructor
  · intro a b eq
    obtain ⟨x, y, e, rfl⟩ := Edge.exists_of_simplex a
    obtain ⟨x', y', e', rfl⟩ := Edge.exists_of_simplex b
    change (homotopyCategoryNerveComparison X).app (op ⦋1⦌) e.edge =
      (homotopyCategoryNerveComparison X).app (op ⦋1⦌) e'.edge at eq
    rw [homotopyCategoryNerveComparison_edge, homotopyCategoryNerveComparison_edge] at eq
    have hx : x = x' := SSet.HomotopyCategory.objEquiv.symm.injective
      (congrArg ComposableArrows.left eq)
    have hy : y = y' := SSet.HomotopyCategory.objEquiv.symm.injective
      (congrArg ComposableArrows.right eq)
    subst x' y'
    have eqHom : SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e' := by
      rw [← Arrow.mk_inj]
      exact congrArg ComposableArrows.arrowEquiv eq
    exact congrArg Edge.edge ((edgeBijection x y).injective eqHom)
  · intro a
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective a
    obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := (edgeBijection x y).surjective f
    exact ⟨e.edge, homotopyCategoryNerveComparison_edge e⟩

/-- Unique inner horn filling makes the comparison with the nerve of the
homotopy category an isomorphism. -/
theorem isIso_homotopyCategoryNerveComparison_of_uniqueInnerHornFillers
    (X : SSet.{u}) (h : HasUniqueInnerHornFillers X) :
    IsIso (homotopyCategoryNerveComparison X) := by
  refine isIso_of_bijective_vertices_edges_of_uniqueInnerHornFillers _ h ?_ ?_
    (nerveComparison_bijective_edges X h)
  · intro n i h₀ hₙ f
    exact existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ f
  · have vertices :
        (fun x : X _⦋0⦌ ↦ (homotopyCategoryNerveComparison X).app (op ⦋0⦌) x) =
          (fun x ↦ nerveEquiv.symm (SSet.HomotopyCategory.mk x)) :=
      funext homotopyCategoryNerveComparison_vertex
    change Function.Bijective (fun x : X _⦋0⦌ ↦
      (homotopyCategoryNerveComparison X).app (op ⦋0⦌) x)
    rw [vertices]
    exact nerveEquiv.symm.bijective.comp SSet.HomotopyCategory.objEquiv.symm.bijective

/-- HTT Proposition 1.1.2.2: the ordinary nerves are precisely the simplicial
sets with unique inner horn fillers, up to simplicial isomorphism. -/
theorem hasUniqueInnerHornFillers_iff_iso_nerve (X : SSet.{u}) :
    HasUniqueInnerHornFillers X ↔ ∃ C : Cat.{u, u}, Nonempty (X ≅ nerve C) := by
  constructor
  · intro h
    let := isIso_homotopyCategoryNerveComparison_of_uniqueInnerHornFillers X h
    exact ⟨Cat.of X.HomotopyCategory, ⟨asIso (homotopyCategoryNerveComparison X)⟩⟩
  · rintro ⟨C, ⟨e⟩⟩ n i h₀ hₙ f
    exact existsUnique_innerHornFiller_of_iso_nerve e h₀ hₙ f

end HigherToposTheory
