module

public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Chapter7.LocalBoundaryFillers

import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Homotopy classes of maps to the sections of a sheaf of spaces

Let `K` be a simplicial set. The set of homotopy classes of maps from `K` to a Kan complex is
functorial for the morphisms of the homotopy category of `spaces`. We prove the compatibility with
composition. For `K = Δ[0]` it is the statement for path components of
`HigherToposTheory.Chapter1.SpacesComponents`, and both follow from `exists_edge_spacesHom_comp` in
that module. It applies to the maps of sections given by morphisms of sheaves and by restrictions,
which compose only up to homotopy.

As an application, whether maps `∂Δ[k] ⟶ F(V)` extend locally to `Δ[k]` for all `V ⊆ U` depends
only on the class of the sheaf `F` in the homotopy category of `Shv(X)`.

## Main results

- `simplicialMapClasses_map_spacesHom_comp`: composition of edges of `spaces`.
- `simplicialMapClasses_map_sheafSectionsMap_comp` and
  `simplicialMapClasses_map_sheafSectionsMap_restriction`: composition of morphisms of sheaves and
  compatibility with restriction.
- `exists_local_boundary_filler_of_homMk_comp_eq_id`: transport of local boundary fillers along an
  equivalence of sheaves.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
  TopologicalSpace
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Edges of `spaces` -/

/-- The underlying maps of the edges of a triangle commute up to homotopy. -/
theorem simplicialMapClass_spacesHom_comp {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : Edge.CompStruct e f g) :
    simplicialMapClass (spacesHom e ≫ spacesHom f).hom = simplicialMapClass (spacesHom g).hom :=
  have ⟨w, h₁, h₀⟩ := exists_edge_spacesHom_comp h
  (π₀.sound (X := (ihom (spaces.vertexEquiv x).obj).obj (spaces.vertexEquiv z).obj)
    (Edge.mk w h₁ h₀)).symm

/-- Precomposition respects homotopy classes. -/
private theorem simplicialMapClass_comp_eq {K X Y : SSet.{u}} (g : K ⟶ X) {f f' : X ⟶ Y}
    (h : simplicialMapClass f = simplicialMapClass f') :
    simplicialMapClass (g ≫ f) = simplicialMapClass (g ≫ f') := by
  have key (f : X ⟶ Y) : simplicialMapClass (g ≫ f) =
      mapπ₀ ((MonoidalClosed.pre g).app Y) (simplicialMapClass f) :=
    (congrArg π₀.mk (functionSpaceVertexEquiv_pre g f)).symm
  rw [key, key, h]

/-- **Homotopy classes and composition in `spaces`.** If the edge `g` is the composite of `e` and
`f` in the homotopy category of `spaces`, then `g` acts on homotopy classes of maps from `K` as `e`
followed by `f`. -/
theorem simplicialMapClasses_map_spacesHom_comp {x y z : spaces.{u} _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) {K : SSet.{u}}
    (c : (simplicialMapClasses K).obj (spaces.vertexEquiv x).obj) :
    (simplicialMapClasses K).map (spacesHom f).hom
        ((simplicialMapClasses K).map (spacesHom e).hom c) =
      (simplicialMapClasses K).map (spacesHom g).hom c := by
  obtain ⟨k, rfl⟩ := simplicialMapClass_surjective _ _ c
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class,
    simplicialMapClasses_map_class, Category.assoc]
  exact simplicialMapClass_comp_eq k (simplicialMapClass_spacesHom_comp t)

/-! ### Sections of sheaves -/

variable {X : Type (u + 1)} [TopologicalSpace X]
  {F G H : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {K : SSet.{u}}

/-- The action of morphisms of sheaves on homotopy classes of maps to the sections is compatible
with composition. -/
theorem simplicialMapClasses_map_sheafSectionsMap_comp {f : Edge F G} {g : Edge G H} {h : Edge F H}
    (e : homMk f ≫ homMk g = homMk h) (V : Opens X)
    (c : (simplicialMapClasses K).obj (sheafSections F V)) :
    (simplicialMapClasses K).map (sheafSectionsMap g V)
        ((simplicialMapClasses K).map (sheafSectionsMap f V) c) =
      (simplicialMapClasses K).map (sheafSectionsMap h V) c := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq e
  let t' := t.map ((sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex V) spaces.{u})
  let s : Edge.CompStruct (sheafValueMap f V) (sheafValueMap g V) (sheafValueMap h V) :=
    Edge.CompStruct.mk t'.simplex t'.d₂ t'.d₀ t'.d₁
  exact simplicialMapClasses_map_spacesHom_comp (HomotopyCategory.homMk_comp_homMk s) c

/-- The identity morphism of a sheaf acts as the identity. -/
theorem simplicialMapClasses_map_sheafSectionsMap_id (V : Opens X)
    (c : (simplicialMapClasses K).obj (sheafSections F V)) :
    (simplicialMapClasses K).map (sheafSectionsMap (Edge.id F) V) c = c := by
  have h : sheafValueMap (Edge.id F) V = Edge.id _ := by
    have key {C : SSet.{u + 1}} {x a : C _⦋0⦌} (e : Edge x x) (h : e.edge = C.σ 0 a) :
        e = Edge.id x := by
      obtain rfl : a = x := (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm.trans
        ((congrArg (C.δ 1) h).symm.trans e.src_eq)
      exact Edge.ext h
    exact key _ (SSet.σ_naturality_apply
      ((sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex V) spaces.{u}) 0 F)
  change (simplicialMapClasses K).map (spacesHom (sheafValueMap (Edge.id F) V)).hom c = c
  rw [h, spacesHom_id]
  exact ConcreteCategory.congr_hom ((simplicialMapClasses K).map_id _) c

/-- The action of a morphism of sheaves on homotopy classes of maps to the sections commutes with
restriction. -/
theorem simplicialMapClasses_map_sheafSectionsMap_restriction (f : Edge F G) {V U : Opens X}
    (h : V ≤ U) (c : (simplicialMapClasses K).obj (sheafSections F U)) :
    (simplicialMapClasses K).map (sheafSectionsMap f V)
        ((simplicialMapClasses K).map (sheafSectionsRestriction F h) c) =
      (simplicialMapClasses K).map (sheafSectionsRestriction G h)
        ((simplicialMapClasses K).map (sheafSectionsMap f U) c) := by
  have nat : homMk (sheafRestriction F h) ≫ homMk (sheafValueMap f V) =
      homMk (sheafValueMap f U) ≫ homMk (sheafRestriction G h) := by
    rw [sheafValueMap_eq, sheafValueMap_eq]
    exact functionSpaceEdgeValue_naturality (diagramEdge f) (nerve.edgeMk (homOfLE h).op)
  obtain ⟨g, hg⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (homMk (sheafRestriction F h) ≫ homMk (sheafValueMap f V))
  exact (simplicialMapClasses_map_spacesHom_comp hg.symm c).trans
    (simplicialMapClasses_map_spacesHom_comp (nat.symm.trans hg.symm) c).symm

/-- **Transport of local boundary fillers.** Let `e : F ⟶ G` and `e' : G ⟶ F` be morphisms of
sheaves of spaces with `e ∘ e'` homotopic to the identity of `G`. Let `V` be an open subset such
that every map `∂Δ[k] ⟶ F(V)` extends to `Δ[k]` near each point of `V`. Then the same holds
for `G`. -/
theorem exists_local_boundary_filler_of_homMk_comp_eq_id {e : Edge F G} {e' : Edge G F}
    (he : homMk e' ≫ homMk e = 𝟙 _) {k : ℕ} {V : Opens X}
    (hF : ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections F V), ∀ x ∈ V,
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections F W,
        (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction F hWV)
    (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections G V) {x : X} (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections G W,
      (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction G hWV := by
  obtain ⟨W, hWV, hxW, h⟩ := hF (g ≫ sheafSectionsMap e' V) x hx
  refine ⟨W, hWV, hxW, ?_⟩
  have : (sheafSections F W).KanComplex := (spaces.vertexEquiv (sheafValue F W)).property
  have : (sheafSections G W).KanComplex := (spaces.vertexEquiv (sheafValue G W)).property
  obtain ⟨y, hy⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const _).1 h
  refine (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2
    ⟨(sheafSectionsMap e W).app _ y, ?_⟩
  have hid := simplicialMapClasses_map_sheafSectionsMap_comp
    (he.trans (HomotopyCategory.homMk_id G).symm) W
      (simplicialMapClass (g ≫ sheafSectionsRestriction G hWV))
  have hnat := simplicialMapClasses_map_sheafSectionsMap_restriction e' hWV (simplicialMapClass g)
  rw [simplicialMapClasses_map_sheafSectionsMap_id] at hid
  simp only [simplicialMapClasses_map_class] at hid hnat
  have hc := congrArg ((simplicialMapClasses _).map (sheafSectionsMap e W)) (hnat.trans hy)
  rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class, SSet.const_comp] at hc
  exact hid.symm.trans hc

end HigherToposTheory
