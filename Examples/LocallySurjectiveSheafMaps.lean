module

import all Examples.CanonicalTopologyAdjoint
import all Examples.CanonicalSheafProducts
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms

/-!
# Locally surjective maps of sheaves: examples

Instances of `HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps` (HTT Lemma 6.2.4.5) and
`HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms` (HTT Proposition 6.2.4.6(2)).

- **Local surjectivity on a space.** Let `p : F' ⟶ F` be a map of sheaves on a topological space. If
  every component of a value `F(U)` lifts to `F'` near every point of `U`, then `p` is an effective
  epimorphism (`isEffectiveEpimorphism_of_forall_exists_restriction_mem_range`).
- **Sheaves with local sections.** Let `F` be a sheaf on a topological space `T`. If every point has
  an open neighborhood on which `F` has a section, then the map from `F` to a final sheaf is an
  effective epimorphism (`isEffectiveEpimorphism_of_forall_exists_nonempty`). A global section is
  not needed for the local surjectivity: on the discrete space with two points, the presheaf which
  is a point on the proper open sets and empty on the whole space maps to a final presheaf by a
  locally surjective map, although it has no global section
  (`exists_isLocallySurjective_isEmpty`).
- **The Yoneda embedding.** All hypotheses of the proposition hold for the identity functor of the
  ∞-topos of presheaves on a small ∞-category `C` with pullbacks. So effective epimorphisms of
  presheaves are effective epimorphisms of sheaves for the canonical topology relative to the Yoneda
  embedding (`isEffectiveEpimorphism_yonedaTopology`).
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SiteSheaves
open HigherToposTheory.Examples.CanonicalSheafProducts
open HigherToposTheory.Examples.CanonicalTopologyAdjoint
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LocallySurjectiveSheafMaps

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Maps to a final sheaf on a topological space -/

section Opens

variable {T : Type u} [TopologicalSpace T]

private theorem hom_eq_of_isFinal {X : SSet.{u}} [X.Quasicategory] {t : X _⦋0⦌} (ht : IsFinal X t)
    {x : X.HomotopyCategory} (f g : x ⟶ HomotopyCategory.mk t) : f = g := by
  obtain ⟨h⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  exact h.hom_ext f g

/-- A map of presheaves on `T` to a final presheaf is locally surjective if every point of `T` has
an open neighborhood at which the source has a section. -/
theorem isLocallySurjective_of_forall_exists_nonempty
    {F t : (presheaves (nerve (Opens T))) _⦋0⦌} (ht : IsFinal _ t)
    (p : (presheaves (nerve (Opens T))).Edge F t)
    (hF : ∀ x : T, ∃ V : Opens T, x ∈ V ∧
      Nonempty ((presheaves.kanValue F (openVertex V)).obj _⦋0⦌)) :
    IsLocallySurjective (opensTopology T) p := by
  refine isLocallySurjective_iff_liftingSieve_mem.2 fun c η ↦ ?_
  obtain ⟨U, rfl⟩ := ComposableArrows.mk₀_surjective c
  refine mem_opensTopology _ fun x hx ↦ ?_
  obtain ⟨V, hxV, hV⟩ := hF x
  obtain ⟨a⟩ := (presheaves.nonempty_kanValue_iff_nonempty_edge F (openVertex V)).1 hV
  let i : (nerve (Opens T)).Edge (openVertex (V ⊓ U)) (openVertex V) :=
    nerve.edgeMk (homOfLE inf_le_left)
  refine ⟨V ⊓ U, nerve.edgeMk (homOfLE inf_le_right), ⟨hxV, hx⟩, ?_⟩
  exact (liftingSieve_homMk_iff _ _ _).2
    ⟨homMk (yonedaEdge i) ≫ homMk a, hom_eq_of_isFinal ht _ _⟩

/-- **A sheaf with local sections covers the final sheaf.** Let `F` be a sheaf on `T` such that
every point has an open neighborhood on which `F` has a section. Then every map from `F` to a sheaf
which is final among presheaves is an effective epimorphism of sheaves. -/
theorem isEffectiveEpimorphism_of_forall_exists_nonempty
    {F t : (sheavesOnSite (opensTopology T) : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t.val)
    (p : (sheavesOnSite (opensTopology T) : SSet.{u + 1}).Edge F t)
    (hF : ∀ x : T, ∃ V : Opens T, x ∈ V ∧
      Nonempty ((presheaves.kanValue F.val (openVertex V)).obj _⦋0⦌)) :
    IsEffectiveEpimorphism p :=
  isEffectiveEpimorphism_of_isLocallySurjective p
    (isLocallySurjective_of_forall_exists_nonempty ht _ hF)

/-- **Local surjectivity on a space.** Let `p : F' ⟶ F` be a map of sheaves on `T`. Suppose that for
every open `U`, every component `s` of `F(U)` and every point `x` of `U` there is an open
neighborhood `V ⊆ U` of `x` such that the restriction of `s` to `V` is the image of a component of
`F'(V)`. Then `p` is an effective epimorphism of sheaves. -/
theorem isEffectiveEpimorphism_of_forall_exists_restriction_mem_range
    {F' F : (sheavesOnSite (opensTopology T) : SSet.{u + 1}) _⦋0⦌}
    (p : (sheavesOnSite (opensTopology T) : SSet.{u + 1}).Edge F' F)
    (hp : ∀ (U : Opens T) (s : π₀ (presheaves.kanValue F.val (openVertex U)).obj), ∀ x ∈ U,
      ∃ (V : Opens T) (g : (nerve (Opens T)).Edge (openVertex V) (openVertex U)), x ∈ V ∧
        mapπ₀ (presheaves.kanRestriction F.val g).hom s ∈ Set.range (mapπ₀
          (presheaves.kanValueMap (p.map (sheavesOnSite _).ι) (openVertex V)).hom)) :
    IsEffectiveEpimorphism p := by
  refine isEffectiveEpimorphism_of_forall_family p fun c s ↦ ?_
  obtain ⟨U, rfl⟩ := ComposableArrows.mk₀_surjective c
  choose V g hV hg using hp U s
  exact ⟨U, fun x ↦ openVertex (V x x.2), fun x ↦ g x x.2, mem_opensTopology _ fun x hx ↦
    ⟨V x hx, g x hx, hV x hx, Sieve.ofArrows_mk _ _ (⟨x, hx⟩ : U)⟩, fun x ↦ hg x x.2⟩

/-- The sieve of the proper open sets of `T`. -/
private def properOpens (T : Type u) [TopologicalSpace T] : InfinitySieve (nerve (Opens T)) where
  obj x := nerveEquiv (HomotopyCategory.objEquiv x) ≠ ⊤
  closed x y f hy hx := by
    obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    exact hy (top_le_iff.1 (hx.symm.trans_le (leOfHom (nerve.homEquiv e))))

/-- **Local surjectivity without a global section.** On the discrete space with two points there is
a locally surjective map from a presheaf to a final presheaf whose source has no global section. -/
theorem exists_isLocallySurjective_isEmpty :
    ∃ (F t : (presheaves (nerve (Opens Bool))) _⦋0⦌)
      (p : (presheaves (nerve (Opens Bool))).Edge F t), IsFinal _ t ∧
        IsLocallySurjective (opensTopology Bool) p ∧
          IsEmpty ((presheaves.kanValue F (openVertex (⊤ : Opens Bool))).obj _⦋0⦌) := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves (nerve (Opens Bool))
  obtain ⟨e, h₁, h₀⟩ := ht.exists_hom (presheaves.ofSieve (properOpens Bool))
  refine ⟨_, t, SSet.Edge.mk e h₁ h₀, ht,
    isLocallySurjective_of_forall_exists_nonempty ht _ fun x ↦ ?_,
      not_nonempty_iff.1 fun h ↦ nonempty_kanValue_ofSieve_iff.1 h rfl⟩
  refine ⟨⟨{x}, isOpen_discrete _⟩, rfl, nonempty_kanValue_ofSieve_iff.2 fun h ↦ ?_⟩
  have h' : (!x) ∈ (⟨{x}, isOpen_discrete _⟩ : Opens Bool) :=
    (show (⟨{x}, isOpen_discrete _⟩ : Opens Bool) = ⊤ from h) ▸ trivial
  exact Bool.not_ne_self x h'

end Opens

/-! ### The canonical topology relative to the Yoneda embedding -/

section Yoneda

variable {C : SSet.{u}} [C.Quasicategory] (hC : IsCartesianFibration (arrowEndpoint C 1))

/-- **All hypotheses of the proposition hold for the Yoneda embedding.** Effective epimorphisms of
presheaves on `C` are effective epimorphisms of sheaves for the canonical topology relative to the
Yoneda embedding. -/
theorem isEffectiveEpimorphism_yonedaTopology
    {G : presheaves C ⟶ (sheavesOnSite (yonedaTopology hC) : SSet.{u + 1})}
    (hG : G ≫ (sheavesOnSite (yonedaTopology hC)).ι = 𝟙 _) {Y Z : (presheaves C) _⦋0⦌}
    {p : (presheaves C).Edge Y Z} (hp : IsEffectiveEpimorphism p) :
    IsEffectiveEpimorphism (p.map G) :=
  isEffectiveEpimorphism_map_rightAdjoint_factorization
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl (presheaves C))) hC isPullbackSquare_yoneda _ _
      (printedYonedaEmbedding_isFullyFaithful (A := C))
        (printedYonedaEmbedding_generatesUnderSmallColimits C) hG hp

end Yoneda

end

end HigherToposTheory.Examples.LocallySurjectiveSheafMaps
