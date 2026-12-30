module

public import HigherToposTheory.Chapter5.SpaceCotensors
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Presentable ∞-categories are cotensored over spaces

[HTT Remark 5.5.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482), April 9, 2017: for
an object `x` of a presentable ∞-category `C` and a simplicial set `K` there is an object `x^K`,
well defined up to equivalence, with natural isomorphisms `Map(y, x^K) ≃ Map(y, x)^K` in the
homotopy category of spaces.

`Chapter5/SpaceCotensors` proves this for ∞-categories with small limits. A presentable ∞-category
has small limits by
[HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482), which is proved in
`Chapter6/ElementaryToposCartesianClosed`.

## Main results

- `IsPresentableQuasicategory.nonempty_spaceCotensor`: the cotensor `x^K` exists.
- `IsPresentableQuasicategory.exists_naturalCotensorIso`: the remark as printed. An object `a` with
  natural isomorphisms `Map(y, a) ≃ Map(y, x)^K` exists, and any other such object is equivalent to
  `a`.
- `NaturalCotensorIso.exists_equivalence`: the uniqueness holds in each ∞-category. The isomorphisms
  only have to be natural for the edges `y ⟶ z`, and need not come from a family `K ⟶ Map(a, x)`.
- `IsSpaceCotensor.comp_weakEquivalence`, `SpaceCotensor.isIso_map`: a weak homotopy equivalence
  `A ⟶ K` induces an equivalence `x^K ⟶ x^A`.
- `IsPresentableQuasicategory.admitsSmallLimits`,
  `IsPresentableQuasicategory.admitsFiniteColimits_op`: small and finite limits, in the forms which
  other results of the Book take as hypotheses.

A presentable ∞-category is a simplicial set in the universe `u + 1` with small colimits which is
accessible in the form of
[HTT Proposition 5.4.2.2 (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441). The
simplicial set `K` is `u`-small in each degree.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding simplicialJoinInl simplicialJoinInr simplicialJoin
  rightMappingSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A K C : SSet.{u}} [C.Quasicategory] {a a' x y z : C _⦋0⦌}

/-! ### Weak homotopy equivalences of simplicial sets -/

/-- The restriction of a universal family along a weak homotopy equivalence is universal. -/
theorem IsSpaceCotensor.comp_weakEquivalence {l : K ⟶ cylinderMappingFiber a x}
    (hl : IsSpaceCotensor l) {k : A ⟶ K} (hk : simplicialGeometricWeakEquivalences k) :
    IsSpaceCotensor (k ≫ l) := fun y ↦ by
  have := cylinderMappingFiber_kanComplex y x
  have := hl y
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_pre_app (cylinderMappingFiber y x) hk)
  rw [spaceCotensorComparison_comp_shape, Functor.map_comp]
  infer_instance

/-- **The cotensor only depends on the homotopy type of the simplicial set.** A weak homotopy
equivalence `A ⟶ K` induces an equivalence `x^K ⟶ x^A`. -/
theorem SpaceCotensor.isIso_map (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) {k : A ⟶ K}
    (hk : simplicialGeometricWeakEquivalences k) : IsIso (s.map t k) := by
  obtain ⟨e, he, hf⟩ :=
    (s.isSpaceCotensor.comp_weakEquivalence hk).exists_equivalence t.isSpaceCotensor
  rwa [s.map_eq_homMk t k hf]

/-! ### Uniqueness from natural isomorphisms -/

/-- Isomorphisms `Map(y, a) ≃ Map(y, x)^K` in the homotopy category of spaces, for all objects `y`,
which are natural for the edges `y ⟶ z`. -/
structure NaturalCotensorIso (x : C _⦋0⦌) (K : SSet.{u}) (a : C _⦋0⦌) where
  /-- The isomorphism for the object `y`. -/
  iso (y : C _⦋0⦌) : toKanHomotopyCategory.obj (cylinderMappingFiber y a) ≅
    toKanHomotopyCategory.obj ((ihom K).obj (cylinderMappingFiber y x))
  /-- The isomorphisms commute with composition with an edge `y ⟶ z`. -/
  naturality {y z : C _⦋0⦌} (e : C.Edge y z) :
    (iso z).hom ≫ toKanHomotopyCategory.map ((ihom K).map (edgePrecomposition e x)) =
      toKanHomotopyCategory.map (edgePrecomposition e a) ≫ (iso y).hom

/-- A cotensor has natural isomorphisms `Map(y, x^K) ≃ Map(y, x)^K`. -/
@[expose, simps] def SpaceCotensor.naturalCotensorIso (t : SpaceCotensor C x K) :
    NaturalCotensorIso x K t.obj where
  iso := t.mappingSpaceIso
  naturality := t.mappingSpaceIso_naturality

/-- The Yoneda lemma for maps `Map(y, a) ⟶ Map(y, a')` in the homotopy category of spaces: on points
such a natural map is composition with an edge `a ⟶ a'`. -/
private theorem exists_edge_of_natural
    (α : ∀ y : C _⦋0⦌, toKanHomotopyCategory.obj (cylinderMappingFiber y a) ⟶
      toKanHomotopyCategory.obj (cylinderMappingFiber y a'))
    (hα : ∀ {y z : C _⦋0⦌} (e : C.Edge y z),
      α z ≫ toKanHomotopyCategory.map (edgePrecomposition e a') =
        toKanHomotopyCategory.map (edgePrecomposition e a) ≫ α y) :
    ∃ e : C.Edge a a', ∀ (y : C _⦋0⦌) (f : C.Edge y a) (g : C.Edge y a'),
      homMk f ≫ homMk e = homMk g →
        toKanHomotopyCategory.map (edgeFamily Δ[0] f) ≫ α y =
          toKanHomotopyCategory.map (edgeFamily Δ[0] g) := by
  have hpre {w y z : C _⦋0⦌} {f : C.Edge y z} {e : C.Edge z w} {g : C.Edge y w}
      (h : homMk f ≫ homMk e = homMk g) :
      toKanHomotopyCategory.map (edgeFamily Δ[0] e) ≫
        toKanHomotopyCategory.map (edgePrecomposition f w) =
          toKanHomotopyCategory.map (edgeFamily Δ[0] g) := by
    obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    rw [← Functor.map_comp, ← cylinderPostcomposition_edgeFamily s, edgePrecomposition,
      comp_lift_assoc, comp_edgeFamily, Category.comp_id]
  have := cylinderMappingFiber_kanComplex a a'
  obtain ⟨b, hb⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory
    (toKanHomotopyCategory.map (edgeFamily Δ[0] (Edge.id a)) ≫ α a)
  let e := cylinderMappingFiberVertexEquiv a a' (SSet.yonedaEquiv b)
  have he : b = edgeFamily Δ[0] e := by
    rw [edgeFamily, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨e, fun y f g h ↦ ?_⟩
  have hf : homMk f ≫ homMk (Edge.id a) = homMk f := by
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]
  rw [← hpre hf, Category.assoc, ← hα, ← Category.assoc, ← hb, he, hpre h]

/-- **Uniqueness.** Two objects `a`, `a'` with natural isomorphisms to `Map(y, x)^K` are equivalent,
by an edge `e` such that on points composition with `e` is compatible with the isomorphisms. -/
theorem NaturalCotensorIso.exists_equivalence (φ : NaturalCotensorIso x K a)
    (ψ : NaturalCotensorIso x K a') :
    ∃ e : C.Edge a a', IsIso (homMk e) ∧ ∀ (y : C _⦋0⦌) (f : C.Edge y a) (g : C.Edge y a'),
      homMk f ≫ homMk e = homMk g →
        toKanHomotopyCategory.map (edgeFamily Δ[0] f) ≫ (φ.iso y).hom =
          toKanHomotopyCategory.map (edgeFamily Δ[0] g) ≫ (ψ.iso y).hom := by
  have hnat {b b' : C _⦋0⦌} (φ : NaturalCotensorIso x K b) (ψ : NaturalCotensorIso x K b')
      {y z : C _⦋0⦌} (e : C.Edge y z) :
      ((φ.iso z).hom ≫ (ψ.iso z).inv) ≫ toKanHomotopyCategory.map (edgePrecomposition e b') =
        toKanHomotopyCategory.map (edgePrecomposition e b) ≫ (φ.iso y).hom ≫ (ψ.iso y).inv := by
    rw [← cancel_mono (ψ.iso y).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← ψ.naturality, Iso.inv_hom_id_assoc, φ.naturality]
  have hinv {b b' : C _⦋0⦌} (φ : NaturalCotensorIso x K b) (ψ : NaturalCotensorIso x K b')
      {e : C.Edge b b'} {e' : C.Edge b' b}
      (h : ∀ (y : C _⦋0⦌) (f : C.Edge y b) (g : C.Edge y b'), homMk f ≫ homMk e = homMk g →
        toKanHomotopyCategory.map (edgeFamily Δ[0] f) ≫ (φ.iso y).hom ≫ (ψ.iso y).inv =
          toKanHomotopyCategory.map (edgeFamily Δ[0] g))
      (h' : ∀ (y : C _⦋0⦌) (f : C.Edge y b') (g : C.Edge y b), homMk f ≫ homMk e' = homMk g →
        toKanHomotopyCategory.map (edgeFamily Δ[0] f) ≫ (ψ.iso y).hom ≫ (φ.iso y).inv =
          toKanHomotopyCategory.map (edgeFamily Δ[0] g)) :
      homMk e ≫ homMk e' = 𝟙 _ := by
    obtain ⟨g, hg⟩ : ∃ g : C.Edge b b, homMk g = homMk e ≫ homMk e' :=
      exists_edge_of_homotopyCategory_hom (x := .mk b) (y := .mk b) _
    rw [← hg, ← SSet.HomotopyCategory.homMk_id, ← toKan_map_edgeFamily_iff, ← h' b e g hg.symm,
      ← h b (Edge.id b) e (by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp])]
    simp
  obtain ⟨e, he⟩ := exists_edge_of_natural (fun y ↦ (φ.iso y).hom ≫ (ψ.iso y).inv) (hnat φ ψ)
  obtain ⟨e', he'⟩ := exists_edge_of_natural (fun y ↦ (ψ.iso y).hom ≫ (φ.iso y).inv) (hnat ψ φ)
  refine ⟨e, ⟨homMk e', hinv φ ψ he he', hinv ψ φ he' he⟩, fun y f g h ↦ ?_⟩
  rw [← he y f g h]
  simp

end

/-! ### Presentable ∞-categories -/

namespace IsPresentableQuasicategory

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- [HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482), in the form
of the predicate `AdmitsSmallLimits`. The proof is
`ElementaryToposCartesianClosed.admitsSmallLimits_of_isPresentable`. -/
theorem admitsSmallLimits (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    AdmitsSmallLimits.{u + 1, u} C :=
  fun {_} _ d ↦ ElementaryToposCartesianClosed.admitsSmallLimits_of_isPresentable hC d

/-- A presentable ∞-category has finite limits. -/
theorem admitsFiniteColimits_op (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    AdmitsFiniteColimits C.op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
  have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, hlim⟩ := hC.admitsSmallLimits d
  exact ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram d _).2 (by simpa only [Equiv.apply_symm_apply] using hlim)⟩

/-- **HTT Remark 5.5.2.6.** A presentable ∞-category is cotensored over spaces: each object `x` has
a cotensor `x^K` by each small simplicial set `K`. The isomorphisms `Map(y, x^K) ≃ Map(y, x)^K` are
`SpaceCotensor.mappingSpaceIso`, and `SpaceCotensor.enrichedMappingSpaceIso` in the enriched
homotopy category. -/
theorem nonempty_spaceCotensor (hC : IsPresentableQuasicategory.{u, u + 1} C) (x : C _⦋0⦌)
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] : Nonempty (SpaceCotensor C x K) :=
  SpaceCotensor.nonempty_of_admitsSmallLimits hC.admitsSmallLimits x K

/-- **HTT Remark 5.5.2.6 as printed.** Let `x` be an object of a presentable ∞-category and `K` a
small simplicial set. There is an object `a` with natural isomorphisms `Map(y, a) ≃ Map(y, x)^K` in
the homotopy category of spaces, and each object with this property is equivalent to `a`. -/
theorem exists_naturalCotensorIso (hC : IsPresentableQuasicategory.{u, u + 1} C) (x : C _⦋0⦌)
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    ∃ a : C _⦋0⦌, Nonempty (NaturalCotensorIso x K a) ∧ ∀ a' : C _⦋0⦌,
      Nonempty (NaturalCotensorIso x K a') → ∃ e : C.Edge a a', IsIso (homMk e) := by
  obtain ⟨t⟩ := hC.nonempty_spaceCotensor x K
  exact ⟨t.obj, ⟨t.naturalCotensorIso⟩, fun a' ⟨ψ⟩ ↦
    (t.naturalCotensorIso.exists_equivalence ψ).imp fun _ h ↦ h.1⟩

end IsPresentableQuasicategory

end HigherToposTheory
