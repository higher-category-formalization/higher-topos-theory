module

public import HigherToposTheory.Chapter5.ConstantConeFamilies
public import HigherToposTheory.Chapter5.SpaceTensorAmbientEnrichment
public import HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter5.CylinderCompositionSquares
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# Cotensors by spaces

Let `x` be an object of an ∞-category `C` and let `K` be a simplicial set. A cotensor of `x` by `K`
is an object `x^K` with equivalences `Map(y, x^K) ≃ Map(y, x)^K` in the homotopy category of spaces,
natural in the object `y`. This is
[HTT Remark 5.5.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482), the dual of the
description of tensors in
[HTT Corollary 4.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=320).

A natural map `Map(y, a) ⟶ Map(y, x)^K` is given by its value at the identity of `a`, which is a
family of edges `a ⟶ x` parametrized by `K`. So the data of a cotensor are an object `a` and a
family `l : K ⟶ Map(a, x)`, and the condition is that composition with `l` is an equivalence for
each `y` (`IsSpaceCotensor`).

## Main results

- `isSpaceCotensor_limitConeFamily_iff`: a cone over the constant diagram `K ⟶ C` with value `x` is
  a limit cone if and only if its family of edges exhibits the cone point as `x^K`.
- `exists_isSpaceCotensor_iff`: the cotensor exists if and only if the constant diagram has a limit.
- `IsSpaceCotensor.exists_equivalence`, `IsSpaceCotensor.edge_unique`: the cotensor is unique up to
  an equivalence, which is unique in the homotopy category of `C`.
- `spaceCotensorComparison_naturality`: the equivalences are natural for each edge `y ⟶ z`. The
  version for families of edges is `spaceCotensorComparison_comp`.
- `SpaceCotensor.enrichedMappingSpaceIso`, `SpaceCotensor.enrichedMappingSpaceIso_comp`: the same
  for the mapping spaces and the composition of the homotopy category enriched in spaces.
- `SpaceCotensor.map`, `SpaceCotensor.map_comp`, `SpaceCotensor.mappingSpaceIso_map`: functoriality
  in `K`.
- `SpaceCotensor.spacesIso`: in the ∞-category of spaces `x^K` is the space of maps from `K` to `x`.
- `SpaceCotensor.nonempty_of_admitsSmallLimits`: an ∞-category with small limits is cotensored over
  spaces.

HTT states the remark for a presentable ∞-category `C`. Then `C` has small limits by
[HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482), which is not
proved here. It is the hypothesis of `SpaceCotensor.nonempty_of_admitsSmallLimits`.

The mapping space `Map(y, z)` is the Kan complex `cylinderMappingFiber y z`, and its composition is
`cylinderPostcomposition`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding simplicialJoinInl simplicialJoinInr simplicialJoin
  rightMappingSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- The composite of two families of edges. -/
local notation:81 a:82 " ⊚ " b:82 => lift a b ≫ cylinderPostcomposition _ _ _

variable {A K T C : SSet.{u}} [C.Quasicategory] {a a' x y z : C _⦋0⦌}

/-- A family of edges `a ⟶ x` parametrized by `K` exhibits `a` as the cotensor of `x` by `K` if for
each object `y` composition with the family is an equivalence from `Map(y, a)` to the space of maps
from `K` to `Map(y, x)`. -/
@[expose] def IsSpaceCotensor (l : K ⟶ cylinderMappingFiber a x) : Prop :=
  ∀ y : C _⦋0⦌, IsIso (toKanHomotopyCategory.map (spaceCotensorComparison l y))

/-! ### The comparison maps -/

/-- The comparison map on a family of points of `Map(y, a)`. -/
theorem comp_spaceCotensorComparison (l : K ⟶ cylinderMappingFiber a x)
    (b : T ⟶ cylinderMappingFiber y a) :
    b ≫ spaceCotensorComparison l y = curry ((snd K T ≫ b) ⊚ (fst K T ≫ l)) := by
  rw [spaceCotensorComparison, ← curry_natural_left, ← Category.assoc]
  congr 2

/-- The comparison map only depends on the class of the family in the homotopy category. -/
theorem spaceCotensorComparison_congr {l l' : K ⟶ cylinderMappingFiber a x}
    (h : toKanHomotopyCategory.map l = toKanHomotopyCategory.map l') (y : C _⦋0⦌) :
    toKanHomotopyCategory.map (spaceCotensorComparison l y) =
      toKanHomotopyCategory.map (spaceCotensorComparison l' y) := by
  have := cylinderMappingFiber_kanComplex y x
  refine toKanHomotopyCategory_map_curry_iff.2 (cylinderPostcomposition_congr rfl ?_)
  rw [Functor.map_comp, Functor.map_comp, h]

/-- Being a universal family only depends on the class of the family in the homotopy category. -/
theorem isSpaceCotensor_congr {l l' : K ⟶ cylinderMappingFiber a x}
    (h : toKanHomotopyCategory.map l = toKanHomotopyCategory.map l') :
    IsSpaceCotensor l ↔ IsSpaceCotensor l' :=
  forall_congr' fun y ↦ by rw [spaceCotensorComparison_congr h y]

/-- Composition with an edge `y ⟶ z`, as a map `Map(z, w) ⟶ Map(y, w)`. -/
@[expose] def edgePrecomposition (e : C.Edge y z) (w : C _⦋0⦌) :
    cylinderMappingFiber z w ⟶ cylinderMappingFiber y w :=
  lift (edgeFamily _ e) (𝟙 _) ≫ cylinderPostcomposition y z w

/-- Composition with an edge `a ⟶ a'`, as a map `Map(y, a) ⟶ Map(y, a')`. -/
@[expose] def edgePostcomposition (e : C.Edge a a') (y : C _⦋0⦌) :
    cylinderMappingFiber y a ⟶ cylinderMappingFiber y a' :=
  lift (𝟙 _) (edgeFamily _ e) ≫ cylinderPostcomposition y a a'

/-- **Naturality of the comparison map in families.** For families of edges `b` from `y` to `z` and
`c` from `z` to `a`, the comparison map for `y` sends the composite of `b` and `c` to the composite
of `b` and the image of `c` under the comparison map for `z`. -/
theorem spaceCotensorComparison_comp (l : K ⟶ cylinderMappingFiber a x)
    (b : T ⟶ cylinderMappingFiber y z) (c : T ⟶ cylinderMappingFiber z a) :
    toKanHomotopyCategory.map ((b ⊚ c) ≫ spaceCotensorComparison l y) =
      toKanHomotopyCategory.map
        (curry ((snd K T ≫ b) ⊚ uncurry (c ≫ spaceCotensorComparison l z))) := by
  have := cylinderMappingFiber_kanComplex y x
  rw [comp_spaceCotensorComparison, comp_spaceCotensorComparison, uncurry_curry,
    toKanHomotopyCategory_map_curry_iff, ← cylinderPostcomposition_assoc, comp_lift_assoc]

/-- **Naturality of the comparison map.** For each edge `y ⟶ z` the square of the comparison maps
`Map(z, a) ⟶ Map(z, x)^K` and `Map(y, a) ⟶ Map(y, x)^K` commutes in the homotopy category of
spaces. -/
theorem spaceCotensorComparison_naturality (l : K ⟶ cylinderMappingFiber a x) (e : C.Edge y z) :
    toKanHomotopyCategory.map (spaceCotensorComparison l z) ≫
        toKanHomotopyCategory.map ((ihom K).map (edgePrecomposition e x)) =
      toKanHomotopyCategory.map (edgePrecomposition e a) ≫
        toKanHomotopyCategory.map (spaceCotensorComparison l y) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine Eq.trans ?_ (spaceCotensorComparison_comp l (edgeFamily _ e) (𝟙 _)).symm
  rw [Category.id_comp]
  congr 1
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_right, edgePrecomposition, comp_lift_assoc, comp_edgeFamily,
    comp_edgeFamily, Category.comp_id]

/-- Composition of the family with an edge into the cone point. -/
theorem spaceCotensorComparison_edgePostcomposition (l : K ⟶ cylinderMappingFiber a' x)
    (e : C.Edge a a') (y : C _⦋0⦌) :
    toKanHomotopyCategory.map (edgePostcomposition e y) ≫
        toKanHomotopyCategory.map (spaceCotensorComparison l y) =
      toKanHomotopyCategory.map (spaceCotensorComparison (edgeFamily K e ⊚ l) y) := by
  have := cylinderMappingFiber_kanComplex y x
  rw [← Functor.map_comp, comp_spaceCotensorComparison, spaceCotensorComparison,
    toKanHomotopyCategory_map_curry_iff, edgePostcomposition, comp_lift_assoc, Category.comp_id,
    comp_edgeFamily, cylinderPostcomposition_assoc, comp_lift_assoc, comp_edgeFamily]

/-- Restriction of the family to another shape. -/
theorem spaceCotensorComparison_comp_shape (k : A ⟶ K) (l : K ⟶ cylinderMappingFiber a x)
    (y : C _⦋0⦌) : spaceCotensorComparison (k ≫ l) y =
      spaceCotensorComparison l y ≫ (MonoidalClosed.pre k).app (cylinderMappingFiber y x) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    spaceCotensorComparison, spaceCotensorComparison, uncurry_curry, uncurry_curry, comp_lift_assoc]
  simp

/-- The function space `M^K` depends functorially on the Kan complex `M` in the homotopy
category. -/
theorem toKanHomotopyCategory_map_ihom_congr {M N : SSet.{u}} [N.KanComplex] {f g : M ⟶ N}
    (h : toKanHomotopyCategory.map f = toKanHomotopyCategory.map g) :
    toKanHomotopyCategory.map ((ihom K).map f) = toKanHomotopyCategory.map ((ihom K).map g) := by
  have hc (k : M ⟶ N) : (ihom K).map k = curry ((ihom.ev K).app M ≫ k) := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_eq, ihom.ev_naturality]
  rw [hc, hc, toKanHomotopyCategory_map_curry_iff, Functor.map_comp, Functor.map_comp, h]

/-- An equivalence of Kan complexes induces an equivalence of function spaces. -/
theorem isIso_toKanHomotopyCategory_map_ihom {M N : SSet.{u}} [M.KanComplex] [N.KanComplex]
    (f : M ⟶ N) [IsIso (toKanHomotopyCategory.map f)] :
    IsIso (toKanHomotopyCategory.map ((ihom K).map f)) := by
  obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory
    (inv (toKanHomotopyCategory.map f))
  refine ⟨toKanHomotopyCategory.map ((ihom K).map g), ?_, ?_⟩
  all_goals
    rw [← Functor.map_comp, ← Functor.map_comp, ← CategoryTheory.Functor.map_id,
      ← CategoryTheory.Functor.map_id]
    apply toKanHomotopyCategory_map_ihom_congr
    simp [hg]

/-- Composition with the family is evaluated at a vertex of `K` by composition in the homotopy
category of `C`. -/
theorem homMk_comp_of_map_eq {l : K ⟶ cylinderMappingFiber a x} {m : K ⟶ cylinderMappingFiber y x}
    {e : C.Edge y a} (h : toKanHomotopyCategory.map (edgeFamily K e ⊚ l) =
      toKanHomotopyCategory.map m) (k : K _⦋0⦌) :
    homMk e ≫ homMk (cylinderMappingFiberVertexEquiv a x (l.app _ k)) =
      homMk (cylinderMappingFiberVertexEquiv y x (m.app _ k)) := by
  have hv {b : C _⦋0⦌} (n : K ⟶ cylinderMappingFiber b x) : (SSet.const k : Δ[0] ⟶ K) ≫ n =
      edgeFamily Δ[0] (cylinderMappingFiberVertexEquiv b x (n.app _ k)) := by
    rw [edgeFamily, Equiv.symm_apply_apply, SSet.const_comp]
  obtain ⟨g, hg⟩ : ∃ g : C.Edge y x, homMk g =
      homMk e ≫ homMk (cylinderMappingFiberVertexEquiv a x (l.app _ k)) :=
    exists_edge_of_homotopyCategory_hom (x := .mk y) (y := .mk x) _
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg.symm
  rw [← hg, ← toKan_map_edgeFamily_iff, ← cylinderPostcomposition_edgeFamily s, ← hv, ← hv]
  have h' := congrArg (toKanHomotopyCategory.map (SSet.const k : Δ[0] ⟶ K) ≫ ·) h
  simp only [← Functor.map_comp] at h'
  simpa [comp_lift_assoc] using h'

/-! ### The universal property -/

namespace IsSpaceCotensor

variable {l : K ⟶ cylinderMappingFiber a x} {l' : K ⟶ cylinderMappingFiber a' x}

/-- Each family of edges `y ⟶ x` parametrized by `K × T` is the composite of the universal family
and a family of edges `y ⟶ a` parametrized by `T`. -/
theorem exists_family (h : IsSpaceCotensor l) (m : K ⊗ T ⟶ cylinderMappingFiber y x) :
    ∃ b : T ⟶ cylinderMappingFiber y a, toKanHomotopyCategory.map
      ((snd K T ≫ b) ⊚ (fst K T ≫ l)) = toKanHomotopyCategory.map m := by
  have := cylinderMappingFiber_kanComplex y x
  have := cylinderMappingFiber_kanComplex y a
  have := h y
  obtain ⟨b, hb⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory
    (toKanHomotopyCategory.map (curry m) ≫
      inv (toKanHomotopyCategory.map (spaceCotensorComparison l y)))
  refine ⟨b, ?_⟩
  rw [← toKanHomotopyCategory_map_curry_iff, ← comp_spaceCotensorComparison, Functor.map_comp, hb,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The factorization through the universal family is unique in the homotopy category. -/
theorem family_unique (h : IsSpaceCotensor l) {b b' : T ⟶ cylinderMappingFiber y a}
    (hb : toKanHomotopyCategory.map ((snd K T ≫ b) ⊚ (fst K T ≫ l)) =
      toKanHomotopyCategory.map ((snd K T ≫ b') ⊚ (fst K T ≫ l))) :
    toKanHomotopyCategory.map b = toKanHomotopyCategory.map b' := by
  have := cylinderMappingFiber_kanComplex y x
  have := h y
  rw [← toKanHomotopyCategory_map_curry_iff, ← comp_spaceCotensorComparison,
    ← comp_spaceCotensorComparison, Functor.map_comp, Functor.map_comp] at hb
  exact (cancel_mono _).1 hb

/-- Each family of edges `y ⟶ x` parametrized by `K` is the composite of the universal family and an
edge `y ⟶ a`. -/
theorem exists_edge (h : IsSpaceCotensor l) (m : K ⟶ cylinderMappingFiber y x) :
    ∃ e : C.Edge y a, toKanHomotopyCategory.map (edgeFamily K e ⊚ l) =
      toKanHomotopyCategory.map m := by
  obtain ⟨b, hb⟩ := h.exists_family (T := Δ[0]) (fst K Δ[0] ≫ m)
  let e := cylinderMappingFiberVertexEquiv y a (SSet.yonedaEquiv b)
  have he : b = edgeFamily Δ[0] e := by
    rw [edgeFamily, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let i : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  refine ⟨e, ?_⟩
  have h' := congrArg (toKanHomotopyCategory.map i ≫ ·) hb
  simp only [← Functor.map_comp, he] at h'
  simpa [i, comp_lift_assoc] using h'

/-- The class of the edge in the factorization is unique. -/
theorem edge_unique (h : IsSpaceCotensor l) {e e' : C.Edge y a}
    (he : toKanHomotopyCategory.map (edgeFamily K e ⊚ l) =
      toKanHomotopyCategory.map (edgeFamily K e' ⊚ l)) : homMk e = homMk e' := by
  rw [← toKan_map_edgeFamily_iff]
  apply h.family_unique
  have h' := congrArg (toKanHomotopyCategory.map (fst K Δ[0]) ≫ ·) he
  simp only [← Functor.map_comp] at h'
  simpa [comp_lift_assoc] using h'

private theorem homMk_comp_of_factorizations (h : IsSpaceCotensor l) {e : C.Edge a a'}
    {e' : C.Edge a' a}
    (he : toKanHomotopyCategory.map (edgeFamily K e ⊚ l') = toKanHomotopyCategory.map l)
    (he' : toKanHomotopyCategory.map (edgeFamily K e' ⊚ l) = toKanHomotopyCategory.map l') :
    homMk e ≫ homMk e' = 𝟙 _ := by
  obtain ⟨g, hg⟩ : ∃ g : C.Edge a a, homMk g = homMk e ≫ homMk e' :=
    exists_edge_of_homotopyCategory_hom (x := .mk a) (y := .mk a) _
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg.symm
  rw [← hg, ← SSet.HomotopyCategory.homMk_id]
  apply h.edge_unique
  rw [edgeFamily_id, constantCylinder_cylinderPostcomposition, ← he,
    cylinderPostcomposition_congr (cylinderPostcomposition_edgeFamily s K).symm rfl,
    cylinderPostcomposition_assoc]
  exact cylinderPostcomposition_congr rfl he'

/-- **Uniqueness of the cotensor.** An edge between two cotensors which is compatible with the
universal families is an equivalence. -/
theorem isIso_homMk (h : IsSpaceCotensor l) (h' : IsSpaceCotensor l') {e : C.Edge a a'}
    (he : toKanHomotopyCategory.map (edgeFamily K e ⊚ l') = toKanHomotopyCategory.map l) :
    IsIso (homMk e) := by
  obtain ⟨e', he'⟩ := h.exists_edge l'
  exact ⟨homMk e', h.homMk_comp_of_factorizations he he', h'.homMk_comp_of_factorizations he' he⟩

/-- **Uniqueness of the cotensor.** Two cotensors of `x` by `K` are equivalent, by an edge which is
compatible with the universal families. The class of the edge is unique by `edge_unique`. -/
theorem exists_equivalence (h : IsSpaceCotensor l) (h' : IsSpaceCotensor l') :
    ∃ e : C.Edge a a', IsIso (homMk e) ∧
      toKanHomotopyCategory.map (edgeFamily K e ⊚ l') = toKanHomotopyCategory.map l := by
  obtain ⟨e, he⟩ := h'.exists_edge l
  exact ⟨e, h.isIso_homMk h' he, he⟩

end IsSpaceCotensor

/-! ### Limits of constant diagrams -/

/-- **A cone over the constant diagram with value `x` is a limit cone if and only if its family of
edges exhibits the cone point as the cotensor of `x`.** -/
theorem isSpaceCotensor_limitConeFamily_iff (q : simplicialLeftCone K ⟶ C)
    (ha : simplicialLeftConePoint.app K ≫ q = SSet.const a)
    (hx : simplicialLeftConeDiagram.app K ≫ q = SSet.const x) :
    IsSpaceCotensor (limitConeFamily q ha hx) ↔ IsLimitDiagram q :=
  (isLimitDiagram_iff_spaceCotensorComparison q ha hx).symm

/-- **Existence.** The object `x` has a cotensor by `K` if and only if the constant diagram
`K ⟶ C` with value `x` has a limit. -/
theorem exists_isSpaceCotensor_iff (K : SSet.{u}) (x : C _⦋0⦌) :
    (∃ (a : C _⦋0⦌) (l : K ⟶ cylinderMappingFiber a x), IsSpaceCotensor l) ↔
      ∃ q : simplicialLeftCone K ⟶ C,
        simplicialLeftConeDiagram.app K ≫ q = SSet.const x ∧ IsLimitDiagram q := by
  constructor
  · rintro ⟨a, l, hl⟩
    obtain ⟨q, ha, hx, hq⟩ := exists_limitConeFamily_eq l
    exact ⟨q, hx, (isSpaceCotensor_limitConeFamily_iff q ha hx).1 ((isSpaceCotensor_congr hq).2 hl)⟩
  · rintro ⟨q, hx, hq⟩
    have ha : simplicialLeftConePoint.app K ≫ q =
        SSet.const (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact ⟨_, _, (isSpaceCotensor_limitConeFamily_iff q ha hx).2 hq⟩

/-! ### Chosen cotensors -/

variable (C) in
/-- A cotensor `x^K` of the object `x` by the simplicial set `K`. -/
structure SpaceCotensor (x : C _⦋0⦌) (K : SSet.{u}) where
  /-- The object `x^K`. -/
  obj : C _⦋0⦌
  /-- The universal family of edges `x^K ⟶ x` parametrized by `K`. -/
  family : K ⟶ cylinderMappingFiber obj x
  /-- The family is universal. -/
  isSpaceCotensor : IsSpaceCotensor family

namespace SpaceCotensor

/-- A limit of the constant diagram gives a cotensor. -/
theorem nonempty_of_limit
    (h : ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = SSet.const x ∧ IsLimitDiagram q) :
    Nonempty (SpaceCotensor C x K) := by
  obtain ⟨a, l, hl⟩ := (exists_isSpaceCotensor_iff K x).2 h
  exact ⟨⟨a, l, hl⟩⟩

/-- **HTT Remark 5.5.2.6 for ∞-categories with small limits.** If `C` admits small limits, then `C`
is cotensored over spaces: each object `x` has a cotensor by each small simplicial set. For a
presentable ∞-category the hypothesis is
[HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482). -/
theorem nonempty_of_admitsSmallLimits (hC : AdmitsSmallLimits.{u, v} C) (x : C _⦋0⦌) (K : SSet.{u})
    [FunctorToTypes.Small.{v} K] : Nonempty (SpaceCotensor C x K) :=
  nonempty_of_limit (hC (SSet.const x))

/-- The equivalence `Map(y, x^K) ≃ Map(y, x)^K` in the homotopy category of spaces. -/
@[expose] def mappingSpaceIso (t : SpaceCotensor C x K) (y : C _⦋0⦌) :
    toKanHomotopyCategory.obj (cylinderMappingFiber y t.obj) ≅
      toKanHomotopyCategory.obj ((ihom K).obj (cylinderMappingFiber y x)) :=
  have := t.isSpaceCotensor y
  asIso (toKanHomotopyCategory.map (spaceCotensorComparison t.family y))

/-- The equivalence is composition with the universal family. -/
@[simp]
theorem mappingSpaceIso_hom (t : SpaceCotensor C x K) (y : C _⦋0⦌) :
    (t.mappingSpaceIso y).hom =
      toKanHomotopyCategory.map (spaceCotensorComparison t.family y) := rfl

/-- **The equivalence `Map(y, x^K) ≃ Map(y, x)^K` is natural in `y`.** -/
theorem mappingSpaceIso_naturality (t : SpaceCotensor C x K) (e : C.Edge y z) :
    (t.mappingSpaceIso z).hom ≫ toKanHomotopyCategory.map ((ihom K).map (edgePrecomposition e x)) =
      toKanHomotopyCategory.map (edgePrecomposition e t.obj) ≫ (t.mappingSpaceIso y).hom :=
  spaceCotensorComparison_naturality t.family e

/-- An edge `x^K ⟶ x^A` over a map `k : A ⟶ K`. -/
def mapEdge (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) (k : A ⟶ K) :
    C.Edge s.obj t.obj :=
  (t.isSpaceCotensor.exists_edge (k ≫ s.family)).choose

/-- The edge `x^K ⟶ x^A` is compatible with the universal families. -/
theorem mapEdge_family (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) (k : A ⟶ K) :
    toKanHomotopyCategory.map (edgeFamily A (s.mapEdge t k) ⊚ t.family) =
      toKanHomotopyCategory.map (k ≫ s.family) :=
  (t.isSpaceCotensor.exists_edge (k ≫ s.family)).choose_spec

/-- **Functoriality in the simplicial set.** The class of the edge `x^K ⟶ x^A` in the homotopy
category of `C`. -/
def map (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) (k : A ⟶ K) :
    SSet.HomotopyCategory.mk s.obj ⟶ SSet.HomotopyCategory.mk t.obj :=
  homMk (s.mapEdge t k)

/-- The map `x^K ⟶ x^A` is the class of each edge which is compatible with the universal
families. -/
theorem map_eq_homMk (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) (k : A ⟶ K)
    {e : C.Edge s.obj t.obj} (he : toKanHomotopyCategory.map (edgeFamily A e ⊚ t.family) =
      toKanHomotopyCategory.map (k ≫ s.family)) : s.map t k = homMk e :=
  t.isSpaceCotensor.edge_unique ((s.mapEdge_family t k).trans he.symm)

/-- The map `x^K ⟶ x^A` only depends on the class of `A ⟶ K` in the homotopy category of spaces. -/
theorem map_congr (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) {k k' : A ⟶ K}
    (h : toKanHomotopyCategory.map k = toKanHomotopyCategory.map k') : s.map t k = s.map t k' :=
  s.map_eq_homMk t k ((s.mapEdge_family t k').trans (by rw [Functor.map_comp, Functor.map_comp, h]))

/-- The identity of `K` induces the identity of `x^K`. -/
@[simp]
theorem map_id (s : SpaceCotensor C x K) : s.map s (𝟙 K) = 𝟙 _ := by
  rw [← SSet.HomotopyCategory.homMk_id]
  apply s.map_eq_homMk
  rw [edgeFamily_id, constantCylinder_cylinderPostcomposition, Category.id_comp]

/-- The maps of cotensors are compatible with composition. -/
theorem map_comp {B : SSet.{u}} (s : SpaceCotensor C x K) (t : SpaceCotensor C x A)
    (r : SpaceCotensor C x B) (k : A ⟶ K) (j : B ⟶ A) :
    s.map t k ≫ t.map r j = s.map r (j ≫ k) := by
  obtain ⟨g, hg⟩ : ∃ g : C.Edge s.obj r.obj, homMk g = s.map t k ≫ t.map r j :=
    exists_edge_of_homotopyCategory_hom (x := .mk s.obj) (y := .mk r.obj) _
  obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg.symm
  rw [← hg]
  refine (s.map_eq_homMk r _ ?_).symm
  rw [cylinderPostcomposition_congr (cylinderPostcomposition_edgeFamily c B).symm rfl,
    cylinderPostcomposition_assoc, cylinderPostcomposition_congr rfl (t.mapEdge_family r j)]
  have h := congrArg (toKanHomotopyCategory.map j ≫ ·) (s.mapEdge_family t k)
  simp only [← Functor.map_comp] at h
  simpa [comp_lift_assoc] using h

/-- The equivalence of mapping spaces is natural in the simplicial set. -/
theorem mappingSpaceIso_map (s : SpaceCotensor C x K) (t : SpaceCotensor C x A) (k : A ⟶ K)
    (y : C _⦋0⦌) :
    toKanHomotopyCategory.map (edgePostcomposition (s.mapEdge t k) y) ≫ (t.mappingSpaceIso y).hom =
      (s.mappingSpaceIso y).hom ≫ toKanHomotopyCategory.map
        ((MonoidalClosed.pre k).app (cylinderMappingFiber y x)) := by
  rw [mappingSpaceIso_hom, mappingSpaceIso_hom, spaceCotensorComparison_edgePostcomposition,
    spaceCotensorComparison_congr (s.mapEdge_family t k), spaceCotensorComparison_comp_shape,
    Functor.map_comp]

/-- **The cotensor is well defined up to equivalence.** -/
@[expose, simps] def objIso (s t : SpaceCotensor C x K) :
    SSet.HomotopyCategory.mk s.obj ≅ SSet.HomotopyCategory.mk t.obj where
  hom := s.map t (𝟙 K)
  inv := t.map s (𝟙 K)
  hom_inv_id := by rw [map_comp, Category.id_comp, map_id]
  inv_hom_id := by rw [map_comp, Category.id_comp, map_id]

end SpaceCotensor

/-! ### The enriched homotopy category -/

section Enriched

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "L" => toSimplicialGeometricHomotopyCategory
local notation "v" => SimplicialMap.homotopyEnrichmentVertex

/-- Composition `Map(y, z) × Map(z, x)^K ⟶ Map(y, x)^K` at each point of `K`. -/
def cotensorPrecomposition (K : SSet.{u}) (y z x : C _⦋0⦌) :
    cylinderMappingFiber y z ⊗ (ihom K).obj (cylinderMappingFiber z x) ⟶
      (ihom K).obj (cylinderMappingFiber y x) :=
  curry ((snd K _ ≫ fst _ _) ⊚ (K ◁ snd _ _ ≫ (ihom.ev K).app _))

/-- The comparison maps are compatible with composition. -/
theorem cylinderPostcomposition_spaceCotensorComparison (l : K ⟶ cylinderMappingFiber a x)
    (y z : C _⦋0⦌) :
    toKanHomotopyCategory.map (cylinderPostcomposition y z a ≫ spaceCotensorComparison l y) =
      toKanHomotopyCategory.map
        (cylinderMappingFiber y z ◁ spaceCotensorComparison l z ≫
          cotensorPrecomposition K y z x) := by
  have h := spaceCotensorComparison_comp l
    (fst (cylinderMappingFiber y z) (cylinderMappingFiber z a)) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at h
  rw [h]
  congr 1
  apply uncurry_injective
  rw [cotensorPrecomposition, uncurry_curry, uncurry_natural_left, uncurry_natural_left,
    uncurry_curry, comp_lift_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst,
    ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_snd, uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]

namespace SpaceCotensor

/-- **HTT Remark 5.5.2.6 in the enriched homotopy category.** The equivalence
`Map(y, x^K) ≃ Map(y, x)^K` for the mapping spaces of the `H`-enriched homotopy category of `C`. -/
def enrichedMappingSpaceIso (t : SpaceCotensor C x K) (y : C _⦋0⦌) :
    (v C y ⟶[H] v C t.obj) ≅ (L).obj ((ihom K).obj (cylinderMappingFiber y x)) :=
  have : IsIso ((L).map (spaceCotensorComparison t.family y)) :=
    Localization.inverts L simplicialGeometricWeakEquivalences _
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
        (t.isSpaceCotensor y))
  ambientEnrichedHomIso y t.obj ≪≫ asIso ((L).map (spaceCotensorComparison t.family y))

/-- **The equivalence is natural in `y` for the enriched composition**, on the whole mapping space
from `y` to `z`. -/
theorem enrichedMappingSpaceIso_comp (t : SpaceCotensor C x K) (y z : C _⦋0⦌) :
    eComp H (v C y) (v C z) (v C t.obj) ≫ (t.enrichedMappingSpaceIso y).hom =
      ((ambientEnrichedHomIso y z).hom ⊗ₘ (t.enrichedMappingSpaceIso z).hom) ≫
        Functor.LaxMonoidal.μ L _ _ ≫ (L).map (cotensorPrecomposition K y z x) := by
  have := cylinderMappingFiber_kanComplex y x
  have h := toKan_map_eq_iff_geometric.1
    (cylinderPostcomposition_spaceCotensorComparison t.family y z)
  change _ ≫ ((ambientEnrichedHomIso y t.obj).hom ≫ (L).map _) =
    (_ ⊗ₘ ((ambientEnrichedHomIso z t.obj).hom ≫ (L).map _)) ≫ _
  rw [← Category.assoc, ambientEnrichedHomIso_comp, geometricCylinderPostcomposition]
  simp only [Category.assoc]
  rw [← Functor.map_comp, h, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Category.assoc, ← Category.assoc, tensorHom_def, tensorHom_def]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

end SpaceCotensor

end Enriched

/-! ### Spaces -/

/-- Each space has a cotensor by each small simplicial set. -/
theorem nonempty_spaceCotensor_spaces (x : spaces.{v} _⦋0⦌) (K : SSet.{v + 1})
    [FunctorToTypes.Small.{v} K] : Nonempty (SpaceCotensor spaces.{v} x K) :=
  SpaceCotensor.nonempty_of_admitsSmallLimits admitsSmallLimits_spaces x K

/-- **In the ∞-category of spaces the cotensor `X^K` is the space of maps from `K` to `X`.** Here
the Kan complexes are lifted to the universe of `spaces`. -/
def SpaceCotensor.spacesIso {X Y : KanCat.{v}} {K : SSet.{v + 1}}
    (t : SpaceCotensor spaces.{v} (spaces.ofKan X) K) (h : t.obj = spaces.ofKan Y) :
    toKanHomotopyCategory.obj ((SSet.uliftFunctor.{v + 1, v}).obj Y.obj) ≅
      toKanHomotopyCategory.obj ((ihom K).obj ((SSet.uliftFunctor.{v + 1, v}).obj X.obj)) :=
  have : X.obj.KanComplex := X.property
  have : Y.obj.KanComplex := Y.property
  have := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan X)
  have := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan Y)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (liftedSpaceToCylinder_inverse X)
  have := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (liftedSpaceToCylinder_inverse Y)
  have := isIso_toKanHomotopyCategory_map_ihom (K := K) (liftedSpaceToCylinder X)
  asIso (toKanHomotopyCategory.map (liftedSpaceToCylinder Y)) ≪≫ eqToIso (by rw [h]) ≪≫
    t.mappingSpaceIso (spaces.ofKan onePointSpace) ≪≫
      (asIso (toKanHomotopyCategory.map ((ihom K).map (liftedSpaceToCylinder X)))).symm

end

end HigherToposTheory
