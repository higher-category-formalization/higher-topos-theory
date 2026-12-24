module

public import HigherToposTheory.Chapter6.InitialSheaves
public import HigherToposTheory.Chapter6.PresheafConeComparison
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.DisjointSummandMonomorphisms
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.InitialSheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Sheaves carry disjoint covering families to products

Let `J` be a Grothendieck topology on a small ∞-category `C` with pullbacks, and let `g a : x a ⟶ c`
be a small family of morphisms of `C` such that

- every sieve on `c` containing all `g a` covers `c`;
- if `a ≠ b` and `d` maps to `x a` and to `x b` over `c`, then the empty sieve covers `d`;
- every `g a` is a monomorphism.

`SiteSheaves.isLimitDiagram_of_disjoint_covering` shows that a sheaf `F` exhibits `F c` as the
product of the values `F (x a)`. This is the part of
[HTT, Lemma 6.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=615) which concerns
the site alone. The lemma follows in `HigherToposTheory.Chapter6.CanonicalSheafProducts`.

## Route

Let `y` be the Yoneda embedding, `P` the coproduct of the `y (x a)` in presheaves on `C`, and
`φ : P ⟶ y c` the map given by the `g a`. The cone of values of `F` is a limit exactly when `F` is
local for `φ` (`PresheafConeComparison`).

1. `φ` factors as an effective epimorphism `P ⟶ R` followed by a monomorphism `R ⟶ y c`. The
   monomorphism corresponds to the sieve of all morphisms whose Yoneda image factors through it
   (`correspondsToSieve_factorizationSieve`). This sieve contains all `g a`, so it covers and `F` is
   local for `R ⟶ y c`.
2. On an object `d` which the empty sieve does not cover, two points of `P d` over the same
   morphism `d ⟶ c` lie in the same summand by the second condition, and are equal by the third. So
   `P d ⟶ y c d` is a monomorphism (`isMonomorphism_valueAt_comparison`), and `P d ⟶ R d` is an
   equivalence.
3. The values of `F` at the objects covered by the empty sieve are contractible. So `F` is the right
   Kan extension of its restriction to the other objects
   (`isPointwiseRightKan_nonemptyObjects`), and it is local for `P ⟶ R` by step 2 and
   `isIso_nativePrecomposition_of_isIso_restriction`.

HTT pulls `φ` back along itself and argues after sheafification. Sheafification is not used here.

Sheaves are those of `HigherToposTheory.Chapter6.InitialSheaves` (HTT Definition 6.2.2.6). `C` lies
in `SSet.{u}`, and its lift to the next universe is `(SSet.uliftFunctor.{u + 1, u}).obj C`;
`uliftEdge` and `yonedaEdge` are the images of an edge of `C` in the lift and in presheaves.

Private declarations of the files under `import all` are used for the Yoneda embedding on
homotopy classes, the legs of a cone over a discrete diagram, and effective epimorphisms of spaces.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

variable {C : SSet.{u}}

/-- The lift of an edge of `C` to the universe of the presheaves on `C`. -/
@[expose] def uliftEdge {x y : C _⦋0⦌} (g : C.Edge x y) :
    ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up g.edge) (congrArg ULift.up g.src_eq) (congrArg ULift.up g.tgt_eq)

/-- The image of an edge of `C` under the Yoneda embedding. -/
@[expose] def yonedaEdge {x y : C _⦋0⦌} (g : C.Edge x y) :
    (presheaves C).Edge (printedYonedaVertex x) (printedYonedaVertex y) :=
  (uliftEdge g).map (printedYonedaEmbedding C)

/-! ### The Yoneda embedding on homotopy classes -/

section Classes

variable [C.Quasicategory]

/-- The lift to the next universe preserves and reflects commutative triangles. -/
theorem homMk_uliftEdge_comp_iff {x y z : C _⦋0⦌} {a : C.Edge x y} {b : C.Edge y z}
    {c : C.Edge x z} : homMk (uliftEdge a) ≫ homMk (uliftEdge b) = homMk (uliftEdge c) ↔
      homMk a ≫ homMk b = homMk c := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff _).2 ‹_›
  constructor
  · intro h
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk t.simplex.down
      (congrArg ULift.down t.d₂) (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁))
  · intro h
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (ULift.up t.simplex)
      (congrArg ULift.up t.d₂) (congrArg ULift.up t.d₀) (congrArg ULift.up t.d₁))

/-- The Yoneda embedding preserves and reflects commutative triangles. -/
theorem homMk_yonedaEdge_comp_iff {x y z : C _⦋0⦌} {a : C.Edge x y} {b : C.Edge y z}
    {c : C.Edge x z} : homMk (yonedaEdge a) ≫ homMk (yonedaEdge b) = homMk (yonedaEdge c) ↔
      homMk a ≫ homMk b = homMk c := by
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := C)).ordinary
  refine Iff.trans ?_ homMk_uliftEdge_comp_iff
  refine ⟨fun h ↦ ff.map_injective ?_, fun h ↦ ?_⟩
  · rw [Functor.map_comp]
    exact h
  · have := congrArg (mapHomotopyCategory (printedYonedaEmbedding C)).map h
    rw [Functor.map_comp] at this
    exact this

omit [C.Quasicategory] in
private theorem uliftEdge_id (x : C _⦋0⦌) : uliftEdge (Edge.id x) = Edge.id _ := Edge.ext rfl

omit [C.Quasicategory] in
private theorem yonedaEdge_id (x : C _⦋0⦌) : yonedaEdge (Edge.id x) = Edge.id _ := by
  rw [yonedaEdge, uliftEdge_id, Edge.map_id]

private theorem homMk_yonedaEdge_eq_iff {x y : C _⦋0⦌} {a b : C.Edge x y} :
    homMk (yonedaEdge a) = homMk (yonedaEdge b) ↔ homMk a = homMk b := by
  have h := homMk_yonedaEdge_comp_iff (a := Edge.id x) (b := a) (c := b)
  rwa [yonedaEdge_id, HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.id_comp,
    Category.id_comp] at h

private theorem exists_homMk_yonedaEdge {d c : C _⦋0⦌} (φ : HomotopyCategory.mk
    (X := presheaves C) (printedYonedaVertex d) ⟶ HomotopyCategory.mk (printedYonedaVertex c)) :
    ∃ e : C.Edge d c, homMk (yonedaEdge e) = φ := by
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨e, e', he, he'⟩ := exists_edge_yonedaArrow g
  refine ⟨e, ?_⟩
  rw [← he']
  congr 1
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [he]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_yonedaArrow, Equiv.apply_symm_apply]
  rfl

end Classes

/-! ### The sieve of a morphism into a representable presheaf -/

section Sieve

variable [C.Quasicategory] {c : C _⦋0⦌} {z : (presheaves C) _⦋0⦌}
  (w : (presheaves C).Edge z (printedYonedaVertex c))

/-- The sieve of the morphisms `g` such that `j(g)` factors through `w`. -/
private def factorizationSieve : Sieve (HomotopyCategory.mk c) where
  arrows {y} h := ∃ e : C.Edge (HomotopyCategory.objEquiv y) c, homMk e = h ∧
    ∃ k : HomotopyCategory.mk (printedYonedaVertex (HomotopyCategory.objEquiv y)) ⟶
      HomotopyCategory.mk z, k ≫ homMk w = homMk (yonedaEdge e)
  downward_closed := by
    rintro y y' h ⟨e, rfl, k, hk⟩ g
    obtain ⟨a, rfl⟩ : ∃ a : C.Edge (HomotopyCategory.objEquiv y') (HomotopyCategory.objEquiv y),
      homMk a = g := exists_edge_of_homotopyCategory_hom g
    refine ⟨a.comp e, (HomotopyCategory.homMk_comp_homMk (a.compStruct e)).symm,
      homMk (yonedaEdge a) ≫ k, ?_⟩
    rw [Category.assoc, hk]
    exact homMk_yonedaEdge_comp_iff.2 (HomotopyCategory.homMk_comp_homMk (a.compStruct e))

private theorem factorizationSieve_homMk_iff {y : C _⦋0⦌} (e : C.Edge y c) :
    (factorizationSieve w).arrows (homMk e) ↔
      ∃ k, k ≫ homMk w = homMk (yonedaEdge e) := by
  constructor
  · rintro ⟨e', he', k, hk⟩
    exact ⟨k, hk.trans (homMk_yonedaEdge_eq_iff.2 he')⟩
  · rintro ⟨k, hk⟩
    exact ⟨e, rfl, k, hk⟩

private theorem correspondsToSieve_factorizationSieve :
    CorrespondsToSieve (sieveEquivObjectSieve c (factorizationSieve w))
      (SSet.yonedaEquiv.symm w.edge) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [← edge_δ_zero, Equiv.apply_symm_apply, w.tgt_eq]
  have hv : SSet.yonedaEquiv.symm (yonedaEdge (overVertexEdgeStruct c v)).edge =
      yonedaArrow (overVertexEdge c v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_yonedaArrow]
    rfl
  rw [sieveEquivObjectSieve_apply_obj, overHomotopyFunctor_obj_mk]
  refine (factorizationSieve_homMk_iff w (overVertexEdgeStruct c v)).trans ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hk
    exact ⟨SSet.yonedaEquiv.symm t.simplex, t.δ_zero_yonedaEquiv_symm,
      t.δ_one_yonedaEquiv_symm.trans hv⟩
  · rintro ⟨σ, h₀, h₁⟩
    rw [← hv] at h₁
    obtain ⟨hs, ht⟩ := edgeVertex_face σ
    let k : (presheaves C).Edge (printedYonedaVertex _) z :=
      (edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ σ)).ofEq
        (hs.trans (by rw [h₁, ← edge_δ_one, Equiv.apply_symm_apply, Edge.src_eq]))
        (ht.trans (by rw [h₀, ← edge_δ_one, Equiv.apply_symm_apply, Edge.src_eq]))
    refine ⟨homMk k, HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

end Sieve

/-! ### Points of the values of representable presheaves -/

section Points

private abbrev valueAt (d : C _⦋0⦌) : presheaves C ⟶ spaces.{u} :=
  evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}

/-- A space without points is an initial object. -/
private theorem isInitial_spaces_of_isEmpty {w : spaces.{u} _⦋0⦌}
    (hw : IsEmpty ((spaces.vertexEquiv w).obj _⦋0⦌)) : IsInitial spaces.{u} w := by
  rw [← spaces.ofKan_vertexEquiv w]
  refine spaces_initial_of_empty _ (Limits.IsInitial.ofUniqueHom (fun _ ↦
    { app := fun n ↦ TypeCat.ofHom fun a ↦
        (hw.false ((spaces.vertexEquiv w).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim
      naturality := fun _ n _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hw.false
        ((spaces.vertexEquiv w).obj.map (SimplexCategory.const ⦋0⦌ _ 0).op a)).elim }) fun _ _ ↦ ?_)
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ (hw.false
    ((spaces.vertexEquiv w).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)).elim

variable [C.Quasicategory]

/-- Let `w` be a space with maps to the spaces `Map(d, x)` and `Map(d, y)` which agree in
`Map(d, c)`. If `w` is not initial, then a point of `w` gives morphisms `d ⟶ x` and `d ⟶ y` which
agree in `c`. -/
private theorem exists_comp_eq_of_not_isInitial {d x y c : C _⦋0⦌} (g : C.Edge x c)
    (h : C.Edge y c) {w : spaces.{u} _⦋0⦌} (hw : ¬ IsInitial spaces.{u} w)
    (a : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk ((valueAt d).app (op ⦋0⦌) (printedYonedaVertex x)))
    (b : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk ((valueAt d).app (op ⦋0⦌) (printedYonedaVertex y)))
    (hab : a ≫ homMk ((yonedaEdge g).map (valueAt d)) =
      b ≫ homMk ((yonedaEdge h).map (valueAt d))) :
    ∃ (p : C.Edge d x) (r : C.Edge d y), homMk p ≫ homMk g = homMk r ≫ homMk h := by
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex d
  obtain ⟨v⟩ : Nonempty ((spaces.vertexEquiv w).obj _⦋0⦌) :=
    not_isEmpty_iff.1 fun h ↦ hw (isInitial_spaces_of_isEmpty h)
  let π : spacesπ₀.obj (HomotopyCategory.mk w) := π₀.mk v
  let α : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d) ⟶
      HomotopyCategory.mk (printedYonedaVertex x) := Y.homEquiv.symm (spacesπ₀.map a π)
  let β : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d) ⟶
      HomotopyCategory.mk (printedYonedaVertex y) := Y.homEquiv.symm (spacesπ₀.map b π)
  have hα : Y.homEquiv α = spacesπ₀.map a π := Y.homEquiv.apply_symm_apply _
  have hβ : Y.homEquiv β = spacesπ₀.map b π := Y.homEquiv.apply_symm_apply _
  have hαβ : α ≫ homMk (yonedaEdge g) = β ≫ homMk (yonedaEdge h) := by
    apply Y.homEquiv.injective
    rw [Y.homEquiv_comp, Y.homEquiv_comp, hα, hβ]
    have := congrArg (fun k ↦ spacesπ₀.map k π) hab
    simp only [Functor.map_comp] at this
    exact this
  obtain ⟨p, hp⟩ := exists_homMk_yonedaEdge α
  obtain ⟨r, hr⟩ := exists_homMk_yonedaEdge β
  refine ⟨p, r, ?_⟩
  rw [HomotopyCategory.homMk_comp_homMk (p.compStruct g),
    HomotopyCategory.homMk_comp_homMk (r.compStruct h), ← homMk_yonedaEdge_eq_iff,
    ← homMk_yonedaEdge_comp_iff.2 (HomotopyCategory.homMk_comp_homMk (p.compStruct g)),
    ← homMk_yonedaEdge_comp_iff.2 (HomotopyCategory.homMk_comp_homMk (r.compStruct h)), hp, hr,
    hαβ]

end Points

/-- The leg of a cone over a discrete diagram, as a summand. -/
private theorem joinConeLeg_vertex_edge {A : Type u} {X : SSet.{u}}
    (t : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u}) ⟶ X) (a : A) :
    (joinConeLeg t (SSet.yonedaEquiv (discreteNerveVertex A a))).edge =
      SSet.yonedaEquiv (DisjointCoproductPullback.summand t a) := by
  rw [joinConeLeg_edge, DisjointCoproductPullback.summand, joinConeLegMap, Category.assoc,
    ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-! ### The comparison map off the objects covered by the empty sieve -/

section Comparison

variable [C.Quasicategory]

private theorem small_nerve_discrete (A : Type (u + 1)) [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve (Discrete A)) := fun d ↦ by
  change Small.{u} (ComposableArrows (Discrete A) d.unop.len)
  refine small_of_injective (β := Fin (d.unop.len + 1) → A)
    (f := fun (F : ComposableArrows (Discrete A) d.unop.len) i ↦ (F.obj i).as) ?_
  intro F G h
  exact ComposableArrows.ext (fun i ↦ Discrete.ext (congrFun h i)) (by subsingleton)

omit [C.Quasicategory] in
private theorem presheaves_universal (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    HasUniversalColimitsOfShape K (presheaves C) :=
  functorSpaces_hasSmallUniversalColimits _ K

omit [C.Quasicategory] in
private theorem presheaves_exists_colimit {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ presheaves C) : ∃ v, IsInfinityColimit p v := by
  obtain ⟨t, ht, h⟩ := exists_colimitDiagram_functorSpaces p
  subst ht
  exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨t, rfl⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

private theorem spaces_exists_colimit {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ spaces.{u}) : ∃ v, IsInfinityColimit p v := by
  obtain ⟨t, ht, h⟩ := exists_colimitDiagram_spaces p
  subst ht
  exact ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨t, rfl⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

omit [C.Quasicategory] in
private theorem isMonomorphism_map_valueAt {F G : (presheaves C) _⦋0⦌} {f : (presheaves C).Edge F G}
    (hf : IsMonomorphism f) (d : C _⦋0⦌) : IsMonomorphism (f.map (valueAt d)) :=
  (presheaves.isLeftExact_value _ (printedYonedaEvaluationVertex d)).isTruncatedMorphism_map
    (fun _ hJ p ↦ presheaves.finiteLimits_functorSpace _ hJ p) (-1) f hf

/-- **The Yoneda embedding preserves monomorphisms.** Let `C` have pullbacks. If the lift of `g` to
the universe of the presheaves on `C` is a monomorphism, so is its image under the Yoneda
embedding. -/
theorem isMonomorphism_yonedaEdge [((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint ((SSet.uliftFunctor.{u + 1, u}).obj C) 1))
    {x c : C _⦋0⦌} {g : C.Edge x c} (hg : IsMonomorphism (uliftEdge g)) :
    IsMonomorphism (yonedaEdge g) :=
  isMonomorphism_map_of_preserves hC (printedYonedaEmbedding C)
    (fun q hq ↦ isLimitDiagram_printedYoneda_of_lifted q hq) hg

variable {A : Type (u + 1)} [Small.{u} A] {c : C _⦋0⦌} {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) c)
  {t : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ presheaves C}
  (ht : IsColimitDiagram t)
  (φ : (presheaves C).Edge (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ t))
    (printedYonedaVertex c))
  (ℓ : ∀ a, (presheaves C).Edge (printedYonedaVertex (x a))
    (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ t)))
  (hℓ : ∀ a, (ℓ a).edge = (joinConeLeg t (SSet.yonedaEquiv (discreteNerveVertex A a))).edge)
  (hℓφ : ∀ a, homMk (ℓ a) ≫ homMk φ = homMk (yonedaEdge (g a)))
  (hg : ∀ a, IsMonomorphism (yonedaEdge (g a)))

include ht hℓ hℓφ hg in
/-- Let `t` be a coproduct cone of the presheaves `j (x a)`, for monomorphisms `g a : x a ⟶ c`. If
no object `d` over `c` factors through two different `g a`, then the values at `d` of the map from
the coproduct to `j (c)` form a monomorphism of spaces. -/
private theorem isMonomorphism_valueAt_comparison (d : C _⦋0⦌)
    (hd : ∀ a b, a ≠ b → ∀ (p : C.Edge d (x a)) (r : C.Edge d (x b)),
      homMk p ≫ homMk (g a) ≠ homMk r ≫ homMk (g b)) :
    IsMonomorphism (φ.map (valueAt d)) := by
  have hcomp (a : A) : homMk ((ℓ a).map (valueAt d)) ≫ homMk (φ.map (valueAt d)) =
      homMk ((yonedaEdge (g a)).map (valueAt d)) := by
    have := congrArg (mapHomotopyCategory (valueAt d)).map (hℓφ a)
    rw [Functor.map_comp] at this
    exact this
  have : FunctorToTypes.Small.{u} (nerve (Discrete A)) := small_nerve_discrete A
  refine isMonomorphism_of_disjoint_summands (I := A) (X := spaces.{u})
    (fun p ↦ spaces_exists_colimit p) (spaces_hasSmallUniversalColimits_original _)
    ((isColimitDiagram_functorSpaces_iff t).1 ht (printedYonedaEvaluationVertex d))
    (fun a ↦ (ℓ a).map (valueAt d)) (fun a ↦ ?_) ?_ (φ.map (valueAt d)) (fun a k hk ↦ ?_)
    fun a b hab w p r hpr ↦ ?_
  · have hF (y : (presheaves C) _⦋1⦌) : SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ valueAt d) =
        (valueAt d).app _ y := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h : SSet.yonedaEquiv.symm (ℓ a).edge = DisjointCoproductPullback.summand t a := by
      rw [hℓ, joinConeLeg_vertex_edge, Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, DisjointCoproductPullback.summand_comp, ← h]
    exact (hF _).symm
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  · exact (isMonomorphism_iff_of_homMk_eq (hk.trans (hcomp a))).2
      (isMonomorphism_map_valueAt (hg a) d)
  · by_contra hw
    rw [hcomp, hcomp] at hpr
    obtain ⟨p', r', h⟩ := exists_comp_eq_of_not_isInitial (g a) (g b) hw p r hpr
    exact hd a b hab p' r' h

end Comparison

/-! ### Sheaves on a disjoint covering family -/

section Sheaves

private theorem homMk_comp_homMk_congr' {X : SSet.{u}} [X.Quasicategory] {a b t a' b' t' : X _⦋0⦌}
    {e₁ : X.Edge a b} {e₂ : X.Edge b t} {e₃ : X.Edge a t}
    {f₁ : X.Edge a' b'} {f₂ : X.Edge b' t'} {f₃ : X.Edge a' t'}
    (h₁ : e₁.edge = f₁.edge) (h₂ : e₂.edge = f₂.edge) (h₃ : e₃.edge = f₃.edge)
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃) : homMk f₁ ≫ homMk f₂ = homMk f₃ := by
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  exact HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk t.simplex (t.d₂.trans h₁) (t.d₀.trans h₂) (t.d₁.trans h₃))

private theorem isMonomorphism_edgeOfMap {X : SSet.{u}} [X.Quasicategory] {a b : X _⦋0⦌}
    {w : X.Edge a b}
    (hw : IsMonomorphism w) : IsMonomorphism (edgeOfMap (SSet.yonedaEquiv.symm w.edge)) := by
  have (a' b' : X _⦋0⦌) (w' : X.Edge a' b') (h : w'.edge = w.edge) : IsMonomorphism w' := by
    obtain rfl : a = a' := by rw [← w.src_eq, ← h, w'.src_eq]
    obtain rfl : b = b' := by rw [← w.tgt_eq, ← h, w'.tgt_eq]
    exact Edge.ext h ▸ hw
  exact this _ _ (edgeOfMap (SSet.yonedaEquiv.symm w.edge)) (SSet.yonedaEquiv.apply_symm_apply _)

/-- Two out of three for the morphisms seen by a presheaf `F` as equivalences. -/
private theorem isIso_nativePrecomposition_comp {z₀ z₁ z₂ : (presheaves C) _⦋0⦌}
    {v : (presheaves C).Edge z₀ z₁} {w : (presheaves C).Edge z₁ z₂} {f : (presheaves C).Edge z₀ z₂}
    (h : homMk v ≫ homMk w = homMk f) (F : (presheaves C) _⦋0⦌)
    (hv : IsIso (LocalEquivalences.nativePrecomposition F (SSet.yonedaEquiv.symm v.edge)))
    (hw : IsIso (LocalEquivalences.nativePrecomposition F (SSet.yonedaEquiv.symm w.edge))) :
    IsIso (LocalEquivalences.nativePrecomposition F (SSet.yonedaEquiv.symm f.edge)) := by
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  have := ((LocalEquivalences.isStronglySaturated_nativeLocalEquivalences.{u + 1, u}
    (C := presheaves C) (fun K _ p ↦ exists_colimitDiagram_functorSpaces p)
    {g | IsIso (LocalEquivalences.nativePrecomposition F g)}).twoOfThree
      (SSet.yonedaEquiv.symm t.simplex)).1
  rw [t.δ_two_yonedaEquiv_symm, t.δ_zero_yonedaEquiv_symm, t.δ_one_yonedaEquiv_symm] at this
  exact this (fun _ h ↦ h _ hv) (fun _ h ↦ h _ hw) F fun _ h ↦ h

variable [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- The objects of `Cᵒᵖ` which are not covered by the empty sieve. -/
private def nonemptyObjects : ObjectProperty
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op).HomotopyCategory := fun y ↦
  ¬ (emptyCoverSieve J).obj
    (HomotopyCategory.mk (SSet.opObjEquiv (HomotopyCategory.objEquiv y).down))

variable {J}

omit [C.Quasicategory] in
private theorem δ_opObjEquiv (e : C.op _⦋1⦌) (i : Fin 2) :
    C.δ i (SSet.opObjEquiv e) = SSet.opObjEquiv (C.op.δ i.rev e) := by
  rw [SSet.op_δ, Equiv.apply_symm_apply, Fin.rev_rev]

private theorem isPointwiseRightKan_nonemptyObjects
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : LocalEquivalences.IsLocal (coveringSubobjectMaps J) (functionSpaceVertexEquiv _ _ F)) :
    IsPointwiseRightKan (nonemptyObjects J) F := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  refine isPointwiseRightKan_of_isFinal _ F (fun {y y'} e hy' hy ↦ hy' ?_) fun y hy ↦ ?_
  · let e' : C.Edge (SSet.opObjEquiv y'.down) (SSet.opObjEquiv y.down) :=
      Edge.mk (SSet.opObjEquiv e.edge.down)
        ((δ_opObjEquiv e.edge.down 1).trans
          (congrArg (fun a ↦ SSet.opObjEquiv (ULift.down a)) e.tgt_eq))
        ((δ_opObjEquiv e.edge.down 0).trans
          (congrArg (fun a ↦ SSet.opObjEquiv (ULift.down a)) e.src_eq))
    exact (emptyCoverSieve J).closed (homMk e') hy
  · have h := isWeaklyContractible_kanValue_of_isLocal (J := J)
      (c := SSet.opObjEquiv y.down) (fun d hd ↦ by
      obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot d
      exact ⟨w, ⟨hm, d, ⊥, hd, hw⟩, hw⟩) hF (not_not.1 hy)
    rw [← isTruncatedObject_neg_two_iff_isFinal, ← spaces.ofKan_vertexEquiv (F.app _ y)]
    have hy' : presheaves.kanValue ((functionSpaceVertexEquiv _ _) F)
        (SSet.opObjEquiv y.down) =
          spaces.vertexEquiv (F.app (op ⦋0⦌) y) :=
      congrArg (fun G : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u} ↦
        spaces.vertexEquiv (G.app (op ⦋0⦌) y)) ((functionSpaceVertexEquiv _ _).symm_apply_apply F)
    rw [hy'] at h
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact (isTruncatedObject_spaces_iff (-2) _).2 (isHomotopyTruncated_neg_two_iff.2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 h)))

/-- **Sheaves carry disjoint covering families to products.** Let `C` have pullbacks and let `q` be
the cone given by a small family of monomorphisms `g a : x a ⟶ c`. Suppose that every sieve on `c`
containing all `g a` covers, and that the empty sieve covers every object which maps to `x a` and to
`x b` over `c` for some `a ≠ b`. Then every sheaf `F` carries `q` to a limit diagram, that is, `F c`
is the product of the values `F (x a)`. -/
theorem isLimitDiagram_of_disjoint_covering
    [((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint ((SSet.uliftFunctor.{u + 1, u}).obj C) 1))
    {A : Type (u + 1)} [Small.{u} A] {c : C _⦋0⦌} {x : A → C _⦋0⦌} (g : ∀ a, C.Edge (x a) c)
    (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C)
    (hqc : SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ q) = ULift.up c)
    (hqg : ∀ a, (joinConeLeg q (SSet.yonedaEquiv (discreteNerveVertex A a))).edge =
      (uliftEdge (g a)).edge)
    (hcov : ∀ S : Sieve (HomotopyCategory.mk c), (∀ a, S.arrows (homMk (g a))) →
      sieveEquivObjectSieve c S ∈ J.sieves c)
    (hdisj : ∀ a b, a ≠ b → ∀ (d : C _⦋0⦌) (p : C.Edge d (x a)) (r : C.Edge d (x b)),
      homMk p ≫ homMk (g a) = homMk r ≫ homMk (g b) → (⊥ : ObjectSieve d) ∈ J.sieves d)
    (hmono : ∀ a, IsMonomorphism (uliftEdge (g a)))
    {F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}}
    (hF : LocalEquivalences.IsLocal (coveringSubobjectMaps J) (functionSpaceVertexEquiv _ _ F)) :
    IsLimitDiagram (liftedOppositeCone q ≫ F) := by
  have : FunctorToTypes.Small.{u} (nerve (Discrete A)) := small_nerve_discrete A
  obtain ⟨t, φ₀, ht, -, hleg, hcrit⟩ := PresheafConeComparison.exists_colimitComparison q
  rw [hcrit F]
  have hc : SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ q ≫ printedYonedaEmbedding C) =
      printedYonedaVertex c := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hqc]
  let φ : (presheaves C).Edge (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ t))
    (printedYonedaVertex c) := φ₀.ofEq rfl hc
  have hedge (a : A) : (joinConeLeg (q ≫ printedYonedaEmbedding C)
      (SSet.yonedaEquiv (discreteNerveVertex A a))).edge = (yonedaEdge (g a)).edge := by
    rw [joinConeLeg_edge, ← Category.assoc, SSet.yonedaEquiv_comp, ← joinConeLeg_edge, hqg]
    rfl
  have hleg' (a : A) : ∃ ℓ : (presheaves C).Edge (printedYonedaVertex (x a))
      (SSet.yonedaEquiv (simplicialJoinInr _ (Δ[0] : SSet.{u + 1}) ≫ t)),
      ℓ.edge = (joinConeLeg t (SSet.yonedaEquiv (discreteNerveVertex A a))).edge ∧
        homMk ℓ ≫ homMk φ = homMk (yonedaEdge (g a)) := by
    obtain ⟨ℓ, h, hℓ⟩ := hleg (SSet.yonedaEquiv (discreteNerveVertex A a))
    have hx := (joinConeLeg (q ≫ printedYonedaEmbedding C) _).src_eq.symm.trans
      ((congrArg _ (hedge a)).trans (yonedaEdge (g a)).src_eq)
    exact ⟨ℓ.ofEq hx rfl, h, homMk_comp_homMk_congr' (e₁ := ℓ) (e₂ := φ₀) (f₁ := ℓ.ofEq hx rfl)
      (f₂ := φ) rfl rfl (hedge a) hℓ⟩
  choose ℓ hℓ hℓφ using hleg'
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
  obtain ⟨z, v, w, hv, hw, hvw⟩ := exists_effectiveEpimorphism_comp_monomorphism
    (presheaves_universal (C := C) _) (fun p ↦ presheaves_exists_colimit p) φ
  refine isIso_nativePrecomposition_comp (f := φ) hvw _ ?_ ?_
  · have : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
      (quasicategory_ulift_iff _).2 quasicategory_op
    refine isIso_nativePrecomposition_of_isIso_restriction _
      (isPointwiseRightKan_nonemptyObjects hF) _ ?_
    refine (isEquivalenceEdge_iff_pointwise _).2 fun y ↦ ?_
    let d : C _⦋0⦌ := SSet.opObjEquiv y.1.down
    have hd : (⊥ : ObjectSieve d) ∉ J.sieves d :=
      (mem_fullSubcategory_obj_zero (nonemptyObjects J) y.1).1 y.2
    have h : IsIso (homMk (v.map (valueAt d))) := by
      refine (hv.map_evalAtVertex _).isIso_of_isMonomorphism
        (fun p ↦ spaces_exists_colimit p) ?_
      refine (isMonomorphism_comp_iff (isMonomorphism_map_valueAt hw d) ?_).1
        (isMonomorphism_valueAt_comparison g ht φ ℓ hℓ hℓφ
          (fun a ↦ isMonomorphism_yonedaEdge hC (hmono a)) d
          fun a b hab p r h ↦ hd (hdisj a b hab d p r h))
      have := congrArg (mapHomotopyCategory (valueAt d)).map hvw
      rw [Functor.map_comp] at this
      exact this
    refine isIso_homMk_of_edge_eq _ _ ?_ h
    have hF : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v.edge ≫ valueAt d) =
        (valueAt d).app _ v.edge := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine hF.symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [comp_evalAtVertex, uncurry_pre_app, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rfl
  · refine (LocalEquivalences.isLocal_iff_nativePrecomposition _ _).1 hF _
      ⟨isMonomorphism_edgeOfMap hw, c, _,
      hcov (factorizationSieve w) fun a ↦ (factorizationSieve_homMk_iff w _).2
        ⟨homMk (ℓ a) ≫ homMk v, by rw [Category.assoc, hvw, hℓφ]⟩,
      correspondsToSieve_factorizationSieve w⟩

end Sheaves

end SiteSheaves

end

end HigherToposTheory
