module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.DiscreteObjectLimits
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import LeanFormalizations.Quasicategories.NerveJoin
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.Limits.ConeCategory

/-!
# Finite-product preservation of Eilenberg-MacLane objects and cohomology groups

This module formalizes the mathematical content of
[HTT Remarks 7.2.2.13, 7.2.2.15, and 7.2.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747)
(April 9, 2017, printed pp. 729–730) inside the dedicated namespace
`HigherToposTheory.CohomologyProductFunctoriality`, independently of Proposition 7.2.2.12 and
Definition 7.2.2.14.

## Main definitions and results

1. **Ordinary nerve cones, homotopy-category products, and `π₀` of mapping spaces**:
   - `nerveConeIso`: `nerve (Cone F) ≅ simplicialOvercategory (nerveMap F)`.
   - `nerveConeDiagram`: the left-cone simplicial diagram `Δ⁰ ⋆ N(I) ⟶ N(𝒜)` of an ordinary cone
     `c : Cone F`, with `isLimitDiagram_nerveConeDiagram_iff : IsLimitDiagram (nerveConeDiagram c) ↔
     Nonempty (IsLimit c)`.
   - `homotopyCategoryFunctor f : 𝒜 ⥤ C.HomotopyCategory` and
     `preservesFiniteProducts_homotopyCategoryFunctor`: a simplicial map `f : N(𝒜) ⟶ C` that
     preserves finite product diagrams induces a finite-product-preserving functor into `hC`.
   - `rightMappingComponentsEquiv`: the canonical bijection
     `π₀ (rightMappingSpace t x) ≃ (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x)` and its
     naturality under postcomposition (`rightMappingComponentsEquiv_postcompose`).

2. **HTT Remark 7.2.2.13 (finite-product preservation of `K(-, n)`)**:
   - `isProductDiagram_eilenbergMacLaneObjects_ι_iff`: the inclusion
     `EM_n(𝒳) ↪ Fun(Δ¹, 𝒳)` preserves and reflects all finite product diagrams.
   - `isProductDiagram_eilenbergMacLaneObjectsTarget`: target evaluation `EM_n(𝒳) ⟶ 𝒳` preserves
     all finite product diagrams.
   - `isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane`: every categorical equivalence
     `K : C ⟶ EM_n(𝒳)` (and every homotopy inverse to a categorical equivalence `π : EM_n(𝒳) ⟶ C`)
     preserves finite products, both into `EM_n(𝒳)` and after target evaluation `EM_n(𝒳) ⟶ 𝒳`.
   - `preservesFiniteProducts_eilenbergMacLaneTargetFunctor`: for any categorical equivalence
     `K : N(𝒜) ⟶ EM_n(𝒳)`, the induced homotopy-category functor `𝒜 ⥤ h𝒳` preserves finite products.
   - Unpointed discrete-object companion (note: the printed `n = 0` case of Remark 7.2.2.13
     concerns the pointed functor `K(-, 0) : Disc(𝒳)_* → EM_0(𝒳)` from Proposition 7.2.2.12(1),
     which is not yet mounted): `hasFiniteProducts_discreteObjectsCategory`,
     `isLimitDiagram_truncatedObjects_zero_ι_iff`, and `preservesFiniteProducts_discreteObjectsInclusion`
     (for the unpointed inclusion `Disc(𝒳) ⥤ h𝒳`).

3. **HTT Remark 7.2.2.15 (degree-0 set/pointed-set and degree-1 nonabelian cohomology)**:
   - Unconditional degree-0 cohomology `cohomologyZeroFunctor` (for sheaves of sets in `Disc(𝒳)`,
     proved to preserve finite products via `preservesFiniteProducts_cohomologyZeroFunctor`) and
     `cohomologyZeroPointedFunctor` (for pointed objects `Under (⊤_ (Disc 𝒳))`).
   - Degree-1 nonabelian cohomology `cohomologyOneNonabelianFunctor` (for any categorical
     equivalence `K₁ : N(Grp (Disc 𝒳)) ⟶ EM_1(𝒳)` — recovering the printed `H¹(𝒳; -)` when `K₁`
     is homotopy inverse to `π₁` from Proposition 7.2.2.12(2) and `t` is final), returning a
     pointed set whose basepoint from `1 ⟶ G` agrees with the basepoint of `K₁(G)`.

4. **HTT Remark 7.2.2.16 (functoriality, finite products, and induced commutative group structure)**:
   - `cohomologySetFunctor K t`: for any vertex `t : 𝒳 _⦋0⦌` (final for `H^n(𝒳; -)`) and
     `K : N(𝒜) ⟶ EM_n(𝒳)`, the functor `𝒜 ⥤ Type (u + 1)` given on objects by
     `π₀ (rightMappingSpace t (KObj K A))`, proved naturally isomorphic to
     `homotopyCategoryFunctor (KObj K) ⋙ coyoneda.obj (op (HomotopyCategory.mk t))` and
     preserving all finite products (`preservesFiniteProducts_cohomologySetFunctor`) whenever `K`
     is a categorical equivalence.
   - `commGroupOfPreservesFiniteProducts`, `commGrpFunctorOfPreservesFiniteProducts`, and
     `commGrpFunctorOfCommGrpFunctor`: any finite-product-preserving functor `F : CommGrp 𝒟 ⥤ Type v`
     endows `F.obj A` with a canonical `CommGroup` structure induced directly by the multiplication
     map `A × A ⟶ A`, natural in `A` (`CommGrp 𝒟 ⥤ CommGrpCat.{v}`).
   - `cohomologyCommGroup`, `cohomologyAddCommGroup`, and `cohomologyCommGrpFunctor`: for any
     `∞`-topos `𝒳`, any degree `n : ℕ`, any vertex `t : 𝒳 _⦋0⦌`, and any categorical equivalence
     `K : N(CommGrp (Disc 𝒳)) ⟶ EM_n(𝒳)`, `π₀ (rightMappingSpace t (K(A)))` carries a canonical
     `CommGroup` (and `AddCommGroup`) structure natural in `A`, whose multiplication is induced by
     `μ : A × A ⟶ A`. Note that Proposition 7.2.2.12 supplies such a `K` on `CommGrp (Disc 𝒳)`
     specifically for `n ≥ 2` (and the result agrees with the printed `H^n(𝒳; A)` only when `K` is
     homotopy inverse to `π_n` and `t` is final; composing `K` with an autoequivalence of
     `CommGrp (Disc 𝒳)` changes the functor). For `n = 1`, use `cohomologyOneAbelianFunctor`.
   - Unconditional `n = 0` upgrades: `cohomologyZeroGrpFunctor` and `cohomologyZeroCommGrpFunctor`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed MonObj
  Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint
  exists_edge_of_homotopyCategory_hom rightMappingSpaceToCylinderFiber
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  cylinderMappingFiberComponentsEquiv cylinderMappingFiberComponentsEquiv_mk
  cylinderMappingFiberHomEquiv_naturality rightMappingSpaceToCylinderFiber_computation
  cylinderToSuffixPointJoin cylinderToSuffixPointJoin_zero_comp_std
  rightMappingSpacePostcompose rightMappingSpacePostcompose_triangle
  rightMappingSpaceVertexEquiv toKanHomotopyCategory
  nerveJoinIso nerveJoinIso_inl nerveJoinIso_inr nerveJoinIso_naturality
  simplicialJoinStdIso)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

universe u v

namespace HigherToposTheory.CohomologyProductFunctoriality

noncomputable section

/-- Helper: transporting `PreservesFiniteProducts` across a natural isomorphism. -/
private theorem preservesFiniteProducts_of_iso {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {F G : 𝒞 ⥤ 𝒟} [PreservesFiniteProducts F] (e : F ≅ G) :
    PreservesFiniteProducts G :=
  ⟨fun _ ↦ preservesLimitsOfShape_of_natIso e⟩

/-! ### Section 1: Nerve cones, homotopy-category products, and `π₀` of mapping spaces -/

section NerveAndHomotopyCategory

variable {I 𝒜 : Type u} [SmallCategory I] [SmallCategory 𝒜]

/-- A vertex of `nerve 𝒜` corresponding to an object `a : 𝒜`. -/
abbrev nerveVertex (a : 𝒜) : (nerve 𝒜) _⦋0⦌ :=
  ComposableArrows.mk₀ a

/-- An edge in `nerve 𝒜` corresponding to a morphism `f : a ⟶ b` in `𝒜`. -/
@[expose] def nerveEdge {a b : 𝒜} (f : a ⟶ b) :
    (nerve 𝒜).Edge (nerveVertex a) (nerveVertex b) :=
  Edge.mk (ComposableArrows.mk₁ f)
    (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl)

/-- The canonical functor from a small category `𝒜` to the homotopy category of its nerve. -/
@[expose] def toNerveHomotopyCategory (𝒜 : Type u) [SmallCategory 𝒜] :
    𝒜 ⥤ (nerve 𝒜).HomotopyCategory where
  obj a := HomotopyCategory.mk (nerveVertex a)
  map f := homMk (nerveEdge f)
  map_id a :=
    (congrArg homMk (Edge.ext (e := nerveEdge (𝟙 a)) (e' := Edge.id (nerveVertex a))
      (nerve.σ₀_mk₀_eq a).symm)).trans (homMk_id (nerveVertex a))
  map_comp {a b c} f g := by
    have hcomp : Edge.CompStruct (nerveEdge f) (nerveEdge g) (nerveEdge (f ≫ g)) :=
      Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
        (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g)
    exact (homMk_comp_homMk hcomp).symm

private theorem composableArrows_map_congr {𝒜 : Type u} [SmallCategory 𝒜] {n : ℕ}
    {f g : ComposableArrows 𝒜 n} (h : f = g) {i j : Fin (n + 1)} (hij : i ⟶ j) :
    f.map hij =
      eqToHom (congrArg (fun k : ComposableArrows 𝒜 n ↦ k.obj i) h) ≫
        g.map hij ≫
        eqToHom (congrArg (fun k : ComposableArrows 𝒜 n ↦ k.obj j) h).symm := by
  subst h
  simp

private def fromNerveHomotopyCategoryMap {𝒜 : Type u} [SmallCategory 𝒜]
    {x y : ((SSet.truncation 2).obj (nerve 𝒜)).obj (op ⟨⦋0⦌, by decide⟩)}
    (e : SSet.Truncated.Edge x y) : x.obj 0 ⟶ y.obj 0 :=
  eqToHom (congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.src_eq.symm) ≫
    e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
    eqToHom (congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.tgt_eq)

set_option backward.isDefEq.respectTransparency false in
private theorem fromNerveHomotopyCategory_map_id {𝒜 : Type u} [SmallCategory 𝒜]
    (x : ((SSet.truncation 2).obj (nerve 𝒜)).obj (op ⟨⦋0⦌, by decide⟩)) :
    fromNerveHomotopyCategoryMap (SSet.Truncated.Edge.id x) = 𝟙 (x.obj 0) := by
  have hx : nerveVertex (x.obj 0) = x := ComposableArrows.ext₀ rfl
  have hσ : (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj (nerve 𝒜)) x).edge =
      ComposableArrows.mk₁ (𝟙 (x.obj 0)) := by
    change (nerve 𝒜).σ 0 x = _
    rw [← hx]
    exact nerve.σ₀_mk₀_eq (x.obj 0)
  have h0 := composableArrows_map_congr hσ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  change eqToHom _ ≫
    ((SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj (nerve 𝒜)) x).edge).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom _ = 𝟙 (x.obj 0)
  rw [h0]
  simp only [ComposableArrows.mk₁_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fromNerveHomotopyCategory_map_comp {𝒜 : Type u} [SmallCategory 𝒜]
    {x y z : ((SSet.truncation 2).obj (nerve 𝒜)).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : SSet.Truncated.Edge x y} {e₁₂ : SSet.Truncated.Edge y z}
    {e₀₂ : SSet.Truncated.Edge x z} (t : e₀₁.CompStruct e₁₂ e₀₂) :
    fromNerveHomotopyCategoryMap e₀₁ ≫ fromNerveHomotopyCategoryMap e₁₂ =
      fromNerveHomotopyCategoryMap e₀₂ := by
  have hd2 := composableArrows_map_congr t.d₂ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hd0 := composableArrows_map_congr t.d₀ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hd1 := composableArrows_map_congr t.d₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hcomp := t.simplex.map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  rw [show (homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫
    homOfLE (by decide : (1 : Fin 3) ≤ 2)) = homOfLE (by decide : (0 : Fin 3) ≤ 2) from rfl]
    at hcomp
  change t.simplex.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = _ at hd2
  change t.simplex.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = _ at hd0
  change t.simplex.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = _ at hd1
  rw [hd2, hd0, hd1] at hcomp
  have h1 := congrArg (fun k ↦
    eqToHom (congrArg (fun w : ComposableArrows 𝒜 0 ↦ w.obj 0) e₀₁.src_eq.symm) ≫
    eqToHom (congrArg (fun f : ComposableArrows 𝒜 1 ↦ f.obj 0) t.d₂).symm ≫ k ≫
    eqToHom (congrArg (fun f : ComposableArrows 𝒜 1 ↦ f.obj 1) t.d₁) ≫
    eqToHom (congrArg (fun w : ComposableArrows 𝒜 0 ↦ w.obj 0) e₀₂.tgt_eq)) hcomp
  simpa only [fromNerveHomotopyCategoryMap, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id] using h1.symm

/-- The inverse functor `(nerve 𝒜).HomotopyCategory ⥤ 𝒜`, sending a vertex to its object and an
edge (1-simplex `ComposableArrows 𝒜 1`) to its morphism in `𝒜`. -/
def fromNerveHomotopyCategory (𝒜 : Type u) [SmallCategory 𝒜] :
    (nerve 𝒜).HomotopyCategory ⥤ 𝒜 :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (nerve 𝒜))
    (fun x ↦ x.obj 0)
    fromNerveHomotopyCategoryMap
    fromNerveHomotopyCategory_map_id
    fromNerveHomotopyCategory_map_comp

private theorem fromNerveHomotopyCategory_map_homMk {𝒜 : Type u} [SmallCategory 𝒜]
    {x y : nerve 𝒜 _⦋0⦌} (e : Edge x y) :
    (fromNerveHomotopyCategory 𝒜).map (homMk e) =
      eqToHom (congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.src_eq.symm) ≫
        e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
        eqToHom (congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.tgt_eq) :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj (nerve 𝒜))
    (fun x ↦ x.obj 0) fromNerveHomotopyCategoryMap
    fromNerveHomotopyCategory_map_id fromNerveHomotopyCategory_map_comp e.toTruncated

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence `𝒜 ≌ (nerve 𝒜).HomotopyCategory` for any small category `𝒜`. -/
def toNerveHomotopyCategoryEquiv (𝒜 : Type u) [SmallCategory 𝒜] :
    𝒜 ≌ (nerve 𝒜).HomotopyCategory :=
  CategoryTheory.Equivalence.mk
    (toNerveHomotopyCategory 𝒜)
    (fromNerveHomotopyCategory 𝒜)
    (NatIso.ofComponents (fun a ↦ Iso.refl a) (fun {a b} f ↦ by
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
        Iso.refl_hom]
      rw [Category.comp_id, Category.id_comp]
      change f = (fromNerveHomotopyCategory 𝒜).map (homMk (nerveEdge f))
      rw [fromNerveHomotopyCategory_map_homMk]
      simp only [nerveEdge, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl))
    (NatIso.ofComponents
      (fun X ↦ eqToIso (by
        have hX : nerveVertex ((HomotopyCategory.objEquiv X).obj 0) =
            HomotopyCategory.objEquiv X := ComposableArrows.ext₀ rfl
        exact (congrArg HomotopyCategory.mk hX).trans (HomotopyCategory.objEquiv.symm_apply_apply X)))
      (fun {X Y} φ ↦ by
        obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
        obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
        change homMk (nerveEdge ((fromNerveHomotopyCategory 𝒜).map (homMk e))) ≫ _ = _
        rw [fromNerveHomotopyCategory_map_homMk]
        have hx : nerveVertex (x.obj 0) = x := ComposableArrows.ext₀ rfl
        have hy : nerveVertex (y.obj 0) = y := ComposableArrows.ext₀ rfl
        have hedge : e.edge = ComposableArrows.mk₁
            (eqToHom (congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.src_eq.symm) ≫
              e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
              eqToHom (congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.tgt_eq)) := by
          refine ComposableArrows.ext₁ ?_ ?_ ?_
          · exact congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.src_eq
          · exact congrArg (fun z : ComposableArrows 𝒜 0 ↦ z.obj 0) e.tgt_eq
          · change e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
              eqToHom _ ≫ (eqToHom _ ≫ e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
                eqToHom _) ≫ eqToHom _
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id]
        revert e
        rw [← hx, ← hy]
        intro e hedge
        dsimp only [Functor.id_map]
        change homMk (nerveEdge _) ≫ (eqToIso rfl).hom = (eqToIso rfl).hom ≫ homMk e
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
        exact congrArg homMk (Edge.ext (e := nerveEdge _) (e' := e) hedge.symm)))

theorem isEquivalence_toNerveHomotopyCategory (𝒜 : Type u) [SmallCategory 𝒜] :
    (toNerveHomotopyCategory 𝒜).IsEquivalence :=
  (toNerveHomotopyCategoryEquiv 𝒜).isEquivalence_functor

/-- The functor `𝒜 ⥤ C.HomotopyCategory` induced by a simplicial map `f : nerve 𝒜 ⟶ C`. -/
@[expose] def homotopyCategoryFunctor {C : SSet.{u}} [C.Quasicategory] (f : nerve 𝒜 ⟶ C) :
    𝒜 ⥤ C.HomotopyCategory :=
  toNerveHomotopyCategory 𝒜 ⋙ mapHomotopyCategory f

theorem homotopyCategoryFunctor_obj {C : SSet.{u}} [C.Quasicategory] (f : nerve 𝒜 ⟶ C) (a : 𝒜) :
    (homotopyCategoryFunctor f).obj a =
      HomotopyCategory.mk (f.app (op ⦋0⦌) (nerveVertex a)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem homotopyCategoryFunctor_map {C : SSet.{u}} [C.Quasicategory] (f : nerve 𝒜 ⟶ C)
    {a b : 𝒜} (g : a ⟶ b) :
    (homotopyCategoryFunctor f).map g =
      eqToHom (homotopyCategoryFunctor_obj f a) ≫
        homMk ((nerveEdge g).map f) ≫
        eqToHom (homotopyCategoryFunctor_obj f b).symm := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (mapHomotopyCategory f).map (homMk (nerveEdge g)) = _
  exact mapHomotopyCategory_map_homMk f (nerveEdge g)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `homotopyCategoryFunctor` under composition of simplicial maps. -/
def homotopyCategoryFunctorCompIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : nerve 𝒜 ⟶ C) (g : C ⟶ D) :
    homotopyCategoryFunctor (f ≫ g) ≅ homotopyCategoryFunctor f ⋙ mapHomotopyCategory g :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {a b} h ↦ by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (mapHomotopyCategory (f ≫ g)).map (homMk (nerveEdge h)) =
      (mapHomotopyCategory g).map ((mapHomotopyCategory f).map (homMk (nerveEdge h)))
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    rfl)

/-- Every map `d : nerve (Discrete A) ⟶ C` is the `discreteDiagram` of its vertex values. -/
theorem eq_discreteDiagram {A : Type u} {C : SSet.{u}} (d : nerve (Discrete A) ⟶ C) :
    d = discreteDiagram (fun a : A ↦ d.app (op ⦋0⦌) (discreteVertex a)) := by
  rw [discreteDiagram, ← Iso.inv_comp_eq]
  apply Sigma.hom_ext
  intro a
  rw [Sigma.ι_comp_desc]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
    SSet.yonedaEquiv_comp]
  rfl

/-- `nerveMap (Discrete.functor X)` agrees with `discreteDiagram (fun a ↦ nerveVertex (X a))`. -/
theorem nerveMap_discreteFunctor_eq {A : Type u} (X : A → 𝒜) :
    nerveMap (Discrete.functor X) =
      discreteDiagram (fun a : A ↦ nerveVertex (X a)) := by
  refine (eq_discreteDiagram (nerveMap (Discrete.functor X))).trans ?_
  congr 1

/-! #### Ordinary cones as simplicial overcategories (dual of `OrdinaryNerveCocones`) -/

/-- The categorical join functor evaluating every ordinary cone on its apex and legs. -/
@[expose] def coneJoinEvaluation (F : I ⥤ 𝒜) : Cone F ⋆ I ⥤ 𝒜 :=
  Join.mkFunctor (Cone.forget F) F
    { app := fun (c, i) ↦ c.π.app i
      naturality := by
        rintro ⟨c, i⟩ ⟨d, j⟩ ⟨g, f⟩
        change g.hom ≫ d.π.app j = c.π.app i ≫ F.map f
        have h := c.w f
        change c.π.app i ≫ F.map f = c.π.app j at h
        exact (g.w j).trans h.symm }

/-- A diagram of ordinary cones gives a functor on the categorical join `B ⋆ I`, with right
restriction `F`. -/
@[expose] def coneJoinExtension {B : Type u} [SmallCategory B] {F : I ⥤ 𝒜} (H : B ⥤ Cone F) :
    B ⋆ I ⥤ 𝒜 :=
  Join.mapPair H (𝟭 I) ⋙ coneJoinEvaluation F

private def coneFamilyOfJoin {B : Type u} [SmallCategory B] (G : B ⋆ I ⥤ 𝒜) :
    B ⥤ Cone (Join.inclRight B I ⋙ G) where
  obj b :=
    { pt := G.obj (Join.left b)
      π :=
        { app := fun i ↦ G.map (Join.edge b i)
          naturality := by
            intro i j f
            change 𝟙 _ ≫ G.map (Join.edge b j) =
              G.map (Join.edge b i) ≫ G.map ((Join.inclRight B I).map f)
            rw [Category.id_comp]
            exact G.map_comp (Join.edge b i) ((Join.inclRight B I).map f) } }
  map {a b} f :=
    { hom := G.map ((Join.inclLeft B I).map f)
      w := by
        intro i
        change G.map ((Join.inclLeft B I).map f) ≫ G.map (Join.edge b i) = G.map (Join.edge a i)
        exact (G.map_comp ((Join.inclLeft B I).map f) (Join.edge b i)).symm }
  map_id b := by
    apply ConeMorphism.ext
    exact (Join.inclLeft B I ⋙ G).map_id b
  map_comp f g := by
    apply ConeMorphism.ext
    exact (Join.inclLeft B I ⋙ G).map_comp f g

private theorem coneJoinExtension_family {B : Type u} [SmallCategory B] (G : B ⋆ I ⥤ 𝒜) :
    coneJoinExtension (coneFamilyOfJoin G) = G := by
  refine CategoryTheory.Functor.ext (fun i ↦ by cases i <;> rfl) ?_
  intro i j f
  cases f using Join.homInduction with
  | left x y f =>
    change _ = 𝟙 _ ≫ G.map ((Join.inclLeft B I).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]; rfl
  | right x y f =>
    change _ = 𝟙 _ ≫ G.map ((Join.inclRight B I).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]; rfl
  | edge x y =>
    change _ = 𝟙 _ ≫ G.map (Join.edge x y) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]; rfl

private theorem cone_eq_of_components {F : I ⥤ 𝒜} {c d : Cone F} (h : c.pt = d.pt)
    (w : ∀ i, eqToHom h.symm ≫ c.π.app i = d.π.app i) : c = d := by
  obtain ⟨x, f⟩ := c
  obtain ⟨y, g⟩ := d
  change x = y at h
  subst y
  congr 1
  apply NatTrans.ext
  funext i
  simpa only [eqToHom_refl, Category.id_comp] using w i

private theorem cone_hom_eqToHom {F : I ⥤ 𝒜} {c d : Cone F} (h : c = d) :
    (eqToHom h).hom = eqToHom (congrArg Cone.pt h) := by
  subst d; rfl

private theorem coneFamilyOfJoin_extension {B : Type u} [SmallCategory B] {F : I ⥤ 𝒜}
    (H : B ⥤ Cone F) : coneFamilyOfJoin (coneJoinExtension H) = H := by
  have hObj (b : B) : (coneFamilyOfJoin (coneJoinExtension H)).obj b = H.obj b := by
    refine cone_eq_of_components rfl fun i ↦ ?_
    change 𝟙 _ ≫ (H.obj b).π.app i = _
    exact Category.id_comp _
  refine CategoryTheory.Functor.ext hObj ?_
  intro a b f
  apply ConeMorphism.ext
  rw [Cone.category_comp_hom, Cone.category_comp_hom, cone_hom_eqToHom, cone_hom_eqToHom]
  change (H.map f).hom = 𝟙 _ ≫ (H.map f).hom ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]

private def coneJoinExtensionEquiv (F : I ⥤ 𝒜) (B : Type u) [SmallCategory B] :
    (B ⥤ Cone F) ≃ { G : B ⋆ I ⥤ 𝒜 // Join.inclRight B I ⋙ G = F } :=
  Equiv.ofBijective (fun H ↦ ⟨coneJoinExtension H, rfl⟩)
    ⟨fun H K h ↦ by
      have hh := congrArg Subtype.val h
      rw [← coneFamilyOfJoin_extension H, ← coneFamilyOfJoin_extension K]
      have h' := congrArg (fun (G : B ⋆ I ⥤ 𝒜) ↦
        (⟨Join.inclRight B I ⋙ G, coneFamilyOfJoin G⟩ : Σ F' : I ⥤ 𝒜, B ⥤ Cone F')) hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2,
     fun ⟨G, hG⟩ ↦ by
      subst F
      exact ⟨coneFamilyOfJoin G, Subtype.ext (coneJoinExtension_family G)⟩⟩

private def ordinaryNerveMapEquiv (A B : Type u) [SmallCategory A] [SmallCategory B] :
    (A ⥤ B) ≃ (nerve A ⟶ nerve B) :=
  Equiv.ofBijective (fun F ↦ nerveMap F)
    ⟨fun F G h ↦ by
      have h' := nerveFunctor.fullyfaithful.map_injective (X := Cat.of A) (Y := Cat.of B)
        (f := F.toCatHom) (g := G.toCatHom) h
      exact congrArg (·.toFunctor) h',
     fun f ↦ ⟨(nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of B) f).toFunctor,
      nerveFunctor.map_preimage (X := Cat.of A) (Y := Cat.of B) f⟩⟩

private theorem bookNerveJoinIso_inr (A B : Type u) [SmallCategory A] [SmallCategory B] :
    simplicialJoinInr (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclRight A B) :=
  nerveJoinIso_inr A B

private theorem bookNerveJoinIso_inl (A B : Type u) [SmallCategory A] [SmallCategory B] :
    simplicialJoinInl (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclLeft A B) :=
  nerveJoinIso_inl A B

private def ordinaryNerveJoinRestrictedEquiv (F : I ⥤ 𝒜) (B : Type u) [SmallCategory B] :
    { G : B ⋆ I ⥤ 𝒜 // Join.inclRight B I ⋙ G = F } ≃
      { g : simplicialJoin (nerve B) (nerve I) ⟶ nerve 𝒜 //
        simplicialJoinInr (nerve B) (nerve I) ≫ g = nerveMap F } where
  toFun G := ⟨(nerveJoinIso B I).inv ≫ nerveMap G.val, by
    rw [← Category.assoc, bookNerveJoinIso_inr]
    exact congrArg nerveMap G.property⟩
  invFun g := ⟨(ordinaryNerveMapEquiv (B ⋆ I) 𝒜).symm ((nerveJoinIso B I).hom ≫ g.val), by
    apply (ordinaryNerveMapEquiv I 𝒜).injective
    change nerveMap (Join.inclRight B I ⋙ _) = nerveMap F
    rw [show nerveMap (Join.inclRight B I ⋙ _) =
      nerveMap (Join.inclRight B I) ≫ nerveMap _ from rfl]
    rw [show nerveMap ((ordinaryNerveMapEquiv (B ⋆ I) 𝒜).symm ((nerveJoinIso B I).hom ≫ g.val)) =
      (nerveJoinIso B I).hom ≫ g.val from (ordinaryNerveMapEquiv _ _).apply_symm_apply _]
    rw [← bookNerveJoinIso_inr B I, Category.assoc, Iso.inv_hom_id_assoc]
    exact g.property⟩
  left_inv G := by
    apply Subtype.ext
    change (ordinaryNerveMapEquiv (B ⋆ I) 𝒜).symm
      ((nerveJoinIso B I).hom ≫ (nerveJoinIso B I).inv ≫ nerveMap G.val) = G.val
    rw [Iso.hom_inv_id_assoc]
    exact (ordinaryNerveMapEquiv (B ⋆ I) 𝒜).symm_apply_apply G.val
  right_inv g := by
    apply Subtype.ext
    change (nerveJoinIso B I).inv ≫
      nerveMap ((ordinaryNerveMapEquiv (B ⋆ I) 𝒜).symm ((nerveJoinIso B I).hom ≫ g.val)) = g.val
    rw [show nerveMap ((ordinaryNerveMapEquiv (B ⋆ I) 𝒜).symm ((nerveJoinIso B I).hom ≫ g.val)) =
      (nerveJoinIso B I).hom ≫ g.val from (ordinaryNerveMapEquiv _ _).apply_symm_apply _,
      Iso.inv_hom_id_assoc]

private def nerveConeJoin (F : I ⥤ 𝒜) :
    simplicialJoin (nerve (Cone F)) (nerve I) ⟶ nerve 𝒜 :=
  (nerveJoinIso (Cone F) I).inv ≫ nerveMap (coneJoinEvaluation F)

set_option backward.isDefEq.respectTransparency false in
private theorem inr_nerveConeJoin (F : I ⥤ 𝒜) :
    simplicialJoinInr (nerve (Cone F)) (nerve I) ≫ nerveConeJoin F = nerveMap F := by
  rw [nerveConeJoin, ← Category.assoc, bookNerveJoinIso_inr]
  rfl

/-- The canonical comparison `nerve (Cone F) ⟶ simplicialOvercategory (nerveMap F)`. -/
def nerveConeComparison (F : I ⥤ 𝒜) :
    nerve (Cone F) ⟶ simplicialOvercategory (nerveMap F) :=
  (simplicialOvercategoryHomEquiv (nerveMap F) (nerve (Cone F))).symm
    ⟨nerveConeJoin F, inr_nerveConeJoin F⟩

private def nerveConeProbeEquiv (F : I ⥤ 𝒜) (B : Type u) [SmallCategory B] :
    (nerve B ⟶ nerve (Cone F)) ≃ (nerve B ⟶ simplicialOvercategory (nerveMap F)) :=
  (ordinaryNerveMapEquiv B (Cone F)).symm.trans
    ((coneJoinExtensionEquiv F B).trans ((ordinaryNerveJoinRestrictedEquiv F B).trans
      (simplicialOvercategoryHomEquiv (nerveMap F) (nerve B)).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveConeProbeEquiv_apply (F : I ⥤ 𝒜) {B : Type u} [SmallCategory B]
    (H : B ⥤ Cone F) :
    nerveConeProbeEquiv F B (nerveMap H) = nerveMap H ≫ nerveConeComparison F := by
  apply (simplicialOvercategoryHomEquiv (nerveMap F) (nerve B)).injective
  apply Subtype.ext
  change (simplicialOvercategoryHomEquiv _ _
    ((simplicialOvercategoryHomEquiv _ _).symm
      ((ordinaryNerveJoinRestrictedEquiv F B)
        ((coneJoinExtensionEquiv F B) ((ordinaryNerveMapEquiv B (Cone F)).symm
          ((ordinaryNerveMapEquiv B (Cone F)) H)))))).val = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    simplicialOvercategoryHomEquiv_naturality, nerveConeComparison, Equiv.apply_symm_apply]
  change (nerveJoinIso B I).inv ≫ nerveMap (coneJoinExtension H) =
    simplicialJoinBifunctor.map (nerveMap H ×ₘ 𝟙 (nerve I)) ≫ nerveConeJoin F
  have h := nerveJoinIso_naturality H (𝟭 I)
  have h' : (nerveJoinIso B I).inv ≫ nerveMap (Join.mapPair H (𝟭 I)) =
      simplicialJoinBifunctor.map (nerveMap H ×ₘ 𝟙 (nerve I)) ≫ (nerveJoinIso (Cone F) I).inv := by
    apply (cancel_epi (nerveJoinIso B I).hom).mp
    rw [Iso.hom_inv_id_assoc]
    change nerveMap (Join.mapPair H (𝟭 I)) =
      ((nerveJoinIso B I).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (nerveMap H ×ₘ nerveMap (𝟭 I))) ≫ (nerveJoinIso (Cone F) I).inv
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change ((nerveJoinIso B I).inv ≫ nerveMap (Join.mapPair H (𝟭 I))) ≫
    nerveMap (coneJoinEvaluation F) = _
  rw [h', Category.assoc]
  rfl

private theorem nerveConeComparison_isIso (F : I ⥤ 𝒜) : IsIso (nerveConeComparison F) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let e := SSet.stdSimplex.isoNerve.{u} n
  have h : Function.Bijective (fun f : nerve (ULift.{u} (Fin (n + 1))) ⟶ nerve (Cone F) ↦
      f ≫ nerveConeComparison F) := by
    have he (f : nerve (ULift.{u} (Fin (n + 1))) ⟶ nerve (Cone F)) :
        nerveConeProbeEquiv F (ULift.{u} (Fin (n + 1))) f = f ≫ nerveConeComparison F := by
      obtain ⟨H, rfl⟩ := (ordinaryNerveMapEquiv _ (Cone F)).surjective f
      exact nerveConeProbeEquiv_apply F H
    simp only [← he]
    exact (nerveConeProbeEquiv F _).bijective
  have h' : Function.Bijective (fun f : (Δ[n] : SSet.{u}) ⟶ nerve (Cone F) ↦
      f ≫ nerveConeComparison F) := by
    constructor
    · intro f g hfg
      apply (cancel_epi e.inv).mp
      apply h.injective
      simpa only [Category.assoc] using congrArg (e.inv ≫ ·) hfg
    · intro f
      obtain ⟨g, hg⟩ := h.surjective (e.inv ≫ f)
      change g ≫ nerveConeComparison F = e.inv ≫ f at hg
      refine ⟨e.hom ≫ g, ?_⟩
      change (e.hom ≫ g) ≫ nerveConeComparison F = f
      rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  let E := (SSet.yonedaEquiv (X := nerve (Cone F)) (n := ⦋n⦌)).symm
  let D := SSet.yonedaEquiv (X := simplicialOvercategory (nerveMap F)) (n := ⦋n⦌)
  have hcomp : ((nerveConeComparison F).app (op ⦋n⦌)) =
      D ∘ (fun f ↦ f ≫ nerveConeComparison F) ∘ E := by
    ext x
    change _ = D (E x ≫ nerveConeComparison F)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hcomp]
  exact D.bijective.comp (h'.comp E.bijective)

/-- The nerve of ordinary cones on `F` is isomorphic to the Book overcategory of `nerveMap F`. -/
def nerveConeIso (F : I ⥤ 𝒜) :
    nerve (Cone F) ≅ simplicialOvercategory (nerveMap F) :=
  @asIso _ _ _ _ (nerveConeComparison F) (nerveConeComparison_isIso F)

/-- The left-cone simplicial diagram `Δ⁰ ⋆ N(I) ⟶ N(𝒜)` of an ordinary cone `c : Cone F`. -/
def nerveConeDiagram {F : I ⥤ 𝒜} (c : Cone F) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve 𝒜 :=
  (simplicialOvercategoryVertexEquiv (nerveMap F)
    ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c))).val

/-- The right restriction of `nerveConeDiagram c` is `nerveMap F`. -/
@[reassoc (attr := simp)]
theorem simplicialJoinInr_nerveConeDiagram {F : I ⥤ 𝒜} (c : Cone F) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve I) ≫ nerveConeDiagram c = nerveMap F :=
  (simplicialOvercategoryVertexEquiv (nerveMap F) _).property

set_option backward.isDefEq.respectTransparency false in
/-- Explicit formula for `nerveConeDiagram c` in terms of `nerveJoinIso`. -/
private theorem nerveConeDiagram_eq_join {F : I ⥤ 𝒜} (c : Cone F) :
    nerveConeDiagram c =
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve I)) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) I).inv ≫
        nerveMap (coneJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)) := by
  have hv : SSet.yonedaEquiv.symm ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c)) =
      (SSet.stdSimplex.isoNerve.{u} 0).hom ≫
        (nerveMap ((Functor.const (ULift.{u} (Fin 1))).obj c) ≫ nerveConeComparison F) := by
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    congr 1
  have h1 : nerveConeDiagram c =
      (simplicialOvercategoryHomEquiv (nerveMap F) Δ[0]
        (SSet.yonedaEquiv.symm ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c)))).val := by
    unfold nerveConeDiagram
    rw [simplicialOvercategoryVertexEquiv_apply_val]
  rw [h1, hv, simplicialOvercategoryHomEquiv_naturality, ← nerveConeProbeEquiv_apply]
  change simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve I)) ≫
    (simplicialOvercategoryHomEquiv (nerveMap F) _
      ((simplicialOvercategoryHomEquiv (nerveMap F) _).symm
        (ordinaryNerveJoinRestrictedEquiv F _
          (coneJoinExtensionEquiv F _
            ((ordinaryNerveMapEquiv _ (Cone F)).symm
              (ordinaryNerveMapEquiv _ (Cone F) ((Functor.const (ULift.{u} (Fin 1))).obj c))))))).val = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cone point of `nerveConeDiagram c` is `nerveVertex c.pt`. -/
theorem limitConeApex_nerveConeDiagram {F : I ⥤ 𝒜} (c : Cone F) :
    limitConeApex (nerveConeDiagram c) = nerveVertex c.pt := by
  unfold limitConeApex
  rw [nerveConeDiagram_eq_join c, ← Category.assoc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc]
  change SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve.{u} 0).hom ≫
    (simplicialJoinInl (nerve (ULift.{u} (Fin 1))) (nerve I) ≫
      (nerveJoinIso (ULift.{u} (Fin 1)) I).inv) ≫
    nerveMap (coneJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c))) = _
  rw [bookNerveJoinIso_inl]
  change SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve.{u} 0).hom ≫
    nerveMap (Join.inclLeft (ULift.{u} (Fin 1)) I ⋙
      coneJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c))) = _
  rw [SSet.yonedaEquiv_comp]
  exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
/-- The leg of `nerveConeDiagram c` at `i : I` is the nerve edge `c.π.app i`. -/
theorem limitConeLeg_nerveConeDiagram {F : I ⥤ 𝒜} (c : Cone F) (i : I) :
    (limitConeLeg (nerveConeDiagram c) (nerveVertex i)).edge =
      ComposableArrows.mk₁ (c.π.app i) := by
  let e : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ≅ nerve (ULift.{u} (Fin 1) ⋆ I) :=
    simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u} 0).prod (Iso.refl (nerve I))) ≪≫
      (nerveJoinIso (ULift.{u} (Fin 1)) I).symm
  let α : (Δ[1] : SSet.{u}) ⟶ simplicialJoin Δ[0] (nerve I) :=
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (nerveVertex i))
  have hαe : SSet.yonedaEquiv (α ≫ e.hom) =
      ComposableArrows.mk₁ (Join.edge (ULift.up 0 : ULift.{u} (Fin 1)) i) := by
    have hsrc : (nerve (ULift.{u} (Fin 1) ⋆ I)).δ (1 : Fin 2)
        (SSet.yonedaEquiv (α ≫ e.hom)) =
        ComposableArrows.mk₀ (Join.left (ULift.up 0 : ULift.{u} (Fin 1))) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ α = simplicialJoinInl Δ[0] (nerve I) := by
        dsimp only [α]
        rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
          simplicialJoinInl_naturality, Category.id_comp]
      rw [h0]
      change SSet.yonedaEquiv ((simplicialJoinInl Δ[0] (nerve I) ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve I))) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) I).inv) = _
      rw [simplicialJoinInl_naturality, Category.assoc]
      change SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve.{u} 0).hom ≫
        simplicialJoinInl (nerve (ULift.{u} (Fin 1))) (nerve I) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) I).inv) = _
      rw [bookNerveJoinIso_inl, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    have htgt : (nerve (ULift.{u} (Fin 1) ⋆ I)).δ (0 : Fin 2)
        (SSet.yonedaEquiv (α ≫ e.hom)) = ComposableArrows.mk₀ (Join.right i) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ α =
          SSet.const (nerveVertex i) ≫ simplicialJoinInr Δ[0] (nerve I) := by
        dsimp only [α]
        rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
          simplicialJoinInr_naturality]
      rw [h1, Category.assoc]
      change SSet.yonedaEquiv (SSet.const (nerveVertex i) ≫
        (simplicialJoinInr Δ[0] (nerve I) ≫
          simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve I))) ≫
        (nerveJoinIso (ULift.{u} (Fin 1)) I).inv) = _
      rw [simplicialJoinInr_naturality, Category.id_comp, bookNerveJoinIso_inr, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    have h0 : (SSet.yonedaEquiv (α ≫ e.hom)).obj 0 = Join.left (ULift.up 0 : ULift.{u} (Fin 1)) :=
      congrArg (fun f : ComposableArrows _ 0 ↦ f.obj 0) hsrc
    have h1 : (SSet.yonedaEquiv (α ≫ e.hom)).obj 1 = Join.right i :=
      congrArg (fun f : ComposableArrows _ 0 ↦ f.obj 0) htgt
    have hSub : Subsingleton
        (ComposableArrows.left (SSet.yonedaEquiv (α ≫ e.hom)) ⟶
          ComposableArrows.right (SSet.yonedaEquiv (α ≫ e.hom))) := by
      change Subsingleton ((SSet.yonedaEquiv (α ≫ e.hom)).obj 0 ⟶
        (SSet.yonedaEquiv (α ≫ e.hom)).obj 1)
      rw [h0, h1]
      infer_instance
    refine ComposableArrows.ext₁ h0 h1 ?_
    exact Subsingleton.elim _ _
  rw [limitConeLeg_edge, nerveConeDiagram_eq_join c]
  have hsplit : α ≫
      simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve I)) ≫
      (nerveJoinIso (ULift.{u} (Fin 1)) I).inv ≫
      nerveMap (coneJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)) =
      (α ≫ e.hom) ≫
        nerveMap (coneJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)) := by
    simp only [e, Category.assoc]; rfl
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (nerveVertex i)) ≫ _) = _
  rw [← Category.assoc (simplicialJoinStdIso.{u} 0 0).inv]
  change SSet.yonedaEquiv (α ≫ _) = _
  rw [hsplit, SSet.yonedaEquiv_comp, hαe]
  exact ComposableArrows.ext₁ rfl rfl (by
    change (coneJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)).map
      (Join.edge (ULift.up 0 : ULift.{u} (Fin 1)) i) = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- **Ordinary cones vs. simplicial limit diagrams.** An ordinary cone `c` in a small category `𝒜`
is limiting if and only if its simplicial diagram `nerveConeDiagram c : Δ⁰ ⋆ N(I) ⟶ N(𝒜)` is a
limit diagram. -/
theorem isLimitDiagram_nerveConeDiagram_iff {F : I ⥤ 𝒜} (c : Cone F) :
    IsLimitDiagram (nerveConeDiagram c) ↔ Nonempty (IsLimit c) := by
  let e := nerveConeIso F
  have h1 : IsLimitDiagram (nerveConeDiagram c) ↔
      IsInfinityLimit (nerveMap F) (e.hom.app (op ⦋0⦌) (nerveVertex c)) := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    rfl
  have h2 : IsFinal (nerve (Cone F)) (nerveVertex c) ↔
      IsFinal (simplicialOvercategory (nerveMap F)) (e.hom.app (op ⦋0⦌) (nerveVertex c)) := by
    constructor
    · exact fun h ↦ h.map_iso e
    · intro h
      have h' := h.map_iso e.symm
      change IsFinal (nerve (Cone F)) ((e.hom ≫ e.inv).app (op ⦋0⦌) (nerveVertex c)) at h'
      rwa [Iso.hom_inv_id] at h'
  exact h1.trans (h2.symm.trans ((isFinal_nerve_iff_nonempty_isTerminal c).trans
    ⟨Nonempty.map c.isLimitEquivIsTerminal.symm, Nonempty.map c.isLimitEquivIsTerminal⟩))

set_option backward.isDefEq.respectTransparency false in
/-- **Products in a quasicategory are products in its homotopy category.** If a simplicial map
`f : N(𝒜) ⟶ C` into a quasicategory `C` preserves product diagrams of shape `J`, then the induced
functor `homotopyCategoryFunctor f : 𝒜 ⥤ C.HomotopyCategory` preserves limits of shape `Discrete J`. -/
theorem preservesLimitsOfShape_homotopyCategoryFunctor {J : Type u} {C : SSet.{u}} [C.Quasicategory]
    (f : nerve 𝒜 ⟶ C)
    (hf : ∀ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) ⟶ nerve 𝒜,
      IsProductDiagram q → IsProductDiagram (q ≫ f)) :
    PreservesLimitsOfShape (Discrete J) (homotopyCategoryFunctor f) where
  preservesLimit {K} :=
    ⟨fun {c} hc ↦ by
      have hq : IsProductDiagram (nerveConeDiagram c) :=
        (isLimitDiagram_nerveConeDiagram_iff c).2 ⟨hc⟩
      have hqf : IsProductDiagram (nerveConeDiagram c ≫ f) := hf (nerveConeDiagram c) hq
      obtain ⟨hlim⟩ := hqf.nonempty_isLimit_fan
      have hapex : limitConeApex (nerveConeDiagram c ≫ f) =
          f.app (op ⦋0⦌) (nerveVertex c.pt) := by
        unfold limitConeApex
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact congrArg (f.app (op ⦋0⦌)) (limitConeApex_nerveConeDiagram c)
      have hval (j : J) :
          (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete J)) ≫ (nerveConeDiagram c ≫ f)).app
            (op ⦋0⦌) (discreteVertex j) =
          f.app (op ⦋0⦌) (nerveVertex (K.obj ⟨j⟩)) := by
        rw [← Category.assoc, simplicialJoinInr_nerveConeDiagram c]
        change f.app (op ⦋0⦌) ((nerveMap K).app (op ⦋0⦌) (discreteVertex j)) = _
        congr 1
        exact ComposableArrows.ext₀ rfl
      let F : Discrete J ⥤ C.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete J)) ≫
            (nerveConeDiagram c ≫ f)).app (op ⦋0⦌) (discreteVertex j))
      let eDiag : F ≅ K ⋙ homotopyCategoryFunctor f :=
        Discrete.natIso fun ⟨j⟩ ↦ eqToIso ((congrArg HomotopyCategory.mk (hval j)).trans
          (homotopyCategoryFunctor_obj f (K.obj ⟨j⟩)).symm)
      let fanF : Fan fun j : J ↦ HomotopyCategory.mk
          ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete J)) ≫
            (nerveConeDiagram c ≫ f)).app (op ⦋0⦌) (discreteVertex j)) :=
        Fan.mk (HomotopyCategory.mk (limitConeApex (nerveConeDiagram c ≫ f)))
          fun j ↦ homMk (limitConeLeg (nerveConeDiagram c ≫ f) (discreteVertex j))
      have hleg (j : J) :
          eqToHom ((homotopyCategoryFunctor_obj f c.pt).trans (congrArg HomotopyCategory.mk hapex.symm)) ≫
            homMk (limitConeLeg (nerveConeDiagram c ≫ f) (discreteVertex j)) ≫
            (eDiag.hom.app ⟨j⟩) =
          (homotopyCategoryFunctor f).map (c.π.app ⟨j⟩) := by
        have hle : (limitConeLeg (nerveConeDiagram c ≫ f) (discreteVertex j)).edge =
            ((nerveEdge (c.π.app ⟨j⟩)).map f).edge := by
          rw [limitConeLeg_edge]
          change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (discreteVertex j)) ≫
            (nerveConeDiagram c ≫ f)) =
            f.app (op ⦋1⦌) (ComposableArrows.mk₁ (c.π.app ⟨j⟩))
          rw [← Category.assoc _ (nerveConeDiagram c) f,
            ← Category.assoc _ (simplicialJoinBifunctor.map _ ≫ nerveConeDiagram c) f,
            SSet.yonedaEquiv_comp]
          congr 1
          rw [← limitConeLeg_edge]
          exact limitConeLeg_nerveConeDiagram c ⟨j⟩
        have hEdgeEq : ∀ {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂), e₁.edge = e₂.edge →
            eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e₁ ≫
              eqToHom (congrArg HomotopyCategory.mk hy) = homMk e₂ := by
          rintro x _ y _ rfl rfl e₁ e₂ he
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg homMk (Edge.ext he)
        rw [homotopyCategoryFunctor_map]
        have h1 := hEdgeEq hapex (hval j) _ _ hle
        rw [show eDiag.hom.app ⟨j⟩ = eqToHom ((congrArg HomotopyCategory.mk (hval j)).trans
          (homotopyCategoryFunctor_obj f (K.obj ⟨j⟩)).symm) from rfl]
        calc
          eqToHom ((homotopyCategoryFunctor_obj f c.pt).trans (congrArg HomotopyCategory.mk hapex.symm)) ≫
              homMk (limitConeLeg (nerveConeDiagram c ≫ f) (discreteVertex j)) ≫
              eqToHom ((congrArg HomotopyCategory.mk (hval j)).trans
                (homotopyCategoryFunctor_obj f (K.obj ⟨j⟩)).symm)
          _ = eqToHom (homotopyCategoryFunctor_obj f c.pt) ≫
                (eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
                  homMk (limitConeLeg (nerveConeDiagram c ≫ f) (discreteVertex j)) ≫
                  eqToHom (congrArg HomotopyCategory.mk (hval j))) ≫
                eqToHom (homotopyCategoryFunctor_obj f (K.obj ⟨j⟩)).symm := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          _ = eqToHom (homotopyCategoryFunctor_obj f c.pt) ≫
                homMk ((nerveEdge (c.π.app ⟨j⟩)).map f) ≫
                eqToHom (homotopyCategoryFunctor_obj f (K.obj ⟨j⟩)).symm := by
            rw [h1]
      let eCone : (Limits.Cone.postcompose eDiag.hom).obj fanF ≅
          (homotopyCategoryFunctor f).mapCone c :=
        Limits.Cone.ext
          (eqToIso ((congrArg HomotopyCategory.mk hapex).trans
            (homotopyCategoryFunctor_obj f c.pt).symm))
          fun ⟨j⟩ ↦ by
            have h := hleg j
            have h' := congrArg
              (eqToHom ((congrArg HomotopyCategory.mk hapex).trans
                (homotopyCategoryFunctor_obj f c.pt).symm) ≫ ·) h
            dsimp only [Limits.Cone.postcompose, fanF, Functor.mapCone_π_app, NatTrans.comp_app,
              Fan.mk_π_app, eqToIso.hom] at h' ⊢
            simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using h'
      exact ⟨IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv eDiag fanF).symm hlim) eCone⟩⟩

/-- If a simplicial map `f : N(𝒜) ⟶ C` into a quasicategory `C` preserves all finite product
diagrams, then `homotopyCategoryFunctor f : 𝒜 ⥤ C.HomotopyCategory` preserves finite products. -/
theorem preservesFiniteProducts_homotopyCategoryFunctor {C : SSet.{u}} [C.Quasicategory]
    (f : nerve 𝒜 ⟶ C)
    (hf : ∀ (J : Type u) [Finite J]
      (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete J)) ⟶ nerve 𝒜),
      IsProductDiagram q → IsProductDiagram (q ≫ f)) :
    PreservesFiniteProducts (homotopyCategoryFunctor f) where
  preserves n :=
    have : PreservesLimitsOfShape (Discrete (ULift.{u} (Fin n))) (homotopyCategoryFunctor f) :=
      preservesLimitsOfShape_homotopyCategoryFunctor f (hf (ULift.{u} (Fin n)))
    preservesLimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n))
      (homotopyCategoryFunctor f)

/-! #### Path components of right mapping spaces -/

/-- Canonical bijection between `π₀ (rightMappingSpace t x)` and morphisms `mk t ⟶ mk x` in the
homotopy category of a quasicategory `C`. -/
def rightMappingComponentsEquiv {C : SSet.{u}} [C.Quasicategory] (t x : C _⦋0⦌) :
    π₀ (HigherToposTheory.rightMappingSpace t x) ≃
      (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  let k := (rightMappingSpaceIso t x).hom ≫ rightMappingSpaceToCylinderFiber t x
  have hg : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber t x))
  let hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hg)
  exact (Equiv.ofBijective (mapπ₀ k) hπ).trans (cylinderMappingFiberComponentsEquiv t x)

/-- The canonical bijection on the shared `LeanFormalizations.Quasicategories.rightMappingSpace`. -/
def sharedRightMappingComponentsEquiv {C : SSet.{u}} [C.Quasicategory] (t x : C _⦋0⦌) :
    π₀ (LeanFormalizations.Quasicategories.rightMappingSpace t x) ≃
      (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  let k := rightMappingSpaceToCylinderFiber t x
  have hg : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber t x)
  let hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hg)
  exact (Equiv.ofBijective (mapπ₀ k) hπ).trans (cylinderMappingFiberComponentsEquiv t x)

/-- Compatibility between `rightMappingComponentsEquiv` and `sharedRightMappingComponentsEquiv`. -/
theorem rightMappingComponentsEquiv_eq_shared {C : SSet.{u}} [C.Quasicategory] (t x : C _⦋0⦌)
    (c : π₀ (HigherToposTheory.rightMappingSpace t x)) :
    rightMappingComponentsEquiv t x c =
      sharedRightMappingComponentsEquiv t x (mapπ₀ (rightMappingSpaceIso t x).hom c) := by
  induction c using π₀.rec with
  | mk v =>
    change cylinderMappingFiberComponentsEquiv t x
        (mapπ₀ ((rightMappingSpaceIso t x).hom ≫ rightMappingSpaceToCylinderFiber t x) (π₀.mk v)) =
      cylinderMappingFiberComponentsEquiv t x
        (mapπ₀ (rightMappingSpaceToCylinderFiber t x)
          (mapπ₀ (rightMappingSpaceIso t x).hom (π₀.mk v)))
    rw [mapπ₀_comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- On a vertex `s` of the shared right mapping space, `sharedRightMappingComponentsEquiv` evaluates
to the homotopy class of the edge represented by `s`. -/
theorem sharedRightMappingComponentsEquiv_mk {C : SSet.{u}} [C.Quasicategory] {t x : C _⦋0⦌}
    (s : (LeanFormalizations.Quasicategories.rightMappingSpace t x) _⦋0⦌) :
    sharedRightMappingComponentsEquiv t x (π₀.mk s) = homMk (rightMappingSpaceVertexEquiv t x s) := by
  let k := rightMappingSpaceToCylinderFiber t x
  let a : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace t x :=
    SSet.yonedaEquiv.symm s
  change cylinderMappingFiberComponentsEquiv t x (mapπ₀ k (π₀.mk s)) = _
  rw [mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
  congr 1
  apply Edge.ext
  rw [LeanFormalizations.Quasicategories.vertexEdge_edge_eq]
  let d := SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})
  have hu : (SSet.unitHomEquiv (LeanFormalizations.Quasicategories.cylinderMappingFiber t x)).symm
      (k.app (op ⦋0⦌) s) = d ≫ (a ≫ k) := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = k.app (op ⦋0⦌) (a.app (op ⦋0⦌) (d.app (op ⦋0⦌) PUnit.unit))
    congr 1
    have hs : s = a.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by
      change s = SSet.yonedaEquiv (SSet.yonedaEquiv.symm s)
      rw [Equiv.apply_symm_apply]
    rw [hs]
    apply congrArg (a.app (op ⦋0⦌))
    apply SSet.stdSimplex.obj₀Equiv.injective
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [hu, cylinderMappingFiberHomEquiv_naturality, rightMappingSpaceToCylinderFiber_computation]
  have hk : (ρ_ (Δ[1] : SSet.{u})).inv ≫ ((Δ[1] : SSet.{u}) ◁ d) ≫
      cylinderToSuffixPointJoin 0 =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, cylinderToSuffixPointJoin_zero_comp_std,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.rightUnitor_inv_fst]
  let q := (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) t x a).val
  have hre : (rightMappingSpaceVertexEquiv t x s).edge =
      SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ q) := by
    change SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) t x a).val) = _
    rfl
  rw [hre]
  apply congrArg SSet.yonedaEquiv
  change (ρ_ (Δ[1] : SSet.{u})).inv ≫ ((Δ[1] : SSet.{u}) ◁ d) ≫
    cylinderToSuffixPointJoin 0 ≫ q =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ q
  simpa only [Category.assoc] using congrArg (· ≫ q) hk

/-- Naturality of `sharedRightMappingComponentsEquiv` under postcomposition by an edge `e`. -/
theorem sharedRightMappingComponentsEquiv_postcompose {C : SSet.{u}} [C.Quasicategory]
    (t : C _⦋0⦌) {x y : C _⦋0⦌} (e : Edge x y)
    (c : π₀ (LeanFormalizations.Quasicategories.rightMappingSpace t x)) :
    sharedRightMappingComponentsEquiv t y (mapπ₀ (rightMappingSpacePostcompose t e) c) =
      sharedRightMappingComponentsEquiv t x c ≫ homMk e := by
  induction c using π₀.rec with
  | mk s =>
    rw [mapπ₀_mk, sharedRightMappingComponentsEquiv_mk, sharedRightMappingComponentsEquiv_mk]
    exact (homMk_comp_homMk (rightMappingSpacePostcompose_triangle t e s)).symm

/-- Naturality of `rightMappingComponentsEquiv` under postcomposition along `rightMappingSpaceIso`. -/
theorem rightMappingComponentsEquiv_postcompose {C : SSet.{u}} [C.Quasicategory]
    (t : C _⦋0⦌) {x y : C _⦋0⦌} (e : Edge x y)
    (c : π₀ (HigherToposTheory.rightMappingSpace t x)) :
    rightMappingComponentsEquiv t y
        (mapπ₀ ((rightMappingSpaceIso t x).hom ≫ rightMappingSpacePostcompose t e ≫
          (rightMappingSpaceIso t y).inv) c) =
      rightMappingComponentsEquiv t x c ≫ homMk e := by
  rw [rightMappingComponentsEquiv_eq_shared, rightMappingComponentsEquiv_eq_shared]
  have hcomp :
      mapπ₀ (rightMappingSpaceIso t y).hom
        (mapπ₀ ((rightMappingSpaceIso t x).hom ≫ rightMappingSpacePostcompose t e ≫
          (rightMappingSpaceIso t y).inv) c) =
      mapπ₀ (rightMappingSpacePostcompose t e) (mapπ₀ (rightMappingSpaceIso t x).hom c) := by
    rw [← mapπ₀_comp_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      mapπ₀_comp_apply]
  rw [hcomp, sharedRightMappingComponentsEquiv_postcompose]

end NerveAndHomotopyCategory

/-! ### Section 2: HTT Remark 7.2.2.13 — Finite-product preservation of `K(-, n)` -/

section Remark_7_2_2_13

set_option backward.isDefEq.respectTransparency false in
/-- Two limit diagrams in a quasicategory on the same base give isomorphic vertices in the
overcategory, so any functor preserving one preserves the other. -/
private theorem isLimitDiagram_postcomp_of_exists_same_base {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hbase : simplicialJoinInr Δ[0] K ≫ r = simplicialJoinInr Δ[0] K ≫ q)
    (hq : IsLimitDiagram q) (hr : IsLimitDiagram r) (hrF : IsLimitDiagram (r ≫ F)) :
    IsLimitDiagram (q ≫ F) := by
  let p := simplicialJoinInr Δ[0] K ≫ q
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (simplicialOvercategory (p ≫ F)).Quasicategory :=
    quasicategory_simplicialOvercategory (p ≫ F)
  let vq : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let vr : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨r, hbase⟩
  have hvq : IsFinal (simplicialOvercategory p) vq := hq
  have hvr_val : (simplicialOvercategoryVertexEquiv p vr).val = r :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨r, hbase⟩)
  have hvq_val : (simplicialOvercategoryVertexEquiv p vq).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, rfl⟩)
  have hvr : IsFinal (simplicialOvercategory p) vr := by
    change IsInfinityLimit p vr
    rw [isInfinityLimit_iff_isLimitDiagram, hvr_val]
    exact hr
  obtain ⟨htq⟩ := ((SimplicialMap.isHFinal_iff_isFinal vq).2 hvq).isTerminal_homotopyCategory
  obtain ⟨htr⟩ := ((SimplicialMap.isHFinal_iff_isFinal vr).2 hvr).isTerminal_homotopyCategory
  let e : HomotopyCategory.mk vr ≅ HomotopyCategory.mk vq := htr.uniqueUpToIso htq
  let post : simplicialOvercategory p ⟶ simplicialOvercategory (p ≫ F) :=
    simplicialOvercategoryPostcomp p F
  let eF : HomotopyCategory.mk (post.app (op ⦋0⦌) vr) ≅
      HomotopyCategory.mk (post.app (op ⦋0⦌) vq) :=
    (mapHomotopyCategory post).mapIso e
  have hpost_val (u : (simplicialOvercategory p) _⦋0⦌) :
      (simplicialOvercategoryVertexEquiv (p ≫ F) (post.app (op ⦋0⦌) u)).val =
        (simplicialOvercategoryVertexEquiv p u).val ≫ F := by
    have h1 : SSet.yonedaEquiv.symm (post.app (op ⦋0⦌) u) = SSet.yonedaEquiv.symm u ≫ post := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      h1, simplicialOvercategoryHomEquiv_postcomp]
  have hvrF : IsFinal (simplicialOvercategory (p ≫ F)) (post.app (op ⦋0⦌) vr) := by
    change IsInfinityLimit (p ≫ F) (post.app (op ⦋0⦌) vr)
    rw [isInfinityLimit_iff_isLimitDiagram, hpost_val vr, hvr_val]
    exact hrF
  have hvqF : IsFinal (simplicialOvercategory (p ≫ F)) (post.app (op ⦋0⦌) vq) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso eF).1
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hvrF))
  have hlim : IsInfinityLimit (p ≫ F) (post.app (op ⦋0⦌) vq) := hvqF
  rw [isInfinityLimit_iff_isLimitDiagram, hpost_val vq, hvq_val] at hlim
  exact hlim

private theorem quasicategory_eilenbergMacLaneObjects (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}).Quasicategory := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  change (fullSubcategory _ _ : SSet.{u}).Quasicategory
  exact fullSubcategory_quasicategory _

private theorem quasicategory_truncatedObjects (C : SSet.{u}) [C.Quasicategory] (k : ℤ) :
    (truncatedObjects k C : SSet.{u}).Quasicategory := by
  change (fullSubcategory _ _ : SSet.{u}).Quasicategory
  exact fullSubcategory_quasicategory _

/-- **HTT Remark 7.2.2.3 / 7.2.2.13 (inclusion of `EM_n(𝒳)`).** For any `∞`-topos `X` and `n : ℕ`,
the inclusion `eilenbergMacLaneObjects X n ⟶ Fun(Δ¹, X)` preserves and reflects all finite product
diagrams. -/
theorem isProductDiagram_eilenbergMacLaneObjects_ι_iff {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {A : Type (u + 1)} [Finite A]
    (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1})) :
    IsProductDiagram (q ≫ (eilenbergMacLaneObjects X n).ι) ↔ IsProductDiagram q := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (eilenbergMacLaneObjects X n : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X n
  constructor
  · exact isLimitDiagram_of_fullyFaithful (by
      change SimplicialMap.IsFullyFaithful (fullSubcategory _ _).ι
      exact isFullyFaithful_fullSubcategory_ι _) q
  · intro hq
    let p : A → (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌ :=
      fun a ↦ (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)
    obtain ⟨r, hr_base, hr, hrι⟩ := hX.exists_isProductDiagram_eilenbergMacLaneObjects n p
    have hbase : simplicialJoinInr _ _ ≫ r = simplicialJoinInr _ _ ≫ q :=
      hr_base.trans (eq_discreteDiagram (simplicialJoinInr _ _ ≫ q)).symm
    exact isLimitDiagram_postcomp_of_exists_same_base (eilenbergMacLaneObjects X n).ι hbase hq hr hrι

/-- Target evaluation from Eilenberg-MacLane objects to the ambient `∞`-topos:
`(p : 1_X ⟶ K(A, n)) ↦ K(A, n)`. -/
@[expose] def eilenbergMacLaneObjectsTarget (X : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjects X n : SSet.{u}) ⟶ X :=
  (eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1

/-- Target evaluation `EM_n(X) ⟶ X` preserves all finite product diagrams. -/
theorem isProductDiagram_eilenbergMacLaneObjectsTarget {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1})}
    (hq : IsProductDiagram q) :
    IsProductDiagram (q ≫ eilenbergMacLaneObjectsTarget X n) := by
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  rw [eilenbergMacLaneObjectsTarget, ← Category.assoc]
  exact hX.connectivityAmbient.isLimitDiagram_comp_arrowEndpoint
    ((isProductDiagram_eilenbergMacLaneObjects_ι_iff hX n q).2 hq) 1

/-- **HTT Remark 7.2.2.13 (categorical equivalence form).** Any categorical equivalence
`K : C ⟶ EM_n(X)` from a quasicategory `C` into Eilenberg-MacLane objects of degree `n` preserves
all finite product diagrams, both into `EM_n(X)` and after composing with target evaluation
`EM_n(X) ⟶ X`. -/
theorem isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {C : SSet.{u + 1}} [C.Quasicategory]
    {K : C ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1})}
    (hK : SimplicialMap.IsCategoricalEquivalence K)
    {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ C}
    (hq : IsProductDiagram q) :
    IsProductDiagram (q ≫ K) ∧
      IsProductDiagram (q ≫ K ≫ eilenbergMacLaneObjectsTarget X n) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X n : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X n
  have hqK : IsProductDiagram (q ≫ K) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hK q).2 hq
  exact ⟨hqK, by
    rw [← Category.assoc]
    exact isProductDiagram_eilenbergMacLaneObjectsTarget hX n hqK⟩

/-- **HTT Remark 7.2.2.13 (homotopy inverse form).** Any categorical equivalence
`π : EM_n(X) ⟶ C` has a homotopy inverse `K : C ⟶ EM_n(X)` (which is a categorical equivalence),
and any such inverse `K` preserves all finite product diagrams both into `EM_n(X)` and into `X`. -/
theorem exists_homotopyInverse_preservesFiniteProducts_eilenbergMacLane {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {C : SSet.{u + 1}} [C.Quasicategory]
    {π : (eilenbergMacLaneObjects X n : SSet.{u + 1}) ⟶ C}
    (hπ : SimplicialMap.IsCategoricalEquivalence π) :
    ∃ K : C ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1}),
      SimplicialMap.IsCategoricalEquivalence K ∧
      (∀ (A : Type (u + 1)) [Finite A]
        (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶ C),
        IsProductDiagram q →
          IsProductDiagram (q ≫ K) ∧
            IsProductDiagram (q ≫ K ≫ eilenbergMacLaneObjectsTarget X n)) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : (eilenbergMacLaneObjects X n : SSet.{u + 1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects X n
  obtain ⟨K, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse π).1 hπ.categoricalEquivalences
  have hK : SimplicialMap.IsCategoricalEquivalence K :=
    .of_categoricalEquivalences K ((categoricalEquivalences_iff_exists_inverse K).2 ⟨π, h₂, h₁⟩)
  exact ⟨K, hK, fun A _ q hq ↦
    isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane hX n hK hq⟩

/-- **HTT Remark 7.2.2.13 in the homotopy category.** Given any categorical equivalence
`K : N(𝒜) ⟶ EM_n(X)` from the nerve of an ordinary category `𝒜` of coefficients, the composite
`A ↦ K(A, n)` induces a functor `𝒜 ⥤ X.HomotopyCategory` that preserves all finite products. -/
theorem preservesFiniteProducts_eilenbergMacLaneTargetFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {𝒜 : Type (u + 1)} [SmallCategory 𝒜]
    {K : nerve 𝒜 ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1})}
    (hK : SimplicialMap.IsCategoricalEquivalence K) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (homotopyCategoryFunctor (K ≫ eilenbergMacLaneObjectsTarget X n)) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  exact preservesFiniteProducts_homotopyCategoryFunctor (K ≫ eilenbergMacLaneObjectsTarget X n)
    fun J _ q hq ↦ (isProductDiagram_of_isCategoricalEquivalence_eilenbergMacLane hX n hK hq).2

/-! #### Unpointed discrete objects (`Disc(X)` has and preserves finite products) -/

/-- For every `∞`-topos `X`, the ordinary category `Disc(X)` of discrete objects has all finite
products. -/
theorem hasFiniteProducts_discreteObjectsCategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    HasFiniteProducts (discreteObjectsCategory X) where
  out n := by
    let : X.Quasicategory := hX.connectivityAmbient.quasicategory
    have : (nerve (Discrete (ULift.{u + 1} (Fin n)))).Finite :=
      SSet.finite_of_iso (discreteNerveIsoCoproduct _).symm
    have : HasLimitsOfShape (Discrete (ULift.{u + 1} (Fin n))) (discreteObjectsCategory X) :=
      hasLimitsOfShape_homotopyCategory_truncatedObjects (C := X) fun d ↦
        hX.connectivityAmbient.exists_isLimitDiagram _ d
    exact hasLimitsOfShape_of_equivalence
      (Discrete.equivalence (Equiv.ulift : ULift.{u + 1} (Fin n) ≃ Fin n))

/-- The inclusion `(truncatedObjects 0 X).ι : τ≤0 X ⟶ X` preserves and reflects all finite limit
diagrams in an `∞`-topos `X`. -/
theorem isLimitDiagram_truncatedObjects_zero_ι_iff {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [K.Finite]
    (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ (truncatedObjects 0 X : SSet.{u + 1})) :
    IsLimitDiagram (q ≫ (truncatedObjects 0 X).ι) ↔ IsLimitDiagram q := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory :=
    quasicategory_truncatedObjects X 0
  constructor
  · exact IsLimitDiagram.isLimitDiagram_truncatedObjects
  · intro hq
    let d := simplicialJoinInr Δ[0] K ≫ q
    obtain ⟨rX, hrX_base, hrX_lim⟩ :=
      hX.connectivityAmbient.exists_isLimitDiagram K (d ≫ (truncatedObjects 0 X).ι)
    have hrRange : Subcomplex.range rX ≤ truncatedObjects 0 X :=
      hrX_lim.range_le_truncatedObjects fun v ↦ by
        rw [hrX_base]
        exact (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) v).property
    let r : simplicialJoin Δ[0] K ⟶ (truncatedObjects 0 X : SSet.{u + 1}) :=
      Subcomplex.lift rX hrRange
    have hrι : r ≫ (truncatedObjects 0 X).ι = rX := Subcomplex.lift_ι rX hrRange
    have hr_base : simplicialJoinInr Δ[0] K ≫ r = d := by
      apply (cancel_mono (truncatedObjects 0 X).ι).1
      rw [Category.assoc, hrι, hrX_base]
    have hr_lim : IsLimitDiagram r :=
      IsLimitDiagram.isLimitDiagram_truncatedObjects (hrι.symm ▸ hrX_lim)
    exact isLimitDiagram_postcomp_of_exists_same_base (truncatedObjects 0 X).ι hr_base hq hr_lim
      (hrι.symm ▸ hrX_lim)

/-- The canonical inclusion `Disc(X) ⥤ X.HomotopyCategory` of discrete objects into the homotopy
category of an `∞`-topos `X`. -/
@[expose] def discreteObjectsInclusion (X : SSet.{u}) [X.Quasicategory] :
    discreteObjectsCategory X ⥤ X.HomotopyCategory :=
  mapHomotopyCategory (truncatedObjects 0 X).ι

/-- For every `∞`-topos `X`, the unpointed inclusion `Disc(X) ⥤ X.HomotopyCategory` preserves all
finite products. (This is an unpointed companion in degree `0`; the printed `n = 0` case of HTT
Remark 7.2.2.13 concerns the pointed functor `K(-, 0) : Disc(X)_* → EM_0(X)` supplied by
Proposition 7.2.2.12(1).) -/
theorem preservesFiniteProducts_discreteObjectsInclusion {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (discreteObjectsInclusion X) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let T : SSet.{u + 1} := truncatedObjects 0 X
  let : T.Quasicategory := quasicategory_truncatedObjects X 0
  let uNerve : T ⟶ nerve (discreteObjectsCategory X) := nerveAdjunction.unit.app T
  have hu : SimplicialMap.IsCategoricalEquivalence uNerve :=
    isCategoricalEquivalence_truncatedObjects_zero_nerveUnit X
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse uNerve).1 hu.categoricalEquivalences
  have hs : SimplicialMap.IsCategoricalEquivalence s :=
    .of_categoricalEquivalences s ((categoricalEquivalences_iff_exists_inverse s).2 ⟨uNerve, h₂, h₁⟩)
  have : PreservesFiniteProducts (homotopyCategoryFunctor (s ≫ (truncatedObjects 0 X).ι)) := by
    refine preservesFiniteProducts_homotopyCategoryFunctor (s ≫ (truncatedObjects 0 X).ι)
      fun J _ q hq ↦ ?_
    have : (nerve (Discrete J)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct J).symm
    have hqs : IsProductDiagram (q ≫ s) :=
      (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hs q).2 hq
    rw [← Category.assoc]
    exact (isLimitDiagram_truncatedObjects_zero_ι_iff hX (q ≫ s)).2 hqs
  let E : discreteObjectsCategory X ⥤ discreteObjectsCategory X := homotopyCategoryFunctor s
  have hE_eq : E ⋙ discreteObjectsInclusion X ≅
      homotopyCategoryFunctor (s ≫ (truncatedObjects 0 X).ι) :=
    (homotopyCategoryFunctorCompIso s (truncatedObjects 0 X).ι).symm
  have : (toNerveHomotopyCategory (discreteObjectsCategory X)).IsEquivalence :=
    isEquivalence_toNerveHomotopyCategory (discreteObjectsCategory X)
  have : (mapHomotopyCategory s).IsEquivalence := hs.isEquivalence_mapHomotopyCategory
  have : E.IsEquivalence := inferInstanceAs
    ((toNerveHomotopyCategory (discreteObjectsCategory X) ⋙ mapHomotopyCategory s).IsEquivalence)
  have : PreservesFiniteProducts (E ⋙ discreteObjectsInclusion X) :=
    preservesFiniteProducts_of_iso hE_eq.symm
  exact ⟨fun n ↦ by
    have : PreservesLimitsOfShape (Discrete (Fin n)) (E ⋙ discreteObjectsInclusion X) :=
      inferInstance
    have : PreservesLimitsOfShape (Discrete (Fin n)) (E.inv ⋙ (E ⋙ discreteObjectsInclusion X)) :=
      inferInstance
    exact preservesLimitsOfShape_of_natIso
      ((Functor.associator E.inv E (discreteObjectsInclusion X)).symm ≪≫
        Functor.isoWhiskerRight E.asEquivalence.counitIso (discreteObjectsInclusion X) ≪≫
        Functor.leftUnitor (discreteObjectsInclusion X))⟩

end Remark_7_2_2_13

/-! ### Section 3: General cohomology functors, Remark 7.2.2.15, and Remark 7.2.2.16 -/

section CohomologyFunctors

/-- Given a quasicategory `X`, a vertex `t : X _⦋0⦌`, and a functor `G : 𝒜 ⥤ X.HomotopyCategory`,
the `π₀ Map_X(t, -)` functor `𝒜 ⥤ Type u` whose value on `A` is literally
`π₀ (HigherToposTheory.rightMappingSpace t (obj A))` and whose action on morphisms agrees with
postcomposition under `rightMappingComponentsEquiv`. -/
@[expose] def piZeroMappingFunctor {𝒜 : Type u} [SmallCategory 𝒜] {X : SSet.{u}} [X.Quasicategory]
    (t : X _⦋0⦌) (obj : 𝒜 → X _⦋0⦌)
    (G : 𝒜 ⥤ X.HomotopyCategory) (hG : ∀ a, G.obj a = HomotopyCategory.mk (obj a)) :
    𝒜 ⥤ Type u where
  obj a := π₀ (HigherToposTheory.rightMappingSpace t (obj a))
  map {a b} f := TypeCat.ofHom fun c ↦
    (rightMappingComponentsEquiv t (obj b)).symm
      (rightMappingComponentsEquiv t (obj a) c ≫
        eqToHom (hG a).symm ≫ G.map f ≫ eqToHom (hG b))
  map_id a := by
    ext c
    change (rightMappingComponentsEquiv t (obj a)).symm _ = c
    simp [G.map_id]
  map_comp {a b d} f g := by
    ext c
    change (rightMappingComponentsEquiv t (obj d)).symm _ =
      (rightMappingComponentsEquiv t (obj d)).symm _
    apply congrArg (rightMappingComponentsEquiv t (obj d)).symm
    change rightMappingComponentsEquiv t (obj a) c ≫ eqToHom (hG a).symm ≫ G.map (f ≫ g) ≫
        eqToHom (hG d) =
      rightMappingComponentsEquiv t (obj b) ((rightMappingComponentsEquiv t (obj b)).symm _) ≫
        eqToHom (hG b).symm ≫ G.map g ≫ eqToHom (hG d)
    rw [Equiv.apply_symm_apply, G.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Natural isomorphism identifying `piZeroMappingFunctor t obj G hG` with the corepresentable
homotopy-category functor `G ⋙ coyoneda.obj (op (HomotopyCategory.mk t))`. -/
def piZeroMappingFunctorIso {𝒜 : Type u} [SmallCategory 𝒜] {X : SSet.{u}} [X.Quasicategory]
    (t : X _⦋0⦌) (obj : 𝒜 → X _⦋0⦌)
    (G : 𝒜 ⥤ X.HomotopyCategory) (hG : ∀ a, G.obj a = HomotopyCategory.mk (obj a)) :
    piZeroMappingFunctor t obj G hG ≅ G ⋙ coyoneda.obj (op (HomotopyCategory.mk t)) :=
  NatIso.ofComponents
    (fun a ↦ Equiv.toIso ((rightMappingComponentsEquiv t (obj a)).trans
      { toFun := fun φ ↦ φ ≫ eqToHom (hG a).symm
        invFun := fun φ ↦ φ ≫ eqToHom (hG a)
        left_inv := fun φ ↦ by simp
        right_inv := fun φ ↦ by simp }))
    (fun {a b} f ↦ by
      ext c
      change rightMappingComponentsEquiv t (obj b)
          ((rightMappingComponentsEquiv t (obj b)).symm _) ≫ eqToHom (hG b).symm =
        (rightMappingComponentsEquiv t (obj a) c ≫ eqToHom (hG a).symm) ≫ G.map f
      rw [Equiv.apply_symm_apply]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- On any edge `e : Edge (obj a) (obj b)` representing `G.map f`, the functorial action of
`piZeroMappingFunctor` coincides with `mapπ₀` of right-mapping-space postcomposition. -/
theorem piZeroMappingFunctor_map_eq_postcompose {𝒜 : Type u} [SmallCategory 𝒜]
    {X : SSet.{u}} [X.Quasicategory] (t : X _⦋0⦌) (obj : 𝒜 → X _⦋0⦌)
    (G : 𝒜 ⥤ X.HomotopyCategory) (hG : ∀ a, G.obj a = HomotopyCategory.mk (obj a))
    {a b : 𝒜} (f : a ⟶ b) (e : Edge (obj a) (obj b))
    (he : eqToHom (hG a).symm ≫ G.map f ≫ eqToHom (hG b) = homMk e)
    (c : π₀ (HigherToposTheory.rightMappingSpace t (obj a))) :
    (piZeroMappingFunctor t obj G hG).map f c =
      mapπ₀ ((rightMappingSpaceIso t (obj a)).hom ≫ rightMappingSpacePostcompose t e ≫
        (rightMappingSpaceIso t (obj b)).inv) c := by
  apply (rightMappingComponentsEquiv t (obj b)).injective
  rw [rightMappingComponentsEquiv_postcompose]
  change rightMappingComponentsEquiv t (obj b)
    ((rightMappingComponentsEquiv t (obj b)).symm _) = _
  rw [Equiv.apply_symm_apply, he]

/-- If `G : 𝒜 ⥤ X.HomotopyCategory` preserves finite products, then `piZeroMappingFunctor` preserves
finite products (since `coyoneda.obj _` preserves all limits). -/
theorem preservesFiniteProducts_piZeroMappingFunctor {𝒜 : Type u} [SmallCategory 𝒜]
    {X : SSet.{u}} [X.Quasicategory] (t : X _⦋0⦌) (obj : 𝒜 → X _⦋0⦌)
    (G : 𝒜 ⥤ X.HomotopyCategory) (hG : ∀ a, G.obj a = HomotopyCategory.mk (obj a))
    [PreservesFiniteProducts G] :
    PreservesFiniteProducts (piZeroMappingFunctor t obj G hG) := by
  have : PreservesFiniteProducts (G ⋙ coyoneda.obj (op (HomotopyCategory.mk t))) :=
    ⟨fun _ ↦ inferInstance⟩
  exact preservesFiniteProducts_of_iso (piZeroMappingFunctorIso t obj G hG).symm

/-- Independence of the choice of final vertex `t`: any two final vertices `t, t'` of a
quasicategory `X` yield naturally isomorphic `piZeroMappingFunctor`s. -/
def piZeroMappingFunctorChangeFinalIso {𝒜 : Type u} [SmallCategory 𝒜]
    {X : SSet.{u}} [X.Quasicategory] {t t' : X _⦋0⦌} (ht : IsFinal X t) (ht' : IsFinal X t')
    (obj : 𝒜 → X _⦋0⦌) (G : 𝒜 ⥤ X.HomotopyCategory)
    (hG : ∀ a, G.obj a = HomotopyCategory.mk (obj a)) :
    piZeroMappingFunctor t obj G hG ≅ piZeroMappingFunctor t' obj G hG := by
  let et : HomotopyCategory.mk t ≅ HomotopyCategory.mk t' :=
    ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
      ((SimplicialMap.isHFinal_iff_isFinal t').2 ht').isTerminal_homotopyCategory.some
  exact piZeroMappingFunctorIso t obj G hG ≪≫
    Functor.isoWhiskerLeft G (coyoneda.mapIso et.symm.op) ≪≫
    (piZeroMappingFunctorIso t' obj G hG).symm

/-! #### Algebraic transport of group & commutative group objects along finite-product-preserving functors -/

section GroupTransport

variable {𝒞 : Type u} [Category.{v} 𝒞] [CartesianMonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- Any finite-product-preserving functor `F : 𝒞 ⥤ Type v` transports an internal group object
`G : Grp 𝒞` to a bundled `Group` structure on `F.obj G.X`. -/
@[expose, instance_reducible]
def groupOfPreservesFiniteProducts (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F] (G : Grp 𝒞) :
    Group (F.obj G.X) :=
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  GrpTypeEquivalenceGrp.grpGroup (F.mapGrp.obj G).X

/-- Any finite-product-preserving functor `F : 𝒞 ⥤ Type v` induces a functor
`Grp 𝒞 ⥤ GrpCat.{v}` whose carrier on `G` is definitionally `F.obj G.X`. -/
@[expose] def grpFunctorOfPreservesFiniteProducts (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F] :
    Grp 𝒞 ⥤ GrpCat.{v} :=
  letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  F.mapGrp ⋙ GrpTypeEquivalenceGrp.functor

omit [BraidedCategory 𝒞] in
@[simp]
theorem grpFunctorOfPreservesFiniteProducts_obj_carrier (F : 𝒞 ⥤ Type v)
    [PreservesFiniteProducts F] (G : Grp 𝒞) :
    ((grpFunctorOfPreservesFiniteProducts F).obj G : Type v) = F.obj G.X :=
  rfl

/-- Any finite-product-preserving functor `F : 𝒞 ⥤ Type v` transports an internal commutative group
object `A : CommGrp 𝒞` to a `CommGroup` structure on `F.obj A.X`. -/
@[expose, instance_reducible]
def commGroupOfPreservesFiniteProducts (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F]
    (A : CommGrp 𝒞) : CommGroup (F.obj A.X) :=
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  CommGrpTypeEquivalenceCommGrp.commGrpCommGroup (F.mapCommGrp.obj A).X

/-- Any finite-product-preserving functor `F : 𝒞 ⥤ Type v` induces a functor
`CommGrp 𝒞 ⥤ CommGrpCat.{v}` whose carrier on `A` is definitionally `F.obj A.X`. -/
@[expose] def commGrpFunctorOfPreservesFiniteProducts (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F] :
    CommGrp 𝒞 ⥤ CommGrpCat.{v} :=
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  F.mapCommGrp ⋙ CommGrpTypeEquivalenceCommGrp.functor

@[simp]
theorem commGrpFunctorOfPreservesFiniteProducts_obj_carrier (F : 𝒞 ⥤ Type v)
    [PreservesFiniteProducts F] (A : CommGrp 𝒞) :
    ((commGrpFunctorOfPreservesFiniteProducts F).obj A : Type v) = F.obj A.X :=
  rfl

/-- Explicit multiplication formula: the group multiplication on `F.obj A.X` induced by a
finite-product-preserving functor `F : 𝒞 ⥤ Type v` is literally `F.map μ[A.X]` precomposed with the
binary-product comparison `Functor.LaxMonoidal.μ F A.X A.X`. -/
theorem commGroupOfPreservesFiniteProducts_mul (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F]
    (A : CommGrp 𝒞) (x y : F.obj A.X) :
    letI : CommGroup (F.obj A.X) := commGroupOfPreservesFiniteProducts F A
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    x * y = F.map μ[A.X] (Functor.LaxMonoidal.μ F A.X A.X (x, y)) :=
  rfl

/-- Explicit unit formula: the identity element of `F.obj A.X` is `F.map η[A.X]` applied to the
unit comparison `Functor.LaxMonoidal.ε F PUnit.unit`. -/
theorem commGroupOfPreservesFiniteProducts_one (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F]
    (A : CommGrp 𝒞) :
    letI : CommGroup (F.obj A.X) := commGroupOfPreservesFiniteProducts F A
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    (1 : F.obj A.X) = F.map η[A.X] (Functor.LaxMonoidal.ε F PUnit.unit) :=
  rfl

/-- Explicit inverse formula: the inverse on `F.obj A.X` is `F.map ι[A.X]`. -/
theorem commGroupOfPreservesFiniteProducts_inv (F : 𝒞 ⥤ Type v) [PreservesFiniteProducts F]
    (A : CommGrp 𝒞) (x : F.obj A.X) :
    letI : CommGroup (F.obj A.X) := commGroupOfPreservesFiniteProducts F A
    x⁻¹ = F.map ι[A.X] x :=
  rfl

/-- Every commutative group object `A : CommGrp 𝒞` is canonically an internal commutative group
object inside `CommGrp 𝒞` (building on `HigherToposTheory.commGrpGrpObj`). -/
@[expose] def commGrpToCommGrpCommGrp :
    letI : BraidedCategory (CommGrp 𝒞) := .ofCartesianMonoidalCategory
    CommGrp 𝒞 ⥤ CommGrp (CommGrp 𝒞) :=
  letI : BraidedCategory (CommGrp 𝒞) := .ofCartesianMonoidalCategory
  { obj := fun A ↦
      letI : GrpObj A := commGrpGrpObj A
      { X := A
        grp := commGrpGrpObj A
        comm :=
          { mul_comm := by
              apply InducedCategory.hom_ext
              ext
              have hbr : (β_ A.X A.X).hom = lift (snd A.X A.X) (fst A.X A.X) := by
                have hiso : @BraidedCategory.braiding 𝒞 _ _ inferInstance A.X A.X =
                    @BraidedCategory.braiding 𝒞 _ _
                      BraidedCategory.ofCartesianMonoidalCategory A.X A.X := by
                  congr 1
                  exact Subsingleton.elim _ _
                exact congrArg Iso.hom hiso
              change lift (snd A.X A.X) (fst A.X A.X) ≫ μ[A.X] = μ[A.X]
              rw [← hbr]
              exact IsCommMonObj.mul_comm A.X } }
    map := fun {A B} f ↦
      letI : GrpObj A := commGrpGrpObj A
      letI : GrpObj B := commGrpGrpObj B
      InducedCategory.homMk (Grp.homMk' { hom := f, isMonHom_hom := commGrpGrpObj_isMonHom f }) }

/-- **HTT Remark 7.2.2.16 (algebraic heart).** Any finite-product-preserving functor
`H : CommGrp 𝒞 ⥤ Type v` canonically lifts to a functor `CommGrp 𝒞 ⥤ CommGrpCat.{v}` whose
carrier on `A` is definitionally `H.obj A` and whose multiplication is induced by the group
multiplication `μ : A × A ⟶ A` in `CommGrp 𝒞`. -/
@[expose] def commGrpFunctorOfCommGrpFunctor (H : CommGrp 𝒞 ⥤ Type v) [PreservesFiniteProducts H] :
    CommGrp 𝒞 ⥤ CommGrpCat.{v} :=
  letI : BraidedCategory (CommGrp 𝒞) := .ofCartesianMonoidalCategory
  commGrpToCommGrpCommGrp ⋙ commGrpFunctorOfPreservesFiniteProducts H

/-- The induced `CommGroup` structure on `H.obj A` for a finite-product-preserving functor
`H : CommGrp 𝒞 ⥤ Type v`. -/
@[expose, instance_reducible]
def commGroupOfCommGrpFunctor (H : CommGrp 𝒞 ⥤ Type v) [PreservesFiniteProducts H]
    (A : CommGrp 𝒞) : CommGroup (H.obj A) :=
  letI : BraidedCategory (CommGrp 𝒞) := .ofCartesianMonoidalCategory
  commGroupOfPreservesFiniteProducts H (commGrpToCommGrpCommGrp.obj A)

/-- The induced `AddCommGroup` structure on `Additive (H.obj A)`. -/
@[expose, instance_reducible]
def addCommGroupOfCommGrpFunctor (H : CommGrp 𝒞 ⥤ Type v) [PreservesFiniteProducts H]
    (A : CommGrp 𝒞) : AddCommGroup (Additive (H.obj A)) :=
  letI := commGroupOfCommGrpFunctor H A
  inferInstance

/-- The underlying type of `(commGrpFunctorOfCommGrpFunctor H).obj A` is definitionally `H.obj A`. -/
@[simp]
theorem commGrpFunctorOfCommGrpFunctor_obj_carrier (H : CommGrp 𝒞 ⥤ Type v)
    [PreservesFiniteProducts H] (A : CommGrp 𝒞) :
    ((commGrpFunctorOfCommGrpFunctor H).obj A : Type v) = H.obj A :=
  rfl

/-- Explicit multiplication formula for `commGroupOfCommGrpFunctor`: `x * y` is induced directly by
the multiplication morphism `A ⊗ A ⟶ A` in `CommGrp 𝒞`. -/
theorem commGroupOfCommGrpFunctor_mul (H : CommGrp 𝒞 ⥤ Type v) [PreservesFiniteProducts H]
    (A : CommGrp 𝒞) (x y : H.obj A) :
    letI : CommGroup (H.obj A) := commGroupOfCommGrpFunctor H A
    letI : H.Monoidal := Functor.Monoidal.ofChosenFiniteProducts H
    x * y = H.map (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
      (Functor.LaxMonoidal.μ H A A (x, y)) :=
  rfl

/-- The forgetful functor `CommGrp.forget₂Grp 𝒞 : CommGrp 𝒞 ⥤ Grp 𝒞` preserves finite products
(products in `CommGrp 𝒞` are computed in `Grp 𝒞`). -/
theorem preservesFiniteProducts_commGrpForget₂Grp :
    PreservesFiniteProducts (CommGrp.forget₂Grp 𝒞) := by
  have : PreservesLimit (Functor.empty.{0} (CommGrp 𝒞)) (CommGrp.forget₂Grp 𝒞) :=
    preservesLimit_of_preserves_limit_cone
      (CartesianMonoidalCategory.isTerminalTensorUnit (C := CommGrp 𝒞))
      ((Limits.isLimitMapConeEmptyConeEquiv (CommGrp.forget₂Grp 𝒞) (𝟙_ (CommGrp 𝒞))).symm
        (CartesianMonoidalCategory.isTerminalTensorUnit (C := Grp 𝒞)))
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (CommGrp.forget₂Grp 𝒞) :=
    ⟨fun {K} ↦ preservesLimit_of_iso_diagram (CommGrp.forget₂Grp 𝒞)
      (Functor.emptyExt (Functor.empty.{0} (CommGrp 𝒞)) K)⟩
  have : PreservesLimitsOfShape (Discrete WalkingPair) (CommGrp.forget₂Grp 𝒞) := by
    refine ⟨fun {K} ↦ ?_⟩
    let X : CommGrp 𝒞 := K.obj ⟨WalkingPair.left⟩
    let Y : CommGrp 𝒞 := K.obj ⟨WalkingPair.right⟩
    let eK : pair X Y ≅ K := Discrete.natIso fun ⟨j⟩ ↦ by cases j <;> exact Iso.refl _
    suffices PreservesLimit (pair X Y) (CommGrp.forget₂Grp 𝒞) from
      preservesLimit_of_iso_diagram (CommGrp.forget₂Grp 𝒞) eK
    refine preservesLimit_of_preserves_limit_cone
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y) ?_
    refine Limits.isLimitMapConeBinaryFanEquiv (CommGrp.forget₂Grp 𝒞) (fst X Y) (snd X Y) |>.symm ?_
    exact CartesianMonoidalCategory.tensorProductIsBinaryProduct X.toGrp Y.toGrp
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal (CommGrp.forget₂Grp 𝒞)

end GroupTransport

/-! #### HTT Remark 7.2.2.15 — Unconditional degree-0 cohomology and degree-1 nonabelian cohomology -/

section Remark_7_2_2_15

variable {X : SSet.{u + 1}}

/-- **HTT Remark 7.2.2.15 (degree 0, sheaves of sets).** For any quasicategory `X` and vertex
`t : X _⦋0⦌` (taken to be a final vertex of `X` to recover `H⁰(X; -)`), the functor
`Disc(X) ⥤ Type (u + 1)` defined on a discrete object `E` by `π₀ (rightMappingSpace t E)`. -/
@[expose] def cohomologyZeroFunctor [X.Quasicategory] (t : X _⦋0⦌) :
    discreteObjectsCategory X ⥤ Type (u + 1) :=
  piZeroMappingFunctor t
    (fun E ↦ (truncatedObjects 0 X).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))
    (discreteObjectsInclusion X)
    (fun E ↦ by
      change (mapHomotopyCategory (truncatedObjects 0 X).ι).obj E = _
      rw [← HomotopyCategory.objEquiv.symm_apply_apply E]
      rfl)

/-- For every `∞`-topos `X`, `cohomologyZeroFunctor t` preserves all finite products. -/
theorem preservesFiniteProducts_cohomologyZeroFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    (t : X _⦋0⦌) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (cohomologyZeroFunctor t) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX
  exact preservesFiniteProducts_piZeroMappingFunctor t _ _ _

/-- **HTT Remark 7.2.2.15 (degree 0, sheaves of pointed sets).** For any `∞`-topos `X` and vertex
`t : X _⦋0⦌` (taken final to recover `H⁰(X; -)`), `π₀ (rightMappingSpace t E)` on a pointed object
`E : Under (⊤_ (Disc X))` carries a canonical distinguished basepoint, defining a functor
`Under (⊤_ (Disc X)) ⥤ Pointed.{u + 1}`. -/
@[expose] def cohomologyZeroPointedFunctor (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌)
    [HasFiniteProducts (discreteObjectsCategory X)] :
    Under (⊤_ (discreteObjectsCategory X)) ⥤ Pointed.{u + 1} :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologyZeroFunctor t) :=
    preservesFiniteProducts_cohomologyZeroFunctor hX t
  let eTerm : (cohomologyZeroFunctor t).obj (⊤_ (discreteObjectsCategory X)) ≅
      ⊤_ (Type (u + 1)) :=
    PreservesTerminal.iso (cohomologyZeroFunctor t)
  let base : (cohomologyZeroFunctor t).obj (⊤_ (discreteObjectsCategory X)) :=
    eTerm.inv ((Limits.Types.terminalIso.{u + 1}).inv PUnit.unit)
  { obj := fun E ↦ Pointed.of ((cohomologyZeroFunctor t).map E.hom base)
    map := fun {E E'} f ↦
      { toFun := (cohomologyZeroFunctor t).map f.right
        map_point := by
          change (cohomologyZeroFunctor t).map f.right ((cohomologyZeroFunctor t).map E.hom base) =
            (cohomologyZeroFunctor t).map E'.hom base
          rw [← Functor.map_comp_apply, Under.w f] }
    map_id := fun E ↦
      Pointed.Hom.ext (funext fun x ↦ by
        change (cohomologyZeroFunctor t).map (𝟙 E.right) x = x
        rw [(cohomologyZeroFunctor t).map_id]
        rfl)
    map_comp := fun f g ↦
      Pointed.Hom.ext (funext fun x ↦ by
        change (cohomologyZeroFunctor t).map (f.right ≫ g.right) x =
          (cohomologyZeroFunctor t).map g.right ((cohomologyZeroFunctor t).map f.right x)
        rw [Functor.map_comp_apply]) }

/-- The underlying type of `(cohomologyZeroPointedFunctor hX t).obj E` is definitionally
`(cohomologyZeroFunctor t).obj E.right`. -/
@[simp]
theorem cohomologyZeroPointedFunctor_obj_X (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌)
    [HasFiniteProducts (discreteObjectsCategory X)]
    (E : Under (⊤_ (discreteObjectsCategory X))) :
    ((cohomologyZeroPointedFunctor hX t).obj E : Type (u + 1)) =
      letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
      (cohomologyZeroFunctor t).obj E.right :=
  rfl

/-- **HTT Remark 7.2.2.15 (degree 0, nonabelian groups).** Unconditional degree-0
cohomology upgrades to `Grp (Disc X) ⥤ GrpCat` for every `∞`-topos `X`. -/
@[expose] def cohomologyZeroGrpFunctor (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] :
    Grp (discreteObjectsCategory X) ⥤ GrpCat.{u + 1} :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologyZeroFunctor t) :=
    preservesFiniteProducts_cohomologyZeroFunctor hX t
  grpFunctorOfPreservesFiniteProducts (cohomologyZeroFunctor t)

/-- Unconditional degree-0 cohomology functor into `CommGrpCat` for every `∞`-topos `X`. -/
@[expose] def cohomologyZeroCommGrpFunctor (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] :
    CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1} :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologyZeroFunctor t) :=
    preservesFiniteProducts_cohomologyZeroFunctor hX t
  commGrpFunctorOfPreservesFiniteProducts (cohomologyZeroFunctor t)

/-- Underlying target object `K(A, n) ∈ X _⦋0⦌` of a classifying map `K : N(𝒜) ⟶ EM_n(X)`. -/
abbrev classifyingTargetObj {𝒜 : Type (u + 1)} [SmallCategory 𝒜] {n : ℕ}
    (K : nerve 𝒜 ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1})) (A : 𝒜) : X _⦋0⦌ :=
  (K ≫ eilenbergMacLaneObjectsTarget X n).app (op ⦋0⦌) (nerveVertex A)

/-- **Cohomology set functor for any coefficient category `𝒜`, vertex `t : X _⦋0⦌`, and simplicial
map `K : N(𝒜) ⟶ EM_n(X)`.** On objects, it evaluates `π₀ (rightMappingSpace t (KObj K A))`. This
recovers the printed `H^n(X; A)` when `t` is a final vertex of `X` and `K` is a homotopy inverse to
`π_n` from Proposition 7.2.2.12 (composing `K` with an autoequivalence of `𝒜` changes the functor). -/
@[expose] def cohomologySetFunctor [X.Quasicategory] {𝒜 : Type (u + 1)} [SmallCategory 𝒜] {n : ℕ}
    (K : nerve 𝒜 ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1})) (t : X _⦋0⦌) :
    𝒜 ⥤ Type (u + 1) :=
  piZeroMappingFunctor t
    (classifyingTargetObj K)
    (homotopyCategoryFunctor (K ≫ eilenbergMacLaneObjectsTarget X n))
    (fun A ↦ homotopyCategoryFunctor_obj (K ≫ eilenbergMacLaneObjectsTarget X n) A)

/-- **HTT Remark 7.2.2.16 (finite-product preservation of `H^n(X; -)`).** Whenever
`K : N(𝒜) ⟶ EM_n(X)` is a categorical equivalence, the cohomology functor
`cohomologySetFunctor K t : 𝒜 ⥤ Type (u + 1)` preserves all finite products. -/
theorem preservesFiniteProducts_cohomologySetFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    {𝒜 : Type (u + 1)} [SmallCategory 𝒜] {n : ℕ}
    {K : nerve 𝒜 ⟶ (eilenbergMacLaneObjects X n : SSet.{u + 1})}
    (hK : SimplicialMap.IsCategoricalEquivalence K) (t : X _⦋0⦌) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    PreservesFiniteProducts (cohomologySetFunctor K t) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  have : PreservesFiniteProducts
      (homotopyCategoryFunctor (K ≫ eilenbergMacLaneObjectsTarget X n)) :=
    preservesFiniteProducts_eilenbergMacLaneTargetFunctor hX n hK
  exact preservesFiniteProducts_piZeroMappingFunctor t _ _ _

/-- **HTT Remark 7.2.2.15 (degree-1 nonabelian cohomology).** Given any categorical equivalence
`K₁ : N(Grp (Disc X)) ⟶ EM_1(X)` and any vertex `t : X _⦋0⦌`, the set
`π₀ (rightMappingSpace t (classifyingTargetObj K₁ G))` carries a canonical distinguished basepoint,
defining a functor `Grp (Disc X) ⥤ Pointed.{u + 1}`. This recovers the printed nonabelian
`H¹(X; G)` when `t` is final and `K₁` is homotopy inverse to `π₁` from Proposition 7.2.2.12(2)
(composing `K₁` with an autoequivalence of `Grp (Disc X)` changes the functor). -/
@[expose] def cohomologyOneNonabelianFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K₁ : nerve (Grp (discreteObjectsCategory X)) ⟶ (eilenbergMacLaneObjects X 1 : SSet.{u + 1}))
    (hK₁ : SimplicialMap.IsCategoricalEquivalence K₁)
    (t : X _⦋0⦌) :
    Grp (discreteObjectsCategory X) ⥤ Pointed.{u + 1} :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologySetFunctor K₁ t) :=
    preservesFiniteProducts_cohomologySetFunctor hX hK₁ t
  let eTerm : (cohomologySetFunctor K₁ t).obj (𝟙_ (Grp (discreteObjectsCategory X))) ≅
      ⊤_ (Type (u + 1)) :=
    (cohomologySetFunctor K₁ t).mapIso
      (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal) ≪≫
      PreservesTerminal.iso (cohomologySetFunctor K₁ t)
  let base : (cohomologySetFunctor K₁ t).obj (𝟙_ (Grp (discreteObjectsCategory X))) :=
    eTerm.inv ((Limits.Types.terminalIso.{u + 1}).inv PUnit.unit)
  { obj := fun G ↦
      Pointed.of ((cohomologySetFunctor K₁ t).map (Grp.homMk η[G.X]) base)
    map := fun {G H} f ↦
      { toFun := (cohomologySetFunctor K₁ t).map f
        map_point := by
          change (cohomologySetFunctor K₁ t).map f
              ((cohomologySetFunctor K₁ t).map (Grp.homMk η[G.X]) base) =
            (cohomologySetFunctor K₁ t).map (Grp.homMk η[H.X]) base
          rw [← Functor.map_comp_apply]
          have hw : (Grp.homMk η[G.X] : 𝟙_ (Grp (discreteObjectsCategory X)) ⟶ G) ≫ f =
              Grp.homMk η[H.X] := by
            ext
            exact IsMonHom.one_hom f.hom.hom
          rw [hw] }
    map_id := fun G ↦
      Pointed.Hom.ext (funext fun x ↦ by
        change (cohomologySetFunctor K₁ t).map (𝟙 G) x = x
        rw [(cohomologySetFunctor K₁ t).map_id]
        rfl)
    map_comp := fun f g ↦
      Pointed.Hom.ext (funext fun x ↦ by
        change (cohomologySetFunctor K₁ t).map (f ≫ g) x =
          (cohomologySetFunctor K₁ t).map g ((cohomologySetFunctor K₁ t).map f x)
        rw [Functor.map_comp_apply]) }

set_option backward.isDefEq.respectTransparency false in
/-- For a degree-1 classifying equivalence `K₁`, the distinguished basepoint of `H¹(X; G)` given by
the trivial group homomorphism `1 ⟶ G` agrees with the homotopy class of the Eilenberg-MacLane
pointing `p_G : 1_X ⟶ K(G, 1)` (transported along the unique isomorphism `t ≅ src(p_G)` of final
vertices). -/
theorem cohomologyOneNonabelianFunctor_point_eq_basepoint (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K₁ : nerve (Grp (discreteObjectsCategory X)) ⟶ (eilenbergMacLaneObjects X 1 : SSet.{u + 1}))
    (hK₁ : SimplicialMap.IsCategoricalEquivalence K₁)
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (G : Grp (discreteObjectsCategory X)) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    let pG := (K₁ ≫ (eilenbergMacLaneObjects X 1).ι).app (op ⦋0⦌) (nerveVertex G)
    let sG := (arrowEndpoint X 0).app (op ⦋0⦌) pG
    have hsG : IsFinal X sG :=
      (isEilenbergMacLaneObject_iff.1
        (mem_eilenbergMacLaneObjects_iff.1 (K₁.app (op ⦋0⦌) (nerveVertex G)).property)).1
    let eFinal : HomotopyCategory.mk t ≅ HomotopyCategory.mk sG :=
      ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
        ((SimplicialMap.isHFinal_iff_isFinal sG).2 hsG).isTerminal_homotopyCategory.some
    rightMappingComponentsEquiv t (classifyingTargetObj K₁ G)
        ((cohomologyOneNonabelianFunctor hX K₁ hK₁ t).obj G).point =
      eFinal.hom ≫
        homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge pG) := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let u1 := (K₁ ≫ (eilenbergMacLaneObjects X 1).ι).app (op ⦋0⦌)
    (nerveVertex (𝟙_ (Grp (discreteObjectsCategory X))))
  let x1 := classifyingTargetObj K₁ (𝟙_ (Grp (discreteObjectsCategory X)))
  have hx1_term : Nonempty (IsTerminal (HomotopyCategory.mk x1)) := by
    have : PreservesFiniteProducts
        (homotopyCategoryFunctor (K₁ ≫ eilenbergMacLaneObjectsTarget X 1)) :=
      preservesFiniteProducts_eilenbergMacLaneTargetFunctor hX 1 hK₁
    have hlim : IsLimit
        ((homotopyCategoryFunctor (K₁ ≫ eilenbergMacLaneObjectsTarget X 1)).mapCone
          (asEmptyCone (𝟙_ (Grp (discreteObjectsCategory X))))) :=
      isLimitOfPreserves (homotopyCategoryFunctor (K₁ ≫ eilenbergMacLaneObjectsTarget X 1))
        CartesianMonoidalCategory.isTerminalTensorUnit
    exact ⟨IsTerminal.ofIso
      ((Limits.isLimitMapConeEmptyConeEquiv
        (homotopyCategoryFunctor (K₁ ≫ eilenbergMacLaneObjectsTarget X 1))
        (𝟙_ (Grp (discreteObjectsCategory X)))) hlim)
      (eqToIso (homotopyCategoryFunctor_obj (K₁ ≫ eilenbergMacLaneObjectsTarget X 1)
        (𝟙_ (Grp (discreteObjectsCategory X)))))⟩
  obtain ⟨hx1⟩ := hx1_term
  let arrowEdge := (nerveEdge (Grp.homMk η[G.X] :
    𝟙_ (Grp (discreteObjectsCategory X)) ⟶ G)).map (K₁ ≫ (eilenbergMacLaneObjects X 1).ι)
  have hsq := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
    (homMk arrowEdge)
  have : PreservesFiniteProducts (cohomologySetFunctor K₁ t) :=
    preservesFiniteProducts_cohomologySetFunctor hX hK₁ t
  let base : (cohomologySetFunctor K₁ t).obj (𝟙_ (Grp (discreteObjectsCategory X))) :=
    ((cohomologySetFunctor K₁ t).mapIso
      (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal) ≪≫
      PreservesTerminal.iso (cohomologySetFunctor K₁ t)).inv
        ((Limits.Types.terminalIso.{u + 1}).inv PUnit.unit)
  have hlhs :
      rightMappingComponentsEquiv t (classifyingTargetObj K₁ G)
        ((cohomologyOneNonabelianFunctor hX K₁ hK₁ t).obj G).point =
      rightMappingComponentsEquiv t x1 base ≫
        (homotopyCategoryFunctor (K₁ ≫ eilenbergMacLaneObjectsTarget X 1)).map (Grp.homMk η[G.X]) := by
    change rightMappingComponentsEquiv t (classifyingTargetObj K₁ G)
      ((rightMappingComponentsEquiv t (classifyingTargetObj K₁ G)).symm _) = _
    rw [Equiv.apply_symm_apply]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [hlhs]
  let s1 := (arrowEndpoint X 0).app (op ⦋0⦌) u1
  have hs1 : IsFinal X s1 :=
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1
      (K₁.app (op ⦋0⦌) (nerveVertex (𝟙_ (Grp (discreteObjectsCategory X))))).property)).1
  let e1 : HomotopyCategory.mk t ≅ HomotopyCategory.mk s1 :=
    ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory.some.uniqueUpToIso
      ((SimplicialMap.isHFinal_iff_isFinal s1).2 hs1).isTerminal_homotopyCategory.some
  have hbase_eq :
      rightMappingComponentsEquiv t x1 base =
      e1.hom ≫ homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge u1) :=
    hx1.hom_ext _ _
  rw [hbase_eq, Category.assoc]
  have htgt :
      (homotopyCategoryFunctor (K₁ ≫ eilenbergMacLaneObjectsTarget X 1)).map (Grp.homMk η[G.X]) =
      (mapHomotopyCategory (arrowEndpoint X 1)).map (homMk arrowEdge) := by
    rw [homotopyCategoryFunctor_map, mapHomotopyCategory_map_homMk]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [htgt]
  have hsq' : homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge u1) ≫
      (mapHomotopyCategory (arrowEndpoint X 1)).map (homMk arrowEdge) =
      (mapHomotopyCategory (arrowEndpoint X 0)).map (homMk arrowEdge) ≫
      homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge
        ((K₁ ≫ (eilenbergMacLaneObjects X 1).ι).app (op ⦋0⦌) (nerveVertex G))) :=
    hsq.symm
  rw [hsq', ← Category.assoc]
  congr 1
  let pG := (K₁ ≫ (eilenbergMacLaneObjects X 1).ι).app (op ⦋0⦌) (nerveVertex G)
  let sG := (arrowEndpoint X 0).app (op ⦋0⦌) pG
  have hsG : IsFinal X sG :=
    (isEilenbergMacLaneObject_iff.1
      (mem_eilenbergMacLaneObjects_iff.1 (K₁.app (op ⦋0⦌) (nerveVertex G)).property)).1
  exact ((SimplicialMap.isHFinal_iff_isFinal sG).2 hsG).isTerminal_homotopyCategory.some.hom_ext _ _

end Remark_7_2_2_15

/-! #### HTT Remark 7.2.2.16 — Induced commutative group structure on `H^n(X; A)` -/

section Remark_7_2_2_16

variable {X : SSet.{u + 1}}

/-- **HTT Remark 7.2.2.16 (cohomology group functor).** Given an `∞`-topos `X`, a degree `n : ℕ`,
any vertex `t : X _⦋0⦌`, and any categorical equivalence `K : N(CommGrp (Disc X)) ⟶ EM_n(X)`, the
functor `A ↦ π₀ (rightMappingSpace t (classifyingTargetObj K A))` canonically lifts to a functor
`CommGrp (Disc X) ⥤ CommGrpCat.{u + 1}` whose commutative group structure is induced by the
multiplication map `A × A ⟶ A`. Note that Proposition 7.2.2.12 supplies such a `K` on
`CommGrp (Disc X)` specifically for `n ≥ 2` (for `n = 1` use `cohomologyOneAbelianFunctor`, and for
`n = 0` use `cohomologyZeroCommGrpFunctor`), and the result agrees with the printed `H^n(X; A)`
only when `t` is final and `K` is homotopy inverse to `π_n` (composing `K` with an autoequivalence
of `CommGrp (Disc X)` changes the functor). -/
@[expose] def cohomologyCommGrpFunctor (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K : nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1}))
    (hK : SimplicialMap.IsCategoricalEquivalence K)
    (t : X _⦋0⦌) :
    CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1} :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologySetFunctor K t) :=
    preservesFiniteProducts_cohomologySetFunctor hX hK t
  commGrpFunctorOfCommGrpFunctor (cohomologySetFunctor K t)

/-- The canonical `CommGroup` structure on `H^n(X; A) = π₀ (rightMappingSpace t (K(A, n)))`. -/
@[expose, instance_reducible]
def cohomologyCommGroup (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K : nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1}))
    (hK : SimplicialMap.IsCategoricalEquivalence K)
    (t : X _⦋0⦌)
    (A : CommGrp (discreteObjectsCategory X)) :
    CommGroup (π₀ (HigherToposTheory.rightMappingSpace t (classifyingTargetObj K A))) :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologySetFunctor K t) :=
    preservesFiniteProducts_cohomologySetFunctor hX hK t
  commGroupOfCommGrpFunctor (cohomologySetFunctor K t) A

/-- The canonical `AddCommGroup` structure on `Additive (H^n(X; A))`. -/
@[expose, instance_reducible]
def cohomologyAddCommGroup (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K : nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1}))
    (hK : SimplicialMap.IsCategoricalEquivalence K)
    (t : X _⦋0⦌)
    (A : CommGrp (discreteObjectsCategory X)) :
    AddCommGroup (Additive (π₀ (HigherToposTheory.rightMappingSpace t (classifyingTargetObj K A)))) :=
  letI := cohomologyCommGroup hX n K hK t A
  inferInstance

/-- **HTT Remark 7.2.2.16 (explicit multiplication formula).** The commutative group operation on
`H^n(X; A)` is literally induced by the multiplication morphism `A × A ⟶ A` of `A` in
`CommGrp (Disc X)`. -/
theorem cohomologyCommGroup_mul (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K : nerve (CommGrp (discreteObjectsCategory X)) ⟶
      (eilenbergMacLaneObjects X n : SSet.{u + 1}))
    (hK : SimplicialMap.IsCategoricalEquivalence K)
    (t : X _⦋0⦌)
    (A : CommGrp (discreteObjectsCategory X))
    (x y : π₀ (HigherToposTheory.rightMappingSpace t (classifyingTargetObj K A))) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    haveI : PreservesFiniteProducts (cohomologySetFunctor K t) :=
      preservesFiniteProducts_cohomologySetFunctor hX hK t
    letI : (cohomologySetFunctor K t).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts (cohomologySetFunctor K t)
    letI : CommGroup (π₀ (HigherToposTheory.rightMappingSpace t (classifyingTargetObj K A))) :=
      cohomologyCommGroup hX n K hK t A
    x * y = (cohomologySetFunctor K t).map (@MonObj.mul _ _ _ A (commGrpGrpObj A).toMonObj)
      (Functor.LaxMonoidal.μ (cohomologySetFunctor K t) A A (x, y)) :=
  rfl

/-- Restricting degree-1 nonabelian cohomology `H¹(X; G)` along `CommGrp.forget₂Grp` endows
`H¹(X; A)` for an abelian group object `A` with a canonical `CommGroup` structure, natural in `A`. -/
@[expose] def cohomologyOneAbelianFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (K₁ : nerve (Grp (discreteObjectsCategory X)) ⟶ (eilenbergMacLaneObjects X 1 : SSet.{u + 1}))
    (hK₁ : SimplicialMap.IsCategoricalEquivalence K₁)
    (t : X _⦋0⦌) :
    CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1} :=
  letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
  haveI : PreservesFiniteProducts (cohomologySetFunctor K₁ t) :=
    preservesFiniteProducts_cohomologySetFunctor hX hK₁ t
  haveI : PreservesFiniteProducts (CommGrp.forget₂Grp (discreteObjectsCategory X)) :=
    preservesFiniteProducts_commGrpForget₂Grp
  haveI : PreservesFiniteProducts
      (CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ cohomologySetFunctor K₁ t) :=
    ⟨fun _ ↦ inferInstance⟩
  commGrpFunctorOfCommGrpFunctor
    (CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ cohomologySetFunctor K₁ t)

end Remark_7_2_2_16

end CohomologyFunctors

end

end HigherToposTheory.CohomologyProductFunctoriality
