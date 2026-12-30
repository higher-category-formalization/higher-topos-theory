module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
public import HigherToposTheory.Chapter2.LowKanTruncation
public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter6.SliceProducts
public import HigherToposTheory.Chapter7.ContractibleFiberSummands
public import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
public import HigherToposTheory.Chapter7.PointedGroupEMDefinition
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
public import LeanFormalizations.Quasicategories.WeakContractibility

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter6.ConnectiveProductMorphisms
import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.TCompleteness
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter2.LeftMappingSpaces
import all HigherToposTheory.Chapter2.UndercategoryFibers
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter7.PointedObjects
import all HigherToposTheory.Chapter7.PointedGroupEMDefinition

/-!
# Mapping spaces into banded `n`-gerbes (HTT Lemma 7.2.2.24)

This module extends the homotopy-theoretic reduction of
[HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed pp. 732–733) in
`HigherToposTheory.Chapter7.ContractibleFiberSummands` to the genuine `∞`-topos, Eilenberg–MacLane,
gerbe, and slice-homotopy-group setting of the printed lemma:

1. **Section 1 (`DiscreteComponents`)** — unconditional simplicial-homotopy lemmas:
   `mapπ₀` invariance under simplicial homotopy, contractibility of every path component of a
   `0`-truncated Kan complex (`rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero`),
   `0`-truncation of `leftMappingSpace` in `nerve G`, and naturality of
   `leftMappingSpaceComponentsEquiv`.
2. **Section 2 (`UndercategoryToEM`)**:
   connects `X_{1/}` to `X_*` via HTT Lemma 7.2.2.8 (`arrowUndercategoryToPointed`), embeds
   `EM_n(X) ⊆ X_*` fully faithfully, deduces from any categorical equivalence
   `F : EM_n(X) ⟶ N(G)` that every undercategory mapping space `Map_{X_{1/}}(u, g)` is
   `0`-truncated with contractible components, proves strict compatibility of HTT Lemma 5.5.5.12
   with target evaluation (`precompositionFiberIso_inv_terminalComparison_eq_leftMappingSpaceMap`),
   and discharges the homotopy-theoretic criterion of `ContractibleFiberSummands`
   (`rlp_monomorphisms_summandPrecompositionMap_of_emEquiv`).
3. **Section 3 (`ConnectivityRigidity`)** — for all `n = m + 1 ≥ 1`:
   every `(m + 1)`-gerbe `K` is `1`-connective (`isNConnectiveObject_one_of_isGerbe_succ`), so
   `π₂ : K × A ⟶ A` is `1`-connective (`isNConnective_one_snd_of_isNConnectiveObject_one`) and
   induces a canonical bijection `Hom_{h(X_{/K})}(K × A, K × B) ≃ Hom_{hX}(A, B)`
   (`constantSliceHomEquiv`), yielding endomorphism rigidity
   `α = 𝟙 (K × A) ↔ constantSliceHomEquiv α = 𝟙 A` (`constantSliceEnd_eq_id_iff`) even for `n = 1`.
4. **Section 4 (`BandedGerbeLemma`)** — HTT Lemma 7.2.2.24 relative to Proposition 7.2.2.12 plus
   an unformalized banding compatibility (`classifyingIso_g`, `inducedSliceEnd`, `pullback_compat`)
   packaged in `BandedGerbeEMInput`, with specializations to `Grp(Disc(X))` (`n = 1`) and
   `CommGrp(Disc(X))` (`n = m + 2 ≥ 2`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.PointedGroupEMDefinition
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal IsWeaklyContractible arrowEndpoint arrowVertexOfEdge
    componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiber cylinderMappingFiberComponentsEquiv
    cylinderMappingFiberComponentsEquiv_naturality cylinderMappingFiberMap
    cylinderMappingFiber_kanComplex hasSimplicialHomotopyInverse_componentSubcomplexMap
    hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    isIso_toKanHomotopyCategory_map_iff_of_kan
    isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    isWeaklyContractible_iff_rlp_monomorphisms leftMappingKan leftMappingSpace
    leftMappingSpaceHomEquiv leftMappingSpaceMap leftMappingSpaceMap_comp
    leftMappingSpaceMap_homEquiv leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_naturality leftMappingSpace_kanComplex rightLeftMappingIso
    rightMappingSpace toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.BandedGerbeMappingSpaces

noncomputable section

/-! ## Section 1: Homotopy discreteness, contractible components, and `π₀` of left mapping spaces -/

section DiscreteComponents

/-- Simplicially homotopic maps induce the same map on `π₀`. -/
theorem mapπ₀_eq_of_homotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    mapπ₀ f = mapπ₀ g := by
  funext c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk, mapπ₀_mk]
  let e : (Δ[1] : SSet.{u}) ⟶ B :=
    CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
  apply π₀.sound
  refine Edge.mk (SSet.yonedaEquiv e) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫
        CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) =
        SSet.const x ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h)) = _
    rw [← Category.assoc, h0, Category.assoc, H.h₀, SSet.const_comp, SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫
        CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) =
        SSet.const x ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h)) = _
    rw [← Category.assoc, h1, Category.assoc, H.h₁, SSet.const_comp, SSet.yonedaEquiv_const]

/-- A simplicial homotopy equivalence induces a bijection on `π₀`. -/
theorem bijective_mapπ₀_of_hasSimplicialHomotopyInverse {A B : SSet.{u}}
    {f : A ⟶ B} (hf : HasSimplicialHomotopyInverse f) :
    Function.Bijective (mapπ₀ f) := by
  obtain ⟨g, ⟨H⟩, ⟨K⟩⟩ := hf
  have hfg : Function.LeftInverse (mapπ₀ g) (mapπ₀ f) := fun c ↦ by
    rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H, mapπ₀_id_apply]
  have hgf : Function.RightInverse (mapπ₀ g) (mapπ₀ f) := fun c ↦ by
    rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy K, mapπ₀_id_apply]
  exact ⟨hfg.injective, hgf.surjective⟩

/-- `π₀.mk` on a constant simplicial set is injective. -/
private theorem piZero_mk_const_injective (A : Type u) :
    Function.Injective (π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj A)) := by
  intro a b hab
  let F : π₀ ((Functor.const SimplexCategoryᵒᵖ).obj A) → A :=
    π₀.lift (fun (x : ((Functor.const SimplexCategoryᵒᵖ).obj A) _⦋0⦌) ↦ (x : A))
      (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)
  exact congrArg F hab

/-- A single-component subcomplex of a constant simplicial set is isomorphic to `Δ[0]`. -/
def componentSubcomplexConstSingletonIso (A : Type u) (c : A) :
    (componentSubcomplex (X := (Functor.const SimplexCategoryᵒᵖ).obj A)
      (· = π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj A) c) : SSet.{u}) ≅
      (Δ[0] : SSet.{u}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := Subcomplex.lift (SSet.const (Y := (Functor.const SimplexCategoryᵒᵖ).obj A) c) (by
    rintro ⟨⟨n⟩⟩ _ ⟨_, rfl⟩ v
    rfl)
  hom_inv_id := by
    apply (cancel_mono (componentSubcomplex _).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    have hx : π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj A) x.val =
        π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj A) c :=
      x.property (⦋0⦌.const ⦋n⦌ 0)
    exact (piZero_mk_const_injective A hx).symm
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Every path component of a `0`-truncated Kan complex is contractible (lifts against all
monomorphisms). -/
theorem rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero
    {K : SSet.{u}} [K.KanComplex] (hK : IsHomotopyTruncated 0 K) (c : π₀ K) :
    (monomorphisms SSet.{u}).rlp (terminal.from (componentSubcomplex (· = c) : SSet.{u})) := by
  let : (componentSubcomplex (· = c) : SSet.{u}).KanComplex := componentSubcomplex_kanComplex _
  rw [← isWeaklyContractible_iff_rlp_monomorphisms]
  let L : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (π₀ K)
  let : L.KanComplex := kanComplex_const (π₀ K)
  have hL : HasSimplicialHomotopyInverse (componentLabel K) :=
    isHomotopyTruncated_zero_iff_componentLabel.1 hK
  have hpi : ∀ d : π₀ K, mapπ₀ (componentLabel K) d = π₀.mk (X := L) d := by
    intro d
    obtain ⟨x, rfl⟩ := π₀.mk_surjective d
    rw [mapπ₀_mk]
    change π₀.mk (X := L) (π₀.mk (K.map (⦋0⦌.const ⦋0⦌ 0).op x)) = π₀.mk (X := L) (π₀.mk x)
    simp [SimplexCategory.const_eq_id]
  have hpred : ∀ d : π₀ K, d = c ↔ mapπ₀ (componentLabel K) d = π₀.mk (X := L) c := by
    intro d
    rw [hpi d]
    exact ⟨fun h ↦ congrArg _ h, fun h ↦ piZero_mk_const_injective (π₀ K) h⟩
  have hcomp : HasSimplicialHomotopyInverse
      (componentSubcomplexMap (componentLabel K) (· = c) (· = π₀.mk (X := L) c)
        (fun d ↦ (hpred d).1)) :=
    hasSimplicialHomotopyInverse_componentSubcomplexMap (componentLabel K) _ _ hpred hL
  let : (componentSubcomplex (X := L) (· = π₀.mk (X := L) c) : SSet.{u}).KanComplex :=
    componentSubcomplex_kanComplex _
  have hiso : IsIso (toKanHomotopyCategory.map
      (componentSubcomplexMap (componentLabel K) (· = c) (· = π₀.mk (X := L) c)
        (fun d ↦ (hpred d).1))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hcomp
  rw [isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map _ hiso]
  have hpt := componentSubcomplexConstSingletonIso (π₀ K) c
  rw [isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map hpt.hom inferInstance]
  change IsIso (toKanHomotopyCategory.map (terminal.from (Δ[0] : SSet.{u})))
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from (Δ[0] : SSet.{u}) = e.hom from terminal.hom_ext _ _]
  infer_instance

/-- Every left mapping space in the nerve of an ordinary category is `0`-truncated. -/
theorem isHomotopyTruncated_zero_leftMappingSpace_nerve {G : Type u} [Category.{v} G]
    (a b : (nerve G) _⦋0⦌) :
    IsHomotopyTruncated 0 (leftMappingSpace a b) := by
  have h1 : ∀ x y : (nerve G) _⦋0⦌,
      IsHomotopyTruncated ((1 : ℤ) - 1) (HigherToposTheory.rightMappingSpace x y) := by
    have hT := tfae_categoricalEquivalence_isNCategory (C := nerve G) (n := 1) (by omega)
    have h2 : ∃ (D : SSet.{max u v}) (f : D ⟶ nerve G),
        IsNCategory 1 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
      ⟨nerve G, 𝟙 (nerve G), isNCategory_one_nerve G,
        SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 (nerve G))⟩
    exact (hT.out 2 3).1 h2
  have hR_book : IsHomotopyTruncated 0 (HigherToposTheory.rightMappingSpace a b) := by
    simpa only [sub_self] using h1 a b
  let : (HigherToposTheory.rightMappingSpace a b).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex a b
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let : (leftMappingSpace a b).KanComplex := leftMappingSpace_kanComplex a b
  let : (cylinderMappingFiber a b).KanComplex := cylinderMappingFiber_kanComplex a b
  have hR : IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace a b) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      ((isIso_toKanHomotopyCategory_map_iff_of_kan (rightMappingSpaceIso a b).hom).1
        inferInstance) 0).1 hR_book
  have hinv : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber a b) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
      a b
  have hinvL : HasSimplicialHomotopyInverse (leftMappingSpaceToCylinderFiber a b) :=
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a b
  have hCyl : IsHomotopyTruncated 0 (cylinderMappingFiber a b) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hinv 0).1 hR
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hinvL 0).2 hCyl

/-- Canonical bijection `π₀ (leftMappingSpace x y) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)`
for any quasicategory `C`, mediated by `leftMappingSpaceToCylinderFiber`. -/
def leftMappingSpaceComponentsEquiv {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) :
    π₀ (leftMappingSpace x y) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  (Equiv.ofBijective (mapπ₀ (leftMappingSpaceToCylinderFiber x y))
    (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y))).trans
    (cylinderMappingFiberComponentsEquiv x y)

/-- `leftMappingSpaceComponentsEquiv` is natural under ambient simplicial maps. -/
theorem leftMappingSpaceComponentsEquiv_naturality {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (m : C ⟶ D) (x y : C _⦋0⦌) (c : π₀ (leftMappingSpace x y)) :
    leftMappingSpaceComponentsEquiv (m.app (op ⦋0⦌) x) (m.app (op ⦋0⦌) y)
        (mapπ₀ (leftMappingSpaceMap m x y) c) =
      (SSet.mapHomotopyCategory m).map (leftMappingSpaceComponentsEquiv x y c) := by
  dsimp only [leftMappingSpaceComponentsEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [← mapπ₀_comp_apply, ← leftMappingSpaceToCylinderFiber_naturality, mapπ₀_comp_apply,
    cylinderMappingFiberComponentsEquiv_naturality]

end DiscreteComponents

/-! ## Section 2: Undercategory-to-`EM_n(X)` comparison and categorical equivalence into a nerve -/

section UndercategoryToEM

variable {X : SSet.{u}}

/-- Identifying `SSet.const (SSet.yonedaEquiv p)` with `p` for any point `p : Δ[0] ⟶ X`. -/
theorem const_yonedaEquiv_eq (p : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.const (SSet.yonedaEquiv p) = p := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]

/-- Transporting `finalUndercategoryToPointed` to the literal source map `sourcePoint ≫ u` of an
arrow `u : ArrowShape ⟶ X`. -/
def arrowUndercategoryToPointed (u : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u))) :
    simplicialUndercategory (sourcePoint ≫ u) ⟶ (pointedObjects X : SSet.{u}) :=
  (eqToIso (congrArg simplicialUndercategory (const_yonedaEquiv_eq (sourcePoint ≫ u)).symm)).hom ≫
    finalUndercategoryToPointed ht

/-- `arrowUndercategoryToPointed` is a categorical equivalence (HTT Lemma 7.2.2.8). -/
theorem isCategoricalEquivalence_arrowUndercategoryToPointed [X.Quasicategory]
    (u : ArrowShape.{u} ⟶ X) (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u))) :
    SimplicialMap.IsCategoricalEquivalence (arrowUndercategoryToPointed u ht) := by
  unfold arrowUndercategoryToPointed
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (isCategoricalEquivalence_finalUndercategoryToPointed ht)

/-- Target evaluation on `arrowUndercategoryToPointed` recovers the undercategory projection. -/
@[reassoc]
theorem arrowUndercategoryToPointed_target (u : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u))) :
    arrowUndercategoryToPointed u ht ≫ pointedObjectsTarget X =
      simplicialUndercategoryProjection (sourcePoint ≫ u) := by
  unfold arrowUndercategoryToPointed
  rw [Category.assoc, finalUndercategoryToPointed_target]
  have key {p q : (Δ[0] : SSet.{u}) ⟶ X} (hpq : p = q) :
      (eqToIso (congrArg simplicialUndercategory hpq)).hom ≫
        simplicialUndercategoryProjection q = simplicialUndercategoryProjection p := by
    subst hpq
    simp
  exact key (const_yonedaEquiv_eq (sourcePoint ≫ u)).symm

/-- The target of the pointed object corresponding to `sliceArrow u g h` is `targetPoint ≫ g`. -/
theorem pointedObjectsTarget_arrowUndercategoryToPointed_sliceArrow (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u) :
    (pointedObjectsTarget X).app (op ⦋0⦌)
      ((arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)) =
      SSet.yonedaEquiv (targetPoint ≫ g) := by
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowUndercategoryToPointed_target u ht) (op ⦋0⦌)) (sliceArrow u g h)
  change (pointedObjectsTarget X).app (op ⦋0⦌)
    ((arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)) =
    (simplicialUndercategoryProjection (sourcePoint ≫ u)).app (op ⦋0⦌) (sliceArrow u g h) at h1
  rw [h1]
  have h2 : SSet.yonedaEquiv ((SSet.const (sliceArrow u g h) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      simplicialUndercategoryProjection (sourcePoint ≫ u)) =
      (simplicialUndercategoryProjection (sourcePoint ≫ u)).app (op ⦋0⦌) (sliceArrow u g h) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← h2, simplicialUndercategoryProjection_homEquiv]
  have he : (simplicialUndercategoryHomEquiv (sourcePoint ≫ u) Δ[0]
      (SSet.const (sliceArrow u g h))).val = g := by
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
      Equiv.apply_symm_apply]
  rw [he]

/-- **Any arrow from a final object to an `n`-gerbe is an Eilenberg–MacLane object of degree `n`.**
In the proof of HTT Lemma 7.2.2.24, any map `g : 1_X ⟶ X` into the `n`-gerbe `X` yields an object
of `EM_n(X)`. -/
theorem isEilenbergMacLaneObject_of_isGerbe {n : ℕ} (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g))) :
    IsEilenbergMacLaneObject n
      ((arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)).val := by
  rw [← isPointedEilenbergMacLaneObject_iff_val, isPointedEilenbergMacLaneObject_iff,
    pointedObjectsTarget_arrowUndercategoryToPointed_sliceArrow]
  exact hg

/-- The vertex of `eilenbergMacLaneObjects X n` representing an arrow `g : 1_X ⟶ X` into an
`n`-gerbe `X`. -/
def emVertexOfSliceArrow {n : ℕ} (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g))) :
    (eilenbergMacLaneObjects X n : SSet.{u}) _⦋0⦌ :=
  ⟨((arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)).val,
    (mem_eilenbergMacLaneObjects_iff).2 (isEilenbergMacLaneObject_of_isGerbe u g ht h hg)⟩

/-- Applying the inclusion `EM_n(X) ⟶ X_*` to `emVertexOfSliceArrow` recovers the pointed vertex
of `sliceArrow`. -/
theorem eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow {n : ℕ} (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g))) :
    (eilenbergMacLaneObjectsToPointed X n).app (op ⦋0⦌) (emVertexOfSliceArrow u g ht h hg) =
      (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h) := by
  apply Subtype.ext
  rfl

/-- Target evaluation on `eilenbergMacLaneObjects X n` sends `emVertexOfSliceArrow` to the target
vertex of `g`. -/
theorem arrowEndpoint_one_emVertexOfSliceArrow {n : ℕ} (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g))) :
    ((eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (emVertexOfSliceArrow u g ht h hg) = SSet.yonedaEquiv (targetPoint ≫ g) := by
  exact pointedObjectsTarget_arrowUndercategoryToPointed_sliceArrow u g ht h

/-- The projection of `sliceArrow u g h` in `X_{1/}` is the target vertex of `g`. -/
theorem projection_sliceArrow (u g : ArrowShape.{u} ⟶ X)
    (h : sourcePoint ≫ g = sourcePoint ≫ u) :
    (simplicialUndercategoryProjection (sourcePoint ≫ u)).app (op ⦋0⦌) (sliceArrow u g h) =
      SSet.yonedaEquiv (targetPoint ≫ g) := by
  have h2 : SSet.yonedaEquiv ((SSet.const (sliceArrow u g h) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      simplicialUndercategoryProjection (sourcePoint ≫ u)) =
      (simplicialUndercategoryProjection (sourcePoint ≫ u)).app (op ⦋0⦌) (sliceArrow u g h) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← h2, simplicialUndercategoryProjection_homEquiv]
  have he : (simplicialUndercategoryHomEquiv (sourcePoint ≫ u) Δ[0]
      (SSet.const (sliceArrow u g h))).val = g := by
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
      Equiv.apply_symm_apply]
  rw [he]

variable [X.Quasicategory]

/-- Every categorical equivalence between quasicategories is fully faithful. -/
theorem isFullyFaithful_of_isCategoricalEquivalence {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : SimplicialMap.IsCategoricalEquivalence f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1

/-- The inclusion `EM_n(X) ⟶ X_*` is fully faithful. -/
theorem isFullyFaithful_eilenbergMacLaneObjectsToPointed (X : SSet.{u}) [X.Quasicategory] (n : ℕ) :
    SimplicialMap.IsFullyFaithful (eilenbergMacLaneObjectsToPointed X n) := by
  let : (pointedObjects X : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory_isPointedObject]
    exact fullSubcategory_quasicategory _
  have heq : eilenbergMacLaneObjectsToPointed X n =
      (eilenbergMacLaneObjectsIsoInPointed X n).hom ≫ (eilenbergMacLaneObjectsInPointed X n).ι := by
    rw [eilenbergMacLaneObjectsIsoInPointed_hom_ι]
  rw [heq, SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp]
  intro a b
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap, leftMappingSpaceMap_comp]
  have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (eilenbergMacLaneObjectsIsoInPointed X n).hom).1
    (isFullyFaithful_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)) a b
  have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (eilenbergMacLaneObjectsInPointed X n).ι).1
    (isFullyFaithful_fullSubcategory_ι (pointedEilenbergMacLaneProperty X n))
    ((eilenbergMacLaneObjectsIsoInPointed X n).hom.app (op ⦋0⦌) a)
    ((eilenbergMacLaneObjectsIsoInPointed X n).hom.app (op ⦋0⦌) b)
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at h1 h2
  let : (leftMappingSpace a b).KanComplex := leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace ((eilenbergMacLaneObjectsIsoInPointed X n).hom.app (op ⦋0⦌) a)
      ((eilenbergMacLaneObjectsIsoInPointed X n).hom.app (op ⦋0⦌) b)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace ((eilenbergMacLaneObjectsInPointed X n).ι.app (op ⦋0⦌)
      ((eilenbergMacLaneObjectsIsoInPointed X n).hom.app (op ⦋0⦌) a))
      ((eilenbergMacLaneObjectsInPointed X n).ι.app (op ⦋0⦌)
      ((eilenbergMacLaneObjectsIsoInPointed X n).hom.app (op ⦋0⦌) b))).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have : IsIso (toKanHomotopyCategory.map
      (leftMappingSpaceMap (eilenbergMacLaneObjectsIsoInPointed X n).hom a b)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
  have : IsIso (toKanHomotopyCategory.map
      (leftMappingSpaceMap (eilenbergMacLaneObjectsInPointed X n).ι _ _)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h2
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan
    (leftMappingSpaceMap (eilenbergMacLaneObjectsIsoInPointed X n).hom a b ≫
      leftMappingSpaceMap (eilenbergMacLaneObjectsInPointed X n).ι _ _)).1
    (by rw [toKanHomotopyCategory.map_comp]; infer_instance)

/-- Given any categorical equivalence `F : EM_n(X) ⟶ N(G)` into the nerve of an ordinary category
`G` (the output of HTT Proposition 7.2.2.12), every undercategory mapping space
`Map_{X_{1/}}(u, g)` between an Eilenberg–MacLane object `u` and an arrow `g : 1_X ⟶ X` into an
`n`-gerbe `X` is `0`-truncated. -/
theorem isHomotopyTruncated_zero_undercategoryMappingSpace {n : ℕ} {G : Type u} [Category.{u} G]
    (F : (eilenbergMacLaneObjects X n : SSet.{u}) ⟶ nerve G)
    (hF : SimplicialMap.IsCategoricalEquivalence F)
    (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g))) :
    IsHomotopyTruncated 0 (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)) := by
  let : (simplicialUndercategory (sourcePoint ≫ u)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let : (pointedObjects X : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory_isPointedObject]
    exact fullSubcategory_quasicategory _
  let uEM := emVertexOfSliceArrow u u ht rfl hu
  let gEM := emVertexOfSliceArrow u g ht h hg
  let uPt := (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u u rfl)
  let gPt := (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)
  -- Step 1: EM_n(X) ⟶ N(G) induces a homotopy equivalence on leftMappingSpace
  have hF_ff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp F).1
    (isFullyFaithful_of_isCategoricalEquivalence hF) uEM gEM
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hF_ff
  let : (leftMappingSpace uEM gEM).KanComplex := leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace (F.app (op ⦋0⦌) uEM) (F.app (op ⦋0⦌) gEM)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hEM_trunc : IsHomotopyTruncated 0 (leftMappingSpace uEM gEM) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hF_ff 0).2
      (isHomotopyTruncated_zero_leftMappingSpace_nerve _ _)
  -- Step 2: EM_n(X) ⟶ X_* induces a homotopy equivalence on leftMappingSpace
  have hI_ff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (eilenbergMacLaneObjectsToPointed X n)).1
    (isFullyFaithful_eilenbergMacLaneObjectsToPointed X n) uEM gEM
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hI_ff
  let : (leftMappingSpace ((eilenbergMacLaneObjectsToPointed X n).app (op ⦋0⦌) uEM)
      ((eilenbergMacLaneObjectsToPointed X n).app (op ⦋0⦌) gEM)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hPt_trunc : IsHomotopyTruncated 0 (leftMappingSpace uPt gPt) := by
    have h := (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hI_ff 0).1 hEM_trunc
    rw [eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow,
      eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow] at h
    exact h
  -- Step 3: X_{1/} ⟶ X_* induces a homotopy equivalence on leftMappingSpace
  have hU_ff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (arrowUndercategoryToPointed u ht)).1
    (isFullyFaithful_of_isCategoricalEquivalence
      (isCategoricalEquivalence_arrowUndercategoryToPointed u ht))
    (sliceArrow u u rfl) (sliceArrow u g h)
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hU_ff
  let : (leftMappingSpace uPt gPt).KanComplex := leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hU_ff 0).2 hPt_trunc

/-- Under any categorical equivalence `F : EM_n(X) ⟶ N(G)` into the nerve of an ordinary category
`G`, every path component of `Map_{X_{1/}}(u, g)` is contractible. -/
theorem rlp_monomorphisms_componentSubcomplex_undercategory {n : ℕ} {G : Type u} [Category.{u} G]
    (F : (eilenbergMacLaneObjects X n : SSet.{u}) ⟶ nerve G)
    (hF : SimplicialMap.IsCategoricalEquivalence F)
    (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)))
    (c : π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h))) :
    (monomorphisms SSet.{u}).rlp (terminal.from (componentSubcomplex (· = c) : SSet.{u})) := by
  let : (simplicialUndercategory (sourcePoint ≫ u)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let : (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  exact rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero
    (isHomotopyTruncated_zero_undercategoryMappingSpace F hF u g ht hu h hg) c

omit [X.Quasicategory] in
/-- **Compatibility of HTT Lemma 5.5.5.12 with target evaluation.** Passing from the undercategory
mapping space `Map_{X_{1/}}(u, g)` to `Map_X(K, X)` via `precompositionFiberIso.inv`, inclusion
into `CompositionSpace u (targetPoint ≫ g)`, and `terminalComparison` agrees strictly (up to
endpoint vertex `eqToIso`) with `leftMappingSpaceMap` applied to the undercategory projection
`X_{1/} ⟶ X`. -/
theorem precompositionFiberIso_inv_terminalComparison_eq_leftMappingSpaceMap (u g : ArrowShape.{u} ⟶ X)
    (h : sourcePoint ≫ g = sourcePoint ≫ u) :
    (precompositionFiberIso u g h).inv ≫
      pullback.fst (precompositionMap u (targetPoint ≫ g)) (originalPoint u g h) ≫
      UndercategoryMappingFiber.terminalComparison u (targetPoint ≫ g) =
      leftMappingSpaceMap (simplicialUndercategoryProjection (sourcePoint ≫ u))
        (sliceArrow u u rfl) (sliceArrow u g h) ≫
        (eqToIso (by rw [projection_sliceArrow u u rfl, projection_sliceArrow u g h])).hom := by
  let T := leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)
  let π := simplicialUndercategoryProjection (sourcePoint ≫ u)
  let a := sliceArrow u u rfl
  let b := sliceArrow u g h
  let a' := π.app (op ⦋0⦌) a
  let b' := π.app (op ⦋0⦌) b
  have ha' : a' = SSet.yonedaEquiv (targetPoint ≫ u) := projection_sliceArrow u u rfl
  have hb' : b' = SSet.yonedaEquiv (targetPoint ≫ g) := projection_sliceArrow u g h
  -- Rewrite the RHS via `simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp`.
  have hPost : leftMappingSpaceMap π a b =
      (simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv ≫
        simplicialUndercategoryFiberChange (r := SSet.const a') (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
          (𝟙 _) π (by rw [Category.id_comp, SSet.const_comp]) (SSet.const b) (SSet.const_comp b π) ≫
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace a' b').hom := by
    rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
    have h1 := simplicialUndercategoryPointFiberIsoLeftMappingSpace_postcomp π a b
    rw [Iso.eq_inv_comp]
    exact h1.symm
  rw [hPost]
  -- Move the outer `pointFiberIso` / `simplicialUndercategoryPointFiberIsoLeftMappingSpace` to the
  -- fiber level and compare pullback first projections.
  have hIsoComp : (simplicialUndercategoryPointFiberIsoLeftMappingSpace a' b').hom ≫
      (eqToIso (by rw [ha', hb'])).hom =
      (eqToIso (by rw [ha', hb', const_yonedaEquiv_eq, const_yonedaEquiv_eq])).hom ≫
        (pointFiberIso (targetPoint ≫ u) (targetPoint ≫ g)).hom := by
    have key {p q : (Δ[0] : SSet.{u}) ⟶ X} {x y : X _⦋0⦌}
        (hx : SSet.const x = p) (hy : SSet.const y = q)
        (hx' : x = SSet.yonedaEquiv p) (hy' : y = SSet.yonedaEquiv q) :
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom ≫
          (eqToIso (by rw [hx', hy'])).hom =
          (eqToIso (by rw [hx, hy])).hom ≫ (pointFiberIso p q).hom := by
      subst hx hy
      have hx0 : x = SSet.yonedaEquiv (SSet.const x) := (SSet.yonedaEquiv_const x).symm
      have hy0 : y = SSet.yonedaEquiv (SSet.const y) := (SSet.yonedaEquiv_const y).symm
      unfold pointFiberIso
      have h' : ∀ {x1 x2 y1 y2 : X _⦋0⦌} (ex : x1 = x2) (ey : y1 = y2),
          (simplicialUndercategoryPointFiberIsoLeftMappingSpace x1 y1).hom ≫
            (eqToIso (by rw [ex, ey])).hom =
          (eqToIso (by rw [ex, ey])).hom ≫
            (simplicialUndercategoryPointFiberIsoLeftMappingSpace x2 y2).hom := by
        intro _ _ _ _ ex ey; subst ex ey; simp
      simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp] using h' hx0 hy0
    exact key (by rw [ha', const_yonedaEquiv_eq]) (by rw [hb', const_yonedaEquiv_eq]) ha' hb'
  rw [Category.assoc, Category.assoc, hIsoComp]
  unfold UndercategoryMappingFiber.terminalComparison
  simp only [← Category.assoc]
  congr 1
  -- Now both sides are maps `T ⟶ simplicialUndercategoryFiber (targetPoint ≫ u) (targetPoint ≫ g)`.
  apply pullback.hom_ext
  · -- Compare first projections via `simplicialUndercategoryHomEquiv`.
    apply (simplicialUndercategoryHomEquiv (targetPoint ≫ u) T).injective
    apply Subtype.ext
    -- LHS:
    let z : T ⟶ CompositionSpace u (targetPoint ≫ g) :=
      (precompositionFiberIso u g h).inv ≫
        pullback.fst (precompositionMap u (targetPoint ≫ g)) (originalPoint u g h)
    have hLHS : (simplicialUndercategoryHomEquiv (targetPoint ≫ u) T
        (((precompositionFiberIso u g h).inv ≫
            pullback.fst (precompositionMap u (targetPoint ≫ g)) (originalPoint u g h)) ≫
          simplicialUndercategoryFiberRestrict u targetPoint (targetPoint ≫ g) ≫
          pullback.fst _ _)).val =
        simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 T) ≫
          (simplicialUndercategoryHomEquiv u T (z ≫ pullback.fst _ _)).val := by
      simpa [z, Category.assoc] using
        compositionSpace_restrict_homEquiv u (targetPoint ≫ g) targetPoint z
    rw [Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (precompositionFiberIso u g h).inv, hLHS]
    -- Compare `z ≫ pullback.fst _ _` with `(simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv ≫ pullback.fst _ _`
    -- through `simplicialUndercategoryConeVertexIso u`.
    have hFst : z ≫ pullback.fst _ _ ≫ (simplicialUndercategoryConeVertexIso u).hom =
        (simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv ≫ pullback.fst _ _ := by
      have h1 := precompositionFiberIso_hom_fst u g h
      have h2 := congrArg ((precompositionFiberIso u g h).inv ≫ ·) h1
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h2
      exact h2.symm
    -- RHS: transport along `eqToIso` and unfold `simplicialUndercategoryFiberChange`.
    have hEqFst {p q p' q' : (Δ[0] : SSet.{u}) ⟶ X} (hp : p = p') (hq : q = q')
        (w : T ⟶ simplicialUndercategoryFiber p q) :
        (simplicialUndercategoryHomEquiv p' T
          (w ≫ (eqToIso (by rw [hp, hq])).hom ≫ pullback.fst _ _)).val =
        (simplicialUndercategoryHomEquiv p T (w ≫ pullback.fst _ _)).val := by
      subst hp hq
      simp
    have ha_eq : SSet.const a' = targetPoint ≫ u := by rw [ha', const_yonedaEquiv_eq]
    have hb_eq : SSet.const b' = targetPoint ≫ g := by rw [hb', const_yonedaEquiv_eq]
    have hRHS1 : (simplicialUndercategoryHomEquiv (targetPoint ≫ u) T
        (((simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv ≫
          simplicialUndercategoryFiberChange (r := SSet.const a') (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
            (𝟙 _) π (by rw [Category.id_comp, SSet.const_comp]) (SSet.const b) (SSet.const_comp b π)) ≫
          (eqToIso (congrArg₂ simplicialUndercategoryFiber ha_eq hb_eq)).hom ≫
          pullback.fst _ _)).val =
        (simplicialUndercategoryHomEquiv (SSet.const a') T
          (((simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv ≫
            simplicialUndercategoryFiberChange (r := SSet.const a') (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)
              (𝟙 _) π (by rw [Category.id_comp, SSet.const_comp]) (SSet.const b) (SSet.const_comp b π)) ≫
            pullback.fst _ _)).val :=
      hEqFst ha_eq hb_eq _
    rw [Category.assoc, hRHS1, Category.assoc, simplicialUndercategoryFiberChange_fst,
      ← Category.assoc (simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv,
      simplicialUndercategoryHomEquiv_change,
      show simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 T) = 𝟙 _ from by
        rw [← prod_id, CategoryTheory.Functor.map_id], Category.id_comp]
    have hFst' : (simplicialUndercategoryPointFiberIsoLeftMappingSpace a b).inv ≫
        pullback.fst (simplicialUndercategoryProjection (SSet.const a)) (SSet.const b) =
        z ≫ pullback.fst _ _ ≫ (simplicialUndercategoryConeVertexIso u).hom := hFst.symm
    rw [hFst']
    -- Now compute `(simplicialUndercategoryHomEquiv (SSet.const a) T (w ≫ (simplicialUndercategoryConeVertexIso u).hom)).val ≫ π`.
    let w : T ⟶ simplicialUndercategory u := z ≫ pullback.fst _ _
    have hCone : (simplicialUndercategoryHomEquiv (SSet.const a) T
        (w ≫ (simplicialUndercategoryConeVertexIso u).hom)).val ≫ π =
        simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 T) ≫
          (simplicialUndercategoryHomEquiv u T w).val := by
      have hnat := simplicialUndercategoryHomEquiv_naturality
        (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) w (simplicialUndercategoryConeVertexIso u).hom
      change (simplicialUndercategoryHomEquiv (SSet.const a) T
          (w ≫ (simplicialUndercategoryConeVertexIso u).hom)).val ≫ π = _
      rw [hnat]
      dsimp only [simplicialUndercategoryConeVertexIso, a, sliceArrow]
      change (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ w) ≫
        (simplicialUndercategoryHomEquiv _ _
          ((simplicialUndercategoryHomEquiv _ _).symm _)).val) ≫ π = _
      rw [Equiv.apply_symm_apply, Category.assoc, simplicialUndercategoryProjection_homEquiv,
        simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
        ← Category.assoc, ← Category.assoc]
      have hStep1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) ≫
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin Δ[0] (simplicialUndercategory u)) =
          simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin Δ[0] T) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w)) := by
        rw [simplicialJoinInr_naturality]
      rw [hStep1, Category.assoc]
      have hAssocNat := simplicialJoinAssocIso_naturality (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) w
      have hAssocInv : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w)) ≫
          (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] (simplicialUndercategory u)).inv =
          (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] T).inv ≫
            simplicialJoinBifunctor.map (𝟙 ArrowShape.{u} ×ₘ w) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        simpa only [← prod_id, CategoryTheory.Functor.map_id] using hAssocNat.symm
      rw [Category.assoc (simplicialJoinInr _ _),
        ← Category.assoc (simplicialJoinBifunctor.map _), hAssocInv, ← Category.assoc]
      have hInrT : simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin Δ[0] T) ≫
          (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] T).inv =
          simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 T) := by
        rw [Iso.comp_inv_eq]
        exact (mapInr_simplicialJoinAssocIso_hom (Δ[0] : SSet.{u}) Δ[0] T).symm
      rw [← Category.assoc (simplicialJoinInr _ _), hInrT, Category.assoc]
      have hw := simplicialUndercategoryHomEquiv_naturality u w (𝟙 (simplicialUndercategory u))
      rw [Category.comp_id] at hw
      rw [← hw]
      exact congrArg (simplicialJoinBifunctor.map (targetPoint ×ₘ 𝟙 T) ≫ ·)
        (simplicialUndercategoryHomEquiv_naturality u z
          (pullback.fst (simplicialUndercategoryProjection u) (targetPoint ≫ g)))
    exact hCone.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Applying `mapHomotopyCategory f` to a vertex object `HomotopyCategory.mk x`. -/
theorem mapHomotopyCategory_obj_mk {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (SSet.mapHomotopyCategory f).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
  rfl

/-- On path components and homotopy classes, the map
`undercategoryComponentMap` followed by `terminalComparison` sends a component `c` of
`Map_{X_{1/}}(u, g)` to the image of the corresponding morphism of `h(X_{1/})` under the
undercategory projection `X_{1/} ⟶ X`. -/
theorem leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap
    (u g : ArrowShape.{u} ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (h : sourcePoint ≫ g = sourcePoint ≫ u) (hy : targetPoint ≫ g = y)
    (c : π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h))) :
    letI : (simplicialUndercategory (sourcePoint ≫ u)).Quasicategory :=
      quasicategory_simplicialUndercategory _
    leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ u)) (SSet.yonedaEquiv y)
      (mapπ₀ (UndercategoryMappingFiber.terminalComparison u y)
        (undercategoryComponentMap u y g h hy c)) =
      eqToHom ((congrArg HomotopyCategory.mk (projection_sliceArrow u u rfl).symm).trans
          (mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (sourcePoint ≫ u))).map
          (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c) ≫
        eqToHom ((mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
          ((projection_sliceArrow u g h).trans (by rw [hy])))) := by
  subst hy
  let : (simplicialUndercategory (sourcePoint ≫ u)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  unfold undercategoryComponentMap
  rw [eqToHom_refl, Category.comp_id, ← mapπ₀_comp_apply, Category.assoc,
    precompositionFiberIso_inv_terminalComparison_eq_leftMappingSpaceMap u g h,
    mapπ₀_comp_apply]
  have hEq {x₁ x₂ y₁ y₂ : X _⦋0⦌} (hx : x₁ = x₂) (hy' : y₁ = y₂)
      (d : π₀ (leftMappingSpace x₁ y₁)) :
      leftMappingSpaceComponentsEquiv x₂ y₂ (mapπ₀ (eqToIso (by rw [hx, hy'])).hom d) =
        eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
          leftMappingSpaceComponentsEquiv x₁ y₁ d ≫
          eqToHom (congrArg HomotopyCategory.mk hy') := by
    subst hx hy'
    simp
  rw [hEq (projection_sliceArrow u u rfl) (projection_sliceArrow u g h),
    leftMappingSpaceComponentsEquiv_naturality]
  rfl

/-- The homotopy-category equivalence `h(N(G)) ≌ G` given by `nerveAdjunction.counit`. -/
def nerveHomotopyEquiv (G : Type u) [Category.{u} G] : (nerve G).HomotopyCategory ≌ G :=
  Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of G)))

/-- **Bijection of `π₀ Map_{X_{1/}}(u, g)` with `Hom_G(F(u), F(g))` under Proposition 7.2.2.12.**
Given a categorical equivalence `F : EM_n(X) ⟶ N(G)` into the nerve of an ordinary category `G`,
the components of `Map_{X_{1/}}(u, g)` correspond bijectively to morphisms
`h(EM_n(X))` between `u` and `g`, and hence to morphisms `F(u) ⟶ F(g)` in `G`. -/
def undercategoryPiZeroEquivEMHom {n : ℕ}
    (u g : ArrowShape.{u} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g))) :
    π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)) ≃
      (HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
        HomotopyCategory.mk (emVertexOfSliceArrow u g ht h hg)) := by
  let : (simplicialUndercategory (sourcePoint ≫ u)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let : (pointedObjects X : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory_isPointedObject]
    exact fullSubcategory_quasicategory _
  let uEM := emVertexOfSliceArrow u u ht rfl hu
  let gEM := emVertexOfSliceArrow u g ht h hg
  let uPt := (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u u rfl)
  let gPt := (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)
  have hU_ff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (arrowUndercategoryToPointed u ht)).1
    (isFullyFaithful_of_isCategoricalEquivalence
      (isCategoricalEquivalence_arrowUndercategoryToPointed u ht))
    (sliceArrow u u rfl) (sliceArrow u g h)
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hU_ff
  have hI_ff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (eilenbergMacLaneObjectsToPointed X n)).1
    (isFullyFaithful_eilenbergMacLaneObjectsToPointed X n) uEM gEM
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hI_ff
  let e1 : π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)) ≃
      π₀ (leftMappingSpace uPt gPt) :=
    Equiv.ofBijective _ (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hU_ff)
  let e2 : π₀ (leftMappingSpace uEM gEM) ≃ π₀ (leftMappingSpace uPt gPt) :=
    (Equiv.ofBijective _ (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hI_ff)).trans
      (Equiv.cast (by
        rw [eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow,
          eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow]))
  exact (e1.trans e2.symm).trans (leftMappingSpaceComponentsEquiv uEM gEM)

/-- Functoriality of `mapHomotopyCategory` on morphisms of `HomotopyCategory`. -/
theorem mapHomotopyCategory_comp_map {A B C : SSet.{u}} (f : A ⟶ B) (k : B ⟶ C)
    {a b : A _⦋0⦌} (m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    (SSet.mapHomotopyCategory (f ≫ k)).map m =
      eqToHom (congrArg (fun F : A.HomotopyCategory ⥤ C.HomotopyCategory ↦ F.obj _)
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k))) ≫
      (SSet.mapHomotopyCategory k).map ((SSet.mapHomotopyCategory f).map m) ≫
      eqToHom (congrArg (fun F : A.HomotopyCategory ⥤ C.HomotopyCategory ↦ F.obj _)
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k)).symm) := by
  have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k)) m
  exact h

/-- The image of a morphism `α : u_EM ⟶ g_EM` in `h(EM_n(X))` under target evaluation
`EM_n(X) ⟶ X` agrees with `terminalComparison` composed with `undercategoryComponentMap`
on the corresponding component of `Map_{X_{1/}}(u, g)`. -/
theorem target_undercategoryPiZeroEquivEMHom {n : ℕ}
    (u g : ArrowShape.{u} ⟶ X) (y : (Δ[0] : SSet.{u}) ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (h : sourcePoint ≫ g = sourcePoint ≫ u) (hy : targetPoint ≫ g = y)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)))
    (c : π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h))) :
    leftMappingSpaceComponentsEquiv (SSet.yonedaEquiv (targetPoint ≫ u)) (SSet.yonedaEquiv y)
      (mapπ₀ (UndercategoryMappingFiber.terminalComparison u y)
        (undercategoryComponentMap u y g h hy c)) =
      eqToHom ((congrArg HomotopyCategory.mk
          (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
          (mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1)).map
          (undercategoryPiZeroEquivEMHom u g ht hu h hg c) ≫
        eqToHom ((mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
          ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h hg).trans (by rw [hy])))) := by
  let : (simplicialUndercategory (sourcePoint ≫ u)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let : (pointedObjects X : SSet.{u}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory_isPointedObject]
    exact fullSubcategory_quasicategory _
  rw [leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap u g y h hy c]
  let uEM := emVertexOfSliceArrow u u ht rfl hu
  let gEM := emVertexOfSliceArrow u g ht h hg
  let uPt := (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u u rfl)
  let gPt := (arrowUndercategoryToPointed u ht).app (op ⦋0⦌) (sliceArrow u g h)
  have hI_ff := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
    (eilenbergMacLaneObjectsToPointed X n)).1
    (isFullyFaithful_eilenbergMacLaneObjectsToPointed X n) uEM gEM
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hI_ff
  let e2 : π₀ (leftMappingSpace uEM gEM) ≃ π₀ (leftMappingSpace uPt gPt) :=
    (Equiv.ofBijective _ (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hI_ff)).trans
      (Equiv.cast (by
        rw [eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow,
          eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow]))
  let cEM : π₀ (leftMappingSpace uEM gEM) :=
    e2.symm (mapπ₀ (leftMappingSpaceMap (arrowUndercategoryToPointed u ht)
      (sliceArrow u u rfl) (sliceArrow u g h)) c)
  have hcEM : undercategoryPiZeroEquivEMHom u g ht hu h hg c =
      leftMappingSpaceComponentsEquiv uEM gEM cEM := rfl
  rw [hcEM]
  have he2 : e2 cEM = mapπ₀ (leftMappingSpaceMap (arrowUndercategoryToPointed u ht)
      (sliceArrow u u rfl) (sliceArrow u g h)) c := e2.apply_symm_apply _
  have hPtEq :
      (SSet.mapHomotopyCategory (arrowUndercategoryToPointed u ht)).map
        (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c) =
      eqToHom ((mapHomotopyCategory_obj_mk _ _).trans ((congrArg HomotopyCategory.mk
          (eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u u ht rfl hu).symm).trans
          (mapHomotopyCategory_obj_mk _ _).symm)) ≫
        (SSet.mapHomotopyCategory (eilenbergMacLaneObjectsToPointed X n)).map
          (leftMappingSpaceComponentsEquiv uEM gEM cEM) ≫
        eqToHom ((mapHomotopyCategory_obj_mk _ _).trans ((congrArg HomotopyCategory.mk
          (eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u g ht h hg)).trans
          (mapHomotopyCategory_obj_mk _ _).symm)) := by
    rw [← leftMappingSpaceComponentsEquiv_naturality (arrowUndercategoryToPointed u ht),
      ← he2]
    dsimp only [e2, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.cast_apply]
    have hcast {x₁ x₂ y₁ y₂ : (pointedObjects X : SSet.{u}) _⦋0⦌} (hx : x₁ = x₂) (hy' : y₁ = y₂)
        (d : π₀ (leftMappingSpace x₁ y₁)) :
        leftMappingSpaceComponentsEquiv x₂ y₂ (cast (by rw [hx, hy']) d) =
          eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
            leftMappingSpaceComponentsEquiv x₁ y₁ d ≫
            eqToHom (congrArg HomotopyCategory.mk hy') := by
      subst hx hy'
      simp
    exact (hcast (eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u u ht rfl hu)
      (eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u g ht h hg) _).trans
      (by rw [leftMappingSpaceComponentsEquiv_naturality]; rfl)
  have hConj {A : SSet.{u}} {p q : A ⟶ X} (hpq : p = q) {a b : A _⦋0⦌}
      (m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      (SSet.mapHomotopyCategory q).map m =
        eqToHom (congrArg (fun r : A ⟶ X ↦ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk a)) hpq.symm) ≫
        (SSet.mapHomotopyCategory p).map m ≫
        eqToHom (congrArg (fun r : A ⟶ X ↦ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk b)) hpq) := by
    subst hpq
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h1 := (hConj (arrowUndercategoryToPointed_target u ht)
      (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c)).trans
    (by rw [mapHomotopyCategory_comp_map])
  have hEMEq : eilenbergMacLaneObjectsToPointed X n ≫ pointedObjectsTarget X =
      (eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1 := by
    rw [pointedObjectsTarget, ← Category.assoc, eilenbergMacLaneObjectsToPointed_ι]
  have h2 := (hConj hEMEq (leftMappingSpaceComponentsEquiv uEM gEM cEM)).trans
    (by rw [mapHomotopyCategory_comp_map])
  rw [h1, h2, hPtEq]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Lift a predicate `Q` on homotopy classes of maps `K ⟶ x` in `hX` to a predicate on
`π₀ (CompositionSpace u (SSet.const x))` via `terminalComparison`. -/
def compositionSummandOfHomPred (u : ArrowShape.{u} ⟶ X) (x : X _⦋0⦌)
    (Q : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x) → Prop) :
    π₀ (CompositionSpace u (SSet.const x)) → Prop :=
  fun c ↦ Q (leftMappingSpaceComponentsEquiv _ _
    (mapπ₀ (UndercategoryMappingFiber.terminalComparison u (SSet.const x)) c) ≫
    eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const x)))

/-- **HTT Lemma 7.2.2.24, `EM_n(X) ≃ N(G)` reduction (trivial Kan fibration).**
Let `u : 1_X ⟶ K` be an Eilenberg–MacLane object of degree `n`, let `x` be an `n`-gerbe, and let
`F : EM_n(X) ⟶ N(G)` be a categorical equivalence into the nerve of an ordinary category `G`
(the output of HTT Proposition 7.2.2.12). Let `Q` be a predicate on homotopy classes of maps
`K ⟶ x` in `hX` (selecting the summand `Map^Q(K, x)` of `CompositionSpace u (const x)`).
If for every arrow `g : 1_X ⟶ x` there is a unique morphism `α : u ⟶ g` in `h(EM_n(X))` whose
underlying map `K ⟶ x` satisfies `Q`, then precomposition with `u` restricted to `Map^Q(K, x)` is a
trivial Kan fibration onto `Map(1_X, x)`. -/
theorem rlp_monomorphisms_summandPrecompositionMap_of_emEquiv {n : ℕ} {G : Type u} [Category.{u} G]
    (F : (eilenbergMacLaneObjects X n : SSet.{u}) ⟶ nerve G)
    (hF : SimplicialMap.IsCategoricalEquivalence F)
    (u : ArrowShape.{u} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe n x)
    (Q : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x) → Prop)
    (huniq : ∀ (g : ArrowShape.{u} ⟶ X) (h : sourcePoint ≫ g = sourcePoint ≫ u)
      (hy : targetPoint ≫ g = SSet.const x),
      ∃! α : HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
          HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
            (by rw [hy, SSet.yonedaEquiv_const]; exact hx)),
        Q (eqToHom ((congrArg HomotopyCategory.mk
              (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
              (mapHomotopyCategory_obj_mk _ _).symm) ≫
          (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1)).map α ≫
          eqToHom ((mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
              ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h
                (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans
                (by rw [hy, SSet.yonedaEquiv_const])))))) :
    (monomorphisms SSet.{u}).rlp
      (summandPrecompositionMap u (SSet.const x) (compositionSummandOfHomPred u x Q)) := by
  refine rlp_monomorphisms_summandPrecompositionMap_of_existsUnique u (SSet.const x)
    (compositionSummandOfHomPred u x Q) ?_ ?_
  · intro g h hy c
    have hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)) := by
      rw [hy, SSet.yonedaEquiv_const]
      exact hx
    exact rlp_monomorphisms_componentSubcomplex_undercategory F hF u g ht hu h hg c
  · intro g h hy
    have hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)) := by
      rw [hy, SSet.yonedaEquiv_const]
      exact hx
    let e := undercategoryPiZeroEquivEMHom u g ht hu h hg
    obtain ⟨α₀, hα₀, hα₀_uniq⟩ := huniq g h hy
    refine ⟨e.symm α₀, ?_, fun c hc ↦ ?_⟩
    · dsimp only [compositionSummandOfHomPred]
      rw [target_undercategoryPiZeroEquivEMHom u g (SSet.const x) ht hu h hy hg]
      have hα : e (e.symm α₀) = α₀ := e.apply_symm_apply α₀
      rw [Category.assoc, Category.assoc, eqToHom_trans]
      rw [show undercategoryPiZeroEquivEMHom u g ht hu h hg (e.symm α₀) = α₀ from hα]
      exact hα₀
    · apply e.injective
      rw [e.apply_symm_apply]
      apply hα₀_uniq
      dsimp only [compositionSummandOfHomPred] at hc
      rw [target_undercategoryPiZeroEquivEMHom u g (SSet.const x) ht hu h hy hg] at hc
      rw [Category.assoc, Category.assoc, eqToHom_trans] at hc
      exact hc

/-- **HTT Lemma 7.2.2.24, `EM_n(X) ≃ N(G)` reduction (homotopy equivalence).** -/
theorem hasSimplicialHomotopyInverse_summandPrecompositionMap_of_emEquiv {n : ℕ}
    {G : Type u} [Category.{u} G]
    (F : (eilenbergMacLaneObjects X n : SSet.{u}) ⟶ nerve G)
    (hF : SimplicialMap.IsCategoricalEquivalence F)
    (u : ArrowShape.{u} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe n x)
    (Q : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x) → Prop)
    (huniq : ∀ (g : ArrowShape.{u} ⟶ X) (h : sourcePoint ≫ g = sourcePoint ≫ u)
      (hy : targetPoint ≫ g = SSet.const x),
      ∃! α : HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
          HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
            (by rw [hy, SSet.yonedaEquiv_const]; exact hx)),
        Q (eqToHom ((congrArg HomotopyCategory.mk
              (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
              (mapHomotopyCategory_obj_mk _ _).symm) ≫
          (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1)).map α ≫
          eqToHom ((mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
              ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h
                (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans
                (by rw [hy, SSet.yonedaEquiv_const])))))) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x) (compositionSummandOfHomPred u x Q)) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_summandPrecompositionMap_of_emEquiv F hF u x ht hu hx Q huniq)

end UndercategoryToEM

/-! ## Section 3: Constant slice objects `K × A` and `1`-connectivity rigidity -/

section ConnectivityRigidity

variable {X : SSet.{u + 1}} [X.Quasicategory]

omit [X.Quasicategory] in
/-- Every `(m + 1)`-gerbe is `1`-connective (for all `m : ℕ`, i.e., all degrees `n = m + 1 ≥ 1`). -/
theorem isNConnectiveObject_one_of_isGerbe_succ {m : ℕ} {k : X _⦋0⦌} (hk : IsGerbe (m + 1) k) :
    IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k := by
  have hk2 := hk.2
  rw [isNConnectiveObject_iff_exists] at hk2 ⊢
  obtain ⟨t, f, ht, hf⟩ := hk2
  refine ⟨t, f, ht, hf.mono ?_⟩
  exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.succ_le_succ (Nat.zero_le m)))

omit [X.Quasicategory] in
/-- `sliceSourceHom` sends the identity morphism in the slice over `k` to the identity in `hX`. -/
private theorem sliceSourceHom_id {a k : X _⦋0⦌} (f : Edge a k) :
    sliceSourceHom (𝟙 (HomotopyCategory.mk (overcategoryVertex f))) =
      𝟙 (HomotopyCategory.mk a) := by
  have h0 : 𝟙 (HomotopyCategory.mk (overcategoryVertex f)) =
      homMk (Edge.id (overcategoryVertex f)) := (HomotopyCategory.homMk_id _).symm
  rw [h0]
  have hedge : ((Edge.id (overcategoryVertex f)).map
      (simplicialOvercategoryProjection (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ X))).edge =
      (Edge.id a).edge := by
    rw [Edge.map_id, simplicialOvercategoryProjection_overcategoryVertex]
  exact (sliceSourceHom_homMk (e := Edge.id (overcategoryVertex f)) (e' := Edge.id a) hedge).trans
    (HomotopyCategory.homMk_id a)

/-- **The projection `K × A ⟶ A` is `1`-connective whenever `K` is `1`-connective.**
In an `∞`-topos `X`, if `K` is `1`-connective and `qA` is a binary product cone for `(K, A)` with
projections `π₁ : K × A ⟶ K` and `π₂ : K × A ⟶ A`, then `π₂` is `1`-connective (as a retract of
the pullback of `K ⟶ 1_X` along `A ⟶ 1_X`). -/
theorem isNConnective_one_snd_of_isNConnectiveObject_one (hX : IsInfinityTopos.{u, u + 1} X)
    {k A : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA) :
    IsNConnective ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) πA₂ := by
  have hC := hX.connectivityAmbient
  obtain ⟨t, ht⟩ := hC.exists_isFinal
  obtain ⟨e_k, hk₁, hk₀⟩ := ht.exists_hom k
  obtain ⟨e_A, hA₁', hA₀'⟩ := ht.exists_hom A
  let pk : Edge k t := Edge.mk e_k hk₁ hk₀
  let pA_t : Edge A t := Edge.mk e_A hA₁' hA₀'
  have hpk : IsNConnective ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) pk :=
    (isNConnectiveObject_iff ht pk).1 hk
  obtain ⟨P, p₁, p₂, S, hS, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration pA_t pk
  have hp₁ : IsNConnective ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) p₁ :=
    hC.isNConnective_of_isPullbackSquare hS hsq hpk
  -- Compare the binary product `pA` with the pullback `P = A ×_t k`.
  obtain ⟨htTerm⟩ :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  have hcomm : homMk πA₂ ≫ homMk pA_t = homMk πA₁ ≫ homMk pk := htTerm.hom_ext _ _
  obtain ⟨i, hi₁, hi₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right
    (homMk πA₂) (homMk πA₁) hcomm
  -- Build the reverse map `r : P ⟶ pA` via `SliceProducts.IsLimitDiagram.exists_sliceSourceHom_comp_eq`.
  obtain ⟨r_slice, hr₂⟩ := hlimA.exists_sliceSourceHom_comp_eq hqA hA₁ hA₂ p₂ (homMk p₁)
  let r : HomotopyCategory.mk P ⟶
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) :=
    sliceSourceHom r_slice
  have hr₁ : r ≫ homMk πA₁ = homMk p₂ := sliceSourceHom_comp_homMk r_slice
  have hr₂' : r ≫ homMk πA₂ = homMk p₁ := hr₂
  -- Show `i ≫ r = 𝟙 _` using uniqueness in `SliceProducts`.
  obtain ⟨e_ir, he_ir⟩ : ∃ e : Edge
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)),
      homMk e = i ≫ r :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (i ≫ r)
  have hir_π₁ : homMk e_ir ≫ homMk πA₁ = homMk πA₁ := by
    rw [he_ir, Category.assoc, hr₁, hi₂]
  have hir_π₂ : homMk e_ir ≫ homMk πA₂ = homMk πA₂ := by
    rw [he_ir, Category.assoc, hr₂', hi₁]
  obtain ⟨c_ir⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hir_π₁
  obtain ⟨m_ir, hm_ir⟩ := exists_edge_overcategoryVertex_of_compStruct c_ir
  have hm_src : sliceSourceHom (homMk m_ir) = homMk e_ir :=
    sliceSourceHom_homMk (e := m_ir) (e' := e_ir) hm_ir
  have hm_eq : homMk m_ir = 𝟙 (HomotopyCategory.mk (overcategoryVertex πA₁)) := by
    apply hlimA.eq_of_sliceSourceHom_comp_eq hqA hA₁ hA₂
    rw [hm_src, hir_π₂, sliceSourceHom_id, Category.id_comp]
  have hir : i ≫ r = 𝟙 _ := by
    rw [← he_ir, ← hm_src, hm_eq, sliceSourceHom_id]
  exact hC.isNConnective_of_retract i r hir hi₁ hr₂' hp₁

/-- **Precomposition with `π₂ : K × A ⟶ A` is bijective on maps to any discrete object `B`**
whenever `K` is `1`-connective. -/
theorem bijective_comp_snd_of_isNConnectiveObject_one (hX : IsInfinityTopos.{u, u + 1} X)
    {k A B : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hB : IsTruncatedObject 0 B)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA) :
    Function.Bijective (fun φ : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B ↦
      homMk πA₂ ≫ φ) := by
  have h1 := isNConnective_one_snd_of_isNConnectiveObject_one hX hk hqA hlimA hA₁ hA₂
  have h1' : IsNConnective (connectivityDegreeOfInt (0 + 1)) πA₂ := by
    simpa [connectivityDegreeOfInt] using h1
  exact bijective_homMk_comp_of_isIso_nativePrecomposition πA₂
    (hX.connectivityAmbient.isIso_nativePrecomposition πA₂ h1' hB)

/-- **`1`-connectivity rigidity for constant discrete slice objects.**
Let `X` be an `∞`-topos, `k` a `1`-connective object (for instance any `n`-gerbe with `n ≥ 1`),
and `A, B` discrete objects of `X`. Then morphisms `k × A ⟶ k × B` in `h(X_{/k})` (equivalently
in `Disc(X_{/k})`) are in canonical bijection with morphisms `A ⟶ B` in `hX` (equivalently in
`Disc(X)`). -/
def constantSliceHomEquiv (hX : IsInfinityTopos.{u, u + 1} X)
    {k A B : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hB : IsTruncatedObject 0 B)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qB : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqB : simplicialJoinInr _ _ ≫ qB = coprod.desc (SSet.const k) (SSet.const B))
    (hlimB : IsLimitDiagram qB)
    {πB₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qB)) k}
    {πB₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qB)) B}
    (hB₁ : SSet.yonedaEquiv.symm πB₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qB)
    (hB₂ : SSet.yonedaEquiv.symm πB₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qB) :
    (HomotopyCategory.mk (overcategoryVertex πA₁) ⟶ HomotopyCategory.mk (overcategoryVertex πB₁)) ≃
      (HomotopyCategory.mk A ⟶ HomotopyCategory.mk B) :=
  (Equiv.ofBijective
    (fun α : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶
        HomotopyCategory.mk (overcategoryVertex πB₁) ↦ sliceSourceHom α ≫ homMk πB₂)
    ⟨fun _ _ h ↦ hlimB.eq_of_sliceSourceHom_comp_eq hqB hB₁ hB₂ h,
      fun g ↦ hlimB.exists_sliceSourceHom_comp_eq hqB hB₁ hB₂ πA₁ g⟩).trans
    (Equiv.ofBijective _ (bijective_comp_snd_of_isNConnectiveObject_one hX hk hB hqA hlimA hA₁ hA₂)).symm

/-- Defining characterization of `constantSliceHomEquiv`: the second component of `α : k × A ⟶ k × B`
factors uniquely through `πA₂ : k × A ⟶ A` via `constantSliceHomEquiv α`. -/
theorem constantSliceHomEquiv_spec (hX : IsInfinityTopos.{u, u + 1} X)
    {k A B : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hB : IsTruncatedObject 0 B)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qB : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqB : simplicialJoinInr _ _ ≫ qB = coprod.desc (SSet.const k) (SSet.const B))
    (hlimB : IsLimitDiagram qB)
    {πB₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qB)) k}
    {πB₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qB)) B}
    (hB₁ : SSet.yonedaEquiv.symm πB₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qB)
    (hB₂ : SSet.yonedaEquiv.symm πB₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qB)
    (α : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶ HomotopyCategory.mk (overcategoryVertex πB₁)) :
    homMk πA₂ ≫ constantSliceHomEquiv hX hk hB hqA hlimA hA₁ hA₂ hqB hlimB hB₁ hB₂ α =
      sliceSourceHom α ≫ homMk πB₂ := by
  dsimp only [constantSliceHomEquiv, Equiv.trans_apply, Equiv.ofBijective_apply]
  exact (Equiv.ofBijective _ (bijective_comp_snd_of_isNConnectiveObject_one hX hk hB hqA hlimA hA₁ hA₂)).apply_symm_apply _

/-- `constantSliceHomEquiv` sends the identity endomorphism of `k × A` in `h(X_{/k})` to the
identity endomorphism of `A` in `hX`. -/
theorem constantSliceHomEquiv_id (hX : IsInfinityTopos.{u, u + 1} X)
    {k A : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hA : IsTruncatedObject 0 A)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA) :
    constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ (𝟙 _) = 𝟙 _ := by
  apply (bijective_comp_snd_of_isNConnectiveObject_one hX hk hA hqA hlimA hA₁ hA₂).1
  dsimp only
  rw [constantSliceHomEquiv_spec, Category.comp_id, sliceSourceHom_id, Category.id_comp]

/-- **Endomorphism rigidity along a `1`-connective base `K`.**
An endomorphism `α : k × A ⟶ k × A` in `h(X_{/k})` (equivalently, in `Disc(X_{/k})` or in
`CommGrp (Disc(X_{/k}))`) is the identity if and only if its restriction `constantSliceHomEquiv α`
to `A` in `hX` is the identity! -/
theorem constantSliceEnd_eq_id_iff (hX : IsInfinityTopos.{u, u + 1} X)
    {k A : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hA : IsTruncatedObject 0 A)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (α : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶
      HomotopyCategory.mk (overcategoryVertex πA₁)) :
    α = 𝟙 _ ↔ constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ α = 𝟙 _ := by
  let e := constantSliceHomEquiv hX hk hA hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂
  have hid : e (𝟙 _) = 𝟙 _ := constantSliceHomEquiv_id hX hk hA hqA hlimA hA₁ hA₂
  exact ⟨fun h ↦ h ▸ hid, fun h ↦ e.injective (h.trans hid.symm)⟩

/-- Any section `s_u : A ⟶ k × A` of `πA₂ : k × A ⟶ A` (for instance `⟨!_A ≫ u, id_A⟩` induced by
a point `u : 1_X ⟶ k`) computes `constantSliceHomEquiv α` by precomposition! -/
theorem constantSliceHomEquiv_eq_of_section (hX : IsInfinityTopos.{u, u + 1} X)
    {k A B : X _⦋0⦌} (hk : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) k)
    (hB : IsTruncatedObject 0 B)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qB : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqB : simplicialJoinInr _ _ ≫ qB = coprod.desc (SSet.const k) (SSet.const B))
    (hlimB : IsLimitDiagram qB)
    {πB₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qB)) k}
    {πB₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qB)) B}
    (hB₁ : SSet.yonedaEquiv.symm πB₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qB)
    (hB₂ : SSet.yonedaEquiv.symm πB₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qB)
    (s : HomotopyCategory.mk A ⟶
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)))
    (hs : s ≫ homMk πA₂ = 𝟙 _)
    (α : HomotopyCategory.mk (overcategoryVertex πA₁) ⟶ HomotopyCategory.mk (overcategoryVertex πB₁)) :
    constantSliceHomEquiv hX hk hB hqA hlimA hA₁ hA₂ hqB hlimB hB₁ hB₂ α =
      s ≫ sliceSourceHom α ≫ homMk πB₂ := by
  rw [← constantSliceHomEquiv_spec hX hk hB hqA hlimA hA₁ hA₂ hqB hlimB hB₁ hB₂ α,
    ← Category.assoc, hs, Category.id_comp]

/-- Existence of a section `s_u : A ⟶ k × A` over any arrow `u_A : A ⟶ k` (in particular
`!_A ≫ u` for any point `u : 1_X ⟶ k`). -/
theorem exists_section_of_product_snd {k A : X _⦋0⦌}
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const k) (SSet.const A))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) k}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (uA : Edge A k) :
    ∃ s : HomotopyCategory.mk A ⟶
        HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)),
      s ≫ homMk πA₁ = homMk uA ∧ s ≫ homMk πA₂ = 𝟙 _ := by
  obtain ⟨k_slice, hk_slice⟩ := hlimA.exists_sliceSourceHom_comp_eq hqA hA₁ hA₂ uA (𝟙 _)
  exact ⟨sliceSourceHom k_slice, sliceSourceHom_comp_homMk k_slice, hk_slice⟩

end ConnectivityRigidity

/-! ## Section 4: Banded `n`-gerbe mapping spaces (HTT Lemma 7.2.2.24) -/

section BandedGerbeLemma

variable {X : SSet.{u + 1}} [X.Quasicategory]

omit [X.Quasicategory] in
/-- The underlying vertex of an object of `truncatedObjects 0 X` is `0`-truncated. -/
theorem isTruncatedObject_zero_val (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) :
    IsTruncatedObject 0 A.val :=
  (mem_fullSubcategory_obj_zero _ _).1 A.property

/-- **Explicit Proposition 7.2.2.12 + banding compatibility input for HTT Lemma 7.2.2.24.**
Let `X` be an `∞`-topos, `n = m + 1 ≥ 1`, `A` a discrete object of `X` equipped with a binary
product `K × A` over `K = target(u)`, `u : 1_X ⟶ K` an Eilenberg–MacLane object of degree `n`,
and `x` an `n`-gerbe.

This structure packages:
1. The categorical equivalence `F : EM_n(X) ⟶ N(𝒢)` of HTT Proposition 7.2.2.12 into the nerve of
   an ordinary category `𝒢` with a faithful forgetful functor `U : 𝒢 ⥤ Disc(X)` (namely
   `Grp(Disc(X))` for `n = 1` and `CommGrp(Disc(X))` for `n ≥ 2`).
2. The classifying isomorphisms `F(u) ≅ A_𝒢` (saying `u` is classified by `A`) and `F(g) ≅ A_𝒢`
   for every `g : 1_X ⟶ x` (coming from pulling back the fixed banding `φ : π_n x ≃ x × A` along
   `g`).
3. The printed induced slice endomorphism `inducedSliceEnd f : K × A ⟶ K × A` in `h(X_{/K})`
   (representing `A × K ≃ π_n K → f^*(π_n x) → A × K`), together with the compatibility that its
   restriction to `A` along `1`-connectivity rigidity (`constantSliceHomEquiv`) agrees with the
   underlying morphism of `classifyingIso_u⁻¹ ≫ F(α) ≫ classifyingIso_g` in `hX`. -/
structure BandedGerbeEMInput (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful] where
  /-- The homotopy-group equivalence `π_n : EM_n(X) ⟶ N(𝒢)` of HTT Proposition 7.2.2.12. -/
  F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢
  /-- `F` is a categorical equivalence. -/
  isEquiv : SimplicialMap.IsCategoricalEquivalence F
  /-- The coefficient object `A` lifted to `𝒢` (e.g., `Grp(Disc X)` or `CommGrp(Disc X)`). -/
  A_obj : 𝒢
  /-- Identification of the underlying discrete object of `A_obj` with `A`. -/
  U_A_iso : U.obj A_obj ≅ HomotopyCategory.mk A
  /-- Identification `F(u) ≅ A_obj` witnessing that `u : 1_X ⟶ K` is classified by `A`. -/
  classifyingIso_u :
    (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory F).obj
        (HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu))) ≅ A_obj
  /-- Identification `F(g) ≅ A_obj` for each point `g : 1_X ⟶ x` (pullback of `φ : π_n x ≃ x × A`
  along `g`). -/
  classifyingIso_g : ∀ (g : ArrowShape.{u + 1} ⟶ X) (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hy : targetPoint ≫ g = SSet.const x),
    (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory F).obj
        (HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
          (by rw [hy, SSet.yonedaEquiv_const]; exact hx)))) ≅ A_obj
  /-- For each homotopy class `f : K ⟶ x`, the printed composite
  `A × K ≃ π_n K → f^*(π_n x) → A × K` as an endomorphism of `K × A` in `h(X_{/K})`. -/
  inducedSliceEnd :
    (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x) →
      (HomotopyCategory.mk (overcategoryVertex πA₁) ⟶
        HomotopyCategory.mk (overcategoryVertex πA₁))
  /-- Compatibility between the slice composite `inducedSliceEnd f` (restricted to `A` via
  `1`-connectivity rigidity) and the pointed homotopy-group functor `F` on morphisms `α : u ⟶ g`
  over `f`. -/
  pullback_compat : ∀ (g : ArrowShape.{u + 1} ⟶ X) (h : sourcePoint ≫ g = sourcePoint ≫ u)
    (hy : targetPoint ≫ g = SSet.const x)
    (α : HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
      HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
        (by rw [hy, SSet.yonedaEquiv_const]; exact hx))),
    let f : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x :=
      eqToHom ((congrArg HomotopyCategory.mk
            (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
            (mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α ≫
        eqToHom ((mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
            ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h
              (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans
              (by rw [hy, SSet.yonedaEquiv_const]))))
    constantSliceHomEquiv hX (isNConnectiveObject_one_of_isGerbe_succ hu)
      (isTruncatedObject_zero_val A)
      hqA hlimA hA₁ hA₂ hqA hlimA hA₁ hA₂ (inducedSliceEnd f) =
      discreteHomVal (U_A_iso.inv ≫
        U.map (classifyingIso_u.inv ≫
          (nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map α) ≫
          (classifyingIso_g g h hy).hom) ≫
        U_A_iso.hom)

/-- The predicate on homotopy classes `f : K ⟶ x` selecting the identity-band summand
`Map^φ_X(K(A, n), X)` of HTT Lemma 7.2.2.24: those maps `f` for which the composite
`A × K ≃ π_n K → f^*(π_n x) → A × K` is the identity in `Disc(X_{/K})`. -/
def BandedGerbeEMInput.homPred {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {u : ArrowShape.{u + 1} ⟶ X} {x : X _⦋0⦌}
    {ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u))}
    {hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u))}
    {hx : IsGerbe (m + 1) x}
    {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val)}
    {hlimA : IsLimitDiagram qA}
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    {hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA}
    {hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA}
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X} [U.Faithful]
    (inp : BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U) :
    (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u)) ⟶ HomotopyCategory.mk x) → Prop :=
  fun f ↦ inp.inducedSliceEnd f = 𝟙 _

/-- A categorical equivalence between quasicategories induces a fully faithful functor on homotopy
categories. -/
private theorem isEquivalence_mapHomotopyCategory_of_isCategoricalEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : SimplicialMap.IsCategoricalEquivalence F) :
    (SSet.mapHomotopyCategory F).Full ∧ (SSet.mapHomotopyCategory F).Faithful := by
  have hFF := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp F).1
    (isFullyFaithful_of_isCategoricalEquivalence hF)
  have hbij (a b : C _⦋0⦌) : Function.Bijective
      (fun m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
        (SSet.mapHomotopyCategory F).map m) := by
    have hL := hFF a b
    rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hL
    have hpi := bijective_mapπ₀_of_hasSimplicialHomotopyInverse hL
    have heq : (fun m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b ↦
        (SSet.mapHomotopyCategory F).map m) =
        (leftMappingSpaceComponentsEquiv (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)) ∘
        (mapπ₀ (leftMappingSpaceMap F a b)) ∘
        (leftMappingSpaceComponentsEquiv a b).symm := by
      funext m
      simp only [Function.comp_apply]
      rw [leftMappingSpaceComponentsEquiv_naturality, Equiv.apply_symm_apply]
    rw [heq]
    exact (leftMappingSpaceComponentsEquiv _ _).bijective.comp
      (hpi.comp (leftMappingSpaceComponentsEquiv a b).symm.bijective)
  refine ⟨⟨fun {X' Y'} f ↦ ?_⟩, ⟨fun {X' Y'} f g hfg ↦ ?_⟩⟩
  · induction X' using HomotopyCategory.rec with
    | mk a =>
      induction Y' using HomotopyCategory.rec with
      | mk b =>
        obtain ⟨m, hm⟩ := (hbij a b).2 f
        exact ⟨m, hm⟩
  · induction X' using HomotopyCategory.rec with
    | mk a =>
      induction Y' using HomotopyCategory.rec with
      | mk b =>
        exact (hbij a b).1 hfg

/-- **HTT Lemma 7.2.2.24 (trivial Kan fibration, conditional).**
Let `X` be an `∞`-topos, `n = m + 1 ≥ 1`, `A` a discrete object of `X` with binary product `K × A`,
`u : 1_X ⟶ K` an Eilenberg–MacLane object of degree `n`, and `x` an `n`-gerbe. Relative to
Proposition 7.2.2.12 plus an unformalized banding compatibility (`classifyingIso_g`,
`inducedSliceEnd`, `pullback_compat`, packaged in `BandedGerbeEMInput`), precomposition with `u`
restricted to the identity-band summand `Map^φ_X(K, x)` is a trivial Kan fibration onto
`Map_X(1_X, x)`. -/
theorem rlp_monomorphisms_bandedGerbePrecomposition (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (inp : BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U) :
    (monomorphisms SSet.{u + 1}).rlp
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x inp.homPred)) := by
  refine rlp_monomorphisms_summandPrecompositionMap_of_emEquiv inp.F inp.isEquiv u x ht hu hx
    inp.homPred (fun g h hy ↦ ?_)
  have ⟨hFull, hFaith⟩ := isEquivalence_mapHomotopyCategory_of_isCategoricalEquivalence inp.isEquiv
  let Φ : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).HomotopyCategory ⥤ 𝒢 :=
    SSet.mapHomotopyCategory inp.F ⋙ (nerveHomotopyEquiv 𝒢).functor
  have : Φ.Full := inferInstance
  have : Φ.Faithful := inferInstance
  let targetHom :
      Φ.obj (HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu)) ⟶
      Φ.obj (HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
        (by rw [hy, SSet.yonedaEquiv_const]; exact hx))) :=
    inp.classifyingIso_u.hom ≫ (inp.classifyingIso_g g h hy).inv
  have hchar : ∀ α : HomotopyCategory.mk (emVertexOfSliceArrow u u ht rfl hu) ⟶
        HomotopyCategory.mk (emVertexOfSliceArrow u g ht h
          (by rw [hy, SSet.yonedaEquiv_const]; exact hx)),
      inp.homPred (eqToHom ((congrArg HomotopyCategory.mk
            (arrowEndpoint_one_emVertexOfSliceArrow u u ht rfl hu).symm).trans
            (mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α ≫
        eqToHom ((mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
            ((arrowEndpoint_one_emVertexOfSliceArrow u g ht h
              (by rw [hy, SSet.yonedaEquiv_const]; exact hx)).trans
              (by rw [hy, SSet.yonedaEquiv_const]))))) ↔
      Φ.map α = targetHom := by
    intro α
    unfold BandedGerbeEMInput.homPred
    rw [constantSliceEnd_eq_id_iff hX (isNConnectiveObject_one_of_isGerbe_succ hu)
      (isTruncatedObject_zero_val A) hqA hlimA hA₁ hA₂]
    rw [inp.pullback_compat g h hy α]
    have hid_val : (𝟙 (HomotopyCategory.mk A.val) : HomotopyCategory.mk A.val ⟶ _) =
        discreteHomVal (𝟙 (HomotopyCategory.mk A : discreteObjectsCategory X)) :=
      ((SSet.mapHomotopyCategory (truncatedObjects 0 X).ι).map_id (HomotopyCategory.mk A)).symm
    rw [hid_val]
    constructor
    · intro hval
      have hdisc := bijective_discreteHomVal.1 hval
      have hU : U.map (inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom) =
          U.map (𝟙 inp.A_obj) := by
        rw [U.map_id]
        have h1 := congrArg (inp.U_A_iso.hom ≫ · ≫ inp.U_A_iso.inv) hdisc
        simpa only [Φ, Functor.comp_map, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Iso.hom_inv_id_assoc, Category.id_comp] using h1
      have hG := U.map_injective hU
      have h2 := congrArg (inp.classifyingIso_u.hom ≫ · ≫ (inp.classifyingIso_g g h hy).inv) hG
      simpa only [targetHom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc, Category.id_comp] using h2
    · intro hΦ
      have hG : inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom =
          𝟙 inp.A_obj := by
        rw [hΦ]
        dsimp only [targetHom]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]
      change discreteHomVal (inp.U_A_iso.inv ≫
        U.map (inp.classifyingIso_u.inv ≫ Φ.map α ≫ (inp.classifyingIso_g g h hy).hom) ≫
        inp.U_A_iso.hom) = _
      rw [hG, U.map_id, Category.id_comp, Iso.inv_hom_id]
  obtain ⟨α₀, hα₀⟩ := Φ.map_surjective targetHom
  exact ⟨α₀, (hchar α₀).2 hα₀, fun α hα ↦ Φ.map_injective (((hchar α).1 hα).trans hα₀.symm)⟩

/-- **HTT Lemma 7.2.2.24 (homotopy equivalence, conditional), relative to Proposition 7.2.2.12 plus
an unformalized banding compatibility (`classifyingIso_g`, `inducedSliceEnd`, `pullback_compat`,
packaged in `BandedGerbeEMInput`).** -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 1) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (inp : BandedGerbeEMInput hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x inp.homPred)) :=
  LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_bandedGerbePrecomposition hX m u x ht hu hx A hqA hlimA hA₁ hA₂ 𝒢 U inp)

/-- **HTT Lemma 7.2.2.24 for `n = 1` with `𝒢 = Grp(Disc(X))` (conditional).**
Specializes `hasSimplicialHomotopyInverse_bandedGerbePrecomposition` to degree `1` and the
ordinary category `Grp (discreteObjectsCategory X)` of group objects of `Disc(X)` from
Proposition 7.2.2.12(2), relative to `BandedGerbeEMInput` (Proposition 7.2.2.12 plus the
unformalized banding compatibility fields `classifyingIso_g`, `inducedSliceEnd`, and
`pullback_compat`). -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe 1 x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (inp : BandedGerbeEMInput hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
      (Grp (discreteObjectsCategory X)) (Grp.forget (discreteObjectsCategory X))) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x inp.homPred)) :=
  hasSimplicialHomotopyInverse_bandedGerbePrecomposition hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
    (Grp (discreteObjectsCategory X)) (Grp.forget (discreteObjectsCategory X)) inp

/-- **HTT Lemma 7.2.2.24 for `n = m + 2 ≥ 2` with `𝒢 = CommGrp(Disc(X))` (conditional).**
Specializes `hasSimplicialHomotopyInverse_bandedGerbePrecomposition` to degree `m + 2 ≥ 2` and the
ordinary category `CommGrp (discreteObjectsCategory X)` of abelian group objects of `Disc(X)` from
Proposition 7.2.2.12(3), relative to `BandedGerbeEMInput` (Proposition 7.2.2.12 plus the
unformalized banding compatibility fields `classifyingIso_g`, `inducedSliceEnd`, and
`pullback_compat`). -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 2) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    (inp : BandedGerbeEMInput hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
      (CommGrp (discreteObjectsCategory X)) (CommGrp.forget (discreteObjectsCategory X))) :
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x inp.homPred)) :=
  hasSimplicialHomotopyInverse_bandedGerbePrecomposition hX (m + 1) u x ht hu hx A hqA hlimA
    hA₁ hA₂ (CommGrp (discreteObjectsCategory X)) (CommGrp.forget (discreteObjectsCategory X)) inp

end BandedGerbeLemma

end

end HigherToposTheory.BandedGerbeMappingSpaces
