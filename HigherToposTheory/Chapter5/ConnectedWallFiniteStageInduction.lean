module

public import HigherToposTheory.Chapter5.SimplicialUniversalCover
public import HigherToposTheory.Chapter5.WallComponentGluing
public import HigherToposTheory.Chapter5.WallCoverAttachmentComparison
public import HigherToposTheory.Chapter5.WallDiskClasses
public import HigherToposTheory.Chapter5.WallPiOneAssembly

import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter5.FiniteKanFundamentalGroupModels
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Connected Wall finite-stage invariant and induction driver

For the general (non-simply-connected) Wall finiteness converse of
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
(April 2017, printed pp. 422–423; [Wall, *Finiteness Conditions for CW-Complexes*, §1–2]),
a connected compact Kan complex `X` equipped with a fundamental-group classifying map
`α : X ⟶ BG G` is approximated inductively by finite path-connected simplicial sets
`f : K ⟶ X` whose lifted covers `simplicialCover (f ≫ α)` are simply connected and whose
lifted mapping-cylinder pairs `mappingCylinderPair (simplicialCover.map f α)` have
vanishing relative integral homology through stage `d`.

This module supplies:
1. `ConnectedWallStage` and `HasConnectedWallStage`: the finite-stage invariant over `(X, α)`.
2. Universal-cover recognition for arbitrary (possibly non-Kan) simplicial sources
   inducing a based `End`-map bijection on `SSet.FundamentalGroupoid`
   (`simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end`),
   and concrete initial stage theorems at `d = 1` from a finite `π₁`-source, a finite CW
   model, or a compact connected Kan complex (`initialConnectedWallStage_of_piOneSource`,
   `exists_initialConnectedWallStage_of_finiteCellModel`,
   `exists_initialConnectedWallStage_of_isCompactObject`).
3. Relative Hurewicz disk-class generation in the universal cover at every positive stage
   (`ConnectedWallStage.wallDiskClassesSurjective_cover`), homotopy transport
   (`ConnectedWallStage.ofHomotopy`), and the group-ring relative basis bridge
   (`ConnectedWallStage.relativeCoverAttachmentBasis`).
4. Universal-cover homological Whitehead closure
   (`simplicialGeometricWeakEquivalences_coverMap_of_acyclic`), an unconditional
   trivial-group descent specialization (`simplicialGeometricWeakEquivalences_of_coverMap_punit`),
   and the finite-stage induction drivers (`connectedWallStage_induction`,
   `connectedWallStage_induction_of_diskSurjective`, `connectedWallConverse_driver`,
   `connectedWallConverse_components_driver`) parameterized cleanly by the step attachment,
   top-degree basis closure, and covering-space weak-equivalence descent interfaces.
-/

public section

open CategoryTheory Limits HomologicalComplex Opposite SSet
open HigherToposTheory.RelativeDiskAttachment HigherToposTheory.WallBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.ConnectedWallInduction

noncomputable section

private abbrev integralCoefficients : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-! ### Part 1: Truncated cylinder homology invariance and simplicial cover recognition -/

/-- The relative homology of the mapping cylinder of a map vanishes through degree `d`
exactly when the map induces isomorphisms below `d` and an epimorphism in degree `d`. -/
private theorem cylinderHomology_vanishingThrough_iff {A B : SSet.{u}} (f : A ⟶ B)
    (R : AddCommGrpCat.{u}) (d : ℕ) :
    (∀ k ≤ d, IsZero ((mappingCylinderPair f).homology R k)) ↔
      (∀ k < d, IsIso (SSet.homologyMap f R k)) ∧ Epi (SSet.homologyMap f R d) := by
  let P := mappingCylinderPair f
  have hWeak : simplicialGeometricWeakEquivalences (cylProj f) :=
    RealizedMappingCylinder.projection_isWeakHomotopyEquivalence f
  have hQ := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hWeak
  have hProj (k : ℕ) : IsIso (SSet.homologyMap (cylProj f) R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hComp (k : ℕ) : SSet.homologyMap (cylLeft f) R k ≫ SSet.homologyMap (cylProj f) R k =
      SSet.homologyMap f R k := by rw [← SSet.homologyMap_comp, cylLeft_comp_proj]
  have hLift (k : ℕ) : SSet.homologyMap (cylLeft f) R k =
      SSet.homologyMap f R k ≫ inv (SSet.homologyMap (cylProj f) R k) := by
    rw [← hComp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  constructor
  · intro h
    constructor
    · intro k hk
      have : IsIso (SSet.homologyMap (cylLeft f) R k) :=
        isIso_homologyMap_of_isZero_pairHomology P R k (h k (Nat.le_of_lt hk)) (h (k + 1) hk)
      rw [← hComp]
      infer_instance
    · have : Epi (SSet.homologyMap (cylLeft f) R d) :=
        (P.homology_exact₂ R d).epi_f ((h d le_rfl).eq_of_tgt _ _)
      rw [← hComp]
      infer_instance
  · rintro ⟨hIso, hEpi⟩ k hk
    have hEpiLeft : Epi (SSet.homologyMap (cylLeft f) R k) := by
      have : Epi (SSet.homologyMap f R k) := by
        rcases lt_or_eq_of_le hk with h | rfl
        · have := hIso k h
          infer_instance
        · exact hEpi
      rw [hLift]
      infer_instance
    have hπ : P.homologyπ R k = 0 :=
      zero_of_epi_comp (SSet.homologyMap (cylLeft f) R k) (P.homologyMap_hom_homologyπ R k)
    cases k with
    | zero => exact IsZero.of_epi_eq_zero _ hπ
    | succ k =>
      have : IsIso (SSet.homologyMap f R k) := hIso k (by omega)
      have : Mono (SSet.homologyMap (cylLeft f) R k) := by
        rw [hLift]
        infer_instance
      have hδ : P.homologyδ R (k + 1) k rfl = 0 :=
        zero_of_comp_mono (SSet.homologyMap (cylLeft f) R k) (P.homologyδ_comp R (k + 1) k rfl)
      exact (P.homology_exact₃ R (k + 1) k rfl).isZero_of_both_zeros hπ hδ

/-- Truncated mapping-cylinder relative homology vanishing transports along a
homotopy-commutative square `f ≫ j ≃ i ≫ g` whose vertical comparisons are geometric weak
equivalences. -/
theorem cylinderHomology_vanishingThrough_iff_of_homotopySquare
    {A B A' B' : SSet.{u}} (f : A ⟶ B) (g : A' ⟶ B') (i : A ⟶ A') (j : B ⟶ B')
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j)
    (H : SSet.Homotopy (f ≫ j) (i ≫ g)) (R : AddCommGrpCat.{u}) (d : ℕ) :
    (∀ k ≤ d, IsZero ((mappingCylinderPair f).homology R k)) ↔
      ∀ k ≤ d, IsZero ((mappingCylinderPair g).homology R k) := by
  have qi := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hi
  have qj := quasiIso_chainComplexMap_of_geometricWeakEquivalence R hj
  have hiIso (k : ℕ) : IsIso (SSet.homologyMap i R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hjIso (k : ℕ) : IsIso (SSet.homologyMap j R k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  have hSquare (k : ℕ) : SSet.homologyMap f R k ≫ SSet.homologyMap j R k =
      SSet.homologyMap i R k ≫ SSet.homologyMap g R k := by
    simpa only [SSet.homologyMap_comp] using H.congr_homologyMap R k
  have hg (k : ℕ) : SSet.homologyMap g R k =
      inv (SSet.homologyMap i R k) ≫ SSet.homologyMap f R k ≫ SSet.homologyMap j R k := by
    rw [hSquare k, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hf (k : ℕ) : SSet.homologyMap f R k =
      SSet.homologyMap i R k ≫ SSet.homologyMap g R k ≫ inv (SSet.homologyMap j R k) := by
    rw [← Category.assoc, ← hSquare k, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [cylinderHomology_vanishingThrough_iff f R d, cylinderHomology_vanishingThrough_iff g R d]
  constructor
  · rintro ⟨hIso, hEpi⟩
    constructor
    · intro k hk
      have := hIso k hk
      rw [hg k]
      infer_instance
    · rw [hg d]
      infer_instance
  · rintro ⟨hIso, hEpi⟩
    constructor
    · intro k hk
      have := hIso k hk
      rw [hf k]
      infer_instance
    · rw [hf d]
      infer_instance

private theorem toFundamentalGroupoid_natural {X Y : SSet.{u}} (f : X ⟶ Y) :
    mapHomotopyCategory f ⋙ toFundamentalGroupoid Y =
      toFundamentalGroupoid X ⋙ mapFundamentalGroupoid f := by
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  let e' : SSet.Edge x y := SSet.Edge.ofTruncated e
  change (toFundamentalGroupoid Y).map
      ((mapHomotopyCategory f).map (SSet.HomotopyCategory.homMk e')) =
    𝟙 _ ≫ (mapFundamentalGroupoid f).map
      ((toFundamentalGroupoid X).map (SSet.HomotopyCategory.homMk e')) ≫ 𝟙 _
  simp

private theorem isConnected_of_pathConnectedSpace_toTop (K : SSet.{u})
    [PathConnectedSpace (toTop.obj K)] : K.IsConnected := by
  let e := realizationComponentEquiv K
  have hne : Nonempty (π₀ K) := ⟨e.symm (ZerothHomotopy.mk (Classical.arbitrary _))⟩
  have hsub : Subsingleton (π₀ K) := e.injective.subsingleton
  exact (SSet.isConnected_iff_nonempty_unique K).2 ⟨⟨⟨Classical.arbitrary _⟩, fun _ ↦ hsub.elim _ _⟩⟩

private theorem pathConnectedSpace_toTop_of_isConnected (X : SSet.{u}) [X.IsConnected] :
    PathConnectedSpace (toTop.obj X) := by
  let e := realizationComponentEquiv X
  have hne : Nonempty (ZerothHomotopy (toTop.obj X)) := ⟨e (Classical.arbitrary _)⟩
  have hsub : Subsingleton (ZerothHomotopy (toTop.obj X)) := e.symm.injective.subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.2 ⟨hne, hsub⟩

private theorem bijective_map_iff_of_functor_eq {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) (x : C) :
    Function.Bijective (F.map (X := x) (Y := x)) ↔
      Function.Bijective (G.map (X := x) (Y := x)) := by
  subst h
  rfl

/-- On Kan complexes, a based `End`-map bijection on `SSet.FundamentalGroupoid` yields the
corresponding based `End`-map bijection on `SSet.HomotopyCategory`. -/
theorem bijective_mapHomotopyCategory_of_bijective_mapFundamentalGroupoid
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (a : A _⦋0⦌)
    (hf : Function.Bijective ((mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk a) (Y := SSet.FundamentalGroupoid.mk a))) :
    Function.Bijective ((mapHomotopyCategory f).map
      (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk a)) := by
  let eA := Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid A)
  let eB := Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid B)
  have hFA : Function.Bijective ((toFundamentalGroupoid A).map
      (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk a)) :=
    eA.fullyFaithfulFunctor.map_bijective _ _
  have hFB : Function.Bijective ((toFundamentalGroupoid B).map
      (X := (mapHomotopyCategory f).obj (HomotopyCategory.mk a))
      (Y := (mapHomotopyCategory f).obj (HomotopyCategory.mk a))) :=
    eB.fullyFaithfulFunctor.map_bijective _ _
  have hComp : Function.Bijective
      ((mapHomotopyCategory f ⋙ toFundamentalGroupoid B).map
        (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk a)) := by
    rw [bijective_map_iff_of_functor_eq (toFundamentalGroupoid_natural f) (HomotopyCategory.mk a)]
    exact hf.comp hFA
  exact (Function.Bijective.of_comp_iff' hFB _).1 hComp

/-- Universal-cover recognition for an arbitrary (possibly non-Kan) path-connected simplicial
set `K` mapping to a connected Kan complex `X` with a fundamental-group classifying map
`α : X ⟶ BG G`: if `f : K ⟶ X` induces a bijection on based endomorphisms of
`SSet.FundamentalGroupoid` at some vertex `k₀ : K _⦋0⦌`, then the realized pulled-back
cover `|simplicialCover (f ≫ α)|` is simply connected. -/
theorem simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end
    {G : Type u} [Group G] {K X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    (f : K ⟶ X) [PathConnectedSpace (toTop.obj K)] (k₀ : K _⦋0⦌)
    (hf : Function.Bijective ((mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk k₀) (Y := SSet.FundamentalGroupoid.mk k₀))) :
    SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))) := by
  let RK := kanReplacement.obj K
  let η : K ⟶ RK := kanReplacementUnit.app K
  have hη : SSet.anodyneExtensions η := anodyneExtensions_kanReplacementUnit K
  let : RK.KanComplex := kanComplex_kanReplacement K
  have sq : CommSq f η (terminal.from X) (terminal.from RK) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hlift := (hη (terminal.from X) (HomotopicalAlgebra.mem_fibrations _)).sq_hasLift sq
  let f' : RK ⟶ X := hlift.exists_lift.some.l
  have hf' : η ≫ f' = f := hlift.exists_lift.some.fac_left
  have hηGeo : simplicialGeometricWeakEquivalences η :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions hη
  let : K.IsConnected := isConnected_of_pathConnectedSpace_toTop K
  have hπ₀Iso : IsIso (π₀Functor.map η) :=
    simplicialGeometricWeakEquivalences_invertedBy_components η hηGeo
  have hRKConn : RK.IsConnected := by
    let e : π₀ K ≃ π₀ RK := (asIso (π₀Functor.map η)).toEquiv
    exact (SSet.isConnected_iff_nonempty_unique RK).2
      ⟨⟨⟨e (Classical.arbitrary _)⟩, fun _ ↦ e.symm.injective.subsingleton.elim _ _⟩⟩
  let : RK.IsConnected := hRKConn
  let r₀ : RK _⦋0⦌ := η.app (op ⦋0⦌) k₀
  let : (mapFundamentalGroupoid η).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences hηGeo
  have hη_fg : Function.Bijective ((mapFundamentalGroupoid η).map
      (X := SSet.FundamentalGroupoid.mk k₀) (Y := SSet.FundamentalGroupoid.mk k₀)) :=
    (Functor.FullyFaithful.ofFullyFaithful (mapFundamentalGroupoid η)).map_bijective _ _
  have hF_fg : mapFundamentalGroupoid f = mapFundamentalGroupoid η ⋙ mapFundamentalGroupoid f' := by
    rw [← hf', mapFundamentalGroupoid, Functor.map_comp, SSet.Truncated.mapFundamentalGroupoid_comp]
    rfl
  have hf'_fg : Function.Bijective ((mapFundamentalGroupoid f').map
      (X := SSet.FundamentalGroupoid.mk r₀) (Y := SSet.FundamentalGroupoid.mk r₀)) := by
    rw [bijective_map_iff_of_functor_eq hF_fg (SSet.FundamentalGroupoid.mk k₀)] at hf
    exact (Function.Bijective.of_comp_iff _ hη_fg).1 hf
  have hf'_ho : Function.Bijective ((mapHomotopyCategory f').map
      (X := HomotopyCategory.mk r₀) (Y := HomotopyCategory.mk r₀)) :=
    bijective_mapHomotopyCategory_of_bijective_mapFundamentalGroupoid f' r₀ hf'_fg
  have hα_ff : (mapHomotopyCategory α).FullyFaithful :=
    simplicialCover.fullyFaithful_classifying_of_bijective_based_end α x₀ hα
  have hα_at : Function.Bijective ((mapHomotopyCategory α).map
      (X := (mapHomotopyCategory f').obj (HomotopyCategory.mk r₀))
      (Y := (mapHomotopyCategory f').obj (HomotopyCategory.mk r₀))) :=
    hα_ff.map_bijective _ _
  have hf'α_ho : Function.Bijective ((mapHomotopyCategory (f' ≫ α)).map
      (X := HomotopyCategory.mk r₀) (Y := HomotopyCategory.mk r₀)) := by
    have hF : mapHomotopyCategory (f' ≫ α) = mapHomotopyCategory f' ⋙ mapHomotopyCategory α :=
      congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f' α)
    rw [bijective_map_iff_of_functor_eq hF (HomotopyCategory.mk r₀)]
    exact hα_at.comp hf'_ho
  have hRK_sc : SimplyConnectedSpace (toTop.obj (simplicialCover (f' ≫ α))) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end (f' ≫ α) r₀ hf'α_ho
  have hCoverAnodyne : SSet.anodyneExtensions (simplicialCover.map η (f' ≫ α)) :=
    simplicialCover.anodyneExtensions_map hη (f' ≫ α)
  have hCoverGeo : simplicialGeometricWeakEquivalences (simplicialCover.map η (f' ≫ α)) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions hCoverAnodyne
  have hCoverSC : SimplyConnectedSpace (toTop.obj (simplicialCover (η ≫ f' ≫ α))) :=
    (realizedWhitehead (toTop.map (simplicialCover.map η (f' ≫ α))) hCoverGeo).simplyConnectedSpace
      (hY := hRK_sc)
  have hEq : η ≫ f' ≫ α = f ≫ α := by rw [← Category.assoc, hf']
  let e : simplicialCover (f ≫ α) ≅ simplicialCover (η ≫ f' ≫ α) :=
    eqToIso (congrArg simplicialCover hEq.symm)
  exact (TopCat.homeoOfIso (toTop.mapIso e)).toHomotopyEquiv.simplyConnectedSpace (hY := hCoverSC)

/-! ### Part 2: The connected Wall finite-stage invariant -/

/-- A connected Wall finite stage of degree `d` over a classified simplicial target
`α : X ⟶ BG G`.

It carries a finite path-connected simplicial complex `source`, a finite cell-assembly model
of `|source|`, a map `map : source ⟶ X`, simple connectivity of the realized pulled-back
cover `|simplicialCover (map ≫ α)|`, and vanishing of the integral relative homology of the
lifted mapping-cylinder pair `mappingCylinderPair (simplicialCover.map map α)` through
degree `d`. -/
structure ConnectedWallStage {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (d : ℕ) where
  source : SSet.{u}
  finite : source.Finite
  model : FiniteCellAssembly.Model (toTop.obj source)
  pathConnected : PathConnectedSpace (toTop.obj source)
  map : source ⟶ X
  simplyConnectedCover : SimplyConnectedSpace (toTop.obj (simplicialCover (map ≫ α)))
  relCoverHomologyZero :
    ∀ k ≤ d, IsZero ((mappingCylinderPair (simplicialCover.map map α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- Existence of a connected Wall finite stage of degree `d` over `α : X ⟶ BG G`. -/
@[expose] def HasConnectedWallStage {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (d : ℕ) : Prop :=
  Nonempty (ConnectedWallStage α d)

namespace ConnectedWallStage

variable {G : Type u} [Group G] {X : SSet.{u}} {α : X ⟶ BG G}

/-- A connected Wall stage of degree `d` also satisfies the stage invariant for any `d' ≤ d`. -/
@[expose] def weaken {d d' : ℕ} (h : d' ≤ d) (s : ConnectedWallStage α d) :
    ConnectedWallStage α d' where
  source := s.source
  finite := s.finite
  model := s.model
  pathConnected := s.pathConnected
  map := s.map
  simplyConnectedCover := s.simplyConnectedCover
  relCoverHomologyZero := fun k hk ↦ s.relCoverHomologyZero k (le_trans hk h)

/-- The lifted original mapping-cylinder pair `liftedMappingCylinderPair s.map α` has
vanishing integral relative homology through degree `d`. -/
theorem liftedMappingCylinderPair_homology_isZero {d : ℕ} (s : ConnectedWallStage α d)
    (k : ℕ) (hk : k ≤ d) :
    IsZero ((simplicialCover.liftedMappingCylinderPair s.map α).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) :=
  (s.relCoverHomologyZero k hk).of_iso
    ((SSetPair.homologyFunctor integralCoefficients.{u} k).mapIso
      (simplicialCover.mappingCylinderPairIso s.map α))

/-- Because `s.source` is finite, its pulled-back cover has finite simplicial dimension. -/
theorem cover_hasDimensionLT {d : ℕ} (s : ConnectedWallStage α d) :
    ∃ N : ℕ, (simplicialCover (s.map ≫ α)).HasDimensionLT N := by
  let := s.finite
  obtain ⟨N, hN⟩ := s.source.hasDimensionLT_of_finite
  let := hN
  exact ⟨N, simplicialCover.hasDimensionLT (s.map ≫ α) N⟩

open RealizedMappingCylinder in
/-- The truncated relative homology vanishing of a connected Wall stage implies vanishing
of the lower based relative homotopy sets of the realized lifted mapping cylinder. -/
theorem lowerRelativeHomotopy_cover {d : ℕ} (s : ConnectedWallStage α d)
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α))) :
    ∀ k < d, ∀ a : sourceSubspace (simplicialCover.map s.map α),
      Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange (simplicialCover.map s.map α) a)) := by
  let fCov := simplicialCover.map s.map α
  let := s.simplyConnectedCover
  let := hCoverX
  have hSource := simplyConnectedSpace_sourceSubspace fCov
  have hCyl := simplyConnectedSpace_cylinder fCov
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      let := hSource
      let := hCyl
      exact cylinderRange_relativeDegreeOne fCov
    | succ k =>
      apply firstNonzeroRelativeVanishing_cylinderRange fCov hCyl hSource (k + 1) (Nat.succ_pos k)
      · intro j hj
        exact ih j hj (lt_trans hj hk)
      · let e := (relativeSimplicialHomologyIsoSingularHomology
          integralCoefficients.{u} (k + 2)).app (mappingCylinderPair fCov)
        let e' := (SSetPair.homologyFunctor integralCoefficients.{u} (k + 2)).mapIso
          (singularPairIsoSubspace fCov)
        exact (s.relCoverHomologyZero (k + 2) (by omega)).of_iso (e ≪≫ e').symm

open RealizedMappingCylinder in
/-- At any positive stage `d`, relative Hurewicz in the simply connected universal cover
supplies oriented realized relative `(d + 1)`-disk representatives for every class in the
next relative homology group of the lifted mapping cylinder. -/
theorem wallDiskClassesSurjective_cover {d : ℕ} (s : ConnectedWallStage α d)
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α))) (hd : 0 < d) :
    WallDiskClassesSurjective (simplicialCover.map s.map α) (d + 1) := by
  let fCov := simplicialCover.map s.map α
  let := s.simplyConnectedCover
  let := hCoverX
  let := simplyConnectedSpace_cylinder fCov
  exact (firstNonzeroWallGeneration fCov (simplyConnectedSpace_sourceSubspace fCov) inferInstance d hd
    (s.lowerRelativeHomotopy_cover hCoverX)).2

/-- Specializes `WallCoverAttachmentComparison.exists_basis_realizedCoverRelativeHomology`
to a family of relative disks attached to the current connected Wall stage. -/
theorem relativeCoverAttachmentBasis {d n : ℕ} (s : ConnectedWallStage α d) {J : Type u}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair s.map)) n)
    (β : TopCat.toSSet.obj (toTop.obj (mappingCylinder s.map)) ⟶ BG G) :
    ∃ basis : Module.Basis J (MonoidAlgebra ℤ G) ((realizedCoverRelative disks β).homology n),
      ∀ j, basis j = (realizedCoverRelative disks β).homologyπ n (realizedCoverCellCycle disks β j) :=
  exists_basis_realizedCoverRelativeHomology disks β s.model

/-- Specializes `WallCoverAttachmentComparison.isZero_realizedCoverRelativeHomology`
to a family of relative disks attached to the current connected Wall stage. -/
theorem relativeCoverAttachmentHomology_isZero_of_ne {d n : ℕ} (s : ConnectedWallStage α d)
    {J : Type u}
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair s.map)) n)
    (β : TopCat.toSSet.obj (toTop.obj (mappingCylinder s.map)) ⟶ BG G)
    (k : ℕ) (hk : k ≠ n) :
    IsZero ((realizedCoverRelative disks β).homology k) :=
  isZero_realizedCoverRelativeHomology disks β s.model k hk

theorem ofHomotopy_simplyConnectedCover {d : ℕ} (s : ConnectedWallStage α d)
    {g : s.source ⟶ X} (H : SSet.Homotopy s.map g) :
    SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ α))) := by
  let e := simplicialCover.homotopyIso (simplicialCover.homotopyPostcomp H α)
  exact (TopCat.homeoOfIso (toTop.mapIso e.symm)).toHomotopyEquiv.simplyConnectedSpace
    (hY := s.simplyConnectedCover)

theorem ofHomotopy_relCoverHomologyZero {d : ℕ} (s : ConnectedWallStage α d)
    {g : s.source ⟶ X} (H : SSet.Homotopy s.map g) :
    ∀ k ≤ d, IsZero ((mappingCylinderPair (simplicialCover.map g α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
  let e := simplicialCover.homotopyIso (simplicialCover.homotopyPostcomp H α)
  let Hlift := simplicialCover.liftHomotopy α H
  have hH : SSet.Homotopy (simplicialCover.map s.map α ≫ 𝟙 (simplicialCover α))
      (e.hom ≫ simplicialCover.map g α) := by
    rw [Category.comp_id]
    exact Hlift
  have : IsIso e.hom := Iso.isIso_hom e
  exact (cylinderHomology_vanishingThrough_iff_of_homotopySquare
    (simplicialCover.map s.map α) (simplicialCover.map g α) e.hom (𝟙 _)
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.of_isIso _)
    hH integralCoefficients.{u} d).1 s.relCoverHomologyZero

/-- Transport a connected Wall finite stage along a simplicial homotopy of the stage map
into `X`, preserving both simple connectivity of the pulled-back cover and truncated
vanishing of relative cover homology. -/
@[expose] def ofHomotopy {d : ℕ} (s : ConnectedWallStage α d) {g : s.source ⟶ X}
    (H : SSet.Homotopy s.map g) : ConnectedWallStage α d where
  source := s.source
  finite := s.finite
  model := s.model
  pathConnected := s.pathConnected
  map := g
  simplyConnectedCover := ofHomotopy_simplyConnectedCover s H
  relCoverHomologyZero := ofHomotopy_relCoverHomologyZero s H

end ConnectedWallStage

/-! ### Part 3: Concrete initial stage at degree `1` -/

/-- Explicit bridge interface converting a realized based fundamental-group bijection on a
finite path-connected simplicial source over `X` into a simplicial fundamental-groupoid
`End`-map bijection at a base vertex of that source. -/
@[expose] def RealizedToSimplicialPiOneBridge (X : SSet.{u}) : Prop :=
  ∀ {K : SSet.{u}} [K.Finite] [PathConnectedSpace (toTop.obj K)] (f : K ⟶ X) (k : toTop.obj K),
    Function.Bijective (FundamentalGroup.map (toTop.map f).hom k) →
    ∃ k₀ : K _⦋0⦌, Function.Bijective ((mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk k₀) (Y := SSet.FundamentalGroupoid.mk k₀))

theorem finiteCellAssembly_model_of_finite (K : SSet.{u}) [K.Finite] :
    FiniteCellAssembly.Model (toTop.obj K) := by
  let := finite_realizationCWCells K
  exact FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex (realizationCW K)

theorem initialRelCoverHomologyZero_of_piOneSource
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {K : SSet.{u}} [PathConnectedSpace (toTop.obj K)]
    (f : K ⟶ X) (k₀ : K _⦋0⦌)
    (hf : Function.Bijective ((mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk k₀) (Y := SSet.FundamentalGroupoid.mk k₀))) :
    ∀ k ≤ 1, IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x₀ hα
  have hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))) :=
    simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α x₀ hα f k₀ hf
  let fCov := simplicialCover.map f α
  have hLow : ∀ k < 1, ∀ a : RealizedMappingCylinder.sourceSubspace fCov,
      Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange fCov a)) := by
    intro k hk
    have : k = 0 := by omega
    subst k
    let := RealizedMappingCylinder.simplyConnectedSpace_sourceSubspace fCov
    let := RealizedMappingCylinder.simplyConnectedSpace_cylinder fCov
    exact cylinderRange_relativeDegreeOne fCov
  let := RealizedMappingCylinder.simplyConnectedSpace_cylinder fCov
  obtain ⟨hRelSing, _⟩ := firstNonzeroWallGeneration fCov
    (RealizedMappingCylinder.simplyConnectedSpace_sourceSubspace fCov) inferInstance 1 Nat.zero_lt_one hLow
  exact fun k hk ↦ (hRelSing k hk).of_iso
    ((relativeSimplicialHomologyIsoSingularHomology integralCoefficients.{u} k).app
      (mappingCylinderPair fCov))

/-- **Concrete initial stage from a finite `π₁`-source**: any finite path-connected
simplicial set `K` with a map `f : K ⟶ X` into a connected Kan complex `X` inducing a
based `End`-map bijection on `SSet.FundamentalGroupoid` at `k₀ : K _⦋0⦌`, together with a
fundamental-group classifying map `α : X ⟶ BG G`, yields a concrete `ConnectedWallStage α 1`. -/
@[expose] def initialConnectedWallStage_of_piOneSource
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    {K : SSet.{u}} [K.Finite] [PathConnectedSpace (toTop.obj K)]
    (f : K ⟶ X) (k₀ : K _⦋0⦌)
    (hf : Function.Bijective ((mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk k₀) (Y := SSet.FundamentalGroupoid.mk k₀))) :
    ConnectedWallStage α 1 where
  source := K
  finite := inferInstance
  model := finiteCellAssembly_model_of_finite K
  pathConnected := inferInstance
  map := f
  simplyConnectedCover :=
    simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α x₀ hα f k₀ hf
  relCoverHomologyZero := initialRelCoverHomologyZero_of_piOneSource α x₀ hα f k₀ hf

/-- **Concrete initial stage from a topological finite cell model**: transfers a continuous
map `g : A ⟶ |X|` from a path-connected finite cell-assembly model `A` inducing a based
fundamental-group isomorphism into a finite simplicial `ConnectedWallStage α 1` via
`FiniteKanFundamentalGroupModels` and `RealizedToSimplicialPiOneBridge`. -/
theorem exists_initialConnectedWallStage_of_finiteCellModel
    {G : Type u} [Group G] {X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    (α : X ⟶ BG G) (x₀ : X _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    (hBridge : RealizedToSimplicialPiOneBridge X)
    {A : TopCat.{u}} (hA : FiniteCellAssembly.Model A) [PathConnectedSpace A]
    (g : A ⟶ toTop.obj X) (a : A)
    (hg : Function.Bijective (FundamentalGroup.map g.hom a)) :
    HasConnectedWallStage α 1 := by
  obtain ⟨K, hK, e, f, _, hπ⟩ :=
    exists_finite_originalKan_map_fundamentalGroup_transfer hA g
  let := hK
  have hKConn : PathConnectedSpace (toTop.obj K) := by
    refine ⟨⟨e.symm a⟩, fun b c ↦ ?_⟩
    obtain ⟨H⟩ := e.left_inv
    exact (show Joined (e.symm (e b)) b from ⟨H.evalAt b⟩).symm.trans
      (((PathConnectedSpace.joined (e b) (e c)).map e.invFun.continuous).trans ⟨H.evalAt c⟩)
  obtain ⟨k₀, hk₀⟩ := hBridge f (e.symm a) ((hπ a).2 hg)
  exact ⟨initialConnectedWallStage_of_piOneSource α x₀ hα f k₀ hk₀⟩

/-- **Concrete initial stage for a compact connected Kan complex**: combines the finite
`π₁`-source assembly (`WallPiOneAssembly.exists_finite_piOneSource_of_isCompactObject`),
the realized-to-simplicial `π₁` bridge, universal-cover recognition
(`SimplicialUniversalCover`), and relative Hurewicz at degree `1` to produce a concrete
`HasConnectedWallStage α 1`. -/
theorem exists_initialConnectedWallStage_of_isCompactObject
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    (hBridge : RealizedToSimplicialPiOneBridge X.obj) :
    HasConnectedWallStage α 1 := by
  let : X.obj.KanComplex := X.property
  let : PathConnectedSpace (toTop.obj X.obj) := pathConnectedSpace_toTop_of_isConnected X.obj
  obtain ⟨K, hK, hKConn, f, k, _, hf, _⟩ :=
    WallPiOneAssembly.exists_finite_piOneSource_of_isCompactObject X hCompact (realizedVertex x₀)
  let := hK
  let := hKConn
  obtain ⟨k₀, hk₀⟩ := hBridge f k hf
  exact ⟨initialConnectedWallStage_of_piOneSource α x₀ hα f k₀ hk₀⟩

/-! ### Part 4: Universal-cover homological Whitehead closure and descent interface -/

/-- **Universal-cover homological Whitehead closure**: if the lifted mapping-cylinder pair
`mappingCylinderPair (simplicialCover.map f α)` is integrally acyclic in every degree and
both realized covers are simply connected, then `simplicialCover.map f α` is a geometric
weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_coverMap_of_acyclic
    {G : Type u} [Group G] {K X : SSet.{u}} (α : X ⟶ BG G) (f : K ⟶ X)
    (hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hZero : ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) :
    simplicialGeometricWeakEquivalences (simplicialCover.map f α) :=
  simplyConnectedHomologicalWhitehead (simplicialCover.map f α) hCoverK hCoverX
    ((isZero_mappingCylinderPair_homology_iff (simplicialCover.map f α)
      integralCoefficients.{u}).1 hZero)

/-- Specialization of universal-cover homological Whitehead closure to a `ConnectedWallStage`. -/
theorem ConnectedWallStage.simplicialGeometricWeakEquivalences_coverMap_of_acyclic
    {G : Type u} [Group G] {X : SSet.{u}} {α : X ⟶ BG G} {d : ℕ}
    (s : ConnectedWallStage α d)
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hZero : ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map s.map α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) :
    simplicialGeometricWeakEquivalences (simplicialCover.map s.map α) :=
  ConnectedWallInduction.simplicialGeometricWeakEquivalences_coverMap_of_acyclic
    α s.map s.simplyConnectedCover hCoverX hZero

/-- Covering-space weak-equivalence descent holds unconditionally for the trivial group
`PUnit.{u + 1}`, because the covering projections are isomorphisms. -/
theorem simplicialGeometricWeakEquivalences_of_coverMap_punit
    {K X : SSet.{u}} (α : X ⟶ BG PUnit.{u + 1}) (f : K ⟶ X)
    (hCov : simplicialGeometricWeakEquivalences (simplicialCover.map f α)) :
    simplicialGeometricWeakEquivalences f := by
  let eK : simplicialCover (f ≫ α) ≅ K :=
    { hom := simplicialCover.projection (f ≫ α)
      inv :=
        { app := fun _ ↦ TypeCat.ofHom fun s ↦ (s, PUnit.unit)
          naturality := fun _ _ _ ↦ by ext s; exact Prod.ext rfl rfl }
      hom_inv_id := by ext _ ⟨_, _⟩; rfl
      inv_hom_id := by ext _ _; rfl }
  let eX : simplicialCover α ≅ X :=
    { hom := simplicialCover.projection α
      inv :=
        { app := fun _ ↦ TypeCat.ofHom fun s ↦ (s, PUnit.unit)
          naturality := fun _ _ _ ↦ by ext s; exact Prod.ext rfl rfl }
      hom_inv_id := by ext _ ⟨_, _⟩; rfl
      inv_hom_id := by ext _ _; rfl }
  have hsq : eK.inv ≫ simplicialCover.map f α ≫ eX.hom = f := by
    ext _ _
    rfl
  have : simplicialGeometricWeakEquivalences.{u}.IsMultiplicative := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have : IsIso eK.inv := Iso.isIso_inv eK
  have : IsIso eX.hom := Iso.isIso_hom eX
  rw [← hsq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hCov
      (simplicialGeometricWeakEquivalences.of_isIso _))

/-- An acyclic finite cover stage over `α : X ⟶ BG G` produces a finite simplicial model
of `X` once covering-space weak-equivalence descent is supplied for `α`. -/
theorem finiteOriginalKanModel_of_acyclicCoverStage
    {G : Type u} [Group G] {X : SSet.{u}} (α : X ⟶ BG G)
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hDescent : ∀ {K : SSet.{u}} (f : K ⟶ X),
      simplicialGeometricWeakEquivalences (simplicialCover.map f α) →
        simplicialGeometricWeakEquivalences f)
    {K : SSet.{u}} (hK : K.Finite) (f : K ⟶ X)
    (hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hZero : ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) :
    ∃ L : SSet.{u}, L.Finite ∧ ∃ g : L ⟶ X, simplicialGeometricWeakEquivalences g :=
  ⟨K, hK, f, hDescent f
    (simplicialGeometricWeakEquivalences_coverMap_of_acyclic α f hCoverK hCoverX hZero)⟩

/-- Unconditional finite-model closure from an acyclic cover stage when `G = PUnit.{u + 1}`. -/
theorem finiteOriginalKanModel_of_acyclicTrivialCoverStage
    {X : SSet.{u}} (α : X ⟶ BG PUnit.{u + 1})
    (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    {K : SSet.{u}} (hK : K.Finite) (f : K ⟶ X)
    (hCoverK : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hZero : ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map f α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) :
    ∃ L : SSet.{u}, L.Finite ∧ ∃ g : L ⟶ X, simplicialGeometricWeakEquivalences g :=
  finiteOriginalKanModel_of_acyclicCoverStage α hCoverX
    (fun f ↦ simplicialGeometricWeakEquivalences_of_coverMap_punit α f) hK f hCoverK hZero

/-! ### Part 5: Finite-stage induction drivers and full connected assembly interface -/

/-- Transition interface advancing a connected Wall finite stage from degree `m` to
degree `m + 1`, with universal-cover disk-class surjectivity in degree `m + 1` supplied
automatically by the induction driver. -/
@[expose] def ConnectedWallStepTransition {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (m : ℕ) : Prop :=
  ∀ s : ConnectedWallStage α m,
    WallDiskClassesSurjective (simplicialCover.map s.map α) (m + 1) →
      HasConnectedWallStage α (m + 1)

/-- Top-degree basis-attachment closure interface at stage `n`: given a connected Wall stage
of degree `n` together with universal-cover disk-class surjectivity in degree `n + 1`,
produces a finite simplicial source over `X` with simply connected pulled-back cover and
integrally acyclic lifted mapping-cylinder pair in all degrees. -/
@[expose] def ConnectedWallFinalBasisClosure {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (n : ℕ) : Prop :=
  ∀ s : ConnectedWallStage α n,
    WallDiskClassesSurjective (simplicialCover.map s.map α) (n + 1) →
      ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X,
        SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ α))) ∧
        ∀ k, IsZero ((mappingCylinderPair (simplicialCover.map g α)).homology
          (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- Generic finite-stage induction driver from an initial stage `d₀` to any target degree
`d ≥ d₀`, parameterized by a step transition for `d₀ ≤ m < d`. -/
theorem connectedWallStage_induction {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) {d₀ d : ℕ} (hBase : HasConnectedWallStage α d₀) (hd : d₀ ≤ d)
    (hStep : ∀ m, d₀ ≤ m → m < d → ConnectedWallStage α m → HasConnectedWallStage α (m + 1)) :
    HasConnectedWallStage α d := by
  induction d, hd using Nat.le_induction with
  | base => exact hBase
  | succ m hm ih =>
    obtain ⟨s⟩ := ih (fun k hkd hkm ↦ hStep k hkd (Nat.lt_succ_of_lt hkm))
    exact hStep m hm (Nat.lt_succ_self m) s

/-- Finite-stage induction driver that automatically feeds `WallDiskClassesSurjective`
in the universal cover to each step transition from `d₀ ≥ 1` up to `d ≥ d₀`. -/
theorem connectedWallStage_induction_of_diskSurjective {G : Type u} [Group G] {X : SSet.{u}}
    (α : X ⟶ BG G) (hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    {d₀ d : ℕ} (hd₀ : 0 < d₀) (hBase : HasConnectedWallStage α d₀) (hd : d₀ ≤ d)
    (hStep : ∀ m, d₀ ≤ m → m < d → ConnectedWallStepTransition α m) :
    HasConnectedWallStage α d :=
  connectedWallStage_induction α hBase hd fun m hm hmd s ↦
    hStep m hm hmd s (s.wallDiskClassesSurjective_cover hCoverX (lt_of_lt_of_le hd₀ hm))

/-- Starting from a compact connected Kan complex `X` and a fundamental-group classifying
map `α : X.obj ⟶ BG G`, repeating the step transition constructs a connected Wall finite
stage at any positive degree `d`. -/
theorem connectedWallStage_of_isCompactObject_every_positive_degree
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    (hBridge : RealizedToSimplicialPiOneBridge X.obj)
    (d : ℕ) (hd : 0 < d)
    (hStep : ∀ m, 1 ≤ m → m < d → ConnectedWallStepTransition α m) :
    HasConnectedWallStage α d := by
  let : X.obj.KanComplex := X.property
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x₀ hα
  have hBase : HasConnectedWallStage α 1 :=
    exists_initialConnectedWallStage_of_isCompactObject X hCompact α x₀ hα hBridge
  exact connectedWallStage_induction_of_diskSurjective α hCoverX Nat.zero_lt_one hBase hd hStep

/-- **Connected Wall finite-stage converse driver**: combines the concrete initial `π₁`-stage
(`exists_initialConnectedWallStage_of_isCompactObject`), finite-stage induction up to top
degree `n` (`connectedWallStage_induction_of_diskSurjective`), top-degree basis-attachment
closure (`ConnectedWallFinalBasisClosure`), universal-cover homological Whitehead closure
(`simplicialGeometricWeakEquivalences_coverMap_of_acyclic`), and covering-space
weak-equivalence descent to produce a finite simplicial model of the original compact
connected Kan complex `X`. -/
theorem connectedWallConverse_driver
    {G : Type u} [Group G] (X : KanCat.{u}) [X.obj.IsConnected]
    (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (α : X.obj ⟶ BG G) (x₀ : X.obj _⦋0⦌)
    (hα : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)))
    (hBridge : RealizedToSimplicialPiOneBridge X.obj)
    (n : ℕ) (hn : 0 < n)
    (hStep : ∀ m, 1 ≤ m → m < n → ConnectedWallStepTransition α m)
    (hFinal : ConnectedWallFinalBasisClosure α n)
    (hDescent : ∀ {K : SSet.{u}} (f : K ⟶ X.obj),
      simplicialGeometricWeakEquivalences (simplicialCover.map f α) →
        simplicialGeometricWeakEquivalences f) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  let : X.obj.KanComplex := X.property
  have hCoverX : SimplyConnectedSpace (toTop.obj (simplicialCover α)) :=
    simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x₀ hα
  obtain ⟨s⟩ := connectedWallStage_of_isCompactObject_every_positive_degree
    X hCompact α x₀ hα hBridge n hn hStep
  obtain ⟨K, hK, g, hCoverK, hZero⟩ :=
    hFinal s (s.wallDiskClassesSurjective_cover hCoverX hn)
  exact finiteOriginalKanModel_of_acyclicCoverStage α hCoverX hDescent hK g hCoverK hZero

private theorem isConnected_kanComponent (X : KanCat.{u}) (c : π₀ X.obj) :
    (kanComponent X c).obj.IsConnected := by
  have hPath : PathConnectedSpace (toTop.obj (kanComponent X c).obj) :=
    pathConnectedSpace_toTop_componentSubcomplex X.obj c
  exact isConnected_of_pathConnectedSpace_toTop (kanComponent X c).obj

/-- **Component-wise Wall converse driver**: reduces a general (possibly disconnected or
empty) compact Kan complex `X` to the connected Wall induction driver on each connected
component via `WallComponentGluing`. -/
theorem connectedWallConverse_components_driver
    (X : KanCat.{u}) (hCompact : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (hComp : ∀ c : π₀ X.obj,
      ∃ (G : Type u) (_ : Group G) (α : (kanComponent X c).obj ⟶ BG G)
        (x₀ : (kanComponent X c).obj _⦋0⦌),
        Function.Bijective ((mapHomotopyCategory α).map
          (X := HomotopyCategory.mk x₀) (Y := HomotopyCategory.mk x₀)) ∧
        RealizedToSimplicialPiOneBridge (kanComponent X c).obj ∧
        ∃ n : ℕ, 0 < n ∧
          (∀ m, 1 ≤ m → m < n → ConnectedWallStepTransition α m) ∧
          ConnectedWallFinalBasisClosure α n ∧
          (∀ {K : SSet.{u}} (f : K ⟶ (kanComponent X c).obj),
            simplicialGeometricWeakEquivalences (simplicialCover.map f α) →
              simplicialGeometricWeakEquivalences f)) :
    ∃ K : SSet.{u}, K.Finite ∧ ∃ g : K ⟶ X.obj, simplicialGeometricWeakEquivalences g := by
  refine exists_finite_originalKan_model_of_component_models X hCompact fun c ↦ ?_
  let : (kanComponent X c).obj.IsConnected := isConnected_kanComponent X c
  obtain ⟨G, _, α, x₀, hα, hBridge, n, hn, hStep, hFinal, hDescent⟩ := hComp c
  exact connectedWallConverse_driver (kanComponent X c)
    (isCompactObject_spaces_ofKan_component X hCompact c) α x₀ hα hBridge n hn hStep hFinal hDescent

end

end HigherToposTheory.ConnectedWallInduction
