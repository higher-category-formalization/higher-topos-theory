module

public import HigherToposTheory.Chapter7.BasisSheaves
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
public import HigherToposTheory.Chapter7.SheafBasisEquivalences
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter7.OpenInfSheaves
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Failure of basis sheaf restriction without intersection closure (HTT Warning 7.1.1.4)

Formalization of [HTT Warning 7.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=710)
(April 9, 2017, printed p. 692, PDF p. 710) and its positive contrast from the preceding paragraph
of §7.1.1.

Let `X` be a topological space and `B : Set (Opens X)` a basis for the topology of `X`, regarded as
a partially ordered set under inclusion. Then `B` inherits a Grothendieck topology whose covering
sieves on `U ∈ B` are the lower subsets `S ⊆ B` below `U` with `U ⊆ ⋃ V ∈ S, V`
(`IsBasisCoveringSieve`), and we define the full simplicial subcategory
`sheavesOfBasis X B C ⊆ Fun(N(Bᵒᵖ), C)` of `C`-valued sheaves on `B` (`IsBasisSheaf`).

1. **Positive contrast (intersection-closed bases and `B = Set.univ`)**:
   - When `B` is closed under binary intersections (`∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B`), restriction
     carries every sheaf on `X` to a basis sheaf on `B`
     (`isBasisSheaf_comp_basisInclusion_of_inter_closed`), giving
     `basisRestriction : Shv(X; C) ⟶ Shv(B; C)`.
   - If moreover `C` admits limits indexed by `{V ∈ B | V ≤ U}ᵒᵖ` for every open `U` (for instance
     `C = spaces.{u}` when `Small.{u} B`, such as for `paracompactOpenBasis` on a small paracompact
     Hausdorff space), then `basisRestriction` is a trivial Kan fibration
     (`trivialKanFibrations_basisRestriction_of_inter_closed`,
     `trivialKanFibrations_basisRestriction_spaces`) and hence a categorical equivalence.
   - When `B = Set.univ`, `basisRestriction` is an isomorphism of simplicial sets for any space `X`
     and any quasicategory `C`, with no limit assumptions (`isIso_basisRestriction_univ`).
2. **Failure without intersection closure (HTT Warning 7.1.1.4)**:
   - On the lifted infinite pseudosphere `PseudoSphereSpace.{u} = ULift (ULift PseudoSphere)`
     (`NonHypercompleteNoetherianSpace.lean`), the smallest open neighbourhoods of points form a
     topological basis `pseudoSphereSmallestOpenBasis` which is not closed under binary
     intersections (`isBasis_pseudoSphereSmallestOpenBasis`,
     `not_inter_closed_pseudoSphereSmallestOpenBasis`).
   - Every covering sieve on `U ∈ pseudoSphereSmallestOpenBasis` contains `U` itself
     (`mem_of_isBasisCoveringSieve_pseudoSphereSmallestOpenBasis`), so every presheaf on `B` is a
     basis sheaf (`isBasisSheaf_pseudoSphereSmallestOpenBasis`), `Shv(B; C) = Fun(N(Bᵒᵖ), C)`, and
     the canonical restriction functor
     `pseudoSphereBasisRestriction : Shv(X; spaces) ⟶ Shv(B; spaces)` is strictly defined.
   - Using the non-hypercomplete sheaf `F` of `exists_sheaf_pseudoSphere_isFinal_nhds`, whose values
     on all smallest open neighbourhoods are final while `F(⊤)` is not final, we prove that `F` and
     a final sheaf `T` are non-isomorphic in `hShv(X; spaces)` yet have isomorphic restrictions in
     `hShv(B; spaces)` (`exists_nonIso_sheaves_with_iso_basisRestriction`).
   - Consequently, `pseudoSphereBasisRestriction` is neither an equivalence on homotopy categories
     nor a categorical equivalence (`not_isEquivalence_mapHomotopyCategory_pseudoSphereBasisRestriction`,
     `not_isCategoricalEquivalence_pseudoSphereBasisRestriction`,
     `not_categoricalEquivalences_pseudoSphereBasisRestriction`, packaged in `warning_7_1_1_4`).
3. **Failure of naive restriction to preserve basis sheaves**:
   - On the same space with `pseudoSphereExtendedBasis = insert ⊤ pseudoSphereSmallestOpenBasis`
     (still a basis, still not closed under binary intersections), the literal precomposition
     `basisInclusion B' ≫ F` of a sheaf `F ∈ Shv(X; spaces)` need not even satisfy
     `IsBasisSheaf B'` (`exists_sheaf_not_isBasisSheaf_extendedBasis`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  TopologicalSpace Topology
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.BasisSheafRestrictionFailure

noncomputable section

/-! ### Section 1: Induced Grothendieck topology on a basis and `Shv(B; C)` -/

section Definitions

variable {X : Type u} [TopologicalSpace X]

/-- A covering sieve on an element `U` of a family `B` of open subsets of `X` in the induced
Grothendieck topology: a lower set `S ⊆ B` below `U` whose members cover `U`. -/
@[expose] def IsBasisCoveringSieve (B : Set (Opens X)) (U : B) (S : Set B) : Prop :=
  IsLowerSet S ∧ (∀ V ∈ S, V ≤ U) ∧ (U.1 : Set X) ⊆ ⋃ V ∈ S, (V.1 : Set X)

/-- The maximal sieve below `U` covers `U`. -/
theorem isBasisCoveringSieve_maximal (B : Set (Opens X)) (U : B) :
    IsBasisCoveringSieve B U {V | V ≤ U} :=
  ⟨fun _ _ hle h ↦ hle.trans h, fun _ h ↦ h,
    fun _ hx ↦ Set.mem_iUnion₂.2 ⟨U, show U ≤ U from le_rfl, hx⟩⟩

/-- Pullback stability of covering sieves on a topological basis `B` (no intersection closure
required). -/
theorem isBasisCoveringSieve_pullback {B : Set (Opens X)} (hB : Opens.IsBasis B)
    {U W : B} (hWU : W ≤ U) {S : Set B} (hS : IsBasisCoveringSieve B U S) :
    IsBasisCoveringSieve B W {V | V ≤ W ∧ V ∈ S} := by
  refine ⟨fun V₁ V₂ hle h ↦ ⟨hle.trans h.1, hS.1 hle h.2⟩, fun _ h ↦ h.1, fun x hx ↦ ?_⟩
  obtain ⟨V₀, hV₀S, hxV₀⟩ := Set.mem_iUnion₂.1 (hS.2.2 (hWU hx))
  obtain ⟨V, hVB, hxV, hVle⟩ := Opens.isBasis_iff_nbhd.1 hB (show x ∈ W.1 ⊓ V₀.1 from ⟨hx, hxV₀⟩)
  exact Set.mem_iUnion₂.2 ⟨⟨V, hVB⟩, ⟨hVle.trans inf_le_left,
    hS.1 (show (⟨V, hVB⟩ : B) ≤ V₀ from hVle.trans inf_le_right) hV₀S⟩, hxV⟩

/-- Transitivity of covering sieves on a family `B` of open subsets. -/
theorem isBasisCoveringSieve_trans {B : Set (Opens X)} {U : B} {S T : Set B}
    (hS : IsBasisCoveringSieve B U S) (hTlow : IsLowerSet T) (hTle : ∀ V ∈ T, V ≤ U)
    (hloc : ∀ V ∈ S, IsBasisCoveringSieve B V {W | W ≤ V ∧ W ∈ T}) :
    IsBasisCoveringSieve B U T := by
  refine ⟨hTlow, hTle, fun x hx ↦ ?_⟩
  obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
  obtain ⟨W, ⟨_, hWT⟩, hxW⟩ := Set.mem_iUnion₂.1 ((hloc V hVS).2.2 hxV)
  exact Set.mem_iUnion₂.2 ⟨W, hWT, hxW⟩

/-- `IsBasisSheaf` is descent with respect to all covering sieves of the induced Grothendieck
topology `IsBasisCoveringSieve`. -/
theorem isBasisSheaf_iff_forall_isBasisCoveringSieve {B : Set (Opens X)} {C : SSet.{u}}
    (G : nerve Bᵒᵖ ⟶ C) :
    IsBasisSheaf B G ↔ ∀ (U : B) (S : Set B), IsBasisCoveringSieve B U S →
      IsLimitDiagram (posetCone (· ∈ S) U ≫ G) :=
  ⟨fun h U S hS ↦ h U S hS.1 hS.2.1 hS.2.2,
    fun h U S hlow hle hcov ↦ h U S ⟨hlow, hle, hcov⟩⟩

variable (X) in
/-- The object property of `C`-valued basis sheaves inside `Fun(N(Bᵒᵖ), C)`. -/
@[expose] def basisSheafObjects (B : Set (Opens X)) (C : SSet.{u}) :
    ObjectProperty ((ihom (nerve Bᵒᵖ)).obj C).HomotopyCategory :=
  fun x ↦ IsBasisSheaf B
    ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm (HomotopyCategory.objEquiv x))

variable (X) in
/-- The full simplicial subcategory `Shv(B; C) ⊆ Fun(N(Bᵒᵖ), C)` of `C`-valued sheaves on a
basis `B` for the induced Grothendieck topology. -/
abbrev sheavesOfBasis (B : Set (Opens X)) (C : SSet.{u}) :
    ((ihom (nerve Bᵒᵖ)).obj C).Subcomplex :=
  fullSubcategory ((ihom (nerve Bᵒᵖ)).obj C) (basisSheafObjects X B C)

instance instQuasicategorySheavesOfBasis {B : Set (Opens X)} {C : SSet.{u}} [C.Quasicategory] :
    (sheavesOfBasis X B C : SSet.{u}).Quasicategory := by
  let : ((ihom (nerve Bᵒᵖ)).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact fullSubcategory_quasicategory _

/-- A vertex of `Fun(N(Bᵒᵖ), C)` belongs to `sheavesOfBasis X B C` iff its diagram satisfies
`IsBasisSheaf B`. -/
theorem mem_sheavesOfBasis_vertex {B : Set (Opens X)} {C : SSet.{u}} (G : nerve Bᵒᵖ ⟶ C) :
    functionSpaceVertexEquiv (nerve Bᵒᵖ) C G ∈ (sheavesOfBasis X B C).obj (op ⦋0⦌) ↔
      IsBasisSheaf B G := by
  rw [mem_fullSubcategory_obj_zero]
  change IsBasisSheaf B ((functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm
    (functionSpaceVertexEquiv (nerve Bᵒᵖ) C G)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- The underlying diagram `N(Bᵒᵖ) ⟶ C` of a basis sheaf. -/
@[expose] def basisSheafDiagram {B : Set (Opens X)} {C : SSet.{u}}
    (G : (sheavesOfBasis X B C : SSet.{u}) _⦋0⦌) : nerve Bᵒᵖ ⟶ C :=
  (functionSpaceVertexEquiv (nerve Bᵒᵖ) C).symm G.val

/-- Evaluation of basis sheaves at `U : B`: the functor `Shv(B; C) ⟶ C`, `G ↦ G(U)`. -/
@[expose] def basisSheafEvaluation {B : Set (Opens X)} (C : SSet.{u}) (U : B) :
    (sheavesOfBasis X B C : SSet.{u}) ⟶ C :=
  (sheavesOfBasis X B C).ι ≫ evalAtVertex (posetOpVertex U) C

/-- The sections over `U : B` of a basis sheaf. -/
@[expose] def basisSheafValue {B : Set (Opens X)} {C : SSet.{u}}
    (G : (sheavesOfBasis X B C : SSet.{u}) _⦋0⦌) (U : B) : C _⦋0⦌ :=
  (basisSheafDiagram G).app (op ⦋0⦌) (posetOpVertex U)

/-- The canonical restriction functor `Shv(X; C) ⟶ Shv(B; C)` induced by precomposition along
`basisInclusion B : N(Bᵒᵖ) ⟶ N(Opens(X)ᵒᵖ)`, whenever restriction carries sheaves on `X` to
basis sheaves on `B`. -/
@[expose] def basisRestriction (B : Set (Opens X)) (C : SSet.{u})
    (hRes : ∀ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F → IsBasisSheaf B (basisInclusion B ≫ F)) :
    (sheavesOfSpace X C : SSet.{u}) ⟶ (sheavesOfBasis X B C : SSet.{u}) :=
  fullSubcategoryPre (basisInclusion B) fun F hF ↦
    (mem_sheavesOfBasis_vertex _).2 (hRes F ((mem_sheavesOfSpace_vertex F).1 hF))

@[reassoc]
theorem basisRestriction_ι (B : Set (Opens X)) (C : SSet.{u})
    (hRes : ∀ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F → IsBasisSheaf B (basisInclusion B ≫ F)) :
    basisRestriction B C hRes ≫ (sheavesOfBasis X B C).ι =
      (sheavesOfSpace X C).ι ≫ (pre (basisInclusion B)).app C :=
  fullSubcategoryPre_ι _ _

/-- Evaluating a restricted sheaf at `U : B` agrees with evaluating the original sheaf at `U.1`. -/
@[reassoc]
theorem basisRestriction_eval (B : Set (Opens X)) (C : SSet.{u})
    (hRes : ∀ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F → IsBasisSheaf B (basisInclusion B ≫ F))
    (U : B) :
    basisRestriction B C hRes ≫ basisSheafEvaluation C U = sheafEvaluation C U.1 := by
  rw [basisSheafEvaluation, sheafEvaluation, basisRestriction]
  refine (fullSubcategoryPre_evalAtVertex _ _ _).trans ?_
  exact congrArg (fun x ↦ (sheavesOfSpace X C).ι ≫ evalAtVertex x C) (ComposableArrows.ext₀ rfl)

/-- On objects, `basisRestriction` precomposes the sheaf diagram with `basisInclusion B`. -/
theorem basisSheafDiagram_basisRestriction {B : Set (Opens X)} {C : SSet.{u}}
    (hRes : ∀ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F → IsBasisSheaf B (basisInclusion B ≫ F))
    (F : (sheavesOfSpace X C : SSet.{u}) _⦋0⦌) :
    basisSheafDiagram ((basisRestriction B C hRes).app (op ⦋0⦌) F) =
      basisInclusion B ≫ sheafDiagram F :=
  fullSubcategoryPre_vertex _ _ F

/-- If `B` is closed under binary intersections, then the restriction of every sheaf on `X` to `B`
satisfies `IsBasisSheaf B`. -/
theorem isBasisSheaf_comp_basisInclusion_of_inter_closed {B : Set (Opens X)}
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {C : SSet.{u}} [C.Quasicategory]
    {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsBasisSheaf B (basisInclusion B ≫ F) := by
  intro U S hlow hle hcov
  let f : B →o Opens X := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let S' : Set (Opens X) := {W | ∃ V ∈ S, W ≤ V.1}
  have hS' : IsCoveringSieve U.1 S' := by
    refine ⟨fun W₁ W₂ h ⟨V, hVS, hW⟩ ↦ ⟨V, hVS, h.trans hW⟩,
      fun W ⟨V, hVS, hW⟩ ↦ hW.trans (hle V hVS), fun x hx ↦ ?_⟩
    obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact Set.mem_iUnion₂.2 ⟨V.1, ⟨V, hVS, le_rfl⟩, hxV⟩
  have hlim := isLimitDiagram_posetCone_of_monotone_of_isLimitDiagram f F (Q := (· ∈ S))
    (Q' := (· ∈ S')) (hF U.1 S' hS')
    (fun V _ hVS ↦ ⟨V, hVS, le_rfl⟩)
    (fun W _ ⟨V, hVS, hWV⟩ ↦ ⟨V, hle V hVS, hVS, hWV⟩)
    (fun W _ _ V₁ _ V₂ _ h₁ h₂ hW₁ hW₂ ↦
      ⟨⟨V₁.1 ⊓ V₂.1, hinf V₁.1 V₁.2 V₂.1 V₂.2⟩,
        show (⟨V₁.1 ⊓ V₂.1, _⟩ : B) ≤ V₁ from (inf_le_left : V₁.1 ⊓ V₂.1 ≤ V₁.1),
        show (⟨V₁.1 ⊓ V₂.1, _⟩ : B) ≤ V₂ from (inf_le_right : V₁.1 ⊓ V₂.1 ≤ V₂.1),
        hlow (show (⟨V₁.1 ⊓ V₂.1, _⟩ : B) ≤ V₁ from (inf_le_left : V₁.1 ⊓ V₂.1 ≤ V₁.1)) h₁,
        le_inf hW₁ hW₂⟩)
  exact hlim

/-- If every covering sieve on every `U : B` contains `U` itself, then every presheaf on `B` is a
basis sheaf. -/
theorem isBasisSheaf_of_forall_mem_coveringSieve {B : Set (Opens X)}
    (hmax : ∀ (U : B) (S : Set B), IsBasisCoveringSieve B U S → U ∈ S)
    {C : SSet.{u}} [C.Quasicategory] (G : nerve Bᵒᵖ ⟶ C) :
    IsBasisSheaf B G :=
  fun U S hlow hle hcov ↦ isLimitDiagram_posetCone_of_prop G (hmax U S ⟨hlow, hle, hcov⟩)

/-- If every covering sieve on `B` is maximal, then `Shv(B; C) = Fun(N(Bᵒᵖ), C)`. -/
theorem sheavesOfBasis_eq_top_of_forall_mem_coveringSieve {B : Set (Opens X)}
    (hmax : ∀ (U : B) (S : Set B), IsBasisCoveringSieve B U S → U ∈ S)
    (C : SSet.{u}) [C.Quasicategory] :
    sheavesOfBasis X B C = ⊤ := by
  ext d x
  refine ⟨fun _ ↦ trivial, fun _ ↦ (mem_fullSubcategory_obj _ _).2 fun v ↦ ?_⟩
  obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv (nerve Bᵒᵖ) C).surjective
    (((ihom (nerve Bᵒᵖ)).obj C).map v.op x)
  rw [← hG]
  exact (mem_fullSubcategory_obj_zero _ _).1
    ((mem_sheavesOfBasis_vertex G).2 (isBasisSheaf_of_forall_mem_coveringSieve hmax G))

end Definitions

/-! ### Section 2: Positive contrast — equivalence for intersection-closed bases and `Set.univ` -/

section PositiveContrast

variable {X : Type u} [TopologicalSpace X]

private theorem categoricalEquivalences_of_trivialKan {Y Z : SSet.{u}} {p : Y ⟶ Z}
    (hp : trivialKanFibrations p) : SSet.categoricalEquivalences p :=
  categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])

/-- **Positive contrast (`B = Set.univ`).** When the basis consists of all open subsets of `X`,
`basisRestriction` is an isomorphism of simplicial sets for every topological space `X` and every
quasicategory `C`, with no limit assumptions. -/
theorem isIso_basisRestriction_univ (X : Type u) [TopologicalSpace X] (C : SSet.{u})
    [C.Quasicategory] :
    IsIso (basisRestriction (X := X) (Set.univ : Set (Opens X)) C
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed (fun _ _ _ _ ↦ trivial) hF)) := by
  let hRes : ∀ F : nerve (Opens X)ᵒᵖ ⟶ C, IsSheaf F →
      IsBasisSheaf (Set.univ : Set (Opens X)) (basisInclusion Set.univ ≫ F) :=
    fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed (fun _ _ _ _ ↦ trivial) hF
  let ePos : (Set.univ : Set (Opens X)) ≃o Opens X :=
    { toFun := Subtype.val
      invFun := fun U ↦ ⟨U, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let eNerve : nerve (Set.univ : Set (Opens X))ᵒᵖ ≅ nerve (Opens X)ᵒᵖ :=
    { hom := basisInclusion Set.univ
      inv := nerveMap ePos.symm.monotone.functor.op
      hom_inv_id := by
        have hF : posetSubIncl (fun V : Opens X ↦ V ∈ (Set.univ : Set (Opens X))) ⋙
            ePos.symm.monotone.functor.op = 𝟭 _ :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
        change nerveMap (posetSubIncl (fun V : Opens X ↦ V ∈ (Set.univ : Set (Opens X))) ⋙
          ePos.symm.monotone.functor.op) = 𝟙 _
        rw [hF]
        rfl
      inv_hom_id := by
        have hF : ePos.symm.monotone.functor.op ⋙
            posetSubIncl (fun V : Opens X ↦ V ∈ (Set.univ : Set (Opens X))) = 𝟭 _ :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
        change nerveMap (ePos.symm.monotone.functor.op ⋙
          posetSubIncl (fun V : Opens X ↦ V ∈ (Set.univ : Set (Opens X)))) = 𝟙 _
        rw [hF]
        rfl }
  have hInvSheaf : ∀ G : nerve (Set.univ : Set (Opens X))ᵒᵖ ⟶ C,
      IsBasisSheaf (Set.univ : Set (Opens X)) G → IsSheaf (eNerve.inv ≫ G) := by
    intro G hG U S hS
    let S' : Set (Set.univ : Set (Opens X)) := {V | V.1 ∈ S}
    have hlow : IsLowerSet S' := fun _ _ h hV ↦ hS.1 h hV
    have hle : ∀ V ∈ S', V ≤ ⟨U, trivial⟩ := fun V hV ↦ hS.2.1 V.1 hV
    have hcov : (U : Set X) ⊆ ⋃ V ∈ S', (V.1 : Set X) := fun x hx ↦ by
      obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
      exact Set.mem_iUnion₂.2 ⟨⟨V, trivial⟩, hVS, hxV⟩
    exact (isLimitDiagram_posetCone_comp_iff_of_embedding
      (⟨ePos.symm, ePos.symm.monotone⟩ : Opens X →o (Set.univ : Set (Opens X)))
      (fun h ↦ h) G (Q := (· ∈ S)) (Q' := (· ∈ S')) (u := U)
      (fun _ _ ↦ Iff.rfl) (fun V _ _ ↦ ⟨V.1, rfl⟩)).2 (hG ⟨U, trivial⟩ S' hlow hle hcov)
  let invMap : (sheavesOfBasis X Set.univ C : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
    fullSubcategoryPre eNerve.inv fun G hG ↦
      (mem_sheavesOfSpace_vertex _).2 (hInvSheaf G ((mem_sheavesOfBasis_vertex G).1 hG))
  refine ⟨invMap, ?_, ?_⟩
  · apply (cancel_mono (sheavesOfSpace X C).ι).1
    rw [Category.assoc, fullSubcategoryPre_ι, basisRestriction_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, show eNerve.inv ≫ basisInclusion Set.univ = 𝟙 _ from eNerve.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · apply (cancel_mono (sheavesOfBasis X Set.univ C).ι).1
    rw [Category.assoc, basisRestriction_ι, fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, show basisInclusion Set.univ ≫ eNerve.inv = 𝟙 _ from eNerve.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- When `B = Set.univ`, `basisRestriction` is a categorical equivalence for every topological space
`X` and every quasicategory `C`. -/
theorem isCategoricalEquivalence_basisRestriction_univ (X : Type u) [TopologicalSpace X]
    (C : SSet.{u}) [C.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (basisRestriction (X := X) (Set.univ : Set (Opens X)) C
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed (fun _ _ _ _ ↦ trivial) hF)) :=
  have := isIso_basisRestriction_univ X C
  SimplicialMap.IsCategoricalEquivalence.of_isIso _

/-- **Positive contrast (HTT §7.1.1, intersection-closed bases).** If `B` is a topological basis of
`X` closed under binary intersections and `C` admits limits indexed by `{V ∈ B | V ≤ U}ᵒᵖ` for
every open subset `U`, then `basisRestriction : Shv(X; C) ⟶ Shv(B; C)` is a trivial Kan fibration.
-/
theorem trivialKanFibrations_basisRestriction_of_inter_closed {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    trivialKanFibrations (basisRestriction B C
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed hinf hF)) := by
  let P := posetObjProp (fun V : Opens X ↦ V ∈ B)
  refine trivialKanFibrations_restriction_of_isPointwiseRightKan
    (A := nerve Bᵒᵖ) (B := nerve (Opens X)ᵒᵖ) (C := C) (P := P)
    (posetFullIso (fun V : Opens X ↦ V ∈ B)) (posetFullIso_hom_ι (fun V : Opens X ↦ V ∈ B))
    (L := sheafObjects X C) (M := basisSheafObjects X B C) ?_ ?_ (basisRestriction_ι B C _)
  · intro F
    change IsSheaf ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C F)) ↔
      IsPointwiseRightKan P F ∧
        IsBasisSheaf B ((functionSpaceVertexEquiv _ C).symm
          (functionSpaceVertexEquiv _ C (basisInclusion B ≫ F)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    constructor
    · intro hF
      exact ⟨(isPointwiseRightKanExtension_iff.1 (hF.isPointwiseRightKanExtension_basis hB hinf)).2,
        isBasisSheaf_comp_basisInclusion_of_inter_closed hinf hF⟩
    · rintro ⟨hKan, hG⟩
      exact isSheaf_of_isPointwiseRightKanExtension hB F
        (isPointwiseRightKanExtension_iff.2 ⟨rfl, hKan⟩) hG
  · intro F₀ _ x
    obtain ⟨U, rfl⟩ := nerveVertex_surjective x
    let e := posetRightCommaIso (fun V : Opens X ↦ V ∈ B) U.unop
    let diag := coLinkProjection (fullSubcategory (nerve (Opens X)ᵒᵖ) P).ι
      (SSet.yonedaEquiv.symm (posetOpVertex U.unop)) ≫ (posetFullIso (· ∈ B)).inv ≫ F₀
    obtain ⟨q, hq, hlim⟩ := hLim U.unop (e.hom ≫ diag)
    refine ⟨simplicialLeftConeFunctor.map e.inv ≫ q, ?_, ?_⟩
    · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e.inv ≫ q = diag
      refine (simplicialLeftConeDiagram.naturality_assoc e.inv q).symm.trans ?_
      exact (congrArg (e.inv ≫ ·) hq).trans (Iso.inv_hom_id_assoc _ _)
    · exact (isLimitDiagram_restrict_iff_of_op_cofinal
        (isCofinal_of_isIso (SSet.opFunctor.mapIso e).inv) q).1 hlim

/-- Under the hypotheses of `trivialKanFibrations_basisRestriction_of_inter_closed`,
`basisRestriction` is a categorical equivalence. -/
theorem categoricalEquivalences_basisRestriction_of_inter_closed {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    SSet.categoricalEquivalences (basisRestriction B C
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed hinf hF)) :=
  categoricalEquivalences_of_trivialKan
    (trivialKanFibrations_basisRestriction_of_inter_closed hB hinf C hLim)

/-- Under the hypotheses of `trivialKanFibrations_basisRestriction_of_inter_closed`,
`basisRestriction` satisfies `SimplicialMap.IsCategoricalEquivalence`. -/
theorem isCategoricalEquivalence_basisRestriction_of_inter_closed {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) (C : SSet.{u}) [C.Quasicategory]
    (hLim : ∀ (U : Opens X) (d : nerve (posetSubBelow (· ∈ B) U)ᵒᵖ ⟶ C),
      ∃ q : simplicialLeftCone _ ⟶ C, simplicialLeftConeDiagram.app _ ≫ q = d ∧ IsLimitDiagram q) :
    SimplicialMap.IsCategoricalEquivalence (basisRestriction B C
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed hinf hF)) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_basisRestriction_of_inter_closed hB hinf C hLim)

/-- For sheaves of spaces on a space `X` in `Type (u + 1)` with a `u`-small intersection-closed
basis `B`, `basisRestriction : Shv(X; spaces) ⟶ Shv(B; spaces)` is a trivial Kan fibration. -/
theorem trivialKanFibrations_basisRestriction_spaces {X : Type (u + 1)} [TopologicalSpace X]
    {B : Set (Opens X)} [Small.{u} B] (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) :
    trivialKanFibrations (basisRestriction B spaces.{u}
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed hinf hF)) :=
  trivialKanFibrations_basisRestriction_of_inter_closed hB hinf spaces.{u} fun U d ↦ by
    have : Small.{u} (posetSubBelow (· ∈ B) U) :=
      small_of_injective (f := fun w ↦ (⟨w.1, w.2.2⟩ : B))
        fun _ _ h ↦ Subtype.ext (congrArg (fun w : B ↦ w.1) h)
    let : FunctorToTypes.Small.{u} (nerve (posetSubBelow (· ∈ B) U)ᵒᵖ) := small_nerve_op
    obtain ⟨q, hq, -, hlim⟩ := exists_limitDiagram_spaces d
    exact ⟨q, hq, hlim⟩

/-- For sheaves of spaces on a space `X` in `Type (u + 1)` with a `u`-small intersection-closed
basis `B`, `basisRestriction : Shv(X; spaces) ⟶ Shv(B; spaces)` is a categorical equivalence. -/
theorem isCategoricalEquivalence_basisRestriction_spaces {X : Type (u + 1)} [TopologicalSpace X]
    {B : Set (Opens X)} [Small.{u} B] (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) :
    SimplicialMap.IsCategoricalEquivalence (basisRestriction B spaces.{u}
      (fun _ hF ↦ isBasisSheaf_comp_basisInclusion_of_inter_closed hinf hF)) :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_of_trivialKan
      (trivialKanFibrations_basisRestriction_spaces hB hinf))

end PositiveContrast

/-! ### Section 3: Explicit counterexample — HTT Warning 7.1.1.4 -/

section Counterexample

/-- The lifted infinite pseudosphere in `Type (u + 1)`, matching the size convention of
`sheavesOfSpace _ spaces.{u}`. -/
abbrev PseudoSphereSpace : Type (u + 1) :=
  ULift.{u + 1} (ULift.{u} PseudoSphere)

/-- The smallest open neighbourhood of a point `x` in `PseudoSphereSpace.{u}`. -/
@[expose] def pseudoSphereSmallestOpen (x : PseudoSphereSpace.{u}) : Opens PseudoSphereSpace.{u} :=
  ⟨(fun y : PseudoSphereSpace.{u} ↦ y.down.down) ⁻¹' Set.Iic x.down.down,
    (PseudoSphere.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic x.down.down)).preimage
      (continuous_uliftDown.comp continuous_uliftDown)⟩

theorem mem_pseudoSphereSmallestOpen_iff {x y : PseudoSphereSpace.{u}} :
    y ∈ pseudoSphereSmallestOpen.{u} x ↔ y.down.down ≤ x.down.down :=
  Iff.rfl

theorem pseudoSphereSmallestOpen_le_of_mem {x : PseudoSphereSpace.{u}}
    {U : Opens PseudoSphereSpace.{u}} (hx : x ∈ U) :
    pseudoSphereSmallestOpen.{u} x ≤ U := fun y hy ↦ by
  have hpre : IsOpen ((fun w : PseudoSphere ↦ ULift.up.{u + 1} (ULift.up.{u} w)) ⁻¹' (U : Set _)) :=
    U.2.preimage (continuous_uliftUp.comp continuous_uliftUp)
  exact PseudoSphere.isOpen_iff_isLowerSet.1 hpre hy hx

/-- The basis of smallest open neighbourhoods on `PseudoSphereSpace.{u}`. -/
@[expose] def pseudoSphereSmallestOpenBasis : Set (Opens PseudoSphereSpace.{u}) :=
  Set.range pseudoSphereSmallestOpen.{u}

/-- `pseudoSphereSmallestOpenBasis` is a basis for the topology of `PseudoSphereSpace`. -/
theorem isBasis_pseudoSphereSmallestOpenBasis :
    Opens.IsBasis pseudoSphereSmallestOpenBasis.{u} :=
  Opens.isBasis_iff_nbhd.2 fun {_} x hx ↦
    ⟨pseudoSphereSmallestOpen x, ⟨x, rfl⟩, le_refl x.down.down, pseudoSphereSmallestOpen_le_of_mem hx⟩

/-- `pseudoSphereSmallestOpenBasis` gives a Mathlib `IsTopologicalBasis`. -/
theorem isTopologicalBasis_pseudoSphereSmallestOpenBasis :
    IsTopologicalBasis ((SetLike.coe : Opens PseudoSphereSpace.{u} → Set _) ''
      pseudoSphereSmallestOpenBasis.{u}) :=
  isBasis_pseudoSphereSmallestOpenBasis.{u}

/-- `pseudoSphereSmallestOpenBasis` is NOT closed under binary intersections: the smallest
neighbourhoods of `⟨0, true⟩` and `⟨0, false⟩` intersect in the points of level `≥ 1`, which has no
unique maximal element. -/
theorem not_inter_closed_pseudoSphereSmallestOpenBasis :
    ¬ ∀ V ∈ pseudoSphereSmallestOpenBasis.{u}, ∀ W ∈ pseudoSphereSmallestOpenBasis.{u},
      V ⊓ W ∈ pseudoSphereSmallestOpenBasis.{u} := fun h ↦ by
  let a₀ : PseudoSphereSpace.{u} := ULift.up (ULift.up ⟨0, true⟩)
  let b₀ : PseudoSphereSpace.{u} := ULift.up (ULift.up ⟨0, false⟩)
  obtain ⟨z, hz⟩ := h _ ⟨a₀, rfl⟩ _ ⟨b₀, rfl⟩
  have key (y : PseudoSphere) : y ≤ z.down.down ↔ y ≤ ⟨0, true⟩ ∧ y ≤ ⟨0, false⟩ := by
    have hmem := Set.ext_iff.1
      (congrArg (fun U : Opens PseudoSphereSpace.{u} ↦ (U : Set _)) hz)
      (ULift.up (ULift.up y))
    exact hmem
  have hz₀ : 0 < z.down.down.level := by
    obtain ⟨h₁, h₂⟩ := (key z.down.down).1 le_rfl
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact absurd (congrArg PseudoSphere.side (h₁.symm.trans h₂)) (by decide)
      · exact h₂
    · exact h₁
  have h₁ := (key ⟨z.down.down.level, !z.down.down.side⟩).2 ⟨.inr hz₀, .inr hz₀⟩
  rcases h₁ with h₁ | h₁
  · exact Bool.not_ne_self _ (congrArg PseudoSphere.side h₁)
  · exact lt_irrefl _ h₁

/-- Every covering sieve on `U ∈ pseudoSphereSmallestOpenBasis` contains `U` itself. -/
theorem mem_of_isBasisCoveringSieve_pseudoSphereSmallestOpenBasis
    (U : pseudoSphereSmallestOpenBasis.{u}) (S : Set pseudoSphereSmallestOpenBasis.{u})
    (hS : IsBasisCoveringSieve pseudoSphereSmallestOpenBasis.{u} U S) : U ∈ S := by
  obtain ⟨x, hx⟩ := U.2
  have hxU : x ∈ U.1 := hx ▸ le_refl x.down.down
  obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hxU)
  have hUV : U ≤ V := show U.1 ≤ V.1 from hx ▸ pseudoSphereSmallestOpen_le_of_mem hxV
  have hVU : V ≤ U := hS.2.1 V hVS
  exact (le_antisymm hVU hUV) ▸ hVS

/-- Every diagram on `pseudoSphereSmallestOpenBasis` with values in any quasicategory `C` satisfies
`IsBasisSheaf`. -/
theorem isBasisSheaf_pseudoSphereSmallestOpenBasis {C : SSet.{u + 1}} [C.Quasicategory]
    (G : nerve pseudoSphereSmallestOpenBasis.{u}ᵒᵖ ⟶ C) :
    IsBasisSheaf pseudoSphereSmallestOpenBasis.{u} G :=
  isBasisSheaf_of_forall_mem_coveringSieve
    mem_of_isBasisCoveringSieve_pseudoSphereSmallestOpenBasis G

/-- The canonical restriction functor `Shv(PseudoSphereSpace; spaces) ⟶ Shv(B; spaces)` to the
basis `B = pseudoSphereSmallestOpenBasis`. -/
@[expose] def pseudoSphereBasisRestriction :
    (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfBasis PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u} :
        SSet.{u + 1}) :=
  basisRestriction pseudoSphereSmallestOpenBasis.{u} spaces.{u}
    (fun _ _ ↦ isBasisSheaf_pseudoSphereSmallestOpenBasis _)

/-- An edge between final objects in a quasicategory is an equivalence. -/
private theorem isIso_homMk_of_isFinal {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : SSet.Edge x y) :
    IsIso (homMk e) :=
  (isTruncatedMorphism_neg_two_iff_isIso e).1
    ((isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hy) e).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hx))

/-- **Failure of recovery from basis sections (HTT Warning 7.1.1.4).** On `PseudoSphereSpace`,
there exist two sheaves of spaces `F` and `T` which are not isomorphic in `hShv(X; spaces)`, yet
whose restrictions to `Shv(B; spaces)` (along `pseudoSphereBasisRestriction`) are isomorphic in
`hShv(B; spaces)`. -/
theorem exists_nonIso_sheaves_with_iso_basisRestriction :
    ∃ F T : (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      IsEmpty (HomotopyCategory.mk F ≅ HomotopyCategory.mk T) ∧
      Nonempty (HomotopyCategory.mk (pseudoSphereBasisRestriction.{u}.app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk (pseudoSphereBasisRestriction.{u}.app (op ⦋0⦌) T)) := by
  obtain ⟨F, hFsmall, hFtop⟩ := exists_sheaf_pseudoSphere_isFinal_nhds.{u}
  obtain ⟨T, hT⟩ := exists_isFinal_sheavesOfSpace PseudoSphereSpace.{u} exists_isFinal_spaces.{u}
  have hTval : ∀ U : Opens PseudoSphereSpace.{u}, IsFinal spaces.{u} (sheafValue T U) := fun U ↦ by
    have h := (isFinal_sheavesOfSpace_iff exists_isFinal_spaces.{u} T).1 hT U
    rwa [sheafEvaluation_app_vertex] at h
  -- Existence of an edge `e : F ⟶ T` in `Shv(X; spaces)` since `T` is final.
  obtain ⟨eRaw, hsrc, htgt⟩ := hT.exists_hom F
  let e : SSet.Edge F T := ⟨eRaw, hsrc, htgt⟩
  -- `F` and `T` cannot be isomorphic in `hShv(X; spaces)` because `F(⊤)` is not final.
  have hNotIso : IsEmpty (HomotopyCategory.mk F ≅ HomotopyCategory.mk T) := ⟨fun iso ↦ by
    have hTopIso : HomotopyCategory.mk ((sheafEvaluation spaces.{u} ⊤).app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk ((sheafEvaluation spaces.{u} ⊤).app (op ⦋0⦌) T) :=
      (SSet.mapHomotopyCategory (sheafEvaluation spaces.{u} ⊤)).mapIso iso
    have hTtop : IsFinal spaces.{u} ((sheafEvaluation spaces.{u} ⊤).app (op ⦋0⦌) T) := by
      rw [sheafEvaluation_app_vertex]
      exact hTval ⊤
    have hFtop' : IsFinal spaces.{u} ((sheafEvaluation spaces.{u} ⊤).app (op ⦋0⦌) F) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1
        ((isTruncatedObject_iff_of_iso hTopIso (-2)).2
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hTtop))
    rw [sheafEvaluation_app_vertex] at hFtop'
    exact hFtop hFtop'⟩
  -- The image of `e` in `Shv(B; spaces)` is a pointwise equivalence on `B`, hence an isomorphism.
  let : ((ihom (nerve pseudoSphereSmallestOpenBasis.{u}ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hAmbIso : IsIso (homMk ((e.map pseudoSphereBasisRestriction.{u}).map
      (sheavesOfBasis PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u}).ι)) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun a ↦ ?_
    obtain ⟨Uop, rfl⟩ := nerveVertex_surjective a
    let U : pseudoSphereSmallestOpenBasis.{u} := Uop.unop
    obtain ⟨x, hxU⟩ := U.2
    have hFU : IsFinal spaces.{u} (sheafValue F U.1) :=
      hFsmall x U.1 (hxU ▸ le_refl x.down.down) (fun V hxV ↦ hxU ▸ pseudoSphereSmallestOpen_le_of_mem hxV)
    have heval : pseudoSphereBasisRestriction.{u} ≫
        (sheavesOfBasis PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u}).ι ≫
          evalAtVertex (posetOpVertex U) spaces.{u} = sheafEvaluation spaces.{u} U.1 :=
      basisRestriction_eval _ _ _ U
    have hsrcEq : ((sheafEvaluation spaces.{u} U.1).app (op ⦋0⦌) F) = sheafValue F U.1 :=
      sheafEvaluation_app_vertex F U.1
    have htgtEq : ((sheafEvaluation spaces.{u} U.1).app (op ⦋0⦌) T) = sheafValue T U.1 :=
      sheafEvaluation_app_vertex T U.1
    have hEdgeIso : IsIso (homMk (e.map (sheafEvaluation spaces.{u} U.1))) :=
      isIso_homMk_of_isFinal (hsrcEq ▸ hFU) (htgtEq ▸ hTval U.1) _
    have hEdgeEq : (e.map (sheafEvaluation spaces.{u} U.1)).edge =
        (((e.map pseudoSphereBasisRestriction.{u}).map
          (sheavesOfBasis PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u}).ι).map
            (evalAtVertex (posetOpVertex U) spaces.{u})).edge := by
      change (sheafEvaluation spaces.{u} U.1).app (op ⦋1⦌) e.edge =
        (pseudoSphereBasisRestriction.{u} ≫
          (sheavesOfBasis PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u}).ι ≫
            evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌) e.edge
      rw [heval]
    exact isIso_homMk_of_edge_eq _ _ hEdgeEq hEdgeIso
  have hResIso : IsIso (homMk (e.map pseudoSphereBasisRestriction.{u})) := by
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
      (basisSheafObjects PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u})).ordinary
    have : IsIso ((SSet.mapHomotopyCategory
        (sheavesOfBasis PseudoSphereSpace.{u} pseudoSphereSmallestOpenBasis.{u} spaces.{u}).ι).map
          (homMk (e.map pseudoSphereBasisRestriction.{u}))) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact hAmbIso
    exact ff.isIso_of_isIso_map (homMk (e.map pseudoSphereBasisRestriction.{u}))
  exact ⟨F, T, hNotIso, ⟨@asIso _ _ _ _ (homMk (e.map pseudoSphereBasisRestriction.{u})) hResIso⟩⟩

/-- The induced functor on homotopy categories `hShv(X; spaces) ⥤ hShv(B; spaces)` is NOT an
equivalence of categories. -/
theorem not_isEquivalence_mapHomotopyCategory_pseudoSphereBasisRestriction :
    ¬ (SSet.mapHomotopyCategory pseudoSphereBasisRestriction.{u}).IsEquivalence := fun hEq ↦ by
  obtain ⟨F, T, hNotIso, ⟨iso⟩⟩ := exists_nonIso_sheaves_with_iso_basisRestriction.{u}
  have := hEq
  let E := (SSet.mapHomotopyCategory pseudoSphereBasisRestriction.{u}).asEquivalence
  have hIso' : E.functor.obj (HomotopyCategory.mk F) ≅ E.functor.obj (HomotopyCategory.mk T) := iso
  exact hNotIso.false
    ((E.unitIso.app (HomotopyCategory.mk F)).trans
      ((E.inverse.mapIso hIso').trans (E.unitIso.app (HomotopyCategory.mk T)).symm))

/-- `pseudoSphereBasisRestriction` is NOT a categorical equivalence (`IsCategoricalEquivalence`). -/
theorem not_isCategoricalEquivalence_pseudoSphereBasisRestriction :
    ¬ SimplicialMap.IsCategoricalEquivalence pseudoSphereBasisRestriction.{u} := fun h ↦
  not_isEquivalence_mapHomotopyCategory_pseudoSphereBasisRestriction.{u}
    h.isEquivalence_mapHomotopyCategory

/-- `pseudoSphereBasisRestriction` does NOT belong to `SSet.categoricalEquivalences`. -/
theorem not_categoricalEquivalences_pseudoSphereBasisRestriction :
    ¬ SSet.categoricalEquivalences pseudoSphereBasisRestriction.{u} := fun h ↦
  not_isCategoricalEquivalence_pseudoSphereBasisRestriction.{u}
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h)

/-- **HTT Warning 7.1.1.4.** There exist a small topological space `X` and a basis `B` for its
topology (not closed under binary intersections) such that every sheaf of spaces on `X` restricts
to a basis sheaf on `B`, yet the restriction functor `Shv(X; spaces) ⟶ Shv(B; spaces)` is neither
a categorical equivalence nor an equivalence of homotopy categories, and identifies non-equivalent
sheaves on `X`. -/
theorem warning_7_1_1_4 :
    ∃ (X : Type (u + 1)) (_ : TopologicalSpace X) (_ : Small.{u} X)
      (B : Set (Opens X)) (_ : Opens.IsBasis B)
      (hRes : ∀ F : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}, IsSheaf F →
        IsBasisSheaf B (basisInclusion B ≫ F)),
      (¬ ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) ∧
      ¬ SimplicialMap.IsCategoricalEquivalence (basisRestriction B spaces.{u} hRes) ∧
      ¬ SSet.categoricalEquivalences (basisRestriction B spaces.{u} hRes) ∧
      ¬ (SSet.mapHomotopyCategory (basisRestriction B spaces.{u} hRes)).IsEquivalence ∧
      ∃ F T : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌,
        IsEmpty (HomotopyCategory.mk F ≅ HomotopyCategory.mk T) ∧
        Nonempty (HomotopyCategory.mk ((basisRestriction B spaces.{u} hRes).app (op ⦋0⦌) F) ≅
          HomotopyCategory.mk ((basisRestriction B spaces.{u} hRes).app (op ⦋0⦌) T)) :=
  ⟨PseudoSphereSpace.{u}, inferInstance,
    small_of_injective (f := fun x : PseudoSphereSpace.{u} ↦ x.down.down)
      (ULift.down_injective.comp ULift.down_injective),
    pseudoSphereSmallestOpenBasis.{u}, isBasis_pseudoSphereSmallestOpenBasis.{u},
    (fun _ _ ↦ isBasisSheaf_pseudoSphereSmallestOpenBasis _),
    not_inter_closed_pseudoSphereSmallestOpenBasis.{u},
    not_isCategoricalEquivalence_pseudoSphereBasisRestriction.{u},
    not_categoricalEquivalences_pseudoSphereBasisRestriction.{u},
    not_isEquivalence_mapHomotopyCategory_pseudoSphereBasisRestriction.{u},
    exists_nonIso_sheaves_with_iso_basisRestriction.{u}⟩

end Counterexample

/-! ### Section 4: Failure of naive restriction to preserve `IsBasisSheaf` -/

section NaiveRestrictionFailure

/-- The extended basis `B' = {⊤} ∪ pseudoSphereSmallestOpenBasis` on `PseudoSphereSpace.{u}`. -/
@[expose] def pseudoSphereExtendedBasis : Set (Opens PseudoSphereSpace.{u}) :=
  insert ⊤ pseudoSphereSmallestOpenBasis.{u}

/-- `pseudoSphereExtendedBasis` is a topological basis of `PseudoSphereSpace.{u}`. -/
theorem isBasis_pseudoSphereExtendedBasis :
    Opens.IsBasis pseudoSphereExtendedBasis.{u} :=
  Opens.isBasis_iff_nbhd.2 fun {_} x hx ↦
    ⟨pseudoSphereSmallestOpen x, .inr ⟨x, rfl⟩, le_refl x.down.down,
      pseudoSphereSmallestOpen_le_of_mem hx⟩

private theorem top_notMem_pseudoSphereSmallestOpenBasis :
    (⊤ : Opens PseudoSphereSpace.{u}) ∉ pseudoSphereSmallestOpenBasis.{u} := by
  rintro ⟨x, hx⟩
  have hmem (y : PseudoSphere) : y ≤ x.down.down := by
    have h : ULift.up.{u + 1} (ULift.up.{u} y) ∈ (⊤ : Opens PseudoSphereSpace.{u}) := trivial
    rw [← hx] at h
    exact h
  have h1 := hmem ⟨0, true⟩
  have h2 := hmem ⟨0, false⟩
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (congrArg PseudoSphere.side (h1.trans h2.symm)) (by decide)
    · exact absurd h2 (Nat.not_lt_zero _)
  · exact absurd h1 (Nat.not_lt_zero _)

private abbrev emptyShape' : SSet.{u + 1} :=
  nerve (posetSubBelow (fun _ : PUnit.{u + 2} ↦ False) PUnit.unit)ᵒᵖ

private instance : ∀ n : SimplexCategoryᵒᵖ, IsEmpty (emptyShape'.{u}.obj n) :=
  fun _ ↦ ⟨fun x ↦ (x.obj 0).unop.2.2⟩

/-- A constant diagram at a final object sends every cone to a limit diagram. -/
private theorem isLimitDiagram_const_of_isFinal {A K C : SSet.{u + 1}} [C.Quasicategory]
    (cone : simplicialLeftCone K ⟶ A) {c : C _⦋0⦌} (hc : IsFinal C c) :
    IsLimitDiagram (cone ≫ SSet.const c) := by
  have hconst_app (a : A _⦋0⦌) : (SSet.const c : A ⟶ C).app (op ⦋0⦌) a = c :=
    (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map f.op c) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (by rw [op_id, C.map_id]; rfl)
  have hfin_empty : IsLimitDiagram (K := emptyShape'.{u}) (SSet.const c) := by
    have : IsEmpty (posetSubBelow (fun _ : PUnit.{u + 2} ↦ False) PUnit.unit) := ⟨fun x ↦ x.2.2⟩
    have h := (isFinal_iff_isLimitDiagram_posetCone_empty (fun _ : PUnit.{u + 2} ↦ False)
      (SSet.const c) PUnit.unit).1 (by
        have heq : (SSet.const c : nerve PUnit.{u + 2}ᵒᵖ ⟶ C).app (op ⦋0⦌)
            (posetOpVertex PUnit.unit) = c :=
          (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map f.op c) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
            (by rw [op_id, C.map_id]; rfl)
        rwa [heq])
    rwa [SSet.comp_const] at h
  have h := isLimitDiagram_comp_of_pointwise cone
    (SSet.const (functionSpaceVertexEquiv A C (SSet.const c)) :
      simplicialLeftCone emptyShape'.{u} ⟶ (ihom A).obj C)
    (fun x ↦ by
      have hev : (SSet.const (functionSpaceVertexEquiv A C (SSet.const c)) :
          simplicialLeftCone emptyShape'.{u} ⟶ (ihom A).obj C) ≫
          evalAtVertex (cone.app (op ⦋0⦌) x) C = SSet.const c := by
        rw [SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv, hconst_app]
      exact hev.symm ▸ hfin_empty)
    (fun k ↦ isEmptyElim k)
  have hvertex : (SSet.const (functionSpaceVertexEquiv A C (SSet.const c)) :
      simplicialLeftCone emptyShape'.{u} ⟶ (ihom A).obj C).app (op ⦋0⦌)
        (simplicialLeftConeVertex emptyShape'.{u}) = functionSpaceVertexEquiv A C (SSet.const c) :=
    (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((ihom A).obj C).map f.op _)
      (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (by rw [op_id, ((ihom A).obj C).map_id]; rfl)
  rw [hvertex, Equiv.symm_apply_apply] at h
  exact h

/-- Helper: if `e'` is an edge in `pointwiseRightExtensions N P spaces` whose restriction along
`pointwiseRightRestriction` is a pointwise equivalence on `fullSubcategory N P`, then `e'` is an
equivalence in `pointwiseRightExtensions N P spaces`. -/
private theorem isIso_homMk_of_pointwiseRightRestriction {N : SSet.{u + 1}} [N.Quasicategory]
    (P : ObjectProperty N.HomotopyCategory)
    {F' T' : (pointwiseRightExtensions N P spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (e' : SSet.Edge F' T')
    (hpt : ∀ s : (fullSubcategory N P : SSet.{u + 1}) _⦋0⦌,
      IsIso (homMk (((e'.map (pointwiseRightRestriction N P spaces.{u})).map
        (commaLimitDiagrams N P spaces.{u}).ι).map (evalAtVertex s spaces.{u})))) :
    IsIso (homMk e') := by
  let : ((ihom N).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (pointwiseRightExtensions N P spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (commaLimitDiagrams N P spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let r := e'.map (pointwiseRightRestriction N P spaces.{u})
  have hr : IsIso (homMk (r.map (commaLimitDiagrams N P spaces.{u}).ι)) :=
    (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 hpt
  have hr' : IsIso (homMk r) := by
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (commaLimitObjects N P spaces.{u})).ordinary
    have : IsIso ((SSet.mapHomotopyCategory (commaLimitDiagrams N P spaces.{u}).ι).map (homMk r)) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact hr
    exact ff.isIso_of_isIso_map (homMk r)
  have hTriv : SimplicialMap.IsCategoricalEquivalence (pointwiseRightRestriction N P spaces.{u}) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_of_trivialKan
        (trivialKanFibrations_pointwiseRightRestriction N P spaces.{u}))
  have := hTriv.isEquivalence_mapHomotopyCategory
  have : IsIso ((SSet.mapHomotopyCategory (pointwiseRightRestriction N P spaces.{u})).map
      (homMk e')) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact hr'
  exact isIso_of_reflects_iso (homMk e')
    (SSet.mapHomotopyCategory (pointwiseRightRestriction N P spaces.{u}))

private theorem isLowerSet_extendedSmallest :
    IsLowerSet ({V | V.1 ∈ pseudoSphereSmallestOpenBasis.{u}} :
      Set pseudoSphereExtendedBasis.{u}) := by
  intro V W hWV hVS
  rcases W.2 with hWtop | hWsmall
  · exfalso
    have hle : (⊤ : Opens PseudoSphereSpace.{u}) ≤ V.1 := hWtop ▸ hWV
    exact top_notMem_pseudoSphereSmallestOpenBasis (le_antisymm le_top hle ▸ hVS)
  · exact hWsmall

private theorem isPointwiseRightKanExtension_extendedBasis_of_isBasisSheaf
    (D : nerve pseudoSphereExtendedBasis.{u}ᵒᵖ ⟶ spaces.{u})
    (hD : IsBasisSheaf pseudoSphereExtendedBasis.{u} D) :
    IsPointwiseRightKanExtension
      (posetObjProp fun V : pseudoSphereExtendedBasis.{u} ↦
        V.1 ∈ pseudoSphereSmallestOpenBasis.{u})
      ((fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
        (posetObjProp fun V : pseudoSphereExtendedBasis.{u} ↦
          V.1 ∈ pseudoSphereSmallestOpenBasis.{u})).ι ≫ D) D := by
  refine isPointwiseRightKanExtension_iff.2 ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨Uop, rfl⟩ := nerveVertex_surjective x
  rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone]
  rcases Uop.unop.2 with htop | hsmall
  · exact hD Uop.unop {V | V.1 ∈ pseudoSphereSmallestOpenBasis.{u}}
      isLowerSet_extendedSmallest
      (fun V _ ↦ show V.1 ≤ Uop.unop.1 from htop.symm ▸ le_top)
      (fun x _ ↦ Set.mem_iUnion₂.2 ⟨⟨pseudoSphereSmallestOpen x, .inr ⟨x, rfl⟩⟩,
        ⟨x, rfl⟩, le_refl x.down.down⟩)
  · exact isLimitDiagram_posetCone_of_prop _ hsmall

private theorem isPointwiseRightKanExtension_extendedBasis_const
    {c : spaces.{u} _⦋0⦌} (hc : IsFinal spaces.{u} c) :
    IsPointwiseRightKanExtension
      (posetObjProp fun V : pseudoSphereExtendedBasis.{u} ↦
        V.1 ∈ pseudoSphereSmallestOpenBasis.{u})
      ((fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
        (posetObjProp fun V : pseudoSphereExtendedBasis.{u} ↦
          V.1 ∈ pseudoSphereSmallestOpenBasis.{u})).ι ≫ SSet.const c)
      (SSet.const c) := by
  refine isPointwiseRightKanExtension_iff.2 ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨Uop, rfl⟩ := nerveVertex_surjective x
  rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone]
  exact isLimitDiagram_const_of_isFinal _ hc

private theorem edge_mem_fullSubcategory {A : SSet.{u + 1}}
    (Q : ObjectProperty A.HomotopyCategory) {x y : A _⦋0⦌} (e : SSet.Edge x y)
    (hx : x ∈ (fullSubcategory A Q).obj (op ⦋0⦌))
    (hy : y ∈ (fullSubcategory A Q).obj (op ⦋0⦌)) :
    e.edge ∈ (fullSubcategory A Q).obj (op ⦋1⦌) := by
  rw [mem_fullSubcategory_obj]
  intro v
  have hvCases : v = SimplexCategory.δ (n := 0) 1 ∨ v = SimplexCategory.δ (n := 0) 0 := by
    have hv0 : v.toOrderHom 0 = 0 ∨ v.toOrderHom 0 = 1 := by
      generalize v.toOrderHom 0 = i
      fin_cases i
      · exact .inl rfl
      · exact .inr rfl
    rcases hv0 with h0 | h1
    · left; ext i; fin_cases i; exact congrArg Fin.val h0
    · right; ext i; fin_cases i; exact congrArg Fin.val h1
  rcases hvCases with rfl | rfl
  · rw [show A.map (SimplexCategory.δ (n := 0) 1).op e.edge = x from e.src_eq]
    exact (mem_fullSubcategory_obj_zero _ _).1 hx
  · rw [show A.map (SimplexCategory.δ (n := 0) 0).op e.edge = y from e.tgt_eq]
    exact (mem_fullSubcategory_obj_zero _ _).1 hy

/-- Lift an edge whose endpoints lie in a full subcategory to an edge of the full subcategory. -/
private def liftEdgeToFullSubcategory {A : SSet.{u + 1}}
    (Q : ObjectProperty A.HomotopyCategory) {x y : A _⦋0⦌} (e : SSet.Edge x y)
    (hx : x ∈ (fullSubcategory A Q).obj (op ⦋0⦌))
    (hy : y ∈ (fullSubcategory A Q).obj (op ⦋0⦌)) :
    SSet.Edge (X := (fullSubcategory A Q : SSet.{u + 1})) ⟨x, hx⟩ ⟨y, hy⟩ where
  edge := ⟨e.edge, edge_mem_fullSubcategory Q e hx hy⟩
  src_eq := Subtype.ext e.src_eq
  tgt_eq := Subtype.ext e.tgt_eq

private theorem liftEdgeToFullSubcategory_ι_app {A : SSet.{u + 1}}
    (Q : ObjectProperty A.HomotopyCategory) {x y : A _⦋0⦌} (e : SSet.Edge x y)
    (hx : x ∈ (fullSubcategory A Q).obj (op ⦋0⦌))
    (hy : y ∈ (fullSubcategory A Q).obj (op ⦋0⦌)) :
    (fullSubcategory A Q).ι.app (op ⦋1⦌) (liftEdgeToFullSubcategory Q e hx hy).edge = e.edge :=
  rfl

private def extendedBasisP :
    ObjectProperty (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ).HomotopyCategory :=
  posetObjProp fun V : pseudoSphereExtendedBasis.{u} ↦
    V.1 ∈ pseudoSphereSmallestOpenBasis.{u}

private def extendedBasisRes :
    (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶
      (ihom (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)).obj spaces.{u} :=
  (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u}).ι ≫
    (pre (basisInclusion pseudoSphereExtendedBasis.{u})).app spaces.{u}

private def constFinalSheaf {c : spaces.{u} _⦋0⦌} (hc : IsFinal spaces.{u} c) :
    (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ spaces.{u} (SSet.const c),
    (mem_sheavesOfSpace_vertex _).2 (isSheaf_const_of_isFinal hc)⟩

private theorem isFinal_constFinalSheaf {c : spaces.{u} _⦋0⦌} (hc : IsFinal spaces.{u} c) :
    IsFinal (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) (constFinalSheaf hc) :=
  (isFinal_sheavesOfSpace_iff ⟨c, hc⟩ (constFinalSheaf hc)).2 fun U ↦ by
    rw [sheafEvaluation_app_vertex, constFinalSheaf, Equiv.symm_apply_apply]
    have h : (SSet.const c : nerve (Opens PseudoSphereSpace.{u})ᵒᵖ ⟶ spaces.{u}).app (op ⦋0⦌)
        (posetOpVertex U) = c :=
      (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ spaces.{u}.map f.op c) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
        (by rw [op_id, spaces.{u}.map_id]; rfl)
    rwa [h]

private theorem mem_pointwiseRightExtensions_extendedBasis_of_isBasisSheaf
    (F : (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hG : IsBasisSheaf pseudoSphereExtendedBasis.{u}
      (basisInclusion pseudoSphereExtendedBasis.{u} ≫ sheafDiagram F)) :
    extendedBasisRes.{u}.app (op ⦋0⦌) F ∈
      (pointwiseRightExtensions (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}
        spaces.{u}).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  change IsPointwiseRightKanExtension extendedBasisP.{u} _
    ((functionSpaceVertexEquiv _ spaces.{u}).symm
      (((pre (basisInclusion pseudoSphereExtendedBasis.{u})).app spaces.{u}).app (op ⦋0⦌) F.val))
  have hFval : F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [hFval, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  exact isPointwiseRightKanExtension_extendedBasis_of_isBasisSheaf _ hG

private theorem mem_pointwiseRightExtensions_extendedBasis_const
    {c : spaces.{u} _⦋0⦌} (hc : IsFinal spaces.{u} c) :
    extendedBasisRes.{u}.app (op ⦋0⦌) (constFinalSheaf hc) ∈
      (pointwiseRightExtensions (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}
        spaces.{u}).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  change IsPointwiseRightKanExtension extendedBasisP.{u} _
    ((functionSpaceVertexEquiv _ spaces.{u}).symm
      (((pre (basisInclusion pseudoSphereExtendedBasis.{u})).app spaces.{u}).app (op ⦋0⦌)
        (constFinalSheaf hc).val))
  have hTval : (constFinalSheaf hc).val = functionSpaceVertexEquiv _ spaces.{u} (SSet.const c) :=
    rfl
  rw [hTval, functionSpaceVertexEquiv_pre, SSet.comp_const, Equiv.symm_apply_apply]
  exact isPointwiseRightKanExtension_extendedBasis_const hc

private theorem extendedBasis_eval_comp_eq
    (s : (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u} :
      SSet.{u + 1}) _⦋0⦌)
    (Uop : pseudoSphereExtendedBasis.{u}ᵒᵖ) (hUop : posetOpVertex Uop.unop = s.val) :
    sheafEvaluation spaces.{u} Uop.unop.1 =
      extendedBasisRes.{u} ≫
        (pre (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}).ι).app
          spaces.{u} ≫
        evalAtVertex s spaces.{u} := by
  rw [pre_app_comp_evalAtVertex, extendedBasisRes, Category.assoc, pre_app_comp_evalAtVertex]
  have hs : ((fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}).ι.app
      (op ⦋0⦌)) s = posetOpVertex Uop.unop := hUop.symm
  rw [hs]
  exact congrArg (fun a ↦ (sheavesOfSpace _ _).ι ≫ evalAtVertex a spaces.{u})
    (ComposableArrows.ext₀ rfl)

private theorem extendedBasis_eval_top_eq :
    extendedBasisRes.{u} ≫
        evalAtVertex (posetOpVertex (⟨⊤, .inl rfl⟩ : pseudoSphereExtendedBasis.{u})) spaces.{u} =
      sheafEvaluation spaces.{u} ⊤ := by
  rw [extendedBasisRes, Category.assoc, pre_app_comp_evalAtVertex]
  exact congrArg (fun a ↦ (sheavesOfSpace _ _).ι ≫ evalAtVertex a spaces.{u})
    (ComposableArrows.ext₀ rfl)

private theorem extendedBasis_eval_top_app
    (G : (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (evalAtVertex (posetOpVertex (⟨⊤, .inl rfl⟩ : pseudoSphereExtendedBasis.{u})) spaces.{u}).app
        (op ⦋0⦌) (extendedBasisRes.{u}.app (op ⦋0⦌) G) = sheafValue G ⊤ := by
  have h := congrArg (fun φ : (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶
      spaces.{u} ↦ φ.app (op ⦋0⦌) G) extendedBasis_eval_top_eq.{u}
  exact h.trans (sheafEvaluation_app_vertex G ⊤)

/-- Without closure under binary intersections, naive precomposition along `basisInclusion B'`
need not even carry sheaves on `X` to basis sheaves on `B'`. -/
theorem exists_sheaf_not_isBasisSheaf_extendedBasis :
    ∃ F : (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      ¬ IsBasisSheaf pseudoSphereExtendedBasis.{u}
          (basisInclusion pseudoSphereExtendedBasis.{u} ≫ sheafDiagram F) := by
  obtain ⟨F, hFsmall, hFtop⟩ := exists_sheaf_pseudoSphere_isFinal_nhds.{u}
  refine ⟨F, fun hG ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_isFinal_spaces.{u}
  have hTfinal := isFinal_constFinalSheaf hc
  obtain ⟨eRaw, hsrc, htgt⟩ := hTfinal.exists_hom F
  let e : SSet.Edge F (constFinalSheaf hc) := ⟨eRaw, hsrc, htgt⟩
  have hMemF := mem_pointwiseRightExtensions_extendedBasis_of_isBasisSheaf F hG
  have hMemT := mem_pointwiseRightExtensions_extendedBasis_const hc
  let e' := liftEdgeToFullSubcategory
    (pointwiseRightExtensionObjects (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}
      spaces.{u})
    (e.map extendedBasisRes.{u}) hMemF hMemT
  have he' : IsIso (homMk e') := isIso_homMk_of_pointwiseRightRestriction extendedBasisP.{u} e'
    fun s ↦ by
      obtain ⟨Uop, hUop⟩ := nerveVertex_surjective s.val
      have hUS : Uop.unop.1 ∈ pseudoSphereSmallestOpenBasis.{u} := by
        have hs := (mem_fullSubcategory_obj_zero extendedBasisP.{u} s.val).1 s.property
        rw [← hUop] at hs
        exact hs
      obtain ⟨x, hxU⟩ := hUS
      have hFU : IsFinal spaces.{u} (sheafValue F Uop.unop.1) :=
        hFsmall x Uop.unop.1 (hxU ▸ le_refl x.down.down)
          (fun V hxV ↦ hxU ▸ pseudoSphereSmallestOpen_le_of_mem hxV)
      have hTU : IsFinal spaces.{u} (sheafValue (constFinalSheaf hc) Uop.unop.1) := by
        have h := (isFinal_sheavesOfSpace_iff ⟨c, hc⟩ (constFinalSheaf hc)).1 hTfinal Uop.unop.1
        rwa [sheafEvaluation_app_vertex] at h
      have hEdgeIso : IsIso (homMk (e.map (sheafEvaluation spaces.{u} Uop.unop.1))) :=
        isIso_homMk_of_isFinal
          ((sheafEvaluation_app_vertex F Uop.unop.1).symm ▸ hFU)
          ((sheafEvaluation_app_vertex (constFinalSheaf hc) Uop.unop.1).symm ▸ hTU) _
      have h1 : (e.map (sheafEvaluation spaces.{u} Uop.unop.1)).edge =
          ((pre (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}).ι).app
              spaces.{u} ≫ evalAtVertex s spaces.{u}).app (op ⦋1⦌)
            (extendedBasisRes.{u}.app (op ⦋1⦌) e.edge) :=
        congrArg (fun φ : (sheavesOfSpace PseudoSphereSpace.{u} spaces.{u} : SSet.{u + 1}) ⟶
          spaces.{u} ↦ φ.app (op ⦋1⦌) e.edge) (extendedBasis_eval_comp_eq s Uop hUop)
      have h2 : (((e'.map (pointwiseRightRestriction (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
            extendedBasisP.{u} spaces.{u})).map
          (commaLimitDiagrams (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}
            spaces.{u}).ι).map (evalAtVertex s spaces.{u})).edge =
          ((pointwiseRightExtensions (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}
            spaces.{u}).ι ≫
            (pre (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}).ι).app
              spaces.{u} ≫ evalAtVertex s spaces.{u}).app (op ⦋1⦌) e'.edge :=
        congrArg (fun φ : (pointwiseRightExtensions (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
            extendedBasisP.{u} spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} ↦ φ.app (op ⦋1⦌) e'.edge)
          (pointwiseRightRestriction_ι_assoc (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
            extendedBasisP.{u} spaces.{u} (evalAtVertex s spaces.{u}))
      have h3 : ((pointwiseRightExtensions (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
            extendedBasisP.{u} spaces.{u}).ι ≫
            (pre (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}).ι).app
              spaces.{u} ≫ evalAtVertex s spaces.{u}).app (op ⦋1⦌) e'.edge =
          ((pre (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}).ι).app
              spaces.{u} ≫ evalAtVertex s spaces.{u}).app (op ⦋1⦌)
            (extendedBasisRes.{u}.app (op ⦋1⦌) e.edge) := by
        rw [NatTrans.comp_app]
        exact congrArg (((pre (fullSubcategory (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ)
          extendedBasisP.{u}).ι).app spaces.{u} ≫ evalAtVertex s spaces.{u}).app (op ⦋1⦌))
          (liftEdgeToFullSubcategory_ι_app _ (e.map extendedBasisRes.{u}) hMemF hMemT)
      exact isIso_homMk_of_edge_eq _ _ (h1.trans (h3.symm.trans h2.symm)) hEdgeIso
  let evTop : (pointwiseRightExtensions (nerve pseudoSphereExtendedBasis.{u}ᵒᵖ) extendedBasisP.{u}
      spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} :=
    (pointwiseRightExtensions _ extendedBasisP.{u} spaces.{u}).ι ≫
      evalAtVertex (posetOpVertex (⟨⊤, .inl rfl⟩ : pseudoSphereExtendedBasis.{u})) spaces.{u}
  have hTopEdgeIso : IsIso (homMk (e'.map evTop)) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact (SSet.mapHomotopyCategory evTop).map_isIso (homMk e')
  have hIsoObj : HomotopyCategory.mk (evTop.app (op ⦋0⦌) ⟨extendedBasisRes.{u}.app (op ⦋0⦌) F, hMemF⟩) ≅
      HomotopyCategory.mk (evTop.app (op ⦋0⦌) ⟨extendedBasisRes.{u}.app (op ⦋0⦌) (constFinalSheaf hc), hMemT⟩) :=
    @asIso _ _ _ _ (homMk (e'.map evTop)) hTopEdgeIso
  have hEvF : evTop.app (op ⦋0⦌) ⟨extendedBasisRes.{u}.app (op ⦋0⦌) F, hMemF⟩ = sheafValue F ⊤ :=
    extendedBasis_eval_top_app F
  have hEvT : evTop.app (op ⦋0⦌) ⟨extendedBasisRes.{u}.app (op ⦋0⦌) (constFinalSheaf hc), hMemT⟩ =
      sheafValue (constFinalSheaf hc) ⊤ :=
    extendedBasis_eval_top_app (constFinalSheaf hc)
  have hTtop : IsFinal spaces.{u} (evTop.app (op ⦋0⦌)
      ⟨extendedBasisRes.{u}.app (op ⦋0⦌) (constFinalSheaf hc), hMemT⟩) := by
    rw [hEvT]
    have h := (isFinal_sheavesOfSpace_iff ⟨c, hc⟩ (constFinalSheaf hc)).1 hTfinal ⊤
    rwa [sheafEvaluation_app_vertex] at h
  have hFtop' : IsFinal spaces.{u} (evTop.app (op ⦋0⦌)
      ⟨extendedBasisRes.{u}.app (op ⦋0⦌) F, hMemF⟩) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso hIsoObj (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hTtop))
  rw [hEvF] at hFtop'
  exact hFtop hFtop'

end NaiveRestrictionFailure

end

end HigherToposTheory.BasisSheafRestrictionFailure
