module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
public import HigherToposTheory.Chapter7.ParacompactOpenBasis

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter7.FibreLocalFillers
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import all HigherToposTheory.Chapter7.StrictSheafGlobalSections

/-!
# Sheaves on spaces of finite covering dimension are hypercomplete

Let `X` be a paracompact Hausdorff space of finite covering dimension, for example a metrizable
space of finite covering dimension. We show that every `∞`-connective morphism of sheaves of spaces
on `X` is an equivalence. In other words, the `∞`-topos `Shv(X)` is hypercomplete ([HTT
§6.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687)). The open subsets of `X` need not
be paracompact. We also prove the result for spaces, not necessarily Hausdorff, all of whose open
subsets are paracompact and normal of finite covering dimension, without a common bound for the
dimensions.

## Relation to the book

[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740), due to Jardine,
says that an `∞`-topos which is locally of homotopy dimension `≤ n` for some integer `n` is
hypercomplete. For a paracompact Hausdorff space `X` of covering dimension `≤ n` the open `Fσ`
subsets are paracompact of covering dimension `≤ n`, and they generate `Shv(X)` under colimits. So
`Shv(X)` is locally of homotopy dimension `≤ n` by [HTT Theorem
7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757), and the result here is a special
case of the corollary. This is proved in `HigherToposTheory.Chapter7.SheafLocalHomotopyDimension`.
The corollary covers more spaces, for example Heyting spaces of finite Heyting dimension ([HTT
Remark 7.2.4.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766)). The general statement
is proved in `HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete`. The proof below is
independent of it and works with local fillers. The book uses the convergence of
Postnikov towers.

The version without a common bound for the dimensions of the open subsets is not directly a case of
the corollary, which assumes one integer `n` for all generators. It fits the remark (7) in [HTT
§6.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=705) that `Shv(X)` is hypercomplete if
`X` is finite-dimensional in a suitable sense.

A condition on the dimension is needed. In
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704) Lurie
describes a sheaf with values in `k`-modules on the Hilbert cube, given by Borel–Moore homology,
which is not hypercomplete.

## Proof

Let `f : F ⟶ G` be `∞`-connective, let `U` be a paracompact normal open subset of finite covering
dimension and `s` a section of `G` over `U`. The fibre `E` of `f` over `s` is a sheaf with local
fillers for all maps `∂Δ[k] ⟶ E(V)` with `V ⊆ U` (`IsNConnective.exists_sheafFibre`). It is given by
a strict simplicial sheaf with the same property, so `E(U)` is contractible
(`rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers`). This is the step which uses the
covering dimension of `U`. So all homotopy fibres of `F(U) ⟶ G(U)` are contractible, and
`F(U) ⟶ G(U)` is an equivalence (`isIso_homMk_of_contractible_fibres`).

If `X` is paracompact Hausdorff of finite covering dimension, this applies to the open `Fσ` subsets.
They form a basis closed under intersections, so `f` is an equivalence
(`isIso_homMk_of_forall_paracompactSpace`).

## Main results

- `IsNConnective.isIso_homMk_sheafValueMap`: an `∞`-connective morphism is an equivalence on the
  sections over a paracompact normal open subset of finite covering dimension.
- `HasCoveringDimLE.isIso_homMk_of_isNConnective_top` and
  `HasCoveringDimLE.hypercompletion_eq_top_of_paracompactSpace`: on a paracompact Hausdorff space of
  finite covering dimension, `∞`-connective morphisms are equivalences and `Shv(X)` is
  hypercomplete.
- `HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top` and
  `HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace`: the cases of
  Hausdorff spaces with paracompact open subsets and of metrizable spaces.
- `IsNConnective.isIso_homMk_sheavesOfSpace` and `hypercompletion_sheavesOfSpace_eq_top`: the same
  statements when all open subsets are paracompact and normal of finite covering dimension.
- `isEquivalenceEdge_of_forall_isNConnective`: the version for morphisms which are `n`-connective
  for all natural numbers `n`.
- `isNConnective_top_iff`: a morphism is `∞`-connective if it is `n`-connective for every natural
  number `n`.
- `isFinal_sheafValue_of_local_boundary_fillers`: a criterion for contractible sections.
- `isIso_homMk_of_forall_paracompactSpace`: on a paracompact Hausdorff space, equivalences of
  sheaves are detected on the paracompact open subsets.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X]

/-! ### Contractible sections -/

/-- **Contractible sections from local fillers.** Let `E` be a sheaf of spaces on `X` and `U` an
open subset of `X` which is paracompact and normal and has finite covering dimension. Suppose that
maps from boundaries of simplices to the sections of `E` over open subsets `V` of `U` extend to the
simplex near every point of `V`, in all degrees. Then `E(U)` is contractible. -/
theorem isFinal_sheafValue_of_local_boundary_fillers
    (E : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (U : Opens (ULift.{u + 1} X))
    [NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    [ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)] {n : ℕ}
    (hU : HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) n)
    (h : ∀ (k : ℕ), ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ x ∈ V,
      ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV) :
    IsFinal spaces.{u} (sheafValue E U) := by
  obtain ⟨G, hG, hs, e, e', he', he⟩ := exists_strictSheaf_edges E
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  have hloc : HasLocalBoundaryFillers G (φ U) := fun V hVU k g x hx ↦ by
    obtain ⟨V, rfl⟩ := φ.surjective V
    exact exists_boundary_filler_of_sheafSections (hs := hs) (fun g ↦
      exists_local_boundary_filler_of_homMk_comp_eq_id he (h k V (φ.le_iff_le.1 hVU)) g hx) g
  have hfin : IsFinal spaces.{u} (sheafValue (sheafOfDiagram _ hs) U) := by
    rw [sheafValue, sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
    exact isFinal_ofKan_of_rlp_monomorphisms _
      (rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers hG
        ((isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs) hloc hU)
  have : IsIso (homMk e) := ⟨_, he', he⟩
  have := isIso_homMk_iff_forall_isIso_sheafValueMap.1 this U
  rwa [← SimplicialMap.isHFinal_iff_isFinal, SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
    (asIso (homMk (sheafValueMap e U))), SimplicialMap.isHFinal_iff_isFinal]

/-! ### Hypercompleteness -/

/-- A morphism which is `n`-connective for every natural number `n` is `∞`-connective. -/
theorem isNConnective_top_iff {C : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y} :
    IsNConnective ⊤ f ↔ ∀ n : ℕ, IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  ⟨fun h n ↦ h.of_top n, fun h ↦ ⟨(h 0).1, fun k _ ↦ (h (k + 1)).2 k
    (WithTop.coe_lt_coe.2 k.lt_succ_self)⟩⟩

/-- **Infinitely connective morphisms on sections.** Let `f : F ⟶ G` be an `∞`-connective morphism
of sheaves of spaces on `X`, and let `U` be an open subset of `X` which is paracompact and normal
and has finite covering dimension. Then `F(U) ⟶ G(U)` is an equivalence. Nothing is assumed for the
other open subsets of `X`. -/
theorem IsNConnective.isIso_homMk_sheafValueMap
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) (U : Opens (ULift.{u + 1} X))
    [NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    [ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)] {n : ℕ}
    (hU : HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) n) :
    IsIso (homMk (sheafValueMap f U)) := by
  refine isIso_homMk_of_contractible_fibres _ fun s ↦ ?_
  obtain ⟨E, hE, hsq⟩ := hf.exists_sheafFibre (U := U) s
  obtain ⟨T, hT, S, e₁, e₂, e₃, hS, h₁, h₂, h₃, h₄, hs⟩ := hsq U le_rfl
  exact ⟨_, T, isFinal_sheafValue_of_local_boundary_fillers E U hU fun k ↦ hE k le_top, hT, S,
    e₁, e₂, e₃, hS, ⟨h₁, h₂, h₃, h₄⟩,
    fun m ↦ (hs m).trans (mapπ₀_sheafSectionsRestriction_refl G U _)⟩

/-- **Whitehead's theorem for sheaves on spaces with finite-dimensional open subsets.** Let `X` be a
space such that every open subset of `X` is paracompact and normal and has finite covering
dimension. Then every `∞`-connective morphism of sheaves of spaces on `X` is an equivalence. The
dimensions of the open subsets need not have a common bound. This only matters if `X` is not
Hausdorff: otherwise the dimension of `X` is a common bound (`HasCoveringDimLE.opens`). -/
theorem IsNConnective.isIso_homMk_sheavesOfSpace [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) : IsIso (homMk f) :=
  isIso_homMk_iff_forall_isIso_sheafValueMap.2 fun U ↦
    have ⟨_, hn⟩ := hX ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)
    hf.isIso_homMk_sheafValueMap U hn

/-- The open `Fσ` subsets of a paracompact Hausdorff space `X`, as open subsets of its lift to the
next universe. -/
@[expose] def liftedParacompactOpenBasis (X : Type u) [TopologicalSpace X] :
    Set (Opens (ULift.{u + 1} X)) :=
  {V | ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V : Set X) ∈ paracompactOpenBasis X}

/-- The open `Fσ` subsets of a paracompact Hausdorff space form a basis. It is closed under
intersections by `inter_mem_paracompactOpenBasis`, and its members are paracompact by
`paracompactSpace_of_mem_paracompactOpenBasis`. -/
theorem isBasis_liftedParacompactOpenBasis (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] : Opens.IsBasis (liftedParacompactOpenBasis X) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  refine Opens.isBasis_iff_nbhd.2 fun {U x} hx ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := isTopologicalBasis_paracompactOpenBasis.exists_subset_of_mem_open
    (show x.down ∈ (φ U : Set X) from hx) (φ U).isOpen
  obtain ⟨W, hW⟩ := φ.surjective ⟨V, hV.1⟩
  have hW' : (φ W : Set X) = V := congrArg _ hW
  refine ⟨W, ?_, ?_, φ.le_iff_le.1 ?_⟩
  · change (φ W : Set X) ∈ paracompactOpenBasis X
    rwa [hW']
  · change x.down ∈ (φ W : Set X)
    rwa [hW']
  · rw [hW]
    exact hVU

/-- **Equivalences on a paracompact space are detected on paracompact open subsets.** Let `X` be a
paracompact Hausdorff space and `f : F ⟶ G` a morphism of sheaves of spaces on `X`. If
`F(V) ⟶ G(V)` is an equivalence for every paracompact open subset `V`, then `f` is an equivalence.
It would be enough to consider the open `Fσ` subsets. -/
theorem isIso_homMk_of_forall_paracompactSpace [T2Space X] [ParacompactSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : ∀ V : Opens (ULift.{u + 1} X),
      ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) →
        IsIso (homMk (sheafValueMap f V))) : IsIso (homMk f) :=
  isIso_homMk_of_forall_mem_basis (isBasis_liftedParacompactOpenBasis X)
    (fun _ hV _ hW ↦ inter_mem_paracompactOpenBasis hV hW) fun V hV ↦
      hf V (paracompactSpace_of_mem_paracompactOpenBasis hV)

/-- **Whitehead's theorem for sheaves on finite-dimensional spaces.** Let `X` be a paracompact
Hausdorff space of finite covering dimension. Then every `∞`-connective morphism of sheaves of
spaces on `X` is an equivalence. The open subsets of `X` need not be paracompact. -/
theorem HasCoveringDimLE.isIso_homMk_of_isNConnective_top [T2Space X] [ParacompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) : IsIso (homMk f) :=
  isIso_homMk_of_forall_paracompactSpace fun V _ ↦ hf.isIso_homMk_sheafValueMap V
    (hX.of_isOpen ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V).isOpen)

/-- The form of `IsNConnective.isIso_homMk_sheavesOfSpace` for morphisms which are `n`-connective
for every natural number `n`, as a statement about edges of the simplicial set `Shv(X)`. -/
theorem isEquivalenceEdge_of_forall_isNConnective [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : ∀ n : ℕ, IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) :=
  isIso_homMk_of_edge_eq f _ (Equiv.apply_symm_apply _ _).symm
    ((isNConnective_top_iff.2 hf).isIso_homMk_sheavesOfSpace hX)

/-- **Hypercompleteness of `Shv(X)`.** Let `X` be a space such that every open subset of `X` is
paracompact and normal and has finite covering dimension. Then the `∞`-topos `Shv(X)` is
hypercomplete: its hypercompletion is all of `Shv(X)`. See
[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740). -/
theorem hypercompletion_sheavesOfSpace_eq_top [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦ IsNConnective.isIso_homMk_sheavesOfSpace hX hf

/-- **Hypercompleteness and covering dimension.** Let `X` be a paracompact Hausdorff space of finite
covering dimension. Then the `∞`-topos `Shv(X)` is hypercomplete. The open subsets of `X` need not
be paracompact. -/
theorem HasCoveringDimLE.hypercompletion_eq_top_of_paracompactSpace [T2Space X] [ParacompactSpace X]
    {n : ℕ} (hX : HasCoveringDimLE X n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦ hX.isIso_homMk_of_isNConnective_top hf

/-- The case of `HasCoveringDimLE.hypercompletion_eq_top_of_paracompactSpace` where all open subsets
of `X` are paracompact. -/
theorem HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top [T2Space X]
    [∀ U : Opens X, ParacompactSpace U] {n : ℕ} (hX : HasCoveringDimLE X n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  have : ParacompactSpace X :=
    (Homeomorph.Set.univ X).symm.isClosedEmbedding.paracompactSpace (Y := (⊤ : Opens X))
  hX.hypercompletion_eq_top_of_paracompactSpace

/-- **Metrizable spaces.** Let `X` be a metrizable space of finite covering dimension. Then `Shv(X)`
is hypercomplete. -/
theorem HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace
    [MetrizableSpace X] {n : ℕ} (hX : HasCoveringDimLE X n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  have := paracompactSpace_opens_of_metrizableSpace X
  hX.hypercompletion_sheavesOfSpace_eq_top

end HigherToposTheory
