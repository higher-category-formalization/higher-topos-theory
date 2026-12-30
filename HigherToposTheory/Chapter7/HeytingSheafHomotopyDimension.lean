module

public import HigherToposTheory.Chapter7.EnoughPointsSheaves
public import HigherToposTheory.Chapter7.HeytingVanishing
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.LocallyHomotopyDimension
public import HigherToposTheory.Chapter7.SkyscraperSheaves
public import Mathlib.Topology.KrullDimension

import HigherToposTheory.Chapter7.HomotopyDimensionParacompact
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafLocalHomotopyDimension
import HigherToposTheory.Chapter7.SheafSectionsCoveringDimension
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
import HigherToposTheory.Chapter7.StrictSheafMayerVietoris
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.SheafBasisEquivalences

/-!
# Sheaves of spaces on Heyting spaces of finite dimension

Let `X` be a Heyting space of Heyting dimension at most `n`, for example a Noetherian space of Krull
dimension at most `n`. We show that the `∞`-topos `Shv(X)` has homotopy dimension at most `n`, that
it is locally of homotopy dimension at most `n`, that it is hypercomplete and that it has enough
points. These are
[HTT Corollary 7.2.4.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766) and
[HTT Remark 7.2.4.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766)
for the `∞`-topos `sheavesOfSpace (ULift X) spaces` of the Book. In `Chapter7/HeytingVanishing.lean`
the corollary is proved for sheaves of Kan complexes on `X` in the sense of
[HTT §7.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=762), that is, for presheaves of
simplicial sets with Mayer–Vietoris squares for compact open subsets.

## Main results

- `IsSheaf.isHeytingKanSheaf_strict`: a presheaf of Kan complexes whose diagram in `spaces` is a
  sheaf is a sheaf of Kan complexes in the sense of HTT §7.2.4.
- `IsNConnective.surjective_mapπ₀_sheafSectionsRestriction`: for an `n`-connective sheaf `F` and a
  compact open subset `U` the map `π₀ F(X) ⟶ π₀ F(U)` is surjective.
- `HasHeytingDimLE.hasHomotopyDimensionLE_sheavesOfSpace`: homotopy dimension at most `n`. The form
  `hasHomotopyDimensionLE_sheavesOfSpace_of_isHeytingSpace` includes the final object.
- `HasHeytingDimLE.isLocallyOfHomotopyDimensionLE_sheavesOfSpace`: the local statement.
- `HasHeytingDimLE.hypercompletion_sheavesOfSpace_eq_top`: hypercompleteness.
- `HasHeytingDimLE.hasEnoughPoints_sheavesOfSpace`: enough points.
- `isLocallyOfHomotopyDimensionLE_of_isBasis_hasHeytingDimLE`: the local statement for a space with
  a basis of Heyting spaces of dimension at most `n`. The whole space need not be a Heyting space.
- `krullDim_le_nat_iff_topologicalKrullDim_le`: for finite bounds the Krull dimension of the Book,
  which is an ordinal, agrees with the one of Mathlib.
- `hypercompletion_sheavesOfSpace_eq_top_of_noetherianSpace`: Noetherian spaces of finite Krull
  dimension.
- `isLocallyOfHomotopyDimensionLE_of_forall_noetherianSpace`: spaces which are locally Noetherian of
  Krull dimension at most `n`.

## Proof

Every sheaf of spaces is equivalent to one given by a presheaf `G` of Kan complexes, for all open
subsets at once (`exists_strictSheaf_iso`). The sheaf condition for `G` says that `G(∅)` is
contractible and that Mayer–Vietoris squares are homotopy Cartesian
(`IsSheaf.isHomotopyCartesian_strict`), so the vanishing theorem of
[HTT Theorem 7.2.4.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=763) applies to `G`
and to its restrictions to open subsets.

For the local statement let `f : F ⟶ G` be `n`-connective and `s` a section of `G` over a compact
open subset `U`. The fibre of `f` over `s` is a sheaf in which maps `∂Δ[k] ⟶ E(V)` with `k ≤ n` and
`V ⊆ U` extend locally to `Δ[k]`. Since `U` is a Heyting space of dimension at most `n`, the fibre
has a section over `U`. So `F(U) ⟶ G(U)` is surjective on path components, and the compact open
subsets form a basis. Hypercompleteness and the existence of enough points follow from the general
results for `∞`-topoi which are locally of finite homotopy dimension.

The bound `n` is one natural number for the whole space. The theorems do not apply to a Noetherian
space of infinite Krull dimension.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Strict sheaves -/

section Strict

variable {X : Type u} [TopologicalSpace X] {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}
  {hG : ∀ V, (G.obj V).KanComplex}

/-- Let `G` be a presheaf of Kan complexes on `X` whose diagram in `spaces` is a sheaf. Then the
value of `G` on the empty set is weakly contractible. -/
theorem IsSheaf.isWeaklyContractible_strict (hs : IsSheaf (strictPresheafDiagramOfSpace G hG)) :
    IsWeaklyContractible (G.obj (op ⊥)) := by
  have := hG (op ⊥)
  have h := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
    (rlp_monomorphisms_terminalFrom_bot (toOpen := id) rfl G (fun _ ↦ hG _)
      ((isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs))
  let e : (⊤_ SSet.{u}) ≅ Δ[0] := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ e.hom,
    stdSimplex.isTerminalObj₀.hom_ext (terminal.from (G.obj (op ⊥)) ≫ e.hom)
      (stdSimplex.isTerminalObj₀.from _)] at h
  exact h

/-- **Sheaves of spaces and sheaves of Kan complexes.** Let `G` be a presheaf of Kan complexes on
`X` whose diagram in `spaces` is a sheaf. Then `G` is a sheaf of Kan complexes in the sense of
`IsHeytingKanSheaf`. -/
theorem IsSheaf.isHeytingKanSheaf_strict (hs : IsSheaf (strictPresheafDiagramOfSpace G hG)) :
    IsHeytingKanSheaf G where
  kan _ := hG _
  empty_contractible := hs.isWeaklyContractible_strict
  mayerVietoris U W _ _ := hs.isHomotopyCartesian_strict U W

/-- The open subsets of an open subset `U` of `X`, as open subsets of `X`. -/
private def openSubsetImage (U : Opens X) : Opens U →o Opens X where
  toFun V := ⟨(↑) '' (V : Set U), U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ V.isOpen⟩
  monotone' V W h := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩

private theorem mem_openSubsetImage {U : Opens X} {V : Opens U} {x : X} :
    x ∈ openSubsetImage U V ↔ ∃ h : x ∈ U, (⟨x, h⟩ : U) ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

private theorem openSubsetImage_top (U : Opens X) : openSubsetImage U ⊤ = U := by
  ext x
  exact mem_openSubsetImage.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

/-- The restriction of `G` to the open subsets of `U`. -/
private def restrictToOpen (G : (Opens X)ᵒᵖ ⥤ SSet.{u}) (U : Opens X) : (Opens U)ᵒᵖ ⥤ SSet.{u} :=
  (openSubsetImage U).monotone.functor.op ⋙ G

private theorem isHeytingKanSheaf_restrictToOpen
    (hs : IsSheaf (strictPresheafDiagramOfSpace G hG)) (U : Opens X) :
    IsHeytingKanSheaf (restrictToOpen G U) where
  kan _ := hG _
  empty_contractible := by
    have h : openSubsetImage U ⊥ = ⊥ := by
      ext x
      exact mem_openSubsetImage.trans ⟨fun h ↦ h.2.elim, fun h ↦ h.elim⟩
    change IsWeaklyContractible (G.obj (op (openSubsetImage U ⊥)))
    rw [h]
    exact hs.isWeaklyContractible_strict
  mayerVietoris V W _ _ := by
    have hsup : openSubsetImage U V ⊔ openSubsetImage U W = openSubsetImage U (V ⊔ W) := by
      ext x
      exact Set.ext_iff.1 (Set.image_union _ (V : Set U) W).symm x
    have hinf : openSubsetImage U V ⊓ openSubsetImage U W = openSubsetImage U (V ⊓ W) := by
      ext x
      exact Set.ext_iff.1 (Set.image_inter Subtype.val_injective (s := (V : Set U)) (t := W)).symm x
    have key {S T : Opens X} (hS : openSubsetImage U V ⊔ openSubsetImage U W = S)
        (hT : openSubsetImage U V ⊓ openSubsetImage U W = T) (h₁ : openSubsetImage U V ≤ S)
        (h₂ : openSubsetImage U W ≤ S) (h₃ : T ≤ openSubsetImage U V)
        (h₄ : T ≤ openSubsetImage U W) :
        IsHomotopyCartesian (G.map (homOfLE h₁).op) (G.map (homOfLE h₂).op) (G.map (homOfLE h₃).op)
          (G.map (homOfLE h₄).op) := by
      subst hS hT
      exact hs.isHomotopyCartesian_strict _ _
    exact key hsup hinf _ _ _ _

/-- **Sections over an open subset of Heyting dimension at most `n`.** Let `G` be a presheaf of Kan
complexes on `X` whose diagram in `spaces` is a sheaf. Let `U` be an open subset of `X` which is a
Heyting space of Heyting dimension at most `n`. Suppose that for `k ≤ n` maps from the boundary of
the `k`-simplex to the sections of `G` over open subsets of `U` extend locally to the simplex. Then
`G(U)` is not empty. -/
theorem nonempty_obj_of_hasHeytingDimLE (hs : IsSheaf (strictPresheafDiagramOfSpace G hG))
    {U : Opens X} [IsHeytingSpace U] {n : ℕ} (hU : HasHeytingDimLE U (n : Ordinal.{u}))
    (hloc : ∀ k ≤ n, ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ G.obj (op V)), ∀ x ∈ V,
      ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
        ∃ h : (Δ[k] : SSet.{u}) ⟶ G.obj (op W),
          (SSet.boundary k).ι ≫ h = g ≫ G.map (homOfLE hWV).op) :
    Nonempty ((G.obj (op U)) _⦋0⦌) := by
  have hle (V : Opens U) : openSubsetImage U V ≤ U := fun x hx ↦ (mem_openSubsetImage.1 hx).1
  have hconn : IsLocallyKanConnective (restrictToOpen G U) (n : ℤ) := by
    intro V _ k hk g
    choose W hWV hxW h hh using hloc k (by exact_mod_cast hk) _ (hle V) g
    let ι : V → openSubsetImage U V := fun x ↦ ⟨x.1.1, mem_openSubsetImage.2 ⟨x.1.2, x.2⟩⟩
    let W' (x : V) : Opens U :=
      ⟨(↑) ⁻¹' (W (ι x).1 (ι x).2 : Set X), (W _ _).isOpen.preimage continuous_subtype_val⟩
    have hW' (x : V) : openSubsetImage U (W' x) ≤ W (ι x).1 (ι x).2 := fun y hy ↦
      (mem_openSubsetImage.1 hy).2
    have hW'V (x : V) : W' x ≤ V := fun y hy ↦
      (mem_openSubsetImage.1 (hWV _ (ι x).2 (show y.1 ∈ W _ _ from hy))).2
    refine ⟨V, W', hW'V, ?_, fun x ↦ ⟨h _ (ι x).2 ≫ G.map (homOfLE (hW' x)).op, ?_⟩⟩
    · refine Set.Subset.antisymm (Set.iUnion_subset hW'V) fun x hx ↦ ?_
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW _ (ι ⟨x, hx⟩).2⟩
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hh _ (ι x).2)).trans
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (G.map_comp _ _).symm)))
  have h := nonempty_globalSections_of_locallyConnective hU
    (isHeytingKanSheaf_restrictToOpen hs U) hconn
  change Nonempty ((G.obj (op (openSubsetImage U ⊤))) _⦋0⦌) at h
  rwa [openSubsetImage_top] at h

/-- Local connectivity as in the case of covering dimension implies local connectivity on compact
open subsets. -/
private theorem isLocallyKanConnective_of_isLocallyConnective {n : ℕ}
    (h : IsLocallyConnective id G n) : IsLocallyKanConnective G (n : ℤ) := by
  intro U _ k hk g
  obtain ⟨ι, V, hV, hcov, hh⟩ := h U k (by exact_mod_cast hk) g
  exact ⟨ι, V, hV, Set.Subset.antisymm (Set.iUnion_subset hV) hcov, hh⟩

end Strict

/-! ### Sheaves of spaces -/

variable {X : Type u} [TopologicalSpace X]

/-- **Sections of locally connective sheaves.** Let `E` be a sheaf of spaces on `X` and `U` an open
subset which is a Heyting space of Heyting dimension at most `n`. Suppose that for `k ≤ n` maps from
the boundary of the `k`-simplex to the sections of `E` over open subsets of `U` extend locally to
the simplex. Then `E` has a section over `U`. -/
theorem nonempty_sheafSections_of_hasHeytingDimLE
    (E : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (U : Opens (ULift.{u + 1} X))
    [IsHeytingSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)] {n : ℕ}
    (hU : HasHeytingDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) (n : Ordinal.{u}))
    (h : ∀ k ≤ n, ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ x ∈ V,
      ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV) :
    Nonempty ((sheafSections E U) _⦋0⦌) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨G, hG, hs, e, e', he', he⟩ := exists_strictSheaf_edges E
  have hne := nonempty_obj_of_hasHeytingDimLE hs hU fun k hk V hVU g x hx ↦ by
    obtain ⟨V, rfl⟩ := φ.surjective V
    exact exists_boundary_filler_of_sheafSections (hs := hs) (fun g ↦
      exists_local_boundary_filler_of_homMk_comp_eq_id he (h k hk V (φ.le_iff_le.1 hVU)) g hx) g
  rw [← sheafSections_strictPresheafDiagramOfSpace G hG hs] at hne
  exact hne.map ((sheafSectionsMap e' U).app (op ⦋0⦌))

/-- **Lifting sections in Heyting dimension at most `n`.** Let `f : F ⟶ G` be an `n`-connective
morphism of sheaves of spaces on `X`, and let `U` be an open subset which is a Heyting space of
Heyting dimension at most `n`. Then `F(U) ⟶ G(U)` is surjective on path components. -/
theorem IsNConnective.surjective_mapπ₀_of_hasHeytingDimLE
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    {n : ℕ} (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f)
    (U : Opens (ULift.{u + 1} X))
    [IsHeytingSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    (hU : HasHeytingDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)
      (n : Ordinal.{u})) :
    Function.Surjective (mapπ₀ (sheafSectionsMap f U)) :=
  hf.surjective_mapπ₀_of_forall_nonempty_sheafSections fun E hE ↦
    nonempty_sheafSections_of_hasHeytingDimLE E U hU fun k hk ↦ hE k (by exact_mod_cast hk)

/-! ### Homotopy dimension -/

/-- Surjectivity on path components of the map underlying an edge of `spaces` whose ends are
identified with `A` and `B` by equations. -/
private theorem surjective_mapπ₀_spacesHom_iff {x y : spaces.{u} _⦋0⦌} {A B : KanCat.{u}}
    (hx : x = spaces.ofKan A) (hy : y = spaces.ofKan B) (e : Edge x y) (f : A ⟶ B)
    (he : e.edge = (spacesEdgeOfHom f).edge) :
    Function.Surjective (mapπ₀ (spacesHom e).hom) ↔ Function.Surjective (mapπ₀ f.hom) := by
  subst hx hy
  obtain rfl := Edge.ext he
  rw [spacesHom_spacesEdgeOfHom]
  rfl

/-- The restriction maps of the sheaf given by `G` are the edges of the restriction maps of `G`. -/
private theorem sheafRestriction_edge_of_strict {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    {hG : ∀ V, (G.obj V).KanComplex} {hs : IsSheaf (strictPresheafDiagramOfSpace G hG)}
    {V U : Opens (ULift.{u + 1} X)} (h : V ≤ U) :
    (sheafRestriction (sheafOfDiagram _ hs) h).edge = (spacesEdgeOfHom ((strictKanDiagram G hG).map
      (homOfLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.monotone h)).op)).edge := by
  change (sheafDiagram (sheafOfDiagram _ hs)).app (op ⦋1⦌) _ = _
  rw [sheafDiagram_sheafOfDiagram]
  refine (strictPresheafDiagram_edge _ G hG h).trans ?_
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl rfl)

/-- **HTT Corollary 7.2.4.17, sections.** Let `X` be a Heyting space of Heyting dimension at most
`n` and let `F` be an `n`-connective sheaf of spaces on `X`, that is, the morphism from `F` to a
final object of `Shv(X)` is `n`-connective. Then for every compact open subset `U` the restriction
`F(X) ⟶ F(U)` is surjective on path components. -/
theorem IsNConnective.surjective_mapπ₀_sheafSectionsRestriction [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : Edge F t} (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f)
    {U : Opens (ULift.{u + 1} X)} (hU : IsCompact (U : Set (ULift.{u + 1} X))) :
    Function.Surjective (mapπ₀ (sheafSectionsRestriction F (le_top : U ≤ ⊤))) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  obtain ⟨G, hG, hs, ⟨i⟩⟩ := exists_strictSheaf_iso F
  obtain ⟨f₀, h₁, h₀⟩ := ht.exists_hom (sheafOfDiagram _ hs)
  have hconn := ((isNConnective_iff_of_isFinal ht ht i f (Edge.mk f₀ h₁ h₀) _).1 hf
    ).isLocallyConnective ht
  have hUc : IsCompact (φ U : Set X) := Homeomorph.ulift.symm.isCompact_preimage.2 hU
  have hG' := mapπ₀_globalSections_surjective_of_locallyConnective hX hs.isHeytingKanSheaf_strict
    (isLocallyKanConnective_of_isLocallyConnective hconn) (φ U) hUc
  -- Surjectivity for the sheaf given by `G`.
  have hS : Function.Surjective
      (mapπ₀ (sheafSectionsRestriction (sheafOfDiagram _ hs) (le_top : U ≤ ⊤))) := by
    refine (surjective_mapπ₀_spacesHom_iff
      (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G hG _)
      (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G hG _)
      _ _ (sheafRestriction_edge_of_strict le_top)).2 ?_
    have key {T : Opens X} (hT : T = ⊤) (h : φ U ≤ T) :
        Function.Surjective (mapπ₀ (G.map (homOfLE h).op)) := by
      subst hT
      exact hG'
    exact key (map_top φ) _
  -- Transport to `F`.
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨e', he'⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.inv
  intro c
  obtain ⟨d, hd⟩ := hS (mapπ₀ (sheafSectionsMap e U) c)
  refine ⟨mapπ₀ (sheafSectionsMap e' ⊤) d, ?_⟩
  refine (mapπ₀_sheafSectionsMap_restriction e' (le_top : U ≤ ⊤) d).symm.trans
    ((congrArg (mapπ₀ (sheafSectionsMap e' U)) hd).trans ?_)
  refine (mapπ₀_sheafSectionsMap_comp (h := Edge.id F) ?_ U c).trans ?_
  · exact (congrArg₂ (· ≫ ·) he he').trans (i.hom_inv_id.trans (HomotopyCategory.homMk_id F).symm)
  · have h : sheafValueMap (Edge.id F) U = Edge.id _ := by
      have key {C : SSet.{u + 1}} {x a : C _⦋0⦌} (e : Edge x x) (h : e.edge = C.σ 0 a) :
          e = Edge.id x := by
        obtain rfl : a = x := (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm.trans
          ((congrArg (C.δ 1) h).symm.trans e.src_eq)
        exact Edge.ext h
      exact key _ (SSet.σ_naturality_apply ((sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
        evalAtVertex (posetOpVertex U) spaces.{u}) 0 F)
    change mapπ₀ (spacesHom (sheafValueMap (Edge.id F) U)).hom c = c
    rw [h, spacesHom_id]
    exact mapπ₀_id_apply c

/-- **HTT Corollary 7.2.4.17.** Let `X` be a Heyting space of Heyting dimension at most `n`. Then
the `∞`-topos `Shv(X)` has homotopy dimension at most `n`. -/
theorem HasHeytingDimLE.hasHomotopyDimensionLE_sheavesOfSpace [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u}))
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n := by
  refine (hasHomotopyDimensionLE_sheavesOfSpace_iff_strict ht n).2 fun G hG hs f hf ↦ ?_
  rw [nonempty_edge_iff_nonempty_sheafSections_top ht, sheafSections_strictPresheafDiagramOfSpace,
    map_top]
  exact nonempty_globalSections_of_locallyConnective hX hs.isHeytingKanSheaf_strict
    (isLocallyKanConnective_of_isLocallyConnective (hf.isLocallyConnective ht))

variable (X) in
/-- **HTT Corollary 7.2.4.17**, together with the existence of a final object. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_of_isHeytingSpace [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n :=
  ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩,
    fun _ ht ↦ hX.hasHomotopyDimensionLE_sheavesOfSpace ht⟩

/-- **Bases of Heyting spaces of dimension at most `n`.** Let `B` be a basis of `X` which is closed
under binary intersections. Suppose that the members of `B` are Heyting spaces of Heyting dimension
at most `n`. Then `Shv(X)` is locally of homotopy dimension at most `n`. The space `X` need not be a
Heyting space. -/
theorem isLocallyOfHomotopyDimensionLE_of_isBasis_hasHeytingDimLE
    {B : Set (Opens (ULift.{u + 1} X))} (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {n : ℕ}
    (hn : ∀ V ∈ B, IsHeytingSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) ∧
      HasHeytingDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) (n : Ordinal.{u})) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n :=
  isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_basis
    (fun _ hF ↦ hF.isLimitDiagram_posetCone_basis hB hinf) n fun V hV _ _ _ hf ↦
      have ⟨_, hV⟩ := hn V hV
      hf.surjective_mapπ₀_of_hasHeytingDimLE _ hV

/-- **HTT Remark 7.2.4.18.** Let `X` be a Heyting space of Heyting dimension at most `n`. Then
`Shv(X)` is locally of homotopy dimension at most `n`. -/
theorem HasHeytingDimLE.isLocallyOfHomotopyDimensionLE_sheavesOfSpace [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n := by
  have hφ (V : Opens (ULift.{u + 1} X)) (hV : IsCompact (V : Set (ULift.{u + 1} X))) :
      IsCompact ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V : Set X) :=
    Homeomorph.ulift.symm.isCompact_preimage.2 hV
  have : IsHeytingSpace (ULift.{u + 1} X) :=
    IsHeytingSpace.of_homeomorph (Homeomorph.ulift.{u + 1, u} (X := X)).symm
  refine isLocallyOfHomotopyDimensionLE_of_isBasis_hasHeytingDimLE
    (B := {V | IsCompact (V : Set (ULift.{u + 1} X))}) (Opens.isBasis_iff_nbhd.2 fun {V x} hx ↦ ?_)
    (fun V hV W hW ↦ IsHeytingSpace.isCompact_inter_of_isOpen V.isOpen hV W.isOpen hW) fun V hV ↦
      ⟨IsHeytingSpace.of_compactOpen (Opens.isOpen _) (hφ V hV),
        hX.of_compactOpen (Opens.isOpen _) (hφ V hV)⟩
  obtain ⟨W, ⟨hWo, hWc⟩, hxW, hWV⟩ := (IsHeytingSpace.isTopologicalBasis_compactOpen
    (X := ULift.{u + 1} X)).exists_subset_of_mem_open hx V.isOpen
  exact ⟨⟨W, hWo⟩, hWc, hxW, hWV⟩

/-- **HTT Remark 7.2.4.18, hypercompleteness.** Let `X` be a Heyting space of finite Heyting
dimension. Then the `∞`-topos `Shv(X)` is hypercomplete. -/
theorem HasHeytingDimLE.hypercompletion_sheavesOfSpace_eq_top [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  have : Small.{u} (ULift.{u + 1} X) := inferInstance
  hX.isLocallyOfHomotopyDimensionLE_sheavesOfSpace.hypercompletion_eq_top
    (isInfinityTopos_sheavesOfSpace _)

/-- Let `X` be a Heyting space of finite Heyting dimension. Then the points of `Shv(X)` given by
the points of `X` detect equivalences, so `Shv(X)` has enough points. -/
theorem HasHeytingDimLE.hasEnoughPoints_sheavesOfSpace [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u})) :
    HasEnoughPoints (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  IsLocallyOfHomotopyDimensionLE.hasEnoughPoints_sheavesOfSpace
    hX.isLocallyOfHomotopyDimensionLE_sheavesOfSpace

/-! ### Noetherian spaces -/

/-- The ordinal rank of an irreducible closed subset `K` of a Noetherian space is at most the
natural number `n` exactly when chains of irreducible closed subsets ending in `K` have length at
most `n`. -/
theorem krullRank_le_nat_iff_height_le [NoetherianSpace X] (K : IrreducibleCloseds X) (n : ℕ) :
    krullRank K ≤ n ↔ Order.height K ≤ n := by
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rw [krullRank_le_iff, Order.height_le_coe_iff]
    refine forall₂_congr fun K' _ ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.lt_succ_iff, ih n n.lt_succ_self,
        Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top n)]

/-- For a Noetherian space, the ordinal Krull dimension of the Book is at most the natural number
`n` exactly when the Krull dimension of Mathlib, which is defined by the lengths of chains, is at
most `n`. -/
theorem krullDim_le_nat_iff_topologicalKrullDim_le (X : Type u) [TopologicalSpace X]
    [NoetherianSpace X] (n : ℕ) :
    krullDim X ≤ ((n : Ordinal.{u}) : WithBot Ordinal.{u}) ↔ topologicalKrullDim X ≤ n := by
  rw [krullDim_le_coe_iff, topologicalKrullDim, Order.krullDim_eq_iSup_height, iSup_le_iff]
  refine forall_congr' fun K ↦ (krullRank_le_nat_iff_height_le K n).trans ?_
  exact WithBot.coe_le_coe.symm

/-- **HTT Proposition 7.2.4.7** for Mathlib's Krull dimension: a Noetherian space has Heyting
dimension at most the natural number `n` exactly when chains of irreducible closed subsets have
length at most `n`. -/
theorem hasHeytingDimLE_nat_iff_topologicalKrullDim_le (X : Type u) [TopologicalSpace X]
    [NoetherianSpace X] (n : ℕ) :
    HasHeytingDimLE X (n : Ordinal.{u}) ↔ topologicalKrullDim X ≤ n :=
  (hasHeytingDimLE_iff_krullDim_le X _).trans (krullDim_le_nat_iff_topologicalKrullDim_le X n)

/-- **Noetherian spaces of finite Krull dimension.** Let `X` be a Noetherian space such that the
lengths of chains of irreducible closed subsets are bounded. Then `Shv(X)` is hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_eq_top_of_noetherianSpace [NoetherianSpace X]
    (hX : topologicalKrullDim X < ⊤) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim X ≤ n := by
    induction h : topologicalKrullDim X with
    | bot => exact ⟨0, bot_le⟩
    | coe m =>
      rw [h] at hX
      obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 fun h : m = ⊤ ↦ hX.ne (h ▸ rfl)
      exact ⟨n, le_rfl⟩
  exact ((hasHeytingDimLE_nat_iff_topologicalKrullDim_le X n).2 hn
    ).hypercompletion_sheavesOfSpace_eq_top

/-- **Locally Noetherian spaces.** Suppose that every point of `X` has an open neighbourhood which
is a Noetherian space of Krull dimension at most `n`. Then `Shv(X)` is locally of homotopy dimension
at most `n`. The space `X` need not be quasi-compact, so this applies to the underlying space of a
locally Noetherian scheme of dimension at most `n`. -/
theorem isLocallyOfHomotopyDimensionLE_of_forall_noetherianSpace {n : ℕ}
    (hX : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ NoetherianSpace U ∧ topologicalKrullDim U ≤ n) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  refine isLocallyOfHomotopyDimensionLE_of_isBasis_hasHeytingDimLE
    (B := {V | ∃ U : Opens X, φ V ≤ U ∧ NoetherianSpace U ∧ topologicalKrullDim U ≤ n})
    (Opens.isBasis_iff_nbhd.2 fun {V x} hx ↦ ?_)
    (fun _ ⟨U, hVU, hU⟩ _ _ ↦ ⟨U, (φ.monotone inf_le_left).trans hVU, hU⟩)
    fun V ⟨U, hVU, _, hU⟩ ↦ ?_
  · obtain ⟨U, hxU, hU⟩ := hX x.down
    obtain ⟨U, rfl⟩ := φ.surjective U
    exact ⟨V ⊓ U, ⟨φ U, φ.monotone inf_le_right, hU⟩, ⟨hx, hxU⟩, inf_le_left⟩
  · have hi : Topology.IsInducing (Set.inclusion hVU) := (Topology.IsEmbedding.inclusion hVU).1
    have : NoetherianSpace (φ V) := hi.noetherianSpace
    exact ⟨inferInstance, (hasHeytingDimLE_nat_iff_topologicalKrullDim_le _ n).2
      (hi.topologicalKrullDim_le.trans hU)⟩

end

end HigherToposTheory
