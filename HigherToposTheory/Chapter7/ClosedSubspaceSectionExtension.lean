module

public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.ParacompactOpenBasis
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.RealizedCoveringNerve
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.SimplicialPresheafCellularModel

import Mathlib.Data.Nat.Pairing
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter7.RealizedCoveringNerve

/-!
# Extension of sections over closed subspaces (HTT Corollary 7.1.5.5)

Formalization of **HTT Corollary 7.1.5.5** (April 9, 2017,
[PDF pp. 725–726](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725), printed pp. 707–708)
and its underlying topological/simplicial machinery from HTT §7.1.5:

- **Ordered-simplex support data (`OrderedSupportData`)**: An antitone family of basic open sets
  `supportOpen : Finset V → B` with `supportOpen ∅ = ⊤`, together with the associated subpresheaf
  `presheaf ⊆ const(Δ^V)` on `B` (connected to `CellularOrderedSimplexModel` from HTT Lemma
  7.1.4.1 via `OrderedSupportData.ofCellularModel` and `presheafIsoOfCellularModel`), its relative
  realization `RelativeRealization.obj D.presheaf`, and its barycentric coordinates and charts.
- **Mapping complexes over a base (`sliceMappingSpace`) and locally finite subcomplex
  (`locallyFiniteMapSubcomplex`)**: The Kan complex `Map_{Top_{/X}}(Z, |F|_X)` and the simplicial
  subset `Map⁰_{Top_{/X}}(Z, |F|_X)` cut out by condition `(*)` of HTT Lemma 7.1.5.2.
- **Assertion (a) of HTT Corollary 7.1.5.5 (`exists_paracompactOpenBasis_lift_locallyFiniteMapVertex`)**:
  For a paracompact Hausdorff space `X` and closed subset `Y ⊆ X`, every vertex of
  `Map⁰_{Top_{/X}}(Y, |F|_X)` lifts strictly to a vertex of `Map⁰_{Top_{/X}}(U, |F|_X)` for some
  open `F_σ`-neighborhood `U ∈ paracompactOpenBasis X` of `Y`.
- **Path-component surjectivity (`exists_edge_to_locallyFiniteMapSubcomplex`)**: For any
  paracompact Hausdorff space `Z` over `X`, every vertex of `Map_{Top_{/X}}(Z, |F|_X)` is
  connected by a `1`-simplex to a vertex of `Map⁰_{Top_{/X}}(Z, |F|_X)` (the `π₀`-surjectivity
  part of HTT Lemma 7.1.5.2).
- **HTT Corollary 7.1.5.5**:
  - `exists_open_section_samePathComponent_mapOver`: unconditional extension up to path component
    for `Map_{Top_{/X}}(-, |F|_X)` over any closed subspace `Y ⊆ X` of a paracompact Hausdorff
    space `X`.
  - `exists_open_section_samePathComponent_relativeSingularSheaf`: unconditional version in
    `Shv(X)` for `relativeSingularSheaf |F|_X` and its closed-subspace pullback
    `relativeSingularSheaf (|F|_X ×_X Y)`.
  - `exists_open_section_samePathComponent_of_cellularRepresentation`: conditional `Shv(X)`
    transport theorem. Its inputs `iStarF ∈ Shv(Y)` and `u : F ⟶ i_* iStarF` are arbitrary and
    are related to `F` only through the hypothesis `CellularClosedPullbackRepresentation`; they
    are not identified here with the inverse image `i^* F` (`sheafPullback`) and the adjunction
    unit. The exact corollary additionally needs that identification, HTT Corollary 7.1.4.4 and
    Proposition 7.1.5.1.
-/

public section

open CategoryTheory Convexity Filter Opposite Set SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval Classical

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Open `F_σ` neighborhoods of closed sets and transitivity -/

section OpenFsigmaHelpers

variable {X : Type u} [TopologicalSpace X]

/-- An open `F_σ`-subset of an open `F_σ`-subset is an open `F_σ`-subset of the ambient space. -/
theorem mem_paracompactOpenBasis_of_subtype {W : Set X} (hW : W ∈ paracompactOpenBasis X)
    {U : Set W} (hU : U ∈ paracompactOpenBasis W) :
    (Subtype.val '' U) ∈ paracompactOpenBasis X := by
  obtain ⟨hWo, K, hKclosed, hKunion⟩ := hW
  obtain ⟨hUo, L, hLclosed, hLunion⟩ := hU
  have hClosed (n : ℕ) : ∃ C : Set X, IsClosed C ∧ Subtype.val ⁻¹' C = L n :=
    isClosed_induced_iff.mp (hLclosed n)
  choose C hCclosed hCpre using hClosed
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨hWo.isOpenMap_subtype_val U hUo, fun n ↦ K (e n).1 ∩ C (e n).2,
    fun n ↦ (hKclosed _).inter (hCclosed _), ?_⟩
  ext x
  simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_iUnion,
    mem_inter_iff]
  constructor
  · rintro ⟨hxW, hxU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hKunion ▸ hxW)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hLunion ▸ hxU)
    obtain ⟨n, hn⟩ := e.surjective (i, j)
    refine ⟨n, ?_⟩
    rw [hn]
    refine ⟨hi, ?_⟩
    have hj' : (⟨x, hxW⟩ : W) ∈ Subtype.val ⁻¹' C j := hCpre j ▸ hj
    exact hj'
  · rintro ⟨n, hxK, hxC⟩
    have hxW : x ∈ W := hKunion.symm ▸ mem_iUnion.mpr ⟨(e n).1, hxK⟩
    refine ⟨hxW, hLunion.symm ▸ mem_iUnion.mpr ⟨(e n).2, ?_⟩⟩
    rw [← hCpre (e n).2]
    exact hxC

/-- In a normal space, every open neighborhood of a closed subset contains an open `F_σ`
neighborhood of that closed subset. -/
theorem exists_mem_paracompactOpenBasis_subset_of_isClosed [NormalSpace X]
    {Y W : Set X} (hY : IsClosed Y) (hW : IsOpen W) (hYW : Y ⊆ W) :
    ∃ W' ∈ paracompactOpenBasis X, Y ⊆ W' ∧ W' ⊆ W := by
  obtain ⟨f, hzero, hone, hrange⟩ :=
    exists_continuous_zero_one_of_isClosed hW.isClosed_compl hY
      (disjoint_compl_left_iff_subset.mpr hYW)
  let g : C(X, Icc (0 : ℝ) 1) := ⟨fun x ↦ ⟨f x, hrange x⟩, f.continuous.subtype_mk hrange⟩
  refine ⟨{x | 0 < (g x : ℝ)}, mem_paracompactOpenBasis_iff_exists_pos.mpr ⟨g, rfl⟩, ?_, ?_⟩
  · intro y hy
    change 0 < f y
    rw [show f y = 1 from hone hy]
    exact zero_lt_one
  · intro x hx
    change 0 < f x at hx
    by_contra hxW
    exact hx.ne' (hzero hxW)

end OpenFsigmaHelpers

/-! ### Section 2: Ordered-simplex support data and its relative realization -/

/-- Support data for a subpresheaf `F ⊆ const(Δ^V)` on a family `B` of open subsets of `X`
(HTT Lemmas 7.1.4.1 and 7.1.5.2): an antitone assignment `V₀ ↦ U(V₀) ∈ B` for finite subsets
`V₀ ⊆ V` with `U(∅) = X`. -/
structure OrderedSupportData {X : TopCat.{u}} (B : Set (Opens X)) (V : Type u)
    [LinearOrder V] where
  /-- The maximal basic open set `U(V₀) ∈ B` supporting `Δ^{V₀}`. -/
  supportOpen : Finset V → B
  /-- Larger finite vertex sets have smaller supporting opens. -/
  supportOpen_antitone : ∀ ⦃V₀ V₁ : Finset V⦄, V₀ ⊆ V₁ → supportOpen V₁ ≤ supportOpen V₀
  /-- The empty vertex set is supported on the whole space `X`. -/
  supportOpen_empty : (supportOpen ∅).1 = ⊤

namespace OrderedSupportData

variable {X : TopCat.{u}} {B : Set (Opens X)} {V : Type u} [LinearOrder V]

/-- The finite set of vertices appearing in a simplex of `orderedSimplex V`. -/
@[expose] def verticesOfSimplex {n : SimplexCategory} (x : (orderedSimplex V).obj (op n)) :
    Finset V :=
  Finset.image (orderedSimplexEquiv n x) Finset.univ

theorem verticesOfSimplex_nonempty {n : SimplexCategory} (x : (orderedSimplex V).obj (op n)) :
    (verticesOfSimplex x).Nonempty :=
  ⟨orderedSimplexEquiv n x 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

theorem verticesOfSimplex_map_subset {m n : SimplexCategory} (f : m ⟶ n)
    (x : (orderedSimplex V).obj (op n)) :
    verticesOfSimplex ((orderedSimplex V).map f.op x) ⊆ verticesOfSimplex x := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (f.toOrderHom i))

/-- The simplicial presheaf `F : Bᵒᵖ ⥤ SSet.{u}` associated to `D : OrderedSupportData B V`:
over `W ∈ B`, `F(W) ⊆ Δ^V` consists of those simplices whose vertex set `V₀` satisfies
`W ≤ D.supportOpen V₀`. -/
@[expose] def presheaf (D : OrderedSupportData B V) : Bᵒᵖ ⥤ SSet.{u} where
  obj W :=
    { obj n := { x : (orderedSimplex V).obj n // W.unop ≤ D.supportOpen (verticesOfSimplex x) }
      map f := ↾fun x ↦ ⟨(orderedSimplex V).map f x.1,
        x.2.trans (D.supportOpen_antitone (verticesOfSimplex_map_subset f.unop x.1))⟩
      map_id n := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (by simp)
      map_comp f g := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (by simp) }
  map {W₁ W₂} h :=
    { app n := ↾fun x ↦ ⟨x.1, (leOfHom h.unop).trans x.2⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical inclusion `D.presheaf ⟶ const(Δ^V)`. -/
@[expose] def presheafInclusion (D : OrderedSupportData B V) :
    D.presheaf ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V) where
  app _ := { app _ := ↾Subtype.val, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

instance (D : OrderedSupportData B V) : Mono D.presheafInclusion := by
  rw [NatTrans.mono_iff_mono_app]
  intro W
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  exact Subtype.val_injective

/-- For a `CellularOrderedSimplexModel` on `paracompactOpens X` (from HTT Lemma 7.1.4.1), extract
its `OrderedSupportData`. -/
def ofCellularModel {F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (M : CellularOrderedSimplexModel F) : OrderedSupportData (paracompactOpens X) M.V where
  supportOpen V₀ :=
    if h : V₀.Nonempty then (M.hasSupport V₀ h).choose
    else ⟨⊤, univ_mem_paracompactOpenBasis⟩
  supportOpen_antitone V₀ V₁ hsub := by
    by_cases h₀ : V₀.Nonempty
    · have h₁ : V₁.Nonempty := h₀.mono hsub
      simp only [h₀, h₁, ↓reduceDIte]
      have hmem₁ := ((M.hasSupport V₁ h₁).choose_spec (M.hasSupport V₁ h₁).choose).1 le_rfl
      exact ((M.hasSupport V₀ h₀).choose_spec _).2 ((orderedSubSimplex_mono hsub).trans hmem₁)
    · simp only [h₀, ↓reduceDIte]
      exact fun _ _ ↦ trivial
  supportOpen_empty := by
    simp

/-- The presheaf of `OrderedSupportData.ofCellularModel M` is canonically isomorphic to `M.F'`. -/
def presheafIsoOfCellularModel {F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (M : CellularOrderedSimplexModel F) :
    M.F' ≅ (ofCellularModel M).presheaf := by
  have hmem : ∀ (W : paracompactOpens X) (n : SimplexCategoryᵒᵖ) (x : (M.F'.obj (op W)).obj n),
      W ≤ (ofCellularModel M).supportOpen (verticesOfSimplex ((M.ι.app (op W)).app n x)) := by
    intro W n x
    let V₀ := verticesOfSimplex ((M.ι.app (op W)).app n x)
    have hV₀ : V₀.Nonempty := verticesOfSimplex_nonempty _
    change W ≤ (if h : V₀.Nonempty then (M.hasSupport V₀ h).choose else _)
    simp only [hV₀, ↓reduceDIte]
    rw [(M.hasSupport V₀ hV₀).choose_spec W]
    intro m y hy
    have hcard : V₀.card = (V₀.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hV₀)).symm
    let e := V₀.orderIsoOfFin hcard
    -- Map `x` by a section from `⦋V₀.card - 1⦌` to `n.unop` hitting all vertices of `V₀`.
    have hsurj : ∀ j : Fin (V₀.card - 1 + 1),
        ∃ i : Fin (n.unop.len + 1),
          orderedSimplexEquiv n.unop ((M.ι.app (op W)).app n x) i = (e j).1 := by
      intro j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
      exact ⟨i, hi⟩
    choose idx hidx using hsurj
    have hmono_idx : Monotone idx := by
      intro j₁ j₂ hle
      by_contra hlt
      have hgt : idx j₂ < idx j₁ := lt_of_not_ge hlt
      have hval := (orderedSimplexEquiv n.unop ((M.ι.app (op W)).app n x)).monotone hgt.le
      rw [hidx j₁, hidx j₂] at hval
      have heq : j₁ = j₂ := e.injective (Subtype.ext (le_antisymm (e.monotone hle) hval))
      subst heq
      exact hgt.ne rfl
    let s : ⦋V₀.card - 1⦌ ⟶ n.unop := SimplexCategory.Hom.mk ⟨idx, hmono_idx⟩
    let θ : m.unop ⟶ ⦋V₀.card - 1⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun i ↦ e.symm ⟨orderedSimplexEquiv m.unop y i, hy i⟩,
          fun _ _ hij ↦ e.symm.monotone ((orderedSimplexEquiv m.unop y).monotone hij)⟩
    refine ⟨(M.F'.obj (op W)).map (θ ≫ s).op x, ?_⟩
    have hnat : ((M.ι.app (op W)).app m ((M.F'.obj (op W)).map (θ ≫ s).op x)) =
        ((orderedSimplex M.V).map (θ ≫ s).op ((M.ι.app (op W)).app n x)) :=
      ConcreteCategory.congr_hom ((M.ι.app (op W)).naturality (θ ≫ s).op) x
    rw [hnat]
    apply (orderedSimplexEquiv m.unop).injective
    ext i
    rw [orderedSimplexEquiv_map]
    change orderedSimplexEquiv n.unop ((M.ι.app (op W)).app n x) (idx (θ.toOrderHom i)) = _
    rw [hidx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨orderedSimplexEquiv m.unop y i, hy i⟩)
  have hmem_inv : ∀ (W : paracompactOpens X) (n : SimplexCategoryᵒᵖ)
      (x : ((ofCellularModel M).presheaf.obj (op W)).obj n),
      x.1 ∈ (Subcomplex.range (M.ι.app (op W))).obj n := by
    intro W n x
    let V₀ := verticesOfSimplex x.1
    have hV₀ : V₀.Nonempty := verticesOfSimplex_nonempty x.1
    have hle : W ≤ (M.hasSupport V₀ hV₀).choose := by
      have hx := x.2
      change W ≤ (if h : V₀.Nonempty then (M.hasSupport V₀ h).choose else _) at hx
      simpa only [hV₀, ↓reduceDIte] using hx
    have hsub := ((M.hasSupport V₀ hV₀).choose_spec W).1 hle
    exact hsub n (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hinj (W : paracompactOpens X) (n : SimplexCategoryᵒᵖ) :
      Function.Injective ((M.ι.app (op W)).app n) := by
    have h1 : Mono (M.ι.app (op W)) := (NatTrans.mono_iff_mono_app M.ι).1 M.mono_ι (op W)
    have h2 : Mono ((M.ι.app (op W)).app n) := (NatTrans.mono_iff_mono_app (M.ι.app (op W))).1 h1 n
    exact (mono_iff_injective _).1 h2
  refine NatIso.ofComponents (fun W ↦ NatIso.ofComponents (fun n ↦ ?_) ?_) ?_
  · refine Equiv.toIso (Equiv.ofBijective
      (fun x ↦ ⟨(M.ι.app W).app n x, hmem W.unop n x⟩) ⟨?_, ?_⟩)
    · intro x₁ x₂ h
      exact hinj W.unop n (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := hmem_inv W.unop n y
      exact ⟨x, Subtype.ext hx⟩
  · intro m n f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((M.ι.app W).naturality f) x
  · intro W₁ W₂ h
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (M.ι.naturality h) n) x

/-! #### Relative realization and barycentric coordinates of `D.presheaf` -/

/-- The underlying topological space of the relative realization `|D.presheaf|_X`. -/
abbrev Space (D : OrderedSupportData B V) := RelativeRealization.Space D.presheaf

/-- The relative realization `|D.presheaf|_X` as an object of `Over X`. -/
abbrev obj (D : OrderedSupportData B V) : Over X := RelativeRealization.obj D.presheaf

/-- The barycentric weights of a point of `D.Space` in `StdSimplex ℝ V`. -/
def weights (D : OrderedSupportData B V) : D.Space → StdSimplex ℝ V :=
  Quot.lift (fun z ↦ z.2.2.map (orderedSimplexEquiv z.1.2.1 z.1.2.2.1)) (by
    rintro _ _ (⟨f, n, a, x, t⟩ | ⟨W, f, a, x, t⟩)
    · rfl
    · change t.map (orderedSimplexEquiv _ ((orderedSimplex V).map f.op a.1)) =
        (t.map f.toOrderHom).map (orderedSimplexEquiv _ a.1)
      rw [StdSimplex.map_map]
      rfl)

@[simp] theorem weights_ι (D : OrderedSupportData B V) (W : B) (n : SimplexCategory)
    (a : (D.presheaf.obj (op W)).obj (op n))
    (z : W.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    D.weights (RelativeRealization.ι D.presheaf W n a z) =
      z.2.map (orderedSimplexEquiv n a.1) := by
  rfl

/-- Enumeration of a nonempty finite subset of `V` in increasing order. -/
private def enumeration {S : Finset V} (hS : S.Nonempty) :
    Fin (S.card - 1 + 1) ≃o S :=
  S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm

/-- The canonical simplex of `D.presheaf` over `D.supportOpen S` spanning a nonempty finite
subset `S : Finset V`. -/
private def chartSimplex (D : OrderedSupportData B V) (S : Finset V) (hS : S.Nonempty) :
    (D.presheaf.obj (op (D.supportOpen S))).obj (op ⦋S.card - 1⦌) :=
  let e := enumeration hS
  let a : Fin (S.card - 1 + 1) →o V := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.monotone h⟩
  ⟨(orderedSimplexEquiv ⦋S.card - 1⦌).symm a, by
    apply D.supportOpen_antitone
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    simp only [Equiv.apply_symm_apply]
    exact (e i).2⟩

/-- The finite barycentric chart `(D.supportOpen S) × |Δ^S| ⟶ D.Space`. -/
def chart (D : OrderedSupportData B V) (S : Finset V) (hS : S.Nonempty) :
    C((D.supportOpen S).1 × StdSimplex ℝ S, D.Space) :=
  (RelativeRealization.ι D.presheaf (D.supportOpen S) ⦋S.card - 1⦌ (D.chartSimplex S hS)).comp
    ((ContinuousMap.id _).prodMap ⟨_, StdSimplex.continuous_map ℝ (enumeration hS).symm⟩)

@[simp] theorem weights_chart (D : OrderedSupportData B V) (S : Finset V) (hS : S.Nonempty)
    (x : (D.supportOpen S).1) (t : StdSimplex ℝ S) :
    D.weights (D.chart S hS (x, t)) = t.map Subtype.val := by
  change (t.map (enumeration hS).symm).map (orderedSimplexEquiv _ (D.chartSimplex S hS).1) = _
  rw [StdSimplex.map_map]
  congr 1
  funext i
  change (enumeration hS ((enumeration hS).symm i)).1 = i.1
  rw [OrderIso.apply_symm_apply]

@[simp] theorem base_chart (D : OrderedSupportData B V) (S : Finset V) (hS : S.Nonempty)
    (x : (D.supportOpen S).1) (t : StdSimplex ℝ S) :
    RelativeRealization.base D.presheaf (D.chart S hS (x, t)) = (x : X) :=
  RelativeRealization.base_ι D.presheaf (D.supportOpen S) ⦋S.card - 1⦌ (D.chartSimplex S hS)
    (x, t.map (enumeration hS).symm)

private theorem eq_chart (D : OrderedSupportData B V) (S : Finset V) (hS : S.Nonempty)
    {W : B} {n : SimplexCategory} (a : (D.presheaf.obj (op W)).obj (op n))
    (z : W.1 × StdSimplex ℝ (Fin (n.len + 1)))
    (x : (D.supportOpen S).1) (hx : (x : X) = (z.1 : X))
    (h : ∀ i, orderedSimplexEquiv n a.1 i ∈ S)
    (hWS : W ≤ D.supportOpen S) :
    RelativeRealization.ι D.presheaf W n a z =
      D.chart S hS (x, z.2.map (fun i ↦ (⟨orderedSimplexEquiv n a.1 i, h i⟩ : S))) := by
  let e := enumeration hS
  let f : n ⟶ ⦋S.card - 1⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ e.symm ⟨orderedSimplexEquiv n a.1 i, h i⟩,
      fun _ _ hij ↦ e.symm.monotone ((orderedSimplexEquiv n a.1).monotone hij)⟩
  let k : W ⟶ D.supportOpen S := homOfLE hWS
  have ha : (D.presheaf.map k.op).app (op n)
      ((D.presheaf.obj (op (D.supportOpen S))).map f.op (D.chartSimplex S hS)) = a := by
    apply Subtype.ext
    apply (orderedSimplexEquiv n).injective
    ext i
    change orderedSimplexEquiv ⦋S.card - 1⦌ (D.chartSimplex S hS).1 (f.toOrderHom i) = _
    simp only [chartSimplex, Equiv.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨orderedSimplexEquiv n a.1 i, h i⟩)
  change RelativeRealization.ι D.presheaf W n a z =
    RelativeRealization.ι D.presheaf (D.supportOpen S) ⦋S.card - 1⦌ (D.chartSimplex S hS)
      (x, (z.2.map _).map e.symm)
  rw [StdSimplex.map_map]
  change RelativeRealization.ι D.presheaf W n a z =
    RelativeRealization.ι D.presheaf (D.supportOpen S) ⦋S.card - 1⦌ (D.chartSimplex S hS)
      (x, z.2.map f.toOrderHom)
  rw [← RelativeRealization.ι_simplex D.presheaf (D.supportOpen S) f (D.chartSimplex S hS) x z.2]
  rw [← ha, RelativeRealization.ι_restrict]
  congr 1
  exact Prod.ext (Subtype.ext hx.symm) rfl

private theorem eq_chart_support (D : OrderedSupportData B V)
    {W : B} {n : SimplexCategory} (a : (D.presheaf.obj (op W)).obj (op n))
    (z : W.1 × StdSimplex ℝ (Fin (n.len + 1)))
    (S : Finset V) (hS : S.Nonempty)
    (hS_eq : S = (z.2.map (orderedSimplexEquiv n a.1)).weights.support) :
    have hsub : S ⊆ verticesOfSimplex a.1 := by
      intro v hv
      rw [hS_eq] at hv
      have hne : (z.2.map (orderedSimplexEquiv n a.1)).weights v ≠ 0 :=
        Finsupp.mem_support_iff.mp hv
      have hr : v ∈ Set.range (orderedSimplexEquiv n a.1) := by
        by_contra h
        exact hne (Finsupp.mapDomain_of_notMem_range _ _ h)
      obtain ⟨i, rfl⟩ := hr
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hx : (z.1 : X) ∈ (D.supportOpen S).1 :=
      (a.2.trans (D.supportOpen_antitone hsub)) z.1.2
    ∃ t : StdSimplex ℝ S,
      t.map Subtype.val = z.2.map (orderedSimplexEquiv n a.1) ∧
      RelativeRealization.ι D.presheaf W n a z = D.chart S hS (⟨z.1, hx⟩, t) := by
  intro hsub hx
  -- Restrict to the indices of `n` whose image lies in `S` (all indices with positive weight).
  let J : Finset (Fin (n.len + 1)) := z.2.weights.support
  have hJ : J.Nonempty := z.2.support_weights_nonempty
  have hJ_card : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hJ)).symm
  let eJ := J.orderIsoOfFin hJ_card
  let g : ⦋J.card - 1⦌ ⟶ n := SimplexCategory.Hom.mk ⟨fun j ↦ (eJ j).1, fun _ _ h ↦ eJ.monotone h⟩
  obtain ⟨r, hr⟩ := (StdSimplex.mem_range_map_iff g.toOrderHom z.2).2 (by
    intro i hi
    by_contra hne
    have hiJ : i ∈ J := Finsupp.mem_support_iff.mpr hne
    exact hi ⟨eJ.symm ⟨i, hiJ⟩, congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hiJ⟩)⟩)
  have hJmap : ∀ j : Fin (J.card - 1 + 1), orderedSimplexEquiv n a.1 (g.toOrderHom j) ∈ S := by
    intro j
    rw [hS_eq, Finsupp.mem_support_iff]
    change (Finsupp.mapDomain (orderedSimplexEquiv n a.1) z.2.weights)
      (orderedSimplexEquiv n a.1 (eJ j).1) ≠ 0
    have hpos : 0 < z.2.weights (eJ j).1 :=
      lt_of_le_of_ne (z.2.nonneg _) (Finsupp.mem_support_iff.mp (eJ j).2).symm
    have hle : z.2.weights (eJ j).1 ≤
        (Finsupp.mapDomain (orderedSimplexEquiv n a.1) z.2.weights)
          (orderedSimplexEquiv n a.1 (eJ j).1) := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply]
      change z.2.weights (eJ j).1 ≤
        ∑ i ∈ z.2.weights.support, Finsupp.single (orderedSimplexEquiv n a.1 i) (z.2.weights i)
          (orderedSimplexEquiv n a.1 (eJ j).1)
      have hterm : z.2.weights (eJ j).1 =
          Finsupp.single (orderedSimplexEquiv n a.1 (eJ j).1) (z.2.weights (eJ j).1)
            (orderedSimplexEquiv n a.1 (eJ j).1) := by simp
      rw [hterm]
      exact Finset.single_le_sum (f := fun i ↦ Finsupp.single (orderedSimplexEquiv n a.1 i)
        (z.2.weights i) (orderedSimplexEquiv n a.1 (eJ j).1))
        (fun i _ ↦ by
          by_cases h : orderedSimplexEquiv n a.1 i = orderedSimplexEquiv n a.1 (eJ j).1
          · rw [Finsupp.single_apply]; simp only [h, ↓reduceIte]; exact z.2.nonneg i
          · rw [Finsupp.single_apply]; simp only [h, ↓reduceIte]; rfl) (eJ j).2
    exact (hpos.trans_le hle).ne'
  let a' : (D.presheaf.obj (op W)).obj (op ⦋J.card - 1⦌) :=
    (D.presheaf.obj (op W)).map g.op a
  have hWS : W ≤ D.supportOpen S := a.2.trans (D.supportOpen_antitone hsub)
  have hι : RelativeRealization.ι D.presheaf W n a z =
      RelativeRealization.ι D.presheaf W ⦋J.card - 1⦌ a' (z.1, r) := by
    rw [show z = (z.1, r.map g.toOrderHom) from Prod.ext rfl hr.symm]
    exact (RelativeRealization.ι_simplex D.presheaf W g a z.1 r).symm
  let t : StdSimplex ℝ S := r.map (fun j ↦ (⟨orderedSimplexEquiv ⦋J.card - 1⦌ a'.1 j, hJmap j⟩ : S))
  refine ⟨t, ?_, ?_⟩
  · change (r.map _).map Subtype.val = z.2.map (orderedSimplexEquiv n a.1)
    rw [StdSimplex.map_map, ← hr, StdSimplex.map_map]
    rfl
  · rw [hι]
    exact D.eq_chart S hS a' (z.1, r) ⟨z.1, hx⟩ rfl hJmap hWS

/-- Points of `D.Space` are uniquely determined by their base point and barycentric weights. -/
theorem ext (D : OrderedSupportData B V) {y z : D.Space}
    (hx : RelativeRealization.base D.presheaf y = RelativeRealization.base D.presheaf z)
    (hw : D.weights y = D.weights z) : y = z := by
  induction y using Quot.ind with
  | _ y =>
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨⟨W₁, n₁, a₁⟩, x₁, r₁⟩ := y
      obtain ⟨⟨W₂, n₂, a₂⟩, x₂, r₂⟩ := z
      change (x₁ : X) = (x₂ : X) at hx
      change r₁.map (orderedSimplexEquiv n₁ a₁.1) = r₂.map (orderedSimplexEquiv n₂ a₂.1) at hw
      let S := (r₁.map (orderedSimplexEquiv n₁ a₁.1)).weights.support
      have hS : S.Nonempty := (r₁.map (orderedSimplexEquiv n₁ a₁.1)).support_weights_nonempty
      obtain ⟨t₁, ht₁, h₁⟩ := D.eq_chart_support a₁ (x₁, r₁) S hS rfl
      obtain ⟨t₂, ht₂, h₂⟩ := D.eq_chart_support a₂ (x₂, r₂) S hS
        (congrArg (fun q : StdSimplex ℝ V ↦ q.weights.support) hw)
      change RelativeRealization.ι D.presheaf W₁ n₁ a₁ (x₁, r₁) =
        RelativeRealization.ι D.presheaf W₂ n₂ a₂ (x₂, r₂)
      rw [h₁, h₂]
      congr 1
      refine Prod.ext (Subtype.ext hx) ?_
      apply StdSimplex.weights_inj.mp
      apply Finsupp.mapDomain_injective (f := (Subtype.val : S → V)) Subtype.val_injective
      change (t₁.map Subtype.val).weights = (t₂.map Subtype.val).weights
      rw [ht₁, ht₂, hw]

/-- Barycentric model of `D.Space`: pairs `(x, w)` in `X × |Δ^V|` with `x ∈ U(supp(w))`. -/
abbrev Barycentric (D : OrderedSupportData B V) :=
  { p : X × StdSimplex ℝ V // p.1 ∈ (D.supportOpen p.2.weights.support).1 }

theorem mem_supportOpen_weights (D : OrderedSupportData B V) (y : D.Space) :
    RelativeRealization.base D.presheaf y ∈ (D.supportOpen (D.weights y).weights.support).1 := by
  induction y using Quot.ind with
  | _ z =>
    obtain ⟨⟨W, n, a⟩, x, r⟩ := z
    have hsub : (r.map (orderedSimplexEquiv n a.1)).weights.support ⊆ verticesOfSimplex a.1 := by
      intro v hv
      have hne : (r.map (orderedSimplexEquiv n a.1)).weights v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hr : v ∈ Set.range (orderedSimplexEquiv n a.1) := by
        by_contra h
        exact hne (Finsupp.mapDomain_of_notMem_range _ _ h)
      obtain ⟨i, rfl⟩ := hr
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (a.2.trans (D.supportOpen_antitone hsub)) x.2

/-- Bijection between `D.Space` and its barycentric description `D.Barycentric`. -/
def barycentricEquiv (D : OrderedSupportData B V) : D.Space ≃ D.Barycentric :=
  Equiv.ofBijective
    (fun y ↦ ⟨(RelativeRealization.base D.presheaf y, D.weights y), D.mem_supportOpen_weights y⟩)
    ⟨fun _ _ h ↦ D.ext (congrArg (fun p : D.Barycentric ↦ p.1.1) h)
      (congrArg (fun p : D.Barycentric ↦ p.1.2) h), by
      intro ⟨⟨x, w⟩, hx⟩
      let S := w.weights.support
      have hS : S.Nonempty := w.support_weights_nonempty
      obtain ⟨t, ht⟩ := (StdSimplex.mem_range_map_iff (Subtype.val : S → V) w).2 (by
        intro v hv
        exact Finsupp.notMem_support_iff.1 (fun h ↦ hv ⟨⟨v, h⟩, rfl⟩))
      refine ⟨D.chart S hS (⟨x, hx⟩, t), Subtype.ext (Prod.ext rfl ?_)⟩
      exact (D.weights_chart S hS ⟨x, hx⟩ t).trans ht⟩

@[simp] theorem base_barycentricEquiv_symm (D : OrderedSupportData B V) (p : D.Barycentric) :
    RelativeRealization.base D.presheaf (D.barycentricEquiv.symm p) = p.1.1 :=
  congrArg (fun q : D.Barycentric ↦ q.1.1) (D.barycentricEquiv.apply_symm_apply p)

@[simp] theorem weights_barycentricEquiv_symm (D : OrderedSupportData B V) (p : D.Barycentric) :
    D.weights (D.barycentricEquiv.symm p) = p.1.2 :=
  congrArg (fun q : D.Barycentric ↦ q.1.2) (D.barycentricEquiv.apply_symm_apply p)

/-- Each barycentric coordinate function `D.Space → ℝ` is continuous. -/
theorem continuous_weight (D : OrderedSupportData B V) (v : V) :
    Continuous (fun z : D.Space ↦ (D.weights z).weights v) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma
  intro i
  exact (StdSimplex.continuous_weights_apply ℝ v).comp
    ((StdSimplex.continuous_map ℝ (orderedSimplexEquiv i.2.1 i.2.2.1)).comp continuous_snd)

/-- Local continuity criterion into `D.Space`: a map whose base and weights are continuous and
which locally takes values in a single finite support `S` over `D.supportOpen S` is continuous
at that point. -/
theorem continuousAt_of_finite_support (D : OrderedSupportData B V)
    {T : Type*} [TopologicalSpace T] {f : T → D.Space} {y : T}
    (hb : Continuous (RelativeRealization.base D.presheaf ∘ f))
    (hw : ∀ v, Continuous (fun z ↦ (D.weights (f z)).weights v))
    {S : Finset V}
    (h : ∀ᶠ z in 𝓝 y, RelativeRealization.base D.presheaf (f z) ∈ (D.supportOpen S).1 ∧
      ∀ v ∉ S, (D.weights (f z)).weights v = 0) : ContinuousAt f y := by
  let N := {z | RelativeRealization.base D.presheaf (f z) ∈ (D.supportOpen S).1 ∧
    ∀ v ∉ S, (D.weights (f z)).weights v = 0}
  have hy : y ∈ N := mem_of_mem_nhds h
  have hS : S.Nonempty := by
    obtain ⟨v, hv⟩ := (D.weights (f y)).support_weights_nonempty
    exact ⟨v, by
      by_contra hs
      exact Finsupp.mem_support_iff.1 hv (hy.2 v hs)⟩
  have ht (z : N) : ∃ t : StdSimplex ℝ S, t.map Subtype.val = D.weights (f z) :=
    (StdSimplex.mem_range_map_iff (Subtype.val : S → V) _).2
      (fun v hv ↦ z.2.2 v (fun hs ↦ hv ⟨⟨v, hs⟩, rfl⟩))
  let t (z : N) := (ht z).choose
  have htw (z : N) (v : S) : (t z).weights v = (D.weights (f z)).weights v := by
    rw [← (ht z).choose_spec]
    exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v).symm
  have hct : Continuous t := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous_iff.mpr
    exact continuous_pi
      (fun v ↦ ((hw v).comp continuous_subtype_val).congr (fun z ↦ (htw z v).symm))
  let b (z : N) : (D.supportOpen S).1 := ⟨RelativeRealization.base D.presheaf (f z), z.2.1⟩
  have hcb : Continuous b := (hb.comp continuous_subtype_val).subtype_mk _
  have hc : Continuous (N.domRestrict f) :=
    ((D.chart S hS).continuous.comp (hcb.prodMk hct)).congr (fun z ↦
      D.ext rfl ((D.weights_chart S hS _ _).trans (ht z).choose_spec))
  exact ((continuousOn_iff_continuous_domRestrict.mpr hc) y hy).continuousAt h

end OrderedSupportData

/-! ### Section 3: Mapping complexes `Map_{Top_{/X}}(Z, E)` and `Map⁰_{Top_{/X}}(Z, |F|_X)` -/

section MapOver

variable {X : TopCat.{u}}

/-- Vertices of `sliceMappingSpace p q` are continuous maps `p.left → q.left` over `X`. -/
@[expose] def mapOverVertexEquiv (p q : Over X) :
    (sliceMappingSpace p q) _⦋0⦌ ≃ { s : C(p.left, q.left) // ∀ z, q.hom (s z) = p.hom z } where
  toFun v := ⟨v.1.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ default)),
    fun z ↦ v.2 (z, default)⟩
  invFun s := ⟨s.1.comp ContinuousMap.fst, fun z ↦ s.2 z.1⟩
  left_inv v := Subtype.ext (by
    ext ⟨x, t⟩
    change v.1 (x, default) = v.1 (x, t)
    congr 1
    exact Prod.ext rfl (Subsingleton.elim _ _))
  right_inv s := Subtype.ext (by ext x; rfl)

/-- Over an open subset `U : Opens X`, `sliceMappingSpace` is canonically isomorphic to
`relativeSingularSet`. -/
@[expose] def mapOverSimplicialSetOpensIso (U : Opens X) (q : Over X) :
    sliceMappingSpace (Over.mk (Opens.inclusion' U)) q ≅ relativeSingularSet q U where
  hom := { app _ := ↾id, naturality _ _ _ := rfl }
  inv := { app _ := ↾id, naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private def mapOverEvaluate (p q : Over X) (a : p.left) :
    sliceMappingSpace p q ⟶ TopCat.toSSet.obj q.left where
  app n := ↾fun s ↦ (q.left.toSSetObjEquiv n).symm
    (s.1.comp ((ContinuousMap.const _ a).prodMk (ContinuousMap.id _)))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (q.left.toSSetObjEquiv n).injective
    ext t
    change (q.left.toSSetObjEquiv n) ((q.left.toSSetObjEquiv n).symm _) t =
      (q.left.toSSetObjEquiv n) ((TopCat.toSSet.obj q.left).map f
        ((q.left.toSSetObjEquiv m).symm _)) t
    rw [Equiv.apply_symm_apply]
    rfl

private theorem singularSimplexEquiv_mapOverEvaluate (p q : Over X) (a : p.left) {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ sliceMappingSpace p q) (t : StdSimplex ℝ (Fin (n + 1))) :
    singularSimplexEquiv q.left n (f ≫ mapOverEvaluate p q a) t =
      (SSet.yonedaEquiv f).1 (a, t) := by
  unfold singularSimplexEquiv
  dsimp only [Equiv.trans_apply]
  rw [SSet.yonedaEquiv_comp]
  change ((q.left.toSSetObjEquiv (op ⦋n⦌))
    ((q.left.toSSetObjEquiv (op ⦋n⦌)).symm _)) t = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- `Map_{Top_{/X}}(p, q)` is a Kan complex for all `p, q ∈ Over X`. -/
theorem sliceMappingSpace_kanComplex (p q : Over X) :
    SSet.KanComplex (sliceMappingSpace p q) := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  let g (a : p.left) (j : Fin (n + 2)) (hj : j ≠ i) := f j hj ≫ mapOverEvaluate p q a
  have hg (a : p.left) : SSet.horn.IsCompatible (g a) := by
    obtain ⟨h, hh⟩ := hf.exists_desc
    simpa only [g, ← Category.assoc, hh] using
      SSet.horn.IsCompatible.of_hom (h ≫ mapOverEvaluate p q a)
  obtain ⟨G, hG, hvalues⟩ := exists_parametrized_singular_hornFiller q.left g hg (by
    intro j hj
    exact (SSet.yonedaEquiv (f j hj)).1.continuous.congr
      (fun z ↦ (singularSimplexEquiv_mapOverEvaluate p q z.1 (f j hj) z.2).symm))
  let s : (sliceMappingSpace p q) _⦋n + 1⦌ := ⟨G, fun z ↦ by
    obtain ⟨j, hj, t, ht⟩ := hvalues z.1 z.2
    change q.hom (G (z.1, z.2)) = _
    rw [ht, singularSimplexEquiv_mapOverEvaluate]
    exact (SSet.yonedaEquiv (f j hj)).2 (z.1, t)⟩
  refine ⟨SSet.yonedaEquiv.symm s, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
  apply Subtype.ext
  ext z
  change (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ j) ≫
    (SSet.yonedaEquiv.symm s : (Δ[n + 1] : SSet.{u}) ⟶ sliceMappingSpace p q))).1 z = _
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  change G (z.1, z.2.map j.succAbove) = _
  rw [hG, singularSimplexEquiv_mapOverEvaluate]

/-- Condition `(*)` of HTT Lemma 7.1.5.2 for an `n`-simplex `τ` of `Map_{Top_{/X}}(p, |F|_X)`:
there exists a locally finite family of open subsets `{U_v ⊆ p.left × |Δⁿ|}_{v ∈ V}` such that
each `U_v` contains `tsupport φ_v` and `⋂_{v ∈ V₀} U_v` maps into `U(V₀)` for every finite
`V₀ ⊆ V`. -/
@[expose] def SatisfiesLocallyFiniteSupport {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData B V) (p : Over X) {n : SimplexCategory}
    (τ : SliceMappingSimplex p D.obj n) : Prop :=
  ∃ U : V → Set (p.left × StdSimplex ℝ (Fin (n.len + 1))),
    (∀ v, IsOpen (U v)) ∧
    LocallyFinite U ∧
    (∀ v, tsupport (fun z ↦ (D.weights (τ.1 z)).weights v) ⊆ U v) ∧
    (∀ V₀ : Finset V, (⋂ v ∈ V₀, U v) ⊆ (fun z ↦ p.hom z.1) ⁻¹' ((D.supportOpen V₀).1 : Set X))

/-- The simplicial subset `Map⁰_{Top_{/X}}(p, |F|_X) ⊆ Map_{Top_{/X}}(p, |F|_X)` of HTT Lemma
7.1.5.2 spanned by simplices satisfying condition `(*)`. -/
@[expose] def locallyFiniteMapSubcomplex {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData B V) (p : Over X) :
    (sliceMappingSpace p D.obj).Subcomplex where
  obj n := { τ | SatisfiesLocallyFiniteSupport D p τ }
  map {m n} f τ hτ := by
    obtain ⟨U, hUopen, hUlf, hUsupp, hUinter⟩ := hτ
    let φ : p.left × StdSimplex ℝ (Fin (n.unop.len + 1)) →
        p.left × StdSimplex ℝ (Fin (m.unop.len + 1)) :=
      fun z ↦ (z.1, z.2.map f.unop.toOrderHom)
    have hφ : Continuous φ :=
      continuous_fst.prodMk ((StdSimplex.continuous_map ℝ f.unop).comp continuous_snd)
    refine ⟨fun v ↦ φ ⁻¹' U v, fun v ↦ (hUopen v).preimage hφ,
      hUlf.preimage_continuous hφ, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
    · refine (tsupport_comp_subset_preimage (fun z ↦ (D.weights (τ.1 z)).weights v) hφ).trans ?_
      exact preimage_mono (hUsupp v)
    · have hz' : φ z ∈ ⋂ v ∈ V₀, U v := by
        simp only [mem_iInter] at hz ⊢
        exact fun v hv ↦ hz v hv
      exact hUinter V₀ hz'

/-- Restriction of `Map⁰_{Top_{/X}}(-, |F|_X)` along any morphism `j : p₁ ⟶ p₂` in `Over X`. -/
@[expose] def locallyFiniteMapRestrict {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData B V) {p₁ p₂ : Over X} (j : p₁ ⟶ p₂) :
    (locallyFiniteMapSubcomplex D p₂ : SSet.{u}) ⟶ (locallyFiniteMapSubcomplex D p₁ : SSet.{u}) :=
  Subcomplex.lift ((locallyFiniteMapSubcomplex D p₂).ι ≫ sliceMappingPrecomp _ j) (by
    intro n x hx
    rcases hx with ⟨τ, rfl⟩
    obtain ⟨U, hUopen, hUlf, hUsupp, hUinter⟩ := τ.2
    let φ : p₁.left × StdSimplex ℝ (Fin (n.unop.len + 1)) →
        p₂.left × StdSimplex ℝ (Fin (n.unop.len + 1)) :=
      fun z ↦ (j.left z.1, z.2)
    have hφ : Continuous φ := (j.left.hom.continuous.comp continuous_fst).prodMk continuous_snd
    refine ⟨fun v ↦ φ ⁻¹' U v, fun v ↦ (hUopen v).preimage hφ,
      hUlf.preimage_continuous hφ, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
    · refine (tsupport_comp_subset_preimage (fun z ↦ (D.weights (τ.1.1 z)).weights v) hφ).trans ?_
      exact preimage_mono (hUsupp v)
    · have hz' : φ z ∈ ⋂ v ∈ V₀, U v := by
        simp only [mem_iInter] at hz ⊢
        exact fun v hv ↦ hz v hv
      have hmem := hUinter V₀ hz'
      change p₁.hom z.1 ∈ (D.supportOpen V₀).1
      rw [← ConcreteCategory.congr_hom (Over.w j) z.1]
      exact hmem)

/-- Construct a vertex of `Map⁰_{Top_{/X}}(p, |F|_X)` from a locally finite family of nonnegative
continuous functions summing to `1` and satisfying condition `(*)`. -/
def locallyFiniteMapVertexOfCoords {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData B V) (p : Over X)
    (φ : V → C(p.left, ℝ))
    (hnonneg : ∀ v z, 0 ≤ φ v z)
    (U : V → Set p.left)
    (hUopen : ∀ v, IsOpen (U v))
    (hUlf : LocallyFinite U)
    (hUsupp : ∀ v, tsupport (φ v) ⊆ U v)
    (hUinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, U v) ⊆ p.hom ⁻¹' ((D.supportOpen V₀).1 : Set X))
    (hsum : ∀ z, ∑ᶠ v, φ v z = 1) :
    (locallyFiniteMapSubcomplex D p : SSet.{u}) _⦋0⦌ := by
  have hpointFin (z : p.left) : (Function.support fun v ↦ φ v z).Finite := by
    refine (hUlf.point_finite z).subset fun v hv ↦ ?_
    exact hUsupp v (subset_tsupport (φ v) hv)
  let w (z : p.left) : StdSimplex ℝ V :=
    { weights := Finsupp.ofSupportFinite (fun v ↦ φ v z) (hpointFin z)
      nonneg := fun v ↦ hnonneg v z
      total := by
        change ∑ v ∈ (Finsupp.ofSupportFinite (fun v ↦ φ v z) (hpointFin z)).support,
          (Finsupp.ofSupportFinite (fun v ↦ φ v z) (hpointFin z)) v = 1
        simp only [Finsupp.ofSupportFinite_coe]
        rw [← finsum_eq_sum_of_support_subset (fun v ↦ φ v z) (fun v hv ↦ by
          change v ∈ (Finsupp.ofSupportFinite (fun v ↦ φ v z) (hpointFin z)).support
          exact Finsupp.mem_support_iff.mpr hv)]
        exact hsum z }
  have hw_mem (z : p.left) : p.hom z ∈ (D.supportOpen (w z).weights.support).1 := by
    apply hUinter (w z).weights.support
    simp only [mem_iInter]
    intro v hv
    have hne : φ v z ≠ 0 := Finsupp.mem_support_iff.mp hv
    exact hUsupp v (subset_tsupport (φ v) hne)
  let sFun : p.left → D.Space := fun z ↦ D.barycentricEquiv.symm ⟨(p.hom z, w z), hw_mem z⟩
  have hsBase (z : p.left) : RelativeRealization.base D.presheaf (sFun z) = p.hom z :=
    D.base_barycentricEquiv_symm _
  have hsWeight (z : p.left) (v : V) : (D.weights (sFun z)).weights v = φ v z :=
    congrArg (fun q : StdSimplex ℝ V ↦ q.weights v) (D.weights_barycentricEquiv_symm _)
  have hsCont : Continuous sFun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨N, hN, hNfin⟩ := hUlf z₀
    let S : Finset V := hNfin.toFinset
    -- Shrink `N` to intersect `U v` for `v ∈ S` that contain `z₀` (or just restrict to those `v`
    -- with `z₀ ∈ tsupport (φ v)`!).
    let S₀ : Finset V := S.filter (fun v ↦ z₀ ∈ tsupport (φ v))
    have hS₀_open : IsOpen (⋂ v ∈ S₀, U v) := isOpen_biInter_finset fun v _ ↦ hUopen v
    have hz₀_S₀ : z₀ ∈ ⋂ v ∈ S₀, U v := by
      simp only [mem_iInter]
      intro v hv
      exact hUsupp v (Finset.mem_filter.mp hv).2
    let S₁ : Finset V := S.filter (fun v ↦ z₀ ∉ tsupport (φ v))
    have hS₁_open : IsOpen (⋂ v ∈ S₁, (tsupport (φ v))ᶜ) :=
      isOpen_biInter_finset fun v _ ↦ (isClosed_tsupport (φ v)).isOpen_compl
    have hz₀_S₁ : z₀ ∈ ⋂ v ∈ S₁, (tsupport (φ v))ᶜ := by
      simp only [mem_iInter]
      intro v hv
      exact (Finset.mem_filter.mp hv).2
    apply D.continuousAt_of_finite_support (S := S₀)
    · exact p.hom.hom.continuous.congr (fun z ↦ (hsBase z).symm)
    · intro v
      exact (φ v).continuous.congr (fun z ↦ (hsWeight z v).symm)
    · filter_upwards [hN, hS₀_open.mem_nhds hz₀_S₀, hS₁_open.mem_nhds hz₀_S₁] with z hzN hzS₀ hzS₁
      refine ⟨?_, fun v hv ↦ ?_⟩
      · rw [hsBase]
        exact hUinter S₀ hzS₀
      · rw [hsWeight]
        by_contra hne
        have hvU : z ∈ U v := hUsupp v (subset_tsupport (φ v) hne)
        have hvS : v ∈ S := hNfin.mem_toFinset.mpr ⟨z, hvU, hzN⟩
        have hvnot : z₀ ∉ tsupport (φ v) := fun h ↦ hv (Finset.mem_filter.mpr ⟨hvS, h⟩)
        have hvS₁ : v ∈ S₁ := Finset.mem_filter.mpr ⟨hvS, hvnot⟩
        exact (mem_iInter₂.mp hzS₁ v hvS₁) (subset_tsupport (φ v) hne)
  let τ : (sliceMappingSpace p D.obj) _⦋0⦌ :=
    (mapOverVertexEquiv p D.obj).symm ⟨⟨sFun, hsCont⟩, hsBase⟩
  refine ⟨τ, ?_⟩
  refine ⟨fun v ↦ Prod.fst ⁻¹' U v, fun v ↦ (hUopen v).preimage continuous_fst,
    hUlf.preimage_continuous continuous_fst, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
  · have heq : (fun z : p.left × StdSimplex ℝ (Fin 1) ↦ (D.weights (τ.1 z)).weights v) =
        (fun x ↦ φ v x) ∘ Prod.fst := by
      ext z
      exact hsWeight z.1 v
    rw [heq]
    exact (tsupport_comp_subset_preimage (φ v) continuous_fst).trans (preimage_mono (hUsupp v))
  · apply hUinter V₀
    simp only [mem_iInter] at hz ⊢
    exact fun v hv ↦ hz v hv

theorem locallyFiniteMapVertexOfCoords_weight {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData B V) (p : Over X)
    (φ : V → C(p.left, ℝ)) (hnonneg : ∀ v z, 0 ≤ φ v z)
    (U : V → Set p.left) (hUopen : ∀ v, IsOpen (U v)) (hUlf : LocallyFinite U)
    (hUsupp : ∀ v, tsupport (φ v) ⊆ U v)
    (hUinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, U v) ⊆ p.hom ⁻¹' ((D.supportOpen V₀).1 : Set X))
    (hsum : ∀ z, ∑ᶠ v, φ v z = 1)
    (z : p.left) (t : StdSimplex ℝ (Fin 1)) (v : V) :
    (D.weights ((locallyFiniteMapVertexOfCoords D p φ hnonneg U hUopen hUlf hUsupp hUinter hsum).1.1
      (z, t))).weights v = φ v z := by
  exact congrArg (fun q : StdSimplex ℝ V ↦ q.weights v) (D.weights_barycentricEquiv_symm _)

end MapOver

/-! ### Section 4: Assertion (a) of HTT Corollary 7.1.5.5 -/

section AssertionA

variable {X : TopCat.{u}}

/-- A subset `Y ⊆ X` regarded as an object of `Over X` via its subspace inclusion. -/
@[expose, implicit_reducible]
def subspaceOver (Y : Set X) : Over X :=
  Over.mk (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))

/-- Inclusion morphism `subspaceOver Y ⟶ Over.mk (Opens.inclusion' U)` whenever `Y ⊆ U`. -/
@[expose]
def subspaceOverToOpen {Y : Set X} {U : Opens X} (hYU : Y ⊆ (U : Set X)) :
    subspaceOver Y ⟶ Over.mk (Opens.inclusion' U) :=
  Over.homMk (TopCat.ofHom ⟨fun y ↦ ⟨y.1, hYU y.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl

private theorem continuous_finsum_of_locallyFinite {T : Type*} [TopologicalSpace T]
    {V : Type*} (f : V → C(T, ℝ)) (hlf : LocallyFinite fun v ↦ Function.support (f v)) :
    Continuous (fun x ↦ ∑ᶠ v, f v x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨N, hN, hNfin⟩ := hlf x₀
  let S : Finset V := hNfin.toFinset
  have hEq : (fun x ↦ ∑ᶠ v, f v x) =ᶠ[𝓝 x₀] (fun x ↦ ∑ v ∈ S, f v x) := by
    filter_upwards [hN] with x hx
    exact finsum_eq_sum_of_support_subset _ fun v hv ↦
      hNfin.mem_toFinset.mpr ⟨x, hv, hx⟩
  have hContSum : Continuous (fun x ↦ ∑ v ∈ S, f v x) := by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (f a).continuous.add ih
  exact hContSum.continuousAt.congr hEq.symm

private theorem stdSimplex_weight_le_one {V : Type*} (w : StdSimplex ℝ V) (v : V) :
    w.weights v ≤ 1 := by
  by_cases hv : v ∈ w.weights.support
  · calc w.weights v ≤ ∑ u ∈ w.weights.support, w.weights u :=
          Finset.single_le_sum (fun u _ ↦ w.nonneg u) hv
      _ = 1 := w.total
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact zero_le_one

private theorem stdSimplex_finsum_weights {V : Type*} (w : StdSimplex ℝ V) :
    ∑ᶠ v, w.weights v = 1 := by
  rw [finsum_eq_sum_of_support_subset _ (s := w.weights.support)
    (fun v hv ↦ Finsupp.mem_support_iff.mpr hv)]
  exact w.total

/-- **Assertion (a) of HTT Corollary 7.1.5.5** (April 9, 2017, p. 708). Let `X` be a paracompact
Hausdorff space, `Y ⊆ X` a closed subset, and `D : OrderedSupportData (paracompactOpens X) V`.
Then every vertex `η₀` of `Map⁰_{Top_{/X}}(Y, |F|_X)` lifts strictly along `Y ↪ U` to a vertex
`η` of `Map⁰_{Top_{/X}}(U, |F|_X)` for some open `F_σ`-neighborhood `U ∈ paracompactOpens X`
of `Y` (which is itself paracompact Hausdorff). -/
theorem exists_paracompactOpenBasis_lift_locallyFiniteMapVertex
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens X) V)
    (η₀ : (locallyFiniteMapSubcomplex D (subspaceOver Y) : SSet.{u}) _⦋0⦌) :
    ∃ (U : paracompactOpens X) (hYU : Y ⊆ (U.1 : Set X))
      (η : (locallyFiniteMapSubcomplex D (Over.mk (Opens.inclusion' U.1)) : SSet.{u}) _⦋0⦌),
      (locallyFiniteMapRestrict D (subspaceOverToOpen hYU)).app (op ⦋0⦌) η = η₀ := by
  -- Step 1: Extract the coordinate functions `φ_v : Y → [0, 1]` and locally finite open sets
  -- `U_v ⊆ Y` from condition `(*)` on `η₀`.
  let φ : V → C(Y, ℝ) := fun v ↦
    ⟨fun y ↦ (D.weights (η₀.1.1 (y, default))).weights v,
      (D.continuous_weight v).comp (η₀.1.1.continuous.comp
        (continuous_id.prodMk continuous_const))⟩
  have hφ_nonneg (v : V) (y : Y) : 0 ≤ φ v y := (D.weights _).nonneg v
  have hφ_le_one (v : V) (y : Y) : φ v y ≤ 1 := stdSimplex_weight_le_one _ v
  have hφ_sum (y : Y) : ∑ᶠ v, φ v y = 1 := stdSimplex_finsum_weights _
  obtain ⟨Uprod, hUprod_open, hUprod_lf, hUprod_supp, hUprod_inter⟩ := η₀.2
  let slice : Y → Y × StdSimplex ℝ (Fin 1) := fun y ↦ (y, default)
  have hslice : Continuous slice := continuous_id.prodMk continuous_const
  let U : V → Set Y := fun v ↦ slice ⁻¹' Uprod v
  have hUopen (v : V) : IsOpen (U v) := (hUprod_open v).preimage hslice
  have hUlf : LocallyFinite U := hUprod_lf.preimage_continuous hslice
  have hUsupp (v : V) : tsupport (φ v) ⊆ U v :=
    (tsupport_comp_subset_preimage _ hslice).trans (preimage_mono (hUprod_supp v))
  have hUinter (V₀ : Finset V) :
      (⋂ v ∈ V₀, U v) ⊆ Subtype.val ⁻¹' ((D.supportOpen V₀).1 : Set X) := by
    intro y hy
    have hy' : slice y ∈ ⋂ v ∈ V₀, Uprod v := by
      simp only [mem_iInter] at hy ⊢
      exact fun v hv ↦ hy v hv
    exact hUprod_inter V₀ hy'
  -- Step 2: Lift each `U_v` to an open set `Utilde_v ⊆ X` and choose local finiteness
  -- neighborhoods `W_y ⊆ X` for each `y ∈ Y`.
  choose Utilde hUtilde_open hUtilde_pre using fun v ↦ isOpen_induced_iff.mp (hUopen v)
  have hWy_exists (y : Y) :
      ∃ W_y : Set X, IsOpen W_y ∧ y.1 ∈ W_y ∧
        (Set.ofPred fun v : V ↦ (U v ∩ Subtype.val ⁻¹' W_y).Nonempty).Finite := by
    obtain ⟨N, hN, hNfin⟩ := hUlf y
    obtain ⟨O, hOsub, hOopen, hyO⟩ := mem_nhds_iff.mp hN
    obtain ⟨W_y, hWy_open, hWy_pre⟩ := isOpen_induced_iff.mp hOopen
    refine ⟨W_y, hWy_open, ?_, hNfin.subset fun v ⟨z, hzU, hzW⟩ ↦
      ⟨z, hzU, hOsub (hWy_pre ▸ hzW)⟩⟩
    exact show y ∈ Subtype.val ⁻¹' W_y from hWy_pre.symm ▸ hyO
  choose Wy hWy_open hWy_mem hWy_fin using hWy_exists
  -- Step 3: Shrink `⋃ y, W_y` to an open `F_σ` (hence paracompact normal Hausdorff) neighborhood
  -- `W` of `Y` in `X`.
  let W₀ : Set X := ⋃ y : Y, Wy y
  have hW₀_open : IsOpen W₀ := isOpen_iUnion hWy_open
  have hYW₀ : Y ⊆ W₀ := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hWy_mem ⟨x, hx⟩⟩
  obtain ⟨W, hW_basis, hYW, hWW₀⟩ :=
    exists_mem_paracompactOpenBasis_subset_of_isClosed hY hW₀_open hYW₀
  have : ParacompactSpace W := paracompactSpace_of_mem_paracompactOpenBasis hW_basis
  -- Step 4: Locally finite open refinement `W'_y` of `W_y ∩ W` on `W`, and locally finite
  -- open sets `U'_v ⊆ W` with `U'_v ∩ Y ⊆ U_v` and `tsupport φ_v ⊆ U'_v`.
  let WyW : Y → Set W := fun y ↦ Subtype.val ⁻¹' Wy y
  have hWyW_open (y : Y) : IsOpen (WyW y) := (hWy_open y).preimage continuous_subtype_val
  have hWyW_cover : ⋃ y : Y, WyW y = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, WyW]
    exact mem_iUnion.mp (hWW₀ x.2)
  obtain ⟨W', hW'_open, hW'_cover, hW'_lf, hW'_sub⟩ :=
    precise_refinement WyW hWyW_open hWyW_cover
  let U' : V → Set W := fun v ↦
    (Subtype.val ⁻¹' Utilde v) ∩
      ⋃ (y : Y) (_ : (U v ∩ Subtype.val ⁻¹' Wy y).Nonempty), W' y
  have hU'_open (v : V) : IsOpen (U' v) :=
    ((hUtilde_open v).preimage continuous_subtype_val).inter
      (isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ hW'_open y)
  have hU'_lf : LocallyFinite U' := by
    intro x
    obtain ⟨N, hN, hNfin⟩ := hW'_lf x
    refine ⟨N, hN, (hNfin.biUnion fun y _ ↦ hWy_fin y).subset ?_⟩
    rintro v ⟨z, ⟨_, hzU⟩, hzN⟩
    obtain ⟨y, hyV, hzW'⟩ := mem_iUnion₂.mp hzU
    exact mem_iUnion₂.mpr ⟨y, ⟨z, hzW', hzN⟩, hyV⟩
  let inclYW : Y → W := fun y ↦ ⟨y.1, hYW y.2⟩
  have hinclYW_cont : Continuous inclYW := continuous_subtype_val.subtype_mk _
  have hU'_inter_Y (v : V) (y : Y) (hy : inclYW y ∈ U' v) : y ∈ U v := by
    rw [← hUtilde_pre v]
    exact hy.1
  have hU'_supp (v : V) (y : Y) (hy : y ∈ tsupport (φ v)) : inclYW y ∈ U' v := by
    have hyU : y ∈ U v := hUsupp v hy
    refine ⟨?_, ?_⟩
    · exact show y ∈ Subtype.val ⁻¹' Utilde v from (hUtilde_pre v).symm ▸ hyU
    · have hcov : inclYW y ∈ ⋃ y₀ : Y, W' y₀ := hW'_cover.symm ▸ mem_univ _
      obtain ⟨y₀, hy₀⟩ := mem_iUnion.mp hcov
      refine mem_iUnion₂.mpr ⟨y₀, ⟨y, hyU, ?_⟩, hy₀⟩
      exact hW'_sub y₀ hy₀
  -- Step 5: Construct continuous extensions `φ'_v : W → [0, 1]` and shrunken open sets `U''_v`
  -- with `tsupport φ'_v ⊆ U''_v ⊆ closure U''_v ⊆ U'_v`.
  let YW : Set W := Subtype.val ⁻¹' Y
  have hYW_closed : IsClosed YW := hY.preimage continuous_subtype_val
  have hClosedEmbYW : IsClosedEmbedding inclYW :=
    { eq_induced := by
        change induced Subtype.val _ = induced inclYW (induced Subtype.val _)
        rw [induced_compose]
        rfl
      injective := fun _ _ h ↦ Subtype.ext (congrArg (fun z : W ↦ z.1) h)
      isClosed_range := by
        have hrange : range inclYW = YW := by
          ext x
          exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
        rw [hrange]
        exact hYW_closed }
  have hExt (v : V) :
      ∃ (φ'v : C(W, ℝ)) (U''v : Set W),
        IsOpen U''v ∧
        (∀ x, 0 ≤ φ'v x) ∧
        (∀ y : Y, φ'v (inclYW y) = φ v y) ∧
        tsupport φ'v ⊆ U''v ∧
        closure U''v ⊆ U' v := by
    let Sv : Set W := inclYW '' tsupport (φ v)
    have hSv_closed : IsClosed Sv := hClosedEmbYW.isClosedMap _ (isClosed_tsupport (φ v))
    have hSv_sub : Sv ⊆ U' v := by
      rintro _ ⟨y, hy, rfl⟩
      exact hU'_supp v y hy
    obtain ⟨χ, hχ_zero, hχ_one, hχ_range⟩ :=
      exists_continuous_zero_one_of_isClosed (hU'_open v).isClosed_compl hSv_closed
        (disjoint_compl_left_iff_subset.mpr hSv_sub)
    let U''v : Set W := Set.ofPred fun x : W ↦ (1 : ℝ) / 3 < χ x
    have hU''v_open : IsOpen U''v := isOpen_lt continuous_const χ.continuous
    have hU''v_closure : closure U''v ⊆ U' v := by
      have hle : closure U''v ⊆ Set.ofPred fun x : W ↦ (1 : ℝ) / 3 ≤ χ x :=
        closure_minimal (fun x hx ↦ show (1 : ℝ) / 3 ≤ χ x from le_of_lt hx)
          (isClosed_le continuous_const χ.continuous)
      refine hle.trans fun x hx ↦ ?_
      by_contra hxU'
      have h0 : χ x = 0 := hχ_zero hxU'
      change (1 : ℝ) / 3 ≤ χ x at hx
      linarith
    let ψ : C(W, ℝ) :=
      ⟨fun x ↦ max 0 (2 * χ x - 1), continuous_const.max ((continuous_const.mul χ.continuous).sub
        continuous_const)⟩
    have hψ_nonneg (x : W) : 0 ≤ ψ x := le_max_left _ _
    have hψ_one {x : W} (hx : x ∈ Sv) : ψ x = 1 := by
      change max 0 (2 * χ x - 1) = 1
      rw [hχ_one hx]
      norm_num
    have hψ_supp : Function.support ψ ⊆ Set.ofPred fun x : W ↦ (1 : ℝ) / 2 ≤ χ x := by
      intro x hx
      change (1 : ℝ) / 2 ≤ χ x
      by_contra hlt
      push Not at hlt
      apply hx
      change max 0 (2 * χ x - 1) = 0
      exact max_eq_left (by linarith)
    -- Extend `φ v` on `Y` to `W` via Tietze extension.
    let eYW : YW ≃ₜ Y :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨inclYW y, y.2⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun y ↦ Subtype.ext rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := hinclYW_cont.subtype_mk _ }
    let φYW : C(YW, ℝ) := (φ v).comp ⟨eYW, eYW.continuous⟩
    obtain ⟨φtilde, hφtilde_range, hφtilde_rest⟩ :=
      φYW.exists_restrict_eq_forall_mem_of_closed (t := Icc (0 : ℝ) 1)
        (fun x ↦ ⟨hφ_nonneg v (eYW x), hφ_le_one v (eYW x)⟩) ⟨0, left_mem_Icc.mpr zero_le_one⟩
        hYW_closed
    let φ'v : C(W, ℝ) := ψ * φtilde
    refine ⟨φ'v, U''v, hU''v_open, fun x ↦ mul_nonneg (hψ_nonneg x) (hφtilde_range x).1,
      fun y ↦ ?_, ?_, hU''v_closure⟩
    · have htilde_y : φtilde (inclYW y) = φ v y :=
        congrFun (congrArg DFunLike.coe hφtilde_rest) ⟨inclYW y, y.2⟩
      change ψ (inclYW y) * φtilde (inclYW y) = φ v y
      rw [htilde_y]
      by_cases hy0 : φ v y = 0
      · rw [hy0, mul_zero]
      · rw [hψ_one ⟨y, subset_tsupport (φ v) hy0, rfl⟩, one_mul]
    · have hsub : Function.support φ'v ⊆ Set.ofPred fun x : W ↦ (1 : ℝ) / 2 ≤ χ x := by
        intro x hx
        apply hψ_supp
        intro hψ0
        exact hx (by change ψ x * φtilde x = 0; rw [hψ0, zero_mul])
      refine (closure_minimal hsub (isClosed_le continuous_const χ.continuous)).trans ?_
      intro x hx
      change (1 : ℝ) / 3 < χ x
      change (1 : ℝ) / 2 ≤ χ x at hx
      linarith
  choose φ' U'' hU''_open hφ'_nonneg hφ'_restrict hφ'_supp hU''_closure using hExt
  -- Step 6: Remove the locally finite closed union `K = ⋃_{V₀} (K_{V₀} \ U(V₀))` disjoint from `Y`.
  let Kpiece : Finset V → Set W := fun V₀ ↦
    (⋂ v ∈ V₀, closure (U'' v)) \ (Subtype.val ⁻¹' ((D.supportOpen V₀).1 : Set X))
  have hKpiece_closed (V₀ : Finset V) : IsClosed (Kpiece V₀) :=
    (isClosed_biInter fun v _ ↦ isClosed_closure).sdiff
      ((D.supportOpen V₀).1.isOpen.preimage continuous_subtype_val)
  have hKpiece_empty : Kpiece ∅ = ∅ := by
    ext x
    simp only [Kpiece, Set.mem_sdiff, mem_preimage, SetLike.mem_coe, D.supportOpen_empty,
      Opens.mem_top, not_true_eq_false, and_false, mem_empty_iff_false]
  have hKpiece_lf : LocallyFinite Kpiece := by
    intro x
    obtain ⟨N, hN, hNfin⟩ := hU'_lf x
    let F : Finset V := hNfin.toFinset
    refine ⟨N, hN, F.powerset.finite_toSet.subset ?_⟩
    rintro V₀ ⟨z, hzK, hzN⟩
    change V₀ ∈ F.powerset
    rw [Finset.mem_powerset]
    intro v hv
    have hz_cl : z ∈ closure (U'' v) := mem_iInter₂.mp hzK.1 v hv
    exact hNfin.mem_toFinset.mpr ⟨z, hU''_closure v hz_cl, hzN⟩
  let K : Set W := ⋃ V₀ : Finset V, Kpiece V₀
  have hK_closed : IsClosed K := hKpiece_lf.isClosed_iUnion hKpiece_closed
  have hYW_disj_K : YW ⊆ Kᶜ := by
    intro x hxY hxK
    obtain ⟨V₀, hxK₀⟩ := mem_iUnion.mp hxK
    let y : Y := ⟨x.1, hxY⟩
    have hx_eq : inclYW y = x := Subtype.ext rfl
    have hy_inter : y ∈ ⋂ v ∈ V₀, U v := by
      simp only [mem_iInter]
      intro v hv
      have hcl : inclYW y ∈ closure (U'' v) := hx_eq.symm ▸ mem_iInter₂.mp hxK₀.1 v hv
      exact hU'_inter_Y v y (hU''_closure v hcl)
    exact hxK₀.2 (hUinter V₀ hy_inter)
  obtain ⟨W', hW'_basis, hYW', hW'K⟩ :=
    exists_mem_paracompactOpenBasis_subset_of_isClosed hYW_closed hK_closed.isOpen_compl hYW_disj_K
  -- Step 7: Sum `φ' = ∑_v φ'_v`, shrink to `O = W' ∩ {φ' > 0} ∈ paracompactOpenBasis X`, and
  -- normalize `φ''_v = φ'_v / φ'`.
  have hφ'_supp_lf : LocallyFinite (fun v ↦ Function.support (φ' v)) :=
    hU'_lf.subset fun v ↦ (subset_tsupport (φ' v)).trans ((hφ'_supp v).trans
      (subset_closure.trans (hU''_closure v)))
  let φSum : C(W, ℝ) :=
    ⟨fun x ↦ ∑ᶠ v, φ' v x, continuous_finsum_of_locallyFinite φ' hφ'_supp_lf⟩
  have hφSum_nonneg (x : W) : 0 ≤ φSum x :=
    finsum_nonneg fun v ↦ hφ'_nonneg v x
  have hφSum_on_Y (y : Y) : φSum (inclYW y) = 1 := by
    change ∑ᶠ v, φ' v (inclYW y) = 1
    have hfun : (fun v ↦ φ' v (inclYW y)) = (fun v ↦ φ v y) := funext fun v ↦ hφ'_restrict v y
    rw [hfun]
    exact hφ_sum y
  let clampedSum : C(W, Icc (0 : ℝ) 1) :=
    ⟨fun x ↦ ⟨min 1 (φSum x), le_min zero_le_one (hφSum_nonneg x), min_le_left _ _⟩,
      (continuous_const.min φSum.continuous).subtype_mk _⟩
  have hPos_basis : (Set.ofPred fun x : W ↦ 0 < φSum x) ∈ paracompactOpenBasis W := by
    rw [mem_paracompactOpenBasis_iff_exists_pos]
    refine ⟨clampedSum, ?_⟩
    ext x
    change 0 < φSum x ↔ 0 < min 1 (φSum x)
    simp only [lt_min_iff, zero_lt_one, true_and]
  let O_in_W : Set W := W' ∩ Set.ofPred fun x : W ↦ 0 < φSum x
  have hO_in_W_basis : O_in_W ∈ paracompactOpenBasis W :=
    inter_mem_paracompactOpenBasis hW'_basis hPos_basis
  let O : Set X := Subtype.val '' O_in_W
  have hO_basis : O ∈ paracompactOpenBasis X :=
    mem_paracompactOpenBasis_of_subtype hW_basis hO_in_W_basis
  have hYO : Y ⊆ O := by
    intro x hxY
    refine ⟨inclYW ⟨x, hxY⟩, ⟨hYW' hxY, ?_⟩, rfl⟩
    change 0 < φSum (inclYW ⟨x, hxY⟩)
    rw [hφSum_on_Y]
    exact zero_lt_one
  let Uopen : paracompactOpens X := ⟨⟨O, hO_basis.1⟩, hO_basis⟩
  have hUO_in_W (x : Uopen.1) : ∃ hxW : (x : X) ∈ W, (⟨x.1, hxW⟩ : W) ∈ O_in_W := by
    obtain ⟨w, hwO, hwx⟩ := x.2
    exact ⟨hwx ▸ w.2, by rwa [show (⟨x.1, hwx ▸ w.2⟩ : W) = w from Subtype.ext hwx.symm]⟩
  let inclOW : Uopen.1 → W := fun x ↦ ⟨x.1, (hUO_in_W x).1⟩
  have hinclOW_cont : Continuous inclOW := continuous_subtype_val.subtype_mk _
  have hφSum_pos (x : Uopen.1) : 0 < φSum (inclOW x) := (hUO_in_W x).2.2
  have hinclOW_W' (x : Uopen.1) : inclOW x ∈ W' := (hUO_in_W x).2.1
  let φ'' : V → C(Uopen.1, ℝ) := fun v ↦
    ⟨fun x ↦ φ' v (inclOW x) / φSum (inclOW x),
      ((φ' v).continuous.comp hinclOW_cont).div (φSum.continuous.comp hinclOW_cont)
        (fun x ↦ (hφSum_pos x).ne')⟩
  have hφ''_nonneg (v : V) (x : Uopen.1) : 0 ≤ φ'' v x :=
    div_nonneg (hφ'_nonneg v (inclOW x)) (hφSum_pos x).le
  let Ufinal : V → Set Uopen.1 := fun v ↦ inclOW ⁻¹' U'' v
  have hUfinal_open (v : V) : IsOpen (Ufinal v) := (hU''_open v).preimage hinclOW_cont
  have hUfinal_lf : LocallyFinite Ufinal :=
    (hU'_lf.subset fun v ↦ subset_closure.trans (hU''_closure v)).preimage_continuous hinclOW_cont
  have hUfinal_supp (v : V) : tsupport (φ'' v) ⊆ Ufinal v := by
    have hsub : Function.support (φ'' v) ⊆ inclOW ⁻¹' tsupport (φ' v) := by
      intro x hx
      apply subset_tsupport (φ' v)
      intro h0
      exact hx (by change φ' v (inclOW x) / φSum (inclOW x) = 0; rw [h0, zero_div])
    exact (closure_minimal hsub ((isClosed_tsupport (φ' v)).preimage hinclOW_cont)).trans
      (preimage_mono (hφ'_supp v))
  have hUfinal_inter (V₀ : Finset V) :
      (⋂ v ∈ V₀, Ufinal v) ⊆ (Opens.inclusion' Uopen.1).hom ⁻¹' ((D.supportOpen V₀).1 : Set X) := by
    intro x hx
    by_contra hnot
    have hKmem : inclOW x ∈ Kpiece V₀ := by
      refine ⟨?_, hnot⟩
      simp only [mem_iInter] at hx ⊢
      exact fun v hv ↦ subset_closure (hx v hv)
    exact hW'K (hinclOW_W' x) (mem_iUnion.mpr ⟨V₀, hKmem⟩)
  have hφ''_sum (x : Uopen.1) : ∑ᶠ v, φ'' v x = 1 := by
    change ∑ᶠ v, φ' v (inclOW x) / φSum (inclOW x) = 1
    have hfin : (Function.support fun v ↦ φ' v (inclOW x)).Finite :=
      hφ'_supp_lf.point_finite (inclOW x)
    have hdiv : (∑ᶠ v, φ' v (inclOW x) / φSum (inclOW x)) =
        (∑ᶠ v, φ' v (inclOW x)) / φSum (inclOW x) := by
      have hsupp_eq : (Function.support fun v ↦ φ' v (inclOW x) / φSum (inclOW x)) =
          Function.support (fun v ↦ φ' v (inclOW x)) := by
        ext v
        simp [Function.mem_support, (hφSum_pos x).ne']
      rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
        (fun v hv ↦ hfin.mem_toFinset.mpr (hsupp_eq ▸ hv)),
        finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
        (fun v hv ↦ hfin.mem_toFinset.mpr hv)]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hdiv]
    exact div_self (hφSum_pos x).ne'
  let η := locallyFiniteMapVertexOfCoords D (Over.mk (Opens.inclusion' Uopen.1))
    φ'' hφ''_nonneg Ufinal hUfinal_open hUfinal_lf hUfinal_supp hUfinal_inter hφ''_sum
  refine ⟨Uopen, hYO, η, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext ⟨y, t⟩
  apply D.ext
  · exact (η.1.2 (⟨y.1, hYO y.2⟩, t)).trans (η₀.1.2 (y, t)).symm
  · apply StdSimplex.weights_inj.mp
    ext v
    have h1 := locallyFiniteMapVertexOfCoords_weight D (Over.mk (Opens.inclusion' Uopen.1))
      φ'' hφ''_nonneg Ufinal hUfinal_open hUfinal_lf hUfinal_supp hUfinal_inter hφ''_sum
      ⟨y.1, hYO y.2⟩ t v
    change (D.weights (η.1.1 (⟨y.1, hYO y.2⟩, t))).weights v =
      (D.weights (η₀.1.1 (y, t))).weights v
    rw [h1]
    have ht : t = default := Subsingleton.elim t default
    rw [ht]
    change φ' v (inclOW ⟨y.1, hYO y.2⟩) / φSum (inclOW ⟨y.1, hYO y.2⟩) = φ v y
    have hinc : inclOW ⟨y.1, hYO y.2⟩ = inclYW y := Subtype.ext rfl
    rw [hinc, hφ'_restrict v y, hφSum_on_Y y, div_one]

end AssertionA

/-! ### Section 5: Path-component surjectivity of `Map⁰_{Top_{/X}}(Z, |F|_X) ⊆ Map_{Top_{/X}}(Z, |F|_X)` -/

section PathComponentSurjectivity

variable {X : TopCat.{u}} {B : Set (Opens X)} {V : Type u} [LinearOrder V]

/-- Restriction of a quotient map to the preimage of an open set is still a quotient map. -/
private theorem isQuotientMap_restrictPreimage_isOpen {A Z : Type*} [TopologicalSpace A]
    [TopologicalSpace Z] {f : A → Z} (hf : IsQuotientMap f) {E : Set Z} (hE : IsOpen E) :
    IsQuotientMap (fun a : f ⁻¹' E ↦ (⟨f a.1, a.2⟩ : E)) := by
  let g : f ⁻¹' E → E := fun a ↦ ⟨f a.1, a.2⟩
  refine (isQuotientMap_iff g).2 ⟨⟨TopologicalSpace.ext_iff.2 fun s ↦ ?_⟩, ?_⟩
  · have hopen_iff : IsOpen s ↔ IsOpen (Subtype.val '' s : Set Z) :=
      ⟨hE.isOpenMap_subtype_val s, fun h ↦ by
        convert h.preimage continuous_subtype_val
        ext ⟨z, hz⟩
        simp⟩
    have hpre_eq : f ⁻¹' (Subtype.val '' s) = Subtype.val '' (g ⁻¹' s) := by
      ext a
      constructor
      · rintro ⟨⟨z, hz⟩, hzs, hfz⟩
        have hfa : f a ∈ E := by rw [← hfz]; exact hz
        exact ⟨⟨a, hfa⟩, by
          change (⟨f a, hfa⟩ : E) ∈ s
          convert hzs using 1
          exact Subtype.ext hfz.symm, rfl⟩
      · rintro ⟨⟨a', ha'⟩, ha's, rfl⟩
        exact ⟨⟨f a', ha'⟩, ha's, rfl⟩
    have hpre_open_iff : IsOpen (g ⁻¹' s) ↔ IsOpen (Subtype.val '' (g ⁻¹' s) : Set A) :=
      ⟨(hE.preimage hf.continuous).isOpenMap_subtype_val _, fun h ↦ by
        convert h.preimage continuous_subtype_val
        ext ⟨a, ha⟩
        simp⟩
    change IsOpen s ↔ IsOpen (g ⁻¹' s)
    rw [hopen_iff, ← hf.isOpen_preimage, hpre_eq, ← hpre_open_iff]
  · intro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := hf.surjective z
    exact ⟨⟨a, hz⟩, rfl⟩

private theorem fin2_weights_add (t : StdSimplex ℝ (Fin 2)) :
    t.weights 0 + t.weights 1 = 1 := by
  have h := t.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
  exact h

private theorem fin1_default_weight_zero :
    (default : StdSimplex ℝ (Fin 1)).weights 0 = 1 := by
  have h := (default : StdSimplex ℝ (Fin 1)).total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at h
  exact h

private theorem weights_convexCombPair_apply {M : Type*} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (w₁ w₂ : StdSimplex ℝ M) (m : M) :
    (convexCombPair a b ha hb hab w₁ w₂).weights m = a * w₁.weights m + b * w₂.weights m := by
  rw [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private theorem delta1_fin2_weights (t : StdSimplex ℝ (Fin 1)) :
    (t.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).weights 0 = 1 ∧
      (t.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).weights 1 = 0 := by
  have ht : t = default := Subsingleton.elim t default
  subst ht
  have hinj : Function.Injective (SimplexCategory.δ (1 : Fin 2)).toOrderHom :=
    fun (a b : Fin 1) _ ↦ Subsingleton.elim a b
  have h0' := Finsupp.mapDomain_apply_of_injective hinj (default : StdSimplex ℝ (Fin 1)).weights 0
  have h0 : (StdSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (default : StdSimplex ℝ (Fin 1))).weights 0 = 1 :=
    h0'.trans fin1_default_weight_zero
  have hsum := fin2_weights_add (StdSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom default)
  exact ⟨h0, by linarith⟩

private theorem delta0_fin2_weights (t : StdSimplex ℝ (Fin 1)) :
    (t.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).weights 0 = 0 ∧
      (t.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).weights 1 = 1 := by
  have ht : t = default := Subsingleton.elim t default
  subst ht
  have hinj : Function.Injective (SimplexCategory.δ (0 : Fin 2)).toOrderHom :=
    fun (a b : Fin 1) _ ↦ Subsingleton.elim a b
  have h1' := Finsupp.mapDomain_apply_of_injective hinj (default : StdSimplex ℝ (Fin 1)).weights 0
  have h1 : (StdSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (default : StdSimplex ℝ (Fin 1))).weights 1 = 1 :=
    h1'.trans fin1_default_weight_zero
  have hsum := fin2_weights_add (StdSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom default)
  exact ⟨by linarith, h1⟩

/-- Straight-line convex combination on the open locus `E_T = {y ∈ |F|_X | ∀ v ∈ T, w_v(y) > 0}`
is jointly continuous into the quotient topology of `D.Space`. -/
private theorem continuous_openConvexComb (D : OrderedSupportData B V) (T : Finset V) :
    let E : Set D.Space := Set.ofPred fun y : D.Space ↦ ∀ v ∈ T, 0 < (D.weights y).weights v
    let hcomb : ∀ p : E × (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)),
        RelativeRealization.base D.presheaf p.1.1 ∈
          (D.supportOpen (convexCombPair (p.2.2.weights 0) (p.2.2.weights 1)
            (p.2.2.nonneg 0) (p.2.2.nonneg 1) (fin2_weights_add p.2.2)
            (D.weights p.1.1) (p.2.1.map Subtype.val)).weights.support).1 := by
      rintro ⟨⟨y, hy⟩, ⟨q, t⟩⟩
      have hsub : (convexCombPair (t.weights 0) (t.weights 1) (t.nonneg 0) (t.nonneg 1)
          (fin2_weights_add t)
          (D.weights y) (q.map Subtype.val)).weights.support ⊆ (D.weights y).weights.support := by
        intro v hv
        have hne : t.weights 0 * (D.weights y).weights v +
            t.weights 1 * (q.map Subtype.val).weights v ≠ 0 := by
          have hv' := Finsupp.mem_support_iff.mp hv
          rwa [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hv'
        by_cases hvT : v ∈ T
        · exact Finsupp.mem_support_iff.mpr (hy v hvT).ne'
        · have hq0 : (q.map Subtype.val).weights v = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨⟨_, hu⟩, huv⟩ ↦ hvT (huv ▸ hu))
          rw [hq0, mul_zero, add_zero] at hne
          exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
      exact D.supportOpen_antitone hsub (D.mem_supportOpen_weights y)
    Continuous (fun p : E × (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) ↦
      D.barycentricEquiv.symm ⟨(RelativeRealization.base D.presheaf p.1.1,
        convexCombPair (p.2.2.weights 0) (p.2.2.weights 1) (p.2.2.nonneg 0) (p.2.2.nonneg 1)
          (fin2_weights_add p.2.2)
          (D.weights p.1.1) (p.2.1.map Subtype.val)), hcomb p⟩) := by
  intro E hcomb
  have : T2Space (StdSimplex ℝ T) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ T).t2Space
  have : T2Space (StdSimplex ℝ (Fin 2)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).t2Space
  have : LocallyCompactSpace (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) :=
    WeaklyLocallyCompactSpace.locallyCompactSpace
  have hE_open : IsOpen E := by
    have hEq : E = ⋂ v ∈ T, Set.ofPred fun y : D.Space ↦ 0 < (D.weights y).weights v := by
      ext y; simp [E]
    rw [hEq]
    exact isOpen_biInter_finset fun v _ ↦ isOpen_lt continuous_const (D.continuous_weight v)
  let hq := isQuotientMap_restrictPreimage_isOpen
    (f := Quot.mk (RelativeRealization.Relation D.presheaf)) isQuotientMap_quot_mk hE_open
  apply hq.continuous_lift_prod_left
  let Ψ : (Quot.mk (RelativeRealization.Relation D.presheaf) ⁻¹' E) ×
      (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) → D.Space :=
    fun p ↦ D.barycentricEquiv.symm ⟨(RelativeRealization.base D.presheaf (Quot.mk _ p.1.1),
      convexCombPair (p.2.2.weights 0) (p.2.2.weights 1) (p.2.2.nonneg 0) (p.2.2.nonneg 1)
        (fin2_weights_add p.2.2)
        (D.weights (Quot.mk _ p.1.1)) (p.2.1.map Subtype.val)), hcomb (⟨Quot.mk _ p.1.1, p.1.2⟩, p.2)⟩
  change Continuous Ψ
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨⟨⟨W, n, a⟩, z₀⟩, hz₀E⟩, ⟨q₀, t₀⟩⟩
  let S : Finset V := OrderedSupportData.verticesOfSimplex a.1
  have hTS : T ⊆ S := by
    intro v hvT
    have hpos : 0 < (D.weights (RelativeRealization.ι D.presheaf W n a z₀)).weights v := hz₀E v hvT
    rw [D.weights_ι] at hpos
    have hne : (z₀.2.map (orderedSimplexEquiv n a.1)).weights v ≠ 0 := hpos.ne'
    have hr : v ∈ Set.range (orderedSimplexEquiv n a.1) := by
      by_contra h
      exact hne (Finsupp.mapDomain_of_notMem_range _ _ h)
    obtain ⟨i, rfl⟩ := hr
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hBaseCont : Continuous (RelativeRealization.base D.presheaf ∘ Ψ) := by
    refine ((RelativeRealization.base D.presheaf).continuous.comp
      (isQuotientMap_quot_mk.continuous.comp (continuous_subtype_val.comp continuous_fst))).congr ?_
    intro p
    change RelativeRealization.base D.presheaf (Quot.mk _ p.1.1) =
      RelativeRealization.base D.presheaf (Ψ p)
    dsimp only [Ψ]
    rw [D.base_barycentricEquiv_symm]
  have hWeightCont (v : V) : Continuous (fun p ↦ (D.weights (Ψ p)).weights v) := by
    have hq_cont : Continuous (fun p : (Quot.mk (RelativeRealization.Relation D.presheaf) ⁻¹' E) ×
        (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) ↦ (p.2.1.map Subtype.val).weights v) := by
      by_cases hvT : v ∈ T
      · refine ((StdSimplex.continuous_weights_apply ℝ (⟨v, hvT⟩ : T)).comp
          (continuous_fst.comp continuous_snd)).congr fun p ↦ ?_
        exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hvT⟩).symm
      · refine (continuous_const (y := (0 : ℝ))).congr fun p ↦ ?_
        exact (Finsupp.mapDomain_of_notMem_range (f := (Subtype.val : T → V)) p.2.1.weights v
          (fun ⟨⟨u, hu⟩, huv⟩ ↦ hvT (huv ▸ hu))).symm
    have hterm0 : Continuous (fun p : (Quot.mk (RelativeRealization.Relation D.presheaf) ⁻¹' E) ×
        (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) ↦
        p.2.2.weights 0 * (D.weights (Quot.mk _ p.1.1)).weights v) :=
      ((StdSimplex.continuous_weights_apply ℝ (0 : Fin 2)).comp
        (continuous_snd.comp continuous_snd)).mul
        ((D.continuous_weight v).comp (isQuotientMap_quot_mk.continuous.comp
          (continuous_subtype_val.comp continuous_fst)))
    have hterm1 : Continuous (fun p : (Quot.mk (RelativeRealization.Relation D.presheaf) ⁻¹' E) ×
        (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) ↦
        p.2.2.weights 1 * (p.2.1.map Subtype.val).weights v) :=
      ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp
        (continuous_snd.comp continuous_snd)).mul hq_cont
    refine (hterm0.add hterm1).congr fun p ↦ ?_
    have hw := congrArg (fun w : StdSimplex ℝ V ↦ w.weights v)
      (D.weights_barycentricEquiv_symm
        ⟨(RelativeRealization.base D.presheaf (Quot.mk _ p.1.1),
          convexCombPair (p.2.2.weights 0) (p.2.2.weights 1) (p.2.2.nonneg 0) (p.2.2.nonneg 1)
            (fin2_weights_add p.2.2)
            (D.weights (Quot.mk _ p.1.1)) (p.2.1.map Subtype.val)),
          hcomb (⟨Quot.mk _ p.1.1, p.1.2⟩, p.2)⟩)
    rw [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hw
    exact hw.symm
  -- The summand `⟨W, n, a⟩` is open in `Cells D.presheaf`, so its preimage is an open
  -- neighborhood in `Quot.mk ⁻¹' E`.
  let summand : Set (RelativeRealization.Cells D.presheaf) :=
    Set.range (Sigma.mk (⟨W, n, a⟩ : RelativeRealization.Index D.presheaf))
  have hsummand_open : IsOpen summand := isOpen_range_sigmaMk
  let N : Set ((Quot.mk (RelativeRealization.Relation D.presheaf) ⁻¹' E) ×
      (StdSimplex ℝ T × StdSimplex ℝ (Fin 2))) :=
    (Subtype.val ∘ Prod.fst) ⁻¹' summand
  have hN_open : IsOpen N :=
    hsummand_open.preimage (continuous_subtype_val.comp continuous_fst)
  have hN_mem : (⟨⟨⟨W, n, a⟩, z₀⟩, hz₀E⟩, (q₀, t₀)) ∈ N := ⟨z₀, rfl⟩
  apply D.continuousAt_of_finite_support (S := S) hBaseCont hWeightCont
  filter_upwards [hN_open.mem_nhds hN_mem] with p hp
  obtain ⟨z, hz⟩ := hp
  have hz' : (⟨⟨W, n, a⟩, z⟩ : RelativeRealization.Cells D.presheaf) = p.1.1 := hz
  refine ⟨?_, fun v hvS ↦ ?_⟩
  · rw [D.base_barycentricEquiv_symm]
    change RelativeRealization.base D.presheaf (Quot.mk _ p.1.1) ∈ (D.supportOpen S).1
    have hbase : RelativeRealization.base D.presheaf (Quot.mk _ p.1.1) = (z.1 : X) := by
      rw [← hz']
      exact RelativeRealization.base_mk D.presheaf _
    rw [hbase]
    exact a.2 z.1.2
  · have hw := congrArg (fun w : StdSimplex ℝ V ↦ w.weights v)
      (D.weights_barycentricEquiv_symm
        ⟨(RelativeRealization.base D.presheaf (Quot.mk _ p.1.1),
          convexCombPair (p.2.2.weights 0) (p.2.2.weights 1) (p.2.2.nonneg 0) (p.2.2.nonneg 1)
            (fin2_weights_add p.2.2)
            (D.weights (Quot.mk _ p.1.1)) (p.2.1.map Subtype.val)),
          hcomb (⟨Quot.mk _ p.1.1, p.1.2⟩, p.2)⟩)
    change (D.weights (Ψ p)).weights v = 0
    rw [hw, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hvRange : v ∉ Set.range (orderedSimplexEquiv n a.1) := by
      rintro ⟨i, rfl⟩
      exact hvS (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h1 : (D.weights (Quot.mk _ p.1.1)).weights v = 0 := by
      have hcell : (Quot.mk (RelativeRealization.Relation D.presheaf) p.1.1) =
          RelativeRealization.ι D.presheaf W n a z := by
        rw [← hz']; rfl
      rw [hcell, D.weights_ι]
      exact Finsupp.mapDomain_of_notMem_range _ _ hvRange
    have h2 : (p.2.1.map Subtype.val).weights v = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨⟨u, hu⟩, huv⟩ ↦ hvS (hTS (huv ▸ hu)))
    rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- **Path-component surjectivity of HTT Lemma 7.1.5.2.** Let `p : Over X` have paracompact
Hausdorff total space `p.left`. Then every vertex `η₀` of `Map_{Top_{/X}}(p, |F|_X)` is
connected by a `1`-simplex in `Map_{Top_{/X}}(p, |F|_X)` to a vertex `η'₀` of the locally finite
subcomplex `Map⁰_{Top_{/X}}(p, |F|_X)`. -/
theorem exists_edge_to_locallyFiniteMapSubcomplex
    (D : OrderedSupportData B V) (p : Over X) [T2Space p.left] [ParacompactSpace p.left]
    (η₀ : (sliceMappingSpace p D.obj) _⦋0⦌) :
    ∃ (η'₀ : (locallyFiniteMapSubcomplex D p : SSet.{u}) _⦋0⦌)
      (e : (sliceMappingSpace p D.obj) _⦋1⦌),
      (sliceMappingSpace p D.obj).δ 1 e = η₀ ∧
      (sliceMappingSpace p D.obj).δ 0 e = η'₀.1 := by
  let g : C(p.left, D.Space) := (mapOverVertexEquiv p D.obj η₀).1
  have hg_over (z : p.left) : RelativeRealization.base D.presheaf (g z) = p.hom z :=
    (mapOverVertexEquiv p D.obj η₀).2 z
  let W : V → Set p.left := fun v ↦ Set.ofPred fun z : p.left ↦ 0 < (D.weights (g z)).weights v
  have hW_open (v : V) : IsOpen (W v) :=
    isOpen_lt continuous_const ((D.continuous_weight v).comp g.continuous)
  have hW_cover : ⋃ v : V, W v = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨v, hv⟩ := (D.weights (g z)).support_weights_nonempty
    exact ⟨v, lt_of_le_of_ne ((D.weights (g z)).nonneg v) (Finsupp.mem_support_iff.mp hv).symm⟩
  obtain ⟨U', hU'_open, hU'_cover, hU'_lf, hU'_sub⟩ :=
    precise_refinement W hW_open hW_cover
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate (X := p.left) isClosed_univ
    U' hU'_open (by rw [hU'_cover])
  have hU'_inter (V₀ : Finset V) :
      (⋂ v ∈ V₀, U' v) ⊆ p.hom ⁻¹' ((D.supportOpen V₀).1 : Set X) := by
    intro z hz
    have hsub : V₀ ⊆ (D.weights (g z)).weights.support := by
      intro v hv
      have hzW : z ∈ W v := hU'_sub v (mem_iInter₂.mp hz v hv)
      exact Finsupp.mem_support_iff.mpr hzW.ne'
    change p.hom z ∈ (D.supportOpen V₀).1
    rw [← hg_over z]
    exact D.supportOpen_antitone hsub (D.mem_supportOpen_weights (g z))
  have hρ_sum (z : p.left) : ∑ᶠ v, ρ v z = 1 := by
    rw [finsum_eq_sum_of_support_subset _ (s := ρ.finsupport z)
      (fun v hv ↦ (ρ.mem_finsupport z).mpr hv)]
    exact ρ.sum_finsupport (mem_univ z)
  let η'₀ := locallyFiniteMapVertexOfCoords D p (fun v ↦ ρ v) (fun v z ↦ ρ.nonneg v z)
    U' hU'_open hU'_lf hρ_sub hU'_inter hρ_sum
  let g' : C(p.left, D.Space) := (mapOverVertexEquiv p D.obj η'₀.1).1
  have hg'_weight (z : p.left) (v : V) : (D.weights (g' z)).weights v = ρ v z :=
    locallyFiniteMapVertexOfCoords_weight D p (fun v ↦ ρ v) (fun v z ↦ ρ.nonneg v z)
      U' hU'_open hU'_lf hρ_sub hU'_inter hρ_sum z default v
  -- Define the straight-line homotopy `H : p.left × |Δ¹| → D.Space` from `g` to `g'`.
  let Hweights (z : p.left) (t : StdSimplex ℝ (Fin 2)) : StdSimplex ℝ V :=
    convexCombPair (t.weights 0) (t.weights 1) (t.nonneg 0) (t.nonneg 1)
      (fin2_weights_add t) (D.weights (g z)) (D.weights (g' z))
  have hH_mem (z : p.left) (t : StdSimplex ℝ (Fin 2)) :
      p.hom z ∈ (D.supportOpen (Hweights z t).weights.support).1 := by
    have hsub : (Hweights z t).weights.support ⊆ (D.weights (g z)).weights.support := by
      intro v hv
      have hne : t.weights 0 * (D.weights (g z)).weights v +
          t.weights 1 * (D.weights (g' z)).weights v ≠ 0 := by
        have hv' := Finsupp.mem_support_iff.mp hv
        rwa [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hv'
      by_cases h0 : (D.weights (g z)).weights v = 0
      · rw [h0, mul_zero, zero_add] at hne
        have hρpos : ρ v z ≠ 0 := by
          rw [← hg'_weight z v]
          exact right_ne_zero_of_mul hne
        have hzW : z ∈ W v := hU'_sub v (hρ_sub v (subset_tsupport (ρ v) hρpos))
        exact absurd h0 hzW.ne'
      · exact Finsupp.mem_support_iff.mpr h0
    rw [← hg_over z]
    exact D.supportOpen_antitone hsub (D.mem_supportOpen_weights (g z))
  let Hfun : p.left × StdSimplex ℝ (Fin 2) → D.Space :=
    fun pt ↦ D.barycentricEquiv.symm ⟨(p.hom pt.1, Hweights pt.1 pt.2), hH_mem pt.1 pt.2⟩
  have hH_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z₀, t₀⟩
    obtain ⟨N₀, hN₀, hN₀fin⟩ := hU'_lf z₀
    let Sall : Finset V := hN₀fin.toFinset
    let T : Finset V := Sall.filter (fun v ↦ z₀ ∈ tsupport (ρ v))
    let T' : Finset V := Sall.filter (fun v ↦ z₀ ∉ tsupport (ρ v))
    let N : Set p.left := (N₀ ∩ ⋂ v ∈ T, W v) ∩ ⋂ v ∈ T', (tsupport (ρ v))ᶜ
    have hN_nhds : N ∈ 𝓝 z₀ := by
      refine inter_mem (inter_mem hN₀ ?_) ?_
      · exact (isOpen_biInter_finset fun v _ ↦ hW_open v).mem_nhds (by
          simp only [mem_iInter]
          intro v hv
          exact hU'_sub v (hρ_sub v (Finset.mem_filter.mp hv).2))
      · exact (isOpen_biInter_finset fun v _ ↦ (isClosed_tsupport (ρ v)).isOpen_compl).mem_nhds
          (by
            simp only [mem_iInter]
            intro v hv
            exact (Finset.mem_filter.mp hv).2)
    let E : Set D.Space := Set.ofPred fun y : D.Space ↦ ∀ v ∈ T, 0 < (D.weights y).weights v
    have hN_g (z : N) : g z.1 ∈ E := fun v hv ↦ mem_iInter₂.mp z.2.1.2 v hv
    have hN_zero (z : N) (v : V) (hv : v ∉ T) : ρ v z.1 = 0 := by
      by_contra hne
      have hvU' : z.1 ∈ U' v := hρ_sub v (subset_tsupport (ρ v) hne)
      have hvSall : v ∈ Sall := hN₀fin.mem_toFinset.mpr ⟨z.1, hvU', z.2.1.1⟩
      have hvnot : z₀ ∉ tsupport (ρ v) := fun h ↦ hv (Finset.mem_filter.mpr ⟨hvSall, h⟩)
      have hvT' : v ∈ T' := Finset.mem_filter.mpr ⟨hvSall, hvnot⟩
      exact (mem_iInter₂.mp z.2.2 v hvT') (subset_tsupport (ρ v) hne)
    have hqT_exists (z : N) : ∃ q : StdSimplex ℝ T, q.map Subtype.val = D.weights (g' z.1) :=
      (StdSimplex.mem_range_map_iff (Subtype.val : T → V) (D.weights (g' z.1))).2 (by
        intro v hv
        rw [hg'_weight z.1 v]
        exact hN_zero z v (fun hvT ↦ hv ⟨⟨v, hvT⟩, rfl⟩))
    let qT : N → StdSimplex ℝ T := fun z ↦ (hqT_exists z).choose
    have hqT_cont : Continuous qT := by
      apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ T).continuous_iff.mpr
      apply continuous_pi
      intro v
      refine ((ρ v.1).continuous.comp continuous_subtype_val).congr fun z ↦ ?_
      have hspec := (hqT_exists z).choose_spec
      have hw := congrArg (fun w : StdSimplex ℝ V ↦ w.weights v.1) hspec
      change (Finsupp.mapDomain Subtype.val (qT z).weights) v.1 = _ at hw
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at hw
      rw [hg'_weight z.1 v.1] at hw
      exact hw.symm
    let φ : N × StdSimplex ℝ (Fin 2) → E × (StdSimplex ℝ T × StdSimplex ℝ (Fin 2)) :=
      fun p ↦ (⟨g p.1.1, hN_g p.1⟩, (qT p.1, p.2))
    have hφ_cont : Continuous φ :=
      ((g.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        ((hqT_cont.comp continuous_fst).prodMk continuous_snd)
    have hdom_cont : Continuous ((N ×ˢ (univ : Set (StdSimplex ℝ (Fin 2)))).domRestrict Hfun) := by
      let eProd : ↥(N ×ˢ (univ : Set (StdSimplex ℝ (Fin 2)))) ≃ₜ N × StdSimplex ℝ (Fin 2) :=
        { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2)
          invFun := fun x ↦ ⟨(x.1.1, x.2), x.1.2, trivial⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun :=
            ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
              (continuous_snd.comp continuous_subtype_val)
          continuous_invFun :=
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
      refine ((continuous_openConvexComb D T).comp (hφ_cont.comp eProd.continuous)).congr fun x ↦ ?_
      apply D.ext
      · change RelativeRealization.base D.presheaf (D.barycentricEquiv.symm _) =
          RelativeRealization.base D.presheaf (D.barycentricEquiv.symm _)
        rw [D.base_barycentricEquiv_symm, D.base_barycentricEquiv_symm]
        exact hg_over x.1.1
      · change D.weights (D.barycentricEquiv.symm _) = D.weights (D.barycentricEquiv.symm _)
        rw [D.weights_barycentricEquiv_symm, D.weights_barycentricEquiv_symm]
        change convexCombPair _ _ _ _ _ (D.weights (g x.1.1))
          ((qT ⟨x.1.1, x.2.1⟩).map Subtype.val) = Hweights x.1.1 x.1.2
        rw [(hqT_exists ⟨x.1.1, x.2.1⟩).choose_spec]
        rfl
    have hNprod : N ×ˢ (univ : Set (StdSimplex ℝ (Fin 2))) ∈ 𝓝 (z₀, t₀) :=
      prod_mem_nhds hN_nhds univ_mem
    exact ((continuousOn_iff_continuous_domRestrict.mpr hdom_cont) (z₀, t₀)
      (mem_of_mem_nhds hNprod)).continuousAt hNprod
  let e : (sliceMappingSpace p D.obj) _⦋1⦌ :=
    ⟨⟨Hfun, hH_cont⟩, fun pt ↦ D.base_barycentricEquiv_symm _⟩
  refine ⟨η'₀, e, ?_, ?_⟩
  · apply Subtype.ext
    ext ⟨z, t⟩
    apply D.ext
    · exact (D.base_barycentricEquiv_symm _).trans (η₀.2 (z, t)).symm
    · change D.weights (Hfun (z, t.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom)) = _
      rw [D.weights_barycentricEquiv_symm]
      apply StdSimplex.weights_inj.mp
      ext v
      obtain ⟨h0, h1⟩ := delta1_fin2_weights t
      have hcomb_w : (Hweights z (t.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom)).weights v =
          (t.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).weights 0 * (D.weights (g z)).weights v +
          (t.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom).weights 1 * (D.weights (g' z)).weights v :=
        weights_convexCombPair_apply _ _ _ _ _ (D.weights (g z)) (D.weights (g' z)) v
      rw [hcomb_w, h0, h1, one_mul, zero_mul, add_zero]
      have ht : t = default := Subsingleton.elim t default
      rw [ht]
      rfl
  · apply Subtype.ext
    ext ⟨z, t⟩
    apply D.ext
    · exact (D.base_barycentricEquiv_symm _).trans (η'₀.1.2 (z, t)).symm
    · change D.weights (Hfun (z, t.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom)) = _
      rw [D.weights_barycentricEquiv_symm]
      apply StdSimplex.weights_inj.mp
      ext v
      obtain ⟨h0, h1⟩ := delta0_fin2_weights t
      have hcomb_w : (Hweights z (t.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom)).weights v =
          (t.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).weights 0 * (D.weights (g z)).weights v +
          (t.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom).weights 1 * (D.weights (g' z)).weights v :=
        weights_convexCombPair_apply _ _ _ _ _ (D.weights (g z)) (D.weights (g' z)) v
      rw [hcomb_w, h0, h1, zero_mul, one_mul, zero_add]
      have ht : t = default := Subsingleton.elim t default
      rw [ht]
      rfl

end PathComponentSurjectivity

/-! ### Section 6: HTT Corollary 7.1.5.5 -/

section Corollary7155

variable {X : TopCat.{u}}

/-- **HTT Corollary 7.1.5.5 (model-level theorem on `Map_{Top_{/X}}(-, |F|_X)`).**
Let `X` be a paracompact Hausdorff space, `Y ⊆ X` a closed subset, and
`D : OrderedSupportData (paracompactOpens X) V`. For every vertex `η₀` of
`Map_{Top_{/X}}(Y, |F|_X)`, there exists an open `F_σ`-neighborhood `U ∈ paracompactOpens X` of
`Y` and a section `η ∈ Sing_X(|F|_X, U)_0` (in fact lying in `Map⁰_{Top_{/X}}(U, |F|_X)`) whose
restriction to `Y` lies in the same path component as `η₀` in the Kan complex
`Map_{Top_{/X}}(Y, |F|_X)`. -/
theorem exists_open_section_samePathComponent_mapOver
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens X) V)
    (η₀ : (sliceMappingSpace (subspaceOver Y) D.obj) _⦋0⦌) :
    ∃ (U : paracompactOpens X) (hYU : Y ⊆ (U.1 : Set X))
      (η : (relativeSingularSet D.obj U.1) _⦋0⦌),
      π₀.mk ((sliceMappingPrecomp _ (subspaceOverToOpen hYU)).app (op ⦋0⦌)
        ((mapOverSimplicialSetOpensIso U.1 D.obj).inv.app (op ⦋0⦌) η)) =
        π₀.mk η₀ := by
  have : T2Space (subspaceOver Y).left := inferInstanceAs (T2Space Y)
  have : ParacompactSpace (subspaceOver Y).left := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨η'₀, e, he1, he0⟩ := exists_edge_to_locallyFiniteMapSubcomplex D (subspaceOver Y) η₀
  obtain ⟨U, hYU, η, hη⟩ := exists_paracompactOpenBasis_lift_locallyFiniteMapVertex hY D η'₀
  refine ⟨U, hYU, (mapOverSimplicialSetOpensIso U.1 D.obj).hom.app (op ⦋0⦌) η.1, ?_⟩
  have hrest : (sliceMappingPrecomp _ (subspaceOverToOpen hYU)).app (op ⦋0⦌)
      ((mapOverSimplicialSetOpensIso U.1 D.obj).inv.app (op ⦋0⦌)
        ((mapOverSimplicialSetOpensIso U.1 D.obj).hom.app (op ⦋0⦌) η.1)) = η'₀.1 := by
    have hval := congrArg Subtype.val hη
    exact hval
  rw [hrest]
  exact (π₀.sound (Edge.mk e he1 he0)).symm

/-- The topological pullback `E ×_X Y` of an object `q : Over X` along the inclusion `Y ↪ X`,
regarded as an object of `Over (TopCat.of Y)`. -/
@[expose, implicit_reducible]
def closedPullbackOver (Y : Set X) (q : Over X) : Over (TopCat.of Y) :=
  Over.mk (TopCat.ofHom (⟨fun z ↦ ⟨q.hom z.1, z.2⟩,
    (q.hom.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
      C(↥(q.hom ⁻¹' Y), TopCat.of Y)))

theorem mapOverSubspace_mem {Y : Set X} {q : Over X} {n : SimplexCategory}
    (s : SliceMappingSimplex (subspaceOver Y) q n)
    (z : (⊤ : Opens (TopCat.of Y)) × StdSimplex ℝ (Fin (n.len + 1))) :
    q.hom (s.1 (z.1.1, z.2)) ∈ Y := by
  rw [s.2 (z.1.1, z.2)]
  exact z.1.1.2

/-- Canonical isomorphism `Map_{Top_{/X}}(Y, q) ≅ Sing_Y(q ×_X Y, ⊤)`. -/
@[expose] def mapOverSubspaceIsoPullback (Y : Set X) (q : Over X) :
    sliceMappingSpace (subspaceOver Y) q ≅
      relativeSingularSet (closedPullbackOver Y q) ⊤ where
  hom :=
    { app n := ↾fun s ↦
        ⟨⟨fun z ↦ ⟨s.1 (z.1.1, z.2), mapOverSubspace_mem s z⟩,
          (s.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            continuous_snd)).subtype_mk _⟩,
          fun z ↦ Subtype.ext (s.2 (z.1.1, z.2))⟩
      naturality _ _ _ := rfl }
  inv :=
    { app n := ↾fun s ↦
        ⟨⟨fun z ↦ (s.1 (⟨z.1, trivial⟩, z.2)).1,
          continuous_subtype_val.comp (s.1.continuous.comp
            ((continuous_fst.subtype_mk _).prodMk continuous_snd))⟩,
          fun z ↦ congrArg Subtype.val (s.2 (⟨z.1, trivial⟩, z.2))⟩
      naturality _ _ _ := rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext ⟨⟨y, hy⟩, t⟩; apply Subtype.ext; rfl

/-- The simplicial restriction map `Sing_X(q, U) ⟶ Sing_Y(q ×_X Y, ⊤)` whenever `Y ⊆ U`. -/
@[expose] def relativeSingularClosedRestrict {Y : Set X} {U : Opens X} (hYU : Y ⊆ (U : Set X))
    (q : Over X) :
    relativeSingularSet q U ⟶ relativeSingularSet (closedPullbackOver Y q) ⊤ :=
  (mapOverSimplicialSetOpensIso U q).inv ≫
    sliceMappingPrecomp _ (subspaceOverToOpen hYU) ≫
    (mapOverSubspaceIsoPullback Y q).hom

/-- `relativeSingularClosedRestrict` restricts a simplex of `Sing_X(q, U)` to `Y`. -/
theorem relativeSingularClosedRestrict_app_apply {Y : Set X} {U : Opens X}
    (hYU : Y ⊆ (U : Set X)) (q : Over X) (n : SimplexCategoryᵒᵖ)
    (s : (relativeSingularSet q U).obj n)
    (z : (⊤ : Opens (TopCat.of Y)) × StdSimplex ℝ (Fin (n.unop.len + 1))) :
    (((relativeSingularClosedRestrict hYU q).app n s).1 z).1 =
      s.1 (⟨z.1.1.1, hYU z.1.1.2⟩, z.2) :=
  rfl

/-- The sheaf of relative singular sections of `q ×_X Y` on a closed subset `Y` of a paracompact
Hausdorff space `X`. -/
def closedPullbackRelativeSingularSheaf
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y) (q : Over X) :
    (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  letI : ParacompactSpace (TopCat.of Y) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  relativeSingularSheaf (X := TopCat.of Y) (closedPullbackOver Y q)

theorem sheafSections_closedPullbackRelativeSingularSheaf_top
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y) (q : Over X) :
    sheafSections (closedPullbackRelativeSingularSheaf hY q) ⊤ =
      relativeSingularSet (closedPullbackOver Y q) ⊤ := by
  let : ParacompactSpace (TopCat.of Y) := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  have hTopY : (⊤ : Opens (ULift.{u + 1} (TopCat.of Y))) ∈
      liftedParacompactOpens (TopCat.of Y) := by
    change ((Homeomorph.ulift.opensCongr ⊤ : Opens (TopCat.of Y)) : Set Y) ∈
      paracompactOpenBasis (TopCat.of Y)
    rw [TopHomClass.map_top]
    exact univ_mem_paracompactOpenBasis
  have h := sheafSections_relativeSingularSheaf
    (X := TopCat.of Y) (closedPullbackOver Y q) hTopY
  rwa [TopHomClass.map_top] at h

private theorem pi0_mk_cast_restrict {A B A₀ B₀ C : SSet.{u}}
    (hA : A = A₀) (hA' : A = C) (hB : B = B₀)
    (f : A₀ ⟶ B₀) (g : C ⟶ B₀) (x : C _⦋0⦌) (y : B _⦋0⦌)
    (hfg : eqToHom (hA'.symm.trans hA) ≫ f = g)
    (hπ : π₀.mk (g.app (op ⦋0⦌) x) = π₀.mk ((eqToHom hB).app (op ⦋0⦌) y)) :
    π₀.mk ((eqToHom hA ≫ f ≫ eqToHom hB.symm).app (op ⦋0⦌) ((eqToHom hA'.symm).app (op ⦋0⦌) x)) =
      π₀.mk y := by
  subst hA hB
  cases hA'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, NatTrans.id_app,
    types_id_apply] at hfg hπ ⊢
  rw [hfg]
  exact hπ

/-- **HTT Corollary 7.1.5.5 for `relativeSingularSheaf |F|_X` in `Shv(X)`.**
Let `X` be a paracompact Hausdorff space, `Y ⊆ X` a closed subset, and
`D : OrderedSupportData (paracompactOpens X) V`. For every global section `η₀` of
`closedPullbackRelativeSingularSheaf hY D.obj` on `ULift Y`, there exists an open
`F_σ`-subset `U ∈ liftedParacompactOpens X` containing `ULift Y` and a section `η` of
`relativeSingularSheaf D.obj` over `U` whose image under the closed-subspace restriction map
lies in the same path component as `η₀`. -/
theorem exists_open_section_samePathComponent_relativeSingularSheaf
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens X) V)
    (η₀ : (sheafSections (closedPullbackRelativeSingularSheaf hY D.obj) ⊤) _⦋0⦌) :
    ∃ (U : Opens (ULift.{u + 1} X)) (hU : U ∈ liftedParacompactOpens X)
      (hYU : Y ⊆ (Homeomorph.ulift.opensCongr U : Set X))
      (η : (sheafSections (relativeSingularSheaf D.obj) U) _⦋0⦌),
      π₀.mk ((eqToHom (sheafSections_relativeSingularSheaf D.obj hU) ≫
          relativeSingularClosedRestrict hYU D.obj ≫
          eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top hY D.obj).symm).app
            (op ⦋0⦌) η) = π₀.mk η₀ := by
  have hEqY := sheafSections_closedPullbackRelativeSingularSheaf_top hY D.obj
  let η₀' : (sliceMappingSpace (subspaceOver Y) D.obj) _⦋0⦌ :=
    ((eqToHom hEqY ≫ (mapOverSubspaceIsoPullback Y D.obj).inv).app (op ⦋0⦌)) η₀
  obtain ⟨U₀, hYU₀, η, hπ⟩ := exists_open_section_samePathComponent_mapOver hY D η₀'
  let U : Opens (ULift.{u + 1} X) := Homeomorph.ulift.opensCongr.symm U₀.1
  have hU_congr : Homeomorph.ulift.opensCongr U = U₀.1 := OrderIso.apply_symm_apply _ U₀.1
  have hU : U ∈ liftedParacompactOpens X := by
    change Homeomorph.ulift.opensCongr U ∈ paracompactOpens X
    rw [hU_congr]
    exact U₀.2
  have hYU : Y ⊆ (Homeomorph.ulift.opensCongr U : Set X) := by
    rw [hU_congr]
    exact hYU₀
  have hEqU : sheafSections (relativeSingularSheaf D.obj) U =
      relativeSingularSet D.obj U₀.1 := by
    rw [sheafSections_relativeSingularSheaf D.obj hU, hU_congr]
  refine ⟨U, hU, hYU, (eqToHom hEqU.symm).app (op ⦋0⦌) η, ?_⟩
  have hcast : ∀ (U₁ U₂ : Opens X) (hEq : U₁ = U₂) (h1 : Y ⊆ (U₁ : Set X)) (h2 : Y ⊆ (U₂ : Set X)),
      eqToHom (congrArg (relativeSingularSet D.obj) hEq) ≫
        relativeSingularClosedRestrict h2 D.obj =
        relativeSingularClosedRestrict h1 D.obj := by
    rintro U₁ _ rfl h1 h2
    rw [eqToHom_refl, Category.id_comp]
  have hπ' : π₀.mk ((relativeSingularClosedRestrict hYU₀ D.obj).app (op ⦋0⦌) η) =
      π₀.mk ((eqToHom hEqY).app (op ⦋0⦌) η₀) := by
    have hmap := congrArg (mapπ₀ (mapOverSubspaceIsoPullback Y D.obj).hom) hπ
    rw [mapπ₀_mk, mapπ₀_mk] at hmap
    have hrhs : (mapOverSubspaceIsoPullback Y D.obj).hom.app (op ⦋0⦌) η₀' =
        (eqToHom hEqY).app (op ⦋0⦌) η₀ := by
      have hid : eqToHom hEqY ≫ (mapOverSubspaceIsoPullback Y D.obj).inv ≫
          (mapOverSubspaceIsoPullback Y D.obj).hom = eqToHom hEqY := by
        rw [Iso.inv_hom_id, Category.comp_id]
      have hstep : (mapOverSubspaceIsoPullback Y D.obj).hom.app (op ⦋0⦌) η₀' =
          ((eqToHom hEqY ≫ (mapOverSubspaceIsoPullback Y D.obj).inv ≫
            (mapOverSubspaceIsoPullback Y D.obj).hom).app (op ⦋0⦌)) η₀ := by
        simp only [η₀', NatTrans.comp_app, types_comp_apply]
      rw [hstep, hid]
    rw [hrhs] at hmap
    exact hmap
  exact pi0_mk_cast_restrict (sheafSections_relativeSingularSheaf D.obj hU) hEqU hEqY
    (relativeSingularClosedRestrict hYU D.obj) (relativeSingularClosedRestrict hYU₀ D.obj)
    η η₀ (hcast U₀.1 (Homeomorph.ulift.opensCongr U) hU_congr.symm hYU₀ hYU) hπ'

/-- Upstream cellular-realization comparison data (from HTT Lemma 7.1.4.1, Corollary 7.1.4.4,
and Proposition 7.1.5.1) representing a sheaf `F ∈ Shv(X)` and its closed-subspace pullback
`iStarF ∈ Shv(Y)` together with the restriction edge `u : F ⟶ i_* (iStarF)` via the relative
singular sheaves of `|D.presheaf|_X` and `|D.presheaf|_X ×_X Y`. -/
structure CellularClosedPullbackRepresentation
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (iStarF : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : SSet.Edge F
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌) iStarF)) where
  /-- Linearly ordered vertex set `V` of the cellular ordered-simplex model. -/
  V : Type u
  /-- Linear order on `V`. -/
  [linearOrderV : LinearOrder V]
  /-- Ordered-simplex support data on `paracompactOpens X`. -/
  D : OrderedSupportData (paracompactOpens X) V
  /-- Comparison morphism `relativeSingularSheaf |F|_X ⟶ F` in `Shv(X)`. -/
  toF : SSet.Edge (relativeSingularSheaf D.obj) F
  /-- Comparison morphism `iStarF ⟶ closedPullbackRelativeSingularSheaf hY |F|_X` in `Shv(Y)`. -/
  fromIStarF : SSet.Edge iStarF (closedPullbackRelativeSingularSheaf hY D.obj)
  /-- `fromIStarF` is an equivalence on global sections (e.g. an equivalence in `Shv(Y)`). -/
  isIso_fromIStarF_top : IsIso (HomotopyCategory.homMk (sheafValueMap fromIStarF ⊤))
  /-- Compatibility of the restriction map `F(U) ⟶ (i^* F)(Y)` with the relative singular
  restriction map on every open `F_σ`-neighborhood `U ⊇ Y` on `π₀`. -/
  comm_π₀ :
    ∀ (U : Opens (ULift.{u + 1} X)) (hU : U ∈ liftedParacompactOpens X)
      (hYU : Y ⊆ (Homeomorph.ulift.opensCongr U : Set X))
      (hpre : preimageOpens
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        U = ⊤)
      (η : (sheafSections (relativeSingularSheaf D.obj) U) _⦋0⦌),
      mapπ₀ ((spacesHom (sheafValueMap fromIStarF ⊤)).hom)
        (π₀.mk ((eqToHom (by
          rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
            sheafSections ((sheafDirectImage _ spaces.{u}).app (op ⦋0⦌) iStarF) U ⟶
              sheafSections iStarF ⊤).app (op ⦋0⦌)
          ((spacesHom (sheafValueMap u U)).hom.app (op ⦋0⦌)
            ((spacesHom (sheafValueMap toF U)).hom.app (op ⦋0⦌) η)))) =
      π₀.mk ((eqToHom (sheafSections_relativeSingularSheaf D.obj hU) ≫
        relativeSingularClosedRestrict hYU D.obj ≫
        eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top hY D.obj).symm).app
          (op ⦋0⦌) η)

attribute [instance] CellularClosedPullbackRepresentation.linearOrderV

/-- **Conditional `Shv(X)` transport theorem towards HTT Corollary 7.1.5.5** (April 9, 2017,
printed p. 707, PDF p. 725).
Let `X` be a paracompact Hausdorff space, `Y ⊆ X` a closed subset, `i : Y ↪ X` the inclusion,
`F ∈ Shv(X)`, `iStarF ∈ Shv(Y)` an *arbitrary* sheaf with an *arbitrary* edge
`u : F ⟶ i_* iStarF`, and `η₀` a global section of `iStarF`. Given a
`CellularClosedPullbackRepresentation` linking `F`, `iStarF` and `u`, there exists an open subset
`U : Opens (ULift X)` containing `ULift Y` (in fact `U ∈ liftedParacompactOpens X`) and a section
`η ∈ F(U)_0` whose image under `F(U) ⟶ (i_* iStarF)(U) = iStarF(Y)` lies in the same path
component as `η₀` in `iStarF(Y)`.

This theorem does not identify `iStarF` with the inverse image `i^* F` (`sheafPullback`) or `u`
with the adjunction unit, and no instance of `CellularClosedPullbackRepresentation` is
constructed here. Recovering the exact corollary requires that identification together with
HTT Corollary 7.1.4.4 and Proposition 7.1.5.1. -/
theorem exists_open_section_samePathComponent_of_cellularRepresentation
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {iStarF : (sheavesOfSpace (ULift.{u + 1} (TopCat.of Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {u : SSet.Edge F
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        spaces.{u}).app (op ⦋0⦌) iStarF)}
    (R : CellularClosedPullbackRepresentation hY F iStarF u)
    (η₀ : (sheafSections iStarF ⊤) _⦋0⦌) :
    ∃ (U : Opens (ULift.{u + 1} X))
      (hpre : preimageOpens
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
        U = ⊤)
      (η : (sheafSections F U) _⦋0⦌),
      π₀.mk ((eqToHom (by
        rw [sheafSections, sheafValue_sheafDirectImage, hpre]) :
          sheafSections ((sheafDirectImage _ spaces.{u}).app (op ⦋0⦌) iStarF) U ⟶
            sheafSections iStarF ⊤).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap u U)).hom.app (op ⦋0⦌) η)) = π₀.mk η₀ := by
  let η₀_sing := (spacesHom (sheafValueMap R.fromIStarF ⊤)).hom.app (op ⦋0⦌) η₀
  obtain ⟨U, hU, hYU, η_sing, hπ⟩ :=
    exists_open_section_samePathComponent_relativeSingularSheaf hY R.D η₀_sing
  have hpre : preimageOpens
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(TopCat.of Y, X)))
      U = ⊤ := by
    ext ⟨y⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hYU y.2⟩
  let η : (sheafSections F U) _⦋0⦌ :=
    (spacesHom (sheafValueMap R.toF U)).hom.app (op ⦋0⦌) η_sing
  refine ⟨U, hpre, η, ?_⟩
  have hcomp := R.comm_π₀ U hU hYU hpre η_sing
  have hIso : IsIso (spacesπ₀.map (HomotopyCategory.homMk (sheafValueMap R.fromIStarF ⊤))) := by
    have := R.isIso_fromIStarF_top
    infer_instance
  have hinj : Function.Injective (mapπ₀ (spacesHom (sheafValueMap R.fromIStarF ⊤)).hom) := by
    have hEq := spacesπ₀_map_homMk (sheafValueMap R.fromIStarF ⊤)
    intro c₁ c₂ h
    apply ((isIso_iff_bijective _).1 hIso).1
    rw [hEq c₁, hEq c₂]
    exact h
  apply hinj
  rw [hcomp, hπ, mapπ₀_mk]

end Corollary7155

end

end HigherToposTheory
