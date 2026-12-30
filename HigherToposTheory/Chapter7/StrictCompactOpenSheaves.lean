module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.StalkwiseEquivalences
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace

import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.RelativeLocalFillers
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.CoherentGlobalSections
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Strict sheaves on the compact open subsets of a coherent space

Let `X` be a coherent space: a compact space whose compact open subsets form a basis and are stable
under finite intersections. Sheaves of spaces on `X` are the same as presheaves on the compact open
subsets which satisfy two finite conditions
([HTT Theorem 7.3.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=796)). We use this to
construct sheaves of spaces from presheaves `G` of Kan complexes on the compact open subsets.

* `isCompactOpenSheaf_strictPresheafDiagram`: the two conditions hold if `G(∅)` is contractible, if
  `G(U ∪ V)` is the pullback of `G(U)` and `G(V)` over `G(U ∩ V)` in simplicial sets, and if the
  restriction maps `G(U) ⟶ G(U ∩ V)` are Kan fibrations.
* `exists_sheafDiagram_eq_strictPresheafDiagram`: then there is a sheaf of spaces on `X` with the
  restriction `G`.
* `isNConnective_top_of_local_boundary_fillers`: suppose that every sphere in a value of `G` has a
  filler after restriction to a neighbourhood of a given point. Then the morphism from the sheaf to
  the final sheaf is `∞`-connective.
* `hypercompletion_sheavesOfSpace_ne_top_of_strict`: if moreover `G(X)` is not contractible, then
  `Shv(X)` is not hypercomplete.

Two general statements about `spaces` are used:

* `isFinal_ofKan_iff_forall_boundary`: a Kan complex is a final object exactly when all spheres in
  it have fillers.
* `isFinal_colimitConeApex_of_boundary_fillers`: a directed colimit is final if every sphere in a
  term has a filler at a later stage.

## Proof

The `∞`-connective morphisms of `Shv(X)` are the morphisms which are equivalences on stalks. The
compact open neighbourhoods of a point `x` are cofinal among all neighbourhoods, so the stalk is the
colimit of the spaces `G(V)` over them. This filtered colimit can be formed in simplicial sets.
Since the boundary of a simplex is finite, a sphere in the colimit comes from a sphere in some
`G(V)`, and the filler exists by assumption.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open TopologicalSpace HomotopicalAlgebra
open LeanFormalizations.Quasicategories (IsFinal kanComplex_colimit_of_filtered)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Contractible Kan complexes -/

/-- A Kan complex is a final object of `spaces` if and only if every map from the boundary of a
simplex to it extends to the simplex. -/
theorem isFinal_ofKan_iff_forall_boundary (A : KanCat.{u}) :
    IsFinal spaces.{u} (spaces.ofKan A) ↔ ∀ (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ A.obj),
      ∃ h : (Δ[k] : SSet.{u}) ⟶ A.obj, (SSet.boundary k).ι ≫ h = g := by
  have : A.obj.KanComplex := A.property
  let e : (⊤_ SSet.{u}) ≅ Δ[0] := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have h₁ : IsFinal spaces.{u} (spaces.ofKan A) ↔ IsWeaklyContractible A.obj := by
    rw [← isTruncatedObject_neg_two_iff_isFinal]
    refine (isTruncatedObject_spaces_iff (-2) A.obj).trans ?_
    simp only [IsHomotopyTruncated, le_refl, ite_eq_left]
  have h₂ : IsWeaklyContractible A.obj ↔
      simplicialGeometricWeakEquivalences (terminal.from A.obj) := by
    rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
      (terminal.from A.obj) e.hom,
      stdSimplex.isTerminalObj₀.hom_ext (terminal.from A.obj ≫ e.hom)
        (stdSimplex.isTerminalObj₀.from _)]
    rfl
  rw [h₁, h₂, ← rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration]
  constructor
  · intro h k g
    have := h (SSet.boundary k).ι (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq g (SSet.boundary k).ι (terminal.from A.obj) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h
    rw [SSet.rlp_monomorphisms]
    intro _ _ _ hj
    obtain ⟨k⟩ := hj
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨l, hl⟩ := h _ a
    exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩

/-! ### Strict pullback squares -/

section Square

variable {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B] (φ : P ≃o B)

/-- Let `F` be a presheaf of Kan complexes on a poset, and let `t ≤ u, v ≤ w`. If the square with
the corners `F(w)`, `F(u)`, `F(v)` and `F(t)` is a pullback of simplicial sets and `F(u) ⟶ F(t)` is
a Kan fibration, then the square in `spaces` is a pullback square. -/
theorem isPullbackSquare_posetSquare_strictPresheafDiagram (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {w x y t : P} (hx : x ≤ w) (hy : y ≤ w) (htx : t ≤ x)
    (hty : t ≤ y)
    (hpb : IsPullback (F.map (homOfLE (φ.monotone hx)).op) (F.map (homOfLE (φ.monotone hy)).op)
      (F.map (homOfLE (φ.monotone htx)).op) (F.map (homOfLE (φ.monotone hty)).op))
    (hfib : Fibration (F.map (homOfLE (φ.monotone htx)).op)) :
    IsPullbackSquare (posetSquare hx hy htx hty ≫ strictPresheafDiagram φ F hF) := by
  let G := posetSquareFunctor (φ.monotone hx) (φ.monotone hy) (φ.monotone htx) (φ.monotone hty)
  have h : posetSquare hx hy htx hty ≫ strictPresheafDiagram φ F hF =
      horn22LeftConeIsoSquare.inv ≫ liftedSquareConeChart ≫
        strictKanDiagramNerve (G ⋙ F) fun _ ↦ hF _ := by
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ strictKanDiagramNerve _ _) squareChart_eq)).trans (Category.assoc _ _ _)).symm
    refine (Category.assoc _ _ _).trans (congrArg (squareIsoNerve.hom ≫ ·) ?_)
    rw [← strictKanDiagramNerve_restrict G F hF]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ strictKanDiagramNerve F hF) (uliftNerve_hom_ext fun z ↦ ?_)
    refine congrArg ULift.up (ComposableArrows.ext₀ ?_)
    change op (φ ((posetSquareFunctor hx hy htx hty).obj (z.obj 0)).unop) = G.obj ⟨(z.obj 0).down⟩
    obtain ⟨⟨i, j⟩⟩ := z.obj 0
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  exact isPullbackSquare_strictKanDiagram (G ⋙ F) _ (homOfLE (ULift.up_le.2 (by decide)))
    (homOfLE (ULift.up_le.2 (by decide))) (homOfLE (ULift.up_le.2 (by decide)))
    (homOfLE (ULift.up_le.2 (by decide))) hpb (.inl hfib)

end Square

/-! ### Colimits of strict directed diagrams -/

section Colimit

variable {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B] (φ : P ≃o B)
  [CategoryTheory.IsFiltered Bᵒᵖ] (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex)

/-- The colimit cone in `spaces` given by the colimit of `F` in simplicial sets. -/
private def strictColimitCone : simplicialRightCone (nerve Pᵒᵖ) ⟶ spaces.{u} :=
  simplicialRightConeFunctor.map (nerveOpLiftIso φ).hom ≫
    strictKanCoconeNerve (colimit.cocone F) hF (kanComplex_colimit_of_filtered F hF)

private theorem strictColimitCone_base :
    simplicialRightConeDiagram.app _ ≫ strictColimitCone φ F hF = strictPresheafDiagram φ F hF := by
  rw [strictColimitCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Category.assoc, strictKanCoconeNerve_base]
  rfl

private theorem isColimitDiagram_strictColimitCone :
    IsColimitDiagram (strictColimitCone φ F hF) :=
  ((isCofinal_of_isIso (nerveOpLiftIso φ).hom).isColimitDiagram_reindex_iff _).2
    (isColimitDiagram_colimitCone hF)

private theorem colimitConeApex_strictColimitCone :
    colimitConeApex (strictColimitCone φ F hF) =
      spaces.ofKan ⟨colimit F, kanComplex_colimit_of_filtered F hF⟩ := by
  have h : colimitConeApex (strictColimitCone φ F hF) =
      (strictColimitCone φ F hF).app (op ⦋0⦌) (simplicialRightConeVertex _) :=
    SSet.yonedaEquiv_comp _ _
  rw [h, strictColimitCone, strictKanCoconeNerve]
  change (strictKanDiagramNerve _ _).app (op ⦋0⦌) ((liftedOrdinaryRightConeIso Bᵒᵖ).inv.app (op ⦋0⦌)
    ((simplicialRightConeFunctor.map (nerveOpLiftIso φ).hom).app (op ⦋0⦌) _)) = _
  rw [simplicialRightConeVertex_map, liftedOrdinaryRightConeIso_apex]
  exact strictKanDiagramNerve_vertex _ _ _

/-- **Colimits of diagrams with fillers at later stages.** Let `F` be a presheaf of Kan complexes on
a poset such that `Bᵒᵖ` is filtered. Suppose that for every map `g : ∂Δ[k] ⟶ F(V)` there is
`W ≤ V` such that the restriction of `g` to `W` extends to `Δ[k]`. Then the colimit of `F` in
`spaces` is a final object. -/
theorem isFinal_colimitConeApex_of_boundary_fillers
    (h : ∀ (V : B) (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ F.obj (op V)), ∃ (W : B) (hW : W ≤ V),
      ∃ l : (Δ[k] : SSet.{u}) ⟶ F.obj (op W), (SSet.boundary k).ι ≫ l = g ≫ F.map (homOfLE hW).op)
    {q : simplicialRightCone (nerve Pᵒᵖ) ⟶ spaces.{u}} (hq : IsColimitDiagram q)
    (hb : simplicialRightConeDiagram.app _ ≫ q = strictPresheafDiagram φ F hF) :
    IsFinal spaces.{u} (colimitConeApex q) := by
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base hq
    (isColimitDiagram_strictColimitCone φ F hF) (hb.trans (strictColimitCone_base φ F hF).symm)
  rw [← isTruncatedObject_neg_two_iff_isFinal, isTruncatedObject_iff_of_iso e,
    isTruncatedObject_neg_two_iff_isFinal, colimitConeApex_strictColimitCone,
    isFinal_ofKan_iff_forall_boundary]
  intro k g
  obtain ⟨V, g', hg'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit F) g
  obtain ⟨W, hW, l, hl⟩ := h V.unop k g'
  refine ⟨l ≫ colimit.ι F (op W), ?_⟩
  rw [← Category.assoc, hl, Category.assoc, colimit.w]
  exact hg'

end Colimit

/-! ### Strict sheaves on the compact open subsets of a coherent space -/

section Coherent

variable {X : Type u} [TopologicalSpace X]

/-- The compact open subsets of the universe lift of `X` are those of `X`. -/
@[expose] def compactOpenLiftIso (X : Type u) [TopologicalSpace X] :
    CompactOpen (ULift.{u + 1} X) ≃o CompactOpen X where
  toFun U := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U.1, by
    have h : ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U.1 : Set X) =
        Homeomorph.ulift.{u + 1, u} '' (U.1 : Set (ULift.{u + 1} X)) :=
      (Homeomorph.image_eq_preimage_symm _ _).symm
    rw [h]
    exact U.2.image (Homeomorph.continuous _)⟩
  invFun U := ⟨(Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm U.1, by
    have h : ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm U.1 :
        Set (ULift.{u + 1} X)) = (Homeomorph.ulift.{u + 1, u}).symm '' (U.1 : Set X) :=
      (Homeomorph.image_eq_preimage_symm Homeomorph.ulift.symm _).symm
    rw [h]
    exact U.2.image (Homeomorph.continuous _)⟩
  left_inv U := Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.symm_apply_apply U.1)
  right_inv U :=
    Subtype.ext ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.apply_symm_apply U.1)
  map_rel_iff' := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr.le_iff_le

variable (G : (CompactOpen X)ᵒᵖ ⥤ SSet.{u})
  (hG : ∀ V, (G.obj V).KanComplex)

/-- **Strict sheaves on compact open subsets.** Let `G` be a presheaf of Kan complexes on the
compact open subsets of `X`. Suppose that `G(∅)` is contractible and that for all `U` and `V` the
square of the restriction maps between `G(U ∪ V)`, `G(U)`, `G(V)` and `G(U ∩ V)` is a pullback of
simplicial sets in which `G(U) ⟶ G(U ∩ V)` is a Kan fibration. Then `G` satisfies the conditions of
HTT Theorem 7.3.5.2 in `spaces`. -/
theorem isCompactOpenSheaf_strictPresheafDiagram [QuasiSeparatedSpace X]
    [QuasiSeparatedSpace (ULift.{u + 1} X)]
    (h₀ : IsFinal spaces.{u} (spaces.ofKan ⟨G.obj (op ⊥), hG _⟩))
    (hpb : ∀ U V : CompactOpen X,
      IsPullback (G.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
        (G.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
        (G.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (G.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
    (hfib : ∀ U V : CompactOpen X, Fibration (G.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)) :
    IsCompactOpenSheaf (strictPresheafDiagram (compactOpenLiftIso X) G hG) where
  isFinal_empty := by
    rw [strictPresheafDiagram_vertex]
    exact h₀
  isPullback_union U V := isPullbackSquare_posetSquare_strictPresheafDiagram _ G hG _ _ _ _
    (hpb (compactOpenLiftIso X U) (compactOpenLiftIso X V))
      (hfib (compactOpenLiftIso X U) (compactOpenLiftIso X V))

/-- The compact open subsets of `X` with a presheaf `G` satisfying the sheaf conditions determine a
sheaf of spaces on `X` which restricts to `G`. -/
theorem exists_sheafDiagram_eq_strictPresheafDiagram [PrespectralSpace (ULift.{u + 1} X)]
    [QuasiSeparatedSpace (ULift.{u + 1} X)]
    (h : IsCompactOpenSheaf (strictPresheafDiagram (compactOpenLiftIso X) G hG)) :
    ∃ F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      compactOpensInclusion _ ≫ sheafDiagram F =
        strictPresheafDiagram (compactOpenLiftIso X) G hG := by
  obtain ⟨F, hF⟩ := surjective_coherentSheafRestriction_vertices (ULift.{u + 1} X) spaces.{u}
    exists_compactOpenLimit ⟨_, (mem_compactOpenSheaves_vertex _).2 h⟩
  refine ⟨F, (functionSpaceVertexEquiv _ _).injective ?_⟩
  have h₁ := ConcreteCategory.congr_hom
    (congr_app (coherentSheafRestriction_ι (ULift.{u + 1} X) spaces.{u}) (op ⦋0⦌)) F
  have h₂ : functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) = F.val :=
    Equiv.apply_symm_apply _ _
  rw [← functionSpaceVertexEquiv_pre, h₂]
  exact h₁.symm.trans (congrArg Subtype.val hF)

/-- The value of the sheaf given by `G` on a compact open subset. -/
theorem sheafValue_eq_of_strictPresheafDiagram
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : compactOpensInclusion _ ≫ sheafDiagram F =
      strictPresheafDiagram (compactOpenLiftIso X) G hG) (U : CompactOpen (ULift.{u + 1} X)) :
    sheafValue F U.1 = spaces.ofKan ⟨G.obj (op (compactOpenLiftIso X U)), hG _⟩ := by
  have h := ConcreteCategory.congr_hom (congr_app hF (op ⦋0⦌)) (posetOpVertex U)
  rw [strictPresheafDiagram_vertex] at h
  refine Eq.trans ?_ h
  exact congrArg ((sheafDiagram F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end Coherent

/-! ### Stalks -/

section Stalks

variable {X : Type u} [TopologicalSpace X] (G : (CompactOpen X)ᵒᵖ ⥤ SSet.{u})
  (hG : ∀ V, (G.obj V).KanComplex)

/-- The compact open neighbourhoods of a point of the universe lift of `X`. -/
private def compactNhdsIso (x : ULift.{u + 1} X) :
    {V : CompactOpen (ULift.{u + 1} X) // x ∈ V.1} ≃o {V : CompactOpen X // x.down ∈ V.1} where
  toFun V := ⟨compactOpenLiftIso X V.1, V.2⟩
  invFun V := ⟨(compactOpenLiftIso X).symm V.1, V.2⟩
  left_inv V := Subtype.ext ((compactOpenLiftIso X).symm_apply_apply V.1)
  right_inv V := Subtype.ext ((compactOpenLiftIso X).apply_symm_apply V.1)
  map_rel_iff' := (compactOpenLiftIso X).le_iff_le

/-- The inclusion of the compact open neighbourhoods into the open neighbourhoods. -/
private def compactNhdsMap (x : ULift.{u + 1} X) :
    {V : CompactOpen (ULift.{u + 1} X) // x ∈ V.1} → {V : Opens (ULift.{u + 1} X) // x ∈ V} :=
  fun V ↦ ⟨V.1.1, V.2⟩

private theorem monotone_compactNhdsMap (x : ULift.{u + 1} X) : Monotone (compactNhdsMap x) :=
  fun _ _ h ↦ h

private theorem exists_compactOpen_subset [PrespectralSpace X] {x : X} {U : Opens X} (hx : x ∈ U) :
    ∃ V : CompactOpen X, x ∈ V.1 ∧ V.1 ≤ U := by
  obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVU⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open hx U.2
  exact ⟨⟨⟨V, hVo⟩, hVc⟩, hxV, hVU⟩

private theorem isCofinal_compactNhds [QuasiSeparatedSpace X] [PrespectralSpace X]
    (x : ULift.{u + 1} X) :
    IsCofinal (nerveMap (monotone_compactNhdsMap x).functor.op) := by
  refine isCofinal_nerveMap_op_of_directedOn _ fun U ↦ ⟨?_, .inr fun V hV W hW ↦ ?_⟩
  · obtain ⟨V, hxV, hV⟩ := exists_compactOpen_subset
      (U := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U.1) (x := x.down) U.2
    exact ⟨⟨(compactOpenLiftIso X).symm V, hxV⟩, fun _ hy ↦ hV hy⟩
  · refine ⟨⟨(compactOpenLiftIso X).symm (compactOpenLiftIso X V.1 ⊓ compactOpenLiftIso X W.1),
      V.2, W.2⟩, fun _ hy ↦ hV hy.1, fun _ hy ↦ hy.1, fun _ hy ↦ hy.2⟩

private theorem isFiltered_compactNhds [QuasiSeparatedSpace X] [CompactSpace X] (x : X) :
    CategoryTheory.IsFiltered {V : CompactOpen X // x ∈ V.1}ᵒᵖ := by
  have : Nonempty {V : CompactOpen X // x ∈ V.1} := ⟨⟨⊤, trivial⟩⟩
  have : IsCodirectedOrder {V : CompactOpen X // x ∈ V.1} :=
    ⟨fun V W ↦ ⟨⟨V.1 ⊓ W.1, V.2, W.2⟩, inf_le_left (a := V.1), inf_le_right (a := V.1)⟩⟩
  infer_instance

/-- **Strict sheaves with local fillers have trivial stalks.** Let `F` be the sheaf of spaces given
by the presheaf `G` of Kan complexes on the compact open subsets of a coherent space `X`. Suppose
that for every map `g : ∂Δ[k] ⟶ G(U)` and every point `x` of `U` there is a smaller neighbourhood
`V` of `x` such that the restriction of `g` to `V` extends to `Δ[k]`. Then every morphism from `F`
to a final object of `Shv(X)` is `∞`-connective. -/
theorem isNConnective_top_of_local_boundary_fillers [QuasiSeparatedSpace X]
    [PrespectralSpace X] [CompactSpace X]
    {F t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : compactOpensInclusion _ ≫ sheafDiagram F =
      strictPresheafDiagram (compactOpenLiftIso X) G hG)
    (h : ∀ (U : CompactOpen X) (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ G.obj (op U)), ∀ x ∈ U.1,
      ∃ (V : CompactOpen X) (hV : V ≤ U), x ∈ V.1 ∧
        ∃ l : (Δ[k] : SSet.{u}) ⟶ G.obj (op V),
          (SSet.boundary k).ι ≫ l = g ≫ G.map (homOfLE hV).op)
    (ht : IsFinal _ t) (f : Edge F t) : IsNConnective ⊤ f := by
  refine isNConnective_top_iff_forall_isIso_map.2 fun x ↦ ?_
  have := isFiltered_compactNhds x.down
  let S := (pointOfSpace x).inverseImage
  have ht' : IsFinal spaces.{u} (S.app (op ⦋0⦌) t) := (pointOfSpace x).leftExact.isFinal_image ht
  obtain ⟨Q, hQ, hQf⟩ := exists_isStalkTransformation_pointOfSpace f x
  have hsrc : S.app (op ⦋0⦌) F = colimitConeApex (ι₀ ≫ Q) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← (f.map S).δ_one_yonedaEquiv_symm, ← hQf, transformationEdge, Equiv.symm_apply_apply,
      ← Category.assoc]
    refine Eq.trans ?_ (Category.assoc (simplicialRightConePoint.app _) ι₀ Q)
    refine congrArg (· ≫ Q) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, lift_fst, SSet.ι₀_fst, SSet.comp_const, Category.comp_id]
      exact (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    · rw [Category.assoc, Category.assoc, lift_snd, SSet.ι₀_snd, SSet.comp_const, Category.comp_id,
        stdSimplex.δ_one_eq_const]
  have hF' : IsFinal spaces.{u} (S.app (op ⦋0⦌) F) := by
    rw [hsrc]
    let κ := nerveMap (monotone_compactNhdsMap x).functor.op
    let J : {V : CompactOpen X // x.down ∈ V.1} →o CompactOpen X := ⟨Subtype.val, fun _ _ h ↦ h⟩
    have hq : IsColimitDiagram (simplicialRightConeFunctor.map κ ≫ ι₀ ≫ Q) :=
      ((isCofinal_compactNhds x).isColimitDiagram_reindex_iff _).2 hQ.isColimitDiagram_zero
    have hb : simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map κ ≫ ι₀ ≫ Q =
        strictPresheafDiagram (compactNhdsIso x) (J.monotone.functor.op ⋙ G) fun _ ↦ hG _ := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hQ.base_zero]
      let J' : {V : CompactOpen (ULift.{u + 1} X) // x ∈ V.1} →o CompactOpen (ULift.{u + 1} X) :=
        ⟨Subtype.val, fun _ _ h ↦ h⟩
      have h₁ : κ ≫ openNhdsNerve x ≫ sheafDiagram F =
          nerveMap J'.monotone.functor.op ≫ compactOpensInclusion _ ≫ sheafDiagram F := rfl
      refine h₁.trans ?_
      rw [hF, strictPresheafDiagram, strictPresheafDiagram, ← strictKanDiagramNerve_restrict _ G hG]
      rfl
    have := isFinal_colimitConeApex_of_boundary_fillers (compactNhdsIso x) _ _ (fun V k g ↦ ?_)
      hq hb
    · have h₁ : colimitConeApex (simplicialRightConeFunctor.map κ ≫ ι₀ ≫ Q) =
          colimitConeApex (ι₀ ≫ Q) := by
        refine congrArg SSet.yonedaEquiv ?_
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι₀ ≫ Q)
          ((simplicialRightConePoint.naturality κ).symm.trans (Category.id_comp _)))
      rwa [h₁] at this
    · obtain ⟨W, hW, hxW, l, hl⟩ := h V.1 k g x.down V.2
      exact ⟨⟨W, hxW⟩, hW, l, hl⟩
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hF').isTerminal_homotopyCategory
  obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht').isTerminal_homotopyCategory
  exact Limits.isIso_of_isTerminal t₁ t₂ _

/-- **A criterion for a coherent space whose sheaves of spaces are not hypercomplete.** Let `G` be a
presheaf of Kan complexes on the compact open subsets of a coherent space `X` which satisfies the
strict sheaf conditions. If spheres in `G` can be filled locally, but `G(X)` is not contractible,
then the `∞`-topos `Shv(X)` is not hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_ne_top_of_strict [QuasiSeparatedSpace X]
    [PrespectralSpace X] [CompactSpace X]
    (h₀ : IsFinal spaces.{u} (spaces.ofKan ⟨G.obj (op ⊥), hG _⟩))
    (hpb : ∀ U V : CompactOpen X,
      IsPullback (G.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
        (G.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
        (G.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
        (G.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
    (hfib : ∀ U V : CompactOpen X, Fibration (G.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op))
    (h : ∀ (U : CompactOpen X) (k : ℕ) (g : (∂Δ[k] : SSet.{u}) ⟶ G.obj (op U)), ∀ x ∈ U.1,
      ∃ (V : CompactOpen X) (hV : V ≤ U), x ∈ V.1 ∧
        ∃ l : (Δ[k] : SSet.{u}) ⟶ G.obj (op V),
          (SSet.boundary k).ι ≫ l = g ≫ G.map (homOfLE hV).op)
    (hX : ¬ IsFinal spaces.{u} (spaces.ofKan ⟨G.obj (op ⟨⊤, isCompact_univ⟩), hG _⟩)) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ≠ ⊤ := by
  intro htop
  have : QuasiSeparatedSpace (ULift.{u + 1} X) :=
    Homeomorph.ulift.isOpenEmbedding.quasiSeparatedSpace
  have : PrespectralSpace (ULift.{u + 1} X) := Homeomorph.ulift.isOpenEmbedding.prespectralSpace
  obtain ⟨F, hF⟩ := exists_sheafDiagram_eq_strictPresheafDiagram G hG
    (isCompactOpenSheaf_strictPresheafDiagram G hG h₀ hpb hfib)
  obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} X)
    ⟨spaces.ofKan onePointSpace.{u}, isFinal_onePointSpace⟩
  obtain ⟨e, he₁, he₀⟩ := ht.exists_hom F
  let f : Edge F t := Edge.mk e he₁ he₀
  have hf := isNConnective_top_of_local_boundary_fillers G hG hF h ht f
  have he : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge))).edge = f.edge :=
    Equiv.apply_symm_apply _ _
  have : IsIso (homMk f) := isIso_homMk_of_edge_eq _ _ he (hypercompletion_eq_top_iff.1 htop
    (SSet.yonedaEquiv.symm f.edge) ((isNConnective_iff_of_edge_eq he _).2 hf))
  have hF' : IsFinal _ F := by
    rw [← isTruncatedObject_neg_two_iff_isFinal, isTruncatedObject_iff_of_iso (asIso (homMk f)),
      isTruncatedObject_neg_two_iff_isFinal]
    exact ht
  have h₁ := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ F).1 hF' ⊤
  rw [sheafEvaluation_app_vertex] at h₁
  exact hX ((sheafValue_eq_of_strictPresheafDiagram G hG hF ⟨⊤, isCompact_univ⟩).symm ▸ h₁)

end Stalks

end

end HigherToposTheory
