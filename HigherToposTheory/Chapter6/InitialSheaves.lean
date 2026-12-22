module

public import HigherToposTheory.Chapter6.PresheafMappingContractibility
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Initial objects of the ∞-category of sheaves on a site

[HTT Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597) and
[HTT Proposition 6.2.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=603) (April 2017,
printed pp. 579 and 585).

Let `J` be a Grothendieck topology on a small ∞-category `C`, and let `C'` be the full subcategory
of the objects `c` such that the empty sieve on `c` is covering. A sheaf `F` is initial in the
∞-category of sheaves exactly when `F(c)` is contractible for `c ∈ C'` and empty for `c ∉ C'`.

## Proof

HTT obtains the initial sheaf as the sheafification of the initial presheaf, and uses that
sheafification is left exact. The proof here does not use sheafification.

1. `C'` is a sieve on `C` (`emptyCoverSieve`). If all maps of a covering sieve on `c` have sources
   in `C'`, then `c ∈ C'` (`bot_mem_sieves_of_covering`).
2. Let `G` be a sheaf and `c ∈ C'`. The source of the monomorphism `U ⟶ j(c)` given by the empty
   sieve has empty values, so its mapping space to `G` is contractible. By locality and the Yoneda
   lemma `G(c)` is contractible.
3. Let `F₀` have value a point on `C'` and empty value elsewhere. Let `U ⟶ j(c)` correspond to a
   covering sieve. If `c ∈ C'`, both mapping spaces to `F₀` are contractible. If `c ∉ C'`, both are
   empty by 1. So `F₀` is a sheaf.
4. Let `F` be a sheaf with `F(c)` empty for `c ∉ C'`. By 2. and
   `presheaves.isWeaklyContractible_leftMappingSpace_of_support` its mapping space to each sheaf is
   contractible, so `F` is initial.
5. An initial sheaf maps to `F₀`, so its values off `C'` are empty.

## Main results

- `CorrespondsToSieve`: a map `U ⟶ j(c)` of presheaves corresponds to a sieve on `c`.
- `coveringSubobjectMaps` and `sheavesOnSite`: the class `S` and the ∞-category of sheaves of
  HTT Definition 6.2.2.6.
- `isInitial_sheavesOnSite_iff`: HTT Proposition 6.2.2.18.
- `isInitial_emptyCoverSheaf`: the initial sheaf `F₀`.
- `isInitial_iff_of_correspondsToSieve`: the same criterion for the presheaves local for any class
  of maps corresponding to covering sieves which contains the empty sieves. It applies to a class
  with one chosen map for each covering sieve.

## Universes

`C` lies in `SSet.{u}` and `presheaves C` is the ∞-category of presheaves with values in
`spaces.{u}`, which lies in `SSet.{u + 1}`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

open presheaves

/-- The image under the Yoneda embedding of a map of `C`, as a map of presheaves. -/
@[expose] def yonedaArrow {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⟶ presheaves C :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map f ≫ printedYonedaEmbedding C

/-- The map `w : U ⟶ j(c)` corresponds to the sieve `R` on `c`: a map `f : d ⟶ c` lies in `R`
exactly when `j(f)` factors through `w` by a triangle of presheaves. -/
@[expose] def CorrespondsToSieve {C : SSet.{u}} {c : C _⦋0⦌} (R : ObjectSieve c)
    (w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) : Prop :=
  edgeVertex w 1 = printedYonedaVertex c ∧
    ∀ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      R.obj (HomotopyCategory.mk v) ↔ ∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C,
        stdSimplex.δ (0 : Fin 3) ≫ σ = w ∧
          stdSimplex.δ (1 : Fin 3) ≫ σ = yonedaArrow (overVertexEdge c v)

theorem yonedaArrow_vertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    edgeVertex (yonedaArrow f) i = printedYonedaVertex (edgeVertex f i) := by
  fin_cases i <;> rfl

private theorem yonedaEquiv_yonedaArrow {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.yonedaEquiv (yonedaArrow f) =
      (printedYonedaEmbedding C).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv f)) := rfl

private theorem edgeVertex_face {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 0 = edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 0 ∧
    edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 1 = edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 := by
  constructor <;>
  · refine congrArg (σ.app (op ⦋0⦌)) ?_
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl

private theorem nonempty_kanValue_of_triangle {C : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ C}
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} {σ : (Δ[2] : SSet.{u + 1}) ⟶ presheaves C}
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = w) (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = yonedaArrow f) :
    Nonempty ((kanValue (edgeVertex w 0) (edgeVertex f 0)).obj _⦋0⦌) := by
  apply (nonempty_kanValue_iff_nonempty_edge _ _).2
  have e := edgeVertex_face σ
  rw [h₀, h₁, yonedaArrow_vertex] at e
  exact ⟨(edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ σ)).ofEq e.1 e.2⟩

/-- The source of a map corresponding to `R` has a point at the source of each map in `R`. -/
theorem CorrespondsToSieve.nonempty_kanValue {C : SSet.{u}} {c : C _⦋0⦌} {R : ObjectSieve c}
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (h : CorrespondsToSieve R w)
    {v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hv : R.obj (HomotopyCategory.mk v)) :
    Nonempty ((kanValue (edgeVertex w 0) (edgeVertex (overVertexEdge c v) 0)).obj _⦋0⦌) := by
  obtain ⟨σ, h₀, h₁⟩ := (h.2 v).1 hv
  exact nonempty_kanValue_of_triangle h₀ h₁

private theorem exists_overVertexEdge_eq {C : SSet.{u}} (c : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : edgeVertex f 1 = c) :
    ∃ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      overVertexEdge c v = f := by
  refine ⟨(simplicialOvercategoryVertexEquiv (SSet.const c)).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ f, ?_⟩, ?_⟩
  · have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) := by
      rw [simplicialJoinStdIso_inr 0 0]
      change _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      congr 1; ext i; fin_cases i; rfl
    rw [← Category.assoc, h, edgeVertex_δ_zero, hf]
  · rw [overVertexEdge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]

private theorem exists_edge_yonedaArrow {C : SSet.{u}} [C.Quasicategory] {d c : C _⦋0⦌}
    (g : (presheaves C).Edge (printedYonedaVertex d) (printedYonedaVertex c)) :
    ∃ e : C.Edge d c, ∃ e' : (presheaves C).Edge (printedYonedaVertex d) (printedYonedaVertex c),
      SSet.yonedaEquiv.symm e'.edge = yonedaArrow (SSet.yonedaEquiv.symm e.edge) ∧
        HomotopyCategory.homMk e' = HomotopyCategory.homMk g := by
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := C)).ordinary
  have : (SSet.uliftFunctor.{u + 1, u}.obj C).Quasicategory := (quasicategory_ulift_iff _).2 ‹_›
  let x : (SSet.uliftFunctor.{u + 1, u}.obj C) _⦋0⦌ := ULift.up d
  let y : (SSet.uliftFunctor.{u + 1, u}.obj C) _⦋0⦌ := ULift.up c
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom
    (ff.preimage (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y)
      (HomotopyCategory.homMk g))
  let a' : (SSet.uliftFunctor.{u + 1, u}.obj C).Edge x y := a
  have ha' := ff.map_preimage (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y)
    (HomotopyCategory.homMk g)
  rw [← ha] at ha'
  refine ⟨Edge.mk a'.edge.down (congrArg ULift.down a'.src_eq) (congrArg ULift.down a'.tgt_eq),
    a'.map (printedYonedaEmbedding C), ?_, ha'⟩
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_yonedaArrow, Equiv.apply_symm_apply]
  rfl

/-- If the source of a map corresponding to `R` has a point at `d`, then `R` contains a map with
source `d`. The Yoneda embedding is full, so the composite `j(d) ⟶ U ⟶ j(c)` comes from `C`. -/
theorem CorrespondsToSieve.exists_of_nonempty_kanValue {C : SSet.{u}} [C.Quasicategory]
    {c : C _⦋0⦌} {R : ObjectSieve c} {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (h : CorrespondsToSieve R w) (d : C _⦋0⦌)
    (hd : Nonempty ((kanValue (edgeVertex w 0) d).obj _⦋0⦌)) :
    ∃ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      edgeVertex (overVertexEdge c v) 0 = d ∧ R.obj (HomotopyCategory.mk v) := by
  obtain ⟨g⟩ := (nonempty_kanValue_iff_nonempty_edge _ _).1 hd
  let w' : (presheaves C).Edge (edgeVertex w 0) (printedYonedaVertex c) :=
    (edgeOfMap w).ofEq rfl h.1
  obtain ⟨e, e', he, he'⟩ := exists_edge_yonedaArrow (g.comp w')
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    ((HomotopyCategory.homMk_comp_homMk (g.compStruct w')).trans he'.symm)
  obtain ⟨v, hv⟩ := exists_overVertexEdge_eq c (SSet.yonedaEquiv.symm e.edge) (by
    rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq])
  refine ⟨v, ?_, (h.2 v).2 ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_⟩⟩
  · rw [hv, ← edge_δ_one, Equiv.apply_symm_apply, e.src_eq]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    erw [t.d₀]
    exact Equiv.symm_apply_apply _ _
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    erw [t.d₁]
    rw [he, hv]

/-! ### The objects covered by the empty sieve -/

section Topology

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private theorem pullback_bot (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ObjectSieve.pullback f (⊥ : ObjectSieve (edgeVertex f 1)) = ⊥ :=
  (ObjectSieve.pullback_unique f ⊥ ⊥ (by
    ext x
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    exact Iff.rfl)).symm

/-- The full subcategory `C'` of the objects covered by the empty sieve. It is a sieve on `C`,
since covering sieves are stable under pullback. -/
@[expose] def emptyCoverSieve : InfinitySieve C where
  obj c := (⊥ : ObjectSieve (HomotopyCategory.objEquiv c)) ∈ J.sieves (HomotopyCategory.objEquiv c)
  closed := (InfinitySieve.closed_iff_edges _).2 fun f hf ↦ by
    have h := J.pullback_stable' f ⊥ hf
    rw [pullback_bot] at h
    exact h

@[simp]
theorem emptyCoverSieve_obj_mk (c : C _⦋0⦌) :
    (emptyCoverSieve J).obj (HomotopyCategory.mk c) ↔ (⊥ : ObjectSieve c) ∈ J.sieves c :=
  Iff.rfl

omit [C.Quasicategory] in
private theorem cast_bot {c d : C _⦋0⦌} (h : c = d) : (h ▸ (⊥ : ObjectSieve c)) = ⊥ := by
  subst h; rfl

variable {J}

/-- If the sources of all maps in a covering sieve on `c` are covered by the empty sieve, then so
is `c`. -/
theorem bot_mem_sieves_of_covering {c : C _⦋0⦌} {R : ObjectSieve c} (hR : R ∈ J.sieves c)
    (h : ∀ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      R.obj (HomotopyCategory.mk v) →
        (⊥ : ObjectSieve (edgeVertex (overVertexEdge c v) 0)) ∈
          J.sieves (edgeVertex (overVertexEdge c v) 0)) :
    (⊥ : ObjectSieve c) ∈ J.sieves c := by
  refine J.transitive' c R ⊥ hR fun v hv ↦ ?_
  rw [cast_bot, pullback_bot]
  exact h v hv

private theorem counit_obj_mk₀ {A : Type u} [SmallCategory.{u} A] (a : A) :
    (nerveAdjunction.counit.app (Cat.of A)).toFunctor.obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) = a := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of A)) (op ⦋0⦌))
    (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌))
  change (nerveAdjunction.counit.app (Cat.of A)).toFunctor.obj
    (nerveEquiv ((nerveAdjunction.unit.app (nerve A)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌))) = a at h
  exact (congrArg (nerveAdjunction.counit.app (Cat.of A)).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve A) (ComposableArrows.mk₀ a))).symm.trans h

private theorem bot_mem_transport_iff {A B : Type u} [Category.{u} A] [Category.{u} B]
    (e : A ≌ B) (K : GrothendieckTopology B) (a : A) :
    (⊥ : Sieve a) ∈ (grothendieckTopologyEquivOfEquivalence e).symm K a ↔
      (⊥ : Sieve (e.functor.obj a)) ∈ K (e.functor.obj a) := by
  have h : Sieve.functorPullback e.inverse ((⊥ : Sieve a).pullback (e.unitInv.app a)) = ⊥ := by
    ext d g
    exact Iff.rfl
  rw [← h]
  exact Iff.rfl

/-- For the topology on the nerve of an ordinary category `A` given by an ordinary Grothendieck
topology `K`, the empty sieve covers `a` exactly when it belongs to `K a`. -/
theorem emptyCoverSieve_nerve_iff {A : Type u} [SmallCategory.{u} A] (K : GrothendieckTopology A)
    (a : A) :
    (emptyCoverSieve ((infinityGrothendieckTopologyNerveEquiv A).symm K)).obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ↔ (⊥ : Sieve a) ∈ K a := by
  let e : (nerve A).HomotopyCategory ≌ A :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of A)))
  have h : (emptyCoverSieve ((infinityGrothendieckTopologyNerveEquiv A).symm K)).obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) ↔
      (sieveEquivObjectSieve (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)).symm ⊥ ∈
        (grothendieckTopologyEquivOfEquivalence e).symm K
          (HomotopyCategory.mk (ComposableArrows.mk₀ a : (nerve A) _⦋0⦌)) := Iff.rfl
  rw [h, OrderIso.map_bot, bot_mem_transport_iff]
  exact iff_of_eq (congrArg (fun b ↦ (⊥ : Sieve b) ∈ K b) (counit_obj_mk₀ a))

end Topology

/-! ### Locality tests -/

open LocalEquivalences KanHomotopyCategory in
private theorem isIso_nativePrecomposition_iff_target {X : SSet.{u}} [X.Quasicategory] {z : X _⦋0⦌}
    {w : (Δ[1] : SSet.{u}) ⟶ X}
    (h : IsWeaklyContractible (leftMappingSpace (edgeVertex w 0) z)) :
    IsIso (nativePrecomposition z w) ↔
      IsWeaklyContractible (leftMappingSpace (edgeVertex w 1) z) := by
  let p := leftJoinExtensionsProjection (SSet.const (X := (Δ[0] : SSet.{u})) z)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const (X := (Δ[0] : SSet.{u})) z)
  have h₀ : IsWeaklyContractible
      ((rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ w)).obj) := by
    rw [edgeVertex_δ_one]
    exact (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
      _ z).1 h
  refine (ClosedComplementLocality.isIso_iff_source_contractible
    (nativePrecomposition z w) h₀).trans ?_
  rw [edgeVertex_δ_zero]
  exact (ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace
    _ z).symm

open KanHomotopyCategory in
private theorem isIso_of_isEmpty {A B : KanHomotopyCategory.{u}} (f : A ⟶ B)
    (hB : IsEmpty (B.obj _⦋0⦌)) : IsIso f := by
  obtain ⟨g, rfl⟩ := Quot.mk_surjective f
  have hB' (n : SimplexCategoryᵒᵖ) : IsEmpty (B.obj.obj n) :=
    ⟨fun x ↦ hB.false (B.obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  have hg : IsIso g := by
    refine (NatTrans.isIso_iff_isIso_app g).2 fun n ↦ (isIso_iff_bijective _).2
      ⟨fun x ↦ ((hB' n).false (g.app n x)).elim, fun x ↦ ((hB' n).false x).elim⟩
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse g).2
    (hasSimplicialHomotopyInverse_of_isIso g)

open LocalEquivalences KanHomotopyCategory in
private theorem isIso_nativePrecomposition_of_isEmpty {X : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} {w : (Δ[1] : SSet.{u}) ⟶ X} (h : IsEmpty (X.Edge (edgeVertex w 0) z)) :
    IsIso (nativePrecomposition z w) := by
  apply isIso_of_isEmpty
  rw [edgeVertex_δ_one]
  exact ⟨fun x ↦ h.false (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _ x)⟩

/-! ### Sheaves for a class of maps representing covering sieves -/

section Main

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}
  {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C)}

/-- A `W`-local presheaf has weakly contractible values on the objects covered by the empty
sieve. -/
theorem isWeaklyContractible_kanValue_of_isLocal
    (hbot : ∀ c : C _⦋0⦌, (⊥ : ObjectSieve c) ∈ J.sieves c →
      ∃ w ∈ W, CorrespondsToSieve (⊥ : ObjectSieve c) w)
    {F : (presheaves C) _⦋0⦌} (hF : LocalEquivalences.IsLocal W F) {c : C _⦋0⦌}
    (hc : (⊥ : ObjectSieve c) ∈ J.sieves c) : IsWeaklyContractible (kanValue F c).obj := by
  obtain ⟨w, hw, hR⟩ := hbot c hc
  have h₀ : IsWeaklyContractible (leftMappingSpace (edgeVertex w 0) F) :=
    isWeaklyContractible_leftMappingSpace_of_support _ _ fun d hd ↦ by
      obtain ⟨v, -, hv⟩ := hR.exists_of_nonempty_kanValue d hd
      exact (InfinitySieve.bot_obj _ hv).elim
  have h := (isIso_nativePrecomposition_iff_target h₀).1
    ((LocalEquivalences.isLocal_iff_nativePrecomposition W F).1 hF w hw)
  rw [hR.1] at h
  exact (isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff c F).1 h

omit [C.Quasicategory] in
private theorem isWeaklyContractible_kanValue_ofSieve {S : InfinitySieve C} {c : C _⦋0⦌}
    (hc : S.obj (HomotopyCategory.mk c)) :
    IsWeaklyContractible (kanValue (ofSieve S) c).obj := by
  rw [kanValue_ofSieve, ite_eq_left hc]
  let t : IsTerminal onePointSpace.{u}.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
  have : IsIso (stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj) :=
    isIso_of_isTerminal t stdSimplex.isTerminalObj₀ _
  exact simplicialGeometricWeakEquivalences.of_isIso _

omit [C.Quasicategory] in
/-- The presheaf of a sieve has a point exactly at the objects of the sieve. -/
theorem nonempty_kanValue_ofSieve_iff {S : InfinitySieve C} {c : C _⦋0⦌} :
    Nonempty ((kanValue (ofSieve S) c).obj _⦋0⦌) ↔ S.obj (HomotopyCategory.mk c) := by
  rw [← supportSieve_obj_mk, supportSieve_ofSieve]

/-- The presheaf with value a point on the objects covered by the empty sieve and empty value
elsewhere is `W`-local. -/
theorem isLocal_ofSieve_emptyCoverSieve
    (hW : ∀ w ∈ W, ∃ c : C _⦋0⦌, ∃ R ∈ J.sieves c, CorrespondsToSieve R w) :
    LocalEquivalences.IsLocal W (ofSieve (emptyCoverSieve J)) := by
  rw [LocalEquivalences.isLocal_iff_nativePrecomposition]
  intro w hw
  obtain ⟨c, R, hR, hRw⟩ := hW w hw
  by_cases hc : (⊥ : ObjectSieve c) ∈ J.sieves c
  · refine (isIso_nativePrecomposition_iff_target
      (isWeaklyContractible_leftMappingSpace_of_support _ _ fun d hd ↦ ?_)).2 ?_
    · apply isWeaklyContractible_kanValue_ofSieve
      obtain ⟨e⟩ := (nonempty_kanValue_iff_nonempty_edge _ c).1
        (nonempty_kanValue_ofSieve_iff.2 ((emptyCoverSieve_obj_mk J c).2 hc))
      exact nonempty_kanValue_ofSieve_iff.1 (nonempty_kanValue_of_edge
        (((edgeOfMap w).ofEq rfl hRw.1).comp e) d hd)
    · rw [hRw.1, isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff]
      exact isWeaklyContractible_kanValue_ofSieve ((emptyCoverSieve_obj_mk J c).2 hc)
  · refine isIso_nativePrecomposition_of_isEmpty ⟨fun e ↦ hc ?_⟩
    exact bot_mem_sieves_of_covering hR fun v hv ↦
      (emptyCoverSieve_obj_mk J _).1 (nonempty_kanValue_ofSieve_iff.1
        (nonempty_kanValue_of_edge e _ (hRw.nonempty_kanValue hv)))

/-- **HTT Proposition 6.2.2.18**, for sheaves tested on any class `W` of maps representing
covering sieves of `J` and containing a map which represents the empty sieve on each object covered
by it. A `W`-local presheaf `F` is initial among the `W`-local presheaves exactly when `F(c)` is
weakly contractible if the empty sieve covers `c`, and empty otherwise.

The first condition holds for each `W`-local presheaf
(`isWeaklyContractible_kanValue_of_isLocal`), and the second one makes all mapping spaces out of `F`
contractible. Conversely an initial object maps to the presheaf of
`isLocal_ofSieve_emptyCoverSieve`, so it has no points off the objects covered by the empty
sieve. -/
theorem isInitial_iff_of_correspondsToSieve
    (hW : ∀ w ∈ W, ∃ c : C _⦋0⦌, ∃ R ∈ J.sieves c, CorrespondsToSieve R w)
    (hbot : ∀ c : C _⦋0⦌, (⊥ : ObjectSieve c) ∈ J.sieves c →
      ∃ w ∈ W, CorrespondsToSieve (⊥ : ObjectSieve c) w)
    (F : (fullSubcategory (presheaves C) fun F ↦
      LocalEquivalences.IsLocal W (HomotopyCategory.objEquiv F) : SSet.{u + 1}) _⦋0⦌) :
    IsInitial (fullSubcategory (presheaves C) fun F ↦
      LocalEquivalences.IsLocal W (HomotopyCategory.objEquiv F) : SSet.{u + 1}) F ↔
      (∀ c : C _⦋0⦌, (⊥ : ObjectSieve c) ∈ J.sieves c →
        IsWeaklyContractible (kanValue F.val c).obj) ∧
      ∀ c : C _⦋0⦌, (⊥ : ObjectSieve c) ∉ J.sieves c → IsEmpty ((kanValue F.val c).obj _⦋0⦌) := by
  let P : ObjectProperty (presheaves C).HomotopyCategory := fun F ↦
    LocalEquivalences.IsLocal W (HomotopyCategory.objEquiv F)
  have hP (G : (fullSubcategory (presheaves C) P : SSet.{u + 1}) _⦋0⦌) :
      LocalEquivalences.IsLocal W G.val := (mem_fullSubcategory_obj_zero P G.val).1 G.property
  constructor
  · intro hF
    refine ⟨fun c hc ↦ isWeaklyContractible_kanValue_of_isLocal hbot (hP F) hc, fun c hc ↦ ?_⟩
    let F₀ : (fullSubcategory (presheaves C) P : SSet.{u + 1}) _⦋0⦌ :=
      ⟨ofSieve (emptyCoverSieve J),
        (mem_fullSubcategory_obj_zero P _).2 (isLocal_ofSieve_emptyCoverSieve hW)⟩
    obtain ⟨g, h₁, h₀⟩ := hF.exists_hom F₀
    let e := (Edge.mk g h₁ h₀).map (fullSubcategory (presheaves C) P).ι
    exact ⟨fun x ↦ hc ((emptyCoverSieve_obj_mk J c).1 (nonempty_kanValue_ofSieve_iff.1
      (nonempty_kanValue_of_edge e c ⟨x⟩)))⟩
  · rintro ⟨-, h₂⟩
    refine (isInitial_iff_isWeaklyContractible_leftMappingSpace F).2 fun G ↦ ?_
    have h : IsWeaklyContractible (leftMappingSpace F.val G.val) :=
      isWeaklyContractible_leftMappingSpace_of_support _ _ fun c hc ↦ by
        refine isWeaklyContractible_kanValue_of_isLocal hbot (hP G) (J := J) ?_
        by_contra hc'
        exact not_isEmpty_iff.2 hc (h₂ c hc')
    rw [ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace] at h ⊢
    have := isIso_rightMappingSpaceMap_fullSubcategory_ι P F G
    exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences.of_isIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (fullSubcategory (presheaves C) P).ι F G))).2 h

end Main

/-! ### The sheaves of HTT Definition 6.2.2.6 -/

section Sheaves

variable {C : SSet.{u}} [C.Quasicategory]

/-- The class `S` of HTT Definition 6.2.2.6: the monomorphisms `U ⟶ j(c)` of presheaves which
correspond to a covering sieve on `c`. -/
@[expose] def coveringSubobjectMaps (J : InfinityGrothendieckTopology C) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :=
  {w | IsMonomorphism (edgeOfMap w) ∧
    ∃ c : C _⦋0⦌, ∃ R ∈ J.sieves c, CorrespondsToSieve R w}

/-- **HTT Definition 6.2.2.6.** The ∞-category of sheaves on `C`: the full subcategory of the
presheaves which are local for the monomorphisms corresponding to covering sieves. -/
@[expose] def sheavesOnSite (J : InfinityGrothendieckTopology C) : (presheaves C).Subcomplex :=
  fullSubcategory (presheaves C) fun F ↦
    LocalEquivalences.IsLocal (coveringSubobjectMaps J) (HomotopyCategory.objEquiv F)

/-- A presheaf is a vertex of `sheavesOnSite J` exactly when it is local. -/
theorem mem_sheavesOnSite_iff (J : InfinityGrothendieckTopology C) (F : (presheaves C) _⦋0⦌) :
    F ∈ (sheavesOnSite J).obj (op ⦋0⦌) ↔
      LocalEquivalences.IsLocal (coveringSubobjectMaps J) F :=
  mem_fullSubcategory_obj_zero _ F

omit [C.Quasicategory] in
/-- A presheaf all of whose values are empty is initial. -/
theorem isInitial_presheaves_of_isEmpty {F : (presheaves C) _⦋0⦌}
    (h : ∀ c : C _⦋0⦌, IsEmpty ((kanValue F c).obj _⦋0⦌)) : IsInitial (presheaves C) F :=
  (isInitial_iff_isWeaklyContractible_leftMappingSpace F).2 fun G ↦
    isWeaklyContractible_leftMappingSpace_of_support F G fun c hc ↦
      (not_isEmpty_iff.2 hc (h c)).elim

omit [C.Quasicategory] in
/-- The map from the presheaf with empty values to `j(c)` is a monomorphism and corresponds to
the empty sieve. -/
theorem exists_correspondsToSieve_bot (c : C _⦋0⦌) :
    ∃ w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C,
      IsMonomorphism (edgeOfMap w) ∧ CorrespondsToSieve (⊥ : ObjectSieve c) w := by
  have hE (d : C _⦋0⦌) : IsEmpty ((kanValue (ofSieve (⊥ : InfinitySieve C)) d).obj _⦋0⦌) :=
    not_nonempty_iff.1 fun h ↦ InfinitySieve.bot_obj _ (nonempty_kanValue_ofSieve_iff.1 h)
  obtain ⟨g, h₁, h₀⟩ := (isInitial_presheaves_of_isEmpty hE).exists_hom (printedYonedaVertex c)
  let w := SSet.yonedaEquiv.symm g
  have hw₀ : edgeVertex w 0 = ofSieve (⊥ : InfinitySieve C) := by
    rw [← edge_δ_one, Equiv.apply_symm_apply, h₁]
  have hw₁ : edgeVertex w 1 = printedYonedaVertex c := by
    rw [← edge_δ_zero, Equiv.apply_symm_apply, h₀]
  refine ⟨w, isMonomorphism_of_strictInitial _ fun {z} e ↦ isInitial_presheaves_of_isEmpty
    fun d ↦ not_nonempty_iff.1 fun hd ↦ ?_, hw₁,
    fun v ↦ ⟨fun h ↦ (InfinitySieve.bot_obj _ h).elim, ?_⟩⟩
  · rw [hw₀] at e
    exact not_isEmpty_iff.2 (nonempty_kanValue_of_edge e d hd) (hE d)
  · rintro ⟨σ, h₀, h₁⟩
    have h := nonempty_kanValue_of_triangle h₀ h₁
    rw [hw₀] at h
    exact (not_isEmpty_iff.2 h (hE _)).elim

variable {J : InfinityGrothendieckTopology C}

/-- **HTT Proposition 6.2.2.18.** Let `C'` be the full subcategory of the objects of `C` covered
by the empty sieve. A sheaf `F` is an initial object of the ∞-category of sheaves exactly when
`F(c)` is weakly contractible for `c ∈ C'` and empty for `c ∉ C'`. -/
theorem isInitial_sheavesOnSite_iff (F : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌) :
    IsInitial (sheavesOnSite J : SSet.{u + 1}) F ↔
      (∀ c : C _⦋0⦌, (emptyCoverSieve J).obj (HomotopyCategory.mk c) →
        IsWeaklyContractible (kanValue F.val c).obj) ∧
      ∀ c : C _⦋0⦌, ¬ (emptyCoverSieve J).obj (HomotopyCategory.mk c) →
        IsEmpty ((kanValue F.val c).obj _⦋0⦌) :=
  isInitial_iff_of_correspondsToSieve (J := J) (W := coveringSubobjectMaps J) (fun _ hw ↦ hw.2)
    (fun c hc ↦ by
      obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot c
      exact ⟨w, ⟨hm, c, ⊥, hc, hw⟩, hw⟩) F

/-- The sheaf with value a point on the objects covered by the empty sieve and empty value
elsewhere. -/
@[expose] def emptyCoverSheaf (J : InfinityGrothendieckTopology C) :
    (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌ :=
  ⟨ofSieve (emptyCoverSieve J),
    (mem_sheavesOnSite_iff J _).2 (isLocal_ofSieve_emptyCoverSieve fun _ hw ↦ hw.2)⟩

/-- The ∞-category of sheaves has an initial object, with the values described in
HTT Proposition 6.2.2.18. -/
theorem isInitial_emptyCoverSheaf (J : InfinityGrothendieckTopology C) :
    IsInitial (sheavesOnSite J : SSet.{u + 1}) (emptyCoverSheaf J) :=
  (isInitial_sheavesOnSite_iff _).2 ⟨fun _ hc ↦ isWeaklyContractible_kanValue_ofSieve hc,
    fun _ hc ↦ not_nonempty_iff.1 fun h ↦ hc (nonempty_kanValue_ofSieve_iff.1 h)⟩

end Sheaves

end SiteSheaves

end

end HigherToposTheory
