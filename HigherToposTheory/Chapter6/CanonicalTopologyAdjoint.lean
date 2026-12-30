module

public import HigherToposTheory.Chapter6.LeftExactnessAtRepresentables
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies

/-!
# Adjunctions and the canonical topology

[HTT, Lemma 6.2.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=615) and clause (1) of
[HTT, Proposition 6.2.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=617) (April 2017,
printed pp. 597 and 599). Let `C` be a small ∞-category with finite limits, `X` a semitopos and
`f : C ⟶ X` a left exact functor. Give `C` the canonical topology relative to `f`.

- Lemma 6.2.4.3: if `f c` is initial in `X`, then the sheaf associated to the presheaf represented
  by `c` is initial.
- Proposition 6.2.4.6(1): if `f` is the restriction to `C` of a functor `F` on presheaves with right
  adjoint `G`, then `G` takes values in sheaves.

## Main results

- `SiteSheaves.isInitial_leftAdjoint_of_isInitial`: the lemma, and
  `SiteSheaves.isInitial_leftAdjoint_of_bot_mem`: the same conclusion for any topology in which the
  empty sieve covers `c`.
- `SiteSheaves.rightAdjoint_mem_sheavesOnSite` and `SiteSheaves.exists_rightAdjoint_factorization`:
  clause (1) of the proposition, for objects and for functors.
- `IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_forall_isLocal`: a left adjoint inverts a class
  of arrows exactly when the values of the right adjoint are local for it.
- `IsInfinityTopos.isInitial_leftAdjoint_of_isInitial` and
  `IsInfinityTopos.exists_rightAdjoint_factorization`: the case of an ∞-topos.

## Hypotheses

The Book has no definition of a semitopos. The properties of `X` used here are that small colimits
exist (`hColim`) and are universal (`hUniv`). Universality includes the existence of pullbacks.
Effectiveness of groupoids and presentability are not used. Of `C` only pullbacks are used, and of
`f` only that it preserves them. The sheafification functor is any left adjoint `L` of the inclusion
of sheaves. It exists by HTT Proposition 6.2.2.7
(`isTopologicalReflectiveSubcategory_siteSheaves`), which this file does not use.

## Route

*The lemma.* Let `∅ ⟶ j(c)` be the map from the presheaf with empty values. If the empty sieve
covers `c`, this map is one of those which define sheaves, so `L` inverts it. Since `L` preserves
initial objects, `L (j c)` is initial. This is the printed proof.

*The proposition.* `G x` is local for `w : U ⟶ j(c)` for all `x` exactly when `F w` is an
equivalence. Let `w` be the monomorphism of a covering sieve. By `LeftExactnessAtRepresentables` the
functor `F` preserves the pullback of `w` with itself, so `F w` is a monomorphism. The morphisms
`f g` with `g` in the sieve factor through it. The criterion with subobjects for canonical coverings
(`isCanonicalCovering_liftedSieve_iff`) shows that `F w` is an equivalence. HTT writes `U` as the
colimit of the Čech nerve of a family generating the sieve and compares its image under `F` with a
Čech nerve in `X`. That argument also rests on the pullbacks over `j(c)` which `F` preserves.

Private declarations of the files under `import all` are used for the mapping objects of an
adjunction and for presheaves.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Adjunctions and local objects -/

open LocalEquivalences in
/-- Let `F` be left adjoint to `G`. Then `F` carries every arrow of `S` to an equivalence exactly
when all objects in the image of `G` are `S`-local. -/
theorem IsQuasicategoryLeftAdjoint.forall_isIso_map_iff_forall_isLocal {P D : SSet.{u}}
    [P.Quasicategory] [D.Quasicategory] {F : P ⟶ D} {G : D ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint F G) (S : Set ((Δ[1] : SSet.{u}) ⟶ P)) :
    (∀ w ∈ S, IsIso (homMk ((edgeOfMap w).map F))) ↔
      ∀ y : D _⦋0⦌, IsLocal S (G.app (op ⦋0⦌) y) := by
  have key (z : P _⦋0⦌) (w : (Δ[1] : SSet.{u}) ⟶ P) :
      IsIso (nativePrecomposition z w) ↔ IsIso (homotopyHomPrecompose
        (homotopyEnrichmentEdge (edgeOfMap w)) (SimplicialMap.homotopyEnrichmentVertex P z)) := by
    rw [isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight, ← homotopyEnrichmentEdge_raw]
    exact Iff.rfl
  constructor
  · intro h y
    refine (isLocal_iff_nativePrecomposition _ _).2 fun w hw ↦ (key _ w).2 ?_
    exact (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint adj _).1 (h w hw) y
  · intro h w hw
    refine (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint adj _).2 fun y ↦ ?_
    exact (key _ w).1 ((isLocal_iff_nativePrecomposition _ _).1 (h y) w hw)

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### HTT Lemma 6.2.4.3 -/

section Initial

variable {J : InfinityGrothendieckTopology C}

private theorem isInitial_app_of_isInitial {P D : SSet.{u}} {F : P ⟶ D} {G : D ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint F G) {x : P _⦋0⦌} (hx : IsInitial P x) :
    IsInitial D (F.app (op ⦋0⦌) x) := by
  have hK := initialIsInitial (C := SSet.{u})
  let i := simplicialJoinLeftUnitIso hK (Δ[0] : SSet.{u})
  have ht : simplicialJoinInr _ (Δ[0] : SSet.{u}) ≫ i.inv ≫ SSet.const x = SSet.const x := by
    rw [← simplicialJoinLeftUnitIso_hom hK, Iso.hom_inv_id_assoc]
  have h := (isColimitDiagram_iff_isInitial_of_isInitial hK (i.inv ≫ SSet.const x)).2
    (by rwa [ht, SSet.yonedaEquiv_const])
  have h' := (isColimitDiagram_iff_isInitial_of_isInitial hK _).1 (adj.isColimitDiagram_comp _ h)
  rwa [← Category.assoc, ht, SSet.const_comp, SSet.yonedaEquiv_const] at h'

private theorem isInitial_of_iso {A : SSet.{u}} [A.Quasicategory] {x y : A _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) (hx : IsInitial A x) : IsInitial A y :=
  (SimplicialMap.isHInitial_iff_isInitial y).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1
      ((SimplicialMap.isHInitial_iff_isInitial x).2 hx))

/-- If the empty sieve covers `c`, then every left adjoint `L` of the inclusion of sheaves into
presheaves carries the presheaf represented by `c` to an initial sheaf. -/
theorem isInitial_leftAdjoint_of_bot_mem {c : C _⦋0⦌} (hc : (⊥ : ObjectSieve c) ∈ J.sieves c)
    {L : presheaves C ⟶ (sheavesOnSite J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheavesOnSite J).ι) :
    IsInitial (sheavesOnSite J : SSet.{u + 1}) (L.app (op ⦋0⦌) (printedYonedaVertex c)) := by
  have : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot c
  have hiso := (hL.forall_isIso_map_iff_forall_isLocal (coveringSubobjectMaps J)).2
    (fun F ↦ (mem_sheavesOnSite_iff J _).1 F.property) w ⟨hm, c, ⊥, hc, hw⟩
  have h₀ : IsInitial (presheaves C) (edgeVertex w 0) := by
    refine isInitial_presheaves_of_isEmpty fun d ↦ not_nonempty_iff.1 fun hd ↦ ?_
    obtain ⟨v, -, hv⟩ := hw.exists_of_nonempty_kanValue d hd
    exact InfinitySieve.bot_obj _ hv
  have h₁ := isInitial_of_iso (asIso (homMk ((edgeOfMap w).map L)))
    (isInitial_app_of_isInitial hL h₀)
  rwa [hw.1] at h₁

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Lemma 6.2.4.3.** Let `C` be a small ∞-category with pullbacks, `X` an ∞-category in which
small colimits exist and are universal, and `f` a functor from `C` to `X` which preserves pullbacks.
Give `C` the canonical topology relative to `f`, and let `L` be a left adjoint of the inclusion of
sheaves into presheaves. If `f c` is an initial object of `X`, then `L` carries the presheaf
represented by `c` to an initial object of the ∞-category of sheaves. -/
theorem isInitial_leftAdjoint_of_isInitial (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ X)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ f))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v) {c : C _⦋0⦌}
    (hc : IsInitial X (f.app (op ⦋0⦌) (ULift.up c)))
    {L : presheaves C ⟶ (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim) :
      SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim)).ι) :
    IsInitial (sheavesOnSite (smallCanonicalTopology f hC hf hUniv hColim) : SSet.{u + 1})
      (L.app (op ⦋0⦌) (printedYonedaVertex c)) :=
  isInitial_leftAdjoint_of_bot_mem (bot_mem_smallCanonicalTopology f hC hf hUniv hColim hc) hL

end Initial

/-! ### HTT Proposition 6.2.4.6(1) -/

section RightAdjoint

omit [C.Quasicategory] in
private theorem exists_comp_eq_of_edge_eq {c x y : C _⦋0⦌} {U : (presheaves C) _⦋0⦌}
    {w : HomotopyCategory.mk U ⟶ HomotopyCategory.mk (printedYonedaVertex c)} {g : C.Edge x c}
    {g' : C.Edge y c} (h : g.edge = g'.edge) (hg : ∃ k, k ≫ w = homMk (yonedaEdge g)) :
    ∃ k, k ≫ w = homMk (yonedaEdge g') := by
  obtain rfl : x = y := by rw [← g.src_eq, h, g'.src_eq]
  obtain rfl := Edge.ext h
  exact hg

omit [C.Quasicategory] in
private theorem arrows_of_edge_eq {c x y : C _⦋0⦌} {S : Sieve (HomotopyCategory.mk c)}
    {g : C.Edge x c} {g' : C.Edge y c} (h : g.edge = g'.edge) (hg : S.arrows (homMk g)) :
    S.arrows (homMk g') := by
  obtain rfl : x = y := by rw [← g.src_eq, h, g'.src_eq]
  obtain rfl := Edge.ext h
  exact hg

private theorem CorrespondsToSieve.exists_comp_eq {c : C _⦋0⦌} {U : (presheaves C) _⦋0⦌}
    {w : (presheaves C).Edge U (printedYonedaVertex c)} {R : ObjectSieve c}
    (h : CorrespondsToSieve R (SSet.yonedaEquiv.symm w.edge)) {y : C _⦋0⦌} (g : C.Edge y c)
    (hg : ((sieveEquivObjectSieve c).symm R).arrows (homMk g)) :
    ∃ k, k ≫ homMk w = homMk (yonedaEdge g) := by
  let v := overcategoryVertex g
  have hv := overVertexEdgeStruct_overcategoryVertex g
  have hR : R.obj (HomotopyCategory.mk v) := by
    rw [← (sieveEquivObjectSieve c).apply_symm_apply R, sieveEquivObjectSieve_apply_obj,
      overHomotopyFunctor_obj_mk]
    exact arrows_of_edge_eq hv.symm hg
  have hv' : SSet.yonedaEquiv.symm (yonedaEdge (overVertexEdgeStruct c v)).edge =
      yonedaArrow (overVertexEdge c v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨σ, h₀, h₁⟩ := (h.2 v).1 hR
  rw [← hv'] at h₁
  refine exists_comp_eq_of_edge_eq hv ?_
  have hs : edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 0 =
      edgeVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) 0 := by
    refine congrArg (σ.app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.injective ?_)
    ext i
    fin_cases i
    rfl
  have ht : edgeVertex (stdSimplex.δ (2 : Fin 3) ≫ σ) 1 =
      edgeVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) 0 := by
    refine congrArg (σ.app (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.injective ?_)
    ext i
    fin_cases i
    rfl
  let k : (presheaves C).Edge (printedYonedaVertex _) U :=
    (edgeOfMap (stdSimplex.δ (2 : Fin 3) ≫ σ)).ofEq
      (hs.trans (by rw [h₁, ← edge_δ_one, Equiv.apply_symm_apply, Edge.src_eq]))
      (ht.trans (by rw [h₀, ← edge_δ_one, Equiv.apply_symm_apply, Edge.src_eq]))
  refine ⟨homMk k, HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

private theorem isIso_map_of_ofEq {A D : SSet.{u}} {x y x' y' : A _⦋0⦌} {e : A.Edge x y}
    (hx : x = x') (hy : y = y') {F : A ⟶ D} (h : IsIso (homMk ((e.ofEq hx hy).map F))) :
    IsIso (homMk (e.map F)) := by
  subst hx hy
  exact h

private theorem isMonomorphism_ofEq {A : SSet.{u}} [A.Quasicategory] {x y x' y' : A _⦋0⦌}
    {e : A.Edge x y} (hx : x = x') (hy : y = y') (h : IsMonomorphism e) :
    IsMonomorphism (e.ofEq hx hy) := by
  subst hx hy
  exact h

omit [C.Quasicategory] in
private theorem isCartesianFibration_arrowEndpoint_presheaves :
    IsCartesianFibration (arrowEndpoint (presheaves C) 1) := by
  have : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦ Countable.toSmall _
  exact (presheaves_universal (C := C) Δ[0]).1

variable {X : SSet.{u + 1}} [X.Quasicategory] {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

/-- **HTT Proposition 6.2.4.6(1), for objects.** Let `F` be a functor from presheaves on `C` to `X`
with right adjoint `G`, whose composite `f` with the Yoneda embedding preserves pullbacks. Then
`G x` is a sheaf for the canonical topology relative to `f`, for every object `x` of `X`. -/
theorem rightAdjoint_mem_sheavesOnSite (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v) (x : X _⦋0⦌) :
    G.app (op ⦋0⦌) x ∈ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf
      hUniv hColim)).obj (op ⦋0⦌) := by
  rw [mem_sheavesOnSite_iff]
  refine (adj.forall_isIso_map_iff_forall_isLocal _).1 (fun w hw ↦ ?_) x
  obtain ⟨hm, c, R, hR, hRw⟩ := hw
  refine isIso_map_of_ofEq rfl hRw.1 ?_
  let w' : (presheaves C).Edge (edgeVertex w 0) (printedYonedaVertex c) :=
    (edgeOfMap w).ofEq rfl hRw.1
  have hw' : SSet.yonedaEquiv.symm w'.edge = w := Equiv.symm_apply_apply _ _
  rw [← hw'] at hRw
  -- `F` carries the monomorphism `w'` to a monomorphism.
  have hm' : IsMonomorphism (w'.map F) :=
    (preservesPullbacksOver_of_printedYoneda hC hUniv hColim
      (fun K _ t ht ↦ adj.isColimitDiagram_comp t ht) hf w' w').isMonomorphism_map
        isCartesianFibration_arrowEndpoint_presheaves (isMonomorphism_ofEq _ _ hm)
  -- The images of the morphisms of the covering sieve factor through it.
  refine (isCanonicalCovering_liftedSieve_iff _ hUniv hColim _).1
    ((mem_smallCanonicalTopology_iff _ hC hf hUniv hColim R).1 hR) ⟨_, w'.map F, hm'⟩
      fun y g hg ↦ ?_
  obtain ⟨k, hk⟩ := hRw.exists_comp_eq g hg
  refine ⟨(mapHomotopyCategory F).map k, ?_⟩
  have := congrArg (mapHomotopyCategory F).map hk
  rw [Functor.map_comp] at this
  exact this

/-- **HTT Proposition 6.2.4.6(1).** Let `C` be a small ∞-category with pullbacks, `X` an ∞-category
in which small colimits exist and are universal, and `F` a functor from presheaves on `C` to `X`
with right adjoint `G`. If the composite `f` of `F` with the Yoneda embedding preserves pullbacks,
then `G` factors through the sheaves for the canonical topology on `C` relative to `f`. -/
theorem exists_rightAdjoint_factorization (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v) :
    ∃ G' : X ⟶ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv
      hColim) : SSet.{u + 1}), G' ≫ (sheavesOnSite _).ι = G :=
  ⟨Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ G fun x ↦
    (mem_sheavesOnSite_iff _ _).1 (rightAdjoint_mem_sheavesOnSite adj hC hf hUniv hColim x)),
      Subcomplex.lift_ι _ _⟩

end RightAdjoint

end SiteSheaves

/-! ### The case of an ∞-topos -/

namespace IsInfinityTopos

open SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]

/-- **HTT Lemma 6.2.4.3 for an ∞-topos.** Let `f` be a left exact functor from a small ∞-category
`C` with pullbacks to an ∞-topos. If `f c` is initial, then every left adjoint of the inclusion of
the sheaves for the canonical topology carries the presheaf represented by `c` to an initial
sheaf. -/
theorem isInitial_leftAdjoint_of_isInitial (hX : IsInfinityTopos.{u, u + 1} X)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ X) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : IsLeftExact f) {c : C _⦋0⦌} (hc : IsInitial X (f.app (op ⦋0⦌) (ULift.up c)))
    {L : presheaves C ⟶ (sheavesOnSite (smallCanonicalTopology f hC hf.isPullbackSquare_comp
      hX.smallColimits_universal.1 hX.smallColimits_universal.2) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheavesOnSite _).ι) :
    IsInitial (sheavesOnSite _ : SSet.{u + 1}) (L.app (op ⦋0⦌) (printedYonedaVertex c)) :=
  SiteSheaves.isInitial_leftAdjoint_of_isInitial f hC _ _ _ hc hL

/-- **HTT Proposition 6.2.4.6(1) for an ∞-topos.** Let `F` be a functor from presheaves on a small
∞-category `C` with pullbacks to an ∞-topos, with right adjoint `G`. If the composite of `F` with
the Yoneda embedding is left exact, then `G` factors through the sheaves for the canonical
topology. -/
theorem exists_rightAdjoint_factorization (hX : IsInfinityTopos.{u, u + 1} X)
    {F : presheaves C ⟶ X} {G : X ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : IsLeftExact (printedYonedaEmbedding C ≫ F)) :
    ∃ G' : X ⟶ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC
      hf.isPullbackSquare_comp hX.smallColimits_universal.1 hX.smallColimits_universal.2) :
        SSet.{u + 1}), G' ≫ (sheavesOnSite _).ι = G :=
  SiteSheaves.exists_rightAdjoint_factorization adj hC _ _ _

end IsInfinityTopos

end

end HigherToposTheory
