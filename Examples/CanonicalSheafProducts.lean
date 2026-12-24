module

import all Examples.CanonicalTopologies
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.InitialSheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.CanonicalSheafProducts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.CategoryTheory.Sites.Spaces

/-!
# Sheaves and coproducts: examples

Instances of `HigherToposTheory.Chapter6.CanonicalSheafProducts` (HTT Lemma 6.2.4.4).

- `isProductDiagram_iSup_of_disjoint`: for the topology of open covers on the open sets of a space,
  the value of a sheaf at a union of pairwise disjoint open sets is the product of its values. On
  the discrete space with two points this computes the global sections. Here the core theorem
  `SiteSheaves.isLimitDiagram_of_disjoint_covering` is used. The lemma itself does not apply to the
  inclusion of the open sets in a locale, since coproducts in a locale are joins, which are not
  disjoint: an open set is the coproduct of two copies of itself.
- `isWeaklyContractible_kanValue_empty` is the case of the empty family.
  `exists_sheaf_trivial_isEmpty` shows that this case fails for the trivial topology, which is
  coarser. So the covering condition is needed.
- The lemma is instantiated for the functor from the lift of `Δ[0]` to `Δ[0]`, which satisfies all
  of its hypotheses.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.CanonicalSheafProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Nerves of complete lattices -/

/-- In the nerve of a complete lattice every diagram has a limit, the infimum of its values. -/
private theorem exists_isInfinityLimit_nerve {P : Type u} [CompleteLattice P] {K : SSet.{u}}
    (p : K ⟶ nerve P) : ∃ c, IsInfinityLimit p c := by
  let g : P := sInf (Set.range (posetNerveEval p))
  let f := (nervePosetJoinHomEquiv (Δ[0] : SSet.{u}) K P).symm
    ⟨(SSet.const (ComposableArrows.mk₀ g : (nerve P) _⦋0⦌), p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
  have hf : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f = p :=
    nervePosetJoinHomEquiv_symm_inr _
  have hapex : leftConeApex f = g := by
    have h := nervePosetJoinHomEquiv_symm_inl (K := (Δ[0] : SSet.{u})) (L := K) (U := P)
      ⟨(SSet.const (ComposableArrows.mk₀ g : (nerve P) _⦋0⦌), p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
    exact congrArg nerveEquiv (congrArg (fun h ↦ h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨f, hf⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply, isLimitDiagram_nerve_iff, hf,
    hapex]
  exact isGLB_sInf _

/-- The nerve of a complete lattice has pullbacks. -/
private theorem isCartesianFibration_arrowEndpoint_nerve (P : Type u) [CompleteLattice P] :
    IsCartesianFibration (arrowEndpoint (nerve P) 1) :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ exists_isInfinityLimit_nerve p

/-- Every morphism of the nerve of a complete lattice is a monomorphism. -/
private theorem isMonomorphism_nerve {P : Type u} [CompleteLattice P] {x y : (nerve P) _⦋0⦌}
    (e : (nerve P).Edge x y) : IsMonomorphism e := by
  refine (presheaves.selfPullbackCone_limit_iff e (exists_isInfinityLimit_nerve _)).1 ?_
  let f : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ nerve P := selfPullbackCone e
  have hapex : leftConeApex f = nerveEquiv x := by
    have h := congr_arg SSet.yonedaEquiv (simplicialOvercategoryProjection_homEquiv (cospanDiag e)
      (SSet.yonedaEquiv.symm (selfPullbackVertex e)))
    rw [← simplicialOvercategoryVertexEquiv_apply_val, selfPullbackVertex, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    have h₀ : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [leftConeApex, ← h₀]
    exact congrArg nerveEquiv (h.symm.trans (selfPullbackVertex_projection e))
  have hf : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ f = cospanDiag e :=
    simplicialJoinInr_selfPullbackCone e
  have hx : nerveEquiv x ∈ Set.range
      (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ f)) := by
    refine ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂), ?_⟩
    rw [hf, posetNerveEval, ← SSet.yonedaEquiv_comp,
      Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact congrArg nerveEquiv e.src_eq
  rw [isLimitDiagram_nerve_iff]
  refine ⟨?_, fun b hb ↦ (hb hx).trans_eq hapex.symm⟩
  rintro _ ⟨k, rfl⟩
  exact (nervePosetJoinHomEquiv _ _ _ f).2 _ k

/-- The nerve of the lift of a partial order is the lift of its nerve. -/
private def liftNerveIso (P : Type u) [PartialOrder P] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ≅ nerve (ULift.{u + 1} P) :=
  let U : P ⥤ ULift.{u + 1} P := Monotone.functor (f := ULift.up) fun _ _ h ↦ h
  let D : ULift.{u + 1} P ⥤ P := Monotone.functor (f := ULift.down) fun _ _ h ↦ h
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun a ↦ (a.down : ComposableArrows P _) ⋙ U
      invFun := fun b ↦ ULift.up ((b : ComposableArrows (ULift.{u + 1} P) _) ⋙ D)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) fun _ ↦ rfl

/-- Every morphism of the nerve of a complete lattice remains a monomorphism in the next
universe. -/
private theorem isMonomorphism_uliftEdge_nerve {P : Type u} [CompleteLattice P]
    {x y : (nerve P) _⦋0⦌} (e : (nerve P).Edge x y) :
    have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P)).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
    IsMonomorphism (uliftEdge e) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have he := SimplicialMap.IsCategoricalEquivalence.of_isIso (liftNerveIso P).hom
  refine isMonomorphism_of_map (F := (liftNerveIso P).hom)
    (isCartesianFibration_arrowEndpoint_lift (isCartesianFibration_arrowEndpoint_nerve P))
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1 he).1 (fun σ hσ ↦ ?_)
    (isMonomorphism_nerve _)
  exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence he
    (horn22LeftConeIsoSquare.hom ≫ σ)).2 hσ

/-! ### Sheaves on a topological space -/

/-- The topology of open covers on the nerve of the poset of open sets. -/
abbrev opensTopology (T : Type u) [TopologicalSpace T] :
    InfinityGrothendieckTopology (nerve (Opens T)) :=
  (infinityGrothendieckTopologyNerveEquiv (Opens T)).symm (Opens.grothendieckTopology T)

/-- An open set, as an object of the nerve. -/
abbrev openVertex {T : Type u} [TopologicalSpace T] (U : Opens T) : (nerve (Opens T)) _⦋0⦌ :=
  ComposableArrows.mk₀ U

/-- A sieve on `U` containing open sets with union `U` covers `U`. -/
private theorem mem_opensTopology {T : Type u} [TopologicalSpace T] {U : Opens T}
    (S : Sieve (HomotopyCategory.mk (openVertex U)))
    (h : ∀ x ∈ U, ∃ (V : Opens T) (g : (nerve (Opens T)).Edge (openVertex V) (openVertex U)),
      x ∈ V ∧ S.arrows (homMk g)) :
    sieveEquivObjectSieve _ S ∈ (opensTopology T).sieves (openVertex U) := by
  let e : (nerve (Opens T)).HomotopyCategory ≌ Opens T :=
    Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of (Opens T))))
  have hobj (V : Opens T) : e.functor.obj (HomotopyCategory.mk (openVertex V)) = V :=
    counit_obj_mk₀ V
  suffices S ∈ (grothendieckTopologyEquivOfEquivalence e).symm (Opens.grothendieckTopology T)
      (HomotopyCategory.mk (openVertex U)) by
    change (sieveEquivObjectSieve _).symm (sieveEquivObjectSieve _ S) ∈
      (grothendieckTopologyEquivOfEquivalence e).symm (Opens.grothendieckTopology T) _
    rwa [OrderIso.symm_apply_apply]
  change Sieve.functorPullback e.inverse (S.pullback (e.unitInv.app _)) ∈
    Opens.grothendieckTopology T _
  intro x hx
  obtain ⟨V, g, hxV, hg⟩ := h x ((hobj U) ▸ hx)
  refine ⟨e.functor.obj (HomotopyCategory.mk (openVertex V)), e.functor.map (homMk g), ?_,
    (hobj V).symm ▸ hxV⟩
  have := S.downward_closed hg (e.unitInv.app (HomotopyCategory.mk (openVertex V)))
  have h' : e.unitInv.app (HomotopyCategory.mk (openVertex V)) ≫ homMk g =
      e.inverse.map (e.functor.map (homMk g)) ≫
        e.unitInv.app (HomotopyCategory.mk (openVertex U)) :=
    (e.unitInv.naturality (homMk g)).symm
  exact (iff_of_eq (congrArg (fun k ↦ S.arrows k) h')).1 this

/-- The morphism of the nerve given by the inclusion of an open set in a union. -/
abbrev iSupEdge {T : Type u} [TopologicalSpace T] {A : Type (u + 1)} (V : A → Opens T) (a : A) :
    (nerve (Opens T)).Edge (openVertex (V a)) (openVertex (⨆ a, V a)) :=
  nerve.edgeMk (homOfLE (le_iSup V a))

/-- **Sheaves on a topological space.** Let `V a` be pairwise disjoint open sets of `T`, indexed by
a small type. Then the value of a sheaf at their union is the product of its values at the
`V a`. -/
theorem isProductDiagram_iSup_of_disjoint {T : Type u} [TopologicalSpace T] {A : Type (u + 1)}
    [Small.{u} A] (V : A → Opens T) (hV : Pairwise fun a b ↦ V a ⊓ V b = ⊥)
    {F : (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens T)).op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈ (sheavesOnSite (opensTopology T)).obj (op ⦋0⦌)) :
    IsProductDiagram (familyValueCone (iSupEdge V) F) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (Opens T))).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  refine (isLimitDiagram_iff_of_iso (discreteNerveOpIso A).symm _).1
    (isLimitDiagram_of_disjoint_covering (isCartesianFibration_arrowEndpoint_lift
      (isCartesianFibration_arrowEndpoint_nerve _)) (iSupEdge V) _
        (yonedaEquiv_simplicialJoinInr_comp_edgeFamilyCone _)
        (fun a ↦ joinConeLeg_edgeFamilyCone_edge _ a) (fun S hS ↦ ?_) (fun a b hab d p r _ ↦ ?_)
          (fun a ↦ isMonomorphism_uliftEdge_nerve (iSupEdge V a))
            ((mem_sheavesOnSite_iff _ _).1 hF))
  · refine mem_opensTopology S fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
    exact ⟨V a, iSupEdge V a, ha, hS a⟩
  · obtain ⟨W, rfl⟩ := ComposableArrows.mk₀_surjective d
    have hW : W ≤ V a ⊓ V b := le_inf (leOfHom (nerve.homEquiv p)) (leOfHom (nerve.homEquiv r))
    exact (emptyCoverSieve_nerve_iff (Opens.grothendieckTopology T) W).2
      fun x hx ↦ ((hV hab).le (hW hx)).elim

/-- On the discrete space with two points, the global sections of a sheaf are the product of its
values at the two points. -/
example {F : (SSet.uliftFunctor.{1, 0}).obj (nerve (Opens Bool)).op ⟶ spaces.{0}}
    (hF : functionSpaceVertexEquiv _ _ F ∈ (sheavesOnSite (opensTopology Bool)).obj (op ⦋0⦌)) :
    (⨆ b : ULift.{1} Bool, (⟨{b.down}, isOpen_discrete _⟩ : Opens Bool)) = ⊤ ∧
      IsProductDiagram (familyValueCone (iSupEdge fun b : ULift.{1} Bool ↦
        (⟨{b.down}, isOpen_discrete _⟩ : Opens Bool)) F) := by
  refine ⟨?_, isProductDiagram_iSup_of_disjoint _ (fun a b hab ↦ ?_) hF⟩
  · exact top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨⟨x⟩, rfl⟩
  · exact Opens.ext (Set.singleton_inter_eq_empty.2 fun h ↦ hab (ULift.down_injective h))

/-- The empty open set is the union of the empty family. For the topology of open covers the value
of a sheaf there is contractible. -/
theorem isWeaklyContractible_kanValue_empty {T : Type u} [TopologicalSpace T]
    (F : (sheavesOnSite (opensTopology T) : SSet.{u + 1}) _⦋0⦌) :
    IsWeaklyContractible (presheaves.kanValue F.val (openVertex (⊥ : Opens T))).obj :=
  isWeaklyContractible_kanValue_of_isLocal (fun d hd ↦ by
    obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot d
    exact ⟨w, ⟨hm, d, ⊥, hd, hw⟩, hw⟩) ((mem_sheavesOnSite_iff _ _).1 F.prop)
      ((emptyCoverSieve_nerve_iff (Opens.grothendieckTopology T) ⊥).2 fun _ hx ↦ hx.elim)

/-- **A coarser topology does not suffice.** For the trivial topology there is a sheaf whose value
at the empty open set is empty, so it does not carry the empty family to a product. -/
theorem exists_sheaf_trivial_isEmpty (T : Type u) [TopologicalSpace T] :
    ∃ F : (sheavesOnSite (trivialInfinityGrothendieckTopology (nerve (Opens T))) :
        SSet.{u + 1}) _⦋0⦌,
      IsEmpty ((presheaves.kanValue F.val (openVertex (⊥ : Opens T))).obj _⦋0⦌) := by
  refine ⟨emptyCoverSheaf _, not_nonempty_iff.1 fun h ↦ ?_⟩
  have hbot : (⊥ : ObjectSieve (openVertex (⊥ : Opens T))) = ⊤ := nonempty_kanValue_ofSieve_iff.1 h
  exact InfinitySieve.bot_obj (HomotopyCategory.mk (overcategoryVertex (SSet.Edge.id _)))
    (hbot ▸ InfinitySieve.top_obj _)

/-! ### The lemma for the terminal ∞-category -/

/-- Every cone into a terminal simplicial set is a limit diagram. -/
private theorem isPullbackSquare_point (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[0]) :
    IsPullbackSquare σ := by
  refine (isPullbackSquare_iff_isPushoutSquare_op σ).2 (isColimitDiagram_of_isTerminalU ?_ _)
  exact stdSimplex.isTerminalObj₀.isTerminalObj SSet.opFunctor.{u} _

/-- The lift of `Δ[0]` to the next universe is terminal. -/
private def isTerminalLiftPoint : IsTerminal ((SSet.uliftFunctor.{u + 1, u}).obj Δ[0]) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ { app := fun _ ↦ TypeCat.ofHom fun _ ↦ ULift.up (stdSimplex.const 0 0 _) })
    fun Y f ↦ by
      ext n y
      exact ULift.down_injective (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- The functor from the lift of `Δ[0]` to `Δ[0]`. -/
private abbrev pointFunctor : (SSet.uliftFunctor.{u + 1, u}).obj Δ[0] ⟶ (Δ[0] : SSet.{u + 1}) :=
  stdSimplex.isTerminalObj₀.from _

/-- The canonical topology on `Δ[0]` relative to `pointFunctor`. -/
private def pointTopology : InfinityGrothendieckTopology (Δ[0] : SSet.{u}) :=
  smallCanonicalTopology pointFunctor (hasUniversalColimitsOfShape_pointU Δ[0]).1
    (fun _ _ ↦ isPullbackSquare_point _) (fun _ _ ↦ hasUniversalColimitsOfShape_pointU _)
    (fun _ _ ↦ exists_isInfinityColimit_pointU)

/-- All hypotheses of HTT Lemma 6.2.4.4 hold for `pointFunctor`. The object is the coproduct of two
copies of itself, so the value of a sheaf for the canonical topology is the product of two copies
of itself. -/
example (x : (Δ[0] : SSet.{u}) _⦋0⦌)
    {F : (SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}).op ⟶ spaces.{u}}
    (hF : functionSpaceVertexEquiv _ _ F ∈ (sheavesOnSite pointTopology).obj (op ⦋0⦌)) :
    IsProductDiagram (familyValueCone (fun _ : ULift.{u + 1} Bool ↦ SSet.Edge.id x) F) :=
  have : IsIso pointFunctor.{u} :=
    isIso_of_isTerminal isTerminalLiftPoint stdSimplex.isTerminalObj₀ _
  isProductDiagram_familyValueCone pointFunctor _ _ _ _ _
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso pointFunctor)).1
        (fun _ _ _ ↦ isPullbackSquare_point _)
          (isColimitDiagram_of_isTerminalU stdSimplex.isTerminalObj₀ _) hF

end

end HigherToposTheory.Examples.CanonicalSheafProducts
