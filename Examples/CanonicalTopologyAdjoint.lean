module

import all Examples.CanonicalSheafProducts
import all Examples.CanonicalTopologies
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter6.CanonicalTopologyAdjoint
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafHomotopyDimension

/-!
# Adjunctions and the canonical topology: examples

Instances of `HigherToposTheory.Chapter6.CanonicalTopologyAdjoint` (HTT Lemma 6.2.4.3 and
Proposition 6.2.4.6(1)).

- **The Yoneda embedding.** Let `C` be a small ∞-category with pullbacks. The proposition for the
  identity functor of presheaves shows that every presheaf on `C` is a sheaf for the canonical
  topology relative to the Yoneda embedding (`mem_sheavesOnSite_yonedaTopology`). In particular the
  empty sieve covers no object (`bot_notMem_yonedaTopology`), in agreement with the lemma: no
  presheaf `j(c)` is initial.
- **Open sets.** For the topology of open covers of a space, any left adjoint of the inclusion of
  sheaves carries the presheaf represented by the empty open set to an initial sheaf, although this
  presheaf is not initial.
- **A sheafification functor.** If the empty sieve covers every object, then the sheaves are the
  final presheaves, and the inclusion has a left adjoint (`exists_leftAdjoint_of_forall_bot_mem`).
  This applies to the canonical topology relative to the functor `Δ[0] ⟶ Δ[0]`. So the hypotheses
  of the lemma, including the left adjoint, hold together in this case.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories (IsInitial IsFinal arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.CanonicalTopologyAdjoint

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### The canonical topology relative to the Yoneda embedding -/

section Yoneda

variable {C : SSet.{u}} [C.Quasicategory] (hC : IsCartesianFibration (arrowEndpoint C 1))

private theorem presheaves_topos : IsInfinityTopos.{u, u + 1} (presheaves C) :=
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

private theorem isPullbackSquare_yoneda
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (hσ : IsPullbackSquare σ) :
    IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ 𝟙 (presheaves C)) := by
  have h : IsPullbackSquare (C := presheaves C) (σ ≫ printedYonedaEmbedding C) :=
    (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
      (isLimitDiagram_printedYoneda_of_lifted (horn22LeftConeIsoSquare.hom ≫ σ) hσ)
  exact (congrArg IsPullbackSquare (congrArg (σ ≫ ·) (Category.comp_id _))).mpr h

/-- The canonical topology on `C` relative to the Yoneda embedding. -/
def yonedaTopology : InfinityGrothendieckTopology C :=
  smallCanonicalTopology (printedYonedaEmbedding C ≫ 𝟙 (presheaves C)) hC isPullbackSquare_yoneda
    presheaves_topos.smallColimits_universal.1 presheaves_topos.smallColimits_universal.2

/-- Every presheaf is a sheaf for the canonical topology relative to the Yoneda embedding. -/
theorem mem_sheavesOnSite_yonedaTopology (F : (presheaves C) _⦋0⦌) :
    F ∈ (sheavesOnSite (yonedaTopology hC)).obj (op ⦋0⦌) :=
  rightAdjoint_mem_sheavesOnSite (isQuasicategoryLeftAdjoint_of_iso (Iso.refl (presheaves C))) hC
    isPullbackSquare_yoneda _ _ F

/-- The empty sieve covers no object in the canonical topology relative to the Yoneda embedding. -/
theorem bot_notMem_yonedaTopology (c : C _⦋0⦌) :
    (⊥ : ObjectSieve c) ∉ (yonedaTopology hC).sieves c := by
  intro hc
  -- The presheaf with empty values is a sheaf, but its value at `c` would be contractible.
  let E := presheaves.ofSieve (⊥ : InfinitySieve C)
  have hE := (mem_sheavesOnSite_iff _ E).1 (mem_sheavesOnSite_yonedaTopology hC E)
  have h := isWeaklyContractible_kanValue_of_isLocal (fun d hd ↦ by
    obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot d
    exact ⟨w, ⟨hm, d, ⊥, hd, hw⟩, hw⟩) hE hc
  obtain ⟨x⟩ := h.nonempty
  exact InfinitySieve.bot_obj _ (nonempty_kanValue_ofSieve_iff.1 ⟨x⟩)

end Yoneda

/-! ### Open sets of a topological space -/

/-- Any sheafification functor on a topological space carries the presheaf represented by the empty
open set to an initial sheaf. -/
example {T : Type u} [TopologicalSpace T]
    {L : presheaves (nerve (Opens T)) ⟶
      (sheavesOnSite (CanonicalSheafProducts.opensTopology T) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheavesOnSite _).ι) :
    IsInitial (sheavesOnSite (CanonicalSheafProducts.opensTopology T) : SSet.{u + 1})
      (L.app (op ⦋0⦌)
        (printedYonedaVertex (CanonicalSheafProducts.openVertex (⊥ : Opens T)))) :=
  isInitial_leftAdjoint_of_bot_mem
    ((emptyCoverSieve_nerve_iff (Opens.grothendieckTopology T) ⊥).2 fun _ hx ↦ hx.elim) hL

/-! ### Topologies in which the empty sieve covers every object -/

section Contractible

private instance : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
  stdSimplex.obj₀Equiv.injective.subsingleton (β := Fin 1)

private theorem isIso_homMk_pointU {x y : (Δ[0] : SSet.{u}) _⦋0⦌} (e : (Δ[0] : SSet.{u}).Edge x y) :
    IsIso (HomotopyCategory.homMk e) := by
  obtain rfl := Subsingleton.elim x y
  obtain rfl : e = Edge.id x := Edge.ext
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  rw [HomotopyCategory.homMk_id]
  infer_instance

private theorem isInitial_pointU (x : (Δ[0] : SSet.{u}) _⦋0⦌) : IsInitial (Δ[0] : SSet.{u}) x := by
  have h := (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u}))
    (stdSimplex.isTerminalObj₀.from _)).1 (isColimitDiagram_of_isTerminalU
      stdSimplex.isTerminalObj₀ _)
  rwa [Subsingleton.elim (SSet.yonedaEquiv _) x] at h

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

/-- A final presheaf is a sheaf, for every topology. -/
theorem mem_sheavesOnSite_of_isFinal {t : (presheaves C) _⦋0⦌} (ht : IsFinal (presheaves C) t) :
    t ∈ (sheavesOnSite J).obj (op ⦋0⦌) := by
  have : (Δ[0] : SSet.{u + 1}).Quasicategory := inferInstance
  have h := ((isQuasicategoryLeftAdjoint_const_of_isFinal ht).forall_isIso_map_iff_forall_isLocal
    (coveringSubobjectMaps J)).1 (fun _ _ ↦ isIso_homMk_pointU _) (stdSimplex.obj₀Equiv.symm 0)
  have ht' : (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = t := by
    simp [SimplexCategory.const_eq_id]
  rw [ht'] at h
  exact (mem_sheavesOnSite_iff J t).2 h

/-- If the empty sieve covers every object, then the sheaves are the final presheaves. -/
theorem mem_sheavesOnSite_iff_isFinal (hJ : ∀ c : C _⦋0⦌, (⊥ : ObjectSieve c) ∈ J.sieves c)
    (F : (presheaves C) _⦋0⦌) :
    F ∈ (sheavesOnSite J).obj (op ⦋0⦌) ↔ IsFinal (presheaves C) F := by
  refine ⟨fun hF ↦ ?_, mem_sheavesOnSite_of_isFinal⟩
  have : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hI (G : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌) :
      IsInitial (sheavesOnSite J : SSet.{u + 1}) G :=
    (isInitial_sheavesOnSite_iff G).2 ⟨fun c hc ↦ isWeaklyContractible_kanValue_of_isLocal
      (fun d hd ↦ by
        obtain ⟨w, hm, hw⟩ := exists_correspondsToSieve_bot d
        exact ⟨w, ⟨hm, d, ⊥, hd, hw⟩, hw⟩) ((mem_sheavesOnSite_iff _ _).1 G.prop) hc,
      fun c hc ↦ (hc (hJ c)).elim⟩
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves C
  let t' : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌ := ⟨t, mem_sheavesOnSite_of_isFinal ht⟩
  let F' : (sheavesOnSite J : SSet.{u + 1}) _⦋0⦌ := ⟨F, hF⟩
  obtain ⟨h₁⟩ := ((SimplicialMap.isHInitial_iff_isInitial t').2 (hI t')).isInitial_homotopyCategory
  obtain ⟨h₂⟩ := ((SimplicialMap.isHInitial_iff_isInitial F').2 (hI F')).isInitial_homotopyCategory
  have e := (mapHomotopyCategory (sheavesOnSite J).ι).mapIso (h₁.uniqueUpToIso h₂)
  exact (SimplicialMap.isHFinal_iff_isFinal F).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).1
      ((SimplicialMap.isHFinal_iff_isFinal t).2 ht))

/-- If the empty sieve covers every object, then the inclusion of sheaves into presheaves has a left
adjoint, by HTT Example 5.2.7.10. -/
theorem exists_leftAdjoint_of_forall_bot_mem
    (hJ : ∀ c : C _⦋0⦌, (⊥ : ObjectSieve c) ∈ J.sieves c) :
    ∃ L : presheaves C ⟶ (sheavesOnSite J : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheavesOnSite J).ι := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves C
  have h := isReflectiveSubcategory_hFinal_of_exists_isHFinal
    ⟨t, (SimplicialMap.isHFinal_iff_isFinal t).2 ht⟩
  have hP : hFinal (presheaves C) = fun F ↦ LocalEquivalences.IsLocal (coveringSubobjectMaps J)
      (HomotopyCategory.objEquiv F) := by
    funext F
    refine propext (Iff.trans ?_ (mem_sheavesOnSite_iff J _))
    exact (SimplicialMap.isHFinal_iff_isFinal _).trans (mem_sheavesOnSite_iff_isFinal hJ _).symm
  rw [hP] at h
  exact h

/-- **The hypotheses of the lemma hold together.** For the canonical topology on `Δ[0]` relative to
the functor to the terminal ∞-category, sheafification exists, and it carries the representable
presheaf to an initial sheaf. -/
example (c : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ∃ L : presheaves (Δ[0] : SSet.{u}) ⟶
        (sheavesOnSite CanonicalSheafProducts.pointTopology : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheavesOnSite _).ι ∧
        IsInitial (sheavesOnSite CanonicalSheafProducts.pointTopology : SSet.{u + 1})
          (L.app (op ⦋0⦌) (printedYonedaVertex c)) := by
  obtain ⟨L, hL⟩ := exists_leftAdjoint_of_forall_bot_mem
    (J := CanonicalSheafProducts.pointTopology.{u}) fun c ↦
      bot_mem_smallCanonicalTopology _ _ _ _ _ (isInitial_pointU _)
  exact ⟨L, hL, isInitial_leftAdjoint_of_isInitial _ _ _ _ _
    (isInitial_pointU _) hL⟩

end Contractible

end

end HigherToposTheory.Examples.CanonicalTopologyAdjoint
