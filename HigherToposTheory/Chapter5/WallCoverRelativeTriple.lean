module

public import HigherToposTheory.Chapter5.CokernelTriple
public import HigherToposTheory.Chapter5.SimplicialCoverShortExact

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# The relative triple of normalized cover chains

For nested simplicial inclusions over `BG`, take the actual normalized cover chains over
`ℤ[G]` and quotient by the indicated source in each pair. This is the triple used in
the cell-attachment argument for the Wall finiteness obstruction (HTT Remark 5.4.1.6).
-/

public section

open CategoryTheory Category Limits HomologicalComplex

universe u w

namespace HigherToposTheory

noncomputable section

variable {G : Type u} [Group G] {A B D : SSet.{u}}
    (i : A ⟶ B) (j : B ⟶ D) (α : D ⟶ BG G)

/-- Restriction of the classifying map along successive simplicial maps agrees with
the normalized chain map of their composite. -/
theorem coverNormalizedChainComplexMap_comp :
    coverNormalizedChainComplexMap (i ≫ j) α =
      coverNormalizedChainComplexMap i (j ≫ α) ≫ coverNormalizedChainComplexMap j α := by
  let F := SSet.normalizedChainComplexFunctorObj coeffInt.{u}
  have h : F.map (simplicialCover.map (i ≫ j) α) =
      F.map (simplicialCover.map i (j ≫ α)) ≫ F.map (simplicialCover.map j α) := by
    rw [simplicialCover.map_comp, Functor.map_comp]
  ext k x
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h k) x

private abbrev innerMap := coverNormalizedChainComplexMap i (j ≫ α)
private abbrev outerMap := coverNormalizedChainComplexMap j α
private abbrev fullMap := coverNormalizedChainComplexMap (i ≫ j) α

/-- The actual normalized relative chain complexes of `(B,A)`, `(D,A)` and `(D,B)`,
with the maps induced by the squares of the simplicial inclusions over `BG`. -/
abbrev coverNormalizedTriple : ShortComplex (ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) :=
  let inner := coverNormalizedChainComplexMap i (j ≫ α)
  let outer := coverNormalizedChainComplexMap j α
  let full := coverNormalizedChainComplexMap (i ≫ j) α
  have hcomp : full = inner ≫ outer := coverNormalizedChainComplexMap_comp i j α
  ShortComplex.mk
    (cokernel.map inner full (𝟙 _) outer (by rw [id_comp, hcomp]))
    (cokernel.map full outer inner (𝟙 _) (by rw [comp_id, hcomp]))
    (by
      apply (cancel_epi (cokernel.π inner)).1
      simp)

@[reassoc (attr := simp)]
theorem cokernelπ_coverNormalizedTriple_f :
    cokernel.π (coverNormalizedChainComplexMap i (j ≫ α)) ≫ (coverNormalizedTriple i j α).f =
      coverNormalizedChainComplexMap j α ≫ cokernel.π (coverNormalizedChainComplexMap (i ≫ j) α) :=
  cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
theorem cokernelπ_coverNormalizedTriple_g :
    cokernel.π (coverNormalizedChainComplexMap (i ≫ j) α) ≫ (coverNormalizedTriple i j α).g =
      cokernel.π (coverNormalizedChainComplexMap j α) := by
  simp [coverNormalizedTriple]

/-- The three normalized relative cover complexes form a short exact sequence when the
second simplicial map is monic. -/
theorem coverNormalizedTriple_shortExact [Mono j] :
    (coverNormalizedTriple i j α).ShortExact := by
  have : Mono (outerMap j α) := (coverNormalizedChainComplex_shortExact j α).mono_f
  let e := (cokernelIsoOfEq (coverNormalizedChainComplexMap_comp i j α)).symm
  let T := cokernelTriple (innerMap i j α) (outerMap j α)
  have hT : T.ShortExact := cokernelTriple_shortExact (innerMap i j α) (outerMap j α)
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := T) (Iso.refl _) e (Iso.refl _) ?_ ?_) hT
  · change 𝟙 _ ≫ (coverNormalizedTriple i j α).f =
      cokernel.map (innerMap i j α) (innerMap i j α ≫ outerMap j α) (𝟙 _) (outerMap j α)
        (id_comp _).symm ≫ (cokernelIsoOfEq (coverNormalizedChainComplexMap_comp i j α)).inv
    rw [id_comp]
    apply (cancel_epi (cokernel.π (innerMap i j α))).1
    refine (cokernelπ_coverNormalizedTriple_f i j α).trans ?_
    calc
      _ = outerMap j α ≫ cokernel.π (innerMap i j α ≫ outerMap j α) ≫ e.hom :=
        congrArg (outerMap j α ≫ ·) (π_comp_cokernelIsoOfEq_inv
          (coverNormalizedChainComplexMap_comp i j α)).symm
      _ = _ := (cokernel.π_desc_assoc (innerMap i j α)
        (outerMap j α ≫ cokernel.π (innerMap i j α ≫ outerMap j α))
        ((assoc _ _ _).symm.trans (cokernel.condition (innerMap i j α ≫ outerMap j α))) e.hom).symm
  · change (cokernelIsoOfEq (coverNormalizedChainComplexMap_comp i j α)).inv ≫
      (coverNormalizedTriple i j α).g =
        cokernel.map (innerMap i j α ≫ outerMap j α) (outerMap j α) (innerMap i j α) (𝟙 _)
          (comp_id _) ≫ 𝟙 _
    rw [comp_id]
    apply (cancel_epi (cokernel.π (innerMap i j α ≫ outerMap j α))).1
    calc
      _ = cokernel.π (fullMap i j α) ≫ (coverNormalizedTriple i j α).g :=
        π_comp_cokernelIsoOfEq_inv_assoc (coverNormalizedChainComplexMap_comp i j α) _
      _ = cokernel.π (outerMap j α) := cokernelπ_coverNormalizedTriple_g i j α
      _ = _ := ((cokernel.π_desc _ _ _).trans (id_comp _)).symm

/-- Suppose the full and inner relative homology groups vanish below degree `n`, and the inner
characteristic classes map to a spanning family in degree `n` after comparison with the old
relative group. Then the outer relative homology vanishes through degree `n`. The comparison
in degree `n` need only be injective. -/
theorem isZero_coverNormalizedTriple_homology_of_span
    [Mono j] (n : ℕ)
    {H : ModuleCat.{u} (MonoidAlgebra ℤ G)}
    (p : (cokernel (coverNormalizedChainComplexMap (i ≫ j) α)).homology n ⟶ H) [Mono p]
    {J : Type w} (classes : J → (cokernel (coverNormalizedChainComplexMap i (j ≫ α))).homology n)
    (hspan : Submodule.span (MonoidAlgebra ℤ G)
      (Set.range (fun a ↦ p (homologyMap (coverNormalizedTriple i j α).f n (classes a)))) = ⊤)
    (hInner : ∀ k < n, IsZero ((cokernel (coverNormalizedChainComplexMap i (j ≫ α))).homology k))
    (hFull : ∀ k < n, IsZero ((cokernel (coverNormalizedChainComplexMap (i ≫ j) α)).homology k))
    (k : ℕ) (hk : k ≤ n) : IsZero ((cokernel (coverNormalizedChainComplexMap j α)).homology k) := by
  let S := coverNormalizedTriple i j α
  have hS := coverNormalizedTriple_shortExact i j α
  change IsZero (S.X₃.homology k)
  rcases hk.eq_or_lt with h | hk
  · subst k
    let comparison : S.X₂.homology n ⟶ H := p
    have : Mono comparison := inferInstanceAs (Mono p)
    exact isZero_homology_of_shortExact_of_span hS n comparison classes hspan
      (fun l hl ↦ hInner l (by omega))
  · rw [← exactAt_iff_isZero_homology]
    refine hS.exactAt_X₃ k ⟨fun _ _ _ ↦ (hFull k hk).eq_of_src _ _⟩ fun l hl ↦ ?_
    change l + 1 = k at hl
    exact ⟨fun _ _ _ ↦ (hInner l (by omega)).eq_of_tgt _ _⟩

end

end HigherToposTheory
