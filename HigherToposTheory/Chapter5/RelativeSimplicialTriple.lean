module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# The relative chain sequence of a simplicial triple

For successive simplicial inclusions (A \to B \to D), the maps of pairs give
a short exact sequence of the relative chain complexes of ((B,A)),
((D,A)), and ((D,B)).
-/

public section

open CategoryTheory Category Limits

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace SSetPair

noncomputable section

variable {A B D : SSet.{w}} (i : A ⟶ B) (j : B ⟶ D) [Mono i] [Mono j]

/-- The inclusion of the inner pair into the full pair of a simplicial triple. -/
abbrev tripleIn : SSetPair.of i ⟶ SSetPair.of (i ≫ j) :=
  SSetPair.homMk (𝟙 A) j (Category.id_comp _)

/-- The quotient map from the full pair to the outer pair of a simplicial triple. -/
abbrev tripleOut : SSetPair.of (i ≫ j) ⟶ SSetPair.of j :=
  SSetPair.homMk i (𝟙 D) (Category.comp_id _).symm

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

@[reassoc]
private theorem tripleIn_π :
    (SSetPair.of i).chainComplexπ R ≫ SSetPair.chainComplexMap (tripleIn i j) R =
      SSet.chainComplexMap j R ≫ (SSetPair.of (i ≫ j)).chainComplexπ R :=
  (((SSetPair.chainComplexFunctorπ C).app R).naturality (tripleIn i j)).symm

@[reassoc]
theorem tripleOut_chainComplexπ :
    (SSetPair.of (i ≫ j)).chainComplexπ R ≫ SSetPair.chainComplexMap (tripleOut i j) R =
      (SSetPair.of j).chainComplexπ R := by
  have h : _ = (SSetPair.of (i ≫ j)).chainComplexπ R ≫
      SSetPair.chainComplexMap (tripleOut i j) R :=
    ((SSetPair.chainComplexFunctorπ C).app R).naturality (tripleOut i j)
  change SSet.chainComplexMap (𝟙 D) R ≫ (SSetPair.of j).chainComplexπ R = _ at h
  have hId : SSet.chainComplexMap (𝟙 D) R = 𝟙 _ := ((SSet.chainComplexFunctor C).obj R).map_id D
  rw [hId, Category.id_comp] at h
  exact h.symm

private theorem triple_chainComplex_zero :
    SSetPair.chainComplexMap (tripleIn i j) R ≫ SSetPair.chainComplexMap (tripleOut i j) R = 0 := by
  apply (cancel_epi ((SSetPair.of i).chainComplexπ R)).1
  rw [tripleIn_π_assoc, tripleOut_chainComplexπ, comp_zero]
  exact (SSetPair.of j).chainComplex_condition R

/-- The chain maps of the inner, full, and outer pairs of a simplicial triple. -/
def tripleChainSequence : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk _ _ (triple_chainComplex_zero i j R)

private theorem tripleChain_mono : Mono (SSetPair.chainComplexMap (tripleIn i j) R) := by
  let K := (SSet.chainComplexFunctor C).obj R
  have hj : Mono (K.map j) :=
    inferInstanceAs (Mono (SSet.chainComplexMap (SSetPair.of j).hom R))
  have hs : IsPullback (K.map i) (𝟙 _) (K.map j) (K.map (i ≫ j)) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Functor.map_comp, Category.id_comp]⟩
  let e : cokernel (K.map i) ≅ (SSetPair.of i).chainComplex R :=
    (cokernelIsCokernel (K.map i)).coconePointUniqueUpToIso
    ((SSetPair.of i).isColimitCokernelCoforkChainComplex R)
  let e' : cokernel (K.map (i ≫ j)) ≅ (SSetPair.of (i ≫ j)).chainComplex R :=
    (cokernelIsCokernel (K.map (i ≫ j))).coconePointUniqueUpToIso
    ((SSetPair.of (i ≫ j)).isColimitCokernelCoforkChainComplex R)
  have h : Mono (cokernel.map (K.map i) (K.map (i ≫ j)) (𝟙 _) (K.map j) hs.w) :=
    Abelian.mono_cokernel_map_of_isPullback hs
  have hπ : cokernel.π (K.map i) ≫ e.hom = (SSetPair.of i).chainComplexπ R :=
    (cokernelIsCokernel (K.map i)).comp_coconePointUniqueUpToIso_hom
      ((SSetPair.of i).isColimitCokernelCoforkChainComplex R) WalkingParallelPair.one
  have hπ' : cokernel.π (K.map (i ≫ j)) ≫ e'.hom = (SSetPair.of (i ≫ j)).chainComplexπ R :=
    (cokernelIsCokernel (K.map (i ≫ j))).comp_coconePointUniqueUpToIso_hom
      ((SSetPair.of (i ≫ j)).isColimitCokernelCoforkChainComplex R) WalkingParallelPair.one
  have hEq : e.hom ≫ SSetPair.chainComplexMap (tripleIn i j) R =
      cokernel.map (K.map i) (K.map (i ≫ j)) (𝟙 _) (K.map j) hs.w ≫ e'.hom := by
    apply (cancel_epi (cokernel.π (K.map i))).1
    rw [reassoc_of% hπ, cokernel.π_desc_assoc, Category.assoc, hπ']
    exact tripleIn_π i j R
  have hM : Mono (cokernel.map (K.map i) (K.map (i ≫ j)) (𝟙 _) (K.map j) hs.w ≫ e'.hom) :=
    inferInstance
  rw [← hEq] at hM
  have hComp : Mono (e.inv ≫ (e.hom ≫ SSetPair.chainComplexMap (tripleIn i j) R)) :=
    inferInstance
  simpa only [Iso.inv_hom_id_assoc] using hComp

/-- Relative chains of a simplicial triple form a short exact sequence.
The maps are induced by the given pair maps. -/
theorem tripleChainSequence_shortExact : (tripleChainSequence i j R).ShortExact := by
  let b := SSetPair.chainComplexMap (tripleOut i j) R
  let S := tripleChainSequence i j R
  have hπ : Epi ((SSetPair.of j).chainComplexπ R) := inferInstance
  have hb : Epi b := epi_of_epi_fac (tripleOut_chainComplexπ i j R)
  have hc : IsColimit (CokernelCofork.ofπ b (triple_chainComplex_zero i j R)) := by
    apply CokernelCofork.IsColimit.ofπ' b _
    intro T q hq
    have hw : SSet.chainComplexMap j R ≫ ((SSetPair.of (i ≫ j)).chainComplexπ R ≫ q) = 0 := by
      rw [← Category.assoc, ← tripleIn_π, Category.assoc, hq, comp_zero]
    obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc'
      ((SSetPair.of j).isColimitCokernelCoforkChainComplex R)
      ((SSetPair.of (i ≫ j)).chainComplexπ R ≫ q) hw
    refine ⟨r, (cancel_epi ((SSetPair.of (i ≫ j)).chainComplexπ R)).1 ?_⟩
    change (SSetPair.of (i ≫ j)).chainComplexπ R ≫
      SSetPair.chainComplexMap (tripleOut i j) R ≫ r = _
    rw [← Category.assoc, tripleOut_chainComplexπ]
    exact hr
  exact { exact := ShortComplex.exact_of_g_is_cokernel S hc
          mono_f := tripleChain_mono i j R
          epi_g := hb }

/-- The relevant segment of relative homology in the attachment degree:
if the inner pair maps onto the full pair in degree `m + 1` and has zero
homology in degree `m`, the outer pair has zero homology in degree `m + 1`. -/
theorem isZero_outerHomology_of_epi_tripleIn (m : ℕ)
    (hEpi : Epi (SSetPair.homologyMap (tripleIn i j) R (m + 1)))
    (hInner : IsZero ((SSetPair.of i).homology R m)) :
    IsZero ((SSetPair.of j).homology R (m + 1)) := by
  let hS := tripleChainSequence_shortExact i j R
  let hn := hS.homology_exact₃ (m + 1) m rfl
  have hzero : SSetPair.homologyMap (tripleOut i j) R (m + 1) = 0 := by
    apply (cancel_epi (SSetPair.homologyMap (tripleIn i j) R (m + 1))).1
    rw [comp_zero]
    change HomologicalComplex.homologyMap (SSetPair.chainComplexMap (tripleIn i j) R) (m + 1) ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (tripleOut i j) R) (m + 1) = 0
    rw [← HomologicalComplex.homologyMap_comp, triple_chainComplex_zero,
      HomologicalComplex.homologyMap_zero]
  exact hn.isZero_of_both_zeros hzero (hInner.eq_of_tgt _ _)

/-- If the full pair has zero homology in degree `m + 1` and the inner pair injects into the
full pair in degree `m`, then the outer pair has zero homology in degree `m + 1`. -/
theorem isZero_outerHomology_succ_of_mono_tripleIn (m : ℕ)
    (hMono : Mono (SSetPair.homologyMap (tripleIn i j) R m))
    (hFull : IsZero ((SSetPair.of (i ≫ j)).homology R (m + 1))) :
    IsZero ((SSetPair.of j).homology R (m + 1)) := by
  let hS := tripleChainSequence_shortExact i j R
  refine (hS.homology_exact₃ (m + 1) m rfl).isZero_of_both_zeros (hFull.eq_zero_of_src _) ?_
  change hS.δ (m + 1) m rfl = 0
  apply (cancel_mono (SSetPair.homologyMap (tripleIn i j) R m)).1
  rw [zero_comp]
  exact hS.δ_comp (m + 1) m rfl

/-- If the full pair has zero homology in degree `k` and the inner pair has
zero homology in the preceding degree, then the outer pair has zero homology
in degree `k`. In degree zero only the full-pair hypothesis is required. -/
theorem isZero_outerHomology_of_isZero (k : ℕ)
    (hFull : IsZero ((SSetPair.of (i ≫ j)).homology R k))
    (hInner : ∀ l, l + 1 = k → IsZero ((SSetPair.of i).homology R l)) :
    IsZero ((SSetPair.of j).homology R k) := by
  let S := tripleChainSequence i j R
  have hS : S.ShortExact := tripleChainSequence_shortExact i j R
  cases k with
  | zero =>
    let g := S.g
    have : Epi g := hS.epi_g
    have h : Epi (HomologicalComplex.homologyMap g 0 ≫ S.X₃.homologyι 0) := by
      rw [HomologicalComplex.homologyι_naturality]
      infer_instance
    have h' : Epi ((HomologicalComplex.homologyMap g 0 ≫ S.X₃.homologyι 0) ≫
        inv (S.X₃.homologyι 0)) := inferInstance
    have : Epi (HomologicalComplex.homologyMap g 0) := by
      simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h'
    exact hFull.of_epi (HomologicalComplex.homologyMap g 0)
  | succ k =>
    exact (hS.homology_exact₃ (k + 1) k rfl).isZero_of_both_isZero hFull (hInner k rfl)

end

end SSetPair
