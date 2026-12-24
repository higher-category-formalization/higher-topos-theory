module

public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter5.KanFibrationsOver
public import HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter5.CoherentNerveHomFibers
import all HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.RightMappingTranspose
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Points of the homotopy fibres of a postcomposition

Let `u : b ⟶ c` be an arrow of a simplicial category `A` with Kan Homs, and let `w : a ⟶ c` be an
arrow. The homotopy fibre over `w` of the composition `Hom(a, b) ⟶ Hom(a, c)` is equivalent to the
fibre over `w` of the space of triangles with last edge `u` in the coherent nerve. We describe the
equivalence on points. A triangle with edges `v`, `u` and `w` has a homotopy from `w` to `u ∘ v`,
and it corresponds to the pair of `v` and this homotopy.

- `exists_equivalence_postcompositionFiber`: the equivalence, with its description on points.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {A : SmallSimplicialCategory.{u}}

local notation "ν" => coherentNerveVertex

variable [(simplicialNerveFunctor.obj A).Quasicategory] (a : A) {b c : A}
  (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))

omit [(simplicialNerveFunctor.obj A).Quasicategory] in
/-- The canonical map is injective on points. -/
theorem homToNerve_point_injective {a b : A} {x y : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)}
    (h : x ≫ homToNerve a b = y ≫ homToNerve a b) : x = y := by
  apply SSet.yonedaEquiv.injective
  apply (coherentNerveEdgeEquiv a b).symm.injective
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  rw [← rightMappingSpaceEdgeEquiv_homToNerve, ← rightMappingSpaceEdgeEquiv_homToNerve,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp,
    ← SSet.yonedaEquiv_comp, h]

/-- A strict section over the postcomposition. -/
private theorem exists_section [(a ⟶[SSet.{u}] b).KanComplex] :
    ∃ s : (a ⟶[SSet.{u}] b) ⟶ PostcompositionSpace a u, categoricalEquivalences s ∧
      s ≫ postcompositionSource a u = homToNerve a b ∧
      s ≫ postcompositionTarget a u = enrichedHomPostcompose a u ≫ homToNerve a c ∧
      ∀ (t : (Δ[0] : SSet.{u}) ⟶ PostcompositionSpace a u) (v : Δ[0] ⟶ (a ⟶[SSet.{u}] b)),
        t ≫ postcompositionSource a u = v ≫ homToNerve a b →
          PathOver (postcompositionTarget a u) (postcompositionHomotopy t ≫ homToNerve a c)
            t (v ≫ s) := by
  obtain ⟨s, h₁, h₂, h₄⟩ := exists_section_postcompositionHomotopy a u
  have h₃ : (homToNerve a b ≫ s) ≫ postcompositionSource a u = homToNerve a b := by
    rw [Category.assoc, h₁, Category.comp_id]
  refine ⟨homToNerve a b ≫ s, categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_postcompositionSource a u)
    (by rw [h₃]; exact categoricalEquivalences_homToNerve a b), h₃, ?_, fun t v hv ↦ ?_⟩
  swap
  · obtain ⟨e, e₁, e₂, e₃⟩ := h₄ t
    exact ⟨e, e₁, by rw [e₂, hv, Category.assoc], e₃⟩
  rw [← cancel_mono (coherentNerveRightMappingIsoOfObjects a c).hom, Category.assoc,
    Category.assoc, ← Category.assoc s, h₂, homToNerve, homToNerve]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((projectionMate coherentRightMappingAdjunction
    coherentRightMappingProjection).naturality _).symm

/-- **The homotopy fibre of a postcomposition.** Let `k : Hom(a, b) ⟶ E` be an equivalence and
`q : E ⟶ Hom(a, c)` a Kan fibration such that `k ≫ q` is the composition with `u : b ⟶ c`. The fibre
of `q` over an arrow `w : a ⟶ c` is equivalent to the fibre over `w` of the restriction of
`N(A)_{/u} ×_{N(A)} {a}` to the target of `u`. The equivalence is the restriction of a map `d` of
total spaces. The composite of `k`, `d` and the restriction to the source of `u` is homotopic to the
canonical map `Hom(a, b) ⟶ Hom^R(a, b)`.

A point `t` of the second fibre is a triangle with edges `v : a ⟶ b`, `u` and `w`. It has a homotopy
from `w` to `u ∘ v`, see `postcompositionHomotopy`. A point `P` of the fibre of `q` goes to the path
component of `t` if and only if `P` is joined with `k(v)` by an edge of `E` over this homotopy. -/
theorem exists_equivalence_postcompositionFiber [(a ⟶[SSet.{u}] b).KanComplex]
    [(a ⟶[SSet.{u}] c).KanComplex] {E : SSet.{u}} {k : (a ⟶[SSet.{u}] b) ⟶ E}
    {q : E ⟶ (a ⟶[SSet.{u}] c)} [Fibration q] (hk : categoricalEquivalences k)
    (hkq : k ≫ q = enrichedHomPostcompose a u) (w : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] c)) :
    ∃ (d : E ⟶ PostcompositionSpace a u)
      (D : pullback q w ⟶ pullback (postcompositionTarget a u) (w ≫ homToNerve a c)),
      categoricalEquivalences d ∧ d ≫ postcompositionTarget a u = q ≫ homToNerve a c ∧
      toKanHomotopyCategory.map (k ≫ d ≫ postcompositionSource a u) =
        toKanHomotopyCategory.map (homToNerve a b) ∧
      categoricalEquivalences D ∧ D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ d ∧
      ∀ (P : (Δ[0] : SSet.{u}) ⟶ pullback q w)
        (t : (Δ[0] : SSet.{u}) ⟶ pullback (postcompositionTarget a u) (w ≫ homToNerve a c))
        (v : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)),
        (t ≫ pullback.fst _ _) ≫ postcompositionSource a u = v ≫ homToNerve a b →
        (toKanHomotopyCategory.map (P ≫ D) = toKanHomotopyCategory.map t ↔
          PathOver q (postcompositionHomotopy (t ≫ pullback.fst _ _)) (P ≫ pullback.fst q w)
            (v ≫ k)) := by
  obtain ⟨s, hs, hs₁, hs₂, hs₃⟩ := exists_section a u
  have := fibration_postcompositionTarget a u
  have : (HigherToposTheory.rightMappingSpace (ν a) (ν c)).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  have hP : (PostcompositionSpace a u).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let r := postcompositionTarget a u
  let h := homToNerve a c
  have := kanFibration_pullback_snd r h
  have : (pullback r h).KanComplex := isFibrant_of_fibration (pullback.snd r h)
  have hf : categoricalEquivalences (pullback.fst r h) := by
    have h₀ := hasSimplicialHomotopyInverse_pullback_snd_of_fibration h r
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
        (categoricalEquivalences_homToNerve a c))
    have := kanFibration_pullback_fst h r
    have : (pullback h r).KanComplex := isFibrant_of_fibration (pullback.fst h r)
    rw [← pullbackSymmetry_hom_comp_snd]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 h₀)
  have hl : categoricalEquivalences (pullback.lift (f := r) (g := h) s _ hs₂) :=
    categoricalEquivalences.of_postcomp _ _ hf (by rwa [pullback.lift_fst])
  obtain ⟨d, hd, hd₁, hd₂, hd₃⟩ := exists_equivalence_over_of_replacements (p := q)
    (q := pullback.snd r h) hk hl (by rw [hkq, pullback.lift_snd])
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_point
  let e : pullback (pullback.snd r h) w ≅ pullback r (w ≫ h) := pullbackLeftPullbackSndIso r h w
  let D : pullback q w ⟶ pullback r (w ≫ h) := pullback.lift (pullback.fst q w ≫ d)
    (pullback.snd q w) (by rw [Category.assoc, hd₁, pullback.condition]) ≫ e.hom
  have hD : categoricalEquivalences D := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_pullbackMap_of_kanFibrations hd hd₁ w)
    (categoricalEquivalences.of_isIso _)
  have hDf : D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ d ≫ pullback.fst r h := by
    rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, ← Category.assoc, pullback.lift_fst,
      Category.assoc]
  have hdr : (d ≫ pullback.fst r h) ≫ r = q ≫ h := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hd₁]
  refine ⟨d ≫ pullback.fst r h, D, categoricalEquivalences.comp_mem _ _ hd hf, hdr, ?_, hD, hDf,
    fun P t v hv ↦ ?_⟩
  · rw [Category.assoc, ← Category.assoc, Functor.map_comp, hd₂, ← Functor.map_comp,
      ← Category.assoc, pullback.lift_fst, hs₁]
  have : E.KanComplex := isFibrant_of_fibration q
  have := kanFibration_pullback_snd q w
  have := kanFibration_pullback_snd r (w ≫ h)
  have : (pullback q w).KanComplex := isFibrant_of_fibration (pullback.snd q w)
  have : (pullback r (w ≫ h)).KanComplex := isFibrant_of_fibration (pullback.snd r (w ≫ h))
  let t' := t ≫ pullback.fst r (w ≫ h)
  let γ := postcompositionHomotopy t'
  have h₁ : PathOver r (γ ≫ h) t' (v ≫ s) := hs₃ t' v hv
  have hr (P : (Δ[0] : SSet.{u}) ⟶ pullback r (w ≫ h)) : (P ≫ pullback.fst _ _) ≫ r = w ≫ h := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ w ≫ h) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp _)
  have hγ₁ : stdSimplex.δ (1 : Fin 2) ≫ γ = w := by
    obtain ⟨e, e₁, -, e₃⟩ := h₁
    apply homToNerve_point_injective
    rw [Category.assoc, ← e₃, ← Category.assoc, e₁, hr]
  have hγ₀ : stdSimplex.δ (0 : Fin 2) ≫ γ = (v ≫ k) ≫ q := by
    obtain ⟨e, -, e₀, e₃⟩ := h₁
    apply homToNerve_point_injective
    rw [Category.assoc, ← e₃, ← Category.assoc, e₀, Category.assoc, hs₂, Category.assoc v, hkq,
      Category.assoc]
  have key (P : (Δ[0] : SSet.{u}) ⟶ pullback q w) (hP : PathOver q γ (P ≫ pullback.fst q w)
      (v ≫ k)) : toKanHomotopyCategory.map (P ≫ D) = toKanHomotopyCategory.map t := by
    have h₂ := hP.map (r' := r) (g := d ≫ pullback.fst r h) (m := h) hdr
    have h₃ := (hd₃ v).map (r' := r) (g := pullback.fst r h) (m := h) pullback.condition
    have h₄ : PathOver r (γ ≫ h) (P ≫ D ≫ pullback.fst _ _) (v ≫ s) := by
      have e₁ : (v ≫ pullback.lift (f := r) (g := h) s _ hs₂) ≫ pullback.fst r h = v ≫ s := by
        rw [Category.assoc, pullback.lift_fst]
      have e₂ : ((v ≫ k) ≫ d ≫ pullback.fst r h) ≫ r = (v ≫ k ≫ q) ≫ h := by
        rw [Category.assoc, hdr, Category.assoc, Category.assoc, Category.assoc]
      rw [e₁] at h₃
      rw [hDf, ← Category.assoc P]
      refine h₂.trans_const ?_
      rw [e₂]
      simpa only [Category.assoc] using h₃
    have h₅ := h₄.of_common_target h₁
    rw [← pathOver_iff_map_eq]
    have e₃ := hr (P ≫ D)
    simp only [Category.assoc] at e₃ h₅ ⊢
    rwa [e₃] at h₅
  constructor
  · intro hP
    obtain ⟨P₀, hP₀⟩ := exists_pathOver_of_target q hγ₀
    have hP₁ : P₀ ≫ q = w := by
      obtain ⟨e, e₁, -, e₃⟩ := hP₀
      rw [← e₁, Category.assoc, e₃, hγ₁]
    let P' : (Δ[0] : SSet.{u}) ⟶ pullback q w :=
      pullback.lift P₀ (𝟙 _) (by rw [hP₁, Category.id_comp])
    have hP' : P' ≫ pullback.fst q w = P₀ := pullback.lift_fst _ _ _
    have h₂ := key P' (by rwa [hP'])
    have : IsIso (toKanHomotopyCategory.map D) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hD)
    have h₃ : toKanHomotopyCategory.map P = toKanHomotopyCategory.map P' := by
      rw [← cancel_mono (toKanHomotopyCategory.map D), ← Functor.map_comp, ← Functor.map_comp,
        hP, h₂]
    have h₄ := (pathOver_iff_map_eq P P').2 h₃
    rw [hP'] at h₄
    refine PathOver.const_trans ?_ hP₀
    rwa [Category.assoc, pullback.condition, show P ≫ pullback.snd q w ≫ w = w from
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w)
        (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))]
  · exact key P

end

end HigherToposTheory
