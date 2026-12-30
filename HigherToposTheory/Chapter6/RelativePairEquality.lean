module

public import HigherToposTheory.Chapter6.RelativePairCone
import all HigherToposTheory.Chapter6.RelativePairCone
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter6.CechMonomorphism

/-!
# Equality via maps into the diagonal cone

A map to the identity pair gives two triangles with the *same* first edge.
Conversely equality in the homotopy category lets us prescribe that first
edge, so the two triangles glue in the strict pullback defining pairs.
-/

public section
open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
universe u
namespace HigherToposTheory.RelativePairCone
open GroupoidResolution (triangleJoinFace triangleJoinInl triangleJoinInr)
noncomputable section

variable {D : SSet.{u}} {a y : D _⦋0⦌}
local notation "p" => (SSet.const y : Δ[0] ⟶ D)
local notation "π" => simplicialOvercategoryProjection p

private theorem face_iff (s : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p)
    (σ : (Δ[2] : SSet.{u}) ⟶ D)
    (hs : (simplicialOvercategoryHomEquiv p Δ[1] s).val = (simplicialJoinStdIso 1 0).hom ≫ σ)
    (i : Fin 2) (f : Edge a y) :
    stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex f) ↔
      stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm f.edge := by
  rw [← (simplicialOvercategoryHomEquiv p Δ[0]).injective.eq_iff,
    ← Subtype.val_injective.eq_iff, simplicialOvercategoryHomEquiv_naturality, hs,
    ← Category.assoc, triangleJoinFace, Category.assoc,
    ← simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_overcategoryVertex,
    cancel_epi]

private theorem homMk_eq [D.Quasicategory] (f h : Edge a y) :
    homMk h = homMk f ↔ ∃ s : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p,
      stdSimplex.δ 1 ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex f) ∧
      stdSimplex.δ 0 ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id y)) ∧
      s ≫ π = SSet.yonedaEquiv.symm h.edge := by
  rw [← Category.comp_id (homMk h), ← HomotopyCategory.homMk_id]
  constructor
  · intro hh
    obtain ⟨τ⟩ := compStruct_of_homMk_comp_eq hh
    let σ := SSet.yonedaEquiv.symm τ.simplex
    let J := (simplicialJoinStdIso 1 0).hom ≫ σ
    have hj : simplicialJoinInr _ _ ≫ J = p := by
      rw [show J = _ from rfl, ← Category.assoc, triangleJoinInr, Category.assoc,
        show σ = _ from rfl, τ.δ_zero_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero]
    let s := (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨J, hj⟩
    have hs : (simplicialOvercategoryHomEquiv p Δ[1] s).val = (simplicialJoinStdIso 1 0).hom ≫ σ := by
      unfold s
      rw [Equiv.apply_symm_apply]
    refine ⟨s, (face_iff s σ hs 1 f).2 τ.δ_one_yonedaEquiv_symm,
      (face_iff s σ hs 0 (Edge.id y)).2 τ.δ_zero_yonedaEquiv_symm, ?_⟩
    rw [simplicialOvercategoryProjection_homEquiv, hs, ← Category.assoc, triangleJoinInl]
    exact τ.δ_two_yonedaEquiv_symm
  · rintro ⟨s, h₁, h₀, h₂⟩
    let σ := (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv p Δ[1] s).val
    have hs : (simplicialOvercategoryHomEquiv p Δ[1] s).val = (simplicialJoinStdIso 1 0).hom ≫ σ := by
      unfold σ
      rw [Iso.hom_inv_id_assoc]
    rw [simplicialOvercategoryProjection_homEquiv, hs, ← Category.assoc, triangleJoinInl] at h₂
    have t₀ : stdSimplex.δ 0 ≫ σ = _ := (face_iff s σ hs 0 (Edge.id y)).1 h₀
    have t₁ : stdSimplex.δ 1 ≫ σ = _ := (face_iff s σ hs 1 f).1 h₁
    apply HomotopyCategory.homMk_comp_homMk
    exact Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, t₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, t₁, Equiv.apply_symm_apply])

/-- Equality of arrows, with no truncation hypothesis, is existence of an
edge into the identity pair. -/
theorem homMk_eq_iff [D.Quasicategory] (f g : Edge a y) :
    homMk f = homMk g ↔ Nonempty (Edge (pair f g) (pair (Edge.id y) (Edge.id y))) := by
  constructor
  · intro h
    obtain ⟨s, s₁, s₀, hs⟩ := (homMk_eq f f).1 rfl
    obtain ⟨t, t₁, t₀, ht⟩ := (homMk_eq g f).1 h
    let l := (square y).lift s t (hs.trans ht.symm)
    have face (i : Fin 2) {b : D _⦋0⦌} (v w : Edge b y)
        (hv : stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex v))
        (hw : stdSimplex.δ i ≫ t = SSet.yonedaEquiv.symm (overcategoryVertex w)) :
        (cones y).δ i (SSet.yonedaEquiv l) = pair v w := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply (square y).hom_ext
      · rw [Category.assoc, show l = _ from rfl, IsPullback.lift_fst, hv,
          SSet.yonedaEquiv_symm_comp, pair_left]
      · rw [Category.assoc, show l = _ from rfl, IsPullback.lift_snd, hw,
          SSet.yonedaEquiv_symm_comp, pair_right]
    exact ⟨Edge.mk _ (face 1 f g s₁ t₁) (face 0 _ _ s₀ t₀)⟩
  · rintro ⟨e⟩
    let s := SSet.yonedaEquiv.symm e.edge ≫ leg y boundaryOneInl
    let t := SSet.yonedaEquiv.symm e.edge ≫ leg y boundaryOneInr
    have s₁ : stdSimplex.δ 1 ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex f) := by
      unfold s
      rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, pair_left]
    have s₀ : stdSimplex.δ 0 ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id y)) := by
      unfold s
      rw [← Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, pair_left]
    have hface (i : Fin 2) {b : D _⦋0⦌} (v : Edge b y)
        (hv : stdSimplex.δ i ≫ s = SSet.yonedaEquiv.symm (overcategoryVertex v)) :
        D.δ i (SSet.yonedaEquiv (s ≫ π)) = b := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hv, SSet.yonedaEquiv_symm_comp,
        Equiv.apply_symm_apply, simplicialOvercategoryProjection_overcategoryVertex]
    let h : Edge a y := Edge.mk _ (hface 1 f s₁) (hface 0 _ s₀)
    have hs : s ≫ π = SSet.yonedaEquiv.symm h.edge := (Equiv.symm_apply_apply _ _).symm
    refine ((homMk_eq f h).2 ⟨s, s₁, s₀, hs⟩).symm.trans ((homMk_eq g h).2 ⟨t, ?_, ?_, ?_⟩)
    · unfold t
      rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, pair_right]
    · unfold t
      rw [← Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, pair_right]
    · rw [← hs]
      unfold t s
      rw [Category.assoc, Category.assoc, (square y).w]

end
end HigherToposTheory.RelativePairCone
