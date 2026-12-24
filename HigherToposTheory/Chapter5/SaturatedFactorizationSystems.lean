module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.SaturatedClosure
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.SaturatedClassExamples
import HigherToposTheory.Chapter5.SaturatedCodiagonals
import all HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.OrthogonalityPrecomposition
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter5.PresheafSlices
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Factorization systems from saturated classes of small generation

HTT [Proposition 5.5.5.7, Corollary
5.5.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504) and [Lemma
5.5.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=509): for a saturated class `S` of
small generation in a presentable quasicategory `C`,

* `IsPresentableQuasicategory.isFactorizationSystem_of_isSmallGeneratedSaturated`: `S` and its right
  orthogonal class form a factorization system;
* `IsPresentableQuasicategory.mem_of_isSmallGeneratedSaturated`: if `f` and `g ∘ f` belong to `S`,
  then so does `g`;
* `IsPresentableQuasicategory.exists_edge_mem_isLocal`: every object has an arrow in `S` to an
  `S`-local object.

The general form is `isFactorizationSystem_saturatedClosure`. It needs only small colimits, local
smallness, and a small generating set `T` of arrows whose endpoints are `κ`-compact for one small
regular cardinal `κ`.

Presentability is `IsPresentableQuasicategory`: small colimits, local smallness, and accessibility
in the form of HTT Proposition 5.4.2.2 (3) (every object is a small `κ`-filtered colimit of objects
from a small full subcategory of `κ`-compact objects). It is not stated through `Ind`-categories as
in HTT Definition 5.4.2.1.

## Proof

The printed proof uses Lemma 5.5.5.10, which claims that the arrows of `C_{/Z}` over `S` form a
strongly saturated class. This is false for the surjections of sets. Here the factorization comes
from a small object argument in `C_{/Z}`. The inverse image of `S` in `C_{/Z}` is saturated
(`IsSaturated.preimage`). The arrows of `C_{/Z}` over `T` are represented by a small set, because
the maps to `Z` from the targets of `T` form a small set up to homotopy. By
`IsSaturated.exists_edge_forall_isIso_nativePrecomposition`, every object of `C_{/Z}` has an arrow
over `S` to an object that is local for these representatives. This object is an arrow of `C` right
orthogonal to `T`. It is right orthogonal to `S`, because the class left orthogonal to a given arrow
is saturated.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences (nativePrecomposition)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

namespace SaturatedFactorization

set_option backward.isDefEq.respectTransparency false

/-! ### Small sets of morphisms -/

section SmallHoms

variable {C : SSet.{u}} {x y : C _⦋0⦌}

private theorem inl_std : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
    (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)

private theorem inr_std : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
    (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)

private theorem inl_std_one : simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
    (simplicialJoinStdIso 1 0).hom = stdSimplex.δ (2 : Fin 3) := by
  rw [simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)

private theorem map_δ_std (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.{u}.map (SimplexCategory.δ i) ×ₘ
      stdSimplex.map (𝟙 ⦋0⦌)) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  rw [simplicialJoinStdIso_naturality]
  refine congrArg (_ ≫ stdSimplex.map ·) ?_
  ext j
  fin_cases i <;> fin_cases j <;> rfl

/-- The edge given by a vertex of the right mapping space. -/
private def vertexEdge (m : (rightMappingSpace x y) _⦋0⦌) : Edge x y :=
  Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    (rightMappingSpaceHomEquiv _ x y (SSet.yonedaEquiv.symm m)).val)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← inl_std, Category.assoc, Iso.hom_inv_id_assoc,
        (rightMappingSpaceHomEquiv _ x y (SSet.yonedaEquiv.symm m)).property.1,
        SSet.yonedaEquiv_const]) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← inr_std, Category.assoc, Iso.hom_inv_id_assoc,
        (rightMappingSpaceHomEquiv _ x y (SSet.yonedaEquiv.symm m)).property.2,
        SSet.yonedaEquiv_const])

private theorem vertexEdge_surjective : Function.Surjective (vertexEdge (x := x) (y := y)) := by
  intro e
  refine ⟨SSet.yonedaEquiv ((rightMappingSpaceHomEquiv _ x y).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩), ?_⟩
  · rw [← Category.assoc, inl_std, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [← Category.assoc, inr_std, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · apply Edge.ext
    simp only [vertexEdge, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    rfl

private theorem homMk_vertexEdge_eq {m m' : (rightMappingSpace x y) _⦋0⦌} (e : Edge m m') :
    homMk (vertexEdge m) = homMk (vertexEdge m') := by
  let a := rightMappingSpaceHomEquiv _ x y (SSet.yonedaEquiv.symm e.edge)
  let σ : (Δ[2] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 1 0).inv ≫ a.val
  have hδ (i : Fin 2) : stdSimplex.δ i.castSucc ≫ σ = (simplicialJoinStdIso 0 0).inv ≫
      (rightMappingSpaceHomEquiv _ x y (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge)).val := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← map_δ_std, Category.assoc, Iso.hom_inv_id_assoc,
      rightMappingSpaceHomEquiv_naturality, CategoryTheory.Functor.map_id]
    rfl
  have h : Edge.CompStruct (Edge.id x) (vertexEdge m') (vertexEdge m) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← inl_std_one, Category.assoc, Iso.hom_inv_id_assoc,
          a.property.1, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        refine (congrArg SSet.yonedaEquiv (hδ 0)).trans ?_
        rw [e.δ_zero_yonedaEquiv_symm]
        rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        refine (congrArg SSet.yonedaEquiv (hδ 1)).trans ?_
        rw [e.δ_one_yonedaEquiv_symm]
        rfl)
  rw [← HomotopyCategory.homMk_comp_homMk h, HomotopyCategory.homMk_id, Category.id_comp]

private theorem small_hom [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{w, u} C)
    (x y : C _⦋0⦌) : Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  obtain ⟨K, hK, _, f, hf⟩ := hC x y
  have := hK (op ⦋0⦌)
  refine small_of_surjective (α := K _⦋0⦌)
    (f := fun k ↦ homMk (vertexEdge (f.app (op ⦋0⦌) k))) fun u ↦ ?_
  obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = u := exists_edge_of_homotopyCategory_hom u
  obtain ⟨m, rfl⟩ := vertexEdge_surjective e
  have hb : Function.Bijective (mapπ₀ f) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components f hf)
  obtain ⟨k, hk⟩ := hb.2 (π₀.mk m)
  obtain ⟨k, rfl⟩ := π₀.mk_surjective k
  refine ⟨k, ?_⟩
  replace hk : π₀.mk (f.app (op ⦋0⦌) k) = π₀.mk m := hk
  rw [π₀.mk_eq_mk_iff] at hk
  change homMk (vertexEdge _) = _
  generalize f.app (op ⦋0⦌) k = m' at hk
  induction hk with
  | rel a b hab => exact homMk_vertexEdge_eq hab.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SmallHoms

/-! ### Lifting edges along right fibrations -/

section Lifting

variable {E X : SSet.{u}} {r : E ⟶ X}

private theorem exists_lift [X.Quasicategory] (hr : IsRightFibration r) {x y z : E _⦋0⦌}
    (e : Edge x z)
    (d : Edge y z)
    (v : HomotopyCategory.mk (r.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) y))
    (h : v ≫ homMk (d.map r) = homMk (e.map r)) :
    ∃ c : Edge x y, homMk (c.map r) = v ∧ homMk c ≫ homMk d = homMk e := by
  obtain ⟨v, rfl⟩ : ∃ e : Edge (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y), homMk e = v :=
    exists_edge_of_homotopyCategory_hom v
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq h
  have he : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm d.edge := by
    rw [e.δ_zero_yonedaEquiv_symm, d.δ_zero_yonedaEquiv_symm]
  let a : (Λ[2, 2] : SSet.{u}) ⟶ E := SSet.horn₂₂.isPushout.desc _ _ he
  have sq : a ≫ r = (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm σ.simplex := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc, ← Category.assoc]
      refine (SSet.yonedaEquiv_symm_comp _ _).trans ?_
      refine σ.δ_one_yonedaEquiv_symm.symm.trans ?_
      exact congrArg (· ≫ SSet.yonedaEquiv.symm σ.simplex) (horn.ι_ι _ _ _).symm
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc, ← Category.assoc]
      refine (SSet.yonedaEquiv_symm_comp _ _).trans ?_
      refine σ.δ_zero_yonedaEquiv_symm.symm.trans ?_
      exact congrArg (· ≫ SSet.yonedaEquiv.symm σ.simplex) (horn.ι_ι _ _ _).symm
  have := hr 1 2 (by decide)
  let L := (CommSq.mk sq).lift
  have hL : (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ L =
      SSet.horn₂₂.isPushout.desc _ _ he := (CommSq.mk sq).fac_left
  have hLr : L ≫ r = SSet.yonedaEquiv.symm σ.simplex := (CommSq.mk sq).fac_right
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ L = SSet.yonedaEquiv.symm e.edge := by
    rw [← SSet.horn₂₂.isPushout.inl_desc _ _ he, ← hL, ← Category.assoc]
    exact congrArg (· ≫ L) (horn.ι_ι _ _ _).symm
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ L = SSet.yonedaEquiv.symm d.edge := by
    rw [← SSet.horn₂₂.isPushout.inr_desc _ _ he, ← hL, ← Category.assoc]
    exact congrArg (· ≫ L) (horn.ι_ι _ _ _).symm
  let c : Edge x y := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ L)) (by
      have hδ : (stdSimplex.δ 1 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) :=
        stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← reassoc_of% hδ, h₁, e.δ_one_yonedaEquiv_symm,
        Equiv.apply_symm_apply]) (by
      have hδ : (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ (0 : Fin 3) :=
        stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
      rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% hδ, h₀, d.δ_one_yonedaEquiv_symm,
        Equiv.apply_symm_apply])
  refine ⟨c, ?_, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv L)
    ?_ ?_ ?_)⟩
  · congr 1
    apply Edge.ext
    change r.app _ (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ L)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hLr, σ.δ_two_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]

private theorem isIso_of_isIso_map [X.Quasicategory] (hr : IsRightFibration r)
    {x y : E _⦋0⦌} (e : Edge x y)
    (h : IsIso (homMk (e.map r))) : IsIso (homMk e) := by
  have hid (z : E _⦋0⦌) : homMk ((Edge.id z).map r) = 𝟙 _ :=
    congrArg (mapHomotopyCategory r).map (HomotopyCategory.homMk_id z)
  obtain ⟨c, hc, hce⟩ := exists_lift hr (Edge.id y) e (inv (homMk (e.map r)))
    (by rw [IsIso.inv_hom_id, hid])
  obtain ⟨b, -, hbc⟩ := exists_lift hr (Edge.id x) c (homMk (e.map r))
    (by rw [hc, IsIso.hom_inv_id, hid])
  rw [HomotopyCategory.homMk_id] at hce hbc
  have hbe : homMk b = homMk e := by
    rw [← Category.comp_id (homMk b), ← hce, ← Category.assoc, hbc, Category.id_comp]
  exact ⟨homMk c, hbe ▸ hbc, hce⟩

private theorem homMk_comp_eqToHom {x y x' y' : X _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (h : e.edge = e'.edge) (hx : HomotopyCategory.mk x = HomotopyCategory.mk x')
    (hy : HomotopyCategory.mk y = HomotopyCategory.mk y') :
    eqToHom hx ≫ homMk e' = homMk e ≫ eqToHom hy := by
  obtain rfl : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two arrows of `E` over one arrow of `X`, whose targets have maps to an object `t` in the same
class over `X`, are equivalent. -/
private theorem exists_iso_square [E.Quasicategory] [X.Quasicategory]
    (hr : IsRightFibration r) {a b a' b' t : E _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (he : (e.map r).edge = (e'.map r).edge)
    (d : Edge b t) (d' : Edge b' t)
    (hb : HomotopyCategory.mk (r.app (op ⦋0⦌) b) = HomotopyCategory.mk (r.app (op ⦋0⦌) b'))
    (hd : eqToHom hb ≫ homMk (d'.map r) = homMk (d.map r)) :
    ∃ (α : Edge a a') (β : Edge b b'), IsIso (homMk α) ∧ IsIso (homMk β) ∧
      homMk α ≫ homMk e' = homMk e ≫ homMk β := by
  obtain ⟨β, hβ, -⟩ := exists_lift hr d d' (eqToHom hb) hd
  have hβ' : IsIso (homMk β) := isIso_of_isIso_map hr β (hβ ▸ inferInstance)
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk β)
  replace hc : homMk c = homMk e ≫ homMk β := hc
  have ha : HomotopyCategory.mk (r.app (op ⦋0⦌) a) = HomotopyCategory.mk (r.app (op ⦋0⦌) a') := by
    have h := congrArg (X.δ 1) he
    rw [(e.map r).src_eq, (e'.map r).src_eq] at h
    rw [h]
  obtain ⟨α, hα, hαc⟩ := exists_lift hr c e' (eqToHom ha) (by
    have h : homMk (c.map r) = homMk (e.map r) ≫ homMk (β.map r) :=
      (congrArg (mapHomotopyCategory r).map hc).trans ((mapHomotopyCategory r).map_comp _ _)
    rw [h, hβ]
    exact homMk_comp_eqToHom _ _ he ha hb)
  exact ⟨α, β, isIso_of_isIso_map hr α (hα ▸ inferInstance), hβ', hαc.trans hc⟩

end Lifting

/-! ### Representatives of the arrows over a small set of arrows -/

private theorem mem_of_square {E : SSet.{u}} [E.Quasicategory] (hE : HasInitialObject E)
    {W : Set ((Δ[1] : SSet.{u}) ⟶ E)} (hW : LocalEquivalences.IsStronglySaturated.{u, w} W)
    {a b a' b' : E _⦋0⦌} {e : Edge a b} {e' : Edge a' b'} {α : Edge a a'} {β : Edge b b'}
    (hα : IsIso (homMk α)) (hβ : IsIso (homMk β))
    (h : homMk α ≫ homMk e' = homMk e ≫ homMk β)
    (he' : SSet.yonedaEquiv.symm e'.edge ∈ W) : SSet.yonedaEquiv.symm e.edge ∈ W := by
  have key {x y : E _⦋0⦌} (γ : Edge x y) (hγ : IsIso (homMk γ)) :
      SSet.yonedaEquiv.symm γ.edge ∈ W :=
    hW.mem_of_isEquivalenceEdge hE (by
      change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm γ.edge))))
      exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply SSet.yonedaEquiv γ.edge).symm hγ)
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk β)
  obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq (h.trans hc.symm)
  obtain ⟨τ⟩ := compStruct_of_homMk_comp_eq hc.symm
  have h₁ := (hW.twoOfThree (SSet.yonedaEquiv.symm σ.simplex)).1
  have h₂ := (hW.twoOfThree (SSet.yonedaEquiv.symm τ.simplex)).2.2
  rw [σ.δ_two_yonedaEquiv_symm, σ.δ_zero_yonedaEquiv_symm, σ.δ_one_yonedaEquiv_symm] at h₁
  rw [τ.δ_two_yonedaEquiv_symm, τ.δ_zero_yonedaEquiv_symm, τ.δ_one_yonedaEquiv_symm] at h₂
  exact h₂ (key β hβ) (h₁ (key α hα) he')

private theorem isStronglySaturated_isIso_nativePrecomposition {E : SSet.{u}} [E.Quasicategory]
    (hE : PresheafAmbient.AdmitsSmallColimits.{w, u} E) (y : E _⦋0⦌) :
    LocalEquivalences.IsStronglySaturated.{u, w} {l | IsIso (nativePrecomposition y l)} := by
  have h : {l | IsIso (nativePrecomposition y l)} =
      arrowsInvertedBy (· = HomotopyCategory.mk y) := by
    ext l
    refine (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge y l).trans
      ⟨fun h z hz ↦ ?_, fun h ↦ h y rfl⟩
    obtain rfl : z = y := HomotopyCategory.objEquiv.symm.injective hz
    exact h
  rw [h]
  exact isStronglySaturated_arrowsInvertedBy hE _

private theorem hasInitialObject {E : SSet.{u}}
    (hE : PresheafAmbient.AdmitsSmallColimits.{w, u} E) : HasInitialObject E := by
  have : FunctorToTypes.Small.{w} (⊥_ SSet.{u}) := by
    intro d
    have : IsEmpty ((⊥_ SSet.{u}).obj d) :=
      ⟨fun x ↦ PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type u))).app d x)⟩
    infer_instance
  obtain ⟨r, _, hr⟩ := hE (initial.to E)
  exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
    (initialIsInitial (C := SSet.{u})) r).1 hr⟩

/-- The arrows over a small set of arrows are represented by a small family, as far as locality of
objects is concerned. -/
private theorem exists_representatives {E X : SSet.{u}} [E.Quasicategory] [X.Quasicategory]
    {r : E ⟶ X} (hr : IsRightFibration r) (hE : PresheafAmbient.AdmitsSmallColimits.{w, u} E)
    (hX : ∀ x y : X _⦋0⦌, Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y))
    (T : Set ((Δ[1] : SSet.{u}) ⟶ X)) [Small.{w} T] {t : E _⦋0⦌}
    (ht : LeanFormalizations.Quasicategories.IsFinal E t) :
    ∃ (ι : Type u) (_ : Small.{w} ι) (F : ι → ((Δ[1] : SSet.{u}) ⟶ E)), (∀ i, F i ≫ r ∈ T) ∧
      ∀ y, (∀ i, IsIso (nativePrecomposition y (F i))) →
        ∀ l, l ≫ r ∈ T → IsIso (nativePrecomposition y l) := by
  let Q := Σ f : T, (HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv f.val)) ⟶
    HomotopyCategory.mk (r.app (op ⦋0⦌) t))
  let R (q : Q) (l : (Δ[1] : SSet.{u}) ⟶ E) : Prop := l ≫ r = q.1.val ∧
    ∃ (hb : HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv q.1.val)) =
        HomotopyCategory.mk (r.app (op ⦋0⦌) (E.δ 0 (SSet.yonedaEquiv l))))
      (d : Edge (E.δ 0 (SSet.yonedaEquiv l)) t), eqToHom hb ≫ homMk (d.map r) = q.2
  have : Small.{w} Q := small_sigma _
  choose F hF using fun q : {q : Q // ∃ l, R q l} ↦ q.property
  refine ⟨{q : Q // ∃ l, R q l}, inferInstance, F,
    fun q ↦ (hF q).1 ▸ q.val.1.property, fun y hy l hl ↦ ?_⟩
  obtain ⟨d, hd₁, hd₀⟩ := ht.exists_hom (E.δ 0 (SSet.yonedaEquiv l))
  let d : Edge (E.δ 0 (SSet.yonedaEquiv l)) t := Edge.mk d hd₁ hd₀
  have hb : HomotopyCategory.mk (X.δ 0 (SSet.yonedaEquiv (l ≫ r))) =
      HomotopyCategory.mk (r.app (op ⦋0⦌) (E.δ 0 (SSet.yonedaEquiv l))) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg HomotopyCategory.mk (((Edge.mk' (SSet.yonedaEquiv l)).map r).tgt_eq)
  let q : {q : Q // ∃ l, R q l} := ⟨⟨⟨l ≫ r, hl⟩, eqToHom hb ≫ homMk (d.map r)⟩, l, rfl, hb, d, rfl⟩
  obtain ⟨h₁, hb', d', hd'⟩ := hF q
  replace hd' : eqToHom hb' ≫ homMk (d'.map r) = eqToHom hb ≫ homMk (d.map r) := hd'
  obtain ⟨α, β, hα, hβ, hsq⟩ := exists_iso_square hr (Edge.mk' (SSet.yonedaEquiv l))
    (Edge.mk' (SSet.yonedaEquiv (F q))) (by
      change r.app _ (SSet.yonedaEquiv l) = r.app _ (SSet.yonedaEquiv (F q))
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, h₁]) d d' (hb.symm.trans hb') (by
        rw [← eqToHom_trans hb.symm hb', Category.assoc, hd', eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp])
  have h := mem_of_square (hasInitialObject hE)
    (isStronglySaturated_isIso_nativePrecomposition hE y) hα hβ hsq
  rw [Edge.mk'_edge, Edge.mk'_edge, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact h (hy q)

end SaturatedFactorization

open LocalEquivalences in
/-- The inverse image of a saturated class of arrows under a functor that preserves small colimits
is saturated. -/
theorem IsSaturated.preimage {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{w, u} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{w, u} F)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ D)} (hS : IsSaturated.{u, w} S) :
    IsSaturated.{u, w} {f | f ≫ F ∈ S} where
  pushout {s} hs h0 := by
    have : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_pushoutShape
    have hs' : IsColimitDiagram
        (arrowCoherentPushoutSquare (s ≫ (ihom (Δ[1] : SSet.{u})).map F)) := by
      rw [arrowSquare_postcomp]
      exact hF _ hs
    have h := hS.pushout hs' (by
      simp only [NatTrans.comp_app_apply, postcomp_arrow_vertex]
      exact h0)
    simpa only [Set.mem_ofPred_eq, NatTrans.comp_app_apply, postcomp_arrow_vertex] using h
  colimit {K q} hK hq h0 := by
    have hq' := isColimitDiagram_postcomp_arrows F hC hD hF hq
    have h0' (x : K _⦋0⦌) : edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫
        (q ≫ (ihom (Δ[1] : SSet.{u})).map F)).app (op ⦋0⦌) x) ∈ S := by
      simp only [← Category.assoc, NatTrans.comp_app_apply, postcomp_arrow_vertex]
      exact h0 x
    have hApex : edgeOfArrowVertex ((q ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌)
        (simplicialRightConeVertex K)) =
        edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≫ F :=
      postcomp_arrow_vertex F _
    exact (congrArg (· ∈ S) hApex).mp (hS.colimit hK hq' h0')
  equivalence {f} hf := hS.equivalence (by
    have h : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv f)).map F)) :=
      ((mapHomotopyCategory F).mapIso (@asIso _ _ _ _ _ hf)).isIso_hom
    exact isIso_homMk_of_edge_eq ((Edge.mk' (SSet.yonedaEquiv f)).map F)
      (Edge.mk' (SSet.yonedaEquiv (f ≫ F))) (SSet.yonedaEquiv_comp f F).symm h)
  comp s h₂ h₀ := by
    have h := hS.comp (s ≫ F)
    simp only [← Category.assoc] at h
    exact h h₂ h₀

namespace SaturatedFactorization

set_option backward.isDefEq.respectTransparency false

/-- Orthogonality to an arrow `g` with target `z`, for `g` given as an object of the slice. -/
private theorem isOrthogonal_of_forall_isIso {C : SSet.{u}} [C.Quasicategory]
    (f g : (Δ[1] : SSet.{u}) ⟶ C) {z : C _⦋0⦌} (hz : edgeTarget g = z)
    (y : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hy : (simplicialOvercategoryVertexEquiv _ y).val = (simplicialJoinStdIso 0 0).hom ≫ g)
    [(simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (h : ∀ l, l ≫ simplicialOvercategoryProjection _ = f → IsIso (nativePrecomposition y l)) :
    IsOrthogonal f g := by
  subst hz
  obtain rfl : y = edgeToOvercategoryVertex g := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [hy, edgeToOvercategoryVertex, Equiv.apply_symm_apply]
  exact (isOrthogonal_iff_forall_isIso_nativePrecomposition f g).2 h

/-- An edge of the slice over `z` as a `2`-simplex. -/
private theorem exists_simplex {C : SSet.{u}} {z : C _⦋0⦌}
    {x y : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (e : Edge x y) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ σ =
        SSet.yonedaEquiv.symm e.edge ≫ simplicialOvercategoryProjection _ ∧
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) ≫ σ =
        (simplicialOvercategoryVertexEquiv _ x).val ∧
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) ≫ σ =
        (simplicialOvercategoryVertexEquiv _ y).val := by
  let a := simplicialOvercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm e.edge)
  have hδ (i : Fin 2) : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc ≫
      (simplicialJoinStdIso 1 0).inv ≫ a.val = (simplicialOvercategoryHomEquiv _ _
        (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge)).val := by
    rw [← Category.assoc, ← map_δ_std, Category.assoc, Iso.hom_inv_id_assoc,
      simplicialOvercategoryHomEquiv_naturality, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨(simplicialJoinStdIso 1 0).inv ≫ a.val, ?_, ?_, ?_⟩
  · rw [← inl_std_one, Category.assoc, Iso.hom_inv_id_assoc,
      simplicialOvercategoryProjection_homEquiv]
  · refine (hδ 1).trans ?_
    rw [e.δ_one_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val]
  · refine (hδ 0).trans ?_
    rw [e.δ_zero_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val]

private theorem exists_filtered_wellOrder {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    ∃ (J : Type (max v w)) (_ : LinearOrder J), WellFoundedLT J ∧ Nonempty J ∧ NoMaxOrder J ∧
      Small.{w} J ∧ IsKappaFiltered (nerve J) κ := by
  have := Cardinal.noMaxOrder hκ.aleph0_le
  have : Nonempty κ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
    exact (Cardinal.aleph0_pos.trans_le hκ.aleph0_le).ne'
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hw : WellFoundedLT (ULift.{max v w} κ.ord.ToType) :=
    ⟨(InvImage.wf ULift.down wellFounded_lt).apply⟩
  refine ⟨ULift.{max v w} κ.ord.ToType, inferInstance, hw, inferInstance, ?_, inferInstance, ?_⟩
  · exact ⟨fun a ↦ (exists_gt a.down).imp' ULift.up fun _ h ↦ h⟩
  · rw [isKappaFiltered_nerve_iff hκ]
    exact fun S hS ↦ ⟨⟨IsCardinalFiltered.max (fun a : S ↦ a.val.down) hS⟩,
      fun a ha ↦ ULift.down_le.1 <| leOfHom
        (IsCardinalFiltered.toMax (fun a : S ↦ a.val.down) hS ⟨a, ha⟩)⟩

private theorem δ_zero_comp {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const (edgeTarget f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  refine congrArg (f.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- Every arrow factors as an arrow in `S` followed by one right orthogonal to `T`, for a small set
`T` of arrows in the saturated class `S` with compact endpoints. -/
private theorem exists_factorization {C : SSet.{max v w}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, max v w} C)
    (hsmall : IsLocallySmallQuasicategory.{w, max v w} C) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {S : Set ((Δ[1] : SSet.{max v w}) ⟶ C)} (hS : IsSaturated.{max v w, w} S)
    (T : Set ((Δ[1] : SSet.{max v w}) ⟶ C)) [Small.{w} T] (hTS : T ⊆ S)
    (hT : ∀ f ∈ T, ∀ i : (Δ[1] : SSet.{max v w}) _⦋0⦌,
      IsKappaCompactObject.{max v w, w, w} κ (f.app (op ⦋0⦌) i))
    (h : (Δ[1] : SSet.{max v w}) ⟶ C) :
    ∃ σ : (Δ[2] : SSet.{max v w}) ⟶ C, stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧
      stdSimplex.δ (2 : Fin 3) ≫ σ ∈ S ∧ stdSimplex.δ (0 : Fin 3) ≫ σ ∈ rightOrthogonal T := by
  let z := edgeTarget h
  let q : (Δ[0] : SSet.{max v w}) ⟶ C := SSet.const z
  have := quasicategory_simplicialOvercategory q
  have hE : PresheafAmbient.AdmitsSmallColimits.{w, max v w} (simplicialOvercategory q) :=
    admitsSmallColimits_simplicialOvercategory (@hC) q
  have hS' := hS.preimage (simplicialOvercategoryProjection q) hE hC
    (preservesSmallColimits_simplicialOvercategoryProjection hC q)
  have hr : IsRightFibration (simplicialOvercategoryProjection q) :=
    isRightFibration_simplicialOvercategoryProjection q
  obtain ⟨ι, _, F, hF, hloc⟩ := exists_representatives hr hE (small_hom hsmall) T
    (isFinal_overcategoryVertex_id z)
  obtain ⟨J, _, _, _, _, _, hJ⟩ := exists_filtered_wellOrder.{v, w} hκ
  have hJ' : IsKappaFiltered (nerve J) (Cardinal.lift.{max v w} κ) :=
    (isKappaFiltered_lift_iff _ _).2 hJ
  have hfilt : HasSmallKappaFilteredColimits.{max v w, w, w} C κ :=
    ⟨inferInstance, hκ, fun _ p ↦ hC p⟩
  obtain ⟨y, e, he, hy⟩ := hS'.exists_edge_forall_isIso_nativePrecomposition hE
    (small_hom (isLocallySmallQuasicategory_simplicialOvercategory hsmall q)) hJ' F
    (fun i ↦ hTS (hF i)) (fun i j ↦ isKappaCompactObject_lift_iff.2
      (isKappaCompactObject_simplicialOvercategory hfilt q _ (hT _ (hF i) j)))
    (edgeToOvercategoryVertex h)
  obtain ⟨σ, h₂, h₁, h₀⟩ := exists_simplex e
  refine ⟨σ, ?_, h₂ ▸ he, fun f hf ↦ isOrthogonal_of_forall_isIso f _ ?_ y h₀.symm fun l hl ↦
    hloc y hy l (hl ▸ hf)⟩
  · rw [← cancel_epi (simplicialJoinStdIso 0 0).hom, h₁, edgeToOvercategoryVertex,
      Equiv.apply_symm_apply]
  · have hz : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.const z := by
      rw [← inr_std, Category.assoc, h₀]
      exact (simplicialOvercategoryVertexEquiv q y).property
    rw [δ_zero_comp] at hz
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hz

private theorem subset_leftOrthogonal_iff {C : SSet.{u}} {S R : Set ((Δ[1] : SSet.{u}) ⟶ C)} :
    S ⊆ leftOrthogonal R ↔ R ⊆ rightOrthogonal S :=
  ⟨fun h _ hg _ hf ↦ h hf _ hg, fun h _ hf _ hg ↦ h hg _ hf⟩

end SaturatedFactorization

open SaturatedFactorization in
/-- An arrow is right orthogonal to the saturated class generated by `T` if and only if it is right
orthogonal to `T`. -/
theorem rightOrthogonal_saturatedClosure {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (T : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    rightOrthogonal (saturatedClosure.{u, w} T) = rightOrthogonal T :=
  Set.Subset.antisymm (fun _ hg f hf ↦ hg f (subset_saturatedClosure T hf))
    (subset_leftOrthogonal_iff.1 ((saturatedClosure_subset_iff
      (isSaturated_leftOrthogonal hC _)).2 (subset_leftOrthogonal_iff.2 subset_rfl)))

open SaturatedFactorization in
/-- Let `C` be a locally small quasicategory with small colimits and `T` a small set of arrows whose
endpoints are `κ`-compact. The saturated class generated by `T` and the class of arrows right
orthogonal to `T` form a factorization system. -/
theorem isFactorizationSystem_saturatedClosure {C : SSet.{max v w}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, max v w} C)
    (hsmall : IsLocallySmallQuasicategory.{w, max v w} C) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (T : Set ((Δ[1] : SSet.{max v w}) ⟶ C)) [Small.{w} T]
    (hT : ∀ f ∈ T, ∀ i : (Δ[1] : SSet.{max v w}) _⦋0⦌,
      IsKappaCompactObject.{max v w, w, w} κ (f.app (op ⦋0⦌) i)) :
    IsFactorizationSystem (saturatedClosure.{max v w, w} T) (rightOrthogonal T) := by
  have hS := isSaturated_saturatedClosure.{max v w, w} T
  refine isFactorizationSystem_of_isOrthogonal_of_exists (fun {f g} hf hg ↦ ?_)
    (exists_factorization hC hsmall hκ hS T (subset_saturatedClosure T) hT)
    (fun σ h₂ h₀ ↦ hS.comp σ h₂ (hS.equivalence h₀)) fun σ h₀ h₂ ↦ ?_
  · rw [← rightOrthogonal_saturatedClosure.{max v w, w} hC] at hg
    exact hg f hf
  · exact mem_rightOrthogonal_comp σ (mem_rightOrthogonal_of_isEquivalenceEdge h₂) h₀

namespace SaturatedFactorization

/-- Every object of an accessible quasicategory is compact for some small regular cardinal. -/
private theorem exists_isKappaCompactObject {C : SSet.{max v w}} [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{w, max v w} C)
    (hC' : PresheafAmbient.AdmitsSmallColimits.{w, max v w} C) (x : C _⦋0⦌) :
    ∃ κ : Cardinal.{w}, IsKappaCompactObject.{max v w, w, w} κ x := by
  obtain ⟨κ, -, B, _, _, f, -, hf, hgen⟩ := hC.2
  obtain ⟨K, hK, hKf, d, c, hcd, hc, ⟨e⟩⟩ := hgen x
  have : Small.{w} K.N := by
    have (n : ℕ) : Small.{w} (K _⦋n⦌) := hK (op ⦋n⦌)
    refine small_of_injective (β := Σ n : ℕ, K _⦋n⦌) (f := fun s ↦ ⟨s.dim, s.simplex⟩) ?_
    intro s₁ s₂ h
    obtain ⟨n₁, x₁, rfl⟩ := s₁.mk_surjective
    obtain ⟨n₂, x₂, rfl⟩ := s₂.mk_surjective
    obtain rfl : n₁ = n₂ := congrArg Sigma.fst h
    obtain rfl : x₁ = x₂ := Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)
    rfl
  let τ : Cardinal.{w} := Order.succ (max (max Cardinal.aleph0 κ) (Cardinal.mk (Shrink.{w} K.N)))
  have hτ : τ.IsRegular := Cardinal.isRegular_succ ((le_max_left _ _).trans (le_max_left _ _))
  have hκτ : κ ≤ τ := ((le_max_right _ _).trans (le_max_left _ _)).trans (Order.le_succ _)
  have hKτ : HasCardinalLT K.N (Cardinal.lift.{max v w} τ) := by
    rw [hasCardinalLT_lift_iff, HasCardinalLT,
      Cardinal.lift_mk_eq'.2 ⟨equivShrink.{w} K.N⟩, Cardinal.lift_lt]
    exact (le_max_right _ _).trans_lt (Order.lt_succ _)
  refine ⟨τ, IsKappaCompactObject.of_iso e (isKappaCompactObject_lift_iff.{_, _, _, max v w}.1 ?_)⟩
  have h := IsKappaCompactObject.of_isColimitDiagram.{max v w, w} (κ := Cardinal.lift.{max v w} τ)
    ⟨inferInstance, hτ.lift, fun _ p ↦ hC' p⟩ hKτ c hc fun k ↦ by
      rw [hcd]
      exact isKappaCompactObject_lift_iff.2 ((hf _).of_le hτ hκτ)
  exact h

/-- The endpoints of a small set of arrows of an accessible quasicategory are compact for one small
regular cardinal. -/
private theorem exists_isKappaCompactObject_endpoints {C : SSet.{max v w}} [C.Quasicategory]
    (hC : IsAccessibleQuasicategory.{w, max v w} C)
    (hC' : PresheafAmbient.AdmitsSmallColimits.{w, max v w} C)
    (T : Set ((Δ[1] : SSet.{max v w}) ⟶ C)) [Small.{w} T] :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ f ∈ T, ∀ i : (Δ[1] : SSet.{max v w}) _⦋0⦌,
      IsKappaCompactObject.{max v w, w, w} κ (f.app (op ⦋0⦌) i) := by
  choose κ hκ using exists_isKappaCompactObject.{v, w} hC hC'
  let I := Shrink.{w} (T × (Δ[1] : SSet.{max v w}) _⦋0⦌)
  let g (i : I) : Cardinal.{w} :=
    κ (((equivShrink _).symm i).1.val.app (op ⦋0⦌) ((equivShrink _).symm i).2)
  have hτ := Cardinal.isRegular_succ (le_max_left Cardinal.aleph0 (Cardinal.sum g))
  refine ⟨_, hτ, fun f hf i ↦
    (hκ _).of_le hτ (le_trans ?_ ((le_max_right _ _).trans (Order.le_succ _)))⟩
  have h := Cardinal.le_sum g (equivShrink _ (⟨f, hf⟩, i))
  simpa only [g, Equiv.symm_apply_apply] using h

end SaturatedFactorization

open SaturatedFactorization

/-- **HTT Proposition 5.5.5.7.** Let `C` be a presentable quasicategory and `S` a saturated class of
arrows of small generation. Then `S` and the class of arrows right orthogonal to `S` form a
factorization system. -/
theorem IsPresentableQuasicategory.isFactorizationSystem_of_isSmallGeneratedSaturated
    {C : SSet.{max v w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max v w} C)
    {S : Set ((Δ[1] : SSet.{max v w}) ⟶ C)} (hS : IsSmallGeneratedSaturated.{max v w, w} S) :
    IsFactorizationSystem S (rightOrthogonal S) := by
  obtain ⟨T, _, -, rfl⟩ := hS
  obtain ⟨κ, hκ, hT⟩ := exists_isKappaCompactObject_endpoints.{v, w} hC.1 hC.2 T
  rw [rightOrthogonal_saturatedClosure.{max v w, w} hC.2]
  exact isFactorizationSystem_saturatedClosure.{v, w} hC.2 hC.1.1 hκ T hT

/-- **HTT Corollary 5.5.5.8.** Let `S` be a saturated class of small generation in a presentable
quasicategory, and let `σ` be a triangle with edges `f : X → Y`, `g : Y → Z` and `h : X → Z`. If `f`
and `h` belong to `S`, then so does `g`. -/
theorem IsPresentableQuasicategory.mem_of_isSmallGeneratedSaturated
    {C : SSet.{max v w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max v w} C)
    {S : Set ((Δ[1] : SSet.{max v w}) ⟶ C)} (hS : IsSmallGeneratedSaturated.{max v w, w} S)
    (σ : (Δ[2] : SSet.{max v w}) ⟶ C) (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ S)
    (hh : stdSimplex.δ (1 : Fin 3) ≫ σ ∈ S) : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ S := by
  have h := (hC.isFactorizationSystem_of_isSmallGeneratedSaturated hS).left_eq_leftOrthogonal
  rw [h] at hf hh ⊢
  exact (mem_leftOrthogonal_triangle_iff σ hf).2 hh

/-- **HTT Lemma 5.5.5.14.** Let `S` be a saturated class of small generation in a presentable
quasicategory. Every object has an arrow in `S` to an `S`-local object. -/
theorem IsPresentableQuasicategory.exists_edge_mem_isLocal
    {C : SSet.{max v w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{w, max v w} C)
    {S : Set ((Δ[1] : SSet.{max v w}) ⟶ C)} (hS : IsSmallGeneratedSaturated.{max v w, w} S)
    (x : C _⦋0⦌) :
    ∃ (y : C _⦋0⦌) (e : Edge x y),
      SSet.yonedaEquiv.symm e.edge ∈ S ∧ LocalEquivalences.IsLocal S y := by
  obtain ⟨T, _, -, rfl⟩ := hS
  obtain ⟨κ, hκ, hT⟩ := exists_isKappaCompactObject_endpoints.{v, w} hC.1 hC.2 T
  obtain ⟨J, _, _, _, _, _, hJ⟩ := exists_filtered_wellOrder.{v, w} hκ
  have hJ' : IsKappaFiltered (nerve J) (Cardinal.lift.{max v w} κ) :=
    (isKappaFiltered_lift_iff _ _).2 hJ
  obtain ⟨y, e, he, hy⟩ :=
    (isSaturated_saturatedClosure.{max v w, w} T).exists_edge_forall_isIso_nativePrecomposition
      hC.2 (small_hom hC.1.1) hJ' (fun f : T ↦ f.val) (fun f ↦ subset_saturatedClosure T f.2)
      (fun f i ↦ isKappaCompactObject_lift_iff.2 (hT _ f.2 i)) x
  refine ⟨y, e, he, (LocalEquivalences.isLocal_iff_nativePrecomposition _ _).2 fun f hf ↦ ?_⟩
  have h := (isStronglySaturated_isIso_nativePrecomposition hC.2 y).isSaturated
    (hasInitialObject hC.2)
  exact (saturatedClosure_subset_iff h).2 (fun f hf ↦ hy ⟨f, hf⟩) hf

end

end HigherToposTheory
