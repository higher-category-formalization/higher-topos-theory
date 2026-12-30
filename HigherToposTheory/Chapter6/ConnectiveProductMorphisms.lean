module

public import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.HomotopyDimension

/-!
# Finite products of connective morphisms

Let `C` be an ∞-category with the exactness properties of an ∞-topos.

* `ConnectivityAmbient.isNConnective_map_of_isProductDiagram`: a finite product `∏ fₐ` of
  `n`-connective morphisms is `n`-connective. The degree `n` is `-1`, a natural number or `∞`.
* `isLimitDiagram_of_isIso_comparison`: a cone is a limit cone if every morphism from its cone point
  to the one of a limit cone, compatible with the legs, is an equivalence.

For the first statement, replace the factors one at a time. Suppose that `fₐ` is an equivalence for
`a ≠ b`. Then `∏ fₐ` is a retract, over `∏ yₐ`, of the pullback of `f_b : x_b ⟶ y_b` along the
projection `∏ yₐ ⟶ y_b`. So [HTT Proposition
6.5.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=681) applies. Only products and
pullbacks in the homotopy category are used, and no comparison of iterated pullbacks with products.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Products of connective morphisms -/

section Products

variable {A : Type u} {q q' : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C}

/-- The value at `a` of a cone on a set. -/
private abbrev value (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C) (a : A) :
    C _⦋0⦌ :=
  (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)

/-- The leg at `a` in the homotopy category. -/
private abbrev leg (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C) (a : A) :
    HomotopyCategory.mk (limitConeApex q) ⟶ HomotopyCategory.mk (value q a) :=
  homMk (limitConeLeg q (discreteVertex a))

/-- A product of morphisms, all but one of which are equivalences. -/
private theorem isNConnective_of_single (hC : ConnectivityAmbient C) (hq : IsProductDiagram q)
    (hq' : IsProductDiagram q') {n : WithBot (WithTop ℕ)}
    (f : ∀ a, Edge (value q a) (value q' a)) (b : A) (hb : IsNConnective n (f b))
    (hf : ∀ a, a ≠ b → IsIso (homMk (f a))) {g : Edge (limitConeApex q) (limitConeApex q')}
    (hg : ∀ a, homMk g ≫ leg q' a = leg q a ≫ homMk (f a)) : IsNConnective n g := by
  classical
  have := hC.quasicategory
  obtain ⟨P, p₁, p₂, S, hS, hsq⟩ := exists_isPullbackSquare_isSquareWithSides
    hC.isCartesianFibration (limitConeLeg q' (discreteVertex b)) (f b)
  have hp : IsNConnective n p₁ := hC.isNConnective_of_isPullbackSquare hS hsq hb
  have hcomm : homMk p₁ ≫ leg q' b = homMk p₂ ≫ homMk (f b) := hsq.homMk_comp_eq
  obtain ⟨i, hi₁, hi₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right (homMk g) (leg q b)
    (hg b)
  have hr (a : A) : ∃ φ : HomotopyCategory.mk P ⟶ HomotopyCategory.mk (value q a),
      φ ≫ homMk (f a) = homMk p₁ ≫ leg q' a ∧ i ≫ φ = leg q a := by
    by_cases h : a = b
    · subst h
      exact ⟨homMk p₂, hcomm.symm, hi₂⟩
    · have := hf a h
      refine ⟨(homMk p₁ ≫ leg q' a) ≫ inv (homMk (f a)), by simp, ?_⟩
      rw [← Category.assoc, ← Category.assoc, hi₁, hg, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
  choose φ hφ hφ' using hr
  obtain ⟨r, hr⟩ := hq.exists_comp_leg φ
  refine hC.isNConnective_of_retract i r (hq.hom_ext fun a ↦ ?_) hi₁ (hq'.hom_ext fun a ↦ ?_) hp
  · rw [Category.assoc, hr, hφ', Category.id_comp]
  · rw [Category.assoc, hg, ← Category.assoc, hr, hφ]

/-- **Finite products of connective morphisms.** Let `g : ∏ xₐ ⟶ ∏ yₐ` be the product of a finite
family of `n`-connective morphisms `fₐ : xₐ ⟶ yₐ`. Then `g` is `n`-connective. The degree is
arbitrary, including `-1` and `∞`, and the family may be empty. -/
theorem ConnectivityAmbient.isNConnective_map_of_isProductDiagram (hC : ConnectivityAmbient C)
    [Finite A] (hq : IsProductDiagram q) (hq' : IsProductDiagram q') {n : WithBot (WithTop ℕ)}
    (f : ∀ a : A, Edge ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))
      ((simplicialJoinInr _ _ ≫ q').app (op ⦋0⦌) (discreteVertex a)))
    (hf : ∀ a, IsNConnective n (f a)) {g : Edge (limitConeApex q) (limitConeApex q')}
    (hg : ∀ a, homMk g ≫ homMk (limitConeLeg q' (discreteVertex a)) =
      homMk (limitConeLeg q (discreteVertex a)) ≫ homMk (f a)) : IsNConnective n g := by
  classical
  have := hC.quasicategory
  have := Fintype.ofFinite A
  -- Induction on a set `s` such that `fₐ` is an equivalence for `a` outside `s`.
  suffices key : ∀ (s : Finset A)
      (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ C), IsProductDiagram q →
      ∀ f : ∀ a, Edge (value q a) (value q' a), (∀ a, IsNConnective n (f a)) →
      (∀ a, a ∉ s → IsIso (homMk (f a))) → ∀ g : Edge (limitConeApex q) (limitConeApex q'),
      (∀ a, homMk g ≫ leg q' a = leg q a ≫ homMk (f a)) → IsNConnective n g from
    key Finset.univ q hq f hf (fun a ha ↦ (ha (Finset.mem_univ a)).elim) g hg
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro q hq f _ hs g hg
    have (a : A) := hs a (Finset.notMem_empty a)
    obtain ⟨h, hh⟩ := hq.exists_comp_leg fun a ↦ leg q' a ≫ inv (homMk (f a))
    refine isNConnective_of_isIso g ⟨h, hq.hom_ext fun a ↦ ?_, hq'.hom_ext fun a ↦ ?_⟩ n
    · rw [Category.assoc, hh, ← Category.assoc, hg, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hg, ← Category.assoc, hh, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  | insert b s hbs ih =>
    intro q hq f hf hs g hg
    -- The product `q''` has the factor `y_b` at `b` and the factors `xₐ` elsewhere.
    have hz (a : A) : ∃ (z : C _⦋0⦌) (e : Edge (value q a) z) (d : Edge z (value q' a)),
        homMk e ≫ homMk d = homMk (f a) ∧ IsNConnective n d ∧ (a ∉ s → IsIso (homMk d)) ∧
          IsNConnective n e ∧ (a ≠ b → IsIso (homMk e)) := by
      have hid (x : C _⦋0⦌) : IsIso (homMk (Edge.id x)) := by
        rw [HomotopyCategory.homMk_id]
        infer_instance
      by_cases h : a = b
      · exact ⟨_, f a, Edge.id _, by rw [HomotopyCategory.homMk_id, Category.comp_id],
          isNConnective_of_isIso _ (hid _) n, fun _ ↦ hid _, hf a, fun h' ↦ (h' h).elim⟩
      · exact ⟨_, Edge.id _, f a, by rw [HomotopyCategory.homMk_id, Category.id_comp], hf a,
          fun h' ↦ hs a (by simp [h, h']), isNConnective_of_isIso _ (hid _) n, fun _ ↦ hid _⟩
    choose z e d hed hd hd' he he' using hz
    obtain ⟨q'', hz, hq''⟩ := hC.exists_isProductDiagram z
    have hz' (a : A) : value q'' a = z a := by rw [value, hz, discreteDiagram_app_zero]
    obtain rfl : z = value q'' := funext fun a ↦ (hz' a).symm
    obtain ⟨k, hk⟩ := hq''.exists_comp_leg fun a ↦ leg q a ≫ homMk (e a)
    obtain ⟨l, hl⟩ := hq'.exists_comp_leg fun a ↦ leg q'' a ≫ homMk (d a)
    have hkl : k ≫ l = homMk g := hq'.hom_ext fun a ↦ by
      rw [Category.assoc, hl, ← Category.assoc, hk, Category.assoc, hed, hg]
    obtain ⟨k', hk'⟩ : ∃ k' : Edge (limitConeApex q) (limitConeApex q''), homMk k' = k :=
      exists_edge_of_homotopyCategory_hom k
    obtain ⟨l', hl'⟩ : ∃ l' : Edge (limitConeApex q'') (limitConeApex q'), homMk l' = l :=
      exists_edge_of_homotopyCategory_hom l
    subst hk' hl'
    exact hC.isNConnective_comp hkl (isNConnective_of_single hC hq hq'' e b (he b) he' hk)
      (ih q'' hq'' d hd hd' l' hl)

end Products

/-! ### Recognition of limit cones -/

section Recognition

variable {K : SSet.{u}}

private theorem triangle_congr {x y z x' y' z' : C _⦋0⦌} {l : Edge x y} {e : Edge y z}
    {m : Edge x z} {l' : Edge x' y'} {e' : Edge y' z'} {m' : Edge x' z'} (hl : l.edge = l'.edge)
    (he : e.edge = e'.edge) (hm : m.edge = m'.edge) (h : homMk l ≫ homMk e = homMk m) :
    homMk l' ≫ homMk e' = homMk m' := by
  obtain rfl : x = x' := by rw [← l.src_eq, hl, l'.src_eq]
  obtain rfl : y = y' := by rw [← l.tgt_eq, hl, l'.tgt_eq]
  obtain rfl : z = z' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  rwa [← Edge.ext hl, ← Edge.ext he, ← Edge.ext hm]

/-- **Recognition of limit cones.** Let `c` and `c'` be cones on the same diagram, and let `c'` be a
limit cone. If every morphism from the cone point of `c` to the one of `c'` which is compatible with
the legs in the homotopy category is an equivalence, then `c` is a limit cone. The legs of `c'` are
given by their underlying `1`-simplices, since the two diagrams are only propositionally equal. -/
theorem isLimitDiagram_of_isIso_comparison [C.Quasicategory]
    {c c' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} (hc' : IsLimitDiagram c')
    (hcc' : simplicialJoinInr _ _ ≫ c' = simplicialJoinInr _ _ ≫ c)
    (h : ∀ χ : HomotopyCategory.mk (limitConeApex c) ⟶ HomotopyCategory.mk (limitConeApex c'),
      (∀ (k : K _⦋0⦌) (l : Edge (limitConeApex c')
        ((simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c).app (op ⦋0⦌) k)),
          l.edge = (limitConeLeg c' k).edge → χ ≫ homMk l = homMk (limitConeLeg c k)) → IsIso χ) :
    IsLimitDiagram c := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c
  let π := simplicialOvercategoryProjection p
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let v' := (simplicialOvercategoryVertexEquiv p).symm ⟨c', hcc'⟩
  let := quasicategory_simplicialOvercategory p
  have hv' : IsFinal _ v' := by
    have key {r : K ⟶ C} (hr : simplicialJoinInr _ _ ≫ c' = r) :
        IsFinal _ ((simplicialOvercategoryVertexEquiv r).symm ⟨c', hr⟩) := by
      subst hr
      exact hc'
    exact key hcc'
  obtain ⟨e₁, he₁, he₀⟩ := hv'.exists_hom v
  let e : Edge v v' := Edge.mk e₁ he₁ he₀
  have hval (d : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hd) :
      (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm
        ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩))).val = d := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  have hπ (d : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hd) :
      π.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩) = limitConeApex d := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv, hval,
      Equiv.symm_apply_apply]
  let ρ : Edge (limitConeApex c) (limitConeApex c') := (e.map π).ofEq (hπ c rfl) (hπ c' hcc')
  have hρ : IsIso (homMk ρ) := by
    refine h _ fun k l hl ↦ ?_
    let y := p.app (op ⦋0⦌) k
    let res : simplicialOvercategory p ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ C) :=
      simplicialOvercategoryRestrict (SSet.const k) (SSet.const_comp _ _)
    have hleg (d : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) (hd) :
        (overVertexEdgeStruct y (res.app (op ⦋0⦌)
          ((simplicialOvercategoryVertexEquiv p).symm ⟨d, hd⟩))).edge =
            (limitConeLeg d k).edge := by
      rw [limitConeLeg_edge]
      change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryVertexEquiv _ _).val) = SSet.yonedaEquiv _
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_restrict, hval]
    refine triangle_congr ?_ ((hleg c' hcc').trans hl.symm) (hleg c rfl)
      (overEdge_comp_homMk y (e.map res))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryRestrict_projection (SSet.const k) (SSet.const_comp _ p))
        (op ⦋1⦌)) e.edge
  have he : IsIso (homMk e) := by
    refine isIso_homMk_of_isRightFibration π (isRightFibration_simplicialOvercategoryProjection _) e
      ?_
    exact isIso_homMk_of_edge_eq ρ (e.map π) rfl hρ
  exact isFinal_of_nonempty_iso hv' ⟨(asIso (homMk e)).symm⟩

end Recognition

end

end HigherToposTheory
