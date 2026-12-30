module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
public import HigherToposTheory.Chapter6.SelfProductSquares

import HigherToposTheory.Chapter6.ConnectiveMorphisms

/-!
# Connective and truncated morphisms under left exact functors

Let `p : w ⟶ y` be a morphism with self-product `Q = w ×_y w` and diagonal `δ : w ⟶ Q`. For
`m ≥ -1` (including `∞`), `p` is `(m + 1)`-connective if and only if `p` is an effective epimorphism and `δ` is
`m`-connective ([HTT Proposition
6.5.1.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=682)). We state this for an arbitrary
pullback square, and we allow every section of the first projection `Q ⟶ w` in place of the diagonal
(`ConnectivityAmbient.isNConnective_iff_of_relativeDiagonal`). For `k ≥ -1`, `p` is
`k`-truncated if and only if `δ` is `(k - 1)`-truncated ([HTT Lemma
5.5.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514)).

Left exact functors preserve pullback squares and diagonals. So by induction

* a left exact functor which preserves effective epimorphisms preserves `m`-connective morphisms
  (`ConnectivityAmbient.isNConnective_map_of_isLeftExact`),
* a family of left exact functors which detects effective epimorphisms detects `m`-connective
  morphisms (`ConnectivityAmbient.isNConnective_of_forall_map`), and
* a family of left exact functors which detects equivalences detects `k`-truncated morphisms
  (`isTruncatedMorphism_of_forall_map`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory

variable {C D : SSet.{u}}

/-! ### Connective morphisms -/

section Connective

variable {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {Q w y : C _⦋0⦌} {q₁ q₂ : Edge Q w} {p : Edge w y}
  {δ : Edge w Q}

/-- **HTT Proposition 6.5.1.18** for a pullback square. Let `Q` be the self-product of `w` over `y`,
with projections `q₁` and `q₂`, and let `δ : w ⟶ Q` be a section of `q₁`, for example the diagonal.
Then `p : w ⟶ y` is `(m + 1)`-connective if and only if `p` is an effective epimorphism and `δ` is
`m`-connective. -/
theorem ConnectivityAmbient.isNConnective_succ_iff_of_isPullbackSquare
    (hC : ConnectivityAmbient C) (hs : IsPullbackSquare s) (h : IsSquareWithSides s q₁ q₂ p p)
    (hδ : homMk δ ≫ homMk q₁ = 𝟙 _) (m : ℕ) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p ↔
      IsEffectiveEpimorphism p ∧ IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) δ := by
  let := hC.quasicategory
  have hid (n : WithBot (WithTop ℕ)) : IsNConnective n (Edge.id w) :=
    isNConnective_of_isIso _ (by rw [HomotopyCategory.homMk_id]; infer_instance) n
  have hδ' : homMk δ ≫ homMk q₁ = homMk (Edge.id w) :=
    hδ.trans (HomotopyCategory.homMk_id w).symm
  constructor
  · intro hp
    exact ⟨((isNConnective_coe_iff p _).1 hp).1, hC.isNConnective_of_comp_of_succ hδ'
      (hC.isNConnective_of_isPullbackSquare hs h hp) (hid _)⟩
  · rintro ⟨hp, hδm⟩
    exact (hC.isNConnective_iff_of_isPullbackSquare hs h hp).1
      (hC.isNConnective_succ_of_comp hδ' hδm (hid _))

/-- **HTT Proposition 6.5.1.18** (all degrees). For a self-pullback of `p`, the diagonal
`δ` is a section of the first projection. In fact any such section works. Writing the degree as
`Order.succ m` includes degree zero (`m = ⊥`) and infinity (`m = ⊤`). -/
theorem ConnectivityAmbient.isNConnective_iff_of_relativeDiagonal
    (hC : ConnectivityAmbient C) (hs : IsPullbackSquare s) (h : IsSquareWithSides s q₁ q₂ p p)
    (hδ : homMk δ ≫ homMk q₁ = 𝟙 _) (m : WithBot (WithTop ℕ)) :
    IsNConnective (Order.succ m) p ↔ IsEffectiveEpimorphism p ∧ IsNConnective m δ := by
  have section_iff := hC.isNConnective_iff_of_section hδ m
  constructor
  · intro hp
    refine ⟨?_, section_iff.mp (hC.isNConnective_of_isPullbackSquare hs h hp)⟩
    cases m with
    | bot =>
      rw [WithBot.orderSucc_bot] at hp
      exact (isNConnective_zero_iff p).mp hp
    | coe k =>
      rw [WithBot.orderSucc_coe] at hp
      exact ((isNConnective_coe_iff p _).mp hp).1
  · rintro ⟨hepi, hd⟩
    exact (hC.isNConnective_iff_of_isPullbackSquare hs h hepi).mp (section_iff.mpr hd)

/-- **HTT Proposition 6.5.1.18** for an ∞-topos, including the infinite degree. -/
theorem IsInfinityTopos.isNConnective_iff_of_relativeDiagonal
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {square : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} {a b t : X _⦋0⦌}
    {r₁ r₂ : Edge t a} {f : Edge a b} {d : Edge a t}
    (hs : IsPullbackSquare square) (h : IsSquareWithSides square r₁ r₂ f f)
    (hd : homMk d ≫ homMk r₁ = 𝟙 _) (m : WithBot (WithTop ℕ)) :
    IsNConnective (Order.succ m) f ↔ IsEffectiveEpimorphism f ∧ IsNConnective m d :=
  hX.connectivityAmbient.isNConnective_iff_of_relativeDiagonal hs h hd m

/-- Every morphism has a self-product square and a diagonal. -/
private theorem ConnectivityAmbient.exists_selfProduct (hC : ConnectivityAmbient C)
    (p : Edge w y) : ∃ (Q : C _⦋0⦌) (q₁ q₂ : Edge Q w) (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (δ : Edge w Q), IsPullbackSquare s ∧ IsSquareWithSides s q₁ q₂ p p ∧
        homMk δ ≫ homMk q₁ = 𝟙 _ := by
  let := hC.quasicategory
  obtain ⟨Q, q₁, q₂, s, hs, h⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration p p
  obtain ⟨χ, hχ, -⟩ := hs.exists_hom h.left h.top h.bottom h.right (𝟙 _) (𝟙 _) rfl
  obtain ⟨δ, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  exact ⟨Q, q₁, q₂, s, δ, hs, h, hχ⟩

private theorem IsLeftExact.isPullbackSquare_postcomp {F : C ⟶ D} (hF : IsLeftExact F)
    (hs : IsPullbackSquare s) : IsPullbackSquare (s ≫ F) := by
  have h := hF.isLimitDiagram_postcomp (inferInstance : (Λ[2, 2] : SSet.{u}).Finite) hs
  rwa [Category.assoc] at h

private theorem IsSquareWithSides.postcomp {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) (F : C ⟶ D) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have key {a b : C _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨key h.left, key h.top, key h.bottom, key h.right⟩

/-- The diagonal criterion for the image of a morphism under a left exact functor. -/
private theorem ConnectivityAmbient.isNConnective_succ_map_iff (hD : ConnectivityAmbient D)
    {F : C ⟶ D} (hF : IsLeftExact F) (hs : IsPullbackSquare s) (h : IsSquareWithSides s q₁ q₂ p p)
    (hδ : homMk δ ≫ homMk q₁ = 𝟙 _) (m : ℕ) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (p.map F) ↔
      IsEffectiveEpimorphism (p.map F) ∧
        IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (δ.map F) := by
  refine hD.isNConnective_succ_iff_of_isPullbackSquare (hF.isPullbackSquare_postcomp hs)
    (h.postcomp F) ?_ m
  have := congrArg (mapHomotopyCategory F).map hδ
  rwa [Functor.map_comp, CategoryTheory.Functor.map_id] at this

/-- **Preservation of connectivity.** A left exact functor which preserves effective epimorphisms
preserves `m`-connective morphisms. For inverse images of geometric morphisms this is
[HTT Proposition 6.5.1.16(4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=681). -/
theorem ConnectivityAmbient.isNConnective_map_of_isLeftExact (hC : ConnectivityAmbient C)
    (hD : ConnectivityAmbient D) {F : C ⟶ D} (hF : IsLeftExact F)
    (he : ∀ ⦃x y : C _⦋0⦌⦄ (f : Edge x y),
      IsEffectiveEpimorphism f → IsEffectiveEpimorphism (f.map F)) (m : ℕ)
    {x y : C _⦋0⦌} {f : Edge x y} (hf : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map F) := by
  induction m generalizing x y with
  | zero => exact (isNConnective_zero_iff _).2 (he f ((isNConnective_zero_iff f).1 hf))
  | succ m ih =>
    obtain ⟨Q, q₁, q₂, s, δ, hs, h, hδ⟩ := hC.exists_selfProduct f
    obtain ⟨h₁, h₂⟩ := (hC.isNConnective_succ_iff_of_isPullbackSquare hs h hδ m).1 hf
    exact (hD.isNConnective_succ_map_iff hF hs h hδ m).2 ⟨he f h₁, ih h₂⟩

/-- **Detection of connectivity.** If a family of left exact functors detects effective
epimorphisms, then it detects `m`-connective morphisms. -/
theorem ConnectivityAmbient.isNConnective_of_forall_map (hC : ConnectivityAmbient C)
    (hD : ConnectivityAmbient D) {ι : Type w} {F : ι → (C ⟶ D)} (hF : ∀ i, IsLeftExact (F i))
    (he : ∀ ⦃x y : C _⦋0⦌⦄ (f : Edge x y),
      (∀ i, IsEffectiveEpimorphism (f.map (F i))) → IsEffectiveEpimorphism f) (m : ℕ)
    {x y : C _⦋0⦌} {f : Edge x y}
    (hf : ∀ i, IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (f.map (F i))) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
  induction m generalizing x y with
  | zero =>
    exact (isNConnective_zero_iff f).2 (he f fun i ↦ (isNConnective_zero_iff _).1 (hf i))
  | succ m ih =>
    obtain ⟨Q, q₁, q₂, s, δ, hs, h, hδ⟩ := hC.exists_selfProduct f
    have h' i := (hD.isNConnective_succ_map_iff (hF i) hs h hδ m).1 (hf i)
    exact (hC.isNConnective_succ_iff_of_isPullbackSquare hs h hδ m).2
      ⟨he f fun i ↦ (h' i).1, ih fun i ↦ (h' i).2⟩

end Connective

/-! ### Truncated morphisms -/

section Truncated

variable [C.Quasicategory] [D.Quasicategory]

/-- Whether a morphism is `k`-truncated depends only on its edge, not on the names of its
endpoints. -/
theorem isTruncatedMorphism_iff_of_edge {k : ℤ} {x y x' y' : D _⦋0⦌} {f : Edge x y}
    {g : Edge x' y'} (h : f.edge = g.edge) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain rfl : x = x' := by rw [← f.src_eq, ← g.src_eq, h]
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  obtain rfl := Edge.ext h
  rfl

omit [C.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal criterion [HTT Lemma
5.5.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514) for the image of a morphism under
a left exact functor. -/
private theorem IsLeftExact.isTruncatedMorphism_map_iff_diagonal {F : C ⟶ D} (hF : IsLeftExact F)
    {k : ℤ} (hk : -1 ≤ k) {x y : C _⦋0⦌} (f : Edge x y)
    {vQ : (simplicialOvercategory (cospanDiag f)) _⦋0⦌} (hvQ : IsInfinityLimit (cospanDiag f) vQ)
    (δ : Edge (selfPullbackVertex f) vQ) :
    IsTruncatedMorphism k (f.map F) ↔ IsTruncatedMorphism (k - 1)
      ((δ.map (simplicialOvercategoryProjection (cospanDiag f))).map F) := by
  have hcospan : cospanDiag f ≫ F = cospanDiag (f.map F) := by
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, horn₂₂_ι₀₂_comp_cospanDiag]
      exact SSet.yonedaEquiv_symm_comp f.edge F
    · rw [← Category.assoc, horn₂₂_ι₁₂_comp_cospanDiag, horn₂₂_ι₁₂_comp_cospanDiag]
      exact SSet.yonedaEquiv_symm_comp f.edge F
  let Φ : simplicialOvercategory (cospanDiag f) ⟶ simplicialOvercategory (cospanDiag (f.map F)) :=
    simplicialOvercategoryChange (cospanDiag f) (𝟙 _) F (by rw [Category.id_comp, hcospan])
  have hΦ : Φ ≫ simplicialOvercategoryProjection (cospanDiag (f.map F)) =
      simplicialOvercategoryProjection (cospanDiag f) ≫ F :=
    simplicialOvercategoryChange_projection (cospanDiag f) (𝟙 _) F _
  have hv (v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌) :
      (simplicialOvercategoryVertexEquiv (cospanDiag (f.map F)) (Φ.app (op ⦋0⦌) v)).val =
        (simplicialOvercategoryVertexEquiv (cospanDiag f) v).val ≫ F := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_change,
      show simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) = 𝟙 _ from
        simplicialJoinBifunctor.map_id _,
      Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val]
  have hself : Φ.app (op ⦋0⦌) (selfPullbackVertex f) = selfPullbackVertex (f.map F) := by
    apply (simplicialOvercategoryVertexEquiv (cospanDiag (f.map F))).injective
    apply Subtype.ext
    rw [hv]
    have h₀ : (simplicialOvercategoryVertexEquiv (cospanDiag f) (selfPullbackVertex f)).val =
        selfPullbackCone f :=
      congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
    have h₁ : (simplicialOvercategoryVertexEquiv (cospanDiag (f.map F))
        (selfPullbackVertex (f.map F))).val = selfPullbackCone (f.map F) :=
      congrArg Subtype.val
        ((simplicialOvercategoryVertexEquiv (cospanDiag (f.map F))).apply_symm_apply _)
    rw [h₀, h₁]
    apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
    · dsimp only [selfPullbackCone]
      rw [← Category.assoc, LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc,
        LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
      rfl
    · dsimp only [selfPullbackCone]
      rw [← Category.assoc, LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc,
        LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc, Category.assoc,
        SSet.yonedaEquiv_symm_comp]
      rfl
  have hlim : IsInfinityLimit (cospanDiag (f.map F)) (Φ.app (op ⦋0⦌) vQ) := by
    rw [isInfinityLimit_iff_isLimitDiagram, hv]
    exact hF.isLimitDiagram_postcomp (inferInstance : (Λ[2, 2] : SSet.{u}).Finite)
      ((isInfinityLimit_iff_isLimitDiagram (cospanDiag f) vQ).1 hvQ)
  let δ' : Edge (selfPullbackVertex (f.map F)) (Φ.app (op ⦋0⦌) vQ) :=
    Edge.mk (δ.map Φ).edge ((δ.map Φ).src_eq.trans hself) (δ.map Φ).tgt_eq
  refine (isTruncatedMorphism_iff_diagonal hk (f.map F) hlim δ').trans
    (isTruncatedMorphism_iff_of_edge ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌)) δ.edge

/-- **Detection of truncated morphisms.** If a family of left exact functors detects equivalences,
then it detects `k`-truncated morphisms for every `k ≥ -2`. The source is assumed to have pullbacks.
-/
theorem isTruncatedMorphism_of_forall_map
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) {ι : Type w}
    {F : ι → (C ⟶ D)} (hF : ∀ i, IsLeftExact (F i))
    (he : ∀ ⦃x y : C _⦋0⦌⦄ (f : Edge x y),
      (∀ i, IsIso (homMk (f.map (F i)))) → IsIso (homMk f)) {k : ℤ} (hk : -2 ≤ k)
    {x y : C _⦋0⦌} {f : Edge x y} (hf : ∀ i, IsTruncatedMorphism k (f.map (F i))) :
    IsTruncatedMorphism k f := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m - 2 := ⟨(k + 2).toNat, by omega⟩
  clear hk
  induction m generalizing x y with
  | zero =>
    exact (isTruncatedMorphism_neg_two_iff_isIso f).2 (he f fun i ↦
      (isTruncatedMorphism_neg_two_iff_isIso _).1 (hf i))
  | succ m ih =>
    have hm : (-1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 2 := by omega
    have hm' : ((m + 1 : ℕ) : ℤ) - 2 - 1 = m - 2 := by omega
    obtain ⟨vQ, hvQ⟩ := hC (cospanDiag f)
    let : (simplicialOvercategory (cospanDiag f)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    obtain ⟨δ, h₀, h₁⟩ := hvQ.exists_hom (selfPullbackVertex f)
    let δ : Edge (selfPullbackVertex f) vQ := Edge.mk δ h₀ h₁
    refine (isTruncatedMorphism_iff_diagonal hm f hvQ δ).2 ?_
    rw [hm']
    refine ih fun i ↦ ?_
    rw [← hm']
    exact ((hF i).isTruncatedMorphism_map_iff_diagonal hm f hvQ δ).1 (hf i)

end Truncated

end HigherToposTheory
