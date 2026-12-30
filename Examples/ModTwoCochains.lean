module

public import Examples.ModTwoParity
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Parity of the total mod 2 cohomology of a simplicial set

The normalized cochains of a simplicial set `S` with values in `ZMod 2` are considered as one
vector space, the product over all degrees. `HasCohomologyParity S a` says that the total
cohomology has finite dimension, with the class `a` in `ZMod 2`.

* An anodyne extension induces an isomorphism on cohomology
  (`hasCohomologyParity_iff_of_anodyne`). Cochains and cocycles are represented by two simplicial
  sets, so it is enough to compute with a horn inclusion.
* The parity is additive for a cover by two subcomplexes (`HasCohomologyParity.of_cover`), by the
  Mayer–Vietoris sequence.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.ModTwoParity

noncomputable section

/-- The functions on the simplices of `S` in all degrees, with values in `ZMod 2`. -/
abbrev Functions (S : SSet.{u}) : Type u := ∀ n : ℕ, S _⦋n⦌ → ZMod 2

/-- The normalized cochains of `S`: the functions which vanish on the degenerate simplices. -/
@[expose] def cochains (S : SSet.{u}) : Submodule (ZMod 2) (Functions S) where
  carrier := {c | ∀ n, ∀ x ∈ S.degenerate n, c n x = 0}
  add_mem' hc hd n x hx := (congrArg₂ (· + ·) (hc n x hx) (hd n x hx)).trans (add_zero 0)
  zero_mem' _ _ _ := rfl
  smul_mem' a _ hc n x hx := (congrArg (a * ·) (hc n x hx)).trans (mul_zero a)

/-- The coboundary: the sum over all faces. -/
@[expose] def coboundaryFun (S : SSet.{u}) : Functions S →ₗ[ZMod 2] Functions S where
  toFun c n := match n with
    | 0 => fun _ ↦ 0
    | n + 1 => fun x ↦ ∑ i : Fin (n + 2), c n (S.δ i x)
  map_add' c d := by
    ext n x
    cases n
    · exact (add_zero 0).symm
    · exact Finset.sum_add_distrib
  map_smul' a c := by
    ext n x
    cases n
    · exact (mul_zero a).symm
    · exact (Finset.mul_sum _ _ _).symm

variable {S T : SSet.{u}}

/-- The coboundary vanishes on vertices. -/
theorem coboundaryFun_zero (c : Functions S) (x : S _⦋0⦌) : coboundaryFun S c 0 x = 0 := rfl

/-- The coboundary on a simplex of positive dimension is the sum over its faces. -/
theorem coboundaryFun_succ (c : Functions S) (n : ℕ) (x : S _⦋n + 1⦌) :
    coboundaryFun S c (n + 1) x = ∑ i : Fin (n + 2), c n (S.δ i x) := rfl

private theorem zmod_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private theorem δ_σ_mem_degenerate {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (y : S _⦋n⦌)
    (h₁ : i ≠ j.castSucc) (h₂ : i ≠ j.succ) : S.δ i (S.σ j y) ∈ S.degenerate n := by
  rcases lt_or_gt_of_ne h₁ with h | h
  · -- `i < j`
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2
      (show j ≠ 0 by rintro rfl; exact absurd h (Fin.not_lt_zero _))
    cases n with
    | zero => exact j.elim0
    | succ n =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt h)
      have h' : i ≤ j.castSucc := by
        rw [Fin.lt_def] at h
        rw [Fin.le_def]
        simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
        lia
      exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_le h') y ▸ σ_mem_degenerate _ _ _
  · -- `j + 1 < i`
    have h₃ : j.succ < i := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) h₂.symm
    cases n with
    | zero =>
      rw [Fin.lt_def] at h₃
      have := i.isLt
      simp only [Fin.val_succ] at h₃
      lia
    | succ n =>
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h₃)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last _ by
        rintro rfl
        exact absurd (Fin.le_last i.succ) (not_le.2 h₃))
      have h' : j.castSucc < i := Fin.succ_lt_succ_iff.1 h₃
      exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_gt h') y ▸ σ_mem_degenerate _ _ _

/-- The coboundary of a normalized cochain is normalized. -/
theorem coboundaryFun_mem {c : Functions S} (hc : c ∈ cochains S) :
    coboundaryFun S c ∈ cochains S := by
  intro n x hx
  cases n with
  | zero => rfl
  | succ n =>
    rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
    obtain ⟨j, y, rfl⟩ := hx
    rw [coboundaryFun_succ, Finset.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ).ne
      (fun i _ hi ↦ hc _ _ (δ_σ_mem_degenerate i j y hi.1 hi.2)) (by simp) (by simp)]
    have h₁ : S.δ j.castSucc (S.σ j y) = y :=
      ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := j)) y
    have h₂ : S.δ j.succ (S.σ j y) = y :=
      ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := j)) y
    rw [h₁, h₂, zmod_add_self]

/-- The coboundary squares to zero. -/
theorem coboundaryFun_coboundaryFun (c : Functions S) :
    coboundaryFun S (coboundaryFun S c) = 0 := by
  ext n x
  match n with
  | 0 => rfl
  | 1 =>
    change ∑ _ : Fin 2, (0 : ZMod 2) = 0
    exact Finset.sum_const_zero
  | n + 2 =>
    change ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), c n (S.δ j (S.δ i x)) = 0
    have key (i j : Fin (n + 2)) (h : i ≤ j) :
        S.δ i (S.δ j.succ x) = S.δ j (S.δ i.castSucc x) :=
      ConcreteCategory.congr_hom (S.δ_comp_δ h) x
    rw [← Finset.sum_product' (f := fun i j ↦ c n (S.δ j (S.δ i x)))]
    refine Finset.sum_involution (fun a _ ↦ if h : a.2.castSucc < a.1 then
      (a.2.castSucc, a.1.pred (Fin.ne_zero_of_lt h)) else
        (a.2.succ, a.1.castPred (Fin.ne_last_of_lt
          ((not_lt.1 h).trans_lt (Fin.castSucc_lt_last _))))) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ -
      split_ifs with h
      · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
        change c n (S.δ b (S.δ a.succ x)) +
          c n (S.δ (a.succ.pred (Fin.succ_ne_zero a)) (S.δ b.castSucc x)) = 0
        rw [Fin.pred_succ, key b a (Fin.castSucc_lt_succ_iff.1 h), zmod_add_self]
      · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2
          (Fin.ne_last_of_lt ((not_lt.1 h).trans_lt (Fin.castSucc_lt_last _)))
        change c n (S.δ b (S.δ a.castSucc x)) + c n (S.δ (a.castSucc.castPred
          (Fin.castSucc_lt_last a).ne) (S.δ b.succ x)) = 0
        rw [Fin.castPred_castSucc, key a b (Fin.castSucc_le_castSucc_iff.1 (not_lt.1 h)),
          zmod_add_self]
    · rintro ⟨a, b⟩ - - h
      split_ifs at h with h'
      · exact h'.ne (congrArg Prod.fst h)
      · exact h' (congrArg Prod.fst h ▸ Fin.castSucc_lt_succ)
    · exact fun _ _ ↦ Finset.mem_univ _
    · rintro ⟨a, b⟩ -
      by_cases h : b.castSucc < a
      · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
        have : ¬ a.castSucc < b.castSucc :=
          not_lt.2 (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_lt_succ_iff.1 h))
        simp [h, this]
      · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2
          (Fin.ne_last_of_lt ((not_lt.1 h).trans_lt (Fin.castSucc_lt_last _)))
        have : a.castSucc < b.succ :=
          Fin.castSucc_lt_succ_iff.2 (Fin.castSucc_le_castSucc_iff.1 (not_lt.1 h))
        simp [h, this]

/-- The coboundary on normalized cochains. -/
@[expose] def coboundary (S : SSet.{u}) : cochains S →ₗ[ZMod 2] cochains S :=
  (coboundaryFun S).restrict fun _ ↦ coboundaryFun_mem

/-- The coboundary of normalized cochains squares to zero. -/
theorem coboundary_coboundary (c : cochains S) : coboundary S (coboundary S c) = 0 :=
  Subtype.ext (coboundaryFun_coboundaryFun c.val)

/-- The restriction of normalized cochains along a map. -/
@[expose] def restrict (f : S ⟶ T) : cochains T →ₗ[ZMod 2] cochains S where
  toFun c := ⟨fun n x ↦ c.val n (f.app _ x), fun n _ hx ↦
    c.property n _ (degenerate_app_apply hx f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction commutes with the coboundary. -/
theorem restrict_coboundary (f : S ⟶ T) (c : cochains T) :
    restrict f (coboundary T c) = coboundary S (restrict f c) := by
  ext n x
  cases n with
  | zero => rfl
  | succ n =>
    change ∑ i : Fin (n + 2), c.val n (T.δ i (f.app _ x)) =
      ∑ i : Fin (n + 2), c.val n (f.app _ (S.δ i x))
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (c.val n) ?_
    exact (ConcreteCategory.congr_hom (SimplicialObject.δ_naturality f i) x).symm

/-- Restriction is contravariantly functorial. -/
theorem restrict_comp {U : SSet.{u}} (f : S ⟶ T) (g : T ⟶ U) (c : cochains U) :
    restrict (f ≫ g) c = restrict f (restrict g c) := rfl

/-- Cochains extend along monomorphisms, by zero. -/
theorem restrict_surjective (f : S ⟶ T) [Mono f] : Function.Surjective (restrict f) := by
  classical
  intro c
  have hf (n) : Function.Injective (f.app (op ⦋n⦌)) := injective_of_mono _
  refine ⟨⟨fun n y ↦ if h : ∃ x, f.app _ x = y then c.val n h.choose else 0, fun n y hy ↦ ?_⟩, ?_⟩
  · dsimp only
    split_ifs with h
    · refine c.property n _ ((degenerate_iff_of_mono f _).1 ?_)
      rwa [h.choose_spec]
    · rfl
  · ext n x
    have h : ∃ x', f.app (op ⦋n⦌) x' = f.app _ x := ⟨x, rfl⟩
    change (if h : ∃ x', f.app (op ⦋n⦌) x' = f.app _ x then c.val n h.choose else 0) = _
    rw [dite_eq_left h, hf n h.choose_spec]

/-- `f` has the lifting property which makes restriction along `f` an isomorphism on cohomology. -/
@[expose] def IsAcyclic (f : S ⟶ T) : Prop :=
  ∀ (c : cochains S) (z : cochains T), coboundary T z = 0 → restrict f z = coboundary S c →
    ∃ b, restrict f b = c ∧ coboundary T b = z

/-- The top simplex of `Δ[n]`. -/
private abbrev top (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 _)

private theorem eq_zero_of_horn {n : ℕ} {k : Fin (n + 2)} {w : cochains (Δ[n + 1] : SSet.{u})}
    (h : ∀ q, ∀ x ∈ Λ[n + 1, k].obj (op ⦋q⦌), w.val q x = 0)
    (h₁ : w.val n ((Δ[n + 1] : SSet.{u}).δ k (top _)) = 0) (h₂ : w.val (n + 1) (top _) = 0) :
    w = 0 := by
  ext q x
  change w.val q x = 0
  by_cases hx : x ∈ Λ[n + 1, k].obj (op ⦋q⦌)
  · exact h q x hx
  by_cases hd : x ∈ (Δ[n + 1] : SSet.{u}).degenerate q
  · exact w.property q x hd
  have hm : StrictMono x := (stdSimplex.mem_nonDegenerate_iff_strictMono x).1 hd
  rw [mem_horn_iff_notMem_range] at hx
  push Not at hx
  have hq₁ : q + 1 ≤ n + 2 := by
    simpa using Fintype.card_le_of_injective _ hm.injective
  have hsub : ({k}ᶜ : Finset (Fin (n + 2))) ⊆ Finset.univ.image x := fun j hj ↦ by
    obtain ⟨i, hi⟩ := hx j (by simpa using hj)
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have hk : ({k}ᶜ : Finset (Fin (n + 2))).card = n + 1 := by simp [Finset.card_compl]
  have hq₂ : n + 1 ≤ q + 1 := by
    simpa [hk] using (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain rfl | rfl : q = n ∨ q = n + 1 := by lia
  · -- `x` is the face opposite to `k`.
    have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans (by simp [hk]))
    have hx' : (x : Fin (q + 1) → Fin (q + 2)) = k.succAbove :=
      (hm.range_inj_of_wellFoundedLT (Fin.strictMono_succAbove k)).1 (by
        rw [Fin.range_succAbove]
        simpa using (congrArg (fun s : Finset (Fin (q + 2)) ↦ (s : Set (Fin (q + 2)))) heq).symm)
    rwa [show x = (Δ[q + 1] : SSet.{u}).δ k (top _) from
      stdSimplex.ext _ _ fun i ↦ congrFun hx' i]
  · -- `x` is the top simplex.
    have hx' : (x : Fin (n + 2) → Fin (n + 2)) = id :=
      (hm.range_inj_of_wellFoundedLT strictMono_id).1 (by
        rw [Set.range_id, (Finite.surjective_of_injective hm.injective).range_eq])
    rwa [show x = top _ from stdSimplex.ext _ _ fun i ↦ congrFun hx' i]

/-- The horn inclusions are acyclic. -/
theorem isAcyclic_horn (n : ℕ) (k : Fin (n + 2)) :
    IsAcyclic (Λ[n + 1, k].ι : (Λ[n + 1, k] : SSet.{u}) ⟶ Δ[n + 1]) := by
  classical
  intro c z hz hc
  -- Reduce to cochains which vanish on the horn.
  obtain ⟨c', rfl⟩ := restrict_surjective (Λ[n + 1, k].ι : (Λ[n + 1, k] : SSet.{u}) ⟶ Δ[n + 1]) c
  let ι : (Λ[n + 1, k] : SSet.{u}) ⟶ Δ[n + 1] := Λ[n + 1, k].ι
  let z' := z - coboundary _ c'
  have hz' : coboundary _ z' = 0 := by
    rw [map_sub, hz, coboundary_coboundary, sub_zero]
  have h₀ (w : cochains (Δ[n + 1] : SSet.{u})) (hw : restrict ι w = 0) (q) (x)
      (hx : x ∈ Λ[n + 1, k].obj (op ⦋q⦌)) : w.val q x = 0 :=
    congrFun (congrFun (congrArg Subtype.val hw) q) ⟨x, hx⟩
  have hι : restrict ι z' = 0 := by
    rw [map_sub, restrict_coboundary, sub_eq_zero]
    exact hc
  let y : (Δ[n + 1] : SSet.{u}) _⦋n⦌ := (Δ[n + 1] : SSet.{u}).δ k (top _)
  have hface (i : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}).δ i (top _) =
      stdSimplex.objEquiv.symm (SimplexCategory.δ i) := by
    rw [stdSimplex.δ_objEquiv_symm_apply, Category.comp_id]
  have hy : y ∉ Λ[n + 1, k].obj (op ⦋n⦌) := by
    rw [show y = _ from hface k, objEquiv_symm_δ_notMem_horn_iff]
  -- The value of `z'` on the face opposite to `k` vanishes, since `z'` is a cocycle.
  have hzy : z'.val n y = 0 := by
    have h := congrFun (congrFun (congrArg Subtype.val hz') (n + 1)) (top _)
    change ∑ i : Fin (n + 2), z'.val n ((Δ[n + 1] : SSet.{u}).δ i (top _)) = 0 at h
    rwa [Finset.sum_eq_single k (fun i _ hi ↦ h₀ _ hι _ _ (by
      rwa [hface, objEquiv_symm_δ_mem_horn_iff])) (by simp)] at h
  let w : cochains (Δ[n + 1] : SSet.{u}) :=
    ⟨Pi.single n (Pi.single y (z'.val (n + 1) (top _))), fun q x hx ↦ by
      by_cases hq : q = n
      · subst hq
        rw [Pi.single_eq_same, Pi.single_eq_of_ne]
        rintro rfl
        refine ((stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono (SimplexCategory.δ k)).2
          inferInstance) ?_
        rwa [← hface]
      · rw [Pi.single_eq_of_ne hq, Pi.zero_apply]⟩
  have hwn : w.val n = Pi.single y (z'.val (n + 1) (top _)) := Pi.single_eq_same _ _
  have hwne (q) (hq : q ≠ n) : w.val q = 0 := Pi.single_eq_of_ne hq _
  have hw : restrict ι w = 0 := by
    ext q x
    change w.val q x.val = 0
    by_cases hq : q = n
    · subst hq
      rw [hwn, Pi.single_eq_of_ne]
      rintro h
      exact hy (h ▸ x.property)
    · rw [hwne q hq, Pi.zero_apply]
  have hdw : coboundary _ w = z' := by
    symm
    rw [← sub_eq_zero]
    refine eq_zero_of_horn (h₀ _ ?_) ?_ ?_
    · rw [map_sub, hι, restrict_coboundary, hw, map_zero, sub_zero]
    · change z'.val n y - (coboundary _ w).val n y = 0
      rw [hzy, zero_sub, neg_eq_zero]
      cases n with
      | zero => rfl
      | succ n =>
        change ∑ i : Fin (n + 2), w.val n _ = 0
        rw [hwne n (Nat.lt_succ_self n).ne]
        exact Finset.sum_const_zero
    · change z'.val (n + 1) (top _) - ∑ i : Fin (n + 2), w.val n ((Δ[n + 1] : SSet.{u}).δ i _) = 0
      rw [hwn, Finset.sum_eq_single k _ (by simp), Pi.single_eq_same, sub_self]
      intro i _ hi
      rw [Pi.single_eq_of_ne]
      intro h
      rw [hface, show y = _ from hface k] at h
      exact hi (SimplexCategory.δ_injective (stdSimplex.objEquiv.symm.injective h))
  refine ⟨c' + w, ?_, ?_⟩
  · rw [map_add, show restrict _ w = 0 from hw, add_zero]
  · rw [map_add, hdw]
    exact add_sub_cancel _ _

/-- The simplicial set `[n] ↦ cochains Δ[n]`, which represents cochains. -/
def cochainSpace : SSet.{u} where
  obj m := cochains (stdSimplex.{u}.obj m.unop)
  map f := TypeCat.ofHom fun c ↦ restrict (stdSimplex.{u}.map f.unop) c
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    change restrict (stdSimplex.{u}.map (𝟙 m.unop)) c = c
    rw [stdSimplex.{u}.map_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    change restrict (stdSimplex.{u}.map (g.unop ≫ f.unop)) c = _
    rw [stdSimplex.{u}.map_comp]
    rfl

/-- The simplicial set `[n] ↦ cocycles Δ[n]`, which represents cocycles. -/
def cocycleSpace : SSet.{u} where
  obj m := {z : cochains (stdSimplex.{u}.obj m.unop) // coboundary _ z = 0}
  map f := TypeCat.ofHom fun z ↦ ⟨restrict (stdSimplex.{u}.map f.unop) z.val, by
    rw [← restrict_coboundary, z.property, map_zero]⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Subtype.ext (ConcreteCategory.congr_hom (cochainSpace.{u}.map_id m) z.val)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Subtype.ext (ConcreteCategory.congr_hom (cochainSpace.{u}.map_comp f g) z.val)

/-- The coboundary, as a map of the representing simplicial sets. -/
def coboundaryMap : cochainSpace.{u} ⟶ cocycleSpace.{u} where
  app m := TypeCat.ofHom fun c ↦ ⟨coboundary _ c, coboundary_coboundary c⟩
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    exact Subtype.ext (restrict_coboundary _ _).symm

private theorem map_eq_restrict {n m : ℕ} (φ : S ⟶ cochainSpace.{u}) (f : ⦋n⦌ ⟶ ⦋m⦌)
    (x : S _⦋m⦌) : φ.app (op ⦋n⦌) (S.map f.op x) =
      restrict (stdSimplex.{u}.map f) (φ.app (op ⦋m⦌) x) :=
  ConcreteCategory.congr_hom (φ.naturality f.op) x

/-- The cochain represented by a map to `cochainSpace`. -/
def ofMap (φ : S ⟶ cochainSpace.{u}) : cochains S :=
  ⟨fun n x ↦ (φ.app (op ⦋n⦌) x : cochains (Δ[n] : SSet.{u})).val n (top n), fun n x hx ↦ by
    obtain ⟨m, hm, f, hf, y, rfl⟩ := (S.mem_degenerate_iff x).1 hx
    refine (congrFun (congrFun (congrArg Subtype.val (map_eq_restrict φ f y)) n) (top n)).trans ?_
    refine (φ.app (op ⦋m⦌) y : cochains (Δ[m] : SSet.{u})).property n _
      ((mem_degenerate_iff _ _).2 ⟨m, hm, f, hf, top m, ?_⟩)
    rw [stdSimplex.map_objEquiv_symm, Category.comp_id]
    exact (SSet.yonedaEquiv_map f).symm⟩

private theorem ofMap_apply {n q : ℕ} (φ : S ⟶ cochainSpace.{u}) (x : S _⦋n⦌) (f : ⦋q⦌ ⟶ ⦋n⦌) :
    (φ.app (op ⦋n⦌) x : cochains (Δ[n] : SSet.{u})).val q (stdSimplex.objEquiv.symm f) =
      (ofMap φ).val q (S.map f.op x) := by
  change _ = (φ.app (op ⦋q⦌) (S.map f.op x) : cochains (Δ[q] : SSet.{u})).val q (top q)
  rw [map_eq_restrict]
  exact congrArg ((φ.app (op ⦋n⦌) x : cochains (Δ[n] : SSet.{u})).val q)
    (SSet.yonedaEquiv_map f).symm

private theorem ofMap_injective : Function.Injective (ofMap (S := S)) := by
  intro φ ψ h
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n => ?_
  refine Subtype.ext (funext fun q ↦ funext fun y ↦ ?_)
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
  exact (ofMap_apply φ x f).trans ((congrArg (fun c ↦ c.val q (S.map f.op x)) h).trans
    (ofMap_apply ψ x f).symm)

private theorem ofMap_comp (f : S ⟶ T) (φ : T ⟶ cochainSpace.{u}) :
    ofMap (f ≫ φ) = restrict f (ofMap φ) := rfl

/-- The map to `cochainSpace` which represents a cochain. -/
def toMap (c : cochains S) : S ⟶ cochainSpace.{u} where
  app m := TypeCat.ofHom fun x ↦ restrict (yonedaEquiv.symm x) c
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change restrict (yonedaEquiv.symm (S.map f x)) c =
      restrict (stdSimplex.{u}.map f.unop) (restrict (yonedaEquiv.symm x) c)
    rw [← restrict_comp, yonedaEquiv_symm_naturality_left]
    rfl

private theorem ofMap_toMap (c : cochains S) : ofMap (toMap c) = c := by
  ext n x
  exact congrArg (c.val n) (yonedaEquiv_symm_app_id x)

/-- The inclusion of cocycles into cochains. -/
def cocycleInclusion : cocycleSpace.{u} ⟶ cochainSpace.{u} where
  app m := TypeCat.ofHom Subtype.val

/-- The map to `cocycleSpace` which represents a cocycle. -/
def cocycleToMap (z : cochains S) (hz : coboundary S z = 0) : S ⟶ cocycleSpace.{u} where
  app m := TypeCat.ofHom fun x ↦ ⟨restrict (yonedaEquiv.symm x) z, by
    rw [← restrict_coboundary, hz, map_zero]⟩
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply Subtype.ext
    change restrict (yonedaEquiv.symm (S.map f x)) z =
      restrict (stdSimplex.{u}.map f.unop) (restrict (yonedaEquiv.symm x) z)
    rw [← restrict_comp, yonedaEquiv_symm_naturality_left]
    rfl

private theorem ofMap_coboundaryMap (φ : S ⟶ cochainSpace.{u}) :
    ofMap (φ ≫ coboundaryMap ≫ cocycleInclusion) = coboundary S (ofMap φ) := by
  ext n x
  cases n with
  | zero => rfl
  | succ n =>
    change ∑ i : Fin (n + 2), (φ.app (op ⦋n + 1⦌) x : cochains (Δ[n + 1] : SSet.{u})).val n
      ((Δ[n + 1] : SSet.{u}).δ i (top _)) = ∑ i : Fin (n + 2), (ofMap φ).val n (S.δ i x)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stdSimplex.δ_objEquiv_symm_apply, Category.comp_id, ofMap_apply]
    rfl

private theorem coboundary_ofMap_cocycle (φ : S ⟶ cocycleSpace.{u}) :
    coboundary S (ofMap (φ ≫ cocycleInclusion)) = 0 := by
  ext n x
  cases n with
  | zero => rfl
  | succ n =>
    have h := congrFun (congrFun (congrArg Subtype.val (φ.app (op ⦋n + 1⦌) x).property) (n + 1))
      (top _)
    refine Eq.trans ?_ h
    change ∑ i : Fin (n + 2), (ofMap (φ ≫ cocycleInclusion)).val n (S.δ i x) =
      ∑ i : Fin (n + 2), ((φ ≫ cocycleInclusion).app (op ⦋n + 1⦌) x :
        cochains (Δ[n + 1] : SSet.{u})).val n ((Δ[n + 1] : SSet.{u}).δ i (top _))
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stdSimplex.δ_objEquiv_symm_apply, Category.comp_id, ofMap_apply]
    rfl

/-- The cocycles form a simplicial subset of the cochains. -/
instance : Mono cocycleInclusion.{u} := by
  have (m : SimplexCategoryᵒᵖ) : Mono (cocycleInclusion.{u}.app m) :=
    (mono_iff_injective _).2 Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

/-- A map is acyclic if and only if it lifts against the coboundary map from cochains to
cocycles. -/
theorem isAcyclic_iff_hasLiftingProperty (f : S ⟶ T) :
    IsAcyclic f ↔ HasLiftingProperty f coboundaryMap.{u} := by
  constructor
  · intro h
    refine ⟨fun {φ ψ} sq ↦ ?_⟩
    obtain ⟨b, hb, hb'⟩ := h (ofMap φ) (ofMap (ψ ≫ cocycleInclusion))
      (coboundary_ofMap_cocycle ψ) (by
        rw [← ofMap_comp, ← ofMap_coboundaryMap, ← Category.assoc, ← Category.assoc, sq.w])
    refine CommSq.HasLift.mk' ⟨toMap b, ofMap_injective ?_, ?_⟩
    · rw [ofMap_comp, ofMap_toMap, hb]
    · rw [← cancel_mono cocycleInclusion]
      apply ofMap_injective
      rw [Category.assoc, ofMap_coboundaryMap, ofMap_toMap, hb']
  · intro h c z hz hc
    have sq : CommSq (toMap c) f coboundaryMap (cocycleToMap z hz) := ⟨by
      rw [← cancel_mono cocycleInclusion]
      apply ofMap_injective
      rw [Category.assoc, ofMap_coboundaryMap, ofMap_toMap, ← hc, Category.assoc, ofMap_comp]
      exact congrArg (restrict f) (ofMap_toMap z).symm⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    refine ⟨ofMap l.l, ?_, ?_⟩
    · rw [← ofMap_comp, l.fac_left, ofMap_toMap]
    · rw [← ofMap_coboundaryMap, ← Category.assoc, l.fac_right]
      exact ofMap_toMap z

/-- Anodyne extensions are acyclic. -/
theorem isAcyclic_of_anodyneExtensions {f : S ⟶ T} (hf : anodyneExtensions f) : IsAcyclic f := by
  rw [isAcyclic_iff_hasLiftingProperty]
  rw [anodyneExtensions_eq_llp_rlp] at hf
  refine hf _ fun _ _ i hi ↦ ?_
  rw [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact (isAcyclic_iff_hasLiftingProperty _).1 (isAcyclic_horn n k)

/-! ### The parity of the total cohomology -/

/-- The cohomology of `S` with coefficients in `ZMod 2` has finite total dimension, and this
dimension has the parity `a`. -/
@[expose] def HasCohomologyParity (S : SSet.{u}) (a : ZMod 2) : Prop := HasParity (coboundary S) a

/-- An anodyne extension does not change the cohomology, so it does not change the parity. -/
theorem hasCohomologyParity_iff_of_anodyne {f : S ⟶ T} (hf : anodyneExtensions f) (a : ZMod 2) :
    HasCohomologyParity T a ↔ HasCohomologyParity S a :=
  HasParity.iff_of_lift (restrict_coboundary f)
    (fun c z ↦ isAcyclic_of_anodyneExtensions hf c z) a

/-- The Mayer–Vietoris sequence of a cover by two subcomplexes. -/
theorem HasCohomologyParity.of_cover {A B : S.Subcomplex} (h : A ⊔ B = ⊤) {a b c : ZMod 2}
    (hA : HasCohomologyParity A a) (hB : HasCohomologyParity B b)
    (hAB : HasCohomologyParity (A ⊓ B : S.Subcomplex) c) : HasCohomologyParity S (a + b + c) := by
  classical
  let i₁ : ((A ⊓ B : S.Subcomplex) : SSet.{u}) ⟶ A := Subcomplex.homOfLE inf_le_left
  let i₂ : ((A ⊓ B : S.Subcomplex) : SSet.{u}) ⟶ B := Subcomplex.homOfLE inf_le_right
  have hS {n} (x : S _⦋n⦌) : x ∈ A.obj (op ⦋n⦌) ∨ x ∈ B.obj (op ⦋n⦌) := by
    have hx : x ∈ (A ⊔ B).obj (op ⦋n⦌) := h ▸ trivial
    exact hx
  refine HasParity.of_shortExact (i := (restrict A.ι).prod (restrict B.ι))
    (p := (restrict i₁).coprod (restrict i₂)) (e := (coboundary A).prodMap (coboundary B)) ?_ ?_ ?_
    ?_ ?_ ?_ (HasParity.prodMap coboundary_coboundary coboundary_coboundary hA hB) hAB
  · intro x y hxy
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    ext n s
    rcases hS s with hs | hs
    · exact congrFun (congrFun (congrArg Subtype.val h₁) n) ⟨s, hs⟩
    · exact congrFun (congrFun (congrArg Subtype.val h₂) n) ⟨s, hs⟩
  · intro x
    obtain ⟨y, hy⟩ := restrict_surjective i₁ x
    exact ⟨(y, 0), by simp [hy]⟩
  · rintro ⟨x, y⟩
    constructor
    · intro hxy
      have hxy' {n} (s : S _⦋n⦌) (hsA : s ∈ A.obj _) (hsB : s ∈ B.obj _) :
          x.val n ⟨s, hsA⟩ = y.val n ⟨s, hsB⟩ := by
        have h := congrFun (congrFun (congrArg Subtype.val hxy) n) ⟨s, hsA, hsB⟩
        change x.val n ⟨s, hsA⟩ + y.val n ⟨s, hsB⟩ = 0 at h
        rwa [CharTwo.add_eq_zero] at h
      let z : Functions S := fun n s ↦ if hs : s ∈ A.obj (op ⦋n⦌) then x.val n ⟨s, hs⟩ else
        if hs : s ∈ B.obj (op ⦋n⦌) then y.val n ⟨s, hs⟩ else 0
      have hzA {n} (s : S _⦋n⦌) (hs : s ∈ A.obj _) : z n s = x.val n ⟨s, hs⟩ := dite_eq_left hs
      have hzB {n} (s : S _⦋n⦌) (hs : s ∈ B.obj _) : z n s = y.val n ⟨s, hs⟩ := by
        by_cases hsA : s ∈ A.obj (op ⦋n⦌)
        · rw [hzA s hsA, hxy' s hsA hs]
        · exact (dite_eq_right hsA).trans (dite_eq_left hs)
      refine ⟨⟨z, fun n s hs ↦ ?_⟩, Prod.ext ?_ ?_⟩
      · rcases hS s with h | h
        · rw [hzA s h]
          exact x.property n _ ((degenerate_iff_of_mono A.ι ⟨s, h⟩).1 hs)
        · rw [hzB s h]
          exact y.property n _ ((degenerate_iff_of_mono B.ι ⟨s, h⟩).1 hs)
      · ext n s
        exact hzA s.val s.property
      · ext n s
        exact hzB s.val s.property
    · rintro ⟨z, hz⟩
      rw [← hz]
      ext n s
      exact CharTwo.add_self_eq_zero _
  · exact fun z ↦ Prod.ext (restrict_coboundary _ z) (restrict_coboundary _ z)
  · rintro ⟨x, y⟩
    change restrict i₁ (coboundary _ x) + restrict i₂ (coboundary _ y) = _
    rw [restrict_coboundary, restrict_coboundary, ← map_add]
    rfl
  · exact fun z ↦ Prod.ext (coboundary_coboundary _) (coboundary_coboundary _)

/-- The empty simplicial set has no cohomology. -/
theorem hasCohomologyParity_of_isEmpty (h : ∀ n, IsEmpty (S _⦋n⦌)) : HasCohomologyParity S 0 := by
  have : Subsingleton (cochains S) :=
    ⟨fun _ _ ↦ Subtype.ext (funext fun n ↦ funext fun x ↦ ((h n).false x).elim)⟩
  exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]⟩

/-- The cohomology of the point is one-dimensional. -/
theorem hasCohomologyParity_point : HasCohomologyParity (Δ[0] : SSet.{u}) 1 := by
  have hdeg (n : ℕ) (x : (Δ[0] : SSet.{u}) _⦋n + 1⦌) :
      x ∈ (Δ[0] : SSet.{u}).degenerate (n + 1) := by
    by_contra hx
    have := ((stdSimplex.mem_nonDegenerate_iff_strictMono x).1 hx).injective
      (Subsingleton.elim (α := Fin 1) (x 0) (x 1))
    exact absurd this Fin.zero_ne_one
  have hd (c : cochains (Δ[0] : SSet.{u})) : coboundary _ c = 0 := by
    ext n x
    cases n with
    | zero => rfl
    | succ n => exact (coboundary _ c).property _ _ (hdeg n x)
  let ev : cochains (Δ[0] : SSet.{u}) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj (top 0) ∘ₗ LinearMap.proj 0) ∘ₗ Submodule.subtype _
  let E : Homology (coboundary (Δ[0] : SSet.{u})) →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ _ (ev ∘ₗ Submodule.subtype _) (by
      rintro ⟨_, _⟩ ⟨c, rfl⟩
      exact congrArg ev (hd c))
  have hE : Function.Bijective E := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨c, hc, rfl⟩ := exists_cls x
      refine cls_eq_zero_iff.2 ⟨0, ?_⟩
      ext n x
      cases n with
      | zero =>
        rw [map_zero, stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _ :
          stdSimplex.obj₀Equiv x = stdSimplex.obj₀Equiv (top 0))]
        exact Eq.symm hx
      | succ n => rw [map_zero, c.property _ _ (hdeg n x)]; rfl
    · intro a
      refine ⟨cls ⟨fun n _ ↦ if n = 0 then a else 0, fun n x hx ↦ ?_⟩ (hd _), rfl⟩
      cases n with
      | zero => exact absurd hx (by simp [degenerate_zero])
      | succ n => rfl
  let E' := LinearEquiv.ofBijective E hE
  exact ⟨Module.Finite.equiv E'.symm, by rw [E'.finrank_eq, Module.finrank_self, Nat.cast_one]⟩

/-- The parity of the total dimension is unique. -/
theorem HasCohomologyParity.unique {a b : ZMod 2} (h : HasCohomologyParity S a)
    (h' : HasCohomologyParity S b) : a = b := h.2.symm.trans h'.2

end

end HigherToposTheory.ModTwoParity
