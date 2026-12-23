module

public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityNerve
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityNerve

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FreshIdentity

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {n m : ℕ}

private def chainObject (a : ComposableArrows C n) (i : Fin (n + 1)) : FreshIdentity C :=
  ⟨a.obj i⟩

private def chainMap (a : ComposableArrows C n) {i j : Fin (n + 1)} (f : i ⟶ j) :
    chainObject a i ⟶ chainObject a j :=
  if h : i = j then eqToHom (congrArg (chainObject a) h) else old C (a.map f)

private theorem old_comp_old {x y z : FreshIdentity C}
    (f : x.original ⟶ y.original) (g : y.original ⟶ z.original) :
    old C f ≫ old C g = old C (f ≫ g) := rfl

/-- Lift an ordinary chain by using the old arrows on every
strict step, retaining the new identities on equality steps. -/
def oldChain (a : ComposableArrows C n) : ComposableArrows (FreshIdentity C) n where
  obj := chainObject a
  map f := chainMap a f
  map_id i := by simp [chainMap]
  map_comp {i j k} f g := by
    by_cases h₀ : i = j
    · subst j
      have hf : f = 𝟙 i := Subsingleton.elim _ _
      subst f
      rw [Category.id_comp]
      simp [chainMap]
    · by_cases h₁ : j = k
      · subst k
        have hg : g = 𝟙 j := Subsingleton.elim _ _
        subst g
        rw [Category.comp_id]
        simp [chainMap]
      · have h₂ : i ≠ k := (lt_of_lt_of_le (lt_of_le_of_ne (leOfHom f) h₀) (leOfHom g)).ne
        rw [chainMap, chainMap, chainMap, dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂, old_comp_old, a.map_comp]

/-- Collapsing the fresh identities in the lifted chain recovers the
whole original chain. -/
theorem oldChain_collapse (a : ComposableArrows C n) :
    oldChain a ⋙ collapse C = a := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (collapse C).map (chainMap a f) = a.map f
  by_cases h : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    simp [chainMap]
    rfl
  · rw [chainMap, dite_eq_right h, collapse_map_old]

/-- The charts retain the exact original restriction along every
injective simplex operator. -/
theorem oldChain_map_injective (a : ComposableArrows C n) (k : ⦋m⦌ ⟶ ⦋n⦌)
    (hk : Function.Injective k.toOrderHom) :
    oldChain ((SimplexCategory.toCat.map k).toFunctor ⋙ a) =
      (SimplexCategory.toCat.map k).toFunctor ⋙ oldChain a := by
  let t := (SimplexCategory.toCat.map k).toFunctor
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change chainMap (t ⋙ a) f = chainMap a (t.map f)
  by_cases h : i = j
  · subst j
    simp [chainMap]
    rfl
  · have ht : t.obj i ≠ t.obj j := fun w ↦ h (hk w)
    rw [chainMap, chainMap, dite_eq_right h, dite_eq_right ht]
    rfl

private theorem chain_degenerate_of_freshStep (c : ComposableArrows (FreshIdentity C) (n + 1))
    (i : Fin (n + 1)) (e : c.obj i.castSucc = c.obj i.succ)
    (he : c.map (homOfLE i.castSucc_le_succ) = eqToHom e) :
    c ∈ (nerve (FreshIdentity C)).degenerate (n + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ]
  refine Set.mem_iUnion.mpr ⟨i, (nerve (FreshIdentity C)).δ i.castSucc c, ?_⟩
  let d : ComposableArrows (FreshIdentity C) (n + 1) :=
    (nerve (FreshIdentity C)).σ i ((nerve (FreshIdentity C)).δ i.castSucc c)
  let p (j : Fin (n + 2)) := i.castSucc.succAbove (i.predAbove j)
  have hp₀ : p i.castSucc = i.succ := by
    dsimp [p]
    rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
  have hp₁ (j) (h : j ≠ i.castSucc) : p j = j := Fin.succAbove_predAbove h
  have hp (j) : j ≤ p j := by
    by_cases h : j = i.castSucc
    · subst j
      rw [hp₀]
      exact i.castSucc_le_succ
    · rw [hp₁ j h]
  let τ : c ⟶ d := {
    app j := c.map (homOfLE (hp j))
    naturality a b f := by
      let pf : p a ⟶ p b :=
        (SimplexCategory.toCat.map (SimplexCategory.δ i.castSucc)).toFunctor.map
          ((SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor.map f)
      exact (c.map_comp f (homOfLE (hp b))).symm.trans
        ((congrArg c.map (Subsingleton.elim _ _)).trans (c.map_comp (homOfLE (hp a)) pf)) }
  have h (j : Fin (n + 2)) : ∃ w : c.obj j = d.obj j, τ.app j = eqToHom w := by
    change ∃ w : c.obj j = c.obj (p j), c.map (homOfLE (hp j)) = eqToHom w
    by_cases hj : j = i.castSucc
    · subst j
      refine ⟨e.trans (congrArg c.obj hp₀.symm), ?_⟩
      calc
        _ = c.map (homOfLE i.castSucc_le_succ ≫ eqToHom hp₀.symm) :=
          congrArg c.map (Subsingleton.elim _ _)
        _ = c.map (homOfLE i.castSucc_le_succ) ≫ c.map (eqToHom hp₀.symm) := c.map_comp _ _
        _ = eqToHom e ≫ eqToHom (congrArg c.obj hp₀.symm) := by rw [he, eqToHom_map]
        _ = _ := eqToHom_trans _ _
    · let w := hp₁ j hj
      refine ⟨congrArg c.obj w.symm, ?_⟩
      exact (congrArg c.map (Subsingleton.elim (homOfLE (hp j)) (eqToHom w.symm))).trans
        (eqToHom_map c w.symm)
  choose hobj happ using h
  symm
  refine CategoryTheory.Functor.ext hobj (fun a b f ↦ ?_)
  rw [← cancel_mono (eqToHom (hobj b)), Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, ← happ a, ← happ b]
  exact τ.naturality f

private def isOldArrow {x y : FreshIdentity C} (f : x ⟶ y) : Bool := by
  change Hom x y at f
  exact f.isRight

private theorem fresh_eq_eqToHom {x y : FreshIdentity C} (e : PLift (x = y)) :
    (Sum.inl e : Hom x y) = eqToHom e.down := by
  rcases e with ⟨rfl⟩
  rfl

private theorem isOldArrow_eqToHom {x y : FreshIdentity C} (h : x = y) :
    isOldArrow (eqToHom h) = false := by
  cases h
  rfl

private theorem chain_nonDegenerate_eq_oldChain (c : ComposableArrows (FreshIdentity C) n)
    (hc : c ∈ (nerve (FreshIdentity C)).nonDegenerate n) :
    c = oldChain (c ⋙ collapse C) := by
  obtain _ | n := n
  · exact ComposableArrows.ext₀ rfl
  refine ComposableArrows.ext (fun _ ↦ rfl) (fun j hj ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let i : Fin (n + 1) := ⟨j, hj⟩
  let f := homOfLE i.castSucc_le_succ
  change c.map f = chainMap (c ⋙ collapse C) f
  have hij : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  rw [chainMap, dite_eq_right hij]
  change c.map f = old C ((collapse C).map (c.map f))
  generalize hm : (c.map f : Hom (c.obj i.castSucc) (c.obj i.succ)) = g
  rcases g with ⟨e⟩ | g
  · have he : c.map f = eqToHom e.down := hm.trans (fresh_eq_eqToHom e)
    exact ((SSet.mem_degenerate_iff_notMem_nonDegenerate (nerve (FreshIdentity C)) c).1
      (chain_degenerate_of_freshStep c i e.down he) hc).elim
  · rfl

private theorem oldChain_nonDegenerate (c : ComposableArrows C n) :
    oldChain c ∈ (nerve (FreshIdentity C)).nonDegenerate n := by
  classical
  by_contra hn
  have hd := (SSet.mem_degenerate_iff_notMem_nonDegenerate (nerve (FreshIdentity C)) (oldChain c)).2 hn
  obtain _ | n := n
  · simp only [SSet.degenerate_zero, Set.mem_empty_iff_false] at hd
  rw [SSet.degenerate_eq_iUnion_range_σ] at hd
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hd
  obtain ⟨a, ha⟩ := hi
  let f := homOfLE i.castSucc_le_succ
  let t := (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  let h := congrArg (fun a : ComposableArrows (FreshIdentity C) (n + 1) ↦ isOldArrow (a.map f)) ha
  change isOldArrow (a.map (t.map f)) = isOldArrow (chainMap c f) at h
  have ht : t.obj i.castSucc = t.obj i.succ := by
    change i.predAbove i.castSucc = i.predAbove i.succ
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have hm : t.map f = eqToHom ht := by
    have H := (inferInstance : ∀ (x y : Fin (n + 1)), Subsingleton (x ⟶ y))
    exact (H (t.obj i.castSucc) (t.obj i.succ)).elim _ _
  have hf : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  rw [hm, eqToHom_map, chainMap, dite_eq_right hf] at h
  rw [isOldArrow_eqToHom] at h
  exact Bool.noConfusion h

/-- The old original words are precisely the nondegenerate simplices
in the nerve with fresh identities. -/
def oldChainNonDegenerateEquiv (C : Type u) [SmallCategory C] (n : ℕ) :
    ComposableArrows C n ≃
      {a : (nerve (FreshIdentity C)) _⦋n⦌ // a ∈ (nerve (FreshIdentity C)).nonDegenerate n} where
  toFun a := ⟨oldChain a, oldChain_nonDegenerate a⟩
  invFun a := a.val ⋙ collapse C
  left_inv := oldChain_collapse
  right_inv a := Subtype.ext (chain_nonDegenerate_eq_oldChain a.val a.property).symm

end

end HigherToposTheory.FreshIdentity
