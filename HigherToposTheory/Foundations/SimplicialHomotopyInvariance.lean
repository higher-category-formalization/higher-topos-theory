module

public import HigherToposTheory.Foundations.HomotopyAdditionTheorem
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Homotopy invariance of simplicial homotopy groups

Let `Y` be a Kan complex with a vertex `y`. Two pointed simplices `p, q : (Δ[n], ∂Δ[n]) → (Y, y)`
related by a homotopy `Δ[n] ⊗ Δ[1] ⟶ Y` relative to the boundary
(`SSet.RelativeMorphism.Homotopy p q`) have the same class in `π_n(Y, y)`
(`SimplicialHomotopyGroup.mk_eq_mk_of_homotopy`). The proof decomposes the prism
`Δ[n] ⊗ Δ[1]` into its `n + 1` nondegenerate `(n+1)`-simplices
(`SSet.prodStdSimplex₁.nonDegenerateEquiv`): their images are a chain of combinatorial
homotopies `RelStruct` at the indices `0, …, n`, and a `RelStruct` at any index identifies
classes (`mk_eq_mk_of_relStruct_at`, a consequence of
`HomotopyAddition.mk_mul_mk_of_mulStruct_at`).

Consequently pointed maps related by a pointed homotopy induce the same map on homotopy
groups (`SimplicialHomotopyGroup.map_eq_map_of_homotopy`), and a pointed homotopy
equivalence of Kan complexes induces bijections
(`SimplicialHomotopyGroup.map_bijective_of_homotopyEquiv`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory

namespace SimplicialHomotopyGroup

variable {Y : SSet.{u}} {n : ℕ} {y : Y _⦋0⦌}

/-- A combinatorial homotopy `RelStruct p q i` at any index `i` identifies the classes of `p`
and `q` in `π_n(Y, y)` for a Kan complex `Y`. -/
lemma mk_eq_mk_of_relStruct_at [KanComplex Y] {p q : Y.PtSimplex n y} {i : Fin (n + 1)}
    (h : p.RelStruct q i) : mk p = mk q := by
  rcases n with _ | n
  · obtain rfl : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    exact mk_eq_mk_of_relStruct h
  · by_cases hi : i = Fin.last (n + 1)
    · subst hi
      exact mk_eq_mk_of_relStruct h
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have h' := PtSimplex.relStructCastSuccEquivMulStruct h
      have e : mk .const * mk p = mk q := by
        rcases n with _ | n
        · obtain rfl : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
          exact mk_mul_mk_of_mulStruct h'
        · exact HomotopyAddition.mk_mul_mk_of_mulStruct_at h'
      rwa [← one_def, one_mul] at e

namespace Prism

variable {p q : Y.PtSimplex n y} (H : RelativeMorphism.Homotopy p q)

/-- A homotopy relative to the boundary is constant on `∂Δ[n] ⊗ Δ[1]`. -/
lemma comp_h_eq_const {Z : SSet.{u}} (u : Z ⟶ Δ[n] ⊗ Δ[1]) (v : Z ⟶ (∂Δ[n] : SSet.{u}))
    (hv : u ≫ fst _ _ = v ≫ (∂Δ[n]).ι) : u ≫ H.h = const y := by
  have e : u = lift v (u ≫ snd _ _) ≫ ((∂Δ[n]).ι ▷ Δ[1]) := by
    rw [lift_whiskerRight, ← hv, lift_comp_fst_snd]
  rw [e, Category.assoc, H.rel]
  simp

/-- The `j`-th codimension one simplex `Δ[n] ⟶ Δ[n] ⊗ Δ[1]` of the prism. -/
noncomputable def U (j : Fin (n + 2)) : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  yonedaEquiv.symm (prodStdSimplex₁.codimOneSimplex j).val

lemma U_fst (j : Fin (n + 2)) : U.{u} j ≫ fst _ _ = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  rfl

lemma U_zero : U.{u} (n := n) 0 = ι₁ := by
  apply SSet.yonedaEquiv.injective
  rw [U, Equiv.apply_symm_apply, ← Category.id_comp (ι₁ : (Δ[n] : SSet.{u}) ⟶ _),
    SSet.yonedaEquiv_comp]
  refine Prod.ext rfl ?_
  ext k
  simp [stdSimplex.objMk₁_apply]

lemma U_last : U.{u} (n := n) (Fin.last (n + 1)) = ι₀ := by
  apply SSet.yonedaEquiv.injective
  rw [U, Equiv.apply_symm_apply, ← Category.id_comp (ι₀ : (Δ[n] : SSet.{u}) ⟶ _),
    SSet.yonedaEquiv_comp]
  refine Prod.ext rfl ?_
  ext k
  simp [stdSimplex.objMk₁_apply]

/-- The pointed simplex given by the `j`-th codimension one simplex of the prism. -/
noncomputable def e (j : Fin (n + 2)) : Y.PtSimplex n y where
  map := U j ≫ H.h
  comm := by
    rw [← Category.assoc, comp_h_eq_const H ((∂Δ[n]).ι ≫ U j) (𝟙 _)
      (by rw [Category.assoc, U_fst, Category.comp_id, Category.id_comp])]
    simp

lemma e_zero : e H 0 = q := by
  ext : 1
  simp [e, U_zero]

lemma e_last : e H (Fin.last (n + 1)) = p := by
  ext : 1
  simp [e, U_last]

/-- The `i`-th nondegenerate `(n+1)`-simplex `Δ[n+1] ⟶ Δ[n] ⊗ Δ[1]` of the prism. -/
noncomputable def T (i : Fin (n + 1)) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  yonedaEquiv.symm (prodStdSimplex₁.nonDegenerateEquiv i).val

lemma T_fst (i : Fin (n + 1)) : T.{u} i ≫ fst _ _ = stdSimplex.σ i := by
  apply SSet.yonedaEquiv.injective
  rfl

lemma δ_castSucc_T (i : Fin (n + 1)) : stdSimplex.δ i.castSucc ≫ T.{u} i = U i.castSucc := by
  rw [T, stdSimplex.δ_comp_yonedaEquiv_symm, prodStdSimplex₁.δ_castSucc_nonDegenerateEquiv]
  rfl

lemma δ_succ_T (i : Fin (n + 1)) : stdSimplex.δ i.succ ≫ T.{u} i = U i.succ := by
  rw [T, stdSimplex.δ_comp_yonedaEquiv_symm, prodStdSimplex₁.δ_succ_nonDegenerateEquiv]
  rfl

/-- The faces `d_k` of `σ_i` for `k ∉ {i, i + 1}` lie in `∂Δ[n]`. -/
lemma exists_factor (k : Fin (n + 2)) (i : Fin (n + 1)) (h : k < i.castSucc ∨ i.succ < k) :
    ∃ v : (Δ[n] : SSet.{u}) ⟶ ∂Δ[n], stdSimplex.δ k ≫ stdSimplex.σ i = v ≫ (∂Δ[n]).ι := by
  rcases n with _ | m
  · exfalso
    have := i.isLt
    have := k.isLt
    rcases h with h | h
    · rw [Fin.lt_def] at h
      simp at h
    · rw [Fin.lt_def] at h
      simp at h
      omega
  · rcases h with h | h
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (i := i) (by
        rintro rfl
        rw [Fin.lt_def] at h
        simp at h)
      obtain ⟨k', rfl⟩ := Fin.eq_castSucc_of_ne_last (x := k) (by
        rintro rfl
        rw [Fin.lt_def] at h
        simp at h
        omega)
      refine ⟨stdSimplex.σ j ≫ boundary.ι k', ?_⟩
      rw [stdSimplex.δ_comp_σ_of_le (by rw [Fin.le_def]; rw [Fin.lt_def] at h; simp at h ⊢; omega),
        Category.assoc, boundary.ι_ι]
    · obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (i := k) (by
        rintro rfl
        rw [Fin.lt_def] at h
        simp at h)
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by
        rintro rfl
        rw [Fin.lt_def] at h
        simp at h
        omega)
      refine ⟨stdSimplex.σ j ≫ boundary.ι k', ?_⟩
      rw [stdSimplex.δ_comp_σ_of_gt (by rw [Fin.lt_def]; rw [Fin.lt_def] at h; simp at h ⊢; omega),
        Category.assoc, boundary.ι_ι]

/-- The image `σ_i` of the `i`-th nondegenerate simplex of the prism is a combinatorial
homotopy at the index `i` between consecutive codimension one faces. -/
noncomputable def relStruct (i : Fin (n + 1)) : (e H i.castSucc).RelStruct (e H i.succ) i where
  map := T i ≫ H.h
  δ_castSucc_map := by rw [← Category.assoc, δ_castSucc_T]; rfl
  δ_succ_map := by rw [← Category.assoc, δ_succ_T]; rfl
  δ_map_of_lt k hk := by
    obtain ⟨v, hv⟩ := exists_factor k i (Or.inl hk)
    rw [← Category.assoc]
    exact comp_h_eq_const H _ v (by rw [Category.assoc, T_fst, hv])
  δ_map_of_gt k hk := by
    obtain ⟨v, hv⟩ := exists_factor k i (Or.inr hk)
    rw [← Category.assoc]
    exact comp_h_eq_const H _ v (by rw [Category.assoc, T_fst, hv])

end Prism

/-- **Homotopy invariance.** Pointed simplices of a Kan complex related by a homotopy
`Δ[n] ⊗ Δ[1] ⟶ Y` relative to `∂Δ[n]` have the same class in `π_n(Y, y)`. -/
theorem mk_eq_mk_of_homotopy [KanComplex Y] {p q : Y.PtSimplex n y}
    (H : RelativeMorphism.Homotopy p q) : mk p = mk q := by
  have key : ∀ k : ℕ, (hk : k ≤ n + 1) → mk (Prism.e H 0) = mk (Prism.e H ⟨k, by omega⟩) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (by omega)]
      exact mk_eq_mk_of_relStruct_at (Prism.relStruct H ⟨k, by omega⟩)
  have h := key (n + 1) le_rfl
  rw [Prism.e_zero] at h
  exact (h.trans (congrArg mk (Prism.e_last H))).symm

/-- The class in `π_n(Y, y)` of a homotopy class of pointed simplices relative to the
boundary (Mathlib's `RelativeMorphism.HomotopyClass`). -/
def ofHomotopyClass [KanComplex Y] :
    RelativeMorphism.HomotopyClass (∂Δ[n]) (Subcomplex.ofSimplex y)
      (const ⟨y, Subcomplex.mem_ofSimplex_obj y⟩) → SimplicialHomotopyGroup Y n y :=
  Quot.lift mk (fun _ _ ⟨H⟩ ↦ mk_eq_mk_of_homotopy H)

lemma ofHomotopyClass_homotopyClass [KanComplex Y] (p : Y.PtSimplex n y) :
    ofHomotopyClass p.homotopyClass = mk p := rfl

lemma ofHomotopyClass_surjective [KanComplex Y] :
    Function.Surjective (ofHomotopyClass (Y := Y) (n := n) (y := y)) := by
  intro g
  induction g using induction_on with | h p => exact ⟨p.homotopyClass, rfl⟩

section Invariance

variable {X : SSet.{u}} {x : X _⦋0⦌}

/-- **Pointed homotopic maps induce the same map on homotopy groups.** -/
theorem map_eq_map_of_homotopy [KanComplex Y] (f g : X ⟶ Y) (hf : f.app _ x = y)
    (hg : g.app _ x = y)
    (H : (RelativeMorphism.ofSimplex₀ f x y hf).Homotopy (RelativeMorphism.ofSimplex₀ g x y hg))
    (a : SimplicialHomotopyGroup X n x) : map f y hf a = map g y hg a := by
  induction a using induction_on with | h p => ?_
  rw [map_mk, map_mk]
  exact mk_eq_mk_of_homotopy (H.precomp p (comp_const _ _))

/-- **Pointed homotopy equivalences induce bijections on homotopy groups.** If `f : X ⟶ Y`
and `g : Y ⟶ X` are pointed maps of Kan complexes whose composites are pointed homotopic to
the identities, then `f` induces a bijection `π_n(X, x) → π_n(Y, y)`. -/
theorem map_bijective_of_homotopyEquiv [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (g : Y ⟶ X)
    (hf : f.app _ x = y) (hg : g.app _ y = x)
    (H₁ : (RelativeMorphism.ofSimplex₀ (f ≫ g) x x (by simp [hf, hg])).Homotopy
      (RelativeMorphism.ofSimplex₀ (𝟙 X) x x rfl))
    (H₂ : (RelativeMorphism.ofSimplex₀ (g ≫ f) y y (by simp [hf, hg])).Homotopy
      (RelativeMorphism.ofSimplex₀ (𝟙 Y) y y rfl)) :
    Function.Bijective (map (n := n) f y hf) := by
  refine Function.bijective_iff_has_inverse.2 ⟨map g x hg, fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [← map_comp, map_eq_map_of_homotopy _ _ _ _ H₁, map_id]
  · rw [← map_comp, map_eq_map_of_homotopy _ _ _ _ H₂, map_id]

end Invariance

end SimplicialHomotopyGroup

end HigherToposTheory
