module

import HigherToposTheory.Chapter4.HomotopyIdempotentTelescope

/-!
# A non-strict homotopy idempotent on a complex with nonsplit differential

The acceptance control of Hub #4096, taken from Yonoha's acceptance criteria in the
[issue body](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4096).
Over `ℤ`, take two copies of `ℤ —2→ ℤ` in degrees `1 → 0`,
so every term is `ℤ²` and the differential is `2`, which has no inner inverse over `ℤ`. Let `e`
act by `diag(3, 2)` in each degree. Then `e² - e = diag(6, 2) = dH + Hd` for the homotopy
`H = diag(3, 1)` from degree `0` to degree `1`.

* `e` is not a strict idempotent (`e_not_idempotent`);
* `e` is neither null-homotopic nor homotopic to the identity, because `3` and `1 - 2` are odd
  (`e_not_nullHomotopic`, `e_not_homotopic_id`); on `H₀ = (ℤ/2)²` it is the projection onto the
  first summand;
* `finiteSplitOfHomotopyIdempotent` applies, and the complex of any splitting of `e` is not
  contractible (`split_not_contractible`), in particular not zero (`split_nontrivial`);
* one degree cancellation on the nonzero finite `V = D₀ ⊕ D₋₁ ≅ ℤ²`, for the identity domination
  of `D` by itself: `cancelledDegreeZeroIso` identifies the cancelled degree-zero term with `ℤ²`,
  and the element `(1, 0)` sits in `D₀ ⊕ V` with first coordinate `(-1, 0)`
  (`cancelledDegreeZero_coord`, `cancelledDegreeZero_moving`).
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HigherToposTheory.FiniteDominationCancellation HigherToposTheory.HomotopyIdempotentTelescope

namespace HigherToposTheory.Examples.HomotopyIdempotentTelescope

/-- The terms: `ℤ²` in degrees `0` and `1`, zero elsewhere. -/
abbrev T (n : ℤ) := PLift (n = 0 ∨ n = 1) → ℤ × ℤ

/-- `diag(a, b)` on `ℤ²`. -/
def diag (a b : ℤ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  (a • LinearMap.id).prodMap (b • LinearMap.id)

@[simp] theorem diag_apply (a b : ℤ) (x : ℤ × ℤ) : diag a b x = (a * x.1, b * x.2) := by
  simp [diag]

/-- The differential `2 : ℤ² ⟶ ℤ²` from degree `1` to degree `0`. -/
def dl (i j : ℤ) : T i →ₗ[ℤ] T j :=
  LinearMap.pi fun _ => if h : i = 1 ∧ j = 0 then
    diag 2 2 ∘ₗ LinearMap.proj (⟨Or.inr h.1⟩ : PLift (i = 0 ∨ i = 1)) else 0

theorem dl_apply (i j : ℤ) (x : T i) (l : PLift (j = 0 ∨ j = 1)) :
    dl i j x l = if h : i = 1 ∧ j = 0 then diag 2 2 (x ⟨Or.inr h.1⟩) else 0 := by
  simp only [dl, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The homotopy `diag(3, 1)` from degree `0` to degree `1`. -/
def kl (i j : ℤ) : T i →ₗ[ℤ] T j :=
  LinearMap.pi fun _ => if h : i = 0 ∧ j = 1 then
    diag 3 1 ∘ₗ LinearMap.proj (⟨Or.inl h.1⟩ : PLift (i = 0 ∨ i = 1)) else 0

theorem kl_apply (i j : ℤ) (x : T i) (l : PLift (j = 0 ∨ j = 1)) :
    kl i j x l = if h : i = 0 ∧ j = 1 then diag 3 1 (x ⟨Or.inl h.1⟩) else 0 := by
  simp only [kl, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem hom_ext' {i j : ℤ} {f g : ModuleCat.of ℤ (T i) ⟶ ModuleCat.of ℤ (T j)}
    (h : ∀ x l, f.hom x l = g.hom x l) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun x => funext fun l => h x l)

/-- Two copies of `ℤ —2→ ℤ` in degrees `1 → 0`. -/
abbrev D : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X n := ModuleCat.of ℤ (T n)
  d i j := ModuleCat.ofHom (dl i j)
  shape i j h := hom_ext' fun x l => by
    simp only [ComplexShape.down_Rel] at h
    simp only [ModuleCat.hom_ofHom, dl_apply, show ¬(i = 1 ∧ j = 0) by omega, dite_false]
    rfl
  d_comp_d' i j k _ _ := hom_ext' fun x l => by
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, dl_apply]
    split_ifs with h₁ h₂ <;> first | omega | (simp only [map_zero]; rfl) | rfl

/-- `e = diag(3, 2)` in each degree. -/
def e : D ⟶ D where
  f n := ModuleCat.ofHom ((diag 3 2).compLeft _)
  comm' i j _ := hom_ext' fun x l => by
    simp only [D, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, dl_apply,
      LinearMap.compLeft_apply, Function.comp_apply]
    split_ifs <;> simp <;> first | rfl | ring

/-- The graded map `H = diag(3, 1)` from degree `0` to degree `1`. -/
def H (i j : ℤ) : D.X i ⟶ D.X j := ModuleCat.ofHom (kl i j)

theorem e_sq_sub : e ≫ e - e = Homotopy.nullHomotopicMap H := by
  apply HomologicalComplex.hom_ext
  intro n
  have r₁ : (ComplexShape.down ℤ).Rel (n + 1) n := by simp
  have r₀ : (ComplexShape.down ℤ).Rel n (n - 1) := by simp
  rw [Homotopy.nullHomotopicMap_f r₁ r₀]
  refine hom_ext' fun x l => ?_
  obtain ⟨hl⟩ := l
  rcases hl with rfl | rfl <;>
  · simp [e, H, dl_apply, kl_apply]
    constructor <;> ring

/-- The homotopy `e ≫ e ≃ e`. -/
noncomputable def eHomotopy : Homotopy (e ≫ e) e :=
  Homotopy.equivSubZero.symm ((Homotopy.ofEq e_sq_sub).trans
    (Homotopy.nullHomotopy H (fun i j hij => hom_ext' fun x l => by
      simp only [ComplexShape.down_Rel] at hij
      simp only [H, ModuleCat.hom_ofHom, kl_apply, show ¬(i = 0 ∧ j = 1) by omega, dite_false]
      rfl)))

/-- `e` is not a strict idempotent. -/
theorem e_not_idempotent : e ≫ e ≠ e := by
  intro h
  have := congrArg (fun φ : D ⟶ D => ((φ.f 0).hom (fun _ => (1, 0)) ⟨Or.inl rfl⟩).1) h
  simp [e] at this

/-- `e` is not null-homotopic: its degree-zero component `diag(3, 2)` is not divisible by `2`. -/
theorem e_not_nullHomotopic : IsEmpty (Homotopy e 0) := by
  refine ⟨fun K => ?_⟩
  have hc := K.comm 0
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp)] at hc
  have hd : D.d 0 (-1) = 0 := hom_ext' fun x l => by
    simp only [ModuleCat.hom_ofHom, dl_apply]
    rfl
  rw [hd, zero_comp, zero_add, zero_f, add_zero] at hc
  have := congrArg (fun φ : D.X 0 ⟶ D.X 0 => (φ.hom (fun _ => (1, 0)) ⟨Or.inl rfl⟩).1) hc
  simp [e, dl_apply] at this
  omega

/-- `e` is not homotopic to the identity: `1 - e = diag(-2, -1)` is not divisible by `2`. -/
theorem e_not_homotopic_id : IsEmpty (Homotopy (𝟙 D) e) := by
  refine ⟨fun K => ?_⟩
  have hc := K.comm 0
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by simp)] at hc
  have hd : D.d 0 (-1) = 0 := hom_ext' fun x l => by
    simp only [ModuleCat.hom_ofHom, dl_apply]
    rfl
  rw [hd, zero_comp, zero_add] at hc
  have := congrArg (fun φ : D.X 0 ⟶ D.X 0 => (φ.hom (fun _ => (0, 1)) ⟨Or.inl rfl⟩).2) hc
  simp [e, dl_apply] at this
  omega

theorem supported_D : Supported D 0 1 := by
  intro n hn
  have : Subsingleton (T n) := ⟨fun x y => funext fun ⟨h⟩ => by omega⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ (T n))

/-- The splitting through a bounded complex of finite projective `ℤ`-modules exists. -/
theorem nonempty_split : Nonempty (FiniteIdempotentSplit e 0 (1 + 1)) :=
  ⟨finiteSplitOfHomotopyIdempotent supported_D
    (fun n => show Module.Finite ℤ (T n) from inferInstance)
    (fun n => show Module.Projective ℤ (T n) from inferInstance) e eHomotopy⟩

/-- The complex of any splitting of `e` is not contractible: otherwise `e ≃ r ≫ i ≃ 0`. -/
theorem split_not_contractible {l M : ℤ} (S : FiniteIdempotentSplit e l M) :
    IsEmpty (Homotopy (𝟙 S.obj) 0) := by
  refine ⟨fun K => e_not_nullHomotopic.false ?_⟩
  have h1 : Homotopy (S.retractMap ≫ 𝟙 S.obj ≫ S.includeMap)
      (S.retractMap ≫ 0 ≫ S.includeMap) :=
    (K.compRight S.includeMap).compLeft S.retractMap
  exact S.originalHomotopy.symm.trans
    ((Homotopy.ofEq (by simp)).trans (h1.trans (Homotopy.ofEq (by simp))))

/-- Every splitting of `e` has a nonzero term. -/
theorem split_nontrivial {l M : ℤ} (S : FiniteIdempotentSplit e l M) :
    ¬ ∀ n, IsZero (S.obj.X n) := by
  intro hz
  have h0 : S.retractMap ≫ S.includeMap = 0 := by
    ext n : 1
    rw [comp_f, (hz n).eq_of_tgt (S.retractMap.f n) 0, zero_comp, zero_f]
  exact e_not_nullHomotopic.false (S.originalHomotopy.symm.trans (Homotopy.ofEq h0))

/-! ### One cancellation step on a nonzero finite `V` -/

/-- The identity domination of `D` by itself, with the zero homotopy. -/
noncomputable def idDomination : Homotopy (𝟙 D) (𝟙 D ≫ 𝟙 D) := Homotopy.ofEq (by simp)

/-- Cancelling degree `0` of the identity domination: the new term is `V = D₀ ⊕ D₋₁ ≅ D₀ = ℤ²`. -/
noncomputable def cancelledDegreeZeroIso :
    (cancelledDominationComplex (𝟙 D) (𝟙 D) idDomination 0).X 0 ≅ D.X 0 :=
  cancelledDominationLower (𝟙 D) (𝟙 D) idDomination 0 ≪≫
    biprodLeftIsoOfRightZero (supported_D (0 - 1) (by omega))

/-- In `D₀ ⊕ V`, an element `x` of `ℤ²` sits with first coordinate `-x`. -/
theorem cancelledDegreeZero_coord :
    cancelledDegreeZeroIso.inv ≫
        (kerIncl (spotProjection 0 (domr (𝟙 D) idDomination 0 ≫ doms (𝟙 D) idDomination 0))).f 0 ≫
          biprod.fst = -𝟙 (D.X 0) := by
  have h : cancelledDegreeZeroIso.inv =
      biprod.inl ≫ (cancelledDominationLower (𝟙 D) (𝟙 D) idDomination 0).inv := rfl
  rw [h, Category.assoc, cancelledDominationLower_inv_kerIncl_assoc]
  simp [domR, idDomination]

/-- The moving element `(1, 0)`. -/
theorem cancelledDegreeZero_moving :
    ((cancelledDegreeZeroIso.inv ≫
        (kerIncl (spotProjection 0 (domr (𝟙 D) idDomination 0 ≫ doms (𝟙 D) idDomination 0))).f 0 ≫
          biprod.fst).hom (fun _ => (1, 0)) ⟨Or.inl rfl⟩) = (-1, 0) := by
  rw [cancelledDegreeZero_coord]
  rfl

end HigherToposTheory.Examples.HomotopyIdempotentTelescope
