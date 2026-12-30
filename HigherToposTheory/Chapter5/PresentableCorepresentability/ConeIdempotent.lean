module

import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Coherent idempotent from an identity cone
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private def prefixOrdinalIso (n : ℕ) : (⦋0 + n + 1⦌ : SimplexCategory) ≅ ⦋n + 1⦌ :=
  eqToIso (congrArg SimplexCategory.mk (by omega))

private def prefixSimplexIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ≅ Δ[n+1] :=
  simplicialJoinStdIso 0 n ≪≫ stdSimplex.mapIso (prefixOrdinalIso n)

private theorem prefixOrdinalInr (n : ℕ) :
    AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌ ≫ (prefixOrdinalIso n).hom =
      SimplexCategory.δ 0 := by
  apply SimplexCategory.Hom.ext
  ext j
  simp [prefixOrdinalIso, AugmentedSimplexCategory.inr'_eval, SimplexCategory.δ]

private theorem prefixSimplexIso_inr (n : ℕ) :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (prefixSimplexIso n).hom =
      stdSimplex.δ (0 : Fin (n+2)) := by
  change simplicialJoinInr Δ[0] Δ[n] ≫ (simplicialJoinStdIso 0 n).hom ≫
    stdSimplex.map (prefixOrdinalIso n).hom = _
  rw [← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp, prefixOrdinalInr]
  rfl

private theorem prefixOrdinalFace (n : ℕ) (i : Fin (n+2)) :
    AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) ≫
      (prefixOrdinalIso (n+1)).hom =
    (prefixOrdinalIso n).hom ≫ SimplexCategory.δ i.succ := by
  apply SimplexCategory.Hom.ext
  ext j
  simp [AugmentedSimplexCategory.tensorHomOf, prefixOrdinalIso]
  let k : Fin (1 + (n+1)) := Fin.cast (by simp [Nat.add_comm]) j
  have h (l : Fin (1 + (n+1))) :
      (Fin.addCases (motive := fun _ ↦ Fin (1 + (n+2)))
        (fun a ↦ Fin.castAdd (n+2) a) (fun a ↦ Fin.natAdd 1 (i.succAbove a)) l).val =
        (i.succ.succAbove (l.cast (by omega))).val := by
    cases l using Fin.addCases with
    | left a =>
      obtain rfl : a = 0 := Subsingleton.elim _ _
      have he : (Fin.castAdd (n+1) (0 : Fin 1)).cast (by omega : 1 + (n+1) = n+2) = 0 :=
        Fin.ext rfl
      rw [Fin.addCases_left, he, Fin.succ_succAbove_zero]
      rfl
    | right a =>
      have he : (Fin.natAdd 1 a).cast (by omega : 1 + (n+1) = n+2) = a.succ := by
        apply Fin.ext
        simp
      rw [Fin.addCases_right, he, Fin.succ_succAbove_succ]
      simp [Nat.add_comm]
  exact h k

private theorem prefixSimplexIso_face (n : ℕ) (i : Fin (n+2)) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
      (prefixSimplexIso (n+1)).hom =
    (prefixSimplexIso n).hom ≫ stdSimplex.δ i.succ := by
  change _ ≫ (simplicialJoinStdIso 0 (n+1)).hom ≫ stdSimplex.map (prefixOrdinalIso (n+1)).hom =
    ((simplicialJoinStdIso 0 n).hom ≫ stdSimplex.map (prefixOrdinalIso n).hom) ≫
      stdSimplex.map (SimplexCategory.δ i.succ)
  rw [← Category.assoc, ← stdSimplex.map_id ⦋0⦌]
  unfold CosimplicialObject.δ
  rw [simplicialJoinStdIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((simplicialJoinStdIso 0 n).hom ≫ ·) (congrArg stdSimplex.map (prefixOrdinalFace n i))

private def coneSimplex {T : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ T :=
  match n with
  | 0 => simplicialJoinInl (Δ[0] : SSet.{u}) T ≫ q
  | n+1 => (prefixSimplexIso n).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coneSimplex q n) ≫ q

private theorem coneSimplex_face_zero {T : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T) (n : ℕ) :
    stdSimplex.δ (0 : Fin (n+2)) ≫ coneSimplex q (n+1) = coneSimplex q n := by
  rw [coneSimplex, ← prefixSimplexIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq, Category.comp_id]

private theorem coneSimplex_face {T : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T) (n : ℕ) (i : Fin (n+2)) :
    stdSimplex.δ i ≫ coneSimplex q (n+1) = coneSimplex q n := by
  induction n with
  | zero =>
    refine Fin.cases (coneSimplex_face_zero q hq 0) (fun j ↦ ?_) i
    fin_cases j
    have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (prefixSimplexIso 0).hom =
        stdSimplex.δ (1 : Fin 2) := by
      simp [prefixSimplexIso, prefixOrdinalIso, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
        SimplexCategory.δ (1 : Fin 2))
    change stdSimplex.δ (1 : Fin 2) ≫ (prefixSimplexIso 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coneSimplex q 0) ≫ q = _
    rw [← h, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
    rfl
  | succ n ih =>
    refine Fin.cases (coneSimplex_face_zero q hq (n+1)) (fun j ↦ ?_) i
    have h : stdSimplex.δ j.succ ≫ (prefixSimplexIso (n+1)).inv =
        (prefixSimplexIso n).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ j) := by
      apply (cancel_mono (prefixSimplexIso (n+1)).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
        prefixSimplexIso_face, Iso.inv_hom_id_assoc]
    change stdSimplex.δ j.succ ≫ (prefixSimplexIso (n+1)).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coneSimplex q (n+1)) ≫ q = _
    rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp_assoc,
      prod_comp, Category.id_comp, ih]
    rfl

private def coneFamily {T : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (n : ℕ) : T _⦋n⦌ :=
  SSet.yonedaEquiv (coneSimplex q n)

private theorem coneFamily_face {T : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T) (n : ℕ) (i : Fin (n+2)) :
    T.δ i (coneFamily q (n+1)) = coneFamily q n := by
  rw [coneFamily, ← SSet.stdSimplex.yonedaEquiv_δ_comp, coneSimplex_face q hq n i]
  rfl

private theorem coneFamily_map_mono {T : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T)
    {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] :
    T.map f.op (coneFamily q n) = coneFamily q m := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.1 (SimplexCategory.len_le_of_mono f)
    rw [SimplexCategory.eq_id_of_mono f, op_id, Functor.map_id_apply]
  | succ n ih =>
    by_cases hs : Function.Surjective f.toOrderHom
    · have : Epi f := SimplexCategory.epi_iff_surjective.2 hs
      obtain rfl : m = n+1 :=
        le_antisymm (SimplexCategory.len_le_of_mono f) (SimplexCategory.len_le_of_epi f)
      rw [SimplexCategory.eq_id_of_mono f, op_id, Functor.map_id_apply]
    · obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f hs
      let := mono_of_mono θ (SimplexCategory.δ i)
      rw [op_comp, Functor.map_comp_apply]
      change T.map θ.op (T.δ i (coneFamily q (n+1))) = _
      rw [coneFamily_face q hq, ih]

private theorem coneFamily_value_exists {T : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    {n : ℕ} (y : (Idem : SSet.{u}) _⦋n⦌) :
    ∃ z : T _⦋n⦌, ∃ (m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌), Epi a ∧
      y = Idem.map a.op (idem_hasUniqueNonDegenerateSimplices.simplex m) ∧
      z = T.map a.op (coneFamily q m) := by
  obtain ⟨m, a, ha, hy⟩ := idem_hasUniqueNonDegenerateSimplices.exists_eq_map_simplex y
  exact ⟨_, m, a, ha, hy, rfl⟩

private def coneFamily_value {T : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    {n : ℕ} (y : (Idem : SSet.{u}) _⦋n⦌) : T _⦋n⦌ :=
  (coneFamily_value_exists q y).choose

private theorem coneFamily_value_map_epi {T : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] :
    coneFamily_value q (Idem.map f.op (idem_hasUniqueNonDegenerateSimplices.simplex m)) =
      T.map f.op (coneFamily q m) := by
  let hK : HasUniqueNonDegenerateSimplices (Idem : SSet.{u}) := idem_hasUniqueNonDegenerateSimplices
  obtain ⟨m₂, f₂, hf₂, hy₂, hz⟩ :=
    (coneFamily_value_exists q (Idem.map f.op (hK.simplex m))).choose_spec
  obtain rfl : m = m₂ := Idem.unique_nonDegenerate_dim _ f ⟨_, hK.simplex_mem m⟩ rfl f₂
    ⟨_, hK.simplex_mem m₂⟩ hy₂
  obtain rfl : f = f₂ := Idem.unique_nonDegenerate_map _ f ⟨_, hK.simplex_mem m⟩ rfl f₂
    ⟨_, hK.simplex_mem m⟩ hy₂
  exact hz

private def coherentIdempotentOfIdentityCone {T : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T) : (Idem : SSet.{u}) ⟶ T where
  app d := ↾fun y ↦ coneFamily_value q (n := d.unop.len) y
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨n'⟩⟩ ⟨g⟩
    ext y
    let hK : HasUniqueNonDegenerateSimplices (Idem : SSet.{u}) := idem_hasUniqueNonDegenerateSimplices
    obtain ⟨m, f, hf, rfl⟩ := hK.exists_eq_map_simplex y
    change coneFamily_value q (Idem.map g.op (Idem.map f.op (hK.simplex m))) =
      T.map g.op (coneFamily_value q (Idem.map f.op (hK.simplex m)))
    rw [coneFamily_value_map_epi, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      hK.map_simplex_eq idem_nonDegenerateClosedUnderFaces]
    conv_rhs => rw [← image.fac (g ≫ f), op_comp, Functor.map_comp_apply,
      coneFamily_map_mono q hq]
    exact coneFamily_value_map_epi q _

private theorem coherentIdempotentOfIdentityCone_simplex {T : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ T)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) T ≫ q = 𝟙 T) (n : ℕ) :
    SSet.yonedaEquiv.symm (idemChainE n) ≫ coherentIdempotentOfIdentityCone q hq =
      coneSimplex q n := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  have h := (SSet.yonedaEquiv (X := (Idem : SSet.{u})) (n := ⦋n⦌)).apply_symm_apply
    (show (Idem : SSet.{u}) _⦋n⦌ from idemChainE n)
  rw [h]
  let hK : HasUniqueNonDegenerateSimplices (Idem : SSet.{u}) := idem_hasUniqueNonDegenerateSimplices
  have hx : idemChainE n = hK.simplex n := hK.eq_simplex ((idem_mem_nonDegenerate_iff _).2 rfl)
  change coneFamily_value q (idemChainE n) = coneFamily q n
  rw [hx, ← Functor.map_id_apply Idem (op ⦋n⦌) (hK.simplex n)]
  change coneFamily_value q (Idem.map (𝟙 ⦋n⦌).op (hK.simplex n)) = _
  rw [coneFamily_value_map_epi, op_id, Functor.map_id_apply]


end
end HigherToposTheory.PresentableCorepresentability
