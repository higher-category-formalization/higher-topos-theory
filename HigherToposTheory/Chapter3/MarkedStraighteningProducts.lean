module

public import HigherToposTheory.Chapter3.MarkedStraighteningProductEdgeCases
public import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningProductPointCases
import all HigherToposTheory.Chapter3.MarkedStraighteningProductEdgeCases
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct

/-!
# Products and marked straightening (HTT Proposition 3.2.1.13)

This file completes the proof of
[HTT Proposition 3.2.1.13, April 9, 2017, printed p. 176](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194):
for arbitrary simplicial sets `S, S'`, small simplicial categories `B, B'`, simplicial functors
`φ : C[S] ⟶ B` and `φ' : C[S'] ⟶ B'`, and marked simplicial sets `M ∈ (Set⁺_Δ)/S` and
`M' ∈ (Set⁺_Δ)/S'`, the natural comparison morphism
`coherentMarkedStraighteningProductComparison φ φ' M M'` is an objectwise Cartesian equivalence
(`MarkedSSet.absoluteCartesianEquivalences` at every object of `B × B'`).
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet EnrichedCategory MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

/-! ### Section 1: Triangle pushout decomposition of `Δ[1] ⊗ Δ[1]` -/

section TrianglePushout

/-- Upper-left nondegenerate 2-simplex `(0,0) → (0,1) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
def triSigma1 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))

/-- Lower-right nondegenerate 2-simplex `(0,0) → (1,0) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
def triSigma2 : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))

/-- Diagonal edge `(0,0) → (1,1)` of `Δ[1] ⊗ Δ[1]`. -/
def diagEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))

private theorem stdSimplex_δ1_σ0 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ1_σ1 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ2_σ0 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ2_σ1 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ0_σ0 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

private theorem stdSimplex_δ0_σ1 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ stdSimplex.δ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

theorem δ1_triSigma1 : stdSimplex.δ (1 : Fin 3) ≫ triSigma1.{u} = diagEdge.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, triSigma1, lift_fst, diagEdge, lift_fst, stdSimplex_δ1_σ0]
  · rw [Category.assoc, triSigma1, lift_snd, diagEdge, lift_snd, stdSimplex_δ1_σ1]

theorem δ1_triSigma2 : stdSimplex.δ (1 : Fin 3) ≫ triSigma2.{u} = diagEdge.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, triSigma2, lift_fst, diagEdge, lift_fst, stdSimplex_δ1_σ1]
  · rw [Category.assoc, triSigma2, lift_snd, diagEdge, lift_snd, stdSimplex_δ1_σ0]

private theorem triSigma1_app {d : SimplexCategoryᵒᵖ} (x : (Δ[2] : SSet.{u}).obj d) :
    triSigma1.app d x =
      ((stdSimplex.σ (0 : Fin 2)).app d x, (stdSimplex.σ (1 : Fin 2)).app d x) := rfl

private theorem triSigma2_app {d : SimplexCategoryᵒᵖ} (x : (Δ[2] : SSet.{u}).obj d) :
    triSigma2.app d x =
      ((stdSimplex.σ (1 : Fin 2)).app d x, (stdSimplex.σ (0 : Fin 2)).app d x) := rfl

private theorem diagEdge_app {d : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj d) :
    diagEdge.app d x = (x, x) := rfl

private theorem fin3_eq_of_σ0_σ1 {a b : Fin 3}
    (h1 : ((SimplexCategory.σ (0 : Fin 2)).toOrderHom a : ℕ) =
      ((SimplexCategory.σ (0 : Fin 2)).toOrderHom b : ℕ))
    (h2 : ((SimplexCategory.σ (1 : Fin 2)).toOrderHom a : ℕ) =
      ((SimplexCategory.σ (1 : Fin 2)).toOrderHom b : ℕ)) : (a : ℕ) = b := by
  revert h1 h2; fin_cases a <;> fin_cases b <;> decide

private theorem tri1_mono {a1 a2 b1 b2 : Fin 2} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2)
    (hi : a1 ≤ b1) (hj : a2 ≤ b2) :
    (if a1 = 1 then (2 : Fin 3) else if b1 = 1 then 1 else 0) ≤
      (if a2 = 1 then 2 else if b2 = 1 then 1 else 0) := by
  revert h1 h2 hi hj; fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide

private theorem tri1_σ0 {a b : Fin 2} (h : a ≤ b) :
    ((SimplexCategory.σ (0 : Fin 2)).toOrderHom
      (if a = 1 then (2 : Fin 3) else if b = 1 then 1 else 0) : ℕ) = a := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private theorem tri1_σ1 {a b : Fin 2} (h : a ≤ b) :
    ((SimplexCategory.σ (1 : Fin 2)).toOrderHom
      (if a = 1 then (2 : Fin 3) else if b = 1 then 1 else 0) : ℕ) = b := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private theorem fin2_no_cross {a1 a2 b1 b2 : Fin 2} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2)
    (hi : b1 < a1) (hj : a2 < b2) : False := by
  revert h1 h2 hi hj; fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide

private theorem fin3_δ2_δ0_eq {ka kb : Fin 2} {x : Fin 3}
    (h1 : ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ka : ℕ) = x)
    (h2 : ((SimplexCategory.δ (0 : Fin 3)).toOrderHom kb : ℕ) = x) : (x : ℕ) = 1 := by
  revert h1 h2; fin_cases ka <;> fin_cases kb <;> fin_cases x <;> decide

instance mono_triSigma1 : Mono triSigma1.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y hxy
  have h1 : (stdSimplex.σ (0 : Fin 2)).app d x = (stdSimplex.σ (0 : Fin 2)).app d y :=
    congrArg Prod.fst hxy
  have h2 : (stdSimplex.σ (1 : Fin 2)).app d x = (stdSimplex.σ (1 : Fin 2)).app d y :=
    congrArg Prod.snd hxy
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i
  exact fin3_eq_of_σ0_σ1
    (congrArg (fun a ↦ ((stdSimplex.objEquiv a).toOrderHom i : ℕ)) h1)
    (congrArg (fun a ↦ ((stdSimplex.objEquiv a).toOrderHom i : ℕ)) h2)

instance mono_triSigma2 : Mono triSigma2.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y hxy
  have h1 : (stdSimplex.σ (1 : Fin 2)).app d x = (stdSimplex.σ (1 : Fin 2)).app d y :=
    congrArg Prod.fst hxy
  have h2 : (stdSimplex.σ (0 : Fin 2)).app d x = (stdSimplex.σ (0 : Fin 2)).app d y :=
    congrArg Prod.snd hxy
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i
  exact fin3_eq_of_σ0_σ1
    (congrArg (fun a ↦ ((stdSimplex.objEquiv a).toOrderHom i : ℕ)) h2)
    (congrArg (fun a ↦ ((stdSimplex.objEquiv a).toOrderHom i : ℕ)) h1)

instance mono_diagEdge : Mono diagEdge.{u} :=
  mono_of_mono_fac (lift_fst (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})))

private theorem mem_range_triSigma1_iff {d : SimplexCategoryᵒᵖ}
    (ab : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) :
    ab ∈ (Subcomplex.range triSigma1.{u}).obj d ↔
      ∀ i, (stdSimplex.objEquiv ab.1).toOrderHom i ≤ (stdSimplex.objEquiv ab.2).toOrderHom i := by
  constructor
  · rintro ⟨x, hx⟩ i
    rw [← hx, triSigma1_app]
    change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i) ≤
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i)
    generalize (stdSimplex.objEquiv x).toOrderHom i = k
    fin_cases k <;> decide
  · intro hle
    let f : unop d ⟶ ⦋2⦌ := SimplexCategory.Hom.mk
      ⟨fun i ↦ if (stdSimplex.objEquiv ab.1).toOrderHom i = 1 then 2
        else if (stdSimplex.objEquiv ab.2).toOrderHom i = 1 then 1 else 0,
        fun i j hij ↦ tri1_mono ((stdSimplex.objEquiv ab.1).toOrderHom.monotone hij)
          ((stdSimplex.objEquiv ab.2).toOrderHom.monotone hij) (hle i) (hle j)⟩
    refine ⟨stdSimplex.objEquiv.symm f, ?_⟩
    rw [triSigma1_app]
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      exact tri1_σ0 (hle i)
    · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      exact tri1_σ1 (hle i)

private theorem mem_range_triSigma2_iff {d : SimplexCategoryᵒᵖ}
    (ab : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) :
    ab ∈ (Subcomplex.range triSigma2.{u}).obj d ↔
      ∀ i, (stdSimplex.objEquiv ab.2).toOrderHom i ≤ (stdSimplex.objEquiv ab.1).toOrderHom i := by
  constructor
  · rintro ⟨x, hx⟩ i
    rw [← hx, triSigma2_app]
    change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i) ≤
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i)
    generalize (stdSimplex.objEquiv x).toOrderHom i = k
    fin_cases k <;> decide
  · intro hle
    let f : unop d ⟶ ⦋2⦌ := SimplexCategory.Hom.mk
      ⟨fun i ↦ if (stdSimplex.objEquiv ab.2).toOrderHom i = 1 then 2
        else if (stdSimplex.objEquiv ab.1).toOrderHom i = 1 then 1 else 0,
        fun i j hij ↦ tri1_mono ((stdSimplex.objEquiv ab.2).toOrderHom.monotone hij)
          ((stdSimplex.objEquiv ab.1).toOrderHom.monotone hij) (hle i) (hle j)⟩
    refine ⟨stdSimplex.objEquiv.symm f, ?_⟩
    rw [triSigma2_app]
    apply Prod.ext
    · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      exact tri1_σ1 (hle i)
    · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      exact tri1_σ0 (hle i)

private theorem mem_range_diagEdge_iff {d : SimplexCategoryᵒᵖ}
    (ab : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) :
    ab ∈ (Subcomplex.range diagEdge.{u}).obj d ↔ ab.1 = ab.2 := by
  constructor
  · rintro ⟨x, hx⟩; rw [← hx, diagEdge_app]
  · intro h; refine ⟨ab.1, ?_⟩; rw [diagEdge_app]; exact Prod.ext rfl h

private theorem range_triSigma1_sup_triSigma2 :
    Subcomplex.range triSigma1.{u} ⊔ Subcomplex.range triSigma2.{u} = ⊤ := by
  ext d ab
  simp only [Subfunctor.max_obj, Set.mem_union, Subfunctor.top_obj, Set.mem_univ, iff_true,
    mem_range_triSigma1_iff, mem_range_triSigma2_iff]
  by_contra h
  push Not at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  rcases le_total i j with hij | hji
  · exact fin2_no_cross ((stdSimplex.objEquiv ab.1).toOrderHom.monotone hij)
      ((stdSimplex.objEquiv ab.2).toOrderHom.monotone hij) hi hj
  · exact fin2_no_cross ((stdSimplex.objEquiv ab.2).toOrderHom.monotone hji)
      ((stdSimplex.objEquiv ab.1).toOrderHom.monotone hji) hj hi

private theorem range_triSigma1_inf_triSigma2 :
    Subcomplex.range triSigma1.{u} ⊓ Subcomplex.range triSigma2.{u} =
      Subcomplex.range diagEdge.{u} := by
  ext d ab
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_range_triSigma1_iff,
    mem_range_triSigma2_iff, mem_range_diagEdge_iff]
  constructor
  · rintro ⟨h1, h2⟩
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val (le_antisymm (h1 i) (h2 i))
  · rintro h; rw [h]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- `Δ[1] ⊗ Δ[1]` is the pushout of the two nondegenerate 2-simplices `triSigma1` and
`triSigma2` glued along their common diagonal edge `diagEdge`. -/
theorem isPushout_triSigma_sset :
    IsPushout (stdSimplex.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      triSigma1.{u} triSigma2.{u} := by
  let R₁ := Subcomplex.range triSigma1.{u}
  let R₂ := Subcomplex.range triSigma2.{u}
  let R₀ := Subcomplex.range diagEdge.{u}
  have hpo : IsPushout
      (Subcomplex.homOfLE (by dsimp only [R₀, R₁]; rw [← range_triSigma1_inf_triSigma2]; exact inf_le_left : R₀ ≤ R₁))
      (Subcomplex.homOfLE (by dsimp only [R₀, R₂]; rw [← range_triSigma1_inf_triSigma2]; exact inf_le_right : R₀ ≤ R₂))
      (Subcomplex.homOfLE (by exact le_top : R₁ ≤ ⊤))
      (Subcomplex.homOfLE (by exact le_top : R₂ ≤ ⊤)) :=
    Subcomplex.BicartSq.isPushout ⟨range_triSigma1_sup_triSigma2, range_triSigma1_inf_triSigma2⟩
  let e₀ : (Δ[1] : SSet.{u}) ≅ R₀.toSSet := asIso (Subcomplex.toRange diagEdge.{u})
  let e₁ : (Δ[2] : SSet.{u}) ≅ R₁.toSSet := asIso (Subcomplex.toRange triSigma1.{u})
  let e₂ : (Δ[2] : SSet.{u}) ≅ R₂.toSSet := asIso (Subcomplex.toRange triSigma2.{u})
  let eT : (⊤ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).Subcomplex).toSSet ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    Subcomplex.topIso _
  refine IsPushout.of_iso hpo e₀.symm e₁.symm e₂.symm eT ?_ ?_ ?_ ?_
  · apply (Iso.cancel_iso_hom_left e₀ _ _).1
    apply (Iso.cancel_iso_hom_right _ _ e₁).1
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono R₁.ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι]
    change (Subcomplex.toRange diagEdge.{u} ≫ R₀.ι) =
      stdSimplex.δ (1 : Fin 3) ≫ (Subcomplex.toRange triSigma1.{u} ≫ R₁.ι)
    rw [Subcomplex.toRange_ι, Subcomplex.toRange_ι, δ1_triSigma1]
  · apply (Iso.cancel_iso_hom_left e₀ _ _).1
    apply (Iso.cancel_iso_hom_right _ _ e₂).1
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono R₂.ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι]
    change (Subcomplex.toRange diagEdge.{u} ≫ R₀.ι) =
      stdSimplex.δ (1 : Fin 3) ≫ (Subcomplex.toRange triSigma2.{u} ≫ R₂.ι)
    rw [Subcomplex.toRange_ι, Subcomplex.toRange_ι, δ1_triSigma2]
  · apply (Iso.cancel_iso_hom_left e₁ _ _).1
    simp only [Iso.symm_hom, Iso.hom_inv_id_assoc]
    change Subcomplex.toRange triSigma1.{u} ≫ Subcomplex.homOfLE _ ≫ (⊤ : Subcomplex _).ι = _
    rw [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  · apply (Iso.cancel_iso_hom_left e₂ _ _).1
    simp only [Iso.symm_hom, Iso.hom_inv_id_assoc]
    change Subcomplex.toRange triSigma2.{u} ≫ Subcomplex.homOfLE _ ≫ (⊤ : Subcomplex _).ι = _
    rw [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]

/-- Diagonal flat object over `Δ[1] ⊗ Δ[1]`. -/
abbrev diagFlatOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) diagEdge

/-- Upper-left flat 2-simplex over `Δ[1] ⊗ Δ[1]`. -/
abbrev triSigma1FlatOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) triSigma1

/-- Lower-right flat 2-simplex over `Δ[1] ⊗ Δ[1]`. -/
abbrev triSigma2FlatOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) triSigma2

/-- Exterior product `(Δ[1]♭, Δ[1]♭)` over `Δ[1] ⊗ Δ[1]`. -/
abbrev squareFlatOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
  (MarkedSSet.exteriorProduct intervalFlatOver.{u}).obj intervalFlatOver.{u}

/-- Inclusion `diagFlatOver ⟶ triSigma1FlatOver`. -/
def diagToTriSigma1 : diagFlatOver.{u} ⟶ triSigma1FlatOver.{u} :=
  Over.homMk (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3)))
    (MarkedSSet.hom_ext δ1_triSigma1)

/-- Inclusion `diagFlatOver ⟶ triSigma2FlatOver`. -/
def diagToTriSigma2 : diagFlatOver.{u} ⟶ triSigma2FlatOver.{u} :=
  Over.homMk (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3)))
    (MarkedSSet.hom_ext δ1_triSigma2)

/-- Inclusion `triSigma1FlatOver ⟶ squareFlatOver`. -/
def triSigma1ToSquare : triSigma1FlatOver.{u} ⟶ squareFlatOver.{u} :=
  Over.homMk
    (MarkedSSet.flat.map triSigma1 ≫ (MarkedSSet.flatTensorIso (Δ[1] : SSet.{u}) Δ[1]).hom)
    (MarkedSSet.hom_ext (by
      change (triSigma1 ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = triSigma1
      rw [Category.comp_id, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]))

/-- Inclusion `triSigma2FlatOver ⟶ squareFlatOver`. -/
def triSigma2ToSquare : triSigma2FlatOver.{u} ⟶ squareFlatOver.{u} :=
  Over.homMk
    (MarkedSSet.flat.map triSigma2 ≫ (MarkedSSet.flatTensorIso (Δ[1] : SSet.{u}) Δ[1]).hom)
    (MarkedSSet.hom_ext (by
      change (triSigma2 ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = triSigma2
      rw [Category.comp_id, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]))

/-- Pushout square in `MarkedSSetOver (Δ[1] ⊗ Δ[1])` decomposing `squareFlatOver` into
`triSigma1FlatOver` and `triSigma2FlatOver` along `diagFlatOver`. -/
theorem isPushout_triSigma_markedOver :
    IsPushout diagToTriSigma1.{u} diagToTriSigma2.{u}
      triSigma1ToSquare.{u} triSigma2ToSquare.{u} := by
  have hpoFlat : IsPushout (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3)))
      (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3)))
      (MarkedSSet.flat.map triSigma1.{u}) (MarkedSSet.flat.map triSigma2.{u}) :=
    isPushout_triSigma_sset.map MarkedSSet.flat
  have hpoMarked : IsPushout diagToTriSigma1.{u}.left diagToTriSigma2.{u}.left
      triSigma1ToSquare.{u}.left triSigma2ToSquare.{u}.left :=
    IsPushout.of_iso hpoFlat (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (MarkedSSet.flatTensorIso (Δ[1] : SSet.{u}) Δ[1])
      (by simp [diagToTriSigma1]) (by simp [diagToTriSigma2])
      (by simp [triSigma1ToSquare]) (by simp [triSigma2ToSquare])
  have hw : diagToTriSigma1.{u} ≫ triSigma1ToSquare.{u} =
      diagToTriSigma2.{u} ≫ triSigma2ToSquare.{u} := by
    apply Over.OverMorphism.ext
    exact hpoMarked.w
  exact MarkedSSet.isPushout_markedOver_of_forget hw hpoMarked

/-- `Λ[2, 1]` is the pushout of its two edges `δ 2` (`0 → 1`) and `δ 0` (`1 → 2`) glued along
their shared vertex `1` (`const 1`). -/
theorem isPushout_horn21_sset :
    IsPushout (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))
      (Subcomplex.lift (stdSimplex.δ (2 : Fin 3)) (by
        rw [SSet.horn_eq_iSup, SSet.stdSimplex.range_δ]
        exact le_iSup_of_le ⟨2, by decide⟩ le_rfl) : (Δ[1] : SSet.{u}) ⟶ (horn 2 1).toSSet)
      (Subcomplex.lift (stdSimplex.δ (0 : Fin 3)) (by
        rw [SSet.horn_eq_iSup, SSet.stdSimplex.range_δ]
        exact le_iSup_of_le ⟨0, by decide⟩ le_rfl) : (Δ[1] : SSet.{u}) ⟶ (horn 2 1).toSSet) := by
  let U₁ := Subcomplex.range (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])
  let U₂ := Subcomplex.range (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2])
  let v1 : (Δ[0] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)
  let U₀ := Subcomplex.range v1
  have hv1_eq : v1 = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  have hsup : U₁ ⊔ U₂ = horn.{u} 2 1 := by
    rw [SSet.horn_eq_iSup]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · dsimp only [U₁]; rw [SSet.stdSimplex.range_δ]; exact le_iSup_of_le ⟨2, by decide⟩ le_rfl
      · dsimp only [U₂]; rw [SSet.stdSimplex.range_δ]; exact le_iSup_of_le ⟨0, by decide⟩ le_rfl
    · refine iSup_le ?_
      rintro ⟨j, hj⟩
      fin_cases j
      · exact le_sup_of_le_right (by dsimp only [U₂]; rw [SSet.stdSimplex.range_δ]; exact le_rfl)
      · exact (hj rfl).elim
      · exact le_sup_of_le_left (by dsimp only [U₁]; rw [SSet.stdSimplex.range_δ]; exact le_rfl)
  have hinf : U₁ ⊓ U₂ = U₀ := by
    ext d x
    simp only [Subfunctor.min_obj, Set.mem_inter_iff, U₁, U₂, U₀]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[(unop d).len] : SSet.{u})), ?_⟩
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      have hai := congrArg (fun t ↦ ((stdSimplex.objEquiv t).toOrderHom i : ℕ)) ha
      have hbi := congrArg (fun t ↦ ((stdSimplex.objEquiv t).toOrderHom i : ℕ)) hb
      change ((SimplexCategory.δ (2 : Fin 3)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom i) : ℕ) = _ at hai
      change ((SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv b).toOrderHom i) : ℕ) = _ at hbi
      have hxi : ((stdSimplex.objEquiv x).toOrderHom i : ℕ) = 1 :=
        fin3_δ2_δ0_eq hai hbi
      rw [hxi]; rfl
    · rintro ⟨c, hc⟩
      refine ⟨⟨(stdSimplex.δ (0 : Fin 2)).app d c, ?_⟩, ⟨(stdSimplex.δ (1 : Fin 2)).app d c, ?_⟩⟩
      · exact hc
      · rw [← hc, hv1_eq]; rfl
  have hpo : IsPushout
      (Subcomplex.homOfLE (by rw [← hinf]; exact inf_le_left : U₀ ≤ U₁))
      (Subcomplex.homOfLE (by rw [← hinf]; exact inf_le_right : U₀ ≤ U₂))
      (Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_left : U₁ ≤ horn 2 1))
      (Subcomplex.homOfLE (by rw [← hsup]; exact le_sup_right : U₂ ≤ horn 2 1)) :=
    Subcomplex.BicartSq.isPushout ⟨hsup, hinf⟩
  have : Mono v1 := mono_comp _ _
  let e₀ : (Δ[0] : SSet.{u}) ≅ U₀.toSSet := asIso (Subcomplex.toRange v1)
  let e₁ : (Δ[1] : SSet.{u}) ≅ U₁.toSSet := asIso (Subcomplex.toRange (stdSimplex.δ (2 : Fin 3)))
  let e₂ : (Δ[1] : SSet.{u}) ≅ U₂.toSSet := asIso (Subcomplex.toRange (stdSimplex.δ (0 : Fin 3)))
  refine IsPushout.of_iso hpo e₀.symm e₁.symm e₂.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (Iso.cancel_iso_hom_left e₀ _ _).1
    apply (Iso.cancel_iso_hom_right _ _ e₁).1
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono U₁.ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι]
    change Subcomplex.toRange v1 ≫ U₀.ι =
      stdSimplex.δ (0 : Fin 2) ≫ (Subcomplex.toRange (stdSimplex.δ (2 : Fin 3)) ≫ U₁.ι)
    rw [Subcomplex.toRange_ι, Subcomplex.toRange_ι]
  · apply (Iso.cancel_iso_hom_left e₀ _ _).1
    apply (Iso.cancel_iso_hom_right _ _ e₂).1
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono U₂.ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι]
    change Subcomplex.toRange v1 ≫ U₀.ι =
      stdSimplex.δ (1 : Fin 2) ≫ (Subcomplex.toRange (stdSimplex.δ (0 : Fin 3)) ≫ U₂.ι)
    rw [Subcomplex.toRange_ι, Subcomplex.toRange_ι, hv1_eq]
  · apply (Iso.cancel_iso_hom_left e₁ _ _).1
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    apply (cancel_mono (horn.{u} 2 1).ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    exact Subcomplex.toRange_ι _
  · apply (Iso.cancel_iso_hom_left e₂ _ _).1
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    apply (cancel_mono (horn.{u} 2 1).ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    exact Subcomplex.toRange_ι _

end TrianglePushout

/-! ### Section 2: 5-object sub-simplicial-categories and triangle factorizations -/

section TriangleFactorization

set_option backward.isDefEq.respectTransparency false

/-- Generic sub-simplicial-category of `Q` on a type `Ind` with injective object map `ι` and
hom-subcomplexes `S a b` closed under identities and composition. -/
private def subEnrichedCat {Q : SmallSimplicialCategory.{u}} {Ind : Type u}
    (ι : Ind → Q) (S : (a b : Ind) → (ι a ⟶[SSet.{u}] ι b).Subcomplex)
    (hid : ∀ a, Subcomplex.range (eId SSet.{u} (ι a)) ≤ S a a)
    (hcomp : ∀ a b c,
      Subcomplex.range (((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) ≤ S a c) :
    SmallSimplicialCategory.{u} :=
  letI : EnrichedCategory SSet.{u} Ind :=
    { Hom := fun a b ↦ (S a b).toSSet
      id := fun a ↦ Subcomplex.lift (eId SSet.{u} (ι a)) (hid a)
      comp := fun a b c ↦ Subcomplex.lift
        (((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) (hcomp a b c)
      id_comp := fun a b ↦ by
        apply (cancel_mono (S a b).ι).1
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc _ ((S a a).ι ⊗ₘ (S a b).ι),
          MonoidalCategory.whiskerRight_comp_tensorHom, Subcomplex.lift_ι,
          MonoidalCategory.tensorHom_def', ← Category.assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc,
          Category.assoc, Category.assoc, e_id_comp, Category.comp_id, Category.id_comp]
      comp_id := fun a b ↦ by
        apply (cancel_mono (S a b).ι).1
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc _ ((S a b).ι ⊗ₘ (S b b).ι),
          MonoidalCategory.whiskerLeft_comp_tensorHom, Subcomplex.lift_ι,
          MonoidalCategory.tensorHom_def, ← Category.assoc,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc,
          Category.assoc, Category.assoc, e_comp_id, Category.comp_id, Category.id_comp]
      assoc := fun a b c d ↦ by
        apply (cancel_mono (S a d).ι).1
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc _ ((S a c).ι ⊗ₘ (S c d).ι),
          MonoidalCategory.whiskerRight_comp_tensorHom, Subcomplex.lift_ι]
        conv_rhs =>
          rw [Category.assoc, Subcomplex.lift_ι,
            ← Category.assoc _ ((S a b).ι ⊗ₘ (S b d).ι),
            MonoidalCategory.whiskerLeft_comp_tensorHom, Subcomplex.lift_ι]
        have h1 : (((S a b).ι ⊗ₘ (S b c).ι) ▷ (S c d).toSSet) ≫
            (((ι a ⟶[SSet.{u}] ι b) ⊗ (ι b ⟶[SSet.{u}] ι c)) ◁ (S c d).ι) =
            ((S a b).ι ⊗ₘ (S b c).ι) ⊗ₘ (S c d).ι :=
          (MonoidalCategory.tensorHom_def _ _).symm
        have h2 : (α_ (S a b).toSSet (S b c).toSSet (S c d).toSSet).inv ≫
            (((S a b).ι ⊗ₘ (S b c).ι) ⊗ₘ (S c d).ι) =
            ((S a b).ι ⊗ₘ ((S b c).ι ⊗ₘ (S c d).ι)) ≫
            (α_ (ι a ⟶[SSet.{u}] ι b) (ι b ⟶[SSet.{u}] ι c) (ι c ⟶[SSet.{u}] ι d)).inv :=
          (MonoidalCategory.associator_inv_naturality _ _ _).symm
        have h_assoc :
            (α_ (ι a ⟶[SSet.{u}] ι b) (ι b ⟶[SSet.{u}] ι c) (ι c ⟶[SSet.{u}] ι d)).inv ≫
              (eComp SSet.{u} (ι a) (ι b) (ι c) ▷ (ι c ⟶[SSet.{u}] ι d)) ≫
              eComp SSet.{u} (ι a) (ι c) (ι d) =
            ((ι a ⟶[SSet.{u}] ι b) ◁ eComp SSet.{u} (ι b) (ι c) (ι d)) ≫
              eComp SSet.{u} (ι a) (ι b) (ι d) := by
          rw [← e_assoc', Iso.inv_hom_id_assoc]
        calc (α_ _ _ _).inv ≫
              ((((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) ▷ (S c d).toSSet) ≫
              ((ι a ⟶[SSet.{u}] ι c) ◁ (S c d).ι) ≫ eComp SSet.{u} (ι a) (ι c) (ι d)
            = (α_ _ _ _).inv ≫
              (((S a b).ι ⊗ₘ (S b c).ι) ▷ (S c d).toSSet) ≫
              (((ι a ⟶[SSet.{u}] ι b) ⊗ (ι b ⟶[SSet.{u}] ι c)) ◁ (S c d).ι) ≫
              (eComp SSet.{u} (ι a) (ι b) (ι c) ▷ (ι c ⟶[SSet.{u}] ι d)) ≫
              eComp SSet.{u} (ι a) (ι c) (ι d) := by
              rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
              congr 2
          _ = ((α_ _ _ _).inv ≫ (((S a b).ι ⊗ₘ (S b c).ι) ⊗ₘ (S c d).ι)) ≫
              (eComp SSet.{u} (ι a) (ι b) (ι c) ▷ (ι c ⟶[SSet.{u}] ι d)) ≫
              eComp SSet.{u} (ι a) (ι c) (ι d) := by
              rw [Category.assoc]
              congr 1
          _ = ((S a b).ι ⊗ₘ ((S b c).ι ⊗ₘ (S c d).ι)) ≫
              ((α_ _ _ _).inv ≫ (eComp SSet.{u} (ι a) (ι b) (ι c) ▷ (ι c ⟶[SSet.{u}] ι d)) ≫
              eComp SSet.{u} (ι a) (ι c) (ι d)) := by
              rw [h2]; simp only [Category.assoc]
          _ = ((S a b).ι ⊗ₘ ((S b c).ι ⊗ₘ (S c d).ι)) ≫
              ((ι a ⟶[SSet.{u}] ι b) ◁ eComp SSet.{u} (ι b) (ι c) (ι d)) ≫
              eComp SSet.{u} (ι a) (ι b) (ι d) := by
              rw [h_assoc]
          _ = ((S a b).toSSet ◁ (((S b c).ι ⊗ₘ (S c d).ι) ≫ eComp SSet.{u} (ι b) (ι c) (ι d))) ≫
              ((S a b).ι ▷ (ι b ⟶[SSet.{u}] ι d)) ≫ eComp SSet.{u} (ι a) (ι b) (ι d) := by
              rw [MonoidalCategory.tensorHom_def, Category.assoc,
                ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whisker_exchange_assoc] }
  EnrichedCat.of SSet.{u} Ind

/-- Inclusion simplicial functor `subEnrichedCat ⟶ Q`. -/
private def subEnrichedCatIncl {Q : SmallSimplicialCategory.{u}} {Ind : Type u}
    (ι : Ind → Q) (S : (a b : Ind) → (ι a ⟶[SSet.{u}] ι b).Subcomplex)
    (hid : ∀ a, Subcomplex.range (eId SSet.{u} (ι a)) ≤ S a a)
    (hcomp : ∀ a b c,
      Subcomplex.range (((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) ≤ S a c) :
    subEnrichedCat ι S hid hcomp ⟶ Q where
  obj := ι
  map a b := (S a b).ι
  map_id a := Subcomplex.lift_ι _ (hid a)
  map_comp a b c := Subcomplex.lift_ι _ (hcomp a b c)

private theorem enrichedFunctor_map_congr_local {C D : SmallSimplicialCategory.{u}}
    {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h; simp

/-- When `ι` is injective, `subEnrichedCatIncl` is left-cancellable (a monomorphism in
`SmallSimplicialCategory`). -/
private theorem subEnrichedCatIncl_cancel {Q C : SmallSimplicialCategory.{u}} {Ind : Type u}
    (ι : Ind → Q) (hι : Function.Injective ι)
    (S : (a b : Ind) → (ι a ⟶[SSet.{u}] ι b).Subcomplex)
    (hid : ∀ a, Subcomplex.range (eId SSet.{u} (ι a)) ≤ S a a)
    (hcomp : ∀ a b c,
      Subcomplex.range (((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) ≤ S a c)
    {G₁ G₂ : C ⟶ subEnrichedCat ι S hid hcomp}
    (h : G₁ ≫ subEnrichedCatIncl ι S hid hcomp = G₂ ≫ subEnrichedCatIncl ι S hid hcomp) :
    G₁ = G₂ := by
  have hobj : ∀ c : C, G₁.obj c = G₂.obj c := fun c ↦
    hι (congrArg (fun F : C ⟶ Q ↦ F.obj c) h)
  refine EnrichedFunctor.ext SSet.{u} hobj (fun x y ↦ ?_)
  have hxy := enrichedFunctor_map_congr_local h x y
  change (G₁.map x y ≫ (S (G₁.obj x) (G₁.obj y)).ι) ≫ eqToHom _ =
    G₂.map x y ≫ (S (G₂.obj x) (G₂.obj y)).ι at hxy
  have hcast : ∀ {a₁ a₂ b₁ b₂ : Ind} (ha : a₁ = a₂) (hb : b₁ = b₂),
      eqToHom (by rw [ha, hb] : (S a₁ b₁).toSSet = (S a₂ b₂).toSSet) ≫ (S a₂ b₂).ι =
      (S a₁ b₁).ι ≫ eqToHom (by rw [ha, hb]) := by
    intro a₁ a₂ b₁ b₂ ha hb; subst ha; subst hb; simp
  apply (cancel_mono (S (G₂.obj x) (G₂.obj y)).ι).1
  rw [Category.assoc, hcast (hobj x) (hobj y), ← Category.assoc]
  exact hxy

private theorem lift_id_eqToHom {Q : SmallSimplicialCategory.{u}} {q₁ q₂ : Q} (h : q₁ = q₂)
    {A : SSet.{u}} (f : A ⟶ (q₂ ⟶[SSet.{u}] q₂)) (i : 𝟙_ SSet.{u} ⟶ A)
    (hi : i ≫ f = eId SSet.{u} q₂) :
    i ≫ f ≫ eqToHom (by rw [h] : (q₂ ⟶[SSet.{u}] q₂) = (q₁ ⟶[SSet.{u}] q₁)) =
      eId SSet.{u} q₁ := by
  subst h; simpa using hi

private theorem lift_comp_eqToHom {Q : SmallSimplicialCategory.{u}} {q₁ q₂ q₃ p₁ p₂ p₃ : Q}
    (h1 : p₁ = q₁) (h2 : p₂ = q₂) (h3 : p₃ = q₃)
    {A B C : SSet.{u}} (f : A ⟶ (q₁ ⟶[SSet.{u}] q₂)) (g : B ⟶ (q₂ ⟶[SSet.{u}] q₃))
    (k : C ⟶ (q₁ ⟶[SSet.{u}] q₃)) (c : A ⊗ B ⟶ C)
    (hc : c ≫ k = (f ⊗ₘ g) ≫ eComp SSet.{u} q₁ q₂ q₃) :
    c ≫ k ≫ eqToHom (by rw [h1, h3] : (q₁ ⟶[SSet.{u}] q₃) = (p₁ ⟶[SSet.{u}] p₃)) =
      ((f ≫ eqToHom (by rw [h1, h2])) ⊗ₘ (g ≫ eqToHom (by rw [h2, h3]))) ≫
        eComp SSet.{u} p₁ p₂ p₃ := by
  subst h1; subst h2; subst h3; simpa using hc

/-- Lift a simplicial functor `F : C ⟶ Q` into `subEnrichedCat ι S hid hcomp` once its object map
factors through `ι` and every hom-map lands in `S`. -/
private def subEnrichedCatLift {Q C : SmallSimplicialCategory.{u}} {Ind : Type u}
    (ι : Ind → Q)
    (S : (a b : Ind) → (ι a ⟶[SSet.{u}] ι b).Subcomplex)
    (hid : ∀ a, Subcomplex.range (eId SSet.{u} (ι a)) ≤ S a a)
    (hcomp : ∀ a b c,
      Subcomplex.range (((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) ≤ S a c)
    (F : C ⟶ Q) (fObj : C → Ind) (hfObj : ∀ c, ι (fObj c) = F.obj c)
    (hfMap : ∀ x y : C,
      Subcomplex.range (F.map x y ≫ eqToHom (by rw [hfObj x, hfObj y])) ≤ S (fObj x) (fObj y)) :
    C ⟶ subEnrichedCat ι S hid hcomp where
  obj := fObj
  map x y := Subcomplex.lift (F.map x y ≫ eqToHom (by rw [hfObj x, hfObj y])) (hfMap x y)
  map_id x := by
    apply (cancel_mono (S (fObj x) (fObj x)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    conv_rhs => change Subcomplex.lift (eId SSet.{u} (ι (fObj x))) (hid (fObj x)) ≫ _
    rw [Subcomplex.lift_ι]
    exact lift_id_eqToHom (hfObj x) (F.map x x) (eId SSet.{u} x) (F.map_id x)
  map_comp x y z := by
    apply (cancel_mono (S (fObj x) (fObj z)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    conv_rhs =>
      rw [Category.assoc]
      change _ ≫ Subcomplex.lift (((S (fObj x) (fObj y)).ι ⊗ₘ (S (fObj y) (fObj z)).ι) ≫
        eComp SSet.{u} (ι (fObj x)) (ι (fObj y)) (ι (fObj z))) (hcomp _ _ _) ≫ _
      rw [Subcomplex.lift_ι, ← Category.assoc _ ((S _ _).ι ⊗ₘ (S _ _).ι),
        MonoidalCategory.tensorHom_comp_tensorHom, Subcomplex.lift_ι, Subcomplex.lift_ι]
    exact lift_comp_eqToHom (hfObj x) (hfObj y) (hfObj z)
      (F.map x y) (F.map y z) (F.map x z) (eComp SSet.{u} x y z) (F.map_comp x y z)

private theorem subEnrichedCatLift_comp {Q C : SmallSimplicialCategory.{u}} {Ind : Type u}
    (ι : Ind → Q)
    (S : (a b : Ind) → (ι a ⟶[SSet.{u}] ι b).Subcomplex)
    (hid : ∀ a, Subcomplex.range (eId SSet.{u} (ι a)) ≤ S a a)
    (hcomp : ∀ a b c,
      Subcomplex.range (((S a b).ι ⊗ₘ (S b c).ι) ≫ eComp SSet.{u} (ι a) (ι b) (ι c)) ≤ S a c)
    (F : C ⟶ Q) (fObj : C → Ind) (hfObj : ∀ c, ι (fObj c) = F.obj c)
    (hfMap : ∀ x y : C,
      Subcomplex.range (F.map x y ≫ eqToHom (by rw [hfObj x, hfObj y])) ≤ S (fObj x) (fObj y)) :
    subEnrichedCatLift ι S hid hcomp F fObj hfObj hfMap ≫ subEnrichedCatIncl ι S hid hcomp = F := by
  refine EnrichedFunctor.ext SSet.{u} hfObj (fun x y ↦ ?_)
  change (Subcomplex.lift _ (hfMap x y) ≫ (S (fObj x) (fObj y)).ι) ≫
    eqToHom (by rw [hfObj x, hfObj y]) = F.map x y
  rw [Subcomplex.lift_ι, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The product simplicial category `C[Δ[2]] × C[Δ[2]]`. -/
private abbrev Q22 : SmallSimplicialCategory.{u} :=
  SimplicialCategoryProduct.obj
    (cosimplicialThickening.{u}.obj ⦋2⦌) (cosimplicialThickening.{u}.obj ⦋2⦌)

/-- Five-element index type `{p00, p01, p10, p11, ⊤}` in universe `u`. -/
private abbrev FiveInd : Type u := ULift.{u} (Option (Bool × Bool))

private def fiveToQ22 (a : FiveInd.{u}) : Q22.{u} :=
  match a.down with
  | some (false, false) => (triangleOrdinalVertex 0, triangleOrdinalVertex 0)
  | some (false, true) => (triangleOrdinalVertex 0, triangleOrdinalVertex 1)
  | some (true, false) => (triangleOrdinalVertex 1, triangleOrdinalVertex 0)
  | some (true, true) => (triangleOrdinalVertex 1, triangleOrdinalVertex 1)
  | none => (triangleOrdinalVertex 2, triangleOrdinalVertex 2)

private theorem fiveToQ22_injective : Function.Injective fiveToQ22.{u} := by
  rintro ⟨a⟩ ⟨b⟩ h
  have h1 : (fiveToQ22 ⟨a⟩).1.as.down = (fiveToQ22 ⟨b⟩).1.as.down :=
    congrArg (fun p : Q22.{u} ↦ p.1.as.down) h
  have h2 : (fiveToQ22 ⟨a⟩).2.as.down = (fiveToQ22 ⟨b⟩).2.as.down :=
    congrArg (fun p : Q22.{u} ↦ p.2.as.down) h
  rcases a with _ | ⟨⟨⟩, ⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩, ⟨⟩⟩ <;>
    (try rfl) <;> (try exact absurd h1 (by decide)) <;> exact absurd h2 (by decide)

private def subHom00None1 :
    ((triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) ⊗
      (triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2)).Subcomplex where
  obj d := Set.ofPred fun ab : (nerve (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2)).obj d ×
      (nerve (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2)).obj d ↦
    ∀ i, (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ab.1.obj i).I →
      (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ab.2.obj i).I
  map f _ab hab i h1 := hab (f.unop.toOrderHom i) h1

private def subHom10None1 :
    ((triangleOrdinalVertex.{u} 1 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) ⊗
      (triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2)).Subcomplex where
  obj d := Set.ofPred fun ab : (nerve (triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2)).obj d ×
      (nerve (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2)).obj d ↦
    ∀ i, (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ab.2.obj i).I
  map f _ab hab i := hab (f.unop.toOrderHom i)

private def subHom00None2 :
    ((triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) ⊗
      (triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2)).Subcomplex where
  obj d := Set.ofPred fun ab : (nerve (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2)).obj d ×
      (nerve (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2)).obj d ↦
    ∀ i, (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ab.2.obj i).I →
      (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ab.1.obj i).I
  map f _ab hab i h1 := hab (f.unop.toOrderHom i) h1

private def subHom01None2 :
    ((triangleOrdinalVertex.{u} 0 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2) ⊗
      (triangleOrdinalVertex.{u} 1 ⟶[SSet.{u}] triangleOrdinalVertex.{u} 2)).Subcomplex where
  obj d := Set.ofPred fun ab : (nerve (triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2)).obj d ×
      (nerve (triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 2)).obj d ↦
    ∀ i, (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ab.1.obj i).I
  map f _ab hab i := hab (f.unop.toOrderHom i)

/-- Hom-subcomplexes for the upper-left triangle sub-simplicial-category `D₁ ⊆ Q22`. -/
private def subHom1 (a b : FiveInd.{u}) : (fiveToQ22 a ⟶[SSet.{u}] fiveToQ22 b).Subcomplex :=
  match a, b with
  | ⟨some (false, false)⟩, ⟨none⟩ => subHom00None1
  | ⟨some (true, false)⟩, ⟨none⟩ => subHom10None1
  | _, _ => ⊤

/-- Hom-subcomplexes for the lower-right triangle sub-simplicial-category `D₂ ⊆ Q22`. -/
private def subHom2 (a b : FiveInd.{u}) : (fiveToQ22 a ⟶[SSet.{u}] fiveToQ22 b).Subcomplex :=
  match a, b with
  | ⟨some (false, false)⟩, ⟨none⟩ => subHom00None2
  | ⟨some (false, true)⟩, ⟨none⟩ => subHom01None2
  | _, _ => ⊤

private theorem subHom1_id (a : FiveInd.{u}) :
    Subcomplex.range (eId SSet.{u} (fiveToQ22 a)) ≤ subHom1 a a := by
  rcases a with ⟨a⟩
  rcases a with _ | ⟨⟨⟩, ⟨⟩⟩ <;> (dsimp only [subHom1]; exact le_top)

private theorem subHom2_id (a : FiveInd.{u}) :
    Subcomplex.range (eId SSet.{u} (fiveToQ22 a)) ≤ subHom2 a a := by
  rcases a with ⟨a⟩
  rcases a with _ | ⟨⟨⟩, ⟨⟩⟩ <;> (dsimp only [subHom2]; exact le_top)

private theorem path_fin3_mem_one_of_0_0 {p : triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 0} :
    (⟨1⟩ : ULift.{u} (Fin 3)) ∉ p.I := by
  intro h1
  have hle := p.le_right _ h1
  exact absurd hle (by decide)

private theorem path_fin3_mem_one_of_2_2 {p : triangleOrdinalVertex.{u} 2 ⟶ triangleOrdinalVertex.{u} 2} :
    (⟨1⟩ : ULift.{u} (Fin 3)) ∉ p.I := by
  intro h1
  have hle := p.left_le _ h1
  exact absurd hle (by decide)

private theorem path_fin3_empty_1_0 (p : triangleOrdinalVertex.{u} 1 ⟶ triangleOrdinalVertex.{u} 0) :
    False :=
  absurd (p.left_le _ p.right) (by decide)

private theorem subHom1_comp (a b c : FiveInd.{u}) :
    Subcomplex.range (((subHom1 a b).ι ⊗ₘ (subHom1 b c).ι) ≫
      eComp SSet.{u} (fiveToQ22 a) (fiveToQ22 b) (fiveToQ22 c)) ≤ subHom1 a c := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  rcases a with _ | ⟨⟨⟩, ⟨⟩⟩ <;> rcases c with _ | ⟨⟨⟩, ⟨⟩⟩ <;>
    try (dsimp only [subHom1]; exact le_top)
  · -- a = some (false, false), c = none
    rcases b with _ | ⟨⟨⟩, ⟨⟩⟩
    · intro d _ ⟨⟨⟨⟨p1, p2⟩, hp⟩, ⟨⟨q1, q2⟩, _⟩⟩, hx⟩ i h1
      rw [← hx] at h1 ⊢
      exact Or.inl (hp i (h1.resolve_right path_fin3_mem_one_of_2_2))
    · intro d _ ⟨⟨⟨⟨p1, p2⟩, _⟩, ⟨⟨q1, q2⟩, hq⟩⟩, hx⟩ i h1
      rw [← hx] at h1 ⊢
      exact Or.inr (hq i (h1.resolve_left path_fin3_mem_one_of_0_0))
    · intro d _ ⟨⟨⟨⟨_, p2⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, hx⟩ i _
      rw [← hx]; exact Or.inl (p2.obj i).right
    · intro d _ ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, hq⟩⟩, hx⟩ i _
      rw [← hx]; exact Or.inr (hq i)
    · intro d _ ⟨⟨⟨⟨_, p2⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩, hx⟩ i _
      rw [← hx]; exact Or.inl (p2.obj i).right
  · -- a = some (true, false), c = none
    rcases b with _ | ⟨⟨⟩, ⟨⟩⟩
    · intro d _ ⟨⟨⟨⟨_, _⟩, hp⟩, ⟨⟨_, _⟩, _⟩⟩, hx⟩ i
      rw [← hx]; exact Or.inl (hp i)
    · intro d _ ⟨⟨⟨⟨p1, _⟩, _⟩, _⟩, _⟩ i
      exact (path_fin3_empty_1_0 (p1.obj i)).elim
    · intro d _ ⟨⟨⟨⟨p1, _⟩, _⟩, _⟩, _⟩ i
      exact (path_fin3_empty_1_0 (p1.obj i)).elim
    · intro d _ ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, hq⟩⟩, hx⟩ i
      rw [← hx]; exact Or.inr (hq i)
    · intro d _ ⟨⟨⟨⟨_, p2⟩, _⟩, _⟩, hx⟩ i
      rw [← hx]; exact Or.inl (p2.obj i).right

private theorem subHom2_comp (a b c : FiveInd.{u}) :
    Subcomplex.range (((subHom2 a b).ι ⊗ₘ (subHom2 b c).ι) ≫
      eComp SSet.{u} (fiveToQ22 a) (fiveToQ22 b) (fiveToQ22 c)) ≤ subHom2 a c := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
  rcases a with _ | ⟨⟨⟩, ⟨⟩⟩ <;> rcases c with _ | ⟨⟨⟩, ⟨⟩⟩ <;>
    try (dsimp only [subHom2]; exact le_top)
  · -- a = some (false, false), c = none
    rcases b with _ | ⟨⟨⟩, ⟨⟩⟩
    · intro d _ ⟨⟨⟨⟨p1, p2⟩, hp⟩, ⟨⟨q1, q2⟩, _⟩⟩, hx⟩ i h1
      rw [← hx] at h1 ⊢
      exact Or.inl (hp i (h1.resolve_right path_fin3_mem_one_of_2_2))
    · intro d _ ⟨⟨⟨⟨p1, p2⟩, _⟩, ⟨⟨q1, q2⟩, hq⟩⟩, hx⟩ i h1
      rw [← hx] at h1 ⊢
      exact Or.inr (hq i (h1.resolve_left path_fin3_mem_one_of_0_0))
    · intro d _ ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, hq⟩⟩, hx⟩ i _
      rw [← hx]; exact Or.inr (hq i)
    · intro d _ ⟨⟨⟨⟨p1, _⟩, _⟩, _⟩, hx⟩ i _
      rw [← hx]; exact Or.inl (p1.obj i).right
    · intro d _ ⟨⟨⟨⟨p1, _⟩, _⟩, _⟩, hx⟩ i _
      rw [← hx]; exact Or.inl (p1.obj i).right
  · -- a = some (false, true), c = none
    rcases b with _ | ⟨⟨⟩, ⟨⟩⟩
    · intro d _ ⟨⟨⟨⟨_, _⟩, hp⟩, ⟨⟨_, _⟩, _⟩⟩, hx⟩ i
      rw [← hx]; exact Or.inl (hp i)
    · intro d _ ⟨⟨⟨⟨_, p2⟩, _⟩, _⟩, _⟩ i
      exact (path_fin3_empty_1_0 (p2.obj i)).elim
    · intro d _ ⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, hq⟩⟩, hx⟩ i
      rw [← hx]; exact Or.inr (hq i)
    · intro d _ ⟨⟨⟨⟨_, p2⟩, _⟩, _⟩, _⟩ i
      exact (path_fin3_empty_1_0 (p2.obj i)).elim
    · intro d _ ⟨⟨⟨⟨p1, _⟩, _⟩, _⟩, hx⟩ i
      rw [← hx]; exact Or.inl (p1.obj i).right

private abbrev subCat1 : SmallSimplicialCategory.{u} :=
  subEnrichedCat fiveToQ22 subHom1 subHom1_id subHom1_comp

private abbrev subCat2 : SmallSimplicialCategory.{u} :=
  subEnrichedCat fiveToQ22 subHom2 subHom2_id subHom2_comp

/-- Relating `subHom1 (some (false, false)) none` to `Subcomplex.range triSigma1` under
`path02NerveIso ⊗ᵢ path02NerveIso`. -/
private theorem subHom1_p00_none_le_range :
    ∀ {d : SimplexCategoryᵒᵖ}
      (ab : (subHom1.{u} ⟨some (false, false)⟩ ⟨none⟩).toSSet.obj d),
      ((subHom1.{u} ⟨some (false, false)⟩ ⟨none⟩).ι ≫
        (path02NerveIso.{u}.inv ⊗ₘ path02NerveIso.{u}.inv)).app d ab ∈
        (Subcomplex.range triSigma1.{u}).obj d := by
  intro d ⟨⟨a, b⟩, hab⟩
  classical
  rw [mem_range_triSigma1_iff]
  intro i
  have h1 : (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d a)).toOrderHom i =
      if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (a.obj i).I then 1 else 0 := by
    change (stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i = _
    rw [Equiv.apply_symm_apply]; rfl
  have h2 : (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d b)).toOrderHom i =
      if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (b.obj i).I then 1 else 0 := by
    change (stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i = _
    rw [Equiv.apply_symm_apply]; rfl
  change (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d a)).toOrderHom i ≤
    (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d b)).toOrderHom i
  rw [h1, h2]
  by_cases ha : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (a.obj i).I
  · simp [ha, hab i ha]
  · simp [ha]

private theorem subHom2_p00_none_le_range :
    ∀ {d : SimplexCategoryᵒᵖ}
      (ab : (subHom2.{u} ⟨some (false, false)⟩ ⟨none⟩).toSSet.obj d),
      ((subHom2.{u} ⟨some (false, false)⟩ ⟨none⟩).ι ≫
        (path02NerveIso.{u}.inv ⊗ₘ path02NerveIso.{u}.inv)).app d ab ∈
        (Subcomplex.range triSigma2.{u}).obj d := by
  intro d ⟨⟨a, b⟩, hab⟩
  classical
  rw [mem_range_triSigma2_iff]
  intro i
  have h1 : (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d a)).toOrderHom i =
      if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (a.obj i).I then 1 else 0 := by
    change (stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i = _
    rw [Equiv.apply_symm_apply]; rfl
  have h2 : (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d b)).toOrderHom i =
      if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (b.obj i).I then 1 else 0 := by
    change (stdSimplex.objEquiv (stdSimplex.objEquiv.symm _)).toOrderHom i = _
    rw [Equiv.apply_symm_apply]; rfl
  change (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d b)).toOrderHom i ≤
    (stdSimplex.objEquiv (path02NerveIso.{u}.inv.app d a)).toOrderHom i
  rw [h1, h2]
  by_cases hb : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (b.obj i).I
  · simp [hb, hab i hb]
  · simp [hb]

/-- Helper: under `simplicialJoinStdIso 2 0` and `coherentRealizationStdSimplexIso`, the joined
map `C[Δ[2] ⋆ Δ[0]] ⟶ C[Δ[1] ⋆ Δ[0]] ⟶ C[Δ[2]]` induced by `stdSimplex.map d` (`d : ⦋2⦌ ⟶ ⦋1⦌`)
is `cosimplicialThickening.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌))`. -/
private theorem join_cone_eq_thickening_map (d : ⦋2⦌ ⟶ ⦋1⦌) :
    (coherentRealizationStdSimplexIso.{u}.app ⦋3⦌).inv ≫
      coherentRealization.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 2 0).inv ≫
      coherentRealization.map (simplicialJoinBifunctor.map (stdSimplex.map d ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})))
        (coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ idI) ≫
      (hornConeOrdinalIso.{u} 0).hom =
      cosimplicialThickening.{u}.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌)) := by
  have hnat := simplicialJoinStdIso_naturality.{u} d (𝟙 ⦋0⦌)
  have hId0 : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.map_id _
  rw [hId0] at hnat
  have h1 : pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})))
        (coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ idI) ≫
      (hornConeOrdinalIso.{u} 0).hom =
      coherentRealization.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom ≫
        (coherentRealizationStdSimplexIso.{u}.app ⦋2⦌).hom := by
    simp only [hornConeOrdinalIso, straighteningHornConeCodomainIso, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc]
    rw [← Category.assoc (pushout.inl _ _) (coherentRelativeConeIdentityIso (𝟙 _)).hom,
      coherentRelativeConeIdentityIso_joinLeg, ← coherentRealization.map_comp_assoc,
      ← Category.assoc (simplicialRelativeJoinLeg _), simplicialRelativeRightConeLeg_idIso_hom,
      Category.id_comp]
  rw [h1, ← Category.assoc (coherentRealization.map (simplicialJoinBifunctor.map _)),
    ← coherentRealization.map_comp]
  have hnat' : HigherToposTheory.simplicialJoinBifunctor.map (stdSimplex.map d ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 2 0).hom ≫
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌)) := hnat
  have hinv2 : coherentRealization.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 2 0).inv ≫
      coherentRealization.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 2 0).hom =
      𝟙 _ := by
    rw [← coherentRealization.map_comp, Iso.inv_hom_id, coherentRealization.map_id]
  rw [hnat', coherentRealization.map_comp, Category.assoc,
    ← Category.assoc (coherentRealization.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 2 0).inv),
    hinv2, Category.id_comp]
  have hcoh' :
      coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌))) ≫
        (coherentRealizationStdSimplexIso.{u}.app ⦋2⦌).hom =
      (coherentRealizationStdSimplexIso.{u}.app ⦋3⦌).hom ≫
        cosimplicialThickening.map (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌)) :=
    coherentRealizationStdSimplexIso.{u}.hom.naturality
      (AugmentedSimplexCategory.tensorHomOf d (𝟙 ⦋0⦌))
  rw [hcoh', Iso.inv_hom_id_assoc]

/-- First coordinate of the underlying simplicial map of `coherentMarkedStraighteningProductComparison`. -/
private theorem productComparison_component_fst
    {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.{u}.obj S ⟶ B) (φ' : coherentRealization.{u}.obj S' ⟶ B')
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') (x : SimplicialCategoryProduct.obj B B') :
    (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x).hom ≫
      fst (((coherentMarkedStraighteningFunctor φ).obj M).diagram.presheaf.value x.1)
          (((coherentMarkedStraighteningFunctor φ').obj M').diagram.presheaf.value x.2) =
      SimplicialPresheafDiagram.component (straighteningProdFirstCoord φ φ' M M').hom x := by
  have h := congrArg MarkedSSet.Hom.hom
    (MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst
      (straighteningProdFirstCoord φ φ' M M') (straighteningProdSecondCoord φ φ' M M') x)
  have heq : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₁ B B') ((coherentMarkedStraighteningFunctor φ).obj M) x)).hom = 𝟙 _ :=
    (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
  dsimp only [MarkedSimplicialPresheafDiagram.value] at h
  simpa [coherentMarkedStraighteningProductComparison, MarkedSSet.comp_hom, heq,
    MarkedSimplicialPresheafDiagram.component_hom] using h

/-- Second coordinate of the underlying simplicial map of `coherentMarkedStraighteningProductComparison`. -/
private theorem productComparison_component_snd
    {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.{u}.obj S ⟶ B) (φ' : coherentRealization.{u}.obj S' ⟶ B')
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') (x : SimplicialCategoryProduct.obj B B') :
    (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x).hom ≫
      snd (((coherentMarkedStraighteningFunctor φ).obj M).diagram.presheaf.value x.1)
          (((coherentMarkedStraighteningFunctor φ').obj M').diagram.presheaf.value x.2) =
      SimplicialPresheafDiagram.component (straighteningProdSecondCoord φ φ' M M').hom x := by
  have h := congrArg MarkedSSet.Hom.hom
    (MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd
      (straighteningProdFirstCoord φ φ' M M') (straighteningProdSecondCoord φ φ' M M') x)
  have heq : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₂ B B') ((coherentMarkedStraighteningFunctor φ').obj M') x)).hom = 𝟙 _ :=
    (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
  dsimp only [MarkedSimplicialPresheafDiagram.value] at h
  simpa [coherentMarkedStraighteningProductComparison, MarkedSSet.comp_hom, heq,
    MarkedSimplicialPresheafDiagram.component_hom] using h

set_option maxHeartbeats 400000 in
/-- The two coordinate maps from `C_{σ}` (`σ = triSigma1` or `triSigma2`) factor through
`Subcomplex.range σ`. -/
private theorem coneMap_triSigma_factors_range
    (isFirst : Bool)
    (σ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (hσ : σ = if isFirst then triSigma1 else triSigma2)
    (inc : MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ ⟶ squareFlatOver.{u})
    (hinc_hom : inc.left.hom = σ) :
    let σOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
      MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ
    let e00 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
        (((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ ⊗
          ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀).obj :=
      intervalStraighteningV₀ObjIso.{u} ⊗ᵢ intervalStraighteningV₀ObjIso.{u}
    let m : (((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj σOver).value p00).obj ⟶
        (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inc ≫
          coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00).hom ≫
      e00.inv
    Subcomplex.range m ≤ Subcomplex.range σ := by
  intro σOver e00 m
  -- Build the two coordinate simplicial functors `F₁, F₂ : coherentRelativeCone σ extLabel ⟶ C[Δ[2]]`.
  let extL := exteriorProductLabel idI.{u} idI.{u}
  let d₁ : ⦋2⦌ ⟶ ⦋1⦌ := if isFirst then SimplexCategory.σ (0 : Fin 2) else SimplexCategory.σ (1 : Fin 2)
  let d₂ : ⦋2⦌ ⟶ ⦋1⦌ := if isFirst then SimplexCategory.σ (1 : Fin 2) else SimplexCategory.σ (0 : Fin 2)
  have hσ_fst : σ ≫ fst (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.map d₁ := by
    subst hσ; cases isFirst <;> (dsimp only [d₁, triSigma1, triSigma2]; exact lift_fst _ _)
  have hσ_snd : σ ≫ snd (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.map d₂ := by
    subst hσ; cases isFirst <;> (dsimp only [d₂, triSigma1, triSigma2]; exact lift_snd _ _)
  have hP_hom : squareFlatOver.{u}.hom.hom = 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
    change 𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) = 𝟙 _
    rw [tensorHom_id, MonoidalCategory.id_whiskerRight]
  have hw1 : coherentRealization.map σ ≫ extL ≫ SimplicialCategoryProduct.π₁ intervalCat intervalCat =
      coherentRealization.map (stdSimplex.map d₁) ≫ coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ idI := by
    dsimp only [extL, exteriorProductLabel]
    rw [SimplicialCategoryProduct.pair_π₁, ← Category.assoc, ← coherentRealization.map_comp,
      hσ_fst, coherentRealization.map_id, Category.id_comp, Category.comp_id]
  have hw2 : coherentRealization.map σ ≫ extL ≫ SimplicialCategoryProduct.π₂ intervalCat intervalCat =
      coherentRealization.map (stdSimplex.map d₂) ≫ coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ idI := by
    dsimp only [extL, exteriorProductLabel]
    rw [SimplicialCategoryProduct.pair_π₂, ← Category.assoc, ← coherentRealization.map_comp,
      hσ_snd, coherentRealization.map_id, Category.id_comp, Category.comp_id]
  let F₁ : coherentRelativeCone σ extL ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ :=
    generalConeMor σ (𝟙 (Δ[1] : SSet.{u})) extL idI (stdSimplex.map d₁)
      (SimplicialCategoryProduct.π₁ intervalCat intervalCat) hw1 ≫ (hornConeOrdinalIso.{u} 0).hom
  let F₂ : coherentRelativeCone σ extL ⟶ cosimplicialThickening.{u}.obj ⦋2⦌ :=
    generalConeMor σ (𝟙 (Δ[1] : SSet.{u})) extL idI (stdSimplex.map d₂)
      (SimplicialCategoryProduct.π₂ intervalCat intervalCat) hw2 ≫ (hornConeOrdinalIso.{u} 0).hom
  let F : coherentRelativeCone σ extL ⟶ Q22.{u} := SimplicialCategoryProduct.pair F₁ F₂
  -- Show that `m ≫ (path02NerveIso ⊗ₘ path02NerveIso)` equals `homMap F` at `(p00, ⊤)`!
  have hF_p00 : F.obj ((coherentRelativeConeBase σ extL).obj p00) =
      (triangleOrdinalVertex 0, triangleOrdinalVertex 0) := by
    have hb1 : F₁.obj ((coherentRelativeConeBase σ extL).obj p00) = triangleOrdinalVertex 0 := by
      change (hornConeOrdinalIso.{u} 0).hom.obj
        ((coherentRelativeConeBase σ extL ≫ generalConeMor _ _ _ _ _ _ hw1).obj p00) = _
      rw [generalConeMor_base]
      exact hornConeOrdinalIso0_hom_0
    have hb2 : F₂.obj ((coherentRelativeConeBase σ extL).obj p00) = triangleOrdinalVertex 0 := by
      change (hornConeOrdinalIso.{u} 0).hom.obj
        ((coherentRelativeConeBase σ extL ≫ generalConeMor _ _ _ _ _ _ hw2).obj p00) = _
      rw [generalConeMor_base]
      exact hornConeOrdinalIso0_hom_0
    exact Prod.ext hb1 hb2
  have hF_apex : F.obj (coherentRelativeConeApex σ extL) =
      (triangleOrdinalVertex 2, triangleOrdinalVertex 2) := by
    have ha1 : F₁.obj (coherentRelativeConeApex σ extL) = triangleOrdinalVertex 2 := by
      change (hornConeOrdinalIso.{u} 0).hom.obj
        ((generalConeMor _ _ _ _ _ _ hw1).obj (coherentRelativeConeApex σ extL)) = _
      rw [generalConeMor_apex]
      exact hornConeOrdinalIso0_hom_2
    have ha2 : F₂.obj (coherentRelativeConeApex σ extL) = triangleOrdinalVertex 2 := by
      change (hornConeOrdinalIso.{u} 0).hom.obj
        ((generalConeMor _ _ _ _ _ _ hw2).obj (coherentRelativeConeApex σ extL)) = _
      rw [generalConeMor_apex]
      exact hornConeOrdinalIso0_hom_2
    exact Prod.ext ha1 ha2
  have hm_eq : m = homMap F hF_p00 hF_apex ≫ (path02NerveIso.{u}.inv ⊗ₘ path02NerveIso.{u}.inv) := by
    apply CartesianMonoidalCategory.hom_ext
    · -- First coordinate
      have h1 : m ≫ fst _ _ =
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor extL).map inc) p00).hom ≫
          SimplicialPresheafDiagram.component
            (straighteningProdFirstCoord idI idI intervalFlatOver intervalFlatOver).hom p00 ≫
          intervalStraighteningV₀ObjIso.{u}.inv := by
        dsimp only [m, e00, extL, σOver]
        rw [MarkedSimplicialPresheafDiagram.component_comp, MarkedSSet.comp_hom,
          Category.assoc, Category.assoc, tensorIso_inv, tensorHom_fst]
        exact congrArg
          ((MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inc) p00).hom ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ intervalStraighteningV₀ObjIso.{u}.inv)
              (productComparison_component_fst idI idI intervalFlatOver intervalFlatOver p00)))
      have hfirst := straighteningProdFirstCoord_component_eq_homMap idI idI intervalFlatOver intervalFlatOver p00
      rw [h1, hfirst]
      let hw_inc : inc.left.hom ≫ squareFlatOver.{u}.hom.hom = σ :=
        congrArg MarkedSSet.Hom.hom (Over.w inc)
      have hcomp_map :
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor extL).map inc) p00).hom =
          homMap (coherentRelativeConeMap inc.left.hom hw_inc extL)
            (congrArg (fun t ↦ t.obj p00) (coherentRelativeConeMap_base inc.left.hom hw_inc extL))
            (coherentRelativeConeMap_apex extL inc.left.hom hw_inc) :=
        coherentStraighteningFunctor_map_component extL
          (Over.homMk inc.left.hom hw_inc :
            Over.mk σ ⟶ Over.mk squareFlatOver.{u}.hom.hom) p00
      rw [hcomp_map]
      -- Compose the 3 cone maps into `F₁`!
      have hw_fst : coherentRealization.map (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom) ≫
          extL ≫ SimplicialCategoryProduct.π₁ intervalCat intervalCat =
          coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
            coherentRealization.map intervalFlatOver.{u}.hom.hom ≫ idI := by
        dsimp only [extL, exteriorProductLabel]
        rw [SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
          ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
          tensorHom_fst]
        rfl
      let g1_cone := generalConeMor (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom)
        intervalFlatOver.{u}.hom.hom extL idI (fst (Δ[1] : SSet.{u}) Δ[1])
        (SimplicialCategoryProduct.π₁ intervalCat intervalCat) hw_fst
      have hcone1_base : coherentRelativeConeBase σ extL ≫
          (coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g1_cone) =
          SimplicialCategoryProduct.π₁ intervalCat intervalCat ≫
            coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI := by
        rw [← Category.assoc, coherentRelativeConeMap_base]
        exact generalConeMor_base _ _ _ _ _ _ hw_fst
      have hcone1_apex : (coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g1_cone).obj
          (coherentRelativeConeApex σ extL) = coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI :=
        (congrArg g1_cone.obj (coherentRelativeConeMap_apex extL inc.left.hom hw_inc)).trans
          (generalConeMor_apex _ _ _ _ _ _ hw_fst)
      have hcone1 : (coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g1_cone) ≫
          (hornConeOrdinalIso.{u} 0).hom = F₁ := by
        dsimp only [F₁]
        congr 1
        apply pushout.hom_ext
        · change (pushout.inl _ _ ≫ coherentRelativeConeMap _ _ _) ≫ g1_cone = _
          rw [coherentRelativeConeMap_coneLeg, Category.assoc, generalConeMor_inl,
            generalConeMor_inl, ← coherentRealization.map_comp_assoc]
          congr 2
          change simplicialJoinBifunctor.map (inc.left.hom ×ₘ 𝟙 _) ≫
            simplicialJoinBifunctor.map (fst (Δ[1] : SSet.{u}) Δ[1] ×ₘ 𝟙 _) = _
          rw [← simplicialJoinBifunctor.map_comp]
          congr 1; ext1
          · change inc.left.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.map d₁
            rw [hinc_hom, hσ_fst]
          · exact Category.id_comp _
        · exact hcone1_base.trans (generalConeMor_base _ _ _ _ _ _ hw1).symm
      have hinv1 : intervalStraighteningV₀ObjIso.{u}.inv =
          homMap (hornConeOrdinalIso.{u} 0).hom hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2 ≫
            path02NerveIso.{u}.inv := rfl
      rw [hinv1, ← Category.assoc, ← Category.assoc]
      have h12 := homMap_comp (H := coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g1_cone) rfl
        (congrArg (fun t ↦ t.obj p00) (coherentRelativeConeMap_base inc.left.hom hw_inc extL))
        (coherentRelativeConeMap_apex extL inc.left.hom hw_inc)
        (congrArg (fun t ↦ t.obj p00) (generalConeMor_base _ _ _ _ _ _ hw_fst))
        (generalConeMor_apex _ _ _ _ _ _ hw_fst)
        (congrArg (fun t ↦ t.obj p00) hcone1_base) hcone1_apex
      have h123 := homMap_comp hcone1
        (congrArg (fun t ↦ t.obj p00) hcone1_base) hcone1_apex
        hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2
        (congrArg Prod.fst hF_p00) (congrArg Prod.fst hF_apex)
      erw [h12, h123]
      rw [Category.assoc, tensorHom_fst, ← Category.assoc]
      congr 1
      -- `homMap F _ _ ≫ fst = homMap F₁ _ _`!
      have hF1 : F ≫ SimplicialCategoryProduct.π₁ _ _ = F₁ := SimplicialCategoryProduct.pair_π₁ _ _
      have := homMap_comp hF1 hF_p00 hF_apex rfl rfl (congrArg Prod.fst hF_p00) (congrArg Prod.fst hF_apex)
      have hπ₁ : (SimplicialCategoryProduct.π₁ (cosimplicialThickening.{u}.obj ⦋2⦌)
          (cosimplicialThickening.{u}.obj ⦋2⦌)).map
          (triangleOrdinalVertex 0, triangleOrdinalVertex 0)
          (triangleOrdinalVertex 2, triangleOrdinalVertex 2) = fst _ _ := rfl
      simpa [homMap, hπ₁] using this.symm
    · -- Second coordinate
      have h2 : m ≫ snd _ _ =
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor extL).map inc) p00).hom ≫
          SimplicialPresheafDiagram.component
            (straighteningProdSecondCoord idI idI intervalFlatOver intervalFlatOver).hom p00 ≫
          intervalStraighteningV₀ObjIso.{u}.inv := by
        dsimp only [m, e00, extL, σOver]
        rw [MarkedSimplicialPresheafDiagram.component_comp, MarkedSSet.comp_hom,
          Category.assoc, Category.assoc, tensorIso_inv, tensorHom_snd]
        exact congrArg
          ((MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inc) p00).hom ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ intervalStraighteningV₀ObjIso.{u}.inv)
              (productComparison_component_snd idI idI intervalFlatOver intervalFlatOver p00)))
      have hsecond := straighteningProdSecondCoord_component_eq_homMap idI idI intervalFlatOver intervalFlatOver p00
      rw [h2, hsecond]
      let hw_inc : inc.left.hom ≫ squareFlatOver.{u}.hom.hom = σ :=
        congrArg MarkedSSet.Hom.hom (Over.w inc)
      have hcomp_map :
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor extL).map inc) p00).hom =
          homMap (coherentRelativeConeMap inc.left.hom hw_inc extL)
            (congrArg (fun t ↦ t.obj p00) (coherentRelativeConeMap_base inc.left.hom hw_inc extL))
            (coherentRelativeConeMap_apex extL inc.left.hom hw_inc) :=
        coherentStraighteningFunctor_map_component extL
          (Over.homMk inc.left.hom hw_inc :
            Over.mk σ ⟶ Over.mk squareFlatOver.{u}.hom.hom) p00
      rw [hcomp_map]
      have hw_snd : coherentRealization.map (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom) ≫
          extL ≫ SimplicialCategoryProduct.π₂ intervalCat intervalCat =
          coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
            coherentRealization.map intervalFlatOver.{u}.hom.hom ≫ idI := by
        dsimp only [extL, exteriorProductLabel]
        rw [SimplicialCategoryProduct.pair_π₂, ← Category.assoc,
          ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
          tensorHom_snd]
        rfl
      let g2_cone := generalConeMor (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom)
        intervalFlatOver.{u}.hom.hom extL idI (snd (Δ[1] : SSet.{u}) Δ[1])
        (SimplicialCategoryProduct.π₂ intervalCat intervalCat) hw_snd
      have hcone2_base : coherentRelativeConeBase σ extL ≫
          (coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g2_cone) =
          SimplicialCategoryProduct.π₂ intervalCat intervalCat ≫
            coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI := by
        rw [← Category.assoc, coherentRelativeConeMap_base]
        exact generalConeMor_base _ _ _ _ _ _ hw_snd
      have hcone2_apex : (coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g2_cone).obj
          (coherentRelativeConeApex σ extL) = coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI :=
        (congrArg g2_cone.obj (coherentRelativeConeMap_apex extL inc.left.hom hw_inc)).trans
          (generalConeMor_apex _ _ _ _ _ _ hw_snd)
      have hcone2 : (coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g2_cone) ≫
          (hornConeOrdinalIso.{u} 0).hom = F₂ := by
        dsimp only [F₂]
        congr 1
        apply pushout.hom_ext
        · change (pushout.inl _ _ ≫ coherentRelativeConeMap _ _ _) ≫ g2_cone = _
          rw [coherentRelativeConeMap_coneLeg, Category.assoc, generalConeMor_inl,
            generalConeMor_inl, ← coherentRealization.map_comp_assoc]
          congr 2
          change simplicialJoinBifunctor.map (inc.left.hom ×ₘ 𝟙 _) ≫
            simplicialJoinBifunctor.map (snd (Δ[1] : SSet.{u}) Δ[1] ×ₘ 𝟙 _) = _
          rw [← simplicialJoinBifunctor.map_comp]
          congr 1; ext1
          · change inc.left.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.map d₂
            rw [hinc_hom, hσ_snd]
          · exact Category.id_comp _
        · exact hcone2_base.trans (generalConeMor_base _ _ _ _ _ _ hw2).symm
      have hinv2 : intervalStraighteningV₀ObjIso.{u}.inv =
          homMap (hornConeOrdinalIso.{u} 0).hom hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2 ≫
            path02NerveIso.{u}.inv := rfl
      rw [hinv2, ← Category.assoc, ← Category.assoc]
      have h12 := homMap_comp (H := coherentRelativeConeMap inc.left.hom hw_inc extL ≫ g2_cone) rfl
        (congrArg (fun t ↦ t.obj p00) (coherentRelativeConeMap_base inc.left.hom hw_inc extL))
        (coherentRelativeConeMap_apex extL inc.left.hom hw_inc)
        (congrArg (fun t ↦ t.obj p00) (generalConeMor_base _ _ _ _ _ _ hw_snd))
        (generalConeMor_apex _ _ _ _ _ _ hw_snd)
        (congrArg (fun t ↦ t.obj p00) hcone2_base) hcone2_apex
      have h123 := homMap_comp hcone2
        (congrArg (fun t ↦ t.obj p00) hcone2_base) hcone2_apex
        hornConeOrdinalIso0_hom_0 hornConeOrdinalIso0_hom_2
        (congrArg Prod.snd hF_p00) (congrArg Prod.snd hF_apex)
      erw [h12, h123]
      rw [Category.assoc, tensorHom_snd, ← Category.assoc]
      congr 1
      have hF2 : F ≫ SimplicialCategoryProduct.π₂ _ _ = F₂ := SimplicialCategoryProduct.pair_π₂ _ _
      have := homMap_comp hF2 hF_p00 hF_apex rfl rfl (congrArg Prod.snd hF_p00) (congrArg Prod.snd hF_apex)
      have hπ₂ : (SimplicialCategoryProduct.π₂ (cosimplicialThickening.{u}.obj ⦋2⦌)
          (cosimplicialThickening.{u}.obj ⦋2⦌)).map
          (triangleOrdinalVertex 0, triangleOrdinalVertex 0)
          (triangleOrdinalVertex 2, triangleOrdinalVertex 2) = snd _ _ := rfl
      simpa [homMap, hπ₂] using this.symm
  -- Now factor `F : coherentRelativeCone σ extL ⟶ Q22` through `subCat1` (if `isFirst`) or `subCat2`!
  -- First, prepare the iso `eJoin : coherentRealization.obj (simplicialJoin Δ[2] Δ[0]) ≅ C[Δ[3]]`
  -- and compute `eJoin.inv ≫ pushout.inl _ _ ≫ F`!
  let eJoin : coherentRealization.{u}.obj (simplicialJoin (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u})) ≅
      cosimplicialThickening.{u}.obj ⦋3⦌ :=
    coherentRealization.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 2 0) ≪≫
      coherentRealizationStdSimplexIso.{u}.app ⦋3⦌
  let t₁ : ⦋3⦌ ⟶ ⦋2⦌ := AugmentedSimplexCategory.tensorHomOf d₁ (𝟙 ⦋0⦌)
  let t₂ : ⦋3⦌ ⟶ ⦋2⦌ := AugmentedSimplexCategory.tensorHomOf d₂ (𝟙 ⦋0⦌)
  have hJoin1 : eJoin.inv ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u})))
        (coherentRealization.map σ ≫ extL) ≫ F₁ = cosimplicialThickening.{u}.map t₁ := by
    dsimp only [eJoin, F₁, Iso.trans_inv, Functor.mapIso_inv]
    rw [Category.assoc,
      ← Category.assoc (pushout.inl _ _) (generalConeMor _ _ _ _ _ _ hw1),
      generalConeMor_inl, Category.assoc]
    exact join_cone_eq_thickening_map d₁
  have hJoin2 : eJoin.inv ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u})))
        (coherentRealization.map σ ≫ extL) ≫ F₂ = cosimplicialThickening.{u}.map t₂ := by
    dsimp only [eJoin, F₂, Iso.trans_inv, Functor.mapIso_inv]
    rw [Category.assoc,
      ← Category.assoc (pushout.inl _ _) (generalConeMor _ _ _ _ _ _ hw2),
      generalConeMor_inl, Category.assoc]
    exact join_cone_eq_thickening_map d₂
  have hJoinF : eJoin.inv ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u})))
        (coherentRealization.map σ ≫ extL) ≫ F =
      SimplicialCategoryProduct.pair (cosimplicialThickening.{u}.map t₁)
        (cosimplicialThickening.{u}.map t₂) := by
    apply simCatProd_hom_ext
    · rw [Category.assoc, Category.assoc, SimplicialCategoryProduct.pair_π₁,
        SimplicialCategoryProduct.pair_π₁]
      exact hJoin1
    · rw [Category.assoc, Category.assoc, SimplicialCategoryProduct.pair_π₂,
        SimplicialCategoryProduct.pair_π₂]
      exact hJoin2
  -- Compute the object map of `coherentRelativeConeBase σ extL ≫ F` on `II`:
  have hBaseObj : ∀ x : II.{u},
      fiveToQ22 ⟨some (cornerIdx x)⟩ = (coherentRelativeConeBase σ extL ≫ F).obj x := by
    intro x
    have hbx1 : (coherentRelativeConeBase σ extL ≫ F₁).obj x =
        (hornConeOrdinalIso.{u} 0).hom.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj x.1) := by
      change (hornConeOrdinalIso.{u} 0).hom.obj
        ((coherentRelativeConeBase σ extL ≫ generalConeMor _ _ _ _ _ _ hw1).obj x) = _
      rw [generalConeMor_base]; rfl
    have hbx2 : (coherentRelativeConeBase σ extL ≫ F₂).obj x =
        (hornConeOrdinalIso.{u} 0).hom.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj x.2) := by
      change (hornConeOrdinalIso.{u} 0).hom.obj
        ((coherentRelativeConeBase σ extL ≫ generalConeMor _ _ _ _ _ _ hw2).obj x) = _
      rw [generalConeMor_base]; rfl
    rcases II_obj_cases x with rfl | rfl | rfl | rfl
    · rw [cornerIdx_p00]; exact Prod.ext
        (hornConeOrdinalIso0_hom_0.symm.trans hbx1.symm)
        (hornConeOrdinalIso0_hom_0.symm.trans hbx2.symm)
    · rw [cornerIdx_p01]; exact Prod.ext
        (hornConeOrdinalIso0_hom_0.symm.trans hbx1.symm)
        (hornConeOrdinalIso0_hom_1.symm.trans hbx2.symm)
    · rw [cornerIdx_p10]; exact Prod.ext
        (hornConeOrdinalIso0_hom_1.symm.trans hbx1.symm)
        (hornConeOrdinalIso0_hom_0.symm.trans hbx2.symm)
    · rw [cornerIdx_p11]; exact Prod.ext
        (hornConeOrdinalIso0_hom_1.symm.trans hbx1.symm)
        (hornConeOrdinalIso0_hom_1.symm.trans hbx2.symm)
  -- Split on `isFirst = true` (`subCat1`) vs `isFirst = false` (`subCat2`).
  cases isFirst
  · -- `isFirst = false`: `triSigma2` via `subCat2`!
    let GBase : II.{u} ⟶ subCat2.{u} :=
      subEnrichedCatLift fiveToQ22 subHom2 subHom2_id subHom2_comp
        (coherentRelativeConeBase σ extL ≫ F) (fun x ↦ ⟨some (cornerIdx x)⟩) hBaseObj
        (fun x y ↦ by
          have htop : ∀ c1 c2 : Bool × Bool, subHom2.{u} ⟨some c1⟩ ⟨some c2⟩ = ⊤ := by
            rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ <;> rfl
          rw [htop]; exact le_top)
    let jObj : cosimplicialThickening.{u}.obj ⦋3⦌ → FiveInd.{u} := fun k ↦
      match k.as.down with
      | ⟨0, _⟩ => ⟨some (false, false)⟩
      | ⟨1, _⟩ => ⟨some (true, false)⟩
      | ⟨2, _⟩ => ⟨some (true, true)⟩
      | ⟨3, _⟩ => ⟨none⟩
    have hjObj : ∀ k : cosimplicialThickening.{u}.obj ⦋3⦌,
        fiveToQ22 (jObj k) =
          (SimplicialCategoryProduct.pair (cosimplicialThickening.{u}.map t₁)
            (cosimplicialThickening.{u}.map t₂)).obj k := by
      rintro ⟨⟨k⟩⟩
      fin_cases k <;> rfl
    let GJoin3 : cosimplicialThickening.{u}.obj ⦋3⦌ ⟶ subCat2.{u} :=
      subEnrichedCatLift fiveToQ22 subHom2 subHom2_id subHom2_comp
        (SimplicialCategoryProduct.pair (cosimplicialThickening.{u}.map t₁)
          (cosimplicialThickening.{u}.map t₂))
        jObj hjObj (fun x y ↦ by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          fin_cases x <;> fin_cases y <;> try (dsimp only [jObj, subHom2]; exact le_top)
          dsimp only [jObj, subHom2, subHom00None2]
          intro d _ ⟨s, hs⟩ i h1
          rw [← hs] at h1 ⊢
          have hmem : ∀ (t : ⦋3⦌ ⟶ ⦋2⦌),
              (⟨1⟩ : ULift.{u} (Fin 3)) ∈
                (((cosimplicialThickening.{u}.map t).map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩).app d s |>.obj i).I →
              ∃ z : Fin 4, (⟨z⟩ : ULift.{u} (Fin 4)) ∈ (s.obj i).I ∧ t.toOrderHom z = 1 := by
            intro t ht
            change (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ULift.up ∘ t.toOrderHom ∘ ULift.down) '' (s.obj i).I at ht
            rcases ht with ⟨⟨z⟩, hz, htz⟩
            exact ⟨z, hz, congrArg ULift.down htz⟩
          obtain ⟨z, hz, htz⟩ := hmem t₂ h1
          have htz2 : t₁.toOrderHom z = 1 := by
            revert htz; fin_cases z <;> decide
          change (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ULift.up ∘ t₁.toOrderHom ∘ ULift.down) '' (s.obj i).I
          exact ⟨⟨z⟩, hz, congrArg ULift.up htz2⟩)
    let GJoin : coherentRealization.{u}.obj (simplicialJoin (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u})) ⟶
        subCat2.{u} := eJoin.hom ≫ GJoin3
    have hGJ : GJoin ≫ subEnrichedCatIncl fiveToQ22 subHom2 subHom2_id subHom2_comp =
        pushout.inl _ _ ≫ F := by
      dsimp only [GJoin]
      rw [Category.assoc, subEnrichedCatLift_comp, ← hJoinF, Iso.hom_inv_id_assoc]
    have hGB : GBase ≫ subEnrichedCatIncl fiveToQ22 subHom2 subHom2_id subHom2_comp =
        coherentRelativeConeBase σ extL ≫ F := subEnrichedCatLift_comp _ _ _ _ _ _ _ _
    let G : coherentRelativeCone σ extL ⟶ subCat2.{u} :=
      pushout.desc GJoin GBase (subEnrichedCatIncl_cancel fiveToQ22 fiveToQ22_injective
        subHom2 subHom2_id subHom2_comp (by
          rw [Category.assoc, hGJ, Category.assoc, hGB, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ F) pushout.condition))
    have hGF : G ≫ subEnrichedCatIncl fiveToQ22 subHom2 subHom2_id subHom2_comp = F := by
      apply pushout.hom_ext
      · rw [← Category.assoc, pushout.inl_desc, hGJ]
      · rw [← Category.assoc, pushout.inr_desc, hGB]
    have hG_p00 : G.obj ((coherentRelativeConeBase σ extL).obj p00) = ⟨some (false, false)⟩ :=
      fiveToQ22_injective ((congrArg (fun T : _ ⟶ Q22.{u} ↦ T.obj _) hGF).trans hF_p00)
    have hG_apex : G.obj (coherentRelativeConeApex σ extL) = ⟨none⟩ :=
      fiveToQ22_injective ((congrArg (fun T : _ ⟶ Q22.{u} ↦ T.obj _) hGF).trans hF_apex)
    have hfac := homMap_comp hGF hG_p00 hG_apex rfl rfl hF_p00 hF_apex
    have hIncl : homMap (subEnrichedCatIncl fiveToQ22 subHom2 subHom2_id subHom2_comp)
        (a := ⟨some (false, false)⟩) (b := ⟨none⟩) rfl rfl =
        (subHom2 ⟨some (false, false)⟩ ⟨none⟩).ι := Category.comp_id _
    rw [hIncl] at hfac
    subst hσ
    rw [hm_eq, ← hfac, Category.assoc]
    intro d _ ⟨x, hx⟩
    rw [← hx]
    exact subHom2_p00_none_le_range ((homMap G hG_p00 hG_apex).app d x)
  · -- `isFirst = true`: `triSigma1` via `subCat1`!
    let GBase : II.{u} ⟶ subCat1.{u} :=
      subEnrichedCatLift fiveToQ22 subHom1 subHom1_id subHom1_comp
        (coherentRelativeConeBase σ extL ≫ F) (fun x ↦ ⟨some (cornerIdx x)⟩) hBaseObj
        (fun x y ↦ by
          have htop : ∀ c1 c2 : Bool × Bool, subHom1.{u} ⟨some c1⟩ ⟨some c2⟩ = ⊤ := by
            rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ <;> rfl
          rw [htop]; exact le_top)
    let jObj : cosimplicialThickening.{u}.obj ⦋3⦌ → FiveInd.{u} := fun k ↦
      match k.as.down with
      | ⟨0, _⟩ => ⟨some (false, false)⟩
      | ⟨1, _⟩ => ⟨some (false, true)⟩
      | ⟨2, _⟩ => ⟨some (true, true)⟩
      | ⟨3, _⟩ => ⟨none⟩
    have hjObj : ∀ k : cosimplicialThickening.{u}.obj ⦋3⦌,
        fiveToQ22 (jObj k) =
          (SimplicialCategoryProduct.pair (cosimplicialThickening.{u}.map t₁)
            (cosimplicialThickening.{u}.map t₂)).obj k := by
      rintro ⟨⟨k⟩⟩
      fin_cases k <;> rfl
    let GJoin3 : cosimplicialThickening.{u}.obj ⦋3⦌ ⟶ subCat1.{u} :=
      subEnrichedCatLift fiveToQ22 subHom1 subHom1_id subHom1_comp
        (SimplicialCategoryProduct.pair (cosimplicialThickening.{u}.map t₁)
          (cosimplicialThickening.{u}.map t₂))
        jObj hjObj (fun x y ↦ by
          rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
          fin_cases x <;> fin_cases y <;> try (dsimp only [jObj, subHom1]; exact le_top)
          dsimp only [jObj, subHom1, subHom00None1]
          intro d _ ⟨s, hs⟩ i h1
          rw [← hs] at h1 ⊢
          have hmem : ∀ (t : ⦋3⦌ ⟶ ⦋2⦌),
              (⟨1⟩ : ULift.{u} (Fin 3)) ∈
                (((cosimplicialThickening.{u}.map t).map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩).app d s |>.obj i).I →
              ∃ z : Fin 4, (⟨z⟩ : ULift.{u} (Fin 4)) ∈ (s.obj i).I ∧ t.toOrderHom z = 1 := by
            intro t ht
            change (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ULift.up ∘ t.toOrderHom ∘ ULift.down) '' (s.obj i).I at ht
            rcases ht with ⟨⟨z⟩, hz, htz⟩
            exact ⟨z, hz, congrArg ULift.down htz⟩
          obtain ⟨z, hz, htz⟩ := hmem t₁ h1
          have htz2 : t₂.toOrderHom z = 1 := by
            revert htz; fin_cases z <;> decide
          change (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (ULift.up ∘ t₂.toOrderHom ∘ ULift.down) '' (s.obj i).I
          exact ⟨⟨z⟩, hz, congrArg ULift.up htz2⟩)
    let GJoin : coherentRealization.{u}.obj (simplicialJoin (Δ[2] : SSet.{u}) (Δ[0] : SSet.{u})) ⟶
        subCat1.{u} := eJoin.hom ≫ GJoin3
    have hGJ : GJoin ≫ subEnrichedCatIncl fiveToQ22 subHom1 subHom1_id subHom1_comp =
        pushout.inl _ _ ≫ F := by
      dsimp only [GJoin]
      rw [Category.assoc, subEnrichedCatLift_comp, ← hJoinF, Iso.hom_inv_id_assoc]
    have hGB : GBase ≫ subEnrichedCatIncl fiveToQ22 subHom1 subHom1_id subHom1_comp =
        coherentRelativeConeBase σ extL ≫ F := subEnrichedCatLift_comp _ _ _ _ _ _ _ _
    let G : coherentRelativeCone σ extL ⟶ subCat1.{u} :=
      pushout.desc GJoin GBase (subEnrichedCatIncl_cancel fiveToQ22 fiveToQ22_injective
        subHom1 subHom1_id subHom1_comp (by
          rw [Category.assoc, hGJ, Category.assoc, hGB, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ F) pushout.condition))
    have hGF : G ≫ subEnrichedCatIncl fiveToQ22 subHom1 subHom1_id subHom1_comp = F := by
      apply pushout.hom_ext
      · rw [← Category.assoc, pushout.inl_desc, hGJ]
      · rw [← Category.assoc, pushout.inr_desc, hGB]
    have hG_p00 : G.obj ((coherentRelativeConeBase σ extL).obj p00) = ⟨some (false, false)⟩ :=
      fiveToQ22_injective ((congrArg (fun T : _ ⟶ Q22.{u} ↦ T.obj _) hGF).trans hF_p00)
    have hG_apex : G.obj (coherentRelativeConeApex σ extL) = ⟨none⟩ :=
      fiveToQ22_injective ((congrArg (fun T : _ ⟶ Q22.{u} ↦ T.obj _) hGF).trans hF_apex)
    have hfac := homMap_comp hGF hG_p00 hG_apex rfl rfl hF_p00 hF_apex
    have hIncl : homMap (subEnrichedCatIncl fiveToQ22 subHom1 subHom1_id subHom1_comp)
        (a := ⟨some (false, false)⟩) (b := ⟨none⟩) rfl rfl =
        (subHom1 ⟨some (false, false)⟩ ⟨none⟩).ι := Category.comp_id _
    rw [hIncl] at hfac
    subst hσ
    rw [hm_eq, ← hfac, Category.assoc]
    intro d _ ⟨x, hx⟩
    rw [← hx]
    exact subHom1_p00_none_le_range ((homMap G hG_p00 hG_apex).app d x)

end TriangleFactorization

/-! ### Section 3: The flat-flat universal case at `(v₀, v₀)` -/

section FlatFlatUniversal

set_option backward.isDefEq.respectTransparency false

/-- At `p00`, every marked edge of the straightening of a flat-marked object over `Δ[1] ⊗ Δ[1]`
is degenerate. -/
private theorem straightening_flat_at_p00_marked_eq_degenerate
    (X : SSet.{u}) (p : X ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    let M : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
      MarkedSSetOver.mk (MarkedSSet.flat.obj X) p
    ∀ e ∈ (((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj M).value p00).marked,
      ∃ v, SSet.const v = e := by
  intro M e he
  rcases he with ⟨f, hf, g, rfl⟩
  rcases hf with ⟨v, rfl⟩
  let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm v
  have hconst : SSet.const v = stdSimplex.σ (0 : Fin 1) ≫ s := by
    dsimp only [s]
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let P := coherentStraighteningPresheaf p (exteriorProductLabel idI idI)
  have hgen : ∀ (e0 : (Δ[1] : SSet.{u}) ⟶ X), e0 = stdSimplex.σ (0 : Fin 1) ≫ s →
      ∀ (g0 : (Δ[1] : SSet.{u}) ⟶ (p00.{u} ⟶[SSet.{u}] straighteningEdgeLabel p (exteriorProductLabel idI idI) e0)),
        ∃ v', SSet.const v' = P.translateSimplex g0 (straighteningJoinedEdge p (exteriorProductLabel idI idI) e0) := by
    rintro _ rfl g0
    have hj := straighteningJoinedEdge_degenerate p (exteriorProductLabel idI idI) s
    let y := straighteningEdgeLabel p (exteriorProductLabel idI idI) (stdSimplex.σ (0 : Fin 1) ≫ s)
    have hT : IsTerminal (p00.{u} ⟶[SSet.{u}] y) :=
      isTerminal_IProdI_hom p00 y (Or.inl rfl) (Or.inl rfl)
    have hg0 : g0 = stdSimplex.σ (0 : Fin 1) ≫ hT.from Δ[0] := hT.hom_ext _ _
    let w : (Δ[0] : SSet.{u}) ⟶ P.value y :=
      straighteningJoinedVertex p (exteriorProductLabel idI idI) s ≫
        eqToHom (congrArg P.value (straighteningEdgeLabel_degenerate p _ s).symm)
    have htr : P.translateSimplex g0 (straighteningJoinedEdge p (exteriorProductLabel idI idI) (stdSimplex.σ (0 : Fin 1) ≫ s)) =
        stdSimplex.σ (0 : Fin 1) ≫ lift (hT.from Δ[0]) w ≫ P.action p00 y := by
      dsimp only [SimplicialPresheaf.translateSimplex]
      have hlift_σ : lift (stdSimplex.σ (0 : Fin 1) ≫ hT.from Δ[0]) (stdSimplex.σ (0 : Fin 1) ≫ w) =
          stdSimplex.σ (0 : Fin 1) ≫ lift (hT.from Δ[0]) w := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, Category.assoc, lift_fst]
        · rw [lift_snd, Category.assoc, lift_snd]
      rw [hj, hg0]
      change lift (stdSimplex.σ (0 : Fin 1) ≫ hT.from Δ[0]) (stdSimplex.σ (0 : Fin 1) ≫ w) ≫ P.action p00 y = _
      rw [hlift_σ, Category.assoc]
    refine ⟨SSet.yonedaEquiv (lift (hT.from Δ[0]) w ≫ P.action p00 y), ?_⟩
    have hconst' : SSet.const (SSet.yonedaEquiv (lift (hT.from Δ[0]) w ≫ P.action p00 y)) =
        stdSimplex.σ (0 : Fin 1) ≫ lift (hT.from Δ[0]) w ≫ P.action p00 y := by
      rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), ← SSet.yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
    exact hconst'.trans htr.symm
  exact hgen (SSet.const v) hconst g

/-- The canonical marked map from `St⁺(M)(p00)` into `Y` for a flat-marked `M`, given any
underlying simplicial map `f`. -/
private def flatAtP00Hom {X : SSet.{u}} {p : X ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]} {Y : MarkedSSet.{u}}
    (f : (((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj X) p)).value p00).obj ⟶ Y.obj) :
    ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj X) p)).value p00 ⟶ Y where
  hom := f
  map_mem := fun {e} he ↦ by
    obtain ⟨v, rfl⟩ := straightening_flat_at_p00_marked_eq_degenerate X p e he
    rw [SSet.const_comp]
    exact Y.const_mem _

/-- A morphism between two pushouts that is an isomorphism on the three defining vertices is an
isomorphism on the pushout. -/
private theorem isIso_of_isPushout_cube {C : Type*} [Category C]
    {X₁ Y₁ Z₁ P₁ X₂ Y₂ Z₂ P₂ : C}
    {f₁ : X₁ ⟶ Y₁} {g₁ : X₁ ⟶ Z₁} {i₁ : Y₁ ⟶ P₁} {j₁ : Z₁ ⟶ P₁}
    {f₂ : X₂ ⟶ Y₂} {g₂ : X₂ ⟶ Z₂} {i₂ : Y₂ ⟶ P₂} {j₂ : Z₂ ⟶ P₂}
    (hpo₁ : IsPushout f₁ g₁ i₁ j₁) (hpo₂ : IsPushout f₂ g₂ i₂ j₂)
    (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (c : Z₁ ⟶ Z₂) (d : P₁ ⟶ P₂)
    [IsIso a] [IsIso b] [IsIso c]
    (h1 : f₁ ≫ b = a ≫ f₂) (h2 : g₁ ≫ c = a ≫ g₂)
    (h3 : i₁ ≫ d = b ≫ i₂) (h4 : j₁ ≫ d = c ≫ j₂) : IsIso d := by
  let invD : P₂ ⟶ P₁ := hpo₂.desc (inv b ≫ i₁) (inv c ≫ j₁) (by
    apply (cancel_epi a).1
    rw [← Category.assoc, ← h1, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hpo₁.w)
  refine ⟨⟨invD, ?_, ?_⟩⟩
  · apply hpo₁.hom_ext
    · rw [Category.comp_id, ← Category.assoc, h3, Category.assoc, hpo₂.inl_desc,
        IsIso.hom_inv_id_assoc]
    · rw [Category.comp_id, ← Category.assoc, h4, Category.assoc, hpo₂.inr_desc,
        IsIso.hom_inv_id_assoc]
  · apply hpo₂.hom_ext
    · rw [Category.comp_id, ← Category.assoc, hpo₂.inl_desc, Category.assoc, h3,
        IsIso.inv_hom_id_assoc]
    · rw [Category.comp_id, ← Category.assoc, hpo₂.inr_desc, Category.assoc, h4,
        IsIso.inv_hom_id_assoc]

/-- Helper: the unit of `extendAdjunction δI` on `St⁺_{idI}(Δ[1]♭)` at `v₀` is an isomorphism. -/
private theorem isIso_extendAdjunction_unit_interval_v₀ :
    let extL := exteriorProductLabel idI.{u} idI.{u}
    let δI : intervalCat.{u} ⟶ II.{u} := coherentRealization.map diagEdge.{u} ≫ extL
    let F := (coherentMarkedStraighteningFunctor idI.{u}).obj intervalFlatOver.{u}
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction δI).unit.app F) intervalV₀) := by
  intro extL δI F
  have hδI_π₁ : δI ≫ SimplicialCategoryProduct.π₁ intervalCat intervalCat = idI.{u} := by
    dsimp only [δI, extL, exteriorProductLabel]
    rw [Category.assoc, SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
      ← coherentRealization.map_comp, diagEdge, lift_fst, coherentRealization.map_id,
      Category.id_comp]
  have hδI_π₂ : δI ≫ SimplicialCategoryProduct.π₂ intervalCat intervalCat = idI.{u} := by
    dsimp only [δI, extL, exteriorProductLabel]
    rw [Category.assoc, SimplicialCategoryProduct.pair_π₂, ← Category.assoc,
      ← coherentRealization.map_comp, diagEdge, lift_snd, coherentRealization.map_id,
      Category.id_comp]
  have hδI_v₀ : δI.obj intervalV₀ = p00 :=
    Prod.ext
      (congrArg (fun T : intervalCat.{u} ⟶ intervalCat.{u} ↦ T.obj intervalV₀) hδI_π₁)
      (congrArg (fun T : intervalCat.{u} ⟶ intervalCat.{u} ↦ T.obj intervalV₀) hδI_π₂)
  let η := (MarkedSimplicialPresheafDiagram.extendAdjunction δI).unit
  let E0 := MarkedSimplicialPresheafDiagram.evaluateAt (B := intervalCat.{u}) intervalV₀
  let E0' := MarkedSimplicialPresheafDiagram.extend δI ⋙
    MarkedSimplicialPresheafDiagram.evaluateAt (δI.obj intervalV₀)
  have : PreservesColimitsOfSize.{u, u, u, u} (MarkedSimplicialPresheafDiagram.extend δI) :=
    (MarkedSimplicialPresheafDiagram.extendAdjunction δI).leftAdjoint_preservesColimits
  have hpo1 := (isPushout_intervalDiagram F).map E0
  have hpo2 := (isPushout_intervalDiagram F).map E0'
  have hIsoOfTerm {A B : MarkedSSet.{u}} (f : A ⟶ B)
      (hA : IsTerminal A.obj) (hB : IsTerminal B.obj) : IsIso f := by
    let e := hA.uniqueUpToIso hB
    have hf : f.hom = e.hom := hB.hom_ext _ _
    let invF : B ⟶ A :=
      { hom := e.inv
        map_mem := fun {a} _ ↦ by
          have hconst : a ≫ e.inv = SSet.const (SSet.yonedaEquiv (hA.from Δ[0])) := hA.hom_ext _ _
          rw [hconst]; exact A.const_mem _ }
    exact ⟨⟨invF, MarkedSSet.hom_ext (by rw [MarkedSSet.comp_hom, hf]; exact e.hom_inv_id),
      MarkedSSet.hom_ext (by rw [MarkedSSet.comp_hom, hf]; exact e.inv_hom_id)⟩⟩
  have hFreeUnit_term (x : intervalCat.{u}) (K : MarkedSSet.{u}) (hK : IsTerminal K.obj) :
      IsIso (MarkedSimplicialPresheafDiagram.component
        (η.app ((freeMarkedDiagramFunctor x).obj K)) intervalV₀) := by
    let eF := (MarkedSimplicialPresheafDiagram.extendFreeIso δI x).app K
    have hTA : IsTerminal (((freeMarkedDiagramFunctor x).obj K).value intervalV₀).obj :=
      isTerminal_tensor (isTerminal_intervalCat_hom intervalV₀ x (Or.inl rfl)) hK
    have hTB : IsTerminal (((MarkedSimplicialPresheafDiagram.extend δI).obj
        ((freeMarkedDiagramFunctor x).obj K)).value (δI.obj intervalV₀)).obj := by
      have hTFree : IsTerminal (((freeMarkedDiagramFunctor (δI.obj x)).obj K).value
          (δI.obj intervalV₀)).obj := by
        have hTHom : IsTerminal (δI.obj intervalV₀ ⟶[SSet.{u}] δI.obj x) := by
          rw [hδI_v₀]; exact isTerminal_IProdI_hom p00 (δI.obj x) (Or.inl rfl) (Or.inl rfl)
        exact isTerminal_tensor hTHom hK
      exact IsTerminal.ofIso hTFree (MarkedSSet.forget.mapIso
        ((MarkedSimplicialPresheafDiagram.evaluateAt (δI.obj intervalV₀)).mapIso eF)).symm
    exact hIsoOfTerm _ hTA hTB
  have hFreeUnit_v₀ (K : MarkedSSet.{u}) :
      IsIso (MarkedSimplicialPresheafDiagram.component
        (η.app ((freeMarkedDiagramFunctor intervalV₀).obj K)) intervalV₀) := by
    let eF := (MarkedSimplicialPresheafDiagram.extendFreeIso δI intervalV₀).app K
    let m : (freeMarkedDiagramFunctor intervalV₀).obj K ⟶
        (MarkedSimplicialPresheafDiagram.restrict δI).obj
          ((freeMarkedDiagramFunctor (δI.obj intervalV₀)).obj K) :=
      η.app ((freeMarkedDiagramFunctor intervalV₀).obj K) ≫
        (MarkedSimplicialPresheafDiagram.restrict δI).map eF.hom
    let uK : K ⟶ (MarkedSimplicialPresheafDiagram.evaluateAt intervalV₀).obj
        ((MarkedSimplicialPresheafDiagram.restrict δI).obj
          ((freeMarkedDiagramFunctor (δI.obj intervalV₀)).obj K)) :=
      (freeMarkedDiagramAdjunction (δI.obj intervalV₀)).unit.app K
    have hm_eval : ((freeMarkedDiagramAdjunction intervalV₀).homEquiv K _) m = uK := by
      dsimp only [m, eF, η, uK, MarkedSimplicialPresheafDiagram.extendFreeIso]
      have h1 := Adjunction.homEquiv_leftAdjointUniq_hom_app
        ((freeMarkedDiagramAdjunction intervalV₀).comp
          (MarkedSimplicialPresheafDiagram.extendAdjunction δI))
        (freeMarkedDiagramAdjunction (δI.obj intervalV₀)) K
      simpa [Adjunction.comp_homEquiv, Adjunction.homEquiv_unit] using h1
    have hTerm1 : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] intervalV₀) :=
      isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl)
    have hTerm2 : IsTerminal (δI.obj intervalV₀ ⟶[SSet.{u}] δI.obj intervalV₀) := by
      rw [hδI_v₀]; exact isTerminal_IProdI_hom p00 p00 (Or.inl rfl) (Or.inl rfl)
    have hIsoId1 : IsIso (eId SSet.{u} intervalV₀) := by
      rw [show eId SSet.{u} intervalV₀ = (isTerminalTensorUnit.uniqueUpToIso hTerm1).hom from hTerm1.hom_ext _ _]
      infer_instance
    have hIsoId2 : IsIso (eId SSet.{u} (δI.obj intervalV₀)) := by
      rw [show eId SSet.{u} (δI.obj intervalV₀) = (isTerminalTensorUnit.uniqueUpToIso hTerm2).hom from hTerm2.hom_ext _ _]
      infer_instance
    have hIsoSh1 : IsIso (MarkedSSet.sharp.map (eId SSet.{u} intervalV₀)) := MarkedSSet.sharp.map_isIso _
    have hIsoSh2 : IsIso (MarkedSSet.sharp.map (eId SSet.{u} (δI.obj intervalV₀))) := MarkedSSet.sharp.map_isIso _
    have hIsoW1 : IsIso (MarkedSSet.sharp.map (eId SSet.{u} intervalV₀) ▷ K) := by
      rw [← MonoidalCategory.tensorHom_id]
      exact Iso.isIso_hom (asIso (MarkedSSet.sharp.map (eId SSet.{u} intervalV₀)) ⊗ᵢ Iso.refl K)
    have hIsoW2 : IsIso (MarkedSSet.sharp.map (eId SSet.{u} (δI.obj intervalV₀)) ▷ K) := by
      rw [← MonoidalCategory.tensorHom_id]
      exact Iso.isIso_hom (asIso (MarkedSSet.sharp.map (eId SSet.{u} (δI.obj intervalV₀))) ⊗ᵢ Iso.refl K)
    have hIsoU : IsIso uK := by
      have hu_eq : uK = (λ_ K).inv ≫ (MarkedSSet.sharp.map (eId SSet.{u} (δI.obj intervalV₀)) ▷ K) := by
        change (λ_ K).inv ≫ (MarkedSSet.sharp.map (eId SSet.{u} (δI.obj intervalV₀)) ▷ K) ≫
          MarkedSimplicialPresheafDiagram.component
            (𝟙 ((freeMarkedDiagramFunctor (δI.obj intervalV₀)).obj K))
            (δI.obj intervalV₀) = _
        rw [MarkedSimplicialPresheafDiagram.component_id]
        exact congrArg ((λ_ K).inv ≫ ·) (Category.comp_id _)
      rw [hu_eq]; infer_instance
    have hm_eq_comp : (λ_ K).inv ≫ (MarkedSSet.sharp.map (eId SSet.{u} intervalV₀) ▷ K) ≫
        MarkedSimplicialPresheafDiagram.component m intervalV₀ = uK := by
      rw [← hm_eval]
      apply MarkedSSet.hom_ext
      rw [MarkedSimplicialPresheafDiagram.freeMarkedDiagramAdjunction_homEquiv_hom,
        MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerRight_hom,
        MarkedSimplicialPresheafDiagram.component_hom]
      rfl
    have hIsoFull : IsIso ((λ_ K).inv ≫ (MarkedSSet.sharp.map (eId SSet.{u} intervalV₀) ▷ K) ≫
        MarkedSimplicialPresheafDiagram.component m intervalV₀) :=
      hm_eq_comp ▸ hIsoU
    have hIsoMid : IsIso ((MarkedSSet.sharp.map (eId SSet.{u} intervalV₀) ▷ K) ≫
        MarkedSimplicialPresheafDiagram.component m intervalV₀) :=
      IsIso.of_isIso_comp_left (λ_ K).inv _
    have hIsoM : IsIso (MarkedSimplicialPresheafDiagram.component m intervalV₀) :=
      IsIso.of_isIso_comp_left (MarkedSSet.sharp.map (eId SSet.{u} intervalV₀) ▷ K) _
    have hIsoEF : IsIso (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict δI).map eF.hom) intervalV₀) :=
      (MarkedSimplicialPresheafDiagram.restrict δI ⋙ MarkedSimplicialPresheafDiagram.evaluateAt intervalV₀).map_isIso eF.hom
    have hm_split : MarkedSimplicialPresheafDiagram.component m intervalV₀ =
        MarkedSimplicialPresheafDiagram.component
          (η.app ((freeMarkedDiagramFunctor intervalV₀).obj K)) intervalV₀ ≫
        MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict δI).map eF.hom) intervalV₀ :=
      MarkedSimplicialPresheafDiagram.component_comp
        (η.app ((freeMarkedDiagramFunctor intervalV₀).obj K))
        ((MarkedSimplicialPresheafDiagram.restrict δI).map eF.hom) intervalV₀
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        (η.app ((freeMarkedDiagramFunctor intervalV₀).obj K)) intervalV₀ ≫
        MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict δI).map eF.hom) intervalV₀) :=
      hm_split ▸ hIsoM
    exact IsIso.of_isIso_comp_right _
      (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict δI).map eF.hom) intervalV₀)
  let η₀ : E0 ⟶ E0' := CategoryTheory.Functor.whiskerRight η E0
  have : IsIso (η₀.app ((freeMarkedDiagramFunctor intervalV₀).obj (F.value intervalV₁))) :=
    hFreeUnit_term intervalV₀ _ isTerminal_intervalStraightening_v₁
  have : IsIso (η₀.app ((freeMarkedDiagramFunctor intervalV₁).obj (F.value intervalV₁))) :=
    hFreeUnit_term intervalV₁ _ isTerminal_intervalStraightening_v₁
  have : IsIso (η₀.app ((freeMarkedDiagramFunctor intervalV₀).obj (F.value intervalV₀))) :=
    hFreeUnit_v₀ _
  exact isIso_of_isPushout_cube hpo1 hpo2
    (η₀.app ((freeMarkedDiagramFunctor intervalV₀).obj (F.value intervalV₁)))
    (η₀.app ((freeMarkedDiagramFunctor intervalV₁).obj (F.value intervalV₁)))
    (η₀.app ((freeMarkedDiagramFunctor intervalV₀).obj (F.value intervalV₀)))
    (η₀.app F)
    (η₀.naturality _) (η₀.naturality _) (η₀.naturality _) (η₀.naturality _)

set_option maxHeartbeats 400000 in
/-- Helper: `St⁺(diagFlatOver)(p00) ⟶ Δ[1]♭` (first coordinate) is an isomorphism. -/
private theorem isIso_diagFlatOver_firstCoord :
    let e00 : MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
        ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ ⊗
          ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ :=
      MarkedSSet.flatTensorIso _ _ ≪≫
        (intervalFlatStraighteningV₀Iso.{u} ⊗ᵢ intervalFlatStraighteningV₀Iso.{u})
    let s : ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj
        diagFlatOver.{u}).value p00 ⟶ MarkedSSet.flat.obj (Δ[1] : SSet.{u}) :=
      MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
          (diagToTriSigma1 ≫ triSigma1ToSquare) ≫
          coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
      e00.inv ≫ MarkedSSet.flat.map (fst (Δ[1] : SSet.{u}) Δ[1])
    IsIso s := by
  intro e00 s
  let extL := exteriorProductLabel idI.{u} idI.{u}
  let δI : intervalCat.{u} ⟶ II.{u} := coherentRealization.map diagEdge.{u} ≫ extL
  have hδI_π₁ : δI ≫ SimplicialCategoryProduct.π₁ intervalCat intervalCat = idI.{u} := by
    dsimp only [δI, extL, exteriorProductLabel]
    rw [Category.assoc, SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
      ← coherentRealization.map_comp, diagEdge, lift_fst, coherentRealization.map_id,
      Category.id_comp]
  have hδI_π₂ : δI ≫ SimplicialCategoryProduct.π₂ intervalCat intervalCat = idI.{u} := by
    dsimp only [δI, extL, exteriorProductLabel]
    rw [Category.assoc, SimplicialCategoryProduct.pair_π₂, ← Category.assoc,
      ← coherentRealization.map_comp, diagEdge, lift_snd, coherentRealization.map_id,
      Category.id_comp]
  have hδI_v₀ : δI.obj intervalV₀ = p00 :=
    Prod.ext
      (congrArg (fun T : intervalCat.{u} ⟶ intervalCat.{u} ↦ T.obj intervalV₀) hδI_π₁)
      (congrArg (fun T : intervalCat.{u} ⟶ intervalCat.{u} ↦ T.obj intervalV₀) hδI_π₂)
  let F := (coherentMarkedStraighteningFunctor idI.{u}).obj intervalFlatOver.{u}
  have hUnit_iso : IsIso (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction δI).unit.app F) intervalV₀) :=
    isIso_extendAdjunction_unit_interval_v₀
  -- Step 2: Compose the isomorphism `η_{v₀} ≫ (eDiag.inv)_{p00}` with `s ≫ intervalFlatStraighteningV₀Iso.hom`
  -- and verify it is `𝟙 (F.value v₀)` via `homMap_comp` + `pushout.hom_ext`!
  let eOver : (Over.map (MarkedSSet.sharp.map diagEdge.{u})).obj intervalFlatOver.{u} ≅ diagFlatOver.{u} :=
    Over.isoMk (Iso.refl _) (MarkedSSet.hom_ext (Category.id_comp _))
  let eDiag : (coherentMarkedStraighteningFunctor extL).obj diagFlatOver.{u} ≅
      (MarkedSimplicialPresheafDiagram.extend δI).obj F :=
    (coherentMarkedStraighteningFunctor extL).mapIso eOver.symm ≪≫
    (coherentMarkedStraighteningSourceChange diagEdge extL).app intervalFlatOver ≪≫
    (straighteningLabelEqIso (Category.id_comp δI).symm).app intervalFlatOver ≪≫
    (coherentMarkedStraighteningTargetChange idI δI).app intervalFlatOver
  let g : F.value intervalV₀ ⟶
      ((coherentMarkedStraighteningFunctor extL).obj diagFlatOver.{u}).value p00 :=
    MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction δI).unit.app F) intervalV₀ ≫
    eqToHom (congrArg ((MarkedSimplicialPresheafDiagram.extend δI).obj F).value hδI_v₀) ≫
    MarkedSimplicialPresheafDiagram.component eDiag.inv p00
  have hg_iso : IsIso g := by
    have : IsIso (MarkedSimplicialPresheafDiagram.component eDiag.inv p00) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt p00).map_isIso eDiag.inv
    exact inferInstance
  have hgs : g ≫ s ≫ intervalFlatStraighteningV₀Iso.{u}.hom = 𝟙 (F.value intervalV₀) := by
    apply MarkedSSet.hom_ext
    -- Compute `g.hom` as a single `homMap` from `coherentRelativeCone (𝟙 Δ[1]) idI` to `coherentRelativeCone diagEdge extL`!
    let c1 := coneTargetMap idI δI (𝟙 (Δ[1] : SSet.{u}))
    let c2 := (isoFromLeg (congrArg (coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ ·)
      (Category.id_comp δI))).hom
    let c3 := (coherentRelativeConeSourceChange diagEdge extL (𝟙 (Δ[1] : SSet.{u}))).inv
    let c4 := coherentRelativeConeMap (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp diagEdge.{u}) extL
    let leftCone : coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI ⟶
        coherentRelativeCone diagEdge extL := ((c1 ≫ c2) ≫ c3) ≫ c4
    have hL_inl : coneFree (𝟙 (Δ[1] : SSet.{u})) idI ≫ leftCone = coneFree diagEdge extL := by
      have s1 : coneFree (𝟙 (Δ[1] : SSet.{u})) idI ≫ c1 = coneFree (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI) :=
        coneTargetMap_free idI δI (𝟙 (Δ[1] : SSet.{u}))
      have s2 : coneFree (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI) ≫ c2 = coneFree (𝟙 (Δ[1] : SSet.{u})) δI :=
        isoFromLeg_inl _
      have s3 : coneFree (𝟙 (Δ[1] : SSet.{u})) δI ≫ c3 = coneFree (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge) extL :=
        coherentRelativeConeSourceChange_inv_inl diagEdge extL (𝟙 (Δ[1] : SSet.{u}))
      have s4 : coneFree (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge) extL ≫ c4 = coneFree diagEdge extL := by
        have hJ1 : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := by
          change simplicialJoinBifunctor.map (𝟙 _) = _
          exact simplicialJoinBifunctor.map_id _
        exact (coherentRelativeConeMap_coneLeg (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp diagEdge.{u}) extL).trans
          (by rw [hJ1, coherentRealization.map_id, Category.id_comp])
      calc coneFree (𝟙 (Δ[1] : SSet.{u})) idI ≫ leftCone
          = (((coneFree (𝟙 (Δ[1] : SSet.{u})) idI ≫ c1) ≫ c2) ≫ c3) ≫ c4 := by
            simp only [leftCone, Category.assoc]
        _ = coneFree diagEdge extL := by rw [s1, s2, s3, s4]
    have hL_base : coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI ≫ leftCone =
        δI ≫ coherentRelativeConeBase diagEdge extL := by
      have s1 : coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI ≫ c1 =
          δI ≫ coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI) :=
        coneTargetMap_base idI δI (𝟙 (Δ[1] : SSet.{u}))
      have s2 : coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI) ≫ c2 =
          coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) δI :=
        isoFromLeg_inr _
      have s3 : coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) δI ≫ c3 =
          coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge) extL :=
        coherentRelativeConeSourceChange_inv_base diagEdge extL (𝟙 (Δ[1] : SSet.{u}))
      have s4 : coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge) extL ≫ c4 =
          coherentRelativeConeBase diagEdge extL :=
        coherentRelativeConeMap_base (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp diagEdge.{u}) extL
      calc coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI ≫ leftCone
          = (((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI ≫ c1) ≫ c2) ≫ c3) ≫ c4 := by
            simp only [leftCone, Category.assoc]
        _ = δI ≫ (((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI) ≫ c2) ≫ c3) ≫ c4) := by
            rw [s1]; simp only [Category.assoc]
        _ = δI ≫ coherentRelativeConeBase diagEdge extL := by
            rw [s2, s3, s4]
    have hL_v0 : leftCone.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀) =
        (coherentRelativeConeBase diagEdge extL).obj p00 := by
      have := congrArg (fun t ↦ t.obj intervalV₀) hL_base
      change leftCone.obj ((coherentRelativeConeBase (𝟙 _) idI).obj intervalV₀) =
        (coherentRelativeConeBase diagEdge extL).obj (δI.obj intervalV₀) at this
      rw [hδI_v₀] at this; exact this
    have hL_apex : leftCone.obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI) =
        coherentRelativeConeApex diagEdge extL :=
      congrArg (fun t ↦ t.obj (coherentConeVertex (Δ[1] : SSet.{u}))) hL_inl
    have hg_hom : g.hom = homMap leftCone hL_v0 hL_apex := by
      have h1 : (MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.extendAdjunction δI).unit.app F) intervalV₀ ≫
          MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningTargetChange idI δI).inv.app intervalFlatOver) (δI.obj intervalV₀)).hom =
          coneTargetComponent idI δI (𝟙 (Δ[1] : SSet.{u})) intervalV₀ := by
        have := coherentMarkedStraighteningTargetChange_inv_homEquiv_component idI δI
          intervalFlatOver intervalV₀
        rw [Adjunction.homEquiv_unit] at this
        exact this
      have hnat_eq : ∀ {x₁ x₂ : II.{u}} (hx : x₁ = x₂)
          {D₁ D₂ : MarkedSimplicialPresheafDiagram II.{u}} (α : D₁ ⟶ D₂)
          (h1 : D₁.value x₁ = D₁.value x₂),
          eqToHom h1 ≫ MarkedSimplicialPresheafDiagram.component α x₂ =
            MarkedSimplicialPresheafDiagram.component α x₁ ≫
              eqToHom (congrArg D₂.value hx) := by
        rintro x₁ _ rfl D₁ D₂ α h1; simp
      have hnat_eq_assoc : ∀ {x₁ x₂ : II.{u}} (hx : x₁ = x₂)
          {D₁ D₂ : MarkedSimplicialPresheafDiagram II.{u}} (α : D₁ ⟶ D₂)
          (h1 : D₁.value x₁ = D₁.value x₂)
          {Z : MarkedSSet.{u}} (f : D₂.value x₂ ⟶ Z),
          eqToHom h1 ≫ MarkedSimplicialPresheafDiagram.component α x₂ ≫ f =
            MarkedSimplicialPresheafDiagram.component α x₁ ≫
              eqToHom (congrArg D₂.value hx) ≫ f := by
        rintro x₁ _ rfl D₁ D₂ α h1 Z f; simp
      dsimp only [g, eDiag, F, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Iso.app_inv]
      simp only [MarkedSimplicialPresheafDiagram.component_comp, Category.assoc]
      rw [hnat_eq_assoc hδI_v₀, hnat_eq_assoc hδI_v₀, hnat_eq_assoc hδI_v₀, hnat_eq hδI_v₀]
      simp only [MarkedSSet.comp_hom, ← Category.assoc]
      rw [show (MarkedSimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.extendAdjunction δI).unit.app F) intervalV₀).hom ≫
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningTargetChange idI δI).inv.app intervalFlatOver) (δI.obj intervalV₀)).hom =
          coneTargetComponent idI δI (𝟙 (Δ[1] : SSet.{u})) intervalV₀ from h1]
      let c4_over : Over.mk (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge.{u}) ⟶ Over.mk diagEdge.{u} :=
        Over.homMk (𝟙 (Δ[1] : SSet.{u})) rfl
      rw [MarkedSimplicialPresheafDiagram.component_hom, straighteningLabelEqIso_inv_component,
        show (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningSourceChange diagEdge extL).inv.app intervalFlatOver)
          (δI.obj intervalV₀)).hom =
          SimplicialPresheafDiagram.component
            ((coherentStraighteningSourceChange diagEdge extL).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u}))))
            (δI.obj intervalV₀) from rfl,
        coherentStraighteningSourceChange_inv_component,
        show (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor extL).map eOver.hom) (δI.obj intervalV₀)).hom =
          SimplicialPresheafDiagram.component
            ((coherentStraighteningFunctor extL).map c4_over)
            (δI.obj intervalV₀) from rfl,
        coherentStraighteningFunctor_map_component]
      let hleg := congrArg (coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ ·) (Category.id_comp δI)
      have hc2_old : c2.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI)).obj (δI.obj intervalV₀)) =
          (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) δI).obj (δI.obj intervalV₀) :=
        congrArg (fun k ↦ k.obj (δI.obj intervalV₀)) (isoFromLeg_inr hleg)
      have hc2_vtx : c2.obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) (idI ≫ δI)) =
          coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) δI :=
        congrArg (fun k ↦ k.obj (coherentConeVertex _)) (isoFromLeg_inl hleg)
      have hc12_old : (c1 ≫ c2).obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀) =
          (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) δI).obj (δI.obj intervalV₀) :=
        (congrArg c2.obj (coneTargetMap_old idI δI (𝟙 _) intervalV₀)).trans hc2_old
      have hc12_vtx : (c1 ≫ c2).obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI) =
          coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) δI :=
        (congrArg c2.obj (coneTargetMap_vertex idI δI (𝟙 _))).trans hc2_vtx
      have hc3_old : c3.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) δI).obj (δI.obj intervalV₀)) =
          (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge.{u}) extL).obj (δI.obj intervalV₀) :=
        congrArg (fun k ↦ k.obj (δI.obj intervalV₀)) (coherentRelativeConeSourceChange_inv_base diagEdge extL (𝟙 _))
      have hc3_vtx : c3.obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) δI) =
          coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge.{u}) extL :=
        coherentRelativeConeSourceChange_inv_apex diagEdge extL (𝟙 _)
      have hc123_old : ((c1 ≫ c2) ≫ c3).obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀) =
          (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge.{u}) extL).obj (δI.obj intervalV₀) :=
        (congrArg c3.obj hc12_old).trans hc3_old
      have hc123_vtx : ((c1 ≫ c2) ≫ c3).obj (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI) =
          coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u}) ≫ diagEdge.{u}) extL :=
        (congrArg c3.obj hc12_vtx).trans hc3_vtx
      have hL_v0' : leftCone.obj ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀) =
          (coherentRelativeConeBase diagEdge extL).obj (δI.obj intervalV₀) := by
        rw [hδI_v₀]; exact hL_v0
      have h12 := homMap_comp (H := c1 ≫ c2) rfl
        (coneTargetMap_old idI δI (𝟙 _) intervalV₀) (coneTargetMap_vertex idI δI (𝟙 _))
        hc2_old hc2_vtx hc12_old hc12_vtx
      have h123 := homMap_comp (H := (c1 ≫ c2) ≫ c3) rfl
        hc12_old hc12_vtx hc3_old hc3_vtx hc123_old hc123_vtx
      have h1234 := homMap_comp (H := leftCone) rfl
        hc123_old hc123_vtx
        (congrArg (fun k ↦ k.obj (δI.obj intervalV₀)) (coherentRelativeConeMap_base c4_over.left (Over.w c4_over) extL))
        (coherentRelativeConeMap_apex extL c4_over.left (Over.w c4_over))
        hL_v0' hL_apex
      have h_step : (((coneTargetComponent idI δI (𝟙 (Δ[1] : SSet.{u})) intervalV₀ ≫
            homMap (coherentRelativeConeLabelEqIso (Over.hom intervalFlatOver.{u}).hom (Category.id_comp δI)).inv
              hc2_old hc2_vtx) ≫
            homMap (coherentRelativeConeSourceChange diagEdge extL (Over.mk (𝟙 (Δ[1] : SSet.{u}))).hom).inv
              hc3_old hc3_vtx) ≫
            homMap (coherentRelativeConeMap c4_over.left (Over.w c4_over) extL)
              (congrArg (fun k ↦ k.obj (δI.obj intervalV₀)) (coherentRelativeConeMap_base c4_over.left (Over.w c4_over) extL))
              (coherentRelativeConeMap_apex extL c4_over.left (Over.w c4_over))) =
            homMap leftCone hL_v0' hL_apex :=
        (congrArg (· ≫ homMap c4 _ _)
          ((congrArg (· ≫ homMap c3 hc3_old hc3_vtx) h12).trans h123)).trans h1234
      rw [h_step]
      simp only [homMap, Category.assoc, markedSSet_eqToHom_hom, eqToHom_trans]
    -- Compute `(s ≫ intervalFlatStraighteningV₀Iso.hom).hom` as a `homMap`!
    have hwFst : coherentRealization.map (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom) ≫
        extL ≫ SimplicialCategoryProduct.π₁ intervalCat intervalCat =
        coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
          coherentRealization.map intervalFlatOver.{u}.hom.hom ≫ idI := by
      dsimp only [extL, exteriorProductLabel]
      rw [SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
        ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
        tensorHom_fst]
      rfl
    let hw_diag : diagEdge.{u} ≫ (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom) = diagEdge.{u} := by
      change diagEdge ≫ (𝟙 _ ⊗ₘ 𝟙 _) = diagEdge
      rw [tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
    let rightCone : coherentRelativeCone diagEdge extL ⟶
        coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI :=
      coherentRelativeConeMap diagEdge hw_diag extL ≫
      generalConeMor (intervalFlatOver.{u}.hom.hom ⊗ₘ intervalFlatOver.{u}.hom.hom)
        intervalFlatOver.{u}.hom.hom extL idI (fst (Δ[1] : SSet.{u}) Δ[1])
        (SimplicialCategoryProduct.π₁ intervalCat intervalCat) hwFst
    have hR_v0 : rightCone.obj ((coherentRelativeConeBase diagEdge extL).obj p00) =
        (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj intervalV₀ := by
      dsimp only [rightCone]
      change (generalConeMor _ _ _ _ _ _ hwFst).obj
        ((coherentRelativeConeBase diagEdge extL ≫ coherentRelativeConeMap diagEdge hw_diag extL).obj p00) = _
      rw [coherentRelativeConeMap_base]
      change (coherentRelativeConeBase _ extL ≫ generalConeMor _ _ _ _ _ _ hwFst).obj p00 = _
      rw [generalConeMor_base]; rfl
    have hR_apex : rightCone.obj (coherentRelativeConeApex diagEdge extL) =
        coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u})) idI := by
      dsimp only [rightCone]
      exact (congrArg (generalConeMor _ _ _ _ _ _ hwFst).obj
        (coherentRelativeConeMap_apex extL diagEdge hw_diag)).trans
        (generalConeMor_apex _ _ _ _ _ _ hwFst)
    have hs_hom : (s ≫ intervalFlatStraighteningV₀Iso.{u}.hom).hom =
        homMap rightCone hR_v0 hR_apex := by
      have hs1 : (s ≫ intervalFlatStraighteningV₀Iso.{u}.hom).hom =
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor extL).map (diagToTriSigma1 ≫ triSigma1ToSquare)) p00).hom ≫
          SimplicialPresheafDiagram.component
            (straighteningProdFirstCoord idI idI intervalFlatOver intervalFlatOver).hom p00 := by
        dsimp only [s, e00]
        rw [MarkedSimplicialPresheafDiagram.component_comp, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
          MarkedSSet.comp_hom, MarkedSSet.comp_hom, Category.assoc, Category.assoc, Category.assoc]
        congr 1
        change (MarkedSimplicialPresheafDiagram.component
            (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00).hom ≫
          ((intervalFlatStraighteningV₀Iso.{u}.inv.hom ⊗ₘ intervalFlatStraighteningV₀Iso.{u}.inv.hom) ≫
            (MarkedSSet.flatTensorIso _ _).inv.hom ≫ fst _ _ ≫ intervalFlatStraighteningV₀Iso.{u}.hom.hom) = _
        have hproj : (intervalFlatStraighteningV₀Iso.{u}.inv.hom ⊗ₘ intervalFlatStraighteningV₀Iso.{u}.inv.hom) ≫
            (MarkedSSet.flatTensorIso _ _).inv.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] ≫
              intervalFlatStraighteningV₀Iso.{u}.hom.hom = fst _ _ := by
          change (intervalFlatStraighteningV₀Iso.{u}.inv.hom ⊗ₘ intervalFlatStraighteningV₀Iso.{u}.inv.hom) ≫
            (𝟙 _ ≫ fst _ _ ≫ intervalFlatStraighteningV₀Iso.{u}.hom.hom) = fst _ _
          rw [Category.id_comp, ← Category.assoc, tensorHom_fst, Category.assoc,
            ← MarkedSSet.comp_hom, Iso.inv_hom_id, MarkedSSet.id_hom, Category.comp_id]
        rw [hproj]
        exact productComparison_component_fst idI idI intervalFlatOver intervalFlatOver p00
      have hfirst := straighteningProdFirstCoord_component_eq_homMap idI idI intervalFlatOver intervalFlatOver p00
      rw [hs1, hfirst]
      have hdiag_hom : (diagToTriSigma1.{u} ≫ triSigma1ToSquare.{u}).left.hom = diagEdge.{u} := by
        change stdSimplex.δ (1 : Fin 3) ≫ triSigma1 ≫ 𝟙 _ = diagEdge
        rw [Category.comp_id, δ1_triSigma1]
      have hmap : (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor extL).map (diagToTriSigma1 ≫ triSigma1ToSquare)) p00).hom =
          homMap (coherentRelativeConeMap diagEdge hw_diag extL)
            (congrArg (fun t ↦ t.obj p00) (coherentRelativeConeMap_base diagEdge hw_diag extL))
            (coherentRelativeConeMap_apex extL diagEdge hw_diag) := by
        let f1 : Over.mk diagEdge ⟶ Over.mk squareFlatOver.{u}.hom.hom :=
          Over.homMk (diagToTriSigma1.{u} ≫ triSigma1ToSquare.{u}).left.hom
            (congrArg MarkedSSet.Hom.hom (Over.w (diagToTriSigma1 ≫ triSigma1ToSquare)))
        let f2 : Over.mk diagEdge ⟶ Over.mk squareFlatOver.{u}.hom.hom :=
          Over.homMk diagEdge hw_diag
        have heq_f : f1 = f2 := Over.OverMorphism.ext hdiag_hom
        change SimplicialPresheafDiagram.component ((coherentStraighteningFunctor extL).map f1) p00 = _
        rw [heq_f]
        exact coherentStraighteningFunctor_map_component extL f2 p00
      rw [hmap]
      exact homMap_comp (H := rightCone) rfl _ _ _ _ hR_v0 hR_apex
    -- Finally, `leftCone ≫ rightCone = 𝟙 (coherentRelativeCone (𝟙 Δ[1]) idI)`!
    have hLR : leftCone ≫ rightCone = 𝟙 (coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI) := by
      apply pushout.hom_ext
      · change (coneFree (𝟙 (Δ[1] : SSet.{u})) idI ≫ leftCone) ≫ rightCone = _
        rw [hL_inl]
        dsimp only [rightCone]
        rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc,
          generalConeMor_inl, ← coherentRealization.map_comp_assoc]
        have hJ : simplicialJoinBifunctor.map (diagEdge.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (fst (Δ[1] : SSet.{u}) Δ[1] ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
            𝟙 _ := by
          rw [← simplicialJoinBifunctor.map_comp]
          have : (diagEdge.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (fst (Δ[1] : SSet.{u}) Δ[1] ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := by
            ext1
            · exact lift_fst _ _
            · exact Category.id_comp _
          rw [this, simplicialJoinBifunctor.map_id]
        rw [hJ, coherentRealization.map_id, Category.id_comp]
        exact (Category.comp_id _).symm
      · change (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI ≫ leftCone) ≫ rightCone = _
        rw [hL_base, Category.assoc]
        dsimp only [rightCone]
        rw [← Category.assoc (coherentRelativeConeBase _ _), coherentRelativeConeMap_base,
          generalConeMor_base, ← Category.assoc, hδI_π₁, Category.id_comp]
        exact (Category.comp_id _).symm
    rw [MarkedSSet.comp_hom, hg_hom, hs_hom]
    have := homMap_comp (H := 𝟙 (coherentRelativeCone (𝟙 (Δ[1] : SSet.{u})) idI)) hLR
      hL_v0 hL_apex hR_v0 hR_apex rfl rfl
    exact this.trans (by simp [homMap]; rfl)
  -- Conclude `IsIso s`!
  have : IsIso (g ≫ s ≫ intervalFlatStraighteningV₀Iso.{u}.hom) := by
    rw [hgs]; infer_instance
  have : IsIso (s ≫ intervalFlatStraighteningV₀Iso.{u}.hom) :=
    IsIso.of_isIso_comp_left g (s ≫ intervalFlatStraighteningV₀Iso.{u}.hom)
  exact IsIso.of_isIso_comp_right s intervalFlatStraighteningV₀Iso.{u}.hom

private theorem joinedOrdinal_restrict_aux {m n : ℕ} {X S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : X ⟶ S) (φ : coherentRealization.{u}.obj S ⟶ B)
    (a : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    cosimplicialThickening.{u}.map (AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋0⦌)) ≫
      straighteningJoinedOrdinalSimplex p φ f =
      straighteningJoinedOrdinalSimplex p φ (stdSimplex.map a ≫ f) := by
  unfold straighteningJoinedOrdinalSimplex
  rw [← Category.assoc, coherentRealizationStdSimplexIso.inv.naturality, Category.assoc]
  change _ ≫ coherentRealization.map (stdSimplex.map (AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋0⦌))) ≫ _ = _
  rw [straighteningJoinedSimplex_restrict]
  rfl

private theorem joinedOrdinal_vertex_zero_aux {X S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : X ⟶ S) (φ : coherentRealization.{u}.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ X) :
    (straighteningJoinedOrdinalSimplex p φ s).obj (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) =
      (coherentRelativeConeBase p φ).obj (straighteningLabel p φ (SSet.yonedaEquiv s)) := by
  have h := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ coherentRelativeCone p φ ↦
      F.obj (triangleOrdinalVertex 0)) (joinedOrdinal_restrict_aux p φ (SimplexCategory.σ (0 : Fin 1)) s)
  change (straighteningJoinedOrdinalSimplex p φ s).obj ⟨⟨0⟩⟩ =
    (straighteningJoinedSimplex p φ (stdSimplex.σ 0 ≫ s)).obj (coherentTriangleVertex 0) at h
  rw [h, straighteningJoinedEdge_obj_source, straighteningEdgeLabel_degenerate]

private theorem joinedOrdinal_vertex_last_aux {X S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : X ⟶ S) (φ : coherentRealization.{u}.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ X) :
    (straighteningJoinedOrdinalSimplex p φ s).obj (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) =
      coherentRelativeConeApex p φ := by
  have h := congrArg (fun F : cosimplicialThickening.{u}.obj ⦋2⦌ ⟶ coherentRelativeCone p φ ↦
      F.obj (triangleOrdinalVertex 2)) (joinedOrdinal_restrict_aux p φ (SimplexCategory.σ (0 : Fin 1)) s)
  change (straighteningJoinedOrdinalSimplex p φ s).obj ⟨⟨1⟩⟩ =
    (straighteningJoinedSimplex p φ (stdSimplex.σ 0 ≫ s)).obj (coherentTriangleVertex 2) at h
  rw [h, straighteningJoinedEdge_obj_target]

/-- The source vertex of `straighteningJoinedEdge p φ f` is `straighteningJoinedVertex p φ (δ 1 ≫ f)`. -/
private theorem straighteningJoinedEdge_source_eq_joinedVertex
    {X S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : X ⟶ S) (φ : coherentRealization.{u}.obj S ⟶ B) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ straighteningJoinedEdge p φ f =
      straighteningJoinedVertex p φ (stdSimplex.δ (1 : Fin 2) ≫ f) := by
  rw [straighteningJoinedEdge_source]
  let a : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (1 : Fin 2)
  let j : ⦋1⦌ ⟶ ⦋2⦌ := AugmentedSimplexCategory.tensorHomOf a (𝟙 ⦋0⦌)
  have hj_ord : cosimplicialThickening.{u}.map j ≫ straighteningJoinedOrdinalSimplex p φ f =
      straighteningJoinedOrdinalSimplex p φ (stdSimplex.δ (1 : Fin 2) ≫ f) :=
    joinedOrdinal_restrict_aux p φ a f
  have hpath : thickeningVertexOfPath (thickeningEndpointPath (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))).as
        (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))).as (by decide) :
        (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩) ≫
      homMap (cosimplicialThickening.{u}.map j)
        (show (cosimplicialThickening.{u}.map j).obj ⟨⟨0⟩⟩ = triangleOrdinalVertex 0 from rfl)
        (show (cosimplicialThickening.{u}.map j).obj ⟨⟨1⟩⟩ = triangleOrdinalVertex 2 from rfl) =
      thickeningVertexOfPath (thickeningEndpointPath (triangleOrdinalVertex.{u} 0).as
        (triangleOrdinalVertex.{u} 2).as (by decide) :
        triangleOrdinalVertex.{u} 0 ⟶ triangleOrdinalVertex.{u} 2) := by
    simp only [homMap, eqToHom_refl, Category.comp_id]
    change thickeningVertexOfPath _ ≫ (SimplicialThickening.functor j.toOrderHom.uliftMap).map _ _ = _
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    simp only [thickeningVertexOfPath, Equiv.apply_symm_apply]
    apply ComposableArrows.ext₀
    apply SimplicialThickening.Path.ext
    change j.toOrderHom.uliftMap '' ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 2))) = {⟨0⟩, ⟨2⟩}
    have hj0 : j.toOrderHom.uliftMap ⟨0⟩ = ⟨0⟩ := congrArg ULift.up (by decide : j.toOrderHom 0 = 0)
    have hj1 : j.toOrderHom.uliftMap ⟨1⟩ = ⟨2⟩ := congrArg ULift.up (by decide : j.toOrderHom 1 = 2)
    rw [Set.image_insert_eq, Set.image_singleton, hj0, hj1]
  have hc := homMap_comp hj_ord
    (show (cosimplicialThickening.{u}.map j).obj ⟨⟨0⟩⟩ = triangleOrdinalVertex 0 from rfl)
    (show (cosimplicialThickening.{u}.map j).obj ⟨⟨1⟩⟩ = triangleOrdinalVertex 2 from rfl)
    (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f)
    (joinedOrdinal_vertex_zero_aux p φ (stdSimplex.δ (1 : Fin 2) ≫ f))
    (joinedOrdinal_vertex_last_aux p φ (stdSimplex.δ (1 : Fin 2) ≫ f))
  unfold straighteningJoinedVertex
  rw [← hpath, Category.assoc]
  exact congrArg (thickeningVertexOfPath _ ≫ ·) hc

/-- For `j : Fin 2`, the straightening at `v₀` of `Δ[0]♭` over `Δ[1]` via `stdSimplex.δ j` is
isomorphic to `Δ[0]♭`, and the inclusion into `St⁺_{idI}(Δ[1]♭)(v₀) ≅ Δ[1]♭` corresponds to
`stdSimplex.δ j : Δ[0]♭ ⟶ Δ[1]♭`. -/
private theorem pointOverInterval_v₀_iso (j : Fin 2) :
    let Pj : MarkedSSetOver (Δ[1] : SSet.{u}) :=
      MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) (stdSimplex.δ j)
    let incl : Pj ⟶ intervalFlatOver.{u} :=
      Over.homMk (MarkedSSet.flat.map (stdSimplex.δ j)) (MarkedSSet.hom_ext (Category.comp_id _))
    ∃ e : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ≅
        ((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₀,
      e.hom ≫ MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₀ ≫
        intervalFlatStraighteningV₀Iso.{u}.inv =
      MarkedSSet.flat.map (stdSimplex.δ j) := by
  intro Pj incl
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  -- Identify `((St⁺_{idI}(Pj)).value v₀) ≅ (v₀ ⟶[SSet] label j)♯ ⊗ Δ[0]♭` via `coherentMarkedStraighteningPointIso`,
  -- which is terminal (`≅ Δ[0]♭`)!
  let xj : intervalCat.{u} :=
    (coherentRealization.map (stdSimplex.δ j) ≫ idI).obj straighteningPointObject
  have hxj_vertex : xj =
      vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv (stdSimplex.δ j)) := by
    dsimp only [xj, straighteningPointObject, idI]
    change (coherentRealization.map (stdSimplex.δ j)).obj
      (vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) = _
    rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hT_hom : IsTerminal (intervalV₀.{u} ⟶[SSet.{u}] xj) :=
    isTerminal_intervalCat_hom intervalV₀ xj (Or.inl rfl)
  let ePt := (MarkedSimplicialPresheafDiagram.evaluateAt intervalV₀).mapIso
    (coherentMarkedStraighteningPointIso idI (stdSimplex.δ j))
  -- `ePt.hom : St⁺(Pj)(v₀) ≅ (v₀ ⟶ xj)♯ ⊗ Δ[0]♭`.
  have hT_obj : IsTerminal (((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₀).obj := by
    have hT_prod : IsTerminal ((intervalV₀.{u} ⟶[SSet.{u}] xj) ⊗ (Δ[0] : SSet.{u})) :=
      isTerminal_tensor hT_hom stdSimplex.isTerminalObj₀
    exact IsTerminal.ofIso hT_prod (MarkedSSet.forget.mapIso ePt).symm
  -- Since `St⁺(Pj)(v₀)` has terminal underlying `SSet`, it is isomorphic to `Δ[0]♭`!
  let eObj : (Δ[0] : SSet.{u}) ≅
      (((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₀).obj :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso hT_obj
  let e : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ≅
      ((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₀ :=
    { hom := ⟨eObj.hom, fun {a} ⟨v, hv⟩ ↦ by
        rw [← hv, SSet.const_comp]
        exact (((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₀).const_mem _⟩
      inv := ⟨eObj.inv, fun {a} _ ↦ ⟨SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
      hom_inv_id := MarkedSSet.hom_ext eObj.hom_inv_id
      inv_hom_id := MarkedSSet.hom_ext eObj.inv_hom_id }
  refine ⟨e, ?_⟩
  apply MarkedSSet.hom_ext
  apply (Iso.cancel_iso_hom_right _ _ intervalStraighteningV₀ObjIso.{u}).1
  have hcomp_eq : e.hom.hom ≫
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₀).hom ≫
      intervalFlatStraighteningV₀Iso.{u}.inv.hom ≫ intervalStraighteningV₀ObjIso.{u}.hom =
      e.hom.hom ≫
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₀).hom := by
    have hinv : intervalFlatStraighteningV₀Iso.{u}.inv.hom ≫ intervalStraighteningV₀ObjIso.{u}.hom =
        𝟙 _ :=
      congrArg MarkedSSet.Hom.hom intervalFlatStraighteningV₀Iso.{u}.inv_hom_id
    rw [hinv, Category.comp_id]
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, Category.assoc, Category.assoc, hcomp_eq]
  change eObj.hom ≫ (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₀).hom =
    stdSimplex.δ j ≫ intervalStraighteningV₀ObjIso.{u}.hom
  rcases hj with rfl | rfl
  · -- `j = 0`: `stdSimplex.δ 0` is vertex `1` (`intervalV₁`)!
    have hxj : xj = intervalV₁ := by
      rw [hxj_vertex]; dsimp only [intervalV₁]
      congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      fin_cases i; rfl
    -- Factor `incl` via the action from `v₁` to `v₀`!
    have hT1 : IsTerminal (((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₁).obj := by
      have hT_v1 : IsTerminal (intervalV₁.{u} ⟶[SSet.{u}] xj) :=
        isTerminal_intervalCat_hom intervalV₁ xj (Or.inr hxj)
      let e1 := (MarkedSimplicialPresheafDiagram.evaluateAt intervalV₁).mapIso
        (coherentMarkedStraighteningPointIso idI (stdSimplex.δ (0 : Fin 2)))
      exact IsTerminal.ofIso (isTerminal_tensor hT_v1 stdSimplex.isTerminalObj₀)
        (MarkedSSet.forget.mapIso e1).symm
    let D0 := (coherentMarkedStraighteningFunctor idI.{u}).obj Pj
    let h01 := isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)
    have hAct : lift (h01.from Δ[0]) (hT1.from Δ[0]) ≫ D0.diagram.presheaf.action intervalV₀ intervalV₁ =
        eObj.hom := hT_obj.hom_ext _ _
    have hnat := ((coherentMarkedStraighteningFunctor idI.{u}).map incl).hom.action_naturality
      intervalV₀ intervalV₁
    rw [← hAct, Category.assoc]
    change lift (h01.from Δ[0]) (hT1.from Δ[0]) ≫
      D0.diagram.presheaf.action intervalV₀ intervalV₁ ≫
        SimplicialPresheaf.Transformation.mapValue ((coherentMarkedStraighteningFunctor idI.{u}).map incl).hom intervalV₀ = _
    rw [hnat]
    have hcomp_lift : lift (h01.from (Δ[0] : SSet.{u})) (hT1.from Δ[0]) ≫
        ((intervalV₀.{u} ⟶[SSet.{u}] intervalV₁.{u}) ◁
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₁).hom) =
        lift (h01.from Δ[0]) (hT1.from Δ[0] ≫
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₁).hom) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [← Category.assoc]
    change (lift (h01.from Δ[0]) (hT1.from Δ[0]) ≫
        ((intervalV₀.{u} ⟶[SSet.{u}] intervalV₁.{u}) ◁
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₁).hom)) ≫ _ = _
    rw [hcomp_lift]
    have hV1_eq : hT1.from Δ[0] ≫
        (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₁).hom =
        isTerminal_intervalStraightening_v₁.from Δ[0] :=
      isTerminal_intervalStraightening_v₁.hom_ext _ _
    rw [hV1_eq]
    exact intervalStraightening_action_eq_deltaZero
  · -- `j = 1`: `stdSimplex.δ 1` is vertex `0` (`intervalV₀`), use `straighteningJoinedVertex`!
    have hxj : xj = intervalV₀ := by
      rw [hxj_vertex]; dsimp only [intervalV₀]
      congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      fin_cases i; rfl
    have hlab : straighteningLabel (stdSimplex.δ (1 : Fin 2)) idI
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = intervalV₀ := by
      change vertex coherentRealization coherentRealizationObjectsIso
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2))) = intervalV₀
      rw [Category.id_comp]
      exact hxj_vertex.symm.trans hxj
    let v : (Δ[0] : SSet.{u}) ⟶
        (((coherentMarkedStraighteningFunctor idI.{u}).obj Pj).value intervalV₀).obj :=
      straighteningJoinedVertex (stdSimplex.δ (1 : Fin 2)) idI (𝟙 (Δ[0] : SSet.{u})) ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (stdSimplex.δ (1 : Fin 2)) idI).value hlab)
    have hv : eObj.hom = v := hT_obj.hom_ext _ _
    rw [hv]
    have hlab_id : straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) = intervalV₀ := by
      change vertex coherentRealization coherentRealizationObjectsIso
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}))) = intervalV₀
      rw [Category.comp_id]
      exact hxj_vertex.symm.trans hxj
    have hlab_eq : straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) =
        straighteningLabel (stdSimplex.δ (1 : Fin 2)) idI (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
      hlab_id.trans hlab.symm
    -- `v` maps under `St⁺(incl)` to `straighteningJoinedVertex (𝟙 Δ[1]) idI (stdSimplex.δ 1)`!
    have hnat_v : v ≫ (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor idI.{u}).map incl) intervalV₀).hom =
        straighteningJoinedVertex (𝟙 (Δ[1] : SSet.{u})) idI (stdSimplex.δ (1 : Fin 2)) ≫
          eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hlab_id) := by
      let f_over : Over.mk (stdSimplex.δ (1 : Fin 2)) ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
        Over.homMk (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _)
      have hsrc :
          straighteningJoinedVertex (stdSimplex.δ (1 : Fin 2)) idI (𝟙 (Δ[0] : SSet.{u})) ≫
            SimplicialPresheafDiagram.component
              ((coherentStraighteningFunctor idI).map f_over)
              (straighteningLabel (stdSimplex.δ (1 : Fin 2)) idI (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) =
          straighteningJoinedVertex (𝟙 (Δ[1] : SSet.{u})) idI (stdSimplex.δ (1 : Fin 2)) ≫
            eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hlab_eq) := by
        rw [coherentStraighteningFunctor_map_component]
        unfold straighteningJoinedVertex
        rw [Category.assoc]
        have hcomp_ord :
            straighteningJoinedOrdinalSimplex (stdSimplex.δ (1 : Fin 2)) idI (𝟙 (Δ[0] : SSet.{u})) ≫
              coherentRelativeConeMap (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) idI =
            straighteningJoinedOrdinalSimplex (𝟙 (Δ[1] : SSet.{u})) idI (stdSimplex.δ (1 : Fin 2)) := by
          dsimp only [straighteningJoinedOrdinalSimplex, straighteningJoinedSimplex]
          rw [Category.assoc, Category.assoc, coherentRelativeConeMap_coneLeg,
            ← coherentRealization.map_comp_assoc]
          congr 3
          rw [Category.assoc, ← simplicialJoinBifunctor.map_comp]
          congr 2
        let z0 := straighteningLabel (stdSimplex.δ (1 : Fin 2)) idI (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
        have h12 := homMap_comp hcomp_ord
          (joinedOrdinal_vertex_zero_aux (stdSimplex.δ (1 : Fin 2)) idI (𝟙 (Δ[0] : SSet.{u})))
          (joinedOrdinal_vertex_last_aux (stdSimplex.δ (1 : Fin 2)) idI (𝟙 (Δ[0] : SSet.{u})))
          (congrArg (fun t ↦ t.obj z0) (coherentRelativeConeMap_base (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) idI))
          (coherentRelativeConeMap_apex idI (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _))
          ((joinedOrdinal_vertex_zero_aux (𝟙 (Δ[1] : SSet.{u})) idI (stdSimplex.δ (1 : Fin 2))).trans
            (congrArg (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj hlab_eq))
          (joinedOrdinal_vertex_last_aux (𝟙 (Δ[1] : SSet.{u})) idI (stdSimplex.δ (1 : Fin 2)))
        change thickeningVertexOfPath _ ≫
          (homMap (straighteningJoinedOrdinalSimplex (stdSimplex.δ (1 : Fin 2)) idI (𝟙 (Δ[0] : SSet.{u}))) _ _ ≫
            homMap (coherentRelativeConeMap (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) idI) _ _) = _
        rw [h12]
        simp only [homMap, Category.assoc, eqToHom_trans]
      dsimp only [v]
      have hcast : ∀ {a b : intervalCat.{u}} (h : a = b),
          eqToHom (congrArg (coherentStraighteningPresheaf (stdSimplex.δ (1 : Fin 2)) idI).value h) ≫
            (MarkedSimplicialPresheafDiagram.component
              ((coherentMarkedStraighteningFunctor idI.{u}).map incl) b).hom =
          (MarkedSimplicialPresheafDiagram.component
              ((coherentMarkedStraighteningFunctor idI.{u}).map incl) a).hom ≫
            eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value h) := by
        intro a b h; subst h; simp
      rw [Category.assoc, hcast hlab, ← Category.assoc]
      change (straighteningJoinedVertex (stdSimplex.δ (1 : Fin 2)) idI (𝟙 _) ≫
        SimplicialPresheafDiagram.component ((coherentStraighteningFunctor idI).map f_over) _) ≫ _ = _
      rw [hsrc, Category.assoc, eqToHom_trans]
    rw [hnat_v, intervalStraighteningV₀ObjIso_hom_eq_joinedEdge, ← Category.assoc,
      straighteningJoinedEdge_source_eq_joinedVertex]
    have hv_id : ∀ {s₁ s₂ : (Δ[0] : SSet.{u}) ⟶ Δ[1]} (hs : s₁ = s₂)
        (h1 : straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI (SSet.yonedaEquiv s₁) = intervalV₀)
        (h2 : straighteningLabel (𝟙 (Δ[1] : SSet.{u})) idI (SSet.yonedaEquiv s₂) = intervalV₀),
        straighteningJoinedVertex (𝟙 (Δ[1] : SSet.{u})) idI s₁ ≫
          eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value h1) =
        straighteningJoinedVertex (𝟙 (Δ[1] : SSet.{u})) idI s₂ ≫
          eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value h2) := by
      rintro s₁ _ rfl h1 h2; rfl
    exact hv_id (Category.comp_id _).symm hlab_id (by rw [Category.comp_id]; exact hlab_id)

/-- Helper for `isIso_horn21_comparison`: if a flat marked object `X♭ ⟶ Δ[1] ⊗ Δ[1]` is
isomorphic to an exterior product `M × M'` for which the product comparison is an isomorphism
and both factors agree with `St⁺_{idI}(·)(v₀)`, then `St⁺(X♭)(p00) ≅ X♭` compatibly with
the comparison map into `Δ[1] ⊗ Δ[1]`. -/
private theorem horn21_corner_iso {X : SSet.{u}} {q : X ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (mSq : MarkedSSetOver.mk (MarkedSSet.flat.obj X) q ⟶ squareFlatOver.{u})
    (hmSq : mSq.left.hom = q)
    (M M' : MarkedSSetOver (Δ[1] : SSet.{u}))
    (jM : M ⟶ intervalFlatOver.{u}) (jM' : M' ⟶ intervalFlatOver.{u})
    (eProd : MarkedSSetOver.mk (MarkedSSet.flat.obj X) q ≅ (MarkedSSet.exteriorProduct M').obj M)
    (heProd : eProd.hom ≫ (MarkedSSet.exteriorProduct M').map jM ≫
        (markedExteriorProductRightFunctor intervalFlatOver.{u}).map jM' = mSq)
    (hCompIso : IsIso (coherentMarkedStraighteningProductComparison idI idI M M'))
    (eM : MarkedSSet.flat.obj M.left.obj ≅ ((coherentMarkedStraighteningFunctor idI).obj M).value intervalV₀)
    (heM : eM.hom ≫ MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor idI).map jM) intervalV₀ ≫
        intervalFlatStraighteningV₀Iso.{u}.inv = MarkedSSet.flat.map jM.left.hom)
    (eM' : MarkedSSet.flat.obj M'.left.obj ≅ ((coherentMarkedStraighteningFunctor idI).obj M').value intervalV₀)
    (heM' : eM'.hom ≫ MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor idI).map jM') intervalV₀ ≫
        intervalFlatStraighteningV₀Iso.{u}.inv = MarkedSSet.flat.map jM'.left.hom)
    (eX : MarkedSSet.flat.obj X ≅ MarkedSSet.flat.obj M.left.obj ⊗ MarkedSSet.flat.obj M'.left.obj)
    (heX : eX.hom.hom = eProd.hom.left.hom) :
    let extL := exteriorProductLabel idI.{u} idI.{u}
    let G := coherentMarkedStraighteningFunctor extL ⋙ MarkedSimplicialPresheafDiagram.evaluateAt p00
    let e00 : MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
        ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ ⊗
          ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ :=
      MarkedSSet.flatTensorIso _ _ ≪≫
        (intervalFlatStraighteningV₀Iso.{u} ⊗ᵢ intervalFlatStraighteningV₀Iso.{u})
    ∃ e : G.obj (MarkedSSetOver.mk (MarkedSSet.flat.obj X) q) ≅ MarkedSSet.flat.obj X,
      e.hom ≫ MarkedSSet.flat.map q =
        G.map mSq ≫
          MarkedSimplicialPresheafDiagram.component
            (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
          e00.inv := by
  intro extL G e00
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI M M') p00) :=
    (MarkedSimplicialPresheafDiagram.evaluateAt p00).map_isIso _
  let e : G.obj (MarkedSSetOver.mk (MarkedSSet.flat.obj X) q) ≅ MarkedSSet.flat.obj X :=
    G.mapIso eProd ≪≫
    asIso (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI M M') p00) ≪≫
    (eM.symm ⊗ᵢ eM'.symm) ≪≫ eX.symm
  refine ⟨e, ?_⟩
  have hnat : G.map eProd.hom ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI M M') p00 ≫
      (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor idI).map jM) intervalV₀ ⊗ₘ
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor idI).map jM') intervalV₀) =
      G.map mSq ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 := by
    have hMapR : (markedExteriorProductRightFunctor intervalFlatOver.{u}).map jM' =
        markedExteriorProductMapRight intervalFlatOver.{u} jM' :=
      Over.OverMorphism.ext (MarkedSSet.hom_ext rfl)
    have hnl := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k p00)
      (coherentMarkedStraighteningProductComparison_natural_left idI idI jM M')
    have hnr := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k p00)
      (coherentMarkedStraighteningProductComparison_natural_right idI idI intervalFlatOver jM')
    rw [MarkedSimplicialPresheafDiagram.component_comp, MarkedSimplicialPresheafDiagram.component_comp] at hnl hnr
    rw [← heProd, hMapR, G.map_comp, G.map_comp, Category.assoc, Category.assoc]
    congr 1
    change _ = G.map ((MarkedSSet.exteriorProduct M').map jM) ≫
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor extL).map (markedExteriorProductMapRight intervalFlatOver jM')) p00 ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00)
    rw [hnr, ← Category.assoc]
    change _ = (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor extL).map ((MarkedSSet.exteriorProduct M').map jM)) p00 ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver M') p00) ≫ _
    rw [hnl, Category.assoc]
    congr 1
  have hq_eq : eX.hom ≫ (MarkedSSet.flat.map jM.left.hom ⊗ₘ MarkedSSet.flat.map jM'.left.hom) ≫
      (MarkedSSet.flatTensorIso _ _).inv = MarkedSSet.flat.map q := by
    apply MarkedSSet.hom_ext
    change eX.hom.hom ≫ (jM.left.hom ⊗ₘ jM'.left.hom) ≫ 𝟙 _ = q
    rw [Category.comp_id, heX]
    have hw := congrArg (fun k : _ ⟶ squareFlatOver.{u} ↦ k.left.hom) heProd
    rw [hmSq] at hw
    exact hw
  have hRHS : e.inv ≫ G.map mSq ≫
      MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
      e00.inv = MarkedSSet.flat.map q := by
    rw [← Category.assoc (G.map mSq), ← hnat]
    dsimp only [e, e00, Iso.trans_inv, Iso.symm_inv, asIso_inv, tensorIso_inv]
    simp only [Category.assoc, G.mapIso_inv]
    rw [← Category.assoc (G.map eProd.inv), ← G.map_comp, Iso.inv_hom_id, G.map_id,
      Category.id_comp, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc (eM.hom ⊗ₘ eM'.hom),
      MonoidalCategory.tensorHom_comp_tensorHom,
      ← Category.assoc _ (intervalFlatStraighteningV₀Iso.{u}.inv ⊗ₘ intervalFlatStraighteningV₀Iso.{u}.inv),
      MonoidalCategory.tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc, heM, heM']
    exact hq_eq
  rw [← hRHS, Iso.hom_inv_id_assoc]

/-- For `isFirst = true` (`triSigma1`) or `isFirst = false` (`triSigma2`), the inner horn
`Λ[2, 1]♭ ↪ Δ[2]♭` over `Δ[1] ⊗ Δ[1]` maps isomorphically under `St⁺_{idI ⊠ idI}(·)(p00)`
onto `Λ[2, 1]♭` (compatible with the comparison to `Δ[1] ⊗ Δ[1]`). -/
private theorem isIso_horn21_comparison (isFirst : Bool)
    (σ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (hσ : σ = if isFirst then triSigma1 else triSigma2)
    (inc : MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ ⟶ squareFlatOver.{u})
    (hinc : inc.left.hom = σ) :
    let hornOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
      MarkedSSetOver.mk (MarkedSSet.flat.obj (horn.{u} 2 1).toSSet) ((horn 2 1).ι ≫ σ)
    let hornToSigma : hornOver ⟶ MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ :=
      Over.homMk (MarkedSSet.flat.map (horn 2 1).ι) (MarkedSSet.hom_ext rfl)
    let e00 : MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
        ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ ⊗
          ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ :=
      MarkedSSet.flatTensorIso _ _ ≪≫
        (intervalFlatStraighteningV₀Iso.{u} ⊗ᵢ intervalFlatStraighteningV₀Iso.{u})
    ∃ eH : ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj hornOver).value p00 ≅
        MarkedSSet.flat.obj (horn.{u} 2 1).toSSet,
      eH.hom ≫ MarkedSSet.flat.map ((horn 2 1).ι ≫ σ) =
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
            (hornToSigma ≫ inc) ≫
            coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
        e00.inv := by
  intro hornOver hornToSigma e00
  let extL := exteriorProductLabel idI.{u} idI.{u}
  let G := coherentMarkedStraighteningFunctor extL ⋙ MarkedSimplicialPresheafDiagram.evaluateAt p00
  let P0 : MarkedSSetOver (Δ[1] : SSet.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) (stdSimplex.δ (1 : Fin 2))
  let P1 : MarkedSSetOver (Δ[1] : SSet.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) (stdSimplex.δ (0 : Fin 2))
  let inc0 : P0 ⟶ intervalFlatOver.{u} :=
    Over.homMk (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _))
  let inc1 : P1 ⟶ intervalFlatOver.{u} :=
    Over.homMk (MarkedSSet.flat.map (stdSimplex.δ (0 : Fin 2))) (MarkedSSet.hom_ext (Category.comp_id _))
  obtain ⟨eP0, heP0⟩ := pointOverInterval_v₀_iso.{u} (1 : Fin 2)
  obtain ⟨eP1, heP1⟩ := pointOverInterval_v₀_iso.{u} (0 : Fin 2)
  let i2 : (Δ[1] : SSet.{u}) ⟶ (horn.{u} 2 1).toSSet :=
    Subcomplex.lift (stdSimplex.δ (2 : Fin 3)) (by
      rw [SSet.horn_eq_iSup, SSet.stdSimplex.range_δ]
      exact le_iSup_of_le ⟨2, by decide⟩ le_rfl)
  let i0 : (Δ[1] : SSet.{u}) ⟶ (horn.{u} 2 1).toSSet :=
    Subcomplex.lift (stdSimplex.δ (0 : Fin 3)) (by
      rw [SSet.horn_eq_iSup, SSet.stdSimplex.range_δ]
      exact le_iSup_of_le ⟨0, by decide⟩ le_rfl)
  have hpoHornFlat : IsPushout (MarkedSSet.flat.map (stdSimplex.δ (0 : Fin 2)))
      (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 2)))
      (MarkedSSet.flat.map i2) (MarkedSSet.flat.map i0) :=
    isPushout_horn21_sset.map MarkedSSet.flat
  let vMap : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ
  let e1Map : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := stdSimplex.δ (2 : Fin 3) ≫ σ
  let e2Map : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := stdSimplex.δ (0 : Fin 3) ≫ σ
  let VOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) vMap
  let E1Over : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) e1Map
  let E2Over : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) e2Map
  let f1 : VOver ⟶ E1Over := Over.homMk (MarkedSSet.flat.map (stdSimplex.δ (0 : Fin 2)))
    (MarkedSSet.hom_ext rfl)
  let f2 : VOver ⟶ E2Over := Over.homMk (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 2)))
    (MarkedSSet.hom_ext (by
      change (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ σ =
        (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫ σ
      congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl))
  let g1 : E1Over ⟶ hornOver := Over.homMk (MarkedSSet.flat.map i2)
    (MarkedSSet.hom_ext (by
      change (i2 ≫ (horn 2 1).ι) ≫ σ = stdSimplex.δ (2 : Fin 3) ≫ σ
      rw [Subcomplex.lift_ι]))
  let g2 : E2Over ⟶ hornOver := Over.homMk (MarkedSSet.flat.map i0)
    (MarkedSSet.hom_ext (by
      change (i0 ≫ (horn 2 1).ι) ≫ σ = stdSimplex.δ (0 : Fin 3) ≫ σ
      rw [Subcomplex.lift_ι]))
  have hpoOver : IsPushout f1 f2 g1 g2 := by
    have hw : f1 ≫ g1 = f2 ≫ g2 := Over.OverMorphism.ext hpoHornFlat.w
    exact MarkedSSet.isPushout_markedOver_of_forget hw hpoHornFlat
  have hpoG := hpoOver.map G
  let hCornerIso := @horn21_corner_iso.{u}
  -- Helper: build `eV : G(VOver) ≅ Δ[0]♭`, `eE1 : G(E1Over) ≅ Δ[1]♭`, `eE2 : G(E2Over) ≅ Δ[1]♭`,
  -- then glue them via `hpoG` and `hpoHornFlat`!
  have hCorners :
      (∃ eV : G.obj VOver ≅ MarkedSSet.flat.obj Δ[0],
        eV.hom ≫ MarkedSSet.flat.map vMap =
          G.map (f1 ≫ g1 ≫ hornToSigma ≫ inc) ≫
            MarkedSimplicialPresheafDiagram.component
              (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
            e00.inv) ∧
      (∃ eE1 : G.obj E1Over ≅ MarkedSSet.flat.obj Δ[1],
        eE1.hom ≫ MarkedSSet.flat.map e1Map =
          G.map (g1 ≫ hornToSigma ≫ inc) ≫
            MarkedSimplicialPresheafDiagram.component
              (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
            e00.inv) ∧
      (∃ eE2 : G.obj E2Over ≅ MarkedSSet.flat.obj Δ[1],
        eE2.hom ≫ MarkedSSet.flat.map e2Map =
          G.map (g2 ≫ hornToSigma ≫ inc) ≫
            MarkedSimplicialPresheafDiagram.component
              (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
            e00.inv) := by
    let eUnit0 : 𝟙_ SSet.{u} ≅ (Δ[0] : SSet.{u}) :=
      isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
    let e00S : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) ⊗ Δ[0] :=
      (λ_ (Δ[0] : SSet.{u})).symm ≪≫ (eUnit0 ⊗ᵢ Iso.refl Δ[0])
    let e01S : (Δ[1] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
      (λ_ (Δ[1] : SSet.{u})).symm ≪≫ (eUnit0 ⊗ᵢ Iso.refl Δ[1])
    let e10S : (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) ⊗ Δ[0] :=
      (ρ_ (Δ[1] : SSet.{u})).symm ≪≫ (Iso.refl Δ[1] ⊗ᵢ eUnit0)
    have hE1_hom : (g1 ≫ hornToSigma ≫ inc).left.hom = e1Map := by
      change i2 ≫ (horn 2 1).ι ≫ inc.left.hom = stdSimplex.δ (2 : Fin 3) ≫ σ
      rw [hinc, ← Category.assoc, Subcomplex.lift_ι]
    have hE2_hom : (g2 ≫ hornToSigma ≫ inc).left.hom = e2Map := by
      change i0 ≫ (horn 2 1).ι ≫ inc.left.hom = stdSimplex.δ (0 : Fin 3) ≫ σ
      rw [hinc, ← Category.assoc, Subcomplex.lift_ι]
    have hV_hom : (f1 ≫ g1 ≫ hornToSigma ≫ inc).left.hom = vMap := by
      change stdSimplex.δ (0 : Fin 2) ≫ (g1 ≫ hornToSigma ≫ inc).left.hom = _
      rw [hE1_hom]
    have hId_eq : intervalFlatStraighteningV₀Iso.{u}.hom ≫
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor idI).map (𝟙 intervalFlatOver.{u})) intervalV₀ ≫
        intervalFlatStraighteningV₀Iso.{u}.inv =
        MarkedSSet.flat.map (𝟙 (Δ[1] : SSet.{u})) := by
      rw [(coherentMarkedStraighteningFunctor idI).map_id,
        MarkedSimplicialPresheafDiagram.component_id, Category.id_comp,
        Iso.hom_inv_id, MarkedSSet.flat.map_id]
    cases isFirst <;> subst hσ
    · -- `isFirst = false` (`triSigma2`): `V = P1 × P0`, `E1 = E♭ × P0`, `E2 = P1 × E♭`!
      refine ⟨?_, ?_, ?_⟩
      · -- `VOver ≅ P1 × P0`
        let eX := MarkedSSet.flat.mapIso e00S ≪≫ MarkedSSet.flatTensorIso _ _
        have hw : eX.hom.hom ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ stdSimplex.δ (1 : Fin 2)) = vMap := by
          apply CartesianMonoidalCategory.hom_ext
          · change (e00S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ stdSimplex.δ (1 : Fin 2)) ≫ fst _ _ =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ triSigma2 ≫ fst _ _
            rw [Category.comp_id, tensorHom_fst, triSigma2, lift_fst,
              ← Category.assoc, stdSimplex_δ2_σ1, Category.comp_id]
            have : e00S.hom ≫ fst Δ[0] Δ[0] = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [this, Category.id_comp]
          · change (e00S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ stdSimplex.δ (1 : Fin 2)) ≫ snd _ _ =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ triSigma2 ≫ snd _ _
            rw [Category.comp_id, tensorHom_snd, triSigma2, lift_snd,
              ← Category.assoc, stdSimplex_δ2_σ0, ← Category.assoc]
            have h1 : e00S.hom ≫ snd Δ[0] Δ[0] = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
            have h2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [h1, h2, Category.id_comp]
        let eProd : VOver ≅ (MarkedSSet.exteriorProduct P0).obj P1 :=
          Over.isoMk eX (MarkedSSet.hom_ext hw)
        exact hCornerIso (f1 ≫ g1 ≫ hornToSigma ≫ inc) hV_hom P1 P0 inc1 inc0 eProd
          (Over.OverMorphism.ext (MarkedSSet.hom_ext (by
            change eX.hom.hom ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (1 : Fin 2)) = _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, hw, hV_hom])))
          (isIso_coherentMarkedStraighteningProductComparison_point_left idI idI _ _)
          eP1 heP1 eP0 heP0 eX rfl
      · -- `E1Over ≅ E♭ × P0`
        let eX := MarkedSSet.flat.mapIso e10S ≪≫ MarkedSSet.flatTensorIso _ _
        have hw : eX.hom.hom ≫ (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (1 : Fin 2)) = e1Map := by
          apply CartesianMonoidalCategory.hom_ext
          · change (e10S.hom ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (1 : Fin 2)) ≫ fst _ _ =
              stdSimplex.δ (2 : Fin 3) ≫ triSigma2 ≫ fst _ _
            rw [Category.comp_id, tensorHom_fst, Category.comp_id, triSigma2, lift_fst, stdSimplex_δ2_σ1]
            dsimp only [e10S, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
            rw [Category.assoc, tensorHom_fst, Category.comp_id, rightUnitor_inv_fst]
          · change (e10S.hom ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (1 : Fin 2)) ≫ snd _ _ =
              stdSimplex.δ (2 : Fin 3) ≫ triSigma2 ≫ snd _ _
            rw [Category.comp_id, tensorHom_snd, triSigma2, lift_snd, stdSimplex_δ2_σ0, ← Category.assoc]
            congr 1
        let eProd : E1Over ≅ (MarkedSSet.exteriorProduct P0).obj intervalFlatOver :=
          Over.isoMk eX (MarkedSSet.hom_ext hw)
        exact hCornerIso (g1 ≫ hornToSigma ≫ inc) hE1_hom intervalFlatOver P0 (𝟙 _) inc0 eProd
          (Over.OverMorphism.ext (MarkedSSet.hom_ext (by
            change eX.hom.hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (1 : Fin 2)) = _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, hw, hE1_hom])))
          (isIso_coherentMarkedStraighteningProductComparison_point_right idI idI _ _)
          intervalFlatStraighteningV₀Iso hId_eq eP0 heP0 eX rfl
      · -- `E2Over ≅ P1 × E♭`
        let eX := MarkedSSet.flat.mapIso e01S ≪≫ MarkedSSet.flatTensorIso _ _
        have hw : eX.hom.hom ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) = e2Map := by
          apply CartesianMonoidalCategory.hom_ext
          · change (e01S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 _) ≫ fst _ _ =
              stdSimplex.δ (0 : Fin 3) ≫ triSigma2 ≫ fst _ _
            rw [Category.comp_id, tensorHom_fst, triSigma2, lift_fst, stdSimplex_δ0_σ1, ← Category.assoc]
            congr 1
          · change (e01S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 _) ≫ snd _ _ =
              stdSimplex.δ (0 : Fin 3) ≫ triSigma2 ≫ snd _ _
            rw [Category.comp_id, tensorHom_snd, Category.comp_id, triSigma2, lift_snd, stdSimplex_δ0_σ0]
            dsimp only [e01S, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
            rw [Category.assoc, tensorHom_snd, Category.comp_id, leftUnitor_inv_snd]
        let eProd : E2Over ≅ (MarkedSSet.exteriorProduct intervalFlatOver).obj P1 :=
          Over.isoMk eX (MarkedSSet.hom_ext hw)
        exact hCornerIso (g2 ≫ hornToSigma ≫ inc) hE2_hom P1 intervalFlatOver inc1 (𝟙 _) eProd
          (Over.OverMorphism.ext (MarkedSSet.hom_ext (by
            change eX.hom.hom ≫ (stdSimplex.δ (0 : Fin 2) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, hw, hE2_hom])))
          (isIso_coherentMarkedStraighteningProductComparison_point_left idI idI _ _)
          eP1 heP1 intervalFlatStraighteningV₀Iso hId_eq eX rfl
    · -- `isFirst = true` (`triSigma1`): `V = P0 × P1`, `E1 = P0 × E♭`, `E2 = E♭ × P1`!
      refine ⟨?_, ?_, ?_⟩
      · -- `VOver ≅ P0 × P1`
        let eX := MarkedSSet.flat.mapIso e00S ≪≫ MarkedSSet.flatTensorIso _ _
        have hw : eX.hom.hom ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ stdSimplex.δ (0 : Fin 2)) = vMap := by
          apply CartesianMonoidalCategory.hom_ext
          · change (e00S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ stdSimplex.δ (0 : Fin 2)) ≫ fst _ _ =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ triSigma1 ≫ fst _ _
            rw [Category.comp_id, tensorHom_fst, triSigma1, lift_fst,
              ← Category.assoc, stdSimplex_δ2_σ0, ← Category.assoc]
            have h1 : e00S.hom ≫ fst Δ[0] Δ[0] = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
            have h2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [h1, h2, Category.id_comp]
          · change (e00S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ stdSimplex.δ (0 : Fin 2)) ≫ snd _ _ =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ triSigma1 ≫ snd _ _
            rw [Category.comp_id, tensorHom_snd, triSigma1, lift_snd,
              ← Category.assoc, stdSimplex_δ2_σ1, Category.comp_id]
            have : e00S.hom ≫ snd Δ[0] Δ[0] = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [this, Category.id_comp]
        let eProd : VOver ≅ (MarkedSSet.exteriorProduct P1).obj P0 :=
          Over.isoMk eX (MarkedSSet.hom_ext hw)
        exact hCornerIso (f1 ≫ g1 ≫ hornToSigma ≫ inc) hV_hom P0 P1 inc0 inc1 eProd
          (Over.OverMorphism.ext (MarkedSSet.hom_ext (by
            change eX.hom.hom ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (0 : Fin 2)) = _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, hw, hV_hom])))
          (isIso_coherentMarkedStraighteningProductComparison_point_left idI idI _ _)
          eP0 heP0 eP1 heP1 eX rfl
      · -- `E1Over ≅ P0 × E♭`
        let eX := MarkedSSet.flat.mapIso e01S ≪≫ MarkedSSet.flatTensorIso _ _
        have hw : eX.hom.hom ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) = e1Map := by
          apply CartesianMonoidalCategory.hom_ext
          · change (e01S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 _) ≫ fst _ _ =
              stdSimplex.δ (2 : Fin 3) ≫ triSigma1 ≫ fst _ _
            rw [Category.comp_id, tensorHom_fst, triSigma1, lift_fst, stdSimplex_δ2_σ0, ← Category.assoc]
            congr 1
          · change (e01S.hom ≫ 𝟙 _) ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 _) ≫ snd _ _ =
              stdSimplex.δ (2 : Fin 3) ≫ triSigma1 ≫ snd _ _
            rw [Category.comp_id, tensorHom_snd, Category.comp_id, triSigma1, lift_snd, stdSimplex_δ2_σ1]
            dsimp only [e01S, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
            rw [Category.assoc, tensorHom_snd, Category.comp_id, leftUnitor_inv_snd]
        let eProd : E1Over ≅ (MarkedSSet.exteriorProduct intervalFlatOver).obj P0 :=
          Over.isoMk eX (MarkedSSet.hom_ext hw)
        exact hCornerIso (g1 ≫ hornToSigma ≫ inc) hE1_hom P0 intervalFlatOver inc0 (𝟙 _) eProd
          (Over.OverMorphism.ext (MarkedSSet.hom_ext (by
            change eX.hom.hom ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, hw, hE1_hom])))
          (isIso_coherentMarkedStraighteningProductComparison_point_left idI idI _ _)
          eP0 heP0 intervalFlatStraighteningV₀Iso hId_eq eX rfl
      · -- `E2Over ≅ E♭ × P1`
        let eX := MarkedSSet.flat.mapIso e10S ≪≫ MarkedSSet.flatTensorIso _ _
        have hw : eX.hom.hom ≫ (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ stdSimplex.δ (0 : Fin 2)) = e2Map := by
          apply CartesianMonoidalCategory.hom_ext
          · change (e10S.hom ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (0 : Fin 2)) ≫ fst _ _ =
              stdSimplex.δ (0 : Fin 3) ≫ triSigma1 ≫ fst _ _
            rw [Category.comp_id, tensorHom_fst, Category.comp_id, triSigma1, lift_fst, stdSimplex_δ0_σ0]
            dsimp only [e10S, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
            rw [Category.assoc, tensorHom_fst, Category.comp_id, rightUnitor_inv_fst]
          · change (e10S.hom ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (0 : Fin 2)) ≫ snd _ _ =
              stdSimplex.δ (0 : Fin 3) ≫ triSigma1 ≫ snd _ _
            rw [Category.comp_id, tensorHom_snd, triSigma1, lift_snd, stdSimplex_δ0_σ1, ← Category.assoc]
            congr 1
        let eProd : E2Over ≅ (MarkedSSet.exteriorProduct P1).obj intervalFlatOver :=
          Over.isoMk eX (MarkedSSet.hom_ext hw)
        exact hCornerIso (g2 ≫ hornToSigma ≫ inc) hE2_hom intervalFlatOver P1 (𝟙 _) inc1 eProd
          (Over.OverMorphism.ext (MarkedSSet.hom_ext (by
            change eX.hom.hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ stdSimplex.δ (0 : Fin 2)) = _
            rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, hw, hE2_hom])))
          (isIso_coherentMarkedStraighteningProductComparison_point_right idI idI _ _)
          intervalFlatStraighteningV₀Iso hId_eq eP1 heP1 eX rfl
  obtain ⟨⟨eV, heV⟩, ⟨eE1, heE1⟩, ⟨eE2, heE2⟩⟩ := hCorners
  -- Check that `eV, eE1, eE2` commute with `f1, f2` (by `cancel_mono` on `e1Map`, `e2Map`, which are monos!).
  have hMono_σ : Mono σ := by subst hσ; cases isFirst; exact mono_triSigma2; exact mono_triSigma1
  have hMono_e1 : Mono e1Map := mono_comp _ _
  have hMono_e2 : Mono e2Map := mono_comp _ _
  have hsq1 : G.map f1 ≫ eE1.hom = eV.hom ≫ MarkedSSet.flat.map (stdSimplex.δ (0 : Fin 2)) := by
    apply MarkedSSet.hom_ext
    apply (cancel_mono e1Map).1
    have h1 := congrArg MarkedSSet.Hom.hom (congrArg (G.map f1 ≫ ·) heE1)
    have h2 := congrArg MarkedSSet.Hom.hom heV
    rw [← G.map_comp_assoc] at h1
    change (G.map f1 ≫ eE1.hom).hom ≫ e1Map = _
    rw [MarkedSSet.comp_hom, Category.assoc]
    rw [show (G.map f1).hom ≫ eE1.hom.hom ≫ e1Map = (G.map f1 ≫ eE1.hom ≫ MarkedSSet.flat.map e1Map).hom from rfl,
      h1, ← h2]
    change (eV.hom ≫ MarkedSSet.flat.map vMap).hom =
      (eV.hom ≫ MarkedSSet.flat.map (stdSimplex.δ (0 : Fin 2))).hom ≫ e1Map
    rfl
  have hsq2 : G.map f2 ≫ eE2.hom = eV.hom ≫ MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 2)) := by
    apply MarkedSSet.hom_ext
    apply (cancel_mono e2Map).1
    have h1 := congrArg MarkedSSet.Hom.hom (congrArg (G.map f2 ≫ ·) heE2)
    have h2 := congrArg MarkedSSet.Hom.hom heV
    have hfg : f2 ≫ g2 = f1 ≫ g1 := hpoOver.w.symm
    rw [← G.map_comp_assoc, ← Category.assoc f2 g2, hfg, Category.assoc f1 g1] at h1
    change (G.map f2 ≫ eE2.hom).hom ≫ e2Map = _
    rw [show (G.map f2 ≫ eE2.hom).hom ≫ e2Map = (G.map f2 ≫ eE2.hom ≫ MarkedSSet.flat.map e2Map).hom from rfl,
      h1, ← h2]
    change eV.hom.hom ≫ vMap = eV.hom.hom ≫ stdSimplex.δ (1 : Fin 2) ≫ e2Map
    congr 1
    change (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫ σ =
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ σ
    congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
  -- Glue `eV, eE1, eE2` via `hpoG` and `hpoHornFlat` into `eH : G.obj hornOver ≅ Λ[2, 1]♭`!
  let eH : G.obj hornOver ≅ MarkedSSet.flat.obj (horn.{u} 2 1).toSSet :=
    { hom := hpoG.desc (eE1.hom ≫ MarkedSSet.flat.map i2) (eE2.hom ≫ MarkedSSet.flat.map i0) (by
        rw [← Category.assoc, hsq1, Category.assoc, hpoHornFlat.w, ← Category.assoc, ← hsq2,
          Category.assoc])
      inv := hpoHornFlat.desc (eE1.inv ≫ G.map g1) (eE2.inv ≫ G.map g2) (by
        apply (Iso.cancel_iso_hom_left eV _ _).1
        rw [← Category.assoc, ← hsq1, Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, ← hsq2, Category.assoc, Iso.hom_inv_id_assoc]
        exact hpoG.w)
      hom_inv_id := by
        apply hpoG.hom_ext
        · rw [Category.comp_id, ← Category.assoc, hpoG.inl_desc, Category.assoc,
            hpoHornFlat.inl_desc, Iso.hom_inv_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, hpoG.inr_desc, Category.assoc,
            hpoHornFlat.inr_desc, Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply hpoHornFlat.hom_ext
        · rw [Category.comp_id, ← Category.assoc, hpoHornFlat.inl_desc, Category.assoc,
            hpoG.inl_desc, Iso.inv_hom_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, hpoHornFlat.inr_desc, Category.assoc,
            hpoG.inr_desc, Iso.inv_hom_id_assoc] }
  refine ⟨eH, ?_⟩
  apply hpoG.hom_ext
  · rw [← Category.assoc, hpoG.inl_desc, Category.assoc, ← MarkedSSet.flat.map_comp,
      ← Category.assoc i2, Subcomplex.lift_ι, heE1,
      MarkedSimplicialPresheafDiagram.component_comp, Category.assoc]
    change G.map (g1 ≫ hornToSigma ≫ inc) ≫ _ = G.map g1 ≫ G.map (hornToSigma ≫ inc) ≫ _
    rw [G.map_comp, Category.assoc]
  · rw [← Category.assoc, hpoG.inr_desc, Category.assoc, ← MarkedSSet.flat.map_comp,
      ← Category.assoc i0, Subcomplex.lift_ι, heE2,
      MarkedSimplicialPresheafDiagram.component_comp, Category.assoc]
    change G.map (g2 ≫ hornToSigma ≫ inc) ≫ _ = G.map g2 ≫ G.map (hornToSigma ≫ inc) ≫ _
    rw [G.map_comp, Category.assoc]

/-- **Universal `(Δ[1]♭, Δ[1]♭)` case at `(v₀, v₀)`**:
`coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver` at `p00`
is in `MarkedSSet.absoluteCartesianEquivalences`. -/
theorem coherentMarkedStraighteningProductComparison_flat_flat_v₀v₀ :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI
          intervalFlatOver.{u} intervalFlatOver.{u}) p00) := by
  let extL := exteriorProductLabel idI.{u} idI.{u}
  let G := coherentMarkedStraighteningFunctor extL ⋙ MarkedSimplicialPresheafDiagram.evaluateAt p00
  let e00 : MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
      ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ ⊗
        ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ :=
    MarkedSSet.flatTensorIso _ _ ≪≫
      (intervalFlatStraighteningV₀Iso.{u} ⊗ᵢ intervalFlatStraighteningV₀Iso.{u})
  let sFull : G.obj squareFlatOver.{u} ⟶ MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
      e00.inv
  -- Suffices to show `absoluteCartesianEquivalences sFull`!
  suffices hFull : MarkedSSet.absoluteCartesianEquivalences sFull by
    have heq : MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 =
        sFull ≫ e00.hom := by simp [sFull]
    rw [heq]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hFull
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
  -- Build the 3 factored maps `sD : G(diagFlatOver) ⟶ Δ[1]♭`, `s1 : G(triSigma1FlatOver) ⟶ Δ[2]♭`,
  -- `s2 : G(triSigma2FlatOver) ⟶ Δ[2]♭`!
  have hFull_hom (isFirst : Bool)
      (σ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (inc : MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ ⟶ squareFlatOver.{u}) :
      (G.map inc ≫ sFull).hom =
        (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map inc ≫
            coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00).hom ≫
        (intervalStraighteningV₀ObjIso.{u} ⊗ᵢ intervalStraighteningV₀ObjIso.{u}).inv := by
    dsimp only [sFull, e00, G, extL]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSimplicialPresheafDiagram.component_comp,
      MarkedSSet.comp_hom, Category.assoc]
    change _ ≫ _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    rfl
  let liftTri (isFirst : Bool)
      (σ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (hσ : σ = if isFirst then triSigma1 else triSigma2)
      (inc : MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ ⟶ squareFlatOver.{u})
      (hinc : inc.left.hom = σ) :
      G.obj (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ) ⟶ MarkedSSet.flat.obj Δ[2] :=
    have : Mono σ := by subst hσ; cases isFirst; exact mono_triSigma2; exact mono_triSigma1
    have hRange : Subcomplex.range (G.map inc ≫ sFull).hom ≤ Subcomplex.range σ := by
      rw [hFull_hom isFirst σ inc]
      exact coneMap_triSigma_factors_range isFirst σ hσ inc hinc
    flatAtP00Hom (Subcomplex.lift (G.map inc ≫ sFull).hom hRange ≫
      (asIso (Subcomplex.toRange σ)).inv)
  have hLiftTri_comm (isFirst : Bool)
      (σ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (hσ : σ = if isFirst then triSigma1 else triSigma2)
      (inc : MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ ⟶ squareFlatOver.{u})
      (hinc : inc.left.hom = σ) :
      liftTri isFirst σ hσ inc hinc ≫ MarkedSSet.flat.map σ = G.map inc ≫ sFull := by
    have : Mono σ := by subst hσ; cases isFirst; exact mono_triSigma2; exact mono_triSigma1
    apply MarkedSSet.hom_ext
    change (Subcomplex.lift (G.map inc ≫ sFull).hom _ ≫
        (asIso (Subcomplex.toRange σ)).inv) ≫ σ = _
    have hSub : (asIso (Subcomplex.toRange σ)).inv ≫ σ = (Subcomplex.range σ).ι :=
      (Iso.inv_comp_eq (asIso (Subcomplex.toRange σ))).2 (Subcomplex.toRange_ι σ).symm
    rw [Category.assoc, hSub, Subcomplex.lift_ι]
  have hinc1 : triSigma1ToSquare.{u}.left.hom = triSigma1.{u} := Category.comp_id _
  have hinc2 : triSigma2ToSquare.{u}.left.hom = triSigma2.{u} := Category.comp_id _
  let s1 : G.obj triSigma1FlatOver.{u} ⟶ MarkedSSet.flat.obj Δ[2] :=
    liftTri true triSigma1 rfl triSigma1ToSquare hinc1
  let s2 : G.obj triSigma2FlatOver.{u} ⟶ MarkedSSet.flat.obj Δ[2] :=
    liftTri false triSigma2 rfl triSigma2ToSquare hinc2
  have hs1_comm : s1 ≫ MarkedSSet.flat.map triSigma1 = G.map triSigma1ToSquare ≫ sFull :=
    hLiftTri_comm true triSigma1 rfl triSigma1ToSquare hinc1
  have hs2_comm : s2 ≫ MarkedSSet.flat.map triSigma2 = G.map triSigma2ToSquare ≫ sFull :=
    hLiftTri_comm false triSigma2 rfl triSigma2ToSquare hinc2
  let sD : G.obj diagFlatOver.{u} ⟶ MarkedSSet.flat.obj Δ[1] :=
    G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull ≫
      MarkedSSet.flat.map (fst (Δ[1] : SSet.{u}) Δ[1])
  have hsD_comm : sD ≫ MarkedSSet.flat.map diagEdge =
      G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull := by
    -- Because `G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull` lands in `range triSigma1 ⊓ range triSigma2 = range diagEdge`!
    apply MarkedSSet.hom_ext
    have hR1 : Subcomplex.range (G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull).hom ≤
        Subcomplex.range triSigma1.{u} := by
      rw [G.map_comp, Category.assoc, ← hs1_comm]
      intro d _ ⟨x, hx⟩; rw [← hx]; exact ⟨(G.map diagToTriSigma1 ≫ s1).hom.app d x, rfl⟩
    have hR2 : Subcomplex.range (G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull).hom ≤
        Subcomplex.range triSigma2.{u} := by
      rw [isPushout_triSigma_markedOver.w, G.map_comp, Category.assoc, ← hs2_comm]
      intro d _ ⟨x, hx⟩; rw [← hx]; exact ⟨(G.map diagToTriSigma2 ≫ s2).hom.app d x, rfl⟩
    have hRD : Subcomplex.range (G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull).hom ≤
        Subcomplex.range diagEdge.{u} := by
      rw [← range_triSigma1_inf_triSigma2]; exact le_inf hR1 hR2
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hx := hRD d (Set.mem_range_self x)
    rw [mem_range_diagEdge_iff] at hx
    change ((G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull).hom.app d x |>.1,
      (G.map (diagToTriSigma1 ≫ triSigma1ToSquare) ≫ sFull).hom.app d x |>.1) = _
    exact Prod.ext rfl hx
  have hsD_eq1 : G.map diagToTriSigma1 ≫ s1 = sD ≫ MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3)) := by
    apply MarkedSSet.hom_ext; apply (cancel_mono triSigma1.{u}).1
    change (G.map diagToTriSigma1 ≫ s1 ≫ MarkedSSet.flat.map triSigma1).hom =
      (sD ≫ MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3) ≫ triSigma1)).hom
    rw [hs1_comm, δ1_triSigma1, hsD_comm, G.map_comp, Category.assoc]
  have hsD_eq2 : G.map diagToTriSigma2 ≫ s2 = sD ≫ MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3)) := by
    apply MarkedSSet.hom_ext; apply (cancel_mono triSigma2.{u}).1
    change (G.map diagToTriSigma2 ≫ s2 ≫ MarkedSSet.flat.map triSigma2).hom =
      (sD ≫ MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3) ≫ triSigma2)).hom
    rw [hs2_comm, δ1_triSigma2, hsD_comm, isPushout_triSigma_markedOver.w, G.map_comp, Category.assoc]
  -- Prove each of `sD`, `s1`, `s2` is in `absoluteCartesianEquivalences`!
  have hsD_equiv : MarkedSSet.absoluteCartesianEquivalences sD := by
    have hsD_eq : sD =
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
            (diagToTriSigma1 ≫ triSigma1ToSquare) ≫
            coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
        e00.inv ≫ MarkedSSet.flat.map (fst (Δ[1] : SSet.{u}) Δ[1]) := by
      dsimp only [sD, sFull, G]
      rw [MarkedSimplicialPresheafDiagram.component_comp, Category.assoc, Category.assoc]
      rfl
    have : IsIso sD := hsD_eq ▸ isIso_diagFlatOver_firstCoord
    exact MarkedSSet.absoluteCartesianEquivalences.of_isIso sD
  have hTri_equiv (isFirst : Bool)
      (σ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (hσ : σ = if isFirst then triSigma1 else triSigma2)
      (inc : MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ ⟶ squareFlatOver.{u})
      (hinc : inc.left.hom = σ) :
      MarkedSSet.absoluteCartesianEquivalences (liftTri isFirst σ hσ inc hinc) := by
    let hornOver : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
      MarkedSSetOver.mk (MarkedSSet.flat.obj (horn.{u} 2 1).toSSet) ((horn 2 1).ι ≫ σ)
    let hornToSigma : hornOver ⟶ MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[2]) σ :=
      Over.homMk (MarkedSSet.flat.map (horn 2 1).ι) (MarkedSSet.hom_ext rfl)
    obtain ⟨eH, heH⟩ := isIso_horn21_comparison isFirst σ hσ inc hinc
    have hcomm : G.map hornToSigma ≫ liftTri isFirst σ hσ inc hinc =
        eH.hom ≫ MarkedSSet.flat.map (horn.{u} 2 1).ι := by
      have : Mono σ := by subst hσ; cases isFirst; exact mono_triSigma2; exact mono_triSigma1
      apply MarkedSSet.hom_ext; apply (cancel_mono σ).1
      change (G.map hornToSigma ≫ liftTri isFirst σ hσ inc hinc ≫ MarkedSSet.flat.map σ).hom =
        (eH.hom ≫ MarkedSSet.flat.map ((horn.{u} 2 1).ι ≫ σ)).hom
      rw [hLiftTri_comm isFirst σ hσ inc hinc, ← Category.assoc, ← G.map_comp]
      have hRHS_eq : G.map (hornToSigma ≫ inc) ≫ sFull =
          MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).map
              (hornToSigma ≫ inc) ≫
              coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00 ≫
          e00.inv := by
        dsimp only [sFull, G]
        rw [MarkedSimplicialPresheafDiagram.component_comp, Category.assoc]
        rfl
      rw [hRHS_eq, ← heH]
    have hHornAnodyne : MarkedSSet.markedAnodyne (MarkedSSet.flat.map (horn.{u} 2 1).ι) :=
      MarkedSSet.markedAnodyne_flat_map
        (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))
    have hTopEquiv : MarkedSSet.absoluteCartesianEquivalences (G.map hornToSigma) :=
      (projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
        (coherentMarkedStraightening_map_projectiveTrivialCofibration extL hornToSigma hHornAnodyne)
        p00)
    have hBotEquiv : MarkedSSet.absoluteCartesianEquivalences
        (eH.hom ≫ MarkedSSet.flat.map (horn.{u} 2 1).ι) :=
      MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
        (MarkedSSet.absoluteCartesianEquivalences_of_markedAnodyne _ hHornAnodyne)
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp (G.map hornToSigma)
      (liftTri isFirst σ hσ inc hinc) hTopEquiv (hcomm.symm ▸ hBotEquiv)
  -- Apply `absoluteCartesianEquivalences_of_isPushout_cube`!
  have hpoG := isPushout_triSigma_markedOver.map G
  have hpoT := isPushout_triSigma_sset.map MarkedSSet.flat
  have hCofL : MarkedSSet.cofibrations (G.map diagToTriSigma1.{u}) := by
    have hMonoD : Mono ((Over.forget (MarkedSSet.sharp.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]))).map
        diagToTriSigma1.{u}).hom :=
      show Mono (stdSimplex.δ (1 : Fin 3)) from inferInstance
    exact projectiveCofibrations_component_cofibration _
      (coherentMarkedStraightening_map_projectiveCofibration extL diagToTriSigma1
        ((MarkedSSet.cofibrations_iff _).2 hMonoD)) p00
  have hCofR : MarkedSSet.cofibrations (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 3))) :=
    (MarkedSSet.cofibrations_iff _).2 inferInstance
  exact MarkedSSet.absoluteCartesianEquivalences_of_isPushout_cube hpoG hpoT hCofL hCofR
    (a := sD) (b := s1) (c := s2)
    hsD_eq1 hsD_eq2 hs1_comm.symm hs2_comm.symm hsD_equiv
    (hTri_equiv true triSigma1 rfl triSigma1ToSquare hinc1)
    (hTri_equiv false triSigma2 rfl triSigma2ToSquare hinc2)

end FlatFlatUniversal

/-! ### Section 4: All four edge-edge markings at `(v₀, v₀)` and HTT Proposition 3.2.1.13 -/

section FullProposition

set_option backward.isDefEq.respectTransparency false

/-- Underlying categorical equivalence at `(v₀, v₀)` for `(Δ[1]♭, Δ[1]♭)`. -/
private theorem categoricalEquivalences_universal_edge_v₀v₀ :
    SSet.categoricalEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI
          intervalFlatOver.{u} intervalFlatOver.{u}) p00).hom := by
  let s0 := MarkedSimplicialPresheafDiagram.component
    (coherentMarkedStraighteningProductComparison idI idI
      intervalFlatOver.{u} intervalFlatOver.{u}) p00
  have hs0 : MarkedSSet.absoluteCartesianEquivalences s0 :=
    coherentMarkedStraighteningProductComparison_flat_flat_v₀v₀
  let M0 : MarkedSSetOver ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1])) (𝟙 _)
  let eM0 : M0 ≅ squareFlatOver.{u} :=
    Over.isoMk (MarkedSSet.flatTensorIso _ _) (MarkedSSet.hom_ext (by
      change 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
      rw [Category.id_comp, tensorHom_id, MonoidalCategory.id_whiskerRight]))
  let X0 := ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj M0).value p00
  let eX0Flat : MarkedSSet.flat.obj X0.obj ≅ X0 :=
    { hom := ⟨𝟙 X0.obj, fun {e} ⟨v, hv⟩ ↦ by rw [← hv, Category.comp_id]; exact X0.const_mem v⟩
      inv := ⟨𝟙 X0.obj, fun {e} he ↦ by
        obtain ⟨v, hv⟩ := straightening_flat_at_p00_marked_eq_degenerate _ (𝟙 _) e he
        exact ⟨v, hv.trans (Category.comp_id _).symm⟩⟩
      hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
      inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _) }
  let eSrc : MarkedSSet.flat.obj X0.obj ≅
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).obj
        squareFlatOver.{u}).value p00 :=
    eX0Flat ≪≫
      (MarkedSimplicialPresheafDiagram.evaluateAt p00).mapIso
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel idI idI)).mapIso eM0)
  let eTgt : MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
      ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ ⊗
        ((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver.{u}).value intervalV₀ :=
    MarkedSSet.flatTensorIso _ _ ≪≫
      (intervalFlatStraighteningV₀Iso.{u} ⊗ᵢ intervalFlatStraighteningV₀Iso.{u})
  let sFlat : MarkedSSet.flat.obj X0.obj ⟶
      MarkedSSet.flat.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) :=
    eSrc.hom ≫ s0 ≫ eTgt.inv
  have hsFlat_equiv : MarkedSSet.absoluteCartesianEquivalences sFlat :=
    MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
      (MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hs0
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _))
  have hsFlat_eq : sFlat = MarkedSSet.flat.map sFlat.hom := MarkedSSet.hom_ext rfl
  have hCat : SimplicialMap.IsCategoricalEquivalence sFlat.hom :=
    (MarkedSSet.isCartesianEquivalence_flatOverPointMap_iff sFlat.hom).1 (by
      change MarkedSSet.absoluteCartesianEquivalences (MarkedSSet.flat.map sFlat.hom)
      rw [← hsFlat_eq]; exact hsFlat_equiv)
  have hCat2 : SSet.categoricalEquivalences sFlat.hom :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hCat
  have hs0_hom : s0.hom = eSrc.inv.hom ≫ sFlat.hom ≫ eTgt.hom.hom := by
    dsimp only [sFlat]
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, Category.assoc, Category.assoc,
      ← MarkedSSet.comp_hom, Iso.inv_hom_id, MarkedSSet.id_hom, Category.comp_id,
      ← Category.assoc, ← MarkedSSet.comp_hom, Iso.inv_hom_id, MarkedSSet.id_hom, Category.id_comp]
  have : IsIso eSrc.inv.hom := MarkedSSet.forget.map_isIso eSrc.inv
  have : IsIso eTgt.hom.hom := MarkedSSet.forget.map_isIso eTgt.hom
  rw [hs0_hom]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hCat2
      (SSet.categoricalEquivalences.of_isIso _))

/-- Any marking on `Δ[1]` regarded over `Δ[1]` via `𝟙 Δ[1]`. Both `intervalFlatOver` and
`intervalSharpOver` are definitionally of this form, avoiding `eqToHom` coercions. -/
private abbrev intervalOverWith (m : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hconst : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v ∈ m) :
    MarkedSSetOver (Δ[1] : SSet.{u}) :=
  MarkedSSetOver.mk ⟨(Δ[1] : SSet.{u}), m, hconst⟩ (𝟙 (Δ[1] : SSet.{u}))

private theorem restrict_action_translateSimplex {C D : SmallSimplicialCategory.{u}}
    (i : C ⟶ D) (F : SimplicialPresheafDiagram D) (x y : C)
    {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (u : (Δ[n] : SSet.{u}) ⟶ F.presheaf.value (i.obj y)) :
    lift g u ≫ ((SimplicialPresheafDiagram.restrict i).obj F).presheaf.action x y =
      F.presheaf.translateSimplex (g ≫ i.map x y) u := by
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
    ← Category.assoc]
  change (lift g u ≫ (i.map x y ▷ F.presheaf.value (i.obj y))) ≫ F.presheaf.action (i.obj x) (i.obj y) =
    lift (g ≫ i.map x y) u ≫ F.presheaf.action (i.obj x) (i.obj y)
  congr 1

set_option maxHeartbeats 400000 in
/-- Translating a joined edge `f : Δ[1] ⟶ Δ[1] ⊗ Δ[1]` from its label to `p00` maps under
`s₀(p00).hom` to `f ≫ (intervalStraighteningV₀ObjIso ⊗ᵢ intervalStraighteningV₀ObjIso).hom`. -/
private theorem translate_joinedEdge_comp_s0_v₀v₀
    (m m' : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hm : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v ∈ m)
    (hm' : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v ∈ m')
    (f : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    let E := intervalOverWith m hm
    let E' := intervalOverWith m' hm'
    let P := (MarkedSSet.exteriorProduct E').obj E
    let extL := exteriorProductLabel idI.{u} idI.{u}
    let y := straighteningEdgeLabel P.hom.hom extL f
    let g : (Δ[1] : SSet.{u}) ⟶ (p00.{u} ⟶[SSet.{u}] y) :=
      (isTerminal_IProdI_hom p00 y (Or.inl rfl) (Or.inl rfl)).from Δ[1]
    let a : (Δ[1] : SSet.{u}) ⟶
        (((coherentMarkedStraighteningFunctor extL).obj P).value p00).obj :=
      (coherentStraighteningPresheaf P.hom.hom extL).translateSimplex g
        (straighteningJoinedEdge P.hom.hom extL f)
    a ≫ (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') p00).hom =
      f ≫ (intervalStraighteningV₀ObjIso.{u}.hom ⊗ₘ intervalStraighteningV₀ObjIso.{u}.hom) := by
  intro E E' P extL y g a
  -- General 1-coordinate computation: for any edge `e : Δ[1] ⟶ Δ[1]`, translating
  -- `straighteningJoinedEdge (𝟙 Δ[1]) idI e` to `intervalV₀` equals `e ≫ intervalStraighteningV₀ObjIso.hom`!
  have htr_id_v₀ : ∀ {z : intervalCat.{u}} (hz : z = intervalV₀)
      (u : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value z),
      (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex
        ((isTerminal_intervalCat_hom intervalV₀ z (Or.inl rfl)).from Δ[1]) u =
      u ≫ eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hz) := by
    intro z hz u; subst hz
    have hge : (isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl)).from Δ[1] =
        toUnit Δ[1] ≫ eId SSet.{u} intervalV₀ :=
      (isTerminal_intervalCat_hom intervalV₀ intervalV₀ (Or.inl rfl)).hom_ext _ _
    rw [hge, SimplicialPresheaf.translateSimplex_identity, eqToHom_refl, Category.comp_id]
  have htr_v₁ : ∀ {z : intervalCat.{u}} (hz : z = intervalV₁)
      (u : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value z),
      (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex
        ((isTerminal_intervalCat_hom intervalV₀ z (Or.inl rfl)).from Δ[1]) u =
      lift ((isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).from Δ[1])
        (u ≫ eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hz)) ≫
      (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).action intervalV₀ intervalV₁ := by
    intro z hz u; subst hz; simp [SimplicialPresheaf.translateSimplex]
  have hOneCoord (e : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
      let ye := straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI e
      let ge : (Δ[1] : SSet.{u}) ⟶ (intervalV₀.{u} ⟶[SSet.{u}] ye) :=
        (isTerminal_intervalCat_hom intervalV₀ ye (Or.inl rfl)).from Δ[1]
      (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex ge
        (straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI e) =
      e ≫ intervalStraighteningV₀ObjIso.{u}.hom := by
    intro ye ge
    rcases edge_of_stdSimplex_one e with rfl | ⟨v, hv⟩
    · -- `e = 𝟙 Δ[1]`: `ye = intervalV₀`!
      have hye : ye = intervalV₀ := by
        change vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _)) = intervalV₀
        rw [Category.comp_id]; congr 1
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
      rw [htr_id_v₀ hye, Category.id_comp, intervalStraighteningV₀ObjIso_hom_eq_joinedEdge]
    · -- `e = SSet.const v`: split `v` into `0` (`stdSimplex.δ 1`) or `1` (`stdSimplex.δ 0`)!
      have he_cases : e = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ∨
          e = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
        have hv_eq : SSet.const v = stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm v := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        match h0 : stdSimplex.obj₀Equiv v with
        | ⟨0, _⟩ =>
          left; rw [← hv, hv_eq]; congr 1
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
          apply stdSimplex.obj₀Equiv.injective; rw [h0]; rfl
        | ⟨1, _⟩ =>
          right; rw [← hv, hv_eq]; congr 1
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
          apply stdSimplex.obj₀Equiv.injective; rw [h0]; rfl
      rcases he_cases with rfl | rfl
      · -- `e = stdSimplex.σ 0 ≫ stdSimplex.δ 1` (const 0): `ye = intervalV₀`!
        have hye : ye = intervalV₀ := by
          change vertex coherentRealization coherentRealizationObjectsIso
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
              (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2)) ≫ 𝟙 _)) = intervalV₀
          rw [Category.comp_id]; congr 1
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        rw [htr_id_v₀ hye, straighteningJoinedEdge_degenerate, Category.assoc, Category.assoc,
          eqToHom_trans, intervalStraighteningV₀ObjIso_hom_eq_joinedEdge, Category.assoc,
          ← Category.assoc (stdSimplex.δ (1 : Fin 2)), straighteningJoinedEdge_source_eq_joinedVertex]
        congr 1
      · -- `e = stdSimplex.σ 0 ≫ stdSimplex.δ 0` (const 1): `ye = intervalV₁`!
        have hye : ye = intervalV₁ := by
          change vertex coherentRealization coherentRealizationObjectsIso
            (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
              (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) ≫ 𝟙 _)) = intervalV₁
          rw [Category.comp_id]; congr 1
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        rw [htr_v₁ hye]
        have hlift_deg :
            lift ((isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).from Δ[1])
              (straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI
                (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) ≫
                eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hye)) =
            stdSimplex.σ (0 : Fin 1) ≫
              lift ((isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).from Δ[0])
                (isTerminal_intervalStraightening_v₁.from Δ[0]) := by
          apply CartesianMonoidalCategory.hom_ext
          · exact (isTerminal_intervalCat_hom intervalV₀ intervalV₁ (Or.inl rfl)).hom_ext _ _
          · exact isTerminal_intervalStraightening_v₁.hom_ext _ _
        rw [hlift_deg, Category.assoc, intervalStraightening_action_eq_deltaZero, Category.assoc]
  -- Check both coordinates of `a ≫ s0.hom`!
  apply CartesianMonoidalCategory.hom_ext
  · -- 1st coordinate
    dsimp only [unop_op]
    rw [Category.assoc, productComparison_component_fst idI idI E E' p00, Category.assoc]
    have htf : (intervalStraighteningV₀ObjIso.{u}.hom ⊗ₘ intervalStraighteningV₀ObjIso.{u}.hom) ≫
        fst (((coherentMarkedStraighteningFunctor idI).obj E).diagram.presheaf.value intervalV₀)
            (((coherentMarkedStraighteningFunctor idI).obj E').diagram.presheaf.value intervalV₀) =
        fst (Δ[1] : SSet.{u}) Δ[1] ≫ intervalStraighteningV₀ObjIso.{u}.hom :=
      tensorHom_fst intervalStraighteningV₀ObjIso.{u}.hom intervalStraighteningV₀ObjIso.{u}.hom
    rw [htf, ← Category.assoc]
    have hnat : (coherentStraighteningPresheaf P.hom.hom extL).action p00 y ≫
        SimplicialPresheafDiagram.component (straighteningProdFirstCoord idI idI E E').hom p00 =
        ((p00 ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component
          (straighteningProdFirstCoord idI idI E E').hom y) ≫
        ((SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₁ intervalCat intervalCat)).obj
          ((coherentMarkedStraighteningFunctor idI).obj E).diagram).presheaf.action p00 y :=
      (straighteningProdFirstCoord idI idI E E').hom.action_naturality p00 y
    dsimp only [a, SimplicialPresheaf.translateSimplex]
    rw [Category.assoc, hnat]
    have hlift : lift g (straighteningJoinedEdge P.hom.hom extL f) ≫
        ((p00 ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component
          (straighteningProdFirstCoord idI idI E E').hom y) =
        lift g (straighteningJoinedEdge P.hom.hom extL f ≫
          SimplicialPresheafDiagram.component (straighteningProdFirstCoord idI idI E E').hom y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [← Category.assoc, hlift]
    have hP_hom : P.hom.hom = 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
      change (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) = 𝟙 _
      simp
    refine (restrict_action_translateSimplex
      (SimplicialCategoryProduct.π₁ intervalCat intervalCat)
      ((coherentMarkedStraighteningFunctor idI).obj E).diagram p00 y g _).trans ?_
    have hlab1 : y.1 = straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ fst _ _) := by
      dsimp only [y, straighteningEdgeLabel, straighteningLabel]
      have hπ := congrArg (fun F : _ ⟶ intervalCat.{u} ↦
        F.obj (vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f ≫ P.hom.hom))))
        (SimplicialCategoryProduct.pair_π₁ (coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) ≫ idI)
          (coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1]) ≫ idI))
      change (SimplicialCategoryProduct.π₁ intervalCat intervalCat).obj
        (extL.obj (vertex coherentRealization coherentRealizationObjectsIso
          (P.hom.hom.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))))) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
      change (extL ≫ SimplicialCategoryProduct.π₁ intervalCat intervalCat).obj _ = _
      dsimp only [extL, exteriorProductLabel]
      rw [hπ]
      change (coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1])).obj _ = _
      rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hP_hom,
        Category.id_comp]
      rfl
    have hedge1 : straighteningJoinedEdge P.hom.hom extL f ≫
        SimplicialPresheafDiagram.component (straighteningProdFirstCoord idI idI E E').hom y =
        straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ fst _ _) ≫
          eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hlab1.symm) := by
      have hfirst := straighteningProdFirstCoord_component_eq_homMap idI idI E E' y
      rw [hfirst, straighteningJoinedEdge_eq, straighteningJoinedEdge_eq]
      simp only [Category.assoc]
      congr 1
      have hw1_c : coherentRealization.map P.hom.hom ≫ extL ≫
          SimplicialCategoryProduct.π₁ intervalCat intervalCat =
          coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
            coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ idI := by
        dsimp only [extL, exteriorProductLabel]
        rw [SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
          ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
          hP_hom]
        congr 2
      let c := generalConeMor P.hom.hom (𝟙 (Δ[1] : SSet.{u})) extL idI (fst _ _)
        (SimplicialCategoryProduct.π₁ intervalCat intervalCat) hw1_c
      have hcomp_c : straighteningJoinedSimplex P.hom.hom extL f ≫ c =
          straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ fst _ _) := by
        dsimp only [straighteningJoinedSimplex]
        rw [Category.assoc, generalConeMor_inl, ← coherentRealization.map_comp_assoc]
        congr 2
        rw [Category.assoc, ← simplicialJoinBifunctor.map_comp]
        congr 2
      have h12 := homMap_comp hcomp_c
        (straighteningJoinedEdge_obj_source P.hom.hom extL f)
        (straighteningJoinedEdge_obj_target P.hom.hom extL f)
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ hw1_c))
        (generalConeMor_apex _ _ _ _ _ _ hw1_c)
        ((straighteningJoinedEdge_obj_source (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ fst _ _)).trans
          (congrArg (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj hlab1.symm))
        (straighteningJoinedEdge_obj_target (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ fst _ _))
      erw [h12]
      simp only [homMap, Category.assoc, eqToHom_trans]
    rw [hedge1]
    have htr_cast : ∀ {z₁ z₂ : intervalCat.{u}} (hz : z₁ = z₂)
        (g₁ : (Δ[1] : SSet.{u}) ⟶ (intervalV₀.{u} ⟶[SSet.{u}] z₁))
        (u : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value z₂),
        (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex g₁
          (u ≫ eqToHom (congrArg _ hz.symm)) =
        (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex
          ((isTerminal_intervalCat_hom intervalV₀ z₂ (Or.inl rfl)).from Δ[1]) u := by
      intro z₁ z₂ hz g₁ u; subst hz
      rw [eqToHom_refl, Category.comp_id]
      congr 1; exact (isTerminal_intervalCat_hom intervalV₀ z₁ (Or.inl rfl)).hom_ext _ _
    exact (htr_cast hlab1 _ _).trans (hOneCoord (f ≫ fst _ _))
  · -- 2nd coordinate
    dsimp only [unop_op]
    rw [Category.assoc, productComparison_component_snd idI idI E E' p00, Category.assoc]
    have hts : (intervalStraighteningV₀ObjIso.{u}.hom ⊗ₘ intervalStraighteningV₀ObjIso.{u}.hom) ≫
        snd (((coherentMarkedStraighteningFunctor idI).obj E).diagram.presheaf.value intervalV₀)
            (((coherentMarkedStraighteningFunctor idI).obj E').diagram.presheaf.value intervalV₀) =
        snd (Δ[1] : SSet.{u}) Δ[1] ≫ intervalStraighteningV₀ObjIso.{u}.hom :=
      tensorHom_snd intervalStraighteningV₀ObjIso.{u}.hom intervalStraighteningV₀ObjIso.{u}.hom
    rw [hts, ← Category.assoc]
    have hnat : (coherentStraighteningPresheaf P.hom.hom extL).action p00 y ≫
        SimplicialPresheafDiagram.component (straighteningProdSecondCoord idI idI E E').hom p00 =
        ((p00 ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component
          (straighteningProdSecondCoord idI idI E E').hom y) ≫
        ((SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₂ intervalCat intervalCat)).obj
          ((coherentMarkedStraighteningFunctor idI).obj E').diagram).presheaf.action p00 y :=
      (straighteningProdSecondCoord idI idI E E').hom.action_naturality p00 y
    dsimp only [a, SimplicialPresheaf.translateSimplex]
    rw [Category.assoc, hnat]
    have hlift : lift g (straighteningJoinedEdge P.hom.hom extL f) ≫
        ((p00 ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component
          (straighteningProdSecondCoord idI idI E E').hom y) =
        lift g (straighteningJoinedEdge P.hom.hom extL f ≫
          SimplicialPresheafDiagram.component (straighteningProdSecondCoord idI idI E E').hom y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [← Category.assoc, hlift]
    have hP_hom : P.hom.hom = 𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
      change (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) = 𝟙 _
      simp
    refine (restrict_action_translateSimplex
      (SimplicialCategoryProduct.π₂ intervalCat intervalCat)
      ((coherentMarkedStraighteningFunctor idI).obj E').diagram p00 y g _).trans ?_
    have hlab2 : y.2 = straighteningEdgeLabel (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ snd _ _) := by
      dsimp only [y, straighteningEdgeLabel, straighteningLabel]
      have hπ := congrArg (fun F : _ ⟶ intervalCat.{u} ↦
        F.obj (vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f ≫ P.hom.hom))))
        (SimplicialCategoryProduct.pair_π₂ (coherentRealization.map (fst (Δ[1] : SSet.{u}) Δ[1]) ≫ idI)
          (coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1]) ≫ idI))
      change (SimplicialCategoryProduct.π₂ intervalCat intervalCat).obj
        (extL.obj (vertex coherentRealization coherentRealizationObjectsIso
          (P.hom.hom.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))))) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
      change (extL ≫ SimplicialCategoryProduct.π₂ intervalCat intervalCat).obj _ = _
      dsimp only [extL, exteriorProductLabel]
      rw [hπ]
      change (coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1])).obj _ = _
      rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hP_hom,
        Category.id_comp]
      rfl
    have hedge2 : straighteningJoinedEdge P.hom.hom extL f ≫
        SimplicialPresheafDiagram.component (straighteningProdSecondCoord idI idI E E').hom y =
        straighteningJoinedEdge (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ snd _ _) ≫
          eqToHom (congrArg (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value hlab2.symm) := by
      have hsecond := straighteningProdSecondCoord_component_eq_homMap idI idI E E' y
      rw [hsecond, straighteningJoinedEdge_eq, straighteningJoinedEdge_eq]
      simp only [Category.assoc]
      congr 1
      have hw2_c : coherentRealization.map P.hom.hom ≫ extL ≫
          SimplicialCategoryProduct.π₂ intervalCat intervalCat =
          coherentRealization.map (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
            coherentRealization.map (𝟙 (Δ[1] : SSet.{u})) ≫ idI := by
        dsimp only [extL, exteriorProductLabel]
        rw [SimplicialCategoryProduct.pair_π₂, ← Category.assoc,
          ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
          hP_hom]
        congr 2
      let c := generalConeMor P.hom.hom (𝟙 (Δ[1] : SSet.{u})) extL idI (snd _ _)
        (SimplicialCategoryProduct.π₂ intervalCat intervalCat) hw2_c
      have hcomp_c : straighteningJoinedSimplex P.hom.hom extL f ≫ c =
          straighteningJoinedSimplex (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ snd _ _) := by
        dsimp only [straighteningJoinedSimplex]
        rw [Category.assoc, generalConeMor_inl, ← coherentRealization.map_comp_assoc]
        congr 2
        rw [Category.assoc, ← simplicialJoinBifunctor.map_comp]
        congr 2
      have h12 := homMap_comp hcomp_c
        (straighteningJoinedEdge_obj_source P.hom.hom extL f)
        (straighteningJoinedEdge_obj_target P.hom.hom extL f)
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ hw2_c))
        (generalConeMor_apex _ _ _ _ _ _ hw2_c)
        ((straighteningJoinedEdge_obj_source (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ snd _ _)).trans
          (congrArg (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u})) idI).obj hlab2.symm))
        (straighteningJoinedEdge_obj_target (𝟙 (Δ[1] : SSet.{u})) idI (f ≫ snd _ _))
      erw [h12]
      simp only [homMap, Category.assoc, eqToHom_trans]
    rw [hedge2]
    have htr_cast : ∀ {z₁ z₂ : intervalCat.{u}} (hz : z₁ = z₂)
        (g₁ : (Δ[1] : SSet.{u}) ⟶ (intervalV₀.{u} ⟶[SSet.{u}] z₁))
        (u : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).value z₂),
        (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex g₁
          (u ≫ eqToHom (congrArg _ hz.symm)) =
        (coherentStraighteningPresheaf (𝟙 (Δ[1] : SSet.{u})) idI).translateSimplex
          ((isTerminal_intervalCat_hom intervalV₀ z₂ (Or.inl rfl)).from Δ[1]) u := by
      intro z₁ z₂ hz g₁ u; subst hz
      rw [eqToHom_refl, Category.comp_id]
      congr 1; exact (isTerminal_intervalCat_hom intervalV₀ z₁ (Or.inl rfl)).hom_ext _ _
    exact (htr_cast hlab2 _ _).trans (hOneCoord (f ≫ snd _ _))

/-- Helper for `coherentMarkedStraighteningProductComparison_edge_v₀v₀`: given explicit
isomorphisms `eL` and `eR` identifying `E.left` and `E'.left` with `St⁺_{idI}(·)(v₀)` whose
underlying maps are `intervalStraighteningV₀ObjIso.hom`, the product comparison at `(v₀, v₀)` is
in `MarkedSSet.absoluteCartesianEquivalences`. -/
private theorem coherentMarkedStraighteningProductComparison_edge_v₀v₀_aux
    (m m' : Set ((Δ[1] : SSet.{u}) ⟶ Δ[1]))
    (hm : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v ∈ m)
    (hm' : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v ∈ m')
    (eL : (intervalOverWith m hm).left ≅
      ((coherentMarkedStraighteningFunctor idI).obj (intervalOverWith m hm)).value intervalV₀)
    (heL : eL.hom.hom = intervalStraighteningV₀ObjIso.{u}.hom)
    (eR : (intervalOverWith m' hm').left ≅
      ((coherentMarkedStraighteningFunctor idI).obj (intervalOverWith m' hm')).value intervalV₀)
    (heR : eR.hom.hom = intervalStraighteningV₀ObjIso.{u}.hom) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI
          (intervalOverWith m hm) (intervalOverWith m' hm')) (intervalV₀, intervalV₀)) := by
  let E := intervalOverWith m hm
  let E' := intervalOverWith m' hm'
  let P := (MarkedSSet.exteriorProduct E').obj E
  let extL := exteriorProductLabel idI.{u} idI.{u}
  let s := MarkedSimplicialPresheafDiagram.component
    (coherentMarkedStraighteningProductComparison idI idI E E') p00
  have hs_cat : SSet.categoricalEquivalences s.hom := by
    have heq : s.hom =
        (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison idI idI
            intervalFlatOver.{u} intervalFlatOver.{u}) p00).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [s, unop_op]
        rw [productComparison_component_fst idI idI E E' p00]
        have hR := productComparison_component_fst idI idI intervalFlatOver intervalFlatOver p00
        change SimplicialPresheafDiagram.component (straighteningProdFirstCoord idI idI E E').hom p00 =
          (MarkedSimplicialPresheafDiagram.component
            (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00).hom ≫
          fst (((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver).diagram.presheaf.value p00.1)
              (((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver).diagram.presheaf.value p00.2)
        rw [hR]
        have h1 := straighteningProdFirstCoord_component_eq_homMap idI idI E E' p00
        have h2 := straighteningProdFirstCoord_component_eq_homMap idI idI
          intervalFlatOver.{u} intervalFlatOver.{u} p00
        exact h1.trans h2.symm
      · dsimp only [s, unop_op]
        rw [productComparison_component_snd idI idI E E' p00]
        have hR := productComparison_component_snd idI idI intervalFlatOver intervalFlatOver p00
        change SimplicialPresheafDiagram.component (straighteningProdSecondCoord idI idI E E').hom p00 =
          (MarkedSimplicialPresheafDiagram.component
            (coherentMarkedStraighteningProductComparison idI idI intervalFlatOver intervalFlatOver) p00).hom ≫
          snd (((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver).diagram.presheaf.value p00.1)
              (((coherentMarkedStraighteningFunctor idI).obj intervalFlatOver).diagram.presheaf.value p00.2)
        rw [hR]
        have h1 := straighteningProdSecondCoord_component_eq_homMap idI idI E E' p00
        have h2 := straighteningProdSecondCoord_component_eq_homMap idI idI
          intervalFlatOver.{u} intervalFlatOver.{u} p00
        exact h1.trans h2.symm
    rw [heq]
    exact categoricalEquivalences_universal_edge_v₀v₀
  let J := { f : (Δ[1] : SSet.{u}) ⟶ P.left.obj // f ∈ P.left.marked }
  let a : J → ((Δ[1] : SSet.{u}) ⟶
      (((coherentMarkedStraighteningFunctor extL).obj P).value p00).obj) := fun j ↦
    let y := straighteningEdgeLabel P.hom.hom extL j.1
    let g := (isTerminal_IProdI_hom p00 y (Or.inl rfl) (Or.inl rfl)).from Δ[1]
    (coherentStraighteningPresheaf P.hom.hom extL).translateSimplex g
      (straighteningJoinedEdge P.hom.hom extL j.1)
  let eTgt : P.left ≅
      ((coherentMarkedStraighteningFunctor idI).obj E).value intervalV₀ ⊗
      ((coherentMarkedStraighteningFunctor idI).obj E').value intervalV₀ :=
    eL ⊗ᵢ eR
  refine MarkedSSet.absoluteCartesianEquivalences_of_edgeFamilies s hs_cat a ?_ ?_ ?_
  · intro j
    exact ⟨j.1, j.2, _, rfl⟩
  · intro e he
    rcases he with ⟨f, hf, g, rfl⟩
    refine Or.inl ⟨⟨f, hf⟩, ?_⟩
    dsimp only [a]
    congr 1
    exact (isTerminal_IProdI_hom p00 _ (Or.inl rfl) (Or.inl rfl)).hom_ext _ _
  · intro e he
    let f : (Δ[1] : SSet.{u}) ⟶ P.left.obj := e ≫ eTgt.inv.hom
    have hf : f ∈ P.left.marked := eTgt.inv.map_mem he
    refine Or.inl ⟨⟨f, hf⟩, ?_⟩
    have htr := translate_joinedEdge_comp_s0_v₀v₀ m m' hm hm' f
    have hTgt_hom : eTgt.hom.hom =
        (intervalStraighteningV₀ObjIso.{u}.hom ⊗ₘ intervalStraighteningV₀ObjIso.{u}.hom) := by
      change eL.hom.hom ⊗ₘ eR.hom.hom = _
      rw [heL, heR]
    exact htr.trans (by
      rw [← hTgt_hom]
      have hinv : (eTgt.inv ≫ eTgt.hom).hom = 𝟙 _ := by
        rw [Iso.inv_hom_id, MarkedSSet.id_hom]
      change (e ≫ eTgt.inv.hom) ≫ eTgt.hom.hom = e
      rw [Category.assoc, ← MarkedSSet.comp_hom, hinv]
      exact Category.comp_id e)

/-- **All four universal edge-edge cases at `(v₀, v₀)`**: for `E, E' ∈ {intervalFlatOver,
intervalSharpOver}`, `coherentMarkedStraighteningProductComparison idI idI E E'` at `(v₀, v₀)`
is in `MarkedSSet.absoluteCartesianEquivalences`. -/
theorem coherentMarkedStraighteningProductComparison_edge_v₀v₀
    (E E' : MarkedSSetOver (Δ[1] : SSet.{u}))
    (hE : E = intervalFlatOver ∨ E = intervalSharpOver)
    (hE' : E' = intervalFlatOver ∨ E' = intervalSharpOver) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison idI idI E E') (intervalV₀, intervalV₀)) := by
  rcases hE with rfl | rfl <;> rcases hE' with rfl | rfl
  · exact coherentMarkedStraighteningProductComparison_edge_v₀v₀_aux _ _ _ _
      intervalFlatStraighteningV₀Iso rfl intervalFlatStraighteningV₀Iso rfl
  · exact coherentMarkedStraighteningProductComparison_edge_v₀v₀_aux _ _ _ _
      intervalFlatStraighteningV₀Iso rfl intervalSharpStraighteningV₀Iso rfl
  · exact coherentMarkedStraighteningProductComparison_edge_v₀v₀_aux _ _ _ _
      intervalSharpStraighteningV₀Iso rfl intervalFlatStraighteningV₀Iso rfl
  · exact coherentMarkedStraighteningProductComparison_edge_v₀v₀_aux _ _ _ _
      intervalSharpStraighteningV₀Iso rfl intervalSharpStraighteningV₀Iso rfl

/-- **HTT Proposition 3.2.1.13** (April 9, 2017, printed p. 176,
[PDF p. 194](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194)):
For arbitrary simplicial sets `S, S'`, small simplicial categories `B, B'`, simplicial functors
`φ : C[S] ⟶ B` and `φ' : C[S'] ⟶ B'`, and marked simplicial sets `M ∈ (Set⁺_Δ)/S` and
`M' ∈ (Set⁺_Δ)/S'`, the natural comparison morphism
`coherentMarkedStraighteningProductComparison φ φ' M M' : St⁺_{φ ⊠ φ'}(M × M') ⟶ St⁺_φ(M) ⊠ St⁺_{φ'}(M')`
is an objectwise Cartesian equivalence (`MarkedSSet.absoluteCartesianEquivalences` at every object
`x` of `B × B'`). -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence
    {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.{u}.obj S ⟶ B)
    (φ' : coherentRealization.{u}.obj S' ⟶ B')
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S')
    (x : SimplicialCategoryProduct.obj B B') :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M M') x) := by
  have hEdge (E E' : MarkedSSetOver (Δ[1] : SSet.{u}))
      (hE : E = intervalFlatOver ∨ E = intervalSharpOver)
      (hE' : E' = intervalFlatOver ∨ E' = intervalSharpOver)
      (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S') :
      MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison φ φ'
            ((Over.map (MarkedSSet.sharp.map p)).obj E)
            ((Over.map (MarkedSSet.sharp.map p')).obj E')) x) :=
    (coherentMarkedStraighteningProductComparison_sourceChange φ φ' p p' E E' x).2
      (coherentMarkedStraighteningProductComparison_edge_of_v₀v₀
        (coherentRealization.map p ≫ φ) (coherentRealization.map p' ≫ φ') E E' hE hE'
        (coherentMarkedStraighteningProductComparison_edge_v₀v₀ E E' hE hE') x)
  have hTransferIso {N₁ N₂ : MarkedSSetOver S} {N₁' N₂' : MarkedSSetOver S'}
      (e : N₁ ≅ N₂) (e' : N₁' ≅ N₂')
      (h : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison φ φ' N₁ N₁') x)) :
      MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison φ φ' N₂ N₂') x) := by
    have hL := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x)
      (coherentMarkedStraighteningProductComparison_natural_left φ φ' e.hom N₁')
    have hR := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x)
      (coherentMarkedStraighteningProductComparison_natural_right φ φ' N₂ e'.hom)
    rw [MarkedSimplicialPresheafDiagram.component_comp, MarkedSimplicialPresheafDiagram.component_comp] at hL hR
    have hIsoML : IsIso ((MarkedSSet.exteriorProduct N₁').map e.hom) :=
      (MarkedSSet.exteriorProduct N₁').map_isIso e.hom
    have hIsoMR : IsIso (markedExteriorProductMapRight N₂ e'.hom) :=
      (markedExteriorProductRightFunctor N₂).map_isIso e'.hom
    have hIsoStL : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
          ((MarkedSSet.exteriorProduct N₁').map e.hom)) x) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
    have hIsoStR : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
          (markedExteriorProductMapRight N₂ e'.hom)) x) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
    have hIsoOutL : IsIso (MarkedSimplicialPresheafDiagram.component
        (MarkedSimplicialPresheafDiagram.exteriorProductMap
          ((coherentMarkedStraighteningFunctor φ).map e.hom)
          (𝟙 ((coherentMarkedStraighteningFunctor φ').obj N₁'))) x) := by
      rw [MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
        MarkedSimplicialPresheafDiagram.component_id]
      have h1 : IsIso (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ).map e.hom) x.1) :=
        (MarkedSimplicialPresheafDiagram.evaluateAt x.1).map_isIso _
      exact Iso.isIso_hom (asIso (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ).map e.hom) x.1) ⊗ᵢ Iso.refl _)
    have hIsoOutR : IsIso (MarkedSimplicialPresheafDiagram.component
        (MarkedSimplicialPresheafDiagram.exteriorProductMap
          (𝟙 ((coherentMarkedStraighteningFunctor φ).obj N₂))
          ((coherentMarkedStraighteningFunctor φ').map e'.hom)) x) := by
      rw [MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
        MarkedSimplicialPresheafDiagram.component_id]
      have h2 : IsIso (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ').map e'.hom) x.2) :=
        (MarkedSimplicialPresheafDiagram.evaluateAt x.2).map_isIso _
      exact Iso.isIso_hom (Iso.refl _ ⊗ᵢ asIso (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ').map e'.hom) x.2))
    have hMid : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison φ φ' N₂ N₁') x) :=
      MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
        (hL.symm ▸ MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ h
          (MarkedSSet.absoluteCartesianEquivalences.of_isIso _))
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
      (hR.symm ▸ MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hMid
        (MarkedSSet.absoluteCartesianEquivalences.of_isIso _))
  let eFlat {T : SSet.{u}} (p : (Δ[1] : SSet.{u}) ⟶ T) :
      (Over.map (MarkedSSet.sharp.map p)).obj intervalFlatOver.{u} ≅
        MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p :=
    Over.isoMk (Iso.refl _) (MarkedSSet.hom_ext (Category.id_comp p))
  let eSharp {T : SSet.{u}} (p : (Δ[1] : SSet.{u}) ⟶ T) :
      (Over.map (MarkedSSet.sharp.map p)).obj intervalSharpOver.{u} ≅
        MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p :=
    Over.isoMk (Iso.refl _) (MarkedSSet.hom_ext (Category.id_comp p))
  exact coherentMarkedStraighteningProductComparison_cartesianEquivalence_of_point_and_edge
    φ φ' x
    (fun p N' ↦ by
      have : IsIso (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p) N') :=
        isIso_coherentMarkedStraighteningProductComparison_point_left φ φ' p N'
      have : IsIso (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison φ φ'
            (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p) N') x) :=
        (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
      exact MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
    (fun N p' ↦ by
      have : IsIso (coherentMarkedStraighteningProductComparison φ φ' N
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p')) :=
        isIso_coherentMarkedStraighteningProductComparison_point_right φ φ' N p'
      have : IsIso (MarkedSimplicialPresheafDiagram.component
          (coherentMarkedStraighteningProductComparison φ φ' N
            (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p')) x) :=
        (MarkedSimplicialPresheafDiagram.evaluateAt x).map_isIso _
      exact MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
    (fun p p' ↦ hTransferIso (eFlat p) (eFlat p')
      (hEdge intervalFlatOver intervalFlatOver (Or.inl rfl) (Or.inl rfl) p p'))
    (fun p p' ↦ hTransferIso (eFlat p) (eSharp p')
      (hEdge intervalFlatOver intervalSharpOver (Or.inl rfl) (Or.inr rfl) p p'))
    (fun p p' ↦ hTransferIso (eSharp p) (eFlat p')
      (hEdge intervalSharpOver intervalFlatOver (Or.inr rfl) (Or.inl rfl) p p'))
    (fun p p' ↦ hTransferIso (eSharp p) (eSharp p')
      (hEdge intervalSharpOver intervalSharpOver (Or.inr rfl) (Or.inr rfl) p p'))
    M M'

end FullProposition

end

end HigherToposTheory




