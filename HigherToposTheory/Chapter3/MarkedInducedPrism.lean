module

public import HigherToposTheory.Chapter3.MarkedPushoutProducts

/-!
# Prisms with the induced marking

The prism on a subcomplex with the marking induced from its ambient marked
simplicial set is a marked pushout-product with the terminal endpoint.
It is the replacement prism in the extension step of
[HTT Proposition 3.1.3.5, printed p. 157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable (X : MarkedSSet.{u}) (A : X.obj.Subcomplex)

/-- The time-one face in the prism, with the ambient marking on its first factor. -/
def inducedPrismEnd :
    X ⊗ sharp.obj (terminalEndpoint : SSet.{u}) ⟶ markedPrism X A where
  hom := Subcomplex.unionProd.ι₁ A terminalEndpoint
  map_mem {e} he := by
    have h (z : (Δ[1] : SSet.{u}) ⟶ X.obj ⊗ (terminalEndpoint : SSet.{u})) :
        (z ≫ Subcomplex.unionProd.ι₁ A terminalEndpoint ≫ (A.unionProd terminalEndpoint).ι) ≫
          fst X.obj Δ[1] = z ≫ fst _ _ := by
      rw [Category.assoc, Subcomplex.unionProd.ι₁_ι, whiskerLeft_fst]
    exact ⟨(congrArg (· ∈ X.marked) (h e)).mpr he.1, trivial⟩

/-- The prism on the subcomplex, with the induced marking on its first factor. -/
def inducedPrismSide :
    X.comap A.ι ⊗ sharp.obj Δ[1] ⟶ markedPrism X A where
  hom := Subcomplex.unionProd.ι₂ A terminalEndpoint
  map_mem {e} he := by
    have h (z : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}) ⊗ Δ[1]) :
        (z ≫ Subcomplex.unionProd.ι₂ A terminalEndpoint ≫ (A.unionProd terminalEndpoint).ι) ≫
          fst X.obj Δ[1] = (z ≫ fst _ _) ≫ A.ι := by
      rw [Category.assoc, Subcomplex.unionProd.ι₂_ι, whiskerRight_fst, Category.assoc]
    exact ⟨(congrArg (· ∈ X.marked) (h e)).mpr he.1, trivial⟩

/-- The time-one face and the prism on the subcomplex glue along their common endpoint. -/
theorem isPushout_inducedPrism :
    IsPushout (X.comapHom A.ι ▷ sharp.obj (terminalEndpoint : SSet.{u}))
      (X.comap A.ι ◁ terminalEndpointInclusion) (inducedPrismEnd X A) (inducedPrismSide X A) := by
  refine isPushout_of_isPushout_hom ?_ ?_
  · simp only [whiskerRight_hom, whiskerLeft_hom]
    exact Subcomplex.unionProd.isPushout A terminalEndpoint
  · intro e he
    let ι := (A.unionProd terminalEndpoint).ι
    have hx : e ≫ ι ≫ fst X.obj Δ[1] ∈ X.marked := by
      rw [← Category.assoc]
      exact he.1
    have hmem : SSet.yonedaEquiv (e ≫ ι) ∈ (A.unionProd terminalEndpoint).obj (op ⦋1⦌) := by
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv e).2
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hmem with hT | hA
    · have hT' : Subcomplex.range (e ≫ ι ≫ snd _ _) ≤ terminalEndpoint := by
        rw [← Category.assoc, Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
          SSet.yonedaEquiv_comp]
        exact hT
      refine Or.inl ⟨lift (e ≫ ι ≫ fst _ _) (Subcomplex.lift _ hT'), ⟨?_, trivial⟩, ?_⟩
      · change lift _ _ ≫ fst _ _ ∈ X.marked
        rw [lift_fst]
        exact hx
      · change _ ≫ Subcomplex.unionProd.ι₁ A terminalEndpoint = e
        apply (cancel_mono ι).1
        rw [Category.assoc, Subcomplex.unionProd.ι₁_ι]
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι]
    · have hA' : Subcomplex.range (e ≫ ι ≫ fst _ _) ≤ A := by
        rw [← Category.assoc, Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
          SSet.yonedaEquiv_comp]
        exact hA
      refine Or.inr (Or.inl ⟨lift (Subcomplex.lift _ hA') (e ≫ ι ≫ snd _ _), ⟨?_, trivial⟩, ?_⟩)
      · change (lift _ _ ≫ fst _ _) ≫ A.ι ∈ X.marked
        rw [lift_fst, Subcomplex.lift_ι]
        exact hx
      · change _ ≫ Subcomplex.unionProd.ι₂ A terminalEndpoint = e
        apply (cancel_mono ι).1
        rw [Category.assoc, Subcomplex.unionProd.ι₂_ι]
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι]

@[reassoc]
theorem inducedPrismEnd_comp :
    inducedPrismEnd X A ≫ markedPrismInclusion X A = X ◁ terminalEndpointInclusion :=
  hom_ext rfl

@[reassoc]
theorem inducedPrismSide_comp :
    inducedPrismSide X A ≫ markedPrismInclusion X A = X.comapHom A.ι ▷ sharp.obj Δ[1] :=
  hom_ext rfl

/-- The chosen pushout-product has the actual prism with the induced marking as its domain. -/
@[expose]
noncomputable def markedInducedPrismPushoutObjObj :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj (X.comapHom A.ι) terminalEndpointInclusion where
  pt := markedPrism X A
  inl := inducedPrismEnd X A
  inr := inducedPrismSide X A
  isPushout := isPushout_inducedPrism X A
  ι := markedPrismInclusion X A
  inl_ι := inducedPrismEnd_comp X A
  inr_ι := inducedPrismSide_comp X A

private theorem lastHornOne_eq_terminalEndpoint :
    (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) = terminalEndpoint := by
  ext m x
  obtain ⟨⟨d⟩⟩ := m
  rw [mem_horn_iff_notMem_range, mem_terminalEndpoint]
  constructor
  · rintro ⟨j, hj, hn⟩ k
    change j ≠ (1 : Fin 2) at hj
    have hj' : j = 0 := by
      have hval : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
      apply Fin.ext
      change (j : ℕ) = 0
      omega
    have hk : x k ≠ 0 := fun h ↦ hn ⟨k, h.trans hj'.symm⟩
    have hval : (x k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    apply Fin.ext
    change (x k : ℕ) = 1
    omega
  · intro h
    refine ⟨0, by decide, ?_⟩
    rintro ⟨k, hk⟩
    exact (by decide : (1 : Fin 2) ≠ 0) ((h k).symm.trans hk)

/-- The inclusion `{1}♯ ⊆ (Δ¹)♯` is marked anodyne. It is the generator of type (2) of
HTT Definition 3.1.1.1 for `Λ¹₁ ⊆ Δ¹`. -/
theorem markedAnodyne_terminalEndpoint :
    markedAnodyne terminalEndpointInclusion.{u} := by
  let e := Subcomplex.eqToIso lastHornOne_eq_terminalEndpoint.{u}
  let left : (stdSimplexFinalEdgeMarked.{u} 0).comap Λ[1, Fin.last 1].ι ≅
      sharp.obj (terminalEndpoint : SSet.{u}) :=
    { hom := ⟨e.hom, fun _ ↦ trivial⟩
      inv := ⟨e.inv, fun _ ↦ mem_stdSimplexFinalEdgeMarked_zero _⟩
      hom_inv_id := hom_ext e.hom_inv_id
      inv_hom_id := hom_ext e.inv_hom_id }
  let right : stdSimplexFinalEdgeMarked.{u} 0 ≅ sharp.obj Δ[1] :=
    { hom := ⟨𝟙 _, fun _ ↦ trivial⟩
      inv := ⟨𝟙 _, fun _ ↦ mem_stdSimplexFinalEdgeMarked_zero _⟩
      hom_inv_id := hom_ext (Category.id_comp _)
      inv_hom_id := hom_ext (Category.id_comp _) }
  let comparison : Arrow.mk (lastHornInclusion.{u} 0) ≅ Arrow.mk terminalEndpointInclusion :=
    Arrow.isoMk left right (hom_ext (by
      change (Λ[1, Fin.last 1]).ι ≫ 𝟙 _ = e.hom ≫ terminalEndpoint.ι
      rw [Category.comp_id, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]))
  exact (markedAnodyne.arrow_iso_iff comparison).1 (markedAnodyne_lastHornInclusion 0)

/-- The prism on a subcomplex with the induced markings is marked anodyne. -/
theorem markedAnodyne_markedPrismInclusion (X : MarkedSSet.{u}) (A : X.obj.Subcomplex) :
    markedAnodyne (markedPrismInclusion X A) :=
  (markedAnodyne_pushoutProduct_iff (markedInducedPrismPushoutObjObj X A)).1
    (markedAnodyne_pushoutProduct_comm.1 (markedAnodyne_pushoutProduct markedAnodyne_terminalEndpoint
      ((cofibrations_iff (X.comapHom A.ι)).2 (inferInstanceAs (Mono A.ι)))))

end

end HigherToposTheory.MarkedSSet
