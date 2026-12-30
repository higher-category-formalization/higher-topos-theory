module

import HigherToposTheory.Chapter5.FreeCocompletionTransitivity
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.FiniteColimits

/-!
# Examples for HTT Proposition 5.3.6.11 (transitivity of free cocompletions on products)

1. **Concrete `n = 2` presheaf product witness**:
   For `C 0 = Δ[0]` and `C 1 = Δ[1]` (lifted to universe `1`), with `P i = printedPresheaves (A i)`
   and `j i = printedYonedaEmbedding (A i)` (with `j 0` proved not to be a categorical equivalence),
   the restriction along `Limits.Pi.map j` is a categorical equivalence on every cocomplete target,
   and `u₂ : ∏ᶜ P ⟶ printedPresheaves (∏ᶜ A)` constructed from this equivalence realizes the
   iterated free cocompletion `P^{smallShapes}_{R'₀ ⊠ R'₁}(∏ᶜ P)`, yielding via
   `IsFreeCocompletion.finProduct_transitivity` and
   `IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison` that every
   `smallShapes`-colimit-preserving comparison (in particular `𝟙 _`) is a categorical equivalence.
2. **Concrete `n = 0` boundary witness**:
   At `n = 0` with `𝒦 = 𝒦' = ⊥` and `W = ∏ᶜ Fin.elim0`, `IsFreeCocompletion.finProduct_transitivity`
   yields a closed witness on the empty product without extra hypotheses.
3. **Negative control (necessity of `𝒦 ≤ 𝒦'`)**:
   For `𝒦 = smallShapes.{0, 1}` and `𝒦' = ⊥`, the discrete two-object Kan complex
   `D = (discreteKan (ULift.{1} (Fin 2))).obj` vacuously has `⊥`-indexed colimits, yet
   `Fun_{R'}(printedPresheaves Δ[0], D)` is empty while `Fun_∅(Δ[0], D)` is nonempty, so no
   categorical equivalence exists between them.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.FreeCocompletionTransitivity

noncomputable section

/-- The `n = 2` pair of small simplicial sets `(Δ[0], Δ[1])`. -/
private abbrev pairSmall : Fin 2 → SSet.{0} :=
  Fin.cases (Δ[0] : SSet.{0}) (fun _ ↦ (Δ[1] : SSet.{0}))

private abbrev pairLifted : Fin 2 → SSet.{1} :=
  fun i ↦ SSet.uliftFunctor.{1, 0}.obj (pairSmall i)

private abbrev pairPresheaves : Fin 2 → SSet.{1} :=
  fun i ↦ printedPresheaves (pairSmall i)

private abbrev pairYoneda : ∀ i : Fin 2, pairLifted i ⟶ pairPresheaves i :=
  fun i ↦ printedYonedaEmbedding (pairSmall i)

private abbrev pairColimR' : ∀ i : Fin 2, DiagramCollection (pairPresheaves i) :=
  fun i ↦ colimitDiagramsIndexedBy smallShapes.{0, 1} (pairPresheaves i)

/-- The canonical isomorphism `(∏ᶜ (ulift ∘ pairSmall)) ≅ ulift (∏ᶜ pairSmall)`. -/
private def pairLiftedProdIso :
    (∏ᶜ pairLifted) ≅ SSet.uliftFunctor.{1, 0}.obj (∏ᶜ pairSmall) :=
  (PreservesProduct.iso SSet.uliftFunctor.{1, 0} pairSmall).symm

/-- The `n = 2` finite-product diagram collection with empty component collections is empty. -/
private theorem finProductDiagramCollection_empty {n : ℕ} (C : Fin n → SSet.{1}) :
    finProductDiagramCollection C (fun _ ↦ (∅ : DiagramCollection _)) = ∅ := by
  ext ⟨K, d⟩
  simp only [finProductDiagramCollection, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, hmem, _⟩
  exact hmem

/-- `printedYonedaEmbedding (Δ[0] : SSet.{0})` is not a categorical equivalence: its source has
a single vertex, while its target `printedPresheaves Δ[0] ≅ spaces.{0}` has non-isomorphic
objects `discreteKan PEmpty` and `discreteKan PUnit` distinguished by `spacesπ₀`. -/
theorem printedYoneda_point_not_categoricalEquivalence :
    ¬ categoricalEquivalences (printedYonedaEmbedding (Δ[0] : SSet.{0})) := by
  intro heq
  let f : SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0}) ⟶ spaces.{0} :=
    printedYonedaEmbedding (Δ[0] : SSet.{0}) ≫ presheaves.pointIso.hom
  have hf : categoricalEquivalences f :=
    categoricalEquivalences.comp_mem _ _ heq
      (@MorphismProperty.of_isIso _ _ categoricalEquivalences _ _ _ _
        presheaves.pointIso.hom presheaves.pointIso.isIso_hom)
  have : (SSet.mapHomotopyCategory f).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf).isEquivalence_mapHomotopyCategory
  let xEmpty : spaces.{0} _⦋0⦌ := spaces.vertexEquiv.symm (discreteKan PEmpty.{1})
  let xUnit : spaces.{0} _⦋0⦌ := spaces.vertexEquiv.symm (discreteKan PUnit.{1})
  obtain ⟨aEmpty, ⟨eEmpty⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory f) (HomotopyCategory.mk xEmpty)
  obtain ⟨aUnit, ⟨eUnit⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory f) (HomotopyCategory.mk xUnit)
  have haEq : aEmpty = aUnit := by
    apply HomotopyCategory.objEquiv.injective
    exact ULift.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  let e : HomotopyCategory.mk xUnit ≅ HomotopyCategory.mk xEmpty :=
    eUnit.symm ≪≫ eqToIso (congrArg (SSet.mapHomotopyCategory f).obj haEq.symm) ≪≫ eEmpty
  have hmap : π₀ (spaces.vertexEquiv xUnit).obj → π₀ (spaces.vertexEquiv xEmpty).obj :=
    spacesπ₀.map e.hom
  have hu : π₀ (spaces.vertexEquiv xUnit).obj := by
    rw [Equiv.apply_symm_apply]
    exact (π₀DiscreteKanEquiv PUnit.{1}).symm PUnit.unit
  have he : π₀ (discreteKan PEmpty.{1}).obj := by
    have := hmap hu
    rwa [Equiv.apply_symm_apply] at this
  exact (π₀DiscreteKanEquiv PEmpty.{1} he).elim

/-- **Concrete `n = 2` witness for HTT Proposition 5.3.6.11**:
For `C = (ulift Δ[0], ulift Δ[1])`, `P = (P(Δ[0]), P(Δ[1]))`, `j i = printedYonedaEmbedding`,
and `W = P(Δ[0] × Δ[1])`:
1. Precomposition with `Limits.Pi.map j` induces a categorical equivalence
   `Fun_{R'₀ ⊠ R'₁}(P(Δ[0]) × P(Δ[1]), D) ⟶ Fun_{∅ ⊠ ∅}(ulift Δ[0] × ulift Δ[1], D)`
   for every cocomplete target `D`.
2. There exists a functor `u₂ : P(Δ[0]) × P(Δ[1]) ⟶ P(Δ[0] × Δ[1])` exhibiting
   `P(Δ[0] × Δ[1])` as `P^{smallShapes}_{R'₀ ⊠ R'₁}(P(Δ[0]) × P(Δ[1]))` whose restriction
   along `Limits.Pi.map j` is homotopic to the Yoneda embedding of `Δ[0] × Δ[1]`.
3. Applying `IsFreeCocompletion.finProduct_transitivity` and
   `IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison` proves that
   `Limits.Pi.map j ≫ u₂` has the universal property and that the canonical comparison
   `𝟙 W : W ⟶ W` satisfies `SimplicialMap.IsCategoricalEquivalence`. -/
theorem presheaf_product_transitivity :
    ∃ u₂ : (∏ᶜ pairPresheaves) ⟶ printedPresheaves (∏ᶜ pairSmall),
      IsFreeCocompletion smallShapes.{0, 1}
        (finProductDiagramCollection pairPresheaves pairColimR') u₂ ∧
      IsFreeCocompletion smallShapes.{0, 1}
        (finProductDiagramCollection pairLifted (fun _ ↦ ∅))
        (Limits.Pi.map pairYoneda ≫ u₂) ∧
      AreHomotopic (Limits.Pi.map pairYoneda ≫ u₂)
        (pairLiftedProdIso.hom ≫ printedYonedaEmbedding (∏ᶜ pairSmall)) ∧
      SimplicialMap.IsCategoricalEquivalence (𝟙 (printedPresheaves (∏ᶜ pairSmall))) := by
  let 𝒦 := smallShapes.{0, 1}
  let R : ∀ i : Fin 2, DiagramCollection (pairLifted i) := fun _ ↦ ∅
  have hR : ∀ i x, x ∈ R i → 𝒦 x.1 := fun _ _ h ↦ h.elim
  have hj : ∀ i : Fin 2, IsFreeCocompletion 𝒦 (R i) (pairYoneda i) :=
    fun i ↦ isFreeCocompletion_printedYonedaEmbedding (pairSmall i)
  let W := printedPresheaves (∏ᶜ pairSmall)
  let u₁ : (∏ᶜ pairLifted) ⟶ W := pairLiftedProdIso.hom ≫ printedYonedaEmbedding (∏ᶜ pairSmall)
  have hu₁ : IsFreeCocompletion 𝒦 (finProductDiagramCollection pairLifted R) u₁ := by
    rw [finProductDiagramCollection_empty]
    have hbase := isFreeCocompletion_printedYonedaEmbedding (∏ᶜ pairSmall)
    refine IsFreeCocompletion.empty_iff.2 ⟨hbase.quasicategory, hbase.admits, fun D _ hD ↦ ?_⟩
    have h1 := (IsFreeCocompletion.empty_iff.1 hbase).2.2 D hD
    have hpre : (functorsPreservingColimits 𝒦 W D).ι ≫ (pre u₁).app D =
        ((functorsPreservingColimits 𝒦 W D).ι ≫
          (pre (printedYonedaEmbedding (∏ᶜ pairSmall))).app D) ≫
          (pre pairLiftedProdIso.hom).app D := by
      dsimp only [u₁]
      rw [Category.assoc, ← NatTrans.comp_app, ← pre_map]
    rw [hpre]
    have hiso : IsIso ((pre pairLiftedProdIso.hom).app D) := by
      refine ⟨(pre pairLiftedProdIso.inv).app D, ?_, ?_⟩
      · rw [← NatTrans.comp_app, ← pre_map, pairLiftedProdIso.inv_hom_id, pre_id]; rfl
      · rw [← NatTrans.comp_app, ← pre_map, pairLiftedProdIso.hom_inv_id, pre_id]; rfl
    exact categoricalEquivalences.comp_mem _ _ h1 (categoricalEquivalences.of_isIso _)
  have hWadmits : AdmitsColimitsIndexedBy 𝒦 W := hu₁.admits
  obtain ⟨rW, hrW, hrWw⟩ := categoricalEquivalences_finProduct_restriction
    (le_refl 𝒦) hR hj hWadmits
  let : (functorsCarryingToColimits (finProductDiagramCollection pairPresheaves pairColimR') W :
      SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (functorsCarryingToColimits (finProductDiagramCollection pairLifted R) W :
      SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  have hu₁_mem : functionSpaceVertexEquiv (∏ᶜ pairLifted) W u₁ ∈
      (functorsCarryingToColimits (finProductDiagramCollection pairLifted R) W).obj (op ⦋0⦌) :=
    (functionSpaceVertexEquiv_mem_functorsCarryingToColimits u₁).2 hu₁.carriesToColimits
  have : (SSet.mapHomotopyCategory rW).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences rW hrWw).isEquivalence_mapHomotopyCategory
  let y : (functorsCarryingToColimits (finProductDiagramCollection pairLifted R) W : SSet.{1}).HomotopyCategory :=
    HomotopyCategory.mk ⟨functionSpaceVertexEquiv (∏ᶜ pairLifted) W u₁, hu₁_mem⟩
  obtain ⟨x, ⟨ex⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory rW) y
  let x₀ := HomotopyCategory.objEquiv x
  obtain ⟨u₂, hu₂_eq⟩ := (functionSpaceVertexEquiv (∏ᶜ pairPresheaves) W).surjective x₀.val
  have hhomot : AreHomotopic (Limits.Pi.map pairYoneda ≫ u₂) u₁ := by
    apply (areHomotopic_iff_nonempty_iso _ _).2
    have hval : (rW.app (op ⦋0⦌) x₀).val =
        functionSpaceVertexEquiv (∏ᶜ pairLifted) W (Limits.Pi.map pairYoneda ≫ u₂) := by
      have h1 := congrArg (fun k : (functorsCarryingToColimits
          (finProductDiagramCollection pairPresheaves pairColimR') W : SSet.{1}) ⟶
          ((ihom (∏ᶜ pairLifted)).obj W) ↦ k.app (op ⦋0⦌) x₀) hrW
      change (rW.app (op ⦋0⦌) x₀).val = ((pre (Limits.Pi.map pairYoneda)).app W).app (op ⦋0⦌) x₀.val at h1
      rw [h1, ← hu₂_eq, functionSpaceVertexEquiv_pre]
    have he := (SSet.mapHomotopyCategory
      (functorsCarryingToColimits (finProductDiagramCollection pairLifted R) W).ι).mapIso ex
    refine ⟨?_⟩
    have hsrc : (SSet.mapHomotopyCategory
        (functorsCarryingToColimits (finProductDiagramCollection pairLifted R) W).ι).obj
        ((SSet.mapHomotopyCategory rW).obj x) =
        HomotopyCategory.mk (functionSpaceVertexEquiv (∏ᶜ pairLifted) W
          (Limits.Pi.map pairYoneda ≫ u₂)) := by
      apply HomotopyCategory.objEquiv.injective
      exact hval
    have htgt : (SSet.mapHomotopyCategory
        (functorsCarryingToColimits (finProductDiagramCollection pairLifted R) W).ι).obj y =
        HomotopyCategory.mk (functionSpaceVertexEquiv (∏ᶜ pairLifted) W u₁) := rfl
    exact eqToIso hsrc.symm ≪≫ he ≪≫ eqToIso htgt
  have hu₁' : IsFreeCocompletion 𝒦 (finProductDiagramCollection pairLifted R)
      (Limits.Pi.map pairYoneda ≫ u₂) :=
    hu₁.of_areHomotopic hhomot.symm
  have hu₂ : IsFreeCocompletion 𝒦 (finProductDiagramCollection pairPresheaves pairColimR') u₂ := by
    refine ⟨hu₁.quasicategory, hu₁.admits, fun D _ hD ↦ ?_⟩
    obtain ⟨rAll, hrAll, hrAllw⟩ := hu₁'.equivalence D hD
    obtain ⟨rRes, hrRes, hrResw⟩ := categoricalEquivalences_finProduct_restriction
      (le_refl 𝒦) hR hj hD
    have hu₂_car : CarriesToColimits (finProductDiagramCollection pairPresheaves pairColimR') u₂ := by
      have hx₀ := x₀.property
      rw [← hu₂_eq, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx₀
      exact hx₀
    have hR' : ∀ z ∈ finProductDiagramCollection pairPresheaves pairColimR', 𝒦 z.1 := by
      rintro ⟨K, d⟩ ⟨i, p, _, ⟨hK, _⟩, _⟩
      exact hK
    let r₂ : (functorsPreservingColimits 𝒦 W D : SSet.{1}) ⟶
        functorsCarryingToColimits (finProductDiagramCollection pairPresheaves pairColimR') D :=
      freeCocompletionRestriction hR' hu₂_car D
    have hr₂ : r₂ ≫ (functorsCarryingToColimits
          (finProductDiagramCollection pairPresheaves pairColimR') D).ι =
        (functorsPreservingColimits 𝒦 W D).ι ≫ (pre u₂).app D :=
      freeCocompletionRestriction_ι hR' hu₂_car D
    have hcomp : r₂ ≫ rRes = rAll := by
      apply (cancel_mono (functorsCarryingToColimits
        (finProductDiagramCollection pairLifted R) D).ι).1
      rw [Category.assoc, hrRes, ← Category.assoc, hr₂, Category.assoc, hrAll,
        ← NatTrans.comp_app, ← pre_map]
    refine ⟨r₂, hr₂, ?_⟩
    exact categoricalEquivalences.of_postcomp r₂ rRes hrResw (hcomp.symm ▸ hrAllw)
  have hidEquiv : SimplicialMap.IsCategoricalEquivalence (𝟙 W) :=
    IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison (le_refl 𝒦) hR hj hu₁ hu₂
      (.id 𝒦 W) (by rw [Category.comp_id]; exact hhomot.symm)
  exact ⟨u₂, hu₂, IsFreeCocompletion.finProduct_transitivity (le_refl 𝒦) hR hj hu₂,
    hhomot, hidEquiv⟩

/-- **Concrete `n = 0` boundary witness**: with `𝒦 = 𝒦' = ⊥` and `W = ∏ᶜ Fin.elim0`,
`IsFreeCocompletion.finProduct_transitivity` yields a closed witness on the empty product. -/
theorem finProduct_transitivity_zero :
    IsFreeCocompletion (⊥ : ObjectProperty SSet.{1})
      (finProductDiagramCollection (Fin.elim0 : Fin 0 → SSet.{1}) (fun i ↦ i.elim0))
      (Limits.Pi.map (fun i : Fin 0 ↦ i.elim0) ≫ 𝟙 (∏ᶜ (Fin.elim0 : Fin 0 → SSet.{1}))) := by
  let W : SSet.{1} := ∏ᶜ (Fin.elim0 : Fin 0 → SSet.{1})
  have hWterm : IsTerminal W :=
    IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i ↦ i.elim0) (fun _ _ ↦ by
      apply Limits.Pi.hom_ext; intro i; exact i.elim0)
  have hWqc : W.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 W) hWterm).2
      ⟨MorphismProperty.of_isIso innerFibrations (𝟙 W)⟩
  have hcol : (fun i : Fin 0 ↦ colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{1})
      (Fin.elim0 i)) = (fun i : Fin 0 ↦ i.elim0) := by funext i; exact i.elim0
  have hu : IsFreeCocompletion (⊥ : ObjectProperty SSet.{1})
      (finProductDiagramCollection (Fin.elim0 : Fin 0 → SSet.{1}) (fun i ↦ i.elim0)) (𝟙 W) := by
    refine ⟨hWqc, fun _ hK _ ↦ hK.elim, fun D _ _ ↦ ?_⟩
    have hpres : functorsPreservingColimits (⊥ : ObjectProperty SSet.{1}) W D = ⊤ := by
      apply le_antisymm le_top
      intro d x _
      exact (mem_fullSubcategory_obj _ _).2 fun _ _ hK _ _ ↦ hK.elim
    have hcar : functorsCarryingToColimits
        (finProductDiagramCollection (Fin.elim0 : Fin 0 → SSet.{1}) (fun i ↦ i.elim0)) D = ⊤ := by
      have hemp : finProductDiagramCollection (Fin.elim0 : Fin 0 → SSet.{1})
          (fun i ↦ i.elim0) = ∅ := by
        ext ⟨K, d⟩
        simp only [finProductDiagramCollection, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, _⟩
        exact i.elim0
      rw [hemp, functorsCarryingToColimits_empty]
    have hEq : functorsPreservingColimits (⊥ : ObjectProperty SSet.{1}) W D =
        functorsCarryingToColimits
          (finProductDiagramCollection (Fin.elim0 : Fin 0 → SSet.{1}) (fun i ↦ i.elim0)) D :=
      hpres.trans hcar.symm
    let e : (functorsPreservingColimits (⊥ : ObjectProperty SSet.{1}) W D : SSet.{1}) ≅
        functorsCarryingToColimits
          (finProductDiagramCollection (Fin.elim0 : Fin 0 → SSet.{1}) (fun i ↦ i.elim0)) D :=
      { hom := Subcomplex.homOfLE hEq.le
        inv := Subcomplex.homOfLE hEq.ge
        hom_inv_id := rfl
        inv_hom_id := rfl }
    have : IsIso e.hom := e.isIso_hom
    refine ⟨e.hom, ?_, categoricalEquivalences.of_isIso e.hom⟩
    rw [Subcomplex.homOfLE_ι, pre_id]
    exact (Category.comp_id _).symm
  exact IsFreeCocompletion.finProduct_transitivity (le_refl (⊥ : ObjectProperty SSet.{1}))
    (R := fun i : Fin 0 ↦ i.elim0) (j := fun i : Fin 0 ↦ i.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (hcol.symm ▸ hu)

/-- **Negative control (necessity of `𝒦 ≤ 𝒦'`)**:
Take `𝒦 = smallShapes.{0, 1}`, `𝒦' = ⊥` (so `¬ (𝒦 ≤ 𝒦')`), `n = 1`, `C 0 = ulift Δ[0]`,
`P 0 = printedPresheaves Δ[0]`, `R 0 = ∅`, and `D = (discreteKan (ULift.{1} (Fin 2))).obj`.
Then `D` is a quasicategory vacuously having `⊥`-indexed colimits, yet
`Fun_{R'₀}(∏ᶜ P, D)` is empty while `Fun_{∅}(∏ᶜ C, D)` is nonempty, so no categorical
equivalence exists between them. -/
theorem restriction_not_equivalence_without_shape_inclusion :
    let D : SSet.{1} := (discreteKan (ULift.{1} (Fin 2))).obj
    let C : Fin 1 → SSet.{1} := fun _ ↦ SSet.uliftFunctor.{1, 0}.obj (Δ[0] : SSet.{0})
    let P : Fin 1 → SSet.{1} := fun _ ↦ printedPresheaves (Δ[0] : SSet.{0})
    let R : ∀ i : Fin 1, DiagramCollection (C i) := fun _ ↦ ∅
    let R' : ∀ i : Fin 1, DiagramCollection (P i) :=
      fun i ↦ colimitDiagramsIndexedBy smallShapes.{0, 1} (P i)
    D.Quasicategory ∧ AdmitsColimitsIndexedBy (⊥ : ObjectProperty SSet.{1}) D ∧
      ¬ (smallShapes.{0, 1} ≤ (⊥ : ObjectProperty SSet.{1})) ∧
      Nonempty ((functorsCarryingToColimits (finProductDiagramCollection C R) D : SSet.{1}) _⦋0⦌) ∧
      IsEmpty ((functorsCarryingToColimits (finProductDiagramCollection P R') D : SSet.{1}) _⦋0⦌) ∧
      ¬ ∃ r : (functorsCarryingToColimits (finProductDiagramCollection P R') D : SSet.{1}) ⟶
          functorsCarryingToColimits (finProductDiagramCollection C R) D,
        categoricalEquivalences r := by
  intro D C P R R'
  have hDqc : D.Quasicategory := inferInstance
  have hDbot : AdmitsColimitsIndexedBy (⊥ : ObjectProperty SSet.{1}) D :=
    fun _ hK _ ↦ hK.elim
  have hnotle : ¬ (smallShapes.{0, 1} ≤ (⊥ : ObjectProperty SSet.{1})) := by
    intro hle
    have hsmall : smallShapes.{0, 1} ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}) :=
      fun d ↦ small_of_injective (f := fun x : ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1}).obj d ↦
        (x.property.elim : PEmpty.{1})) (fun x ↦ x.property.elim)
    exact hle _ hsmall
  have hnonempty : Nonempty ((functorsCarryingToColimits
      (finProductDiagramCollection C R) D : SSet.{1}) _⦋0⦌) := by
    let f : (∏ᶜ C) ⟶ D := SSet.const (ULift.up (0 : Fin 2) : D _⦋0⦌)
    refine ⟨⟨functionSpaceVertexEquiv (∏ᶜ C) D f,
      (functionSpaceVertexEquiv_mem_functorsCarryingToColimits f).2 ?_⟩⟩
    rintro K d ⟨_, _, _, hmem, _⟩
    exact hmem.elim
  have hempty : IsEmpty ((functorsCarryingToColimits
      (finProductDiagramCollection P R') D : SSet.{1}) _⦋0⦌) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv (∏ᶜ P) D).surjective x.val
    have hFcar : CarriesToColimits (finProductDiagramCollection P R') F := by
      have hx := x.property
      rw [← hF, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx
      exact hx
    let E : SSet.{1} := ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1})
    have hEinit : IsInitial E := Subcomplex.isInitialBot
    have hEsmall : smallShapes.{0, 1} E :=
      fun d ↦ small_of_injective (f := fun z : E.obj d ↦ (z.property.elim : PEmpty.{1}))
        (fun z ↦ z.property.elim)
    have hPadmits : AdmitsColimitsIndexedBy smallShapes.{0, 1} (P 0) :=
      (isFreeCocompletion_printedYonedaEmbedding (Δ[0] : SSet.{0})).admits
    obtain ⟨q, _, hqcol⟩ := hPadmits hEsmall (hEinit.to (P 0))
    let q' : simplicialRightCone E ⟶ ∏ᶜ P :=
      Pi.lift fun j ↦
        if h : j = 0 then q ≫ eqToHom (congrArg P h.symm)
        else SSet.const (q.app (op ⦋0⦌) ((simplicialJoinInr E Δ[0]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)))
    have hq'mem : ⟨E, q'⟩ ∈ finProductDiagramCollection P R' :=
      ⟨0, q, fun _ ↦ q.app (op ⦋0⦌) ((simplicialJoinInr E Δ[0]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)), ⟨hEsmall, hqcol⟩, rfl⟩
    have hFcol : IsColimitDiagram (q' ≫ F) := hFcar q' hq'mem
    have hinit : SimplicialMap.IsHInitial
        (SSet.yonedaEquiv (simplicialRightConePoint.app E ≫ q' ≫ F)) :=
      SimplicialMap.IsHInitial.of_isInitial
        ((isColimitDiagram_iff_isInitial_of_isInitial hEinit (q' ≫ F)).1 hFcol)
    obtain ⟨hInitObj⟩ := hinit.isInitial_homotopyCategory
    let v : D _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app E ≫ q' ≫ F)
    let toDisc : SSet.HomotopyCategory D ⥤ Discrete (ULift.{1} (Fin 2)) :=
      Truncated.HomotopyCategory.lift (V := (truncation 2).obj D)
        (fun a : D _⦋0⦌ ↦ Discrete.mk a)
        (fun {a b} e ↦
          let e' : SSet.Edge (X := D) a b := Edge.ofTruncated e
          eqToHom (congrArg Discrete.mk (e'.src_eq.symm.trans e'.tgt_eq)))
        (fun _ ↦ by simp)
        (fun _ ↦ by simp)
    have h0 : v = ULift.up (0 : Fin 2) :=
      Discrete.eq_of_hom (toDisc.map (hInitObj.to (HomotopyCategory.mk (ULift.up (0 : Fin 2) : D _⦋0⦌))))
    have h1 : v = ULift.up (1 : Fin 2) :=
      Discrete.eq_of_hom (toDisc.map (hInitObj.to (HomotopyCategory.mk (ULift.up (1 : Fin 2) : D _⦋0⦌))))
    exact absurd (congrArg ULift.down (h0.symm.trans h1)) (by decide)
  refine ⟨hDqc, hDbot, hnotle, hnonempty, hempty, ?_⟩
  rintro ⟨r, hr⟩
  let : (functorsCarryingToColimits (finProductDiagramCollection P R') D : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (functorsCarryingToColimits (finProductDiagramCollection C R) D : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (SSet.mapHomotopyCategory r).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r hr).isEquivalence_mapHomotopyCategory
  obtain ⟨y₀⟩ := hnonempty
  obtain ⟨x, _⟩ :=
    Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory r) (HomotopyCategory.mk y₀)
  exact hempty.false (HomotopyCategory.objEquiv x)

end

end HigherToposTheory.Examples.FreeCocompletionTransitivity
